#!/usr/bin/env python3
"""Reproducible CLI benchmark & audit harness for Math Engine 2.0 `math_qsim`.

Runs live on the host machine and prints wall-clock timings, qubit counts
(n = 8, 32, 51, 100), exact vs. certified interval widths, Rust bit-for-bit
parity, independent `qsim_replay.py` SHA-256 receipts, hostile tamper matrix,
and Lean 4 Core export artifacts.
"""
from __future__ import annotations

import copy
from fractions import Fraction
import json
from pathlib import Path
import re
import sys
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
ENGINE_DIR = REPO_ROOT / 'engine'
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher import e06_boundaries, fast_kernel_bridge, lean4_v2_bridge
from math_cipher import math_qsim, qsim_replay
from math_cipher.native_brain import MathEngine
from math_cipher.qsim_pauli import PauliString, rat_to_pair, sha256_json


def _fval(pair: list[int]) -> float:
    return pair[0] / pair[1]


def _fwidth(iv: dict) -> float:
    return float(Fraction(iv['hi'][0], iv['hi'][1]) - Fraction(iv['lo'][0], iv['lo'][1]))


def _rehash(cert: dict) -> dict:
    c = copy.deepcopy(cert)
    c['sha256'] = sha256_json({k: v for k, v in c.items() if k != 'sha256'})
    return c


def run_benchmarks(*, emit_lean_dir: Path | None = None) -> dict:
    rows: list[dict] = []
    tamper_rows: list[dict] = []
    lean_exports: list[dict] = []

    with MathEngine() as eng:
        # 1. n = 8 exact g-sim TFIM
        ham8 = math_qsim.build_1d_tfim_hamiltonian(8, Fraction(1, 2), Fraction(1, 3))
        obs8 = PauliString.from_sparse(8, {0: 'Z', 1: 'Z'})
        t0 = time.perf_counter()
        r8 = eng.solve({
            'schema': math_qsim.DLA_TASK,
            'n_qubits': 8,
            'hamiltonian': ham8,
            'observable': [{'x_hex': hex(obs8.x_mask), 'z_hex': hex(obs8.z_mask), 'coeff': [1, 1]}],
            'time': [3, 5],
            'taylor_order': 20,
        }, learn=False)
        dt8 = (time.perf_counter() - t0) * 1000.0
        iv8 = r8['certificate']['claim']['evolution']['interval']
        rows.append({
            'benchmark': 'n=8 1D TFIM g-sim (exact DLA dim=120, full f_ab^c)',
            'n_qubits': 8,
            'time_ms': round(dt8, 2),
            'exact_or_interval': f'[{_fval(iv8["lo"]):.12f}, {_fval(iv8["hi"]):.12f}]',
            'width': f'{_fwidth(iv8):.3e}',
            'replay_status': r8['replay']['disposition'],
            'receipt_sha256': r8['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # 2. n = 8 Clifford+T certified propagation + involution diagnostic
        ct_gates = [
            {'kind': 'clifford', 'gate': 'H', 'qubits': [0]},
            {'kind': 't_gate', 'qubit': 0},
            {'kind': 'clifford', 'gate': 'CNOT', 'qubits': [0, 1]},
            {'kind': 'clifford', 'gate': 'H', 'qubits': [1]},
            {'kind': 't_gate', 'qubit': 1},
            {'kind': 'clifford', 'gate': 'CZ', 'qubits': [1, 2]},
            {'kind': 'clifford', 'gate': 'CNOT', 'qubits': [2, 3]},
            {'kind': 't_gate', 'qubit': 3},
            {'kind': 'clifford', 'gate': 'H', 'qubits': [0]},
        ]
        obs_ct = PauliString.from_sparse(8, {0: 'X'})
        t0 = time.perf_counter()
        rct = eng.solve({
            'schema': math_qsim.PROP_TASK,
            'n_qubits': 8,
            'gates': ct_gates,
            'observable': [{'x_hex': hex(obs_ct.x_mask), 'z_hex': hex(obs_ct.z_mask), 'coeff': [1, 1]}],
            'mode': 'rational',
            'allow_truncation': False,
        }, learn=False)
        dtct = (time.perf_counter() - t0) * 1000.0
        ivct = rct['certificate']['claim']['interval']
        rows.append({
            'benchmark': 'n=8 Clifford+T Heisenberg propagation (Pell 1/sqrt2 + involution check)',
            'n_qubits': 8,
            'time_ms': round(dtct, 2),
            'exact_or_interval': f'[{_fval(ivct["lo"]):.12f}, {_fval(ivct["hi"]):.12f}]',
            'width': f'{_fwidth(ivct):.3e}',
            'replay_status': rct['replay']['disposition'],
            'receipt_sha256': rct['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # 3. n = 32 exact g-sim TFIM (dim = 2016)
        ham32 = math_qsim.build_1d_tfim_hamiltonian(32, Fraction(1, 2), Fraction(1, 4))
        obs32 = PauliString.from_sparse(32, {0: 'Z', 1: 'Z'})
        t0 = time.perf_counter()
        r32 = eng.solve({
            'schema': math_qsim.DLA_TASK,
            'n_qubits': 32,
            'hamiltonian': ham32,
            'observable': [{'x_hex': hex(obs32.x_mask), 'z_hex': hex(obs32.z_mask), 'coeff': [1, 1]}],
            'time': [1, 2],
            'taylor_order': 24,
            'max_dla_dim': 2500,
        }, learn=False)
        dt32 = (time.perf_counter() - t0) * 1000.0
        iv32 = r32['certificate']['claim']['evolution']['interval']
        rows.append({
            'benchmark': f'n=32 1D TFIM g-sim (exact DLA dim={r32["certificate"]["claim"]["dla_dimension"]})',
            'n_qubits': 32,
            'time_ms': round(dt32, 2),
            'exact_or_interval': f'[{_fval(iv32["lo"]):.12f}, {_fval(iv32["hi"]):.12f}]',
            'width': f'{_fwidth(iv32):.3e}',
            'replay_status': r32['replay']['disposition'],
            'receipt_sha256': r32['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # 4. n = 32 exact 1D XY chain g-sim
        ham32_xy = math_qsim.build_1d_xy_hamiltonian(32, Fraction(1, 2))
        obs32_xy = PauliString.from_sparse(32, {0: 'X', 1: 'X'})
        t0 = time.perf_counter()
        r32_xy = eng.solve({
            'schema': math_qsim.DLA_TASK,
            'n_qubits': 32,
            'hamiltonian': ham32_xy,
            'observable': [{'x_hex': hex(obs32_xy.x_mask), 'z_hex': hex(obs32_xy.z_mask), 'coeff': [1, 1]}],
            'time': [1, 2],
            'taylor_order': 24,
            'max_dla_dim': 2500,
        }, learn=False)
        dt32_xy = (time.perf_counter() - t0) * 1000.0
        iv32_xy = r32_xy['certificate']['claim']['evolution']['interval']
        rows.append({
            'benchmark': f'n=32 1D XY chain g-sim (exact DLA dim={r32_xy["certificate"]["claim"]["dla_dimension"]})',
            'n_qubits': 32,
            'time_ms': round(dt32_xy, 2),
            'exact_or_interval': f'[{_fval(iv32_xy["lo"]):.12f}, {_fval(iv32_xy["hi"]):.12f}]',
            'width': f'{_fwidth(iv32_xy):.3e}',
            'replay_status': r32_xy['replay']['disposition'],
            'receipt_sha256': r32_xy['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # 5. n = 51 1D Kicked Ising noisy Heisenberg propagation + adaptive C1 frames
        edges51 = [(i, i + 1) for i in range(50)]
        gates51 = math_qsim.build_kicked_ising_circuit(
            51, edges51, layers=4, theta_x=Fraction(1, 5), theta_zz=Fraction(1, 5),
            depolarizing_p=Fraction(3, 50),
        )
        obs51 = PauliString.from_sparse(51, {25: 'Z'})
        t0 = time.perf_counter()
        r51p = eng.solve({
            'schema': math_qsim.PROP_TASK,
            'n_qubits': 51,
            'gates': gates51,
            'observable': [{'x_hex': hex(obs51.x_mask), 'z_hex': hex(obs51.z_mask), 'coeff': [1, 1]}],
            'mode': 'rational',
            'max_weight': 4,
            'allow_truncation': True,
            'adaptive_frame': True,
            'trig_order': 8,
        }, learn=False)
        dt51p = (time.perf_counter() - t0) * 1000.0
        iv51p = r51p['certificate']['claim']['interval']
        rows.append({
            'benchmark': 'n=51 1D Kicked Ising (4 layers, p=0.06 depol, w_max=4, adaptive C1)',
            'n_qubits': 51,
            'time_ms': round(dt51p, 2),
            'exact_or_interval': f'[{_fval(iv51p["lo"]):.8f}, {_fval(iv51p["hi"]):.8f}]',
            'width': f'{_fwidth(iv51p):.3e}',
            'replay_status': r51p['replay']['disposition'],
            'receipt_sha256': r51p['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # 6. n = 51 1D Heisenberg 2nd-order Suzuki-Trotter + generator-uncertainty bound
        ham51 = math_qsim.build_heisenberg_hamiltonian(
            51, edges51, Fraction(1, 4), Fraction(1, 4), Fraction(1, 4),
            delta_per_term=Fraction(1, 100000),
        )
        t0 = time.perf_counter()
        r51t = eng.solve({
            'schema': math_qsim.TROTTER_TASK,
            'n_qubits': 51,
            'hamiltonian': ham51,
            'time': [1, 5],
            'trotter_steps': 40,
            'order': 2,
            'obs_l1_norm': [1, 1],
            'propagation_error': r51p['certificate']['claim']['total_error_bound'],
            'propagation_midpoint': r51p['certificate']['claim']['expectation_midpoint'],
        }, learn=False)
        dt51t = (time.perf_counter() - t0) * 1000.0
        b51 = r51t['certificate']['claim']['bounds']
        rows.append({
            'benchmark': 'n=51 1D Heisenberg Suzuki-2 (r=40, t=1/5) + delta=1e-5 gen uncertainty',
            'n_qubits': 51,
            'time_ms': round(dt51t, 2),
            'exact_or_interval': f'eps_trot2={_fval(b51["eps_trotter_2nd"]):.3e}, delta_gen={_fval(b51["generator_uncertainty_drift"]):.3e}',
            'width': f'obs_err={_fval(b51["observable_trotter_gen_bound"]):.3e}',
            'replay_status': r51t['replay']['disposition'],
            'receipt_sha256': r51t['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # 7. n = 100 2D (10x10) Kicked Ising noisy Heisenberg propagation + adaptive C1 frames
        edges100 = math_qsim.grid_edges_2d(10, 10)
        gates100 = math_qsim.build_kicked_ising_circuit(
            100, edges100, layers=3, theta_x=Fraction(1, 5), theta_zz=Fraction(1, 6),
            depolarizing_p=Fraction(3, 50),
        )
        obs100 = PauliString.from_sparse(100, {55: 'Z'})
        t0 = time.perf_counter()
        r100p = eng.solve({
            'schema': math_qsim.PROP_TASK,
            'n_qubits': 100,
            'gates': gates100,
            'observable': [{'x_hex': hex(obs100.x_mask), 'z_hex': hex(obs100.z_mask), 'coeff': [1, 1]}],
            'mode': 'rational',
            'max_weight': 4,
            'allow_truncation': True,
            'adaptive_frame': True,
            'trig_order': 8,
        }, learn=False)
        dt100p = (time.perf_counter() - t0) * 1000.0
        iv100p = r100p['certificate']['claim']['interval']
        rows.append({
            'benchmark': 'n=100 2D (10x10) Kicked Ising (3 layers, p=0.06 depol, w_max=4, adaptive C1)',
            'n_qubits': 100,
            'time_ms': round(dt100p, 2),
            'exact_or_interval': f'[{_fval(iv100p["lo"]):.8f}, {_fval(iv100p["hi"]):.8f}]',
            'width': f'{_fwidth(iv100p):.3e}',
            'replay_status': r100p['replay']['disposition'],
            'receipt_sha256': r100p['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # 8. n = 100 2D (10x10) Heisenberg 2nd-order Suzuki-Trotter + generator uncertainty + Rust parity
        ham100 = math_qsim.build_heisenberg_hamiltonian(
            100, edges100, Fraction(1, 4), Fraction(1, 4), Fraction(1, 4),
            delta_per_term=Fraction(1, 100000),
        )
        t0 = time.perf_counter()
        r100t = eng.solve({
            'schema': math_qsim.TROTTER_TASK,
            'n_qubits': 100,
            'hamiltonian': ham100,
            'time': [1, 5],
            'trotter_steps': 50,
            'order': 2,
            'obs_l1_norm': [1, 1],
            'propagation_error': r100p['certificate']['claim']['total_error_bound'],
            'propagation_midpoint': r100p['certificate']['claim']['expectation_midpoint'],
        }, learn=False)
        dt100t = (time.perf_counter() - t0) * 1000.0
        b100 = r100t['certificate']['claim']['bounds']
        rust_parity = False
        rust_ms = None
        if fast_kernel_bridge._DEFAULT_BIN.is_file():
            rt0 = time.perf_counter()
            rr = fast_kernel_bridge._call_rust({
                'op': 'qsim_trotter_bounds',
                'n_qubits': 100,
                'hamiltonian': ham100,
                'time': [1, 5],
                'trotter_steps': 50,
                'order': 2,
            })
            rust_ms = round((time.perf_counter() - rt0) * 1000.0, 2)
            rust_parity = (
                rr.get('status') == 'OK'
                and rr['eps_trotter_2nd'] == b100['eps_trotter_2nd']
                and rr['generator_uncertainty_drift'] == b100['generator_uncertainty_drift']
            )
        rows.append({
            'benchmark': f'n=100 2D (10x10) Heisenberg Suzuki-2 (r=50, t=1/5) + delta=1e-5 [Rust parity={rust_parity}, {rust_ms}ms]',
            'n_qubits': 100,
            'time_ms': round(dt100t, 2),
            'exact_or_interval': f'eps_trot2={_fval(b100["eps_trotter_2nd"]):.3e}, delta_gen={_fval(b100["generator_uncertainty_drift"]):.3e}',
            'width': f'obs_err={_fval(b100["observable_trotter_gen_bound"]):.3e}',
            'replay_status': r100t['replay']['disposition'],
            'receipt_sha256': r100t['replay']['certificate_sha256'],
            'grade': 'C',
        })

        # --- Hostile Tamper Matrix ---
        # T1: 1-bit SHA-256 flip
        t1_cert = copy.deepcopy(r51p['certificate'])
        t1_cert['sha256'] = ('0' if t1_cert['sha256'][0] != '0' else '1') + t1_cert['sha256'][1:]
        t1_rep = eng.verify(t1_cert)
        tamper_rows.append({'control': '1-bit SHA-256 tamper', 'disposition': t1_rep['disposition'], 'reason': t1_rep['reason'], 'passed': t1_rep['disposition'] == 'REJECTED_INVALID_QSIM_CERTIFICATE'})

        # T2: Omit dropped Pauli term from truncation_bound (rehashed)
        t2_cert = copy.deepcopy(r51p['certificate'])
        tb = Fraction(t2_cert['claim']['truncation_bound'][0], t2_cert['claim']['truncation_bound'][1])
        t2_cert['claim']['truncation_bound'] = rat_to_pair(tb / 2)
        t2_cert = _rehash(t2_cert)
        t2_rep = eng.verify(t2_cert)
        tamper_rows.append({'control': 'Omit dropped Pauli term from truncation_bound (rehashed)', 'disposition': t2_rep['disposition'], 'reason': t2_rep['reason'], 'passed': t2_rep['disposition'] == 'REJECTED_INVALID_QSIM_CERTIFICATE'})

        # T3: Fake DLA basis missing one commutator (rehashed)
        t3_cert = copy.deepcopy(r8['certificate'])
        t3_cert['witness']['basis'].pop()
        t3_cert['witness']['parents'].pop()
        t3_cert['claim']['dla_dimension'] -= 1
        t3_cert = _rehash(t3_cert)
        t3_rep = eng.verify(t3_cert)
        tamper_rows.append({'control': 'Fake DLA basis missing one commutator (rehashed)', 'disposition': t3_rep['disposition'], 'reason': t3_rep['reason'], 'passed': t3_rep['disposition'] == 'REJECTED_INVALID_QSIM_CERTIFICATE'})

        # T4a: Non-unitary rotation c^2 + s^2 != 1 (rehashed)
        t4a_cert = copy.deepcopy(r51p['certificate'])
        t4a_cert['claim']['gates'] = [{'kind': 'pauli_rot_exact', 'x_hex': '0x1', 'z_hex': '0x0', 'cos': [1, 2], 'sin': [1, 2]}]
        t4a_cert = _rehash(t4a_cert)
        t4a_rep = eng.verify(t4a_cert)
        tamper_rows.append({'control': 'Non-unitary rotation c^2 + s^2 != 1 (rehashed)', 'disposition': t4a_rep['disposition'], 'reason': t4a_rep['reason'], 'passed': t4a_rep['disposition'] == 'REJECTED_INVALID_QSIM_CERTIFICATE'})

        # T4b: Non-Hermitian complex Hamiltonian coeff (rehashed)
        t4b_cert = copy.deepcopy(r8['certificate'])
        t4b_cert['claim']['hamiltonian'][0]['coeff'] = [[1, 1], [1, 1]]
        t4b_cert = _rehash(t4b_cert)
        t4b_rep = eng.verify(t4b_cert)
        tamper_rows.append({'control': 'Non-Hermitian complex Hamiltonian generator (rehashed)', 'disposition': t4b_rep['disposition'], 'reason': t4b_rep['reason'], 'passed': t4b_rep['disposition'] == 'REJECTED_INVALID_QSIM_CERTIFICATE'})

        # T5: Chaotic deep noiseless circuit past max_terms (allow_truncation=False) -> RESOURCE_DEFERRED
        chaotic_gates = math_qsim.build_kicked_ising_circuit(8, [(i, i + 1) for i in range(7)], layers=5, theta_x=Fraction(3, 7), theta_zz=Fraction(4, 7))
        obs_c = PauliString.from_sparse(8, {3: 'Z'})
        t5_res = eng.solve({
            'schema': math_qsim.PROP_TASK,
            'n_qubits': 8,
            'gates': chaotic_gates,
            'observable': [{'x_hex': hex(obs_c.x_mask), 'z_hex': hex(obs_c.z_mask), 'coeff': [1, 1]}],
            'mode': 'rational',
            'allow_truncation': False,
            'max_terms': 64,
        }, learn=False)
        tamper_rows.append({'control': 'Deep noiseless chaotic circuit past budget (zero silent drop)', 'disposition': t5_res['disposition'], 'reason': t5_res.get('reason', ''), 'passed': t5_res['disposition'] == 'RESOURCE_DEFERRED'})

        # --- Lean 4 Core Export ---
        p1 = PauliString.from_sparse(100, {0: 'X', 50: 'Y', 99: 'Z'})
        p2 = PauliString.from_sparse(100, {0: 'Z', 50: 'X', 99: 'Y'})
        r_pauli = eng.solve({
            'schema': math_qsim.PAULI_TASK,
            'op': 'product_and_commutation',
            'n_qubits': 100,
            'p1': p1.to_json(),
            'p2': p2.to_json(),
        }, learn=False)

        for name, cert in (
            ('qsim_pauli_100q_symplectic.lean', r_pauli['certificate']),
            ('qsim_prop_100q_enclosure.lean', r100p['certificate']),
            ('qsim_trotter_100q_bounds.lean', r100t['certificate']),
        ):
            exp = eng.solve({
                'schema': lean4_v2_bridge.REQUEST,
                'native_certificate': cert,
                'mode': 'execute_kernel',
                'timeout_seconds': 15,
            }, learn=False)
            src = exp['receipt']['lean_source']
            zero_forbidden = not bool(re.search(r'\b(sorry|admit|axiom|opaque)\b', src))
            out_path = None
            if emit_lean_dir is not None:
                emit_lean_dir.mkdir(parents=True, exist_ok=True)
                p = emit_lean_dir / name
                p.write_text(src, encoding='utf-8')
                out_path = str(p)
            lean_exports.append({
                'file': name,
                'path': out_path,
                'scope': exp['lean_scope'],
                'native_v0_replayed': exp['proof_authority']['native_v0_replayed'],
                'zero_forbidden_tokens': zero_forbidden,
                'lean_kernel_accepted': exp['proof_authority']['lean_kernel_accepted'],
                'kernel_status': exp['kernel']['status'],
                'source_sha256': exp['receipt']['source_sha256'],
            })

        bqp_boundary = e06_boundaries.boundary({
            'kind': 'classify_fragment',
            'fragment': 'ARBITRARY_BQP_SCRAMBLING_QUANTUM_CIRCUIT',
        })

    return {
        'benchmarks': rows,
        'tamper_controls': tamper_rows,
        'lean4_exports': lean_exports,
        'bqp_boundary': bqp_boundary,
    }


def main():
    lean_dir = REPO_ROOT / 'engine' / 'benchmarks' / 'qsim_lean4_exports'
    report = run_benchmarks(emit_lean_dir=lean_dir)
    if '--json' in sys.argv:
        print(json.dumps(report, indent=2))
        return
    print('=== MATH ENGINE 2.0 `math_qsim` BENCHMARK REPORT ===\n')
    print('| Benchmark | Qubits | Time (ms) | Result / Interval | Width / Bound | Replay | SHA-256 (prefix) | Grade |')
    print('|---|---:|---:|---|---|---|---|---|')
    for r in report['benchmarks']:
        print(f'| {r["benchmark"]} | {r["n_qubits"]} | {r["time_ms"]} | `{r["exact_or_interval"]}` | `{r["width"]}` | {r["replay_status"]} | `{r["receipt_sha256"][:16]}` | **{r["grade"]}** |')
    print('\n=== HOSTILE TAMPER & HONESTY CONTROLS ===\n')
    print('| Control | Disposition | Reason | Pass |')
    print('|---|---|---|---|')
    for t in report['tamper_controls']:
        print(f'| {t["control"]} | {t["disposition"]} | `{t["reason"]}` | {"PASS" if t["passed"] else "FAIL"} |')
    print('\n=== LEAN 4 CORE EXPORTS (ME-DUD-14 STATUS) ===\n')
    for l in report['lean4_exports']:
        print(f'- {l["file"]}: scope={l["scope"]}, native_v0={l["native_v0_replayed"]}, zero_sorry={l["zero_forbidden_tokens"]}, kernel={l["kernel_status"]}, sha256={l["source_sha256"][:16]}')


if __name__ == '__main__':
    main()
