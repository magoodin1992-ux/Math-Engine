#!/usr/bin/env python3
"""PR-007 (DUD-Q01..Q04) Certified Algebraic Quantum Simulation Verification & Hostile Audit Suite.

Verifies:
  1. Strict AST solver/checker separation (qsim_replay.py has ZERO producer imports) +
     unified NativeCapabilityRegistry integration + BQP/#P-hardness boundary classification.
  2. Bit-packed symplectic Pauli algebra (n >= 128), exact Clifford conjugation, trig ring
     Q[i, c_k, s_k]/(c_k^2+s_k^2-1), and bit-for-bit Rust me_fast_kernel parity.
  3. Dense 2^n x 2^n statevector / density-matrix oracle cross-check at n = 4, 6, 8
     (TFIM, XY, Kicked Ising symbolic & rational + adaptive C1 frames, Clifford+T, noisy
     depolarizing circuit, and 2nd-order Suzuki-Trotter bound).
  4. High-qubit scale benchmarks: n = 32 exact g-sim TFIM (dim = 2016) + n = 51 and n = 100
     1D/2D Trotter + generator-uncertainty + noisy Heisenberg Pauli propagation.
  5. All 5 mandatory hostile tamper / negative controls (ALL fail closed) + chaotic
     RESOURCE_DEFERRED honesty.
  6. Lean 4 Core export audit (zero sorry/axiom/admit/opaque, honest ME-DUD-14 status).
"""
from __future__ import annotations

import ast
import cmath
import copy
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import sys
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher import e06_boundaries, fast_kernel_bridge, lean4_v2_bridge
from math_cipher import math_qsim, qsim_pauli, qsim_replay
from math_cipher.native_brain import MathEngine
from math_cipher.qsim_pauli import PauliString, TrigPoly, rat_to_pair, sha256_json


# ---------------------------------------------------------------------------
# Independent Pure-Python Dense 2^n Statevector & Density-Matrix Oracle (n <= 8)
# ---------------------------------------------------------------------------

def _apply_pauli_to_state(state: list[complex], n: int, xm: int, zm: int) -> list[complex]:
    """Compute P(xm, zm) |psi> where qubit 0 is LSB (bit 0) of basis index."""
    dim = 1 << n
    out = [0j] * dim
    y_mask = xm & zm
    i_pow_y = (1j) ** (y_mask.bit_count() & 3)
    for idx in range(dim):
        amp = state[idx]
        if amp == 0:
            continue
        # Z^z |idx> = (-1)^{popcount(z & idx)} |idx>; X^x |idx> = |idx ^ x>; Y = i X Z
        sign = -1.0 if ((zm & idx).bit_count() & 1) else 1.0
        out[idx ^ xm] += (sign * i_pow_y) * amp
    return out


def _dense_pauli_exp(state: list[complex], n: int, xm: int, zm: int) -> float:
    p_psi = _apply_pauli_to_state(state, n, xm, zm)
    val = sum(a.conjugate() * b for a, b in zip(state, p_psi))
    assert abs(val.imag) < 1e-10, f'Non-real expectation {val}'
    return val.real


def _dense_apply_ham(state: list[complex], n: int, ham_terms: list[dict]) -> list[complex]:
    dim = 1 << n
    out = [0j] * dim
    for t in ham_terms:
        xm = int(t['x_hex'], 16)
        zm = int(t['z_hex'], 16)
        c = t['coeff'][0] / t['coeff'][1]
        p_psi = _apply_pauli_to_state(state, n, xm, zm)
        for i in range(dim):
            out[i] += c * p_psi[i]
    return out


def _dense_evolve_ham(n: int, ham_terms: list[dict], time_t: float, steps: int = 12, order: int = 18) -> list[complex]:
    """High-precision dense exp(-i H t) |0^n> via subdivided Taylor series."""
    dim = 1 << n
    psi = [0j] * dim
    psi[0] = 1.0 + 0j
    dt = time_t / steps
    for _ in range(steps):
        acc = list(psi)
        term = list(psi)
        for k in range(1, order + 1):
            term = _dense_apply_ham(term, n, ham_terms)
            factor = (-1j * dt) / k
            term = [factor * v for v in term]
            for i in range(dim):
                acc[i] += term[i]
        psi = acc
    return psi


def _dense_apply_pauli_rot(psi: list[complex], n: int, xm: int, zm: int, theta: float) -> list[complex]:
    """Apply exp(-i theta P / 2) = cos(theta/2) I - i sin(theta/2) P."""
    c = math.cos(theta / 2.0)
    s = math.sin(theta / 2.0)
    p_psi = _apply_pauli_to_state(psi, n, xm, zm)
    return [c * a - 1j * s * b for a, b in zip(psi, p_psi)]


def _dense_apply_clifford(psi: list[complex], n: int, gate: str, qubits: list[int]) -> list[complex]:
    dim = 1 << n
    out = [0j] * dim
    g = gate.upper()
    if g == 'H':
        q = qubits[0]
        b = 1 << q
        inv_s2 = 1.0 / math.sqrt(2.0)
        for i in range(dim):
            if not (i & b):
                a0, a1 = psi[i], psi[i | b]
                out[i] = (a0 + a1) * inv_s2
                out[i | b] = (a0 - a1) * inv_s2
        return out
    if g == 'S':
        b = 1 << qubits[0]
        return [(1j * v if (i & b) else v) for i, v in enumerate(psi)]
    if g == 'SDG':
        b = 1 << qubits[0]
        return [(-1j * v if (i & b) else v) for i, v in enumerate(psi)]
    if g == 'X':
        return _apply_pauli_to_state(psi, n, 1 << qubits[0], 0)
    if g == 'Z':
        return _apply_pauli_to_state(psi, n, 0, 1 << qubits[0])
    if g == 'Y':
        return _apply_pauli_to_state(psi, n, 1 << qubits[0], 1 << qubits[0])
    if g in ('CNOT', 'CX'):
        bc, bt = 1 << qubits[0], 1 << qubits[1]
        for i in range(dim):
            out[i ^ bt if (i & bc) else i] = psi[i]
        return out
    if g == 'CZ':
        ba, bb = 1 << qubits[0], 1 << qubits[1]
        return [(-v if ((i & ba) and (i & bb)) else v) for i, v in enumerate(psi)]
    if g == 'SWAP':
        ba, bb = 1 << qubits[0], 1 << qubits[1]
        for i in range(dim):
            if bool(i & ba) != bool(i & bb):
                out[i ^ ba ^ bb] = psi[i]
            else:
                out[i] = psi[i]
        return out
    raise ValueError(gate)


def _dense_run_unitary_circuit(n: int, gates: list[dict]) -> list[complex]:
    psi = [0j] * (1 << n)
    psi[0] = 1.0 + 0j
    for g in gates:
        k = g['kind']
        if k == 'clifford':
            psi = _dense_apply_clifford(psi, n, g['gate'], g['qubits'])
        elif k == 'pauli_rot':
            xm, zm = int(g['x_hex'], 16), int(g['z_hex'], 16)
            th = g['theta'][0] / g['theta'][1]
            psi = _dense_apply_pauli_rot(psi, n, xm, zm, th)
        elif k == 'pauli_rot_exact':
            xm, zm = int(g['x_hex'], 16), int(g['z_hex'], 16)
            c = g['cos'][0] / g['cos'][1]
            s = g['sin'][0] / g['sin'][1]
            th = math.atan2(s, c)
            psi = _dense_apply_pauli_rot(psi, n, xm, zm, th)
        elif k == 't_gate':
            b = 1 << g['qubit']
            ph = cmath.exp(1j * math.pi / 4.0)
            psi = [(ph * v if (i & b) else v) for i, v in enumerate(psi)]
        else:
            raise ValueError(k)
    return psi


def _dense_apply_depolarizing_dm(rho: list[list[complex]], n: int, q: int, p: float) -> list[list[complex]]:
    """Apply exact single-qubit depolarizing channel: (1-p) rho + (p/3)(X rho X + Y rho Y + Z rho Z)."""
    dim = 1 << n
    out = [[(1.0 - p) * rho[r][c] for c in range(dim)] for r in range(dim)]
    bit = 1 << q
    for xm, zm in ((bit, 0), (bit, bit), (0, bit)):
        # Conjugate rho by P: P rho P
        for r in range(dim):
            pr_sgn = -1.0 if ((zm & r).bit_count() & 1) else 1.0
            i_y_r = (1j) ** ((xm & zm).bit_count() & 3)
            nr = r ^ xm
            for c in range(dim):
                val = rho[r][c]
                if val == 0:
                    continue
                pc_sgn = -1.0 if ((zm & c).bit_count() & 1) else 1.0
                i_y_c = (-1j) ** ((xm & zm).bit_count() & 3)  # P^dag = P, acts on bra
                nc = c ^ xm
                out[nr][nc] += (p / 3.0) * (pr_sgn * i_y_r) * val * (pc_sgn * i_y_c)
    return out


def _rehash_cert(cert: dict) -> dict:
    c = copy.deepcopy(cert)
    c['sha256'] = sha256_json({k: v for k, v in c.items() if k != 'sha256'})
    return c


class TestPR007QSim(unittest.TestCase):
    def test_01_ast_separation_registry_and_bqp_boundary(self):
        # Strict AST check: qsim_replay.py MUST NOT import any producer module
        replay_src = (ENGINE_DIR / 'math_cipher' / 'qsim_replay.py').read_text(encoding='utf-8')
        tree = ast.parse(replay_src)
        forbidden = ('qsim_pauli', 'qsim_dla', 'qsim_propagate', 'qsim_trotter', 'math_qsim', 'fast_kernel_bridge')
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    for bad in forbidden:
                        self.assertNotIn(bad, alias.name)
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ''
                for bad in forbidden:
                    self.assertNotIn(bad, mod)
                for alias in node.names:
                    for bad in forbidden:
                        self.assertNotIn(bad, alias.name)

        # Unified NativeCapabilityRegistry registration
        with MathEngine() as eng:
            mf = eng.capability_manifest()
            by_req = {row['request_schema']: row for row in mf}
            for schema in (math_qsim.PAULI_TASK, math_qsim.DLA_TASK, math_qsim.PROP_TASK, math_qsim.TROTTER_TASK):
                self.assertIn(schema, by_req)
                row = by_req[schema]
                self.assertEqual(row['family'], 'ALGEBRAIC_QUANTUM_SIMULATION')
                self.assertEqual(row['checker_module'], 'math_cipher.qsim_replay')
                self.assertNotEqual(row['source_sha256'], row['checker_sha256'])

        # BQP/#P-hardness boundary classification honesty
        bqp = e06_boundaries.boundary({'kind': 'classify_fragment', 'fragment': 'ARBITRARY_BQP_SCRAMBLING_QUANTUM_CIRCUIT'})
        self.assertEqual(bqp['disposition'], 'UNSUPPORTED_GENERAL_DECISION')
        self.assertEqual(bqp['boundary'], 'CLASSICAL_BQP_SHARP_P_HARDNESS_BOUNDARY')
        self.assertTrue(bqp['no_mathematical_conclusion'])

        ok_frag = e06_boundaries.boundary({'kind': 'classify_fragment', 'fragment': 'POLY_DLA_OR_CERTIFIED_PAULI_QSIM'})
        self.assertEqual(ok_frag['disposition'], 'CERTIFIED_BOUNDED_DECISION_CLASS')

    def test_02_symplectic_pauli_trig_ring_and_rust_parity(self):
        # 128-qubit symplectic operations
        p1 = PauliString.from_sparse(128, {0: 'X', 63: 'Y', 127: 'Z'})
        p2 = PauliString.from_sparse(128, {0: 'Z', 63: 'X', 127: 'Y'})
        # Sites: (X,Z)->-iY, (Y,X)->-iZ, (Z,Y)->-iX => product phase = (-i)^3 = +i (phase_mod4 = 1)
        prod = p1 * p2
        self.assertEqual(prod.to_sparse_dict(), {0: 'Y', 63: 'Z', 127: 'X'})
        self.assertEqual(prod.phase_mod4, 1)
        self.assertFalse(p1.commutes_with(p2))
        self.assertEqual(prod.weight(), 3)
        self.assertEqual(PauliString.identity(128).normalized_trace(), qsim_pauli.GR_ONE)
        self.assertEqual(prod.normalized_trace(), qsim_pauli.GR_ZERO)

        # Symbolic trig ring reduction: c^2 + s^2 == 1
        c = TrigPoly.cos_var('a')
        s = TrigPoly.sin_var('a')
        self.assertEqual(c * c + s * s, TrigPoly.const(qsim_pauli.GR_ONE))

        # Native MathEngine certified Pauli task
        with MathEngine() as eng:
            out = eng.solve({
                'schema': math_qsim.PAULI_TASK,
                'op': 'product_and_commutation',
                'n_qubits': 128,
                'p1': p1.to_json(),
                'p2': p2.to_json(),
            }, learn=False)
            self.assertEqual(out['mathematical_disposition'], 'PROVED')
            self.assertTrue(out['proof_authority']['replay_accepted'])
            rep = eng.verify(out['certificate'])
            self.assertEqual(rep['disposition'], 'CERTIFIED_QSIM_REPLAYED')

        # Bit-for-bit Rust parity via me_fast_kernel.exe
        if fast_kernel_bridge._DEFAULT_BIN.is_file():
            rust_resp = fast_kernel_bridge._call_rust({
                'op': 'qsim_symplectic_mul',
                'n_qubits': 128,
                'x1_hex': hex(p1.x_mask),
                'z1_hex': hex(p1.z_mask),
                'x2_hex': hex(p2.x_mask),
                'z2_hex': hex(p2.z_mask),
            })
            self.assertEqual(rust_resp['status'], 'OK')
            self.assertEqual(rust_resp['x3_hex'], hex(prod.x_mask))
            self.assertEqual(rust_resp['z3_hex'], hex(prod.z_mask))
            self.assertEqual(rust_resp['delta_phase'], prod.phase_mod4)
            self.assertEqual(rust_resp['commutes'], p1.commutes_with(p2))
            self.assertEqual(rust_resp['weight_product'], prod.weight())

    def test_03_dense_exact_oracle_crosscheck_n4_n6_n8(self):
        with MathEngine() as eng:
            # 3A: 1D TFIM g-sim at n = 4, 6, 8 vs brute-force dense 2^n statevector
            for n in (4, 6, 8):
                ham = math_qsim.build_1d_tfim_hamiltonian(n, Fraction(1, 2), Fraction(1, 3))
                obs_ps = PauliString.from_sparse(n, {0: 'Z', 1: 'Z'})
                obs = [{'x_hex': hex(obs_ps.x_mask), 'z_hex': hex(obs_ps.z_mask), 'coeff': [1, 1]}]
                out = eng.solve({
                    'schema': math_qsim.DLA_TASK,
                    'n_qubits': n,
                    'hamiltonian': ham,
                    'observable': obs,
                    'time': [3, 5],
                    'taylor_order': 20,
                }, learn=False)
                self.assertEqual(out['mathematical_disposition'], 'PROVED')
                self.assertEqual(out['certificate']['claim']['dla_dimension'], n * (2 * n - 1))
                iv = out['certificate']['claim']['evolution']['interval']
                lo = iv['lo'][0] / iv['lo'][1]
                hi = iv['hi'][0] / iv['hi'][1]
                psi = _dense_evolve_ham(n, ham, 0.6)
                true_val = _dense_pauli_exp(psi, n, obs_ps.x_mask, obs_ps.z_mask)
                self.assertLessEqual(lo - 1e-11, true_val)
                self.assertGreaterEqual(hi + 1e-11, true_val)
                self.assertLess(hi - lo, 1e-10)

            # 3B: 1D XY chain g-sim at n = 6 vs dense oracle
            ham_xy = math_qsim.build_1d_xy_hamiltonian(6, Fraction(1, 2))
            obs_xy_ps = PauliString.from_sparse(6, {0: 'X', 1: 'X'})
            out_xy = eng.solve({
                'schema': math_qsim.DLA_TASK,
                'n_qubits': 6,
                'hamiltonian': ham_xy,
                'observable': [{'x_hex': hex(obs_xy_ps.x_mask), 'z_hex': hex(obs_xy_ps.z_mask), 'coeff': [1, 1]}],
                'time': [1, 2],
                'taylor_order': 20,
            }, learn=False)
            self.assertEqual(out_xy['mathematical_disposition'], 'PROVED')
            iv_xy = out_xy['certificate']['claim']['evolution']['interval']
            lo_xy = iv_xy['lo'][0] / iv_xy['lo'][1]
            hi_xy = iv_xy['hi'][0] / iv_xy['hi'][1]
            psi_xy = _dense_evolve_ham(6, ham_xy, 0.5)
            true_xy = _dense_pauli_exp(psi_xy, 6, obs_xy_ps.x_mask, obs_xy_ps.z_mask)
            self.assertLessEqual(lo_xy - 1e-11, true_xy)
            self.assertGreaterEqual(hi_xy + 1e-11, true_xy)

            # 3C: Kicked Ising n = 4: symbolic mode, rational+adaptive_frame, and truncated mode
            edges4 = [(0, 1), (1, 2), (2, 3)]
            ki_gates = math_qsim.build_kicked_ising_circuit(4, edges4, layers=2, theta_x=Fraction(1, 3), theta_zz=Fraction(2, 5))
            obs_z1 = PauliString.from_sparse(4, {1: 'Z'})
            obs_spec = [{'x_hex': hex(obs_z1.x_mask), 'z_hex': hex(obs_z1.z_mask), 'coeff': [1, 1]}]
            psi_ki = _dense_run_unitary_circuit(4, ki_gates)
            true_ki = _dense_pauli_exp(psi_ki, 4, obs_z1.x_mask, obs_z1.z_mask)

            for mode_cfg in (
                {'mode': 'symbolic', 'trig_order': 10},
                {'mode': 'rational', 'adaptive_frame': True, 'allow_truncation': False, 'trig_order': 10},
                {'mode': 'rational', 'adaptive_frame': True, 'max_weight': 2, 'allow_truncation': True, 'trig_order': 10},
            ):
                res = eng.solve({
                    'schema': math_qsim.PROP_TASK,
                    'n_qubits': 4,
                    'gates': ki_gates,
                    'observable': obs_spec,
                    **mode_cfg,
                }, learn=False)
                self.assertEqual(res['mathematical_disposition'], 'PROVED')
                iv = res['certificate']['claim']['interval']
                lo = iv['lo'][0] / iv['lo'][1]
                hi = iv['hi'][0] / iv['hi'][1]
                self.assertLessEqual(lo - 1e-11, true_ki)
                self.assertGreaterEqual(hi + 1e-11, true_ki)

            # 3D: Clifford+T n = 4 exactness + involution defect diagnostic
            ct_gates = [
                {'kind': 'clifford', 'gate': 'H', 'qubits': [0]},
                {'kind': 't_gate', 'qubit': 0},
                {'kind': 'clifford', 'gate': 'CNOT', 'qubits': [0, 1]},
                {'kind': 'clifford', 'gate': 'H', 'qubits': [1]},
                {'kind': 't_gate', 'qubit': 1},
                {'kind': 'clifford', 'gate': 'CZ', 'qubits': [1, 2]},
                {'kind': 'clifford', 'gate': 'H', 'qubits': [0]},
                {'kind': 'clifford', 'gate': 'S', 'qubits': [2]},
            ]
            obs_x0 = PauliString.from_sparse(4, {0: 'X'})
            res_ct = eng.solve({
                'schema': math_qsim.PROP_TASK,
                'n_qubits': 4,
                'gates': ct_gates,
                'observable': [{'x_hex': hex(obs_x0.x_mask), 'z_hex': hex(obs_x0.z_mask), 'coeff': [1, 1]}],
                'mode': 'rational',
                'allow_truncation': False,
            }, learn=False)
            self.assertEqual(res_ct['mathematical_disposition'], 'PROVED')
            iv_ct = res_ct['certificate']['claim']['interval']
            lo_ct = iv_ct['lo'][0] / iv_ct['lo'][1]
            hi_ct = iv_ct['hi'][0] / iv_ct['hi'][1]
            psi_ct = _dense_run_unitary_circuit(4, ct_gates)
            true_ct = _dense_pauli_exp(psi_ct, 4, obs_x0.x_mask, obs_x0.z_mask)
            self.assertLessEqual(lo_ct - 1e-11, true_ct)
            self.assertGreaterEqual(hi_ct + 1e-11, true_ct)
            inv_def = res_ct['certificate']['claim']['involution_defect_l1']
            self.assertIsNotNone(inv_def)
            self.assertLess(inv_def[0] / inv_def[1], 1e-10)

            # 3E: Noisy depolarizing circuit n = 4 vs exact 16x16 dense Kraus density matrix
            # Use exact Pythagorean rotation (3/5, 4/5) so expectation is 100% EXACT RATIONAL!
            px0 = PauliString.from_sparse(4, {0: 'X'})
            noisy_gates = [
                {'kind': 'pauli_rot_exact', 'x_hex': hex(px0.x_mask), 'z_hex': hex(px0.z_mask), 'cos': [3, 5], 'sin': [4, 5]},
                {'kind': 'clifford', 'gate': 'CNOT', 'qubits': [0, 1]},
                {'kind': 'depolarizing', 'qubits': [0, 1], 'p': [3, 20]},
            ]
            obs_zz01 = PauliString.from_sparse(4, {0: 'Z', 1: 'Z'})
            res_noisy = eng.solve({
                'schema': math_qsim.PROP_TASK,
                'n_qubits': 4,
                'gates': noisy_gates,
                'observable': [{'x_hex': hex(obs_zz01.x_mask), 'z_hex': hex(obs_zz01.z_mask), 'coeff': [1, 1]}],
                'mode': 'rational',
                'allow_truncation': False,
            }, learn=False)
            self.assertEqual(res_noisy['mathematical_disposition'], 'PROVED')
            self.assertTrue(res_noisy['certificate']['claim']['is_exact'])
            # Dense density matrix check
            psi0 = _dense_run_unitary_circuit(4, noisy_gates[:2])
            dim = 16
            rho = [[psi0[r] * psi0[c].conjugate() for c in range(dim)] for r in range(dim)]
            rho = _dense_apply_depolarizing_dm(rho, 4, 0, 0.15)
            rho = _dense_apply_depolarizing_dm(rho, 4, 1, 0.15)
            # Tr(Z_0 Z_1 rho) = sum_i (-1)^{popcount(3 & i)} rho[i][i]
            true_noisy = sum((-1.0 if ((3 & i).bit_count() & 1) else 1.0) * rho[i][i].real for i in range(dim))
            exact_mid = res_noisy['certificate']['claim']['expectation_midpoint']
            self.assertAlmostEqual(exact_mid[0] / exact_mid[1], true_noisy, places=12)

    def test_04_scale_benchmarks_n32_n51_n100(self):
        with MathEngine() as eng:
            # 4A: n = 32 exact g-sim TFIM (dim = 32 * 63 = 2016)
            ham32 = math_qsim.build_1d_tfim_hamiltonian(32, Fraction(1, 2), Fraction(1, 4))
            obs32 = PauliString.from_sparse(32, {0: 'Z', 1: 'Z'})
            res32 = eng.solve({
                'schema': math_qsim.DLA_TASK,
                'n_qubits': 32,
                'hamiltonian': ham32,
                'observable': [{'x_hex': hex(obs32.x_mask), 'z_hex': hex(obs32.z_mask), 'coeff': [1, 1]}],
                'time': [1, 2],
                'taylor_order': 24,
                'max_dla_dim': 2500,
            }, learn=False)
            self.assertEqual(res32['mathematical_disposition'], 'PROVED')
            self.assertEqual(res32['certificate']['claim']['dla_dimension'], 2016)
            iv32 = res32['certificate']['claim']['evolution']['interval']
            w32 = (iv32['hi'][0] / iv32['hi'][1]) - (iv32['lo'][0] / iv32['lo'][1])
            self.assertLess(w32, 1e-11)

            # 4B: n = 51 and n = 100 Trotter + generator-uncertainty + Rust bit-for-bit parity
            for n, edges in (
                (51, [(i, i + 1) for i in range(50)]),
                (100, math_qsim.grid_edges_2d(10, 10)),
            ):
                ham = math_qsim.build_heisenberg_hamiltonian(
                    n, edges, Fraction(1, 4), Fraction(1, 4), Fraction(1, 4),
                    delta_per_term=Fraction(1, 100000),
                )
                res_t = eng.solve({
                    'schema': math_qsim.TROTTER_TASK,
                    'n_qubits': n,
                    'hamiltonian': ham,
                    'time': [1, 5],
                    'trotter_steps': 40,
                    'order': 2,
                    'obs_l1_norm': [1, 1],
                }, learn=False)
                self.assertEqual(res_t['mathematical_disposition'], 'PROVED')
                self.assertTrue(res_t['proof_authority']['replay_accepted'])
                # Verify Rust exact parity
                if fast_kernel_bridge._DEFAULT_BIN.is_file():
                    rr = fast_kernel_bridge._call_rust({
                        'op': 'qsim_trotter_bounds',
                        'n_qubits': n,
                        'hamiltonian': ham,
                        'time': [1, 5],
                        'trotter_steps': 40,
                        'order': 2,
                    })
                    self.assertEqual(rr['status'], 'OK')
                    b = res_t['certificate']['claim']['bounds']
                    self.assertEqual(rr['alpha1_collected'], b['alpha1_collected'])
                    self.assertEqual(rr['alpha2_term1'], b['alpha2_term1'])
                    self.assertEqual(rr['alpha2_term2'], b['alpha2_term2'])
                    self.assertEqual(rr['eps_trotter_2nd'], b['eps_trotter_2nd'])
                    self.assertEqual(rr['generator_uncertainty_drift'], b['generator_uncertainty_drift'])

            # 4C: n = 100 noisy 2D Kicked Ising backward Heisenberg propagation (tight certified interval!)
            edges100 = math_qsim.grid_edges_2d(10, 10)
            gates100 = math_qsim.build_kicked_ising_circuit(
                100, edges100, layers=3, theta_x=Fraction(1, 5), theta_zz=Fraction(1, 6),
                depolarizing_p=Fraction(3, 50),
            )
            obs_center = PauliString.from_sparse(100, {55: 'Z'})
            res100 = eng.solve({
                'schema': math_qsim.PROP_TASK,
                'n_qubits': 100,
                'gates': gates100,
                'observable': [{'x_hex': hex(obs_center.x_mask), 'z_hex': hex(obs_center.z_mask), 'coeff': [1, 1]}],
                'mode': 'rational',
                'max_weight': 4,
                'allow_truncation': True,
                'adaptive_frame': True,
                'trig_order': 8,
            }, learn=False)
            self.assertEqual(res100['mathematical_disposition'], 'PROVED')
            iv100 = res100['certificate']['claim']['interval']
            w100 = (iv100['hi'][0] / iv100['hi'][1]) - (iv100['lo'][0] / iv100['lo'][1])
            self.assertLess(w100, 0.05)

    def test_05_mandatory_hostile_tamper_controls_and_resource_deferred(self):
        with MathEngine() as eng:
            # Build genuine propagation cert with dropped terms
            edges = [(0, 1), (1, 2), (2, 3)]
            gates = math_qsim.build_kicked_ising_circuit(4, edges, layers=2, theta_x=Fraction(2, 5), theta_zz=Fraction(2, 5))
            obs = PauliString.from_sparse(4, {1: 'Z'})
            prop_out = eng.solve({
                'schema': math_qsim.PROP_TASK,
                'n_qubits': 4,
                'gates': gates,
                'observable': [{'x_hex': hex(obs.x_mask), 'z_hex': hex(obs.z_mask), 'coeff': [1, 1]}],
                'mode': 'rational',
                'max_weight': 2,
                'allow_truncation': True,
                'trig_order': 8,
            }, learn=False)
            self.assertEqual(prop_out['mathematical_disposition'], 'PROVED')
            cert_prop = prop_out['certificate']
            self.assertGreater(cert_prop['claim']['truncation_bound'][0], 0)

            # NEGATIVE CONTROL 1: Flip 1 hex char in SHA-256 -> REJECTED
            bad_sha = copy.deepcopy(cert_prop)
            bad_sha['sha256'] = ('0' if bad_sha['sha256'][0] != '0' else '1') + bad_sha['sha256'][1:]
            r1 = eng.verify(bad_sha)
            self.assertEqual(r1['disposition'], 'REJECTED_INVALID_QSIM_CERTIFICATE')
            self.assertEqual(r1['reason'], 'QSIM_REPLAY_SHA256_MISMATCH')

            # NEGATIVE CONTROL 2: Omit one dropped Pauli term from truncation_bound (rehashed!) -> REJECTED
            bad_trunc = copy.deepcopy(cert_prop)
            tb = Fraction(bad_trunc['claim']['truncation_bound'][0], bad_trunc['claim']['truncation_bound'][1])
            bad_trunc['claim']['truncation_bound'] = rat_to_pair(tb / 2)
            bad_trunc['claim']['total_error_bound'] = rat_to_pair(tb / 2)
            bad_trunc = _rehash_cert(bad_trunc)
            r2 = eng.verify(bad_trunc)
            self.assertEqual(r2['disposition'], 'REJECTED_INVALID_QSIM_CERTIFICATE')
            self.assertEqual(r2['reason'], 'QSIM_REPLAY_TRUNCATION_BOUND_MISMATCH')

            # NEGATIVE CONTROL 3: Fake DLA basis missing one commutator (rehashed!) -> REJECTED
            ham4 = math_qsim.build_1d_tfim_hamiltonian(4, Fraction(1), Fraction(1, 2))
            dla_out = eng.solve({
                'schema': math_qsim.DLA_TASK,
                'n_qubits': 4,
                'hamiltonian': ham4,
            }, learn=False)
            self.assertEqual(dla_out['mathematical_disposition'], 'PROVED')
            bad_dla = copy.deepcopy(dla_out['certificate'])
            # Drop the last derived basis element and shrink dla_dimension
            bad_dla['witness']['basis'].pop()
            bad_dla['witness']['parents'].pop()
            bad_dla['claim']['dla_dimension'] -= 1
            bad_dla = _rehash_cert(bad_dla)
            r3 = eng.verify(bad_dla)
            self.assertEqual(r3['disposition'], 'REJECTED_INVALID_QSIM_CERTIFICATE')
            self.assertIn('MISSING_COMMUTATOR', r3['reason'])

            # NEGATIVE CONTROL 4A: Non-unitary rotation violating c^2 + s^2 = 1 (rehashed!) -> REJECTED
            px0 = PauliString.from_sparse(2, {0: 'X'})
            bad_unitary = eng.solve({
                'schema': math_qsim.PROP_TASK,
                'n_qubits': 2,
                'gates': [{'kind': 'pauli_rot_exact', 'x_hex': hex(px0.x_mask), 'z_hex': hex(px0.z_mask), 'cos': [1, 2], 'sin': [1, 2]}],
                'observable': [{'x_hex': '0x0', 'z_hex': '0x1', 'coeff': [1, 1]}],
            }, learn=False)
            self.assertEqual(bad_unitary['disposition'], 'FAIL_CLOSED')
            # Also forge directly into qsim_replay.verify
            forged_rot = copy.deepcopy(cert_prop)
            forged_rot['claim']['gates'] = [
                {'kind': 'pauli_rot_exact', 'x_hex': '0x1', 'z_hex': '0x0', 'cos': [1, 2], 'sin': [1, 2]}
            ]
            forged_rot = _rehash_cert(forged_rot)
            r4a = eng.verify(forged_rot)
            self.assertEqual(r4a['disposition'], 'REJECTED_INVALID_QSIM_CERTIFICATE')
            self.assertEqual(r4a['reason'], 'QSIM_REPLAY_NONUNITARY_ROTATION_C2_PLUS_S2_NEQ_1')

            # NEGATIVE CONTROL 4B: Non-Hermitian generator coeff (complex / bad rational) -> REJECTED
            forged_nh = copy.deepcopy(dla_out['certificate'])
            forged_nh['claim']['hamiltonian'][0]['coeff'] = [[1, 1], [1, 1]]  # complex i-component!
            forged_nh = _rehash_cert(forged_nh)
            r4b = eng.verify(forged_nh)
            self.assertEqual(r4b['disposition'], 'REJECTED_INVALID_QSIM_CERTIFICATE')
            self.assertIn('NONHERMITIAN', r4b['reason'])

            # NEGATIVE CONTROL 5: Deep noiseless chaotic circuit past max_terms (allow_truncation=False)
            # AND chaotic longitudinal+transverse Ising DLA past max_dla_dim -> RESOURCE_DEFERRED!
            chaotic_gates = math_qsim.build_kicked_ising_circuit(
                8, [(i, i + 1) for i in range(7)], layers=5,
                theta_x=Fraction(3, 7), theta_zz=Fraction(4, 7),
            )
            obs_c = PauliString.from_sparse(8, {3: 'Z'})
            res_def = eng.solve({
                'schema': math_qsim.PROP_TASK,
                'n_qubits': 8,
                'gates': chaotic_gates,
                'observable': [{'x_hex': hex(obs_c.x_mask), 'z_hex': hex(obs_c.z_mask), 'coeff': [1, 1]}],
                'mode': 'rational',
                'allow_truncation': False,
                'max_terms': 64,
            }, learn=False)
            self.assertEqual(res_def['disposition'], 'RESOURCE_DEFERRED')
            self.assertFalse(res_def['proof_authority']['replay_accepted'])

            # Chaotic mixed-field Ising (non-integrable -> exponential DLA) hits RESOURCE_DEFERRED cleanly
            chaotic_ham = math_qsim.build_1d_tfim_hamiltonian(8, Fraction(1), Fraction(1, 2))
            for q in range(8):
                pz = PauliString.from_sparse(8, {q: 'Z'})
                chaotic_ham.append({'x_hex': hex(pz.x_mask), 'z_hex': hex(pz.z_mask), 'coeff': [1, 3]})
            res_dla_def = eng.solve({
                'schema': math_qsim.DLA_TASK,
                'n_qubits': 8,
                'hamiltonian': chaotic_ham,
                'max_dla_dim': 150,
            }, learn=False)
            self.assertEqual(res_dla_def['disposition'], 'RESOURCE_DEFERRED')
            self.assertGreater(res_dla_def['dim_lower_bound'], 150)

    def test_06_lean4_core_export_and_medud14_honesty(self):
        with MathEngine() as eng:
            # Export Pauli commutation cert, Propagation cert, and Trotter cert to Lean 4 Core
            p1 = PauliString.from_sparse(8, {0: 'X', 3: 'Y', 7: 'Z'})
            p2 = PauliString.from_sparse(8, {0: 'Z', 3: 'X', 7: 'Y'})
            pauli_res = eng.solve({
                'schema': math_qsim.PAULI_TASK,
                'op': 'product_and_commutation',
                'n_qubits': 8,
                'p1': p1.to_json(),
                'p2': p2.to_json(),
            }, learn=False)
            trot_res = eng.solve({
                'schema': math_qsim.TROTTER_TASK,
                'n_qubits': 12,
                'hamiltonian': math_qsim.build_1d_tfim_hamiltonian(12, Fraction(1, 2), Fraction(1, 3), delta_j=Fraction(1, 1000)),
                'time': [1, 4],
                'trotter_steps': 10,
                'order': 2,
                'obs_l1_norm': [1, 1],
                'propagation_error': [1, 1000],
                'propagation_midpoint': [9, 10],
            }, learn=False)
            for cert in (pauli_res['certificate'], trot_res['certificate']):
                exp = eng.solve({
                    'schema': lean4_v2_bridge.REQUEST,
                    'native_certificate': cert,
                    'mode': 'execute_kernel',
                    'timeout_seconds': 15,
                }, learn=False)
                self.assertTrue(exp['proof_authority']['native_v0_replayed'])
                src = exp['receipt']['lean_source']
                self.assertNotRegex(src, re.compile(r'\b(sorry|admit|axiom|opaque)\b'))
                self.assertIn('theorem math_engine_v2_theorem', src)
                vrec = lean4_v2_bridge.verify_receipt(exp['receipt'], execute=False)
                self.assertTrue(vrec['native_replay']['independent_replay'])
                if not exp['proof_authority']['lean_kernel_accepted']:
                    # Honest ME-DUD-14 deferral when external Lean binary absent
                    self.assertEqual(exp['kernel']['status'], 'EXTERNAL_CHECKER_UNAVAILABLE')


if __name__ == '__main__':
    unittest.main(verbosity=2)
