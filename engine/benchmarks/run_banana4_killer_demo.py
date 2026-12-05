#!/usr/bin/env python3
"""Math Engine v2.0 Ace-in-the-Hole Killer Benchmark (One Reproducible Command).

End-to-end Grade-C proof-carrying pipeline for the 4-loop (n=5 edges) equal-mass
Calabi-Yau 3-fold banana Feynman integral in D=2:
  1. Pillar A (Rust fast kernel -> Python v0 poly_syzygy_checker):
     Proves exact Sym^5(Bessel) Weyl-algebra annihilation B_5(X, theta_x)(y^5) = 0
     and universal all-k 4th-order Picard-Fuchs recurrence L_5.
  2. Pillar B (Rust fast kernel -> Python v0 dyadic_ball_checker):
     Computes and independently certifies Pi_5(1/30) to >200-bit dyadic precision
     (N=808 Frobenius terms + exact multinomial Cauchy tail bound, zero floats).
  3. Pillar C (Unified Cross-Theory Proof DAG -> Python v0 unified_proof_dag_checker):
     Binds Pillar A (L_5) + Pillar B (Pi_5(1/30)) via PF_TO_PERIOD_BIND and
     transfers to exact real-order theorem 5/4 < Pi_5(1/30) < 13/10 (and > 0)
     via BALL_TO_REAL_INEQ with zero silent coercions.
  4. Pillar D (Live Lean 4.37.0-rc1 Kernel Discharge):
     Exports the exact Sym^5(Bessel) annihilation + universal PF recurrence
     polynomial identities + exact 256-bit dyadic rational endpoint inequalities
     to Lean 4.37.0-rc1, executes with `-DwarningAsError=true`, and audits
     `#print axioms` (standard axioms only, zero `sorry`).
  5. Mandatory Adversarial Tamper Controls (must reject 100%):
     - Mutated B_5 coefficient (rehashed) -> Pillar A v0 rejects
     - 1-ULP over-tightened dyadic bound (rehashed) -> Pillar B v0 rejects
     - Swapped 3-loop L_4 PF operator in DAG (rehashed) -> Pillar C v0 rejects
     - Injected `sorry` / custom axiom -> Pillar D Lean audit rejects
"""
from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import argparse
import copy
import json
import sys
import time

ENGINE_DIR = Path(__file__).resolve().parent.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.native_brain import MathEngine
from math_cipher import fast_kernel_bridge as fkb
from math_cipher import dyadic_ball_checker as dbc
from math_cipher import unified_proof_dag as upd
from math_cipher import lean4_v2_bridge as l4v2
import math_lean_bridge


def _rehash(cert):
    c = copy.deepcopy(cert)
    c['sha256'] = fkb._digest({k: v for k, v in c.items() if k != 'sha256'})
    return c


def run_benchmark(*, verify_lean: bool = True, run_tamper_controls: bool = True) -> dict:
    t_start = time.perf_counter()
    report = {'benchmark': 'MATH_ENGINE_V2_BANANA4_KILLER_DEMO', 'stages': {}, 'tamper_controls': {}}

    with MathEngine() as eng:
        # 1. Pillar A: 4-loop (n=5) equal-mass banana Sym^5(Bessel) Picard-Fuchs proof
        t0 = time.perf_counter()
        pf_res = eng.solve(
            {'schema': fkb.POLY_TASK, 'op': 'bessel_sym_power_pf', 'edge_count': 5},
            learn=False,
        )
        t1 = time.perf_counter()
        assert pf_res['mathematical_disposition'] == 'PROVED', pf_res
        pf_cert = pf_res['certificate']
        report['stages']['pillar_a_pf'] = {
            'grade': 'C',
            'disposition': pf_res['mathematical_disposition'],
            'loop_order': pf_res['replay']['loop_order'],
            'bessel_ode_order': pf_res['replay']['bessel_ode_order'],
            'recurrence_order': pf_res['replay']['recurrence_order'],
            'universal_all_k_ge_0': True,
            'elapsed_ms': round(1000 * (t1 - t0), 2),
            'certificate_sha256': pf_cert['sha256'],
        }

        # 2. Pillar B: 256-bit dyadic ball period enclosure Pi_5(1/30)
        t0 = time.perf_counter()
        per_res = eng.solve(
            {
                'schema': fkb.BALL_TASK,
                'op': 'banana_period_enclosure',
                'edge_count': 5,
                't': [1, 30],
                'precision_bits': 256,
                'target_error_bits': 210,
            },
            learn=False,
        )
        t1 = time.perf_counter()
        assert per_res['mathematical_disposition'] == 'PROVED', per_res
        per_cert = per_res['certificate']
        lo_f = dbc._dyadic_to_fraction(per_cert['claim']['lower'])
        hi_f = dbc._dyadic_to_fraction(per_cert['claim']['upper'])
        width_f = hi_f - lo_f
        assert width_f < Fraction(1, 1 << 200)
        report['stages']['pillar_b_period'] = {
            'grade': 'C',
            'disposition': per_res['mathematical_disposition'],
            't': '1/30',
            'truncation_N': per_res['replay']['truncation_N'],
            'precision_bits': per_res['replay']['precision_bits'],
            'width_lt_2_minus_200': True,
            'decimal_preview': f'{float(lo_f):.15f}',
            'elapsed_ms': round(1000 * (t1 - t0), 2),
            'certificate_sha256': per_cert['sha256'],
        }

        # 3. Pillar C: Unified Cross-Theory Proof DAG binding L_5 + Pi_5(1/30) -> R inequality
        t0 = time.perf_counter()
        dag_res = eng.solve(
            {
                'schema': upd.TASK,
                'nodes': [
                    {'rule': 'LEAF_PILLAR_A_POLY', 'certificate': pf_cert},
                    {'rule': 'LEAF_PILLAR_B_BALL', 'certificate': per_cert},
                    {'rule': 'PF_TO_PERIOD_BIND', 'pf_node': 0, 'period_node': 1},
                    {
                        'rule': 'BALL_TO_REAL_INEQ',
                        'source_node': 2,
                        'lower_bound': [5, 4],    # 1.25 < Pi_5(1/30)
                        'upper_bound': [13, 10],  # Pi_5(1/30) < 1.30
                        'strict': True,
                    },
                ],
                'root': 3,
            },
            learn=False,
        )
        t1 = time.perf_counter()
        assert dag_res['mathematical_disposition'] == 'PROVED', dag_res
        dag_cert = dag_res['certificate']
        report['stages']['pillar_c_dag'] = {
            'grade': 'C',
            'disposition': dag_res['mathematical_disposition'],
            'checked_nodes': dag_res['replay']['checked_nodes'],
            'theories_composed': dag_res['replay']['theories_composed'],
            'real_order_bound': '5/4 < Pi_5(1/30) < 13/10 (strict, certified positive & nonzero)',
            'zero_silent_coercions': dag_res['replay']['zero_silent_coercions'],
            'elapsed_ms': round(1000 * (t1 - t0), 2),
            'certificate_sha256': dag_cert['sha256'],
        }

        # 4. Pillar D: Live Lean 4.37.0-rc1 Kernel Discharge
        t0 = time.perf_counter()
        lean_res = eng.solve(
            {
                'schema': l4v2.REQUEST,
                'native_certificate': dag_cert,
                'mode': 'execute_kernel' if verify_lean else 'source_only',
                'timeout_seconds': 60,
            },
            learn=False,
        )
        t1 = time.perf_counter()
        kernel = lean_res['kernel']
        if verify_lean:
            assert lean_res['mathematical_disposition'] == 'PROVED', lean_res
            assert kernel['lean_kernel_accepted'] is True, kernel
            assert kernel['zero_sorry'] is True, kernel
            assert kernel['standard_axioms_only'] is True, kernel
        report['stages']['pillar_d_lean4'] = {
            'grade': 'C' if kernel.get('lean_kernel_accepted') else 'O',
            'disposition': lean_res['mathematical_disposition'],
            'status': kernel['status'],
            'lean_version': kernel.get('lean_version'),
            'verified_axioms': kernel.get('verified_axioms'),
            'zero_sorry': kernel.get('zero_sorry', False),
            'elapsed_ms': round(1000 * (t1 - t0), 2),
            'receipt_sha256': lean_res['receipt']['sha256'],
        }

        # 5. Mandatory Negative Tamper Controls (must reject 100%)
        if run_tamper_controls:
            # T1: Mutate B_5 coefficient + rehash
            bad_pf = copy.deepcopy(pf_cert)
            bad_pf['witness']['bessel_operator_B'][0][1] = [-321, 1]
            r1 = eng.verify(_rehash(bad_pf))
            assert r1['disposition'] == 'REJECTED_INVALID_POLY_CERTIFICATE'

            # T2: Tighten dyadic upper bound by 1 ULP (2^-256) + rehash
            bad_per = copy.deepcopy(per_cert)
            bad_per['claim']['upper']['m'] -= 1
            r2 = eng.verify(_rehash(bad_per))
            assert r2['disposition'] == 'REJECTED_INVALID_BALL_CERTIFICATE'

            # T3: Swap L_5 for 3-loop L_4 in DAG binding + rehash
            pf4 = eng.solve(
                {'schema': fkb.POLY_TASK, 'op': 'bessel_sym_power_pf', 'edge_count': 4},
                learn=False,
            )['certificate']
            bad_dag = copy.deepcopy(dag_cert)
            bad_dag['nodes'][0]['certificate'] = pf4
            r3 = eng.verify(_rehash(bad_dag))
            assert r3['disposition'] == 'REJECTED_INVALID_V2_PROOF_DAG'
            assert r3['reason'] == 'DAG_OPERATOR_BINDING_MISMATCH'

            # T4: Inject sorry / custom axiom into Lean 4 bridge
            r4_sorry = l4v2.execute_lean4_core(
                'theorem math_engine_v2_theorem : True := by sorry\n', 5
            )
            assert r4_sorry['lean_kernel_accepted'] is False
            ok_ax, _, r4_ax = math_lean_bridge.audit_lean_axioms(
                "'math_engine_v2_theorem' depends on axioms: [propext, custom_fake_ax]\n",
                'math_engine_v2_theorem',
            )
            assert ok_ax is False

            report['tamper_controls'] = {
                't1_pf_cofactor_tamper': r1['reason'],
                't2_ball_1ulp_tamper': r2['reason'],
                't3_dag_operator_swap': r3['reason'],
                't4_lean_sorry_rejected': r4_sorry['reason'],
                't5_lean_custom_axiom_rejected': r4_ax,
                'all_tamper_controls_rejected': True,
            }

    report['total_elapsed_ms'] = round(1000 * (time.perf_counter() - t_start), 2)
    report['overall_status'] = 'ALL_PILLARS_GRADE_C_VERIFIED' if (
        report['stages']['pillar_d_lean4']['grade'] == 'C'
    ) else 'NATIVE_GRADE_C_LEAN_PENDING'
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description='Math Engine v2.0 4-Loop Banana Killer Benchmark')
    parser.add_argument('--verify-lean', action='store_true', default=True)
    parser.add_argument('--no-lean', dest='verify_lean', action='store_false')
    parser.add_argument('--run-tamper-controls', action='store_true', default=True)
    args = parser.parse_args()
    out = run_benchmark(
        verify_lean=args.verify_lean,
        run_tamper_controls=args.run_tamper_controls,
    )
    print(json.dumps(out, indent=2, sort_keys=True))
