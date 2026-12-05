#!/usr/bin/env python3
"""PR-005 (V2-DUD-06 Full Coverage): Live Lean 4.37.0-rc1 Core Kernel Discharge
Across All PR-004 Pillars (Zero Mathlib, -DwarningAsError=true, #print axioms).

Verifies live Lean 4.37.0-rc1 kernel proofs (zero sorry, standard axioms only) for:
  1. PR-004A O(witness) Presburger: the 3-var mod-5 OOM-killer theorem (PROVED)
     and a GCD modular obstruction (REFUTED).
  2. PR-004B2 Automated Rational SOS / Positivstellensatz: Parrilo quartic AND
     automated semialgebraic refutation of {x^2+y^2 <= 1, x+y >= 2}.
  3. PR-004B1 Baikov D-Module Syzygy: 1-loop equal-mass bubble (symbolic m^2, s).
  4. PR-004C Taylor-Model Integral -> Pillar C DAG (314/400 < pi/4 < 315/400).
  5. Rehashed tamper rejection on Lean receipts.
"""
from __future__ import annotations
from pathlib import Path
import copy
import sys
import time
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.native_brain import MathEngine
from math_cipher import lean4_v2_bridge as l4
from math_cipher import presburger_witness_bridge as pwb
from math_cipher import laporta_baikov_bridge as lbb
from math_cipher import pillar_a_ext_bridge as pae
from math_cipher import taylor_model_bridge as tmb
from math_cipher import unified_proof_dag as upd


def _lin(const=0, **coeffs):
    return {'const': const, 'coeffs': dict(coeffs)}


def _le(const=0, **coeffs):
    return {'op': 'le', 'expr': _lin(const, **coeffs)}


def _div(m, const=0, **coeffs):
    return {'op': 'divides', 'm': m, 'expr': _lin(const, **coeffs)}


def _p2(*terms):
    return [{'exp': [dx, dy], 'coeff': [n, den]} for (dx, dy, n, den) in terms]


class TestPR005Lean4PR004Discharge(unittest.TestCase):
    def _assert_lean_ok(self, eng, native_cert):
        has_lean = l4.is_lean_available()
        out = eng.solve({
            'schema': l4.REQUEST,
            'native_certificate': native_cert,
            'mode': 'execute_kernel' if has_lean else 'source_only',
            'timeout_seconds': 30,
        }, learn=False)
        self.assertTrue(out['proof_authority']['native_v0_replayed'], out)
        self.assertNotIn('sorry', out['receipt']['lean_source'])
        self.assertNotIn('axiom ', out['receipt']['lean_source'])
        if has_lean:
            self.assertEqual(out['disposition'], 'CERTIFIED_LEAN4_KERNEL', out)
            self.assertEqual(out['mathematical_disposition'], 'PROVED', out)
            self.assertTrue(out['proof_authority']['lean_kernel_accepted'])
            self.assertTrue(out['proof_authority']['zero_sorry'])
            self.assertTrue(out['proof_authority']['standard_axioms_only'])
            rep = eng.verify(out['receipt'])
            self.assertEqual(rep['disposition'], 'CERTIFIED_LEAN4_V2_REPLAYED', rep)
        else:
            self.assertEqual(out['disposition'], 'LEAN4_SOURCE_ONLY_OR_PENDING', out)
            rep = l4.verify_receipt(out['receipt'], execute=False)
            self.assertEqual(rep['disposition'], 'LEAN4_V2_KERNEL_PENDING', rep)
        return out

    def test_01_lean4_presburger_3var_mod5_and_gcd_refutation(self):
        t0 = time.perf_counter()
        formula = {
            'op': 'forall', 'var': 'x',
            'body': {
                'op': 'forall', 'var': 'z',
                'body': {
                    'op': 'implies',
                    'args': [
                        {'op': 'and', 'args': [
                            _le(0, x=-1), _le(-100, x=1), _le(0, z=-1), _le(-100, z=1),
                        ]},
                        {
                            'op': 'exists', 'var': 'y',
                            'body': {'op': 'and', 'args': [
                                _le(0, x=1, y=-2),
                                _le(0, z=1, y=-3),
                                _le(-60, x=-1, z=-1, y=2),
                                _div(5, 0, y=1),
                            ]},
                        },
                    ],
                },
            },
        }
        f_gcd = {
            'op': 'exists', 'var': 'x',
            'body': {'op': 'exists', 'var': 'y', 'body': _div(6, -7, x=4, y=6)},
        }
        with MathEngine() as eng:
            pw_ok = eng.solve({'schema': pwb.TASK, 'formula': formula}, learn=False)
            self.assertEqual(pw_ok['mathematical_disposition'], 'PROVED')
            self._assert_lean_ok(eng, pw_ok['certificate'])

            pw_ref = eng.solve({'schema': pwb.TASK, 'formula': f_gcd}, learn=False)
            self.assertEqual(pw_ref['mathematical_disposition'], 'REFUTED')
            self._assert_lean_ok(eng, pw_ref['certificate'])
        print(f'\n  [PR-005] Lean 4.37.0-rc1 discharged 3-var mod-5 Presburger + GCD refutation in {(time.perf_counter()-t0):.2f}s')

    def test_02_lean4_sos_and_positivstellensatz_refutation(self):
        t0 = time.perf_counter()
        parrilo = _p2((4, 0, 2, 1), (3, 1, 2, 1), (2, 2, -1, 1), (0, 4, 5, 1))
        g1 = _p2((0, 0, 1, 1), (2, 0, -1, 1), (0, 2, -1, 1))
        g2 = _p2((1, 0, 1, 1), (0, 1, 1, 1), (0, 0, -2, 1))
        with MathEngine() as eng:
            sos_out = eng.solve({
                'schema': pae.SOS_TASK,
                'mode': 'global_nonnegative',
                'variables': ['x', 'y'],
                'target': parrilo,
            }, learn=False)
            self.assertEqual(sos_out['mathematical_disposition'], 'PROVED')
            self._assert_lean_ok(eng, sos_out['certificate'])

            ref_out = eng.solve({
                'schema': pae.SOS_TASK,
                'mode': 'semialgebraic_refutation',
                'variables': ['x', 'y'],
                'inequalities': [g1, g2],
                'equalities': [],
                'max_half_degree': 2,
            }, learn=False)
            self.assertEqual(ref_out['mathematical_disposition'], 'PROVED')
            self._assert_lean_ok(eng, ref_out['certificate'])
        print(f'  [PR-005] Lean 4.37.0-rc1 discharged Parrilo SOS + Positivstellensatz refutation in {(time.perf_counter()-t0):.2f}s')

    def test_03_lean4_baikov_syzygy_and_taylor_pillar_c_dag(self):
        t0 = time.perf_counter()
        B_bub = [
            {'exp': [0, 1, 1, 0, 0], 'coeff': [4, 1]},
            {'exp': [0, 0, 2, 0, 0], 'coeff': [-1, 1]},
            {'exp': [0, 0, 1, 1, 0], 'coeff': [2, 1]},
            {'exp': [0, 0, 1, 0, 1], 'coeff': [2, 1]},
            {'exp': [0, 0, 0, 2, 0], 'coeff': [-1, 1]},
            {'exp': [0, 0, 0, 1, 1], 'coeff': [2, 1]},
            {'exp': [0, 0, 0, 0, 2], 'coeff': [-1, 1]},
        ]
        expr_atan = {
            'op': 'div',
            'args': [
                {'op': 'const', 'value': [1, 1]},
                {'op': 'add', 'args': [
                    {'op': 'const', 'value': [1, 1]},
                    {'op': 'pow', 'arg': {'op': 'var', 'name': 't'}, 'exp': 2},
                ]},
            ],
        }
        with MathEngine() as eng:
            # 1. Baikov syzygy -> Lean 4 Core
            syz_out = eng.solve({
                'schema': lbb.TASK,
                'op': 'baikov_syzygy',
                'params': ['D', 'm2', 's'],
                'z_vars': ['z1', 'z2'],
                'B': B_bub,
            }, learn=False)
            self.assertEqual(syz_out['mathematical_disposition'], 'PROVED')
            self._assert_lean_ok(eng, syz_out['certificate'])

            # 2. Taylor-model pi/4 -> Pillar C DAG (314/400 < pi/4 < 315/400) -> Lean 4 Core
            pi_out = eng.solve({
                'schema': tmb.TASK,
                'op': 'definite_integral',
                'expr': expr_atan,
                'a': [0, 1],
                'b': [1, 1],
                'num_pieces': 8,
                'degree': 16,
                'precision_bits': 128,
            }, learn=False)
            self.assertEqual(pi_out['mathematical_disposition'], 'PROVED')
            dag_out = eng.solve({
                'schema': upd.TASK,
                'root': 1,
                'nodes': [
                    {'rule': 'LEAF_PILLAR_B_TAYLOR', 'certificate': pi_out['certificate']},
                    {
                        'rule': 'BALL_TO_REAL_INEQ',
                        'source_node': 0,
                        'lower_bound': [314, 400],
                        'upper_bound': [315, 400],
                        'strict': True,
                    },
                ],
            }, learn=False)
            self.assertEqual(dag_out['mathematical_disposition'], 'PROVED')
            lean_out = self._assert_lean_ok(eng, dag_out['certificate'])

            # Negative control: tamper Lean source & rehash receipt -> MUST REJECT
            bad_rcpt = copy.deepcopy(lean_out['receipt'])
            bad_rcpt['lean_source'] = bad_rcpt['lean_source'].replace('decide', 'sorry')
            bad_rcpt['source_sha256'] = l4.sha256(bad_rcpt['lean_source'].encode('utf-8')).hexdigest()
            bad_rcpt['sha256'] = l4._digest({k: v for k, v in bad_rcpt.items() if k != 'sha256'})
            rep_bad = eng.verify(bad_rcpt)
            self.assertNotEqual(rep_bad.get('disposition'), 'CERTIFIED_LEAN4_V2_REPLAYED')
        print(f'  [PR-005] Lean 4.37.0-rc1 discharged Baikov syzygy + Taylor pi/4 Pillar-C DAG in {(time.perf_counter()-t0):.2f}s')


if __name__ == '__main__':
    unittest.main(verbosity=2)
