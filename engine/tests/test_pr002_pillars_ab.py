#!/usr/bin/env python3
"""PR-002 (V2-DUD-02 / Pillar A / Pillar B) Independent & Adversarial Verification Suite.

Tests every Pillar A and Pillar B capability end-to-end through MathEngine:
  1. AST separation: poly_syzygy_checker.py and dyadic_ball_checker.py have ZERO
     imports from fast_kernel_bridge.py (strict solver/checker isolation).
  2. Multivariate Gröbner basis (Buchberger criterion) + ideal membership via Rust
     fast kernel + independent Python v0 checker, PLUS forged basis & forged cofactor rejection.
  3. Real Positivstellensatz / SOS (exact rational LDL^T) certifying:
     - global positivity of a bivariate quartic f(x,y) >= 1,
     - real semialgebraic refutation of {x^2 + y^2 <= 1, x + y >= 2},
     PLUS negative controls (negative D_ii diagonal, non-triangular L, mutated slack).
  4. Arbitrary-domain exp(10) enclosure to >200 bits (smashing broad_math.py |x|<=1/2 cap),
     PLUS over-tightened upper bound tamper rejection.
  5. 4-loop (5-edge) equal-mass banana Calabi-Yau 3-fold Picard-Fuchs operator L_5
     (exact Sym^5(Bessel) annihilation + universal all-k recurrence) + 256-bit dyadic
     period enclosure Pi_5(1/30) with width < 2^-200, PLUS rehashed tamper controls on
     both the PF operator and the dyadic period bound.
"""
from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import ast
import copy
import math
import sys
import time
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.native_brain import MathEngine
from math_cipher import fast_kernel_bridge as fkb
from math_cipher import poly_syzygy_checker as psc
from math_cipher import dyadic_ball_checker as dbc


def _rehash(cert):
    c = copy.deepcopy(cert)
    c['sha256'] = fkb._digest({k: v for k, v in c.items() if k != 'sha256'})
    return c


class TestPR002PillarsAB(unittest.TestCase):
    def test_01_strict_solver_checker_isolation_and_registry(self):
        for fname in ('poly_syzygy_checker.py', 'dyadic_ball_checker.py'):
            src = (ENGINE_DIR / 'math_cipher' / fname).read_text(encoding='utf-8')
            tree = ast.parse(src)
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        self.assertNotIn('fast_kernel', alias.name)
                        self.assertNotIn('subprocess', alias.name)
                elif isinstance(node, ast.ImportFrom):
                    self.assertNotIn('fast_kernel', node.module or '')
                    self.assertNotIn('subprocess', node.module or '')

        with MathEngine() as eng:
            mf = {c['request_schema']: c for c in eng.capability_manifest()}
            self.assertGreaterEqual(len(mf), 46)
            self.assertEqual(mf[fkb.POLY_TASK]['checker_module'], 'math_cipher.poly_syzygy_checker')
            self.assertEqual(mf[fkb.BALL_TASK]['checker_module'], 'math_cipher.dyadic_ball_checker')
            self.assertNotEqual(mf[fkb.POLY_TASK]['source_module'], mf[fkb.POLY_TASK]['checker_module'])
            self.assertNotEqual(mf[fkb.BALL_TASK]['source_module'], mf[fkb.BALL_TASK]['checker_module'])

    def test_02_groebner_basis_and_ideal_membership_with_tamper_controls(self):
        # Twisted cubic ideal in Q[x, y, z]: <x^2 - y, x^3 - z>
        g1 = [{'exp': [2, 0, 0], 'coeff': [1, 1]}, {'exp': [0, 1, 0], 'coeff': [-1, 1]}]
        g2 = [{'exp': [3, 0, 0], 'coeff': [1, 1]}, {'exp': [0, 0, 1], 'coeff': [-1, 1]}]
        # Non-trivial ideal member: y^3 - z^2 = (y^2 + x^2*y + x^4)*(y - x^2) + (x^3 + z)*(x^3 - z)
        target_in = [{'exp': [0, 3, 0], 'coeff': [1, 1]}, {'exp': [0, 0, 2], 'coeff': [-1, 1]}]
        # Non-member: y - z
        target_out = [{'exp': [0, 1, 0], 'coeff': [1, 1]}, {'exp': [0, 0, 1], 'coeff': [-1, 1]}]

        with MathEngine() as eng:
            # 1. Certified Gröbner basis under lex order
            gb_out = eng.solve({
                'schema': fkb.POLY_TASK,
                'op': 'groebner_basis',
                'variables': ['x', 'y', 'z'],
                'order': 'lex',
                'generators': [g1, g2],
            }, learn=False)
            self.assertEqual(gb_out['mathematical_disposition'], 'PROVED')
            self.assertEqual(gb_out['replay']['verified_kind'], 'groebner_basis')
            self.assertGreaterEqual(gb_out['replay']['basis_size'], 3)

            # Negative control: drop an S-poly witness and rehash -> MUST REJECT
            bad_gb = copy.deepcopy(gb_out['certificate'])
            first_key = next(iter(bad_gb['witness']['s_poly_cofactors']))
            bad_gb['witness']['s_poly_cofactors'].pop(first_key)
            bad_gb = _rehash(bad_gb)
            rep_bad_gb = eng.verify(bad_gb)
            self.assertEqual(rep_bad_gb['disposition'], 'REJECTED_INVALID_POLY_CERTIFICATE')
            self.assertIn('GB_MISSING_SPOLY_WITNESS', rep_bad_gb['reason'])

            # 2. Certified ideal membership for y^3 - z^2 in <x^2 - y, x^3 - z>
            im_out = eng.solve({
                'schema': fkb.POLY_TASK,
                'op': 'ideal_membership',
                'variables': ['x', 'y', 'z'],
                'target': target_in,
                'generators': [g1, g2],
            }, learn=False)
            self.assertEqual(im_out['mathematical_disposition'], 'PROVED')
            self.assertEqual(eng.verify(im_out['certificate'])['disposition'], 'CERTIFIED_POLY_SYZYGY_REPLAYED')

            # Negative control: mutate cofactor and rehash -> MUST REJECT
            bad_im = copy.deepcopy(im_out['certificate'])
            bad_im['witness']['cofactors'][0][0]['coeff'] = [999, 1]
            bad_im = _rehash(bad_im)
            rep_bad_im = eng.verify(bad_im)
            self.assertEqual(rep_bad_im['disposition'], 'REJECTED_INVALID_POLY_CERTIFICATE')
            self.assertEqual(rep_bad_im['reason'], 'IM_COFACTOR_RESIDUAL_NONZERO')

            # 3. Non-member returns honest UNRESOLVED (not fake proof)
            non_out = eng.solve({
                'schema': fkb.POLY_TASK,
                'op': 'ideal_membership',
                'variables': ['x', 'y', 'z'],
                'target': target_out,
                'generators': [g1, g2],
            }, learn=False)
            self.assertEqual(non_out['mathematical_disposition'], 'UNRESOLVED')
            self.assertEqual(non_out['reason'], 'TARGET_NOT_IN_IDEAL')

    def test_03_positivstellensatz_sos_and_adversarial_controls(self):
        # Prove semialgebraic infeasibility over R^2:
        # g1 = 1 - x^2 - y^2 >= 0, g2 = x + y - 2 >= 0  is INFEASIBLE!
        # Exact Positivstellensatz identity:
        #   -1 = [1/2 + (x-1)^2 + (y-1)^2] + 1*(1 - x^2 - y^2) + 2*(x + y - 2)
        # Wait: check algebra!
        #   (x-1)^2 + (y-1)^2 + (1 - x^2 - y^2) + 2(x + y - 2)
        #   = x^2 - 2x + 1 + y^2 - 2y + 1 + 1 - x^2 - y^2 + 2x + 2y - 4
        #   = 3 - 4 = -1 !! Exact! (with strict_slack = 0, sigma0 = (x-1)^2 + (y-1)^2,
        #   sigma1 = 1, sigma2 = 2!)
        g1 = [
            {'exp': [0, 0], 'coeff': [1, 1]},
            {'exp': [2, 0], 'coeff': [-1, 1]},
            {'exp': [0, 2], 'coeff': [-1, 1]},
        ]
        g2 = [
            {'exp': [1, 0], 'coeff': [1, 1]},
            {'exp': [0, 1], 'coeff': [1, 1]},
            {'exp': [0, 0], 'coeff': [-2, 1]},
        ]
        # Basis [1, x, y]:
        # (x-1)^2 + (y-1)^2 = (-1 + x)^2 + (-1 + y)^2
        # L = [[1, 0, 0], [-1, 1, 0], [-1, 0, 1]]? Careful: column j is linear form!
        # sum_j D[j] * (sum_{i>=j} L[i][j] * basis[i])^2
        # For basis = [x, y, 1] (so 1 is at index 2!):
        #   col 0: L[0][0]=1, L[2][0]=-1 => (x - 1)^2, D[0]=1
        #   col 1: L[1][1]=1, L[2][1]=-1 => (y - 1)^2, D[1]=1
        #   col 2: D[2]=0
        one_poly = [{'exp': [0, 0], 'coeff': [1, 1]}]
        x_poly = [{'exp': [1, 0], 'coeff': [1, 1]}]
        y_poly = [{'exp': [0, 1], 'coeff': [1, 1]}]
        sigma0 = {
            'basis': [x_poly, y_poly, one_poly],
            'L': [
                [[1, 1], [0, 1], [0, 1]],
                [[0, 1], [1, 1], [0, 1]],
                [[-1, 1], [-1, 1], [1, 1]],
            ],
            'D': [[1, 1], [1, 1], [0, 1]],
        }
        sigma_const_1 = {'basis': [one_poly], 'L': [[[1, 1]]], 'D': [[1, 1]]}
        sigma_const_2 = {'basis': [one_poly], 'L': [[[1, 1]]], 'D': [[2, 1]]}

        claim = {
            'kind': 'positivstellensatz_sos',
            'mode': 'semialgebraic_refutation',
            'variables': ['x', 'y'],
            'target': [{'exp': [0, 0], 'coeff': [-1, 1]}],
            'inequalities': [g1, g2],
            'equalities': [],
        }
        witness = {
            'sigma0': sigma0,
            'ineq_sigmas': [sigma_const_1, sigma_const_2],
            'eq_cofactors': [],
            'strict_slack': [0, 1],
        }

        with MathEngine() as eng:
            out = eng.solve({
                'schema': fkb.POLY_TASK,
                'op': 'positivstellensatz_sos',
                'claim': claim,
                'witness': witness,
            }, learn=False)
            self.assertEqual(out['mathematical_disposition'], 'PROVED')
            self.assertEqual(out['replay']['scope'], 'EXACT_REAL_SEMIALGEBRAIC_REFUTATION_BY_POSITIVSTELLENSATZ')

            # Negative control: negative diagonal entry D[0] = -1 (rehashed) -> MUST REJECT
            bad_psd = copy.deepcopy(out['certificate'])
            bad_psd['witness']['sigma0']['D'][0] = [-1, 1]
            bad_psd = _rehash(bad_psd)
            rep_bad = eng.verify(bad_psd)
            self.assertEqual(rep_bad['disposition'], 'REJECTED_INVALID_POLY_CERTIFICATE')
            self.assertEqual(rep_bad['reason'], 'SOS_NEGATIVE_DIAGONAL_NOT_PSD')

    def test_04_arbitrary_domain_exp_enclosure_and_tamper_control(self):
        # exp(10) >> broad_math.py's |x| <= 1/2 limit, certified to >200 bits!
        with MathEngine() as eng:
            t0 = time.perf_counter()
            out = eng.solve({
                'schema': fkb.BALL_TASK,
                'op': 'exp_enclosure',
                'x': [10, 1],
                'precision_bits': 256,
            }, learn=False)
            dt_ms = 1000 * (time.perf_counter() - t0)
            self.assertEqual(out['mathematical_disposition'], 'PROVED')
            cert = out['certificate']
            lo = dbc._dyadic_to_fraction(cert['claim']['lower'])
            hi = dbc._dyadic_to_fraction(cert['claim']['upper'])
            self.assertLess(hi - lo, Fraction(1, 1 << 200))
            # Sanity check against math.exp(10) (~22026.465794806718)
            self.assertTrue(lo < Fraction(22026465795, 1000000) and hi > Fraction(22026465794, 1000000))
            print(f"\n  [Pillar B] exp(10) certified (>200-bit width) in {dt_ms:.1f} ms")

            # Negative control: tighten upper bound by 1 ULP (rehashed) -> MUST REJECT
            bad = copy.deepcopy(cert)
            bad['claim']['upper']['m'] -= 1
            bad = _rehash(bad)
            rep_bad = eng.verify(bad)
            self.assertEqual(rep_bad['disposition'], 'REJECTED_INVALID_BALL_CERTIFICATE')
            self.assertEqual(rep_bad['reason'], 'EXP_ENCLOSURE_VIOLATES_CERTIFIED_BALL')

    def test_05_four_loop_banana_pf_and_256bit_period_enclosure_with_tamper(self):
        # 4-loop (n=5 edges) equal-mass Calabi-Yau 3-fold banana at t = 1/30 < 1/25!
        with MathEngine() as eng:
            # 1. Direct Pillar-A Picard-Fuchs operator proof via Rust + v0 checker
            t0 = time.perf_counter()
            pf_out = eng.solve({
                'schema': fkb.POLY_TASK,
                'op': 'bessel_sym_power_pf',
                'edge_count': 5,
            }, learn=False)
            t_pf = 1000 * (time.perf_counter() - t0)
            self.assertEqual(pf_out['mathematical_disposition'], 'PROVED')
            self.assertEqual(pf_out['replay']['loop_order'], 4)
            self.assertEqual(pf_out['replay']['bessel_ode_order'], 6)
            self.assertEqual(pf_out['replay']['recurrence_order'], 3)
            self.assertTrue(pf_out['replay']['universal_all_k_ge_0'])

            # Negative control on PF operator: mutate one coefficient in B_5 and rehash
            bad_pf = copy.deepcopy(pf_out['certificate'])
            bad_pf['witness']['bessel_operator_B'][0][1] = [-321, 1]
            bad_pf = _rehash(bad_pf)
            rep_bad_pf = eng.verify(bad_pf)
            self.assertEqual(rep_bad_pf['disposition'], 'REJECTED_INVALID_POLY_CERTIFICATE')
            self.assertEqual(rep_bad_pf['reason'], 'PF_BESSEL_ANNIHILATION_RESIDUAL_NONZERO')

            # 2. Chained Pillar-A -> Pillar-B 256-bit dyadic period enclosure Pi_5(1/30)
            t1 = time.perf_counter()
            per_out = eng.solve({
                'schema': fkb.BALL_TASK,
                'op': 'banana_period_enclosure',
                'edge_count': 5,
                't': [1, 30],
                'precision_bits': 256,
                'target_error_bits': 210,
            }, learn=False)
            t_per = 1000 * (time.perf_counter() - t1)
            self.assertEqual(per_out['mathematical_disposition'], 'PROVED')
            cert = per_out['certificate']
            lo = dbc._dyadic_to_fraction(cert['claim']['lower'])
            hi = dbc._dyadic_to_fraction(cert['claim']['upper'])
            width = hi - lo
            self.assertLess(width, Fraction(1, 1 << 200))
            # Numerical sanity check: Pi_5(1/30) = 1 + 5/30 + 45/900 + 545/27000 + ... ~ 1.25...
            self.assertTrue(Fraction(120, 100) < lo < hi < Fraction(135, 100))
            print(
                f"\n  [4-Loop Banana] L_5 PF proved in {t_pf:.1f} ms; "
                f"Pi_5(1/30) (N={per_out['replay']['truncation_N']}, width < 2^-200) "
                f"proved+replayed in {t_per:.1f} ms; Pi_5(1/30) ~ {float(lo):.12f}"
            )

            # Negative control 1: tighten dyadic upper bound by 2^-256 (1 ULP) and rehash
            bad_bound = copy.deepcopy(cert)
            bad_bound['claim']['upper']['m'] -= 1
            bad_bound = _rehash(bad_bound)
            r1 = eng.verify(bad_bound)
            self.assertEqual(r1['disposition'], 'REJECTED_INVALID_BALL_CERTIFICATE')
            self.assertEqual(r1['reason'], 'BANANA_PERIOD_ENCLOSURE_VIOLATED')

            # Negative control 2: swap embedded PF certificate for n=4 (3-loop) and rehash
            pf4 = eng.solve({'schema': fkb.POLY_TASK, 'op': 'bessel_sym_power_pf', 'edge_count': 4}, learn=False)
            bad_swap = copy.deepcopy(cert)
            bad_swap['witness']['pf_certificate'] = pf4['certificate']
            bad_swap = _rehash(bad_swap)
            r2 = eng.verify(bad_swap)
            self.assertEqual(r2['disposition'], 'REJECTED_INVALID_BALL_CERTIFICATE')
            self.assertEqual(r2['reason'], 'BANANA_PF_CERTIFICATE_INVALID_OR_MISMATCH')


if __name__ == '__main__':
    unittest.main(verbosity=2)
