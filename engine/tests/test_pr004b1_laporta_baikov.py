#!/usr/bin/env python3
"""PR-004B1 (V2-DUD-03 Part 1): Certified Baikov D-Module Syzygy & Multi-Scale
Laporta IBP Reduction Verification Suite.

Tests:
  1. Strict AST isolation: laporta_baikov_checker.py has ZERO imports from
     producers, bridges, fast_kernel, or subprocess.
  2. 1-loop massive tadpole (symbolic D and m^2): certified Baikov syzygy and
     exact IBP reduction of I(2)..I(6) to master I(1), verified against closed-form
     textbook formula.
  3. 1-loop equal-mass bubble (symbolic D, m^2, and s): automatic Baikov syzygy
     discovery + checked z1<->z2 symmetry + exact Laporta reduction of I(2,1),
     I(2,2), I(3,1) to masters {I(1,1), I(1,0)} (and symmetry-free 3-master
     reduction), cross-checked against textbook formula.
  4. 5 rehashed adversarial negative controls (100% fail-closed rejection).
"""
from __future__ import annotations
from fractions import Fraction
from pathlib import Path
import ast
import copy
import sys
import time
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher import fast_kernel_bridge as fkb
from math_cipher import laporta_baikov_bridge as lbb
from math_cipher import laporta_baikov_checker as lbc


def _rehash(cert):
    c = copy.deepcopy(cert)
    c['sha256'] = fkb._digest({k: v for k, v in c.items() if k != 'sha256'})
    return c


def _eval_poly(poly_json, vals):
    total = Fraction(0)
    for t in poly_json:
        c = Fraction(t['coeff'][0], t['coeff'][1])
        term = c
        for e, v in zip(t['exp'], vals):
            if e:
                term *= v ** e
        total += term
    return total


def _eval_rf(rf_json, vals):
    return _eval_poly(rf_json['num'], vals) / _eval_poly(rf_json['den'], vals)


class TestPR004B1LaportaBaikov(unittest.TestCase):
    def test_01_strict_ast_isolation(self):
        src = (ENGINE_DIR / 'math_cipher' / 'laporta_baikov_checker.py').read_text(encoding='utf-8')
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn('fast_kernel', alias.name)
                    self.assertNotIn('laporta_baikov_bridge', alias.name)
                    self.assertNotIn('subprocess', alias.name)
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ''
                self.assertNotIn('fast_kernel', mod)
                self.assertNotIn('laporta_baikov_bridge', mod)
                self.assertNotIn('subprocess', mod)

    def test_02_one_loop_massive_tadpole_symbolic_D_m2(self):
        # params = ['D', 'm2'], z_vars = ['z'] -> exponent vector [D, m2, z]
        # B(z) = z + m2, gamma = (D - 2)/2 = -1 + (1/2)*D
        B_tad = [
            {'exp': [0, 0, 1], 'coeff': [1, 1]},  # z
            {'exp': [0, 1, 0], 'coeff': [1, 1]},  # m2
        ]
        # 1. Standalone Baikov syzygy certification
        syz_out = lbb.solve({
            'schema': lbb.TASK,
            'op': 'baikov_syzygy',
            'params': ['D', 'm2'],
            'z_vars': ['z'],
            'B': B_tad,
        })
        self.assertEqual(syz_out['mathematical_disposition'], 'PROVED', syz_out)
        self.assertEqual(syz_out['replay']['verified_kind'], 'baikov_syzygy')
        self.assertEqual(syz_out['replay']['evidence_grade'], 'C')

        # 2. Exact symbolic IBP reduction of I(2)..I(6) -> I(1)
        for nu in range(2, 7):
            out = lbb.solve({
                'schema': lbb.TASK,
                'op': 'ibp_reduction',
                'params': ['D', 'm2'],
                'z_vars': ['z'],
                'B': B_tad,
                'gamma': {'const': [-1, 1], 'D_coeff': [1, 2]},
                'target_index': [nu],
                'masters': [[1]],
            })
            self.assertEqual(out['mathematical_disposition'], 'PROVED', out)
            self.assertEqual(out['replay']['imported_axioms_grade'], 'I')
            self.assertEqual(out['replay']['algebraic_identity_grade'], 'C')

            # Textbook cross-check: I(nu) = [prod_{j=1}^{nu-1} (D - 2j)] / [2^{nu-1} (nu-1)! (m2)^{nu-1}] * I(1)
            c_rf = out['certificate']['claim']['coefficients'][0]
            for d_val, m2_val in ((Fraction(4), Fraction(3)), (Fraction(11, 3), Fraction(5, 7))):
                got = _eval_rf(c_rf, [d_val, m2_val])
                expected = Fraction(1)
                for j in range(1, nu):
                    expected *= (d_val - 2 * j) / (2 * j * m2_val)
                self.assertEqual(got, expected)

    def test_03_one_loop_equal_mass_bubble_symbolic_D_m2_s(self):
        # params = ['D', 'm2', 's'], z_vars = ['z1', 'z2'] -> exp [D, m2, s, z1, z2]
        # B = 4*s*(z1 + m2) - (z1 - z2 + s)^2
        #   = 4*m2*s - s^2 + 2*s*z1 + 2*s*z2 - z1^2 + 2*z1*z2 - z2^2
        B_bub = [
            {'exp': [0, 1, 1, 0, 0], 'coeff': [4, 1]},   # 4 m2 s
            {'exp': [0, 0, 2, 0, 0], 'coeff': [-1, 1]},  # -s^2
            {'exp': [0, 0, 1, 1, 0], 'coeff': [2, 1]},   # 2 s z1
            {'exp': [0, 0, 1, 0, 1], 'coeff': [2, 1]},   # 2 s z2
            {'exp': [0, 0, 0, 2, 0], 'coeff': [-1, 1]},  # -z1^2
            {'exp': [0, 0, 0, 1, 1], 'coeff': [2, 1]},   # 2 z1 z2
            {'exp': [0, 0, 0, 0, 2], 'coeff': [-1, 1]},  # -z2^2
        ]
        gamma_bub = {'const': [-3, 2], 'D_coeff': [1, 2]}  # (D - 3)/2

        t0 = time.perf_counter()
        # Reduce I(2,1), I(2,2), I(3,1) to 2 masters {I(1,1), I(1,0)} using checked z1<->z2 symmetry
        for target in ([2, 1], [2, 2], [3, 1]):
            out = lbb.solve({
                'schema': lbb.TASK,
                'op': 'ibp_reduction',
                'params': ['D', 'm2', 's'],
                'z_vars': ['z1', 'z2'],
                'B': B_bub,
                'gamma': gamma_bub,
                'target_index': target,
                'masters': [[1, 1], [1, 0]],
            })
            self.assertEqual(out['mathematical_disposition'], 'PROVED', (target, out))
            self.assertEqual(out['replay']['disposition'], 'CERTIFIED_LAPORTA_BAIKOV_REPLAYED')

            if target == [2, 1]:
                # Exact textbook formula cross-check:
                # I(2,1) = (D - 3)/(4*m2 - s) * I(1,1) - (D - 2)/(2*m2*(4*m2 - s)) * I(1,0)
                c11, c10 = out['certificate']['claim']['coefficients']
                for d_v, m2_v, s_v in (
                    (Fraction(4), Fraction(2), Fraction(3)),
                    (Fraction(13, 3), Fraction(5, 2), Fraction(-7, 4)),
                ):
                    self.assertEqual(_eval_rf(c11, [d_v, m2_v, s_v]), (d_v - 3) / (4 * m2_v - s_v))
                    self.assertEqual(_eval_rf(c10, [d_v, m2_v, s_v]), -(d_v - 2) / (2 * m2_v * (4 * m2_v - s_v)))

        # Also verify symmetry-free 3-master reduction of I(2,1) -> {I(1,1), I(1,0), I(0,1)}
        out_nosym = lbb.solve({
            'schema': lbb.TASK,
            'op': 'ibp_reduction',
            'params': ['D', 'm2', 's'],
            'z_vars': ['z1', 'z2'],
            'B': B_bub,
            'gamma': gamma_bub,
            'target_index': [2, 1],
            'masters': [[1, 1], [1, 0], [0, 1]],
            'use_symmetries': False,
        })
        self.assertEqual(out_nosym['mathematical_disposition'], 'PROVED', out_nosym)
        self.assertEqual(out_nosym['replay']['symmetries_verified'], 0)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        print(f'\n  [PR-004B1] 1-loop massive bubble (symbolic D,m2,s) I(2,1), I(2,2), I(3,1) + nosym proved+replayed in {dt_ms:.1f} ms')

    def test_04_adversarial_rehashed_tamper_controls(self):
        B_tad = [
            {'exp': [0, 0, 1], 'coeff': [1, 1]},
            {'exp': [0, 1, 0], 'coeff': [1, 1]},
        ]
        out = lbb.solve({
            'schema': lbb.TASK,
            'op': 'ibp_reduction',
            'params': ['D', 'm2'],
            'z_vars': ['z'],
            'B': B_tad,
            'gamma': {'const': [-1, 1], 'D_coeff': [1, 2]},
            'target_index': [3],
            'masters': [[1]],
        })
        cert = out['certificate']

        # 1. Tamper syzygy coefficient -> IBP_SYZYGY_RESIDUAL_NONZERO
        bad_syz = copy.deepcopy(cert)
        bad_syz['witness']['syzygies'][0]['b'][0]['coeff'] = [-2, 1]
        rep = lbc.verify(_rehash(bad_syz))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_LAPORTA_BAIKOV_CERTIFICATE')
        self.assertEqual(rep['reason'], 'IBP_SYZYGY_RESIDUAL_NONZERO')

        # 2. Tamper reduction coefficient c_k -> IBP_REDUCTION_RESIDUAL_NONZERO
        bad_coeff = copy.deepcopy(cert)
        bad_coeff['claim']['coefficients'][0]['num'][0]['coeff'] = [99, 1]
        rep = lbc.verify(_rehash(bad_coeff))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_LAPORTA_BAIKOV_CERTIFICATE')
        self.assertIn('IBP_REDUCTION_RESIDUAL_NONZERO', rep['reason'])

        # 3. Tamper relation multiplier lambda_r -> IBP_REDUCTION_RESIDUAL_NONZERO
        bad_mult = copy.deepcopy(cert)
        bad_mult['witness']['relations'][0]['multiplier']['num'][0]['coeff'] = [77, 1]
        rep = lbc.verify(_rehash(bad_mult))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_LAPORTA_BAIKOV_CERTIFICATE')
        self.assertIn('IBP_REDUCTION_RESIDUAL_NONZERO', rep['reason'])

        # 4. Tamper gamma -> IBP_REDUCTION_RESIDUAL_NONZERO
        bad_gamma = copy.deepcopy(cert)
        bad_gamma['claim']['gamma']['const'] = [5, 1]
        rep = lbc.verify(_rehash(bad_gamma))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_LAPORTA_BAIKOV_CERTIFICATE')
        self.assertIn('IBP_REDUCTION_RESIDUAL_NONZERO', rep['reason'])

        # 5. Fake permutation symmetry on asymmetric Baikov polynomial B = z1 + 2*z2
        B_asym = [
            {'exp': [0, 1, 0], 'coeff': [1, 1]},
            {'exp': [0, 0, 1], 'coeff': [2, 1]},
        ]
        # Valid syzygy for z1 + 2*z2: a1 = z1, a2 = z2, b = -1 (z1*1 + z2*2 - (z1+2z2) = 0)
        fake_sym_cert = {
            'schema': lbc.CERT,
            'claim': {
                'kind': 'ibp_reduction',
                'params': ['D'],
                'z_vars': ['z1', 'z2'],
                'B': B_asym,
                'gamma': {'const': [0, 1], 'D_coeff': [1, 2]},
                'target_index': [1, 0],
                'masters': [[0, 1]],
                'coefficients': [{'num': [{'exp': [0], 'coeff': [1, 1]}], 'den': [{'exp': [0], 'coeff': [1, 1]}]}],
            },
            'witness': {
                'syzygies': [{
                    'a': [[{'exp': [0, 1, 0], 'coeff': [1, 1]}], [{'exp': [0, 0, 1], 'coeff': [1, 1]}]],
                    'b': [{'exp': [0, 0, 0], 'coeff': [-1, 1]}],
                }],
                'relations': [{
                    'syzygy_index': 0,
                    'seed_nu': [1, 0],
                    'multiplier': {'num': [], 'den': [{'exp': [0], 'coeff': [1, 1]}]},
                }],
                'symmetries': [{
                    'perm': [1, 0],
                    'nu': [1, 0],
                    'multiplier': {'num': [{'exp': [0], 'coeff': [1, 1]}], 'den': [{'exp': [0], 'coeff': [1, 1]}]},
                }],
            },
            'checker_source_sha256': fkb._checker_sha(lbc),
        }
        rep = lbc.verify(_rehash(fake_sym_cert))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_LAPORTA_BAIKOV_CERTIFICATE')
        self.assertEqual(rep['reason'], 'IBP_SYM_BAIKOV_NOT_INVARIANT')


if __name__ == '__main__':
    unittest.main(verbosity=2)
