#!/usr/bin/env python3
"""PR-004B2 (V2-DUD-03 Part 2): Automated Exact Rational SOS / Positivstellensatz
Synthesis & Certified Collins CAD Real Algebraic QE Verification Suite.

Tests:
  1. Strict AST isolation: cad_real_qe_checker.py has ZERO imports from
     producers, bridges, fast_kernel, or subprocess.
  2. Automated Peyrl-Parrilo SOS / Positivstellensatz synthesis via Rust +
     independent replay by poly_syzygy_checker.py:
       - Classic Parrilo quartic 2x^4 + 2x^3*y - x^2*y^2 + 5y^4 >= 0
       - Boundary SOS x^4 - 2x^2 + 1 + y^2 >= 0
       - Strict positivity x^4 + y^4 - 2xy + 2 >= 1
       - Automated Positivstellensatz refutation of {x^2 + y^2 <= 1, x + y >= 2}
       - Motzkin polynomial (PSD but non-SOS) -> honest UNRESOLVED
  3. Certified 1-var and 2-var Collins CAD Real QE via Rust + independent replay
     by cad_real_qe_checker.py (including irrational algebraic roots AND exact
     Q(alpha) fiber lifting over irrational x-sections).
  4. 5 rehashed adversarial negative controls on CAD certificates (100% rejected).
"""
from __future__ import annotations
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
from math_cipher import pillar_a_ext_bridge as pae
from math_cipher import cad_real_qe_checker as cad_chk


def _rehash(cert):
    c = copy.deepcopy(cert)
    c['sha256'] = fkb._digest({k: v for k, v in c.items() if k != 'sha256'})
    return c


def _p1(*terms):
    return [{'exp': [d], 'coeff': [n, den]} for (d, n, den) in terms]


def _p2(*terms):
    return [{'exp': [dx, dy], 'coeff': [n, den]} for (dx, dy, n, den) in terms]


class TestPR004B2SosAndCad(unittest.TestCase):
    def test_01_strict_ast_isolation(self):
        src = (ENGINE_DIR / 'math_cipher' / 'cad_real_qe_checker.py').read_text(encoding='utf-8')
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn('fast_kernel', alias.name)
                    self.assertNotIn('pillar_a_ext_bridge', alias.name)
                    self.assertNotIn('subprocess', alias.name)
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ''
                self.assertNotIn('fast_kernel', mod)
                self.assertNotIn('pillar_a_ext_bridge', mod)
                self.assertNotIn('subprocess', mod)

    def test_02_automated_sos_and_positivstellensatz_synthesis(self):
        t0 = time.perf_counter()
        # 1. Classic Parrilo bivariate quartic: 2x^4 + 2x^3*y - x^2*y^2 + 5y^4 >= 0
        parrilo = _p2((4, 0, 2, 1), (3, 1, 2, 1), (2, 2, -1, 1), (0, 4, 5, 1))
        out1 = pae.solve_sos({
            'schema': pae.SOS_TASK,
            'mode': 'global_nonnegative',
            'variables': ['x', 'y'],
            'target': parrilo,
        })
        self.assertEqual(out1['mathematical_disposition'], 'PROVED', out1)
        self.assertEqual(out1['replay']['disposition'], 'CERTIFIED_POLY_SYZYGY_REPLAYED')

        # 2. Boundary SOS (vanishes at x = +-1, y = 0): x^4 - 2x^2 + 1 + y^2 >= 0
        boundary = _p2((4, 0, 1, 1), (2, 0, -2, 1), (0, 0, 1, 1), (0, 2, 1, 1))
        out2 = pae.solve_sos({
            'schema': pae.SOS_TASK,
            'mode': 'global_nonnegative',
            'variables': ['x', 'y'],
            'target': boundary,
        })
        self.assertEqual(out2['mathematical_disposition'], 'PROVED', out2)

        # 3. Strict positivity >= 1: x^4 + y^4 - 2xy + 2 >= 1
        strict_p = _p2((4, 0, 1, 1), (0, 4, 1, 1), (1, 1, -2, 1), (0, 0, 2, 1))
        out3 = pae.solve_sos({
            'schema': pae.SOS_TASK,
            'mode': 'global_nonnegative',
            'variables': ['x', 'y'],
            'target': strict_p,
            'strict_slack': [1, 1],
        })
        self.assertEqual(out3['mathematical_disposition'], 'PROVED', out3)
        self.assertTrue(out3['replay']['strict_positive'])

        # 4. Automated Positivstellensatz refutation of {1 - x^2 - y^2 >= 0, x + y - 2 >= 0}
        g1 = _p2((0, 0, 1, 1), (2, 0, -1, 1), (0, 2, -1, 1))  # 1 - x^2 - y^2 >= 0
        g2 = _p2((1, 0, 1, 1), (0, 1, 1, 1), (0, 0, -2, 1))   # x + y - 2 >= 0
        out4 = pae.solve_sos({
            'schema': pae.SOS_TASK,
            'mode': 'semialgebraic_refutation',
            'variables': ['x', 'y'],
            'inequalities': [g1, g2],
            'equalities': [],
            'max_half_degree': 2,
        })
        self.assertEqual(out4['mathematical_disposition'], 'PROVED', out4)
        self.assertEqual(out4['replay']['mode'], 'semialgebraic_refutation')

        # 5. Motzkin polynomial x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1 (PSD but NOT SOS!) -> honest UNRESOLVED
        motzkin = _p2((4, 2, 1, 1), (2, 4, 1, 1), (2, 2, -3, 1), (0, 0, 1, 1))
        out5 = pae.solve_sos({
            'schema': pae.SOS_TASK,
            'mode': 'global_nonnegative',
            'variables': ['x', 'y'],
            'target': motzkin,
        })
        self.assertEqual(out5['mathematical_disposition'], 'UNRESOLVED', out5)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        print(f'\n  [PR-004B2] Automated SOS (Parrilo, boundary, strict, Positivstellensatz refutation, Motzkin UNRESOLVED) completed in {dt_ms:.1f} ms')

    def test_03_certified_univariate_and_bivariate_cad_real_qe(self):
        t0 = time.perf_counter()
        # 1. Univariate PROVED: forall x. x^2 - 2x + 2 > 0
        out_u1 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x'],
            'quantifiers': [{'op': 'forall', 'var': 'x'}],
            'matrix': {'op': 'gt', 'poly': _p1((2, 1, 1), (1, -2, 1), (0, 2, 1))},
        })
        self.assertEqual(out_u1['mathematical_disposition'], 'PROVED', out_u1)

        # 2. Univariate PROVED (irrational root cbrt(2)): exists x. x^3 - 2 = 0 /\ x > 1
        out_u2 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x'],
            'quantifiers': [{'op': 'exists', 'var': 'x'}],
            'matrix': {'op': 'and', 'args': [
                {'op': 'eq', 'poly': _p1((3, 1, 1), (0, -2, 1))},
                {'op': 'gt', 'poly': _p1((1, 1, 1), (0, -1, 1))},
            ]},
        })
        self.assertEqual(out_u2['mathematical_disposition'], 'PROVED', out_u2)

        # 3. Univariate REFUTED: forall x. x^2 > 2
        out_u3 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x'],
            'quantifiers': [{'op': 'forall', 'var': 'x'}],
            'matrix': {'op': 'gt', 'poly': _p1((2, 1, 1), (0, -2, 1))},
        })
        self.assertEqual(out_u3['mathematical_disposition'], 'REFUTED', out_u3)
        self.assertFalse(out_u3['replay']['sentence_truth_value'])

        # 4. Bivariate mixed quantifier PROVED: forall x. exists y. y^2 - x^2 - 1 = 0
        out_b1 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x', 'y'],
            'quantifiers': [{'op': 'forall', 'var': 'x'}, {'op': 'exists', 'var': 'y'}],
            'matrix': {'op': 'eq', 'poly': _p2((0, 2, 1, 1), (2, 0, -1, 1), (0, 0, -1, 1))},
        })
        self.assertEqual(out_b1['mathematical_disposition'], 'PROVED', out_b1)

        # 5. Bivariate mixed quantifier with IRRATIONAL x-sections +-sqrt(2) lifted EXACTLY in Q(sqrt(2)):
        #    forall x. exists y. (y^2 = x^2 - 2 \/ x^2 < 2)
        out_b2 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x', 'y'],
            'quantifiers': [{'op': 'forall', 'var': 'x'}, {'op': 'exists', 'var': 'y'}],
            'matrix': {'op': 'or', 'args': [
                {'op': 'eq', 'poly': _p2((0, 2, 1, 1), (2, 0, -1, 1), (0, 0, 2, 1))},
                {'op': 'lt', 'poly': _p2((2, 0, 1, 1), (0, 0, -2, 1))},
            ]},
        })
        self.assertEqual(out_b2['mathematical_disposition'], 'PROVED', out_b2)
        self.assertFalse(out_b2['certificate']['witness']['sector_only_mode'])
        # Confirm irrational algebraic x-roots +-sqrt(2) were actually lifted!
        alg_x_roots = [r for r in out_b2['certificate']['witness']['base_decomp']['roots'] if r['kind'] == 'algebraic']
        self.assertGreaterEqual(len(alg_x_roots), 2)

        # 6. Bivariate open existential PROVED: exists x, y. (x^2 + y^2 < 1 /\ x^2 - y > 1/2)
        out_b3 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x', 'y'],
            'quantifiers': [{'op': 'exists', 'var': 'x'}, {'op': 'exists', 'var': 'y'}],
            'matrix': {'op': 'and', 'args': [
                {'op': 'lt', 'poly': _p2((2, 0, 1, 1), (0, 2, 1, 1), (0, 0, -1, 1))},
                {'op': 'gt', 'poly': _p2((2, 0, 1, 1), (0, 1, -1, 1), (0, 0, -1, 2))},
            ]},
        })
        self.assertEqual(out_b3['mathematical_disposition'], 'PROVED', out_b3)

        # 7. Bivariate closed universal PROVED: forall x, y. x^2 + y^2 - 2xy >= 0
        out_b4 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x', 'y'],
            'quantifiers': [{'op': 'forall', 'var': 'x'}, {'op': 'forall', 'var': 'y'}],
            'matrix': {'op': 'ge', 'poly': _p2((2, 0, 1, 1), (0, 2, 1, 1), (1, 1, -2, 1))},
        })
        self.assertEqual(out_b4['mathematical_disposition'], 'PROVED', out_b4)

        # 8. Bivariate open existential REFUTED: exists x, y. (x^2 + y^2 < 1 /\ x + y > 2)
        out_b5 = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x', 'y'],
            'quantifiers': [{'op': 'exists', 'var': 'x'}, {'op': 'exists', 'var': 'y'}],
            'matrix': {'op': 'and', 'args': [
                {'op': 'lt', 'poly': _p2((2, 0, 1, 1), (0, 2, 1, 1), (0, 0, -1, 1))},
                {'op': 'gt', 'poly': _p2((1, 0, 1, 1), (0, 1, 1, 1), (0, 0, -2, 1))},
            ]},
        })
        self.assertEqual(out_b5['mathematical_disposition'], 'REFUTED', out_b5)
        dt_ms = (time.perf_counter() - t0) * 1000.0
        print(f'  [PR-004B2] 8 univariate+bivariate Collins CAD theorems (incl. Q(sqrt(2)) lifting) proved+replayed in {dt_ms:.1f} ms')

    def test_04_adversarial_rehashed_cad_tamper_controls(self):
        # Base cert: exists x. (x^3 - 2 = 0 /\ x > 1) -> PROVED
        out = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x'],
            'quantifiers': [{'op': 'exists', 'var': 'x'}],
            'matrix': {'op': 'and', 'args': [
                {'op': 'eq', 'poly': _p1((3, 1, 1), (0, -2, 1))},
                {'op': 'gt', 'poly': _p1((1, 1, 1), (0, -1, 1))},
            ]},
        })
        cert = out['certificate']

        # 1. Drop a root (and matching sample) -> CAD_MISSING_OR_EXTRA_ROOTS
        bad_drop = copy.deepcopy(cert)
        bad_drop['witness']['base_decomp']['roots'].pop()
        bad_drop['witness']['base_decomp']['samples'].pop()
        rep = cad_chk.verify(_rehash(bad_drop))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_CAD_CERTIFICATE')
        self.assertEqual(rep['reason'], 'CAD_MISSING_OR_EXTRA_ROOTS')

        # 2. Bad isolating interval containing 0 roots -> CAD_BAD_ISOLATING_INTERVAL
        bad_iv = copy.deepcopy(cert)
        for r in bad_iv['witness']['base_decomp']['roots']:
            if r['kind'] == 'algebraic':
                r['lo'] = [10, 1]
                r['hi'] = [11, 1]
        bad_iv['witness']['base_decomp']['samples'][-1] = [12, 1]
        rep = cad_chk.verify(_rehash(bad_iv))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_CAD_CERTIFICATE')
        self.assertEqual(rep['reason'], 'CAD_BAD_ISOLATING_INTERVAL')

        # 3. Swap sample ordering -> CAD_SAMPLE_NOT_LT_ROOT or CAD_CELL_ORDER_VIOLATED
        bad_ord = copy.deepcopy(cert)
        bad_ord['witness']['base_decomp']['samples'][0] = [100, 1]
        rep = cad_chk.verify(_rehash(bad_ord))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_CAD_CERTIFICATE')
        self.assertIn(rep['reason'], ('CAD_SAMPLE_NOT_LT_ROOT', 'CAD_ALG_INTERVAL_ORDER', 'CAD_CELL_ORDER_VIOLATED'))

        # 4. Flip claimed disposition PROVED -> REFUTED -> CAD_CLAIMED_DISPOSITION_CONTRADICTS_CELLS
        bad_disp = copy.deepcopy(cert)
        bad_disp['claim']['disposition'] = 'REFUTED'
        rep = cad_chk.verify(_rehash(bad_disp))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_CAD_CERTIFICATE')
        self.assertEqual(rep['reason'], 'CAD_CLAIMED_DISPOSITION_CONTRADICTS_CELLS')

        # 5. Claim unsound sector_only_mode=True on mixed-quantifier bivariate formula -> CAD_SECTOR_ONLY_MIXED_QUANTIFIERS_UNSOUND
        out_mix = pae.solve_cad({
            'schema': pae.CAD_TASK,
            'variables': ['x', 'y'],
            'quantifiers': [{'op': 'forall', 'var': 'x'}, {'op': 'exists', 'var': 'y'}],
            'matrix': {'op': 'eq', 'poly': _p2((0, 2, 1, 1), (2, 0, -1, 1), (0, 0, -1, 1))},
        })
        bad_sec = copy.deepcopy(out_mix['certificate'])
        bad_sec['witness']['sector_only_mode'] = True
        rep = cad_chk.verify(_rehash(bad_sec))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_CAD_CERTIFICATE')
        self.assertEqual(rep['reason'], 'CAD_SECTOR_ONLY_MIXED_QUANTIFIERS_UNSOUND')


if __name__ == '__main__':
    unittest.main(verbosity=2)
