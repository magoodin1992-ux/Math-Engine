#!/usr/bin/env python3
"""PR-004C (V2-DUD-04): Validated Dyadic Taylor-Model Definite Integral & ODE IVP
Enclosure Verification Suite (including Pillar C DAG Integration).

Tests:
  1. Strict AST isolation: taylor_model_checker.py has ZERO imports from
     producers, bridges, fast_kernel, or subprocess.
  2. Validated definite integrals via Rust + independent Python v0 checker:
       - int_0^1 dt/(1+t^2) = pi/4 with width < 2^-100 (contains 40-digit pi/4)
       - int_0^1 exp(-t^2) dt with width < 2^-60 (contains 25-digit value)
  3. Validated scalar & 2D vector ODE IVPs (Picard-Lindelof / Schauder contraction):
       - y' = y, y(0) = 1 on [0, 1]: width < 2^-60, consistent with Pillar-B exp(1)
       - Nonlinear Riccati y' = t + y^2, y(0) = 0 on [0, 1]: width < 2^-40
       - 2D Harmonic oscillator y1'=y2, y2'=-y1, y(0)=(1,0) on [0, 1]: (cos 1, -sin 1)
  4. Pillar C Unified Proof DAG integration (`LEAF_PILLAR_B_TAYLOR` -> `BALL_TO_REAL_INEQ`)
     certifying 314/400 < pi/4 < 315/400, plus negative control.
  5. 6 rehashed adversarial tamper controls (100% fail-closed rejection).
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
from math_cipher import taylor_model_bridge as tmb
from math_cipher import taylor_model_checker as tmc
from math_cipher import unified_proof_dag as upd
from math_cipher import unified_proof_dag_checker as updc


def _rehash(cert):
    c = copy.deepcopy(cert)
    c['sha256'] = fkb._digest({k: v for k, v in c.items() if k != 'sha256'})
    return c


def _dyadic_frac(d):
    m, e = d['m'], d['e']
    return Fraction(m << e, 1) if e >= 0 else Fraction(m, 1 << (-e))


class TestPR004CTaylorModels(unittest.TestCase):
    def test_01_strict_ast_isolation(self):
        src = (ENGINE_DIR / 'math_cipher' / 'taylor_model_checker.py').read_text(encoding='utf-8')
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn('fast_kernel', alias.name)
                    self.assertNotIn('taylor_model_bridge', alias.name)
                    self.assertNotIn('subprocess', alias.name)
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ''
                self.assertNotIn('fast_kernel', mod)
                self.assertNotIn('taylor_model_bridge', mod)
                self.assertNotIn('subprocess', mod)

    def test_02_definite_integrals_pi_over_4_and_gaussian(self):
        t0 = time.perf_counter()
        # 1. int_0^1 dt / (1 + t^2) = pi / 4 to >100-bit precision!
        expr_atan = {
            'op': 'div',
            'args': [
                {'op': 'const', 'value': [1, 1]},
                {
                    'op': 'add',
                    'args': [
                        {'op': 'const', 'value': [1, 1]},
                        {'op': 'pow', 'arg': {'op': 'var', 'name': 't'}, 'exp': 2},
                    ],
                },
            ],
        }
        out_pi = tmb.solve({
            'schema': tmb.TASK,
            'op': 'definite_integral',
            'expr': expr_atan,
            'a': [0, 1],
            'b': [1, 1],
            'num_pieces': 16,
            'degree': 28,
            'precision_bits': 192,
        })
        self.assertEqual(out_pi['mathematical_disposition'], 'PROVED', out_pi)
        self.assertEqual(out_pi['replay']['disposition'], 'CERTIFIED_TAYLOR_MODEL_REPLAYED')
        lo = _dyadic_frac(out_pi['certificate']['claim']['lower'])
        hi = _dyadic_frac(out_pi['certificate']['claim']['upper'])
        width = hi - lo
        self.assertLess(width, Fraction(1, 1 << 100))
        # Exact 42-digit rational approximation of pi/4:
        # pi/4 = 0.785398163397448309615660845819875721049292...
        pi4_ref = Fraction(785398163397448309615660845819875721049292, 10 ** 42)
        self.assertLess(lo, pi4_ref)
        self.assertLess(pi4_ref, hi)

        # 2. int_0^1 exp(-t^2) dt (~0.7468241328124270253994674...) to >60-bit precision!
        expr_gauss = {
            'op': 'exp',
            'arg': {'op': 'neg', 'arg': {'op': 'pow', 'arg': {'op': 'var', 'name': 't'}, 'exp': 2}},
        }
        out_g = tmb.solve({
            'schema': tmb.TASK,
            'op': 'definite_integral',
            'expr': expr_gauss,
            'a': [0, 1],
            'b': [1, 1],
            'num_pieces': 8,
            'degree': 18,
            'precision_bits': 128,
        })
        self.assertEqual(out_g['mathematical_disposition'], 'PROVED', out_g)
        glo = _dyadic_frac(out_g['certificate']['claim']['lower'])
        ghi = _dyadic_frac(out_g['certificate']['claim']['upper'])
        self.assertLess(ghi - glo, Fraction(1, 1 << 60))
        from math import factorial
        gauss_ref = sum(Fraction((-1) ** k, factorial(k) * (2 * k + 1)) for k in range(45))
        self.assertLess(glo, gauss_ref)
        self.assertLess(gauss_ref, ghi)

        dt_ms = (time.perf_counter() - t0) * 1000.0
        print(
            f'\n  [PR-004C] pi/4 (<2^-100) + int_0^1 exp(-t^2) (<2^-60) proved+replayed in {dt_ms:.1f} ms'
        )

    def test_03_validated_odes_linear_riccati_and_2d_harmonic(self):
        t0 = time.perf_counter()
        # 1. Scalar linear ODE: y' = y, y(0) = 1 on [0, 1] -> y(1) = e
        # exp vector = [e_t, e_y]
        out_exp_ode = tmb.solve({
            'schema': tmb.TASK,
            'op': 'ode_ivp',
            'dim': 1,
            'rhs': [[{'exp': [0, 1], 'coeff': [1, 1]}]],
            't0': [0, 1],
            't_end': [1, 1],
            'y0': [[1, 1]],
            'num_steps': 8,
            'degree': 16,
            'precision_bits': 128,
        })
        self.assertEqual(out_exp_ode['mathematical_disposition'], 'PROVED', out_exp_ode)
        self.assertEqual(out_exp_ode['replay']['imported_theorems_grade'], 'I')
        elo = _dyadic_frac(out_exp_ode['certificate']['claim']['enclosures'][0]['lower'])
        ehi = _dyadic_frac(out_exp_ode['certificate']['claim']['enclosures'][0]['upper'])
        self.assertLess(ehi - elo, Fraction(1, 1 << 60))

        # Cross-check consistency with Pillar-B dyadic ball exp(1)!
        ball_e = fkb.solve_ball({
            'schema': fkb.BALL_TASK,
            'op': 'exp_enclosure',
            'x': [1, 1],
            'precision_bits': 128,
        })
        self.assertEqual(ball_e['mathematical_disposition'], 'PROVED')
        blo = _dyadic_frac(ball_e['certificate']['claim']['lower'])
        bhi = _dyadic_frac(ball_e['certificate']['claim']['upper'])
        # Intervals MUST intersect!
        self.assertLessEqual(max(elo, blo), min(ehi, bhi))

        # 2. Nonlinear Riccati ODE: y' = t + y^2, y(0) = 0 on [0, 1]
        # Exact power series y(t) = sum a_n t^n: a_2 = 1/2, (n+1)a_{n+1} = sum_{j+k=n} a_j a_k -> y(1) ~ 0.5571617541...
        out_ric = tmb.solve({
            'schema': tmb.TASK,
            'op': 'ode_ivp',
            'dim': 1,
            'rhs': [[
                {'exp': [1, 0], 'coeff': [1, 1]},  # t
                {'exp': [0, 2], 'coeff': [1, 1]},  # y^2
            ]],
            't0': [0, 1],
            't_end': [1, 1],
            'y0': [[0, 1]],
            'num_steps': 16,
            'degree': 14,
            'precision_bits': 128,
        })
        self.assertEqual(out_ric['mathematical_disposition'], 'PROVED', out_ric)
        rlo = _dyadic_frac(out_ric['certificate']['claim']['enclosures'][0]['lower'])
        rhi = _dyadic_frac(out_ric['certificate']['claim']['enclosures'][0]['upper'])
        self.assertLess(rhi - rlo, Fraction(1, 1 << 40))
        # Exact Taylor series cross-check (all terms positive, converges fast at t=1):
        a_ser = [Fraction(0)] * 80
        a_ser[2] = Fraction(1, 2)
        for n in range(2, 79):
            conv = sum(a_ser[j] * a_ser[n - j] for j in range(n + 1))
            a_ser[n + 1] = conv / (n + 1)
        ric_ref = sum(a_ser)
        self.assertLess(rlo, ric_ref)
        self.assertLess(ric_ref, rhi)

        # 3. 2D Vector Harmonic Oscillator: y1' = y2, y2' = -y1, y(0) = (1, 0) on [0, 1]
        # Exact y(1) = (cos 1, -sin 1) ~ (0.5403023058681397..., -0.8414709848078965...)
        # exp vector = [e_t, e_y1, e_y2]
        out_osc = tmb.solve({
            'schema': tmb.TASK,
            'op': 'ode_ivp',
            'dim': 2,
            'rhs': [
                [{'exp': [0, 0, 1], 'coeff': [1, 1]}],   # y2
                [{'exp': [0, 1, 0], 'coeff': [-1, 1]}],  # -y1
            ],
            't0': [0, 1],
            't_end': [1, 1],
            'y0': [[1, 1], [0, 1]],
            'num_steps': 8,
            'degree': 16,
            'precision_bits': 128,
        })
        self.assertEqual(out_osc['mathematical_disposition'], 'PROVED', out_osc)
        c_lo = _dyadic_frac(out_osc['certificate']['claim']['enclosures'][0]['lower'])
        c_hi = _dyadic_frac(out_osc['certificate']['claim']['enclosures'][0]['upper'])
        s_lo = _dyadic_frac(out_osc['certificate']['claim']['enclosures'][1]['lower'])
        s_hi = _dyadic_frac(out_osc['certificate']['claim']['enclosures'][1]['upper'])
        self.assertLess(c_hi - c_lo, Fraction(1, 1 << 50))
        self.assertLess(s_hi - s_lo, Fraction(1, 1 << 50))
        # Verify cos(1)^2 + (-sin(1))^2 == 1 inside enclosure!
        sq_lo = c_lo * c_lo + s_hi * s_hi  # since c_lo > 0 and s_lo <= s_hi < 0
        sq_hi = c_hi * c_hi + s_lo * s_lo
        self.assertLessEqual(sq_lo, Fraction(1))
        self.assertGreaterEqual(sq_hi, Fraction(1))

        dt_ms = (time.perf_counter() - t0) * 1000.0
        print(f'  [PR-004C] 3 validated ODEs (exp, nonlinear Riccati, 2D harmonic oscillator) proved+replayed in {dt_ms:.1f} ms')

    def test_04_pillar_c_unified_dag_integration_and_negative_control(self):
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
        out_pi = tmb.solve({
            'schema': tmb.TASK,
            'op': 'definite_integral',
            'expr': expr_atan,
            'a': [0, 1],
            'b': [1, 1],
            'num_pieces': 8,
            'degree': 16,
            'precision_bits': 128,
        })
        self.assertEqual(out_pi['mathematical_disposition'], 'PROVED')

        # Compose into Pillar C Unified Proof DAG: 314/400 < pi/4 < 315/400 (i.e. 3.14 < pi < 3.15!)
        dag_out = upd.compose({
            'schema': upd.TASK,
            'root': 1,
            'nodes': [
                {'rule': 'LEAF_PILLAR_B_TAYLOR', 'certificate': out_pi['certificate']},
                {
                    'rule': 'BALL_TO_REAL_INEQ',
                    'source_node': 0,
                    'lower_bound': [314, 400],
                    'upper_bound': [315, 400],
                    'strict': True,
                },
            ],
        })
        self.assertEqual(dag_out['mathematical_disposition'], 'PROVED', dag_out)
        self.assertIn('PILLAR_B_TAYLOR_DEFINITE_INTEGRAL', dag_out['replay']['theories_composed'])

        # Negative control: false bound 315/400 < pi/4 < 316/400 MUST REJECT
        bad_dag = upd.compose({
            'schema': upd.TASK,
            'root': 1,
            'nodes': [
                {'rule': 'LEAF_PILLAR_B_TAYLOR', 'certificate': out_pi['certificate']},
                {
                    'rule': 'BALL_TO_REAL_INEQ',
                    'source_node': 0,
                    'lower_bound': [315, 400],
                    'upper_bound': [316, 400],
                    'strict': True,
                },
            ],
        })
        self.assertEqual(bad_dag['disposition'], 'FAIL_CLOSED')
        self.assertEqual(bad_dag['reason'], 'DAG_BALL_STRICT_INEQ_NOT_ENTAILED')

    def test_05_adversarial_rehashed_tamper_controls(self):
        # Build valid integral & ODE certificates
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
        int_cert = tmb.solve({
            'schema': tmb.TASK,
            'op': 'definite_integral',
            'expr': expr_atan,
            'a': [0, 1],
            'b': [1, 1],
            'num_pieces': 4,
            'degree': 10,
            'precision_bits': 96,
        })['certificate']

        ode_cert = tmb.solve({
            'schema': tmb.TASK,
            'op': 'ode_ivp',
            'dim': 1,
            'rhs': [[{'exp': [1, 0], 'coeff': [1, 1]}, {'exp': [0, 2], 'coeff': [1, 1]}]],
            't0': [0, 1],
            't_end': [1, 1],
            'y0': [[0, 1]],
            'num_steps': 8,
            'degree': 10,
            'precision_bits': 96,
        })['certificate']

        # 1. Over-tighten Delta_i to 0 on definite integral -> TM_INCLUSION_CONTRACTION_VIOLATED
        bad_delta = copy.deepcopy(int_cert)
        bad_delta['witness']['pieces'][0]['delta'] = {'m': 0, 'e': -96}
        rep = tmc.verify(_rehash(bad_delta))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_TAYLOR_MODEL_CERTIFICATE')
        self.assertEqual(rep['reason'], 'TM_INCLUSION_CONTRACTION_VIOLATED')

        # 2. Over-tighten ODE step remainder to [0, 0] (violates Picard contraction) -> TM_INCLUSION_CONTRACTION_VIOLATED
        bad_ode_rem = copy.deepcopy(ode_cert)
        bad_ode_rem['witness']['steps'][3][0]['rem_lo'] = {'m': 0, 'e': -96}
        bad_ode_rem['witness']['steps'][3][0]['rem_hi'] = {'m': 0, 'e': -96}
        rep = tmc.verify(_rehash(bad_ode_rem))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_TAYLOR_MODEL_CERTIFICATE')
        self.assertEqual(rep['reason'], 'TM_INCLUSION_CONTRACTION_VIOLATED')

        # 3. Non-increasing / gapped partition -> TM_PARTITION_NOT_STRICTLY_INCREASING
        bad_part = copy.deepcopy(int_cert)
        bad_part['witness']['partition'][2] = bad_part['witness']['partition'][1]
        rep = tmc.verify(_rehash(bad_part))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_TAYLOR_MODEL_CERTIFICATE')
        self.assertEqual(rep['reason'], 'TM_PARTITION_NOT_STRICTLY_INCREASING')

        # 4. Tamper ODE initial value y0 -> TM_INCLUSION_CONTRACTION_VIOLATED
        bad_y0 = copy.deepcopy(ode_cert)
        bad_y0['claim']['y0'] = [[1, 10]]
        rep = tmc.verify(_rehash(bad_y0))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_TAYLOR_MODEL_CERTIFICATE')
        self.assertEqual(rep['reason'], 'TM_INCLUSION_CONTRACTION_VIOLATED')

        # 5. Tamper ODE final enclosure claim excluding true value -> TM_ODE_FINAL_ENCLOSURE_VIOLATED:0
        bad_enc = copy.deepcopy(ode_cert)
        bad_enc['claim']['enclosures'][0]['upper'] = bad_enc['claim']['enclosures'][0]['lower']
        rep = tmc.verify(_rehash(bad_enc))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_TAYLOR_MODEL_CERTIFICATE')
        self.assertEqual(rep['reason'], 'TM_ODE_FINAL_ENCLOSURE_VIOLATED:0')

        # 6. Corrupt polynomial coefficient in a piece -> TM_INCLUSION_CONTRACTION_VIOLATED
        bad_coeff = copy.deepcopy(int_cert)
        bad_coeff['witness']['pieces'][1]['coeffs'][0]['m'] += 1 << 90
        rep = tmc.verify(_rehash(bad_coeff))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_TAYLOR_MODEL_CERTIFICATE')
        self.assertEqual(rep['reason'], 'TM_INCLUSION_CONTRACTION_VIOLATED')

    def test_06_math_engine_registry_all_pr004_capabilities(self):
        from math_cipher.native_brain import MathEngine
        from math_cipher import presburger_witness_bridge as pwb
        from math_cipher import laporta_baikov_bridge as lbb
        from math_cipher import pillar_a_ext_bridge as pae

        expected_new_certs = {
            pwb.TASK: 'math_cipher.presburger_witness_checker',
            lbb.TASK: 'math_cipher.laporta_baikov_checker',
            pae.CAD_TASK: 'math_cipher.cad_real_qe_checker',
            tmb.TASK: 'math_cipher.taylor_model_checker',
        }
        with MathEngine() as eng:
            mf = {c['request_schema']: c for c in eng.capability_manifest()}
            self.assertGreaterEqual(len(mf), 54)
            self.assertIn(pwb.QA03_AUTO_TASK, mf)
            self.assertIn(pae.SOS_TASK, mf)
            for req, chk_mod in expected_new_certs.items():
                self.assertIn(req, mf)
                self.assertEqual(mf[req]['checker_module'], chk_mod)
                self.assertNotEqual(mf[req]['source_module'], mf[req]['checker_module'])

            # Live MathEngine.solve() + MathEngine.verify() roundtrip through unified dispatcher
            res = eng.solve({
                'schema': tmb.TASK,
                'op': 'ode_ivp',
                'dim': 1,
                'rhs': [[{'exp': [0, 1], 'coeff': [1, 1]}]],
                't0': [0, 1],
                't_end': [1, 1],
                'y0': [[1, 1]],
                'num_steps': 4,
                'degree': 12,
                'precision_bits': 96,
            }, learn=False)
            self.assertEqual(res['mathematical_disposition'], 'PROVED')
            rep = eng.verify(res['certificate'])
            self.assertEqual(rep['disposition'], 'CERTIFIED_TAYLOR_MODEL_REPLAYED')


if __name__ == '__main__':
    unittest.main(verbosity=2)
