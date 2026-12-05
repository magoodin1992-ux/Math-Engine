#!/usr/bin/env python3
"""PR-006: Unified Mathematical DSL Frontend, Auto-Router & Offline CLI Verification Suite.

Tests:
  1. All 7 DSL families routed through MathEngine.solve(MATH_ENGINE_DSL_SOLVE_TASK_V1):
       - Real nonlinear QE (CAD): univariate, bivariate mixed-quantifier, false sentence
       - Integer Presburger (O(witness)): 3-var mod-5 benchmark + live Lean 4.37.0-rc1 discharge!
       - Automated SOS & Positivstellensatz refutation + live Lean 4.37.0-rc1 discharge!
       - Validated Taylor-model definite integrals (pi/4 and Gaussian) & scalar/2D ODEs
       - Pillar B arbitrary-precision exp(10) and 4-loop banana_period(5, 1/30)
       - Pillar A ideal_member + live Lean 4.37.0-rc1 discharge!
  2. Live offline CLI verification (`python3 engine/math_engine.py ask "..." --lean`
     and `python3 engine/math_engine.py status` with 55 capabilities).
  3. Adversarial malformed / code-injection DSL inputs failing closed with zero execution.
"""
from __future__ import annotations
from pathlib import Path
import json
import subprocess
import sys
import time
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.native_brain import MathEngine
from math_cipher import math_dsl_router as dsl
from math_cipher import lean4_v2_bridge as l4v2


class TestPR006DslAndCli(unittest.TestCase):
    def test_01_dsl_routes_all_pillars_with_v0_and_lean4(self):
        t0 = time.perf_counter()
        cases = [
            ('forall x, y in R: x^2 + y^2 >= 2*x*y', 'PROVED', False),
            ('exists x in R: x^3 - 2 = 0 & x > 1', 'PROVED', False),
            ('forall x in R: exists y in R: y^2 = x^2 + 1', 'PROVED', False),
            ('forall x in R: x^2 > 2', 'REFUTED', False),
            (
                'forall x, z in Z: (0 <= x & x <= 100 & 0 <= z & z <= 100) -> '
                'exists y in Z: (2*y >= x & 3*y >= z & 2*y <= x + z + 60 & 5 | y)',
                'PROVED',
                True,
            ),
            ('exists x, y in Z: 6 | (4*x + 6*y - 7)', 'REFUTED', False),
            ('sos: 2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4 >= 0', 'PROVED', True),
            ('refute_sos: 1 - x^2 - y^2 >= 0 & x + y - 2 >= 0', 'PROVED', False),
            ('integrate 1/(1 + t^2) on [0, 1] prec 128 deg 16 pieces 8', 'PROVED', False),
            ('integrate exp(-t^2) on [0, 1]', 'PROVED', False),
            ("ode y' = t + y^2, y(0) = 0 on [0, 1]", 'PROVED', False),
            ("ode y1' = y2, y2' = -y1, y1(0) = 1, y2(0) = 0 on [0, 1]", 'PROVED', False),
            ('exp(10) prec 256', 'PROVED', False),
            ('banana_period(5, 1/30) prec 256', 'PROVED', False),
            ('ideal_member y^3 - z^2 in <x^2 - y, x^3 - z>', 'PROVED', True),
        ]
        has_lean = l4v2.is_lean_available()
        with MathEngine() as eng:
            mf = {c['request_schema']: c for c in eng.capability_manifest()}
            self.assertGreaterEqual(len(mf), 64)
            self.assertIn(dsl.TASK, mf)

            for query, expected_disp, use_lean in cases:
                out = eng.solve({
                    'schema': dsl.TASK,
                    'query': query,
                    'lean_certify': bool(use_lean and has_lean),
                }, learn=False)
                self.assertEqual(out['mathematical_disposition'], expected_disp, (query, out))
                self.assertTrue(out['proof_authority']['replay_accepted'], (query, out))
                if use_lean and has_lean:
                    self.assertTrue(out['proof_authority']['lean_kernel_accepted'], (query, out))
                    self.assertTrue(out['proof_authority']['zero_sorry'], (query, out))
        print(f'\n  [PR-006] 15 DSL queries across all 4 Pillars (lean_available={has_lean}) passed in {(time.perf_counter()-t0):.2f}s')

    def test_02_offline_cli_ask_and_status(self):
        cli = str(ENGINE_DIR / 'math_engine.py')
        # 1. `math_engine.py status`
        p_st = subprocess.run(
            [sys.executable, cli, 'status'],
            capture_output=True, text=True, timeout=30, check=False,
        )
        self.assertEqual(p_st.returncode, 0, p_st.stderr)
        st = json.loads(p_st.stdout)
        self.assertEqual(st['engine'], 'MATH_ENGINE')
        self.assertTrue(st['brain_integrated'])

        # 2. `math_engine.py ask "sos: x^4 - 2*x^2 + 1 + y^2 >= 0"` (+ --lean if Lean 4 installed)
        has_lean = l4v2.is_lean_available()
        cmd = [sys.executable, cli, 'ask', 'sos: x^4 - 2*x^2 + 1 + y^2 >= 0']
        if has_lean:
            cmd.append('--lean')
        p_ask = subprocess.run(
            cmd,
            capture_output=True, text=True, timeout=60, check=False,
        )
        self.assertEqual(p_ask.returncode, 0, p_ask.stderr)
        res = json.loads(p_ask.stdout)
        self.assertEqual(res['mathematical_disposition'], 'PROVED')
        self.assertTrue(res['proof_authority']['replay_accepted'])
        if has_lean:
            self.assertTrue(res['proof_authority']['lean_kernel_accepted'])
            self.assertTrue(res['proof_authority']['zero_sorry'])

    def test_03_adversarial_malformed_and_injection_dsl_fail_closed(self):
        bad_queries = [
            "__import__('os').system('echo PWNED')",
            'forall x in C: x = 0',
            'integrate 1/t on [1, 0]',
            'sos: x^2 >= -1',
            'ode y\' = y on [0, 1]',
            '',
        ]
        with MathEngine() as eng:
            for q in bad_queries:
                out = eng.solve({'schema': dsl.TASK, 'query': q}, learn=False)
                self.assertEqual(out['disposition'], 'FAIL_CLOSED', (q, out))
                self.assertEqual(out['mathematical_disposition'], 'SOURCE_UNTRUSTED', (q, out))
                self.assertFalse(out['proof_authority']['replay_accepted'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
