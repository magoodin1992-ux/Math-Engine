#!/usr/bin/env python3
"""PR-008 (Math Engine v2.1 Public LLM Research Edition) Verification & Hostile Audit Suite.

Tests:
  1. Strict AST solver/checker isolation on all 5 new v2.1 checkers + 64 Core + Extension manifest.
  2. Exact Sturm real-root isolation + rational root deflation + hostile rehashed tamper controls.
  3. Exact rational LLL reduction + |det(U)|=1 Bareiss + integer relations + hostile tamper controls.
  4. Exact linear recurrence O(k^3 log n) companion-matrix binary squaring + GF P(x)/Q(x) + tamper.
  5. Exact spectral graph charpoly (Cayley-Hamilton), Kirchhoff trees, bipartite/odd-cycle,
     and exact rational max-flow = min-cut strong duality + hostile tamper controls.
  6. Move-37 countermodel hunter over M_2(Z), Z/mZ, and honest UNRESOLVED on true Z conjectures + tamper.
  7. Unified DSL routing for all new v2.1 prefixes (`sturm:`, `lll:`, `recurrence:`, `graph_*`).
  8. Audited LLM Extension System: reference `quadratic_reciprocity`, live `scaffold_extension` +
     `verify_extension`, AND fail-closed AST rejection of hostile/coupled checkers.
  9. Live stdio JSON-RPC 2.0 MCP Server (`mcp_server.py`) subprocess round-trip across tools & resources.
"""
from __future__ import annotations

import ast
import copy
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = ENGINE_DIR.parent
SCRIPTS_DIR = REPO_ROOT / 'scripts'
for _p in (str(ENGINE_DIR), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from math_cipher.native_brain import MathEngine
from math_cipher import (
    sturm_roots_solver,
    lattice_lll_solver,
    recurrence_gf_solver,
    spectral_graph_solver,
    countermodel_hunt_solver,
    math_dsl_router,
)
import scaffold_extension as scaf
import verify_extension as vext


def _rehash(cert: dict) -> dict:
    c = copy.deepcopy(cert)
    body = {k: v for k, v in c.items() if k != 'sha256'}
    c['sha256'] = sha256(
        json.dumps(body, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode('utf-8')
    ).hexdigest()
    return c


class TestPR008V21ExpansionsAndLLMTools(unittest.TestCase):
    def test_01_ast_zero_import_isolation_and_manifest_counts(self):
        allowed_core_checker_roots = {
            '__future__', 'collections', 'fractions', 'hashlib', 'json', 'math', 'pathlib',
        }
        new_checkers = [
            ('sturm_roots_checker.py', 'sturm_roots_solver'),
            ('lattice_lll_checker.py', 'lattice_lll_solver'),
            ('recurrence_gf_checker.py', 'recurrence_gf_solver'),
            ('spectral_graph_checker.py', 'spectral_graph_solver'),
            ('countermodel_hunt_checker.py', 'countermodel_hunt_solver'),
        ]
        for fname, solver_stem in new_checkers:
            path = ENGINE_DIR / 'math_cipher' / fname
            tree = ast.parse(path.read_text(encoding='utf-8'))
            for node in ast.walk(tree):
                if isinstance(node, ast.Import):
                    for alias in node.names:
                        root = alias.name.split('.', 1)[0]
                        self.assertIn(root, allowed_core_checker_roots, (fname, alias.name))
                        self.assertNotIn(solver_stem, alias.name)
                elif isinstance(node, ast.ImportFrom):
                    self.assertEqual(node.level, 0, (fname, 'relative import forbidden in checker'))
                    root = (node.module or '').split('.', 1)[0]
                    self.assertIn(root, allowed_core_checker_roots, (fname, node.module))
                    self.assertNotIn(solver_stem, node.module or '')

        with MathEngine() as eng:
            mf = {c['request_schema']: c for c in eng.capability_manifest()}
            self.assertGreaterEqual(len(mf), 64)
            for schema in (
                sturm_roots_solver.TASK,
                lattice_lll_solver.TASK,
                recurrence_gf_solver.TASK,
                spectral_graph_solver.TASK,
                countermodel_hunt_solver.TASK,
            ):
                self.assertIn(schema, mf)
                row = mf[schema]
                self.assertIsNotNone(row['checker_module'])
                self.assertNotEqual(row['source_sha256'], row['checker_sha256'])

    def test_02_sturm_real_root_isolation_and_tamper(self):
        with MathEngine() as eng:
            # 1. Irrational cube root of 2: x^3 - 2 = 0
            r1 = eng.solve({
                'schema': sturm_roots_solver.TASK,
                'poly': [[-2, 1], [0, 1], [0, 1], [1, 1]],
                'max_width': [1, 1000000],
            }, learn=False)
            self.assertEqual(r1['mathematical_disposition'], 'PROVED', r1)
            self.assertTrue(r1['proof_authority']['replay_accepted'])
            self.assertEqual(r1['certificate']['claim']['total_real_roots'], 1)
            lo_q, hi_q = r1['certificate']['claim']['isolating_intervals'][0]
            lo = lo_q[0] / lo_q[1]
            hi = hi_q[0] / hi_q[1]
            self.assertLess(lo ** 3, 2.0)
            self.assertGreater(hi ** 3, 2.0)
            self.assertLessEqual(hi - lo, 1e-6 + 1e-15)

            # 2. Repeated rational + irrational: (x-1)^2 * (x+2) * (x^2 - 2) = x^5 - 5x^3 + 2x^2 + 6x - 4
            r2 = eng.solve({
                'schema': sturm_roots_solver.TASK,
                'poly': [-4, 6, 2, -5, 0, 1],
                'max_width': [1, 10000],
            }, learn=False)
            self.assertEqual(r2['mathematical_disposition'], 'PROVED', r2)
            # Distinct real roots: -2, -sqrt(2), 1, +sqrt(2) => 4 distinct real roots
            self.assertEqual(r2['certificate']['claim']['total_real_roots'], 4)

            # 3. No real roots: x^2 + 1 = 0
            r3 = eng.solve({
                'schema': sturm_roots_solver.TASK,
                'poly': [1, 0, 1],
                'max_width': [1, 100],
            }, learn=False)
            self.assertEqual(r3['mathematical_disposition'], 'PROVED')
            self.assertEqual(r3['certificate']['claim']['total_real_roots'], 0)

            # Hostile tamper 1: falsify total_real_roots and rehash -> MUST REJECT
            bad = copy.deepcopy(r1['certificate'])
            bad['claim']['total_real_roots'] = 2
            rep_bad = eng.verify(_rehash(bad))
            self.assertEqual(rep_bad['mathematical_disposition'], 'SOURCE_UNTRUSTED')

            # Hostile tamper 2: shift interval off root so signs match + rehash -> MUST REJECT
            bad2 = copy.deepcopy(r1['certificate'])
            bad2['claim']['isolating_intervals'][0] = [[2, 1], [3, 1]]
            self.assertEqual(eng.verify(_rehash(bad2))['mathematical_disposition'], 'SOURCE_UNTRUSTED')

    def test_03_lattice_lll_and_integer_relations_with_tamper(self):
        with MathEngine() as eng:
            # Classic LLL example from Lenstra-Lenstra-Lovasz
            r1 = eng.solve({
                'schema': lattice_lll_solver.TASK,
                'op': 'lll_reduce',
                'basis': [[1, 1, 1], [-1, 0, 2], [3, 5, 6]],
                'delta': [3, 4],
            }, learn=False)
            self.assertEqual(r1['mathematical_disposition'], 'PROVED', r1)
            self.assertTrue(r1['proof_authority']['replay_accepted'])
            self.assertEqual(eng.verify(r1['certificate'])['mathematical_disposition'], 'PROVED')

            # Integer relation discovery: 1*(3/7) + 1*(5/14) - 1*(11/14) = 0
            r2 = eng.solve({
                'schema': lattice_lll_solver.TASK,
                'op': 'integer_relation',
                'values': [[3, 7], [5, 14], [11, 14]],
            }, learn=False)
            self.assertEqual(r2['mathematical_disposition'], 'PROVED', r2)
            rel = r2['certificate']['witness']['relation_coeffs']
            self.assertTrue(any(v != 0 for v in rel))
            self.assertEqual(rel[0] * 6 + rel[1] * 5 + rel[2] * 11, 0)

            # Hostile tamper: scale row 0 of U by 2 (breaks |det(U)| = 1) and scale reduced_basis row 0 by 2 -> MUST REJECT
            bad = copy.deepcopy(r1['certificate'])
            bad['witness']['unimodular_transform'][0] = [2 * x for x in bad['witness']['unimodular_transform'][0]]
            bad['claim']['reduced_basis'][0] = [2 * x for x in bad['claim']['reduced_basis'][0]]
            rep_bad = eng.verify(_rehash(bad))
            self.assertEqual(rep_bad['mathematical_disposition'], 'SOURCE_UNTRUSTED')

    def test_04_recurrence_gf_and_companion_binary_squaring_with_tamper(self):
        with MathEngine() as eng:
            # Fibonacci F_100 = 354224848179261915075
            r1 = eng.solve({
                'schema': recurrence_gf_solver.TASK,
                'coeffs': [1, 1],
                'initial': [0, 1],
                'target_n': 100,
            }, learn=False)
            self.assertEqual(r1['mathematical_disposition'], 'PROVED', r1)
            self.assertEqual(r1['certificate']['claim']['a_target_n'], [354224848179261915075, 1])
            self.assertEqual(r1['certificate']['claim']['gf_num'], [[0, 1], [1, 1]])
            self.assertEqual(r1['certificate']['claim']['gf_den'], [[1, 1], [-1, 1], [-1, 1]])
            self.assertEqual(eng.verify(r1['certificate'])['mathematical_disposition'], 'PROVED')

            # Hostile tamper 1: alter F_100 by +1 + rehash -> MUST REJECT
            bad = copy.deepcopy(r1['certificate'])
            bad['claim']['a_target_n'] = [354224848179261915076, 1]
            self.assertEqual(eng.verify(_rehash(bad))['mathematical_disposition'], 'SOURCE_UNTRUSTED')

            # Hostile tamper 2: corrupt GF numerator + rehash -> MUST REJECT
            bad2 = copy.deepcopy(r1['certificate'])
            bad2['claim']['gf_num'] = [[1, 1], [1, 1]]
            self.assertEqual(eng.verify(_rehash(bad2))['mathematical_disposition'], 'SOURCE_UNTRUSTED')

    def test_05_spectral_graph_and_maxflow_duality_with_tamper(self):
        k4_edges = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]
        c4_edges = [[0, 1], [1, 2], [2, 3], [3, 0]]
        c5_edges = [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0]]
        with MathEngine() as eng:
            # 1. K4 spanning trees = 16 & charpoly: lambda^4 - 6 lambda^2 - 8 lambda - 3
            rt = eng.solve({
                'schema': spectral_graph_solver.TASK,
                'op': 'charpoly_and_trees',
                'n_vertices': 4,
                'edges': k4_edges,
            }, learn=False)
            self.assertEqual(rt['mathematical_disposition'], 'PROVED', rt)
            self.assertEqual(rt['certificate']['claim']['spanning_trees'], 16)
            self.assertEqual(rt['certificate']['claim']['adj_charpoly'], [-3, -8, -6, 0, 1])

            # 2. C4 bipartite (is_bipartite=True) & C5 non-bipartite with 5-cycle witness
            rb1 = eng.solve({
                'schema': spectral_graph_solver.TASK,
                'op': 'bipartite_certificate',
                'n_vertices': 4,
                'edges': c4_edges,
            }, learn=False)
            self.assertEqual(rb1['mathematical_disposition'], 'PROVED')
            self.assertTrue(rb1['certificate']['claim']['is_bipartite'])

            rb2 = eng.solve({
                'schema': spectral_graph_solver.TASK,
                'op': 'bipartite_certificate',
                'n_vertices': 5,
                'edges': c5_edges,
            }, learn=False)
            self.assertEqual(rb2['mathematical_disposition'], 'REFUTED')
            self.assertFalse(rb2['certificate']['claim']['is_bipartite'])
            self.assertEqual(len(rb2['certificate']['witness']['odd_cycle']), 5)

            # 3. Exact rational Max-Flow = Min-Cut strong duality (CLRS classic 6-node network, max_flow = 23)
            caps = [
                [0, 1, 16], [0, 2, 13], [1, 2, 10], [1, 3, 12],
                [2, 1, 4], [2, 4, 14], [3, 2, 9], [3, 5, 20],
                [4, 3, 7], [4, 5, 4],
            ]
            rf = eng.solve({
                'schema': spectral_graph_solver.TASK,
                'op': 'max_flow_min_cut',
                'n_vertices': 6,
                'source': 0,
                'sink': 5,
                'capacities': caps,
            }, learn=False)
            self.assertEqual(rf['mathematical_disposition'], 'PROVED', rf)
            self.assertEqual(rf['certificate']['claim']['max_flow'], [23, 1])

            # Hostile tamper 1: falsify K4 spanning trees to 15 + rehash -> MUST REJECT
            bad_t = copy.deepcopy(rt['certificate'])
            bad_t['claim']['spanning_trees'] = 15
            self.assertEqual(eng.verify(_rehash(bad_t))['mathematical_disposition'], 'SOURCE_UNTRUSTED')

            # Hostile tamper 2: falsify max_flow to 24 + rehash -> MUST REJECT
            bad_f = copy.deepcopy(rf['certificate'])
            bad_f['claim']['max_flow'] = [24, 1]
            self.assertEqual(eng.verify(_rehash(bad_f))['mathematical_disposition'], 'SOURCE_UNTRUSTED')

    def test_06_move37_countermodel_hunt_honest_open_and_tamper(self):
        with MathEngine() as eng:
            # 1. Refute commutativity of 2x2 integer matrices: A*B = B*A -> REFUTED
            r1 = eng.solve({
                'schema': countermodel_hunt_solver.TASK,
                'domain': 'matrix_2x2_Z',
                'variables': ['A', 'B'],
                'premises': [],
                'conclusion': {
                    'op': 'eq',
                    'left': {'op': 'mul', 'left': {'op': 'var', 'name': 'A'}, 'right': {'op': 'var', 'name': 'B'}},
                    'right': {'op': 'mul', 'left': {'op': 'var', 'name': 'B'}, 'right': {'op': 'var', 'name': 'A'}},
                },
                'search_bound': 1,
                'max_candidates': 2000,
            }, learn=False)
            self.assertEqual(r1['mathematical_disposition'], 'REFUTED', r1)
            self.assertTrue(r1['proof_authority']['replay_accepted'])
            self.assertEqual(eng.verify(r1['certificate'])['mathematical_disposition'], 'REFUTED')

            # 2. Refute zero-divisor freedom in Z/6Z: a*b = 0 -> (a = 0 or b = 0)
            r2 = eng.solve({
                'schema': countermodel_hunt_solver.TASK,
                'domain': 'Z_mod_m',
                'modulus': 6,
                'variables': ['a', 'b'],
                'premises': [
                    {
                        'op': 'eq',
                        'left': {'op': 'mul', 'left': {'op': 'var', 'name': 'a'}, 'right': {'op': 'var', 'name': 'b'}},
                        'right': {'op': 'const', 'value': 0},
                    },
                ],
                'conclusion': {
                    'op': 'or',
                    'args': [
                        {'op': 'eq', 'left': {'op': 'var', 'name': 'a'}, 'right': {'op': 'const', 'value': 0}},
                        {'op': 'eq', 'left': {'op': 'var', 'name': 'b'}, 'right': {'op': 'const', 'value': 0}},
                    ],
                },
                'search_bound': 6,
                'max_candidates': 500,
            }, learn=False)
            self.assertEqual(r2['mathematical_disposition'], 'REFUTED', r2)

            # 3. True conjecture a + b = b + a over Z -> MUST return honest UNRESOLVED (NEVER PROVED!)
            r3 = eng.solve({
                'schema': countermodel_hunt_solver.TASK,
                'domain': 'Z',
                'variables': ['a', 'b'],
                'premises': [],
                'conclusion': {
                    'op': 'eq',
                    'left': {'op': 'add', 'left': {'op': 'var', 'name': 'a'}, 'right': {'op': 'var', 'name': 'b'}},
                    'right': {'op': 'add', 'left': {'op': 'var', 'name': 'b'}, 'right': {'op': 'var', 'name': 'a'}},
                },
                'search_bound': 3,
                'max_candidates': 100,
            }, learn=False)
            self.assertEqual(r3['mathematical_disposition'], 'UNRESOLVED', r3)
            self.assertEqual(r3['disposition'], 'OPEN_NO_COUNTERMODEL_IN_BOX')

            # Hostile tamper: replace countermodel with commuting matrices I, I + rehash -> MUST REJECT
            bad = copy.deepcopy(r1['certificate'])
            bad['witness']['assignment'] = {'A': [[1, 0], [0, 1]], 'B': [[1, 0], [0, 1]]}
            self.assertEqual(eng.verify(_rehash(bad))['mathematical_disposition'], 'SOURCE_UNTRUSTED')

    def test_07_v21_dsl_routing(self):
        queries = [
            ('sturm: x^3 - 2 = 0 tol 1/10000', 'PROVED'),
            ('lll: [[1,1,1],[-1,0,2],[3,5,6]]', 'PROVED'),
            ('recurrence: coeffs [1,1] init [0,1] n 50', 'PROVED'),
            ('graph_trees: [[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]]', 'PROVED'),
            ('graph_charpoly: [[0,1,1],[1,0,1],[1,1,0]]', 'PROVED'),
            ('graph_bipartite: [[0,1,0,1],[1,0,1,0],[0,1,0,1],[1,0,1,0]]', 'PROVED'),
        ]
        with MathEngine() as eng:
            for q, exp in queries:
                out = eng.solve({'schema': math_dsl_router.TASK, 'query': q}, learn=False)
                self.assertEqual(out['mathematical_disposition'], exp, (q, out))
                self.assertTrue(out['proof_authority']['replay_accepted'], (q, out))

    def test_08_extension_scaffolder_auditor_and_hostile_rejection(self):
        # 1. Built-in reference extension passes full audit + tamper tests
        ref_res = vext.verify_extension(REPO_ROOT / 'extensions' / 'quadratic_reciprocity', run_tests=True)
        self.assertEqual(ref_res['status'], 'PASS', ref_res)

        # 2. Scaffold a brand-new temp extension -> MUST PASS audit
        with tempfile.TemporaryDirectory(prefix='me_v21_ext_') as tmp:
            tmp_root = Path(tmp)
            scaf_out = scaf.scaffold_extension('toy_gauss', extensions_dir=tmp_root)
            ext_dir = Path(scaf_out['extension_dir'])
            ok_res = vext.verify_extension(ext_dir, run_tests=False)
            self.assertEqual(ok_res['status'], 'PASS', ok_res)

            # 3. Hostile extension whose checker tries `import os` -> MUST REJECT BEFORE EXECUTION
            chk_path = ext_dir / 'checker.py'
            chk_path.write_text('import os\n' + chk_path.read_text(encoding='utf-8'), encoding='utf-8')
            bad_res = vext.verify_extension(ext_dir, run_tests=False)
            self.assertEqual(bad_res['status'], 'FAIL')
            self.assertFalse(bad_res['ast_audit_ok'])
            self.assertTrue(any('CHECKER_FORBIDDEN_IMPORT:os' in v for v in bad_res['violations']))

            # 4. Hostile extension whose checker imports solver -> MUST REJECT
            chk_path.write_text('import solver\n', encoding='utf-8')
            bad_res2 = vext.verify_extension(ext_dir, run_tests=False)
            self.assertEqual(bad_res2['status'], 'FAIL')
            self.assertTrue(any('CHECKER_IMPORTS_SOLVER' in v or 'CHECKER_FORBIDDEN_IMPORT' in v for v in bad_res2['violations']))

    def test_09_mcp_server_stdio_jsonrpc_roundtrip(self):
        requests = [
            {'jsonrpc': '2.0', 'id': 1, 'method': 'initialize', 'params': {'protocolVersion': '2024-11-05'}},
            {'jsonrpc': '2.0', 'method': 'notifications/initialized'},
            {'jsonrpc': '2.0', 'id': 2, 'method': 'tools/list'},
            {'jsonrpc': '2.0', 'id': 3, 'method': 'resources/list'},
            {'jsonrpc': '2.0', 'id': 4, 'method': 'tools/call', 'params': {'name': 'math_doctor', 'arguments': {}}},
            {'jsonrpc': '2.0', 'id': 5, 'method': 'tools/call', 'params': {'name': 'math_ask', 'arguments': {'query': 'sturm: x^3 - 2 = 0 tol 1/1000'}}},
            {'jsonrpc': '2.0', 'id': 6, 'method': 'tools/call', 'params': {'name': 'math_capabilities', 'arguments': {'search': 'sturm'}}},
            {'jsonrpc': '2.0', 'id': 7, 'method': 'tools/call', 'params': {
                'name': 'math_countermodel_hunt',
                'arguments': {
                    'domain': 'matrix_2x2_Z',
                    'variables': ['A', 'B'],
                    'premises': [],
                    'conclusion': {
                        'op': 'eq',
                        'left': {'op': 'mul', 'left': {'op': 'var', 'name': 'A'}, 'right': {'op': 'var', 'name': 'B'}},
                        'right': {'op': 'mul', 'left': {'op': 'var', 'name': 'B'}, 'right': {'op': 'var', 'name': 'A'}},
                    },
                    'search_bound': 1,
                    'max_candidates': 1000,
                },
            }},
        ]
        stdin_payload = '\n'.join(json.dumps(r) for r in requests) + '\n'
        proc = subprocess.run(
            [sys.executable, str(REPO_ROOT / 'mcp_server.py')],
            input=stdin_payload,
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        lines = [ln for ln in proc.stdout.splitlines() if ln.strip()]
        resps = {json.loads(ln)['id']: json.loads(ln) for ln in lines}
        self.assertEqual(set(resps.keys()), {1, 2, 3, 4, 5, 6, 7})

        self.assertEqual(resps[1]['result']['serverInfo']['name'], 'math-engine-v2.1')
        tool_names = {t['name'] for t in resps[2]['result']['tools']}
        self.assertIn('math_ask', tool_names)
        self.assertIn('math_solve', tool_names)
        self.assertIn('math_verify', tool_names)
        self.assertIn('math_countermodel_hunt', tool_names)
        self.assertIn('math_scaffold_extension', tool_names)
        self.assertEqual(len(tool_names), 10)
        self.assertEqual(len(resps[3]['result']['resources']), 3)

        doc = json.loads(resps[4]['result']['content'][0]['text'])
        self.assertGreaterEqual(doc['capabilities_core'], 64)
        self.assertGreaterEqual(doc['capabilities_extensions'], 1)

        sturm_out = json.loads(resps[5]['result']['content'][0]['text'])
        self.assertEqual(sturm_out['mathematical_disposition'], 'PROVED')
        self.assertTrue(sturm_out['proof_authority']['replay_accepted'])

        caps = json.loads(resps[6]['result']['content'][0]['text'])
        self.assertGreaterEqual(caps['count'], 1)

        cm = json.loads(resps[7]['result']['content'][0]['text'])
        self.assertEqual(cm['mathematical_disposition'], 'REFUTED')
        self.assertTrue(cm['proof_authority']['replay_accepted'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
