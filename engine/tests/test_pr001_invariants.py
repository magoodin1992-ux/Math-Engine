#!/usr/bin/env python3
"""PR-001 (V2-DUD-01) Independent Invariant & Negative Tamper Verification Suite.

Verifies all 4 operating invariants after PR-001:
  1. Private Vault Quarantine: zero ToR files, references, capabilities, or SQLite tables in engine/.
  2. Strict Solver/Checker Separation: weighted_ibp_checker.py has zero imports from weighted_ibp.py,
     independently replays valid multi-diagonal banana fluxes, and rejects rehashed forgeries.
  3. QA-02a & QA-02b Soundness + RAM Amortization: valid proofs pass, forged traces/claims fail closed,
     and math_rational_qe_checker.norm() no longer triggers unamortized /proc reads per Bound.
  4. Unified Capability Registry + Undecidability Honesty + Lean Axiom/Sorry Audit Gate.
"""
from __future__ import annotations
from pathlib import Path
import ast
import copy
import re
import sqlite3
import sys
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
REPO_ROOT = ENGINE_DIR.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.native_brain import MathEngine
from math_cipher import weighted_ibp, weighted_ibp_checker, e06_boundaries
import math_lean_bridge
import math_memory_guard
import math_presburger_qe
import math_presburger_qe_checker
import math_rational_qe
import math_rational_qe_checker
import math_transformations


def _V(name):
    return {'op': 'var', 'name': name}


def _N(val, sort='Z'):
    return {'op': 'num', 'sort': sort, 'value': val}


class TestPR001Invariants(unittest.TestCase):
    def test_01_private_vault_quarantine_zero_leaks(self):
        # No tor_*.py or problems/ToR anywhere inside engine/
        tor_files = list(ENGINE_DIR.rglob('tor_*.py'))
        self.assertEqual(tor_files, [], f'Found unquarantined tor_*.py files: {tor_files}')
        self.assertFalse((ENGINE_DIR / 'problems' / 'ToR').exists())

        # Quarantined assets preserved outside engine/ in dev repo, or cleanly excluded in public Core zip
        vault_root = REPO_ROOT / 'private_vault'
        if vault_root.exists():
            quarantined = list((vault_root / 'tor' / 'modules').glob('tor_*.py'))
            self.assertEqual(len(quarantined), 83)
            self.assertTrue((vault_root / 'tor' / 'docs' / 'TOR_MATH_ENGINE_INTEGRATION.md').is_file())
        else:
            self.assertTrue(
                (REPO_ROOT / 'RELEASE_MANIFEST_V2_1.json').is_file()
                or (REPO_ROOT / 'RELEASE_MANIFEST_V2.json').is_file()
            )

        # Zero textual references to tor_ or ToR in engine Python/JSON/MD files (excluding tests/)
        pattern = re.compile(r'\btor_|ToR')
        hits = []
        for path in ENGINE_DIR.rglob('*'):
            if not path.is_file() or 'tests' in path.parts or path.suffix in ('.sqlite', '.pyc'):
                continue
            text = path.read_text(encoding='utf-8', errors='ignore')
            if pattern.search(text):
                hits.append(str(path.relative_to(ENGINE_DIR)))
        self.assertEqual(hits, [], f'Found Private Vault references in Core: {hits}')

        # Zero ToR tables in sanitized MATH_ENGINE_LEARNING.sqlite
        db_path = ENGINE_DIR / 'knowledge' / 'MATH_ENGINE_LEARNING.sqlite'
        con = sqlite3.connect(str(db_path))
        try:
            tables = {r[0] for r in con.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            for forbidden in ('tor_recursive_proof_events', 'tor_frontier_events', 'tor_tensor_events'):
                self.assertNotIn(forbidden, tables)
        finally:
            con.close()

        # Core MathEngine status, verify_learning, and manifest clean
        with MathEngine() as eng:
            st = eng.status()
            self.assertEqual(st['variational_geometry_knowledge']['status'], 'VERIFIED')
            self.assertEqual(st['variational_geometry_knowledge']['admitted_proofs'], 14)
            vl = eng.verify_learning()
            self.assertEqual(vl['shared_native_knowledge']['revision'], 19)
            self.assertEqual(vl['shared_native_knowledge']['method_records_currently_effective'], 1)
            mf = eng.capability_manifest()
            for row in mf:
                self.assertNotIn('tor_', row['source_module'])
                self.assertNotIn('TOR', row['request_schema'])
                self.assertNotEqual(row['family'], 'ToR_AND_GEOMETRY')

    def test_02_weighted_ibp_independent_checker_and_tamper_rejection(self):
        # AST check: weighted_ibp_checker.py MUST NOT import weighted_ibp
        checker_src = (ENGINE_DIR / 'math_cipher' / 'weighted_ibp_checker.py').read_text(encoding='utf-8')
        tree = ast.parse(checker_src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn('weighted_ibp', alias.name)
            elif isinstance(node, ast.ImportFrom):
                self.assertNotIn('weighted_ibp', node.module or '')

        with MathEngine() as eng:
            row = next(c for c in eng.capability_manifest() if c['request_schema'] == weighted_ibp.TASK)
            self.assertEqual(row['source_module'], 'math_cipher.weighted_ibp')
            self.assertEqual(row['checker_module'], 'math_cipher.weighted_ibp_checker')
            self.assertNotEqual(row['source_sha256'], row['checker_sha256'])

            task = {
                'schema': weighted_ibp.TASK,
                'action': 'derive',
                'edge_count': 5,
                'zero_masses': [0, 3],
                'flux': [
                    {
                        'loop': 2,
                        'vector': 1,
                        'indices': [1, 1, 2, 1, 1],
                        'numerator': [
                            {'coefficient': [5, 3], 'pairs': [[1, 1], [1, 1], [2, 2], [0, 4]]},
                            {'coefficient': [-2, 1], 'pairs': [[3, 3], [0, 2]]},
                        ],
                    }
                ],
            }
            out = eng.solve(task, learn=False)
            self.assertEqual(out['disposition'], 'CERTIFIED_SOURCE_RELATION')
            rep = eng.verify(out['certificate'])
            self.assertEqual(rep['disposition'], 'CERTIFIED_SOURCE_RELATION_REPLAYED')
            self.assertFalse(rep['solver_shared_logic'])

            # Negative control 1: rehashed coefficient tamper
            bad1 = copy.deepcopy(out['certificate'])
            bad1['relation'][0]['coefficient'] = [1234567, 1]
            bad1['sha256'] = weighted_ibp.sha({k: v for k, v in bad1.items() if k != 'sha256'})
            r1 = eng.verify(bad1)
            self.assertEqual(r1['disposition'], 'REJECTED_INVALID_IBP_CERTIFICATE')
            self.assertEqual(r1['reason'], 'IBP_CERT_SOURCE_MISMATCH')

            # Negative control 2: rehashed scope tamper
            bad2 = copy.deepcopy(out['certificate'])
            bad2['meaning'] = 'FORGED_COMPLETE_INTEGRAL_QUOTIENT'
            bad2['sha256'] = weighted_ibp.sha({k: v for k, v in bad2.items() if k != 'sha256'})
            r2 = eng.verify(bad2)
            self.assertEqual(r2['disposition'], 'REJECTED_INVALID_IBP_CERTIFICATE')
            self.assertEqual(r2['reason'], 'IBP_CERT_SCOPE_TAMPER')

    def test_03_qa02a_and_qa02b_via_unified_registry_and_ram_amortization(self):
        pres_src = {
            'schema': 'MATH_ENGINE_GOAL_IR_V1',
            'signature': {'sorts': {'Z': 'integer'}, 'constants': {}, 'functions': {}, 'predicates': {}},
            'definitions': {}, 'parameters': {}, 'assumptions': {},
            'statement': {
                'op': 'forall', 'var': 'x', 'sort': 'Z',
                'body': {
                    'op': 'exists', 'var': 'y', 'sort': 'Z',
                    'body': {'op': 'and', 'args': [
                        {'op': 'le', 'args': [{'op': 'mul', 'args': [_N(2), _V('y')]}, {'op': 'add', 'args': [_V('x'), _N(1)]}]},
                        {'op': 'ge', 'args': [{'op': 'mul', 'args': [_N(2), _V('y')]}, _V('x')]},
                    ]},
                },
            },
        }
        rat_src = {
            'schema': 'MATH_ENGINE_GOAL_IR_V1',
            'signature': {'sorts': {'Q': 'rational'}, 'constants': {}, 'functions': {}, 'predicates': {}},
            'definitions': {}, 'parameters': {}, 'assumptions': {},
            'statement': {
                'op': 'forall', 'var': 'a', 'sort': 'Q',
                'body': {'op': 'forall', 'var': 'b', 'sort': 'Q',
                'body': {'op': 'implies', 'args': [
                    {'op': 'lt', 'args': [_V('a'), _V('b')]},
                    {'op': 'exists', 'var': 'u', 'sort': 'Q', 'body':
                     {'op': 'exists', 'var': 'v', 'sort': 'Q', 'body': {'op': 'and', 'args': [
                         {'op': 'lt', 'args': [_V('a'), _V('u')]},
                         {'op': 'lt', 'args': [_V('u'), _V('v')]},
                         {'op': 'lt', 'args': [_V('v'), _V('b')]},
                     ]}}},
                ]}},
            },
        }

        with MathEngine() as eng:
            # Verify modern schemas are registered in unified capability_manifest
            schemas = {c['request_schema'] for c in eng.capability_manifest()}
            for required in (
                'MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1',
                'MATH_ENGINE_QA02B_LINEAR_RATIONAL_REQUEST_V1',
                'MATH_ENGINE_QA03_CONSTRUCTIVE_WITNESS_REQUEST_V1',
                'MATH_ENGINE_QA04B_REASONING_GRAPH_REQUEST_V1',
                'MATH_ENGINE_COMPOSED_PROOF_REQUEST_V1',
                'MATH_ENGINE_TRANSFORMATION_REQUEST_V1',
                'MATH_ENGINE_LEAN4_EXPORT_REQUEST_V1',
            ):
                self.assertIn(required, schemas)

            # Live solve + verify via unified MathEngine.solve / verify
            out_z = eng.solve({'schema': 'MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1', 'source': pres_src}, learn=False)
            self.assertEqual(out_z['mathematical_disposition'], 'PROVED')
            self.assertEqual(eng.verify(out_z['certificate'])['mathematical_disposition'], 'PROVED')

            bad_z = copy.deepcopy(out_z['certificate'])
            bad_z['claim'] = 'REFUTED'
            with self.assertRaises(ValueError):
                eng.verify(bad_z)

            out_q = eng.solve({'schema': 'MATH_ENGINE_QA02B_LINEAR_RATIONAL_REQUEST_V1', 'source': rat_src}, learn=False)
            self.assertEqual(out_q['mathematical_disposition'], 'PROVED')
            self.assertEqual(eng.verify(out_q['certificate'])['mathematical_disposition'], 'PROVED')

            bad_q = copy.deepcopy(out_q['certificate'])
            bad_q['reduced'] = []
            with self.assertRaises(ValueError):
                eng.verify(bad_q)

        # Verify norm() itself makes 0 require_ram() calls when ram is omitted (amortized in project/prune)
        calls = [0]
        orig = math_rational_qe_checker.require_ram
        def _count():
            calls[0] += 1
            return orig()
        math_rational_qe_checker.require_ram = _count
        try:
            for i in range(50):
                math_rational_qe_checker.norm({'x': i + 1}, i, False)
            self.assertEqual(calls[0], 0)
        finally:
            math_rational_qe_checker.require_ram = orig

    def test_04_undecidability_honesty_and_lean_axiom_audit_gate(self):
        # Undecidability boundary preserved
        h10 = e06_boundaries.boundary({'kind': 'classify_fragment', 'fragment': 'ARBITRARY_DIOPHANTINE_SOLVABILITY'})
        self.assertEqual(h10['disposition'], 'UNSUPPORTED_GENERAL_DECISION')
        self.assertTrue(h10['no_mathematical_conclusion'])

        # Lean axiom parser positive & negative controls
        ok0, ax0, _ = math_lean_bridge.audit_lean_axioms("'math_engine_portable' does not depend on any axioms\n")
        self.assertTrue(ok0)
        self.assertEqual(ax0, [])

        ok1, ax1, _ = math_lean_bridge.audit_lean_axioms(
            "'math_engine_portable' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        )
        self.assertTrue(ok1)
        self.assertEqual(ax1, ['propext', 'Classical.choice', 'Quot.sound'])

        # Negative controls: sorryAx, custom axiom, missing output, wrong theorem name
        bad_sorry, _, r_sorry = math_lean_bridge.audit_lean_axioms(
            "'math_engine_portable' depends on axioms: [propext, sorryAx]\n"
        )
        self.assertFalse(bad_sorry)
        self.assertIn('sorryAx', r_sorry)

        bad_custom, _, r_custom = math_lean_bridge.audit_lean_axioms(
            "'math_engine_portable' depends on axioms: [propext, my_fake_axiom]\n"
        )
        self.assertFalse(bad_custom)
        self.assertIn('my_fake_axiom', r_custom)

        bad_missing, _, _ = math_lean_bridge.audit_lean_axioms('')
        self.assertFalse(bad_missing)

        # execute_kernel rejects forbidden tokens before touching environment
        rej = math_lean_bridge.execute_kernel('theorem math_engine_portable : True := by sorry\n', 5)
        self.assertFalse(rej['lean_kernel_accepted'])
        self.assertEqual(rej['status'], 'LEAN_SOURCE_REJECTED_FORBIDDEN_TOKEN')

        # ME-DUD-14 remains honestly deferred when Lean binary/Mathlib absent
        with MathEngine() as eng:
            tr = eng.solve({
                'schema': math_transformations.REQUEST, 'budget': 16,
                'nodes': [
                    {'id': 'p', 'kind': 'polynomial', 'coefficients': [[1, 1], [0, 1], [1, 1]]},
                    {'id': 's', 'kind': 'substitution', 'source': 'p', 'slope': [-1, 1], 'shift': [0, 1]},
                    {'id': 'inv', 'kind': 'invariant', 'source': 'p', 'substitution': 's'},
                ],
                'root': 'inv',
            }, learn=False)
            self.assertEqual(tr['mathematical_disposition'], 'PROVED')
            exp = eng.solve({
                'schema': math_lean_bridge.REQUEST,
                'native_certificate': tr['certificate'],
                'mode': 'execute_kernel',
                'timeout_seconds': 5,
            }, learn=False)
            self.assertEqual(exp['mathematical_disposition'], 'UNRESOLVED')
            self.assertEqual(exp['portable_verification_status'], 'EXTERNAL_CHECKER_UNAVAILABLE')
            self.assertFalse(exp['proof_authority']['lean_kernel_accepted'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
