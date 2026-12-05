#!/usr/bin/env python3
"""PR-003 (Pillar C Unified Proof DAG + Pillar D Live Lean 4 Core + Killer Demo) Test Suite."""
from __future__ import annotations
from pathlib import Path
import ast
import copy
import sys
import unittest

ENGINE_DIR = Path(__file__).resolve().parent.parent
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.native_brain import MathEngine
from math_cipher import fast_kernel_bridge as fkb
from math_cipher import unified_proof_dag as upd
from math_cipher import unified_proof_dag_checker as updc
from math_cipher import lean4_v2_bridge as l4v2
from benchmarks import run_banana4_killer_demo as demo


def _rehash(cert):
    c = copy.deepcopy(cert)
    c['sha256'] = fkb._digest({k: v for k, v in c.items() if k != 'sha256'})
    return c


class TestPR003PillarsCD(unittest.TestCase):
    def test_01_pillar_c_checker_isolation_and_registry(self):
        src = (ENGINE_DIR / 'math_cipher' / 'unified_proof_dag_checker.py').read_text(encoding='utf-8')
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn('unified_proof_dag', alias.name)
                    self.assertNotIn('fast_kernel', alias.name)
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ''
                self.assertNotEqual(mod, 'unified_proof_dag')
                self.assertNotIn('fast_kernel', mod)

        with MathEngine() as eng:
            mf = {c['request_schema']: c for c in eng.capability_manifest()}
            self.assertGreaterEqual(len(mf), 48)
            self.assertEqual(mf[upd.TASK]['checker_module'], 'math_cipher.unified_proof_dag_checker')
            self.assertIn(l4v2.REQUEST, mf)

    def test_02_cross_theory_z_q_r_pillar_a_b_dag_and_negative_controls(self):
        pres_src = {
            'schema': 'MATH_ENGINE_GOAL_IR_V1',
            'signature': {'sorts': {'Z': 'integer'}, 'constants': {}, 'functions': {}, 'predicates': {}},
            'definitions': {}, 'parameters': {}, 'assumptions': {},
            'statement': {
                'op': 'forall', 'var': 'x', 'sort': 'Z',
                'body': {'op': 'exists', 'var': 'y', 'sort': 'Z',
                         'body': {'op': 'eq', 'args': [{'op': 'var', 'name': 'y'}, {'op': 'add', 'args': [{'op': 'var', 'name': 'x'}, {'op': 'num', 'sort': 'Z', 'value': 1}]}]}},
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
                             {'op': 'lt', 'args': [{'op': 'var', 'name': 'a'}, {'op': 'var', 'name': 'b'}]},
                             {'op': 'exists', 'var': 'm', 'sort': 'Q',
                              'body': {'op': 'and', 'args': [
                                  {'op': 'lt', 'args': [{'op': 'var', 'name': 'a'}, {'op': 'var', 'name': 'm'}]},
                                  {'op': 'lt', 'args': [{'op': 'var', 'name': 'm'}, {'op': 'var', 'name': 'b'}]},
                              ]}},
                         ]}},
            },
        }

        with MathEngine() as eng:
            cz = eng.solve({'schema': 'MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1', 'source': pres_src}, learn=False)['certificate']
            cq = eng.solve({'schema': 'MATH_ENGINE_QA02B_LINEAR_RATIONAL_REQUEST_V1', 'source': rat_src}, learn=False)['certificate']
            ce = eng.solve({'schema': fkb.BALL_TASK, 'op': 'exp_enclosure', 'x': [2, 1], 'precision_bits': 128}, learn=False)['certificate']

            dag_res = eng.solve({
                'schema': upd.TASK,
                'nodes': [
                    {'rule': 'LEAF_QA02A_PRESBURGER', 'certificate': cz},
                    {'rule': 'LEAF_QA02B_RATIONAL', 'certificate': cq},
                    {'rule': 'EMBED_Z_TO_Q_ORDER', 'lhs': 7, 'rhs': 8, 'op': '<'},
                    {'rule': 'EMBED_Q_TO_R_ORDER', 'lhs': [7, 1], 'rhs': [15, 2], 'op': '<'},
                    {'rule': 'LEAF_PILLAR_B_BALL', 'certificate': ce},
                    {'rule': 'BALL_TO_REAL_INEQ', 'source_node': 4, 'lower_bound': [7, 1], 'upper_bound': [15, 2], 'strict': True},
                    {'rule': 'CONJUNCTION', 'parents': [0, 1, 2, 3, 5]},
                ],
                'root': 6,
            }, learn=False)
            self.assertEqual(dag_res['mathematical_disposition'], 'PROVED')
            self.assertEqual(
                set(dag_res['replay']['theories_composed']),
                {'Z_PRESBURGER', 'Q_LINEAR', 'EMBED_Z_TO_Q', 'EMBED_Q_TO_R', 'PILLAR_B_EXP_ENCLOSURE', 'BRIDGE_BALL_TO_R'},
            )

            # Negative control 1: orphan node (not reachable from root) -> MUST REJECT
            bad_orphan = copy.deepcopy(dag_res['certificate'])
            bad_orphan['nodes'][-1]['parents'] = [0, 1, 2, 5]  # drops node 3!
            r1 = eng.verify(_rehash(bad_orphan))
            self.assertEqual(r1['disposition'], 'REJECTED_INVALID_V2_PROOF_DAG')
            self.assertEqual(r1['reason'], 'DAG_UNUSED_ORPHAN_NODE')

            # Negative control 2: false BALL_TO_REAL_INEQ (claiming e^2 > 8) -> MUST REJECT
            bad_ineq = eng.solve({
                'schema': upd.TASK,
                'nodes': [
                    {'rule': 'LEAF_PILLAR_B_BALL', 'certificate': ce},
                    {'rule': 'BALL_TO_REAL_INEQ', 'source_node': 0, 'lower_bound': [8, 1], 'upper_bound': [9, 1], 'strict': True},
                ],
                'root': 1,
            }, learn=False)
            self.assertEqual(bad_ineq['disposition'], 'FAIL_CLOSED')
            self.assertEqual(bad_ineq['reason'], 'DAG_BALL_STRICT_INEQ_NOT_ENTAILED')

            # Negative control 3: false order embedding 9 < 8 -> MUST REJECT
            bad_emb = eng.solve({
                'schema': upd.TASK,
                'nodes': [{'rule': 'EMBED_Z_TO_Q_ORDER', 'lhs': 9, 'rhs': 8, 'op': '<'}],
                'root': 0,
            }, learn=False)
            self.assertEqual(bad_emb['disposition'], 'FAIL_CLOSED')
            self.assertEqual(bad_emb['reason'], 'DAG_EMBED_ORDER_FALSE')

    def test_03_live_lean4_core_ideal_membership_and_tamper(self):
        g1 = [{'exp': [2, 0, 0], 'coeff': [1, 1]}, {'exp': [0, 1, 0], 'coeff': [-1, 1]}]
        g2 = [{'exp': [3, 0, 0], 'coeff': [1, 1]}, {'exp': [0, 0, 1], 'coeff': [-1, 1]}]
        target = [{'exp': [0, 3, 0], 'coeff': [1, 1]}, {'exp': [0, 0, 2], 'coeff': [-1, 1]}]

        with MathEngine() as eng:
            im = eng.solve({
                'schema': fkb.POLY_TASK, 'op': 'ideal_membership',
                'variables': ['x', 'y', 'z'], 'target': target, 'generators': [g1, g2],
            }, learn=False)['certificate']

            has_lean = l4v2.is_lean_available()
            l_res = eng.solve({
                'schema': l4v2.REQUEST, 'native_certificate': im,
                'mode': 'execute_kernel' if has_lean else 'source_only', 'timeout_seconds': 30,
            }, learn=False)
            self.assertTrue(l_res['proof_authority']['native_v0_replayed'])
            self.assertNotIn('sorry', l_res['receipt']['lean_source'])
            if has_lean:
                self.assertEqual(l_res['mathematical_disposition'], 'PROVED')
                self.assertTrue(l_res['kernel']['lean_kernel_accepted'])
                self.assertTrue(l_res['kernel']['zero_sorry'])
                self.assertTrue(l_res['kernel']['standard_axioms_only'])
                rep = eng.verify(l_res['receipt'])
                self.assertEqual(rep['disposition'], 'CERTIFIED_LEAN4_V2_REPLAYED')
                self.assertTrue(rep['lean_kernel_accepted'])
            else:
                rep = l4v2.verify_receipt(l_res['receipt'], execute=False)
                self.assertEqual(rep['disposition'], 'LEAN4_V2_KERNEL_PENDING')
                self.assertEqual(rep['native_replay']['disposition'], 'CERTIFIED_POLY_SYZYGY_REPLAYED')

            # Tampered Lean receipt (rehashed) -> MUST REJECT regardless of external binary
            bad = copy.deepcopy(l_res['receipt'])
            bad['lean_source'] = bad['lean_source'].replace('grind', 'sorry')
            bad = _rehash(bad)
            r_bad = eng.verify(bad)
            self.assertEqual(r_bad['disposition'], 'REJECTED_INVALID_LEAN4_RECEIPT')
            self.assertEqual(r_bad['reason'], 'LEAN_V2_RECEIPT_SOURCE_TAMPER')

    def test_04_killer_banana4_demo_end_to_end(self):
        has_lean = l4v2.is_lean_available()
        out = demo.run_benchmark(verify_lean=has_lean, run_tamper_controls=True)
        expected_status = 'ALL_PILLARS_GRADE_C_VERIFIED' if has_lean else 'NATIVE_GRADE_C_LEAN_PENDING'
        self.assertEqual(out['overall_status'], expected_status)
        self.assertTrue(out['tamper_controls']['all_tamper_controls_rejected'])
        if has_lean:
            self.assertTrue(out['stages']['pillar_d_lean4']['zero_sorry'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
