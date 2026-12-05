#!/usr/bin/env python3
"""PR-004A (V2-DUD-07): O(witness) Presburger & Automated QA-03 Skolem Synthesis Suite.

Verifies:
  1. Strict AST isolation: presburger_witness_checker.py has ZERO imports from
     any producer, bridge, fast_kernel, or subprocess module.
  2. The exact 3-variable quantified Presburger benchmark with mod-5 that
     OOM-hung v1.11.6 (`forall x,z in [0,100]. exists y. 2y>=x /\\ 3y>=z /\\
     2y<=x+z+60 /\\ 5|y`) is proved + independently replayed in milliseconds.
  3. Exact refutation (`REFUTED`) via Chvatal-Gomory INTEGRAL_CUT and GCD
     MODULAR_UNSAT obstructions, plus RESIDUE_SPLIT quantified proof.
  4. Automated QA-03 piecewise affine Skolem synthesis (`auto_synthesize_qa03`)
     for Z/N (Euclidean division & ceiling half) and Q (strict midpoint),
     independently certified by `math_quantified_witness_checker.verify()`.
  5. Rehashed adversarial negative controls (100% fail-closed rejection).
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
from math_cipher import presburger_witness_bridge as pwb
from math_cipher import presburger_witness_checker as pwc
import math_quantified_witness as qa03
import math_quantified_witness_checker as qa03_chk


def _lin(const=0, **coeffs):
    return {'const': const, 'coeffs': dict(coeffs)}


def _le(const=0, **coeffs):
    return {'op': 'le', 'expr': _lin(const, **coeffs)}


def _eq(const=0, **coeffs):
    return {'op': 'eq', 'expr': _lin(const, **coeffs)}


def _div(m, const=0, **coeffs):
    return {'op': 'divides', 'm': m, 'expr': _lin(const, **coeffs)}


def _rehash(cert):
    c = copy.deepcopy(cert)
    c['sha256'] = fkb._digest({k: v for k, v in c.items() if k != 'sha256'})
    return c


class TestPR004APresburgerWitness(unittest.TestCase):
    def test_01_strict_ast_isolation(self):
        src = (ENGINE_DIR / 'math_cipher' / 'presburger_witness_checker.py').read_text(encoding='utf-8')
        tree = ast.parse(src)
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    self.assertNotIn('fast_kernel', alias.name)
                    self.assertNotIn('presburger_witness_bridge', alias.name)
                    self.assertNotIn('subprocess', alias.name)
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ''
                self.assertNotIn('fast_kernel', mod)
                self.assertNotIn('presburger_witness_bridge', mod)
                self.assertNotIn('subprocess', mod)

    def test_02_v1116_oom_killer_3var_mod5_benchmark(self):
        # The exact formula that caused 3^60 NOT(DNF) OOM hang in v1.11.6:
        # forall x, z. (0<=x<=100 /\ 0<=z<=100) -> exists y. (2y>=x /\ 3y>=z /\ 2y<=x+z+60 /\ 5|y)
        formula = {
            'op': 'forall', 'var': 'x',
            'body': {
                'op': 'forall', 'var': 'z',
                'body': {
                    'op': 'implies',
                    'args': [
                        {'op': 'and', 'args': [
                            _le(0, x=-1),       # -x <= 0  (x >= 0)
                            _le(-100, x=1),     # x - 100 <= 0
                            _le(0, z=-1),       # -z <= 0  (z >= 0)
                            _le(-100, z=1),     # z - 100 <= 0
                        ]},
                        {
                            'op': 'exists', 'var': 'y',
                            'body': {'op': 'and', 'args': [
                                _le(0, x=1, y=-2),         # x - 2y <= 0  (2y >= x)
                                _le(0, z=1, y=-3),         # z - 3y <= 0  (3y >= z)
                                _le(-60, x=-1, z=-1, y=2), # 2y - x - z - 60 <= 0
                                _div(5, 0, y=1),           # 5 | y
                            ]},
                        },
                    ],
                },
            },
        }
        t0 = time.perf_counter()
        out = pwb.solve({'schema': pwb.TASK, 'formula': formula})
        dt_ms = (time.perf_counter() - t0) * 1000.0
        self.assertEqual(out['disposition'], 'CERTIFIED_PRESBURGER_WITNESS', out)
        self.assertEqual(out['mathematical_disposition'], 'PROVED')
        self.assertEqual(out['replay']['disposition'], 'CERTIFIED_PRESBURGER_WITNESS_REPLAYED')
        self.assertIn('EXISTS_SKOLEM', out['replay']['rules_used'])
        self.assertIn('FARKAS_UNSAT', out['replay']['rules_used'])
        self.assertIn('CONGRUENCE_PROVE', out['replay']['rules_used'])
        self.assertLess(dt_ms, 1000.0)
        print(
            f'\n  [PR-004A] 3-var mod-5 benchmark proved+replayed in {dt_ms:.1f} ms '
            f'({out["replay"]["proof_nodes_checked"]} proof nodes)'
        )

    def test_03_refutations_gcd_integral_cut_and_residue_split(self):
        # 1. GCD modular obstruction: exists x, y. 6 | (4x + 6y - 7) -> REFUTED via MODULAR_UNSAT
        f_gcd = {
            'op': 'exists', 'var': 'x',
            'body': {'op': 'exists', 'var': 'y', 'body': _div(6, -7, x=4, y=6)},
        }
        out_gcd = pwb.solve({'schema': pwb.TASK, 'formula': f_gcd})
        self.assertEqual(out_gcd['mathematical_disposition'], 'REFUTED', out_gcd)
        self.assertIn('MODULAR_UNSAT', out_gcd['replay']['rules_used'])

        # 2. Chvatal-Gomory INTEGRAL_CUT: exists x. (2x >= 1 /\ 2x <= 1) -> REFUTED
        f_cut = {
            'op': 'exists', 'var': 'x',
            'body': {'op': 'and', 'args': [_le(1, x=-2), _le(-1, x=2)]},
        }
        out_cut = pwb.solve({'schema': pwb.TASK, 'formula': f_cut})
        self.assertEqual(out_cut['mathematical_disposition'], 'REFUTED', out_cut)
        self.assertIn('INTEGRAL_CUT', out_cut['replay']['rules_used'])

        # 3. Quantified residue split: forall x. exists y. (y >= x /\ y <= x + 2 /\ 3 | (y - 2x))
        f_res = {
            'op': 'forall', 'var': 'x',
            'body': {
                'op': 'exists', 'var': 'y',
                'body': {'op': 'and', 'args': [
                    _le(0, x=1, y=-1),    # x - y <= 0
                    _le(-2, x=-1, y=1),   # y - x - 2 <= 0
                    _div(3, 0, y=1, x=-2),
                ]},
            },
        }
        out_res = pwb.solve({'schema': pwb.TASK, 'formula': f_res})
        self.assertEqual(out_res['mathematical_disposition'], 'PROVED', out_res)
        self.assertIn('RESIDUE_SPLIT', out_res['replay']['rules_used'])

    def test_04_automated_qa03_skolem_synthesis_Z_and_Q(self):
        # 1. Z/N Euclidean division by 3: forall n:N. exists q:N, r:N. n = 3*q + r /\ r <= 2
        goal_euc = {
            'schema': 'MATH_ENGINE_GOAL_IR_V1',
            'signature': {'sorts': {'N': 'natural', 'Z': 'integer'}, 'constants': {}, 'functions': {}, 'predicates': {}},
            'parameters': {},
            'definitions': {},
            'assumptions': {},
            'statement': {
                'op': 'forall', 'var': 'n', 'sort': 'N',
                'body': {
                    'op': 'exists', 'var': 'q', 'sort': 'N',
                    'body': {
                        'op': 'exists', 'var': 'r', 'sort': 'N',
                        'body': {
                            'op': 'and',
                            'args': [
                                {'op': 'eq', 'args': [
                                    {'op': 'var', 'name': 'n'},
                                    {'op': 'add', 'args': [
                                        {'op': 'mul', 'args': [{'op': 'num', 'sort': 'N', 'value': 3}, {'op': 'var', 'name': 'q'}]},
                                        {'op': 'var', 'name': 'r'},
                                    ]},
                                ]},
                                {'op': 'le', 'args': [
                                    {'op': 'var', 'name': 'r'},
                                    {'op': 'num', 'sort': 'N', 'value': 2},
                                ]},
                            ],
                        },
                    },
                },
            },
        }
        out_euc = pwb.auto_synthesize_qa03({'schema': pwb.QA03_AUTO_TASK, 'source': goal_euc})
        self.assertEqual(out_euc['mathematical_disposition'], 'PROVED', out_euc)
        rep_euc = qa03_chk.verify(out_euc['certificate'])
        self.assertEqual(rep_euc['mathematical_disposition'], 'PROVED')
        self.assertEqual(rep_euc['certified_witness_branches'], 3)
        ev = qa03.evaluate_checked_witness(out_euc['certificate'], {'n': 17})
        self.assertEqual(ev, {'q': 5, 'r': 2})

        # 2. Q strict midpoint: forall x,z:Q. x < z -> exists y:Q. x < y /\ y < z
        goal_q = {
            'schema': 'MATH_ENGINE_GOAL_IR_V1',
            'signature': {'sorts': {'Q': 'rational'}, 'constants': {}, 'functions': {}, 'predicates': {}},
            'parameters': {},
            'definitions': {},
            'assumptions': {},
            'statement': {
                'op': 'forall', 'var': 'x', 'sort': 'Q',
                'body': {
                    'op': 'forall', 'var': 'z', 'sort': 'Q',
                    'body': {
                        'op': 'implies',
                        'args': [
                            {'op': 'lt', 'args': [{'op': 'var', 'name': 'x'}, {'op': 'var', 'name': 'z'}]},
                            {
                                'op': 'exists', 'var': 'y', 'sort': 'Q',
                                'body': {'op': 'and', 'args': [
                                    {'op': 'lt', 'args': [{'op': 'var', 'name': 'x'}, {'op': 'var', 'name': 'y'}]},
                                    {'op': 'lt', 'args': [{'op': 'var', 'name': 'y'}, {'op': 'var', 'name': 'z'}]},
                                ]},
                            },
                        ],
                    },
                },
            },
        }
        out_q = pwb.auto_synthesize_qa03({'schema': pwb.QA03_AUTO_TASK, 'source': goal_q})
        self.assertEqual(out_q['mathematical_disposition'], 'PROVED', out_q)
        rep_q = qa03_chk.verify(out_q['certificate'])
        self.assertEqual(rep_q['mathematical_disposition'], 'PROVED')
        ev_q = qa03.evaluate_checked_witness(out_q['certificate'], {'x': [1, 3], 'z': [2, 3]})
        self.assertEqual(ev_q['y'], [1, 2])

    def test_05_adversarial_rehashed_tamper_controls(self):
        # (a) Tamper INTEGRAL_CUT divisor from 2 to 3 -> PW_CUT_COEFF_NOT_DIVISIBLE
        f_cut = {
            'op': 'exists', 'var': 'x',
            'body': {'op': 'and', 'args': [_le(1, x=-2), _le(-1, x=2)]},
        }
        out_cut = pwb.solve({'schema': pwb.TASK, 'formula': f_cut})
        cert = out_cut['certificate']

        bad_cut = copy.deepcopy(cert)
        node = bad_cut['witness']['proof']
        while node['rule'] != 'INTEGRAL_CUT':
            node = node['child']
        node['divisor'] = 3
        rep = pwc.verify(_rehash(bad_cut))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_PRESBURGER_WITNESS_CERTIFICATE')
        self.assertEqual(rep['reason'], 'PW_CUT_COEFF_NOT_DIVISIBLE')

        # (b) Tamper Farkas multiplier negative -> PW_FARKAS_NEGATIVE_MULT
        bad_farkas_neg = copy.deepcopy(cert)
        node = bad_farkas_neg['witness']['proof']
        while node['rule'] != 'FARKAS_UNSAT':
            node = node['child']
        node['terms'][0]['mult'] = [-1, 1]
        rep = pwc.verify(_rehash(bad_farkas_neg))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_PRESBURGER_WITNESS_CERTIFICATE')
        self.assertEqual(rep['reason'], 'PW_FARKAS_NEGATIVE_MULT')

        # (c) Tamper Farkas multiplier so variable does not cancel -> PW_FARKAS_VAR_NOT_CANCELED
        bad_farkas_var = copy.deepcopy(cert)
        node = bad_farkas_var['witness']['proof']
        while node['rule'] != 'FARKAS_UNSAT':
            node = node['child']
        node['terms'][0]['mult'] = [5, 1]
        rep = pwc.verify(_rehash(bad_farkas_var))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_PRESBURGER_WITNESS_CERTIFICATE')
        self.assertEqual(rep['reason'], 'PW_FARKAS_VAR_NOT_CANCELED')

        # (d) Incomplete RESIDUE_SPLIT (drop last branch) -> PW_RESIDUE_INCOMPLETE_BRANCHES
        f_res = {
            'op': 'forall', 'var': 'x',
            'body': {
                'op': 'exists', 'var': 'y',
                'body': {'op': 'and', 'args': [
                    _le(0, x=1, y=-1),
                    _le(-2, x=-1, y=1),
                    _div(3, 0, y=1, x=-2),
                ]},
            },
        }
        out_res = pwb.solve({'schema': pwb.TASK, 'formula': f_res})
        bad_res = copy.deepcopy(out_res['certificate'])
        bad_res['witness']['proof']['child']['branches'].pop()
        rep = pwc.verify(_rehash(bad_res))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_PRESBURGER_WITNESS_CERTIFICATE')
        self.assertEqual(rep['reason'], 'PW_RESIDUE_INCOMPLETE_BRANCHES')

        # (e) Fake MODULAR_UNSAT on solvable congruence 6 | (4x + 6y - 8) -> PW_MOD_UNSAT_DIVISIBLE_NO_OBSTRUCTION
        fake_mod = {
            'schema': pwc.CERT,
            'claim': {
                'kind': 'presburger_sentence',
                'formula': {'op': 'exists', 'var': 'x', 'body': {'op': 'exists', 'var': 'y', 'body': _div(6, -8, x=4, y=6)}},
                'disposition': 'REFUTED',
            },
            'witness': {
                'proof': {
                    'rule': 'FORALL_INTRO',
                    'child': {
                        'rule': 'FORALL_INTRO',
                        'child': {
                            'rule': 'ASSUME_NEGATION',
                            'child': {'rule': 'MODULAR_UNSAT', 'fact_index': 0},
                        },
                    },
                },
            },
            'checker_source_sha256': fkb._checker_sha(pwc),
        }
        rep = pwc.verify(_rehash(fake_mod))
        self.assertEqual(rep['disposition'], 'REJECTED_INVALID_PRESBURGER_WITNESS_CERTIFICATE')
        self.assertEqual(rep['reason'], 'PW_MOD_UNSAT_DIVISIBLE_NO_OBSTRUCTION')


if __name__ == '__main__':
    unittest.main(verbosity=2)
