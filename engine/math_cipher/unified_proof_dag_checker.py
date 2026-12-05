"""Pillar C independent fail-closed v0 checker for unified cross-theory proof DAGs.

Strict solver/checker separation: ZERO imports from unified_proof_dag.py or
fast_kernel_bridge.py. Every leaf certificate is independently replayed through
its own v0 checker (QA-02a, QA-02b, Pillar A poly_syzygy_checker, Pillar B
dyadic_ball_checker). Zero silent coercions across Z, Q, and R.
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram
import math_presburger_qe_checker as qa02a_chk
import math_rational_qe_checker as qa02b_chk
from . import poly_syzygy_checker as pillar_a_chk
from . import dyadic_ball_checker as pillar_b_chk
from . import taylor_model_checker as pillar_b_tm_chk

CERT = 'MATH_ENGINE_V2_PROOF_DAG_CERT_V1'
REPLAY = 'MATH_ENGINE_V2_PROOF_DAG_REPLAY_V1'


class DagCheckerError(ValueError):
    pass


def _req(cond, code):
    if not cond:
        raise DagCheckerError(code)


def _canon(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False
    )


def _digest(obj):
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _rat(raw):
    _req(
        type(raw) is list
        and len(raw) == 2
        and type(raw[0]) is int
        and type(raw[1]) is int
        and raw[1] > 0,
        'DAG_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


def _dyadic_frac(d):
    _req(
        type(d) is dict
        and set(d) == {'m', 'e'}
        and type(d['m']) is int
        and type(d['e']) is int
        and abs(d['e']) <= 1_000_000,
        'DAG_INVALID_DYADIC',
    )
    m, e = d['m'], d['e']
    return Fraction(m << e, 1) if e >= 0 else Fraction(m, 1 << (-e))


def _check_idx(idx, limit, code):
    _req(type(idx) is int and 0 <= idx < limit, code)


def verify(cert):
    """Independently verify a MATH_ENGINE_V2_PROOF_DAG_CERT_V1 certificate."""
    try:
        require_ram()
        ram = RamProgress()
        _req(
            type(cert) is dict
            and set(cert) == {'schema', 'nodes', 'root', 'checker_source_sha256', 'sha256'},
            'DAG_CERT_FIELDS',
        )
        _req(cert['schema'] == CERT, 'DAG_CERT_SCHEMA')
        actual_sha = sha256(Path(__file__).read_bytes()).hexdigest()
        _req(cert['checker_source_sha256'] == actual_sha, 'DAG_CHECKER_STALE')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _req(cert['sha256'] == expected_sha, 'DAG_CERT_DIGEST_MISMATCH')

        nodes = cert['nodes']
        _req(type(nodes) is list and len(nodes) >= 1, 'DAG_EMPTY_NODES')

        judgments = []
        parents_list = []
        raw_certs = {}  # node_idx -> leaf cert dict for exact cross-node binding checks
        theories = set()

        for i, node in enumerate(nodes):
            ram.tick()
            _req(type(node) is dict and type(node.get('rule')) is str, 'DAG_NODE_SHAPE')
            rule = node['rule']

            if rule == 'LEAF_QA02A_PRESBURGER':
                _req(set(node) == {'rule', 'certificate'}, 'DAG_QA02A_FIELDS')
                rep = qa02a_chk.verify(node['certificate'])
                _req(rep.get('mathematical_disposition') == 'PROVED', 'DAG_QA02A_NOT_PROVED')
                judgments.append({
                    'domain': 'Z',
                    'kind': 'PRESBURGER_THEOREM',
                    'statement_sha256': rep['exact_statement_sha256'],
                    'scope': rep['semantic_scope'],
                })
                parents_list.append(())
                theories.add('Z_PRESBURGER')

            elif rule == 'LEAF_QA02B_RATIONAL':
                _req(set(node) == {'rule', 'certificate'}, 'DAG_QA02B_FIELDS')
                rep = qa02b_chk.verify(node['certificate'])
                _req(rep.get('mathematical_disposition') == 'PROVED', 'DAG_QA02B_NOT_PROVED')
                judgments.append({
                    'domain': 'Q',
                    'kind': 'RATIONAL_LINEAR_THEOREM',
                    'statement_sha256': rep['exact_statement_sha256'],
                    'scope': rep['semantic_scope'],
                })
                parents_list.append(())
                theories.add('Q_LINEAR')

            elif rule == 'LEAF_PILLAR_A_POLY':
                _req(set(node) == {'rule', 'certificate'}, 'DAG_PILLAR_A_FIELDS')
                leaf_cert = node['certificate']
                rep = pillar_a_chk.verify(leaf_cert)
                _req(
                    rep.get('disposition') == 'CERTIFIED_POLY_SYZYGY_REPLAYED'
                    and rep.get('mathematical_disposition') == 'PROVED',
                    'DAG_PILLAR_A_NOT_PROVED',
                )
                judgments.append({
                    'domain': 'R' if rep['verified_kind'] == 'positivstellensatz_sos' else 'Q_POLY',
                    'kind': 'PILLAR_A_' + rep['verified_kind'].upper(),
                    'certificate_sha256': rep['certificate_sha256'],
                    'claim': leaf_cert['claim'],
                    'scope': rep['scope'],
                })
                raw_certs[i] = leaf_cert
                parents_list.append(())
                theories.add('PILLAR_A_' + rep['verified_kind'].upper())

            elif rule == 'LEAF_PILLAR_B_BALL':
                _req(set(node) == {'rule', 'certificate'}, 'DAG_PILLAR_B_FIELDS')
                leaf_cert = node['certificate']
                rep = pillar_b_chk.verify(leaf_cert)
                _req(
                    rep.get('disposition') == 'CERTIFIED_DYADIC_BALL_REPLAYED'
                    and rep.get('mathematical_disposition') == 'PROVED',
                    'DAG_PILLAR_B_NOT_PROVED',
                )
                claim = leaf_cert['claim']
                judgments.append({
                    'domain': 'R',
                    'kind': 'REAL_ENCLOSURE',
                    'ball_kind': rep['verified_kind'],
                    'subject': {k: v for k, v in claim.items() if k not in ('lower', 'upper')},
                    'lower': claim['lower'],
                    'upper': claim['upper'],
                    'certificate_sha256': rep['certificate_sha256'],
                    'scope': rep['scope'],
                })
                raw_certs[i] = leaf_cert
                parents_list.append(())
                theories.add('PILLAR_B_' + rep['verified_kind'].upper())

            elif rule == 'LEAF_PILLAR_B_TAYLOR':
                _req(set(node) <= {'rule', 'certificate', 'component_index'} and 'certificate' in node,
                     'DAG_PILLAR_B_TM_FIELDS')
                leaf_cert = node['certificate']
                rep = pillar_b_tm_chk.verify(leaf_cert)
                _req(
                    rep.get('disposition') == 'CERTIFIED_TAYLOR_MODEL_REPLAYED'
                    and rep.get('mathematical_disposition') == 'PROVED',
                    'DAG_PILLAR_B_TM_NOT_PROVED',
                )
                claim = leaf_cert['claim']
                vkind = rep['verified_kind']
                if vkind == 'definite_integral':
                    _req('component_index' not in node, 'DAG_TM_INTEGRAL_NO_COMPONENT_IDX')
                    lo_d, hi_d = claim['lower'], claim['upper']
                    subj = {k: v for k, v in claim.items() if k not in ('lower', 'upper')}
                else:
                    cidx = node.get('component_index', 0)
                    _req(type(cidx) is int and 0 <= cidx < claim['dim'], 'DAG_TM_ODE_COMPONENT_IDX')
                    enc = claim['enclosures'][cidx]
                    lo_d, hi_d = enc['lower'], enc['upper']
                    subj = {
                        'kind': 'ode_ivp',
                        'component_index': cidx,
                        't0': claim['t0'],
                        't_end': claim['t_end'],
                        'y0': claim['y0'],
                    }
                judgments.append({
                    'domain': 'R',
                    'kind': 'REAL_ENCLOSURE',
                    'ball_kind': 'taylor_' + vkind,
                    'subject': subj,
                    'lower': lo_d,
                    'upper': hi_d,
                    'certificate_sha256': rep['certificate_sha256'],
                    'scope': rep['scope'],
                })
                raw_certs[i] = leaf_cert
                parents_list.append(())
                theories.add('PILLAR_B_TAYLOR_' + vkind.upper())

            elif rule == 'PF_TO_PERIOD_BIND':
                _req(set(node) == {'rule', 'pf_node', 'period_node'}, 'DAG_PF_BIND_FIELDS')
                p_idx, b_idx = node['pf_node'], node['period_node']
                _check_idx(p_idx, i, 'DAG_PF_NODE_IDX')
                _check_idx(b_idx, i, 'DAG_PERIOD_NODE_IDX')
                j_pf = judgments[p_idx]
                j_per = judgments[b_idx]
                _req(j_pf['kind'] == 'PILLAR_A_BESSEL_SYM_POWER_PF', 'DAG_BIND_EXPECTED_PF_NODE')
                _req(
                    j_per['kind'] == 'REAL_ENCLOSURE'
                    and j_per['ball_kind'] == 'banana_period_enclosure',
                    'DAG_BIND_EXPECTED_BANANA_PERIOD_NODE',
                )
                pf_cert = raw_certs.get(p_idx)
                per_cert = raw_certs.get(b_idx)
                _req(type(pf_cert) is dict and type(per_cert) is dict, 'DAG_BIND_LEAF_CERTS_MISSING')
                embedded_pf = per_cert['witness']['pf_certificate']
                # Exact cryptographic and structural operator equality (rejects swapped operators!)
                _req(
                    embedded_pf == pf_cert
                    and embedded_pf['sha256'] == pf_cert['sha256']
                    and pf_cert['claim']['edge_count'] == per_cert['claim']['edge_count'],
                    'DAG_OPERATOR_BINDING_MISMATCH',
                )
                judgments.append({
                    'domain': 'R',
                    'kind': 'REAL_ENCLOSURE',
                    'ball_kind': 'banana_period_enclosure',
                    'subject': j_per['subject'],
                    'lower': j_per['lower'],
                    'upper': j_per['upper'],
                    'bound_pf_sha256': pf_cert['sha256'],
                    'edge_count': pf_cert['claim']['edge_count'],
                    'scope': 'BOUND_ALGEBRAIC_PF_TO_CERTIFIED_REAL_PERIOD_ENCLOSURE',
                })
                parents_list.append((p_idx, b_idx))
                theories.add('CROSS_THEORY_PF_PERIOD_BIND')

            elif rule == 'BALL_TO_REAL_INEQ':
                _req(
                    set(node) == {'rule', 'source_node', 'lower_bound', 'upper_bound', 'strict'},
                    'DAG_BALL_INEQ_FIELDS',
                )
                s_idx = node['source_node']
                _check_idx(s_idx, i, 'DAG_BALL_INEQ_IDX')
                src = judgments[s_idx]
                _req(src['kind'] == 'REAL_ENCLOSURE', 'DAG_BALL_INEQ_REQUIRES_ENCLOSURE')
                _req(type(node['strict']) is bool, 'DAG_BALL_INEQ_STRICT_BOOL')
                q_lo = _rat(node['lower_bound'])
                q_hi = _rat(node['upper_bound'])
                _req(q_lo <= q_hi, 'DAG_BALL_INEQ_REVERSED_TARGET')
                ball_lo = _dyadic_frac(src['lower'])
                ball_hi = _dyadic_frac(src['upper'])
                if node['strict']:
                    _req(q_lo < ball_lo and ball_hi < q_hi, 'DAG_BALL_STRICT_INEQ_NOT_ENTAILED')
                else:
                    _req(q_lo <= ball_lo and ball_hi <= q_hi, 'DAG_BALL_WEAK_INEQ_NOT_ENTAILED')
                nonzero = ball_lo > 0 or ball_hi < 0
                positive = ball_lo > 0
                judgments.append({
                    'domain': 'R',
                    'kind': 'REAL_ORDER_BOUND',
                    'subject': src['subject'],
                    'lower_bound': node['lower_bound'],
                    'upper_bound': node['upper_bound'],
                    'strict': node['strict'],
                    'certified_nonzero': nonzero,
                    'certified_positive': positive,
                    'scope': 'CERTIFIED_DYADIC_BALL_TO_REAL_ORDER_TRANSFER',
                })
                parents_list.append((s_idx,))
                theories.add('BRIDGE_BALL_TO_R')

            elif rule in ('EMBED_Z_TO_Q_ORDER', 'EMBED_Q_TO_R_ORDER'):
                _req(set(node) == {'rule', 'lhs', 'rhs', 'op'}, 'DAG_EMBED_FIELDS')
                op = node['op']
                _req(op in ('<', '<=', '=', '!='), 'DAG_EMBED_OP')
                if rule == 'EMBED_Z_TO_Q_ORDER':
                    _req(type(node['lhs']) is int and type(node['rhs']) is int, 'DAG_EMBED_Z_INTS')
                    a, b = Fraction(node['lhs']), Fraction(node['rhs'])
                    src_dom, dst_dom = 'Z', 'Q'
                else:
                    a, b = _rat(node['lhs']), _rat(node['rhs'])
                    src_dom, dst_dom = 'Q', 'R'
                ok = (a < b if op == '<' else a <= b if op == '<=' else a == b if op == '=' else a != b)
                _req(ok, 'DAG_EMBED_ORDER_FALSE')
                judgments.append({
                    'domain': dst_dom,
                    'kind': 'EMBEDDED_ORDER_FACT',
                    'from_domain': src_dom,
                    'to_domain': dst_dom,
                    'lhs': [a.numerator, a.denominator],
                    'rhs': [b.numerator, b.denominator],
                    'op': op,
                    'scope': f'EXPLICIT_CHECKED_ORDER_EMBEDDING_{src_dom}_TO_{dst_dom}',
                })
                parents_list.append(())
                theories.add(f'EMBED_{src_dom}_TO_{dst_dom}')

            elif rule == 'CONJUNCTION':
                _req(set(node) == {'rule', 'parents'}, 'DAG_CONJ_FIELDS')
                ps = node['parents']
                _req(
                    type(ps) is list
                    and len(ps) >= 2
                    and len(set(ps)) == len(ps)
                    and all(type(k) is int and 0 <= k < i for k in ps),
                    'DAG_CONJ_PARENTS',
                )
                judgments.append({
                    'domain': 'MULTI_SORTED',
                    'kind': 'CONJUNCTION',
                    'domains': sorted({judgments[k]['domain'] for k in ps}),
                    'conjuncts': [judgments[k] for k in ps],
                    'scope': 'EXACT_CROSS_THEORY_CONJUNCTION_ZERO_SILENT_COERCION',
                })
                parents_list.append(tuple(ps))

            else:
                raise DagCheckerError('DAG_UNKNOWN_RULE:' + rule)

        root = cert['root']
        _req(type(root) is int and root == len(nodes) - 1, 'DAG_ROOT_MUST_BE_FINAL')

        # Iterative reachability check: zero orphan / unverified dead nodes allowed
        visited = set()
        stack = [root]
        while stack:
            ram.tick()
            cur = stack.pop()
            if cur in visited:
                continue
            visited.add(cur)
            stack.extend(parents_list[cur])
        _req(len(visited) == len(nodes), 'DAG_UNUSED_ORPHAN_NODE')

        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_V2_PROOF_DAG_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': cert['sha256'],
            'checker_source_sha256': actual_sha,
            'checked_nodes': len(nodes),
            'theories_composed': sorted(theories),
            'root_judgment': judgments[root],
            'zero_silent_coercions': True,
            'solver_shared_logic': False,
        }
    except (DagCheckerError, ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_V2_PROOF_DAG',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
