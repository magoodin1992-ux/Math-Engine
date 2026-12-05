"""PR-004A (V2-DUD-07): Untrusted adapter for O(witness) Presburger proofs and
automated piecewise affine Skolem synthesis for QA-03.

Strict solver/checker separation:
  - This module is UNTRUSTED.
  - `solve()` wraps Rust `presburger_prove` output and replays via independent
    `presburger_witness_checker.verify()`.
  - `auto_synthesize_qa03()` synthesizes piecewise affine / `exact_quotient`
    Skolem branches from a `MATH_ENGINE_GOAL_IR_V1` goal and submits them to
    `math_quantified_witness.solve()`, which independently verifies every
    obligation via `math_quantified_witness_checker.verify()`.
"""
from __future__ import annotations
from fractions import Fraction
from math import gcd, lcm
import subprocess

from math_memory_guard import require_ram
from math_goal_ir import compile_goal
import math_quantified_witness as qa03_solver
import math_quantified_witness_checker as qa03_checker
from . import fast_kernel_bridge as fkb
from . import presburger_witness_checker as pwc

TASK = 'MATH_ENGINE_PRESBURGER_WITNESS_TASK_V1'
CERT = pwc.CERT
RESULT = 'MATH_ENGINE_PRESBURGER_WITNESS_RESULT_V1'

QA03_AUTO_TASK = 'MATH_ENGINE_QA03_AUTO_SKOLEM_TASK_V1'
QA03_AUTO_RESULT = 'MATH_ENGINE_QA03_AUTO_SKOLEM_RESULT_V1'


def _seal_pw_cert(claim, witness):
    cert = {
        'schema': CERT,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': fkb._checker_sha(pwc),
    }
    cert['sha256'] = fkb._digest(cert)
    return cert


def solve(task):
    """Run untrusted Rust Presburger proof producer and independently verify."""
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != TASK:
            raise ValueError('PW_TASK_SCHEMA')
        formula = task.get('formula')
        if type(formula) is not dict:
            raise ValueError('PW_TASK_FORMULA')
        timeout = task.get('timeout_seconds', 30)
        if type(timeout) is not int or not (1 <= timeout <= 120):
            raise ValueError('PW_TASK_TIMEOUT')
        node_budget = task.get('node_budget', 4096)
        if type(node_budget) is not int or not (1 <= node_budget <= 100000):
            raise ValueError('PW_TASK_BUDGET')

        rust_req = {
            'op': 'presburger_prove',
            'formula': formula,
            'node_budget': node_budget,
        }
        resp = fkb._call_rust(rust_req, timeout_seconds=timeout)
        if resp.get('status') == 'UNRESOLVED':
            return {
                'schema': RESULT,
                'disposition': 'UNRESOLVED',
                'mathematical_disposition': 'UNRESOLVED',
                'reason': resp.get('reason', 'PW_UNRESOLVED'),
                'proof_authority': {'replay_accepted': False},
            }
        if resp.get('status') != 'OK':
            raise ValueError('PW_RUST_STATUS:' + str(resp.get('reason')))

        cert = _seal_pw_cert(resp['claim'], resp['witness'])
        replay = pwc.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_PRESBURGER_WITNESS_REPLAYED':
            return {
                'schema': RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'PW_V0_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': RESULT,
            'disposition': 'CERTIFIED_PRESBURGER_WITNESS',
            'mathematical_disposition': replay['mathematical_disposition'],
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_cipher.presburger_witness_checker',
            },
        }
    except subprocess.TimeoutExpired:
        return {
            'schema': RESULT,
            'disposition': 'RESOURCE_DEFERRED',
            'mathematical_disposition': 'RESOURCE_DEFERRED',
            'reason': 'PW_FAST_KERNEL_TIMEOUT',
            'proof_authority': {'replay_accepted': False},
        }
    except (ValueError, RuntimeError, KeyError, TypeError, MemoryError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg or isinstance(err, MemoryError):
            return {
                'schema': RESULT,
                'disposition': 'RESOURCE_DEFERRED',
                'mathematical_disposition': 'RESOURCE_DEFERRED',
                'reason': msg[:180],
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:180],
            'proof_authority': {'replay_accepted': False},
        }


# ---------------------------------------------------------------------------
# Automated QA-03 Piecewise Affine Skolem Synthesizer (untrusted producer!)
# Feeds existing math_quantified_witness.solve() -> math_quantified_witness_checker.verify()
# ---------------------------------------------------------------------------

def _goal_lin_parse(term):
    """Extract affine form (Fraction const, dict[var, Fraction]) from Goal IR term."""
    op = term['op']
    if op == 'var':
        return Fraction(0), {term['name']: Fraction(1)}
    if op == 'num':
        v = term['value']
        return (Fraction(v[0], v[1]) if isinstance(v, list) else Fraction(v)), {}
    if op == 'cast':
        return _goal_lin_parse(term['arg'])
    if op == 'neg':
        c, d = _goal_lin_parse(term['arg'])
        return -c, {k: -v for k, v in d.items()}
    if op == 'add':
        c, d = Fraction(0), {}
        for a in term['args']:
            ca, da = _goal_lin_parse(a)
            c += ca
            for k, v in da.items():
                nv = d.get(k, Fraction(0)) + v
                if nv == 0:
                    d.pop(k, None)
                else:
                    d[k] = nv
        return c, d
    if op == 'sub':
        c0, d0 = _goal_lin_parse(term['args'][0])
        c1, d1 = _goal_lin_parse(term['args'][1])
        d = dict(d0)
        for k, v in d1.items():
            nv = d.get(k, Fraction(0)) - v
            if nv == 0:
                d.pop(k, None)
            else:
                d[k] = nv
        return c0 - c1, d
    if op == 'mul':
        c_acc = Fraction(1)
        lin_part = None
        for a in term['args']:
            ca, da = _goal_lin_parse(a)
            if not da:
                c_acc *= ca
            else:
                if lin_part is not None:
                    raise ValueError('QA03_AUTO_NONLINEAR_TERM')
                lin_part = (ca, da)
        if lin_part is None:
            return c_acc, {}
        return lin_part[0] * c_acc, {k: v * c_acc for k, v in lin_part[1].items() if v * c_acc != 0}
    raise ValueError('QA03_AUTO_UNSUPPORTED_TERM:' + str(op))


def _lin_to_goal_term(c: Fraction, d: dict, sort_name: str, is_rat: bool, var_sorts: dict):
    """Build Goal IR term for c + sum d[v]*v in sort `sort_name`."""
    def num_node(q: Fraction):
        if is_rat:
            return {'op': 'num', 'sort': sort_name, 'value': [q.numerator, q.denominator]}
        if q.denominator != 1:
            raise ValueError('QA03_AUTO_NONINT_TERM')
        return {'op': 'num', 'sort': sort_name, 'value': q.numerator}

    def var_node(vname: str):
        vn = {'op': 'var', 'name': vname}
        if var_sorts.get(vname) != sort_name:
            return {'op': 'cast', 'arg': vn, 'to': sort_name}
        return vn

    terms = []
    for k in sorted(d):
        coeff = d[k]
        if coeff == 0:
            continue
        vn = var_node(k)
        if coeff == 1:
            terms.append(vn)
        elif coeff == -1:
            terms.append({'op': 'neg', 'arg': vn})
        else:
            terms.append({'op': 'mul', 'args': [num_node(coeff), vn]})
    if c != 0 or not terms:
        terms.append(num_node(c))
    if len(terms) == 1:
        return terms[0]
    acc = terms[0]
    for t in terms[1:]:
        acc = {'op': 'add', 'args': [acc, t]}
    return acc


def _collect_conjuncts_goal(f, out):
    if f['op'] == 'and':
        for a in f['args']:
            _collect_conjuncts_goal(a, out)
    elif f['op'] != 'true':
        out.append(f)


def _synthesize_branches_for_goal(source):
    """Synthesize candidate QA-03 piecewise affine/exact_quotient Skolem branches."""
    inputs, _antecedent, outputs, body = qa03_checker.unpack(source)
    sorts = source['signature']['sorts']
    kinds = set(sorts.values())
    is_rat = 'rational' in kinds
    var_sorts = {q['var']: q['sort'] for q in inputs + outputs}

    # Find arithmetic sort to use for exact_quotient / terms
    if is_rat:
        arith_sort = next(s for s, k in sorts.items() if k == 'rational')
    else:
        arith_sort = next((s for s, k in sorts.items() if k == 'integer'), outputs[0]['sort'])

    conjuncts = []
    _collect_conjuncts_goal(body, conjuncts)

    # Support 1 or 2 existential outputs sequentially (e.g. y, or (q, r) Euclidean division!)
    if len(outputs) == 1:
        y = outputs[0]['var']
        y_sort = outputs[0]['sort']
        lowers = []  # (a > 0, c, d): a*y >= c + d.x  (strict flag)
        uppers = []  # (b > 0, c, d): b*y <= c + d.x  (strict flag)
        eqs = []     # (a > 0, c, d): a*y == c + d.x
        congs = []   # (m, cy, c, d): m | (cy*y + c + d.x)

        for atom in conjuncts:
            op = atom['op']
            if op in ('le', 'lt', 'ge', 'gt', 'eq'):
                c0, d0 = _goal_lin_parse(atom['args'][0])
                c1, d1 = _goal_lin_parse(atom['args'][1])
                # expr = lhs - rhs
                c = c0 - c1
                d = dict(d0)
                for k, v in d1.items():
                    nv = d.get(k, Fraction(0)) - v
                    if nv == 0:
                        d.pop(k, None)
                    else:
                        d[k] = nv
                ay = d.pop(y, Fraction(0))
                if ay == 0:
                    continue
                if op == 'eq':
                    if ay > 0:
                        eqs.append((ay, -c, {k: -v for k, v in d.items()}))
                    else:
                        eqs.append((-ay, c, d))
                else:
                    # Normalize to `expr <= 0` (or `< 0` if strict)
                    strict = op in ('lt', 'gt')
                    if op in ('ge', 'gt'):
                        c, d, ay = -c, {k: -v for k, v in d.items()}, -ay
                    # Now ay*y + c + d.x <= 0 (or < 0)
                    if not is_rat and strict:
                        # Over Z: expr < 0 <=> expr + 1 <= 0
                        c += 1
                        strict = False
                    if ay < 0:
                        # (-ay)*y >= c + d.x
                        lowers.append((-ay, c, d, strict))
                    else:
                        # ay*y <= -c - d.x
                        uppers.append((ay, -c, {k: -v for k, v in d.items()}, strict))
            elif op == 'congruent' and not is_rat:
                m = atom['modulus']
                c0, d0 = _goal_lin_parse(atom['args'][0])
                c1, d1 = _goal_lin_parse(atom['args'][1])
                c = c0 - c1
                d = dict(d0)
                for k, v in d1.items():
                    nv = d.get(k, Fraction(0)) - v
                    if nv == 0:
                        d.pop(k, None)
                    else:
                        d[k] = nv
                cy = d.pop(y, Fraction(0))
                if cy != 0:
                    congs.append((m, int(cy), int(c), {k: int(v) for k, v in d.items()}))

        # --- Rational (Q) automated Skolem synthesis ---
        if is_rat:
            # Direct equality
            if eqs:
                a, c, d = eqs[0]
                den = a.numerator * lcm(*(v.denominator for v in [c, *d.values()]))
                num_c = c * den / a
                num_d = {k: v * den / a for k, v in d.items()}
                # Normalize denominator to positive int
                scale = lcm(a.denominator, *(v.denominator for v in [c, *d.values()]))
                A_int = int(a * scale)
                num_term = _lin_to_goal_term(c * scale, {k: v * scale for k, v in d.items()}, arith_sort, True, var_sorts)
                return [{'guard': {'op': 'true'}, 'witnesses': [{
                    'kind': 'exact_quotient',
                    'numerator': num_term,
                    'denominator': A_int,
                    'arithmetic_sort': arith_sort,
                }]}]
            # Midpoint between single lower and single upper bound (handles strict inequalities <, >!)
            if len(lowers) == 1 and len(uppers) == 1:
                a, cl, dl, _ = lowers[0]
                b, cu, du, _ = uppers[0]
                # y = (L/a + U/b) / 2 = (b*L + a*U) / (2*a*b)
                mc = (cl / a + cu / b) / 2
                md = {}
                for k in set(dl) | set(du):
                    v = dl.get(k, Fraction(0)) / a + du.get(k, Fraction(0)) / b
                    if v != 0:
                        md[k] = v / 2
                return [{'guard': {'op': 'true'}, 'witnesses': [{
                    'kind': 'term',
                    'term': _lin_to_goal_term(mc, md, arith_sort, True, var_sorts),
                }]}]
            # Multiple lower bounds (e.g. max(L1, L2)): split on L1/a1 >= L2/a2 vs L1/a1 < L2/a2
            if len(lowers) == 2 and not uppers:
                a1, c1, d1, s1 = lowers[0]
                a2, c2, d2, s2 = lowers[1]
                off1 = Fraction(1) if s1 else Fraction(0)
                off2 = Fraction(1) if s2 else Fraction(0)
                t1 = _lin_to_goal_term(c1 / a1 + off1, {k: v / a1 for k, v in d1.items()}, arith_sort, True, var_sorts)
                t2 = _lin_to_goal_term(c2 / a2 + off2, {k: v / a2 for k, v in d2.items()}, arith_sort, True, var_sorts)
                return [
                    {'guard': {'op': 'ge', 'args': [t1, t2]}, 'witnesses': [{'kind': 'term', 'term': t1}]},
                    {'guard': {'op': 'lt', 'args': [t1, t2]}, 'witnesses': [{'kind': 'term', 'term': t2}]},
                ]
            if lowers:
                a, cl, dl, s = lowers[0]
                t = _lin_to_goal_term(cl / a + (Fraction(1) if s else Fraction(0)),
                                      {k: v / a for k, v in dl.items()}, arith_sort, True, var_sorts)
                return [{'guard': {'op': 'true'}, 'witnesses': [{'kind': 'term', 'term': t}]}]
            if uppers:
                b, cu, du, s = uppers[0]
                t = _lin_to_goal_term(cu / b - (Fraction(1) if s else Fraction(0)),
                                      {k: v / b for k, v in du.items()}, arith_sort, True, var_sorts)
                return [{'guard': {'op': 'true'}, 'witnesses': [{'kind': 'term', 'term': t}]}]

        # --- Integer (Z/N/P) automated Skolem synthesis ---
        else:
            M = 1
            for m, _, _, _ in congs:
                M = lcm(M, m)
            if eqs:
                a, c, d = eqs[0]
                a_int = int(a)
                num_term = _lin_to_goal_term(c, d, arith_sort, False, var_sorts)
                if a_int == 1 and y_sort == arith_sort:
                    return [{'guard': {'op': 'true'}, 'witnesses': [{'kind': 'term', 'term': num_term}]}]
                return [{'guard': {'op': 'true'}, 'witnesses': [{
                    'kind': 'exact_quotient',
                    'numerator': num_term,
                    'denominator': a_int,
                    'arithmetic_sort': arith_sort,
                }]}]
            # Single lower bound a*y >= L(x) (with optional constant congruences):
            # Split on L(x) mod (a*M) -> exact_quotient witness!
            if len(lowers) == 1:
                a, cl, dl, _ = lowers[0]
                a_int = int(a)
                step_mod = a_int * M
                # Find valid residue y0 mod M
                y0 = 0
                for cand in range(M):
                    if all((cy * cand + cc) % m == 0 for m, cy, cc, cd in congs if not cd):
                        y0 = cand
                        break
                L_term = _lin_to_goal_term(cl, dl, arith_sort, False, var_sorts)
                branches = []
                for r in range(step_mod):
                    # When L(x) == r (mod a*M), smallest y = M*q + y0 >= L(x)/a satisfies
                    # a*y = L(x) + delta where delta in [0, a*M - 1] and (L + delta) = a*y0 (mod a*M).
                    delta = (a_int * y0 - r) % step_mod
                    num_term = _lin_to_goal_term(cl + delta, dl, arith_sort, False, var_sorts)
                    guard = {
                        'op': 'congruent',
                        'args': [L_term, {'op': 'num', 'sort': arith_sort, 'value': r}],
                        'modulus': step_mod,
                    }
                    if a_int == 1 and y_sort == arith_sort:
                        w = {'kind': 'term', 'term': num_term}
                    else:
                        w = {
                            'kind': 'exact_quotient',
                            'numerator': num_term,
                            'denominator': a_int,
                            'arithmetic_sort': arith_sort,
                        }
                    branches.append({'guard': guard, 'witnesses': [w]})
                return branches

    # Euclidean division pattern: exists q, r. E(x) = d*q + r /\ 0 <= r < d
    if len(outputs) == 2 and not is_rat:
        q_name, r_name = outputs[0]['var'], outputs[1]['var']
        for atom in conjuncts:
            if atom['op'] == 'eq':
                c0, d0 = _goal_lin_parse(atom['args'][0])
                c1, d1 = _goal_lin_parse(atom['args'][1])
                c = c0 - c1
                d = dict(d0)
                for k, v in d1.items():
                    nv = d.get(k, Fraction(0)) - v
                    if nv == 0:
                        d.pop(k, None)
                    else:
                        d[k] = nv
                cq = d.pop(q_name, Fraction(0))
                cr = d.pop(r_name, Fraction(0))
                if cq != 0 and abs(cr) == 1:
                    # Ensure cq and cr have same sign so cq*q + cr*r = -c - d.x
                    if cq * cr < 0:
                        continue
                    if cr < 0:
                        cq, cr, c, d = -cq, -cr, -c, {k: -v for k, v in d.items()}
                    # Now cq*q + r == -c - d.x  (cq > 0)
                    mod_d = int(cq)
                    if 2 <= mod_d <= 32:
                        rhs_c = -c
                        rhs_d = {k: -v for k, v in d.items()}
                        rhs_term = _lin_to_goal_term(rhs_c, rhs_d, arith_sort, False, var_sorts)
                        r_sort = outputs[1]['sort']
                        branches = []
                        for rem in range(mod_d):
                            guard = {
                                'op': 'congruent',
                                'args': [rhs_term, {'op': 'num', 'sort': arith_sort, 'value': rem}],
                                'modulus': mod_d,
                            }
                            num_term = _lin_to_goal_term(rhs_c - rem, rhs_d, arith_sort, False, var_sorts)
                            branches.append({
                                'guard': guard,
                                'witnesses': [
                                    {
                                        'kind': 'exact_quotient',
                                        'numerator': num_term,
                                        'denominator': mod_d,
                                        'arithmetic_sort': arith_sort,
                                    },
                                    {
                                        'kind': 'term',
                                        'term': {'op': 'num', 'sort': r_sort, 'value': rem},
                                    },
                                ],
                            })
                        return branches

    raise ValueError('QA03_AUTO_UNSUPPORTED_GOAL_PATTERN')


def auto_synthesize_qa03(task):
    """Automatically synthesize piecewise affine Skolem branches for a QA-03 Goal IR
    statement and independently certify them through `math_quantified_witness_checker.py`."""
    try:
        require_ram()
        if type(task) is not dict or set(task) != {'schema', 'source'} or task['schema'] != QA03_AUTO_TASK:
            raise ValueError('QA03_AUTO_REQUEST_FIELDS')
        source = task['source']
        compile_goal(source)
        branches = _synthesize_branches_for_goal(source)
        res = qa03_solver.solve({
            'schema': qa03_solver.REQUEST,
            'source': source,
            'branches': branches,
        })
        if res.get('mathematical_disposition') != 'PROVED':
            return {
                'schema': QA03_AUTO_RESULT,
                'disposition': 'UNRESOLVED',
                'mathematical_disposition': 'UNRESOLVED',
                'synthesized_branches': branches,
                'qa03_result': res,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': QA03_AUTO_RESULT,
            'disposition': 'CERTIFIED_QA03_AUTO_SKOLEM',
            'mathematical_disposition': 'PROVED',
            'synthesized_branches': branches,
            'certificate': res['certificate'],
            'replay': res['replay'],
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_quantified_witness_checker',
            },
        }
    except (ValueError, KeyError, TypeError, MemoryError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg or isinstance(err, MemoryError):
            return {
                'schema': QA03_AUTO_RESULT,
                'disposition': 'RESOURCE_DEFERRED',
                'mathematical_disposition': 'RESOURCE_DEFERRED',
                'reason': msg[:180],
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': QA03_AUTO_RESULT,
            'disposition': 'UNRESOLVED',
            'mathematical_disposition': 'UNRESOLVED',
            'reason': msg[:180],
            'proof_authority': {'replay_accepted': False},
        }
