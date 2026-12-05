"""V2-DUD-07 independent fail-closed v0 checker for O(witness) Presburger proof trees.

Strict solver/checker separation: ZERO imports from any solver, Rust bridge,
or subprocess module. Pure Python standard library (`int`, `fractions.Fraction`);
ZERO floats.

Eliminates the v1.11.6 Presburger `NOT(DNF)` exponential blowup by checking
compact proof-tree certificates (Farkas UNSAT, Chvatal-Gomory integral cuts,
GCD modular obstructions, exact Euclidean-division Skolem witnesses, finite
integer case splits, residue splits, and congruence proofs) in time proportional
to the witness size rather than re-running Cooper quantifier elimination.
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram

CERT = 'MATH_ENGINE_PRESBURGER_WITNESS_CERT_V1'
REPLAY = 'MATH_ENGINE_PRESBURGER_WITNESS_REPLAY_V1'


class PresburgerWitnessError(ValueError):
    pass


def _req(cond, code):
    if not cond:
        raise PresburgerWitnessError(code)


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
        'PW_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


def _ceil_div(a: int, d: int) -> int:
    """Exact ceil(a / d) for integer a and d > 0."""
    _req(d > 0, 'PW_NONPOSITIVE_DIVISOR')
    return -((-a) // d)


# ---------------------------------------------------------------------------
# Linear integer expressions: const + sum_{v} coeffs[v] * v
# Canonical form: (const: int, tuple(sorted((v, c) for c != 0)))
# ---------------------------------------------------------------------------

def _parse_lin(raw):
    _req(type(raw) is dict and set(raw) == {'const', 'coeffs'}, 'PW_LIN_FIELDS')
    c = raw['const']
    coeffs = raw['coeffs']
    _req(type(c) is int and type(coeffs) is dict, 'PW_LIN_TYPES')
    items = []
    for k, v in coeffs.items():
        _req(type(k) is str and len(k) > 0 and type(v) is int, 'PW_LIN_COEFF_TYPE')
        if v != 0:
            items.append((k, v))
    items.sort()
    return (c, tuple(items))


def _lin_neg(lin):
    c, items = lin
    return (-c, tuple((k, -v) for k, v in items))


def _lin_add(a, b, scale_b=1):
    ca, ia = a
    cb, ib = b
    acc = dict(ia)
    for k, v in ib:
        nv = acc.get(k, 0) + v * scale_b
        if nv == 0:
            acc.pop(k, None)
        else:
            acc[k] = nv
    return (ca + cb * scale_b, tuple(sorted(acc.items())))


def _lin_scale(lin, s: int):
    if s == 0:
        return (0, ())
    c, items = lin
    return (c * s, tuple((k, v * s) for k, v in items))


def _lin_vars(lin):
    return {k for k, _ in lin[1]}


def _lin_subst(lin, var: str, repl):
    """Substitute `var` -> `repl` (a linear expression) inside `lin`."""
    c, items = lin
    coeff = 0
    rest = []
    for k, v in items:
        if k == var:
            coeff = v
        else:
            rest.append((k, v))
    if coeff == 0:
        return lin
    return _lin_add((c, tuple(rest)), repl, coeff)


# ---------------------------------------------------------------------------
# Presburger Formula AST
# ---------------------------------------------------------------------------

def _parse_formula(raw, ram: RamProgress, depth=0):
    ram.tick()
    _req(depth <= 256, 'PW_FORMULA_DEPTH_LIMIT')
    _req(type(raw) is dict and 'op' in raw, 'PW_FORMULA_DICT')
    op = raw['op']
    if op in ('true', 'false'):
        _req(set(raw) == {'op'}, 'PW_BOOL_FIELDS')
        return (op,)
    if op == 'le':
        _req(set(raw) == {'op', 'expr'}, 'PW_LE_FIELDS')
        return ('le', _parse_lin(raw['expr']))
    if op == 'eq':
        _req(set(raw) == {'op', 'expr'}, 'PW_EQ_FIELDS')
        return ('eq', _parse_lin(raw['expr']))
    if op in ('divides', 'not_divides'):
        _req(set(raw) == {'op', 'm', 'expr'}, 'PW_DIV_FIELDS')
        m = raw['m']
        _req(type(m) is int and m > 0, 'PW_DIV_MODULUS_POS')
        return (op, m, _parse_lin(raw['expr']))
    if op == 'not':
        _req(set(raw) == {'op', 'arg'}, 'PW_NOT_FIELDS')
        return ('not', _parse_formula(raw['arg'], ram, depth + 1))
    if op in ('and', 'or'):
        _req(set(raw) == {'op', 'args'} and type(raw['args']) is list and len(raw['args']) >= 1,
             'PW_BOOL_ARGS')
        return (op, tuple(_parse_formula(a, ram, depth + 1) for a in raw['args']))
    if op == 'implies':
        _req(set(raw) == {'op', 'args'} and type(raw['args']) is list and len(raw['args']) == 2,
             'PW_IMPLIES_ARGS')
        return ('implies',
                _parse_formula(raw['args'][0], ram, depth + 1),
                _parse_formula(raw['args'][1], ram, depth + 1))
    if op in ('forall', 'exists'):
        _req(set(raw) == {'op', 'var', 'body'}, 'PW_QUANT_FIELDS')
        v = raw['var']
        _req(type(v) is str and len(v) > 0, 'PW_QUANT_VAR')
        return (op, v, _parse_formula(raw['body'], ram, depth + 1))
    raise PresburgerWitnessError('PW_UNKNOWN_FORMULA_OP:' + str(op))


def _free_vars(f):
    op = f[0]
    if op in ('true', 'false'):
        return set()
    if op in ('le', 'eq'):
        return _lin_vars(f[1])
    if op in ('divides', 'not_divides'):
        return _lin_vars(f[2])
    if op == 'not':
        return _free_vars(f[1])
    if op in ('and', 'or'):
        out = set()
        for a in f[1]:
            out |= _free_vars(a)
        return out
    if op == 'implies':
        return _free_vars(f[1]) | _free_vars(f[2])
    if op in ('forall', 'exists'):
        return _free_vars(f[2]) - {f[1]}
    raise PresburgerWitnessError('PW_INTERNAL_OP')


def _negate_formula(f):
    """Exact logical negation over Z (preserves integer semantics)."""
    op = f[0]
    if op == 'true':
        return ('false',)
    if op == 'false':
        return ('true',)
    if op == 'le':
        # not (expr <= 0)  <=>  expr >= 1  <=>  -expr + 1 <= 0
        c, items = _lin_neg(f[1])
        return ('le', (c + 1, items))
    if op == 'eq':
        # not (expr == 0)  <=>  (expr + 1 <= 0) or (-expr + 1 <= 0)
        c1, i1 = f[1]
        c2, i2 = _lin_neg(f[1])
        return ('or', (('le', (c1 + 1, i1)), ('le', (c2 + 1, i2))))
    if op == 'divides':
        return ('not_divides', f[1], f[2])
    if op == 'not_divides':
        return ('divides', f[1], f[2])
    if op == 'not':
        return f[1]
    if op == 'and':
        return ('or', tuple(_negate_formula(a) for a in f[1]))
    if op == 'or':
        return ('and', tuple(_negate_formula(a) for a in f[1]))
    if op == 'implies':
        return ('and', (f[1], _negate_formula(f[2])))
    if op == 'forall':
        return ('exists', f[1], _negate_formula(f[2]))
    if op == 'exists':
        return ('forall', f[1], _negate_formula(f[2]))
    raise PresburgerWitnessError('PW_INTERNAL_NEG')


def _eval_ground(f):
    """Exact ground evaluation of a closed quantifier-free formula."""
    op = f[0]
    if op == 'true':
        return True
    if op == 'false':
        return False
    if op == 'le':
        _req(len(f[1][1]) == 0, 'PW_GROUND_HAS_VARS')
        return f[1][0] <= 0
    if op == 'eq':
        _req(len(f[1][1]) == 0, 'PW_GROUND_HAS_VARS')
        return f[1][0] == 0
    if op == 'divides':
        _req(len(f[2][1]) == 0, 'PW_GROUND_HAS_VARS')
        return f[2][0] % f[1] == 0
    if op == 'not_divides':
        _req(len(f[2][1]) == 0, 'PW_GROUND_HAS_VARS')
        return f[2][0] % f[1] != 0
    if op == 'not':
        return not _eval_ground(f[1])
    if op == 'and':
        return all(_eval_ground(a) for a in f[1])
    if op == 'or':
        return any(_eval_ground(a) for a in f[1])
    if op == 'implies':
        return (not _eval_ground(f[1])) or _eval_ground(f[2])
    raise PresburgerWitnessError('PW_GROUND_QUANTIFIED')


def _subst_formula(f, var: str, repl):
    """Capture-avoiding substitution of `var` -> linear `repl` in `f`."""
    op = f[0]
    if op in ('true', 'false'):
        return f
    if op in ('le', 'eq'):
        return (op, _lin_subst(f[1], var, repl))
    if op in ('divides', 'not_divides'):
        return (op, f[1], _lin_subst(f[2], var, repl))
    if op == 'not':
        return ('not', _subst_formula(f[1], var, repl))
    if op in ('and', 'or'):
        return (op, tuple(_subst_formula(a, var, repl) for a in f[1]))
    if op == 'implies':
        return ('implies', _subst_formula(f[1], var, repl), _subst_formula(f[2], var, repl))
    if op in ('forall', 'exists'):
        if f[1] == var:
            return f
        _req(f[1] not in _lin_vars(repl), 'PW_SUBST_VAR_CAPTURE')
        return (op, f[1], _subst_formula(f[2], var, repl))
    raise PresburgerWitnessError('PW_INTERNAL_SUBST')


# ---------------------------------------------------------------------------
# Proof context & recursive-free/bounded-depth proof-tree checker
# ---------------------------------------------------------------------------

def _add_fact(ctx_facts, f):
    """Flatten conjunctions and equalities into context facts list."""
    op = f[0]
    if op == 'true':
        return
    if op == 'and':
        for a in f[1]:
            _add_fact(ctx_facts, a)
        return
    if op == 'eq':
        # expr == 0  <=>  expr <= 0 and -expr <= 0
        ctx_facts.append(('le', f[1]))
        ctx_facts.append(('le', _lin_neg(f[1])))
        ctx_facts.append(f)
        return
    if op == 'not':
        _add_fact(ctx_facts, _negate_formula(f[1]))
        return
    ctx_facts.append(f)


def _check_proof(node, facts, scope_vars, goal, stats, ram: RamProgress, depth=0):
    ram.tick()
    _req(depth <= 512, 'PW_PROOF_DEPTH_LIMIT')
    _req(type(node) is dict and 'rule' in node, 'PW_NODE_DICT')
    rule = node['rule']
    stats['nodes'] += 1
    stats['rules'][rule] = stats['rules'].get(rule, 0) + 1

    if rule == 'TRUE_INTRO':
        _req(set(node) == {'rule'}, 'PW_TRUE_FIELDS')
        _req(goal == ('true',), 'PW_TRUE_GOAL_MISMATCH')
        return

    if rule == 'GROUND_EVAL':
        _req(set(node) == {'rule'}, 'PW_GROUND_FIELDS')
        _req(_eval_ground(goal), 'PW_GROUND_EVAL_FALSE')
        return

    if rule == 'HYPOTHESIS':
        _req(set(node) == {'rule', 'fact_index'}, 'PW_HYP_FIELDS')
        idx = node['fact_index']
        _req(type(idx) is int and 0 <= idx < len(facts), 'PW_HYP_INDEX')
        _req(facts[idx] == goal or facts[idx] == ('false',), 'PW_HYP_MISMATCH')
        return

    if rule == 'FORALL_INTRO':
        _req(set(node) == {'rule', 'child'}, 'PW_FORALL_FIELDS')
        _req(goal[0] == 'forall', 'PW_FORALL_GOAL')
        v, body = goal[1], goal[2]
        _req(v not in scope_vars, 'PW_FORALL_VAR_SHADOWING')
        _check_proof(node['child'], facts, scope_vars | {v}, body, stats, ram, depth + 1)
        return

    if rule == 'IMPLIES_INTRO':
        _req(set(node) == {'rule', 'child'}, 'PW_IMPLIES_FIELDS')
        _req(goal[0] == 'implies', 'PW_IMPLIES_GOAL')
        nf = list(facts)
        _add_fact(nf, goal[1])
        _check_proof(node['child'], nf, scope_vars, goal[2], stats, ram, depth + 1)
        return

    if rule == 'AND_INTRO':
        _req(set(node) == {'rule', 'children'}, 'PW_AND_FIELDS')
        _req(goal[0] == 'and', 'PW_AND_GOAL')
        children = node['children']
        _req(type(children) is list and len(children) == len(goal[1]), 'PW_AND_ARITY')
        for ch, subg in zip(children, goal[1]):
            _check_proof(ch, facts, scope_vars, subg, stats, ram, depth + 1)
        return

    if rule == 'OR_INTRO':
        _req(set(node) == {'rule', 'branch_index', 'child'}, 'PW_OR_INTRO_FIELDS')
        _req(goal[0] == 'or', 'PW_OR_INTRO_GOAL')
        idx = node['branch_index']
        _req(type(idx) is int and 0 <= idx < len(goal[1]), 'PW_OR_INTRO_INDEX')
        _check_proof(node['child'], facts, scope_vars, goal[1][idx], stats, ram, depth + 1)
        return

    if rule == 'NOT_INTRO':
        _req(set(node) == {'rule', 'child'}, 'PW_NOT_INTRO_FIELDS')
        _req(goal[0] == 'not', 'PW_NOT_INTRO_GOAL')
        nf = list(facts)
        _add_fact(nf, goal[1])
        _check_proof(node['child'], nf, scope_vars, ('false',), stats, ram, depth + 1)
        return

    if rule == 'ASSUME_NEGATION':
        _req(set(node) == {'rule', 'child'}, 'PW_RAA_FIELDS')
        nf = list(facts)
        _add_fact(nf, _negate_formula(goal))
        _check_proof(node['child'], nf, scope_vars, ('false',), stats, ram, depth + 1)
        return

    if rule == 'EXISTS_WITNESS':
        # Pure affine witness y = expr(scope_vars)
        _req(set(node) == {'rule', 'term', 'child'}, 'PW_EXISTS_WITNESS_FIELDS')
        _req(goal[0] == 'exists', 'PW_EXISTS_WITNESS_GOAL')
        y, body = goal[1], goal[2]
        term = _parse_lin(node['term'])
        _req(_lin_vars(term) <= scope_vars, 'PW_WITNESS_UNBOUND_VAR')
        inst = _subst_formula(body, y, term)
        _check_proof(node['child'], facts, scope_vars, inst, stats, ram, depth + 1)
        return

    if rule == 'EXISTS_SKOLEM':
        # Euclidean-division Skolem witness:
        #   q = floor(num(scope_vars) / denom),  denom > 0
        #   y = scale * q + offset(scope_vars)
        # Soundness over Z: for every assignment of scope_vars, Euclidean division
        # guarantees existence of unique q in Z with 0 <= num - denom * q <= denom - 1,
        # i.e. (denom * q - num <= 0) and (num - denom * q - (denom - 1) <= 0).
        _req(
            set(node) == {'rule', 'q_var', 'numerator', 'denominator', 'scale', 'offset', 'child'},
            'PW_SKOLEM_FIELDS',
        )
        _req(goal[0] == 'exists', 'PW_SKOLEM_GOAL')
        y, body = goal[1], goal[2]
        q_var = node['q_var']
        _req(type(q_var) is str and len(q_var) > 0, 'PW_SKOLEM_QVAR')
        _req(q_var not in scope_vars and q_var != y and q_var not in _free_vars(body),
             'PW_SKOLEM_QVAR_NOT_FRESH')
        num = _parse_lin(node['numerator'])
        _req(_lin_vars(num) <= scope_vars, 'PW_SKOLEM_NUM_UNBOUND')
        denom = node['denominator']
        _req(type(denom) is int and denom > 0, 'PW_SKOLEM_DENOM_POS')
        scale = node['scale']
        _req(type(scale) is int, 'PW_SKOLEM_SCALE_INT')
        offset = _parse_lin(node['offset'])
        _req(_lin_vars(offset) <= scope_vars, 'PW_SKOLEM_OFFSET_UNBOUND')

        # Build defining bounds for q:
        #   1) denom * q - num <= 0
        #   2) num - denom * q - (denom - 1) <= 0
        q_lin = (0, ((q_var, 1),))
        dq_minus_num = _lin_add(_lin_scale(q_lin, denom), num, -1)
        num_minus_dq_rem = _lin_add(_lin_add(num, _lin_scale(q_lin, denom), -1), (-(denom - 1), ()))

        # y = scale * q + offset
        y_term = _lin_add(_lin_scale(q_lin, scale), offset, 1)
        inst = _subst_formula(body, y, y_term)

        nf = list(facts)
        nf.append(('le', dq_minus_num))
        nf.append(('le', num_minus_dq_rem))
        _check_proof(node['child'], nf, scope_vars | {q_var}, inst, stats, ram, depth + 1)
        return

    if rule == 'CASE_SPLIT':
        # Complete integer dichotomy: expr <= 0  OR  -expr + 1 <= 0 (i.e. expr >= 1)
        _req(set(node) == {'rule', 'expr', 'le_branch', 'gt_branch'}, 'PW_CASE_SPLIT_FIELDS')
        expr = _parse_lin(node['expr'])
        _req(_lin_vars(expr) <= scope_vars, 'PW_CASE_SPLIT_UNBOUND')
        nf1 = list(facts)
        nf1.append(('le', expr))
        _check_proof(node['le_branch'], nf1, scope_vars, goal, stats, ram, depth + 1)
        c_neg, i_neg = _lin_neg(expr)
        nf2 = list(facts)
        nf2.append(('le', (c_neg + 1, i_neg)))
        _check_proof(node['gt_branch'], nf2, scope_vars, goal, stats, ram, depth + 1)
        return

    if rule == 'OR_ELIM':
        _req(set(node) == {'rule', 'fact_index', 'branches'}, 'PW_OR_ELIM_FIELDS')
        idx = node['fact_index']
        _req(type(idx) is int and 0 <= idx < len(facts), 'PW_OR_ELIM_INDEX')
        disj = facts[idx]
        _req(disj[0] == 'or', 'PW_OR_ELIM_NOT_OR')
        branches = node['branches']
        _req(type(branches) is list and len(branches) == len(disj[1]), 'PW_OR_ELIM_ARITY')
        for br, alt in zip(branches, disj[1]):
            nf = list(facts)
            _add_fact(nf, alt)
            _check_proof(br, nf, scope_vars, goal, stats, ram, depth + 1)
        return

    if rule == 'RESIDUE_SPLIT':
        # Complete finite case split on expr == m * k + r for r in {0, ..., m-1}
        _req(set(node) == {'rule', 'expr', 'm', 'k_var', 'branches'}, 'PW_RESIDUE_FIELDS')
        expr = _parse_lin(node['expr'])
        _req(_lin_vars(expr) <= scope_vars, 'PW_RESIDUE_UNBOUND')
        m = node['m']
        _req(type(m) is int and 2 <= m <= 4096, 'PW_RESIDUE_MODULUS')
        k_var = node['k_var']
        _req(
            type(k_var) is str and len(k_var) > 0
            and k_var not in scope_vars and k_var not in _free_vars(goal),
            'PW_RESIDUE_KVAR_NOT_FRESH',
        )
        branches = node['branches']
        _req(type(branches) is list and len(branches) == m, 'PW_RESIDUE_INCOMPLETE_BRANCHES')
        k_lin = (0, ((k_var, m),))
        for r, br in enumerate(branches):
            # expr - m*k - r == 0
            eq_expr = _lin_add(_lin_add(expr, k_lin, -1), (-r, ()))
            nf = list(facts)
            _add_fact(nf, ('eq', eq_expr))
            _check_proof(br, nf, scope_vars | {k_var}, goal, stats, ram, depth + 1)
        return

    if rule == 'DIVIDES_ELIM':
        # From (divides m expr) in facts, introduce fresh k_var with expr - m*k_var == 0
        _req(set(node) == {'rule', 'fact_index', 'k_var', 'child'}, 'PW_DIV_ELIM_FIELDS')
        idx = node['fact_index']
        _req(type(idx) is int and 0 <= idx < len(facts), 'PW_DIV_ELIM_INDEX')
        f = facts[idx]
        _req(f[0] == 'divides', 'PW_DIV_ELIM_NOT_DIVIDES')
        m, expr = f[1], f[2]
        k_var = node['k_var']
        _req(
            type(k_var) is str and len(k_var) > 0
            and k_var not in scope_vars and k_var not in _free_vars(goal),
            'PW_DIV_ELIM_KVAR_NOT_FRESH',
        )
        eq_expr = _lin_add(expr, (0, ((k_var, m),)), -1)
        nf = list(facts)
        _add_fact(nf, ('eq', eq_expr))
        _check_proof(node['child'], nf, scope_vars | {k_var}, goal, stats, ram, depth + 1)
        return

    if rule == 'NOT_DIVIDES_ELIM':
        # From (not_divides m expr) in facts, split over r in {1, ..., m-1}: expr == m*k + r
        _req(set(node) == {'rule', 'fact_index', 'k_var', 'branches'}, 'PW_NDIV_ELIM_FIELDS')
        idx = node['fact_index']
        _req(type(idx) is int and 0 <= idx < len(facts), 'PW_NDIV_ELIM_INDEX')
        f = facts[idx]
        _req(f[0] == 'not_divides', 'PW_NDIV_ELIM_NOT_NDIV')
        m, expr = f[1], f[2]
        _req(2 <= m <= 4096, 'PW_NDIV_MODULUS')
        k_var = node['k_var']
        _req(
            type(k_var) is str and len(k_var) > 0
            and k_var not in scope_vars and k_var not in _free_vars(goal),
            'PW_NDIV_KVAR_NOT_FRESH',
        )
        branches = node['branches']
        _req(type(branches) is list and len(branches) == m - 1, 'PW_NDIV_INCOMPLETE_BRANCHES')
        k_lin = (0, ((k_var, m),))
        for r_idx, br in enumerate(branches):
            r = r_idx + 1
            eq_expr = _lin_add(_lin_add(expr, k_lin, -1), (-r, ()))
            nf = list(facts)
            _add_fact(nf, ('eq', eq_expr))
            _check_proof(br, nf, scope_vars | {k_var}, goal, stats, ram, depth + 1)
        return

    if rule == 'INTEGRAL_CUT':
        # Chvatal-Gomory cut:
        # Given facts[idx] = ('le', (c, items)) and divisor d > 0 such that d | coeff for all items,
        # derive ('le', (ceil(c / d), ((v, coeff // d), ...))).
        _req(set(node) == {'rule', 'fact_index', 'divisor', 'child'}, 'PW_CUT_FIELDS')
        idx = node['fact_index']
        d = node['divisor']
        _req(type(idx) is int and 0 <= idx < len(facts), 'PW_CUT_INDEX')
        _req(type(d) is int and d > 0, 'PW_CUT_DIVISOR_POS')
        f = facts[idx]
        _req(f[0] == 'le', 'PW_CUT_NOT_LE')
        c, items = f[1]
        new_items = []
        for k, v in items:
            _req(v % d == 0, 'PW_CUT_COEFF_NOT_DIVISIBLE')
            new_items.append((k, v // d))
        cut_expr = (_ceil_div(c, d), tuple(new_items))
        nf = list(facts)
        nf.append(('le', cut_expr))
        _check_proof(node['child'], nf, scope_vars, goal, stats, ram, depth + 1)
        return

    if rule == 'FARKAS_DERIVE':
        # Derive a new integer inequality sum lambda_j L_j <= 0 (multipliers >= 0, exact integer result)
        # Useful before INTEGRAL_CUT!
        _req(set(node) == {'rule', 'terms', 'child'}, 'PW_FARKAS_DERIVE_FIELDS')
        terms = node['terms']
        _req(type(terms) is list and len(terms) >= 1, 'PW_FARKAS_DERIVE_EMPTY')
        const_acc = Fraction(0)
        coeff_acc = {}
        for item in terms:
            _req(type(item) is dict and set(item) == {'fact_index', 'mult'}, 'PW_FARKAS_TERM_FIELDS')
            idx = item['fact_index']
            mult = _rat(item['mult'])
            _req(mult >= 0, 'PW_FARKAS_NEGATIVE_MULT')
            _req(type(idx) is int and 0 <= idx < len(facts), 'PW_FARKAS_INDEX')
            f = facts[idx]
            _req(f[0] == 'le', 'PW_FARKAS_NOT_LE')
            c, items = f[1]
            const_acc += mult * c
            for k, v in items:
                coeff_acc[k] = coeff_acc.get(k, Fraction(0)) + mult * v
        # Ensure all resulting variable coefficients are exact integers; const rounded via ceil!
        # Wait: sum lambda_j (a_j.x + c_j) <= 0  =>  sum (int_i) x_i + ceil(const_acc) <= 0!
        # Check: if const_acc = 1/2, then integer LHS <= -1/2 => integer LHS <= -1 => LHS + 1 <= 0,
        # and ceil(1/2) = 1. If const_acc = -1/2, integer LHS <= 1/2 => integer LHS <= 0 => LHS + 0 <= 0,
        # and ceil(-1/2) = 0. Exact!
        int_items = []
        for k, v in sorted(coeff_acc.items()):
            _req(v.denominator == 1, 'PW_FARKAS_DERIVE_NONINTEGER_COEFF')
            if v.numerator != 0:
                int_items.append((k, v.numerator))
        c_ceil = _ceil_div(const_acc.numerator, const_acc.denominator)
        nf = list(facts)
        nf.append(('le', (c_ceil, tuple(int_items))))
        _check_proof(node['child'], nf, scope_vars, goal, stats, ram, depth + 1)
        return

    if rule == 'FARKAS_UNSAT':
        # Nonnegative rational combination of ('le', L_j) in facts canceling all vars and yielding const > 0.
        _req(set(node) == {'rule', 'terms'}, 'PW_FARKAS_FIELDS')
        terms = node['terms']
        _req(type(terms) is list and len(terms) >= 1, 'PW_FARKAS_EMPTY')
        const_acc = Fraction(0)
        coeff_acc = {}
        for item in terms:
            _req(type(item) is dict and set(item) == {'fact_index', 'mult'}, 'PW_FARKAS_TERM_FIELDS')
            idx = item['fact_index']
            mult = _rat(item['mult'])
            _req(mult >= 0, 'PW_FARKAS_NEGATIVE_MULT')
            _req(type(idx) is int and 0 <= idx < len(facts), 'PW_FARKAS_INDEX')
            f = facts[idx]
            _req(f[0] == 'le', 'PW_FARKAS_NOT_LE')
            c, items = f[1]
            const_acc += mult * c
            for k, v in items:
                coeff_acc[k] = coeff_acc.get(k, Fraction(0)) + mult * v
        for v in coeff_acc.values():
            _req(v == 0, 'PW_FARKAS_VAR_NOT_CANCELED')
        _req(const_acc > 0, 'PW_FARKAS_CONST_NOT_POSITIVE')
        return

    if rule == 'MODULAR_UNSAT':
        # GCD obstruction on a ('divides', m, expr) or ('eq', expr) fact in context.
        _req(set(node) == {'rule', 'fact_index'}, 'PW_MOD_UNSAT_FIELDS')
        idx = node['fact_index']
        _req(type(idx) is int and 0 <= idx < len(facts), 'PW_MOD_UNSAT_INDEX')
        f = facts[idx]
        if f[0] == 'divides':
            m, (c, items) = f[1], f[2]
            g = m
        elif f[0] == 'eq':
            c, items = f[1]
            g = 0
        else:
            raise PresburgerWitnessError('PW_MOD_UNSAT_NOT_DIV_OR_EQ')
        for _, coeff in items:
            g = gcd(g, abs(coeff))
        if g == 0:
            _req(c != 0, 'PW_MOD_UNSAT_TRIVIAL_ZERO')
        else:
            _req(c % g != 0, 'PW_MOD_UNSAT_DIVISIBLE_NO_OBSTRUCTION')
        return

    if rule == 'CONGRUENCE_PROVE':
        # Prove goal = ('divides', m, target_expr) by exhibiting:
        #   target_expr == m * quotient_expr + sum_j (u_j * fact_expr_j)
        # where each referenced fact is ('eq', fact_expr_j) or ('divides', m_j, fact_expr_j)
        # with m | m_j (exact integer multipliers u_j).
        _req(set(node) == {'rule', 'quotient', 'fact_terms'}, 'PW_CONG_PROVE_FIELDS')
        _req(goal[0] == 'divides', 'PW_CONG_PROVE_GOAL')
        m, target = goal[1], goal[2]
        quot = _parse_lin(node['quotient'])
        _req(_lin_vars(quot) <= scope_vars, 'PW_CONG_QUOT_UNBOUND')
        acc = _lin_scale(quot, m)
        fact_terms = node['fact_terms']
        _req(type(fact_terms) is list, 'PW_CONG_TERMS_LIST')
        for item in fact_terms:
            _req(type(item) is dict and set(item) == {'fact_index', 'mult'}, 'PW_CONG_TERM_FIELDS')
            idx = item['fact_index']
            u = item['mult']
            _req(type(idx) is int and 0 <= idx < len(facts) and type(u) is int, 'PW_CONG_TERM_TYPE')
            f = facts[idx]
            if f[0] == 'eq':
                acc = _lin_add(acc, f[1], u)
            elif f[0] == 'divides':
                _req(f[1] % m == 0, 'PW_CONG_MODULUS_NOT_MULTIPLE')
                acc = _lin_add(acc, f[2], u)
            else:
                raise PresburgerWitnessError('PW_CONG_FACT_NOT_EQ_OR_DIV')
        _req(acc == target, 'PW_CONG_PROVE_RESIDUAL_NONZERO')
        return

    raise PresburgerWitnessError('PW_UNKNOWN_PROOF_RULE:' + str(rule))


def verify(cert):
    """Fail-closed independent verifier for MATH_ENGINE_PRESBURGER_WITNESS_CERT_V1."""
    try:
        require_ram()
        ram = RamProgress()
        _req(
            type(cert) is dict
            and set(cert) == {'schema', 'claim', 'witness', 'checker_source_sha256', 'sha256'},
            'PW_CERT_FIELDS',
        )
        _req(cert['schema'] == CERT, 'PW_CERT_SCHEMA')
        actual_checker_sha = sha256(Path(__file__).read_bytes()).hexdigest()
        _req(cert['checker_source_sha256'] == actual_checker_sha, 'PW_CHECKER_STALE')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _req(cert['sha256'] == expected_sha, 'PW_CERT_DIGEST_MISMATCH')

        claim = cert['claim']
        witness = cert['witness']
        _req(type(claim) is dict and type(witness) is dict, 'PW_CLAIM_WITNESS_DICT')
        _req(set(claim) == {'kind', 'formula', 'disposition'}, 'PW_CLAIM_FIELDS')
        _req(claim['kind'] == 'presburger_sentence', 'PW_CLAIM_KIND')
        disp = claim['disposition']
        _req(disp in ('PROVED', 'REFUTED'), 'PW_CLAIM_DISPOSITION')
        _req(set(witness) == {'proof'}, 'PW_WITNESS_FIELDS')

        formula = _parse_formula(claim['formula'], ram)
        _req(len(_free_vars(formula)) == 0, 'PW_FORMULA_NOT_CLOSED_SENTENCE')

        target_goal = formula if disp == 'PROVED' else _negate_formula(formula)
        stats = {'nodes': 0, 'rules': {}}
        _check_proof(witness['proof'], [], set(), target_goal, stats, ram)

        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_PRESBURGER_WITNESS_REPLAYED',
            'mathematical_disposition': disp,
            'certificate_sha256': cert['sha256'],
            'checker_source_sha256': actual_checker_sha,
            'proof_nodes_checked': stats['nodes'],
            'rules_used': stats['rules'],
            'solver_shared_logic': False,
            'zero_floats': True,
            'scope': 'EXACT_O_WITNESS_PRESBURGER_PROOF_TREE_OVER_Z',
        }
    except (PresburgerWitnessError, ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_PRESBURGER_WITNESS_CERTIFICATE',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
