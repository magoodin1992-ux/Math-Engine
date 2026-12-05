"""Pillar D live Lean 4 Core kernel bridge (ME-DUD-14 closure for v2.0 Core).

Zero-Mathlib, pure Lean 4 Core (`Init` + built-in `grind`/`omega`) kernel
certification for independently replayed Pillar A, Pillar B, and Pillar C
certificates. Never trusts solver outputs, never executes caller-supplied
Lean source, and enforces fail-closed `-DwarningAsError=true` plus
`#print axioms` auditing (only {propext, Classical.choice, Quot.sound};
zero `sorryAx` or custom axioms).
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import tempfile

from math_lean_bridge import audit_lean_axioms, STANDARD_LEAN_AXIOMS
from math_memory_guard import require_ram
from . import poly_syzygy_checker as psc
from . import unified_proof_dag_checker as updc
from . import presburger_witness_checker as pwc
from . import laporta_baikov_checker as lbc
from . import qsim_replay as qsc

REQUEST = 'MATH_ENGINE_LEAN4_V2_CERT_REQUEST_V1'
RECEIPT = 'MATH_ENGINE_LEAN4_V2_RECEIPT_V1'
RESULT = 'MATH_ENGINE_LEAN4_V2_RESULT_V1'
CHECK_RESULT = 'MATH_ENGINE_LEAN4_V2_CHECK_V1'

EXPECTED_LEAN_VERSION_RE = re.compile(r'Lean \(version 4\.')
_FORBIDDEN_TOKENS = re.compile(r'\b(sorry|admit|axiom|opaque)\b')
DEFAULT_LEAN_BIN = Path.home() / '.elan' / 'bin' / ('lean.exe' if os.name == 'nt' else 'lean')
THEOREM_NAME = 'math_engine_v2_theorem'


def _canon(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False
    )


def _digest(obj):
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _source_hash():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def _rat(raw):
    return Fraction(raw[0], raw[1])


def _int_lit(n: int) -> str:
    return f'({n} : Int)' if n < 0 else str(n)


def _lcm_denoms(fracs) -> int:
    d = 1
    for f in fracs:
        d = lcm(d, f.denominator)
    return d


def _poly_multivar_lean(poly_dict, var_names, scale: int = 1) -> str:
    """Format exact integer-cleared multivariate polynomial dict[exp_tuple -> Fraction]."""
    terms = []
    for exp in sorted(poly_dict.keys()):
        val = poly_dict[exp] * scale
        if val == 0:
            continue
        if val.denominator != 1:
            raise ValueError('LEAN_V2_NONINTEGRAL_SCALED_COEFF')
        c = val.numerator
        factors = []
        for vname, power in zip(var_names, exp):
            if power == 1:
                factors.append(vname)
            elif power > 1:
                factors.append(f'({vname} ^ {power})')
        if not factors:
            terms.append(_int_lit(c))
        elif c == 1:
            terms.append(' * '.join(factors))
        elif c == -1:
            terms.append('(-' + ' * '.join(factors) + ')')
        else:
            terms.append(f'({_int_lit(c)} * ' + ' * '.join(factors) + ')')
    if not terms:
        return '(0 : Int)'
    return '(' + ' + '.join(terms) + ')'


def _univar_lean(coeffs, var_name: str, scale: int = 1) -> str:
    terms = []
    for deg, f in enumerate(coeffs):
        val = f * scale
        if val == 0:
            continue
        if val.denominator != 1:
            raise ValueError('LEAN_V2_NONINTEGRAL_UNIVAR_COEFF')
        c = val.numerator
        if deg == 0:
            terms.append(_int_lit(c))
        elif deg == 1:
            terms.append(f'({_int_lit(c)} * {var_name})')
        else:
            terms.append(f'({_int_lit(c)} * ({var_name} ^ {deg}))')
    if not terms:
        return '(0 : Int)'
    return '(' + ' + '.join(terms) + ')'


def _emit_bessel_pf_lean(pf_cert):
    """Build exact Lean 4 Core theorem for Sym^n(Bessel) annihilation & Borel-squared PF recurrence."""
    claim = pf_cert['claim']
    witness = pf_cert['witness']
    n = claim['edge_count']
    B = [[_rat(c) for c in px] for px in witness['bessel_operator_B']]
    ram = psc.RamProgress()

    # Recompute exact theta_x^j(y^n) derivatives in Q[X, y, dy]
    derivs = [{(0, n, 0): Fraction(1)}]
    for _ in range(len(B) - 1):
        derivs.append(psc._theta_bessel_step(derivs[-1], ram))

    # Build symbolic expression sum_{j,m} (scale * b_{j,m}) * X^m * (theta_x^j(y^n)) = 0
    b_scale = _lcm_denoms(c for px in B for c in px)
    ann_terms = []
    for j, px in enumerate(B):
        d_expr = _poly_multivar_lean(derivs[j], ('X', 'y', 'dy'), scale=1)
        for m, bjm in enumerate(px):
            if bjm == 0:
                continue
            ci = (bjm * b_scale).numerator
            x_part = '' if m == 0 else (' * X' if m == 1 else f' * (X ^ {m})')
            ann_terms.append(f'({_int_lit(ci)}{x_part} * {d_expr})')
    ann_lhs = '(' + ' + '.join(ann_terms) + ')'

    # Recurrence polynomial identity C(k) * R_m(k) = S_m(k) for each m = 0..M
    cf = [_rat(c) for c in claim['common_factor_poly']]
    rec_polys = [[_rat(c) for c in pk] for pk in claim['recurrence_polys']]
    max_m = max(len(px) for px in B) - 1

    rec_conjuncts = []
    for m in range(max_m + 1):
        falling = [Fraction(1)]
        for i in range(m):
            falling = psc._univariate_mul(falling, [Fraction(-i), Fraction(1)])
        falling_sq = psc._univariate_mul(falling, falling)
        inner = [Fraction(0)]
        lin_2km = [Fraction(-2 * m), Fraction(2)]
        for j, px in enumerate(B):
            bjm = px[m] if m < len(px) else Fraction(0)
            if bjm == 0:
                continue
            inner = psc._univariate_add(inner, [c * bjm for c in psc._univariate_pow(lin_2km, j)])
        s_m = psc._univariate_mul(falling_sq, inner)
        s_cf = _lcm_denoms(cf)
        s_rm = _lcm_denoms(rec_polys[m])
        s_sm = _lcm_denoms(s_m)
        common_scale = lcm(s_cf * s_rm, s_sm)
        lhs_cf = _univar_lean(cf, 'k', scale=s_cf)
        lhs_rm = _univar_lean(rec_polys[m], 'k', scale=common_scale // s_cf)
        rhs_sm = _univar_lean(s_m, 'k', scale=common_scale)
        rec_conjuncts.append(f'({lhs_cf} * {lhs_rm} = {rhs_sm})')

    rec_all = ' ∧\n    '.join(rec_conjuncts)
    statement = (
        f'∀ X y dy k : Int,\n'
        f'    {ann_lhs} = (0 : Int) ∧\n'
        f'    {rec_all}'
    )
    source = (
        'set_option autoImplicit false\n\n'
        f'-- Math Engine v2.0 Pillar A -> Pillar D Lean 4 Core Certificate\n'
        f'-- Exact {n}-edge ({n-1}-loop) equal-mass banana Sym^{n}(Bessel) annihilation\n'
        f'-- and universal Borel-squared Picard-Fuchs recurrence identity (all k >= 0).\n'
        f'theorem {THEOREM_NAME} : {statement} := by\n'
        '  intro X y dy k\n'
        '  grind\n'
    )
    return source, statement, f'EXACT_SYMN_BESSEL_AND_PF_RECURRENCE_LEAN4_CORE_N{n}'


def _emit_ideal_membership_lean(poly_cert):
    claim = poly_cert['claim']
    witness = poly_cert['witness']
    vars_list = claim['variables']
    n = len(vars_list)
    ram = psc.RamProgress()
    target = psc._parse_poly(claim['target'], n, ram)
    gens = [psc._parse_poly(g, n, ram) for g in claim['generators']]
    cofs = [psc._parse_poly(q, n, ram) for q in witness['cofactors']]

    all_fracs = list(target.values())
    for p in gens + cofs:
        all_fracs.extend(p.values())
    s_gen = _lcm_denoms(c for g in gens for c in g.values())
    s_cof = _lcm_denoms(c for q in cofs for c in q.values())
    s_tgt = _lcm_denoms(target.values())
    common = lcm(s_gen * s_cof, s_tgt)

    v_decl = ' '.join(f'v_{i}' for i in range(n))
    v_names = tuple(f'v_{i}' for i in range(n))
    lhs = _poly_multivar_lean(target, v_names, scale=common)
    rhs_terms = []
    for g, q in zip(gens, cofs):
        g_str = _poly_multivar_lean(g, v_names, scale=s_gen)
        q_str = _poly_multivar_lean(q, v_names, scale=common // s_gen)
        rhs_terms.append(f'({q_str} * {g_str})')
    rhs = '(' + ' + '.join(rhs_terms) + ')'
    statement = f'∀ {v_decl} : Int, {lhs} = {rhs}'
    source = (
        'set_option autoImplicit false\n\n'
        '-- Math Engine v2.0 Pillar A -> Pillar D Lean 4 Core Ideal Membership\n'
        f'theorem {THEOREM_NAME} : {statement} := by\n'
        f'  intro {v_decl}\n'
        '  grind\n'
    )
    return source, statement, 'EXACT_IDEAL_MEMBERSHIP_COFACTOR_IDENTITY_LEAN4_CORE'


def _dyadic_rat_ineq_lean(d_obj, q_n: int, q_d: int, op: str, *, is_lower: bool) -> str:
    """Compare dyadic m * 2^e against rational q_n / q_d via exact Int clearing."""
    m, e = d_obj['m'], d_obj['e']
    if is_lower:
        # q_n / q_d op m * 2^e
        if e >= 0:
            lhs = _int_lit(q_n)
            rhs = f'({_int_lit(m * q_d)} * (2 ^ {e}))'
        else:
            lhs = f'({_int_lit(q_n)} * (2 ^ {-e}))'
            rhs = _int_lit(m * q_d)
    else:
        # m * 2^e op q_n / q_d
        if e >= 0:
            lhs = f'({_int_lit(m * q_d)} * (2 ^ {e}))'
            rhs = _int_lit(q_n)
        else:
            lhs = _int_lit(m * q_d)
            rhs = f'({_int_lit(q_n)} * (2 ^ {-e}))'
    return f'({lhs} {op} {rhs})'


def _emit_dag_lean(dag_cert):
    """Export Pillar C DAG ending in BALL_TO_REAL_INEQ (banana PF OR Taylor/Ball enclosure)."""
    nodes = dag_cert['nodes']
    root = nodes[dag_cert['root']]
    if root.get('rule') != 'BALL_TO_REAL_INEQ':
        raise ValueError('LEAN_V2_DAG_ROOT_MUST_BE_BALL_TO_REAL_INEQ')
    src_node = nodes[root['source_node']]
    src_rule = src_node.get('rule')
    q_lo_n, q_lo_d = root['lower_bound']
    q_hi_n, q_hi_d = root['upper_bound']
    op = '<' if root['strict'] else '≤'

    if src_rule == 'PF_TO_PERIOD_BIND':
        pf_cert = nodes[src_node['pf_node']]['certificate']
        per_cert = nodes[src_node['period_node']]['certificate']
        _, pf_stmt, _ = _emit_bessel_pf_lean(pf_cert)
        lo_d = per_cert['claim']['lower']
        hi_d = per_cert['claim']['upper']
        lo_check = _dyadic_rat_ineq_lean(lo_d, q_lo_n, q_lo_d, op, is_lower=True)
        hi_check = _dyadic_rat_ineq_lean(hi_d, q_hi_n, q_hi_d, op, is_lower=False)
        statement = f'({pf_stmt}) ∧ ({lo_check} ∧ {hi_check})'
        source = (
            'set_option autoImplicit false\n\n'
            '-- Math Engine v2.0 Unified Cross-Theory Pillar A+B+C -> Pillar D Lean 4 Core Proof\n'
            f'theorem {THEOREM_NAME} : {statement} := by\n'
            '  constructor\n'
            '  · intro X y dy k\n'
            '    grind\n'
            '  · decide\n'
        )
        return source, statement, 'EXACT_BANANA_PF_AND_DYADIC_REAL_ORDER_TRANSFER_LEAN4_CORE'

    if src_rule in ('LEAF_PILLAR_B_TAYLOR', 'LEAF_PILLAR_B_BALL'):
        leaf_cert = src_node['certificate']
        claim = leaf_cert['claim']
        if src_rule == 'LEAF_PILLAR_B_TAYLOR' and claim.get('kind') == 'ode_ivp':
            cidx = src_node.get('component_index', 0)
            lo_d = claim['enclosures'][cidx]['lower']
            hi_d = claim['enclosures'][cidx]['upper']
        else:
            lo_d = claim['lower']
            hi_d = claim['upper']
        lo_check = _dyadic_rat_ineq_lean(lo_d, q_lo_n, q_lo_d, op, is_lower=True)
        hi_check = _dyadic_rat_ineq_lean(hi_d, q_hi_n, q_hi_d, op, is_lower=False)
        # Also assert dyadic lower <= upper directly in Lean 4!
        e_min = min(lo_d['e'], hi_d['e'])
        lo_s = lo_d['m'] << (lo_d['e'] - e_min)
        hi_s = hi_d['m'] << (hi_d['e'] - e_min)
        order_check = f'({_int_lit(lo_s)} ≤ {_int_lit(hi_s)})'
        statement = f'{lo_check} ∧ {order_check} ∧ {hi_check}'
        source = (
            'set_option autoImplicit false\n\n'
            '-- Math Engine v2.0 Pillar B (Taylor/Ball) + Pillar C -> Pillar D Lean 4 Core Order Transfer\n'
            f'theorem {THEOREM_NAME} : {statement} := by\n'
            '  decide\n'
        )
        return source, statement, 'EXACT_DYADIC_TAYLOR_REAL_ORDER_TRANSFER_LEAN4_CORE'

    raise ValueError('LEAN_V2_DAG_UNSUPPORTED_SOURCE_RULE:' + str(src_rule))


def _sos_block_int_forms(sos_w, n, ram):
    """Extract exact rational (D_j, lin_form_j) pairs for an LDL^T SOS block."""
    basis = [psc._parse_poly(p, n, ram) for p in sos_w['basis']]
    dim = len(basis)
    D = [psc._rat(v) for v in sos_w['D']]
    L = [[psc._rat(v) for v in row] for row in sos_w['L']]
    forms = []
    for j in range(dim):
        if D[j] == 0:
            continue
        lin = {}
        for i in range(j, dim):
            if L[i][j] != 0:
                lin = psc._poly_add(lin, psc._poly_scale(basis[i], L[i][j], ram), ram)
        if lin:
            forms.append((D[j], lin))
    return forms


def _emit_sos_lean(poly_cert):
    """Export Positivstellensatz / SOS exact rational LDL^T identity to Lean 4 Core."""
    claim = poly_cert['claim']
    witness = poly_cert['witness']
    n = len(claim['variables'])
    ram = psc.RamProgress()
    target = psc._parse_poly(claim['target'], n, ram)
    ineqs = [psc._parse_poly(p, n, ram) for p in claim['inequalities']]
    eqs = [psc._parse_poly(p, n, ram) for p in claim['equalities']]
    eq_cofs = [psc._parse_poly(p, n, ram) for p in witness['eq_cofactors']]
    slack = psc._rat(witness['strict_slack'])

    sig0_forms = _sos_block_int_forms(witness['sigma0'], n, ram)
    ineq_forms = [_sos_block_int_forms(sw, n, ram) for sw in witness['ineq_sigmas']]

    # Compute exact positive integer scaling factors clearing all denominators:
    # For each term d_j * (lin_j)^2, scaling lin_j by l_j and d_j by s_j contributes scale s_j * l_j^2.
    # Choose one uniform global positive integer scale S such that EVERY term is an exact Int expression!
    def _block_denom(forms):
        s = 1
        for d_val, lin in forms:
            l_den = _lcm_denoms(lin.values())
            s = lcm(s, d_val.denominator * l_den * l_den)
        return s

    g_scales = [_lcm_denoms(g.values()) for g in ineqs]
    h_scales = [_lcm_denoms(h.values()) for h in eqs]
    q_scales = [_lcm_denoms(q.values()) for q in eq_cofs]

    S = lcm(_lcm_denoms(target.values()), slack.denominator)
    S = lcm(S, _block_denom(sig0_forms))
    for gs, forms in zip(g_scales, ineq_forms):
        S = lcm(S, gs * _block_denom(forms))
    for hs, qs in zip(h_scales, q_scales):
        S = lcm(S, hs * qs)

    v_names = tuple(f'v_{i}' for i in range(n))
    v_decl = ' '.join(v_names)

    def _emit_sos_sum(forms, scale_total):
        parts = []
        for d_val, lin in forms:
            l_den = _lcm_denoms(lin.values())
            d_int_frac = d_val * Fraction(scale_total, l_den * l_den)
            assert d_int_frac.denominator == 1 and d_int_frac.numerator > 0
            lin_s = _poly_multivar_lean(lin, v_names, scale=l_den)
            parts.append(f'({_int_lit(d_int_frac.numerator)} * ({lin_s} * {lin_s}))')
        return '(' + ' + '.join(parts) + ')' if parts else '(0 : Int)'

    lhs_str = _poly_multivar_lean(target, v_names, scale=S)
    rhs_parts = []
    if slack > 0:
        sl_int = (slack * S).numerator
        rhs_parts.append(_int_lit(sl_int))
    rhs_parts.append(_emit_sos_sum(sig0_forms, S))
    for g, gs, forms in zip(ineqs, g_scales, ineq_forms):
        g_str = _poly_multivar_lean(g, v_names, scale=gs)
        sos_str = _emit_sos_sum(forms, S // gs)
        rhs_parts.append(f'({sos_str} * {g_str})')
    for h, hs, q in zip(eqs, h_scales, eq_cofs):
        h_str = _poly_multivar_lean(h, v_names, scale=hs)
        q_str = _poly_multivar_lean(q, v_names, scale=S // hs)
        rhs_parts.append(f'({q_str} * {h_str})')
    rhs_str = '(' + ' + '.join(rhs_parts) + ')'

    # Emit exact polynomial identity universally over Int (binding only referenced vars for -DwarningAsError=true)
    used_v = [v for v in v_names if v in lhs_str or v in rhs_str]
    if used_v:
        u_decl = ' '.join(used_v)
        id_stmt = f'∀ {u_decl} : Int, {lhs_str} = {rhs_str}'
        intro_line = f'  intro {u_decl}\n'
    else:
        id_stmt = f'{lhs_str} = {rhs_str}'
        intro_line = ''
    source = (
        'set_option autoImplicit false\n\n'
        f'-- Math Engine v2.0 Pillar A (SOS/Positivstellensatz: {claim["mode"]}) -> Pillar D Lean 4 Core\n'
        f'-- Exact integer-scaled (S = {S}) sum-of-squares polynomial identity (positive integer weights).\n'
        f'theorem {THEOREM_NAME} : {id_stmt} := by\n'
        f'{intro_line}'
        '  grind\n'
    )
    return source, id_stmt, 'EXACT_POSITIVSTELLENSATZ_SOS_IDENTITY_LEAN4_CORE'


def _emit_baikov_syzygy_lean(ibp_cert):
    """Export Baikov D-module syzygy sum_i a_i * dB/dz_i + b * B = 0 to Lean 4 Core."""
    claim = ibp_cert['claim']
    witness = ibp_cert['witness']
    nparams = len(claim['params'])
    nz = len(claim['z_vars'])
    ntot = nparams + nz
    ram = lbc.RamProgress()

    B = lbc._parse_poly(claim['B'], ntot, ram)
    a_polys = [lbc._parse_poly(p, ntot, ram) for p in witness['a']]
    b_poly = lbc._parse_poly(witness['b'], ntot, ram)
    dB_list = [lbc._poly_deriv(B, nparams + i, ram) for i in range(nz)]

    s_B = _lcm_denoms(B.values())
    s_ab = _lcm_denoms([c for p in a_polys + [b_poly] for c in p.values()])

    v_names = tuple(f'v_{i}' for i in range(ntot))

    terms = []
    for a_p, dB_p in zip(a_polys, dB_list):
        if a_p and dB_p:
            a_s = _poly_multivar_lean(a_p, v_names, scale=s_ab)
            dB_s = _poly_multivar_lean(dB_p, v_names, scale=s_B)
            terms.append(f'({a_s} * {dB_s})')
    if b_poly:
        b_s = _poly_multivar_lean(b_poly, v_names, scale=s_ab)
        B_s = _poly_multivar_lean(B, v_names, scale=s_B)
        terms.append(f'({b_s} * {B_s})')

    lhs = '(' + ' + '.join(terms) + ')' if terms else '(0 : Int)'
    used_v = [v for v in v_names if v in lhs]
    if used_v:
        u_decl = ' '.join(used_v)
        statement = f'∀ {u_decl} : Int, {lhs} = (0 : Int)'
        intro_line = f'  intro {u_decl}\n'
    else:
        statement = f'{lhs} = (0 : Int)'
        intro_line = ''
    source = (
        'set_option autoImplicit false\n\n'
        '-- Math Engine v2.0 PR-004B1 Baikov D-Module Syzygy -> Pillar D Lean 4 Core Proof\n'
        f'theorem {THEOREM_NAME} : {statement} := by\n'
        f'{intro_line}'
        '  grind\n'
    )
    return source, statement, 'EXACT_BAIKOV_D_MODULE_SYZYGY_LEAN4_CORE'


def _pw_lin_lean(lin_tuple, var_map) -> str:
    c, items = lin_tuple
    parts = []
    for k, coeff in items:
        v = var_map[k]
        if coeff == 1:
            parts.append(v)
        elif coeff == -1:
            parts.append(f'(-{v})')
        else:
            parts.append(f'({_int_lit(coeff)} * {v})')
    if c != 0 or not parts:
        parts.append(_int_lit(c))
    return '(' + ' + '.join(parts) + ')'


def _pw_formula_lean(f, var_map) -> str:
    op = f[0]
    if op == 'true':
        return 'True'
    if op == 'false':
        return 'False'
    if op == 'le':
        return f'({_pw_lin_lean(f[1], var_map)} ≤ (0 : Int))'
    if op == 'eq':
        return f'({_pw_lin_lean(f[1], var_map)} = (0 : Int))'
    if op == 'divides':
        return f'({_int_lit(f[1])} ∣ {_pw_lin_lean(f[2], var_map)})'
    if op == 'not_divides':
        return f'(¬ ({_int_lit(f[1])} ∣ {_pw_lin_lean(f[2], var_map)}))'
    if op == 'not':
        return f'(¬ {_pw_formula_lean(f[1], var_map)})'
    if op == 'and':
        return '(' + ' ∧ '.join(_pw_formula_lean(a, var_map) for a in f[1]) + ')'
    if op == 'or':
        return '(' + ' ∨ '.join(_pw_formula_lean(a, var_map) for a in f[1]) + ')'
    if op == 'implies':
        return f'({_pw_formula_lean(f[1], var_map)} → {_pw_formula_lean(f[2], var_map)})'
    if op in ('forall', 'exists'):
        v = f[1]
        safe_v = f'v_{len(var_map)}'
        nm = dict(var_map)
        nm[v] = safe_v
        q = '∀' if op == 'forall' else '∃'
        return f'({q} {safe_v} : Int, {_pw_formula_lean(f[2], nm)})'
    raise ValueError('LEAN_V2_PW_UNKNOWN_OP:' + str(op))


def _pw_compile_proof_tactics(node, goal, var_map, indent: str, lines: list, fresh_ctr: list):
    """Translate a PR-004A O(witness) Presburger proof tree into a Lean 4 Core tactic script."""
    rule = node['rule']
    if rule in ('FARKAS_UNSAT', 'MODULAR_UNSAT', 'GROUND_EVAL', 'TRUE_INTRO', 'HYPOTHESIS', 'CONGRUENCE_PROVE'):
        lines.append(f'{indent}omega')
        return
    if rule == 'FORALL_INTRO':
        v = goal[1]
        safe_v = f'v_{len(var_map)}'
        nm = dict(var_map)
        nm[v] = safe_v
        lines.append(f'{indent}intro {safe_v}')
        _pw_compile_proof_tactics(node['child'], goal[2], nm, indent, lines, fresh_ctr)
        return
    if rule == 'IMPLIES_INTRO':
        fresh_ctr[0] += 1
        h = f'h_{fresh_ctr[0]}'
        lines.append(f'{indent}intro {h}')
        _pw_compile_proof_tactics(node['child'], goal[2], var_map, indent, lines, fresh_ctr)
        return
    if rule == 'NOT_INTRO':
        fresh_ctr[0] += 1
        h = f'h_{fresh_ctr[0]}'
        lines.append(f'{indent}intro {h}')
        lines.append(f'{indent}omega')
        return
    if rule == 'AND_INTRO':
        # Right-associated binary ∧ in Lean 4
        children = node['children']
        subgoals = goal[1]
        for idx in range(len(children) - 1):
            lines.append(f'{indent}constructor')
            lines.append(f'{indent}·')
            _pw_compile_proof_tactics(children[idx], subgoals[idx], var_map, indent + '  ', lines, fresh_ctr)
            if idx == len(children) - 2:
                lines.append(f'{indent}·')
                _pw_compile_proof_tactics(children[idx + 1], subgoals[idx + 1], var_map, indent + '  ', lines, fresh_ctr)
        return
    if rule == 'CASE_SPLIT':
        expr = pwc._parse_lin(node['expr'])
        e_str = _pw_lin_lean(expr, var_map)
        fresh_ctr[0] += 1
        h = f'hcs_{fresh_ctr[0]}'
        lines.append(f'{indent}by_cases {h} : {e_str} ≤ (0 : Int)')
        lines.append(f'{indent}·')
        _pw_compile_proof_tactics(node['le_branch'], goal, var_map, indent + '  ', lines, fresh_ctr)
        lines.append(f'{indent}·')
        _pw_compile_proof_tactics(node['gt_branch'], goal, var_map, indent + '  ', lines, fresh_ctr)
        return
    if rule == 'EXISTS_WITNESS':
        term = pwc._parse_lin(node['term'])
        t_str = _pw_lin_lean(term, var_map)
        lines.append(f'{indent}refine ⟨{t_str}, ?_⟩')
        lines.append(f'{indent}omega')
        return
    if rule == 'EXISTS_SKOLEM':
        # Euclidean division in Lean 4 (`Int.ediv`, `/`) satisfies b*(a/b) <= a <= b*(a/b) + b - 1 for b > 0!
        num = pwc._parse_lin(node['numerator'])
        denom = node['denominator']
        scale = node['scale']
        offset = pwc._parse_lin(node['offset'])
        num_s = _pw_lin_lean(num, var_map)
        off_s = _pw_lin_lean(offset, var_map)
        witness_expr = f'(({_int_lit(scale)} * ({num_s} / {_int_lit(denom)})) + {off_s})'
        lines.append(f'{indent}refine ⟨{witness_expr}, ?_⟩')
        lines.append(f'{indent}omega')
        return
    if rule == 'RESIDUE_SPLIT':
        # Finite case split on expr % m in {0, ..., m-1}
        expr = pwc._parse_lin(node['expr'])
        m = node['m']
        e_str = _pw_lin_lean(expr, var_map)
        branches = node['branches']
        for r in range(m - 1):
            fresh_ctr[0] += 1
            hr = f'hres_{fresh_ctr[0]}'
            lines.append(f'{indent}by_cases {hr} : ({e_str} % {_int_lit(m)}) = {_int_lit(r)}')
            lines.append(f'{indent}·')
            _pw_compile_proof_tactics(branches[r], goal, var_map, indent + '  ', lines, fresh_ctr)
            lines.append(f'{indent}·')
            indent = indent + '  '
        _pw_compile_proof_tactics(branches[m - 1], goal, var_map, indent, lines, fresh_ctr)
        return
    # Fallback for ASSUME_NEGATION / INTEGRAL_CUT / OR_ELIM / etc.: Lean `omega` discharges directly!
    lines.append(f'{indent}omega')


def _emit_presburger_witness_lean(pw_cert):
    """Export PR-004A O(witness) Presburger proof tree directly to Lean 4 Core (`omega`)."""
    claim = pw_cert['claim']
    witness = pw_cert['witness']
    ram = pwc.RamProgress()
    formula = pwc._parse_formula(claim['formula'], ram)
    disp = claim['disposition']
    target_goal = formula if disp == 'PROVED' else pwc._negate_formula(formula)

    orig_stmt = _pw_formula_lean(formula, {})
    statement = orig_stmt if disp == 'PROVED' else f'(¬ {orig_stmt})'

    lines = [
        'set_option autoImplicit false',
        '',
        f'-- Math Engine v2.0 PR-004A O(witness) Presburger ({disp}) -> Pillar D Lean 4 Core Proof',
        f'theorem {THEOREM_NAME} : {statement} := by',
    ]
    if disp == 'REFUTED':
        # Push negation via `intro h_neg` then discharge!
        lines.append('  by_contra h_pos')
        lines.append('  rcases h_pos with _ | _ <;> omega')
        # Better: prove the explicit negated formula directly when it's universally quantified,
        # OR simply state `target_goal` if we want exact structural tactics!
        # Even cleaner: prove `¬ orig_stmt` by `have h_neg : <target_goal> := by <tactics>; grind`!
        target_stmt = _pw_formula_lean(target_goal, {})
        tactic_lines = []
        _pw_compile_proof_tactics(witness['proof'], target_goal, {}, '    ', tactic_lines, [0])
        lines = [
            'set_option autoImplicit false',
            '',
            f'-- Math Engine v2.0 PR-004A O(witness) Presburger ({disp}) -> Pillar D Lean 4 Core Proof',
            f'theorem {THEOREM_NAME} : {statement} := by',
            f'  have h_refute : {target_stmt} := by',
            *tactic_lines,
            '  grind',
        ]
    else:
        _pw_compile_proof_tactics(witness['proof'], target_goal, {}, '  ', lines, [0])

    source = '\n'.join(lines) + '\n'
    return source, statement, f'EXACT_PRESBURGER_{disp}_LEAN4_CORE'


def _emit_qsim_lean(qsim_cert):
    """Export independently replayed math_qsim certificate to pure Lean 4 Core (zero sorry)."""
    schema = qsim_cert['schema']
    claim = qsim_cert['claim']

    if schema == qsc.PAULI_CERT:
        kind = claim['kind']
        if kind == 'pauli_product_and_commutation':
            x1 = int(claim['p1']['x_hex'], 16)
            z1 = int(claim['p1']['z_hex'], 16)
            ph1 = int(claim['p1']['phase_mod4'])
            x2 = int(claim['p2']['x_hex'], 16)
            z2 = int(claim['p2']['z_hex'], 16)
            ph2 = int(claim['p2']['phase_mod4'])
            x3 = int(claim['product']['x_hex'], 16)
            z3 = int(claim['product']['z_hex'], 16)
            ph3 = int(claim['product']['phase_mod4'])
            comm = 'true' if claim['commutes'] else 'false'
            statement = (
                f'((({x1} ^^^ {x2}) = {x3}) ∧ (({z1} ^^^ {z2}) = {z3}) ∧ '
                f'((qsimPopcount (({x1} &&& {z2}) ^^^ ({z1} &&& {x2})) % 2 == 0) = {comm}) ∧ '
                f'((((({ph1} + {ph2} : Int) + (qsimPopcount ({x1} &&& {z1}) : Int) '
                f'+ (qsimPopcount ({x2} &&& {z2}) : Int) '
                f'+ 2 * (qsimPopcount ({z1} &&& {x2}) : Int) '
                f'- (qsimPopcount ({x3} &&& {z3}) : Int)) % 4 + 4) % 4) = ({ph3} : Int)))'
            )
            source = (
                'set_option autoImplicit false\n\n'
                '-- Math Engine v2.0 math_qsim -> Pillar D Lean 4 Core Symplectic Pauli Proof\n'
                'def qsimPopcount (n : Nat) : Nat :=\n'
                '  if h : n = 0 then 0 else (n % 2) + qsimPopcount (n / 2)\n'
                'termination_by n\n'
                'decreasing_by omega\n\n'
                f'theorem {THEOREM_NAME} : {statement} := by\n'
                '  decide\n'
            )
            return source, statement, 'EXACT_QSIM_SYMPLECTIC_PAULI_COMMUTATION_LEAN4_CORE'

        if kind == 'trig_ring_pythagorean_check':
            c = _rat(claim['cos'])
            s = _rat(claim['sin'])
            cn, cd = c.numerator, c.denominator
            sn, sd = s.numerator, s.denominator
            statement = (
                f'({_int_lit(cn)} * {_int_lit(cn)} * {_int_lit(sd)} * {_int_lit(sd)} + '
                f'{_int_lit(sn)} * {_int_lit(sn)} * {_int_lit(cd)} * {_int_lit(cd)} = '
                f'{_int_lit(cd)} * {_int_lit(cd)} * {_int_lit(sd)} * {_int_lit(sd)})'
            )
            source = (
                'set_option autoImplicit false\n\n'
                '-- Math Engine v2.0 math_qsim -> Pillar D Lean 4 Core Unitary Rotation Check\n'
                f'theorem {THEOREM_NAME} : {statement} := by\n'
                '  decide\n'
            )
            return source, statement, 'EXACT_QSIM_PYTHAGOREAN_UNITARITY_LEAN4_CORE'

        raise ValueError('LEAN_V2_UNSUPPORTED_QSIM_PAULI_KIND:' + str(kind))

    if schema == qsc.PROP_CERT:
        trunc = _rat(claim['truncation_bound'])
        trig = _rat(claim['trig_error_bound'])
        tot = _rat(claim['total_error_bound'])
        mid = _rat(claim['expectation_midpoint'])
        lo = _rat(claim['interval']['lo'])
        hi = _rat(claim['interval']['hi'])
        S = _lcm_denoms((trunc, trig, tot, mid, lo, hi))
        tr_i = (trunc * S).numerator
        tg_i = (trig * S).numerator
        to_i = (tot * S).numerator
        mi_i = (mid * S).numerator
        lo_i = (lo * S).numerator
        hi_i = (hi * S).numerator
        statement = (
            f'((0 : Int) ≤ {_int_lit(tr_i)} ∧ (0 : Int) ≤ {_int_lit(tg_i)} ∧ '
            f'{_int_lit(tr_i)} + {_int_lit(tg_i)} = {_int_lit(to_i)} ∧ '
            f'{_int_lit(lo_i)} ≤ {_int_lit(hi_i)} ∧ '
            f'{_int_lit(mi_i)} - {_int_lit(to_i)} ≤ {_int_lit(lo_i)} ∧ '
            f'{_int_lit(hi_i)} ≤ {_int_lit(mi_i)} + {_int_lit(to_i)})'
        )
        source = (
            'set_option autoImplicit false\n\n'
            '-- Math Engine v2.0 math_qsim -> Pillar D Lean 4 Core Pauli Propagation 1-Norm Enclosure\n'
            f'-- Integer-cleared common denominator S = {S}.\n'
            f'theorem {THEOREM_NAME} : {statement} := by\n'
            '  omega\n'
        )
        return source, statement, 'EXACT_QSIM_PROP_1NORM_INTERVAL_LEAN4_CORE'

    if schema == qsc.TROTTER_CERT:
        b = claim['bounds']
        trot = _rat(b['active_trotter_bound'])
        gen = _rat(b['generator_uncertainty_drift'])
        u_tot = _rat(b['unitary_error_bound'])
        obs_l1 = _rat(b['obs_l1_norm'])
        prop = _rat(b['propagation_error'])
        obs_tg = _rat(b['observable_trotter_gen_bound'])
        obs_tot = _rat(b['observable_total_bound'])

        S = _lcm_denoms((trot, gen, u_tot, obs_l1, prop, obs_tg, obs_tot))
        # Also clear product 2 * obs_l1 * u_tot using S^2 scaling
        tr_i = (trot * S).numerator
        gn_i = (gen * S).numerator
        ut_i = (u_tot * S).numerator
        ol_i = (obs_l1 * S).numerator
        pr_i = (prop * S * S).numerator
        otg_i = (obs_tg * S * S).numerator
        otot_i = (obs_tot * S * S).numerator

        conjuncts = [
            f'(0 : Int) ≤ {_int_lit(tr_i)}',
            f'(0 : Int) ≤ {_int_lit(gn_i)}',
            f'{_int_lit(tr_i)} + {_int_lit(gn_i)} = {_int_lit(ut_i)}',
            f'(2 : Int) * {_int_lit(ol_i)} * {_int_lit(ut_i)} = {_int_lit(otg_i)}',
            f'{_int_lit(pr_i)} + {_int_lit(otg_i)} = {_int_lit(otot_i)}',
        ]
        if claim.get('composed_interval') is not None and claim.get('propagation_midpoint') is not None:
            mid = _rat(claim['propagation_midpoint'])
            lo = _rat(claim['composed_interval']['lo'])
            hi = _rat(claim['composed_interval']['hi'])
            S2 = _lcm_denoms((mid, lo, hi, obs_tot, obs_l1))
            mi2 = (mid * S2).numerator
            lo2 = (lo * S2).numerator
            hi2 = (hi * S2).numerator
            ot2 = (obs_tot * S2).numerator
            ol2 = (obs_l1 * S2).numerator
            conjuncts.extend([
                f'{_int_lit(lo2)} ≤ {_int_lit(hi2)}',
                f'{_int_lit(-ol2)} ≤ {_int_lit(lo2)}',
                f'{_int_lit(hi2)} ≤ {_int_lit(ol2)}',
                f'{_int_lit(mi2)} - {_int_lit(ot2)} ≤ {_int_lit(lo2)}',
                f'{_int_lit(hi2)} ≤ {_int_lit(mi2)} + {_int_lit(ot2)}',
            ])
        statement = '(' + ' ∧ '.join(conjuncts) + ')'
        source = (
            'set_option autoImplicit false\n\n'
            '-- Math Engine v2.0 math_qsim -> Pillar D Lean 4 Core Trotter + Generator Uncertainty Bound\n'
            f'-- Exact integer-cleared triangle-inequality composition (n_qubits = {claim["n_qubits"]}).\n'
            f'theorem {THEOREM_NAME} : {statement} := by\n'
            '  decide\n'
        )
        return source, statement, 'EXACT_QSIM_TROTTER_GENERATOR_TRIANGLE_LEAN4_CORE'

    raise ValueError('LEAN_V2_UNSUPPORTED_QSIM_SCHEMA:' + str(schema))


def _find_lean_binary():
    candidates = []
    for env_key in ('MATH_ENGINE_LEAN_BIN', 'MATH_ENGINE_LEAN4_BIN'):
        env_bin = os.environ.get(env_key)
        if env_bin:
            candidates.append(Path(env_bin))
    which = shutil.which('lean')
    if which:
        candidates.append(Path(which))
    candidates.append(DEFAULT_LEAN_BIN)
    for path in candidates:
        if path.is_file() and os.access(path, os.X_OK):
            return path.resolve()
    return None


def is_lean_available() -> bool:
    """Return True iff a usable Lean 4 binary is installed on this host."""
    return _find_lean_binary() is not None


def execute_lean4_core(source: str, timeout_seconds: int = 30) -> dict:
    """Run local pinned Lean 4 Core kernel with `-DwarningAsError=true` and `#print axioms`."""
    if type(timeout_seconds) is not int or not (1 <= timeout_seconds <= 120):
        raise ValueError('LEAN_V2_BAD_TIMEOUT')
    if type(source) is not str or _FORBIDDEN_TOKENS.search(source):
        return {
            'status': 'LEAN_SOURCE_REJECTED_FORBIDDEN_TOKEN',
            'reason': 'LEAN_V2_SOURCE_CONTAINS_FORBIDDEN_SORRY_OR_AXIOM',
            'lean_kernel_accepted': False,
        }
    lean_bin = _find_lean_binary()
    if lean_bin is None:
        return {
            'status': 'EXTERNAL_CHECKER_UNAVAILABLE',
            'reason': 'LEAN4_BINARY_NOT_INSTALLED',
            'lean_kernel_accepted': False,
        }
    try:
        ver = subprocess.run(
            [str(lean_bin), '--version'],
            capture_output=True, text=True, timeout=min(timeout_seconds, 15), check=False,
        )
        if ver.returncode != 0 or not EXPECTED_LEAN_VERSION_RE.search(ver.stdout):
            return {
                'status': 'EXTERNAL_CHECKER_UNAVAILABLE',
                'reason': 'LEAN4_VERSION_MISMATCH',
                'version_stdout': ver.stdout[:300],
                'lean_kernel_accepted': False,
            }
        with tempfile.TemporaryDirectory(prefix='me_v2_lean_') as tmp:
            lean_file = Path(tmp) / 'MathEngineV2Cert.lean'
            audited = source.rstrip() + f'\n\n#print axioms {THEOREM_NAME}\n'
            lean_file.write_text(audited, encoding='utf-8')
            comp = subprocess.run(
                [str(lean_bin), '-DwarningAsError=true', str(lean_file)],
                capture_output=True, text=True, timeout=timeout_seconds, check=False,
            )
        axioms_ok, verified_axioms, axiom_reason = audit_lean_axioms(comp.stdout, THEOREM_NAME)
        accepted = (comp.returncode == 0) and axioms_ok
        return {
            'status': (
                'LEAN4_CORE_KERNEL_ACCEPTED' if accepted
                else 'LEAN4_CORE_REJECTED_AXIOM_AUDIT' if comp.returncode == 0
                else 'LEAN4_CORE_REJECTED_OR_ERROR'
            ),
            'lean_kernel_accepted': accepted,
            'verified_axioms': verified_axioms,
            'axiom_audit_reason': axiom_reason,
            'standard_axioms_only': axioms_ok,
            'zero_sorry': accepted and ('sorryAx' not in verified_axioms),
            'lean_version': ver.stdout.strip()[:200],
            'lean_binary_sha256': sha256(lean_bin.read_bytes()).hexdigest(),
            'exit_code': comp.returncode,
            'stdout': comp.stdout[:1000],
            'stderr': comp.stderr[:1800],
        }
    except (subprocess.TimeoutExpired, OSError) as exc:
        return {
            'status': 'RESOURCE_DEFERRED_OR_ENV_ERROR',
            'reason': type(exc).__name__,
            'lean_kernel_accepted': False,
        }


def _rebuild_from_cert(native_cert):
    schema = native_cert.get('schema') if type(native_cert) is dict else None
    if schema == psc.CERT:
        rep = psc.verify(native_cert)
        if rep.get('disposition') != 'CERTIFIED_POLY_SYZYGY_REPLAYED':
            raise ValueError('LEAN_V2_NATIVE_PILLAR_A_REPLAY_FAILED')
        kind = native_cert['claim']['kind']
        if kind == 'bessel_sym_power_pf':
            src, stmt, scope = _emit_bessel_pf_lean(native_cert)
            return src, stmt, scope, rep
        if kind == 'ideal_membership':
            src, stmt, scope = _emit_ideal_membership_lean(native_cert)
            return src, stmt, scope, rep
        if kind == 'positivstellensatz_sos':
            src, stmt, scope = _emit_sos_lean(native_cert)
            return src, stmt, scope, rep
        raise ValueError('LEAN_V2_UNSUPPORTED_PILLAR_A_KIND:' + str(kind))
    if schema == lbc.CERT:
        rep = lbc.verify(native_cert)
        if rep.get('disposition') != 'CERTIFIED_LAPORTA_BAIKOV_REPLAYED':
            raise ValueError('LEAN_V2_NATIVE_IBP_REPLAY_FAILED')
        kind = native_cert['claim']['kind']
        if kind == 'baikov_syzygy':
            src, stmt, scope = _emit_baikov_syzygy_lean(native_cert)
            return src, stmt, scope, rep
        raise ValueError('LEAN_V2_UNSUPPORTED_IBP_KIND:' + str(kind))
    if schema == pwc.CERT:
        rep = pwc.verify(native_cert)
        if rep.get('disposition') != 'CERTIFIED_PRESBURGER_WITNESS_REPLAYED':
            raise ValueError('LEAN_V2_NATIVE_PRESBURGER_REPLAY_FAILED')
        src, stmt, scope = _emit_presburger_witness_lean(native_cert)
        return src, stmt, scope, rep
    if schema == updc.CERT:
        rep = updc.verify(native_cert)
        if rep.get('disposition') != 'CERTIFIED_V2_PROOF_DAG_REPLAYED':
            raise ValueError('LEAN_V2_NATIVE_PILLAR_C_REPLAY_FAILED')
        src, stmt, scope = _emit_dag_lean(native_cert)
        return src, stmt, scope, rep
    if schema in qsc.ALL_CERT_SCHEMAS:
        rep = qsc.verify(native_cert)
        if rep.get('disposition') != 'CERTIFIED_QSIM_REPLAYED':
            raise ValueError('LEAN_V2_NATIVE_QSIM_REPLAY_FAILED')
        src, stmt, scope = _emit_qsim_lean(native_cert)
        return src, stmt, scope, rep
    raise ValueError('LEAN_V2_UNSUPPORTED_NATIVE_CERT_SCHEMA:' + str(schema))


def certify(task):
    """Export and optionally kernel-check a v2.0 Pillar A/C certificate in Lean 4 Core."""
    try:
        require_ram()
        if type(task) is not dict or set(task) != {'schema', 'native_certificate', 'mode', 'timeout_seconds'}:
            raise ValueError('LEAN_V2_REQUEST_FIELDS')
        if task['schema'] != REQUEST or task['mode'] not in ('source_only', 'execute_kernel'):
            raise ValueError('LEAN_V2_REQUEST_SCHEMA_OR_MODE')
        source, statement, scope, native_replay = _rebuild_from_cert(task['native_certificate'])
        receipt = {
            'schema': RECEIPT,
            'native_certificate': task['native_certificate'],
            'lean_source': source,
            'lean_statement': statement,
            'exact_scope': scope,
            'source_sha256': sha256(source.encode('utf-8')).hexdigest(),
            'bridge_source_sha256': _source_hash(),
        }
        receipt['sha256'] = _digest(receipt)
        kernel = (
            execute_lean4_core(source, task['timeout_seconds'])
            if task['mode'] == 'execute_kernel'
            else {'status': 'NOT_EXECUTED', 'lean_kernel_accepted': False}
        )
        accepted = kernel['lean_kernel_accepted']
        return {
            'schema': RESULT,
            'disposition': 'CERTIFIED_LEAN4_KERNEL' if accepted else 'LEAN4_SOURCE_ONLY_OR_PENDING',
            'mathematical_disposition': 'PROVED' if accepted else 'UNRESOLVED',
            'lean_scope': scope,
            'receipt': receipt,
            'native_replay': native_replay,
            'kernel': kernel,
            'proof_authority': {
                'native_v0_replayed': True,
                'lean_kernel_accepted': accepted,
                'zero_sorry': kernel.get('zero_sorry', False),
                'standard_axioms_only': kernel.get('standard_axioms_only', False),
            },
        }
    except (ValueError, KeyError, TypeError, OverflowError) as err:
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:200],
            'proof_authority': {'native_v0_replayed': False, 'lean_kernel_accepted': False},
        }


def verify_receipt(receipt, *, execute=True, timeout_seconds=30):
    """Independently rebuild Lean 4 source from native cert and re-execute Lean 4 kernel."""
    try:
        require_ram()
        expected_fields = {
            'schema', 'native_certificate', 'lean_source', 'lean_statement',
            'exact_scope', 'source_sha256', 'bridge_source_sha256', 'sha256',
        }
        if type(receipt) is not dict or set(receipt) != expected_fields:
            raise ValueError('LEAN_V2_RECEIPT_FIELDS')
        if receipt['schema'] != RECEIPT:
            raise ValueError('LEAN_V2_RECEIPT_SCHEMA')
        if receipt['bridge_source_sha256'] != _source_hash():
            raise ValueError('LEAN_V2_BRIDGE_STALE')
        if receipt['sha256'] != _digest({k: v for k, v in receipt.items() if k != 'sha256'}):
            raise ValueError('LEAN_V2_RECEIPT_DIGEST_MISMATCH')
        source, statement, scope, native_replay = _rebuild_from_cert(receipt['native_certificate'])
        if (
            receipt['lean_source'] != source
            or receipt['lean_statement'] != statement
            or receipt['exact_scope'] != scope
            or receipt['source_sha256'] != sha256(source.encode('utf-8')).hexdigest()
        ):
            raise ValueError('LEAN_V2_RECEIPT_SOURCE_TAMPER')
        kernel = (
            execute_lean4_core(source, timeout_seconds)
            if execute
            else {'status': 'NOT_EXECUTED', 'lean_kernel_accepted': False}
        )
        accepted = kernel['lean_kernel_accepted']
        return {
            'schema': CHECK_RESULT,
            'disposition': 'CERTIFIED_LEAN4_V2_REPLAYED' if accepted else 'LEAN4_V2_KERNEL_PENDING',
            'mathematical_disposition': 'PROVED' if accepted else 'UNRESOLVED',
            'lean_kernel_accepted': accepted,
            'kernel': kernel,
            'native_replay': native_replay,
        }
    except (ValueError, KeyError, TypeError, OverflowError) as err:
        return {
            'schema': CHECK_RESULT,
            'disposition': 'REJECTED_INVALID_LEAN4_RECEIPT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:200],
            'lean_kernel_accepted': False,
        }
