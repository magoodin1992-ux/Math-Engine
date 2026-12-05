"""Pillar A independent fail-closed v0 checker for multivariate algebra & D-module proofs.

Strict solver/checker separation: ZERO imports from any solver or Rust bridge.
Pure Python standard library exact arithmetic (int, Fraction); ZERO floats.

Supported certificate kinds under MATH_ENGINE_POLY_SYZYGY_CERT_V1:
  1. ideal_membership: f = sum_i q_i * g_i in Q[x_1, ..., x_n]
  2. groebner_basis: mutual ideal inclusion (G = M*F, F = N*G) + Buchberger's
     S-polynomial criterion with strict leading-monomial bound under grlex/lex
  3. positivstellensatz_sos: exact rational LDL^T (D >= 0) Positivstellensatz
     identity certifying real polynomial lower bound or semialgebraic refutation
  4. bessel_sym_power_pf: exact Weyl-algebra Sym^n(Bessel) annihilation
     B_n(X, theta_x)(y^n) == 0 (mod theta_x^2 y - 4*X*y) + Borel-squared
     Picard-Fuchs recurrence polynomial identity for all k >= 0
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram

CERT = 'MATH_ENGINE_POLY_SYZYGY_CERT_V1'
REPLAY = 'MATH_ENGINE_POLY_SYZYGY_REPLAY_V1'


class PolyCheckerError(ValueError):
    pass


def _req(cond, code):
    if not cond:
        raise PolyCheckerError(code)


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
        'POLY_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


def _parse_poly(raw, nvars, ram):
    """Parse sparse multivariate polynomial: list of {'exp': [e_0..e_{n-1}], 'coeff': [num, den]}."""
    _req(type(raw) is list, 'POLY_TERMS_NOT_LIST')
    out = {}
    for term in raw:
        ram.tick()
        _req(type(term) is dict and set(term) == {'exp', 'coeff'}, 'POLY_TERM_SHAPE')
        exp = term['exp']
        _req(
            type(exp) is list
            and len(exp) == nvars
            and all(type(e) is int and e >= 0 for e in exp),
            'POLY_BAD_EXPONENT',
        )
        c = _rat(term['coeff'])
        if c == 0:
            continue
        key = tuple(exp)
        val = out.get(key, Fraction(0)) + c
        if val == 0:
            out.pop(key, None)
        else:
            out[key] = val
    return out


def _poly_add(a, b, ram, sign=1):
    out = dict(a)
    for exp, c in b.items():
        ram.tick()
        val = out.get(exp, Fraction(0)) + sign * c
        if val == 0:
            out.pop(exp, None)
        else:
            out[exp] = val
    return out


def _poly_scale(a, scalar, ram):
    if scalar == 0 or not a:
        return {}
    out = {}
    for exp, c in a.items():
        ram.tick()
        out[exp] = c * scalar
    return out


def _poly_mul(a, b, ram):
    if not a or not b:
        return {}
    out = {}
    for e1, c1 in a.items():
        for e2, c2 in b.items():
            ram.tick()
            exp = tuple(x + y for x, y in zip(e1, e2))
            val = out.get(exp, Fraction(0)) + c1 * c2
            if val == 0:
                out.pop(exp, None)
            else:
                out[exp] = val
    return out


def _monomial_key(exp, order):
    if order == 'lex':
        return exp
    if order == 'grlex':
        return (sum(exp), exp)
    raise PolyCheckerError('POLY_UNSUPPORTED_MONOMIAL_ORDER')


def _leading_term(poly, order):
    _req(bool(poly), 'POLY_ZERO_HAS_NO_LEADING_TERM')
    lm = max(poly.keys(), key=lambda e: _monomial_key(e, order))
    return lm, poly[lm]


def _s_polynomial(g1, g2, order, ram):
    lm1, lc1 = _leading_term(g1, order)
    lm2, lc2 = _leading_term(g2, order)
    lcm_exp = tuple(max(a, b) for a, b in zip(lm1, lm2))
    shift1 = tuple(l - a for l, a in zip(lcm_exp, lm1))
    shift2 = tuple(l - b for l, b in zip(lcm_exp, lm2))
    t1 = {tuple(x + y for x, y in zip(e, shift1)): c / lc1 for e, c in g1.items()}
    t2 = {tuple(x + y for x, y in zip(e, shift2)): c / lc2 for e, c in g2.items()}
    return _poly_add(t1, t2, ram, sign=-1), lcm_exp


def _check_ideal_membership(claim, witness, ram):
    _req(set(claim) == {'kind', 'variables', 'target', 'generators'}, 'IM_CLAIM_FIELDS')
    _req(set(witness) == {'cofactors'}, 'IM_WITNESS_FIELDS')
    vars_list = claim['variables']
    _req(
        type(vars_list) is list
        and len(vars_list) >= 1
        and all(type(v) is str and v for v in vars_list)
        and len(set(vars_list)) == len(vars_list),
        'IM_VARIABLES',
    )
    n = len(vars_list)
    target = _parse_poly(claim['target'], n, ram)
    gens = claim['generators']
    cofs = witness['cofactors']
    _req(type(gens) is list and type(cofs) is list and len(gens) == len(cofs) >= 1, 'IM_LENGTHS')
    acc = {}
    for g_raw, q_raw in zip(gens, cofs):
        g = _parse_poly(g_raw, n, ram)
        q = _parse_poly(q_raw, n, ram)
        acc = _poly_add(acc, _poly_mul(q, g, ram), ram)
    _req(acc == target, 'IM_COFACTOR_RESIDUAL_NONZERO')
    return {
        'verified_kind': 'ideal_membership',
        'variables': n,
        'generators': len(gens),
        'scope': 'EXACT_MULTIVARIATE_Q_POLYNOMIAL_IDEAL_MEMBERSHIP',
    }


def _check_groebner_basis(claim, witness, ram):
    _req(
        set(claim) == {'kind', 'variables', 'order', 'generators', 'basis'},
        'GB_CLAIM_FIELDS',
    )
    _req(
        set(witness) == {'basis_from_generators', 'generators_from_basis', 's_poly_cofactors'},
        'GB_WITNESS_FIELDS',
    )
    vars_list = claim['variables']
    order = claim['order']
    _req(
        type(vars_list) is list
        and len(vars_list) >= 1
        and all(type(v) is str and v for v in vars_list)
        and len(set(vars_list)) == len(vars_list),
        'GB_VARIABLES',
    )
    _req(order in ('lex', 'grlex'), 'GB_ORDER')
    n = len(vars_list)
    F = [_parse_poly(p, n, ram) for p in claim['generators']]
    G = [_parse_poly(p, n, ram) for p in claim['basis']]
    _req(len(F) >= 1 and len(G) >= 1, 'GB_NONEMPTY')
    _req(all(bool(g) for g in G), 'GB_BASIS_CONTAINS_ZERO')

    # 1. Verify G <= <F>
    M = witness['basis_from_generators']
    _req(type(M) is list and len(M) == len(G), 'GB_G_FROM_F_ROWS')
    for g, row in zip(G, M):
        _req(type(row) is list and len(row) == len(F), 'GB_G_FROM_F_COLS')
        acc = {}
        for q_raw, f in zip(row, F):
            q = _parse_poly(q_raw, n, ram)
            acc = _poly_add(acc, _poly_mul(q, f, ram), ram)
        _req(acc == g, 'GB_G_NOT_IN_IDEAL_F')

    # 2. Verify F <= <G>
    N = witness['generators_from_basis']
    _req(type(N) is list and len(N) == len(F), 'GB_F_FROM_G_ROWS')
    for f, row in zip(F, N):
        _req(type(row) is list and len(row) == len(G), 'GB_F_FROM_G_COLS')
        acc = {}
        for q_raw, g in zip(row, G):
            q = _parse_poly(q_raw, n, ram)
            acc = _poly_add(acc, _poly_mul(q, g, ram), ram)
        _req(acc == f, 'GB_F_NOT_IN_IDEAL_G')

    # 3. Verify Buchberger's criterion for ALL pairs (i, j) with 0 <= i < j < len(G)
    s_map = witness['s_poly_cofactors']
    _req(type(s_map) is dict, 'GB_SPOLY_MAP')
    lms = [_leading_term(g, order)[0] for g in G]
    checked_pairs = 0
    coprime_skips = 0
    for i in range(len(G)):
        for j in range(i + 1, len(G)):
            ram.tick()
            checked_pairs += 1
            # Buchberger's first criterion: coprime leading monomials always reduce to 0.
            if all(min(a, b) == 0 for a, b in zip(lms[i], lms[j])):
                coprime_skips += 1
                continue
            key = f'{i},{j}'
            _req(key in s_map, 'GB_MISSING_SPOLY_WITNESS:' + key)
            row = s_map[key]
            _req(type(row) is list and len(row) == len(G), 'GB_SPOLY_ROW_LEN')
            s_poly, _ = _s_polynomial(G[i], G[j], order, ram)
            if not s_poly:
                _req(all(not _parse_poly(q_raw, n, ram) for q_raw in row), 'GB_ZERO_SPOLY_NONZERO_COF')
                continue
            s_lm_key = _monomial_key(_leading_term(s_poly, order)[0], order)
            acc = {}
            for k, (q_raw, gk) in enumerate(zip(row, G)):
                q = _parse_poly(q_raw, n, ram)
                if not q:
                    continue
                q_lm = _leading_term(q, order)[0]
                prod_lm = tuple(a + b for a, b in zip(q_lm, lms[k]))
                _req(
                    _monomial_key(prod_lm, order) <= s_lm_key,
                    'GB_BUCHBERGER_LM_CONDITION_VIOLATED',
                )
                acc = _poly_add(acc, _poly_mul(q, gk, ram), ram)
            _req(acc == s_poly, 'GB_SPOLY_RESIDUAL_NONZERO:' + key)

    return {
        'verified_kind': 'groebner_basis',
        'variables': n,
        'order': order,
        'basis_size': len(G),
        'pairs_checked': checked_pairs,
        'coprime_pairs': coprime_skips,
        'scope': 'EXACT_CERTIFIED_GROEBNER_BASIS_BY_BUCHBERGER_CRITERION',
    }


def _expand_sos_ldlt(sos_witness, nvars, ram):
    """Expand exact rational SOS witness: sum_r d_r * (sum_c L_{c,r} * v_c(x))^2 with d_r >= 0."""
    _req(type(sos_witness) is dict and set(sos_witness) == {'basis', 'L', 'D'}, 'SOS_BLOCK_SHAPE')
    basis = [_parse_poly(p, nvars, ram) for p in sos_witness['basis']]
    dim = len(basis)
    L_raw = sos_witness['L']
    D_raw = sos_witness['D']
    _req(type(L_raw) is list and len(L_raw) == dim, 'SOS_L_DIM')
    _req(type(D_raw) is list and len(D_raw) == dim, 'SOS_D_DIM')
    D = [_rat(v) for v in D_raw]
    _req(all(d >= 0 for d in D), 'SOS_NEGATIVE_DIAGONAL_NOT_PSD')

    # Verify L is lower-triangular (entries above diagonal must be zero)
    L = []
    for r_idx, row in enumerate(L_raw):
        _req(type(row) is list and len(row) == dim, 'SOS_L_ROW_DIM')
        parsed_row = [_rat(v) for v in row]
        for c_idx in range(r_idx + 1, dim):
            _req(parsed_row[c_idx] == 0, 'SOS_L_NOT_LOWER_TRIANGULAR')
        L.append(parsed_row)

    # Expand v^T L D L^T v = sum_{j=0}^{dim-1} D[j] * (sum_{i=j}^{dim-1} L[i][j] * basis[i])^2
    total = {}
    for j in range(dim):
        ram.tick()
        dj = D[j]
        if dj == 0:
            continue
        lin_form = {}
        for i in range(j, dim):
            lij = L[i][j]
            if lij == 0:
                continue
            lin_form = _poly_add(lin_form, _poly_scale(basis[i], lij, ram), ram)
        sq = _poly_mul(lin_form, lin_form, ram)
        total = _poly_add(total, _poly_scale(sq, dj, ram), ram)
    return total


def _check_positivstellensatz_sos(claim, witness, ram):
    _req(
        set(claim) == {'kind', 'mode', 'variables', 'target', 'inequalities', 'equalities'},
        'SOS_CLAIM_FIELDS',
    )
    _req(
        set(witness) == {'sigma0', 'ineq_sigmas', 'eq_cofactors', 'strict_slack'},
        'SOS_WITNESS_FIELDS',
    )
    mode = claim['mode']
    _req(mode in ('global_nonnegative', 'semialgebraic_refutation'), 'SOS_MODE')
    vars_list = claim['variables']
    _req(
        type(vars_list) is list
        and len(vars_list) >= 1
        and all(type(v) is str and v for v in vars_list)
        and len(set(vars_list)) == len(vars_list),
        'SOS_VARIABLES',
    )
    n = len(vars_list)
    target = _parse_poly(claim['target'], n, ram)
    ineqs = [_parse_poly(p, n, ram) for p in claim['inequalities']]
    eqs = [_parse_poly(p, n, ram) for p in claim['equalities']]
    if mode == 'semialgebraic_refutation':
        # Must prove -1 = sigma0 + sum sigma_i g_i + sum lambda_j h_j
        _req(target == {(0,) * n: Fraction(-1)}, 'SOS_REFUTATION_TARGET_MUST_BE_NEG_ONE')

    ineq_sigmas = witness['ineq_sigmas']
    eq_cofs = witness['eq_cofactors']
    _req(type(ineq_sigmas) is list and len(ineq_sigmas) == len(ineqs), 'SOS_INEQ_SIGMA_LEN')
    _req(type(eq_cofs) is list and len(eq_cofs) == len(eqs), 'SOS_EQ_COF_LEN')

    slack = _rat(witness['strict_slack'])
    _req(slack >= 0, 'SOS_NEGATIVE_SLACK')

    rhs = {(0,) * n: slack} if slack > 0 else {}
    rhs = _poly_add(rhs, _expand_sos_ldlt(witness['sigma0'], n, ram), ram)
    for sig_w, g in zip(ineq_sigmas, ineqs):
        sig = _expand_sos_ldlt(sig_w, n, ram)
        rhs = _poly_add(rhs, _poly_mul(sig, g, ram), ram)
    for q_raw, h in zip(eq_cofs, eqs):
        q = _parse_poly(q_raw, n, ram)
        rhs = _poly_add(rhs, _poly_mul(q, h, ram), ram)

    _req(rhs == target, 'SOS_POSITIVSTELLENSATZ_IDENTITY_MISMATCH')
    return {
        'verified_kind': 'positivstellensatz_sos',
        'mode': mode,
        'variables': n,
        'strict_positive': slack > 0,
        'scope': (
            'EXACT_REAL_SEMIALGEBRAIC_REFUTATION_BY_POSITIVSTELLENSATZ'
            if mode == 'semialgebraic_refutation'
            else 'EXACT_REAL_MULTIVARIATE_NONNEGATIVITY_BY_SOS_LDLT'
        ),
    }


def _theta_bessel_step(poly, ram):
    """Apply formal derivation theta_x(X)=2X, theta_x(y)=dy, theta_x(dy)=4*X*y in Q[X, y, dy]."""
    out = {}
    for (px, py, pdy), c in poly.items():
        ram.tick()
        if px:
            k = (px, py, pdy)
            v = out.get(k, Fraction(0)) + c * (2 * px)
            if v == 0:
                out.pop(k, None)
            else:
                out[k] = v
        if py:
            k = (px, py - 1, pdy + 1)
            v = out.get(k, Fraction(0)) + c * py
            if v == 0:
                out.pop(k, None)
            else:
                out[k] = v
        if pdy:
            k = (px + 1, py + 1, pdy - 1)
            v = out.get(k, Fraction(0)) + c * (4 * pdy)
            if v == 0:
                out.pop(k, None)
            else:
                out[k] = v
    return out


def _univariate_add(a, b):
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _univariate_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _univariate_pow(base, exp):
    res = [Fraction(1)]
    b = list(base)
    e = exp
    while e > 0:
        if e & 1:
            res = _univariate_mul(res, b)
        b = _univariate_mul(b, b)
        e >>= 1
    return res


def _check_bessel_sym_power_pf(claim, witness, ram):
    """Independently certify Sym^n(Bessel) annihilation & Borel-squared Picard-Fuchs recurrence.

    Proves universally for all k >= 0 that a_k^(n) = sum_{k1+...+kn=k} (k!/(k1!...kn!))^2
    satisfies sum_{m=0}^M R_m(k) * a_{k-m}^(n) = 0, by checking:
      1. B_n(X, theta_x)(y^n) == 0 identically in Q[X, y, dy] modulo theta_x^2(y) = 4*X*y.
      2. Each recurrence polynomial R_m(k) equals the exact Borel-squared transform of B_n
         (up to a single declared nonzero polynomial common factor C(k) in Q[k], e.g. 64*k^2).
    """
    _req(
        set(claim) == {'kind', 'edge_count', 'recurrence_polys', 'common_factor_poly'},
        'PF_CLAIM_FIELDS',
    )
    _req(set(witness) == {'bessel_operator_B'}, 'PF_WITNESS_FIELDS')
    n = claim['edge_count']
    _req(type(n) is int and 2 <= n <= 10, 'PF_EDGE_COUNT')

    B_raw = witness['bessel_operator_B']
    _req(type(B_raw) is list and 2 <= len(B_raw) <= n + 3, 'PF_B_ORDER')
    B = [[_rat(c) for c in poly_x] for poly_x in B_raw]
    _req(any(any(c != 0 for c in px) for px in B), 'PF_ZERO_OPERATOR')
    # Leading theta_x coefficient must be nonzero so operator is nontrivial
    _req(any(c != 0 for c in B[-1]), 'PF_ZERO_LEADING_DERIV')

    # Step 1: Independently compute theta_x^j(y^n) for j = 0 .. len(B)-1
    derivs = [{(0, n, 0): Fraction(1)}]
    for _ in range(len(B) - 1):
        derivs.append(_theta_bessel_step(derivs[-1], ram))

    # Apply B_n(X, theta_x) to y^n and verify exact zero in Q[X, y, dy]
    acc = {}
    for j, poly_x in enumerate(B):
        for m, bjm in enumerate(poly_x):
            if bjm == 0:
                continue
            for (dx, py, pdy), vc in derivs[j].items():
                ram.tick()
                key = (dx + m, py, pdy)
                val = acc.get(key, Fraction(0)) + bjm * vc
                if val == 0:
                    acc.pop(key, None)
                else:
                    acc[key] = val
    _req(not acc, 'PF_BESSEL_ANNIHILATION_RESIDUAL_NONZERO')

    # Step 2: Independently derive exact Borel-squared recurrence polynomials S_m(k):
    # S_m(k) = (k*(k-1)*...*(k-m+1))^2 * sum_j b_{j,m} * (2*(k - m))^j
    max_m = max(len(px) for px in B) - 1
    derived_S = []
    for m in range(max_m + 1):
        ram.tick()
        # Falling factorial f_m(k) = prod_{i=0}^{m-1} (k - i)
        falling = [Fraction(1)]
        for i in range(m):
            falling = _univariate_mul(falling, [Fraction(-i), Fraction(1)])
        falling_sq = _univariate_mul(falling, falling)
        inner = [Fraction(0)]
        lin_2km = [Fraction(-2 * m), Fraction(2)]  # 2*(k - m)
        for j, poly_x in enumerate(B):
            bjm = poly_x[m] if m < len(poly_x) else Fraction(0)
            if bjm == 0:
                continue
            term = [c * bjm for c in _univariate_pow(lin_2km, j)]
            inner = _univariate_add(inner, term)
        derived_S.append(_univariate_mul(falling_sq, inner))

    # Verify claim['common_factor_poly'] * claim['recurrence_polys'][m] == derived_S[m]
    cf = [_rat(c) for c in claim['common_factor_poly']]
    while len(cf) > 1 and cf[-1] == 0:
        cf.pop()
    _req(any(c != 0 for c in cf), 'PF_ZERO_COMMON_FACTOR')
    rec_raw = claim['recurrence_polys']
    _req(type(rec_raw) is list and len(rec_raw) == len(derived_S), 'PF_RECURRENCE_LEN_MISMATCH')
    R = []
    for m, poly_k_raw in enumerate(rec_raw):
        rk = [_rat(c) for c in poly_k_raw]
        while len(rk) > 1 and rk[-1] == 0:
            rk.pop()
        lhs = _univariate_mul(cf, rk)
        rhs = derived_S[m]
        _req(lhs == rhs, f'PF_RECURRENCE_POLY_MISMATCH:m={m}')
        R.append(rk)
    # Leading shift m=0 polynomial R_0(k) must be nonzero (non-degenerate recurrence)
    _req(any(c != 0 for c in R[0]), 'PF_DEGENERATE_R0')

    return {
        'verified_kind': 'bessel_sym_power_pf',
        'edge_count': n,
        'loop_order': n - 1,
        'bessel_ode_order': len(B) - 1,
        'recurrence_order': max_m,
        'universal_all_k_ge_0': True,
        'scope': 'EXACT_SYMN_BESSEL_ANNIHILATION_AND_PICARD_FUCHS_RECURRENCE_ALL_K',
    }


def verify(cert):
    """Fail-closed independent verifier for MATH_ENGINE_POLY_SYZYGY_CERT_V1."""
    try:
        require_ram()
        ram = RamProgress()
        _req(
            type(cert) is dict
            and set(cert) == {'schema', 'claim', 'witness', 'checker_source_sha256', 'sha256'},
            'POLY_CERT_FIELDS',
        )
        _req(cert['schema'] == CERT, 'POLY_CERT_SCHEMA')
        actual_checker_sha = sha256(Path(__file__).read_bytes()).hexdigest()
        _req(cert['checker_source_sha256'] == actual_checker_sha, 'POLY_CHECKER_STALE')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _req(cert['sha256'] == expected_sha, 'POLY_CERT_DIGEST_MISMATCH')

        claim = cert['claim']
        witness = cert['witness']
        _req(type(claim) is dict and type(witness) is dict, 'POLY_CLAIM_WITNESS_DICT')
        kind = claim.get('kind')
        if kind == 'ideal_membership':
            meta = _check_ideal_membership(claim, witness, ram)
        elif kind == 'groebner_basis':
            meta = _check_groebner_basis(claim, witness, ram)
        elif kind == 'positivstellensatz_sos':
            meta = _check_positivstellensatz_sos(claim, witness, ram)
        elif kind == 'bessel_sym_power_pf':
            meta = _check_bessel_sym_power_pf(claim, witness, ram)
        else:
            raise PolyCheckerError('POLY_UNKNOWN_CERT_KIND')

        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_POLY_SYZYGY_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': cert['sha256'],
            'checker_source_sha256': actual_checker_sha,
            'solver_shared_logic': False,
            'zero_floats': True,
            **meta,
        }
    except (PolyCheckerError, ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_POLY_CERTIFICATE',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
