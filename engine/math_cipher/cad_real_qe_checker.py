"""PR-004B2 (V2-DUD-03 Part 2B): Independent fail-closed v0 checker for Certified
Real Algebraic Quantifier Elimination via Cylindrical Algebraic Decomposition (CAD).

Strict solver/checker separation: ZERO imports from any solver, Rust bridge,
or subprocess module. Pure Python standard library (`int`, `fractions.Fraction`);
ZERO floats.

Verification architecture (1-variable and 2-variable prenex formulas over R):
  1. Independently computes Collins's full projection operator Proj(F) in Q[x]
     (all y-coefficients + all principal subresultant coefficients psc_j(f, df/dy)
     and psc_j(f, g) via exact Bareiss fraction-free Sylvester determinants).
  2. Constructs an exact pairwise-coprime squarefree basis B_1, ..., B_m of Proj(F).
  3. Independently computes exact Sturm sequences for every B_k and verifies:
       - Exact root count completeness: total listed roots == sum_k (V_{B_k}(-inf) - V_{B_k}(+inf)).
       - Strict disjoint ordering of all root isolating intervals and rational samples.
       - Every rational root satisfies some B_k(r) == 0; every algebraic root
         interval (lo, hi) has sum_k (V_{B_k}(lo) - V_{B_k}(hi)) == 1 and nonzero
         endpoints for all B_k.
  4. Evaluates all atoms on every 1D cell (using exact gcd + Sturm bisection
     sign oracle at algebraic roots) and, for 2-variable formulas, lifts over
     EVERY x-cell (both rational x0 in Q and irrational algebraic sections
     x = alpha in Q(alpha) via exact Q[x]/(M(x)) arithmetic + Sturm sign oracle),
     OR verifies open-existential / closed-universal dense-sector shortcut when
     explicitly claimed and syntactically valid.
  5. Folds quantifiers bottom-up and verifies exact match with `claim.disposition`.
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram

CERT = 'MATH_ENGINE_CAD_REAL_QE_CERT_V1'
REPLAY = 'MATH_ENGINE_CAD_REAL_QE_REPLAY_V1'


class CadCheckerError(ValueError):
    pass


def _req(cond, code):
    if not cond:
        raise CadCheckerError(code)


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
        'CAD_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


# ---------------------------------------------------------------------------
# Exact Univariate Polynomials over Q: list[Fraction] low-to-high, trimmed
# (zero polynomial is [])
# ---------------------------------------------------------------------------

def _u_trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def _u_add(a, b):
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _u_trim(out)


def _u_sub(a, b):
    n = max(len(a), len(b))
    out = [
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _u_trim(out)


def _u_neg(a):
    return [-c for c in a]


def _u_scale(a, s: Fraction):
    if s == 0 or not a:
        return []
    return [c * s for c in a]


def _u_mul(a, b):
    if not a or not b:
        return []
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return _u_trim(out)


def _u_monic(a):
    a = _u_trim(a)
    if not a:
        return []
    inv = Fraction(1) / a[-1]
    return [c * inv for c in a]


def _u_deriv(a):
    if len(a) <= 1:
        return []
    return _u_trim([a[i] * i for i in range(1, len(a))])


def _u_eval(a, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def _u_divmod(a, b):
    a = _u_trim(a)
    b = _u_trim(b)
    _req(bool(b), 'CAD_ZERO_POLY_DIV')
    if len(a) < len(b):
        return [], a
    rem = list(a)
    db = len(b) - 1
    lc_b = b[-1]
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    while len(rem) >= len(b):
        shift = len(rem) - len(b)
        qc = rem[-1] / lc_b
        q[shift] = qc
        for i in range(db + 1):
            rem[shift + i] -= qc * b[i]
        rem = _u_trim(rem)
    return _u_trim(q), rem


def _u_gcd(a, b):
    a = _u_trim(a)
    b = _u_trim(b)
    while b:
        _, r = _u_divmod(a, b)
        a, b = b, r
    return _u_monic(a)


def _u_xgcd(a, b):
    """Returns (g, s, t) with g monic and s*a + t*b == g."""
    a, b = _u_trim(a), _u_trim(b)
    old_r, r = a, b
    old_s, s = [Fraction(1)], []
    old_t, t = [], [Fraction(1)]
    while r:
        q, rem = _u_divmod(old_r, r)
        old_r, r = r, rem
        old_s, s = s, _u_sub(old_s, _u_mul(q, s))
        old_t, t = t, _u_sub(old_t, _u_mul(q, t))
    if not old_r:
        return [], [], []
    inv = Fraction(1) / old_r[-1]
    return _u_scale(old_r, inv), _u_scale(old_s, inv), _u_scale(old_t, inv)


def _u_sqfree(a):
    a = _u_trim(a)
    if len(a) <= 1:
        return []
    g = _u_gcd(a, _u_deriv(a))
    q, _ = _u_divmod(a, g)
    return _u_monic(q)


def _u_sturm_seq(p):
    """Exact Sturm sequence for squarefree nonconstant polynomial p in Q[x]."""
    p = _u_monic(p)
    _req(len(p) >= 2, 'CAD_STURM_CONST')
    seq = [p, _u_deriv(p)]
    while len(seq[-1]) >= 2:
        _, rem = _u_divmod(seq[-2], seq[-1])
        if not rem:
            break
        # Scale by positive constant only (preserves sign!)
        neg_rem = _u_neg(rem)
        scale = Fraction(1) / abs(neg_rem[-1])
        seq.append(_u_scale(neg_rem, scale))
    return seq


def _sign_variations(signs):
    nz = [s for s in signs if s != 0]
    v = 0
    for i in range(len(nz) - 1):
        if nz[i] * nz[i + 1] < 0:
            v += 1
    return v


def _sign_rat(q: Fraction) -> int:
    if q > 0:
        return 1
    if q < 0:
        return -1
    return 0


def _sturm_var_at(seq, x: Fraction) -> int:
    return _sign_variations([_sign_rat(_u_eval(p, x)) for p in seq])


def _sturm_var_inf(seq, pos_inf: bool) -> int:
    signs = []
    for p in seq:
        deg = len(p) - 1
        s = _sign_rat(p[-1])
        if not pos_inf and (deg % 2 == 1):
            s = -s
        signs.append(s)
    return _sign_variations(signs)


def _pairwise_coprime_sqfree_basis(polys, ram: RamProgress):
    """Compute exact pairwise-coprime monic squarefree basis of nonconstant polys in Q[x]."""
    basis = []
    for raw_p in polys:
        ram.tick()
        p = _u_sqfree(raw_p)
        if len(p) <= 1:
            continue
        queue = [p]
        while queue:
            cur = queue.pop()
            if len(cur) <= 1:
                continue
            new_basis = []
            for b in basis:
                ram.tick()
                if len(cur) <= 1:
                    new_basis.append(b)
                    continue
                g = _u_gcd(cur, b)
                if len(g) <= 1:
                    new_basis.append(b)
                else:
                    b_rem, _ = _u_divmod(b, g)
                    c_rem, _ = _u_divmod(cur, g)
                    if len(b_rem) >= 2:
                        new_basis.append(_u_monic(b_rem))
                    new_basis.append(_u_monic(g))
                    cur = _u_monic(c_rem)
            if len(cur) >= 2:
                new_basis.append(cur)
            basis = new_basis
    # Deduplicate canonically
    uniq = []
    seen = set()
    for b in basis:
        key = tuple((c.numerator, c.denominator) for c in b)
        if key not in seen:
            seen.add(key)
            uniq.append(b)
    return uniq


# ---------------------------------------------------------------------------
# Exact Algebraic Number Field Q(alpha) = Q[x] / (M(x)) with Exact Sign Oracle
# ---------------------------------------------------------------------------

class RealAlgebraicPoint:
    """Exact real algebraic number alpha isolated in (lo, hi) as a unique root of M(x)."""

    def __init__(self, poly, lo: Fraction, hi: Fraction, ram: RamProgress):
        self.M = _u_monic(poly)
        self.lo = lo
        self.hi = hi
        self.ram = ram
        self.sturm_M = _u_sturm_seq(self.M)

    def _refine_step(self):
        self.ram.tick()
        mid = (self.lo + self.hi) / 2
        val = _u_eval(self.M, mid)
        if val == 0:
            # Exact rational root discovered!
            self.M = [-mid, Fraction(1)]
            self.lo = mid
            self.hi = mid
            self.sturm_M = _u_sturm_seq(self.M)
            return
        cnt_left = _sturm_var_at(self.sturm_M, self.lo) - _sturm_var_at(self.sturm_M, mid)
        if cnt_left == 1:
            self.hi = mid
        else:
            self.lo = mid

    def reduce(self, p):
        _, r = _u_divmod(p, self.M)
        return r

    def sign_of(self, p) -> int:
        """Exact sign (-1, 0, +1) of p(alpha) with zero floats."""
        p = self.reduce(p)
        if not p:
            return 0
        if len(p) == 1:
            return _sign_rat(p[0])
        if self.lo == self.hi:
            return _sign_rat(_u_eval(p, self.lo))

        # Check gcd(p, M) for zero at alpha (and refine M if factorable!)
        g = _u_gcd(p, self.M)
        if len(g) >= 2:
            sg = _u_sturm_seq(g)
            cnt = _sturm_var_at(sg, self.lo) - _sturm_var_at(sg, self.hi)
            if cnt == 1:
                self.M = g
                self.sturm_M = sg
                return 0
            # Else root lies in M / g!
            q, _ = _u_divmod(self.M, g)
            self.M = _u_monic(q)
            self.sturm_M = _u_sturm_seq(self.M)
            p = self.reduce(p)
            if not p:
                return 0
            if len(p) == 1:
                return _sign_rat(p[0])

        # Now gcd(p, M) == 1 so p(alpha) != 0. Refine (lo, hi) until p has NO root in [lo, hi].
        p_sq = _u_sqfree(p)
        sp = _u_sturm_seq(p_sq)
        for _ in range(512):
            if self.lo == self.hi:
                return _sign_rat(_u_eval(p, self.lo))
            v_lo = _u_eval(p_sq, self.lo)
            v_hi = _u_eval(p_sq, self.hi)
            if v_lo != 0 and v_hi != 0:
                if _sturm_var_at(sp, self.lo) - _sturm_var_at(sp, self.hi) == 0:
                    return _sign_rat(_u_eval(p, self.lo))
            self._refine_step()
        raise CadCheckerError('CAD_ALG_SIGN_REFINE_LIMIT')

    def inv(self, p):
        """Exact multiplicative inverse of nonzero p(alpha) in Q(alpha)."""
        p = self.reduce(p)
        _req(self.sign_of(p) != 0, 'CAD_ALG_ZERO_INV')
        # Re-reduce after possible M refinement inside sign_of
        p = self.reduce(p)
        g, s, _ = _u_xgcd(p, self.M)
        _req(len(g) == 1, 'CAD_ALG_INV_NOT_COPRIME')
        return self.reduce(s)

    def add(self, a, b):
        return self.reduce(_u_add(a, b))

    def sub(self, a, b):
        return self.reduce(_u_sub(a, b))

    def neg(self, a):
        return _u_neg(a)

    def mul(self, a, b):
        return self.reduce(_u_mul(a, b))

    def from_rat(self, q: Fraction):
        return [] if q == 0 else [q]


# ---------------------------------------------------------------------------
# Univariate Polynomials over Field K = Q(alpha) (for lifting over irrational x!)
# ---------------------------------------------------------------------------

def _ak_trim(pt: RealAlgebraicPoint, f):
    f = [pt.reduce(c) for c in f]
    while f and pt.sign_of(f[-1]) == 0:
        f.pop()
    return f


def _ak_monic(pt: RealAlgebraicPoint, f):
    f = _ak_trim(pt, f)
    if not f:
        return []
    inv_lc = pt.inv(f[-1])
    return [pt.mul(c, inv_lc) for c in f]


def _ak_deriv(pt: RealAlgebraicPoint, f):
    if len(f) <= 1:
        return []
    return _ak_trim(pt, [_u_scale(f[i], Fraction(i)) for i in range(1, len(f))])


def _ak_divmod(pt: RealAlgebraicPoint, a, b):
    a = _ak_trim(pt, a)
    b = _ak_trim(pt, b)
    _req(bool(b), 'CAD_AK_ZERO_DIV')
    if len(a) < len(b):
        return [], a
    rem = list(a)
    db = len(b) - 1
    inv_lc = pt.inv(b[-1])
    q = [[] for _ in range(len(a) - len(b) + 1)]
    while len(rem) >= len(b):
        shift = len(rem) - len(b)
        qc = pt.mul(rem[-1], inv_lc)
        q[shift] = qc
        for i in range(db + 1):
            rem[shift + i] = pt.sub(rem[shift + i], pt.mul(qc, b[i]))
        rem = _ak_trim(pt, rem)
    return _ak_trim(pt, q), rem


def _ak_gcd(pt: RealAlgebraicPoint, a, b):
    a, b = _ak_trim(pt, a), _ak_trim(pt, b)
    while b:
        _, r = _ak_divmod(pt, a, b)
        a, b = b, r
    return _ak_monic(pt, a)


def _ak_sqfree(pt: RealAlgebraicPoint, a):
    a = _ak_trim(pt, a)
    if len(a) <= 1:
        return []
    g = _ak_gcd(pt, a, _ak_deriv(pt, a))
    q, _ = _ak_divmod(pt, a, g)
    return _ak_monic(pt, q)


def _ak_eval_rat(pt: RealAlgebraicPoint, f, y: Fraction):
    acc = []
    for c in reversed(f):
        acc = pt.add(_u_scale(acc, y), c)
    return acc


def _ak_sturm_seq(pt: RealAlgebraicPoint, p):
    p = _ak_monic(pt, p)
    _req(len(p) >= 2, 'CAD_AK_STURM_CONST')
    seq = [p, _ak_deriv(pt, p)]
    while len(seq[-1]) >= 2:
        _, rem = _ak_divmod(pt, seq[-2], seq[-1])
        if not rem:
            break
        seq.append([pt.neg(c) for c in rem])
    return seq


def _ak_sturm_var_at(pt: RealAlgebraicPoint, seq, y: Fraction) -> int:
    return _sign_variations([pt.sign_of(_ak_eval_rat(pt, p, y)) for p in seq])


def _ak_sturm_var_inf(pt: RealAlgebraicPoint, seq, pos_inf: bool) -> int:
    signs = []
    for p in seq:
        deg = len(p) - 1
        s = pt.sign_of(p[-1])
        if not pos_inf and (deg % 2 == 1):
            s = -s
        signs.append(s)
    return _sign_variations(signs)


def _ak_coprime_sqfree_basis(pt: RealAlgebraicPoint, polys, ram: RamProgress):
    basis = []
    for raw_p in polys:
        ram.tick()
        p = _ak_sqfree(pt, raw_p)
        if len(p) <= 1:
            continue
        queue = [p]
        while queue:
            cur = queue.pop()
            if len(cur) <= 1:
                continue
            new_basis = []
            for b in basis:
                ram.tick()
                if len(cur) <= 1:
                    new_basis.append(b)
                    continue
                g = _ak_gcd(pt, cur, b)
                if len(g) <= 1:
                    new_basis.append(b)
                else:
                    b_rem, _ = _ak_divmod(pt, b, g)
                    c_rem, _ = _ak_divmod(pt, cur, g)
                    if len(b_rem) >= 2:
                        new_basis.append(_ak_monic(pt, b_rem))
                    new_basis.append(_ak_monic(pt, g))
                    cur = _ak_monic(pt, c_rem)
            if len(cur) >= 2:
                new_basis.append(cur)
            basis = new_basis
    return basis


# ---------------------------------------------------------------------------
# Exact Collins Projection over Q[x][y] -> Q[x] via Sylvester Subresultants
# ---------------------------------------------------------------------------

def _bareiss_det_upoly(mat, ram: RamProgress):
    """Exact fraction-free Bareiss determinant of an n x n matrix over Q[x]."""
    n = len(mat)
    if n == 0:
        return [Fraction(1)]
    M = [[list(cell) for cell in row] for row in mat]
    sign = 1
    prev_piv = [Fraction(1)]
    for k in range(n - 1):
        ram.tick()
        piv = None
        for r in range(k, n):
            if M[r][k]:
                piv = r
                break
        if piv is None:
            return []
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        pk = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                ram.tick()
                num = _u_sub(_u_mul(pk, M[i][j]), _u_mul(M[i][k], M[k][j]))
                if prev_piv == [Fraction(1)]:
                    M[i][j] = num
                else:
                    q, rem = _u_divmod(num, prev_piv)
                    _req(not rem, 'CAD_BAREISS_EXACT_DIV_FAIL')
                    M[i][j] = q
        prev_piv = pk
    res = M[n - 1][n - 1]
    return _u_neg(res) if sign < 0 else res


def _psc_list(f_y, g_y, ram: RamProgress):
    """All principal subresultant coefficients psc_j(f, g) in Q[x] for 0 <= j < min(deg_y f, deg_y g)."""
    m = len(f_y) - 1
    n = len(g_y) - 1
    if m <= 0 or n <= 0:
        return []
    out = []
    for j in range(min(m, n)):
        # Sylvester submatrix S_j of size (m + n - 2j) x (m + n - 2j):
        # (n - j) shifted rows of f_y (highest-degree first) and (m - j) shifted rows of g_y
        size = m + n - 2 * j
        mat = [[[] for _ in range(size)] for _ in range(size)]
        for r in range(n - j):
            for k in range(m + 1):
                c = r + k
                if c < size:
                    mat[r][c] = f_y[m - k]
        for r in range(m - j):
            for k in range(n + 1):
                c = r + k
                if c < size:
                    mat[(n - j) + r][c] = g_y[n - k]
        det = _bareiss_det_upoly(mat, ram)
        if len(det) >= 2:
            out.append(det)
    return out


def _collins_projection(bivar_polys, ram: RamProgress):
    """Compute Collins full projection Proj(F) in Q[x] from list of polys in Q[x][y]."""
    proj = []
    nonconst_y = []
    for f in bivar_polys:
        # All y-coefficients in Q[x]
        for c_x in f:
            if len(c_x) >= 2:
                proj.append(c_x)
        if len(f) >= 2:
            nonconst_y.append(f)

    # Discriminants / psc_j(f, df/dy)
    for f in nonconst_y:
        if len(f) >= 3:
            df = [_u_scale(f[k], Fraction(k)) for k in range(1, len(f))]
            proj.extend(_psc_list(f, df, ram))

    # Pairwise resultants / psc_j(f, g)
    for i in range(len(nonconst_y)):
        for j in range(i + 1, len(nonconst_y)):
            proj.extend(_psc_list(nonconst_y[i], nonconst_y[j], ram))

    return proj


# ---------------------------------------------------------------------------
# Formula AST Parsing & Exact Sign Evaluation
# ---------------------------------------------------------------------------

def _parse_mpoly_to_univar(raw, ram: RamProgress):
    _req(type(raw) is list, 'CAD_POLY_NOT_LIST')
    coeffs = {}
    max_d = 0
    for term in raw:
        ram.tick()
        _req(type(term) is dict and set(term) == {'exp', 'coeff'}, 'CAD_TERM_FIELDS')
        exp = term['exp']
        _req(type(exp) is list and len(exp) == 1 and type(exp[0]) is int and exp[0] >= 0, 'CAD_UNIVAR_EXP')
        c = _rat(term['coeff'])
        if c == 0:
            continue
        d = exp[0]
        max_d = max(max_d, d)
        coeffs[d] = coeffs.get(d, Fraction(0)) + c
    if not coeffs:
        return []
    return _u_trim([coeffs.get(i, Fraction(0)) for i in range(max_d + 1)])


def _parse_mpoly_to_bivar(raw, ram: RamProgress):
    """Parse 2-var sparse poly over [x, y] into Q[x][y] = list[upoly_in_x] indexed by y-degree."""
    _req(type(raw) is list, 'CAD_POLY_NOT_LIST')
    by_y = {}
    max_y = 0
    for term in raw:
        ram.tick()
        _req(type(term) is dict and set(term) == {'exp', 'coeff'}, 'CAD_TERM_FIELDS')
        exp = term['exp']
        _req(
            type(exp) is list
            and len(exp) == 2
            and type(exp[0]) is int and exp[0] >= 0
            and type(exp[1]) is int and exp[1] >= 0,
            'CAD_BIVAR_EXP',
        )
        c = _rat(term['coeff'])
        if c == 0:
            continue
        ex, ey = exp
        max_y = max(max_y, ey)
        d_x = by_y.setdefault(ey, {})
        d_x[ex] = d_x.get(ex, Fraction(0)) + c
    if not by_y:
        return []
    out = []
    for ey in range(max_y + 1):
        dx = by_y.get(ey)
        if not dx:
            out.append([])
        else:
            mx = max(dx)
            out.append(_u_trim([dx.get(i, Fraction(0)) for i in range(mx + 1)]))
    while out and not out[-1]:
        out.pop()
    return out


def _parse_matrix(raw, nvars: int, polys_out: list, ram: RamProgress, depth=0):
    ram.tick()
    _req(depth <= 128, 'CAD_FORMULA_DEPTH')
    _req(type(raw) is dict and 'op' in raw, 'CAD_FORMULA_DICT')
    op = raw['op']
    if op in ('true', 'false'):
        _req(set(raw) == {'op'}, 'CAD_BOOL_FIELDS')
        return (op,)
    if op in ('lt', 'le', 'eq', 'ne', 'ge', 'gt'):
        _req(set(raw) == {'op', 'poly'}, 'CAD_ATOM_FIELDS')
        p = _parse_mpoly_to_univar(raw['poly'], ram) if nvars == 1 else _parse_mpoly_to_bivar(raw['poly'], ram)
        idx = len(polys_out)
        polys_out.append(p)
        return ('atom', op, idx)
    if op == 'not':
        _req(set(raw) == {'op', 'arg'}, 'CAD_NOT_FIELDS')
        return ('not', _parse_matrix(raw['arg'], nvars, polys_out, ram, depth + 1))
    if op in ('and', 'or'):
        _req(set(raw) == {'op', 'args'} and type(raw['args']) is list and len(raw['args']) >= 1, 'CAD_BOOL_ARGS')
        return (op, tuple(_parse_matrix(a, nvars, polys_out, ram, depth + 1) for a in raw['args']))
    if op == 'implies':
        _req(set(raw) == {'op', 'args'} and type(raw['args']) is list and len(raw['args']) == 2, 'CAD_IMPLIES_ARGS')
        return ('implies',
                _parse_matrix(raw['args'][0], nvars, polys_out, ram, depth + 1),
                _parse_matrix(raw['args'][1], nvars, polys_out, ram, depth + 1))
    raise CadCheckerError('CAD_UNKNOWN_MATRIX_OP:' + str(op))


def _eval_rel(op: str, sgn: int) -> bool:
    if op == 'lt':
        return sgn < 0
    if op == 'le':
        return sgn <= 0
    if op == 'eq':
        return sgn == 0
    if op == 'ne':
        return sgn != 0
    if op == 'ge':
        return sgn >= 0
    if op == 'gt':
        return sgn > 0
    raise CadCheckerError('CAD_BAD_REL')


def _eval_matrix(node, poly_signs):
    op = node[0]
    if op == 'true':
        return True
    if op == 'false':
        return False
    if op == 'atom':
        return _eval_rel(node[1], poly_signs[node[2]])
    if op == 'not':
        return not _eval_matrix(node[1], poly_signs)
    if op == 'and':
        return all(_eval_matrix(a, poly_signs) for a in node[1])
    if op == 'or':
        return any(_eval_matrix(a, poly_signs) for a in node[1])
    if op == 'implies':
        return (not _eval_matrix(node[1], poly_signs)) or _eval_matrix(node[2], poly_signs)
    raise CadCheckerError('CAD_INTERNAL_EVAL')


def _is_topologically(node, target_kind: str, negated=False) -> bool:
    """Syntactically check whether formula defines an OPEN or CLOSED set in R^n."""
    op = node[0]
    if op in ('true', 'false'):
        return True
    if op == 'not':
        return _is_topologically(node[1], target_kind, not negated)
    if op in ('and', 'or'):
        return all(_is_topologically(a, target_kind, negated) for a in node[1])
    if op == 'implies':
        return (_is_topologically(node[1], target_kind, not negated)
                and _is_topologically(node[2], target_kind, negated))
    if op == 'atom':
        rel = node[1]
        if negated:
            flip = {'lt': 'ge', 'le': 'gt', 'eq': 'ne', 'ne': 'eq', 'ge': 'lt', 'gt': 'le'}
            rel = flip[rel]
        if target_kind == 'open':
            return rel in ('lt', 'gt', 'ne')
        return rel in ('le', 'ge', 'eq')
    return False


# ---------------------------------------------------------------------------
# Exact 1D Decomposition Verification (over Q OR over Q(alpha))
# ---------------------------------------------------------------------------

def _verify_1d_decomp_Q(basis, decomp_raw, ram: RamProgress):
    """Verify complete sorted 1D decomposition of R for coprime squarefree basis in Q[x].
    Returns list of 2*R + 1 cell descriptors:
      ('rational', Fraction)  or  ('algebraic', RealAlgebraicPoint)
    """
    _req(type(decomp_raw) is dict and set(decomp_raw) == {'roots', 'samples'}, 'CAD_1D_FIELDS')
    roots_raw = decomp_raw['roots']
    samples_raw = decomp_raw['samples']
    _req(type(roots_raw) is list and type(samples_raw) is list, 'CAD_1D_LISTS')
    _req(len(samples_raw) == len(roots_raw) + 1, 'CAD_SAMPLE_COUNT_MISMATCH')

    sturm_seqs = [_u_sturm_seq(b) for b in basis]
    expected_total_roots = sum(
        _sturm_var_inf(seq, False) - _sturm_var_inf(seq, True) for seq in sturm_seqs
    )
    _req(len(roots_raw) == expected_total_roots, 'CAD_MISSING_OR_EXTRA_ROOTS')

    samples = [_rat(s) for s in samples_raw]
    cells = []
    prev_bound = None

    for idx, r_raw in enumerate(roots_raw):
        ram.tick()
        s_left = samples[idx]
        if prev_bound is not None:
            _req(prev_bound < s_left, 'CAD_CELL_ORDER_VIOLATED')
        cells.append(('rational', s_left))

        _req(type(r_raw) is dict and 'kind' in r_raw, 'CAD_ROOT_DICT')
        rkind = r_raw['kind']
        if rkind == 'rational':
            _req(set(r_raw) == {'kind', 'val'}, 'CAD_RAT_ROOT_FIELDS')
            val = _rat(r_raw['val'])
            _req(s_left < val, 'CAD_SAMPLE_NOT_LT_ROOT')
            # Verify val is a root of at least one basis polynomial (hence unique since coprime!)
            hits = [b for b in basis if _u_eval(b, val) == 0]
            _req(len(hits) == 1, 'CAD_INVALID_RATIONAL_ROOT')
            cells.append(('rational', val))
            prev_bound = val
        elif rkind == 'algebraic':
            _req(set(r_raw) == {'kind', 'lo', 'hi'}, 'CAD_ALG_ROOT_FIELDS')
            lo = _rat(r_raw['lo'])
            hi = _rat(r_raw['hi'])
            _req(lo < hi and s_left < lo, 'CAD_ALG_INTERVAL_ORDER')
            # Verify endpoints are NOT roots of any basis poly, and TOTAL Sturm count == 1!
            total_in = 0
            hit_poly = None
            for b, seq in zip(basis, sturm_seqs):
                _req(_u_eval(b, lo) != 0 and _u_eval(b, hi) != 0, 'CAD_ALG_ENDPOINT_IS_ROOT')
                cnt = _sturm_var_at(seq, lo) - _sturm_var_at(seq, hi)
                _req(cnt >= 0, 'CAD_STURM_INTERNAL')
                if cnt > 0:
                    total_in += cnt
                    hit_poly = b
            _req(total_in == 1 and hit_poly is not None, 'CAD_BAD_ISOLATING_INTERVAL')
            cells.append(('algebraic', RealAlgebraicPoint(hit_poly, lo, hi, ram)))
            prev_bound = hi
        else:
            raise CadCheckerError('CAD_UNKNOWN_ROOT_KIND')

    s_last = samples[-1]
    if prev_bound is not None:
        _req(prev_bound < s_last, 'CAD_LAST_SAMPLE_ORDER')
    cells.append(('rational', s_last))
    return cells


def _eval_signs_1d_Q(polys_q, cell):
    kind, val = cell
    if kind == 'rational':
        return [_sign_rat(_u_eval(p, val)) for p in polys_q]
    pt: RealAlgebraicPoint = val
    return [pt.sign_of(p) for p in polys_q]


def _verify_1d_decomp_alg(pt: RealAlgebraicPoint, fiber_polys_ak, decomp_raw, ram: RamProgress):
    """Verify complete sorted 1D decomposition of R for fiber polynomials over Q(alpha)[y],
    and return exact sign tuples for all atoms on every y-cell!"""
    _req(type(decomp_raw) is dict and set(decomp_raw) == {'roots', 'samples'}, 'CAD_AK_1D_FIELDS')
    roots_raw = decomp_raw['roots']
    samples_raw = decomp_raw['samples']
    _req(type(roots_raw) is list and type(samples_raw) is list, 'CAD_AK_1D_LISTS')
    _req(len(samples_raw) == len(roots_raw) + 1, 'CAD_AK_SAMPLE_COUNT_MISMATCH')

    basis = _ak_coprime_sqfree_basis(pt, fiber_polys_ak, ram)
    sturm_seqs = [_ak_sturm_seq(pt, b) for b in basis]
    expected_total_roots = sum(
        _ak_sturm_var_inf(pt, seq, False) - _ak_sturm_var_inf(pt, seq, True) for seq in sturm_seqs
    )
    _req(len(roots_raw) == expected_total_roots, 'CAD_AK_MISSING_OR_EXTRA_ROOTS')

    samples = [_rat(s) for s in samples_raw]
    all_cell_signs = []
    prev_bound = None

    def signs_at_rat_y(y_val: Fraction):
        return [pt.sign_of(_ak_eval_rat(pt, f, y_val)) for f in fiber_polys_ak]

    def sign_of_f_at_alg_y(f_ak, b_hit, b_seq, ylo: Fraction, yhi: Fraction):
        f_ak = _ak_trim(pt, f_ak)
        if not f_ak:
            return 0
        if len(f_ak) == 1:
            return pt.sign_of(f_ak[0])
        g = _ak_gcd(pt, f_ak, b_hit)
        if len(g) >= 2:
            sg = _ak_sturm_seq(pt, g)
            if _ak_sturm_var_at(pt, sg, ylo) - _ak_sturm_var_at(pt, sg, yhi) == 1:
                return 0
        f_sq = _ak_sqfree(pt, f_ak)
        if len(f_sq) <= 1:
            return pt.sign_of(_ak_eval_rat(pt, f_ak, ylo))
        sf = _ak_sturm_seq(pt, f_sq)
        lo, hi = ylo, yhi
        for _ in range(256):
            ram.tick()
            v_lo = pt.sign_of(_ak_eval_rat(pt, f_sq, lo))
            v_hi = pt.sign_of(_ak_eval_rat(pt, f_sq, hi))
            if v_lo != 0 and v_hi != 0:
                if _ak_sturm_var_at(pt, sf, lo) - _ak_sturm_var_at(pt, sf, hi) == 0:
                    return pt.sign_of(_ak_eval_rat(pt, f_ak, lo))
            mid = (lo + hi) / 2
            if pt.sign_of(_ak_eval_rat(pt, b_hit, mid)) == 0:
                return pt.sign_of(_ak_eval_rat(pt, f_ak, mid))
            if _ak_sturm_var_at(pt, b_seq, lo) - _ak_sturm_var_at(pt, b_seq, mid) == 1:
                hi = mid
            else:
                lo = mid
        raise CadCheckerError('CAD_AK_SIGN_REFINE_LIMIT')

    for idx, r_raw in enumerate(roots_raw):
        ram.tick()
        s_left = samples[idx]
        if prev_bound is not None:
            _req(prev_bound < s_left, 'CAD_AK_CELL_ORDER_VIOLATED')
        all_cell_signs.append(signs_at_rat_y(s_left))

        _req(type(r_raw) is dict and 'kind' in r_raw, 'CAD_AK_ROOT_DICT')
        rkind = r_raw['kind']
        if rkind == 'rational':
            _req(set(r_raw) == {'kind', 'val'}, 'CAD_AK_RAT_ROOT_FIELDS')
            val = _rat(r_raw['val'])
            _req(s_left < val, 'CAD_AK_SAMPLE_NOT_LT_ROOT')
            hits = [b for b in basis if pt.sign_of(_ak_eval_rat(pt, b, val)) == 0]
            _req(len(hits) == 1, 'CAD_AK_INVALID_RATIONAL_ROOT')
            all_cell_signs.append(signs_at_rat_y(val))
            prev_bound = val
        elif rkind == 'algebraic':
            _req(set(r_raw) == {'kind', 'lo', 'hi'}, 'CAD_AK_ALG_ROOT_FIELDS')
            lo = _rat(r_raw['lo'])
            hi = _rat(r_raw['hi'])
            _req(lo < hi and s_left < lo, 'CAD_AK_ALG_INTERVAL_ORDER')
            total_in = 0
            hit_pair = None
            for b, seq in zip(basis, sturm_seqs):
                _req(
                    pt.sign_of(_ak_eval_rat(pt, b, lo)) != 0
                    and pt.sign_of(_ak_eval_rat(pt, b, hi)) != 0,
                    'CAD_AK_ENDPOINT_IS_ROOT',
                )
                cnt = _ak_sturm_var_at(pt, seq, lo) - _ak_sturm_var_at(pt, seq, hi)
                if cnt > 0:
                    total_in += cnt
                    hit_pair = (b, seq)
            _req(total_in == 1 and hit_pair is not None, 'CAD_AK_BAD_ISOLATING_INTERVAL')
            b_hit, b_seq = hit_pair
            all_cell_signs.append([
                sign_of_f_at_alg_y(f, b_hit, b_seq, lo, hi) for f in fiber_polys_ak
            ])
            prev_bound = hi
        else:
            raise CadCheckerError('CAD_AK_UNKNOWN_ROOT_KIND')

    s_last = samples[-1]
    if prev_bound is not None:
        _req(prev_bound < s_last, 'CAD_AK_LAST_SAMPLE_ORDER')
    all_cell_signs.append(signs_at_rat_y(s_last))
    return all_cell_signs


def _fold_quant(q_op: str, bools) -> bool:
    if q_op == 'forall':
        return all(bools)
    if q_op == 'exists':
        return any(bools)
    raise CadCheckerError('CAD_BAD_QUANT')


def verify(cert):
    """Fail-closed independent verifier for MATH_ENGINE_CAD_REAL_QE_CERT_V1."""
    try:
        require_ram()
        ram = RamProgress()
        _req(
            type(cert) is dict
            and set(cert) == {'schema', 'claim', 'witness', 'checker_source_sha256', 'sha256'},
            'CAD_CERT_FIELDS',
        )
        _req(cert['schema'] == CERT, 'CAD_CERT_SCHEMA')
        actual_checker_sha = sha256(Path(__file__).read_bytes()).hexdigest()
        _req(cert['checker_source_sha256'] == actual_checker_sha, 'CAD_CHECKER_STALE')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _req(cert['sha256'] == expected_sha, 'CAD_CERT_DIGEST_MISMATCH')

        claim = cert['claim']
        witness = cert['witness']
        _req(type(claim) is dict and type(witness) is dict, 'CAD_CLAIM_WITNESS_DICT')
        _req(
            set(claim) == {'kind', 'variables', 'quantifiers', 'matrix', 'disposition'},
            'CAD_CLAIM_FIELDS',
        )
        _req(claim['kind'] == 'cad_real_qe', 'CAD_CLAIM_KIND')
        disp = claim['disposition']
        _req(disp in ('PROVED', 'REFUTED'), 'CAD_CLAIM_DISPOSITION')

        variables = claim['variables']
        quantifiers = claim['quantifiers']
        _req(
            type(variables) is list
            and len(variables) in (1, 2)
            and all(type(v) is str and len(v) > 0 for v in variables)
            and len(set(variables)) == len(variables),
            'CAD_VARIABLES',
        )
        _req(type(quantifiers) is list and len(quantifiers) == len(variables), 'CAD_QUANT_LEN')
        q_ops = []
        for q, v in zip(quantifiers, variables):
            _req(
                type(q) is dict
                and set(q) == {'op', 'var'}
                and q['op'] in ('forall', 'exists')
                and q['var'] == v,
                'CAD_QUANT_ENTRY',
            )
            q_ops.append(q['op'])

        nvars = len(variables)
        atom_polys = []
        matrix = _parse_matrix(claim['matrix'], nvars, atom_polys, ram)

        imported = ['COLLINS_1975_CAD_DELINEABILITY_AND_STURM_THEOREM']

        if nvars == 1:
            _req(set(witness) == {'base_decomp'}, 'CAD_1D_WITNESS_FIELDS')
            basis = _pairwise_coprime_sqfree_basis(atom_polys, ram)
            cells = _verify_1d_decomp_Q(basis, witness['base_decomp'], ram)
            cell_truths = [_eval_matrix(matrix, _eval_signs_1d_Q(atom_polys, c)) for c in cells]
            sentence_truth = _fold_quant(q_ops[0], cell_truths)
            total_cells = len(cells)
        else:
            _req(set(witness) == {'base_decomp', 'fibers', 'sector_only_mode'}, 'CAD_2D_WITNESS_FIELDS')
            sector_only = witness['sector_only_mode']
            _req(type(sector_only) is bool, 'CAD_SECTOR_ONLY_BOOL')

            # Independently compute Collins projection Proj(F) in Q[x]
            proj_polys = _collins_projection(atom_polys, ram)
            x_basis = _pairwise_coprime_sqfree_basis(proj_polys, ram)
            x_cells = _verify_1d_decomp_Q(x_basis, witness['base_decomp'], ram)

            fibers = witness['fibers']
            _req(type(fibers) is list, 'CAD_FIBERS_LIST')

            if sector_only:
                # Sound ONLY for open-existential (exists x exists y, open matrix)
                # or closed-universal (forall x forall y, closed matrix)!
                if q_ops == ['exists', 'exists']:
                    _req(_is_topologically(matrix, 'open'), 'CAD_SECTOR_ONLY_NOT_OPEN_EXISTS')
                elif q_ops == ['forall', 'forall']:
                    _req(_is_topologically(matrix, 'closed'), 'CAD_SECTOR_ONLY_NOT_CLOSED_FORALL')
                else:
                    raise CadCheckerError('CAD_SECTOR_ONLY_MIXED_QUANTIFIERS_UNSOUND')
                imported.append('DENSE_OPEN_SECTORS_TOPOLOGY_EQUIVALENCE')
                # Expect fibers ONLY for sector x-cells (even indices 0, 2, 4, ...)
                sector_x = [x_cells[i] for i in range(0, len(x_cells), 2)]
                _req(len(fibers) == len(sector_x), 'CAD_SECTOR_FIBER_COUNT')
                outer_truths = []
                total_cells = 0
                for (_, x0), fib_raw in zip(sector_x, fibers):
                    fiber_polys_q = [_u_trim([_u_eval(cx, x0) for cx in f]) for f in atom_polys]
                    y_basis = _pairwise_coprime_sqfree_basis(fiber_polys_q, ram)
                    y_cells = _verify_1d_decomp_Q(y_basis, fib_raw, ram)
                    # Evaluate ONLY open y-sectors (even indices)
                    y_sector_truths = [
                        _eval_matrix(matrix, _eval_signs_1d_Q(fiber_polys_q, y_cells[j]))
                        for j in range(0, len(y_cells), 2)
                    ]
                    total_cells += len(y_sector_truths)
                    outer_truths.append(_fold_quant(q_ops[1], y_sector_truths))
                sentence_truth = _fold_quant(q_ops[0], outer_truths)
            else:
                # Full exact 2D lifting over ALL x-cells (both rational AND irrational algebraic sections!)
                _req(len(fibers) == len(x_cells), 'CAD_FULL_FIBER_COUNT_MISMATCH')
                outer_truths = []
                total_cells = 0
                for (x_kind, x_val), fib_raw in zip(x_cells, fibers):
                    ram.tick()
                    if x_kind == 'rational':
                        fiber_polys_q = [_u_trim([_u_eval(cx, x_val) for cx in f]) for f in atom_polys]
                        y_basis = _pairwise_coprime_sqfree_basis(fiber_polys_q, ram)
                        y_cells = _verify_1d_decomp_Q(y_basis, fib_raw, ram)
                        y_truths = [
                            _eval_matrix(matrix, _eval_signs_1d_Q(fiber_polys_q, yc))
                            for yc in y_cells
                        ]
                        total_cells += len(y_cells)
                        outer_truths.append(_fold_quant(q_ops[1], y_truths))
                    else:
                        pt: RealAlgebraicPoint = x_val
                        fiber_polys_ak = [_ak_trim(pt, f) for f in atom_polys]
                        y_signs_list = _verify_1d_decomp_alg(pt, fiber_polys_ak, fib_raw, ram)
                        y_truths = [_eval_matrix(matrix, sgns) for sgns in y_signs_list]
                        total_cells += len(y_signs_list)
                        outer_truths.append(_fold_quant(q_ops[1], y_truths))
                sentence_truth = _fold_quant(q_ops[0], outer_truths)

        expected_truth = (disp == 'PROVED')
        _req(sentence_truth == expected_truth, 'CAD_CLAIMED_DISPOSITION_CONTRADICTS_CELLS')

        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_CAD_REAL_QE_REPLAYED',
            'mathematical_disposition': disp,
            'sentence_truth_value': sentence_truth,
            'variables': variables,
            'total_cells_verified': total_cells,
            'imported_theorems': imported,
            'imported_theorems_grade': 'I',
            'decomposition_check_grade': 'C',
            'certificate_sha256': cert['sha256'],
            'checker_source_sha256': actual_checker_sha,
            'solver_shared_logic': False,
            'zero_floats': True,
            'scope': 'EXACT_COLLINS_CAD_STURM_REAL_ALGEBRAIC_QE',
        }
    except (CadCheckerError, ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_CAD_CERTIFICATE',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
