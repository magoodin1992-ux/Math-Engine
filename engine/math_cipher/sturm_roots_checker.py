"""Independent v0 checker for exact Sturm real-root isolation over Q[x].

ZERO imports from sturm_roots_solver.py (strict solver/checker separation).
Replays exact polynomial arithmetic over Q:
  1. Verifies square-free factorization: p(x) = sqfree(x) * gcd_factor(x) and gcd(sqfree, sqfree') = 1.
  2. Verifies the entire Sturm chain via exact Euclidean sign-negated remainder identities.
  3. Verifies exact total root count V(a) - V(b) and every exact rational root p(r) = 0.
  4. Verifies every isolating interval (lo, hi) is strictly ordered, disjoint, inside [a, b],
     satisfies width <= max_width, has V(lo) - V(hi) == 1, and sqfree(lo) * sqfree(hi) < 0.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

CERT = 'MATH_ENGINE_STURM_ROOT_ISOLATION_CERT_V1'
REPLAY = 'MATH_ENGINE_STURM_ROOT_ISOLATION_REPLAY_V1'


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _source_sha256() -> str:
    return sha256(Path(__file__).read_bytes()).hexdigest()


def _q(val) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if (isinstance(val, list) and len(val) == 2
            and isinstance(val[0], int) and not isinstance(val[0], bool)
            and isinstance(val[1], int) and not isinstance(val[1], bool) and val[1] > 0):
        return Fraction(val[0], val[1])
    raise ValueError(f'INVALID_RATIONAL:{val!r}')


def _trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def _poly(raw) -> list[Fraction]:
    if not isinstance(raw, list) or not raw:
        raise ValueError('INVALID_POLY')
    return _trim([_q(c) for c in raw])


def _is_zero(p: list[Fraction]) -> bool:
    return len(p) == 1 and p[0] == 0


def _deg(p: list[Fraction]) -> int:
    return -1 if _is_zero(p) else len(p) - 1


def _add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(n):
        res[i] = (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
    return _trim(res)


def _sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(n):
        res[i] = (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
    return _trim(res)


def _mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    if _is_zero(a) or _is_zero(b):
        return [Fraction(0)]
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            res[i + j] += ca * cb
    return _trim(res)


def _divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    if _is_zero(b):
        raise ValueError('POLY_DIV_BY_ZERO')
    rem = list(a)
    db = _deg(b)
    lb = b[-1]
    if _deg(rem) < db:
        return [Fraction(0)], _trim(rem)
    quot = [Fraction(0)] * (_deg(rem) - db + 1)
    while not _is_zero(rem) and _deg(rem) >= db:
        shift = _deg(rem) - db
        coef = rem[-1] / lb
        quot[shift] = coef
        for i in range(db + 1):
            rem[shift + i] -= coef * b[i]
        rem = _trim(rem)
    return _trim(quot), _trim(rem)


def _gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    x, y = _trim(a), _trim(b)
    while not _is_zero(y):
        _, r = _divmod(x, y)
        x, y = y, r
    if not _is_zero(x):
        lead = x[-1]
        x = [c / lead for c in x]
    return x


def _deriv(p: list[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return _trim([p[i] * i for i in range(1, len(p))])


def _eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def _sign(v: Fraction) -> int:
    return 1 if v > 0 else (-1 if v < 0 else 0)


def _variations(chain: list[list[Fraction]], x: Fraction) -> int:
    signs = []
    for poly in chain:
        s = _sign(_eval(poly, x))
        if s != 0:
            signs.append(s)
    return sum(1 for i in range(len(signs) - 1) if signs[i] * signs[i + 1] < 0)


def _verify_inner(cert: dict) -> dict:
    if not isinstance(cert, dict) or cert.get('schema') != CERT:
        raise ValueError('INVALID_STURM_CERT_SCHEMA')
    expected_sha = cert.get('sha256')
    body = {k: v for k, v in cert.items() if k != 'sha256'}
    if expected_sha != _digest(body):
        raise ValueError('STURM_CERT_SHA256_MISMATCH')
    if cert.get('checker_source_sha256') != _source_sha256():
        raise ValueError('STURM_CHECKER_SHA256_MISMATCH')

    claim = cert.get('claim')
    witness = cert.get('witness')
    if not isinstance(claim, dict) or not isinstance(witness, dict):
        raise ValueError('STURM_MISSING_CLAIM_OR_WITNESS')

    p = _poly(claim['poly'])
    a = _q(claim['interval'][0])
    b = _q(claim['interval'][1])
    if not (a < b):
        raise ValueError('STURM_INVALID_INTERVAL')
    max_width = _q(claim['max_width'])
    if max_width <= 0:
        raise ValueError('STURM_INVALID_MAX_WIDTH')

    sqfree = _poly(witness['sqfree'])
    gcd_fac = _poly(witness['gcd_factor'])
    if _mul(sqfree, gcd_fac) != p:
        raise ValueError('STURM_SQFREE_PRODUCT_MISMATCH')
    g_check = _gcd(sqfree, _deriv(sqfree))
    if _deg(g_check) != 0:
        raise ValueError('STURM_NOT_SQUARE_FREE')

    chain_raw = witness.get('sturm_chain')
    if not isinstance(chain_raw, list) or not chain_raw:
        raise ValueError('STURM_EMPTY_CHAIN')
    chain = [_poly(c) for c in chain_raw]
    if chain[0] != sqfree:
        raise ValueError('STURM_CHAIN_S0_MISMATCH')
    if _deg(sqfree) >= 1:
        if len(chain) < 2 or chain[1] != _deriv(sqfree):
            raise ValueError('STURM_CHAIN_S1_MISMATCH')
        for i in range(1, len(chain) - 1):
            _, rem = _divmod(chain[i - 1], chain[i])
            neg_rem = _trim([-c for c in rem])
            # Allow positive rational scalar scaling of Sturm remainders
            if _is_zero(neg_rem):
                raise ValueError('STURM_PREMATURE_ZERO_REMAINDER')
            scale = chain[i + 1][-1] / neg_rem[-1]
            if scale <= 0 or _trim([c * scale for c in neg_rem]) != chain[i + 1]:
                raise ValueError(f'STURM_CHAIN_STEP_MISMATCH:{i}')
        _, final_rem = _divmod(chain[-2], chain[-1])
        if not _is_zero(final_rem) or _deg(chain[-1]) != 0:
            raise ValueError('STURM_CHAIN_INCOMPLETE')

    # Verify endpoints are not roots (or explicitly accounted)
    exact_roots_raw = claim.get('exact_roots', [])
    intervals_raw = claim.get('isolating_intervals', [])
    if not isinstance(exact_roots_raw, list) or not isinstance(intervals_raw, list):
        raise ValueError('STURM_BAD_ROOT_LISTS')

    exact_roots = [_q(r) for r in exact_roots_raw]
    for r in exact_roots:
        if not (a <= r <= b):
            raise ValueError('STURM_EXACT_ROOT_OUT_OF_RANGE')
        if _eval(sqfree, r) != 0:
            raise ValueError('STURM_EXACT_ROOT_NONZERO')
    if len(set(exact_roots)) != len(exact_roots) or exact_roots != sorted(exact_roots):
        raise ValueError('STURM_EXACT_ROOTS_NOT_STRICTLY_SORTED')

    # Check boundary endpoint roots are explicitly listed in exact_roots
    end_a_root = 1 if _eval(sqfree, a) == 0 else 0
    end_b_root = 1 if _eval(sqfree, b) == 0 else 0
    if end_a_root and a not in exact_roots:
        raise ValueError('STURM_MISSING_LEFT_ENDPOINT_ROOT')
    if end_b_root and b not in exact_roots:
        raise ValueError('STURM_MISSING_RIGHT_ENDPOINT_ROOT')

    # Sturm theorem counts roots in (a, b] when neither endpoint is a root;
    # if a or b is a root, count on deflated polynomial sqfree / ((x-a)?*(x-b)?)
    deflated = sqfree
    if end_a_root:
        deflated, r_a = _divmod(deflated, [-a, Fraction(1)])
        if not _is_zero(r_a):
            raise ValueError('STURM_DEFLATE_A_FAILED')
    if end_b_root:
        deflated, r_b = _divmod(deflated, [-b, Fraction(1)])
        if not _is_zero(r_b):
            raise ValueError('STURM_DEFLATE_B_FAILED')

    # Build independent Sturm chain on deflated for exact interior count
    def _build_chain(f0: list[Fraction]) -> list[list[Fraction]]:
        if _deg(f0) <= 0:
            return [f0]
        seq = [f0, _deriv(f0)]
        while _deg(seq[-1]) > 0:
            _, r = _divmod(seq[-2], seq[-1])
            if _is_zero(r):
                break
            seq.append(_trim([-c for c in r]))
        return seq

    int_chain = _build_chain(deflated)
    expected_total = (_variations(int_chain, a) - _variations(int_chain, b)) + end_a_root + end_b_root
    if claim.get('total_real_roots') != expected_total:
        raise ValueError(f'STURM_ROOT_COUNT_MISMATCH:{claim.get("total_real_roots")}!={expected_total}')

    # Verify every isolating interval strictly contains 1 irrational/non-exact root
    prev_hi: Fraction | None = None
    for iv in intervals_raw:
        if not isinstance(iv, list) or len(iv) != 2:
            raise ValueError('STURM_BAD_INTERVAL_ENTRY')
        lo, hi = _q(iv[0]), _q(iv[1])
        if not (a <= lo < hi <= b):
            raise ValueError('STURM_INTERVAL_OUT_OF_BOUNDS')
        if hi - lo > max_width:
            raise ValueError('STURM_INTERVAL_EXCEEDS_MAX_WIDTH')
        if prev_hi is not None and lo < prev_hi:
            raise ValueError('STURM_INTERVALS_OVERLAP_OR_UNSORTED')
        prev_hi = hi
        v_lo = _eval(sqfree, lo)
        v_hi = _eval(sqfree, hi)
        if v_lo == 0 or v_hi == 0 or _sign(v_lo) * _sign(v_hi) >= 0:
            raise ValueError('STURM_INTERVAL_NO_SIGN_CHANGE')
        if _variations(chain, lo) - _variations(chain, hi) != 1:
            raise ValueError('STURM_INTERVAL_NOT_UNIQUE_ROOT')
        for r in exact_roots:
            if lo <= r <= hi:
                raise ValueError('STURM_EXACT_ROOT_COLLIDES_WITH_INTERVAL')

    if len(exact_roots) + len(intervals_raw) != expected_total:
        raise ValueError('STURM_MISSING_ISOLATED_ROOTS')

    return {
        'schema': REPLAY,
        'disposition': 'CERTIFIED_STURM_ROOT_ISOLATION_REPLAYED',
        'mathematical_disposition': 'PROVED',
        'certificate_sha256': expected_sha,
        'checker_source_sha256': _source_sha256(),
        'total_real_roots': expected_total,
        'exact_root_count': len(exact_roots),
        'isolated_interval_count': len(intervals_raw),
        'solver_shared_logic': False,
        'zero_floats': True,
        'replay_accepted': True,
        'scope': 'EXACT_STURM_REAL_ROOT_ISOLATION_OVER_Q',
    }


def verify(cert: dict) -> dict:
    try:
        return _verify_inner(cert)
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_STURM_CERT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'replay_accepted': False,
        }
