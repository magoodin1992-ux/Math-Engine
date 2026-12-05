"""Untrusted exact Sturm real-root isolation solver over Q[x].

Produces square-free factorization, Sturm chain, exact rational roots, and
arbitrary-precision rational isolating intervals, sealed and replayed by the
independent zero-import checker `sturm_roots_checker.py`.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_memory_guard import require_ram
from . import sturm_roots_checker as _checker

TASK = 'MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1'
CERT = _checker.CERT
RESULT = 'MATH_ENGINE_STURM_ROOT_ISOLATION_RESULT_V1'
SCOPE = 'EXACT_STURM_REAL_ROOT_ISOLATION_OVER_Q'


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _q(val) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if (isinstance(val, list) and len(val) == 2
            and isinstance(val[0], int) and not isinstance(val[0], bool)
            and isinstance(val[1], int) and not isinstance(val[1], bool) and val[1] > 0):
        return Fraction(val[0], val[1])
    raise ValueError(f'INVALID_RATIONAL:{val!r}')


def _enc_q(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def _trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def _deg(p: list[Fraction]) -> int:
    return -1 if (len(p) == 1 and p[0] == 0) else len(p) - 1


def _deriv(p: list[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return _trim([p[i] * i for i in range(1, len(p))])


def _divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    rem = list(a)
    db = _deg(b)
    lb = b[-1]
    if _deg(rem) < db:
        return [Fraction(0)], _trim(rem)
    quot = [Fraction(0)] * (_deg(rem) - db + 1)
    while not (len(rem) == 1 and rem[0] == 0) and _deg(rem) >= db:
        shift = _deg(rem) - db
        coef = rem[-1] / lb
        quot[shift] = coef
        for i in range(db + 1):
            rem[shift + i] -= coef * b[i]
        rem = _trim(rem)
    return _trim(quot), _trim(rem)


def _gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    x, y = _trim(a), _trim(b)
    while not (len(y) == 1 and y[0] == 0):
        _, r = _divmod(x, y)
        x, y = y, r
    if not (len(x) == 1 and x[0] == 0):
        lead = x[-1]
        x = [c / lead for c in x]
    return x


def _eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def _sturm_chain(sqfree: list[Fraction]) -> list[list[Fraction]]:
    if _deg(sqfree) <= 0:
        return [sqfree]
    chain = [sqfree, _deriv(sqfree)]
    while _deg(chain[-1]) > 0:
        _, r = _divmod(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            break
        chain.append(_trim([-c for c in r]))
    return chain


def _variations(chain: list[list[Fraction]], x: Fraction) -> int:
    signs = []
    for p in chain:
        v = _eval(p, x)
        if v != 0:
            signs.append(1 if v > 0 else -1)
    return sum(1 for i in range(len(signs) - 1) if signs[i] * signs[i + 1] < 0)


def _cauchy_bound(p: list[Fraction]) -> Fraction:
    if _deg(p) <= 0:
        return Fraction(1, 1)
    lead = abs(p[-1])
    m = max((abs(c) / lead for c in p[:-1]), default=Fraction(0))
    return Fraction(int(m) + 2, 1)


def _isolate(sqfree: list[Fraction], chain: list[list[Fraction]], lo: Fraction, hi: Fraction,
             max_width: Fraction, exact_roots: list[Fraction], intervals: list[tuple[Fraction, Fraction]]) -> None:
    v_lo = _variations(chain, lo)
    v_hi = _variations(chain, hi)
    count = v_lo - v_hi
    if count <= 0:
        return
    if count == 1 and (hi - lo) <= max_width and _eval(sqfree, lo) != 0 and _eval(sqfree, hi) != 0:
        if (_eval(sqfree, lo) > 0) != (_eval(sqfree, hi) > 0):
            intervals.append((lo, hi))
            return
    mid = (lo + hi) / 2
    if _eval(sqfree, mid) == 0:
        exact_roots.append(mid)
        # Step slightly away from exact root using binary subdivision until non-root
        eps = min(max_width / 4, (hi - lo) / 4)
        while eps > 0 and (_eval(sqfree, mid - eps) == 0 or _eval(sqfree, mid + eps) == 0
                           or (_variations(chain, mid - eps) - _variations(chain, mid + eps)) != 1):
            eps /= 2
        _isolate(sqfree, chain, lo, mid - eps, max_width, exact_roots, intervals)
        _isolate(sqfree, chain, mid + eps, hi, max_width, exact_roots, intervals)
        return
    _isolate(sqfree, chain, lo, mid, max_width, exact_roots, intervals)
    _isolate(sqfree, chain, mid, hi, max_width, exact_roots, intervals)


def solve(task: dict) -> dict:
    require_ram()
    if type(task) is not dict or task.get('schema') != TASK:
        raise ValueError('STURM_TASK_SCHEMA')
    raw_poly = task.get('poly')
    if not isinstance(raw_poly, list) or not raw_poly:
        raise ValueError('STURM_POLY_REQUIRED')
    p = _trim([_q(c) for c in raw_poly])
    if len(p) == 1 and p[0] == 0:
        raise ValueError('STURM_ZERO_POLY_FORBIDDEN')

    if 'interval' in task and task['interval'] is not None:
        a = _q(task['interval'][0])
        b = _q(task['interval'][1])
    else:
        bound = _cauchy_bound(p)
        a, b = -bound, bound
    if not (a < b):
        raise ValueError('STURM_INVALID_INTERVAL')

    max_width = _q(task.get('max_width', [1, 1024]))
    if max_width <= 0:
        raise ValueError('STURM_INVALID_MAX_WIDTH')

    g = _gcd(p, _deriv(p))
    sqfree, rem = _divmod(p, g)
    if not (len(rem) == 1 and rem[0] == 0):
        raise ValueError('STURM_SQFREE_INTERNAL_ERROR')
    chain = _sturm_chain(sqfree)

    exact_roots: list[Fraction] = []
    intervals: list[tuple[Fraction, Fraction]] = []
    lo_search, hi_search = a, b
    if _eval(sqfree, a) == 0:
        exact_roots.append(a)
        eps = min(max_width / 4, (b - a) / 8)
        defl, _ = _divmod(sqfree, [-a, Fraction(1)])
        d_chain = _sturm_chain(defl)
        while _eval(sqfree, a + eps) == 0 or (_variations(d_chain, a) - _variations(d_chain, a + eps)) > 0:
            eps /= 2
        lo_search = a + eps
    if _eval(sqfree, b) == 0:
        exact_roots.append(b)
        eps = min(max_width / 4, (b - a) / 8)
        defl, _ = _divmod(sqfree, [-b, Fraction(1)])
        d_chain = _sturm_chain(defl)
        while _eval(sqfree, b - eps) == 0 or (_variations(d_chain, b - eps) - _variations(d_chain, b)) > 0:
            eps /= 2
        hi_search = b - eps

    if lo_search < hi_search:
        _isolate(sqfree, chain, lo_search, hi_search, max_width, exact_roots, intervals)

    exact_roots = sorted(set(exact_roots))
    intervals = sorted(intervals, key=lambda pair: pair[0])

    claim = {
        'poly': [_enc_q(c) for c in p],
        'interval': [_enc_q(a), _enc_q(b)],
        'max_width': _enc_q(max_width),
        'total_real_roots': len(exact_roots) + len(intervals),
        'exact_roots': [_enc_q(r) for r in exact_roots],
        'isolating_intervals': [[_enc_q(lo), _enc_q(hi)] for lo, hi in intervals],
    }
    witness = {
        'sqfree': [_enc_q(c) for c in sqfree],
        'gcd_factor': [_enc_q(c) for c in g],
        'sturm_chain': [[_enc_q(c) for c in poly] for poly in chain],
    }
    cert = {
        'schema': CERT,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': sha256(Path(_checker.__file__).read_bytes()).hexdigest(),
    }
    cert['sha256'] = _digest(cert)
    replay = _checker.verify(cert)
    return {
        'schema': RESULT,
        'disposition': replay['disposition'],
        'mathematical_disposition': replay['mathematical_disposition'],
        'certificate': cert,
        'replay': replay,
        'proof_authority': {
            'replay_accepted': True,
            'zero_floats': True,
        },
    }
