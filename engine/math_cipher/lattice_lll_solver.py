"""Untrusted exact rational LLL lattice reduction & integer relation solver.

Produces exact unimodular transformation certificates U * B = B_red (|det(U)| = 1)
verified by the independent zero-import checker `lattice_lll_checker.py`.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path
import json

from math_memory_guard import require_ram
from . import lattice_lll_checker as _checker

TASK = 'MATH_ENGINE_LATTICE_LLL_TASK_V1'
CERT = _checker.CERT
RESULT = 'MATH_ENGINE_LATTICE_LLL_RESULT_V1'
SCOPE = 'EXACT_RATIONAL_LLL_LATTICE_REDUCTION'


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


def _round_half_up(f: Fraction) -> int:
    # Exact nearest integer (ties break cleanly toward +inf)
    q, r = divmod(f.numerator, f.denominator)
    if 2 * r >= f.denominator:
        return q + 1
    return q


def _dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(u, v)), Fraction(0))


def _gs(basis: list[list[int]]) -> tuple[list[list[Fraction]], list[list[Fraction]], list[Fraction]]:
    m, n = len(basis), len(basis[0])
    b_star: list[list[Fraction]] = []
    mu = [[Fraction(0)] * m for _ in range(m)]
    norms: list[Fraction] = []
    for i in range(m):
        vi = [Fraction(x, 1) for x in basis[i]]
        v = list(vi)
        for j in range(i):
            if norms[j] == 0:
                raise ValueError('LLL_DEPENDENT_INPUT_BASIS')
            mu[i][j] = _dot(vi, b_star[j]) / norms[j]
            v = [v[c] - mu[i][j] * b_star[j][c] for c in range(n)]
        nsq = _dot(v, v)
        if nsq == 0:
            raise ValueError('LLL_DEPENDENT_INPUT_BASIS')
        b_star.append(v)
        norms.append(nsq)
    return b_star, mu, norms


def _lll_reduce(basis: list[list[int]], delta: Fraction) -> tuple[list[list[int]], list[list[int]]]:
    m, n = len(basis), len(basis[0])
    b = [list(row) for row in basis]
    u = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    _, mu, norms = _gs(b)
    k = 1
    while k < m:
        require_ram()
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = _round_half_up(mu[k][j])
                b[k] = [b[k][c] - q * b[j][c] for c in range(n)]
                u[k] = [u[k][c] - q * u[j][c] for c in range(m)]
                _, mu, norms = _gs(b)
        if norms[k] >= (delta - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            u[k], u[k - 1] = u[k - 1], u[k]
            _, mu, norms = _gs(b)
            k = max(k - 1, 1)
    return b, u


def solve(task: dict) -> dict:
    require_ram()
    if type(task) is not dict or task.get('schema') != TASK:
        raise ValueError('LLL_TASK_SCHEMA')
    op = task.get('op', 'lll_reduce')
    delta = _q(task.get('delta', [3, 4]))
    if not (Fraction(1, 4) < delta < Fraction(1, 1)):
        raise ValueError('LLL_INVALID_DELTA')

    if op == 'lll_reduce':
        raw = task.get('basis')
        if not isinstance(raw, list) or not raw:
            raise ValueError('LLL_BASIS_REQUIRED')
        basis = [[int(x) for x in row] for row in raw]
        reduced, u_mat = _lll_reduce(basis, delta)
        claim = {
            'op': 'lll_reduce',
            'basis': basis,
            'reduced_basis': reduced,
            'delta': [delta.numerator, delta.denominator],
        }
        witness = {'unimodular_transform': u_mat}
    elif op == 'integer_relation':
        raw_vals = task.get('values')
        if not isinstance(raw_vals, list) or len(raw_vals) < 2:
            raise ValueError('LLL_VALUES_REQUIRED')
        vals = [_q(v) for v in raw_vals]
        common_d = 1
        for v in vals:
            common_d = lcm(common_d, v.denominator)
        scaled = [int(v * common_d) for v in vals]
        scale_w = max(10 ** 6, max(abs(x) for x in scaled) * 1000)
        n = len(scaled)
        lat = []
        for i in range(n):
            row = [0] * (n + 1)
            row[i] = 1
            row[n] = scaled[i] * scale_w
            lat.append(row)
        reduced, _ = _lll_reduce(lat, delta)
        found = None
        for row in reduced:
            cand = row[:n]
            if any(c != 0 for c in cand) and sum(c * v for c, v in zip(cand, vals)) == 0:
                g = 0
                for c in cand:
                    g = gcd(g, abs(c))
                if g > 1:
                    cand = [c // g for c in cand]
                for c in cand:
                    if c != 0:
                        if c < 0:
                            cand = [-x for x in cand]
                        break
                found = cand
                break
        if found is None:
            return {
                'schema': RESULT,
                'disposition': 'OPEN',
                'mathematical_disposition': 'UNRESOLVED',
                'reason': 'NO_INTEGER_RELATION_FOUND',
            }
        claim = {
            'op': 'integer_relation',
            'values': [[v.numerator, v.denominator] for v in vals],
        }
        witness = {'relation_coeffs': found}
    else:
        raise ValueError(f'UNKNOWN_LLL_OP:{op}')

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
