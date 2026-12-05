"""Independent v0 checker for exact rational LLL lattice reduction & integer relations.

ZERO imports from lattice_lll_solver.py (strict solver/checker separation).
Independently replays:
  1. Exact integer matrix multiplication U * B == B_reduced.
  2. Exact Bareiss integer determinant |det(U)| == 1 (unimodularity -> identical lattice).
  3. Exact rational Gram-Schmidt orthogonalization over Q.
  4. Size-reduction condition |mu_{i,j}| <= 1/2 for all j < i.
  5. Lovasz condition ||b*_k||^2 >= (delta - mu_{k,k-1}^2) * ||b*_{k-1}||^2.
  6. For `integer_relation`: exact c != 0 and sum(c_i * target_i) == 0 over Q.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

CERT = 'MATH_ENGINE_LATTICE_LLL_CERT_V1'
REPLAY = 'MATH_ENGINE_LATTICE_LLL_REPLAY_V1'


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _source_sha256() -> str:
    return sha256(Path(__file__).read_bytes()).hexdigest()


def _int_mat(raw, name: str) -> list[list[int]]:
    if not isinstance(raw, list) or not raw:
        raise ValueError(f'INVALID_INT_MATRIX:{name}')
    cols = None
    out = []
    for row in raw:
        if not isinstance(row, list) or not row:
            raise ValueError(f'INVALID_INT_ROW:{name}')
        if cols is None:
            cols = len(row)
        elif len(row) != cols:
            raise ValueError(f'RAGGED_MATRIX:{name}')
        r_ints = []
        for x in row:
            if not isinstance(x, int) or isinstance(x, bool):
                raise ValueError(f'NON_INTEGER_ENTRY:{name}')
            r_ints.append(x)
        out.append(r_ints)
    return out


def _q(val) -> Fraction:
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    if (isinstance(val, list) and len(val) == 2
            and isinstance(val[0], int) and not isinstance(val[0], bool)
            and isinstance(val[1], int) and not isinstance(val[1], bool) and val[1] > 0):
        return Fraction(val[0], val[1])
    raise ValueError(f'INVALID_RATIONAL:{val!r}')


def _mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    m, k, n = len(a), len(a[0]), len(b[0])
    if len(b) != k:
        raise ValueError('MAT_MUL_SHAPE_MISMATCH')
    return [[sum(a[i][t] * b[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def _bareiss_det(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0 or len(mat[0]) != n:
        raise ValueError('NON_SQUARE_UNIMODULAR')
    a = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n):
        if a[k][k] == 0:
            swap = None
            for r in range(k + 1, n):
                if a[r][k] != 0:
                    swap = r
                    break
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * pivot - a[i][k] * a[k][j]) // prev_pivot
            a[i][k] = 0
        prev_pivot = pivot
    return sign * a[n - 1][n - 1]


def _dot(u: list[Fraction], v: list[Fraction]) -> Fraction:
    return sum((x * y for x, y in zip(u, v)), Fraction(0))


def _gram_schmidt(basis: list[list[int]]) -> tuple[list[list[Fraction]], list[list[Fraction]], list[Fraction]]:
    m = len(basis)
    n = len(basis[0])
    b_star: list[list[Fraction]] = []
    mu = [[Fraction(0)] * m for _ in range(m)]
    norms: list[Fraction] = []
    for i in range(m):
        v = [Fraction(x, 1) for x in basis[i]]
        for j in range(i):
            if norms[j] == 0:
                raise ValueError('LLL_LINEARLY_DEPENDENT_BASIS')
            mu[i][j] = _dot([Fraction(x, 1) for x in basis[i]], b_star[j]) / norms[j]
            v = [v[c] - mu[i][j] * b_star[j][c] for c in range(n)]
        norm_sq = _dot(v, v)
        if norm_sq == 0:
            raise ValueError('LLL_ZERO_ORTHOGONAL_VECTOR')
        b_star.append(v)
        norms.append(norm_sq)
    return b_star, mu, norms


def _verify_inner(cert: dict) -> dict:
    if not isinstance(cert, dict) or cert.get('schema') != CERT:
        raise ValueError('INVALID_LLL_CERT_SCHEMA')
    expected_sha = cert.get('sha256')
    body = {k: v for k, v in cert.items() if k != 'sha256'}
    if expected_sha != _digest(body):
        raise ValueError('LLL_CERT_SHA256_MISMATCH')
    if cert.get('checker_source_sha256') != _source_sha256():
        raise ValueError('LLL_CHECKER_SHA256_MISMATCH')

    claim = cert.get('claim')
    witness = cert.get('witness')
    if not isinstance(claim, dict) or not isinstance(witness, dict):
        raise ValueError('LLL_MISSING_CLAIM_OR_WITNESS')

    op = claim.get('op', 'lll_reduce')
    if op == 'lll_reduce':
        b_orig = _int_mat(claim['basis'], 'basis')
        b_red = _int_mat(claim['reduced_basis'], 'reduced_basis')
        u_mat = _int_mat(witness['unimodular_transform'], 'unimodular_transform')
        delta = _q(claim['delta'])
        if not (Fraction(1, 4) < delta < Fraction(1, 1)):
            raise ValueError('LLL_INVALID_DELTA')
        if len(u_mat) != len(b_orig) or len(u_mat[0]) != len(b_orig):
            raise ValueError('LLL_TRANSFORM_SHAPE_MISMATCH')
        if abs(_bareiss_det(u_mat)) != 1:
            raise ValueError('LLL_TRANSFORM_NOT_UNIMODULAR')
        if _mat_mul(u_mat, b_orig) != b_red:
            raise ValueError('LLL_PRODUCT_MISMATCH')
        _, mu, norms = _gram_schmidt(b_red)
        m = len(b_red)
        for i in range(m):
            for j in range(i):
                if abs(mu[i][j]) > Fraction(1, 2):
                    raise ValueError(f'LLL_SIZE_REDUCTION_VIOLATED:{i},{j}')
        for k in range(1, m):
            lhs = norms[k]
            rhs = (delta - mu[k][k - 1] ** 2) * norms[k - 1]
            if lhs < rhs:
                raise ValueError(f'LLL_LOVASZ_VIOLATED:{k}')
        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_LATTICE_LLL_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': expected_sha,
            'checker_source_sha256': _source_sha256(),
            'rank': m,
            'dimension': len(b_red[0]),
            'det_u': _bareiss_det(u_mat),
            'solver_shared_logic': False,
            'zero_floats': True,
            'replay_accepted': True,
            'scope': 'EXACT_RATIONAL_LLL_LATTICE_REDUCTION',
        }
    if op == 'integer_relation':
        targets = [_q(v) for v in claim['values']]
        coeffs = witness.get('relation_coeffs')
        if not isinstance(coeffs, list) or len(coeffs) != len(targets):
            raise ValueError('LLL_RELATION_LENGTH_MISMATCH')
        if any(not isinstance(c, int) or isinstance(c, bool) for c in coeffs):
            raise ValueError('LLL_RELATION_NON_INTEGER')
        if all(c == 0 for c in coeffs):
            raise ValueError('LLL_TRIVIAL_ZERO_RELATION')
        total = sum((c * v for c, v in zip(coeffs, targets)), Fraction(0))
        if total != 0:
            raise ValueError('LLL_RELATION_NONZERO_SUM')
        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_INTEGER_RELATION_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': expected_sha,
            'checker_source_sha256': _source_sha256(),
            'dimension': len(targets),
            'solver_shared_logic': False,
            'zero_floats': True,
            'replay_accepted': True,
            'scope': 'EXACT_INTEGER_RELATION_OVER_Q',
        }
    raise ValueError(f'UNKNOWN_LLL_OP:{op}')


def verify(cert: dict) -> dict:
    try:
        return _verify_inner(cert)
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_LLL_CERT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'replay_accepted': False,
        }
