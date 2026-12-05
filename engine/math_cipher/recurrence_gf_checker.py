"""Independent v0 checker for exact linear recurrences & rational generating functions over Q.

ZERO imports from recurrence_gf_solver.py (strict solver/checker separation).
Independently replays:
  1. Rational generating function identity Q(x) * A(x) == P(x) mod x^(check_order) where
     Q(x) = 1 - sum_{j=1}^k c_j x^j.
  2. Exact binary-squaring companion matrix witness chain M_{j+1} = M_j * M_j.
  3. Exact binary-composition matrix power product M^(target_n) and state extraction a_{target_n}.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

CERT = 'MATH_ENGINE_RECURRENCE_GF_CERT_V1'
REPLAY = 'MATH_ENGINE_RECURRENCE_GF_REPLAY_V1'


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


def _q_mat(raw) -> list[list[Fraction]]:
    if not isinstance(raw, list) or not raw:
        raise ValueError('INVALID_Q_MAT')
    n = len(raw)
    out = []
    for row in raw:
        if not isinstance(row, list) or len(row) != n:
            raise ValueError('NON_SQUARE_Q_MAT')
        out.append([_q(x) for x in row])
    return out


def _mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    return [[sum((a[i][t] * b[t][j] for t in range(n)), Fraction(0)) for j in range(n)] for i in range(n)]


def _mat_vec(a: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    n = len(a)
    return [sum((a[i][j] * v[j] for j in range(n)), Fraction(0)) for i in range(n)]


def _identity(n: int) -> list[list[Fraction]]:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def _companion(coeffs: list[Fraction]) -> list[list[Fraction]]:
    k = len(coeffs)
    m = [[Fraction(0)] * k for _ in range(k)]
    # State vector s_t = [a_{t+k-1}, a_{t+k-2}, ..., a_t]^T
    m[0] = list(coeffs)
    for i in range(1, k):
        m[i][i - 1] = Fraction(1)
    return m


def _verify_inner(cert: dict) -> dict:
    if not isinstance(cert, dict) or cert.get('schema') != CERT:
        raise ValueError('INVALID_RECURRENCE_CERT_SCHEMA')
    expected_sha = cert.get('sha256')
    body = {k: v for k, v in cert.items() if k != 'sha256'}
    if expected_sha != _digest(body):
        raise ValueError('RECURRENCE_CERT_SHA256_MISMATCH')
    if cert.get('checker_source_sha256') != _source_sha256():
        raise ValueError('RECURRENCE_CHECKER_SHA256_MISMATCH')

    claim = cert.get('claim')
    witness = cert.get('witness')
    if not isinstance(claim, dict) or not isinstance(witness, dict):
        raise ValueError('RECURRENCE_MISSING_CLAIM_OR_WITNESS')

    coeffs = [_q(c) for c in claim['coeffs']]
    initial = [_q(a) for a in claim['initial']]
    k = len(coeffs)
    if k < 1 or len(initial) != k:
        raise ValueError('RECURRENCE_ORDER_MISMATCH')

    target_n = claim.get('target_n')
    if not isinstance(target_n, int) or isinstance(target_n, bool) or target_n < 0:
        raise ValueError('RECURRENCE_INVALID_TARGET_N')
    claimed_val = _q(claim['a_target_n'])

    # 1. Independently verify generating function P(x)/Q(x)
    gf_num = [_q(c) for c in claim['gf_num']]
    gf_den = [_q(c) for c in claim['gf_den']]
    expected_den = [Fraction(1)] + [-c for c in coeffs]
    if gf_den != expected_den:
        raise ValueError('RECURRENCE_GF_DEN_MISMATCH')
    if len(gf_num) > k:
        raise ValueError('RECURRENCE_GF_NUM_DEGREE_TOO_HIGH')
    # Check Q(x) * A(x) == P(x) mod x^(k + 6)
    check_terms = list(initial)
    for _ in range(6):
        nxt = sum((coeffs[j] * check_terms[-1 - j] for j in range(k)), Fraction(0))
        check_terms.append(nxt)
    for deg_i in range(len(check_terms)):
        conv = Fraction(0)
        for j in range(min(deg_i + 1, len(gf_den))):
            conv += gf_den[j] * check_terms[deg_i - j]
        p_i = gf_num[deg_i] if deg_i < len(gf_num) else Fraction(0)
        if conv != p_i:
            raise ValueError(f'RECURRENCE_GF_CONVOLUTION_MISMATCH:{deg_i}')

    # 2. Verify exact target_n via companion matrix binary-squaring trace
    if target_n < k:
        if claimed_val != initial[target_n]:
            raise ValueError('RECURRENCE_INITIAL_VALUE_MISMATCH')
    else:
        steps = target_n - (k - 1)
        m0 = _companion(coeffs)
        sq_chain = witness.get('squaring_chain')
        if not isinstance(sq_chain, list) or not sq_chain:
            raise ValueError('RECURRENCE_MISSING_SQUARING_CHAIN')
        mats = [_q_mat(entry) for entry in sq_chain]
        if mats[0] != m0:
            raise ValueError('RECURRENCE_COMPANION_M0_MISMATCH')
        for idx in range(1, len(mats)):
            if _mat_mul(mats[idx - 1], mats[idx - 1]) != mats[idx]:
                raise ValueError(f'RECURRENCE_SQUARING_STEP_MISMATCH:{idx}')
        if (1 << len(mats)) <= steps:
            raise ValueError('RECURRENCE_SQUARING_CHAIN_TOO_SHORT')
        acc = _identity(k)
        bit = 0
        rem = steps
        while rem > 0:
            if rem & 1:
                acc = _mat_mul(mats[bit], acc)
            rem >>= 1
            bit += 1
        s0 = list(reversed(initial))
        s_target = _mat_vec(acc, s0)
        if s_target[0] != claimed_val:
            raise ValueError('RECURRENCE_TARGET_VALUE_MISMATCH')

    return {
        'schema': REPLAY,
        'disposition': 'CERTIFIED_RECURRENCE_GF_REPLAYED',
        'mathematical_disposition': 'PROVED',
        'certificate_sha256': expected_sha,
        'checker_source_sha256': _source_sha256(),
        'order': k,
        'target_n': target_n,
        'solver_shared_logic': False,
        'zero_floats': True,
        'replay_accepted': True,
        'scope': 'EXACT_LINEAR_RECURRENCE_AND_RATIONAL_GF_OVER_Q',
    }


def verify(cert: dict) -> dict:
    try:
        return _verify_inner(cert)
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_RECURRENCE_CERT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'replay_accepted': False,
        }
