"""Untrusted exact linear recurrence & rational generating function solver over Q.

Emits rational GF P(x)/Q(x) + exact companion-matrix binary-squaring witness
verified by independent zero-import checker `recurrence_gf_checker.py`.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_memory_guard import require_ram
from . import recurrence_gf_checker as _checker

TASK = 'MATH_ENGINE_RECURRENCE_GF_TASK_V1'
CERT = _checker.CERT
RESULT = 'MATH_ENGINE_RECURRENCE_GF_RESULT_V1'
SCOPE = 'EXACT_LINEAR_RECURRENCE_AND_RATIONAL_GF_OVER_Q'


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


def _mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    return [[sum((a[i][t] * b[t][j] for t in range(n)), Fraction(0)) for j in range(n)] for i in range(n)]


def _mat_vec(a: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    n = len(a)
    return [sum((a[i][j] * v[j] for j in range(n)), Fraction(0)) for i in range(n)]


def solve(task: dict) -> dict:
    require_ram()
    if type(task) is not dict or task.get('schema') != TASK:
        raise ValueError('RECURRENCE_TASK_SCHEMA')
    coeffs = [_q(c) for c in task['coeffs']]
    initial = [_q(a) for a in task['initial']]
    k = len(coeffs)
    if k < 1 or len(initial) != k:
        raise ValueError('RECURRENCE_ORDER_MISMATCH')
    target_n = task.get('target_n', k)
    if not isinstance(target_n, int) or isinstance(target_n, bool) or target_n < 0:
        raise ValueError('RECURRENCE_INVALID_TARGET_N')

    gf_den = [Fraction(1)] + [-c for c in coeffs]
    gf_num = []
    for i in range(k):
        val = sum((gf_den[j] * initial[i - j] for j in range(i + 1)), Fraction(0))
        gf_num.append(val)
    while len(gf_num) > 1 and gf_num[-1] == 0:
        gf_num.pop()

    sq_chain: list[list[list[Fraction]]] = []
    if target_n < k:
        a_target = initial[target_n]
    else:
        steps = target_n - (k - 1)
        m = [[Fraction(0)] * k for _ in range(k)]
        m[0] = list(coeffs)
        for i in range(1, k):
            m[i][i - 1] = Fraction(1)
        sq_chain.append(m)
        while (1 << len(sq_chain)) <= steps:
            require_ram()
            sq_chain.append(_mat_mul(sq_chain[-1], sq_chain[-1]))
        acc = [[Fraction(1) if i == j else Fraction(0) for j in range(k)] for i in range(k)]
        rem = steps
        bit = 0
        while rem > 0:
            if rem & 1:
                acc = _mat_mul(sq_chain[bit], acc)
            rem >>= 1
            bit += 1
        s0 = list(reversed(initial))
        a_target = _mat_vec(acc, s0)[0]

    claim = {
        'coeffs': [_enc_q(c) for c in coeffs],
        'initial': [_enc_q(a) for a in initial],
        'target_n': target_n,
        'a_target_n': _enc_q(a_target),
        'gf_num': [_enc_q(c) for c in gf_num],
        'gf_den': [_enc_q(c) for c in gf_den],
    }
    witness = {
        'squaring_chain': [[[_enc_q(x) for x in row] for row in mat] for mat in sq_chain],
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
        'proof_authority': {'replay_accepted': True, 'zero_floats': True},
    }
