"""Untrusted solver for the Quadratic Reciprocity reference extension.

Every certificate emitted by this solver is independently replayed through
`checker.verify()` before returning to the caller.
"""
from __future__ import annotations

from hashlib import sha256
import importlib.util
import json
from math import gcd
from pathlib import Path

TASK = 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_TASK_V1'
CERT = 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_CERT_V1'
RESULT = 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_RESULT_V1'


def _load_local_checker():
    chk_path = Path(__file__).resolve().parent / 'checker.py'
    spec = importlib.util.spec_from_file_location('math_engine_ext.quadratic_reciprocity.checker', str(chk_path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_CHECKER = _load_local_checker()


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _is_prime_64(n: int) -> bool:
    if n < 3 or (n & 1) == 0 or n >= (1 << 64):
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if n in small:
        return True
    for p in small:
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        am = a % n
        if am == 0:
            continue
        x = pow(am, d, n)
        if x == 1 or x == n - 1:
            continue
        comp = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                comp = False
                break
        if comp:
            return False
    return True


def _legendre(a: int, p: int) -> int:
    am = a % p
    if am == 0:
        return 0
    v = pow(am, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def _jacobi_with_steps(a: int, n: int) -> tuple[int, list[dict]]:
    if n <= 0 or (n & 1) == 0:
        raise ValueError('JACOBI_N_MUST_BE_POS_ODD')
    steps = []
    cur_a, cur_n, sign = a, n, 1
    while True:
        nxt_a = cur_a % cur_n
        steps.append({'rule': 'reduce_mod', 'next_a': nxt_a})
        cur_a = nxt_a
        if cur_a == 0:
            val = sign if cur_n == 1 else 0
            steps.append({'rule': 'terminate', 'value': val})
            return val, steps
        if cur_a == 1:
            steps.append({'rule': 'terminate', 'value': sign})
            return sign, steps
        k = 0
        while (cur_a & 1) == 0:
            cur_a >>= 1
            k += 1
        if k > 0:
            if (k & 1) == 1 and (cur_n % 8 in (3, 5)):
                sign = -sign
            steps.append({'rule': 'factor_twos', 'k': k, 'next_a': cur_a, 'sign_after': sign})
            if cur_a == 1:
                steps.append({'rule': 'terminate', 'value': sign})
                return sign, steps
        if (cur_a % 4 == 3) and (cur_n % 4 == 3):
            sign = -sign
        cur_a, cur_n = cur_n, cur_a
        steps.append({'rule': 'reciprocity_flip', 'next_a': cur_a, 'next_n': cur_n, 'sign_after': sign})


def _tonelli_shanks(a: int, p: int) -> int:
    am = a % p
    if am == 0:
        return 0
    if p % 4 == 3:
        return pow(am, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while _legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(am, q, p), pow(am, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return min(r, p - r)


def _seal(op: str, claim: dict, witness: dict) -> dict:
    body = {'schema': CERT, 'op': op, 'claim': claim, 'witness': witness}
    body['sha256'] = _digest(body)
    return body


def solve(task: dict) -> dict:
    try:
        if type(task) is not dict or task.get('schema') != TASK:
            raise ValueError('QR_BAD_TASK_SCHEMA')
        op = task.get('op')

        if op == 'legendre_symbol':
            a, p = task['a'], task['p']
            if type(a) is not int or type(p) is not int or not _is_prime_64(p):
                raise ValueError('LEGENDRE_REQUIRES_ODD_PRIME_P_LT_2_64')
            val = _legendre(a, p)
            cert = _seal(op, {'a': a, 'p': p, 'value': val}, {'p_primality': {'method': 'deterministic_mr_64bit'}})

        elif op == 'jacobi_symbol':
            a, n = task['a'], task['n']
            if type(a) is not int or type(n) is not int or n <= 0 or (n & 1) == 0:
                raise ValueError('JACOBI_REQUIRES_POS_ODD_N')
            val, steps = _jacobi_with_steps(a, n)
            cert = _seal(op, {'a': a, 'n': n, 'value': val}, {'steps': steps})

        elif op == 'reciprocity_law':
            p, q = task['p'], task['q']
            if type(p) is not int or type(q) is not int or p == q or not (_is_prime_64(p) and _is_prime_64(q)):
                raise ValueError('RECIPROCITY_REQUIRES_DISTINCT_ODD_PRIMES_LT_2_64')
            lpq = _legendre(p, q)
            lqp = _legendre(q, p)
            sign = -1 if (((p - 1) // 2) * ((q - 1) // 2)) % 2 == 1 else 1
            cert = _seal(
                op,
                {'p': p, 'q': q, 'legendre_p_q': lpq, 'legendre_q_p': lqp, 'reciprocity_sign': sign},
                {
                    'p_primality': {'method': 'deterministic_mr_64bit'},
                    'q_primality': {'method': 'deterministic_mr_64bit'},
                },
            )

        elif op == 'modular_sqrt':
            a, p = task['a'], task['p']
            if type(a) is not int or type(p) is not int or not _is_prime_64(p):
                raise ValueError('MODSQRT_REQUIRES_ODD_PRIME_P_LT_2_64')
            leg = _legendre(a, p)
            if leg >= 0:
                r = _tonelli_shanks(a, p)
                cert = _seal(
                    op,
                    {'a': a, 'p': p, 'has_sqrt': True},
                    {'p_primality': {'method': 'deterministic_mr_64bit'}, 'root': r},
                )
            else:
                cert = _seal(
                    op,
                    {'a': a, 'p': p, 'has_sqrt': False},
                    {'p_primality': {'method': 'deterministic_mr_64bit'}},
                )
        else:
            raise ValueError(f'QR_UNKNOWN_OP:{op}')

        replay = _CHECKER.verify(cert)
        if not replay.get('replay_accepted'):
            raise ValueError('INTERNAL_REPLAY_REJECTED:' + str(replay.get('reason')))
        return {
            'schema': RESULT,
            'disposition': 'CERTIFIED_QUADRATIC_RECIPROCITY',
            'mathematical_disposition': replay['mathematical_disposition'],
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'checker_module': 'math_engine_ext.quadratic_reciprocity.checker',
            },
        }
    except (ValueError, KeyError, TypeError) as err:
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'proof_authority': {'replay_accepted': False},
        }
