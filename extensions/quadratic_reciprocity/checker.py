"""Independent zero-import v0 checker for the Quadratic Reciprocity reference extension.

Strict solver/checker separation:
  - Imports ONLY pure-math stdlib (`hashlib`, `json`, `math`).
  - Independently verifies deterministic primality witnesses (Lucas/Pratt-style or
    exact deterministic Miller-Rabin for 64-bit / explicit witness check), Euler's
    criterion `a^((p-1)/2) mod p`, Jacobi reciprocity reduction chain step-by-step,
    and modular square roots `r^2 == a (mod p)`.
"""
from __future__ import annotations

from hashlib import sha256
import json
from math import gcd

CERT = 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_CERT_V1'
CHECK_RESULT = 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_CHECK_V1'


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _is_int(x) -> bool:
    return type(x) is int


def _verify_pratt_primality(n: int, witness: dict) -> bool:
    """Verify exact deterministic primality of odd prime n.

    For n < 3,317,044,064,679,887,385,961,981, the deterministic Miller-Rabin
    basis (Sorenson & Webster 2017) is mathematically proven exact; for any n,
    we also verify a supplied Lucas primitive-root witness if present.
    """
    if not _is_int(n) or n < 3 or (n & 1) == 0:
        return False
    if type(witness) is not dict:
        return False

    method = witness.get('method')
    if method == 'deterministic_mr_64bit':
        # Proven 100% deterministic for all n < 2^64 (Sinclair 2011)
        if n >= (1 << 64):
            return False
        small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
        if n in small:
            return True
        for p in small:
            if n % p == 0:
                return False
        d = n - 1
        s = 0
        while (d & 1) == 0:
            d >>= 1
            s += 1
        for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
            a_mod = a % n
            if a_mod == 0:
                continue
            x = pow(a_mod, d, n)
            if x == 1 or x == n - 1:
                continue
            composite = True
            for _ in range(s - 1):
                x = (x * x) % n
                if x == n - 1:
                    composite = False
                    break
            if composite:
                return False
        return True

    if method == 'lucas_primitive_root':
        g = witness.get('generator')
        factors = witness.get('prime_factors_of_n_minus_1')
        if not _is_int(g) or not (2 <= g < n) or type(factors) is not list:
            return False
        if pow(g, n - 1, n) != 1:
            return False
        prod = 1
        for item in factors:
            if type(item) is not dict or not _is_int(item.get('q')) or not _is_int(item.get('exp')):
                return False
            q, e = item['q'], item['exp']
            if q < 2 or e < 1:
                return False
            if q > 2 and not _verify_pratt_primality(q, item.get('subwitness')):
                return False
            if pow(g, (n - 1) // q, n) == 1:
                return False
            prod *= q ** e
        return prod == n - 1

    return False


def _legendre_euler(a: int, p: int) -> int:
    a_mod = a % p
    if a_mod == 0:
        return 0
    val = pow(a_mod, (p - 1) // 2, p)
    if val == 1:
        return 1
    if val == p - 1:
        return -1
    raise ValueError('EULER_CRITERION_NOT_PLUS_MINUS_ONE')


def _verify_jacobi_chain(a0: int, n0: int, claimed_val: int, steps: list) -> None:
    if not _is_int(a0) or not _is_int(n0) or n0 <= 0 or (n0 & 1) == 0:
        raise ValueError('JACOBI_BAD_INPUT')
    if claimed_val not in (-1, 0, 1):
        raise ValueError('JACOBI_BAD_VALUE')
    if type(steps) is not list or not steps:
        raise ValueError('JACOBI_MISSING_STEPS')

    cur_a, cur_n, cur_sign = a0, n0, 1
    for st in steps:
        if type(st) is not dict:
            raise ValueError('JACOBI_BAD_STEP')
        rule = st.get('rule')
        if rule == 'reduce_mod':
            nxt_a = cur_a % cur_n
            if st.get('next_a') != nxt_a:
                raise ValueError('JACOBI_REDUCE_MOD_MISMATCH')
            cur_a = nxt_a
        elif rule == 'factor_twos':
            k = st.get('k')
            if not _is_int(k) or k < 1 or cur_a == 0 or cur_a % (1 << k) != 0:
                raise ValueError('JACOBI_BAD_TWOS_FACTOR')
            rem = cur_a >> k
            if (rem & 1) == 0 or st.get('next_a') != rem:
                raise ValueError('JACOBI_TWOS_REMAINDER_NOT_ODD')
            # (2/n) = (-1)^((n^2 - 1)/8) = -1 iff n mod 8 in {3, 5}
            if (k & 1) == 1 and (cur_n % 8 in (3, 5)):
                cur_sign = -cur_sign
            if st.get('sign_after') != cur_sign:
                raise ValueError('JACOBI_TWOS_SIGN_MISMATCH')
            cur_a = rem
        elif rule == 'reciprocity_flip':
            if cur_a <= 0 or (cur_a & 1) == 0:
                raise ValueError('JACOBI_FLIP_REQUIRES_POS_ODD')
            if (cur_a % 4 == 3) and (cur_n % 4 == 3):
                cur_sign = -cur_sign
            cur_a, cur_n = cur_n, cur_a
            if st.get('next_a') != cur_a or st.get('next_n') != cur_n or st.get('sign_after') != cur_sign:
                raise ValueError('JACOBI_FLIP_MISMATCH')
        elif rule == 'terminate':
            if cur_n == 1:
                final = cur_sign
            elif cur_a == 0:
                final = 0
            elif cur_a == 1:
                final = cur_sign
            else:
                raise ValueError('JACOBI_PREMATURE_TERMINATE')
            if final != claimed_val:
                raise ValueError('JACOBI_FINAL_VALUE_MISMATCH')
            return
        else:
            raise ValueError(f'JACOBI_UNKNOWN_RULE:{rule}')
    raise ValueError('JACOBI_NO_TERMINATE_STEP')


def verify(cert: dict) -> dict:
    """Independently verify a Quadratic Reciprocity extension certificate."""
    try:
        if type(cert) is not dict:
            raise ValueError('QR_CERT_NOT_DICT')
        required = {'schema', 'op', 'claim', 'witness', 'sha256'}
        if set(cert.keys()) != required or cert['schema'] != CERT:
            raise ValueError('QR_CERT_SCHEMA_OR_FIELDS')
        expected_hash = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        if cert['sha256'] != expected_hash:
            raise ValueError('QR_CERT_SHA256_MISMATCH')

        op = cert['op']
        claim = cert['claim']
        witness = cert['witness']
        if type(claim) is not dict or type(witness) is not dict:
            raise ValueError('QR_CLAIM_OR_WITNESS_NOT_DICT')

        if op == 'legendre_symbol':
            a, p, val = claim.get('a'), claim.get('p'), claim.get('value')
            if not _is_int(a) or not _is_int(p) or val not in (-1, 0, 1):
                raise ValueError('LEGENDRE_BAD_CLAIM')
            if not _verify_pratt_primality(p, witness.get('p_primality')):
                raise ValueError('LEGENDRE_P_NOT_CERTIFIED_PRIME')
            recomputed = _legendre_euler(a, p)
            if recomputed != val:
                raise ValueError('LEGENDRE_EULER_MISMATCH')
            return {
                'schema': CHECK_RESULT,
                'disposition': 'CERTIFIED_QUADRATIC_RECIPROCITY_REPLAYED',
                'mathematical_disposition': 'PROVED',
                'op': op,
                'legendre_value': val,
                'replay_accepted': True,
            }

        if op == 'jacobi_symbol':
            a, n, val = claim.get('a'), claim.get('n'), claim.get('value')
            _verify_jacobi_chain(a, n, val, witness.get('steps'))
            if gcd(abs(a), n) > 1 and val != 0:
                raise ValueError('JACOBI_NONCOPRIME_NONZERO')
            return {
                'schema': CHECK_RESULT,
                'disposition': 'CERTIFIED_QUADRATIC_RECIPROCITY_REPLAYED',
                'mathematical_disposition': 'PROVED',
                'op': op,
                'jacobi_value': val,
                'step_count': len(witness['steps']),
                'replay_accepted': True,
            }

        if op == 'reciprocity_law':
            p, q = claim.get('p'), claim.get('q')
            lpq, lqp = claim.get('legendre_p_q'), claim.get('legendre_q_p')
            sign = claim.get('reciprocity_sign')
            if not (_is_int(p) and _is_int(q) and p != q):
                raise ValueError('RECIPROCITY_DISTINCT_PRIMES_REQUIRED')
            if not _verify_pratt_primality(p, witness.get('p_primality')):
                raise ValueError('RECIPROCITY_P_NOT_PRIME')
            if not _verify_pratt_primality(q, witness.get('q_primality')):
                raise ValueError('RECIPROCITY_Q_NOT_PRIME')
            if _legendre_euler(p, q) != lpq or _legendre_euler(q, p) != lqp:
                raise ValueError('RECIPROCITY_LEGENDRE_MISMATCH')
            expected_sign = -1 if (((p - 1) // 2) * ((q - 1) // 2)) % 2 == 1 else 1
            if sign != expected_sign or lpq * lqp != expected_sign:
                raise ValueError('RECIPROCITY_LAW_VIOLATION')
            return {
                'schema': CHECK_RESULT,
                'disposition': 'CERTIFIED_QUADRATIC_RECIPROCITY_REPLAYED',
                'mathematical_disposition': 'PROVED',
                'op': op,
                'reciprocity_sign': sign,
                'replay_accepted': True,
            }

        if op == 'modular_sqrt':
            a, p = claim.get('a'), claim.get('p')
            has_root = claim.get('has_sqrt')
            if not _is_int(a) or not _is_int(p) or type(has_root) is not bool:
                raise ValueError('MODSQRT_BAD_CLAIM')
            if not _verify_pratt_primality(p, witness.get('p_primality')):
                raise ValueError('MODSQRT_P_NOT_PRIME')
            if has_root:
                r = witness.get('root')
                if not _is_int(r) or not (0 <= r < p):
                    raise ValueError('MODSQRT_BAD_ROOT')
                if (r * r - a) % p != 0:
                    raise ValueError('MODSQRT_ROOT_DOES_NOT_SQUARE_TO_A')
                return {
                    'schema': CHECK_RESULT,
                    'disposition': 'CERTIFIED_QUADRATIC_RECIPROCITY_REPLAYED',
                    'mathematical_disposition': 'PROVED',
                    'op': op,
                    'has_sqrt': True,
                    'root': r,
                    'replay_accepted': True,
                }
            else:
                # Non-residue proof via Euler's criterion: a^((p-1)/2) == -1 (mod p)
                if _legendre_euler(a, p) != -1:
                    raise ValueError('MODSQRT_FALSE_NONRESIDUE_CLAIM')
                return {
                    'schema': CHECK_RESULT,
                    'disposition': 'CERTIFIED_QUADRATIC_RECIPROCITY_REPLAYED',
                    'mathematical_disposition': 'REFUTED',
                    'op': op,
                    'has_sqrt': False,
                    'replay_accepted': True,
                }

        raise ValueError(f'QR_UNKNOWN_OP:{op}')
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': CHECK_RESULT,
            'disposition': 'REJECTED_INVALID_QUADRATIC_RECIPROCITY_CERT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'replay_accepted': False,
        }
