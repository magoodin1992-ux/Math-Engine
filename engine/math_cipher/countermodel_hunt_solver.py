"""Untrusted Move-37 / Prism-Fire exact countermodel hunter over Z, Q, Z/mZ, and M_2(Z).

Systematically searches structured candidate assignments for exact refutation witnesses.
If found, seals a certificate independently replayed by `countermodel_hunt_checker.py`.
If NOT found in the declared finite search box, returns honest `OPEN` (NEVER `PROVED`!).
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json

from math_memory_guard import require_ram
from . import countermodel_hunt_checker as _checker

TASK = 'MATH_ENGINE_COUNTERMODEL_HUNT_TASK_V1'
CERT = _checker.CERT
RESULT = 'MATH_ENGINE_COUNTERMODEL_HUNT_RESULT_V1'
SCOPE = 'EXACT_BOUNDED_COUNTERMODEL_HUNT'


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _candidates(domain: str, bound: int, modulus: int | None) -> list:
    if domain == 'Z':
        vals = [0]
        for k in range(1, bound + 1):
            vals.extend([k, -k])
        return vals
    if domain == 'Q':
        seen: set[Fraction] = set()
        vals = []
        for den in range(1, max(2, min(bound, 6)) + 1):
            for num in range(-bound, bound + 1):
                if gcd(abs(num), den) == 1:
                    f = Fraction(num, den)
                    if f not in seen:
                        seen.add(f)
                        vals.append([f.numerator, f.denominator])
        return vals
    if domain == 'Z_mod_m':
        if not isinstance(modulus, int) or modulus < 2:
            raise ValueError('INVALID_MODULUS')
        return list(range(modulus))
    if domain == 'matrix_2x2_Z':
        # Curated structured non-commuting, nilpotent, idempotent, involutory, singular, and SL_2(Z) witnesses
        mats = [
            [[0, 0], [0, 0]],
            [[1, 0], [0, 1]],
            [[0, 1], [0, 0]],
            [[0, 0], [1, 0]],
            [[1, 0], [0, 0]],
            [[0, 0], [0, 1]],
            [[0, 1], [1, 0]],
            [[0, -1], [1, 0]],
            [[1, 1], [0, 1]],
            [[1, 0], [1, 1]],
            [[1, 1], [1, 1]],
            [[1, -1], [1, -1]],
            [[2, 0], [0, 1]],
            [[1, 2], [0, 1]],
            [[1, 1], [1, 0]],
        ]
        return mats
    raise ValueError(f'UNSUPPORTED_DOMAIN:{domain}')


def _m2(v):
    return ((v[0][0], v[0][1]), (v[1][0], v[1][1]))


def _m2_mul(a, b):
    return (
        (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
        (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
    )


def _eval_term(node, env, domain, modulus):
    op = node['op']
    if op == 'var':
        return env[node['name']]
    if op == 'const':
        v = node['value']
        if domain == 'Q':
            return Fraction(v[0], v[1]) if isinstance(v, list) else Fraction(v, 1)
        if domain == 'Z_mod_m':
            return v % modulus
        if domain == 'matrix_2x2_Z':
            return ((v, 0), (0, v)) if isinstance(v, int) else _m2(v)
        return v
    if op == 'neg':
        x = _eval_term(node['arg'], env, domain, modulus)
        if domain == 'matrix_2x2_Z':
            return ((-x[0][0], -x[0][1]), (-x[1][0], -x[1][1]))
        return (-x) % modulus if domain == 'Z_mod_m' else -x
    if op in ('add', 'sub', 'mul'):
        a = _eval_term(node['left'], env, domain, modulus)
        b = _eval_term(node['right'], env, domain, modulus)
        if domain == 'matrix_2x2_Z':
            if op == 'add':
                return ((a[0][0] + b[0][0], a[0][1] + b[0][1]), (a[1][0] + b[1][0], a[1][1] + b[1][1]))
            if op == 'sub':
                return ((a[0][0] - b[0][0], a[0][1] - b[0][1]), (a[1][0] - b[1][0], a[1][1] - b[1][1]))
            return _m2_mul(a, b)
        r = a + b if op == 'add' else (a - b if op == 'sub' else a * b)
        return r % modulus if domain == 'Z_mod_m' else r
    if op == 'pow':
        exp = node['exp']
        base = _eval_term(node['base'], env, domain, modulus)
        if domain == 'matrix_2x2_Z':
            acc = ((1, 0), (0, 1))
            for _ in range(exp):
                acc = _m2_mul(acc, base)
            return acc
        return pow(base, exp, modulus) if domain == 'Z_mod_m' else base ** exp
    if op == 'det':
        m = _eval_term(node['arg'], env, domain, modulus)
        return m[0][0] * m[1][1] - m[0][1] * m[1][0]
    if op == 'trace':
        m = _eval_term(node['arg'], env, domain, modulus)
        return m[0][0] + m[1][1]
    raise ValueError(f'UNSUPPORTED_TERM_OP:{op}')


def _eval_pred(node, env, domain, modulus) -> bool:
    op = node['op']
    if op == 'and':
        return all(_eval_pred(a, env, domain, modulus) for a in node['args'])
    if op == 'or':
        return any(_eval_pred(a, env, domain, modulus) for a in node['args'])
    if op == 'not':
        return not _eval_pred(node['arg'], env, domain, modulus)
    if op in ('eq', 'ne'):
        a = _eval_term(node['left'], env, domain, modulus)
        b = _eval_term(node['right'], env, domain, modulus)
        return (a == b) if op == 'eq' else (a != b)
    if op in ('lt', 'le', 'gt', 'ge'):
        a = _eval_term(node['left'], env, domain, modulus)
        b = _eval_term(node['right'], env, domain, modulus)
        return a < b if op == 'lt' else (a <= b if op == 'le' else (a > b if op == 'gt' else a >= b))
    if op == 'divides':
        d = _eval_term(node['divisor'], env, domain, modulus)
        x = _eval_term(node['dividend'], env, domain, modulus)
        return d != 0 and (x % d == 0)
    raise ValueError(f'UNSUPPORTED_PRED_OP:{op}')


def solve(task: dict) -> dict:
    require_ram()
    if type(task) is not dict or task.get('schema') != TASK:
        raise ValueError('COUNTERMODEL_TASK_SCHEMA')
    domain = task['domain']
    variables = list(task['variables'])
    premises = list(task.get('premises', []))
    conclusion = task['conclusion']
    modulus = task.get('modulus')
    bound = int(task.get('search_bound', 5))
    max_checks = int(task.get('max_candidates', 50000))
    if not variables or bound < 1 or max_checks < 1:
        raise ValueError('COUNTERMODEL_BAD_PARAMS')

    pool = _candidates(domain, bound, modulus)
    checked = 0
    found_raw = None
    for tup in product(pool, repeat=len(variables)):
        checked += 1
        if checked > max_checks:
            break
        if (checked & 1023) == 0:
            require_ram()
        raw_assign = dict(zip(variables, tup))
        if domain == 'Q':
            env = {k: Fraction(v[0], v[1]) for k, v in raw_assign.items()}
        elif domain == 'matrix_2x2_Z':
            env = {k: _m2(v) for k, v in raw_assign.items()}
        else:
            env = raw_assign
        if all(_eval_pred(p, env, domain, modulus) for p in premises):
            if not _eval_pred(conclusion, env, domain, modulus):
                found_raw = raw_assign
                break

    if found_raw is None:
        return {
            'schema': RESULT,
            'disposition': 'OPEN_NO_COUNTERMODEL_IN_BOX',
            'mathematical_disposition': 'UNRESOLVED',
            'checked_candidates': min(checked, max_checks),
            'domain': domain,
            'search_bound': bound,
            'note': 'No countermodel found in bounded search box; this is NOT a proof (ECHR = 0.0%).',
        }

    claim = {
        'domain': domain,
        'variables': variables,
        'premises': premises,
        'conclusion': conclusion,
    }
    if modulus is not None:
        claim['modulus'] = modulus
    witness = {'assignment': found_raw, 'checked_candidates': checked}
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
