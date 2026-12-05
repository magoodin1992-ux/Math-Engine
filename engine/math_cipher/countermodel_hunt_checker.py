"""Independent v0 checker for Move-37 / Prism-Fire exact countermodel witnesses.

ZERO imports from countermodel_hunt_solver.py (strict solver/checker separation).
Evaluates typed polynomial/divisibility/equality/inequality/matrix ASTs (ZERO `eval`)
over Z, Q, Z/mZ, and 2x2 integer matrices M_2(Z), independently verifying:
  - Every declared premise evaluates to True under the countermodel assignment.
  - The conjectured conclusion evaluates to False under the same assignment.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

CERT = 'MATH_ENGINE_COUNTERMODEL_HUNT_CERT_V1'
REPLAY = 'MATH_ENGINE_COUNTERMODEL_HUNT_REPLAY_V1'
DOMAINS = frozenset({'Z', 'Q', 'Z_mod_m', 'matrix_2x2_Z'})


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


def _m2(val) -> tuple[tuple[int, int], tuple[int, int]]:
    if (isinstance(val, list) and len(val) == 2
            and all(isinstance(r, list) and len(r) == 2 for r in val)
            and all(isinstance(x, int) and not isinstance(x, bool) for r in val for x in r)):
        return ((val[0][0], val[0][1]), (val[1][0], val[1][1]))
    raise ValueError(f'INVALID_MATRIX_2X2:{val!r}')


def _m2_add(a, b):
    return ((a[0][0] + b[0][0], a[0][1] + b[0][1]), (a[1][0] + b[1][0], a[1][1] + b[1][1]))


def _m2_sub(a, b):
    return ((a[0][0] - b[0][0], a[0][1] - b[0][1]), (a[1][0] - b[1][0], a[1][1] - b[1][1]))


def _m2_mul(a, b):
    return (
        (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
        (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
    )


def _eval_term(node, env: dict, domain: str, modulus: int | None):
    if not isinstance(node, dict) or 'op' not in node:
        raise ValueError(f'INVALID_TERM_AST:{node!r}')
    op = node['op']
    if op == 'var':
        name = node['name']
        if name not in env:
            raise ValueError(f'UNBOUND_VAR:{name}')
        return env[name]
    if op == 'const':
        v = node['value']
        if domain == 'Z':
            if not isinstance(v, int) or isinstance(v, bool):
                raise ValueError('Z_CONST_NOT_INT')
            return v
        if domain == 'Q':
            return _q(v)
        if domain == 'Z_mod_m':
            if not isinstance(v, int) or isinstance(v, bool) or modulus is None:
                raise ValueError('ZMOD_CONST_BAD')
            return v % modulus
        if domain == 'matrix_2x2_Z':
            if isinstance(v, int) and not isinstance(v, bool):
                return ((v, 0), (0, v))
            return _m2(v)
    if op == 'neg':
        x = _eval_term(node['arg'], env, domain, modulus)
        if domain == 'matrix_2x2_Z':
            return ((-x[0][0], -x[0][1]), (-x[1][0], -x[1][1]))
        return (-x) % modulus if domain == 'Z_mod_m' else -x
    if op in ('add', 'sub', 'mul'):
        a = _eval_term(node['left'], env, domain, modulus)
        b = _eval_term(node['right'], env, domain, modulus)
        if domain == 'matrix_2x2_Z':
            return _m2_add(a, b) if op == 'add' else (_m2_sub(a, b) if op == 'sub' else _m2_mul(a, b))
        res = a + b if op == 'add' else (a - b if op == 'sub' else a * b)
        return res % modulus if domain == 'Z_mod_m' else res
    if op == 'pow':
        exp = node['exp']
        if not isinstance(exp, int) or isinstance(exp, bool) or not (0 <= exp <= 32):
            raise ValueError(f'INVALID_POW_EXP:{exp!r}')
        base = _eval_term(node['base'], env, domain, modulus)
        if domain == 'matrix_2x2_Z':
            acc = ((1, 0), (0, 1))
            for _ in range(exp):
                acc = _m2_mul(acc, base)
            return acc
        if domain == 'Z_mod_m':
            return pow(base, exp, modulus)
        return base ** exp
    if op == 'det' and domain == 'matrix_2x2_Z':
        m = _eval_term(node['arg'], env, domain, modulus)
        return m[0][0] * m[1][1] - m[0][1] * m[1][0]
    if op == 'trace' and domain == 'matrix_2x2_Z':
        m = _eval_term(node['arg'], env, domain, modulus)
        return m[0][0] + m[1][1]
    raise ValueError(f'UNSUPPORTED_TERM_OP:{op}:{domain}')


def _eval_pred(node, env: dict, domain: str, modulus: int | None) -> bool:
    if not isinstance(node, dict) or 'op' not in node:
        raise ValueError(f'INVALID_PRED_AST:{node!r}')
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
        if domain not in ('Z', 'Q'):
            raise ValueError(f'ORDER_OP_NOT_SUPPORTED_IN:{domain}')
        a = _eval_term(node['left'], env, domain, modulus)
        b = _eval_term(node['right'], env, domain, modulus)
        if op == 'lt':
            return a < b
        if op == 'le':
            return a <= b
        if op == 'gt':
            return a > b
        return a >= b
    if op == 'divides':
        if domain != 'Z':
            raise ValueError('DIVIDES_ONLY_IN_Z')
        d = _eval_term(node['divisor'], env, domain, modulus)
        x = _eval_term(node['dividend'], env, domain, modulus)
        return d != 0 and (x % d == 0)
    raise ValueError(f'UNSUPPORTED_PRED_OP:{op}')


def _verify_inner(cert: dict) -> dict:
    if not isinstance(cert, dict) or cert.get('schema') != CERT:
        raise ValueError('INVALID_COUNTERMODEL_CERT_SCHEMA')
    expected_sha = cert.get('sha256')
    body = {k: v for k, v in cert.items() if k != 'sha256'}
    if expected_sha != _digest(body):
        raise ValueError('COUNTERMODEL_CERT_SHA256_MISMATCH')
    if cert.get('checker_source_sha256') != _source_sha256():
        raise ValueError('COUNTERMODEL_CHECKER_SHA256_MISMATCH')

    claim = cert.get('claim')
    witness = cert.get('witness')
    if not isinstance(claim, dict) or not isinstance(witness, dict):
        raise ValueError('COUNTERMODEL_MISSING_CLAIM_OR_WITNESS')

    domain = claim.get('domain')
    if domain not in DOMAINS:
        raise ValueError(f'INVALID_DOMAIN:{domain}')
    modulus = claim.get('modulus')
    if domain == 'Z_mod_m':
        if not isinstance(modulus, int) or isinstance(modulus, bool) or modulus < 2:
            raise ValueError('INVALID_MODULUS')
    variables = claim.get('variables')
    if not isinstance(variables, list) or not variables:
        raise ValueError('INVALID_VARIABLES')
    raw_assign = witness.get('assignment')
    if not isinstance(raw_assign, dict) or set(raw_assign) != set(variables):
        raise ValueError('COUNTERMODEL_ASSIGNMENT_VARS_MISMATCH')

    env = {}
    for v in variables:
        raw_v = raw_assign[v]
        if domain == 'Z':
            if not isinstance(raw_v, int) or isinstance(raw_v, bool):
                raise ValueError(f'NON_INT_ASSIGNMENT:{v}')
            env[v] = raw_v
        elif domain == 'Q':
            env[v] = _q(raw_v)
        elif domain == 'Z_mod_m':
            if not isinstance(raw_v, int) or isinstance(raw_v, bool) or not (0 <= raw_v < modulus):
                raise ValueError(f'BAD_ZMOD_ASSIGNMENT:{v}')
            env[v] = raw_v
        elif domain == 'matrix_2x2_Z':
            env[v] = _m2(raw_v)

    for idx, prem in enumerate(claim.get('premises', [])):
        if not _eval_pred(prem, env, domain, modulus):
            raise ValueError(f'COUNTERMODEL_PREMISE_NOT_SATISFIED:{idx}')
    if _eval_pred(claim['conclusion'], env, domain, modulus):
        raise ValueError('COUNTERMODEL_CONCLUSION_NOT_FALSIFIED')

    return {
        'schema': REPLAY,
        'disposition': 'CERTIFIED_COUNTERMODEL_REFUTATION_REPLAYED',
        'mathematical_disposition': 'REFUTED',
        'certificate_sha256': expected_sha,
        'checker_source_sha256': _source_sha256(),
        'domain': domain,
        'variables': list(variables),
        'solver_shared_logic': False,
        'zero_floats': True,
        'replay_accepted': True,
        'scope': f'EXACT_COUNTERMODEL_REFUTATION_OVER_{domain}',
    }


def verify(cert: dict) -> dict:
    try:
        return _verify_inner(cert)
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_COUNTERMODEL_CERT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'replay_accepted': False,
        }
