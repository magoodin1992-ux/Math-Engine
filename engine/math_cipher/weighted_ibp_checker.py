"""Independent fail-closed checker for MATH_ENGINE_WEIGHTED_IBP_CERT_V1.

Strict solver/checker separation: ZERO imports from weighted_ibp.py.
Uses an independent, iterative (non-recursive) binomial expansion for diagonal
normal-ordering Z_{rr}^k = (P_r - mu_r)^k and direct product-rule derivation
over exact Python Fractions, with amortized RAM monitoring.
"""
from __future__ import annotations
from collections import Counter
from fractions import Fraction
from math import comb
import hashlib
import json

from math_memory_guard import RamProgress

EXPECTED_TASK_SCHEMA = 'MATH_ENGINE_WEIGHTED_IBP_TASK_V1'
EXPECTED_CERT_SCHEMA = 'MATH_ENGINE_WEIGHTED_IBP_CERT_V1'
EXPECTED_SCOPE = 'FORMAL_D_ORIGINAL_POLYNOMIAL_WEIGHTED_TOTAL_DIVERGENCE'
EXPECTED_MEANING = (
    'Sum of listed integral terms is zero modulo the original IBP source span; '
    'no completeness or physical-period assertion.'
)

MAX_FLUX_ENTRIES = 12
MAX_MONOMIALS = 96
MAX_DEGREE = 9
MAX_OUTPUT_TERMS = 12000
MAX_BIT_LENGTH = 512


class IBPCheckerError(ValueError):
    pass


def _check(cond, code):
    if not cond:
        raise IBPCheckerError(code)


def _canon(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False
    )


def _digest(obj):
    return hashlib.sha256(_canon(obj).encode('utf-8')).hexdigest()


def _parse_rational(raw):
    _check(
        type(raw) is list
        and len(raw) == 2
        and type(raw[0]) is int
        and type(raw[1]) is int
        and raw[1] != 0
        and abs(raw[0]).bit_length() <= MAX_BIT_LENGTH
        and abs(raw[1]).bit_length() <= MAX_BIT_LENGTH,
        'IBP_CHECKER_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


def _parse_pair(raw, edge_count):
    _check(
        type(raw) is list
        and len(raw) == 2
        and type(raw[0]) is int
        and type(raw[1]) is int
        and 0 <= raw[0] < edge_count
        and 0 <= raw[1] < edge_count,
        'IBP_CHECKER_INVALID_PAIR',
    )
    u, v = raw[0], raw[1]
    return (u, v) if u <= v else (v, u)


def _parse_source_task(task):
    base_keys = {'schema', 'action', 'edge_count', 'flux'}
    _check(
        type(task) is dict and set(task) in (base_keys, base_keys | {'zero_masses'}),
        'IBP_CHECKER_TASK_SHAPE',
    )
    _check(
        task['schema'] == EXPECTED_TASK_SCHEMA and task['action'] == 'derive',
        'IBP_CHECKER_TASK_SCHEMA',
    )
    n = task['edge_count']
    _check(type(n) is int and 3 <= n <= 7, 'IBP_CHECKER_EDGE_COUNT')
    zeros = task.get('zero_masses', [])
    _check(
        type(zeros) is list
        and all(type(z) is int and 0 <= z < n for z in zeros)
        and len(zeros) == len(set(zeros)),
        'IBP_CHECKER_ZERO_MASSES',
    )
    flux = task['flux']
    _check(type(flux) is list and 1 <= len(flux) <= MAX_FLUX_ENTRIES, 'IBP_CHECKER_FLUX_COUNT')
    parsed = []
    for entry in flux:
        _check(
            type(entry) is dict and set(entry) == {'loop', 'vector', 'indices', 'numerator'},
            'IBP_CHECKER_FLUX_ENTRY_SHAPE',
        )
        loop_idx, vec_idx, indices = entry['loop'], entry['vector'], entry['indices']
        _check(
            type(loop_idx) is int
            and 1 <= loop_idx < n
            and type(vec_idx) is int
            and 0 <= vec_idx < n,
            'IBP_CHECKER_LOOP_VECTOR',
        )
        _check(
            type(indices) is list
            and len(indices) == n
            and all(type(v) is int and -12 <= v <= 12 for v in indices),
            'IBP_CHECKER_INDICES',
        )
        num = entry['numerator']
        _check(type(num) is list and 1 <= len(num) <= MAX_MONOMIALS, 'IBP_CHECKER_NUMERATOR_SIZE')
        poly = []
        for mon in num:
            _check(
                type(mon) is dict and set(mon) == {'coefficient', 'pairs'},
                'IBP_CHECKER_MONOMIAL_SHAPE',
            )
            coeff = _parse_rational(mon['coefficient'])
            pairs = mon['pairs']
            _check(type(pairs) is list and len(pairs) <= MAX_DEGREE, 'IBP_CHECKER_DEGREE')
            poly.append((coeff, tuple(sorted(_parse_pair(p, n) for p in pairs))))
        parsed.append((loop_idx, vec_idx, tuple(indices), poly))
    return n, parsed, frozenset(zeros)


def _accumulate_binomial(acc, indices, raw_pairs, base_params, coeff, forbidden_params, ram):
    """Iteratively normal-order all diagonal Z_{rr}^k = (P_r - mu_r)^k via binomial expansion."""
    if coeff == 0:
        return
    if not forbidden_params.isdisjoint(base_params):
        return
    off_diag = []
    diag_counts = Counter()
    for u, v in raw_pairs:
        if u == v:
            diag_counts[u] += 1
        else:
            off_diag.append((u, v) if u < v else (v, u))
    off_diag_key = tuple(sorted(off_diag))

    # Iterative Cartesian expansion over distinct diagonal indices r:
    # Z_{rr}^k = sum_{j=0}^k comb(k, j) * (-1)^j * mu_r^j * P_r^{k-j}
    frontier = [(list(indices), list(base_params), coeff)]
    for r, power in sorted(diag_counts.items()):
        mu_name = f'mu{r}'
        mu_is_zero = mu_name in forbidden_params
        next_frontier = []
        for cur_idx, cur_params, cur_c in frontier:
            ram.tick()
            max_j = 0 if mu_is_zero else power
            for j in range(max_j + 1):
                factor = comb(power, j) * (-1 if (j & 1) else 1)
                new_idx = list(cur_idx)
                new_idx[r] -= (power - j)
                new_params = list(cur_params)
                if j:
                    new_params.extend([mu_name] * j)
                next_frontier.append((new_idx, new_params, cur_c * factor))
        frontier = next_frontier

    for final_idx, final_params, final_c in frontier:
        ram.tick()
        if final_c == 0:
            continue
        key = (tuple(final_idx), off_diag_key, tuple(sorted(final_params)))
        updated = acc.get(key, Fraction(0)) + final_c
        if updated == 0:
            acc.pop(key, None)
        else:
            acc[key] = updated
            _check(len(acc) <= MAX_OUTPUT_TERMS, 'IBP_CHECKER_OUTPUT_LIMIT')


def _independent_expand(edge_count, flux_entries, zero_masses):
    """Independent derivation of formal momentum total divergence."""
    ram = RamProgress()
    forbidden = frozenset(f'mu{r}' for r in zero_masses)
    terms = {}

    def deriv_coeff(loop_i, edge_r):
        return (1 if loop_i == edge_r else 0) - (1 if edge_r == 0 else 0)

    for loop_i, vec_t, indices, poly in flux_entries:
        c_t = deriv_coeff(loop_i, vec_t)
        for coeff, pairs in poly:
            if coeff == 0:
                continue
            # 1. Divergence of vector factor: (d/dl_i . q_t) = D * C_{i,t}
            if c_t:
                _accumulate_binomial(
                    terms, indices, pairs, ('D',), coeff * c_t, forbidden, ram
                )
            # 2. Product rule on scalar-product monomial factors Z_{u,v}
            for pos, (u, v) in enumerate(pairs):
                rest = pairs[:pos] + pairs[pos + 1:]
                c_u = deriv_coeff(loop_i, u)
                c_v = deriv_coeff(loop_i, v)
                if c_u:
                    _accumulate_binomial(
                        terms, indices, rest + ((min(vec_t, v), max(vec_t, v)),),
                        (), coeff * c_u, forbidden, ram
                    )
                if c_v:
                    _accumulate_binomial(
                        terms, indices, rest + ((min(vec_t, u), max(vec_t, u)),),
                        (), coeff * c_v, forbidden, ram
                    )
            # 3. Product rule on propagator denominators P_r^{-a_r}
            for r, a_r in enumerate(indices):
                c_r = deriv_coeff(loop_i, r)
                if not c_r or not a_r:
                    continue
                shifted = list(indices)
                shifted[r] += 1
                _accumulate_binomial(
                    terms, tuple(shifted), pairs + ((min(vec_t, r), max(vec_t, r)),),
                    (), coeff * (-2 * a_r * c_r), forbidden, ram
                )
    return terms


def _serialize_terms(terms):
    return [
        {
            'indices': list(a),
            'pairs': [list(p) for p in z],
            'parameters': list(params),
            'coefficient': [c.numerator, c.denominator],
        }
        for (a, z, params), c in sorted(terms.items())
    ]


def _validate_witness_rows(rows, edge_count):
    _check(type(rows) is list and len(rows) <= MAX_OUTPUT_TERMS, 'IBP_CHECKER_ROWS_LIMIT')
    allowed_params = frozenset(['D'] + [f'mu{k}' for k in range(edge_count)])
    parsed = {}
    for row in rows:
        _check(
            type(row) is dict and set(row) == {'indices', 'pairs', 'parameters', 'coefficient'},
            'IBP_CHECKER_ROW_SHAPE',
        )
        a, z, params = row['indices'], row['pairs'], row['parameters']
        _check(
            type(a) is list and len(a) == edge_count and all(type(v) is int for v in a),
            'IBP_CHECKER_ROW_INDICES',
        )
        _check(type(z) is list and len(z) <= MAX_DEGREE + 1, 'IBP_CHECKER_ROW_DEGREE')
        pz = tuple(sorted(_parse_pair(p, edge_count) for p in z))
        _check(all(u != v for u, v in pz), 'IBP_CHECKER_DIAGONAL_UNNORMALIZED')
        _check(
            type(params) is list
            and len(params) <= MAX_DEGREE + 1
            and all(type(p) is str and p in allowed_params for p in params),
            'IBP_CHECKER_ROW_PARAMS',
        )
        coeff = _parse_rational(row['coefficient'])
        _check(coeff != 0, 'IBP_CHECKER_ZERO_ROW')
        key = (tuple(a), pz, tuple(sorted(params)))
        _check(key not in parsed, 'IBP_CHECKER_DUPLICATE_ROW')
        parsed[key] = coeff
    _check(_serialize_terms(parsed) == rows, 'IBP_CHECKER_NONCANONICAL_ROWS')
    return parsed


def replay(cert):
    """Independently verify a MATH_ENGINE_WEIGHTED_IBP_CERT_V1 certificate."""
    try:
        _check(
            type(cert) is dict
            and set(cert) == {'schema', 'source_task', 'relation', 'scope', 'meaning', 'sha256'},
            'IBP_CERT_SHAPE',
        )
        _check(
            cert['schema'] == EXPECTED_CERT_SCHEMA and cert['scope'] == EXPECTED_SCOPE,
            'IBP_CERT_SCHEMA',
        )
        _check(cert['meaning'] == EXPECTED_MEANING, 'IBP_CERT_SCOPE_TAMPER')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _check(cert['sha256'] == expected_sha, 'IBP_CERT_DIGEST_MISMATCH')
        edge_count, flux_entries, zero_masses = _parse_source_task(cert['source_task'])
        witness = _validate_witness_rows(cert['relation'], edge_count)
        expected = _independent_expand(edge_count, flux_entries, zero_masses)
        _check(witness == expected, 'IBP_CERT_SOURCE_MISMATCH')
        return {
            'disposition': 'CERTIFIED_SOURCE_RELATION_REPLAYED',
            'sha256': cert['sha256'],
            'terms': len(witness),
            'proof_authority': 'INDEPENDENT_ITERATIVE_BINOMIAL_FLUX_CHECKER',
            'solver_shared_logic': False,
        }
    except (IBPCheckerError, ValueError, OverflowError, KeyError, TypeError) as err:
        return {
            'disposition': 'REJECTED_INVALID_IBP_CERTIFICATE',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
