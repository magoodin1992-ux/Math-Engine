"""Independent v0 checker for exact algebraic graph & spectral invariants over Q.

ZERO imports from spectral_graph_solver.py (strict solver/checker separation).
Independently replays:
  1. `charpoly_and_trees`: exact Faddeev-LeVerrier characteristic polynomial det(lambda*I - A),
     Cayley-Hamilton identity p_A(A) == 0, and Kirchhoff Matrix-Tree exact Bareiss cofactor determinant.
  2. `bipartite_certificate`: exact 2-coloring (PROVED) or explicit odd-cycle witness (REFUTED).
  3. `max_flow_min_cut`: exact rational flow conservation, capacity bounds, and strong duality
     flow_value == min_cut_capacity across (S, T).
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

CERT = 'MATH_ENGINE_SPECTRAL_GRAPH_CERT_V1'
REPLAY = 'MATH_ENGINE_SPECTRAL_GRAPH_REPLAY_V1'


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


def _bareiss_det(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    a = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n):
        if a[k][k] == 0:
            swap = next((r for r in range(k + 1, n) if a[r][k] != 0), None)
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev
            a[i][k] = 0
        prev = piv
    return sign * a[n - 1][n - 1]


def _mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    return [[sum(a[i][t] * b[t][j] for t in range(n)) for j in range(n)] for i in range(n)]


def _faddeev_leverrier(adj: list[list[int]]) -> list[int]:
    # Exact integer coefficients [c_0, c_1, ..., c_n] of det(lambda*I - A) = sum c_k * lambda^k
    n = len(adj)
    if n == 0:
        return [1]
    coeffs = [0] * (n + 1)
    coeffs[n] = 1
    m_prev = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        b = _mat_mul_int(adj, m_prev) if k > 1 else [list(row) for row in adj]
        tr = sum(b[i][i] for i in range(n))
        if tr % k != 0:
            raise ValueError('FADDEEV_NON_INTEGRAL_COEFF')
        c = -(tr // k)
        coeffs[n - k] = c
        m_prev = [[b[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def _check_cayley_hamilton(adj: list[list[int]], poly: list[int]) -> bool:
    n = len(adj)
    acc = [[0] * n for _ in range(n)]
    p_pow = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in poly:
        for i in range(n):
            for j in range(n):
                acc[i][j] += c * p_pow[i][j]
        p_pow = _mat_mul_int(p_pow, adj)
    return all(acc[i][j] == 0 for i in range(n) for j in range(n))


def _verify_inner(cert: dict) -> dict:
    if not isinstance(cert, dict) or cert.get('schema') != CERT:
        raise ValueError('INVALID_GRAPH_CERT_SCHEMA')
    expected_sha = cert.get('sha256')
    body = {k: v for k, v in cert.items() if k != 'sha256'}
    if expected_sha != _digest(body):
        raise ValueError('GRAPH_CERT_SHA256_MISMATCH')
    if cert.get('checker_source_sha256') != _source_sha256():
        raise ValueError('GRAPH_CHECKER_SHA256_MISMATCH')

    claim = cert.get('claim')
    witness = cert.get('witness')
    if not isinstance(claim, dict) or not isinstance(witness, dict):
        raise ValueError('GRAPH_MISSING_CLAIM_OR_WITNESS')
    op = claim.get('op')
    n = claim.get('n_vertices')
    if not isinstance(n, int) or isinstance(n, bool) or n < 1:
        raise ValueError('GRAPH_INVALID_N_VERTICES')

    if op == 'charpoly_and_trees':
        edges = claim['edges']
        adj = [[0] * n for _ in range(n)]
        lap = [[0] * n for _ in range(n)]
        for u, v in edges:
            if not (0 <= u < n and 0 <= v < n and u != v):
                raise ValueError('GRAPH_INVALID_EDGE')
            adj[u][v] += 1
            adj[v][u] += 1
            lap[u][u] += 1
            lap[v][v] += 1
            lap[u][v] -= 1
            lap[v][u] -= 1
        expected_cp = _faddeev_leverrier(adj)
        if claim.get('adj_charpoly') != expected_cp:
            raise ValueError('GRAPH_CHARPOLY_MISMATCH')
        if not _check_cayley_hamilton(adj, expected_cp):
            raise ValueError('GRAPH_CAYLEY_HAMILTON_FAILED')
        cofactor = [row[1:] for row in lap[1:]]
        expected_trees = _bareiss_det(cofactor)
        if claim.get('spanning_trees') != expected_trees:
            raise ValueError('GRAPH_SPANNING_TREE_MISMATCH')
        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_SPECTRAL_GRAPH_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': expected_sha,
            'checker_source_sha256': _source_sha256(),
            'n_vertices': n,
            'spanning_trees': expected_trees,
            'cayley_hamilton_verified': True,
            'solver_shared_logic': False,
            'zero_floats': True,
            'scope': 'EXACT_ALGEBRAIC_GRAPH_SPECTRAL_AND_KIRCHHOFF',
        }

    if op == 'bipartite_certificate':
        edges = claim['edges']
        edge_set = set()
        for u, v in edges:
            if not (0 <= u < n and 0 <= v < n and u != v):
                raise ValueError('GRAPH_INVALID_EDGE')
            edge_set.add((u, v))
            edge_set.add((v, u))
        is_bip = claim.get('is_bipartite')
        if is_bip is True:
            coloring = witness.get('two_coloring')
            if not isinstance(coloring, list) or len(coloring) != n:
                raise ValueError('GRAPH_BAD_COLORING')
            if any(c not in (0, 1) or isinstance(c, bool) for c in coloring):
                raise ValueError('GRAPH_INVALID_COLOR_VALUE')
            for u, v in edges:
                if coloring[u] == coloring[v]:
                    raise ValueError('GRAPH_COLORING_MONOCHROMATIC_EDGE')
            return {
                'schema': REPLAY,
                'disposition': 'CERTIFIED_BIPARTITE_COLORING_REPLAYED',
                'mathematical_disposition': 'PROVED',
                'certificate_sha256': expected_sha,
                'checker_source_sha256': _source_sha256(),
                'is_bipartite': True,
                'solver_shared_logic': False,
                'zero_floats': True,
                'scope': 'EXACT_BIPARTITE_TWO_COLORING',
            }
        if is_bip is False:
            cyc = witness.get('odd_cycle')
            if not isinstance(cyc, list) or len(cyc) < 3 or len(cyc) % 2 == 0:
                raise ValueError('GRAPH_INVALID_ODD_CYCLE_LENGTH')
            if len(set(cyc)) != len(cyc):
                raise ValueError('GRAPH_ODD_CYCLE_NOT_SIMPLE')
            for i in range(len(cyc)):
                u, v = cyc[i], cyc[(i + 1) % len(cyc)]
                if (u, v) not in edge_set:
                    raise ValueError('GRAPH_ODD_CYCLE_MISSING_EDGE')
            return {
                'schema': REPLAY,
                'disposition': 'CERTIFIED_NON_BIPARTITE_ODD_CYCLE_REPLAYED',
                'mathematical_disposition': 'REFUTED',
                'certificate_sha256': expected_sha,
                'checker_source_sha256': _source_sha256(),
                'is_bipartite': False,
                'odd_cycle_length': len(cyc),
                'solver_shared_logic': False,
                'zero_floats': True,
                'scope': 'EXACT_BIPARTITE_ODD_CYCLE_OBSTRUCTION',
            }
        raise ValueError('GRAPH_BAD_IS_BIPARTITE_FLAG')

    if op == 'max_flow_min_cut':
        s_node = claim['source']
        t_node = claim['sink']
        if not (0 <= s_node < n and 0 <= t_node < n and s_node != t_node):
            raise ValueError('GRAPH_INVALID_ST')
        caps: dict[tuple[int, int], Fraction] = {}
        for u, v, cap in claim['capacities']:
            c_q = _q(cap)
            if not (0 <= u < n and 0 <= v < n and c_q >= 0):
                raise ValueError('GRAPH_INVALID_CAPACITY')
            caps[(u, v)] = caps.get((u, v), Fraction(0)) + c_q
        flow: dict[tuple[int, int], Fraction] = {}
        for u, v, fl in witness['flow_edges']:
            f_q = _q(fl)
            if f_q < 0 or f_q > caps.get((u, v), Fraction(0)):
                raise ValueError('GRAPH_FLOW_CAPACITY_VIOLATED')
            flow[(u, v)] = flow.get((u, v), Fraction(0)) + f_q
        # Flow conservation at all internal vertices
        net = [Fraction(0)] * n
        for (u, v), f_q in flow.items():
            net[u] += f_q
            net[v] -= f_q
        for v in range(n):
            if v not in (s_node, t_node) and net[v] != 0:
                raise ValueError(f'GRAPH_FLOW_CONSERVATION_VIOLATED:{v}')
        flow_val = net[s_node]
        if flow_val != -net[t_node] or flow_val != _q(claim['max_flow']):
            raise ValueError('GRAPH_FLOW_VALUE_MISMATCH')
        cut_s = set(witness['min_cut_s'])
        if s_node not in cut_s or t_node in cut_s or any(not (0 <= v < n) for v in cut_s):
            raise ValueError('GRAPH_INVALID_ST_CUT')
        cut_cap = sum((c_q for (u, v), c_q in caps.items() if u in cut_s and v not in cut_s), Fraction(0))
        if cut_cap != flow_val:
            raise ValueError('GRAPH_STRONG_DUALITY_MISMATCH')
        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_MAX_FLOW_MIN_CUT_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': expected_sha,
            'checker_source_sha256': _source_sha256(),
            'max_flow': [flow_val.numerator, flow_val.denominator],
            'min_cut_capacity': [cut_cap.numerator, cut_cap.denominator],
            'solver_shared_logic': False,
            'zero_floats': True,
            'replay_accepted': True,
            'scope': 'EXACT_MAX_FLOW_MIN_CUT_STRONG_DUALITY',
        }

    raise ValueError(f'UNKNOWN_GRAPH_OP:{op}')


def verify(cert: dict) -> dict:
    try:
        out = _verify_inner(cert)
        out['replay_accepted'] = True
        return out
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_SPECTRAL_GRAPH_CERT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'replay_accepted': False,
        }
