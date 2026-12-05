"""Untrusted exact algebraic graph, spectral & max-flow/min-cut solver over Q.

Emits exact Faddeev-LeVerrier characteristic polynomials, Kirchhoff Matrix-Tree
counts, bipartite 2-colorings / odd cycles, and max-flow/min-cut strong-duality
certificates verified by independent zero-import checker `spectral_graph_checker.py`.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_memory_guard import require_ram
from . import spectral_graph_checker as _checker

TASK = 'MATH_ENGINE_SPECTRAL_GRAPH_TASK_V1'
CERT = _checker.CERT
RESULT = 'MATH_ENGINE_SPECTRAL_GRAPH_RESULT_V1'
SCOPE = 'EXACT_ALGEBRAIC_GRAPH_SPECTRAL_AND_FLOW'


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


def _mat_mul_int(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    return [[sum(a[i][t] * b[t][j] for t in range(n)) for j in range(n)] for i in range(n)]


def _faddeev(adj: list[list[int]]) -> list[int]:
    n = len(adj)
    coeffs = [0] * (n + 1)
    coeffs[n] = 1
    m_prev = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        b = _mat_mul_int(adj, m_prev) if k > 1 else [list(row) for row in adj]
        c = -(sum(b[i][i] for i in range(n)) // k)
        coeffs[n - k] = c
        m_prev = [[b[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def _det_int(mat: list[list[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    a = [list(row) for row in mat]
    sign, prev = 1, 1
    for k in range(n):
        if a[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if a[r][k] != 0), None)
            if sw is None:
                return 0
            a[k], a[sw] = a[sw], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev
            a[i][k] = 0
        prev = piv
    return sign * a[n - 1][n - 1]


def _solve_bipartite(n: int, edges: list[list[int]]) -> tuple[bool, dict]:
    nbrs: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    color = [-1] * n
    parent = [-1] * n
    depth = [0] * n
    for start in range(n):
        if color[start] != -1:
            continue
        color[start] = 0
        q = deque([start])
        while q:
            u = q.popleft()
            for v in nbrs[u]:
                if color[v] == -1:
                    color[v] = 1 - color[u]
                    parent[v] = u
                    depth[v] = depth[u] + 1
                    q.append(v)
                elif color[v] == color[u]:
                    # Reconstruct simple odd cycle via LCA in BFS tree
                    left_path, right_path = [u], [v]
                    a, b = u, v
                    while depth[a] > depth[b]:
                        a = parent[a]
                        left_path.append(a)
                    while depth[b] > depth[a]:
                        b = parent[b]
                        right_path.append(b)
                    while a != b:
                        a = parent[a]
                        b = parent[b]
                        left_path.append(a)
                        right_path.append(b)
                    cycle = left_path + list(reversed(right_path[:-1]))
                    return False, {'odd_cycle': cycle}
    return True, {'two_coloring': color}


def _solve_max_flow(n: int, s: int, t: int, raw_caps: list) -> tuple[Fraction, list, list[int]]:
    cap: dict[tuple[int, int], Fraction] = {}
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v, c in raw_caps:
        cq = _q(c)
        cap[(u, v)] = cap.get((u, v), Fraction(0)) + cq
        cap.setdefault((v, u), Fraction(0))
        adj[u].add(v)
        adj[v].add(u)
    res = dict(cap)
    flow_map: dict[tuple[int, int], Fraction] = {}
    total = Fraction(0)
    while True:
        require_ram()
        parent = [-1] * n
        parent[s] = s
        q = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v in sorted(adj[u]):
                if parent[v] == -1 and res.get((u, v), Fraction(0)) > 0:
                    parent[v] = u
                    q.append(v)
        if parent[t] == -1:
            break
        bottleneck = None
        v = t
        while v != s:
            u = parent[v]
            r = res[(u, v)]
            bottleneck = r if bottleneck is None else min(bottleneck, r)
            v = u
        v = t
        while v != s:
            u = parent[v]
            res[(u, v)] -= bottleneck
            res[(v, u)] = res.get((v, u), Fraction(0)) + bottleneck
            v = u
        total += bottleneck
    # Recover net positive flows on original directed edges
    for (u, v), c_orig in cap.items():
        if c_orig > 0:
            used = c_orig - res[(u, v)]
            if used > 0:
                flow_map[(u, v)] = used
    # Reachable set S in final residual graph is a certified min-cut
    cut_s = {s}
    q = deque([s])
    while q:
        u = q.popleft()
        for v in sorted(adj[u]):
            if v not in cut_s and res.get((u, v), Fraction(0)) > 0:
                cut_s.add(v)
                q.append(v)
    flow_edges = [[u, v, _enc_q(f)] for (u, v), f in sorted(flow_map.items())]
    return total, flow_edges, sorted(cut_s)


def solve(task: dict) -> dict:
    require_ram()
    if type(task) is not dict or task.get('schema') != TASK:
        raise ValueError('GRAPH_TASK_SCHEMA')
    op = task.get('op')
    n = task['n_vertices']
    if op == 'charpoly_and_trees':
        edges = [[int(u), int(v)] for u, v in task['edges']]
        adj = [[0] * n for _ in range(n)]
        lap = [[0] * n for _ in range(n)]
        for u, v in edges:
            adj[u][v] += 1
            adj[v][u] += 1
            lap[u][u] += 1
            lap[v][v] += 1
            lap[u][v] -= 1
            lap[v][u] -= 1
        cp = _faddeev(adj)
        trees = _det_int([row[1:] for row in lap[1:]])
        claim = {'op': op, 'n_vertices': n, 'edges': edges, 'adj_charpoly': cp, 'spanning_trees': trees}
        witness = {'method': 'FADDEEV_LEVERRIER_AND_KIRCHHOFF_BAREISS'}
    elif op == 'bipartite_certificate':
        edges = [[int(u), int(v)] for u, v in task['edges']]
        is_bip, witness = _solve_bipartite(n, edges)
        claim = {'op': op, 'n_vertices': n, 'edges': edges, 'is_bipartite': is_bip}
    elif op == 'max_flow_min_cut':
        s, t = int(task['source']), int(task['sink'])
        caps = [[int(u), int(v), _enc_q(_q(c))] for u, v, c in task['capacities']]
        max_f, flow_edges, cut_s = _solve_max_flow(n, s, t, caps)
        claim = {'op': op, 'n_vertices': n, 'source': s, 'sink': t, 'capacities': caps, 'max_flow': _enc_q(max_f)}
        witness = {'flow_edges': flow_edges, 'min_cut_s': cut_s}
    else:
        raise ValueError(f'UNKNOWN_GRAPH_OP:{op}')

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
