"""Phase 4 (DUD-Q04): Independent fail-closed v0 replay checker for math_qsim.

STRICT SOLVER / CHECKER SEPARATION:
  - ZERO imports from qsim_pauli, qsim_dla, qsim_propagate, qsim_trotter, or math_qsim.
  - Re-implements symplectic Pauli algebra, Clifford conjugation, exact rational Taylor
    cos/sin enclosures, symbolic trig ring Q[i, c_k, s_k]/(c_k^2+s_k^2-1), DLA closure
    and adjoint Taylor verification, Heisenberg Pauli propagation with exact dropped
    1-norm accounting, and 1st/2nd-order Suzuki-Trotter + Duhamel uncertainty bounds
    completely from scratch.
  - SHA-256 pins bytes/claims only; independent mathematical replay is the sole authority.
  - Fails closed on any single-bit tamper, omitted dropped Pauli term, incomplete DLA
    basis, non-Hermitian term, or non-unitary rotation violating c^2 + s^2 = 1.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from math import factorial, isqrt, lcm
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram

PAULI_CERT = 'MATH_ENGINE_QSIM_PAULI_CERT_V1'
DLA_CERT = 'MATH_ENGINE_QSIM_DLA_CERT_V1'
PROP_CERT = 'MATH_ENGINE_QSIM_PROP_CERT_V1'
TROTTER_CERT = 'MATH_ENGINE_QSIM_TROTTER_CERT_V1'

ALL_CERT_SCHEMAS = frozenset({PAULI_CERT, DLA_CERT, PROP_CERT, TROTTER_CERT})
REPLAY_RESULT = 'MATH_ENGINE_QSIM_REPLAY_V1'

# Exact Pell convergent for 1/sqrt(2) used by T-gate replay (verified directly below)
_R_T_APPROX = Fraction(470832, 665857)
_R_T_DEFECT = Fraction(5, 14 * 665857 * 665857)


# ---------------------------------------------------------------------------
# Independent Canonical Serialization & Strict Validation Helpers
# ---------------------------------------------------------------------------

def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _self_sha256() -> str:
    return sha256(Path(__file__).read_bytes()).hexdigest()


def _req(cond: bool, code: str) -> None:
    if not cond:
        raise ValueError(code)


def _rat(raw, code: str = 'QSIM_REPLAY_BAD_RAT') -> Fraction:
    _req(isinstance(raw, list) and len(raw) == 2, code)
    n, d = raw
    _req(type(n) is int and type(d) is int and d > 0, code)
    f = Fraction(n, d)
    _req(f.numerator == n and f.denominator == d, code + '_NONCANONICAL')
    return f


def _hex_mask(raw, n_qubits: int, code: str = 'QSIM_REPLAY_BAD_MASK') -> int:
    _req(type(raw) is str and raw.startswith('0x'), code)
    val = int(raw, 16)
    _req(hex(val) == raw, code + '_NONCANONICAL')
    limit = (1 << n_qubits) - 1
    _req(0 <= val <= limit, code + '_RANGE')
    return val


# ---------------------------------------------------------------------------
# Independent Bit-Packed Symplectic Pauli Algebra
# ---------------------------------------------------------------------------

def _symp_commutes(x1: int, z1: int, x2: int, z2: int) -> bool:
    return (((x1 & z2) ^ (z1 & x2)).bit_count() & 1) == 0


def _symp_mul(x1: int, z1: int, x2: int, z2: int) -> tuple[int, int, int]:
    x3 = x1 ^ x2
    z3 = z1 ^ z2
    delta = (
        (x1 & z1).bit_count()
        + (x2 & z2).bit_count()
        + 2 * (z1 & x2).bit_count()
        - (x3 & z3).bit_count()
    ) & 3
    return x3, z3, delta


def _symp_weight(xm: int, zm: int) -> int:
    return (xm | zm).bit_count()


def _symp_skew_comm(x1: int, z1: int, x2: int, z2: int) -> tuple[int, int, int] | None:
    if _symp_commutes(x1, z1, x2, z2):
        return None
    x3, z3, delta = _symp_mul(x1, z1, x2, z2)
    if delta == 1:
        return x3, z3, -2
    if delta == 3:
        return x3, z3, 2
    raise ValueError('QSIM_REPLAY_SYMPLECTIC_INVARIANT')


def _conj_clifford(gate: str, qubits: list[int], xm: int, zm: int) -> tuple[int, int, int]:
    if gate == 'I':
        return xm, zm, 1
    if gate in ('X', 'Y', 'Z'):
        b = 1 << qubits[0]
        hx, hz = bool(xm & b), bool(zm & b)
        if gate == 'X':
            return xm, zm, (-1 if hz else 1)
        if gate == 'Z':
            return xm, zm, (-1 if hx else 1)
        return xm, zm, (-1 if (hx ^ hz) else 1)
    if gate == 'H':
        b = 1 << qubits[0]
        hx, hz = bool(xm & b), bool(zm & b)
        nx = (xm & ~b) | (b if hz else 0)
        nz = (zm & ~b) | (b if hx else 0)
        return nx, nz, (-1 if (hx and hz) else 1)
    if gate == 'S':
        b = 1 << qubits[0]
        hx, hz = bool(xm & b), bool(zm & b)
        if not hx:
            return xm, zm, 1
        return (xm, zm | b, -1) if not hz else (xm, zm & ~b, 1)
    if gate == 'SDG':
        b = 1 << qubits[0]
        hx, hz = bool(xm & b), bool(zm & b)
        if not hx:
            return xm, zm, 1
        return (xm, zm | b, 1) if not hz else (xm, zm & ~b, -1)
    if gate in ('CNOT', 'CX'):
        c, t = qubits
        bc, bt = 1 << c, 1 << t
        xc = 1 if (xm & bc) else 0
        zc = 1 if (zm & bc) else 0
        xt = 1 if (xm & bt) else 0
        zt = 1 if (zm & bt) else 0
        sgn = -1 if (xc & zt & (xt ^ zc ^ 1)) else 1
        return xm ^ (bt if xc else 0), zm ^ (bc if zt else 0), sgn
    if gate == 'CZ':
        a, b = qubits
        ba, bb = 1 << a, 1 << b
        xa = 1 if (xm & ba) else 0
        za = 1 if (zm & ba) else 0
        xb = 1 if (xm & bb) else 0
        zb = 1 if (zm & bb) else 0
        sgn = -1 if (xa & xb & (za ^ zb)) else 1
        return xm, zm ^ (ba if xb else 0) ^ (bb if xa else 0), sgn
    if gate == 'SWAP':
        a, b = qubits
        ba, bb = 1 << a, 1 << b
        nx = xm ^ ((ba | bb) if (bool(xm & ba) != bool(xm & bb)) else 0)
        nz = zm ^ ((ba | bb) if (bool(zm & ba) != bool(zm & bb)) else 0)
        return nx, nz, 1
    raise ValueError('QSIM_REPLAY_UNKNOWN_CLIFFORD:' + str(gate))


def _build_independent_c1():
    def step(st, gen):
        out = []
        for p, s in st:
            xm = 1 if p in (1, 2) else 0
            zm = 1 if p in (2, 3) else 0
            nx, nz, ds = _conj_clifford(gen, [0], xm, zm)
            np_ = 2 if (nx and nz) else (1 if nx else 3)
            out.append((np_, s * ds))
        return tuple(out)

    ident = ((1, 1), (2, 1), (3, 1))
    vis = {ident: ()}
    q = [ident]
    while q:
        cur = q.pop(0)
        w = vis[cur]
        for gen in ('H', 'S'):
            nxt = step(cur, gen)
            if nxt not in vis:
                vis[nxt] = w + (gen,)
                q.append(nxt)
    states = sorted(vis.keys(), key=lambda st: (len(vis[st]), vis[st]))
    st_id = {st: i for i, st in enumerate(states)}
    inv = []
    for st in states:
        m = [None, None, None]
        for src_idx, (dst_p, sgn) in enumerate(st):
            m[dst_p - 1] = (src_idx + 1, sgn)
        inv.append(st_id[tuple(m)])
    return states, inv


_C1_STATES, _C1_INV = _build_independent_c1()


def _apply_c1_indep(cid: int, q: int, xm: int, zm: int) -> tuple[int, int, int]:
    _req(type(cid) is int and 0 <= cid < 24, 'QSIM_REPLAY_BAD_C1_ID')
    if cid == 0:
        return xm, zm, 1
    b = 1 << q
    hx = 1 if (xm & b) else 0
    hz = 1 if (zm & b) else 0
    if hx == 0 and hz == 0:
        return xm, zm, 1
    pin = 2 if (hx and hz) else (1 if hx else 3)
    pout, sgn = _C1_STATES[cid][pin - 1]
    nx = (xm & ~b) | (b if pout in (1, 2) else 0)
    nz = (zm & ~b) | (b if pout in (2, 3) else 0)
    return nx, nz, sgn


# ---------------------------------------------------------------------------
# Independent Certified Rational Interval & Taylor cos / sin
# ---------------------------------------------------------------------------

def _iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def _iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def _iv_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def _iv_scale(a: tuple[Fraction, Fraction], q: Fraction) -> tuple[Fraction, Fraction]:
    return (a[0] * q, a[1] * q) if q >= 0 else (a[1] * q, a[0] * q)


def _iv_pow(a: tuple[Fraction, Fraction], k: int) -> tuple[Fraction, Fraction]:
    if k == 0:
        return (Fraction(1), Fraction(1))
    if k == 1:
        return a
    if k % 2 == 0 and a[0] <= 0 <= a[1]:
        return (Fraction(0), max(a[0] ** k, a[1] ** k))
    p0, p1 = a[0] ** k, a[1] ** k
    return (min(p0, p1), max(p0, p1))


def _indep_cos_sin_iv(theta: Fraction, order: int) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    _req(type(order) is int and 1 <= order <= 64, 'QSIM_REPLAY_BAD_TRIG_ORDER')
    if theta == 0:
        return (Fraction(1), Fraction(1)), (Fraction(0), Fraction(0))
    halvings = 0
    red = theta
    while abs(red) > Fraction(1, 2):
        red /= 2
        halvings += 1
    cm = Fraction(0)
    sm = Fraction(0)
    r2 = red * red
    tc = Fraction(1)
    ts = red
    for k in range(order + 1):
        cm += tc
        sm += ts
        if k < order:
            tc = -tc * r2 / ((2 * k + 1) * (2 * k + 2))
            ts = -ts * r2 / ((2 * k + 2) * (2 * k + 3))
    rc = (abs(red) ** (2 * order + 2)) / factorial(2 * order + 2)
    rs = (abs(red) ** (2 * order + 3)) / factorial(2 * order + 3)
    civ = (max(Fraction(-1), cm - rc), min(Fraction(1), cm + rc))
    siv = (max(Fraction(-1), sm - rs), min(Fraction(1), sm + rs))
    for _ in range(halvings):
        nc = _iv_sub(_iv_scale(_iv_pow(civ, 2), Fraction(2)), (Fraction(1), Fraction(1)))
        ns = _iv_scale(_iv_mul(siv, civ), Fraction(2))
        civ = (max(Fraction(-1), nc[0]), min(Fraction(1), nc[1]))
        siv = (max(Fraction(-1), ns[0]), min(Fraction(1), ns[1]))
    return civ, siv


# ---------------------------------------------------------------------------
# Independent Symbolic Trig Ring Q[i, c_k, s_k] / (c_k^2 + s_k^2 - 1)
# ---------------------------------------------------------------------------

def _gr_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def _gr_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _tp_add(p1: dict, p2: dict) -> dict:
    out = dict(p1)
    for m, c in p2.items():
        nxt = _gr_add(out.get(m, (Fraction(0), Fraction(0))), c)
        if nxt == (Fraction(0), Fraction(0)):
            out.pop(m, None)
        else:
            out[m] = nxt
    return out


def _tp_neg(p: dict) -> dict:
    return {m: (-c[0], -c[1]) for m, c in p.items()}


def _tp_scale(p: dict, q: Fraction) -> dict:
    if q == 0:
        return {}
    return {m: (c[0] * q, c[1] * q) for m, c in p.items()}


def _tp_mul_mon(m1, m2):
    d1 = {v: (cp, sb) for v, cp, sb in m1}
    d2 = {v: (cp, sb) for v, cp, sb in m2}
    acc = [([], 1)]
    for v in sorted(set(d1) | set(d2)):
        c1, s1 = d1.get(v, (0, 0))
        c2, s2 = d2.get(v, (0, 0))
        cp = c1 + c2
        st = s1 + s2
        if st <= 1:
            if cp > 0 or st > 0:
                for lst, _ in acc:
                    lst.append((v, cp, st))
        else:
            nxt = []
            for lst, sgn in acc:
                b1 = list(lst)
                if cp > 0:
                    b1.append((v, cp, 0))
                nxt.append((b1, sgn))
                b2 = list(lst)
                b2.append((v, cp + 2, 0))
                nxt.append((b2, -sgn))
            acc = nxt
    return [(tuple(lst), sgn) for lst, sgn in acc]


def _tp_mul(p1: dict, p2: dict) -> dict:
    if not p1 or not p2:
        return {}
    out = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            pc = _gr_mul(c1, c2)
            for mon, sgn in _tp_mul_mon(m1, m2):
                val = pc if sgn > 0 else (-pc[0], -pc[1])
                nxt = _gr_add(out.get(mon, (Fraction(0), Fraction(0))), val)
                if nxt == (Fraction(0), Fraction(0)):
                    out.pop(mon, None)
                else:
                    out[mon] = nxt
    return out


# ---------------------------------------------------------------------------
# 1. Verify MATH_ENGINE_QSIM_PAULI_CERT_V1
# ---------------------------------------------------------------------------

def _verify_pauli_cert(claim: dict, _witness: dict) -> dict:
    kind = claim.get('kind')
    n = claim.get('n_qubits')
    _req(type(n) is int and n >= 1, 'QSIM_REPLAY_PAULI_N_QUBITS')

    if kind == 'pauli_product_and_commutation':
        p1 = claim['p1']
        p2 = claim['p2']
        x1 = _hex_mask(p1['x_hex'], n)
        z1 = _hex_mask(p1['z_hex'], n)
        ph1 = p1['phase_mod4']
        x2 = _hex_mask(p2['x_hex'], n)
        z2 = _hex_mask(p2['z_hex'], n)
        ph2 = p2['phase_mod4']
        _req(type(ph1) is int and 0 <= ph1 < 4 and type(ph2) is int and 0 <= ph2 < 4, 'QSIM_REPLAY_PHASE')

        x3, z3, delta = _symp_mul(x1, z1, x2, z2)
        ph3 = (ph1 + ph2 + delta) & 3
        comm = _symp_commutes(x1, z1, x2, z2)
        prod = claim['product']
        _req(
            _hex_mask(prod['x_hex'], n) == x3
            and _hex_mask(prod['z_hex'], n) == z3
            and prod['phase_mod4'] == ph3
            and claim['commutes'] is comm
            and claim['weight_p1'] == _symp_weight(x1, z1)
            and claim['weight_p2'] == _symp_weight(x2, z2)
            and claim['weight_product'] == _symp_weight(x3, z3),
            'QSIM_REPLAY_PAULI_PRODUCT_MISMATCH',
        )
        return {'verified_kind': kind, 'n_qubits': n}

    if kind == 'clifford_conjugation':
        gate = claim['gate']
        qubits = claim['qubits']
        _req(type(gate) is str and type(qubits) is list, 'QSIM_REPLAY_CLIFFORD_SPEC')
        for q in qubits:
            _req(type(q) is int and 0 <= q < n, 'QSIM_REPLAY_CLIFFORD_QUBIT')
        pin = claim['input_pauli']
        xin = _hex_mask(pin['x_hex'], n)
        zin = _hex_mask(pin['z_hex'], n)
        phin = pin['phase_mod4']
        _req(type(phin) is int and 0 <= phin < 4, 'QSIM_REPLAY_PHASE')
        nx, nz, sgn = _conj_clifford(gate, qubits, xin, zin)
        nph = (phin + (2 if sgn < 0 else 0)) & 3
        pout = claim['output_pauli']
        _req(
            _hex_mask(pout['x_hex'], n) == nx
            and _hex_mask(pout['z_hex'], n) == nz
            and pout['phase_mod4'] == nph,
            'QSIM_REPLAY_CLIFFORD_CONJ_MISMATCH',
        )
        return {'verified_kind': kind, 'n_qubits': n}

    if kind == 'trig_ring_pythagorean_check':
        c = _rat(claim['cos'], 'QSIM_REPLAY_BAD_COS')
        s = _rat(claim['sin'], 'QSIM_REPLAY_BAD_SIN')
        _req(c * c + s * s == Fraction(1), 'QSIM_REPLAY_NONUNITARY_TRIG_IDENTITY')
        return {'verified_kind': kind, 'n_qubits': n}

    raise ValueError('QSIM_REPLAY_UNKNOWN_PAULI_KIND:' + str(kind))


# ---------------------------------------------------------------------------
# 2. Verify MATH_ENGINE_QSIM_DLA_CERT_V1
# ---------------------------------------------------------------------------

def _verify_dla_cert(claim: dict, witness: dict) -> dict:
    ram = RamProgress()
    _req(claim.get('kind') == 'dla_gsim', 'QSIM_REPLAY_DLA_KIND')
    n = claim.get('n_qubits')
    _req(type(n) is int and n >= 1, 'QSIM_REPLAY_DLA_N_QUBITS')
    closure_mode = claim.get('closure_mode')
    _req(closure_mode in ('dla', 'ad_orbit'), 'QSIM_REPLAY_DLA_CLOSURE_MODE')

    # Parse Hamiltonian (must be strictly real rational coefficients on Hermitian Paulis)
    raw_ham = claim.get('hamiltonian')
    _req(isinstance(raw_ham, list) and len(raw_ham) >= 1, 'QSIM_REPLAY_DLA_EMPTY_HAM')
    gen_coeffs: dict[tuple[int, int], Fraction] = {}
    expected_gens: list[tuple[int, int]] = []
    for item in raw_ham:
        _req(isinstance(item, dict) and set(item.keys()) == {'x_hex', 'z_hex', 'coeff'}, 'QSIM_REPLAY_DLA_HAM_FIELDS')
        xm = _hex_mask(item['x_hex'], n, 'QSIM_REPLAY_DLA_HAM_MASK')
        zm = _hex_mask(item['z_hex'], n, 'QSIM_REPLAY_DLA_HAM_MASK')
        coeff = _rat(item['coeff'], 'QSIM_REPLAY_DLA_NONHERMITIAN_OR_BAD_COEFF')
        if xm == 0 and zm == 0:
            continue
        if (xm, zm) not in gen_coeffs:
            expected_gens.append((xm, zm))
        gen_coeffs[(xm, zm)] = gen_coeffs.get((xm, zm), Fraction(0)) + coeff

    # Verify unique_generators match Hamiltonian exactly
    w_gens = witness.get('unique_generators')
    _req(isinstance(w_gens, list) and len(w_gens) == len(expected_gens), 'QSIM_REPLAY_DLA_GEN_COUNT')
    parsed_gens = []
    for pair in w_gens:
        _req(isinstance(pair, list) and len(pair) == 2, 'QSIM_REPLAY_DLA_GEN_PAIR')
        parsed_gens.append((_hex_mask(pair[0], n), _hex_mask(pair[1], n)))
    _req(parsed_gens == expected_gens, 'QSIM_REPLAY_DLA_GEN_MISMATCH')

    # Parse basis (must be distinct non-identity Hermitian Paulis)
    w_basis = witness.get('basis')
    _req(isinstance(w_basis, list), 'QSIM_REPLAY_DLA_BASIS_LIST')
    dim = len(w_basis)
    _req(claim.get('dla_dimension') == dim, 'QSIM_REPLAY_DLA_DIM_MISMATCH')
    basis: list[tuple[int, int]] = []
    mask_to_idx: dict[tuple[int, int], int] = {}
    for idx, pair in enumerate(w_basis):
        ram.tick()
        _req(isinstance(pair, list) and len(pair) == 2, 'QSIM_REPLAY_DLA_BASIS_PAIR')
        key = (_hex_mask(pair[0], n), _hex_mask(pair[1], n))
        _req(key != (0, 0), 'QSIM_REPLAY_DLA_IDENTITY_IN_BASIS')
        _req(key not in mask_to_idx, 'QSIM_REPLAY_DLA_DUPLICATE_BASIS')
        mask_to_idx[key] = idx
        basis.append(key)

    # Parse observable if present
    obs_terms: list[tuple[int, int, Fraction]] | None = None
    raw_obs = claim.get('observable')
    if raw_obs is not None:
        _req(isinstance(raw_obs, list) and len(raw_obs) >= 1, 'QSIM_REPLAY_DLA_OBS_LIST')
        obs_terms = []
        for item in raw_obs:
            _req(isinstance(item, dict) and set(item.keys()) == {'x_hex', 'z_hex', 'coeff'}, 'QSIM_REPLAY_DLA_OBS_FIELDS')
            xm = _hex_mask(item['x_hex'], n)
            zm = _hex_mask(item['z_hex'], n)
            coeff = _rat(item['coeff'], 'QSIM_REPLAY_DLA_OBS_COEFF')
            obs_terms.append((xm, zm, coeff))

    # 1) Soundness of basis: every basis element must be derived from generators (or seeds) via earlier brackets
    parents = witness.get('parents')
    _req(isinstance(parents, list) and len(parents) == dim, 'QSIM_REPLAY_DLA_PARENTS_LEN')
    if closure_mode == 'dla':
        # Every generator must be in the basis
        for g_key in parsed_gens:
            _req(g_key in mask_to_idx, 'QSIM_REPLAY_DLA_GENERATOR_MISSING_FROM_BASIS')
    else:
        _req(obs_terms is not None, 'QSIM_REPLAY_ORBIT_OBS_REQUIRED')
        obs_seeds = [(xm, zm) for xm, zm, c in obs_terms if not (xm == 0 and zm == 0) and c != 0]
        for s_key in obs_seeds:
            _req(s_key in mask_to_idx, 'QSIM_REPLAY_ORBIT_SEED_MISSING_FROM_BASIS')

    for idx, pinfo in enumerate(parents):
        ram.tick()
        _req(isinstance(pinfo, dict) and 'kind' in pinfo, 'QSIM_REPLAY_DLA_PARENT_SPEC')
        pk = pinfo['kind']
        if pk == 'generator':
            _req(closure_mode == 'dla', 'QSIM_REPLAY_DLA_PARENT_MODE')
            gi = pinfo.get('gen_index')
            _req(type(gi) is int and 0 <= gi < len(parsed_gens), 'QSIM_REPLAY_DLA_PARENT_GEN_IDX')
            _req(basis[idx] == parsed_gens[gi], 'QSIM_REPLAY_DLA_PARENT_GEN_MISMATCH')
        elif pk == 'seed':
            _req(closure_mode == 'ad_orbit' and obs_terms is not None, 'QSIM_REPLAY_ORBIT_PARENT_MODE')
            obs_seeds = [(xm, zm) for xm, zm, c in obs_terms if not (xm == 0 and zm == 0) and c != 0]
            si = pinfo.get('seed_index')
            _req(type(si) is int and 0 <= si < len(obs_seeds), 'QSIM_REPLAY_ORBIT_SEED_IDX')
            _req(basis[idx] == obs_seeds[si], 'QSIM_REPLAY_ORBIT_SEED_MISMATCH')
        elif pk == 'bracket':
            gi = pinfo.get('gen_index')
            pi = pinfo.get('parent_idx')
            cf = pinfo.get('coeff')
            _req(type(gi) is int and 0 <= gi < len(parsed_gens), 'QSIM_REPLAY_DLA_BRACKET_GEN')
            _req(type(pi) is int and 0 <= pi < idx, 'QSIM_REPLAY_DLA_BRACKET_ORDER')
            gx, gz = parsed_gens[gi]
            px, pz = basis[pi]
            res = _symp_skew_comm(gx, gz, px, pz)
            _req(res is not None, 'QSIM_REPLAY_DLA_BRACKET_ZERO')
            nx, nz, ncf = res
            _req((nx, nz) == basis[idx] and ncf == cf, 'QSIM_REPLAY_DLA_BRACKET_MISMATCH')
        else:
            raise ValueError('QSIM_REPLAY_DLA_UNKNOWN_PARENT_KIND:' + str(pk))

    # 2) Completeness / Lie closure: [i G_k, i B_b] must stay inside basis for ALL (k, b) AND match gen_adjoint!
    w_adj = witness.get('gen_adjoint')
    _req(isinstance(w_adj, list) and len(w_adj) == len(parsed_gens), 'QSIM_REPLAY_DLA_ADJ_LEN')
    recomputed_adj: list[list[list[int]]] = []
    for g_idx, (gx, gz) in enumerate(parsed_gens):
        entries = []
        for b_idx, (bx, bz) in enumerate(basis):
            ram.tick()
            res = _symp_skew_comm(gx, gz, bx, bz)
            if res is not None:
                nx, nz, cf = res
                c_idx = mask_to_idx.get((nx, nz))
                _req(c_idx is not None, 'QSIM_REPLAY_DLA_INCOMPLETE_BASIS_MISSING_COMMUTATOR')
                entries.append([b_idx, c_idx, cf])
        _req(w_adj[g_idx] == entries, 'QSIM_REPLAY_DLA_ADJ_MISMATCH')
        recomputed_adj.append(entries)

    # 3) If full pairwise structure constants are attached, verify EVERY entry and completeness for a < b!
    w_fsc = witness.get('full_structure_constants')
    if w_fsc is not None:
        _req(isinstance(w_fsc, list), 'QSIM_REPLAY_DLA_FSC_LIST')
        expected_fsc = []
        for a_idx in range(dim):
            ax, az = basis[a_idx]
            for b_idx in range(a_idx + 1, dim):
                ram.tick()
                bx, bz = basis[b_idx]
                res = _symp_skew_comm(ax, az, bx, bz)
                if res is not None:
                    nx, nz, cf = res
                    c_idx = mask_to_idx.get((nx, nz))
                    _req(c_idx is not None, 'QSIM_REPLAY_DLA_FSC_MISSING_BASIS')
                    expected_fsc.append([a_idx, b_idx, c_idx, cf])
        _req(w_fsc == expected_fsc, 'QSIM_REPLAY_DLA_FSC_MISMATCH')

    # 4) Independently replay sparse integer adjoint Taylor evolution if present
    evo = claim.get('evolution')
    if evo is not None:
        _req(obs_terms is not None and claim.get('time') is not None, 'QSIM_REPLAY_DLA_EVO_INPUTS')
        time_t = _rat(claim['time'], 'QSIM_REPLAY_DLA_TIME')
        order_k = evo.get('taylor_order_used')
        _req(type(order_k) is int and 0 <= order_k <= 200, 'QSIM_REPLAY_DLA_ORDER')

        identity_const = Fraction(0)
        e0_frac: dict[int, Fraction] = {}
        for xm, zm, c in obs_terms:
            if c == 0:
                continue
            if xm == 0 and zm == 0:
                identity_const += c
                continue
            idx = mask_to_idx.get((xm, zm))
            _req(idx is not None, 'QSIM_REPLAY_DLA_OBS_NOT_IN_BASIS')
            e0_frac[idx] = e0_frac.get(idx, Fraction(0)) + c

        t_mat: dict[tuple[int, int], Fraction] = {}
        for g_idx, g_key in enumerate(parsed_gens):
            alpha = gen_coeffs.get(g_key, Fraction(0))
            if alpha == 0:
                continue
            scale = time_t * alpha
            for b_idx, c_idx, cf in recomputed_adj[g_idx]:
                val = scale * cf
                if val != 0:
                    nxt = t_mat.get((c_idx, b_idx), Fraction(0)) + val
                    if nxt == 0:
                        t_mat.pop((c_idx, b_idx), None)
                    else:
                        t_mat[(c_idx, b_idx)] = nxt

        # Independently verify skew-symmetry A^T = -A (guarantees ||exp(s A)||_2 = 1!)
        for (r_i, c_i), val in t_mat.items():
            _req(t_mat.get((c_i, r_i), Fraction(0)) == -val, 'QSIM_REPLAY_DLA_ADJOINT_NOT_SKEW_SYMMETRIC')

        D = 1
        for val in t_mat.values():
            D = lcm(D, val.denominator)
        m_cols: list[list[tuple[int, int]]] = [[] for _ in range(dim)]
        for (c_idx, b_idx), val in t_mat.items():
            iv = (val * D).numerator
            if iv != 0:
                m_cols[b_idx].append((c_idx, iv))

        D0 = 1
        for val in e0_frac.values():
            D0 = lcm(D0, val.denominator)
        w_cur = {idx: (val * D0).numerator for idx, val in e0_frac.items() if val != 0}
        diag_set = {idx for idx, (xm, _zm) in enumerate(basis) if xm == 0}
        n_diag = len(diag_set)
        _req(evo.get('n_diag_basis') == n_diag, 'QSIM_REPLAY_DLA_NDIAG_MISMATCH')

        exp_hat = identity_const
        d_pow = 1
        k_fact = 1
        for k in range(order_k + 1):
            ram.tick()
            p_k = sum(val for idx, val in w_cur.items() if idx in diag_set)
            if p_k != 0:
                exp_hat += Fraction(p_k, D0 * d_pow * k_fact)
            w_next: dict[int, int] = {}
            for b_idx, val in w_cur.items():
                for c_idx, m_cb in m_cols[b_idx]:
                    nv = w_next.get(c_idx, 0) + m_cb * val
                    if nv == 0:
                        w_next.pop(c_idx, None)
                    else:
                        w_next[c_idx] = nv
            w_cur = w_next
            d_pow *= D
            k_fact *= (k + 1)

        if not w_cur:
            rem_bound = Fraction(0)
        else:
            prod_sq = n_diag * sum(v * v for v in w_cur.values())
            rf = isqrt(prod_sq)
            rc = rf if rf * rf == prod_sq else rf + 1
            rem_bound = Fraction(rc, D0 * d_pow * k_fact)

        obs_l1 = sum((abs(c) for _, _, c in obs_terms), Fraction(0))
        lo = max(-obs_l1, exp_hat - rem_bound)
        hi = min(obs_l1, exp_hat + rem_bound)

        _req(_rat(evo['exact_midpoint']) == exp_hat, 'QSIM_REPLAY_DLA_MIDPOINT_MISMATCH')
        _req(_rat(evo['remainder_bound']) == rem_bound, 'QSIM_REPLAY_DLA_REMAINDER_MISMATCH')
        _req(_rat(evo['interval']['lo']) == lo and _rat(evo['interval']['hi']) == hi, 'QSIM_REPLAY_DLA_INTERVAL_MISMATCH')

    return {
        'verified_kind': 'dla_gsim',
        'n_qubits': n,
        'dla_dimension': dim,
        'closure_verified_via_jacobi': True,
        'full_structure_constants_verified': w_fsc is not None,
    }


# ---------------------------------------------------------------------------
# 3. Verify MATH_ENGINE_QSIM_PROP_CERT_V1
# ---------------------------------------------------------------------------

def _validate_gate_indep(n: int, gate: dict) -> None:
    _req(isinstance(gate, dict) and 'kind' in gate, 'QSIM_REPLAY_GATE_DICT')
    kind = gate['kind']
    if kind == 'clifford':
        _req(set(gate.keys()) == {'kind', 'gate', 'qubits'}, 'QSIM_REPLAY_CLIFFORD_FIELDS')
        g = gate['gate']
        qs = gate['qubits']
        _req(isinstance(qs, list), 'QSIM_REPLAY_CLIFFORD_QUBITS')
        for q in qs:
            _req(type(q) is int and 0 <= q < n, 'QSIM_REPLAY_GATE_QUBIT_RANGE')
        if g in ('I', 'X', 'Y', 'Z', 'H', 'S', 'SDG'):
            _req(len(qs) == 1, 'QSIM_REPLAY_1Q_ARITY')
        elif g in ('CNOT', 'CX', 'CZ', 'SWAP'):
            _req(len(qs) == 2 and qs[0] != qs[1], 'QSIM_REPLAY_2Q_ARITY')
        else:
            raise ValueError('QSIM_REPLAY_UNKNOWN_CLIFFORD_GATE')
    elif kind == 'pauli_rot':
        _req(set(gate.keys()) == {'kind', 'x_hex', 'z_hex', 'theta'}, 'QSIM_REPLAY_PROT_FIELDS')
        _hex_mask(gate['x_hex'], n)
        _hex_mask(gate['z_hex'], n)
        _rat(gate['theta'], 'QSIM_REPLAY_PROT_THETA')
    elif kind == 'pauli_rot_exact':
        _req(set(gate.keys()) == {'kind', 'x_hex', 'z_hex', 'cos', 'sin'}, 'QSIM_REPLAY_PROT_EXACT_FIELDS')
        _hex_mask(gate['x_hex'], n)
        _hex_mask(gate['z_hex'], n)
        c = _rat(gate['cos'], 'QSIM_REPLAY_PROT_EXACT_COS')
        s = _rat(gate['sin'], 'QSIM_REPLAY_PROT_EXACT_SIN')
        _req(c * c + s * s == Fraction(1), 'QSIM_REPLAY_NONUNITARY_ROTATION_C2_PLUS_S2_NEQ_1')
    elif kind == 't_gate':
        _req(set(gate.keys()) == {'kind', 'qubit'}, 'QSIM_REPLAY_TGATE_FIELDS')
        _req(type(gate['qubit']) is int and 0 <= gate['qubit'] < n, 'QSIM_REPLAY_TGATE_QUBIT')
    elif kind == 'depolarizing':
        _req(set(gate.keys()) == {'kind', 'qubits', 'p'}, 'QSIM_REPLAY_DEPOL_FIELDS')
        p = _rat(gate['p'])
        _req(Fraction(0) <= p <= Fraction(3, 4), 'QSIM_REPLAY_DEPOL_P_RANGE')
        if gate['qubits'] != 'all':
            _req(isinstance(gate['qubits'], list), 'QSIM_REPLAY_DEPOL_QUBITS')
            for q in gate['qubits']:
                _req(type(q) is int and 0 <= q < n, 'QSIM_REPLAY_DEPOL_QUBIT_RANGE')
    elif kind == 'dephasing':
        _req(set(gate.keys()) == {'kind', 'qubits', 'p'}, 'QSIM_REPLAY_DEPH_FIELDS')
        p = _rat(gate['p'])
        _req(Fraction(0) <= p <= Fraction(1, 2), 'QSIM_REPLAY_DEPH_P_RANGE')
        if gate['qubits'] != 'all':
            _req(isinstance(gate['qubits'], list), 'QSIM_REPLAY_DEPH_QUBITS')
            for q in gate['qubits']:
                _req(type(q) is int and 0 <= q < n, 'QSIM_REPLAY_DEPH_QUBIT_RANGE')
    elif kind == 'pauli_damping':
        _req(set(gate.keys()) == {'kind', 'gamma'}, 'QSIM_REPLAY_DAMP_FIELDS')
        g = _rat(gate['gamma'])
        _req(Fraction(0) <= g <= Fraction(1), 'QSIM_REPLAY_DAMP_GAMMA_RANGE')
    else:
        raise ValueError('QSIM_REPLAY_UNKNOWN_GATE_KIND:' + str(kind))


def _verify_prop_cert(claim: dict, witness: dict) -> dict:
    ram = RamProgress()
    _req(claim.get('kind') == 'pauli_propagation', 'QSIM_REPLAY_PROP_KIND')
    n = claim.get('n_qubits')
    _req(type(n) is int and n >= 1, 'QSIM_REPLAY_PROP_N_QUBITS')
    gates = claim.get('gates')
    _req(isinstance(gates, list), 'QSIM_REPLAY_PROP_GATES')
    for g in gates:
        _validate_gate_indep(n, g)

    raw_obs = claim.get('observable')
    _req(isinstance(raw_obs, list) and len(raw_obs) >= 1, 'QSIM_REPLAY_PROP_OBS')
    obs_terms: list[tuple[int, int, Fraction]] = []
    for item in raw_obs:
        _req(isinstance(item, dict) and set(item.keys()) == {'x_hex', 'z_hex', 'coeff'}, 'QSIM_REPLAY_PROP_OBS_FIELDS')
        xm = _hex_mask(item['x_hex'], n)
        zm = _hex_mask(item['z_hex'], n)
        c = _rat(item['coeff'], 'QSIM_REPLAY_PROP_NONHERMITIAN_OBS_COEFF')
        obs_terms.append((xm, zm, c))

    policy = claim.get('policy')
    _req(isinstance(policy, dict), 'QSIM_REPLAY_PROP_POLICY')
    mode = policy.get('mode')
    _req(mode in ('rational', 'symbolic'), 'QSIM_REPLAY_PROP_MODE')
    trig_order = policy.get('trig_order')
    _req(type(trig_order) is int and 1 <= trig_order <= 64, 'QSIM_REPLAY_PROP_TRIG_ORDER')

    # Verify Pell convergent bound for T-gate independently: 2*p^2 - q^2 == -1 and r >= 7/10
    _req(_R_T_APPROX >= Fraction(7, 10), 'QSIM_REPLAY_TGATE_BOUND')
    _req(abs(_R_T_APPROX * _R_T_APPROX - Fraction(1, 2)) * Fraction(5, 7) <= _R_T_DEFECT, 'QSIM_REPLAY_TGATE_DEFECT')

    if mode == 'symbolic':
        state: dict[tuple[int, int], dict] = {}
        for xm, zm, c in obs_terms:
            if c != 0:
                state[(xm, zm)] = _tp_add(state.get((xm, zm), {}), {(): (c, Fraction(0))})
                if not state[(xm, zm)]:
                    state.pop((xm, zm), None)
        angle_map: dict[str, Fraction] = {}
        theta_to_var: dict[Fraction, str] = {}
        for gate in reversed(gates):
            ram.tick()
            kind = gate['kind']
            if kind == 'clifford':
                nxt = {}
                for (qx, qz), poly in state.items():
                    nx, nz, sgn = _conj_clifford(gate['gate'], gate['qubits'], qx, qz)
                    t = poly if sgn > 0 else _tp_neg(poly)
                    nxt[(nx, nz)] = _tp_add(nxt.get((nx, nz), {}), t)
                    if not nxt[(nx, nz)]:
                        nxt.pop((nx, nz), None)
                state = nxt
            elif kind == 'pauli_rot':
                th = _rat(gate['theta'])
                if th not in theta_to_var:
                    vid = f'th_{len(theta_to_var)}'
                    theta_to_var[th] = vid
                    angle_map[vid] = th
                vid = theta_to_var[th]
                cp = {((vid, 1, 0),): (Fraction(1), Fraction(0))}
                sp = {((vid, 0, 1),): (Fraction(1), Fraction(0))}
                rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
                nxt = {}
                for (qx, qz), poly in state.items():
                    if _symp_commutes(rx, rz, qx, qz):
                        nxt[(qx, qz)] = _tp_add(nxt.get((qx, qz), {}), poly)
                    else:
                        tx, tz, delta = _symp_mul(rx, rz, qx, qz)
                        nxt[(qx, qz)] = _tp_add(nxt.get((qx, qz), {}), _tp_mul(poly, cp))
                        br = _tp_mul(poly, sp)
                        if delta == 1:
                            br = _tp_neg(br)
                        nxt[(tx, tz)] = _tp_add(nxt.get((tx, tz), {}), br)
                state = {k: v for k, v in nxt.items() if v}
            elif kind == 'pauli_rot_exact':
                cv, sv = _rat(gate['cos']), _rat(gate['sin'])
                rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
                nxt = {}
                for (qx, qz), poly in state.items():
                    if _symp_commutes(rx, rz, qx, qz):
                        nxt[(qx, qz)] = _tp_add(nxt.get((qx, qz), {}), poly)
                    else:
                        tx, tz, delta = _symp_mul(rx, rz, qx, qz)
                        nxt[(qx, qz)] = _tp_add(nxt.get((qx, qz), {}), _tp_scale(poly, cv))
                        br = _tp_scale(poly, -sv if delta == 1 else sv)
                        nxt[(tx, tz)] = _tp_add(nxt.get((tx, tz), {}), br)
                state = {k: v for k, v in nxt.items() if v}
            elif kind == 'depolarizing':
                lam = Fraction(1) - Fraction(4, 3) * _rat(gate['p'])
                qmask = ((1 << n) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
                state = {
                    (qx, qz): (_tp_scale(poly, lam ** (((qx | qz) & qmask).bit_count())) if ((qx | qz) & qmask) else poly)
                    for (qx, qz), poly in state.items()
                }
                state = {k: v for k, v in state.items() if v}
            elif kind == 'dephasing':
                lam = Fraction(1) - 2 * _rat(gate['p'])
                qmask = ((1 << n) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
                state = {
                    (qx, qz): (_tp_scale(poly, lam ** ((qx & qmask).bit_count())) if (qx & qmask) else poly)
                    for (qx, qz), poly in state.items()
                }
                state = {k: v for k, v in state.items() if v}
            elif kind == 'pauli_damping':
                lam = Fraction(1) - _rat(gate['gamma'])
                state = {
                    (qx, qz): (_tp_scale(poly, lam ** _symp_weight(qx, qz)) if (qx | qz) else poly)
                    for (qx, qz), poly in state.items()
                }
                state = {k: v for k, v in state.items() if v}
            else:
                raise ValueError('QSIM_REPLAY_SYMBOLIC_UNSUPPORTED_GATE')

        exp_poly: dict = {}
        for (qx, _qz), poly in state.items():
            if qx == 0:
                exp_poly = _tp_add(exp_poly, poly)

        if not exp_poly or (len(exp_poly) == 1 and () in exp_poly):
            re_v, im_v = exp_poly.get((), (Fraction(0), Fraction(0)))
            _req(im_v == 0, 'QSIM_REPLAY_NONREAL_EXP')
            iv = (re_v, re_v)
        else:
            cache = {v: _indep_cos_sin_iv(th, trig_order) for v, th in angle_map.items()}
            re_iv = (Fraction(0), Fraction(0))
            im_iv = (Fraction(0), Fraction(0))
            for mon, (cr, ci) in exp_poly.items():
                miv = (Fraction(1), Fraction(1))
                for v, cp, sb in mon:
                    civ, siv = cache[v]
                    if cp > 0:
                        miv = _iv_mul(miv, _iv_pow(civ, cp))
                    if sb == 1:
                        miv = _iv_mul(miv, siv)
                if cr != 0:
                    re_iv = _iv_add(re_iv, _iv_scale(miv, cr))
                if ci != 0:
                    im_iv = _iv_add(im_iv, _iv_scale(miv, ci))
            _req(im_iv[0] <= 0 <= im_iv[1], 'QSIM_REPLAY_NONREAL_SYM_EXP')
            iv = re_iv

        mid = (iv[0] + iv[1]) / 2
        rad = (iv[1] - iv[0]) / 2
        _req(_rat(claim['truncation_bound']) == Fraction(0), 'QSIM_REPLAY_SYM_TRUNC')
        _req(_rat(claim['trig_error_bound']) == rad, 'QSIM_REPLAY_SYM_TRIG_ERR')
        _req(_rat(claim['total_error_bound']) == rad, 'QSIM_REPLAY_SYM_TOT_ERR')
        _req(_rat(claim['expectation_midpoint']) == mid, 'QSIM_REPLAY_SYM_MID')
        _req(_rat(claim['interval']['lo']) == iv[0] and _rat(claim['interval']['hi']) == iv[1], 'QSIM_REPLAY_SYM_IV')
        return {'verified_kind': 'pauli_propagation_symbolic', 'n_qubits': n, 'kept_term_count': len(state)}

    # --- Rational mode full independent replay ---
    max_weight = policy.get('max_weight')
    _req(max_weight is None or (type(max_weight) is int and max_weight >= 0), 'QSIM_REPLAY_MAX_WEIGHT')
    coeff_cutoff = _rat(policy['coeff_cutoff']) if policy.get('coeff_cutoff') is not None else None
    max_terms = policy.get('max_terms')
    _req(type(max_terms) is int and max_terms >= 1, 'QSIM_REPLAY_MAX_TERMS')
    allow_trunc = bool(policy.get('allow_truncation', True))
    adaptive_frame = bool(policy.get('adaptive_frame', False))

    # Build map rev_step -> declared frame dict (verified as valid invertible C1 tensor product!)
    declared_frames: dict[int, dict[int, int]] = {}
    if adaptive_frame:
        raw_frames = witness.get('adaptive_frames_applied', [])
        _req(isinstance(raw_frames, list), 'QSIM_REPLAY_FRAMES_LIST')
        for entry in raw_frames:
            _req(isinstance(entry, dict) and set(entry.keys()) == {'rev_step', 'frame'}, 'QSIM_REPLAY_FRAME_ENTRY')
            rs = entry['rev_step']
            _req(type(rs) is int and 0 <= rs < len(gates), 'QSIM_REPLAY_FRAME_STEP')
            fdict: dict[int, int] = {}
            for qstr, cid in entry['frame'].items():
                q = int(qstr)
                _req(0 <= q < n and type(cid) is int and 0 <= cid < 24, 'QSIM_REPLAY_FRAME_C1')
                fdict[q] = cid
            declared_frames[rs] = fdict

    def _apply_frame_dict(st: dict[tuple[int, int], Fraction], fr: dict[int, int], inv: bool) -> dict[tuple[int, int], Fraction]:
        if not fr:
            return dict(st)
        out: dict[tuple[int, int], Fraction] = {}
        pairs = [(q, _C1_INV[cid] if inv else cid) for q, cid in fr.items() if cid != 0]
        for (xm, zm), coeff in st.items():
            cx, cz, sgn = xm, zm, 1
            for q, cid in pairs:
                if (cx | cz) & (1 << q):
                    cx, cz, ds = _apply_c1_indep(cid, q, cx, cz)
                    sgn *= ds
            val = coeff if sgn > 0 else -coeff
            nv = out.get((cx, cz), Fraction(0)) + val
            if nv == 0:
                out.pop((cx, cz), None)
            else:
                out[(cx, cz)] = nv
        return out

    def _conj_pauli_frame(xm: int, zm: int, fr: dict[int, int]) -> tuple[int, int, int]:
        cx, cz, sgn = xm, zm, 1
        for q, cid in fr.items():
            if cid != 0 and ((cx | cz) & (1 << q)):
                cx, cz, ds = _apply_c1_indep(cid, q, cx, cz)
                sgn *= ds
        return cx, cz, sgn

    state_r: dict[tuple[int, int], Fraction] = {}
    for xm, zm, c in obs_terms:
        if c != 0:
            nv = state_r.get((xm, zm), Fraction(0)) + c
            if nv == 0:
                state_r.pop((xm, zm), None)
            else:
                state_r[(xm, zm)] = nv

    trig_cache: dict[Fraction, tuple[Fraction, Fraction, Fraction]] = {}
    trunc_bound = Fraction(0)
    trig_err_bound = Fraction(0)
    active_frame: dict[int, int] = {}

    for rev_idx, gate in enumerate(reversed(gates)):
        ram.tick()
        kind = gate['kind']
        if active_frame and kind in ('clifford', 'dephasing'):
            state_r = _apply_frame_dict(state_r, active_frame, inv=True)
            active_frame = {}

        if kind == 'clifford':
            nxt_r: dict[tuple[int, int], Fraction] = {}
            for (qx, qz), coeff in state_r.items():
                nx, nz, sgn = _conj_clifford(gate['gate'], gate['qubits'], qx, qz)
                val = coeff if sgn > 0 else -coeff
                nv = nxt_r.get((nx, nz), Fraction(0)) + val
                if nv == 0:
                    nxt_r.pop((nx, nz), None)
                else:
                    nxt_r[(nx, nz)] = nv
            state_r = nxt_r

        elif kind in ('pauli_rot', 'pauli_rot_exact', 't_gate'):
            if kind == 't_gate':
                rx, rz = 0, 1 << gate['qubit']
                ch, sh, dcs = _R_T_APPROX, _R_T_APPROX, 2 * _R_T_DEFECT
            elif kind == 'pauli_rot_exact':
                rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
                ch, sh, dcs = _rat(gate['cos']), _rat(gate['sin']), Fraction(0)
            else:
                rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
                th = _rat(gate['theta'])
                if th not in trig_cache:
                    civ, siv = _indep_cos_sin_iv(th, trig_order)
                    trig_cache[th] = ((civ[0] + civ[1]) / 2, (siv[0] + siv[1]) / 2, (civ[1] - civ[0]) / 2 + (siv[1] - siv[0]) / 2)
                ch, sh, dcs = trig_cache[th]

            if active_frame:
                rx, rz, rsgn = _conj_pauli_frame(rx, rz, active_frame)
                if rsgn < 0:
                    sh = -sh

            nxt_r = {}
            ac_l1 = Fraction(0)
            for (qx, qz), coeff in state_r.items():
                ram.tick()
                if _symp_commutes(rx, rz, qx, qz):
                    nv = nxt_r.get((qx, qz), Fraction(0)) + coeff
                    if nv == 0:
                        nxt_r.pop((qx, qz), None)
                    else:
                        nxt_r[(qx, qz)] = nv
                else:
                    ac_l1 += abs(coeff)
                    tx, tz, delta = _symp_mul(rx, rz, qx, qz)
                    nv1 = nxt_r.get((qx, qz), Fraction(0)) + coeff * ch
                    if nv1 == 0:
                        nxt_r.pop((qx, qz), None)
                    else:
                        nxt_r[(qx, qz)] = nv1
                    sterm = (-coeff * sh) if delta == 1 else (coeff * sh)
                    nv2 = nxt_r.get((tx, tz), Fraction(0)) + sterm
                    if nv2 == 0:
                        nxt_r.pop((tx, tz), None)
                    else:
                        nxt_r[(tx, tz)] = nv2
            state_r = nxt_r
            if dcs > 0 and ac_l1 > 0:
                trig_err_bound += dcs * ac_l1

        elif kind == 'depolarizing':
            lam = Fraction(1) - Fraction(4, 3) * _rat(gate['p'])
            qmask = ((1 << n) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
            state_r = {
                (qx, qz): (c * (lam ** (((qx | qz) & qmask).bit_count())) if ((qx | qz) & qmask) else c)
                for (qx, qz), c in state_r.items()
            }
            state_r = {k: v for k, v in state_r.items() if v != 0}

        elif kind == 'dephasing':
            lam = Fraction(1) - 2 * _rat(gate['p'])
            qmask = ((1 << n) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
            state_r = {
                (qx, qz): (c * (lam ** ((qx & qmask).bit_count())) if (qx & qmask) else c)
                for (qx, qz), c in state_r.items()
            }
            state_r = {k: v for k, v in state_r.items() if v != 0}

        elif kind == 'pauli_damping':
            lam = Fraction(1) - _rat(gate['gamma'])
            state_r = {
                (qx, qz): (c * (lam ** _symp_weight(qx, qz)) if (qx | qz) else c)
                for (qx, qz), c in state_r.items()
            }
            state_r = {k: v for k, v in state_r.items() if v != 0}

        # Apply declared adaptive local C1 frame if present on this step (exact invertible transform!)
        if adaptive_frame and kind in ('pauli_rot', 'pauli_rot_exact', 't_gate'):
            if active_frame:
                state_r = _apply_frame_dict(state_r, active_frame, inv=True)
            nf = declared_frames.get(rev_idx, {})
            if nf:
                state_r = _apply_frame_dict(state_r, nf, inv=False)
                active_frame = nf
            else:
                active_frame = {}

        # Independent truncation + exact discarded 1-norm accounting
        if allow_trunc and (max_weight is not None or coeff_cutoff is not None):
            kept: dict[tuple[int, int], Fraction] = {}
            for (qx, qz), coeff in state_r.items():
                drop = False
                if max_weight is not None and _symp_weight(qx, qz) > max_weight:
                    drop = True
                elif coeff_cutoff is not None and abs(coeff) < coeff_cutoff:
                    drop = True
                if drop:
                    trunc_bound += abs(coeff)
                else:
                    kept[(qx, qz)] = coeff
            state_r = kept

        if len(state_r) > max_terms:
            _req(allow_trunc, 'QSIM_REPLAY_EXCEEDED_MAX_TERMS_NO_TRUNC')
            ranked = sorted(state_r.items(), key=lambda kv: (-abs(kv[1]), kv[0][0], kv[0][1]))
            state_r = dict(ranked[:max_terms])
            trunc_bound += sum((abs(c) for _, c in ranked[max_terms:]), Fraction(0))

    if active_frame:
        state_r = _apply_frame_dict(state_r, active_frame, inv=True)

    exp_hat = sum((c for (qx, _qz), c in state_r.items() if qx == 0), Fraction(0))
    total_err = trunc_bound + trig_err_bound
    obs_l1 = sum((abs(c) for _, _, c in obs_terms), Fraction(0))
    lo = max(-obs_l1, exp_hat - total_err)
    hi = min(obs_l1, exp_hat + total_err)

    _req(_rat(claim['truncation_bound']) == trunc_bound, 'QSIM_REPLAY_TRUNCATION_BOUND_MISMATCH')
    _req(_rat(claim['trig_error_bound']) == trig_err_bound, 'QSIM_REPLAY_TRIG_ERROR_BOUND_MISMATCH')
    _req(_rat(claim['total_error_bound']) == total_err, 'QSIM_REPLAY_TOTAL_ERROR_BOUND_MISMATCH')
    _req(_rat(claim['expectation_midpoint']) == exp_hat, 'QSIM_REPLAY_EXPECTATION_MIDPOINT_MISMATCH')
    _req(_rat(claim['interval']['lo']) == lo and _rat(claim['interval']['hi']) == hi, 'QSIM_REPLAY_INTERVAL_MISMATCH')
    _req(claim['kept_term_count'] == len(state_r), 'QSIM_REPLAY_KEPT_TERM_COUNT_MISMATCH')

    return {
        'verified_kind': 'pauli_propagation_rational',
        'n_qubits': n,
        'kept_term_count': len(state_r),
        'truncation_bound_verified': True,
        'adaptive_frame_verified': adaptive_frame,
    }


# ---------------------------------------------------------------------------
# 4. Verify MATH_ENGINE_QSIM_TROTTER_CERT_V1
# ---------------------------------------------------------------------------

def _verify_trotter_cert(claim: dict, _witness: dict) -> dict:
    ram = RamProgress()
    _req(claim.get('kind') == 'trotter_uncertainty_bound', 'QSIM_REPLAY_TROTTER_KIND')
    n = claim.get('n_qubits')
    _req(type(n) is int and n >= 1, 'QSIM_REPLAY_TROTTER_N_QUBITS')
    abs_t = _rat(claim['time'], 'QSIM_REPLAY_TROTTER_TIME')
    _req(abs_t >= 0, 'QSIM_REPLAY_TROTTER_NEG_TIME')
    r = claim.get('trotter_steps')
    _req(type(r) is int and r >= 1, 'QSIM_REPLAY_TROTTER_STEPS')
    order = claim.get('order')
    _req(order in (1, 2), 'QSIM_REPLAY_TROTTER_ORDER')
    obs_l1 = _rat(claim['obs_l1_norm'], 'QSIM_REPLAY_TROTTER_OBS_L1')
    prop_err = _rat(claim['propagation_error'], 'QSIM_REPLAY_TROTTER_PROP_ERR')
    _req(obs_l1 >= 0 and prop_err >= 0, 'QSIM_REPLAY_TROTTER_NEG_ERR')

    raw_ham = claim.get('hamiltonian')
    _req(isinstance(raw_ham, list) and len(raw_ham) >= 1, 'QSIM_REPLAY_TROTTER_HAM')
    terms: list[tuple[int, int, Fraction, Fraction]] = []
    site_to_terms: dict[int, list[int]] = {}
    for idx, item in enumerate(raw_ham):
        _req(isinstance(item, dict) and set(item.keys()) == {'x_hex', 'z_hex', 'coeff', 'delta'}, 'QSIM_REPLAY_TROTTER_TERM')
        xm = _hex_mask(item['x_hex'], n)
        zm = _hex_mask(item['z_hex'], n)
        c = _rat(item['coeff'], 'QSIM_REPLAY_TROTTER_NONHERMITIAN_COEFF')
        d = _rat(item['delta'], 'QSIM_REPLAY_TROTTER_DELTA')
        _req(d >= 0, 'QSIM_REPLAY_TROTTER_NEG_DELTA')
        terms.append((xm, zm, c, d))
        sup = xm | zm
        while sup:
            lsb = sup & -sup
            q = lsb.bit_length() - 1
            site_to_terms.setdefault(q, []).append(idx)
            sup ^= lsb

    def _cands_after(xm: int, zm: int, min_i: int) -> set[int]:
        out: set[int] = set()
        sup = xm | zm
        while sup:
            lsb = sup & -sup
            q = lsb.bit_length() - 1
            for j in site_to_terms.get(q, ()):
                if j > min_i:
                    out.add(j)
            sup ^= lsb
        return out

    delta_sum = sum((d for _, _, _, d in terms), Fraction(0))
    gen_drift = abs_t * delta_sum
    alpha1_col = Fraction(0)
    alpha1_pair = Fraction(0)
    alpha2_t1 = Fraction(0)
    alpha2_t2 = Fraction(0)

    for g1, (x1, z1, c1, _) in enumerate(terms):
        ram.tick()
        if c1 == 0 or (x1 == 0 and z1 == 0):
            continue
        inner: dict[tuple[int, int], Fraction] = {}
        for g2 in _cands_after(x1, z1, g1):
            x2, z2, c2, _ = terms[g2]
            if c2 == 0:
                continue
            res = _symp_skew_comm(x2, z2, x1, z1)
            if res is None:
                continue
            xc, zc, sk = res
            val = Fraction(-sk) * c2 * c1
            alpha1_pair += abs(val)
            nv = inner.get((xc, zc), Fraction(0)) + val
            if nv == 0:
                inner.pop((xc, zc), None)
            else:
                inner[(xc, zc)] = nv
        if not inner:
            continue
        alpha1_col += sum((abs(v) for v in inner.values()), Fraction(0))

        if order == 2:
            nt1: dict[tuple[int, int], Fraction] = {}
            nt2: dict[tuple[int, int], Fraction] = {}
            for (xq, zq), vq in inner.items():
                ram.tick()
                r2 = _symp_skew_comm(x1, z1, xq, zq)
                if r2 is not None:
                    xr, zr, sk2 = r2
                    nv2 = nt2.get((xr, zr), Fraction(0)) + Fraction(sk2) * c1 * vq
                    if nv2 == 0:
                        nt2.pop((xr, zr), None)
                    else:
                        nt2[(xr, zr)] = nv2
                for g3 in _cands_after(xq, zq, g1):
                    x3, z3, c3, _ = terms[g3]
                    if c3 == 0:
                        continue
                    r3 = _symp_skew_comm(x3, z3, xq, zq)
                    if r3 is None:
                        continue
                    xr, zr, sk3 = r3
                    nv1 = nt1.get((xr, zr), Fraction(0)) + Fraction(sk3) * c3 * vq
                    if nv1 == 0:
                        nt1.pop((xr, zr), None)
                    else:
                        nt1[(xr, zr)] = nv1
            alpha2_t1 += sum((abs(v) for v in nt1.values()), Fraction(0))
            alpha2_t2 += sum((abs(v) for v in nt2.values()), Fraction(0))

    eps1 = (abs_t * abs_t * alpha1_col) / (2 * r)
    eps1_p = (abs_t * abs_t * alpha1_pair) / (2 * r)
    if order == 2:
        a2_comb = alpha2_t1 / 12 + alpha2_t2 / 24
        eps2 = (abs_t * abs_t * abs_t * a2_comb) / (r * r)
        active = eps2
    else:
        a2_comb = None
        eps2 = None
        active = eps1

    u_tot = active + gen_drift
    obs_tg = 2 * obs_l1 * u_tot
    obs_tot = prop_err + obs_tg

    b = claim.get('bounds')
    _req(isinstance(b, dict), 'QSIM_REPLAY_TROTTER_BOUNDS_DICT')
    _req(_rat(b['alpha1_collected']) == alpha1_col, 'QSIM_REPLAY_TROTTER_ALPHA1_MISMATCH')
    _req(_rat(b['alpha1_pairwise']) == alpha1_pair, 'QSIM_REPLAY_TROTTER_ALPHA1_PAIR_MISMATCH')
    _req(_rat(b['eps_trotter_1st']) == eps1, 'QSIM_REPLAY_TROTTER_EPS1_MISMATCH')
    _req(_rat(b['eps_trotter_1st_pairwise']) == eps1_p, 'QSIM_REPLAY_TROTTER_EPS1_PAIR_MISMATCH')
    if order == 2:
        _req(_rat(b['alpha2_term1']) == alpha2_t1, 'QSIM_REPLAY_TROTTER_ALPHA2_T1_MISMATCH')
        _req(_rat(b['alpha2_term2']) == alpha2_t2, 'QSIM_REPLAY_TROTTER_ALPHA2_T2_MISMATCH')
        _req(_rat(b['alpha2_combined']) == a2_comb, 'QSIM_REPLAY_TROTTER_ALPHA2_COMB_MISMATCH')
        _req(_rat(b['eps_trotter_2nd']) == eps2, 'QSIM_REPLAY_TROTTER_EPS2_MISMATCH')
    _req(_rat(b['active_trotter_bound']) == active, 'QSIM_REPLAY_TROTTER_ACTIVE_MISMATCH')
    _req(_rat(b['generator_delta_sum']) == delta_sum, 'QSIM_REPLAY_TROTTER_DELTA_SUM_MISMATCH')
    _req(_rat(b['generator_uncertainty_drift']) == gen_drift, 'QSIM_REPLAY_TROTTER_GEN_DRIFT_MISMATCH')
    _req(_rat(b['unitary_error_bound']) == u_tot, 'QSIM_REPLAY_TROTTER_UNITARY_MISMATCH')
    _req(_rat(b['observable_trotter_gen_bound']) == obs_tg, 'QSIM_REPLAY_TROTTER_OBS_TG_MISMATCH')
    _req(_rat(b['observable_total_bound']) == obs_tot, 'QSIM_REPLAY_TROTTER_OBS_TOT_MISMATCH')

    if claim.get('propagation_midpoint') is not None:
        mid = _rat(claim['propagation_midpoint'])
        lo = max(-obs_l1, mid - obs_tot)
        hi = min(obs_l1, mid + obs_tot)
        ci = claim.get('composed_interval')
        _req(isinstance(ci, dict) and _rat(ci['lo']) == lo and _rat(ci['hi']) == hi, 'QSIM_REPLAY_TROTTER_COMPOSED_IV_MISMATCH')

    return {
        'verified_kind': 'trotter_uncertainty_bound',
        'n_qubits': n,
        'order': order,
        'trotter_steps': r,
    }


# ---------------------------------------------------------------------------
# Unified Independent Fail-Closed Entrypoint
# ---------------------------------------------------------------------------

def verify(certificate: dict) -> dict:
    """Independently verify any MATH_ENGINE_QSIM_*_CERT_V1 certificate fail-closed."""
    try:
        require_ram()
        _req(isinstance(certificate, dict), 'QSIM_REPLAY_CERT_NOT_DICT')
        _req(
            set(certificate.keys()) == {'schema', 'claim', 'witness', 'checker_source_sha256', 'sha256'},
            'QSIM_REPLAY_CERT_FIELDS',
        )
        schema = certificate['schema']
        _req(schema in ALL_CERT_SCHEMAS, 'QSIM_REPLAY_UNKNOWN_CERT_SCHEMA')
        expected_sha = _digest({k: v for k, v in certificate.items() if k != 'sha256'})
        _req(certificate['sha256'] == expected_sha, 'QSIM_REPLAY_SHA256_MISMATCH')
        _req(certificate['checker_source_sha256'] == _self_sha256(), 'QSIM_REPLAY_CHECKER_SOURCE_PIN_MISMATCH')

        claim = certificate['claim']
        witness = certificate['witness']
        _req(isinstance(claim, dict) and isinstance(witness, dict), 'QSIM_REPLAY_CLAIM_WITNESS_DICTS')

        if schema == PAULI_CERT:
            detail = _verify_pauli_cert(claim, witness)
        elif schema == DLA_CERT:
            detail = _verify_dla_cert(claim, witness)
        elif schema == PROP_CERT:
            detail = _verify_prop_cert(claim, witness)
        elif schema == TROTTER_CERT:
            detail = _verify_trotter_cert(claim, witness)
        else:
            raise ValueError('QSIM_REPLAY_UNKNOWN_SCHEMA')

        return {
            'schema': REPLAY_RESULT,
            'disposition': 'CERTIFIED_QSIM_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_schema': schema,
            'certificate_sha256': certificate['sha256'],
            'checker_source_sha256': _self_sha256(),
            'solver_shared_logic': False,
            'independent_replay': True,
            'detail': detail,
        }
    except (ValueError, TypeError, KeyError, IndexError, ZeroDivisionError, OverflowError) as err:
        return {
            'schema': REPLAY_RESULT,
            'disposition': 'REJECTED_INVALID_QSIM_CERTIFICATE',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:220],
            'solver_shared_logic': False,
            'independent_replay': True,
        }
