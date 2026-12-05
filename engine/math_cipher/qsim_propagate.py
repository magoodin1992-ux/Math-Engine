"""Phase 3A (DUD-Q03): Certified backward Heisenberg Pauli propagation.

Features:
  - Exact backward Heisenberg evolution O -> U^dag O U through layered circuits:
      * Clifford gates (H, S, SDG, X, Y, Z, CNOT, CZ, SWAP)
      * Multi-qubit Pauli rotations exp(-i theta P / 2) in two exact modes:
          - `symbolic`: exact trig polynomial ring Q[i, c_k, s_k]/(c_k^2+s_k^2-1)
            with deferred certified rational Taylor interval evaluation.
          - `rational`: exact rational Pythagorean rotations (c^2 + s^2 = 1) or
            certified Taylor midpoint (c_hat, s_hat) with exact additive operator-norm
            trig-defect accumulation (delta_c + delta_s) * sum_{|{Q,P}|!=0} |a_Q|.
      * Exact T-gate using certified Pell convergent + proven 1/sqrt(2) rational defect.
      * Exact rational Pauli noise channels (depolarizing, dephasing, uniform damping):
        unital CPTP contractions preserving additive operator-norm error composition.
  - Adaptive local single-qubit Clifford frame optimization (FAPP-inspired):
      * Selects exact single-qubit Cliffords from the 24-element C1 group per active site
        to align dominant Pauli axes to Z, introducing ZERO approximation error.
  - Certified truncation (weight cutoff w_max and/or coefficient cutoff tau):
      * Accumulates exact rational discarded 1-norm eps_trunc = sum |c_P| across all layers.
      * Emits rigorous interval <0^n| O(t) |0^n> in [O_hat - eps_total, O_hat + eps_total].
      * Optional involution defect diagnostic ||O_kept^2 - I||_1 when O(0)^2 = I.
  - Hard RAM / term-count guard: returns PropResourceDeferred cleanly on chaotic blowup
    when truncation is disabled or memory pressure triggers.

Untrusted producer module: all certificates must be independently replayed by qsim_replay.py.
"""
from __future__ import annotations

from fractions import Fraction

from math_memory_guard import RamProgress, require_ram
from .qsim_pauli import (
    C1_INVERSES,
    C1_TABLES,
    GR_ONE,
    PauliString,
    RatInterval,
    TrigPoly,
    apply_c1_to_mask,
    certified_cos_sin_intervals,
    conjugate_clifford_mask,
    conjugate_clifford_symbolic,
    conjugate_pauli_rotation_symbolic,
    pair_to_rat,
    pauli_commutes,
    pauli_mul_masks,
    pauli_weight,
    rat_to_pair,
)


# Exact Pell convergent for 1/sqrt(2): 470832 / 665857 satisfies 2*p^2 - q^2 = -1
# Hence |r^2 - 1/2| = 1 / (2 * 665857^2) and since r + 1/sqrt(2) > 7/5,
# |r - 1/sqrt(2)| <= (5/7) * (1 / (2 * 665857^2)) = 5 / (14 * 665857^2) < 8.1e-13.
T_GATE_INV_SQRT2_APPROX = Fraction(470832, 665857)
T_GATE_INV_SQRT2_DEFECT = Fraction(5, 14 * 665857 * 665857)


class PropResourceDeferred(Exception):
    def __init__(self, reason: str, step_index: int, active_terms: int):
        super().__init__(reason)
        self.reason = reason
        self.step_index = step_index
        self.active_terms = active_terms


def _parse_pauli_spec(n_qubits: int, item: dict) -> tuple[int, int]:
    limit = (1 << n_qubits) - 1
    if 'x_hex' in item and 'z_hex' in item:
        xm = int(item['x_hex'], 16)
        zm = int(item['z_hex'], 16)
    elif 'x_mask' in item and 'z_mask' in item:
        xm = int(item['x_mask'])
        zm = int(item['z_mask'])
    elif 'label' in item:
        ps = PauliString.from_label(item['label'])
        if ps.n_qubits != n_qubits:
            raise ValueError('QSIM_PROP_LABEL_LEN_MISMATCH')
        xm, zm = ps.x_mask, ps.z_mask
    elif 'ops' in item:
        ps = PauliString.from_sparse(n_qubits, {int(k): v for k, v in item['ops'].items()})
        xm, zm = ps.x_mask, ps.z_mask
    else:
        raise ValueError('QSIM_PROP_BAD_PAULI_SPEC')
    if xm < 0 or zm < 0 or (xm & ~limit) or (zm & ~limit):
        raise ValueError('QSIM_PROP_MASK_OUT_OF_RANGE')
    return xm, zm


def _normalize_gate(n_qubits: int, gate: dict) -> dict:
    """Canonicalize a circuit gate spec into deterministic hex/rational form."""
    kind = str(gate['kind'])
    if kind == 'clifford':
        gname = str(gate['gate']).upper()
        qubits = [int(q) for q in gate['qubits']]
        for q in qubits:
            if not (0 <= q < n_qubits):
                raise ValueError(f'QSIM_PROP_QUBIT_OUT_OF_RANGE:{q}')
        if gname in ('I', 'X', 'Y', 'Z', 'H', 'S', 'SDG') and len(qubits) != 1:
            raise ValueError('QSIM_PROP_1Q_GATE_ARITY')
        if gname in ('CNOT', 'CX', 'CZ', 'SWAP') and (len(qubits) != 2 or qubits[0] == qubits[1]):
            raise ValueError('QSIM_PROP_2Q_GATE_ARITY')
        return {'kind': 'clifford', 'gate': gname, 'qubits': qubits}
    if kind == 'pauli_rot':
        xm, zm = _parse_pauli_spec(n_qubits, gate)
        theta = pair_to_rat(gate['theta'])
        return {'kind': 'pauli_rot', 'x_hex': hex(xm), 'z_hex': hex(zm), 'theta': rat_to_pair(theta)}
    if kind == 'pauli_rot_exact':
        xm, zm = _parse_pauli_spec(n_qubits, gate)
        c = pair_to_rat(gate['cos'])
        s = pair_to_rat(gate['sin'])
        if c * c + s * s != Fraction(1):
            raise ValueError('QSIM_PROP_NONUNITARY_PYTHAGOREAN_ROTATION')
        return {
            'kind': 'pauli_rot_exact',
            'x_hex': hex(xm),
            'z_hex': hex(zm),
            'cos': rat_to_pair(c),
            'sin': rat_to_pair(s),
        }
    if kind == 't_gate':
        q = int(gate['qubit'])
        if not (0 <= q < n_qubits):
            raise ValueError(f'QSIM_PROP_QUBIT_OUT_OF_RANGE:{q}')
        return {'kind': 't_gate', 'qubit': q}
    if kind == 'depolarizing':
        p = pair_to_rat(gate['p'])
        if p < 0 or p > Fraction(3, 4):
            raise ValueError('QSIM_PROP_INVALID_DEPOLARIZING_P')
        if gate.get('qubits') == 'all':
            qubits_spec = 'all'
        else:
            qs = sorted({int(q) for q in gate['qubits']})
            for q in qs:
                if not (0 <= q < n_qubits):
                    raise ValueError(f'QSIM_PROP_QUBIT_OUT_OF_RANGE:{q}')
            qubits_spec = qs
        return {'kind': 'depolarizing', 'qubits': qubits_spec, 'p': rat_to_pair(p)}
    if kind == 'dephasing':
        p = pair_to_rat(gate['p'])
        if p < 0 or p > Fraction(1, 2):
            raise ValueError('QSIM_PROP_INVALID_DEPHASING_P')
        if gate.get('qubits') == 'all':
            qubits_spec = 'all'
        else:
            qs = sorted({int(q) for q in gate['qubits']})
            for q in qs:
                if not (0 <= q < n_qubits):
                    raise ValueError(f'QSIM_PROP_QUBIT_OUT_OF_RANGE:{q}')
            qubits_spec = qs
        return {'kind': 'dephasing', 'qubits': qubits_spec, 'p': rat_to_pair(p)}
    if kind == 'pauli_damping':
        gamma = pair_to_rat(gate['gamma'])
        if gamma < 0 or gamma > Fraction(1):
            raise ValueError('QSIM_PROP_INVALID_DAMPING_GAMMA')
        return {'kind': 'pauli_damping', 'gamma': rat_to_pair(gamma)}
    raise ValueError(f'QSIM_PROP_UNKNOWN_GATE_KIND:{kind}')


def _choose_adaptive_c1_frame(terms: dict[tuple[int, int], Fraction]) -> dict[int, int]:
    """FAPP-inspired exact single-qubit Clifford frame selection.

    For each active qubit q, tally total |c_P| weight on X_q, Y_q, Z_q.
    Pick the exact single-qubit Clifford C_q in C1 that maps the dominant axis
    to Z (preserving zero approximation error while aligning terms with Z-axis
    rotations and computational basis measurement):
      - Z dominant -> C1_id = 0 (Identity)
      - X dominant -> H (maps X -> Z)
      - Y dominant -> H*S (since S^dag Y S = X, then H^dag X H = Z)
    """
    # Find canonical C1 IDs for I, X->Z, Y->Z directly from C1_TABLES
    id_x_to_z = next(i for i, tbl in enumerate(C1_TABLES) if tbl[0][0] == 3)
    id_y_to_z = next(i for i, tbl in enumerate(C1_TABLES) if tbl[1][0] == 3)

    weights: dict[int, list[Fraction]] = {}
    for (xm, zm), coeff in terms.items():
        ac = abs(coeff)
        if ac == 0:
            continue
        sup = xm | zm
        while sup:
            lsb = sup & -sup
            q = lsb.bit_length() - 1
            if q not in weights:
                weights[q] = [Fraction(0), Fraction(0), Fraction(0)]
            hx = bool(xm & lsb)
            hz = bool(zm & lsb)
            if hx and hz:
                weights[q][1] += ac  # Y
            elif hx:
                weights[q][0] += ac  # X
            else:
                weights[q][2] += ac  # Z
            sup ^= lsb

    frame: dict[int, int] = {}
    for q, (wx, wy, wz) in weights.items():
        if wx > wz and wx >= wy:
            frame[q] = id_x_to_z
        elif wy > wz and wy > wx:
            frame[q] = id_y_to_z
    return frame


def _apply_frame_to_terms(
    terms: dict[tuple[int, int], Fraction],
    frame: dict[int, int],
    *,
    inverse: bool = False,
) -> dict[tuple[int, int], Fraction]:
    if not frame:
        return dict(terms)
    out: dict[tuple[int, int], Fraction] = {}
    items = [(q, C1_INVERSES[cid] if inverse else cid) for q, cid in frame.items() if cid != 0]
    for (xm, zm), coeff in terms.items():
        cx, cz, sgn = xm, zm, 1
        for q, cid in items:
            if (cx | cz) & (1 << q):
                cx, cz, ds = apply_c1_to_mask(cid, q, cx, cz)
                sgn *= ds
        val = coeff if sgn > 0 else -coeff
        nxt = out.get((cx, cz), Fraction(0)) + val
        if nxt == 0:
            out.pop((cx, cz), None)
        else:
            out[(cx, cz)] = nxt
    return out


def _involution_defect_l1(terms: dict[tuple[int, int], Fraction], max_pairs: int = 20000) -> Fraction | None:
    """Compute exact Pauli 1-norm upper bound ||O_kept^2 - I||_1 when O(0)^2 = I."""
    items = list(terms.items())
    m = len(items)
    if m * m > max_pairs:
        return None
    # O_kept is Hermitian -> all real coefficients on Hermitian Paulis.
    # For P != Q: c_P c_Q (P Q + Q P) = 0 if {P, Q}=0, else 2 c_P c_Q (P Q) if [P, Q]=0.
    # For P == Q: c_P^2 I.
    sq_re: dict[tuple[int, int], Fraction] = {}
    sq_im: dict[tuple[int, int], Fraction] = {}
    for i in range(m):
        (x1, z1), c1 = items[i]
        # diagonal
        sq_re[(0, 0)] = sq_re.get((0, 0), Fraction(0)) + c1 * c1
        for j in range(i + 1, m):
            (x2, z2), c2 = items[j]
            if not pauli_commutes(x1, z1, x2, z2):
                continue
            x3, z3, delta = pauli_mul_masks(x1, z1, x2, z2)
            # P1*P2 + P2*P1 = 2 * i^delta * P3; since they commute, delta in {0, 2} (always real!)
            val = 2 * c1 * c2 if delta == 0 else (-2 * c1 * c2 if delta == 2 else Fraction(0))
            if delta in (0, 2):
                sq_re[(x3, z3)] = sq_re.get((x3, z3), Fraction(0)) + val
            else:
                iv = 2 * c1 * c2 if delta == 1 else -2 * c1 * c2
                sq_im[(x3, z3)] = sq_im.get((x3, z3), Fraction(0)) + iv
    sq_re[(0, 0)] = sq_re.get((0, 0), Fraction(0)) - Fraction(1)
    defect = Fraction(0)
    for k in set(sq_re) | set(sq_im):
        defect += abs(sq_re.get(k, Fraction(0))) + abs(sq_im.get(k, Fraction(0)))
    return defect


def _propagate_symbolic(
    n_qubits: int,
    norm_gates: list[dict],
    obs_terms: list[tuple[int, int, Fraction]],
    *,
    trig_order: int = 12,
    max_terms: int = 4096,
) -> dict:
    """Exact symbolic propagation in Q[i, c_k, s_k] / (c_k^2 + s_k^2 - 1)."""
    ram = RamProgress()
    state: dict[tuple[int, int], TrigPoly] = {}
    for xm, zm, c in obs_terms:
        if c != 0:
            cur = state.get((xm, zm))
            term = TrigPoly.const(GR_ONE.scale(c))
            nxt = term if cur is None else (cur + term)
            if nxt.is_zero():
                state.pop((xm, zm), None)
            else:
                state[(xm, zm)] = nxt

    angle_map: dict[str, Fraction] = {}
    theta_to_var: dict[Fraction, str] = {}

    for rev_idx, gate in enumerate(reversed(norm_gates)):
        ram.tick()
        kind = gate['kind']
        if kind == 'clifford':
            state = conjugate_clifford_symbolic(state, gate['gate'], tuple(gate['qubits']))
        elif kind == 'pauli_rot':
            theta = pair_to_rat(gate['theta'])
            if theta not in theta_to_var:
                vid = f'th_{len(theta_to_var)}'
                theta_to_var[theta] = vid
                angle_map[vid] = theta
            vid = theta_to_var[theta]
            rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
            state = conjugate_pauli_rotation_symbolic(state, rx, rz, vid)
        elif kind == 'pauli_rot_exact':
            c_val = pair_to_rat(gate['cos'])
            s_val = pair_to_rat(gate['sin'])
            rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
            nxt_state: dict[tuple[int, int], TrigPoly] = {}
            for (qx, qz), poly in state.items():
                if pauli_commutes(rx, rz, qx, qz):
                    nxt_state[(qx, qz)] = nxt_state.get((qx, qz), TrigPoly.zero()) + poly
                else:
                    tx, tz, delta = pauli_mul_masks(rx, rz, qx, qz)
                    nxt_state[(qx, qz)] = nxt_state.get((qx, qz), TrigPoly.zero()) + poly.scale_rat(c_val)
                    b = poly.scale_rat(-s_val if delta == 1 else s_val)
                    nxt_state[(tx, tz)] = nxt_state.get((tx, tz), TrigPoly.zero()) + b
            state = {k: v for k, v in nxt_state.items() if not v.is_zero()}
        elif kind == 'depolarizing':
            p = pair_to_rat(gate['p'])
            lam = Fraction(1) - Fraction(4, 3) * p
            qmask = ((1 << n_qubits) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
            nxt_state = {}
            for (qx, qz), poly in state.items():
                w = ((qx | qz) & qmask).bit_count()
                nxt_state[(qx, qz)] = poly.scale_rat(lam ** w) if w else poly
            state = {k: v for k, v in nxt_state.items() if not v.is_zero()}
        elif kind == 'dephasing':
            p = pair_to_rat(gate['p'])
            lam = Fraction(1) - 2 * p
            qmask = ((1 << n_qubits) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
            nxt_state = {}
            for (qx, qz), poly in state.items():
                wx = (qx & qmask).bit_count()
                nxt_state[(qx, qz)] = poly.scale_rat(lam ** wx) if wx else poly
            state = {k: v for k, v in nxt_state.items() if not v.is_zero()}
        elif kind == 'pauli_damping':
            gamma = pair_to_rat(gate['gamma'])
            lam = Fraction(1) - gamma
            nxt_state = {}
            for (qx, qz), poly in state.items():
                w = pauli_weight(qx, qz)
                nxt_state[(qx, qz)] = poly.scale_rat(lam ** w) if w else poly
            state = {k: v for k, v in nxt_state.items() if not v.is_zero()}
        else:
            raise ValueError(f'QSIM_PROP_SYMBOLIC_UNSUPPORTED_GATE:{kind}')

        if len(state) > max_terms:
            raise PropResourceDeferred('PROP_SYMBOLIC_MAX_TERMS_EXCEEDED', rev_idx, len(state))

    # Exact symbolic expectation <0^n| O_final |0^n>: sum over x_mask == 0
    exp_poly = TrigPoly.zero()
    for (qx, qz), poly in state.items():
        if qx == 0:
            exp_poly = exp_poly + poly

    if exp_poly.is_constant():
        val = exp_poly.constant_value()
        if not val.is_real():
            raise AssertionError('QSIM_NONREAL_EXPECTATION')
        iv = RatInterval.point(val.re)
        is_exact = True
    else:
        re_iv, im_iv = exp_poly.eval_intervals(angle_map, order=trig_order)
        if not im_iv.contains(Fraction(0)):
            raise AssertionError('QSIM_NONREAL_SYMBOLIC_EXPECTATION')
        iv = re_iv
        is_exact = (iv.width == 0)

    return {
        'mode': 'symbolic',
        'symbolic_expectation': exp_poly.to_json(),
        'angle_map': {k: rat_to_pair(v) for k, v in sorted(angle_map.items())},
        'trig_order': trig_order,
        'kept_term_count': len(state),
        'truncation_bound': rat_to_pair(Fraction(0)),
        'trig_error_bound': rat_to_pair(iv.radius),
        'total_error_bound': rat_to_pair(iv.radius),
        'expectation_midpoint': rat_to_pair(iv.midpoint),
        'interval': iv.to_json(),
        'is_exact': is_exact,
        'involution_defect_l1': None,
        'adaptive_frames_applied': [],
    }


def _propagate_rational(
    n_qubits: int,
    norm_gates: list[dict],
    obs_terms: list[tuple[int, int, Fraction]],
    *,
    max_weight: int | None = None,
    coeff_cutoff: Fraction | None = None,
    max_terms: int = 8192,
    allow_truncation: bool = True,
    trig_order: int = 10,
    adaptive_frame: bool = False,
    check_involution: bool = True,
) -> dict:
    """Certified rational Heisenberg propagation with exact discarded 1-norm & trig-defect bounds."""
    ram = RamProgress()
    state: dict[tuple[int, int], Fraction] = {}
    for xm, zm, c in obs_terms:
        if c != 0:
            nxt = state.get((xm, zm), Fraction(0)) + c
            if nxt == 0:
                state.pop((xm, zm), None)
            else:
                state[(xm, zm)] = nxt

    # Check if O(0) is a single Hermitian Pauli (O^2 = I) and circuit is unitary
    is_single_pauli_obs = (len(state) == 1 and abs(next(iter(state.values()))) == 1)
    is_unitary_circuit = all(
        g['kind'] in ('clifford', 'pauli_rot', 'pauli_rot_exact', 't_gate')
        for g in norm_gates
    )

    trunc_bound = Fraction(0)
    trig_err_bound = Fraction(0)
    dropped_term_count = 0
    step_logs: list[dict] = []

    # Precompute certified (c_mid, s_mid, defect_sum) for each distinct theta
    trig_cache: dict[Fraction, tuple[Fraction, Fraction, Fraction]] = {}

    def _get_rot_approx(theta: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        if theta not in trig_cache:
            c_iv, s_iv = certified_cos_sin_intervals(theta, order=trig_order)
            trig_cache[theta] = (c_iv.midpoint, s_iv.midpoint, c_iv.radius + s_iv.radius)
        return trig_cache[theta]

    # Active local Clifford frame F = bigotimes_q C_{frame[q]} (tracked cleanly!)
    # Invariant: true operator is F^dag * state_in_frame * F (so state_true = apply_frame(state, F, inverse=True))
    # Even cleaner: when adaptive_frame=True, at each step we transform state -> F^dag state F before truncation
    # is unnecessary for weight (C1 preserves weight) UNLESS we track a single-qubit Clifford frame that
    # absorbs single-qubit Cliffords and aligns axes!
    # We keep adaptive frame strictly explicit: record frame dictionary `frame_q -> c1_id` applied at each step
    # and undo it cleanly at the end before measuring <0^n| . |0^n> so replay is 100% deterministic and zero-error!
    active_frame: dict[int, int] = {}
    adaptive_frames_log: list[dict] = []

    def _conj_pauli_by_frame(xm: int, zm: int, frame: dict[int, int]) -> tuple[int, int, int]:
        cx, cz, sgn = xm, zm, 1
        for q, cid in frame.items():
            if cid != 0 and ((cx | cz) & (1 << q)):
                cx, cz, ds = apply_c1_to_mask(cid, q, cx, cz)
                sgn *= ds
        return cx, cz, sgn

    for rev_idx, gate in enumerate(reversed(norm_gates)):
        ram.tick()
        kind = gate['kind']
        step_trig_err = Fraction(0)
        step_drop_err = Fraction(0)
        step_drop_count = 0

        # If a non-Pauli-rot multi-qubit Clifford or dephasing arrives while an active frame is held,
        # flush the active frame back cleanly (exact, zero error!) so every gate operates in canonical basis.
        if active_frame and kind in ('clifford', 'dephasing'):
            state = _apply_frame_to_terms(state, active_frame, inverse=True)
            active_frame = {}

        if kind == 'clifford':
            gname = gate['gate']
            qubits = tuple(gate['qubits'])
            nxt: dict[tuple[int, int], Fraction] = {}
            for (qx, qz), coeff in state.items():
                nx, nz, sgn = conjugate_clifford_mask(gname, qubits, qx, qz)
                val = coeff if sgn > 0 else -coeff
                nv = nxt.get((nx, nz), Fraction(0)) + val
                if nv == 0:
                    nxt.pop((nx, nz), None)
                else:
                    nxt[(nx, nz)] = nv
            state = nxt

        elif kind in ('pauli_rot', 'pauli_rot_exact', 't_gate'):
            if kind == 't_gate':
                rx, rz = 0, 1 << gate['qubit']
                c_hat = T_GATE_INV_SQRT2_APPROX
                s_hat = T_GATE_INV_SQRT2_APPROX
                defect_cs = 2 * T_GATE_INV_SQRT2_DEFECT
            elif kind == 'pauli_rot_exact':
                rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
                c_hat = pair_to_rat(gate['cos'])
                s_hat = pair_to_rat(gate['sin'])
                defect_cs = Fraction(0)
            else:
                rx, rz = int(gate['x_hex'], 16), int(gate['z_hex'], 16)
                theta = pair_to_rat(gate['theta'])
                c_hat, s_hat, defect_cs = _get_rot_approx(theta)

            # Conjugate rotation generator by active_frame if active
            if active_frame:
                rx, rz, r_sgn = _conj_pauli_by_frame(rx, rz, active_frame)
                if r_sgn < 0:
                    s_hat = -s_hat

            nxt = {}
            anticomm_l1 = Fraction(0)
            for (qx, qz), coeff in state.items():
                ram.tick()
                if pauli_commutes(rx, rz, qx, qz):
                    nv = nxt.get((qx, qz), Fraction(0)) + coeff
                    if nv == 0:
                        nxt.pop((qx, qz), None)
                    else:
                        nxt[(qx, qz)] = nv
                else:
                    anticomm_l1 += abs(coeff)
                    tx, tz, delta = pauli_mul_masks(rx, rz, qx, qz)
                    # Q branch: coeff * c_hat
                    nv1 = nxt.get((qx, qz), Fraction(0)) + coeff * c_hat
                    if nv1 == 0:
                        nxt.pop((qx, qz), None)
                    else:
                        nxt[(qx, qz)] = nv1
                    # i*P*Q branch: (-1 if delta==1 else +1) * coeff * s_hat
                    s_term = (-coeff * s_hat) if delta == 1 else (coeff * s_hat)
                    nv2 = nxt.get((tx, tz), Fraction(0)) + s_term
                    if nv2 == 0:
                        nxt.pop((tx, tz), None)
                    else:
                        nxt[(tx, tz)] = nv2
            state = nxt
            if defect_cs > 0 and anticomm_l1 > 0:
                step_trig_err = defect_cs * anticomm_l1
                trig_err_bound += step_trig_err

        elif kind == 'depolarizing':
            # Depolarizing is C1-invariant (isotropic on X, Y, Z)!
            p = pair_to_rat(gate['p'])
            lam = Fraction(1) - Fraction(4, 3) * p
            qmask = ((1 << n_qubits) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
            nxt = {}
            for (qx, qz), coeff in state.items():
                w = ((qx | qz) & qmask).bit_count()
                val = coeff * (lam ** w) if w else coeff
                if val != 0:
                    nxt[(qx, qz)] = val
            state = nxt

        elif kind == 'dephasing':
            p = pair_to_rat(gate['p'])
            lam = Fraction(1) - 2 * p
            qmask = ((1 << n_qubits) - 1) if gate['qubits'] == 'all' else sum(1 << q for q in gate['qubits'])
            nxt = {}
            for (qx, qz), coeff in state.items():
                wx = (qx & qmask).bit_count()
                val = coeff * (lam ** wx) if wx else coeff
                if val != 0:
                    nxt[(qx, qz)] = val
            state = nxt

        elif kind == 'pauli_damping':
            # Uniform Pauli damping is also C1-invariant!
            gamma = pair_to_rat(gate['gamma'])
            lam = Fraction(1) - gamma
            nxt = {}
            for (qx, qz), coeff in state.items():
                w = pauli_weight(qx, qz)
                val = coeff * (lam ** w) if w else coeff
                if val != 0:
                    nxt[(qx, qz)] = val
            state = nxt

        # Adaptive local single-qubit Clifford frame optimization (exact, zero error)
        if adaptive_frame and state and kind in ('pauli_rot', 'pauli_rot_exact', 't_gate'):
            # Flush old frame before re-optimizing local axes
            if active_frame:
                state = _apply_frame_to_terms(state, active_frame, inverse=True)
            new_frame = _choose_adaptive_c1_frame(state)
            if new_frame:
                state = _apply_frame_to_terms(state, new_frame, inverse=False)
                active_frame = new_frame
                adaptive_frames_log.append({
                    'rev_step': rev_idx,
                    'frame': {str(q): cid for q, cid in sorted(new_frame.items())},
                })
            else:
                active_frame = {}

        # Certified truncation (NEVER silent: accumulates exact discarded 1-norm!)
        if allow_truncation and (max_weight is not None or coeff_cutoff is not None):
            kept: dict[tuple[int, int], Fraction] = {}
            for (qx, qz), coeff in state.items():
                drop = False
                if max_weight is not None and pauli_weight(qx, qz) > max_weight:
                    drop = True
                elif coeff_cutoff is not None and abs(coeff) < coeff_cutoff:
                    drop = True
                if drop:
                    step_drop_err += abs(coeff)
                    step_drop_count += 1
                else:
                    kept[(qx, qz)] = coeff
            state = kept
            trunc_bound += step_drop_err
            dropped_term_count += step_drop_count

        # Hard term budget check
        if len(state) > max_terms:
            if not allow_truncation:
                raise PropResourceDeferred('PROP_MAX_TERMS_EXCEEDED_NO_TRUNCATION', rev_idx, len(state))
            # If truncation is explicitly allowed, keep top max_terms by |coeff| (tie-break deterministically)
            # and add the EXACT 1-norm of every dropped term to trunc_bound!
            ranked = sorted(state.items(), key=lambda kv: (-abs(kv[1]), kv[0][0], kv[0][1]))
            kept_slice = ranked[:max_terms]
            dropped_slice = ranked[max_terms:]
            for _, c_drop in dropped_slice:
                step_drop_err += abs(c_drop)
                step_drop_count += 1
            trunc_bound += sum((abs(c) for _, c in dropped_slice), Fraction(0))
            dropped_term_count += len(dropped_slice)
            state = dict(kept_slice)

        if step_drop_count > 0 or step_trig_err > 0:
            step_logs.append({
                'rev_step': rev_idx,
                'dropped_count': step_drop_count,
                'step_trunc_bound': rat_to_pair(step_drop_err),
                'step_trig_bound': rat_to_pair(step_trig_err),
            })

    # Undo any remaining active local Clifford frame cleanly (exact, zero error!)
    if active_frame:
        state = _apply_frame_to_terms(state, active_frame, inverse=True)
        active_frame = {}

    # Exact initial-state expectation <0^n | O_kept | 0^n>: sum coefficients with x_mask == 0
    exp_hat = sum((c for (qx, _qz), c in state.items() if qx == 0), Fraction(0))
    total_err = trunc_bound + trig_err_bound

    # Physical unitarity/contractivity cap: |<0^n|O(t)|0^n>| <= ||O(0)||_1
    obs_l1 = sum((abs(c) for _, _, c in obs_terms), Fraction(0))
    lo = max(-obs_l1, exp_hat - total_err)
    hi = min(obs_l1, exp_hat + total_err)
    if lo > hi:
        raise AssertionError('QSIM_PROP_INTERVAL_INVERSION')

    inv_defect = None
    if check_involution and is_single_pauli_obs and is_unitary_circuit:
        d = _involution_defect_l1(state)
        inv_defect = rat_to_pair(d) if d is not None else None

    return {
        'mode': 'rational',
        'kept_term_count': len(state),
        'dropped_term_count': dropped_term_count,
        'truncation_bound': rat_to_pair(trunc_bound),
        'trig_error_bound': rat_to_pair(trig_err_bound),
        'total_error_bound': rat_to_pair(total_err),
        'expectation_midpoint': rat_to_pair(exp_hat),
        'interval': {'lo': rat_to_pair(lo), 'hi': rat_to_pair(hi)},
        'is_exact': total_err == 0,
        'involution_defect_l1': inv_defect,
        'adaptive_frames_applied': adaptive_frames_log,
        'step_error_summary': step_logs,
        'obs_l1_norm': rat_to_pair(obs_l1),
    }


def solve_propagate(task: dict) -> dict:
    """Solve a MATH_ENGINE_QSIM_PROP_TASK_V1 request (untrusted producer)."""
    require_ram()
    n_qubits = int(task['n_qubits'])
    if n_qubits < 1:
        raise ValueError('QSIM_PROP_INVALID_N_QUBITS')
    mode = str(task.get('mode', 'rational'))
    norm_gates = [_normalize_gate(n_qubits, g) for g in task['gates']]
    obs_terms: list[tuple[int, int, Fraction]] = []
    for item in task['observable']:
        xm, zm = _parse_pauli_spec(n_qubits, item)
        coeff = pair_to_rat(item['coeff'])
        obs_terms.append((xm, zm, coeff))

    policy = {
        'mode': mode,
        'max_weight': int(task['max_weight']) if task.get('max_weight') is not None else None,
        'coeff_cutoff': rat_to_pair(pair_to_rat(task['coeff_cutoff'])) if task.get('coeff_cutoff') is not None else None,
        'max_terms': int(task.get('max_terms', 8192)),
        'allow_truncation': bool(task.get('allow_truncation', True)),
        'trig_order': int(task.get('trig_order', 10)),
        'adaptive_frame': bool(task.get('adaptive_frame', False)),
    }

    if mode == 'symbolic':
        res = _propagate_symbolic(
            n_qubits,
            norm_gates,
            obs_terms,
            trig_order=policy['trig_order'],
            max_terms=policy['max_terms'],
        )
    elif mode == 'rational':
        res = _propagate_rational(
            n_qubits,
            norm_gates,
            obs_terms,
            max_weight=policy['max_weight'],
            coeff_cutoff=pair_to_rat(policy['coeff_cutoff']) if policy['coeff_cutoff'] is not None else None,
            max_terms=policy['max_terms'],
            allow_truncation=policy['allow_truncation'],
            trig_order=policy['trig_order'],
            adaptive_frame=policy['adaptive_frame'],
            check_involution=bool(task.get('check_involution', True)),
        )
    else:
        raise ValueError(f'QSIM_PROP_UNKNOWN_MODE:{mode}')

    claim = {
        'kind': 'pauli_propagation',
        'n_qubits': n_qubits,
        'gates': norm_gates,
        'observable': [
            {'x_hex': hex(xm), 'z_hex': hex(zm), 'coeff': rat_to_pair(c)}
            for xm, zm, c in obs_terms
        ],
        'policy': policy,
        'expectation_midpoint': res['expectation_midpoint'],
        'truncation_bound': res['truncation_bound'],
        'trig_error_bound': res['trig_error_bound'],
        'total_error_bound': res['total_error_bound'],
        'interval': res['interval'],
        'is_exact': res['is_exact'],
        'kept_term_count': res['kept_term_count'],
        'involution_defect_l1': res['involution_defect_l1'],
    }
    witness = {
        'mode': res['mode'],
        'dropped_term_count': res.get('dropped_term_count', 0),
        'adaptive_frames_applied': res.get('adaptive_frames_applied', []),
        'step_error_summary': res.get('step_error_summary', []),
        'symbolic_expectation': res.get('symbolic_expectation'),
        'angle_map': res.get('angle_map'),
    }
    return {'claim': claim, 'witness': witness}
