"""Phase 2 (DUD-Q02): Exact Dynamical Lie Algebra (g-sim) closure & certified evolution.

Given a Pauli Hamiltonian H = sum_k alpha_k P_k (alpha_k in Q):
  1. Closes the Dynamical Lie Algebra g = <{i P_k}>_Lie under exact symplectic
     commutators [i P_a, i P_b] = +-2 (i P_c), emitting:
       - Canonical orthogonal Pauli basis B_0, ..., B_{d-1} and exact dim(g) = d
       - Parent derivation witness for every basis element (proving B subset g)
       - Exact generator adjoint structure constants f_{k, b}^c (proving [i P_k, B] subset B,
         hence g subset span(B) by Jacobi identity)
       - Optional full sparse pairwise structure constants f_{a, b}^c (for d <= 128)
  2. Builds the exact skew-symmetric adjoint matrix A = sum_k alpha_k ad_{i P_k} in Q^{d x d}
     and computes certified Heisenberg expectation <0^n | e^{iHt} O e^{-iHt} | 0^n> in [L, U]
     using pure exact integer-scaled sparse Taylor matvecs + rigorous orthogonal-group
     Cauchy-Schwarz remainder bound (ZERO floating-point matrix exponentials).
  3. Enforces math_memory_guard.RamProgress() and max_dla_dim on every bracket step:
     non-integrable / chaotic models exceeding budget halt cleanly with RESOURCE_DEFERRED
     and a certified lower bound on dim(g).

Untrusted producer module: all certificates must be independently replayed by qsim_replay.py.
"""
from __future__ import annotations

from fractions import Fraction
from math import factorial, isqrt, lcm

from math_memory_guard import RamProgress, require_ram
from .qsim_pauli import (
    PauliString,
    pair_to_rat,
    pauli_skew_commutator,
    rat_to_pair,
)


class DlaResourceDeferred(Exception):
    def __init__(self, reason: str, dim_lower_bound: int):
        super().__init__(reason)
        self.reason = reason
        self.dim_lower_bound = dim_lower_bound


def _parse_pauli_term_list(n_qubits: int, terms: list[dict]) -> list[tuple[int, int, Fraction]]:
    out: list[tuple[int, int, Fraction]] = []
    limit = (1 << n_qubits) - 1
    for item in terms:
        if 'x_hex' in item and 'z_hex' in item:
            xm = int(item['x_hex'], 16)
            zm = int(item['z_hex'], 16)
        elif 'x_mask' in item and 'z_mask' in item:
            xm = int(item['x_mask'])
            zm = int(item['z_mask'])
        elif 'label' in item:
            ps = PauliString.from_label(item['label'])
            if ps.n_qubits != n_qubits:
                raise ValueError('QSIM_DLA_LABEL_LEN_MISMATCH')
            xm, zm = ps.x_mask, ps.z_mask
        elif 'ops' in item:
            ps = PauliString.from_sparse(n_qubits, {int(k): v for k, v in item['ops'].items()})
            xm, zm = ps.x_mask, ps.z_mask
        else:
            raise ValueError('QSIM_DLA_BAD_TERM_SPEC')
        if xm < 0 or zm < 0 or (xm & ~limit) or (zm & ~limit):
            raise ValueError('QSIM_DLA_MASK_OUT_OF_RANGE')
        coeff = pair_to_rat(item['coeff'])
        out.append((xm, zm, coeff))
    return out


def close_dynamical_lie_algebra(
    n_qubits: int,
    generators: list[tuple[int, int]],
    *,
    max_dla_dim: int = 4096,
    include_full_structure_constants: bool | None = None,
) -> dict:
    """Compute exact Lie closure g = <{i P_k}>_Lie with derivation & closure witnesses."""
    ram = RamProgress()
    if n_qubits < 1:
        raise ValueError('QSIM_DLA_INVALID_N_QUBITS')
    if max_dla_dim < 1:
        raise ValueError('QSIM_DLA_INVALID_MAX_DIM')

    # Deduplicate non-identity Hermitian generators while preserving original order
    unique_gens: list[tuple[int, int]] = []
    gen_seen: set[tuple[int, int]] = set()
    for xm, zm in generators:
        if xm == 0 and zm == 0:
            continue  # Identity is central and generates no brackets
        key = (xm, zm)
        if key not in gen_seen:
            gen_seen.add(key)
            unique_gens.append(key)

    basis: list[tuple[int, int]] = []
    mask_to_idx: dict[tuple[int, int], int] = {}
    parents: list[dict] = []

    for g_idx, key in enumerate(unique_gens):
        if len(basis) >= max_dla_dim:
            raise DlaResourceDeferred('DLA_MAX_DIM_EXCEEDED_ON_GENERATORS', len(basis) + 1)
        mask_to_idx[key] = len(basis)
        basis.append(key)
        parents.append({'kind': 'generator', 'gen_index': g_idx})

    # BFS closure under ad_{i P_k}
    # By Jacobi identity, span(basis) is closed under all [B_a, B_b] iff it is closed under all [i P_k, B_b].
    head = 0
    while head < len(basis):
        bx, bz = basis[head]
        for g_idx, (gx, gz) in enumerate(unique_gens):
            ram.tick()
            res = pauli_skew_commutator(gx, gz, bx, bz)
            if res is None:
                continue
            nx, nz, coeff_int = res
            nkey = (nx, nz)
            if nkey not in mask_to_idx:
                if len(basis) >= max_dla_dim:
                    raise DlaResourceDeferred('DLA_MAX_DIM_EXCEEDED', len(basis) + 1)
                mask_to_idx[nkey] = len(basis)
                basis.append(nkey)
                parents.append({
                    'kind': 'bracket',
                    'gen_index': g_idx,
                    'parent_idx': head,
                    'coeff': coeff_int,
                })
        head += 1

    dim = len(basis)

    # Exact generator adjoint structure constants: [i G_k, i B_b] = coeff * (i B_c)
    gen_adjoint: list[list[list[int]]] = [[] for _ in range(len(unique_gens))]
    for g_idx, (gx, gz) in enumerate(unique_gens):
        entries: list[list[int]] = []
        for b_idx, (bx, bz) in enumerate(basis):
            ram.tick()
            res = pauli_skew_commutator(gx, gz, bx, bz)
            if res is not None:
                nx, nz, coeff_int = res
                c_idx = mask_to_idx[(nx, nz)]
                entries.append([b_idx, c_idx, coeff_int])
        gen_adjoint[g_idx] = entries

    # Optional full pairwise structure constants f_{ab}^c for a < b (default when dim <= 128)
    if include_full_structure_constants is None:
        include_full_structure_constants = dim <= 128
    full_structure_constants: list[list[int]] | None = None
    if include_full_structure_constants:
        full_sc: list[list[int]] = []
        for a_idx in range(dim):
            ax, az = basis[a_idx]
            for b_idx in range(a_idx + 1, dim):
                ram.tick()
                bx, bz = basis[b_idx]
                res = pauli_skew_commutator(ax, az, bx, bz)
                if res is not None:
                    nx, nz, coeff_int = res
                    c_idx = mask_to_idx[(nx, nz)]
                    full_sc.append([a_idx, b_idx, c_idx, coeff_int])
        full_structure_constants = full_sc

    return {
        'n_qubits': n_qubits,
        'unique_generators': unique_gens,
        'basis': basis,
        'mask_to_idx': mask_to_idx,
        'parents': parents,
        'dim': dim,
        'gen_adjoint': gen_adjoint,
        'full_structure_constants': full_structure_constants,
    }


def _close_ad_orbit(
    n_qubits: int,
    generators: list[tuple[int, int]],
    seed_masks: list[tuple[int, int]],
    *,
    max_dim: int = 4096,
) -> dict:
    """Close the smallest ad_{i G_k}-invariant Pauli subspace containing seed_masks."""
    ram = RamProgress()
    unique_gens: list[tuple[int, int]] = []
    seen_g: set[tuple[int, int]] = set()
    for xm, zm in generators:
        if xm == 0 and zm == 0:
            continue
        if (xm, zm) not in seen_g:
            seen_g.add((xm, zm))
            unique_gens.append((xm, zm))

    basis: list[tuple[int, int]] = []
    mask_to_idx: dict[tuple[int, int], int] = {}
    parents: list[dict] = []
    for s_idx, (xm, zm) in enumerate(seed_masks):
        if (xm, zm) not in mask_to_idx:
            if len(basis) >= max_dim:
                raise DlaResourceDeferred('ORBIT_MAX_DIM_EXCEEDED', len(basis) + 1)
            mask_to_idx[(xm, zm)] = len(basis)
            basis.append((xm, zm))
            parents.append({'kind': 'seed', 'seed_index': s_idx})

    head = 0
    while head < len(basis):
        bx, bz = basis[head]
        for g_idx, (gx, gz) in enumerate(unique_gens):
            ram.tick()
            res = pauli_skew_commutator(gx, gz, bx, bz)
            if res is None:
                continue
            nx, nz, coeff_int = res
            if (nx, nz) not in mask_to_idx:
                if len(basis) >= max_dim:
                    raise DlaResourceDeferred('ORBIT_MAX_DIM_EXCEEDED', len(basis) + 1)
                mask_to_idx[(nx, nz)] = len(basis)
                basis.append((nx, nz))
                parents.append({
                    'kind': 'bracket',
                    'gen_index': g_idx,
                    'parent_idx': head,
                    'coeff': coeff_int,
                })
        head += 1

    gen_adjoint: list[list[list[int]]] = [[] for _ in range(len(unique_gens))]
    for g_idx, (gx, gz) in enumerate(unique_gens):
        entries: list[list[int]] = []
        for b_idx, (bx, bz) in enumerate(basis):
            ram.tick()
            res = pauli_skew_commutator(gx, gz, bx, bz)
            if res is not None:
                nx, nz, coeff_int = res
                entries.append([b_idx, mask_to_idx[(nx, nz)], coeff_int])
        gen_adjoint[g_idx] = entries

    return {
        'n_qubits': n_qubits,
        'unique_generators': unique_gens,
        'basis': basis,
        'mask_to_idx': mask_to_idx,
        'parents': parents,
        'dim': len(basis),
        'gen_adjoint': gen_adjoint,
        'full_structure_constants': None,
    }


def _evolve_sparse_adjoint_certified(
    basis: list[tuple[int, int]],
    mask_to_idx: dict[tuple[int, int], int],
    unique_gens: list[tuple[int, int]],
    gen_coeffs: dict[tuple[int, int], Fraction],
    gen_adjoint: list[list[list[int]]],
    obs_terms: list[tuple[int, int, Fraction]],
    time_t: Fraction,
    *,
    taylor_order: int = 24,
    auto_target_tol: Fraction | None = Fraction(1, 10**12),
    max_taylor_order: int = 80,
) -> dict:
    """Certified Heisenberg expectation <0^n| e^{iHt} O e^{-iHt} |0^n> via exact integer matvecs.

    Mathematical guarantee (Grade I):
      Let A = sum_k alpha_k ad_{i G_k}. Since A^T = -A in the orthonormal Pauli basis,
      exp(s A) is orthogonal (||exp(s A)||_2 = 1 for all s in R).
      By Taylor's theorem with integral remainder:
        R_K(t) = e^{tA} e(0) - sum_{k=0}^K (t^k / k!) A^k e(0)
        ||R_K(t)||_2 <= || (t A)^{K+1} e(0) ||_2 / (K+1)!.
      For initial state |0^n>, v_init[a] = 1 iff basis[a].x_mask == 0 else 0, so
        ||v_init||_2 = sqrt(N_diag),
      and by Cauchy-Schwarz:
        | <0^n| O(t) |0^n> - O_hat_K | <= sqrt(N_diag) * || (t A)^{K+1} e(0) ||_2 / (K+1)!.
      Using exact integer ceiling sqrt(N_diag * ||w_{K+1}||_2^2), the enclosure [L, U]
      is 100% exact rational arithmetic with ZERO floating-point operations.
    """
    ram = RamProgress()
    dim = len(basis)

    # Separate any identity term in O (invariant under unitary evolution)
    identity_const = Fraction(0)
    e0_frac: dict[int, Fraction] = {}
    for xm, zm, coeff in obs_terms:
        if coeff == 0:
            continue
        if xm == 0 and zm == 0:
            identity_const += coeff
            continue
        idx = mask_to_idx.get((xm, zm))
        if idx is None:
            raise ValueError('QSIM_DLA_OBSERVABLE_NOT_IN_SUBSPACE')
        e0_frac[idx] = e0_frac.get(idx, Fraction(0)) + coeff

    # Build sparse rational matrix T = t * A (columns b -> list of (row c, val))
    # Recall [i H, i B_b] = sum_k alpha_k [i G_k, i B_b] = sum_c T_{c, b} (i B_c)
    t_mat_frac: dict[tuple[int, int], Fraction] = {}
    for g_idx, g_key in enumerate(unique_gens):
        alpha = gen_coeffs.get(g_key, Fraction(0))
        if alpha == 0:
            continue
        scale = time_t * alpha
        for b_idx, c_idx, coeff_int in gen_adjoint[g_idx]:
            ram.tick()
            val = scale * coeff_int
            if val != 0:
                key = (c_idx, b_idx)
                nxt = t_mat_frac.get(key, Fraction(0)) + val
                if nxt == 0:
                    t_mat_frac.pop(key, None)
                else:
                    t_mat_frac[key] = nxt

    # Common integer denominator D for T = (1/D) * M
    D = 1
    for val in t_mat_frac.values():
        D = lcm(D, val.denominator)

    # Build sparse integer adjacency for M (source col b -> list of (dst row c, int_val))
    m_cols: list[list[tuple[int, int]]] = [[] for _ in range(dim)]
    for (c_idx, b_idx), val in t_mat_frac.items():
        iv = (val * D).numerator
        if iv != 0:
            m_cols[b_idx].append((c_idx, iv))

    # Common integer denominator D0 for e(0) = (1/D0) * v0
    D0 = 1
    for val in e0_frac.values():
        D0 = lcm(D0, val.denominator)
    w_cur: dict[int, int] = {}
    for idx, val in e0_frac.items():
        iv = (val * D0).numerator
        if iv != 0:
            w_cur[idx] = iv

    diag_indices = [idx for idx, (xm, _zm) in enumerate(basis) if xm == 0]
    diag_set = set(diag_indices)
    n_diag = len(diag_indices)

    # Iteratively compute w_k = M^k v0 in exact integers
    # Accumulate scalar expectation sum_{k=0}^K p_k / (D0 * D^k * k!)
    exp_hat = identity_const
    d_pow = 1
    k_fact = 1
    actual_order = 0
    rem_bound = Fraction(0)

    target_k = max(1, taylor_order)
    k = 0
    while True:
        ram.tick()
        # Dot with v_init
        p_k = 0
        for idx, val in w_cur.items():
            if idx in diag_set:
                p_k += val
        if p_k != 0:
            exp_hat += Fraction(p_k, D0 * d_pow * k_fact)

        # Compute next vector w_{k+1} = M * w_cur (sparse integer matvec!)
        w_next: dict[int, int] = {}
        for b_idx, val in w_cur.items():
            for c_idx, m_cb in m_cols[b_idx]:
                nxt = w_next.get(c_idx, 0) + m_cb * val
                if nxt == 0:
                    w_next.pop(c_idx, None)
                else:
                    w_next[c_idx] = nxt

        next_d_pow = d_pow * D
        next_fact = k_fact * (k + 1)

        if not w_next:
            # Exact finite termination (nilpotent/zero action)
            actual_order = k
            rem_bound = Fraction(0)
            break

        if k >= target_k:
            # Compute exact rational upper bound on sqrt(N_diag * ||w_{k+1}||_2^2) / (D0 * D^{k+1} * (k+1)!)
            norm_sq_int = sum(v * v for v in w_next.values())
            prod_sq = n_diag * norm_sq_int
            root_floor = isqrt(prod_sq)
            root_ceil = root_floor if root_floor * root_floor == prod_sq else root_floor + 1
            rem_bound = Fraction(root_ceil, D0 * next_d_pow * next_fact)
            actual_order = k
            if auto_target_tol is None or rem_bound <= auto_target_tol or k >= max_taylor_order:
                break

        w_cur = w_next
        d_pow = next_d_pow
        k_fact = next_fact
        k += 1

    # Physical unitarity cap: if |O| <= ||O||_1, expectation is also bounded by [-||O||_1, +||O||_1]
    obs_l1 = sum((abs(c) for _, _, c in obs_terms), Fraction(0))
    lo = max(-obs_l1, exp_hat - rem_bound)
    hi = min(obs_l1, exp_hat + rem_bound)
    if lo > hi:
        # Impossible unless bug; fail closed
        raise AssertionError('QSIM_DLA_INTERVAL_INVERSION')

    return {
        'taylor_order_used': actual_order,
        'exact_midpoint': rat_to_pair(exp_hat),
        'remainder_bound': rat_to_pair(rem_bound),
        'interval': {'lo': rat_to_pair(lo), 'hi': rat_to_pair(hi)},
        'n_diag_basis': n_diag,
        'obs_l1_norm': rat_to_pair(obs_l1),
        'is_exact_zero_remainder': rem_bound == 0,
    }


def solve_dla(task: dict) -> dict:
    """Solve a MATH_ENGINE_QSIM_DLA_TASK_V1 request (untrusted producer)."""
    require_ram()
    n_qubits = int(task['n_qubits'])
    raw_ham = task['hamiltonian']
    ham_terms = _parse_pauli_term_list(n_qubits, raw_ham)
    max_dla_dim = int(task.get('max_dla_dim', 4096))
    closure_mode = str(task.get('closure_mode', 'dla'))
    include_full_sc = task.get('include_full_structure_constants', None)

    gen_coeffs: dict[tuple[int, int], Fraction] = {}
    gens_ordered: list[tuple[int, int]] = []
    for xm, zm, coeff in ham_terms:
        if xm == 0 and zm == 0:
            continue
        key = (xm, zm)
        if key not in gen_coeffs:
            gens_ordered.append(key)
        gen_coeffs[key] = gen_coeffs.get(key, Fraction(0)) + coeff

    raw_obs = task.get('observable')
    obs_terms = _parse_pauli_term_list(n_qubits, raw_obs) if raw_obs is not None else None

    if closure_mode == 'dla':
        closure = close_dynamical_lie_algebra(
            n_qubits,
            gens_ordered,
            max_dla_dim=max_dla_dim,
            include_full_structure_constants=include_full_sc,
        )
    elif closure_mode == 'ad_orbit':
        if obs_terms is None:
            raise ValueError('QSIM_DLA_ORBIT_REQUIRES_OBSERVABLE')
        seeds = [(xm, zm) for xm, zm, c in obs_terms if not (xm == 0 and zm == 0) and c != 0]
        closure = _close_ad_orbit(n_qubits, gens_ordered, seeds, max_dim=max_dla_dim)
    else:
        raise ValueError(f'QSIM_DLA_UNKNOWN_CLOSURE_MODE:{closure_mode}')

    evolution = None
    if obs_terms is not None and 'time' in task:
        time_t = pair_to_rat(task['time'])
        taylor_order = int(task.get('taylor_order', 24))
        max_taylor_order = int(task.get('max_taylor_order', 80))
        tol_raw = task.get('target_tol', [1, 10**12])
        target_tol = pair_to_rat(tol_raw) if tol_raw is not None else None
        evolution = _evolve_sparse_adjoint_certified(
            closure['basis'],
            closure['mask_to_idx'],
            closure['unique_generators'],
            gen_coeffs,
            closure['gen_adjoint'],
            obs_terms,
            time_t,
            taylor_order=taylor_order,
            auto_target_tol=target_tol,
            max_taylor_order=max_taylor_order,
        )

    claim = {
        'kind': 'dla_gsim',
        'n_qubits': n_qubits,
        'closure_mode': closure_mode,
        'hamiltonian': [
            {'x_hex': hex(xm), 'z_hex': hex(zm), 'coeff': rat_to_pair(c)}
            for xm, zm, c in ham_terms
        ],
        'dla_dimension': closure['dim'],
        'observable': (
            [
                {'x_hex': hex(xm), 'z_hex': hex(zm), 'coeff': rat_to_pair(c)}
                for xm, zm, c in obs_terms
            ]
            if obs_terms is not None
            else None
        ),
        'time': rat_to_pair(pair_to_rat(task['time'])) if 'time' in task else None,
        'evolution': evolution,
    }
    witness = {
        'unique_generators': [[hex(x), hex(z)] for x, z in closure['unique_generators']],
        'basis': [[hex(x), hex(z)] for x, z in closure['basis']],
        'parents': closure['parents'],
        'gen_adjoint': closure['gen_adjoint'],
        'full_structure_constants': closure['full_structure_constants'],
    }
    return {'claim': claim, 'witness': witness}
