"""Phase 3B (DUD-Q03): 50-to-100+ qubit certified Trotter & generator-uncertainty bounds.

Computes exact algebraic commutator 1-norm bounds (zero floating-point trust):
  1. 1st-order Lie-Trotter bound (Childs et al., PRX 11, 011020, 2021):
       eps_trot1 = (t^2 / (2r)) * sum_{j} || sum_{k > j} [H_k, H_j] ||_1
  2. 2nd-order Suzuki-Trotter bound (Childs et al., PRX 11, 011020, 2021, Prop. 10):
       eps_trot2 = (t^3 / r^2) * (
           (1/12) * sum_{g1} || sum_{g3 > g1} [H_{g3}, sum_{g2 > g1} [H_{g2}, H_{g1}]] ||_1
         + (1/24) * sum_{g1} || [H_{g1}, [H_{g1}, sum_{g2 > g1} H_{g2}]] ||_1
       )
  3. Generator-uncertainty propagation (Duhamel's formula):
       Given certified rational uncertainties |c_m_true - c_m| <= delta_m:
         Delta_gen(t) = |t| * sum_m delta_m * ||P_m||_op = |t| * sum_m delta_m.
  4. End-to-end triangle-inequality composition for any observable O:
       eps_unitary = eps_trot + Delta_gen(t)
       eps_obs_trotter_gen = 2 * ||O||_1 * eps_unitary
       (optionally composed with backward Heisenberg Pauli propagation eps_prop).

Uses qubit-support adjacency indexing so 100+ qubit local 1D/2D Hamiltonians evaluate
in milliseconds in exact Fraction arithmetic.

Untrusted producer module: all certificates must be independently replayed by qsim_replay.py.
"""
from __future__ import annotations

from fractions import Fraction

from math_memory_guard import RamProgress, require_ram
from .qsim_pauli import (
    PauliString,
    pair_to_rat,
    pauli_skew_commutator,
    rat_to_pair,
)


def _parse_hamiltonian_with_uncertainties(
    n_qubits: int,
    raw_terms: list[dict],
) -> list[tuple[int, int, Fraction, Fraction]]:
    limit = (1 << n_qubits) - 1
    out: list[tuple[int, int, Fraction, Fraction]] = []
    for item in raw_terms:
        if 'x_hex' in item and 'z_hex' in item:
            xm = int(item['x_hex'], 16)
            zm = int(item['z_hex'], 16)
        elif 'x_mask' in item and 'z_mask' in item:
            xm = int(item['x_mask'])
            zm = int(item['z_mask'])
        elif 'label' in item:
            ps = PauliString.from_label(item['label'])
            if ps.n_qubits != n_qubits:
                raise ValueError('QSIM_TROTTER_LABEL_LEN_MISMATCH')
            xm, zm = ps.x_mask, ps.z_mask
        elif 'ops' in item:
            ps = PauliString.from_sparse(n_qubits, {int(k): v for k, v in item['ops'].items()})
            xm, zm = ps.x_mask, ps.z_mask
        else:
            raise ValueError('QSIM_TROTTER_BAD_TERM_SPEC')
        if xm < 0 or zm < 0 or (xm & ~limit) or (zm & ~limit):
            raise ValueError('QSIM_TROTTER_MASK_OUT_OF_RANGE')
        coeff = pair_to_rat(item['coeff'])
        delta = pair_to_rat(item.get('delta', [0, 1]))
        if delta < 0:
            raise ValueError('QSIM_TROTTER_NEGATIVE_DELTA')
        out.append((xm, zm, coeff, delta))
    return out


def _build_site_index(terms: list[tuple[int, int, Fraction, Fraction]]) -> dict[int, list[int]]:
    site_to_terms: dict[int, list[int]] = {}
    for idx, (xm, zm, _c, _d) in enumerate(terms):
        sup = xm | zm
        while sup:
            lsb = sup & -sup
            q = lsb.bit_length() - 1
            site_to_terms.setdefault(q, []).append(idx)
            sup ^= lsb
    return site_to_terms


def _overlapping_indices_after(
    xm: int,
    zm: int,
    min_idx: int,
    site_to_terms: dict[int, list[int]],
) -> set[int]:
    cands: set[int] = set()
    sup = xm | zm
    while sup:
        lsb = sup & -sup
        q = lsb.bit_length() - 1
        for j in site_to_terms.get(q, ()):
            if j > min_idx:
                cands.add(j)
        sup ^= lsb
    return cands


def compute_trotter_and_uncertainty_bounds(
    n_qubits: int,
    terms: list[tuple[int, int, Fraction, Fraction]],
    time_t: Fraction,
    trotter_steps: int,
    *,
    order: int = 2,
    obs_l1_norm: Fraction = Fraction(1),
    propagation_error: Fraction = Fraction(0),
) -> dict:
    """Compute exact 1st- and 2nd-order Trotter bounds + generator-uncertainty drift."""
    ram = RamProgress()
    if n_qubits < 1:
        raise ValueError('QSIM_TROTTER_INVALID_N_QUBITS')
    if trotter_steps < 1:
        raise ValueError('QSIM_TROTTER_INVALID_STEPS')
    if order not in (1, 2):
        raise ValueError('QSIM_TROTTER_ORDER_MUST_BE_1_OR_2')
    if obs_l1_norm < 0 or propagation_error < 0:
        raise ValueError('QSIM_TROTTER_NEGATIVE_NORM_OR_PROP_ERR')

    abs_t = abs(Fraction(time_t))
    r = int(trotter_steps)
    site_to_terms = _build_site_index(terms)
    m = len(terms)

    # Generator-uncertainty drift: Delta_gen(t) = |t| * sum_j delta_j
    delta_sum = sum((d for _, _, _, d in terms), Fraction(0))
    gen_drift = abs_t * delta_sum

    # 1st-order commutator norm:
    # For each g1, compute C_{g1} = sum_{g2 > g1} [H_{g2}, H_{g1}] (purely imaginary coeffs -> store real factor of i)
    alpha1_collected = Fraction(0)
    alpha1_pairwise = Fraction(0)
    nonzero_comm1_pairs = 0

    # 2nd-order commutator norms (if order == 2):
    alpha2_term1 = Fraction(0)  # sum_{g1} || [sum_{g3 > g1} H_{g3}, C_{g1}] ||_1
    alpha2_term2 = Fraction(0)  # sum_{g1} || [H_{g1}, C_{g1}] ||_1
    nonzero_comm2_triples = 0

    for g1 in range(m):
        ram.tick()
        x1, z1, c1, _ = terms[g1]
        if c1 == 0 or (x1 == 0 and z1 == 0):
            continue
        cands2 = _overlapping_indices_after(x1, z1, g1, site_to_terms)
        # C_{g1} = sum_{g2 > g1} [H_{g2}, H_{g1}] = i * sum_Q coeff_Q * Q
        # Since [P_a, P_b] = (-skew_coeff) * i * P_c:
        inner_c: dict[tuple[int, int], Fraction] = {}
        for g2 in cands2:
            ram.tick()
            x2, z2, c2, _ = terms[g2]
            if c2 == 0:
                continue
            res = pauli_skew_commutator(x2, z2, x1, z1)
            if res is None:
                continue
            xc, zc, skew_c = res
            nonzero_comm1_pairs += 1
            # coeff of i*P_c in [H_{g2}, H_{g1}] is (-skew_c) * c2 * c1
            val = Fraction(-skew_c) * c2 * c1
            alpha1_pairwise += abs(val)
            nxt = inner_c.get((xc, zc), Fraction(0)) + val
            if nxt == 0:
                inner_c.pop((xc, zc), None)
            else:
                inner_c[(xc, zc)] = nxt

        if not inner_c:
            continue

        alpha1_collected += sum((abs(v) for v in inner_c.values()), Fraction(0))

        if order == 2:
            # Term 2: [H_{g1}, C_{g1}] = sum_Q (c1 * v_Q) * i * [P_{g1}, Q]
            # [P_d, i*Q] = i * (-skew_coeff(P_d, Q)) * i * R = (+skew_coeff(P_d, Q)) * R (real!)
            # Wait: check sign carefully:
            #   C_{g1} = i * v_Q * Q
            #   [P_d, Q] = (-skew_2) * i * R
            #   [P_d, i * v_Q * Q] = i * v_Q * (-skew_2) * i * R = (+skew_2) * v_Q * R !
            nested_t2: dict[tuple[int, int], Fraction] = {}
            nested_t1: dict[tuple[int, int], Fraction] = {}

            for (xq, zq), vq in inner_c.items():
                ram.tick()
                # [H_{g1}, i * vq * Q]
                res2 = pauli_skew_commutator(x1, z1, xq, zq)
                if res2 is not None:
                    xr, zr, skew2 = res2
                    val2 = Fraction(skew2) * c1 * vq
                    nxt2 = nested_t2.get((xr, zr), Fraction(0)) + val2
                    if nxt2 == 0:
                        nested_t2.pop((xr, zr), None)
                    else:
                        nested_t2[(xr, zr)] = nxt2
                    nonzero_comm2_triples += 1

                # sum_{g3 > g1} [H_{g3}, i * vq * Q]
                cands3 = _overlapping_indices_after(xq, zq, g1, site_to_terms)
                for g3 in cands3:
                    ram.tick()
                    x3, z3, c3, _ = terms[g3]
                    if c3 == 0:
                        continue
                    res3 = pauli_skew_commutator(x3, z3, xq, zq)
                    if res3 is None:
                        continue
                    xr, zr, skew3 = res3
                    val3 = Fraction(skew3) * c3 * vq
                    nxt1 = nested_t1.get((xr, zr), Fraction(0)) + val3
                    if nxt1 == 0:
                        nested_t1.pop((xr, zr), None)
                    else:
                        nested_t1[(xr, zr)] = nxt1
                    nonzero_comm2_triples += 1

            alpha2_term1 += sum((abs(v) for v in nested_t1.values()), Fraction(0))
            alpha2_term2 += sum((abs(v) for v in nested_t2.values()), Fraction(0))

    eps_trot1 = (abs_t * abs_t * alpha1_collected) / (2 * r)
    eps_trot1_pairwise = (abs_t * abs_t * alpha1_pairwise) / (2 * r)

    if order == 2:
        alpha2_combined = alpha2_term1 / 12 + alpha2_term2 / 24
        eps_trot2 = (abs_t * abs_t * abs_t * alpha2_combined) / (r * r)
        active_trot = eps_trot2
    else:
        alpha2_combined = None
        eps_trot2 = None
        active_trot = eps_trot1

    eps_unitary_total = active_trot + gen_drift
    eps_obs_trotter_gen = 2 * obs_l1_norm * eps_unitary_total
    eps_obs_composed = propagation_error + eps_obs_trotter_gen

    return {
        'order': order,
        'n_qubits': n_qubits,
        'term_count': m,
        'time': rat_to_pair(abs_t),
        'trotter_steps': r,
        'nonzero_comm1_pairs': nonzero_comm1_pairs,
        'nonzero_comm2_triples': nonzero_comm2_triples,
        'alpha1_collected': rat_to_pair(alpha1_collected),
        'alpha1_pairwise': rat_to_pair(alpha1_pairwise),
        'alpha2_term1': rat_to_pair(alpha2_term1) if order == 2 else None,
        'alpha2_term2': rat_to_pair(alpha2_term2) if order == 2 else None,
        'alpha2_combined': rat_to_pair(alpha2_combined) if order == 2 else None,
        'eps_trotter_1st': rat_to_pair(eps_trot1),
        'eps_trotter_1st_pairwise': rat_to_pair(eps_trot1_pairwise),
        'eps_trotter_2nd': rat_to_pair(eps_trot2) if order == 2 else None,
        'active_trotter_bound': rat_to_pair(active_trot),
        'generator_delta_sum': rat_to_pair(delta_sum),
        'generator_uncertainty_drift': rat_to_pair(gen_drift),
        'unitary_error_bound': rat_to_pair(eps_unitary_total),
        'obs_l1_norm': rat_to_pair(obs_l1_norm),
        'propagation_error': rat_to_pair(propagation_error),
        'observable_trotter_gen_bound': rat_to_pair(eps_obs_trotter_gen),
        'observable_total_bound': rat_to_pair(eps_obs_composed),
    }


def solve_trotter(task: dict) -> dict:
    """Solve a MATH_ENGINE_QSIM_TROTTER_TASK_V1 request (untrusted producer)."""
    require_ram()
    n_qubits = int(task['n_qubits'])
    terms = _parse_hamiltonian_with_uncertainties(n_qubits, task['hamiltonian'])
    time_t = pair_to_rat(task['time'])
    trotter_steps = int(task['trotter_steps'])
    order = int(task.get('order', 2))
    obs_l1 = pair_to_rat(task.get('obs_l1_norm', [1, 1]))
    prop_err = pair_to_rat(task.get('propagation_error', [0, 1]))
    prop_mid_raw = task.get('propagation_midpoint')

    bounds = compute_trotter_and_uncertainty_bounds(
        n_qubits,
        terms,
        time_t,
        trotter_steps,
        order=order,
        obs_l1_norm=obs_l1,
        propagation_error=prop_err,
    )

    composed_interval = None
    if prop_mid_raw is not None:
        mid = pair_to_rat(prop_mid_raw)
        tot = pair_to_rat(bounds['observable_total_bound'])
        lo = max(-obs_l1, mid - tot)
        hi = min(obs_l1, mid + tot)
        if lo > hi:
            raise AssertionError('QSIM_TROTTER_INTERVAL_INVERSION')
        composed_interval = {'lo': rat_to_pair(lo), 'hi': rat_to_pair(hi)}

    claim = {
        'kind': 'trotter_uncertainty_bound',
        'n_qubits': n_qubits,
        'hamiltonian': [
            {
                'x_hex': hex(xm),
                'z_hex': hex(zm),
                'coeff': rat_to_pair(c),
                'delta': rat_to_pair(d),
            }
            for xm, zm, c, d in terms
        ],
        'time': rat_to_pair(abs(time_t)),
        'trotter_steps': trotter_steps,
        'order': order,
        'obs_l1_norm': rat_to_pair(obs_l1),
        'propagation_error': rat_to_pair(prop_err),
        'propagation_midpoint': rat_to_pair(pair_to_rat(prop_mid_raw)) if prop_mid_raw is not None else None,
        'bounds': bounds,
        'composed_interval': composed_interval,
    }
    witness = {
        'formula': (
            'CHILDS_2021_PROP10_SUZUKI2_PLUS_DUHAMEL_GEN_UNCERTAINTY'
            if order == 2
            else 'CHILDS_2021_PROP9_TROTTER1_PLUS_DUHAMEL_GEN_UNCERTAINTY'
        ),
        'nonzero_comm1_pairs': bounds['nonzero_comm1_pairs'],
        'nonzero_comm2_triples': bounds['nonzero_comm2_triples'],
    }
    return {'claim': claim, 'witness': witness}
