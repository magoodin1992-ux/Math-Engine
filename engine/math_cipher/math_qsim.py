"""Unified facade & benchmark model builders for `math_qsim` (Certified Algebraic Quantum Simulation).

Exposes 4 registered Math Engine 2.0 Core schemas:
  - MATH_ENGINE_QSIM_PAULI_TASK_V1   -> MATH_ENGINE_QSIM_PAULI_CERT_V1
  - MATH_ENGINE_QSIM_DLA_TASK_V1     -> MATH_ENGINE_QSIM_DLA_CERT_V1
  - MATH_ENGINE_QSIM_PROP_TASK_V1    -> MATH_ENGINE_QSIM_PROP_CERT_V1
  - MATH_ENGINE_QSIM_TROTTER_TASK_V1 -> MATH_ENGINE_QSIM_TROTTER_CERT_V1

Strict solver/checker separation:
  - Every candidate certificate produced by qsim_pauli / qsim_dla / qsim_propagate / qsim_trotter
    is sealed and immediately verified by the independent zero-import checker `qsim_replay.py`.
  - No claim is ever upgraded without `qsim_replay.verify(cert)['disposition'] == 'CERTIFIED_QSIM_REPLAYED'`.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from math_memory_guard import require_ram
from . import qsim_dla
from . import qsim_pauli
from . import qsim_propagate
from . import qsim_replay
from . import qsim_trotter
from .qsim_pauli import (
    PauliString,
    conjugate_clifford_mask,
    pair_to_rat,
    rat_to_pair,
    sha256_json,
)

PAULI_TASK = 'MATH_ENGINE_QSIM_PAULI_TASK_V1'
DLA_TASK = 'MATH_ENGINE_QSIM_DLA_TASK_V1'
PROP_TASK = 'MATH_ENGINE_QSIM_PROP_TASK_V1'
TROTTER_TASK = 'MATH_ENGINE_QSIM_TROTTER_TASK_V1'

PAULI_CERT = qsim_replay.PAULI_CERT
DLA_CERT = qsim_replay.DLA_CERT
PROP_CERT = qsim_replay.PROP_CERT
TROTTER_CERT = qsim_replay.TROTTER_CERT

RESULT = 'MATH_ENGINE_QSIM_RESULT_V1'


def _checker_sha() -> str:
    return sha256(Path(qsim_replay.__file__).read_bytes()).hexdigest()


def _seal(schema: str, claim: dict, witness: dict) -> dict:
    cert = {
        'schema': schema,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': _checker_sha(),
    }
    cert['sha256'] = sha256_json(cert)
    return cert


def _finalize(cert: dict) -> dict:
    replay = qsim_replay.verify(cert)
    if replay.get('disposition') != 'CERTIFIED_QSIM_REPLAYED':
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': replay.get('reason', 'QSIM_V0_REPLAY_REJECTED'),
            'replay': replay,
            'proof_authority': {'replay_accepted': False},
        }
    return {
        'schema': RESULT,
        'disposition': 'CERTIFIED_QSIM',
        'mathematical_disposition': 'PROVED',
        'certificate': cert,
        'replay': replay,
        'proof_authority': {
            'replay_accepted': True,
            'producer_trusted': False,
            'independent_v0_checker': 'math_cipher.qsim_replay',
        },
    }


def _deferred(reason: str, extra: dict | None = None) -> dict:
    out = {
        'schema': RESULT,
        'disposition': 'RESOURCE_DEFERRED',
        'mathematical_disposition': 'RESOURCE_DEFERRED',
        'reason': reason[:220],
        'proof_authority': {'replay_accepted': False},
    }
    if extra:
        out.update(extra)
    return out


# ---------------------------------------------------------------------------
# 1. Pauli Algebra Task
# ---------------------------------------------------------------------------

def solve_pauli_task(task: dict) -> dict:
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != PAULI_TASK:
            raise ValueError('QSIM_PAULI_TASK_SCHEMA')
        op = str(task.get('op'))
        n = int(task['n_qubits'])

        if op == 'product_and_commutation':
            p1 = PauliString.from_json({**task['p1'], 'n_qubits': n}) if 'x_hex' in task['p1'] else PauliString.from_label(task['p1']['label'], int(task['p1'].get('phase_mod4', 0)))
            p2 = PauliString.from_json({**task['p2'], 'n_qubits': n}) if 'x_hex' in task['p2'] else PauliString.from_label(task['p2']['label'], int(task['p2'].get('phase_mod4', 0)))
            prod = p1 * p2
            claim = {
                'kind': 'pauli_product_and_commutation',
                'n_qubits': n,
                'p1': p1.to_json(),
                'p2': p2.to_json(),
                'product': prod.to_json(),
                'commutes': p1.commutes_with(p2),
                'weight_p1': p1.weight(),
                'weight_p2': p2.weight(),
                'weight_product': prod.weight(),
            }
            witness = {'op': op}
        elif op == 'clifford_conjugation':
            gate = str(task['gate']).upper()
            qubits = [int(q) for q in task['qubits']]
            pin = PauliString.from_json({**task['pauli'], 'n_qubits': n}) if 'x_hex' in task['pauli'] else PauliString.from_label(task['pauli']['label'], int(task['pauli'].get('phase_mod4', 0)))
            nx, nz, sgn = conjugate_clifford_mask(gate, tuple(qubits), pin.x_mask, pin.z_mask)
            pout = PauliString(n, nx, nz, (pin.phase_mod4 + (2 if sgn < 0 else 0)) & 3)
            claim = {
                'kind': 'clifford_conjugation',
                'n_qubits': n,
                'gate': gate,
                'qubits': qubits,
                'input_pauli': pin.to_json(),
                'output_pauli': pout.to_json(),
            }
            witness = {'op': op}
        elif op == 'trig_pythagorean':
            c = pair_to_rat(task['cos'])
            s = pair_to_rat(task['sin'])
            claim = {
                'kind': 'trig_ring_pythagorean_check',
                'n_qubits': n,
                'cos': rat_to_pair(c),
                'sin': rat_to_pair(s),
            }
            witness = {'op': op}
        else:
            raise ValueError('QSIM_PAULI_UNKNOWN_OP:' + op)

        return _finalize(_seal(PAULI_CERT, claim, witness))
    except (ValueError, KeyError, TypeError) as err:
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:220],
            'proof_authority': {'replay_accepted': False},
        }


# ---------------------------------------------------------------------------
# 2. Exact DLA (g-sim) Task
# ---------------------------------------------------------------------------

def solve_dla_task(task: dict) -> dict:
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != DLA_TASK:
            raise ValueError('QSIM_DLA_TASK_SCHEMA')
        res = qsim_dla.solve_dla(task)
        return _finalize(_seal(DLA_CERT, res['claim'], res['witness']))
    except qsim_dla.DlaResourceDeferred as err:
        return _deferred(err.reason, {'dim_lower_bound': err.dim_lower_bound})
    except MemoryError:
        return _deferred('QSIM_DLA_MEMORY_ERROR')
    except (ValueError, KeyError, TypeError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg:
            return _deferred(msg)
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:220],
            'proof_authority': {'replay_accepted': False},
        }


# ---------------------------------------------------------------------------
# 3. Certified Heisenberg Pauli Propagation Task
# ---------------------------------------------------------------------------

def solve_prop_task(task: dict) -> dict:
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != PROP_TASK:
            raise ValueError('QSIM_PROP_TASK_SCHEMA')
        res = qsim_propagate.solve_propagate(task)
        return _finalize(_seal(PROP_CERT, res['claim'], res['witness']))
    except qsim_propagate.PropResourceDeferred as err:
        return _deferred(err.reason, {'step_index': err.step_index, 'active_terms': err.active_terms})
    except MemoryError:
        return _deferred('QSIM_PROP_MEMORY_ERROR')
    except (ValueError, KeyError, TypeError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg:
            return _deferred(msg)
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:220],
            'proof_authority': {'replay_accepted': False},
        }


# ---------------------------------------------------------------------------
# 4. 50-to-100+ Qubit Trotter & Generator-Uncertainty Task
# ---------------------------------------------------------------------------

def solve_trotter_task(task: dict) -> dict:
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != TROTTER_TASK:
            raise ValueError('QSIM_TROTTER_TASK_SCHEMA')
        res = qsim_trotter.solve_trotter(task)
        return _finalize(_seal(TROTTER_CERT, res['claim'], res['witness']))
    except MemoryError:
        return _deferred('QSIM_TROTTER_MEMORY_ERROR')
    except (ValueError, KeyError, TypeError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg:
            return _deferred(msg)
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:220],
            'proof_authority': {'replay_accepted': False},
        }


# ---------------------------------------------------------------------------
# Standard Exact Physical Model Builders (1D TFIM, XY, Heisenberg, 2D Lattice, Kicked Ising)
# ---------------------------------------------------------------------------

def build_1d_tfim_hamiltonian(
    n_qubits: int,
    j_coupling: Fraction = Fraction(1),
    h_field: Fraction = Fraction(1, 2),
    delta_j: Fraction = Fraction(0),
    delta_h: Fraction = Fraction(0),
) -> list[dict]:
    """1D open-boundary Transverse-Field Ising Model: H = sum J Z_i Z_{i+1} + sum h X_i."""
    terms = []
    for i in range(n_qubits - 1):
        ps = PauliString.from_sparse(n_qubits, {i: 'Z', i + 1: 'Z'})
        terms.append({
            'x_hex': hex(ps.x_mask),
            'z_hex': hex(ps.z_mask),
            'coeff': rat_to_pair(j_coupling),
            'delta': rat_to_pair(delta_j),
        })
    for i in range(n_qubits):
        ps = PauliString.from_sparse(n_qubits, {i: 'X'})
        terms.append({
            'x_hex': hex(ps.x_mask),
            'z_hex': hex(ps.z_mask),
            'coeff': rat_to_pair(h_field),
            'delta': rat_to_pair(delta_h),
        })
    return terms


def build_1d_xy_hamiltonian(
    n_qubits: int,
    j_xy: Fraction = Fraction(1, 2),
    delta_j: Fraction = Fraction(0),
) -> list[dict]:
    """1D open-boundary XY chain: H = sum J (X_i X_{i+1} + Y_i Y_{i+1})."""
    terms = []
    for i in range(n_qubits - 1):
        for axis in ('X', 'Y'):
            ps = PauliString.from_sparse(n_qubits, {i: axis, i + 1: axis})
            terms.append({
                'x_hex': hex(ps.x_mask),
                'z_hex': hex(ps.z_mask),
                'coeff': rat_to_pair(j_xy),
                'delta': rat_to_pair(delta_j),
            })
    return terms


def build_heisenberg_hamiltonian(
    n_qubits: int,
    edges: list[tuple[int, int]],
    jx: Fraction = Fraction(1, 4),
    jy: Fraction = Fraction(1, 4),
    jz: Fraction = Fraction(1, 4),
    delta_per_term: Fraction = Fraction(0),
) -> list[dict]:
    """Arbitrary graph (1D chain or 2D lattice) Heisenberg XXZ Hamiltonian."""
    terms = []
    for u, v in edges:
        for axis, c in (('X', jx), ('Y', jy), ('Z', jz)):
            if c == 0:
                continue
            ps = PauliString.from_sparse(n_qubits, {u: axis, v: axis})
            terms.append({
                'x_hex': hex(ps.x_mask),
                'z_hex': hex(ps.z_mask),
                'coeff': rat_to_pair(c),
                'delta': rat_to_pair(delta_per_term),
            })
    return terms


def grid_edges_2d(rows: int, cols: int) -> list[tuple[int, int]]:
    edges: list[tuple[int, int]] = []
    for r in range(rows):
        for c in range(cols):
            u = r * cols + c
            if c + 1 < cols:
                edges.append((u, u + 1))
            if r + 1 < rows:
                edges.append((u, u + cols))
    return edges


def build_kicked_ising_circuit(
    n_qubits: int,
    edges: list[tuple[int, int]],
    layers: int,
    theta_x: Fraction,
    theta_zz: Fraction,
    *,
    depolarizing_p: Fraction | None = None,
    use_exact_pythagorean: tuple[Fraction, Fraction] | None = None,
) -> list[dict]:
    """Build layered Kicked Ising circuit (optional exact rational depolarizing noise per layer)."""
    gates: list[dict] = []
    for _ in range(layers):
        # Single-qubit X rotations
        for q in range(n_qubits):
            ps = PauliString.from_sparse(n_qubits, {q: 'X'})
            if use_exact_pythagorean is not None:
                c, s = use_exact_pythagorean
                gates.append({
                    'kind': 'pauli_rot_exact',
                    'x_hex': hex(ps.x_mask),
                    'z_hex': hex(ps.z_mask),
                    'cos': rat_to_pair(c),
                    'sin': rat_to_pair(s),
                })
            else:
                gates.append({
                    'kind': 'pauli_rot',
                    'x_hex': hex(ps.x_mask),
                    'z_hex': hex(ps.z_mask),
                    'theta': rat_to_pair(theta_x),
                })
        # Two-qubit ZZ entangling rotations
        for u, v in edges:
            ps = PauliString.from_sparse(n_qubits, {u: 'Z', v: 'Z'})
            gates.append({
                'kind': 'pauli_rot',
                'x_hex': hex(ps.x_mask),
                'z_hex': hex(ps.z_mask),
                'theta': rat_to_pair(theta_zz),
            })
        if depolarizing_p is not None and depolarizing_p > 0:
            gates.append({
                'kind': 'depolarizing',
                'qubits': 'all',
                'p': rat_to_pair(depolarizing_p),
            })
    return gates
