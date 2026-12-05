# `math_qsim` — Certified Algebraic Quantum Simulation Engine (DGR Plan)

## 1. Objective & Operating Invariants
Upgrade Math Engine 2.0 (`math_engine_v2/`) with a standalone, public-safe, zero-float-trust algebraic quantum simulation pillar (`math_qsim`) supporting:
1. Bit-packed symplectic Pauli algebra over exact Gaussian rationals $\mathbb{Q}[i]$ and the symbolic rotation ring $\mathbb{Q}[i, c_k, s_k]/(c_k^2 + s_k^2 - 1)$ (`DUD-Q01`).
2. Exact Dynamical Lie Algebra (`g-sim`) closure and certified sparse adjoint exponential evolution for polynomially-closing Hamiltonians such as 1D TFIM and XY chains up to $n \ge 32$ qubits (`DUD-Q02`).
3. Certified backward Heisenberg Pauli propagation with adaptive single-qubit Clifford local frames, exact Pauli noise damping, exact discarded 1-norm remainder accumulation, and 50-to-100+ qubit 1st/2nd-order Suzuki–Trotter + generator-uncertainty certificates (`DUD-Q03`).
4. Independent fail-closed replay checker (`qsim_replay.py`) with zero solver imports, BQP/#P-hardness boundary registration (`e06_boundaries.py`), and zero-`sorry` Lean 4 Core export (`lean4_v2_bridge.py`) (`DUD-Q04`).

### Non-Negotiable Contracts
- **Zero Hallucinated Certainty (`ECHR = 0.0%`):** Every observable output is either exact rational normal form or a machine-replayed certified interval `[L, U]` (`Fraction` pairs `[num, den]`). Budget exhaustion returns `RESOURCE_DEFERRED` via `math_memory_guard.py` or an honest wide interval — never silent truncation.
- **Strict Solver / Checker Separation:** `qsim_replay.py` has **zero imports** from any `qsim_*` producer module (enforced by AST verification). SHA-256 hashes pin bytes/inputs only; full independent mathematical replay is the sole proof authority.
- **Private Vault Quarantine:** Zero references to quarantined vault modules or tokens anywhere inside `math_engine_v2/engine/`.
- **Existing N/R/H Ledger Preservation:** Do not modify pre-shipped SQLite ledgers (`MATH_ENGINE_LEARNING.sqlite`, etc.); preserve all existing 55 Core capabilities and tests (`test_pr001`–`test_pr006`).

---

## 2. Exact File Layout & Module Map

| File Path | Role | Trust Tier |
|---|---|---|
| `math_engine_v2/engine/math_cipher/qsim_pauli.py` | Bit-packed symplectic Pauli `(x_mask, z_mask, phase_mod4)`, $\mathbb{Q}[i]$, symbolic trig ring $\mathbb{Q}[i, c_k, s_k]/(c_k^2+s_k^2-1)$, exact rational Taylor $\cos/\sin$ interval enclosures, Clifford & multi-qubit Pauli rotations | Untrusted producer |
| `math_engine_v2/engine/math_cipher/qsim_dla.py` | Exact DLA (`g-sim`) Lie closure, parent-derivation tree, exact sparse adjoint matrix $\mathrm{ad}_{iH_k}$, exact integer-scaled Taylor evolution + certified operator-norm remainder enclosure, RAM/dimension budget gates | Untrusted producer |
| `math_engine_v2/engine/math_cipher/qsim_propagate.py` | Certified backward Heisenberg Pauli propagation, exact Pauli depolarizing/dephasing channels, adaptive single-qubit Clifford local frames (FAPP-inspired), exact discarded 1-norm & trig-defect accumulation, involution defect diagnostic | Untrusted producer |
| `math_engine_v2/engine/math_cipher/qsim_trotter.py` | 1st-order Lie–Trotter & 2nd-order Suzuki–Trotter exact commutator 1-norm bounds, Duhamel generator-uncertainty drift, end-to-end continuous-time observable error composition (50–100+ qubits) | Untrusted producer |
| `math_engine_v2/engine/math_cipher/math_qsim.py` | Unified task dispatcher, standard benchmark Hamiltonian/circuit builders (TFIM, XY, Kicked Ising, Heisenberg 1D/2D, Clifford+T), CLI entrypoint | Untrusted facade |
| `math_engine_v2/engine/math_cipher/qsim_replay.py` | **100% independent fail-closed v0 checker** (zero imports from producer modules); replays symplectic identities, DLA closure/evolution, Pauli propagation bounds, and Trotter/generator bounds from raw claims | Independent `v0` authority |
| `math_engine_v2/engine/math_cipher/e06_boundaries.py` | Registers `POLY_DLA_OR_CERTIFIED_PAULI_QSIM` (supported bounded) and `ARBITRARY_BQP_SCRAMBLING_QUANTUM_CIRCUIT` (classical BQP/#P-hardness boundary) | Boundary classifier |
| `math_engine_v2/engine/math_cipher/modern_capabilities.py` | Registers all 4 `MATH_ENGINE_QSIM_*` schemas in `NativeCapabilityRegistry` | Registry |
| `math_engine_v2/engine/math_cipher/lean4_v2_bridge.py` | Adds zero-`sorry` Lean 4 Core export for QSIM symplectic commutation & 1-norm Trotter/truncation interval bounds (honestly logs `ME-DUD-14` when `lean` binary absent) | External formalization |
| `math_engine_v2/crates/me_fast_kernel/src/qsim.rs` | Optional zero-dep Rust bit-packed symplectic hot path for high-qubit commutator bounds with bit-for-bit Python parity | Untrusted accelerator |
| `math_engine_v2/engine/tests/test_pr007_qsim.py` | Comprehensive exactness ($n=4,6,8$ dense $2^n\times 2^n$ cross-check), scale benchmarks ($n=32, 51, 100$), AST separation audit, hostile tamper controls, and Lean 4 export audit | Verification suite |
| `math_engine_v2/scripts/benchmark_qsim.py` | Reproducible CLI benchmark harness emitting wall-clock timings, interval widths, and `qsim_replay.py` SHA-256 receipts | Benchmark script |

---

## 3. Registered Schemas (`MATH_ENGINE_QSIM_*_V1`)

| Request Schema | Certificate Schema | Checker |
|---|---|---|
| `MATH_ENGINE_QSIM_PAULI_TASK_V1` | `MATH_ENGINE_QSIM_PAULI_CERT_V1` | `math_cipher.qsim_replay.verify` |
| `MATH_ENGINE_QSIM_DLA_TASK_V1` | `MATH_ENGINE_QSIM_DLA_CERT_V1` | `math_cipher.qsim_replay.verify` |
| `MATH_ENGINE_QSIM_PROP_TASK_V1` | `MATH_ENGINE_QSIM_PROP_CERT_V1` | `math_cipher.qsim_replay.verify` |
| `MATH_ENGINE_QSIM_TROTTER_TASK_V1` | `MATH_ENGINE_QSIM_TROTTER_CERT_V1` | `math_cipher.qsim_replay.verify` |

---

## 4. Resource & Memory Guard Contract
- All iterative loops (Lie closure, sparse adjoint powers, Pauli propagation layers, commutator sums) instantiate `math_memory_guard.RamProgress()` and invoke `.tick()` + explicit `max_dla_dim`, `max_terms`, and `max_steps` bounds.
- Exceeding either `require_ram()` or a caller-configured algebraic budget halts cleanly with `disposition: "RESOURCE_DEFERRED"` (or an explicit sound wide interval when truncation is enabled with exact discarded 1-norm accounting) — zero silent drops.
