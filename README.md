# Math Engine v2.1 — Public LLM Research Edition

[![Verify Math Engine](https://github.com/magoodin1992-ux/Math-Engine/actions/workflows/verify.yml/badge.svg)](https://github.com/magoodin1992-ux/Math-Engine/actions/workflows/verify.yml)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Python 3.11+ Stdlib Only](https://img.shields.io/badge/Python-3.11%2B%20Zero%20Deps-brightgreen.svg)](engine/math_engine.py)
[![Rust Zero Crates](https://img.shields.io/badge/Rust-Zero%20External%20Crates-orange.svg)](crates/me_fast_kernel/Cargo.toml)
[![ECHR 0.0%](https://img.shields.io/badge/Hallucinated%20Certainty-0.0%25-critical.svg)](LLM_RESEARCH_GUIDE.md)

> **Zero-float, zero-hallucination (`ECHR = 0.0%`), offline proof-carrying mathematical research engine for LLMs and humans — with a native zero-dependency Rust fast kernel, 64+ independently checked Core capabilities, an audited LLM extension plugin system, and a zero-dependency MCP server.**

---

## Why Math Engine v2.1 Exists

Large Language Models are extraordinarily creative mathematical researchers—and notoriously prone to subtle algebraic sign errors, floating-point hallucinations, invalid quantifier flips, and plausible-sounding proofs of false conjectures.

**Math Engine v2.1 solves that by giving any LLM a fail-closed, verifiable mathematical laboratory:**

1. **Zero Hallucinated Certainty (`ECHR = 0.0%`):** Every answer carries an explicit epistemic disposition: `PROVED`, `REFUTED`, `UNRESOLVED` / `OPEN`, `RESOURCE_DEFERRED`, or `SOURCE_UNTRUSTED`. A bounded search that finds no counterexample **never** claims `PROVED`.
2. **Strict Solver / Checker Separation (AST-Enforced):** Every solver (Python OR Rust) is treated as **untrusted**. Every proof certificate is sealed with canonical SHA-256 and independently replayed from scratch by a separate zero-import `v0` checker. Even a 1-ULP or 1-bit tamper with a recomputed SHA-256 fails closed.
3. **Zero Floats in Proof State:** All algebraic, symbolic, interval, lattice, Sturm, recurrence, graph, quantum-simulation, and ODE Taylor-model certificates operate strictly over exact arbitrary-precision integers $\mathbb{Z}$, rationals $\mathbb{Q}$, dyadic rationals $m \cdot 2^e$, and exact algebraic rings.
4. **Zero-Dependency Native Rust Kernel + Pure-Python MCP Server:** Runs 100% offline with zero `pip` installs, zero external CAS subscriptions, and zero network sockets.
5. **LLM-Extensible by Design:** LLMs can scaffold, AST-audit, hostile-tamper-test, and register brand-new exact mathematical operations in `extensions/<name>/` without weakening Core invariants.

---

## Architecture at a Glance

```text
                    +---------------------------------------------------+
                    |  LLM / Researcher (Claude, Codex, Gemini, Local)  |
                    +------------------------+--------------------------+
                                             |
              +------------------------------+------------------------------+
              |                              |                              |
              v                              v                              v
   [mcp_server.py (stdio)]       [engine/math_engine.py CLI]     [Python API: MathEngine()]
              |                              |                              |
              +------------------------------+------------------------------+
                                             |
                                             v
              +-------------------------------------------------------------+
              |  Untrusted Frontends: Unified Math DSL Router & Solvers     |
              |  + Native Rust Fast Kernel (crates/me_fast_kernel)          |
              |    (BigInt, Poly/SOS/CAD, IBP, Dyadic Balls, Taylor, QSim)  |
              +------------------------------+------------------------------+
                                             |
                                             | Sealed Canonical SHA-256 Certificate
                                             v
              +-------------------------------------------------------------+
              |  TRUSTED ROOT: Independent Zero-Import v0 Checkers          |
              |  - AST-verified zero solver imports                         |
              |  - Recomputes algebraic/analytic invariants from scratch    |
              |  - Pillar C Cross-Theory Proof DAG (no silent coercions)    |
              |  - Optional Pillar D Live Lean 4 Core Discharge (0 sorry)   |
              +------------------------------+------------------------------+
                                             |
                                             v
              +-------------------------------------------------------------+
              |  Audited Extensions (`extensions/<name>/manifest.json`)     |
              |  - Fail-closed AST security & isolation audit on load       |
              |  - SHA-256 pinned in NativeCapabilityRegistry               |
              +-------------------------------------------------------------+
```

---

## Quickstart (60 Seconds, Zero `pip install`)

**Requirements:** Python 3.11+ (stdlib only) and Rust (`cargo`) to build the zero-crate native fast kernel (~3 seconds). Optional Lean 4 (`elan` / `lean` on `PATH`) unlocks live Pillar D kernel discharge.

### 0. Clone & Build the Zero-Dependency Rust Fast Kernel
```bash
git clone https://github.com/magoodin1992-ux/Math-Engine.git
cd Math-Engine
cargo build --release --manifest-path crates/me_fast_kernel/Cargo.toml
```

### 1. Run Diagnostics
```bash
python engine/math_engine.py doctor
```

### 2. Ask Natural Mathematical Questions (DSL Auto-Router)
```bash
# Real nonlinear quantifier elimination (Certified Collins CAD)
python engine/math_engine.py ask "forall x, y in R: x^2 + y^2 >= 2*x*y"

# Automated Sum-of-Squares (Parrilo quartic -> exact rational SOS certificate)
python engine/math_engine.py ask "sos: 2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4 >= 0"

# Integer Presburger arithmetic (O(witness) Farkas/Chvatal-Gomory/Skolem)
python engine/math_engine.py ask "forall x, z in Z: (0 <= x & x <= 100 & 0 <= z & z <= 100) -> exists y in Z: (2*y >= x & 3*y >= z & 2*y <= x + z + 60 & 5 | y)"

# Validated definite integral (dyadic Taylor model -> certified enclosure of pi/4)
python engine/math_engine.py ask "integrate 1/(1 + t^2) on [0, 1] prec 128 deg 16 pieces 8"

# Validated nonlinear ODE IVP (Picard-Lindelof dyadic enclosure)
python engine/math_engine.py ask "ode y' = t + y^2, y(0) = 0 on [0, 1]"

# Exact Sturm real-root isolation over Q[x] (cube root of 2 to width <= 1/10^6)
python engine/math_engine.py ask "sturm: x^3 - 2 = 0 tol 1/1000000"

# Exact rational LLL lattice basis reduction (unimodular |det(U)| = 1 certificate)
python engine/math_engine.py ask "lll: [[1,1,1],[-1,0,2],[3,5,6]]"

# Exact linear recurrence nth term (F_100 via O(k^3 log n) companion binary squaring + GF)
python engine/math_engine.py ask "recurrence: coeffs [1,1] init [0,1] n 100"

# Exact Kirchhoff Matrix-Tree spanning-tree count & Cayley-Hamilton charpoly (K_4 -> 16)
python engine/math_engine.py ask "graph_trees: [[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]]"

# 4-loop equal-mass Calabi-Yau banana period Pi_5(1/30) to >200 bits
python engine/math_engine.py ask "banana_period(5, 1/30) prec 256"
```

### 3. Run the Full Verification Suite (All Pillars + Extensions + MCP)
```bash
python scripts/verify_all.py
```

---

## Connect Any LLM via MCP (`mcp_server.py`)

Math Engine v2.1 ships a **zero-dependency pure-Python MCP server** over stdio JSON-RPC 2.0 exposing **10 tools** (`math_ask`, `math_solve`, `math_verify`, `math_capabilities`, `math_describe_capability`, `math_compose_dag`, `math_countermodel_hunt`, `math_scaffold_extension`, `math_audit_extension`, `math_doctor`) and **3 live documentation resources**.

### Claude Code / Cursor / Codex / Antigravity / OpenCode MCP Config
```json
{
  "mcpServers": {
    "math-engine": {
      "command": "python",
      "args": ["/ABSOLUTE/PATH/TO/Math_Engine_2.1_Public/mcp_server.py"]
    }
  }
}
```

Once connected, tell your LLM:
> *"Read `LLM_RESEARCH_GUIDE.md` (or MCP resource `math://docs/research-guide`), use `math_countermodel_hunt` to test conjectures before trying to prove them, and verify every theorem with `math_ask` / `math_solve` / `math_verify`."*

---

## Capability Atlas (64 Core Capabilities + Audited Extensions)

| Pillar / Domain | Capabilities | Independent `v0` Verification |
|---|---|---|
| **Pillar A — Symbolic Algebra** | Gröbner ideal membership, Peyrl-Parrilo exact rational SOS & Positivstellensatz refutations, 1D/2D Collins CAD real QE (exact Sturm + $\mathbb{Q}(\alpha)$ lifting), 4-loop $\mathrm{Sym}^n(\text{Bessel})$ Picard-Fuchs Weyl annihilation, Baikov D-module syzygies & multi-scale Laporta IBP | Zero-import `poly_syzygy_checker.py`, `cad_real_qe_checker.py`, `laporta_baikov_checker.py` |
| **Pillar B — Certified Analysis** | Arbitrary-precision dyadic ball arithmetic ($\exp(x)$, 4-loop banana periods to $>200$ bits with exact Cauchy tail bounds), validated dyadic Taylor-model definite integrals & scalar/vector Picard-Lindelöf ODE IVPs | Zero-import `dyadic_ball_checker.py`, `taylor_model_checker.py` |
| **Pillar C — Cross-Theory Proof DAG** | Composes certified proofs across $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{R}$, polynomials, dyadic balls, Taylor models, and Picard-Fuchs operators with explicit order embeddings and zero silent coercions | Zero-import `unified_proof_dag_checker.py` |
| **Pillar D — Lean 4 Core Bridge** | Emits zero-Mathlib Lean 4 Core theorems with `-DwarningAsError=true` and `#print axioms` audit (`propext`, `Classical.choice`, `Quot.sound` only; zero `sorry`) | `lean4_v2_bridge.py` + live Lean 4 binary when installed |
| **Quantified Arithmetic** | $O(\text{witness})$ Presburger proof-tree solver (Farkas, Chvátal-Gomory, GCD, Skolem, residue splits), QA-02a/02b, automated piecewise-affine QA-03 Skolem synthesis, constructive induction | `presburger_witness_checker.py`, `math_presburger_qe_checker.py`, `math_rational_qe_checker.py` |
| **Real Algebraic Roots (v2.1)** | Exact univariate square-free factorization, Sturm chain verification, rational root deflation, arbitrary-precision rational isolating intervals over $\mathbb{Q}[x]$ | `sturm_roots_checker.py` |
| **Lattice Geometry & Diophantine (v2.1)** | Exact rational LLL reduction with unimodular transform certificate $UB = B_{\text{red}}$ ($|\det U| = 1$ via Bareiss), exact Gram-Schmidt size & Lovász checks, integer-relation discovery | `lattice_lll_checker.py` |
| **Combinatorics & Recurrences (v2.1)** | Exact rational generating function $P(x)/Q(x)$ convolution proof + $O(k^3 \log n)$ companion-matrix binary-squaring witness chain ($F_{100}$ and arbitrary-order $\mathbb{Q}$-recurrences) | `recurrence_gf_checker.py` |
| **Spectral & Flow Graphs (v2.1)** | Exact Faddeev-LeVerrier characteristic polynomial + Cayley-Hamilton $p_A(A) = 0$ check, Kirchhoff Matrix-Tree Bareiss spanning-tree count, bipartite 2-coloring / odd-cycle obstruction, exact rational max-flow = min-cut strong duality | `spectral_graph_checker.py` |
| **Move-37 Countermodel Hunter (v2.1)** | Systematic exact counterexample search over $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Z}/m\mathbb{Z}$, and $M_2(\mathbb{Z})$ with honest `UNRESOLVED` when search box is exhausted | `countermodel_hunt_checker.py` |
| **Algebraic Quantum Simulation (`math_qsim`)** | 128+ qubit bit-packed symplectic Pauli algebra, exact $\mathbb{Q}[i,c,s]/(c^2+s^2-1)$ trig ring, Dynamical Lie Algebra (`g-sim`), noisy backward Heisenberg Pauli propagation, 50–100+ qubit Suzuki-Trotter + Duhamel error bounds | Zero-import `qsim_replay.py` |
| **Foundations & Research Stack (E05–E32)** | Equational transport, finite probability kernels, variational geometry, weighted IBP, method synthesis, MSC-2020 taxonomy, undecidability/complexity boundary classifier | Independent per-family `v0` checkers |
| **Audited Extensions (`extensions/`)** | Ships reference `quadratic_reciprocity` (Legendre/Jacobi reciprocity + Tonelli-Shanks modular sqrt); LLMs add new capabilities via `scaffold_extension.py` + `verify_extension.py` | Fail-closed AST zero-import auditor (`extension_loader.py`) |

---

## Documentation Map (Start Here)

- **[LLM_RESEARCH_GUIDE.md](LLM_RESEARCH_GUIDE.md)** — Complete operating manual for LLMs using Math Engine v2.1 to discover, test, refute, compose, and certify real mathematics.
- **[LLM_EXTENSION_DEVELOPMENT_GUIDE.md](LLM_EXTENSION_DEVELOPMENT_GUIDE.md)** — Complete step-by-step developer manual for LLMs adding their own exact mathematical operations, checkers, and hostile tamper tests.
- **[BENCHMARK_AND_AUDIT_REPORT.md](BENCHMARK_AND_AUDIT_REPORT.md)** — Freshly measured timings, pass/fail verification matrix, and hostile tamper audit results.
- **[AGENTS.md](AGENTS.md)** / **[CLAUDE.md](CLAUDE.md)** / **[llms.txt](llms.txt)** — Machine-readable entrypoints for coding & research agents.

---

## Adding Your Own Mathematical Operation in 3 Commands

```bash
# 1. Scaffold a new AST-isolated extension under extensions/my_new_op/
python scripts/scaffold_extension.py my_new_op --family EXTENSION_CUSTOM --description "Exact ..."

# 2. Edit extensions/my_new_op/checker.py (zero-import verifier), solver.py, and test_extension.py

# 3. Audit AST isolation, registry pinning, and hostile tamper controls:
python scripts/verify_extension.py extensions/my_new_op
```

Once verified, `MathEngine()`, the CLI, and `mcp_server.py` automatically discover, AST-audit, SHA-256 pin, and expose your new capability!

---

## License

Licensed under the [Apache License, Version 2.0](LICENSE). See [CONTRIBUTING.md](CONTRIBUTING.md) for human and AI agent contribution guidelines.
