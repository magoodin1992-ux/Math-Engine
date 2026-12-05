# Math Engine v2.1 — Empirical Evaluation, Benchmark & Hostile Audit Report

**Release:** `Math Engine v2.1.0 — Public LLM Research Edition`  
**Evaluation Host:** Windows 11 (8 GB RAM laptop), Python 3.12.10, native `me_fast_kernel.exe`, offline mode (`socket` connections hard-blocked)

---

## 1. Honest Baseline Evaluation (v2.0 → v2.1 Improvements)

Before packaging for public release, we audited the v2.0 Core baseline empirically on a fresh Windows host and uncovered **four concrete cross-platform release defects**, all resolved in v2.1:

| # | Defect Uncovered in v2.0 Baseline | Root Cause | Resolution in v2.1 |
|---|---|---|---|
| 1 | False `QA02B_RESOURCE_DEFERRED_AVAILABLE_RAM` failures on an 8 GB Windows laptop | Windows `GlobalMemoryStatusEx` checked only `ullAvailPhys <= 8%` while ignoring gigabytes of reclaimable standby/commit headroom (`ullAvailPageFile`) | Updated `engine/math_memory_guard.py` to account for Windows standby/commit headroom + optional `MATH_ENGINE_MIN_RAM_MB` override while keeping real OOM protection intact |
| 2 | Stale capability count assertion (`59 != 55`) in `test_pr006_dsl_and_gateway.py` | PR-007 added 4 `math_qsim` capabilities without updating PR-006's hardcoded equality check | Updated to `>= 64` Core capabilities + added PR-008 manifest & AST isolation tests |
| 3 | Hardcoded Linux home-directory paths & Linux-only `verify_all.sh` / `package_public_release.py` | Packager and Lean bridge assumed Linux paths and ignored `.exe` | Replaced with portable `Path.home()`, `shutil.which('lean')`, `MATH_ENGINE_LEAN_BIN`, cross-platform `scripts/verify_all.py`, and cross-platform `scripts/package_public_release.py` |
| 4 | Test failures when optional external `lean` binary is absent | Tests unconditionally asserted live `lean` subprocess exit code `0` even on hosts without Lean 4 installed | `test_pr003`, `test_pr005`, `test_pr006` now ALWAYS verify Lean 4 Core theorem emission, zero-`sorry`/`axiom` audit, receipt SHA-256 sealing, native `v0` replay, and tampered-receipt rejection, and honestly report `EXTERNAL_CHECKER_UNAVAILABLE` / `NOT_EXECUTED` when `lean` is absent (never faking `lean_kernel_accepted=True`) |

---

## 2. Major Expansions Shipped in v2.1

- **+5 New Exact Zero-Float Core Research Capabilities (`59 → 64` Core):**
  1. `MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1` — exact square-free factorization, Sturm chain, rational root deflation, and arbitrary-precision rational isolating intervals over $\mathbb{Q}[x]$.
  2. `MATH_ENGINE_LATTICE_LLL_TASK_V1` — exact rational LLL reduction with unimodular Bareiss $|\det U| = 1$ certificate + exact integer-relation discovery.
  3. `MATH_ENGINE_RECURRENCE_GF_TASK_V1` — exact rational generating function $P(x)/Q(x)$ convolution proof + $O(k^3 \log n)$ companion-matrix binary-squaring witness chain.
  4. `MATH_ENGINE_SPECTRAL_GRAPH_TASK_V1` — exact Faddeev-LeVerrier characteristic polynomial + Cayley-Hamilton check, Kirchhoff Matrix-Tree spanning trees, bipartite 2-coloring / odd-cycle obstruction, and exact rational max-flow = min-cut strong duality.
  5. `MATH_ENGINE_COUNTERMODEL_HUNT_TASK_V1` — Move-37 exact countermodel hunter over $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Z}/m\mathbb{Z}$, and $M_2(\mathbb{Z})$ with honest `OPEN_NO_COUNTERMODEL_IN_BOX` (`UNRESOLVED`) boundary.
- **First-Class Audited LLM Extension System (`extensions/`):**
  - `engine/math_cipher/extension_loader.py` (fail-closed AST zero-import checker auditor + `NativeCapabilityRegistry` SHA-256 pinning).
  - `scripts/scaffold_extension.py` + `scripts/verify_extension.py`.
  - Complete working reference extension `extensions/quadratic_reciprocity/` (Legendre/Jacobi reciprocity + Tonelli-Shanks modular square roots + deterministic 64-bit primality verification).
- **Zero-Dependency Pure-Python MCP Server (`mcp_server.py`):**
  - Stdio JSON-RPC 2.0 (supports newline-delimited and `Content-Length` framing), 10 mathematical tools, 3 live documentation resources.
- **Enhanced Cross-Platform Offline CLI (`engine/math_engine.py`):**
  - Added `capabilities`, `describe`, `doctor`, `benchmark`, `scaffold-extension`, `verify-extension`, plus v2.1 DSL routes (`sturm:`, `lll:`, `recurrence:`, `graph_trees:`, `graph_charpoly:`, `graph_bipartite:`).

---

## 3. Freshly Measured Benchmark Results

### A. 4-Loop Equal-Mass Calabi-Yau Banana Killer Benchmark (`python engine/math_engine.py benchmark --no-lean`)

| Stage | Task | Result | Elapsed |
|---|---|---|---|
| **Pillar A** | 4-loop ($n=5$) $\mathrm{Sym}^5(\text{Bessel})$ Picard-Fuchs Weyl annihilation + universal all-$k$ recurrence | `PROVED` (Grade C) | **48.61 ms** |
| **Pillar B** | 256-bit dyadic ball enclosure of $\Pi_5(1/30)$ ($N=808$, width $< 2^{-200}$, $\approx 1.260748018088065$) | `PROVED` (Grade C) | **134.85 ms** |
| **Pillar C** | Cross-theory Proof DAG binding $L_5 + \Pi_5(1/30) \implies 5/4 < \Pi_5(1/30) < 13/10$ (zero silent coercions) | `PROVED` (Grade C) | **53.62 ms** |
| **Pillar D** | Lean 4 Core theorem export, zero-`sorry` source audit & canonical receipt sealing | `NOT_EXECUTED` (no local `lean` binary) | **60.20 ms** |
| **Tamper Audit** | All 5 hostile rehashed tamper controls (`T1`–`T5`: PF cofactor, 1-ULP ball tighten, DAG operator swap, `sorry`, custom axiom) | **5/5 REJECTED (100%)** | included |
| **Total End-to-End** | Full 4-stage pipeline + 5 hostile tamper controls | `NATIVE_GRADE_C_LEAN_PENDING` | **704.17 ms** |

### B. Representative Pillar Suite Timings (Measured in `PR-001`–`PR-008` Unittest Suite)

| Benchmark / Suite | Measured Time | Verified Outcome |
|---|---|---|
| Pillar B $\exp(10)$ ($>200$-bit certified dyadic ball) | **19.6 ms** | `PROVED` + replayed |
| PR-004A 3-variable mod-5 Presburger $O(\text{witness})$ (22 proof nodes) | **19.1 ms** | `PROVED` + replayed |
| PR-004B1 1-loop massive bubble symbolic $(D, m^2, s)$ Laporta/Baikov IBP | **6.08 s** | `PROVED` + replayed |
| PR-004B2 Automated SOS (Parrilo, Positivstellensatz refutation, Motzkin honest `UNRESOLVED`) | **75.0 ms** | `PROVED` / `UNRESOLVED` |
| PR-004B2 8 univariate & bivariate Collins CAD real QE theorems (incl. $\mathbb{Q}(\sqrt{2})$ lifting) | **126.2 ms** | `PROVED` / `REFUTED` |
| PR-004C Validated Taylor-model integrals ($\pi/4 < 2^{-100}$, $\int_0^1 e^{-t^2} dt < 2^{-60}$) | **308.0 ms** | `PROVED` + replayed |
| PR-004C 3 validated nonlinear/vector ODE IVPs (exp, Riccati, 2D harmonic oscillator) | **296.4 ms** | `PROVED` + replayed |
| PR-006 15 unified DSL queries across all pillars | **0.80 s** | 15/15 `PROVED` / `REFUTED` |
| PR-008 Full v2.1 suite (5 new capabilities + tamper controls + DSL + extensions + live MCP stdio round-trip) | **3.56 s** | **9/9 PASS** |

---

## 4. Hostile Audit & Public Quarantine Guarantees

- **Quarantine Scan (`scripts/verify_all.py`):** **0** private-vault leaks, **0** forbidden internal identifiers, **0** hardcoded developer home paths across all release source and documentation files.
- **AST Solver/Checker Separation:** Verified automatically by `test_pr002`, `test_pr003`, `test_pr004*`, `test_pr007`, `test_pr008`, and `extension_loader.audit_extension_dir()`. Hostile extensions attempting `import os` or `import solver` inside `checker.py` are rejected **before** Python imports or executes a single line.
- **Fresh-Unpack Reproducibility:** Built archive `Math_Engine_2.1.0_Public_LLM_Research_Edition.zip` is extracted into an isolated temporary directory and verified end-to-end with `python scripts/verify_all.py` (`unpack_verified: true`).
