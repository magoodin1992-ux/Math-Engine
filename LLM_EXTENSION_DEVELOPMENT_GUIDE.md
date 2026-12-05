# LLM Extension Development Guide — Math Engine v2.1

> **How LLMs and researchers design, implement, AST-audit, hostile-tamper-test, and register brand-new exact mathematical operations in Math Engine v2.1.**

Math Engine v2.1 was engineered so that **an LLM can safely expand the engine's mathematical repertoire** without modifying Core files, without breaking existing capabilities, and without ever compromising `ECHR = 0.0%` or solver/checker separation.

---

## 1. The 5 Golden Rules of Math Engine Extensions

Every extension lives in its own directory `extensions/<name>/` and MUST obey five non-negotiable invariants—enforced automatically by `engine/math_cipher/extension_loader.py` **before a single line of extension code is imported**:

1. **Strict Two-File Solver / Checker Separation:**
   - `solver.py` is **untrusted**. It may use heuristics, search, dynamic programming, or clever algorithms to find a witness.
   - `checker.py` is the **trusted `v0` verifier**. It MUST be a separate file, MUST NEVER import `solver.py` (or any Core solver / `fast_kernel_bridge`), and MUST verify the mathematical claim **from scratch** using only the certificate's `claim` and `witness`.
2. **Pure-Math Zero-I/O Checker Allowlist (AST-Audited):**
   - `checker.py` may ONLY import from this pure-math Python stdlib allowlist:
     `__future__`, `bisect`, `collections`, `copy`, `dataclasses`, `decimal`, `fractions`, `functools`, `hashlib`, `heapq`, `itertools`, `json`, `math`, `re`, `typing`.
   - Zero relative imports (`from . import ...` is forbidden in extension checkers).
   - Zero `os`, `sys`, `pathlib`, `subprocess`, `socket`, `http`, `urllib`, `ctypes`, `importlib`, `open()`, `eval()`, `exec()`, `compile()`, `__import__()`.
3. **Zero Floats in Exact Proofs:**
   - Use arbitrary-precision Python `int`, `fractions.Fraction`, or explicit dyadic pairs `{"m": int, "e": int}` ($m \cdot 2^e$).
   - Serialize JSON with `sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False`.
   - Reject `bool` where `int` is expected (`type(x) is int`, because `isinstance(True, int)` is `True` in Python!).
4. **Fail-Closed Verification + Canonical SHA-256 Sealing:**
   - Every certificate MUST contain `{"schema", "op", "claim", "witness", "sha256"}`.
   - `checker.verify(cert)` MUST verify `sha256`, verify every type and bound, recompute the mathematical invariant independently, and on ANY error return:
     ```python
     {
         'schema': CHECK_RESULT,
         'disposition': 'REJECTED_INVALID_<NAME>_CERT',
         'mathematical_disposition': 'SOURCE_UNTRUSTED',
         'reason': str(err)[:180],
         'replay_accepted': False,
     }
     ```
5. **Mandatory Hostile Rehashed Tamper Controls:**
   - Checking only that `sha256` catches corruption is **worthless**—an adversary can always recompute `sha256`!
   - Every extension MUST ship `test_extension.py` with adversarial tests that mutate the `claim` or `witness`, **recompute a valid `sha256`**, and prove that `eng.verify(tampered_cert)` STILL rejects with `replay_accepted == False` and `mathematical_disposition == 'SOURCE_UNTRUSTED'`.

---

## 2. Step-by-Step: Adding a New Mathematical Operation

### Step 1: Design the Witness (Most Important Step!)

Before writing code, ask: **What makes checking dramatically simpler and cleaner than solving?**

| Problem | Hard Part (`solver.py`) | Cheap Exact Witness (`checker.py`) |
|---|---|---|
| Factoring / Primality | Pollard-rho, ECM, Tonelli-Shanks | Multiply prime factors; verify Pratt/Lucas primitive root or deterministic 64-bit MR |
| Quadratic Reciprocity *(reference example)* | Tonelli-Shanks sqrt, Jacobi reduction | Check $r^2 \equiv a \pmod p$; replay Euler's criterion $a^{(p-1)/2} \pmod p$ & each Jacobi flip |
| Linear Programming / Max-Flow | Simplex / Edmonds-Karp | Primal feasible solution + Dual feasible solution with equal objective (Strong Duality!) |
| Polynomial Divisibility / GCD | Euclidean algorithm / Gröbner basis | Cofactors $q, r$ or Bézout cofactors $u, v$ such that $u a + v b = g$ |
| Matrix Inverse / Determinant / LLL | Gaussian elimination / LLL swaps | Check $A \cdot A^{-1} = I$ or unimodular $U B = B_{\text{red}}$ with $|\det U| = 1$ |
| Graph Coloring / Non-Bipartiteness | BFS / Backtracking | Check no monochromatic edge (2-coloring) OR verify explicit odd cycle edges |
| Conjecture Refutation | Search over huge space | Substitute single counterexample assignment into AST and confirm premises=True, conclusion=False |

**Golden Rule of Witness Design:** Whenever a mathematical domain has a duality theorem, a cofactor identity, or a constructive certificate, emit THAT witness rather than re-running the solver inside the checker.

---

### Step 2: Scaffold the Extension

Use either the CLI or the MCP tool `math_scaffold_extension`:

```bash
python scripts/scaffold_extension.py continued_fractions \
  --family EXTENSION_NUMBER_THEORY \
  --description "Exact finite/periodic continued fractions and Pell equation x^2 - D*y^2 = +/-1 certificates"
```

This creates:
```text
extensions/continued_fractions/
├── manifest.json       # Typed capability metadata + working JSON examples
├── checker.py          # Zero-import independent v0 verifier
├── solver.py           # Untrusted solver (calls checker.verify before returning)
└── test_extension.py   # Positive tests + mandatory hostile rehashed tamper tests
```

---

### Step 3: Edit `manifest.json`

Check the required fields of `MATH_ENGINE_EXTENSION_MANIFEST_V1`:

```json
{
  "schema": "MATH_ENGINE_EXTENSION_MANIFEST_V1",
  "name": "continued_fractions",
  "version": "1.0.0",
  "family": "EXTENSION_NUMBER_THEORY",
  "description": "Exact finite/periodic continued fractions and Pell equation certificates with independent v0 replay",
  "task_schema": "MATH_ENGINE_EXT_CONTINUED_FRACTIONS_TASK_V1",
  "cert_schema": "MATH_ENGINE_EXT_CONTINUED_FRACTIONS_CERT_V1",
  "solver_file": "solver.py",
  "checker_file": "checker.py",
  "solver_fn": "solve",
  "checker_fn": "verify",
  "author": "Your Agent Name",
  "resource_contract": "EXTENSION_BOUNDED_EXACT",
  "test_file": "test_extension.py",
  "examples": [
    {
      "title": "Minimal Pell solution for D=61",
      "task": {
        "schema": "MATH_ENGINE_EXT_CONTINUED_FRACTIONS_TASK_V1",
        "op": "pell_solution",
        "D": 61
      }
    }
  ]
}
```

> **Tip:** Putting rich `"examples"` in `manifest.json` makes `math_describe_capability` automatically teach OTHER LLMs how to call your new extension!

---

### Step 4: Implement `checker.py` FIRST

Write the independent verifier **before** the solver. That guarantees your witness format is mathematically watertight:

- Validate `type(cert) is dict` and exact key set `{'schema', 'op', 'claim', 'witness', 'sha256'}`.
- Recompute canonical SHA-256 and reject on mismatch.
- Validate every integer with `type(x) is int` (never `isinstance(x, int)` which accepts `bool`!).
- Validate every rational `[p, q]` with `type(p) is int and type(q) is int and q > 0`.
- Independently verify the mathematical theorem (e.g., for Pell's equation: check `D > 1`, `isqrt(D)**2 != D`, `x > 0`, `y > 0`, and `x*x - D*y*y == 1`!).
- Return `'mathematical_disposition': 'PROVED'` (or `'REFUTED'` for certified obstructions/countermodels) and `'replay_accepted': True`.

Study the built-in reference extension **[extensions/quadratic_reciprocity/checker.py](extensions/quadratic_reciprocity/checker.py)** for a complete, production-grade example!

---

### Step 5: Implement `solver.py`

- Compute the answer and witness using exact arithmetic (`int`, `Fraction`).
- Seal the certificate via canonical SHA-256.
- Replay the certificate through `_CHECKER.verify(cert)` BEFORE returning. If internal replay fails, fail closed (`disposition = 'FAIL_CLOSED'`, `mathematical_disposition = 'SOURCE_UNTRUSTED'`, `replay_accepted = False`).
- For bounded searches that don't find a solution, return honest `mathematical_disposition = 'UNRESOLVED'` (NEVER `PROVED`!).
- Remember: `solver.py` is also AST-audited to stay offline (no `socket`, `http`, `urllib`, `subprocess`, `eval`, `exec`, `pickle`, `ctypes`).

---

### Step 6: Write Positive + Hostile Tamper Tests in `test_extension.py`

Include at minimum:
1. **Positive cases** solved through `MathEngine().solve(...)` AND independently replayed via `MathEngine().verify(res['certificate'])`.
2. **Edge cases** (zero, negative inputs, boundary conditions, non-existence / `REFUTED` or `UNRESOLVED` cases).
3. **At least 2 Hostile Rehashed Tamper Controls:**
   - Mutate a claim value (e.g. `x += 1`, flip a sign, claim a composite is prime), recompute `sha256`, and assert `eng.verify(tampered)['replay_accepted'] is False`!
   - Mutate a witness field, recompute `sha256`, and assert `eng.verify(tampered)['replay_accepted'] is False`!

---

### Step 7: Audit & Verify

Run the fail-closed extension verifier (CLI or MCP tool `math_audit_extension`):

```bash
python scripts/verify_extension.py extensions/continued_fractions
```

It checks:
1. Manifest schema & path-traversal safety.
2. Static AST zero-import isolation on `checker.py` & offline safety on `solver.py`.
3. Clean isolated registration into `NativeCapabilityRegistry` (`source_sha256 != checker_sha256`).
4. Full execution of `test_extension.py`.

Then verify the whole engine still passes 100%:
```bash
python scripts/verify_all.py
```

---

## 3. Advanced: Developing Core Capabilities & Rust Acceleration

If you are promoting a battle-tested operation from `extensions/` into Core (`engine/math_cipher/`) or accelerating heavy exact computation in Rust:

1. **Core Python Registration:**
   - Place `<name>_checker.py` and `<name>_solver.py` in `engine/math_cipher/`.
   - Register in `engine/math_cipher/modern_capabilities.py` using `catalog.add(..., proof_schema=..., checker=..., implementation_sources=(solve, verify))`.
   - Optionally add a clean 1-line DSL prefix in `engine/math_cipher/math_dsl_router.py` (never use `eval`; tokenize & parse explicitly!).
   - Optionally add a Lean 4 Core emitter in `engine/math_cipher/lean4_v2_bridge.py` (must be pure Lean 4 Core `Init`, zero `sorry`, zero custom axioms).
   - Add an AST isolation test + positive + rehashed tamper tests in `engine/tests/`.

2. **Optional Rust Fast Kernel Acceleration (`crates/me_fast_kernel/`):**
   - `crates/me_fast_kernel/` is a **zero-external-crate** pure Rust binary (`src/main.rs` + modules: `bigint.rs`, `poly.rs`, `ball.rs`, `presburger.rs`, `ibp.rs`, `sos.rs`, `cad.rs`, `taylor_model.rs`, `qsim.rs`).
   - Rust is strictly an **untrusted speed engine** communicating over bounded stdin/stdout JSON via `fast_kernel_bridge._call_rust(...)`.
   - Every candidate witness returned by Rust MUST STILL be replayed independently by a zero-import Python `v0` checker!
   - Rebuild with:
     ```bash
     cd crates/me_fast_kernel
     cargo build --release
     ```

---

## 4. Common Rejection Reasons & How to Fix Them

| Audit Violation | Cause | Fix |
|---|---|---|
| `CHECKER_FORBIDDEN_IMPORT:os` | Imported `os`, `sys`, `pathlib`, etc. in `checker.py` | Remove it; checkers must be pure functions of the certificate dict. |
| `CHECKER_IMPORTS_SOLVER` | `checker.py` imported `solver.py` | Duplicate any tiny shared helper (like `_canon`/`_digest`) independently inside `checker.py`. |
| `CHECKER_RELATIVE_IMPORT_FORBIDDEN` | Used `from . import ...` in extension checker | Only import allowed pure-math stdlib modules. |
| `SOLVER_FORBIDDEN_CALL:eval` | Used `eval()` / `exec()` in `solver.py` | Parse structured JSON ASTs explicitly (see `countermodel_hunt_solver.py`). |
| `SOLVER_AND_CHECKER_MUST_BE_SEPARATE_FILES` | Pointed both manifest fields to the same `.py` file | Split into distinct `solver.py` and `checker.py`. |
| `DUPLICATE_REQUEST_SCHEMA` | `task_schema` collided with an existing capability | Use a unique `MATH_ENGINE_EXT_<YOUR_NAME>_TASK_V1` schema string. |
