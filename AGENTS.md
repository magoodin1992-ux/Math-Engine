# AGENTS.md — Math Engine v2.1 Operating Contract for AI Agents

## 1. What This Repository Is
Math Engine v2.1 is an offline, zero-float, proof-carrying mathematical research engine (`ECHR = 0.0%`) with:
- **64 Core capabilities** across symbolic algebra (Gröbner, SOS/Positivstellensatz, Collins CAD, IBP/Baikov), certified analysis (dyadic balls, Taylor-model integrals & ODEs), quantified arithmetic (Presburger `O(witness)`, QA-02/03), exact Sturm real-root isolation, exact rational LLL & integer relations, linear recurrences & rational generating functions, spectral/combinatorial graphs & max-flow duality, Move-37 countermodel hunting, algebraic quantum simulation (`math_qsim`), and Pillar C/D cross-theory Proof DAGs + Lean 4 Core export.
- **Native Rust fast kernel** (`crates/me_fast_kernel/`).
- **Zero-dependency MCP server** (`mcp_server.py`) exposing 10 tools + 3 documentation resources.
- **Fail-closed audited LLM Extension system** (`extensions/`, `scripts/scaffold_extension.py`, `scripts/verify_extension.py`).

## 2. Mandatory Reading Before Acting
- **For mathematical research:** Read `LLM_RESEARCH_GUIDE.md`.
- **For adding new mathematical operations:** Read `LLM_EXTENSION_DEVELOPMENT_GUIDE.md`.

## 3. Non-Negotiable Mathematical Invariants
1. **Never fabricate certainty (`ECHR = 0.0%`):** Only treat a statement as proved when `mathematical_disposition == "PROVED"` AND `proof_authority.replay_accepted == true`. Never upgrade `UNRESOLVED` / `OPEN_NO_COUNTERMODEL_IN_BOX` to `PROVED`.
2. **Never bypass independent `v0` checkers:** Every solver (Python or Rust) is untrusted. Always verify serialized certificates via `MathEngine.verify()` / `math_verify`.
3. **Zero floats in certificates:** Use exact `int`, `[num, den]` rationals, or dyadic `{"m", "e"}`.
4. **Strict solver/checker separation:** Never import a solver from a checker; never add `eval`/`exec`/network I/O to any solver or checker.
5. **Mandatory verification gate:** After any code or extension change, run:
   ```bash
   python scripts/verify_all.py
   ```
   and confirm `overall_status == "PASS"` with 0 quarantine leaks and 0 test failures.

## 4. Quick Commands
- Diagnostics: `python engine/math_engine.py doctor`
- DSL query: `python engine/math_engine.py ask "sturm: x^3 - 2 = 0 tol 1/1000000"`
- List capabilities: `python engine/math_engine.py capabilities`
- Scaffold new operation: `python scripts/scaffold_extension.py <name> --description "..."`
- Verify new operation: `python scripts/verify_extension.py extensions/<name>`
- Start MCP server: `python mcp_server.py`
