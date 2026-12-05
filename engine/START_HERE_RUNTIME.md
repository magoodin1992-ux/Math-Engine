# CURRENT — ME-QA-02a EXACT INTEGER PRESBURGER ELIMINATION (2026-11-20)

Native MCP 1.10.6 adds `math_presburger_qe.py` and the independent
`math_presburger_qe_checker.py`. The request
`MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1` runs explicit, foreground residue-
class integer quantifier elimination and returns independently replayed
`MATH_ENGINE_QA02A_PRESBURGER_ELIMINATION_CERT_V1` proof/negative receipts.
Source semantics, natural/positive-integer guards, modulo remainders,
congruences, named assumptions, and alternating binders are preserved.
`math_check` independently replays the full trace. The complete mathematical
elimination rule is documented in `ME_QA02A_PRESBURGER_GUIDE.md`; local RAM,
Python stack, nonlinear/variable-divisor and arbitrary-symbol limits remain
explicit. No background runner, new knowledge admission, or external Lean
kernel proof was performed. Active N/R/H revision remains 19. This is a scoped
verified Presburger-core advance, not ME-DUD-QA root closure.

---

# CURRENT AUTHORITY — QA02b RAM-BASED RESOURCE LIMIT REPAIR (2026-11-20)

**ME-QA-02b resource-policy correction verified, but full QA-02b remains OPEN.** The prior 4,096 DNF branch, 65,536 literal, 8,192-bit coefficient, 1,024 step, 240 KB certificate, 300 KB MCP request and scoped QA-01 compilation item limits were engineering ceilings rather than mathematical requirements. Source and independent checker now use an actual effective system/cgroup available-RAM guard with 8% (minimum 64 MiB) headroom; no fixed QA02b certificate byte limit. Manually executed: independently replayed 692,671-byte proof (>240 KB), 4,100 finite rational members (>4,096), 8,206-bit rational literal (>8,192), 312,629-byte request (>300 KB), forged trace rejection and historical QA05a proof replay. The public route distinguishes genuine memory/stack deferral from mathematical refutation or malformed input. Local MCP API 1.10.5. The previous QA-02b documentation of fixed size ceilings is SUPERSEDED by this paragraph; record in Research `engine/certification/ME_QA02B_RAM_RESOURCE_RECONCILIATION_20261120.md`. Algorithmic soundness and completeness of Q-linear FM elimination are unchanged; finite physical RAM, recursive stack, runtime and interface limits still exist. No claim of universal proof search, complete Presburger, complete QA02b operational graduation, Lean acceptance, or general F. N/R/H shared journal revision 19 unchanged. Current hashes in deployment manifest; cumulative patch applies ONLY to the immutable original historical base, not current Core. Next major dependency remains QA-02a Presburger arithmetic.

---
# ME-QA-05b NEGATIVE AUTHORITY ADDITION (2026-11-20)
Native MCP 1.10.3 adds an independent interpreted-arithmetic refutation verifier `math_arithmetic_refutation.py` through `math_check`. See `ME_QA05B_NEGATIVE_AUTHORITY_GUIDE.md`. Scoped proof-authority certification only; no complete Q/Presburger deciding backend. QA05a checker and N/R/H journal revision 19 unchanged.

---
# ME-QA-01 TYPED SEMANTIC CERTIFICATION — Native MCP 1.10.1 (2026-11-20)

A typed arithmetic source→normalized IR verifier was added in `math_arithmetic_semantics.py` and `math_goal_ir.py` extended for sort-correct natural/positive arithmetic, congruences, divisibility, positive-literal modular reduction and exact rational division by nonzero *literal* constants. Source-level named-definition expansion, lexical capture avoidance, and reconstructed expanded source are now verified independently of the producing compiler. Unused declared definitions are typechecked. `math_goal` emits `semantic_roundtrip` and `math_check` separately replays a `MATH_ENGINE_QA01_SEMANTIC_CERT_V1` original-source/compiled pair. **ME-QA-01 CLOSED for accepted typed source semantics only**; it does NOT prove interpreted-arithmetic theorems, which remain `UNRESOLVED`. QA-02..08 are OPEN. See Research `engine/certification/ME_QA01_INTERPRETED_SEMANTICS_CERTIFICATION_20261120.md` for exact induction argument, manual observations, scope and exclusions. Native N/R/H revision19 and historical native theorem checkers unchanged; Lean external verification deferred.

---

# ME-F09 native research checkpoint (MCP API 1.9.0)

`math_goal` accepts one explicitly budgeted `MATH_ENGINE_F09_RESEARCH_STEP_REQUEST_V1` and one non-solving `MATH_ENGINE_F09_RESEARCH_INSPECT_REQUEST_V1`. Read `ME_F09_RESEARCH_GUIDE.md`. Checkpoint digests are not proof/authentication; independent native certificate replay remains necessary. The underlying engine, N/R/H revision 19, and F08 checker source remain unchanged. ME-F07 external Lean kernel remains DUD-DEFERRED.

---
# ME-F07 — VERIFIED FORMALIZATION-SCOPE BOUNDARY (2026-11-20)

**Native MCP 1.7.1:** The Lean export bridge now explicitly distinguishes a formalization of the complete original theorem from a proved *strict subtheorem*. It never promotes Lean acceptance of a step-difference or Newton algebraic identity into external verification of a full natural-number descent or modular theorem. `math_check` separately exposes `formalization_scope_relation` and `complete_native_theorem_lean_certified`; the latter cannot become true without actual external Lean acceptance of an exact-scope claim. The matching Lean binary/Mathlib compiled cache is still absent here. ME-F07 external kernel certification remains OPEN; the native N/R/H revision 19 is unchanged.

---
# ME-F07 — SOURCE-PINNED LEAN 4 / MATHLIB PORTABLE EXPORT (2026-11-20)

Native local MCP **1.7.0**, original four operations intact. `math_goal` can now accept a `proof_dag` of schema `MATH_ENGINE_LEAN4_EXPORT_REQUEST_V1` with an independently replayable existing ME-F05/ME-F06 certificate and explicit `mode: source_only` or `mode: execute_kernel`, plus bounded `timeout_seconds`. Supported exact formalizations: real polynomial identities/invariants, the integer step-difference divisibility identity of F05 descent, and the rational polynomial Newton difference identity of F06. `math_check` replays a `MATH_ENGINE_LEAN4_SOURCE_RECEIPT_V1` and optionally runs one bounded local `lake env lean` check when explicitly requested. The latter does not fetch or build dependencies; toolchain/source SHA pins and build artifacts are checked before execution.

**ME-F07 EXTERNAL LEAN-KERNEL CERTIFICATION NOT YET DONE.** The user-provided Lean4 and Mathlib4 ZIPs in Library are source snapshots, not a matching executable plus `.olean` cache. Mathlib requires Lean `v4.37.0-rc1`; current environment has no Lean/Lake binaries or Mathlib prebuilt dependencies. An exported Lean source, native proof replay or SHA checksum never implies Lean kernel proof. F05 descent / F06 Newton outputs are narrower *algebraic sublemmas*, not portable verification of the complete integer/natural-domain results. Full F07 and ME-DUD-14 remain OPEN. Large source archives remain outside Core and are pinned in `knowledge/MATH_ENGINE_LEAN4_MATHLIB_PINS_V1.json`. For instructions and manual receipts see separate Research `engine/certification/ME_F07_PORTABLE_LEAN_INTEGRATION_20261120.md` and `engine/certification/ME_F07/`. Prior mathematical DUD-63 and Erdős–Straus remain OPEN/UNPROVED; native journal revision 19 unchanged.

---
# ME-F06 — bounded failure-derived mathematical method (local MCP 1.6.0)

`math_goal` accepts `proof_dag.schema="MATH_ENGINE_METHOD_SYNTHESIS_REQUEST_V1"` with exact `polynomial` (integer coefficient list in ascending order), positive integer `step`, integer `modulus>=2`, and explicit `budget`. Existing four native MCP tools remain unchanged; `math_check` independently replays `MATH_ENGINE_METHOD_SYNTHESIS_CERT_V1` with source-hash and exact recomputation.

The code `math_method_synthesis.py` first observes an actual ME-F05 coefficientwise modular descent proof failure, then checks a stronger universally sound Newton/finite-difference sufficient-and-necessary modular identity on Z[n]. It retains the source-pinned, replay-checked applicable method in `knowledge/MATH_ENGINE_F06_METHOD_SCHEMAS_V1.json`, not in the original mutable native shared N/R/H journal. A false periodicity yields an exact integer counterexample; lack of proof budget yields `RESOURCE_DEFERRED`. General method invention, arbitrary polynomial theories, and shared-ledger admission are not certified. See external Research certification record `engine/certification/ME_F06_SCOPED_METHOD_SYNTHESIS_20261120.md` and current Library manifest/DGR. Native N/R/H revision18 preserved. Host registration unverified. Mathematical DUD-63 and Erdős–Straus remain open.

---
# LEAN MATH ENGINE — RUNTIME ENTRYPOINT

This distribution contains the active offline Math Engine, its shared N/R/H stores, and compact pinned Logic/Calculation checker resources. Full historical source archives and research records are intentionally **not** inside the runtime.

Default CLI: `cd engine && python math_engine.py solve --input path/to/typed_goal.json --no-learn` or use the existing `MathEngine` native Python interface. The compact parent resource loader validates the exact checker-source hashes and the original admitted FOL-rule rows. No network service, parent app or emulator is required for the native interface.

Read `ARTIFACT_FILING_POLICY.md` before creating any new proof evidence or research artifacts. Save new reports, goal/result JSON and independently replayed certificates to the separate Research workspace, not into `engine/`. Retain production knowledge in `engine/knowledge/` and learn only through authorized native interfaces.

For full parent-source archaeology, old qualification, frozen exam evidence, and legacy historical commands, restore the separate cold-history material from the canonical archive using the History map, and restore Research as needed. This runtime does not claim complete equivalence for scripts that directly open historical checkpoints.

Current source base: logical full checkpoint `73f0315ed3498aa35edcb47368f50523204cabe9dae37fde345872c028ebf82b`, with the cumulative proof/evidence patch through DUD-62. Universal Erdős–Straus remains UNPROVED.

## ME-F01 native MCP public path (version 1.1.0)

Launch a bounded foreground session with `python -B math_goal_tool.py` from
`engine/`, or use the reconciled gateway command
`python -B math_engine_gateway.py --transport native-mcp-stdio`. The gateway
compatibility transports `http`, `stdio`, and `mcp-stdio` still use the old
G9 parent-archive requirement and legacy 18-second clamp; **they are not the
recommended ME-F01 interface**. The native path requires no historical parent
ZIP, external service, background process, or implicit learning. It returns
`MATH_ENGINE_PUBLIC_RESULT_V1`, with exact typed input, native checker scope,
independent replay, source pins, and resumable native frontiers. Claims and
quantifiers beyond the supplied typed goal are NOT inferred. Invalid inputs,
method-scoped negatives, and resource-deferred work are not universal proofs.
Local stdio operation does not establish ChatGPT-host plugin registration.

## ME-F02 quantified mathematical-goal compiler (MCP API 1.2.0)

The existing `math_goal` MCP method now also accepts `{ "goal_ir": {...}, "budget": positive_integer, "resume": native_frontier }`, or `"compile_only": true`. Its new formal input schema is `MATH_ENGINE_GOAL_IR_V1`, implemented in `math_goal_ir.py`. The original `goal` input, `math_check`, `math_capabilities`, and `math_solve_native` remain available with their original native semantics. The compiler produces `MATH_ENGINE_GOAL_IR_COMPILED_V1` with an exact source hash, expanded formula/assumptions, hygienically renamed binders, definition expansion receipts, and an explicit dependency graph distinguishing universal arbitrary-element obligations from existential witness/member obligations. All certificates remain issued and replayed by the original native Math Engine. The compiler does not issue mathematical proofs.

Supported syntax: explicitly declared uninterpreted, integer, natural, positive-integer and rational sorts; typed constants, predicates, total function symbols, nonrecursive typed term/predicate definitions; explicit bound variables and free parameters; finite membership guards and unrestricted sort domains; equality, numeric strict/non-strict comparisons, logical connectives, exact integer/rational literals and typed arithmetic expressions. No floating-point literals, implicit sort coercion, natural-language guessing, hidden universal closure, or recursive definitions.

**Trusted execution boundary:** only the classical nonempty many-sorted **uninterpreted** first-order fragment is lowered to the existing source-pinned `relation=theorem` native prover, which returns independently replayed entailment proofs or finite non-entailment countermodels. Such countermodels refute an *entailment*, not every possible interpretation of a claim. Interpreted arithmetic and formulas with explicit unquantified free parameters compile to source-pinned `UNRESOLVED` obligations; they are never sent into an uninterpreted proof backend or labelled proved. Resource-deferred proof frontiers resume by reusing the exact original typed IR and native frontier.

Full syntax examples and individual manual certification results reside only in Research `engine/certification/ME_F02/`. The certification report `ME_F02_SCOPED_COMPILER_CERTIFICATION_20261120.md` gives exact supported and unsupported scopes. This is a **scoped compiler graduation**, not an unrestricted theorem prover or a direct ChatGPT-host tool registration. ME-F03 theorem/provenance applicability remains the next main dependency. Mathematical DUD-63 and universal Erdős–Straus remain unresolved.

## ME-F03 theorem applicability / provenance graph (native MCP API 1.3.0)

`math_goal` now accepts the optional boolean `theorem_lookup: true` alongside a
closed `MATH_ENGINE_GOAL_IR_V1` input. Four original tool operation names are
unchanged. The optional read-only graph lives in `math_theorem_graph.py` and
uses a compact active verified index `knowledge/MATH_ENGINE_THEOREM_GRAPH_V1.json`.
The index is a set of explicitly pinned and independently replayed first-order
Research certificates, **not** an automatic promotion of the native N/R/H ledger.
The 18 existing N/R/H results remain preserved at revision 18 but do not carry
portable `MATH_ENGINE_GOAL_IR_V1` theorem statements, so they are read only as
journal provenance, not silently usable as FOL axioms.

The retrieval key is an exact operator/binder-sensitive structural fingerprint,
followed by alpha-safe typed symbol mapping. A match is only an applicability
candidate. Its source proof must replay; the checker/source hash and source
certificate/goal fingerprints must match. Each source assumption is then
proved from the request's exact named premises through the native checker.
Renamed theorem instantiation is separately proved and replayed. The final
request entailment is independently rederived **without adding the theorem or
conclusion as an assumed premise**. If any premise is missing, source stale,
formally incompatible, resource-deferred, or not independently checked, the
graph never returns `PROVED_SCOPED_ENTAILMENT`.

`theorem_lookup` is not available with `compile_only` and does not lower
interpreted arithmetic into FOL. An empty or ambiguous applicability result is
`UNRESOLVED`, not a counterexample. No theorem admission or N/R/H writes take
place. Fully composed independently checkable cross-domain proof DAGs and
verified method-learning remain ME-F04 and later obligations. See separate
Research `engine/certification/ME_F03_SCOPED_THEOREM_GRAPH_20261120.md` and
fixtures under `engine/certification/ME_F03/`; host registration and
Erdős–Straus DUD-63 remain open.

## ME-F04 scoped cross-domain proof DAG (native MCP 1.4.0)

`math_goal` accepts `proof_dag:{schema:"MATH_ENGINE_COMPOSED_PROOF_REQUEST_V1",budget:<positive>,nodes:[...],root:"..."}`.
The finite topological nodes may be `linear_system`, `affine_polynomial`,
`polynomial_sign`, and `interval_cover`. A linear node uses the existing native
exact rational linear-system checker. An affine polynomial node binds only the
*unique* checked rational solution to its exact rational coefficient expressions.
Each sign node invokes and independently checks the original native univariate
polynomial-sign proof over a *closed finite rational interval*. A cover node
independently establishes that those checked intervals form a closed cover of
its stated interval for exactly the same polynomial and strictness predicate.

A `PROVED` result is ONLY the resulting exact universally quantified sign
statement for real t in that closed interval, under the checked unique solution
of the specified rational system. No FOL/arithmetic reinterpretation, no
arbitrary theorem instantiation, no existential witness-family inference, and
no Erdős–Straus global conclusion is implied. `math_check` separately replays
`MATH_ENGINE_COMPOSED_PROOF_CERT_V1`; the composition checker recomputes every
cross-domain binding and native certificate, and rejects even rehashed forgeries.
Method-wide composition across arbitrary domains and quantified witness
coverage remain ME-DUD-07/05 dependencies, not established by this bounded
mechanism. Read Research `engine/certification/ME_F04_SCOPED_COMPOSITION_20261120.md`.

`native_proof` may separately certify any already registered native research relation;
`all_certified` proves only the conjunction of its exact, individually scoped
certificates (including any explicit FOL hypotheses). This is **not** a new
cross-theory interpretation. Both edge types use the same independently
replayed and source-pinned checker discipline.

## ME-F05 checked proof-preserving transformations (native MCP API 1.5.0)

Pass `math_goal` a `proof_dag` with `schema:"MATH_ENGINE_TRANSFORMATION_REQUEST_V1"`.
`math_transformations.py` implements bounded exact polynomial declarations,
fully algebraic rational affine substitution, exact polynomial identity and
invariance checks, independent native real-polynomial-sign verification,
bijective affine sign pullback (including negative slope), and constant-positive-
step natural descent with exact coefficientwise integer modular invariance.
The descent theorem establishes only natural termination into the least residue
and preservation of the certified polynomial congruence; it never proves a
user-defined predicate at unverified base residues or an open conjecture.
A distinct source-hash-pinned certificate replays each original native sign
proof plus every intervening transformation edge. ME-F04's checker and older
source-bound certificates remain byte-for-byte unchanged and replayable.
Invalid guards, nonidentity and unverified congruences remain OPEN/INVALID,
never universally refuted. See Research ME_F05 for manual observations.

## ME-F06 native journal reconciliation — local MCP 1.6.1

ME-F06's previously checked Newton method has been source-verified and admitted into the **existing** shared N/R/H journal at revision 19. The new read-only `MATH_ENGINE_F06_LEARNED_METHOD_REQUEST_V1` goal route verifies current admission and individual mathematical certificates. Retraction/supersession of the method record invalidates its *current-admission status* without retroactively falsifying mathematically sound historical proofs. See `ME_F06_RECON_ENTRYPOINT.md` and the separate Research certification report. Unrestricted method invention remains unproved; numerical arithmetic and external host registration limitations persist.

## ME-F08 native structural maps (local MCP 1.8.0)

The unchanged four-operation `math_goal_tool.py` MCP interface now accepts
`proof_dag: {"schema":"MATH_ENGINE_STRUCTURE_MAP_REQUEST_V1", ...}`.
`engine/math_structure_maps.py` supports exact, bounded:

- `discover_affine_equivalence`: source/target nonconstant Q[t] coefficient arrays,
  exhaustive candidate discovery for invertible rational affine substitution,
  exact forward and inverse polynomial identities.
- `discover_symmetry`: derives and checks a nontrivial rational reflection of
  an even-degree Q[t] polynomial from its highest coefficients.
- `discover_sign_transport`: discovered nonzero-slope equivalence and a separate
  independently replayed ME-F05 native real-polynomial sign proof over a given
  closed rational interval. Concludes sign only on the affine image interval.
- `modular_quotient`: checks the addition and multiplication preservation for a
  specified pair of Z[t] polynomials under coefficient reduction modulo m,
  including a mathematical witness that the quotient map is NOT injective.

All fields are exact integers or [numerator, positive_denominator] pairs;
`budget` is a required positive bounded integer. Results have precise proof
scope; invalid input is not a theorem, and failed structural matching returns
UNRESOLVED rather than a broad nonisomorphism claim. A checked certificate is
replayed through `math_check`; no shared N/R/H mutation occurs. No matching
Lean toolchain or Mathlib is required for this native wave. The earlier ME-F07
Lean export bridge remains available, but external Lean-kernel verification is
DEFERRED as open ME-DUD-14, not silently closed.

## ME-F10 scoped mathematical generalization examination (API 1.10.0)

A new read-only, human-invoked single-case audit request is available inside
`math_goal` as `MATH_ENGINE_F10_SINGLE_CASE_REQUEST_V1`; use `math_check` to
independently replay `MATH_ENGINE_F10_SINGLE_CASE_RECEIPT_V1`. The examiner
binds each native proof certificate to its exact original request, source
hashes and mathematical scope. It never runs a suite or infers root F from a
finite sample. See `ME_F10_SCOPE_CERTIFICATION_GUIDE.md`. Examiner evidence
belongs in Research. Original native N/R/H revision19, Lean deferral, and
Erdős–Straus DUD-63 are unchanged.
