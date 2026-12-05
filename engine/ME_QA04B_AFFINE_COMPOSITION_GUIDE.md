# ME-QA-04b guarded nonlinear transport and exact cross-theory conjunction

**Native local MCP API:** 1.11.1. These are small **sound, source-pinned inference rules**, not nonlinear arithmetic decision procedures or arbitrary method-discovery engines. Do not silently promote the resulting fragment to full QA-04b, QA-08 or ME-DUD-QA graduation.

## Guarded affine transport

`math_goal(proof_dag={schema: "MATH_ENGINE_QA04B_AFFINE_TRANSPORT_REQUEST_V1", source_certificate, slope, offset, guard, target})`.

The source must be a **current, independently replayed** `MATH_ENGINE_QA04B_NONLINEAR_MODULAR_BRIDGE_CERT_V1` proving an exact closed formula `∀n ∈ N, P(n) ≡ 0 (mod m)` under the declared native N/R/H method. `slope` and `offset` are exact Python integers; `guard` is `null` or an exact, closed-relative-to-`k`, typed Presburger formula. The target must be the *exact reconstructed formula* `∀k ∈ N, G(k) ⇒ P(slope·k+offset) ≡ 0 (mod m)` (omit the implication when guard is null).

A separate Presburger certificate **must** prove `∀k ∈ N, G(k) ⇒ slope·k+offset ≥ 0`; it is replayed by the original independent QA-02a checker. The nonlinear theorem is replayed through its original source checker with **current** method admission. Only then may typed universal instantiation derive the target. The checker reconstructs target and domain proof obligations from the original source AST, rejecting changed congruences, sorts, guards and method authority. Negative-slope substitution with no sufficient guard remains `UNRESOLVED`, **not REFUTED**. No rational-to-integer coercion is inferred.

`math_check` accepts `MATH_ENGINE_QA04B_AFFINE_TRANSPORT_CERT_V1` and independently replays both source and domain coverage. QA-06 arithmetic checkpoints accept this certificate with exact goal binding and current-source replay on every inspection.

## Source-pinned cross-theory conjunction

`math_goal(proof_dag={schema: "MATH_ENGINE_QA04B_CROSS_THEORY_CONJUNCTION_REQUEST_V1", proofs, target})`.

`proofs` must be a list of at least two independently checkable **PROVED** arithmetic certificates, drawn from current QA-02a Z, QA-02b Q, QA-03 constructive witness, QA-04a applicability, QA-04b registered nonlinear, and QA-04b affine transport authorities. Source inputs must be explicitly closed, with no uninterpreted symbols or definitions requiring semantic translation. Any named assumptions remain an antecedent to the exact child claim; they never become an unconditioned theorem.

The checker independently replays every child and checks that the target is the exact conjunction of those closed theorems under a merged signature. Identical sort names must have identical interpretations; incompatible names fail closed. No cross-theory cast, witness import or claim weakening occurs. `math_check` accepts `MATH_ENGINE_QA04B_CROSS_THEORY_CONJUNCTION_CERT_V1`. QA-06 independently replays this certificate on resume/inspection.

**Mathematical authority:** typed first-order universal instantiation after independently proved sort containment, and conjunction introduction from independently proved closed statements. SHA-256 is source-integrity evidence, not a substitute for proof replay.

**Not yet certified:** arbitrary nonlinear theorem instantiation, inference from unrelated predicates, nonlinear Presburger-complete synthesis, broad method-discovery or all-family correction invalidation. Lean kernel remains operator-deferred. Active N/R/H knowledge is unchanged.

### Recursive current-source composition

A checked conjunction certificate may itself be a source of another checked conjunction. Every proof-tree descendant is **independently replayed from its exact original source** on every verification/QA-06 checkpoint inspection. There is no fixed nesting-depth or proof-tree-size admission cap; actual interpreter stack and available RAM can still defer execution. Any revoked/replaced N/R/H method deep inside a nested source makes the entire current composite proof fail closed. This is transitive correction checking for this declared proof family, **not** a global all-family provenance registry. A change to this checker source pin causes earlier conjunction certificates to become stale and require fresh issuance; legacy proofs retain historical evidence but do not silently inherit current authority.
