# ME-QA-05a — independent typed arithmetic proof replay

**Status:** QA-05a fixed checked-rule *certificate language* locally certified; QA-05 overall OPEN, QA-02 complete Presburger/Q ordered rational decision procedures OPEN. This proof verifier is NOT a solver, arithmetic quantifier-elimination implementation, complete proof calculus, or externally checked Lean theorem.

`engine/math_arithmetic_proof.py` accepts `MATH_ENGINE_QA05A_ARITHMETIC_PROOF_V1` through `math_check`:

```json
{"certificate":{"schema":"MATH_ENGINE_QA05A_ARITHMETIC_PROOF_V1",
  "source":{"schema":"MATH_ENGINE_GOAL_IR_V1","...":"..."},
  "compiled":{"schema":"MATH_ENGINE_GOAL_IR_COMPILED_V1","...":"..."},
  "claim":"PROVED",
  "proof":{"rule":"forall_intro","proof":{"rule":"poly_identity"}},
  "checker_source_sha256":"<SHA-256 of installed math_arithmetic_proof.py>"}}
```

Use the actual complete typed source and compiled QA01 objects. `REFUTED` requires **proof of the negation of the exact statement**, not failed search, FOL non-entailment, or a random finite assignment. Source-level QA01 semantic alignment is independently replayed on every certificate. The checker source hash must match the trusted installed implementation. Certificates are source-bound data; a recomputed checksum never substitutes for sound inference.

## Trusted inference rules (proof is a nested finite tree)

`assumption`, `truth`, `ground`, `eq_refl`, `poly_identity`, `poly_congruence`, `divides_factor`, `integer_no_root`, `and_intro`, `or_intro`, `implies_intro`, `iff_intro`, `forall_intro`, `forall_members`, `exists_intro`, `not_intro`, `not_forall`, `not_exists`, `contradiction`, `false_elim`, `cut`, `forall_elim`, `residue_cases`, `residue_congruence`, `linear_combination`, `equiv_transport`.

Every checker invocation recursively derives exactly the goal passed by its parent, checks target/witness types and lexical scopes, controls resource bounds, and rejects unknown rules. No solver output is read. Universal binder introduction requires a fresh eigenvariable; finite universal coverage checks every listed member (empty list proves vacuous universal), and existential witnesses may reference only previously introduced variables and must prove their domain guard separately.

The `poly_identity` rule normalizes exact rational polynomials and requires coefficientwise equality. `poly_congruence` requires every integer coefficient of the difference divisible by the positive modulus. `integer_no_root` proves `not(eq)` only when the gcd of all nonconstant integer coefficients cannot divide the constant term. `residue_cases` checks **all** classes 0..m-1 and installs a branch-local congruence hypothesis; `residue_congruence` independently evaluates an exact integer polynomial at the asserted residue and verifies divisibility of all remaining coefficients. These mathematical rules apply universally to the claimed variables, not sampled values. `linear_combination` independently checks an exact Farkas-style identity: nonnegative weights for inequality premises, arbitrary signed weights for equality premises, nonnegative constant remainder, and a strictly positive witness when a strict conclusion is requested.

`equiv_transport` is deliberately *not* an unverified quantifier-elimination shortcut. A proposed reduced formula is useful only if a separate proof derives the exact bidirectional equivalence. An unsupported QE operation or imported answer is rejected; there is no complete QE backend yet.

**Output:** `MATH_ENGINE_QA05A_ARITHMETIC_REPLAY_V1`, with exact statement and assumption digests, checker pin, rule counts, and `EXACT_SUBMITTED_TYPED_CLAIM_RELATIVE_TO_NAMED_ASSUMPTIONS`. The MCP wrapper reports checked `PROVED` or `REFUTED` only after complete proof-tree replay. No current journal knowledge is admitted or mutated. No unattended runner, background work, hidden solver or emulated kernel is used.

**Limit:** This grammar is complete *as an auditable verifier for its enumerated rules*, not mathematically complete for all valid Presburger or ordered rational statements. QA-02 needs a total decision procedure that produces replayable proofs/refutations for every formula in both declared theories; QA-05b, cross-family correction propagation and exhaustive QA-08 remain OPEN.
