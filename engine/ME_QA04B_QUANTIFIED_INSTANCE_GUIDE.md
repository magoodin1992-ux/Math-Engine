# ME-QA-04b — Total typed universal instantiation (local MCP 1.11.4)

New native request schemas:

- `MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_REQUEST_V1`: `schema`, `source_certificate`, `variable`, `sort`, `term`, `guard`, `target`.
- `MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_INFER_V1`: `schema`, `target`, `proofs`.
- `MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_CERT_V1` is replayed by `math_check` through `math_quantified_instance_checker.verify`.
- `MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_STEP_V1`: `schema`, `goal`, `allocation`, `note`, optional `previous` and optional `candidate`; `MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_INSPECT_V1`: `schema`, `goal`, `checkpoint`.

Trusted rule: from an independently replayed interpreted arithmetic theorem `Γ ⊢ forall x:S in D, P(x)` with exact named premises Γ, derive `forall k:T, [G(k) AND t(k)∈D] => P(t(k))`. The guard `G` is optional; if both guards are absent the implication is omitted. `t` is a total, well-sorted exact arithmetic term of sort `S` with free variables only `k` and may include nonlinear multiplication. `k` must be fresh with respect to all source binders. Source finite-domain membership is retained explicitly. Named premises, when present, are preserved verbatim: proof validity remains premise-relative, never unconditional. Source proof authority is checked at **current** N/R/H and source-checker revisions on every replay. Binder capture, implicit Z→N conversions, unstated premises/definitions, and uninterpreted predicates are rejected.

This rule works even when `P` has nested alternating quantifiers, since the replacement term depends only on the new outer binder. It neither solves arbitrary nonlinear arithmetic nor discovers new mathematical lemmas: goal-directed synthesis searches only syntactic instances of supplied source-qualified universal theorems. An unsolved target remains `UNRESOLVED` (never false on search failure). Individual source proof verification is not a hash comparison.

The separate QA-06 checkpoint is manually stepped, tied to the exact typed root and checker source, and replays the candidate proof each time. Its history SHA is **anti-corruption only**; allocated budget is not measured CPU time or authenticated execution. It does not invalidate historical QA-06 checker source pins. Original Logic/Calculation parent resources, original journal rev19 and Lean deferral are unchanged.

### Named hypotheses

The accepted theorem may be premise-relative, `Γ ⊢ ∀x P(x)`. The resulting instance is **still relative to exactly Γ**, not an unconditional mathematical truth. Typed closed assumptions are carried unchanged in the output IR. The verifier rejects any attempt to drop or rename them. Current final checker and QA06 frontier examples are included in Research certificate records 17–22.
