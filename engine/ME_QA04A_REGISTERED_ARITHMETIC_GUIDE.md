# ME-QA-04a — registered arithmetic theorem applicability

MCP 1.10.8. The public `math_goal` accepts `proof_dag` of schema
`MATH_ENGINE_QA04A_REGISTERED_ARITHMETIC_APPLICABILITY_REQUEST_V1` with the
exact fields `schema`, `record_id`, and `source` (typed MATH_ENGINE_GOAL_IR_V1).
`math_check` independently verifies the returned
`MATH_ENGINE_QA04A_REGISTERED_ARITHMETIC_APPLICABILITY_CERT_V1`.

## Semantics and proof rule

A registered source `A_1,...,A_k |- T` is interpreted as the CLOSED theorem
`(A_1 AND ... AND A_k) => T`. The source is admitted as authority only after
independent replay of its exact QA02a Presburger, QA02b linear rational, or
QA03 explicit constructive-witness certificate. The source, its proof,
and a content-addressed record identifier are read from the active static
arithmetic theorem index; arbitrary user-provided new axioms cannot be added
through this request.

For requested `B_1,...,B_m |- U`, the separate interpreted arithmetic
checker verifies that `((AND A_i) => T) => ((AND B_i) => U)` is valid in the
same typed theory. Only then, by modus ponens, can the requested implication
be certified. This rule is sound in classical first-order arithmetic: a
proved source theorem and a proved implication entail the target. The
certifier replays BOTH premises; it does not trust hash equality, a solver
success bit, or an uninterpreted finite model as mathematics.

The accepted target and registered source require identical typed signatures
and definitions, no free parameters, and a single theory: first-order
Presburger over integer/natural/positive-integer sorts OR pure linear rational
arithmetic. Binder scope, finite-domain guards, named assumptions, exact
literals, division and modulus preconditions, and the complete formula are
rechecked by the existing canonical IR compiler and independent arithmetic
checker. Absence of a necessary guard yields UNRESOLVED, not REFUTED.

## Limitations

This is a sound, deliberately scoped application path, NOT full QA-04a or QA-04.
It does not translate between distinct signature symbol names, generally
instantiate parameterized methods, use nonlinear registered number-theory
lemmas, support mixed Z/Q bridge casts, or implement QA-04b's nonlinear proof
DAG. The checker cannot import F03 uninterpreted entailment as interpreted
arithmetic authority. N/R/H remains unchanged; current method-revision
invalidation for N/R/H-backed arithmetic sources is still a QA-07 obligation.
The checker is native and source-pinned, not an external Lean kernel.

No background execution, automatic theorem admission, or unattended runner.
