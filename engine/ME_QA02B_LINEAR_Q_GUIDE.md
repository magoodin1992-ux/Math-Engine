# ME-QA-02b — native, proof-carrying quantified linear rational arithmetic

Local MCP 1.10.5. Submit to `math_goal`:

`{"proof_dag":{"schema":"MATH_ENGINE_QA02B_LINEAR_RATIONAL_REQUEST_V1","source":<MATH_ENGINE_GOAL_IR_V1>}}`

The result returns a typed and source-pinned `MATH_ENGINE_QA02B_Q_LINEAR_ELIMINATION_CERT_V1` on successful elimination. Independently replay that certificate with `math_check` using `{"certificate":<certificate>}`. A proof status comes from the replay, NOT from a guessed model, solver flag, checksum, or arithmetic IR compilation.

## Exact declared theory

* Classical exact ordered field of rationals **restricted to linear terms**: rational literals, rational-bound variables, addition, subtraction, unary negation, scalar multiplication by exact rational constants, and division by a **nonzero constant rational**. Comparison =, <, <=, >, >=. Boolean negation, conjunction, disjunction, implication, biconditional and arbitrarily nested or alternating `forall` / `exists` of rational sort. Explicit finite rational-member guards are interpreted exactly; untrusted predicate guards are not in this theory.
* Arbitrary exact rational coefficients and literals admitted by the typed QA-01 semantics. Opaque/uninterpreted function symbols, unknown constants, variable denominator, nonlinear polynomial terms, integer/natural/positive-integer quantification, congruences and divisibility are OUTSIDE the linear-Q theory; the bridge rejects them instead of converting to an unrelated Q theorem.
* Closed sentences (including closed named assumptions) receive `PROVED` or `REFUTED`; a goal with free parameters has an exact equivalent quantifier-free condition but is `UNRESOLVED` as a truth value without an explicit valuation or separate universal-validity claim. No hidden universal closure or implicit casts.
* Quantifier elimination is mathematically complete in the declared *unbounded* finite Q-linear syntax. The old fixed branch, literal, coefficient-bit, proof-step, input-byte and certificate-byte ceilings were removed. Memory is checked directly from the effective cgroup and system available RAM; 8% memory headroom (minimum 64 MiB) is reserved for process stability and serialization. A genuine low-memory condition returns `RESOURCE_DEFERRED`, not a false theorem. Ordinary Python recursion depth, computational complexity, and execution environment limits are not mathematical correctness guarantees; the current parser and checker retain recursive implementations. No background work or automatic resume. General QA-02b and overall QA-02/QA root closure remain subject to graduation wording.

## Inference kernel (trusted checker, not the producer)

1. By induction on syntax every accepted rational term becomes exactly `c + sum_i a_i x_i`, `a_i,c in Q`.
2. Each equality is a conjunction of two weak inequalities; negated equalities are disjunctions of strict inequalities. Strict/weak comparisons and Boolean operators are normalized into equivalent finite DNF by classical distributivity and De Morgan laws.
3. Each conjunction has inequalities of form `a*x + R <= 0` or `< 0`. If `a=0`, retain the inequality. If `a>0`, obtain upper endpoint `x <= -R/a` (or strict `<`). If `a<0`, obtain lower endpoint `x >= -R/a` (or strict `>`). A rational point meeting all bounds exists iff **every lower endpoint is <= every upper endpoint**, with strict `<` wherever either defining bound is strict. If one side is absent, Q is unbounded; if endpoints are distinct, their rational midpoint supplies a rational witness; if equal, existence requires both endpoints inclusive. Every projected pairwise condition is therefore a necessary and sufficient replacement, valid pointwise for every outer variable valuation.
4. Existential quantification distributes across finite DNF; universal quantification is dualized as `not exists not`, with explicit domain guards. Well-founded structural recursion on the number of quantifiers terminates for every finite expression in the unbounded mathematical algorithm.
5. The independent checker re-parses the entire typed QA-01 normalized source, verifies every `before`, `projected`, and `after` quantifier-elimination trace against the exact dense-Q rule, and evaluates the final *closed* quantifier-free arithmetic formula to get `PROVED` or `REFUTED`. It checks literal typing, quantifier scopes, original assumptions, source hash, checker-source pin and final disposition.

## Limitations and safeguards

The producer (`math_rational_qe.py`) and checker (`math_rational_qe_checker.py`) do not share the elimination functions. A forged/rehashed projection, deleted branch, false truth classification or stale checker is rejected. A rational witness cannot be used to prove an integer-existential claim. No Lean kernel ran; no N/R/H mutation or theorem admission occurred. Available RAM and computational complexity constrain real foreground execution; certificates have no fixed byte cap. Existing earlier-QA02b certificates are preserved in Research with their original source pins; after the checker source change they are historical evidence, not automatically current-source certificates.
