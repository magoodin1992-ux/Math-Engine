# QA-04b — source-pinned, goal-directed proof-obligation reduction

Local native MCP **1.11.3**; no external kernel acceptance.

Use `math_goal` with `proof_dag`:

```json
{"schema":"MATH_ENGINE_QA04B_GOAL_REDUCTION_REQUEST_V1","target":{"schema":"MATH_ENGINE_GOAL_IR_V1","signature":{"sorts":{"Q":"rational"},"constants":{},"functions":{},"predicates":{}},"definitions":{},"parameters":{},"assumptions":{},"statement":{"op":"true"}},"proofs":[],"auto_discharge":false}
```

Supply actual prior arithmetic **PROVED** certificates as `proofs` and an exact, closed, typed arithmetic `target`. The illustration has no proof leaves; it illustrates the request schema, **not** a successful theorem. `auto_discharge` is optional and defaults false. When true, a single explicitly invoked foreground call attempts to discharge discovered intermediate Presburger/Z/N or Q-linear subgoals, independently replays the newly issued arithmetic certificates, and admits only genuine `PROVED` results. An unproved, unsupported, nonlinear, or false subgoal stays OPEN. The result is never `REFUTED` solely because this reduction fails.

The sound inference language is: original certified proof leaf; elimination of a component from a proved conjunction; introduction of any finite conjunction whose component theorems are proved; modus ponens from a proved implication and its exactly matching proved antecedent. Search builds a finite saturation closure of subformulas and necessary conjunction antecedents. Every successful `MATH_ENGINE_QA04B_GOAL_REDUCTION_CERT_V1` contains a topological proof DAG and current checker source SHA; `math_check` reconstructs *every* deduction independently, checks strict types, exact target and binder scope, rejects unused proof steps, and replays every leaf through its own registered mathematical checker. Derived theorems introduce no axioms or unchecked premises. A source certificate becoming stale/retracted invalidates all dependent current DAGs.

**Proof-theoretic scope:** saturation is sound and terminating for the finite positive AND/IMPLIES rule closure of the provided certified basis, conditional on sufficient actual system resources. It is not complete first-order theorem search, proof invention, quantifier instantiation, arbitrary nonlinear reasoning, or a certificate that any arbitrary open mathematical conjecture is decidable. Unsolved results return explicit recursive open obligations, with cycles called out, not false refutations.

Research exams: `MATH_ENGINE_RESEARCH_EVIDENCE.zip:engine/certification/ME_QA04B_REDUCTION_*.json` and `ME_QA04B_GOAL_REDUCTION_CERTIFICATION_20261121.md`. No unattended runner, no learning journal mutation; shared N/R/H revision 19 preserved.
