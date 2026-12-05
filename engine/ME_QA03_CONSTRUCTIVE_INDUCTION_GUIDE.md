# ME-QA-03 / QA-04 / QA-06 — Constructive stride-induction witnesses (MCP 1.11.6)

This capability is **not** a finite-domain witness sampler, general Skolem synthesizer, or automatic recurrence-discovery algorithm. It certifies an exact caller-supplied recursive witness construction over the accepted natural/integer-family IR.

Given `forall n:N. (n >= b -> exists w_1...w_k. R(n,w))`, `b>=0`, stride `m>0`, all `m` explicitly typed base tuples `W_r` for `n=b+r`, and a simultaneous total typed update `T(n,W)`, the independently replayed checker constructs:

1. All `m` ground exact base obligations `R(b+r,W_r)`.
2. Universal step `forall n:N forall w_1...w_k. ((n >= b and R(n,w)) -> R(n+m,T(n,w)))`.
3. Every source is compiled and checked under identical sort interpretations. The declared IR supports only total term operators, and no hidden assumptions, free parameters, finite-domain existential binders, uninterpreted symbols, or partial variable denominators are admitted.

Soundness follows from `n-b=r+qm` for the unique `r` in `[0,m)`: apply the certified update exactly `q` times to the certified residue base. The base and step certificates must replay with `mathematical_disposition=PROVED` under their existing arithmetic checkers. A failed attempt is `UNRESOLVED`, not mathematical `REFUTED`.

The caller uses `math_goal` with `proof_dag.schema=MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_REQUEST_V1`, fields `target`, `start`, `stride`, `bases`, `updates`, `base_proofs`, `step_proof`, `auto_discharge`. `math_check` replays the returned `MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_CERT_V1`. The `MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_EVALUATE_V1` request provides `certificate` and a single `input` to produce concrete witnesses only **after** replay. Affine updates `w'=w+c` are fast-forwarded exactly without an arbitrary iteration limit; other total recurrence expressions use exact finite iteration with live RAM checks.

Independent manually stepped research state uses `MATH_ENGINE_QA06_CONSTRUCTIVE_INDUCTION_STEP_V1` and `MATH_ENGINE_QA06_CONSTRUCTIVE_INDUCTION_INSPECT_V1`: exact root, checkpoint hash, current certificate replay, allocation ledger distinct from measured CPU work, no scheduler.

Manual theorem examples: `forall n>=2 exists a,b:N. 2a+3b=n`, residue bases `(1,0),(0,1)`, recurrence `(a,b)->(a+1,b)`; unseen stride-three `forall n:N exists k:N. n<=3k<=n+2`, bases `0,1,1`, update `k->k+1`. Both are whole-domain certificates; concrete evaluations are not used as proof of universal coverage.

Not yet implemented: discovery of arbitrary base tuples, recurrence formulas, nonlinear step proofs beyond independently supplied certifiers, general mixed N/Q witness recurrences, existential finite-domain output binders, all-family revision invalidation, and formal Lean kernel acceptance. Production N/R/H remains revision 19.
