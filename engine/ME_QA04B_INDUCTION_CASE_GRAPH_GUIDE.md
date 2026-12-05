# ME-QA-04b / QA-03b / QA-06/07: Certified stride induction and typed reasoning graphs

Native MCP 1.11.5, 2026-11-21. Use `math_goal` with `proof_dag` holding one of the following explicit schemas. `math_check` independently replays issued certificates.

## Stride induction

`MATH_ENGINE_QA04B_STRIDE_INDUCTION_REQUEST_V1` fields: `schema`, `target` (closed typed IR), `start` (natural integer), `stride` (positive integer), `base_proofs` (exactly `stride` slots; proof or `null`), `step_proof` (proof or `null`), `auto_discharge` (boolean).

Accepted goal: `forall n:N. P(n)` if `start=0`, or `forall n:N. (n>=start -> P(n))` with an **exact** `ge` guard otherwise. Every `P(n)` must be well-sorted interpreted arithmetic. The checker reconstructs `P(start),...,P(start+stride-1)` and `forall n:N. ((n>=start and P(n)) -> P(n+stride))` (without the guard if start zero) independently. For each residue `0<=r<stride`, Euclidean division gives any `n>=start` as `start+r+q*stride`; ordinary induction on q establishes the claim. This is a mathematically sound universal theorem rule, not finite example sampling. Only the proven base cases and universal step authorize PROVED; no solver flag or search outcome can do so.

With `auto_discharge=true`, eligible pure Presburger obligations are independently proved and replayed through the existing QA02a producer/checker. Otherwise missing obligations are returned with exact typed sources and `UNRESOLVED`. Arbitrary nonlinear steps remain OPEN until an independently checked source certificate is supplied. The procedure does **not** synthesize existential witness programs or prove arbitrary nonlinear identities. Only environmental resource exhaustion bounds recursion/proof size; no arbitrary certificate-size or stride cap was added.

## Mixed-theory proof graphs and finite case elimination

`MATH_ENGINE_QA04B_REASONING_GRAPH_REQUEST_V1`: `schema`, `target`, `proofs`. Sources are current independently replayable interpreted arithmetic certificates, now including stride induction and quantified instantiation certificates. The foreground producer discovers closure of the supplied finite basis under exact `AND_INTRO`, `AND_ELIM`, `MP`, and `OR_ELIM` inference. The independent graph checker reconstructs every node, guarantees that all branches of an `OR` conclusion are present with the **identical** consequent, and rejects unused or forged proof nodes. It does not invent unproved premises or coerce integer/rational/natural sorts. An unsuccessful finite search returns `UNRESOLVED`, never `REFUTED`.

## Manually resumed research frontier

`MATH_ENGINE_QA06_INDUCTIVE_REASONING_STEP_V1`: `schema`, `goal`, `allocation` (positive integer), `note`, optional `previous` and `candidate` (induction or graph certificate). `MATH_ENGINE_QA06_INDUCTIVE_REASONING_INSPECT_V1` requires `schema`, `goal`, `checkpoint`. Each call is explicitly foreground and manual. SHA-256 detects accidental corruption but is NOT proof authority; the checker replays the full current proof graph. Allocations are not measurements of CPU or iterations. Exact goal identity is mandatory.

## Scope boundaries and source versioning

Existing QA02a/QA02b/QA03/QA04b checker code was not edited, so historical source pins are preserved. Full general nonlinear theorem discovery, unrestricted cross-theory inference, constructive Skolem witness discovery, and full QA-04/QA-06/QA-07/QA-08 graduation remain OPEN. Historical base stays immutable. Lean kernel verification remains deferred. Never use unattended coded testing runners.
