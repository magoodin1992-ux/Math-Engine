# ME-QA04b — checked interpreted arithmetic sequent rules (MCP 1.11.2)

Native source: `engine/math_arithmetic_sequent.py`. Public `math_goal` accepts
`MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_REQUEST_V1` with **exact** fields
`schema`, `rule`, `premises`, `index`, and `target`. Public `math_check` accepts
`MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_CERT_V1`.

Two currently implemented proof rules:

* `AND_ELIM`: From a checked closed `A ∧ B ∧ ...`, infer exactly the conjunct
  indexed by `index` (0-based). The source proof must prove the *whole*
  conjunction; a counterexample or non-entailment cannot be projected.
* `MODUS_PONENS`: From a checked closed `A` and checked closed `A ⇒ B`,
  infer exactly `B`, with literal, typed AST identity for the antecedent.
  For this rule, `index` must be `null`. No unproved missing premise may be
  assumed or synthesized.

Each input may be a current independently verified QA02a, QA02b, QA03,
QA04a, QA04b modular/affine/conjunction certificate, or a recursively checked
sequent certificate. Source declarations are required to contain only exact
interpreted arithmetic, no free parameters, user-defined symbols, or
unexpanded definitions. Named assumptions are reified as a conditional
antecedent; they do *not* disappear. Sort signatures are merged only when
identically named sorts have the same mathematical interpretation. The
checker independently reconstructs the precise target, replays every
premise through the original source checker, and rechecks current native
N/R/H authority down to every registered nonlinear method.

Each proof is a finite explicit tree manually submitted by the caller, with
RAM and interpreter stack as its effective execution bounds. SHA hashes
only pin checker source and exact typed goals; hashes do not prove inference.
There is no automated theorem-search loop or unattended test harness.

QA06 manual research checkpoints can now accept these sequent proofs and
must recheck both exact goal identity and all current proof dependencies on
resume or inspection. This is a **scoped proof-family closure**, not general
algorithmic theorem search, complete nonlinear integer reasoning, universal
legacy-source migration, or full ME-DUD-QA graduation. Earlier conjunction
checker bytes were deliberately retained unchanged to preserve its
historical source-pinned certificates. Previous QA06 checkpoints carrying
its older checker pin are historical until explicitly reissued.

Certification evidence: `MATH_ENGINE_RESEARCH_EVIDENCE.zip:`
`engine/certification/ME_QA04B_SEQUENT_INFERENCE_CERTIFICATION_20261121.md`,
and individually initiated positive and adversarial records in the same
Research certification directory.
