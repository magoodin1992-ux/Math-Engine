# ME-QA-01 — typed arithmetic representation (QA01 CLOSED for accepted typed grammar)

The existing `MATH_ENGINE_GOAL_IR_V1` accepts typed mathematical expressions,
not natural-language interpretation. `math_goal` (local MCP 1.10.1) adds a
`semantic_roundtrip` receipt from the **separate**
`math_arithmetic_semantics.py` typed replay. Every arithmetic statement
remains `UNRESOLVED` unless a separately certified native mathematical method
proves the exact theorem. The QA-01 replay checks the expanded typed syntax;
it is NOT a general interpreted arithmetic proof system.

## Accepted arithmetic syntax additions

Existing declared numerical sorts: `integer`, `natural`, `positive_integer`,
`rational`. Literal rational is exact `[numerator,positive_denominator]`,
reduced canonically. Identically sorted operands are mandatory; implicit
coercion and implicit quantification are forbidden. `add` and `mul` are
closed over all four kinds; `sub` and unary `neg` require integer or rational.
Explicit casts permit `positive_integer -> natural`, positive/natural ->
integer, and integral -> rational. `mod` has fields `op,arg,modulus` with
**positive literal integer** modulus and integer/natural operand; Euclidean
residues are in `[0,m)`. `congruent` has fields `op,args,modulus` with two
same-sort integral operands and positive literal modulus; it means the
modulus divides their difference. `divides` has `op,args` and two same-sort
integral operands, representing `a|b`; `0|0` is true and `0|b!=0` false.
`div` supports two rational operands with a **literal, nonzero rational**
denominator, meaning exact fraction division. Unproved nonzero guards on
symbolic denominators are not accepted. Arbitrary integer multiplication is
represented but not decided or proved by the FOL backend.

Binder domains are unrestricted sorts, unary predicate restrictions, or
finite/empty membership lists. Finite list members are interpreted **in the
outer lexical scope**, not in the scope of the variable they are defining.
`forall` restricts by implication and `exists` by conjunction; quantifier
order and nested shadowing are unchanged. Declarations and assumptions remain
explicit; no unmentioned arithmetic axioms are added.

`math_arithmetic_semantics.replay_semantics(source,compiled)` independently
checks normalized term typing, domain guards, scopes and cast closure. Its
`SourceAlignment` independently derives the normalized source from lexical
source-level definition substitution and binder alpha-renaming, without using
the producer's parser. It also reconstructs an expanded source using binder
names disjoint from user parameters and checks exact normalized roundtrip.
The public `math_check` route accepts an explicit semantic-replay request:

`{"certificate":{"schema":"MATH_ENGINE_QA01_SEMANTIC_CERT_V1","source":<original goal IR>,"compiled":<compiled IR>}}`

This is ONLY a semantic check. It deliberately returns mathematical
`UNRESOLVED`, never `PROVED`. A separately callable `inspect_ground_formula` provides
three-valued exact diagnostics for *finite closed* formulas only. An
unbounded quantified statement always receives `UNRESOLVED` under this
diagnostic. This diagnostic is not an admitted proof and does not influence
the public `PROVED/REFUTED` classifications.

## QA-01 certification and remaining boundaries

Source-level named-definition expansion is now independently reconstructed;
all declared definitions (even unused ones) are typed and checked. An
induction over accepted constructors, nested binders, and acyclic definition
expansion establishes the semantic-preservation argument. The detailed
certification and manually initiated adversarial evidence are in Research
`engine/certification/ME_QA01_INTERPRETED_SEMANTICS_CERTIFICATION_20261120.md`.
**QA-01 is CLOSED for the accepted typed language only.** QA-05 proof IR and
QA-02 complete Presburger / rational arithmetic decision procedures are
**not** implemented; no unrestricted nonlinear or NL theorem proof is claimed.
Source pins of original mathematical checkers, existing
N/R/H journal revision 19, and all historical proof authorities are preserved.
