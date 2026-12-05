# ME-QA-02a — interpreted integer/natural Presburger proof certificates

Native MCP **1.10.6**, using `math_goal` with:

`{"proof_dag":{"schema":"MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1","source":<MATH_ENGINE_GOAL_IR_V1>}}`

Accepted successful goal returns a `MATH_ENGINE_QA02A_PRESBURGER_ELIMINATION_CERT_V1` certificate and an independently replayed native disposition. Use `math_check` with `{"certificate":<certificate>}` to replay the complete arithmetic elimination separately. Neither a solver status nor a hash is mathematical proof authority.

## Declared theory and exact meaning

First-order classical Presburger arithmetic over interpreted `integer`, `natural` and `positive_integer`, with exact integer literals; addition, subtraction where typed, unary negatives, constant scalar multiplication, ordering/equality, fixed-positive-modulus congruences, constant-divisor divisibility, Boolean connectives, explicitly scoped and arbitrarily alternating quantifiers. Proper N/N+ nonnegative/positive guards are inserted into quantification and checked. Finite-member domains are preserved as disjunctions of equality guards. Remainder-valued `mod` terms over integer/natural sorts use fresh **existentially unique** bounded residues `0<=r<m` and `t≡r (mod m)`; this includes negative integer inputs. Explicit permitted casts between integral sorts preserve values. Named hypotheses are interpreted as premises, not theorems. Only closed claims without free symbolic parameters are classified `PROVED`/`REFUTED`; a parameterized formula produces an exact quantifier-free residual and stays `UNRESOLVED`.

This is NOT a complete solver for nonlinear integer multiplication, variable divisors, uninterpreted functions/predicates, rational quantifiers, or arbitrary symbolic free parameters. Such inputs remain precise open obligations. Erdős–Straus DUD-63 and the full Math Engine F goal remain OPEN. No Lean kernel check was executed.

## Mathematical soundness and completeness of the declared elimination rule

1. Induction on the well-typed term grammar maps every accepted term to the exact affine integer form `c + sum_i a_i*x_i`. Strict integer inequalities are reduced to weak integer inequalities with an exact ±1 offset. Equalities are two weak inequalities; complement of `t<=0` is `-t+1<=0`. Congruences are divisibility by a fixed positive modulus. Boolean normalization is finite classical disjunctive normal form; every branch means the conjunction of its literals.
2. For each conjunction and eliminated integer `x`, all variable-dependent divisibility atoms have period `m/gcd(m,a)` in `x`. Set `D` equal to their least common multiple. Choosing each of the `D` residue classes `x≡r (mod D)` is a complete disjoint cover; every modular literal then depends only on outer variables.
3. Let `A` be the LCM of the nonzero integer coefficients of `x` in linear inequality literals; set `y=A*x`. Multiplying each inequality by the positive integer `A/|a|` gives an exact lower bound `L_i<=y` or upper bound `y<=U_j`, with every `L_i,U_j` an affine integer expression in remaining variables. The chosen residue `x≡r (mod D)` is exactly `y≡A*r (mod M)` for `M=A*D` **together with** `y` of the form `A*x` (which the residue condition enforces); there is no rational relaxation.
4. With no lower bound or no upper bound, a matching integer residue exists because `Z` is unbounded on both sides. With both, select a lower bound `L` that is maximal; at least one is maximal. Partition the integer value `L` into all residues `s` modulo `M`. The least matching `y>=L` is exactly `L+((A*r-s) mod M)`. A solution exists **if and only if** that value is at most every upper bound. The checker verifies the disjunction over every choice of maximal lower and every residue `s`, including all order and congruence side conditions. No finite sampling is substituted for universal domain coverage.
5. Existential elimination distributes over finite DNF. `forall x φ` is equivalent to `not exists x not φ` with the same domain guard and explicit sort restriction. Each quantifier elimination strictly reduces the number of original or introduced quantifiers and yields a quantifier-free Presburger formula; finite modulus and coefficient integers imply all residue partitions are finite. Hence the mathematical algorithm is terminating, sound, and complete for each finite formula in this declared language, though its runtime and certificate growth may be enormous.
6. `math_presburger_qe_checker.py` **does not import** the producer. It independently recompiles/replays source semantics, reconstructs each literal and complete integer residue/bound elimination, matches every `before/projected/after` trace, and determines the final disposition from the exact closed quantifier-free result. It pins its own source hash. Altered arithmetic values or incomplete coverage fail closed.

## Execution boundaries

The implementation has no artificial fixed search-branch, coefficient-bit or certificate-byte limits. It uses effective system/cgroup RAM monitoring with the existing process headroom; genuine RAM or stack exhaustion must return `RESOURCE_DEFERRED`, not `REFUTED`. Ordinary Python recursion and finite physical compute resources prevent claims of limitless operational throughput. No unattended test runner or background search is installed. Local execution and mathematical completeness are separate claims.

## Still open

QA02a full end-to-end graduation across all IR constructs is OPEN beyond the precise declared Presburger theory; QA02b local rational completeness scope remains as previously documented; QA02 parent, QA03–QA08, overarching ME-DUD-QA, full production regression and external Lean kernel remain OPEN. Native shared N/R/H journal revision 19 remains unchanged. Independently replayable evidence is in Research `engine/certification/ME_QA02A/`, with the certification argument in `engine/certification/ME_QA02A_PRESBURGER_CERTIFICATION_20261120.md`.
