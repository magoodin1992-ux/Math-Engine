# LLM Mathematical Research Guide — Math Engine v2.1

> **Read this entire manual before conducting mathematical research with Math Engine v2.1.**
> It tells you how to select the right exact capability, how to avoid hallucinated certainty (`ECHR = 0.0%`), how to run the Move-37 countermodel-first loop, how to compose cross-theory Proof DAGs, and how to read every certificate and epistemic disposition accurately.

---

## 1. The Epistemic Contract (Non-Negotiable Rules for LLMs)

When you use Math Engine v2.1 in research, **you are the proposer; the engine's zero-import `v0` checker is the mathematical authority.**

| Engine Field (`mathematical_disposition`) | What You MAY Claim | What You MUST NEVER Claim |
|---|---|---|
| `PROVED` + `proof_authority.replay_accepted == true` | The exact statement in `certificate.claim` is mathematically proved under `replay.scope`. | Never generalize beyond `claim`'s exact domain/bounds (e.g., `[0, 1]` does not prove `[0, ∞)`). |
| `REFUTED` + `proof_authority.replay_accepted == true` | The conjecture is mathematically **false**, witnessed by `certificate.witness`. | Never ignore or override a certified countermodel. |
| `UNRESOLVED` / `OPEN` (e.g. `OPEN_NO_COUNTERMODEL_IN_BOX`, Motzkin SOS) | The solver did not settle the claim within its fragment or finite box. State clearly: **open / unproved**. | **NEVER** upgrade `UNRESOLVED` or "no countermodel found" to `PROVED`. |
| `RESOURCE_DEFERRED` | Memory/step budget was hit before completion. Narrow scope, increase budget, or decompose into lemmas. | Never treat deferral as refutation or proof. |
| `SOURCE_UNTRUSTED` / `FAIL_CLOSED` | Input was malformed, tampered, or failed independent checker replay. | Never cite a failed or unverified computation. |

**Rule of Thumb:** If `proof_authority.replay_accepted` is not `true`, you do **not** have a verified proof.

---

## 2. The Move-37 Mathematical Research Workflow

Do **not** blindly attempt to prove a conjecture on turn 1. Follow this 5-stage loop:

```text
  Stage 1: Formalize       -> Express the conjecture with explicit sorts (Z, Q, R, Z/mZ, M_2(Z), graphs, polys).
  Stage 2: Countermodel    -> Run `math_countermodel_hunt` (or CAD/Presburger) FIRST to try to break it!
                              If REFUTED -> inspect the witness, refine hypotheses, repeat.
  Stage 3: Exact Compute   -> Probe structure with Sturm roots, LLL integer relations, recurrences/GF,
                              spectral graph invariants, or high-precision dyadic balls.
  Stage 4: Certify Lemmas  -> Prove each sub-claim in its exact native pillar (SOS, CAD, Presburger,
                              Ideal Membership, Taylor Models, IBP, QSim, or a custom Extension).
  Stage 5: Compose & Audit -> Stitch cross-theory lemmas via Pillar C Proof DAG (`math_compose_dag`),
                              independently replay via `math_verify`, and optionally discharge to Lean 4.
```

---

## 3. Capability Selection Decision Tree

Use `math_ask` (DSL) for fast 1-line queries, and `math_solve` (typed JSON) for full structural control.

| Research Question | Best Tool / Schema | Fast DSL Example (`math_ask`) |
|---|---|---|
| Is a real polynomial inequality $\forall x, y \in \mathbb{R}, P(x,y) \ge 0$ true? | SOS (`MATH_ENGINE_PILLAR_A_SOS_TASK_V1`) or CAD (`MATH_ENGINE_PILLAR_A_CAD_TASK_V1`) | `sos: 2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4 >= 0` |
| Is a semialgebraic system $\{g_i(x) \ge 0\}$ empty? | Positivstellensatz refutation (`MATH_ENGINE_PILLAR_A_SOS_TASK_V1`) | `refute_sos: 1 - x^2 - y^2 >= 0 & x + y - 2 >= 0` |
| Quantified real algebra ($\forall/\exists$ over $\mathbb{R}$, nonlinear) | Certified 1D/2D Collins CAD (`MATH_ENGINE_PILLAR_A_CAD_TASK_V1`) | `forall x in R: exists y in R: y^2 = x^2 + 1` |
| Quantified linear integer arithmetic ($\forall/\exists$, divisibility over $\mathbb{Z}$) | $O(\text{witness})$ Presburger (`MATH_ENGINE_PRESBURGER_WITNESS_TASK_V1`) | `exists x, y in Z: 6 \| (4*x + 6*y - 7)` |
| Ideal membership $f \in \langle g_1, \dots, g_k \rangle$ over $\mathbb{Q}[x_1,\dots,x_n]$ | Pillar A Poly Syzygy (`MATH_ENGINE_POLY_SYZYGY_TASK_V1`) | `ideal_member y^3 - z^2 in <x^2 - y, x^3 - z>` |
| Isolate all real roots of univariate $p(x) \in \mathbb{Q}[x]$ to exact rational width | Sturm Root Isolation (`MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1`) | `sturm: x^3 - 2 = 0 tol 1/1000000` |
| Short lattice vectors or exact integer relations among rationals | Rational LLL (`MATH_ENGINE_LATTICE_LLL_TASK_V1`) | `lll: [[1,1,1],[-1,0,2],[3,5,6]]` |
| Exact $n$-th term $a_n$ & rational generating function $P(x)/Q(x)$ | Recurrence & GF (`MATH_ENGINE_RECURRENCE_GF_TASK_V1`) | `recurrence: coeffs [1,1] init [0,1] n 100` |
| Graph charpoly, spanning trees, bipartiteness, odd cycles, max-flow = min-cut | Spectral Graph (`MATH_ENGINE_SPECTRAL_GRAPH_TASK_V1`) | `graph_trees: [[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]]` |
| Does my algebraic conjecture over $\mathbb{Z}, \mathbb{Q}, \mathbb{Z}/m\mathbb{Z}, M_2(\mathbb{Z})$ have a counterexample? | Move-37 Hunter (`MATH_ENGINE_COUNTERMODEL_HUNT_TASK_V1` / `math_countermodel_hunt`) | *(use typed JSON or MCP tool `math_countermodel_hunt`)* |
| Rigorous definite integral $\int_a^b f(t)\,dt$ with exact error enclosure | Taylor Models (`MATH_ENGINE_TAYLOR_MODEL_TASK_V1`) | `integrate 1/(1 + t^2) on [0, 1] prec 128 deg 16 pieces 8` |
| Rigorous nonlinear ODE IVP enclosure $y' = f(t,y), y(t_0)=y_0$ | Taylor Models (`MATH_ENGINE_TAYLOR_MODEL_TASK_V1`) | `ode y' = t + y^2, y(0) = 0 on [0, 1]` |
| Arbitrary-precision $\exp(x)$ or 4-loop Feynman banana period $\Pi_n(t)$ | Pillar B Dyadic Balls (`MATH_ENGINE_DYADIC_BALL_TASK_V1`) | `banana_period(5, 1/30) prec 256` |
| Feynman IBP / Baikov D-module syzygies over $\mathbb{Q}(D, \text{kinematics})$ | Laporta/Baikov (`MATH_ENGINE_LAPORTA_BAIKOV_TASK_V1`) | *(typed JSON)* |
| Exact symbolic Pauli algebra, Dynamical Lie Algebras, 50–100+ qubit Trotter bounds | `math_qsim` (`MATH_ENGINE_QSIM_*_TASK_V1`) | *(typed JSON)* |
| Legendre/Jacobi symbols, quadratic reciprocity, modular square roots | Reference Extension (`MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_TASK_V1`) | *(typed JSON)* |
| Stitch lemmas across $\mathbb{Z}, \mathbb{Q}, \mathbb{R}$, Balls, Taylor, PF operators | Pillar C Proof DAG (`MATH_ENGINE_V2_PROOF_DAG_TASK_V1` / `math_compose_dag`) | *(typed JSON)* |

Use `math_capabilities` (or `python engine/math_engine.py capabilities --search <keyword>`) to discover all 64+ registered schemas, and `math_describe_capability` to get exact field templates.

---

## 4. Exact JSON Templates for Core Research Operations

### A. Exact Rational Encoding Convention
Everywhere a rational number $p/q \in \mathbb{Q}$ is expected:
- Pass `[p, q]` with integer `p` and strictly positive integer `q > 0` (e.g. `[-2, 1]` for `-2`, `[1, 30]` for `1/30`).
- Most v2.1 schemas also accept bare JSON integers `k` as shorthand for `[k, 1]`.
- **NEVER** pass floating-point numbers (`0.5`, `1e-6`). Checkers reject floats fail-closed!

### B. Sturm Real-Root Isolation (`MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1`)
```json
{
  "schema": "MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1",
  "poly": [[-2, 1], [0, 1], [0, 1], [1, 1]],
  "max_width": [1, 1000000]
}
```
- `poly` is in **ascending degree order**: `[c_0, c_1, ..., c_d]` represents $\sum_{k=0}^d c_k x^k$.
- Optional `"interval": [[a_num, a_den], [b_num, b_den]]`; if omitted, exact Cauchy root bound is computed automatically.

### C. Exact Rational LLL & Integer Relation Discovery (`MATH_ENGINE_LATTICE_LLL_TASK_V1`)
**Lattice Reduction (`op = "lll_reduce"`):**
```json
{
  "schema": "MATH_ENGINE_LATTICE_LLL_TASK_V1",
  "op": "lll_reduce",
  "basis": [[1, 1, 1], [-1, 0, 2], [3, 5, 6]],
  "delta": [3, 4]
}
```
**Integer Relation Discovery (`op = "integer_relation"`):**
```json
{
  "schema": "MATH_ENGINE_LATTICE_LLL_TASK_V1",
  "op": "integer_relation",
  "values": [[3, 7], [5, 14], [11, 14]]
}
```
Returns a certified nonzero integer vector $c \in \mathbb{Z}^n$ such that $\sum_i c_i v_i = 0$ exactly.

### D. Linear Recurrence & Rational Generating Function (`MATH_ENGINE_RECURRENCE_GF_TASK_V1`)
Computes $a_n$ in $O(k^3 \log n)$ via companion-matrix binary squaring AND proves $A(x) = P(x)/Q(x)$:
```json
{
  "schema": "MATH_ENGINE_RECURRENCE_GF_TASK_V1",
  "coeffs": [1, 1],
  "initial": [0, 1],
  "target_n": 100
}
```
Here `coeffs = [c_1, ..., c_k]` means $a_m = \sum_{j=1}^k c_j a_{m-j}$ with initial values $[a_0, \dots, a_{k-1}]$.

### E. Spectral Graph, Spanning Trees, Bipartiteness & Max-Flow (`MATH_ENGINE_SPECTRAL_GRAPH_TASK_V1`)
- `op = "charpoly_and_trees"`: exact Faddeev-LeVerrier characteristic polynomial (ascending degree, verified by Cayley-Hamilton $p_A(A)=0$) + Kirchhoff Matrix-Tree spanning-tree count.
- `op = "bipartite_certificate"`: 2-coloring (`PROVED`) OR explicit simple odd cycle (`REFUTED`).
- `op = "max_flow_min_cut"`: exact rational feasible flow + $s$-$t$ cut $S$ proving $\text{val}(f) = \text{cap}(S, \bar{S})$.
```json
{
  "schema": "MATH_ENGINE_SPECTRAL_GRAPH_TASK_V1",
  "op": "max_flow_min_cut",
  "n_vertices": 6,
  "source": 0,
  "sink": 5,
  "capacities": [
    [0, 1, 16], [0, 2, 13], [1, 2, 10], [1, 3, 12],
    [2, 1, 4], [2, 4, 14], [3, 2, 9], [3, 5, 20],
    [4, 3, 7], [4, 5, 4]
  ]
}
```

### F. Move-37 Countermodel Hunter (`MATH_ENGINE_COUNTERMODEL_HUNT_TASK_V1`)
Supported domains: `"Z"`, `"Q"`, `"Z_mod_m"` (requires `"modulus": m`), `"matrix_2x2_Z"`.
- Term AST ops: `{"op": "var", "name": "A"}`, `{"op": "const", "value": ...}`, `add`, `sub`, `mul` (with `"left"` & `"right"`), `neg` (`"arg"`), `pow` (`"base"`, `"exp"`), `det`/`trace` (for `matrix_2x2_Z`).
- Predicate AST ops: `eq`, `ne`, `lt`, `le`, `gt`, `ge` (with `"left"` & `"right"`), `and`, `or` (with `"args": [...]`), `not` (`"arg"`), `divides` (`"divisor"`, `"dividend"`).
```json
{
  "schema": "MATH_ENGINE_COUNTERMODEL_HUNT_TASK_V1",
  "domain": "matrix_2x2_Z",
  "variables": ["A", "B"],
  "premises": [],
  "conclusion": {
    "op": "eq",
    "left": {"op": "mul", "left": {"op": "var", "name": "A"}, "right": {"op": "var", "name": "B"}},
    "right": {"op": "mul", "left": {"op": "var", "name": "B"}, "right": {"op": "var", "name": "A"}}
  },
  "search_bound": 1,
  "max_candidates": 2000
}
```

### G. Pillar C Cross-Theory Proof DAG (`MATH_ENGINE_V2_PROOF_DAG_TASK_V1`)
Stitch independent certificates together with zero silent coercions:
- Leaf rules: `LEAF_QA02A_PRESBURGER`, `LEAF_QA02B_RATIONAL`, `LEAF_PILLAR_A_POLY`, `LEAF_PILLAR_B_BALL`, `LEAF_PILLAR_B_TAYLOR`.
- Bridge rules: `EMBED_Z_TO_Q_ORDER`, `EMBED_Q_TO_R_ORDER`, `PF_TO_PERIOD_BIND`, `BALL_TO_REAL_INEQ`, `CONJUNCTION`.
- Every node must be reachable from `root` (orphan nodes are rejected fail-closed!).

---

## 5. Independent Verification & Tamper Discipline

Whenever you receive or serialize a proof certificate (from another agent, a file, or your own earlier step), **always verify it through `math_verify`** (or `python engine/math_engine.py check < cert.json`). Never inspect a certificate visually and assume it is valid.

---

## 6. When You Need a New Operation That Doesn't Exist Yet

Do **not** fall back to unverified Python scripts or floating-point approximations! Instead, read **[LLM_EXTENSION_DEVELOPMENT_GUIDE.md](LLM_EXTENSION_DEVELOPMENT_GUIDE.md)** and build a permanent, AST-isolated, tamper-tested extension under `extensions/<your_op>/` so every future research session inherits your exact capability with full `v0` certification.
