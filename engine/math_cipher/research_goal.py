"""Proof-producing goals with exact rational and variational synthesis."""
from fractions import Fraction

from . import e06_discovery as discovery
from . import e06_replay as discovery_check
from . import linear_constraints
from . import polynomial_sign
from . import theorem_discovery
from . import integer_research
from . import variational_geometry as geometry

TASK = "MATH_ENGINE_RESEARCH_GOAL_V1"
CERT = "MATH_ENGINE_RESEARCH_CERT_V1"
RESULT = "MATH_ENGINE_RESEARCH_RESULT_V1"
FRONTIER = "MATH_ENGINE_RESEARCH_FRONTIER_V1"
SCOPE = "EXACT_RATIONAL_AND_DECLARED_FORMAL_JET_GOALS"
THEOREM_SCOPE = "EXACT_RATIONAL_FORMAL_JET_AND_CLASSICAL_FIRST_ORDER_GOALS"
INTEGER_SCOPE = integer_research.SCOPE
EXTENDED_INTEGER_SCOPE = integer_research.EXTENDED_SCOPE
POLYNOMIAL_INTEGER_SCOPE = integer_research.POLYNOMIAL_SCOPE
ALGEBRAIC_INTEGER_SCOPE = integer_research.ALGEBRAIC_SCOPE
INDUCTIVE_INTEGER_SCOPE = integer_research.INDUCTIVE_SCOPE
COMPACT_ATLAS_INTEGER_SCOPE = integer_research.COMPACT_ATLAS_SCOPE
SPARSE_ATLAS_INTEGER_SCOPE = integer_research.SPARSE_ATLAS_SCOPE
SPECIALIZED_FAMILY_INTEGER_SCOPE = integer_research.SPECIALIZED_FAMILY_SCOPE
FRACTION_SHIFT_INTEGER_SCOPE = integer_research.FRACTION_SHIFT_SCOPE
DIVISOR_BRIDGE_INTEGER_SCOPE = integer_research.DIVISOR_BRIDGE_SCOPE
PRIME_REDUCTION_INTEGER_SCOPE = integer_research.PRIME_REDUCTION_SCOPE
FIXED_SHELL_INTEGER_SCOPE = integer_research.FIXED_SHELL_SCOPE
PRATT_INTEGER_SCOPE = integer_research.PRATT_SCOPE
VALUATION_INTEGER_SCOPE = integer_research.VALUATION_SCOPE
EXACT_METHODS_INTEGER_SCOPE = integer_research.EXACT_METHODS_SCOPE
PRIME_CHANNEL_INTEGER_SCOPE = integer_research.PRIME_CHANNEL_SCOPE
TYPE_II_PAIR_INTEGER_SCOPE = integer_research.TYPE_II_PAIR_SCOPE
PRIME_PREFIX_INTEGER_SCOPE = integer_research.PRIME_PREFIX_SCOPE
TYPE_II_INVERSE_INTEGER_SCOPE = integer_research.TYPE_II_INVERSE_SCOPE
PLUS_ONE_FACTOR_INTEGER_SCOPE = integer_research.PLUS_ONE_FACTOR_SCOPE
PLUS_FOUR_FACTOR_INTEGER_SCOPE = integer_research.PLUS_FOUR_FACTOR_SCOPE


class OpenGoal(Exception):
    def __init__(self, goal, disposition, reason):
        self.goal, self.disposition, self.reason = goal, disposition, reason


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def fields(obj, *names):
    require(type(obj) is dict and set(obj) == set(names), "RESEARCH_FIELDS")


def rational(value):
    if type(value) is int:
        return Fraction(value)
    require(type(value) is list and len(value) == 2 and
            all(type(n) is int for n in value) and value[1] > 0, "RESEARCH_RATIONAL")
    return Fraction(*value)


def pair(value):
    return [value.numerator, value.denominator]


def same(left, right):
    return geometry.canon(left) == geometry.canon(right)


def linear_rows(goal):
    fields(goal, "relation", "variables", "matrix", "rhs")
    variables, matrix, rhs = (goal[k] for k in ("variables", "matrix", "rhs"))
    require(type(variables) is list and all(type(v) is str and v for v in variables)
            and len(set(variables)) == len(variables), "RESEARCH_VARIABLES")
    require(type(matrix) is list and type(rhs) is list and len(matrix) == len(rhs)
            and all(type(row) is list and len(row) == len(variables) for row in matrix),
            "RESEARCH_LINEAR_DIMENSIONS")
    return [[rational(a) for a in row] + [rational(b)] for row, b in zip(matrix, rhs)]


def row_step(rows, step):
    require(type(step) is list and len(step) == 4, "RESEARCH_ROW_STEP")
    kind, i, j, factor = step
    require(type(i) is int and type(j) is int and
            0 <= i < len(rows) and 0 <= j < len(rows), "RESEARCH_ROW_INDEX")
    factor = rational(factor)
    if kind == "swap":
        require(i != j and factor == 1, "RESEARCH_SWAP")
        rows[i], rows[j] = rows[j], rows[i]
    elif kind == "scale":
        require(i == j and factor != 0, "RESEARCH_SCALE")
        rows[i] = [factor * value for value in rows[i]]
    else:
        require(kind == "add" and i != j, "RESEARCH_ROW_ADDITION")
        rows[i] = [a + factor * b for a, b in zip(rows[i], rows[j])]


def linear_witness(goal):
    rows = linear_rows(goal)
    steps = []
    pivot_row = 0

    def apply(kind, i, j, factor):
        step = [kind, i, j, pair(Fraction(factor))]
        row_step(rows, step)
        steps.append(step)

    for col in range(len(goal["variables"])):
        pivot = next((i for i in range(pivot_row, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        if pivot != pivot_row:
            apply("swap", pivot_row, pivot, 1)
        if rows[pivot_row][col] != 1:
            apply("scale", pivot_row, pivot_row, 1 / rows[pivot_row][col])
        for i, row in enumerate(rows):
            if i != pivot_row and row[col]:
                apply("add", i, pivot_row, -row[col])
        pivot_row += 1
    return steps


def check_linear(goal, witness):
    rows = linear_rows(goal)
    require(type(witness) is list, "RESEARCH_LINEAR_WITNESS")
    for step in witness:
        row_step(rows, step)
    n = len(goal["variables"])
    pivots = {}
    previous = -1
    zero_row = False
    for i, row in enumerate(rows):
        pivot = next((j for j, a in enumerate(row[:n]) if a), None)
        if pivot is None:
            zero_row = True
            if row[n]:
                return {"status": "REFUTED", "dual": dual_witness(i, len(rows), witness),
                        "dual_rhs": pair(row[n])}
            continue
        require(not zero_row and pivot > previous and row[pivot] == 1 and
                all(other[pivot] == 0 for j, other in enumerate(rows) if i != j),
                "RESEARCH_LINEAR_NOT_REDUCED")
        pivots[pivot] = row
        previous = pivot
    free = [j for j in range(n) if j not in pivots]
    zero = Fraction(0)
    return {"status": "PROVED", "variables": goal["variables"],
            "particular": [pair(pivots[j][n] if j in pivots else zero) for j in range(n)],
            "nullspace": [[pair(-pivots[j][k] if j in pivots else Fraction(j == k))
                           for j in range(n)] for k in free]}


def dual_witness(index, size, steps):
    # Multiply the contradictory row selector by each elementary matrix.
    weights = [Fraction(i == index) for i in range(size)]
    for kind, i, j, factor in reversed(steps):
        if kind == "swap":
            weights[i], weights[j] = weights[j], weights[i]
        elif kind == "scale":
            weights[i] *= rational(factor)
        else:
            weights[j] += rational(factor) * weights[i]
    return list(map(pair, weights))


def formal_polynomial(poly):
    return {"terms": [{"powers": dict(mon), "coefficient": pair(value)}
                      for mon, value in sorted(poly.items())]}


def inverse_variation(goal, resolve):
    fields(goal, "relation", "variation", "basis", "target")
    variation, basis, target = (goal[k] for k in ("variation", "basis", "target"))
    require(type(variation) is dict and type(basis) is list, "RESEARCH_VARIATION")
    kind = variation.get("kind")
    if kind == "variation_1d":
        fields(variation, "kind", "derivatives", "fields", "multipliers")
        fields(target, "euler_lagrange", "multiplier_constraints")
    elif kind == "variation_nd":
        fields(variation, "kind", "derivatives_by_axis", "fields")
        fields(target, "euler_lagrange")
    else:
        raise OpenGoal(goal, "UNRESOLVED", "FORMAL_VARIATION_KIND")
    polynomials = [geometry.polynomial(p) for p in basis]

    def variation_of(poly):
        claim = resolve({"relation": "variation", "task": {**variation, "lagrangian": poly}})
        return {section: claim["claim"][section] for section in target}

    zero_output = variation_of({"terms": []})
    require(all(type(out) is dict and set(out) == set(zero_output[section])
                for section, out in target.items()), "RESEARCH_VARIATION_TARGET_FIELDS")

    def coefficients(output):
        return {(section, name, mon): value for section, polys in output.items()
                for name, poly in polys.items()
                for mon, value in geometry.polynomial(poly).items()}

    desired = coefficients(target)
    images = [coefficients(variation_of(poly)) for poly in basis]
    keys = sorted(set(desired).union(*images))
    zero = Fraction(0)
    system = {"relation": "linear_system", "variables": [f"c{i}" for i in range(len(basis))],
              "matrix": [[pair(image.get(key, zero)) for image in images] for key in keys],
              "rhs": [pair(desired.get(key, zero)) for key in keys]}
    solution = resolve(system)
    all_monomials = [mon for poly in polynomials for mon in poly] + [key[2] for key in keys]
    result = {"status": solution["status"], "coefficient_solution": solution,
              "nonzero_variables": sorted({v for mon in all_monomials for v, n in mon if n < 0})}
    if solution["status"] == "PROVED":
        def combine(vector):
            total = {}
            for coefficient, poly in zip(vector, polynomials):
                total = geometry.add(total, geometry.scale(poly, rational(coefficient)))
            return formal_polynomial(total)
        result["lagrangian"] = combine(solution["particular"])
        result["null_lagrangians"] = [combine(v) for v in solution["nullspace"]]
    else:
        result["coefficient_rows"] = [{"section": s, "field": f, "powers": dict(mon)}
                                      for s, f, mon in keys]
    return result


def polynomial_task(goal):
    fields(goal, "relation", "variables", "expression", "degree_bound")
    return {**{key: value for key, value in goal.items() if key != "relation"},
            "kind": "discover_polynomial_normal_form", "max_rounds": 40}


def variation_task(goal):
    fields(goal, "relation", "task")
    task = goal["task"]
    require(type(task) is dict, "RESEARCH_VARIATION_TASK")
    if task.get("kind") not in {"variation_1d", "variation_nd"}:
        raise OpenGoal(goal, "UNRESOLVED", "FORMAL_VARIATION_KIND")
    return task


def primitive_witness(goal):
    relation = goal["relation"]
    if relation in integer_research.SOLVERS:
        try:
            return integer_research.solve(goal)
        except integer_research.IntegerResearchResource as error:
            raise OpenGoal(goal, "RESOURCE_INCOMPLETE", str(error)) from error
        except integer_research.IntegerResearchError as error:
            if ((relation == "integer_polynomial_family" and
                 str(error) in {"INTEGER_FAMILY_EQUATION_NOT_IDENTITY",
                                "INTEGER_FAMILY_POSITIVITY_UNPROVED"}) or
                (relation in {"integer_residue_cover","integer_residue_branch",
                              "integer_residue_atlas","integer_residue_atlas_partial",
                              "integer_residue_atlas_compact"} and
                 str(error).startswith(("INTEGER_COVER_MISSING_RESIDUES",
                                        "INTEGER_COVER_NONIDENTITY_RESIDUE_",
                                        "INTEGER_COVER_POSITIVITY_UNPROVED_RESIDUE_",
                                        "INTEGER_COVER_NONINTEGER_WITNESS_RESIDUE_",
                                        "INTEGER_ATLAS_MISSING_RESIDUES"))) or
                (relation in {"integer_modular_obstruction",
                              "integer_universal_modular_counterexample"} and
                 str(error).startswith("INTEGER_MODULAR_RESIDUE_SURVIVES")) or
                (relation in {"integer_valuation_obstruction","integer_valuation_discovery"} and
                 str(error) == "INTEGER_VALUATION_NO_CERTIFICATE_IN_BOUND") or
                (relation == "unit_fraction_shift_branch" and
                 str(error)=="INTEGER_SHIFT_NO_TEMPLATE_WITNESS") or
                (relation == "unit_fraction_divisor_instance" and
                 str(error) in ("INTEGER_DIVISOR_INSTANCE_NONINTEGER_FIRST",
                                "INTEGER_DIVISOR_INSTANCE_FAILED_GATE")) or
                (relation == "unit_fraction_shell_obstruction" and
                 str(error) in ("INTEGER_SHELL_OBSTRUCTION_FIRST_NONINTEGER",
                                "INTEGER_SHELL_DIVISOR_RESIDUE_SURVIVES")) or
                (relation == "integer_dyadic_pocklington_discovery" and
                 str(error) in ("INTEGER_DYADIC_POCKLINGTON_NO_BASE_IN_BUDGET",
                                "INTEGER_DYADIC_POCKLINGTON_INSUFFICIENT_POWER")) or
                (relation == "unit_fraction_divisor_residue_search" and
                 str(error) in ("INTEGER_SHELL_OBSTRUCTION_FIRST_NONINTEGER",
                                "INTEGER_DIVISOR_SEARCH_NONUNIT_MODULUS"))):
                raise OpenGoal(goal, "UNRESOLVED", str(error)) from error
            raise
    if relation == "linear_system":
        return linear_witness(goal)
    if relation == "polynomial_sign":
        return polynomial_sign.factor_witness(goal)
    if relation == "variation":
        outcome = geometry.operate({"schema": geometry.TASK, "action": "submit", "task": variation_task(goal)})
    else:
        task = polynomial_task(goal)
        outcome = discovery.run({"schema": discovery.TASK, "action": "submit", "task": task}, learn=False)
    if "certificate" not in outcome:
        disposition = "RESOURCE_INCOMPLETE" if "BUDGET" in outcome.get("reason", "") else "UNRESOLVED"
        raise OpenGoal(goal, disposition, outcome.get("reason", outcome["disposition"]))
    return outcome["certificate"]


def check_node(goal, witness, resolve, logic=None):
    relation = goal["relation"]
    if relation == 'unit_fraction_fixed_rational_shell':
        return integer_research.fixed_rational_shell_check(goal,witness)
    if relation == 'integer_algebraic_cover':
        return integer_research.algebraic_cover_check(goal,witness)
    if relation == 'integer_polynomial_cover':
        return integer_research.polynomial_cover_check(goal,witness)
    if relation == 'integer_affine_cover':
        return integer_research.affine_cover_check(goal,witness)
    if relation in integer_research.SOLVERS:
        return integer_research.check(goal,witness)
    if relation == "theorem":
        return theorem_discovery.check(goal, witness, logic)
    if relation == "linear_constraints":
        return linear_constraints.check(goal, witness)
    if relation == "polynomial_sign":
        return polynomial_sign.check(goal, witness)
    if relation == "linear_system":
        return check_linear(goal, witness)
    if relation == "variation":
        require(same(variation_task(goal), witness["task"]) and
                geometry.replay(witness)["disposition"] == "CERTIFIED_VARIATIONAL_GEOMETRY_REPLAYED",
                "RESEARCH_VARIATION_PROOF")
        return {"status": "PROVED", "claim": witness["claim"]}
    if relation == "polynomial_normal_form":
        require(same(polynomial_task(goal), witness["task"]) and
                discovery_check.replay(witness)["disposition"] == "EXACT_E06_CERTIFICATE_VERIFIED",
                "RESEARCH_POLYNOMIAL_PROOF")
        result = witness["result"]
        return {"status": "PROVED" if result["status"] == "CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY"
                else "REFUTED", "claim": result}

    require(witness is None, "RESEARCH_UNEXPECTED_WITNESS")
    if relation == "inverse_variation":
        return inverse_variation(goal, resolve)
    if relation in {"all", "any"}:
        fields(goal, "relation", "goals")
        require(type(goal["goals"]) is list, "RESEARCH_GOAL_LIST")
        decisive = "PROVED" if relation == "any" else "REFUTED"
        outcomes, pending = [], None
        for index, child in enumerate(goal["goals"]):
            try:
                result = resolve(child)
            except OpenGoal as error:
                if pending is None or error.disposition == "RESOURCE_INCOMPLETE":
                    pending = error
                continue
            if result["status"] == decisive:
                return {"status": decisive, "branch": index, "result": result}
            outcomes.append(result)
        if pending:
            raise pending
        return {"status": "REFUTED" if relation == "any" else "PROVED", "results": outcomes}
    raise OpenGoal(goal, "UNRESOLVED", "NO_REGISTERED_RULE_FOR_GOAL")


PRIMITIVES = {"linear_system", "variation", "polynomial_normal_form", "polynomial_sign"} | set(integer_research.SOLVERS)


def goal_key(goal):
    require(type(goal) is dict and type(goal.get("relation")) is str, "RESEARCH_GOAL_SHAPE")
    return geometry.digest(goal)


def checked_nodes(nodes, logic=None):
    require(type(nodes) is list, "RESEARCH_PROOF_NODES")
    results = {}

    def resolve(child):
        key = goal_key(child)
        if key not in results:
            raise OpenGoal(child, "UNRESOLVED", "RESEARCH_MISSING_DEPENDENCY")
        return results[key]

    for node in nodes:
        fields(node, "goal", "witness")
        key = goal_key(node["goal"])
        require(key not in results, "RESEARCH_DUPLICATE_PROOF_NODE")
        results[key] = check_node(node["goal"], node["witness"], resolve, logic)
    return results


SEARCH_RELATIONS = ("theorem", "linear_constraints", "integer_affine_cover",
                    "integer_polynomial_cover", "integer_algebraic_cover",
                    "unit_fraction_fixed_rational_shell")


def search_goals(goal):
    relation = goal.get("relation") if type(goal) is dict else None
    if relation in SEARCH_RELATIONS:
        yield goal_key(goal), relation
    elif relation in ("all", "any") and type(goal.get("goals")) is list:
        for child in goal["goals"]:
            yield from search_goals(child)


def proof_scope(nodes):
    relations = {n["goal"]["relation"] for n in nodes}
    if 'unit_fraction_plus_one_factor' in relations:
        return PLUS_ONE_FACTOR_INTEGER_SCOPE
    if 'unit_fraction_plus_four_factor' in relations:
        return PLUS_FOUR_FACTOR_INTEGER_SCOPE
    if 'unit_fraction_prime_channels' in relations:
        return PRIME_CHANNEL_INTEGER_SCOPE
    if 'unit_fraction_type_ii_pair' in relations:
        return TYPE_II_PAIR_INTEGER_SCOPE
    if 'unit_fraction_prime_minimal_first' in relations:
        return PRIME_PREFIX_INTEGER_SCOPE
    if 'unit_fraction_type_ii_inverse' in relations:
        return TYPE_II_INVERSE_INTEGER_SCOPE
    if 'integer_exact_methods' in relations:
        return EXACT_METHODS_INTEGER_SCOPE
    if relations & {'integer_valuation_obstruction','integer_valuation_discovery'}:
        return VALUATION_INTEGER_SCOPE
    if relations & {'integer_prime_certificate','integer_certified_factorization',
                    'integer_dyadic_pocklington_discovery','integer_composite_certificate'}:
        return PRATT_INTEGER_SCOPE
    if 'unit_fraction_fixed_rational_shell' in relations:
        return FIXED_SHELL_INTEGER_SCOPE
    if relations & {'unit_fraction_divisor_bridge', 'unit_fraction_divisor_instance',
                    'unit_fraction_divisor_equivalence',
                    'unit_fraction_shell_obstruction',
                    'unit_fraction_divisor_residue_search'}:
        return DIVISOR_BRIDGE_INTEGER_SCOPE
    if 'integer_prime_scaling_reduction' in relations:
        return PRIME_REDUCTION_INTEGER_SCOPE
    if 'unit_fraction_shift_branch' in relations:
        return FRACTION_SHIFT_INTEGER_SCOPE
    if 'integer_residue_atlas_sparse_extend' in relations:
        return integer_research.SPARSE_ATLAS_SCOPE
    if 'integer_polynomial_family_specialization' in relations:
        return integer_research.SPECIALIZED_FAMILY_SCOPE
    if 'integer_residue_atlas_compact' in relations:
        return COMPACT_ATLAS_INTEGER_SCOPE
    if 'integer_inductive_witness' in relations:
        return INDUCTIVE_INTEGER_SCOPE
    if relations & {'integer_algebraic_cover','integer_universal_modular_counterexample',
                    'integer_scaling_transfer','integer_residue_atlas_partial'}:
        return ALGEBRAIC_INTEGER_SCOPE
    if relations & {'integer_polynomial_cover','integer_residue_branch',
                    'integer_residue_atlas'}:
        return POLYNOMIAL_INTEGER_SCOPE
    if relations & {'integer_residue_cover', 'integer_modular_obstruction', 'integer_affine_cover'}:
        # New scopes are monotone extensions, not replacements of legacy
        # certificate identity or its exact original proof authority.
        return EXTENDED_INTEGER_SCOPE
    if relations & (set(integer_research.SOLVERS) | {'integer_affine_cover'}):
        # A mixed proof retains the declared integer limitation. It does not
        # inherit unbounded integer-arithmetic completeness from FOL logic.
        return INTEGER_SCOPE
    return THEOREM_SCOPE if "theorem" in relations else SCOPE


def operate(task, logic=None):
    require(type(task) is dict and {"schema", "goal"} <= set(task) <=
            {"schema", "goal", "budget", "resume"} and task["schema"] == TASK, "RESEARCH_TASK")
    goal = task["goal"]
    root = goal_key(goal)
    budget = task.get("budget", 64)
    require(type(budget) is int and budget > 0, "RESEARCH_BUDGET")
    nodes = []
    searches, turn = {}, 0
    if "resume" in task:
        frontier = task["resume"]
        base_fields = {"schema", "root", "nodes"}
        require(type(frontier) is dict and set(frontier) in
                (base_fields, base_fields | {"theorem_searches", "turn"},
                 base_fields | {"searches", "turn"}), "RESEARCH_FRONTIER")
        require(frontier["schema"] == FRONTIER and frontier["root"] == root,
                "RESEARCH_RESUME_GOAL_MISMATCH")
        require(type(frontier["nodes"]) is list, "RESEARCH_PROOF_NODES")
        nodes = list(frontier["nodes"])
        if "turn" in frontier:
            saved = frontier.get("searches", frontier.get("theorem_searches"))
            require(type(saved) is dict and
                    type(frontier["turn"]) is int and frontier["turn"] >= 0, "RESEARCH_SEARCH_FRONTIER")
            searches, turn = dict(saved), frontier["turn"]
    try:
        results = checked_nodes(nodes, logic)
    except OpenGoal as error:
        raise ValueError("RESEARCH_INVALID_FRONTIER") from error
    remaining = budget
    search_relations = dict(search_goals(goal))
    queue = [key for key in search_relations if key not in results]
    if queue:
        offset = turn % len(queue)
        selected = set((queue[offset:] + queue[:offset])[:budget])
        quantum = max(1, budget // len(selected))
        turn = (offset + len(selected)) % len(queue)
    else:
        selected, quantum = set(), 1
    attempted = set()

    def known(current):
        key = goal_key(current)
        if key not in results:
            raise OpenGoal(current, "UNRESOLVED", "RESEARCH_MISSING_DEPENDENCY")
        return results[key]

    def resolve(current):
        nonlocal remaining
        key = goal_key(current)
        if key in results:
            return results[key]
        if remaining <= 0:
            raise OpenGoal(current, "RESOURCE_INCOMPLETE", "RESEARCH_STEP_BUDGET")
        relation = current["relation"]
        if relation in SEARCH_RELATIONS:
            if key not in selected or key in attempted:
                raise OpenGoal(current, "RESOURCE_INCOMPLETE", "RESEARCH_SEARCH_QUEUED")
            attempted.add(key)
            limit = min(quantum, remaining)
            if relation == "theorem":
                witness, frontier, work, saturated = theorem_discovery.search(current, logic, searches.get(key), limit)
            elif relation == "linear_constraints":
                witness, frontier, work = linear_constraints.search(current, searches.get(key), limit)
                saturated = False
            elif relation == "unit_fraction_fixed_rational_shell":
                witness, frontier, work, saturated = integer_research.fixed_rational_shell_search(
                    current, searches.get(key), limit)
            elif relation == "integer_algebraic_cover":
                witness, frontier, work, saturated = integer_research.algebraic_cover_search(
                    current, searches.get(key), limit)
            elif relation == "integer_polynomial_cover":
                witness, frontier, work, saturated = integer_research.polynomial_cover_search(
                    current, searches.get(key), limit)
            else:
                witness, frontier, work, saturated = integer_research.affine_cover_search(
                    current, searches.get(key), limit)
            remaining -= work
            if witness is None:
                searches[key] = frontier
                if saturated:
                    reason = ('INTEGER_FIXED_RATIONAL_FIRST_DENOMINATOR_CAP' if relation == 'unit_fraction_fixed_rational_shell'
                              else 'INTEGER_AFFINE_TEMPLATE_EXHAUSTED' if relation == 'integer_affine_cover'
                              else 'INTEGER_ALGEBRAIC_TEMPLATE_EXHAUSTED'
                              if relation == 'integer_algebraic_cover'
                              else 'INTEGER_POLYNOMIAL_TEMPLATE_EXHAUSTED'
                              if relation == 'integer_polynomial_cover'
                              else 'THEOREM_SEARCH_SATURATED')
                    raise OpenGoal(current, "UNRESOLVED", reason)
                reason = ({'theorem':'THEOREM_SEARCH_FRONTIER',
                           'linear_constraints':'LINEAR_CONSTRAINT_SEARCH_FRONTIER',
                           'integer_affine_cover':'INTEGER_AFFINE_SEARCH_FRONTIER',
                           'integer_polynomial_cover':'INTEGER_POLYNOMIAL_SEARCH_FRONTIER',
                           'integer_algebraic_cover':'INTEGER_ALGEBRAIC_SEARCH_FRONTIER',
                           'unit_fraction_fixed_rational_shell':'INTEGER_FIXED_RATIONAL_SHELL_FRONTIER'}[relation])
                raise OpenGoal(current, "RESOURCE_INCOMPLETE", reason)
            searches.pop(key, None)
            result = check_node(current, witness, resolve, logic)
        elif current["relation"] in ("all", "any"):
            witness = None
            try:
                result = check_node(current, witness, known, logic)
            except OpenGoal:
                result = check_node(current, witness, resolve, logic)
            if remaining <= 0:
                raise OpenGoal(current, "RESOURCE_INCOMPLETE", "RESEARCH_STEP_BUDGET")
            remaining -= 1
        else:
            witness = primitive_witness(current) if current["relation"] in PRIMITIVES else None
            result = check_node(current, witness, resolve, logic)
            if remaining <= 0:
                raise OpenGoal(current, "RESOURCE_INCOMPLETE", "RESEARCH_STEP_BUDGET")
            remaining -= 1
        nodes.append({"goal": current, "witness": witness})
        results[key] = result
        return result

    try:
        result = resolve(goal)
    except OpenGoal as error:
        frontier = {"schema": FRONTIER, "root": root, "nodes": nodes}
        if queue or searches:
            name = "searches" if any(x != 'theorem' for x in search_relations.values()) else "theorem_searches"
            frontier.update({name: searches, "turn": turn})
        return {"schema": RESULT, "disposition": error.disposition, "reason": error.reason,
                "obligation": error.goal, "no_mathematical_conclusion": True,
                "frontier": frontier}
    certificate = {"schema": CERT, "scope": proof_scope(nodes), "goal": goal, "nodes": nodes, "result": result}
    certificate["sha256"] = geometry.digest(certificate)
    return {"schema": RESULT, "disposition": "CERTIFIED_RESEARCH_GOAL", "result": result,
            "certificate": certificate}


def replay(certificate, logic=None):
    try:
        fields(certificate, "schema", "scope", "goal", "nodes", "result", "sha256")
        require(certificate["schema"] == CERT and certificate["scope"] in (
            SCOPE, THEOREM_SCOPE, INTEGER_SCOPE, EXTENDED_INTEGER_SCOPE,
            POLYNOMIAL_INTEGER_SCOPE, ALGEBRAIC_INTEGER_SCOPE, INDUCTIVE_INTEGER_SCOPE,
            COMPACT_ATLAS_INTEGER_SCOPE,
            SPARSE_ATLAS_INTEGER_SCOPE,
            SPECIALIZED_FAMILY_INTEGER_SCOPE,
            FRACTION_SHIFT_INTEGER_SCOPE,
            DIVISOR_BRIDGE_INTEGER_SCOPE,
            PRIME_REDUCTION_INTEGER_SCOPE,
            FIXED_SHELL_INTEGER_SCOPE,
            PRATT_INTEGER_SCOPE,
            VALUATION_INTEGER_SCOPE,
            EXACT_METHODS_INTEGER_SCOPE,
            PRIME_CHANNEL_INTEGER_SCOPE,
            TYPE_II_PAIR_INTEGER_SCOPE,
            PRIME_PREFIX_INTEGER_SCOPE,
            TYPE_II_INVERSE_INTEGER_SCOPE,
            PLUS_ONE_FACTOR_INTEGER_SCOPE,
            PLUS_FOUR_FACTOR_INTEGER_SCOPE,
            *integer_research.LEGACY_SCOPES),
                "RESEARCH_PROOF_SCHEMA")
        require(certificate["sha256"] == geometry.digest(
            {k: v for k, v in certificate.items() if k != "sha256"}), "RESEARCH_PROOF_DIGEST")
        results = checked_nodes(certificate["nodes"], logic)
        original_scope = certificate["scope"]
        current_scope = proof_scope(certificate["nodes"])
        legacy_integer = (original_scope in integer_research.LEGACY_SCOPES and
                          current_scope == INTEGER_SCOPE)
        require(original_scope == current_scope or legacy_integer, "RESEARCH_PROOF_SCOPE")
        result = results[goal_key(certificate["goal"])]
        require(same(result, certificate["result"]), "RESEARCH_RESULT_MISMATCH")
        return {"disposition": "CERTIFIED_RESEARCH_GOAL_REPLAYED", "result": result,
                "proof_sha256": certificate["sha256"]}
    except (ValueError, TypeError, KeyError, IndexError, OverflowError, RecursionError,
            integer_research.IntegerResearchResource, OpenGoal) as error:
        return {"disposition": "FAIL_CLOSED", "reason": str(error)[:160],
                "no_mathematical_conclusion": True}
