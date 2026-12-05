"""Resumable, proof-producing classical first-order resolution."""
from bisect import bisect_left
from collections import defaultdict, deque
from heapq import heapify, heappop, heappush
from itertools import product
from math import prod

from . import e04_models
from .variational_geometry import digest, keys, need

SCOPE = "CLASSICAL_MANY_SORTED_FIRST_ORDER_WITH_IDENTITY"


def variables(term):
    if term[0] == "var":
        yield term
    else:
        for arg in term[2]:
            yield from variables(arg)


def substitute(term, bindings):
    if term[0] == "var":
        value = bindings.get(term)
        return term if value is None else substitute(value, bindings)
    return (term[0], term[1], tuple(substitute(t, bindings) for t in term[2]), term[3])


def rename(term, variable):
    if term[0] == "var":
        return variable(term)
    return (term[0], term[1], tuple(rename(t, variable) for t in term[2]), term[3])


def negate(literal):
    sign, symbol, args = literal
    return not sign, symbol, args


def clause(literals):
    """Remove duplicates and rename universally bound clause variables."""
    members = set(literals)
    if any(negate(lit) in members for lit in members):
        return None
    numbering = {}

    def variable(t):
        return "var", numbering.setdefault(t, len(numbering)), t[-1]

    return tuple(sorted((sign, symbol, tuple(rename(t, variable) for t in args))
                        for sign, symbol, args in sorted(members)))


def join(op, left, right):
    if type(left) is bool:
        return right if left == (op == "and") else left
    if type(right) is bool:
        return left if right == (op == "and") else right
    return op, left, right


class Clausifier:
    def __init__(self, signature):
        self.signature = signature
        self.clauses = {}
        self.functions = {("declared", name): decl for name, decl in sorted(signature.functions.items())}
        self.definitions = {}
        self.serial = 0
        self.equality_used = False

    def fresh(self):
        self.serial += 1
        return self.serial

    def add(self, *literals):
        normalized = clause(literals)
        if normalized is not None:
            self.clauses[normalized] = None

    def term(self, term, env):
        if term[0] == "var":
            return env[term]
        if term[0] == "const":
            return "fun", ("constant", term[1]), (), term[-1]
        return "fun", ("declared", term[1]), tuple(self.term(t, env) for t in term[2]), term[-1]

    def matrix(self, form, positive, env, universal):
        op = form[0]
        if op in {"top", "bot"}:
            return (op == "top") == positive
        if op == "not":
            return self.matrix(form[1], not positive, env, universal)
        if op in {"and", "or", "imp"}:
            connective = "and" if (op == "and") == positive else "or"
            left = self.matrix(form[1], positive != (op == "imp"), env, universal)
            right = self.matrix(form[2], positive, env, universal)
            return join(connective, left, right)
        if op in {"forall", "exists"}:
            var = form[1]
            if (op == "forall") == positive:
                name = ("var", self.fresh(), var[-1])
                return self.matrix(form[2], positive, {**env, var: name}, universal + (name,))
            symbol = ("skolem", self.fresh())
            self.functions[symbol] = tuple(t[-1] for t in universal), var[-1]
            witness = ("fun", symbol, universal, var[-1])
            return self.matrix(form[2], positive, {**env, var: witness}, universal)
        if op == "eq":
            self.equality_used = True
            return positive, ("identity", form[1][-1]), tuple(self.term(t, env) for t in form[1:])
        return positive, ("predicate", form[1]), tuple(self.term(t, env) for t in form[2])

    def disjuncts(self, node):
        if node[0] == "or":
            yield from self.disjuncts(node[1])
            yield from self.disjuncts(node[2])
        elif node[0] == "and":
            if node not in self.definitions:
                args = tuple(sorted(set(self.matrix_variables(node))))
                name = (True, ("definition", self.fresh()), args)
                self.definitions[node] = name
                self.assert_matrix(("or", negate(name), node[1]))
                self.assert_matrix(("or", negate(name), node[2]))
            yield self.definitions[node]
        else:
            yield node

    def matrix_variables(self, node):
        if type(node[0]) is bool:
            for term in node[2]:
                yield from variables(term)
        else:
            for child in node[1:]:
                yield from self.matrix_variables(child)

    def assert_matrix(self, node):
        if node is False:
            self.add()
        elif node is True:
            return
        elif node[0] == "and":
            self.assert_matrix(node[1])
            self.assert_matrix(node[2])
        else:
            self.add(*self.disjuncts(node))

    def equality_axioms(self):
        def eq(sign, a, b):
            return sign, ("identity", a[-1]), (a, b)

        for sort in sorted(self.signature.sorts):
            x, y, z = (("var", i, sort) for i in range(3))
            self.add(eq(True, x, x))
            self.add(eq(False, x, y), eq(True, y, x))
            self.add(eq(False, x, y), eq(False, y, z), eq(True, x, z))

        def arguments(sorts):
            xs = tuple(("var", i, s) for i, s in enumerate(sorts))
            ys = tuple(("var", i + len(sorts), s) for i, s in enumerate(sorts))
            return xs, ys, [eq(False, x, y) for x, y in zip(xs, ys)]

        for symbol, (sorts, result) in self.functions.items():
            if sorts:
                xs, ys, conditions = arguments(sorts)
                self.add(*conditions, eq(True, ("fun", symbol, xs, result), ("fun", symbol, ys, result)))
        for name, sorts in sorted(self.signature.predicates.items()):
            if sorts:
                xs, ys, conditions = arguments(sorts)
                symbol = ("predicate", name)
                self.add(*conditions, (False, symbol, xs), (True, symbol, ys))

    def compile(self, premises, statement):
        for premise in premises.values():
            self.assert_matrix(self.matrix(premise, True, {}, ()))
        self.assert_matrix(self.matrix(statement, False, {}, ()))
        if self.equality_used:
            self.equality_axioms()
        return list(self.clauses)


def model_formula(formula):
    """E04's finite evaluator keys binders by name. Give each a distinct name."""
    serial = 0

    def term(t, env):
        if t[0] == "var":
            return env[t]
        if t[0] == "fun":
            return t[0], t[1], tuple(term(a, env) for a in t[2]), t[3]
        return t

    def visit(f, env):
        nonlocal serial
        op = f[0]
        if op in {"forall", "exists"}:
            serial += 1
            var = ("var", f"b{serial}", f[1][-1])
            return op, var, visit(f[2], {**env, f[1]: var})
        if op == "eq":
            return op, term(f[1], env), term(f[2], env)
        if op == "pred":
            return op, f[1], tuple(term(t, env) for t in f[2])
        return (op, *(visit(child, env) for child in f[1:]))

    return visit(formula, {})


class Problem:
    def __init__(self, goal, logic):
        keys(goal, ("relation", "signature", "premises", "statement"))
        need(goal["relation"] == "theorem" and logic is not None, "THEOREM_LOGIC")
        logic = logic() if callable(logic) else logic
        need(type(goal["premises"]) is dict, "THEOREM_PREMISES")
        self.goal = goal
        self.signature = logic.Signature(goal["signature"])
        premises = {logic.ident(name): self.signature.formula(f)
                    for name, f in sorted(goal["premises"].items())}
        statement = self.signature.formula(goal["statement"])
        need(all(not logic.free_vars(f) and not logic.eigens(f)
                 for f in (*premises.values(), statement)), "THEOREM_CLOSED_FORMULAS_REQUIRED")
        self.initial = Clausifier(self.signature).compile(premises, statement)
        self.premises = {name: model_formula(f) for name, f in premises.items()}
        self.statement = model_formula(statement)


def unify(left, right):
    if len(left) != len(right):
        return None
    pending = list(zip(left, right))
    bindings = {}
    while pending:
        a, b = (substitute(t, bindings) for t in pending.pop())
        if a == b:
            continue
        if a[-1] != b[-1]:
            return None
        if a[0] != "var" and b[0] == "var":
            a, b = b, a
        if a[0] == "var":
            if a in variables(b):
                return None
            bindings[a] = b
        elif a[1] == b[1] and len(a[2]) == len(b[2]):
            pending.extend(zip(a[2], b[2]))
        else:
            return None
    return bindings


def infer(left, right, positions, factoring):
    i, j = positions
    a, b = left[i], right[j]
    if a[1] != b[1] or (a[0] == b[0]) != factoring:
        return None
    bindings = unify(a[2], b[2])
    if bindings is None:
        return None
    if factoring:
        remainder = left[:j] + left[j + 1:]
    else:
        remainder = left[:i] + left[i + 1:] + right[:j] + right[j + 1:]
    return clause((sign, symbol, tuple(substitute(t, bindings) for t in args))
                  for sign, symbol, args in remainder)


def apart(left, right):
    offset = 1 + max((v[1] for _, _, args in left for t in args for v in variables(t)), default=-1)

    def shifted(t):
        return t[0], t[1] + offset, t[-1]

    return tuple((sign, symbol, tuple(rename(t, shifted) for t in args))
                 for sign, symbol, args in right)


def checked_clauses(problem, steps):
    need(type(steps) is list, "THEOREM_PROOF_STEPS")
    known = list(problem.initial)
    present = set(known)
    for step in steps:
        need(type(step) is list and len(step) == 4 and all(type(i) is int for i in step),
             "THEOREM_INFERENCE_SHAPE")
        at, other, i, j = step
        need(0 <= at < len(known) and -1 <= other < len(known), "THEOREM_CLAUSE_INDEX")
        left = known[at]
        right = left if other == -1 else apart(left, known[other])
        need(0 <= i < len(left) and 0 <= j < len(right) and (other != -1 or i < j),
             "THEOREM_LITERAL_INDEX")
        conclusion = infer(left, right, (i, j), other == -1)
        need(conclusion is not None and conclusion not in present, "THEOREM_INVALID_INFERENCE")
        known.append(conclusion)
        present.add(conclusion)
    return known


def proof_slice(initial_size, steps, root):
    used = set()
    pending = [root]
    while pending:
        index = pending.pop()
        if index < initial_size or index in used:
            continue
        used.add(index)
        left, right, _, _ = steps[index - initial_size]
        pending.extend([left, right])

    def mapped(index):
        return remap[index] if index >= initial_size else index

    remap = {index: initial_size + i for i, index in enumerate(sorted(used))}
    return [[mapped(left), mapped(right), i, j] for index in sorted(used)
            for left, right, i, j in [steps[index - initial_size]]]


class GroundUnits:
    """A finite diagram of initial ground unit clauses."""
    def __init__(self, clauses):
        self.units = {}
        terms = set()

        def include(term):
            if term not in terms:
                terms.add(term)
                for arg in term[2]:
                    include(arg)

        for i, cls in enumerate(clauses):
            if len(cls) == 1 and not any(any(variables(t)) for t in cls[0][2]):
                self.units[i] = cls[0]
                for term in cls[0][2]:
                    include(term)
        self.terms = sorted(terms)
        self.index = {term: i for i, term in enumerate(self.terms)}
        self.parent = list(range(len(terms)))

    def find(self, i):
        while self.parent[i] != i:
            self.parent[i] = self.parent[self.parent[i]]
            i = self.parent[i]
        return i

    def merge(self, i, j):
        a, b = self.find(i), self.find(j)
        if a == b:
            return False
        self.parent[max(a, b)] = min(a, b)
        return True

    def reps(self, args):
        return tuple(self.find(self.index[t]) for t in args)

    def function_key(self, i):
        _, symbol, args, sort = self.terms[i]
        return symbol, sort, self.reps(args)

    def equality(self, index):
        literal = self.units[index]
        need(literal[0] and literal[1][0] == "identity", "THEOREM_GROUND_EQUALITY")
        return tuple(self.index[t] for t in literal[2])

    def conflict(self):
        polarities = {}
        for index, (sign, symbol, args) in self.units.items():
            values = self.reps(args)
            if symbol[0] == "identity":
                if not sign and values[0] == values[1]:
                    return [index, None]
                continue
            key = (symbol, values)
            prior = polarities.get(key)
            if prior is not None and self.units[prior][0] != sign:
                return [prior, index]
            polarities[key] = index
        return None

    def witness(self):
        merges = []
        for index, (sign, symbol, _) in self.units.items():
            if sign and symbol[0] == "identity" and self.merge(*self.equality(index)):
                merges.append(["premise", index])
        while True:
            previous = len(merges)
            functions = {}
            for i in range(len(self.terms)):
                key = self.function_key(i)
                other = functions.setdefault(key, i)
                if self.merge(other, i):
                    merges.append(["congruence", other, i])
            if len(merges) == previous:
                break
        conflict = self.conflict()
        return {"kind": "ground", "merges": merges, "conflict": conflict} if conflict else None

    def check(self, witness):
        keys(witness, ("kind", "merges", "conflict"))
        need(type(witness["merges"]) is list, "THEOREM_GROUND_MERGES")
        for step in witness["merges"]:
            need(type(step) is list and len(step) in (2, 3) and all(type(i) is int for i in step[1:]),
                 "THEOREM_GROUND_STEP")
            if len(step) == 2:
                need(step[0] == "premise" and step[1] in self.units, "THEOREM_GROUND_PREMISE")
                indices = self.equality(step[1])
            else:
                _, a, b = step
                need(step[0] == "congruence" and 0 <= a < len(self.terms) and 0 <= b < len(self.terms)
                     and self.function_key(a) == self.function_key(b), "THEOREM_GROUND_CONGRUENCE")
                indices = a, b
            need(self.merge(*indices), "THEOREM_GROUND_REDUNDANT_MERGE")
        expected = self.conflict()
        given = witness["conflict"]
        need(expected is not None and type(given) is list and len(given) == 2
             and all(type(x) is type(y) for x, y in zip(given, expected)) and given == expected,
             "THEOREM_GROUND_NO_CONFLICT")


def check(goal, witness, logic):
    problem = Problem(goal, logic)
    if witness["kind"] == "ground":
        GroundUnits(problem.initial).check(witness)
        return {"status": "PROVED", "scope": SCOPE, "statement": goal["statement"],
                "method": "ground_congruence", "congruence_merges": len(witness["merges"])}
    if witness["kind"] == "resolution":
        keys(witness, ("kind", "steps"))
        known = checked_clauses(problem, witness["steps"])
        need(() in known, "THEOREM_OPEN_REFUTATION")
        return {"status": "PROVED", "scope": SCOPE, "statement": goal["statement"],
                "resolution_steps": len(witness["steps"])}
    keys(witness, ("kind", "model"))
    model = witness["model"]
    domains = model["domains"]
    need(type(domains) is dict and set(domains) == problem.signature.sorts and
         all(type(domain) is list and 1 <= len(domain) <= 3 for domain in domains.values()),
         "THEOREM_MODEL_DOMAINS")
    need(witness["kind"] == "countermodel" and model_budget(
         problem, {sort: len(domain) for sort, domain in domains.items()}) > 0 and
         e04_models.independent_check(goal["signature"], witness["model"],
                                      problem.premises, problem.statement),
         "THEOREM_INVALID_COUNTERMODEL")
    return {"status": "REFUTED", "scope": SCOPE, "countermodel": witness["model"]}


def model_windows(problem):
    sorts = sorted(problem.signature.sorts)
    if len(sorts) > 8:
        return []
    sizes = sorted((x for x in product((1, 2, 3), repeat=len(sorts)) if sum(x) <= 8),
                   key=lambda x: (sum(x), x))
    return [dict(zip(sorts, size)) for size in sizes]


def model_budget(problem, cardinalities):
    argument_sorts = [args for args, _ in problem.signature.functions.values()]
    argument_sorts.extend(problem.signature.predicates.values())
    if any(prod(cardinalities[s] for s in args) > e04_models.MAX_ROWS for args in argument_sorts):
        return 0

    def cost(f):
        op = f[0]
        if op in {"forall", "exists"}:
            return 1 + cardinalities[f[1][-1]] * cost(f[2])
        if op in {"and", "or", "imp", "not"}:
            return 1 + sum(cost(child) for child in f[1:])
        return 1

    size = sum(cost(f) for f in (*problem.premises.values(), problem.statement))
    return min(256, 50000 // size)


def model_at(problem, cardinalities):
    budget = model_budget(problem, cardinalities)
    if budget == 0:
        return None
    try:
        result = e04_models.construct(problem.goal["signature"], problem.premises,
                                      problem.statement, cardinalities, budget)
    except ValueError:
        # Countermodel enumeration inherits E04's bounds on interpretation tables.
        return None
    if result["disposition"] == "COUNTERMODEL_CERTIFIED_FINITE_STRUCTURE":
        return {"kind": "countermodel", "model": result["model"]}
    return None


def weight(clause):
    def size(term):
        return 1 if term[0] == "var" else 1 + sum(size(arg) for arg in term[2])

    return sum(1 + sum(size(term) for term in terms) for _, _, terms in clause)


def heads(clause):
    return {(sign, symbol) for sign, symbol, _ in clause}


def literal_pairs(left, right, factoring):
    locations = defaultdict(list)
    for j, (sign, symbol, _) in enumerate(right):
        locations[sign, symbol].append(j)
    for i, (sign, symbol, _) in enumerate(left):
        for j in locations[(sign if factoring else not sign), symbol]:
            if not factoring or i < j:
                yield i, j


def search(goal, logic, state, limit):
    """One work unit is a finite clause pair or a finite model probe."""
    problem = Problem(goal, logic)
    resume_goal = digest(goal)
    if state is None:
        ground = GroundUnits(problem.initial).witness()
        if ground is not None:
            return ground, None, 1, False
        steps, processed = [], []
        given, partner, model = None, -1, 0
    else:
        keys(state, ("goal", "steps", "processed", "given", "partner", "model"))
        need(state["goal"] == resume_goal, "THEOREM_FRONTIER_GOAL")
        need(type(state["steps"]) is list and type(state["processed"]) is list, "THEOREM_FRONTIER_STEPS")
        steps, processed = list(state["steps"]), list(state["processed"])
        given, partner, model = state["given"], state["partner"], state["model"]
    known = checked_clauses(problem, steps)
    need(all(type(i) is int and 0 <= i < len(known) for i in processed)
         and len(set(processed)) == len(processed), "THEOREM_PROCESSED_CLAUSES")
    need(type(partner) is int and type(model) is int and model >= 0 and
         ((given is None and partner == -1) or
          (type(given) is int and 0 <= given < len(known) and given not in processed
           and -1 <= partner <= len(processed))), "THEOREM_FRONTIER_INDEX")
    present = set(known)
    waiting = set(range(len(known))) - set(processed)
    age = deque(sorted(waiting))
    light = [(weight(known[i]), i) for i in waiting]
    heapify(light)
    index = defaultdict(list)
    for position, number in enumerate(processed):
        for head in heads(known[number]):
            index[head].append(position)
    partners = None
    initial_size = len(problem.initial)
    if () in present:
        return {"kind": "resolution", "steps": proof_slice(initial_size, steps, known.index(()))}, None, 1, False

    windows = model_windows(problem)
    work = 0
    while work < limit:
        if model < len(windows) and (model <= len(processed) or not waiting):
            witness = model_at(problem, windows[model])
            model += 1
            work += 1
            if witness is not None:
                return witness, None, work, False
            continue
        if not waiting:
            break
        if given is None:
            # Favor light clauses while giving every older clause a turn.
            if len(processed) % 5 == 0:
                while age[0] not in waiting:
                    age.popleft()
                given = age[0]
            else:
                while light[0][1] not in waiting:
                    heappop(light)
                given = light[0][1]
        left = known[given]
        if partners is None:
            left_heads = heads(left)
            matching = {(not sign, symbol) for sign, symbol in left_heads}
            partners = sorted({position for head in matching for position in index[head]})
            if matching & left_heads:
                partners.append(len(processed))
        if partner >= 0:
            location = bisect_left(partners, partner)
            partner = partners[location] if location < len(partners) else len(processed) + 1
        other = (-1 if partner == -1 else
                 processed[partner] if partner < len(processed) else given)
        if partner <= len(processed):
            right = left if other == -1 else apart(left, known[other])
            for i, j in literal_pairs(left, right, other == -1):
                conclusion = infer(left, right, (i, j), other == -1)
                if conclusion is None or conclusion in present:
                    continue
                known.append(conclusion)
                present.add(conclusion)
                number = len(known) - 1
                waiting.add(number)
                age.append(number)
                heappush(light, (weight(conclusion), number))
                steps.append([given, other, i, j])
                if conclusion == ():
                    proof = proof_slice(initial_size, steps, len(known) - 1)
                    return {"kind": "resolution", "steps": proof}, None, work + 1, False
        work += 1
        if not partners or partner >= partners[-1]:
            for head in heads(left):
                index[head].append(len(processed))
            processed.append(given)
            waiting.remove(given)
            given, partner, partners = None, -1, None
        else:
            partner += 1
    frontier = {"goal": resume_goal, "steps": steps, "processed": processed,
                "given": given, "partner": partner, "model": model}
    saturated = not waiting and model >= len(windows)
    return None, frontier, max(work, 1), saturated
