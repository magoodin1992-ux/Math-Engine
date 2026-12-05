"""Exact linear feasibility and entailment with strict inequalities."""
from dataclasses import dataclass
from fractions import Fraction as Q

from .variational_geometry import digest, keys, need

SCOPE = "EXACT_RATIONAL_LINEAR_FEASIBILITY_AND_ENTAILMENT"


def rational(value):
    if type(value) is int:
        return Q(value)
    need(type(value) is list and len(value) == 2 and
         all(type(n) is int for n in value) and value[1] > 0, "LINEAR_CONSTRAINT_RATIONAL")
    return Q(*value)


def pair(value):
    return [value.numerator, value.denominator]


@dataclass(frozen=True)
class Bound:
    coeff: tuple
    rhs: Q
    strict: bool

    def satisfied(self, point):
        lhs = sum(a * x for a, x in zip(self.coeff, point))
        return lhs < self.rhs if self.strict else lhs <= self.rhs

    def reversed(self, strict):
        return Bound(tuple(-a for a in self.coeff), -self.rhs, strict)

    def contradiction(self):
        return not any(self.coeff) and (self.rhs < 0 or self.rhs == 0 and self.strict)


@dataclass(frozen=True)
class Row:
    bound: Bound
    weights: dict


def parse_bound(raw, width):
    keys(raw, ("coefficients", "op", "rhs"))
    coeff = raw["coefficients"]
    op = raw["op"]
    need(type(coeff) is list and len(coeff) == width, "LINEAR_CONSTRAINT_DIMENSIONS")
    need(op in ("=", "<", "<=", ">", ">="), "LINEAR_CONSTRAINT_OPERATOR")
    bound = Bound(tuple(map(rational, coeff)), rational(raw["rhs"]), op in ("<", ">"))
    return op, bound.reversed(bound.strict) if op in (">", ">=") else bound


def branches(goal):
    need(type(goal) is dict and set(goal) in ({"relation", "variables", "constraints"},
         {"relation", "variables", "constraints", "conclusion"})
         and goal["relation"] == "linear_constraints", "LINEAR_CONSTRAINT_GOAL")
    names = goal["variables"]
    need(type(names) is list and all(type(s) is str and s for s in names)
         and len(set(names)) == len(names), "LINEAR_CONSTRAINT_VARIABLES")
    need(type(goal["constraints"]) is list, "LINEAR_CONSTRAINT_ROWS")
    premises = []
    for raw in goal["constraints"]:
        op, bound = parse_bound(raw, len(names))
        premises.append(bound)
        if op == "=":
            premises.append(bound.reversed(False))
    if "conclusion" not in goal:
        return [premises]
    op, target = parse_bound(goal["conclusion"], len(names))
    if op == "=":
        return [premises + [Bound(target.coeff, target.rhs, True)],
                premises + [target.reversed(True)]]
    return [premises + [target.reversed(not target.strict)]]


def make_row(source, weights, width):
    coeff = [Q(0)] * width
    rhs, strict = Q(0), False
    for i, factor in weights.items():
        base = source[i]
        for j, a in enumerate(base.coeff):
            coeff[j] += factor * a
        rhs += factor * base.rhs
        strict |= base.strict
    return Row(Bound(tuple(coeff), rhs, strict), weights)


def encode(row):
    return [[i, pair(w)] for i, w in sorted(row.weights.items())]


def decode(raw, source, width):
    need(type(raw) is list and raw, "LINEAR_CONSTRAINT_WEIGHTS")
    weights = {}
    for term in raw:
        need(type(term) is list and len(term) == 2, "LINEAR_CONSTRAINT_WEIGHT")
        i, value = term
        need(type(i) is int and 0 <= i < len(source) and i not in weights, "LINEAR_CONSTRAINT_SOURCE")
        weights[i] = rational(value)
        need(weights[i] > 0, "LINEAR_CONSTRAINT_NONPOSITIVE_WEIGHT")
    return make_row(source, weights, width)


def normalize(row):
    head = next((abs(a) for a in row.bound.coeff if a), Q(1))
    if head == 1:
        return row
    bound = row.bound
    return Row(Bound(tuple(a / head for a in bound.coeff), bound.rhs / head, bound.strict),
               {i: w / head for i, w in row.weights.items()})


def keep_strongest(out, row):
    b = row.bound
    if not any(b.coeff) and not b.contradiction():
        return
    prev = out.get(b.coeff)
    if prev is None or (b.rhs, not b.strict) < (prev.bound.rhs, not prev.bound.strict):
        out[b.coeff] = row


def combine(lower, upper, pivot):
    lower_scale = upper.bound.coeff[pivot]
    upper_scale = -lower.bound.coeff[pivot]
    weights = {i: lower_scale * w for i, w in lower.weights.items()}
    for i, w in upper.weights.items():
        weights[i] = weights.get(i, Q(0)) + upper_scale * w
    a, b = lower.bound, upper.bound
    result = Bound(tuple(lower_scale * x + upper_scale * y for x, y in zip(a.coeff, b.coeff)),
                   lower_scale * a.rhs + upper_scale * b.rhs, a.strict or b.strict)
    return normalize(Row(result, weights))


def lift(frames, width):
    answer = [Q(0)] * width
    for pivot, rows in reversed(frames):
        lower, upper = [], []
        for row in rows:
            b = row.bound
            adjusted = b.rhs - sum(a * x for j, (a, x) in enumerate(zip(b.coeff, answer)) if j != pivot)
            a = b.coeff[pivot]
            (lower if a < 0 else upper).append((adjusted / a, b.strict))
        low = max(lower) if lower else None
        high = min(upper, key=lambda x: (x[0], not x[1])) if upper else None
        if low is not None and high is not None:
            answer[pivot] = (low[0] + high[0]) / 2
        elif low is not None:
            answer[pivot] = low[0] + int(low[1])
        elif high is not None:
            answer[pivot] = high[0] - int(high[1])
    return list(map(pair, answer))


class Projection:
    def __init__(self, source, width, state):
        self.frames, self.pivot, self.offset, self.out = [], None, 0, {}
        self.width = width
        if state is None:
            rows = {}
            for i, b in enumerate(source):
                keep_strongest(rows, normalize(Row(b, {i: Q(1)})))
            self.rows = list(rows.values())
            return
        keys(state, ("rows", "frames", "pivot", "offset", "out"))

        def load(items):
            need(type(items) is list, "LINEAR_CONSTRAINT_FRONTIER_ROWS")
            return [decode(x, source, width) for x in items]

        need(type(state["frames"]) is list, "LINEAR_CONSTRAINT_FRONTIER_FRAMES")
        for frame in state["frames"]:
            need(type(frame) is list and len(frame) == 2, "LINEAR_CONSTRAINT_FRONTIER_FRAME")
            pivot, rows = frame
            need(type(pivot) is int and 0 <= pivot < width, "LINEAR_CONSTRAINT_FRONTIER_PIVOT")
            rows = load(rows)
            need(all(row.bound.coeff[pivot] for row in rows), "LINEAR_CONSTRAINT_FRONTIER_LIFT")
            self.frames.append((pivot, rows))
        used = {pivot for pivot, _ in self.frames}
        need(len(used) == len(self.frames), "LINEAR_CONSTRAINT_FRONTIER_REPEAT")
        self.rows = load(state["rows"])
        self.pivot, self.offset = state["pivot"], state["offset"]
        need(type(self.offset) is int and self.offset >= 0 and
             (self.pivot is None or type(self.pivot) is int and 0 <= self.pivot < width
              and self.pivot not in used), "LINEAR_CONSTRAINT_FRONTIER_CURSOR")
        for row in load(state["out"]):
            keep_strongest(self.out, row)
        need(self.pivot is not None or self.offset == 0 and not self.out, "LINEAR_CONSTRAINT_IDLE_CURSOR")
        need(all(not row.bound.coeff[j] for row in self.rows for j in used),
             "LINEAR_CONSTRAINT_FRONTIER_ELIMINATED")

    def snapshot(self):
        return {"rows": [encode(row) for row in self.rows],
                "frames": [[j, [encode(row) for row in rows]] for j, rows in self.frames],
                "pivot": self.pivot, "offset": self.offset,
                "out": [encode(row) for row in self.out.values()]}

    def choose(self):
        candidates = []
        for j in range(self.width):
            positive = sum(row.bound.coeff[j] > 0 for row in self.rows)
            negative = sum(row.bound.coeff[j] < 0 for row in self.rows)
            if positive or negative:
                candidates.append((positive * negative, positive + negative, j))
        return min(candidates)[2] if candidates else None

    def run(self, limit):
        work = 0
        while work < limit:
            for row in self.rows:
                if row.bound.contradiction():
                    return {"kind": "contradiction", "weights": encode(row)}, work + 1
            if self.pivot is None:
                self.pivot = self.choose()
                if self.pivot is None:
                    return {"kind": "point", "point": lift(self.frames, self.width)}, work + 1
                for row in self.rows:
                    if not row.bound.coeff[self.pivot]:
                        keep_strongest(self.out, row)
            pivot = self.pivot
            lower = [row for row in self.rows if row.bound.coeff[pivot] < 0]
            upper = [row for row in self.rows if row.bound.coeff[pivot] > 0]
            total = len(lower) * len(upper)
            need(self.offset <= total, "LINEAR_CONSTRAINT_FRONTIER_PAIR")
            stop = min(total, self.offset + limit - work)
            for index in range(self.offset, stop):
                i, j = divmod(index, len(upper))
                row = combine(lower[i], upper[j], pivot)
                work += 1
                if row.bound.contradiction():
                    return {"kind": "contradiction", "weights": encode(row)}, work
                keep_strongest(self.out, row)
            self.offset = stop
            if stop == total:
                self.frames.append((pivot, lower + upper))
                self.rows = list(self.out.values())
                self.pivot, self.offset, self.out = None, 0, {}
                if total == 0:
                    work += 1
        return None, work


def verify_branch(source, witness, width):
    if witness["kind"] == "point":
        keys(witness, ("kind", "point"))
        point = witness["point"]
        need(type(point) is list and len(point) == width, "LINEAR_CONSTRAINT_POINT")
        values = list(map(rational, point))
        need(all(b.satisfied(values) for b in source), "LINEAR_CONSTRAINT_FALSE_POINT")
    else:
        keys(witness, ("kind", "weights"))
        need(witness["kind"] == "contradiction"
             and decode(witness["weights"], source, width).bound.contradiction(),
             "LINEAR_CONSTRAINT_FALSE_CERTIFICATE")


def check(goal, witness):
    cases = branches(goal)
    names = goal["variables"]
    width = len(names)
    if witness["kind"] == "point":
        keys(witness, ("kind", "point", "branch"))
        index = witness["branch"]
        need(type(index) is int and 0 <= index < len(cases), "LINEAR_CONSTRAINT_BRANCH")
        verify_branch(cases[index], {"kind": "point", "point": witness["point"]}, width)
        result = {"status": "REFUTED" if "conclusion" in goal else "PROVED",
                  "assignment": dict(zip(names, witness["point"]))}
    else:
        keys(witness, ("kind", "certificates"))
        certificates = witness["certificates"]
        need(witness["kind"] == "infeasible" and type(certificates) is list
             and len(certificates) == len(cases), "LINEAR_CONSTRAINT_CERTIFICATES")
        for case, proof in zip(cases, certificates):
            need(proof["kind"] == "contradiction", "LINEAR_CONSTRAINT_EXPECTED_CONTRADICTION")
            verify_branch(case, proof, width)
        result = {"status": "PROVED" if "conclusion" in goal else "REFUTED",
                  "contradictions": [p["weights"] for p in certificates]}
    return {"scope": SCOPE, "query": "entailment" if "conclusion" in goal else "feasibility", **result}


def search(goal, state, limit):
    cases, width = branches(goal), len(goal["variables"])
    goal_hash = digest(goal)
    completed, projection = [], None
    if state is not None:
        keys(state, ("goal", "completed", "projection"))
        need(state["goal"] == goal_hash and type(state["completed"]) is list
             and len(state["completed"]) < len(cases), "LINEAR_CONSTRAINT_FRONTIER_GOAL")
        completed, projection = list(state["completed"]), state["projection"]
        for case, proof in zip(cases, completed):
            need(proof["kind"] == "contradiction", "LINEAR_CONSTRAINT_FRONTIER_BRANCH")
            verify_branch(case, proof, width)
    work = 0
    while work < limit:
        index = len(completed)
        current = Projection(cases[index], width, projection)
        outcome, spent = current.run(limit - work)
        work += spent
        if outcome is None:
            return None, {"goal": goal_hash, "completed": completed,
                          "projection": current.snapshot()}, work
        if outcome["kind"] == "point":
            return {**outcome, "branch": index}, None, work
        completed.append(outcome)
        if len(completed) == len(cases):
            return {"kind": "infeasible", "certificates": completed}, None, work
        projection = None
    return None, {"goal": goal_hash, "completed": completed, "projection": projection}, work
