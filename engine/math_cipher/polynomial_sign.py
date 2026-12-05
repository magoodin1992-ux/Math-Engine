"""Exact univariate sign decisions on real intervals."""
from fractions import Fraction as Q

from .e05_algorithms import Field, pdiv, pmul, pscale, trim
from .linear_constraints import pair, rational
from .variational_geometry import keys, need

FIELD = Field({"kind": "Q"})
ZERO, ONE = [Q(0)], [Q(1)]
SCOPE = "EXACT_UNIVARIATE_RATIONAL_POLYNOMIAL_SIGN_OVER_REALS"


def polynomial(raw):
    need(type(raw) is list and raw, "POLYNOMIAL_SIGN_COEFFICIENTS")
    return trim(FIELD, list(map(rational, raw)))


def problem(goal):
    keys(goal, ("relation", "coefficients", "interval", "op"))
    need(goal["relation"] == "polynomial_sign" and goal["op"] in (">", ">="),
         "POLYNOMIAL_SIGN_OPERATOR")
    domain = goal["interval"]
    need(type(domain) is list and len(domain) == 2, "POLYNOMIAL_SIGN_INTERVAL")
    lo, hi = [None if x is None else rational(x) for x in domain]
    need(lo is None or hi is None or lo <= hi, "POLYNOMIAL_SIGN_REVERSED_INTERVAL")
    return polynomial(goal["coefficients"]), lo, hi, goal["op"] == ">"


def derivative(poly):
    return trim(FIELD, [i * p for i, p in enumerate(poly) if i])


def evaluate(poly, at):
    value = Q(0)
    for coefficient in reversed(poly):
        value = value * at + coefficient
    return value


def monic(poly):
    return pscale(FIELD, poly, 1 / poly[-1])


def gcd(a, b):
    while b != ZERO:
        _, remainder = pdiv(FIELD, a, b)
        a, b = b, monic(remainder) if remainder != ZERO else ZERO
    return monic(a) if a != ZERO else ZERO


def exact_quotient(a, b):
    quotient, remainder = pdiv(FIELD, a, b)
    need(remainder == ZERO, "POLYNOMIAL_SIGN_EXACT_DIVISION")
    return quotient


def factor_witness(goal):
    poly, lo, hi, _ = problem(goal)
    if lo is not None and lo == hi:
        return {"kind": "point"}
    if poly == ZERO:
        return {"kind": "zero"}
    monic_poly = monic(poly)
    repeated = gcd(monic_poly, derivative(monic_poly))
    current = exact_quotient(monic_poly, repeated)
    square, odd = ONE, [poly[-1]]
    multiplicity = 1
    while current != ONE:
        next_layer = gcd(current, repeated)
        factor = exact_quotient(current, next_layer)
        for _ in range(multiplicity // 2):
            square = pmul(FIELD, square, factor)
        if multiplicity % 2:
            odd = pmul(FIELD, odd, factor)
        repeated = exact_quotient(repeated, next_layer)
        current = next_layer
        multiplicity += 1
    return {"kind": "factors", "square": list(map(pair, square)), "odd": list(map(pair, odd))}


def sign(value):
    return (value > 0) - (value < 0)


def endpoint_sign(poly, endpoint, direction):
    if endpoint is None:
        return sign(poly[-1]) * direction ** (len(poly) - 1)
    parity = 1
    value = evaluate(poly, endpoint)
    while value == 0:
        poly = derivative(poly)
        parity *= direction
        value = evaluate(poly, endpoint)
    return parity * sign(value)


def roots_inside(square_free, lo, hi):
    if len(square_free) == 1:
        return 0
    chain = [square_free, derivative(square_free)]
    while True:
        _, remainder = pdiv(FIELD, chain[-2], chain[-1])
        if remainder == ZERO:
            break
        chain.append(pscale(FIELD, remainder, -1 / abs(remainder[-1])))

    def variations(endpoint, direction):
        signs = [endpoint_sign(poly, endpoint, direction) for poly in chain]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    left = variations(lo, -1 if lo is None else 1)
    right = variations(hi, 1 if hi is None else -1)
    return left - right


def interior_point(lo, hi):
    if lo is None:
        return Q(0) if hi is None else hi - 1
    return lo + 1 if hi is None else (lo + hi) / 2


def check(goal, witness):
    poly, lo, hi, strict = problem(goal)
    result = {"scope": SCOPE}
    if lo is not None and lo == hi:
        keys(witness, ("kind",))
        need(witness["kind"] == "point", "POLYNOMIAL_SIGN_POINT_WITNESS")
        value = evaluate(poly, lo)
        holds = value > 0 if strict else value >= 0
        result.update(point=pair(lo), value=pair(value))
    elif poly == ZERO:
        keys(witness, ("kind",))
        need(witness["kind"] == "zero", "POLYNOMIAL_SIGN_ZERO_WITNESS")
        holds = not strict
        result["identically_zero"] = True
    else:
        keys(witness, ("kind", "square", "odd"))
        need(witness["kind"] == "factors", "POLYNOMIAL_SIGN_FACTOR_WITNESS")
        square, odd = polynomial(witness["square"]), polynomial(witness["odd"])
        need(pmul(FIELD, pmul(FIELD, square, square), odd) == poly,
             "POLYNOMIAL_SIGN_FACTOR_IDENTITY")
        need(gcd(odd, derivative(odd)) == ONE, "POLYNOMIAL_SIGN_ODD_NOT_SQUAREFREE")
        if strict:
            reduced = exact_quotient(poly, gcd(poly, derivative(poly)))
            roots = roots_inside(reduced, lo, hi)
            endpoint_zeros = [pair(x) for x in (lo, hi) if x is not None and evaluate(poly, x) == 0]
            result.update(interior_roots=roots, endpoint_zeros=endpoint_zeros)
            obstructed = bool(roots or endpoint_zeros)
        else:
            roots = roots_inside(odd, lo, hi)
            result["interior_odd_roots"] = roots
            obstructed = bool(roots)
        holds = not obstructed
        if holds:
            sample = interior_point(lo, hi)
            odd_sign = sign(evaluate(odd, sample))
            result.update(interior_sample=pair(sample), interior_sign=odd_sign)
            holds = odd_sign > 0
    return {**result, "status": "PROVED" if holds else "REFUTED"}
