"""Pillar B independent fail-closed v0 checker for arbitrary-precision dyadic ball analysis.

Strict solver/checker separation: ZERO imports from any solver or Rust bridge.
Pure Python standard library exact integer-mantissa dyadic ball arithmetic; ZERO floats.

Representation:
  Exact dyadic rational = m * 2^e (exact integer m, exact integer e).
  Exact closed dyadic ball = [lo_m * 2^lo_e, hi_m * 2^hi_e] with lo <= hi,
  computed with explicit outward rounding (floor for lower bound, ceil for upper bound)
  at arbitrary user-specified bit precision p >= 32.

Supported certificate kinds under MATH_ENGINE_DYADIC_BALL_CERT_V1:
  1. exp_enclosure: certified enclosure of exp(x) for ANY exact rational x in Q
     via binary argument reduction x = 2^s * u (|u| <= 1/2), Taylor partial sum
     with exact Lagrange remainder 2*|u|^(N+1)/(N+1)!, and s outward-rounded squarings.
  2. banana_period_enclosure: certified enclosure of the n-edge equal-mass D=2 banana
     period Pi_n(t) = sum_{k=0}^inf a_k^(n) * t^k at rational 0 < t < 1/n^2,
     chained to an independently replayed Pillar-A bessel_sym_power_pf certificate
     (proving the recurrence for all k >= 0) plus the exact multinomial geometric
     tail bound 0 <= R_N(t) <= (n^2 * t)^(N+1) / (1 - n^2 * t).
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram
from . import poly_syzygy_checker as pf_checker

CERT = 'MATH_ENGINE_DYADIC_BALL_CERT_V1'
REPLAY = 'MATH_ENGINE_DYADIC_BALL_REPLAY_V1'


class BallCheckerError(ValueError):
    pass


def _req(cond, code):
    if not cond:
        raise BallCheckerError(code)


def _canon(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False
    )


def _digest(obj):
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _rat(raw):
    _req(
        type(raw) is list
        and len(raw) == 2
        and type(raw[0]) is int
        and type(raw[1]) is int
        and raw[1] > 0,
        'BALL_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


def _dyadic_to_fraction(d):
    """Parse exact dyadic {'m': int, 'e': int} representing m * 2^e."""
    _req(
        type(d) is dict
        and set(d) == {'m', 'e'}
        and type(d['m']) is int
        and type(d['e']) is int
        and abs(d['e']) <= 1_000_000,
        'BALL_INVALID_DYADIC',
    )
    m, e = d['m'], d['e']
    if e >= 0:
        return Fraction(m << e, 1)
    return Fraction(m, 1 << (-e))


def _floor_div_pow2(num, den, prec_shift):
    """Exact floor((num / den) * 2^prec_shift) for den > 0."""
    if prec_shift >= 0:
        return (num << prec_shift) // den
    return num // (den << (-prec_shift))


def _ceil_div_pow2(num, den, prec_shift):
    """Exact ceil((num / den) * 2^prec_shift) for den > 0."""
    if prec_shift >= 0:
        a = num << prec_shift
        return -((-a) // den)
    d = den << (-prec_shift)
    return -((-num) // d)


class DyadicInterval:
    """Exact outward-rounded closed dyadic interval [lo_m * 2^(-p), hi_m * 2^(-p)]."""

    __slots__ = ('lo', 'hi', 'prec')

    def __init__(self, lo: int, hi: int, prec: int):
        if lo > hi:
            raise BallCheckerError('BALL_INVERTED_INTERVAL')
        self.lo = lo
        self.hi = hi
        self.prec = prec

    @staticmethod
    def from_fraction(q: Fraction, prec: int) -> 'DyadicInterval':
        lo = _floor_div_pow2(q.numerator, q.denominator, prec)
        hi = _ceil_div_pow2(q.numerator, q.denominator, prec)
        return DyadicInterval(lo, hi, prec)

    def add(self, other: 'DyadicInterval') -> 'DyadicInterval':
        _req(self.prec == other.prec, 'BALL_PREC_MISMATCH')
        return DyadicInterval(self.lo + other.lo, self.hi + other.hi, self.prec)

    def mul(self, other: 'DyadicInterval') -> 'DyadicInterval':
        _req(self.prec == other.prec, 'BALL_PREC_MISMATCH')
        p = self.prec
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        lo_raw = min(prods)
        hi_raw = max(prods)
        # Outward round division by 2^p: floor(lo_raw / 2^p), ceil(hi_raw / 2^p)
        lo = lo_raw >> p
        hi = -((-hi_raw) >> p)
        return DyadicInterval(lo, hi, p)

    def square(self) -> 'DyadicInterval':
        p = self.prec
        if self.lo <= 0 <= self.hi:
            lo_raw = 0
            hi_raw = max(self.lo * self.lo, self.hi * self.hi)
        else:
            a = self.lo * self.lo
            b = self.hi * self.hi
            lo_raw = min(a, b)
            hi_raw = max(a, b)
        return DyadicInterval(lo_raw >> p, -((-hi_raw) >> p), p)

    def to_fraction_bounds(self):
        denom = 1 << self.prec
        return Fraction(self.lo, denom), Fraction(self.hi, denom)


def _check_exp_enclosure(claim, witness, ram):
    _req(set(claim) == {'kind', 'x', 'lower', 'upper'}, 'EXP_CLAIM_FIELDS')
    _req(set(witness) == {'precision_bits', 'halvings', 'taylor_order'}, 'EXP_WITNESS_FIELDS')
    x = _rat(claim['x'])
    claimed_lo = _dyadic_to_fraction(claim['lower'])
    claimed_hi = _dyadic_to_fraction(claim['upper'])
    _req(claimed_lo <= claimed_hi, 'EXP_INVERTED_CLAIM')

    prec = witness['precision_bits']
    s = witness['halvings']
    order = witness['taylor_order']
    _req(type(prec) is int and 32 <= prec <= 16384, 'EXP_PRECISION_RANGE')
    _req(type(s) is int and 0 <= s <= 256, 'EXP_HALVINGS_RANGE')
    _req(type(order) is int and 2 <= order <= 2048, 'EXP_ORDER_RANGE')

    # Binary argument reduction: u = x / 2^s must satisfy |u| <= 1/2
    u = x / (1 << s)
    _req(abs(u) <= Fraction(1, 2), 'EXP_ARGUMENT_REDUCTION_INSUFFICIENT')

    # Compute outward-rounded Taylor partial sum sum_{k=0}^order u^k / k!
    # plus exact Lagrange remainder bound: |R_order(u)| <= 2 * |u|^(order+1) / (order+1)!
    # (since e^|u| <= e^(1/2) < 2 for |u| <= 1/2, proved from 1 + 1/2 + 1/8 + ... < 2).
    acc = DyadicInterval.from_fraction(Fraction(1), prec)
    u_pow_num = 1
    u_pow_den = 1
    fact = 1
    for k in range(1, order + 1):
        ram.tick()
        u_pow_num *= u.numerator
        u_pow_den *= u.denominator
        fact *= k
        term = DyadicInterval.from_fraction(Fraction(u_pow_num, u_pow_den * fact), prec)
        acc = acc.add(term)

    rem_num = 2 * abs(u_pow_num * u.numerator)
    rem_den = u_pow_den * u.denominator * fact * (order + 1)
    rem_hi = _ceil_div_pow2(rem_num, rem_den, prec)
    # exp(u) > 0 always, so lower bound can be clamped at 0 if nonpositive
    lo_u = max(0, acc.lo - rem_hi)
    hi_u = acc.hi + rem_hi
    ball = DyadicInterval(lo_u, hi_u, prec)

    # Square s times: exp(x) = (exp(u))^(2^s)
    for _ in range(s):
        ram.tick()
        ball = ball.square()

    true_lo, true_hi = ball.to_fraction_bounds()
    _req(claimed_lo <= true_lo and claimed_hi >= true_hi, 'EXP_ENCLOSURE_VIOLATES_CERTIFIED_BALL')

    width = claimed_hi - claimed_lo
    return {
        'verified_kind': 'exp_enclosure',
        'precision_bits': prec,
        'halvings': s,
        'taylor_order': order,
        'width_lt_2_pow': (width.numerator.bit_length() - width.denominator.bit_length()) if width > 0 else -prec,
        'scope': 'EXACT_OUTWARD_ROUNDED_DYADIC_ENCLOSURE_OF_EXP_X',
    }


def _eval_univariate_int_poly(coeffs, k):
    val = Fraction(0)
    for c in reversed(coeffs):
        val = val * k + c
    return val


def _direct_multinomial_sq(n, max_k, ram):
    """Independently compute exact initial coefficients a_0^(n) .. a_{max_k}^(n)
    directly from the defining generating function I_0(2x)^n = (sum x^(2m)/(m!)^2)^n."""
    base = [Fraction(1, factorial(m) ** 2) for m in range(max_k + 1)]
    cur = list(base)
    for _ in range(n - 1):
        nxt = [Fraction(0)] * (max_k + 1)
        for i in range(max_k + 1):
            ram.tick()
            for j in range(max_k + 1 - i):
                nxt[i + j] += cur[i] * base[j]
        cur = nxt
    out = []
    for k in range(max_k + 1):
        val = cur[k] * (factorial(k) ** 2)
        _req(val.denominator == 1, 'BANANA_INITIAL_NOT_INTEGER')
        out.append(val.numerator)
    return out


def _check_banana_period_enclosure(claim, witness, ram):
    """Independently certify Pi_n(t) in [lower, upper] for n-edge equal-mass D=2 banana."""
    _req(
        set(claim) == {'kind', 'edge_count', 't', 'lower', 'upper'},
        'BANANA_CLAIM_FIELDS',
    )
    _req(
        set(witness) == {'pf_certificate', 'precision_bits', 'truncation_N'},
        'BANANA_WITNESS_FIELDS',
    )
    n = claim['edge_count']
    _req(type(n) is int and 2 <= n <= 10, 'BANANA_EDGE_COUNT')
    t = _rat(claim['t'])
    _req(0 < t < Fraction(1, n * n), 'BANANA_T_OUTSIDE_CONVERGENCE_DISK')
    claimed_lo = _dyadic_to_fraction(claim['lower'])
    claimed_hi = _dyadic_to_fraction(claim['upper'])
    _req(claimed_lo <= claimed_hi, 'BANANA_INVERTED_CLAIM')

    prec = witness['precision_bits']
    N = witness['truncation_N']
    _req(type(prec) is int and 32 <= prec <= 16384, 'BANANA_PRECISION_RANGE')
    _req(type(N) is int and 1 <= N <= 20000, 'BANANA_TRUNCATION_RANGE')

    # 1. Independently replay the Pillar-A Picard-Fuchs certificate (ZERO trust in solver!)
    pf_cert = witness['pf_certificate']
    pf_replay = pf_checker.verify(pf_cert)
    _req(
        pf_replay.get('disposition') == 'CERTIFIED_POLY_SYZYGY_REPLAYED'
        and pf_replay.get('verified_kind') == 'bessel_sym_power_pf'
        and pf_replay.get('edge_count') == n,
        'BANANA_PF_CERTIFICATE_INVALID_OR_MISMATCH',
    )

    rec_polys = [[_rat(c) for c in poly_k] for poly_k in pf_cert['claim']['recurrence_polys']]
    order = len(rec_polys) - 1

    # 2. Independently compute exact initial terms a_0 .. a_{order-1} directly from definition
    a = _direct_multinomial_sq(n, min(N, max(order, 2)), ram)

    # 3. Independently unroll the certified recurrence for k = len(a) .. N in exact arithmetic
    for k in range(len(a), N + 1):
        ram.tick()
        r0 = _eval_univariate_int_poly(rec_polys[0], k)
        _req(r0 != 0, f'BANANA_SINGULAR_RECURRENCE_AT_K:{k}')
        rhs = Fraction(0)
        for m in range(1, order + 1):
            rm = _eval_univariate_int_poly(rec_polys[m], k)
            rhs -= rm * a[k - m]
        ak = rhs / r0
        _req(ak.denominator == 1 and ak.numerator >= 0, f'BANANA_NONINTEGRAL_COEFF_AT_K:{k}')
        a.append(ak.numerator)

    # 4. Outward-rounded dyadic ball sum: sum_{k=0}^N a_k * t^k
    # Since a_k >= 0 and t > 0, each term is exact positive rational a_k * t_num^k / t_den^k.
    # For efficiency at high N, accumulate exact dyadic ball iteratively using Horner's rule:
    # P_N(t) = a_0 + t * (a_1 + t * (... + t * a_N))
    t_ball = DyadicInterval.from_fraction(t, prec)
    acc = DyadicInterval(a[N] << prec, a[N] << prec, prec)
    for k in range(N - 1, -1, -1):
        ram.tick()
        ak_shift = a[k] << prec
        acc = acc.mul(t_ball)
        acc = DyadicInterval(acc.lo + ak_shift, acc.hi + ak_shift, prec)

    # 5. Exact elementary Cauchy/multinomial tail bound:
    # a_k^(n) = sum (k!/(k1!...kn!))^2 <= (sum k!/(k1!...kn!))^2 = n^(2k)
    # => 0 <= sum_{k=N+1}^inf a_k^(n) * t^k <= (n^2 * t)^(N+1) / (1 - n^2 * t)
    rho = Fraction(n * n) * t  # 0 < rho < 1
    one_minus_rho = Fraction(1) - rho
    # Exact power rho^(N+1) via integer exponentiation
    tail_num = (rho.numerator ** (N + 1)) * one_minus_rho.denominator
    tail_den = (rho.denominator ** (N + 1)) * one_minus_rho.numerator
    tail_hi = _ceil_div_pow2(tail_num, tail_den, prec)

    enclosure = DyadicInterval(acc.lo, acc.hi + tail_hi, prec)
    true_lo, true_hi = enclosure.to_fraction_bounds()
    _req(claimed_lo <= true_lo and claimed_hi >= true_hi, 'BANANA_PERIOD_ENCLOSURE_VIOLATED')

    width = claimed_hi - claimed_lo
    return {
        'verified_kind': 'banana_period_enclosure',
        'edge_count': n,
        'loop_order': n - 1,
        'truncation_N': N,
        'precision_bits': prec,
        'pf_certificate_sha256': pf_cert['sha256'],
        'width_lt_2_pow': (width.numerator.bit_length() - width.denominator.bit_length()) if width > 0 else -prec,
        'scope': 'EXACT_CERTIFIED_DYADIC_PERIOD_ENCLOSURE_WITH_CAUCHY_TAIL_BOUND',
    }


def verify(cert):
    """Fail-closed independent verifier for MATH_ENGINE_DYADIC_BALL_CERT_V1."""
    try:
        require_ram()
        ram = RamProgress()
        _req(
            type(cert) is dict
            and set(cert) == {'schema', 'claim', 'witness', 'checker_source_sha256', 'sha256'},
            'BALL_CERT_FIELDS',
        )
        _req(cert['schema'] == CERT, 'BALL_CERT_SCHEMA')
        actual_checker_sha = sha256(Path(__file__).read_bytes()).hexdigest()
        _req(cert['checker_source_sha256'] == actual_checker_sha, 'BALL_CHECKER_STALE')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _req(cert['sha256'] == expected_sha, 'BALL_CERT_DIGEST_MISMATCH')

        claim = cert['claim']
        witness = cert['witness']
        _req(type(claim) is dict and type(witness) is dict, 'BALL_CLAIM_WITNESS_DICT')
        kind = claim.get('kind')
        if kind == 'exp_enclosure':
            meta = _check_exp_enclosure(claim, witness, ram)
        elif kind == 'banana_period_enclosure':
            meta = _check_banana_period_enclosure(claim, witness, ram)
        else:
            raise BallCheckerError('BALL_UNKNOWN_CERT_KIND')

        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_DYADIC_BALL_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': cert['sha256'],
            'checker_source_sha256': actual_checker_sha,
            'solver_shared_logic': False,
            'zero_floats': True,
            **meta,
        }
    except (BallCheckerError, ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_BALL_CERTIFICATE',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
