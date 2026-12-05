"""PR-004C (V2-DUD-04): Independent fail-closed v0 checker for Validated Dyadic
Taylor-Model Definite Integral and ODE Initial-Value Problem Enclosures.

Strict solver/checker separation: ZERO imports from any solver, Rust bridge,
or subprocess module. Pure Python standard library (`int`, `fractions.Fraction`);
ZERO floats.

Supported certificate kinds under MATH_ENGINE_TAYLOR_MODEL_CERT_V1:
  1. `definite_integral`:
     Verifies int_a^b f(t) dt in [L, U] via piecewise Taylor-model enclosures
     (P_i, [-Delta_i, Delta_i]) over a contiguous strictly increasing rational
     partition a = x_0 < x_1 < ... < x_M = b. Independently evaluates the
     expression tree f(t) using outward-rounded dyadic Taylor-model arithmetic
     (add, sub, mul, div via certified nonzero-denom reciprocal series, pow, exp
     via binary-reduced dyadic exp + Lagrange remainder), verifies inclusion
     of the true TM inside each claimed piece (P_i, [-Delta_i, Delta_i]), and
     integrates outward.
  2. `ode_ivp`:
     Verifies rigorous flow-tube enclosures for scalar and vector polynomial
     ODE IVPs y'(t) = F(t, y), y(t_0) = y_0 on [t_0, T]. On every step
     [tau_i, tau_{i+1}], independently applies the Picard integral operator
     T(U_i)(t) = Y_i + int_{tau_i}^t F(s, U_i(s)) ds in exact outward-rounded
     dyadic TM arithmetic and verifies the Schauder / Picard-Lindelof inclusion
     T(U_i) subseteq U_i, chaining Y_{i+1} = U_i(tau_{i+1}) to the final claim.
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram

CERT = 'MATH_ENGINE_TAYLOR_MODEL_CERT_V1'
REPLAY = 'MATH_ENGINE_TAYLOR_MODEL_REPLAY_V1'


class TaylorModelError(ValueError):
    pass


def _req(cond, code):
    if not cond:
        raise TaylorModelError(code)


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
        'TM_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


def _dyadic_to_frac(d):
    _req(
        type(d) is dict
        and set(d) == {'m', 'e'}
        and type(d['m']) is int
        and type(d['e']) is int
        and abs(d['e']) <= 1_000_000,
        'TM_INVALID_DYADIC',
    )
    m, e = d['m'], d['e']
    if e >= 0:
        return Fraction(m << e, 1)
    return Fraction(m, 1 << (-e))


def _floor_div_pow2(num: int, den: int, shift: int) -> int:
    if shift >= 0:
        return (num << shift) // den
    return num // (den << (-shift))


def _ceil_div_pow2(num: int, den: int, shift: int) -> int:
    if shift >= 0:
        return -((-(num << shift)) // den)
    return -((-num) // (den << (-shift)))


# ---------------------------------------------------------------------------
# Exact Outward-Rounded Dyadic Interval [lo * 2^(-prec), hi * 2^(-prec)]
# ---------------------------------------------------------------------------

class DInterval:
    __slots__ = ('lo', 'hi', 'prec')

    def __init__(self, lo: int, hi: int, prec: int):
        if lo > hi:
            raise TaylorModelError('TM_INVERTED_INTERVAL')
        self.lo = lo
        self.hi = hi
        self.prec = prec

    @staticmethod
    def zero(prec: int) -> 'DInterval':
        return DInterval(0, 0, prec)

    @staticmethod
    def from_int(v: int, prec: int) -> 'DInterval':
        s = v << prec
        return DInterval(s, s, prec)

    @staticmethod
    def from_frac(q: Fraction, prec: int) -> 'DInterval':
        lo = _floor_div_pow2(q.numerator, q.denominator, prec)
        hi = _ceil_div_pow2(q.numerator, q.denominator, prec)
        return DInterval(lo, hi, prec)

    @staticmethod
    def from_dyadic_bounds(lo_d, hi_d, prec: int) -> 'DInterval':
        flo = _dyadic_to_frac(lo_d)
        fhi = _dyadic_to_frac(hi_d)
        _req(flo <= fhi, 'TM_REVERSED_DYADIC_BOUNDS')
        return DInterval(
            _floor_div_pow2(flo.numerator, flo.denominator, prec),
            _ceil_div_pow2(fhi.numerator, fhi.denominator, prec),
            prec,
        )

    def to_fracs(self):
        den = 1 << self.prec
        return Fraction(self.lo, den), Fraction(self.hi, den)

    def add(self, o: 'DInterval') -> 'DInterval':
        return DInterval(self.lo + o.lo, self.hi + o.hi, self.prec)

    def sub(self, o: 'DInterval') -> 'DInterval':
        return DInterval(self.lo - o.hi, self.hi - o.lo, self.prec)

    def neg(self) -> 'DInterval':
        return DInterval(-self.hi, -self.lo, self.prec)

    def mul(self, o: 'DInterval') -> 'DInterval':
        p = self.prec
        ps = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return DInterval(min(ps) >> p, -((-max(ps)) >> p), p)

    def mul_pos_int_div(self, num: int, den: int) -> 'DInterval':
        """Multiply by exact rational num/den (den > 0) with outward rounding."""
        if num == 0:
            return DInterval.zero(self.prec)
        a, b = self.lo * num, self.hi * num
        if a > b:
            a, b = b, a
        return DInterval(a // den, -((-b) // den), self.prec)

    def inv(self) -> 'DInterval':
        """Exact outward-rounded reciprocal 1 / [lo, hi]; requires 0 not in [lo, hi]."""
        _req(self.lo > 0 or self.hi < 0, 'TM_DIV_BY_ZERO_INTERVAL')
        p = self.prec
        # 1 / (m * 2^-p) = 2^p / m, represented at scale 2^-p as (2^(2p) / m) * 2^-p
        two_2p = 1 << (2 * p)
        if self.lo > 0:
            lo = two_2p // self.hi
            hi = -((-two_2p) // self.lo)
        else:
            # Both negative: self.lo <= self.hi < 0 => 1/self.hi <= 1/self.lo < 0
            a, b = -self.hi, -self.lo  # 0 < a <= b
            lo = -(-((-two_2p) // a))  # -ceil(2^2p / a) = floor(-2^2p / a)
            hi = -(two_2p // b)        # -floor(2^2p / b) = ceil(-2^2p / b)
        return DInterval(lo, hi, p)

    def pow_uint(self, k: int) -> 'DInterval':
        if k == 0:
            return DInterval.from_int(1, self.prec)
        if k == 1:
            return self
        if k % 2 == 0 and self.lo <= 0 <= self.hi:
            # Tighter even power when 0 in interval: [0, max(|lo|, |hi|)^k]
            m = max(-self.lo, self.hi)
            cur = DInterval(m, m, self.prec)
            res = DInterval.from_int(1, self.prec)
            e = k
            while e > 0:
                if e & 1:
                    res = res.mul(cur)
                e >>= 1
                if e:
                    cur = cur.mul(cur)
            return DInterval(0, res.hi, self.prec)
        res = DInterval.from_int(1, self.prec)
        base = self
        e = k
        while e > 0:
            if e & 1:
                res = res.mul(base)
            e >>= 1
            if e:
                base = base.mul(base)
        return res

    def max_abs_mantissa(self) -> int:
        return max(abs(self.lo), abs(self.hi))

    def contains(self, other: 'DInterval') -> bool:
        return self.lo <= other.lo and other.hi <= self.hi


def _exp_dyadic_point(m_int: int, prec: int, ram: RamProgress) -> DInterval:
    """Exact outward-rounded enclosure of exp(m_int * 2^(-prec)) using binary halving + Taylor."""
    # Choose s so |x / 2^s| <= 1/2
    x = Fraction(m_int, 1 << prec)
    s = 0
    u = x
    while abs(u) > Fraction(1, 2):
        u /= 2
        s += 1
        _req(s <= 60, 'TM_EXP_ARG_TOO_LARGE')

    # Choose Taylor order N so 2 * (1/2)^(N+1) / (N+1)! < 2^(-(prec + s + 16))
    work_prec = prec + s + 24
    target_bits = work_prec
    N = 12
    while True:
        ram.tick()
        # (N+1)! * 2^N > 2^target_bits
        if (factorial(N + 1) << N) > (1 << target_bits):
            break
        N += 4
        _req(N <= 4000, 'TM_EXP_ORDER_LIMIT')

    u_iv = DInterval.from_frac(u, work_prec)
    acc = DInterval.from_int(1, work_prec)
    term = DInterval.from_int(1, work_prec)
    for k in range(1, N + 1):
        ram.tick()
        term = term.mul(u_iv).mul_pos_int_div(1, k)
        acc = acc.add(term)

    # Exact Lagrange remainder: |R_N(u)| <= 2 * |u|^(N+1) / (N+1)!
    abs_u = abs(u)
    rem_num = 2 * (abs_u.numerator ** (N + 1))
    rem_den = (abs_u.denominator ** (N + 1)) * factorial(N + 1)
    rem_hi = _ceil_div_pow2(rem_num, rem_den, work_prec)
    acc = DInterval(acc.lo - rem_hi, acc.hi + rem_hi, work_prec)
    _req(acc.lo > 0, 'TM_EXP_UNDERFLOW')

    for _ in range(s):
        ram.tick()
        acc = acc.mul(acc)

    # Round outward from work_prec down to prec
    shift = work_prec - prec
    return DInterval(acc.lo >> shift, -((-acc.hi) >> shift), prec)


def _exp_interval(iv: DInterval, ram: RamProgress) -> DInterval:
    """Monotone outward-rounded enclosure of exp([iv.lo, iv.hi])."""
    e_lo = _exp_dyadic_point(iv.lo, iv.prec, ram)
    e_hi = _exp_dyadic_point(iv.hi, iv.prec, ram)
    return DInterval(e_lo.lo, e_hi.hi, iv.prec)


# ---------------------------------------------------------------------------
# Exact Dyadic Taylor Model (P(u), R) of degree d on u in [-h, +h]
# P(u) = sum_{k=0}^d coeffs[k] * 2^(-prec) * u^k, R = DInterval
# ---------------------------------------------------------------------------

class TaylorModel:
    __slots__ = ('coeffs', 'rem', 'deg', 'h', 'prec')

    def __init__(self, coeffs: list[int], rem: DInterval, deg: int, h: Fraction, prec: int):
        _req(len(coeffs) == deg + 1, 'TM_COEFF_LEN')
        self.coeffs = coeffs
        self.rem = rem
        self.deg = deg
        self.h = h
        self.prec = prec

    @staticmethod
    def constant_iv(iv: DInterval, deg: int, h: Fraction) -> 'TaylorModel':
        mid = (iv.lo + iv.hi) >> 1
        coeffs = [mid] + [0] * deg
        rem = DInterval(iv.lo - mid, iv.hi - mid, iv.prec)
        return TaylorModel(coeffs, rem, deg, h, iv.prec)

    @staticmethod
    def from_frac_const(q: Fraction, deg: int, h: Fraction, prec: int) -> 'TaylorModel':
        return TaylorModel.constant_iv(DInterval.from_frac(q, prec), deg, h)

    @staticmethod
    def var_t(m: Fraction, deg: int, h: Fraction, prec: int) -> 'TaylorModel':
        """Exact Taylor model for t = m + u on u in [-h, +h]."""
        m_iv = DInterval.from_frac(m, prec)
        mid = (m_iv.lo + m_iv.hi) >> 1
        coeffs = [0] * (deg + 1)
        coeffs[0] = mid
        rem = DInterval(m_iv.lo - mid, m_iv.hi - mid, prec)
        if deg >= 1:
            coeffs[1] = 1 << prec
        else:
            h_iv = DInterval.from_frac(h, prec)
            rem = rem.add(DInterval(-h_iv.hi, h_iv.hi, prec))
        return TaylorModel(coeffs, rem, deg, h, prec)

    def _h_powers(self):
        """Outward dyadic intervals for h^k (k = 0..2*deg+2)."""
        p = self.prec
        h_iv = DInterval.from_frac(self.h, p)
        pows = [DInterval.from_int(1, p)]
        for _ in range(2 * self.deg + 2):
            pows.append(pows[-1].mul(h_iv))
        return pows

    def poly_range(self, hpows=None) -> DInterval:
        """Rigorous outward enclosure of P(u) over u in [-h, h].
        Uses tight even-power bounds u^{2j} in [0, h^{2j}] and u^{2j+1} in [-h^{2j+1}, h^{2j+1}].
        """
        p = self.prec
        if hpows is None:
            hpows = self._h_powers()
        acc = DInterval(self.coeffs[0], self.coeffs[0], p)
        for k in range(1, self.deg + 1):
            ck = self.coeffs[k]
            if ck == 0:
                continue
            hk_hi = hpows[k].hi
            if k % 2 == 0:
                u_pow = DInterval(0, hk_hi, p)
            else:
                u_pow = DInterval(-hk_hi, hk_hi, p)
            acc = acc.add(DInterval(ck, ck, p).mul(u_pow))
        return acc

    def total_range(self, hpows=None) -> DInterval:
        return self.poly_range(hpows).add(self.rem)

    def eval_at_right_endpoint(self) -> DInterval:
        """Rigorous outward enclosure of P(+h) + rem (exact right endpoint u = +h)."""
        p = self.prec
        h_iv = DInterval.from_frac(self.h, p)
        acc = DInterval(self.coeffs[self.deg], self.coeffs[self.deg], p)
        for k in range(self.deg - 1, -1, -1):
            acc = acc.mul(h_iv)
            ck = self.coeffs[k]
            acc = DInterval(acc.lo + ck, acc.hi + ck, p)
        return acc.add(self.rem)

    def add(self, o: 'TaylorModel') -> 'TaylorModel':
        return TaylorModel(
            [a + b for a, b in zip(self.coeffs, o.coeffs)],
            self.rem.add(o.rem),
            self.deg,
            self.h,
            self.prec,
        )

    def sub(self, o: 'TaylorModel') -> 'TaylorModel':
        return TaylorModel(
            [a - b for a, b in zip(self.coeffs, o.coeffs)],
            self.rem.sub(o.rem),
            self.deg,
            self.h,
            self.prec,
        )

    def scale_iv(self, s: DInterval, ram: RamProgress) -> 'TaylorModel':
        p = self.prec
        hpows = self._h_powers()
        s_mid = (s.lo + s.hi) >> 1
        s_err = DInterval(s.lo - s_mid, s.hi - s_mid, p)
        new_c = [0] * (self.deg + 1)
        # Round s_mid * c_k * 2^(-p) to nearest integer mantissa, folding exact rounding error into rem!
        rem = s_err.mul(self.poly_range(hpows)).add(s.mul(self.rem))
        for k in range(self.deg + 1):
            ram.tick()
            raw = s_mid * self.coeffs[k]
            q = raw >> p
            r_lo = raw - (q << p)  # in [0, 2^p - 1]
            new_c[k] = q
            if r_lo != 0:
                # Error is r_lo * 2^(-2p) * u^k <= 2^(-p) * u^k
                hk_hi = hpows[k].hi
                if k == 0:
                    rem = rem.add(DInterval(0, 1, p))
                elif k % 2 == 0:
                    rem = rem.add(DInterval(0, 1, p).mul(DInterval(0, hk_hi, p)))
                else:
                    rem = rem.add(DInterval(0, 1, p).mul(DInterval(-hk_hi, hk_hi, p)))
        return TaylorModel(new_c, rem, self.deg, self.h, p)

    def mul(self, o: 'TaylorModel', ram: RamProgress) -> 'TaylorModel':
        p = self.prec
        d = self.deg
        hpows = self._h_powers()
        # Exact convolution in integer mantissas (scale 2^(-2p))
        conv = [0] * (2 * d + 1)
        for i in range(d + 1):
            ai = self.coeffs[i]
            if ai == 0:
                continue
            for j in range(d + 1):
                bj = o.coeffs[j]
                if bj != 0:
                    conv[i + j] += ai * bj
        new_c = [0] * (d + 1)
        rem = (
            self.poly_range(hpows).mul(o.rem)
            .add(o.poly_range(hpows).mul(self.rem))
            .add(self.rem.mul(o.rem))
        )
        # Low terms k <= d: shift by p, absorb exact rounding residual into rem!
        for k in range(d + 1):
            ram.tick()
            raw = conv[k]
            q = raw >> p
            res = raw - (q << p)  # in [0, 2^p - 1], represents res * 2^(-2p) in [0, 2^(-p))
            new_c[k] = q
            if res != 0:
                err_iv = DInterval(0, 1, p)
                if k == 0:
                    rem = rem.add(err_iv)
                elif k % 2 == 0:
                    rem = rem.add(err_iv.mul(DInterval(0, hpows[k].hi, p)))
                else:
                    rem = rem.add(err_iv.mul(DInterval(-hpows[k].hi, hpows[k].hi, p)))
        # High terms k > d: bound outward into rem!
        for k in range(d + 1, 2 * d + 1):
            ram.tick()
            raw = conv[k]
            if raw == 0:
                continue
            c_iv = DInterval(raw >> p, -((-raw) >> p), p)
            if k % 2 == 0:
                u_iv = DInterval(0, hpows[k].hi, p)
            else:
                u_iv = DInterval(-hpows[k].hi, hpows[k].hi, p)
            rem = rem.add(c_iv.mul(u_iv))
        return TaylorModel(new_c, rem, d, self.h, p)

    def pow_uint(self, k: int, ram: RamProgress) -> 'TaylorModel':
        if k == 0:
            return TaylorModel.from_frac_const(Fraction(1), self.deg, self.h, self.prec)
        if k == 1:
            return self
        res = TaylorModel.from_frac_const(Fraction(1), self.deg, self.h, self.prec)
        base = self
        e = k
        while e > 0:
            if e & 1:
                res = res.mul(base, ram)
            e >>= 1
            if e:
                base = base.mul(base, ram)
        return res

    def inv(self, ram: RamProgress) -> 'TaylorModel':
        """Exact Taylor model for 1 / self via geometric expansion around c0 = self.coeffs[0]."""
        p = self.prec
        d = self.deg
        c0 = self.coeffs[0]
        _req(c0 != 0, 'TM_INV_ZERO_CENTER')
        c0_iv = DInterval(c0, c0, p)
        inv_c0 = c0_iv.inv()
        # w = self / c0 - 1  (has zero constant polynomial term!)
        shifted = TaylorModel([0] + self.coeffs[1:], self.rem, d, self.h, p)
        w = shifted.scale_iv(inv_c0, ram)
        w_rng = w.total_range()
        denom_rng = DInterval.from_int(1, p).add(w_rng)
        _req(denom_rng.lo > 0 or denom_rng.hi < 0, 'TM_INV_DENOM_CONTAINS_ZERO')

        # 1 / (1 + w) = sum_{k=0}^d (-w)^k + (-w)^(d+1) / (1 + w)
        neg_w = TaylorModel([-c for c in w.coeffs], w.rem.neg(), d, self.h, p)
        acc = TaylorModel.from_frac_const(Fraction(1), d, self.h, p)
        pw = TaylorModel.from_frac_const(Fraction(1), d, self.h, p)
        for _ in range(1, d + 1):
            ram.tick()
            pw = pw.mul(neg_w, ram)
            acc = acc.add(pw)

        tail = w_rng.neg().pow_uint(d + 1).mul(denom_rng.inv())
        acc = TaylorModel(acc.coeffs, acc.rem.add(tail), d, self.h, p)
        return acc.scale_iv(inv_c0, ram)

    def exp(self, ram: RamProgress) -> 'TaylorModel':
        """Exact Taylor model for exp(self) = exp(c0) * exp(w) with exact Lagrange remainder."""
        p = self.prec
        d = self.deg
        c0 = self.coeffs[0]
        e0 = _exp_dyadic_point(c0, p, ram)
        w = TaylorModel([0] + self.coeffs[1:], self.rem, d, self.h, p)
        w_rng = w.total_range()

        # sum_{k=0}^d w^k / k!
        acc = TaylorModel.from_frac_const(Fraction(1), d, self.h, p)
        pw = TaylorModel.from_frac_const(Fraction(1), d, self.h, p)
        fact = 1
        for k in range(1, d + 1):
            ram.tick()
            pw = pw.mul(w, ram)
            fact *= k
            inv_fact = DInterval.from_frac(Fraction(1, fact), p)
            acc = acc.add(pw.scale_iv(inv_fact, ram))

        # Exact Lagrange remainder: w^(d+1) / (d+1)! * exp(theta * w), theta in [0, 1]
        theta_w = DInterval(min(0, w_rng.lo), max(0, w_rng.hi), p)
        exp_theta = _exp_interval(theta_w, ram)
        inv_fact_next = DInterval.from_frac(Fraction(1, factorial(d + 1)), p)
        tail = w_rng.pow_uint(d + 1).mul(inv_fact_next).mul(exp_theta)
        acc = TaylorModel(acc.coeffs, acc.rem.add(tail), d, self.h, p)
        return acc.scale_iv(e0, ram)

    def integrate_full(self) -> DInterval:
        """Exact outward enclosure of int_{-h}^{+h} (P(u) + R) du."""
        p = self.prec
        hpows = self._h_powers()
        # Even powers k: 2 * c_k / (k + 1) * h^(k + 1)
        acc = DInterval.zero(p)
        for k in range(0, self.deg + 1, 2):
            ck = self.coeffs[k]
            if ck == 0:
                continue
            term = DInterval(ck, ck, p).mul_pos_int_div(2, k + 1).mul(hpows[k + 1])
            acc = acc.add(term)
        # Remainder contribution: 2 * h * R
        two_h = DInterval.from_frac(2 * self.h, p)
        return acc.add(two_h.mul(self.rem))

    def integrate_from_left(self, init_box: DInterval, ram: RamProgress) -> 'TaylorModel':
        """Exact Taylor model for init_box + int_{-h}^{u} (P(s) + R) ds on u in [-h, +h]."""
        p = self.prec
        d = self.deg
        hpows = self._h_powers()

        # Antiderivative Q(u) = sum_{k=0}^{d-1} (c_k / (k+1)) * u^{k+1},
        # plus degree-(d+1) term (c_d / (d+1)) * u^{d+1} folded into remainder,
        # minus Q(-h) - (c_d / (d+1)) * (-h)^{d+1} added to constant term,
        # plus [0, 2h] * R folded into remainder!
        new_c = [0] * (d + 1)
        rem = DInterval(0, DInterval.from_frac(2 * self.h, p).hi, p).mul(self.rem)

        # Constant offset: init_box - sum_{k=0}^d (c_k / (k+1)) * (-h)^{k+1}
        c0_iv = init_box
        for k in range(d + 1):
            ram.tick()
            ck = self.coeffs[k]
            if ck == 0:
                continue
            # - (c_k / (k+1)) * (-h)^{k+1} = ((-1)^k * c_k / (k+1)) * h^{k+1}
            sign = 1 if (k % 2 == 0) else -1
            c0_iv = c0_iv.add(DInterval(sign * ck, sign * ck, p).mul_pos_int_div(1, k + 1).mul(hpows[k + 1]))

        mid0 = (c0_iv.lo + c0_iv.hi) >> 1
        new_c[0] = mid0
        rem = rem.add(DInterval(c0_iv.lo - mid0, c0_iv.hi - mid0, p))

        # Coefficients for u^{k+1}, k = 0..d-1
        for k in range(d):
            ram.tick()
            ck = self.coeffs[k]
            if ck == 0:
                continue
            q_iv = DInterval(ck, ck, p).mul_pos_int_div(1, k + 1)
            q_mid = (q_iv.lo + q_iv.hi) >> 1
            new_c[k + 1] = q_mid
            q_err = DInterval(q_iv.lo - q_mid, q_iv.hi - q_mid, p)
            if q_err.lo != 0 or q_err.hi != 0:
                if (k + 1) % 2 == 0:
                    rem = rem.add(q_err.mul(DInterval(0, hpows[k + 1].hi, p)))
                else:
                    rem = rem.add(q_err.mul(DInterval(-hpows[k + 1].hi, hpows[k + 1].hi, p)))

        # Degree-(d+1) term (c_d / (d+1)) * u^{d+1} -> folded into rem!
        cd = self.coeffs[d]
        if cd != 0:
            qd_iv = DInterval(cd, cd, p).mul_pos_int_div(1, d + 1)
            if (d + 1) % 2 == 0:
                rem = rem.add(qd_iv.mul(DInterval(0, hpows[d + 1].hi, p)))
            else:
                rem = rem.add(qd_iv.mul(DInterval(-hpows[d + 1].hi, hpows[d + 1].hi, p)))

        return TaylorModel(new_c, rem, d, self.h, p)


def _parse_claimed_tm(raw, deg: int, h: Fraction, prec: int, symmetric_delta: bool):
    """Parse a claimed Taylor model piece from witness JSON into (TaylorModel, exact_rem_fracs)."""
    if symmetric_delta:
        _req(type(raw) is dict and set(raw) == {'coeffs', 'delta'}, 'TM_PIECE_FIELDS')
        delta = _dyadic_to_frac(raw['delta'])
        _req(delta >= 0, 'TM_NEGATIVE_DELTA')
        rem_lo_f, rem_hi_f = -delta, delta
    else:
        _req(type(raw) is dict and set(raw) == {'coeffs', 'rem_lo', 'rem_hi'}, 'TM_STEP_FIELDS')
        rem_lo_f = _dyadic_to_frac(raw['rem_lo'])
        rem_hi_f = _dyadic_to_frac(raw['rem_hi'])
        _req(rem_lo_f <= rem_hi_f, 'TM_REVERSED_STEP_REM')

    c_raw = raw['coeffs']
    _req(type(c_raw) is list and len(c_raw) == deg + 1, 'TM_CLAIMED_COEFFS_LEN')
    coeffs_int = []
    # Exact conversion of claimed dyadic coeffs to working precision p (any extra sub-bit goes into rounding margin)
    extra_err = DInterval.zero(prec)
    hpows_dummy_h = DInterval.from_frac(h, prec)
    hp = DInterval.from_int(1, prec)
    for k, cd in enumerate(c_raw):
        cf = _dyadic_to_frac(cd)
        iv = DInterval.from_frac(cf, prec)
        mid = (iv.lo + iv.hi) >> 1
        coeffs_int.append(mid)
        if iv.lo != mid or iv.hi != mid:
            diff_iv = DInterval(iv.lo - mid, iv.hi - mid, prec)
            if k == 0:
                extra_err = extra_err.add(diff_iv)
            elif k % 2 == 0:
                extra_err = extra_err.add(diff_iv.mul(DInterval(0, hp.hi, prec)))
            else:
                extra_err = extra_err.add(diff_iv.mul(DInterval(-hp.hi, hp.hi, prec)))
        hp = hp.mul(hpows_dummy_h)

    # Note: for SOUND inclusion checking `computed subseteq claimed`,
    # we round claimed remainder INWARD (ceil for lo, floor for hi) so we NEVER accept
    # an over-tightened remainder by rounding it outward!
    inward_lo = _ceil_div_pow2(rem_lo_f.numerator, rem_lo_f.denominator, prec)
    inward_hi = _floor_div_pow2(rem_hi_f.numerator, rem_hi_f.denominator, prec)
    _req(inward_lo <= inward_hi, 'TM_REMAINDER_TOO_NARROW_FOR_PREC')
    # And for OUTWARD evaluation of `claimed` (when feeding into Picard operator or integrating),
    # we use outward-rounded remainder!
    outward_rem = DInterval(
        _floor_div_pow2(rem_lo_f.numerator, rem_lo_f.denominator, prec),
        _ceil_div_pow2(rem_hi_f.numerator, rem_hi_f.denominator, prec),
        prec,
    ).add(extra_err)
    inward_rem = DInterval(inward_lo, inward_hi, prec)
    # Subtract extra_err inward from inward_rem if non-zero (conservatively shrinks accepted box)
    if extra_err.lo != 0 or extra_err.hi != 0:
        inward_rem = DInterval(inward_rem.lo - extra_err.lo, inward_rem.hi - extra_err.hi, prec)

    return TaylorModel(coeffs_int, outward_rem, deg, h, prec), inward_rem


def _verify_tm_inclusion(computed: TaylorModel, claimed: TaylorModel, claimed_inward_rem: DInterval):
    """Sound check: computed(u) subseteq claimed(u) for ALL u in [-h, +h].
    Sufficient exact condition:
      range(computed.P - claimed.P, [-h, +h]) + computed.rem  subseteq  claimed_inward_rem.
    """
    diff_c = [a - b for a, b in zip(computed.coeffs, claimed.coeffs)]
    diff_tm = TaylorModel(diff_c, computed.rem, computed.deg, computed.h, computed.prec)
    diff_rng = diff_tm.total_range()
    _req(claimed_inward_rem.contains(diff_rng), 'TM_INCLUSION_CONTRACTION_VIOLATED')


# ---------------------------------------------------------------------------
# Expression Tree Evaluator for `definite_integral`
# ---------------------------------------------------------------------------

def _eval_expr_tm(expr, t_tm: TaylorModel, ram: RamProgress, depth=0) -> TaylorModel:
    ram.tick()
    _req(depth <= 64, 'TM_EXPR_DEPTH')
    _req(type(expr) is dict and 'op' in expr, 'TM_EXPR_DICT')
    op = expr['op']
    if op == 'var':
        _req(set(expr) == {'op', 'name'} and expr['name'] == 't', 'TM_EXPR_VAR')
        return t_tm
    if op == 'const':
        _req(set(expr) == {'op', 'value'}, 'TM_EXPR_CONST')
        return TaylorModel.from_frac_const(_rat(expr['value']), t_tm.deg, t_tm.h, t_tm.prec)
    if op == 'neg':
        _req(set(expr) == {'op', 'arg'}, 'TM_EXPR_NEG')
        a = _eval_expr_tm(expr['arg'], t_tm, ram, depth + 1)
        return TaylorModel([-c for c in a.coeffs], a.rem.neg(), a.deg, a.h, a.prec)
    if op in ('add', 'sub', 'mul', 'div'):
        _req(set(expr) == {'op', 'args'} and type(expr['args']) is list and len(expr['args']) == 2,
             'TM_EXPR_BIN_ARGS')
        a = _eval_expr_tm(expr['args'][0], t_tm, ram, depth + 1)
        b = _eval_expr_tm(expr['args'][1], t_tm, ram, depth + 1)
        if op == 'add':
            return a.add(b)
        if op == 'sub':
            return a.sub(b)
        if op == 'mul':
            return a.mul(b, ram)
        return a.mul(b.inv(ram), ram)
    if op == 'pow':
        _req(set(expr) == {'op', 'arg', 'exp'} and type(expr['exp']) is int and 0 <= expr['exp'] <= 64,
             'TM_EXPR_POW')
        a = _eval_expr_tm(expr['arg'], t_tm, ram, depth + 1)
        return a.pow_uint(expr['exp'], ram)
    if op == 'exp':
        _req(set(expr) == {'op', 'arg'}, 'TM_EXPR_EXP')
        a = _eval_expr_tm(expr['arg'], t_tm, ram, depth + 1)
        return a.exp(ram)
    raise TaylorModelError('TM_UNKNOWN_EXPR_OP:' + str(op))


# ---------------------------------------------------------------------------
# Certificate Kind Checkers
# ---------------------------------------------------------------------------

def _check_partition(part_raw, a: Fraction, b: Fraction):
    _req(type(part_raw) is list and len(part_raw) >= 2, 'TM_PARTITION_LEN')
    pts = [_rat(x) for x in part_raw]
    _req(pts[0] == a and pts[-1] == b, 'TM_PARTITION_ENDPOINTS_MISMATCH')
    for i in range(len(pts) - 1):
        _req(pts[i] < pts[i + 1], 'TM_PARTITION_NOT_STRICTLY_INCREASING')
    return pts


def _check_definite_integral(claim, witness, ram: RamProgress):
    _req(set(claim) == {'kind', 'expr', 'a', 'b', 'lower', 'upper'}, 'TM_INT_CLAIM_FIELDS')
    _req(set(witness) == {'degree', 'precision_bits', 'partition', 'pieces'}, 'TM_INT_WITNESS_FIELDS')
    a = _rat(claim['a'])
    b = _rat(claim['b'])
    _req(a < b, 'TM_INT_DOMAIN_ORDER')
    claimed_lo = _dyadic_to_frac(claim['lower'])
    claimed_hi = _dyadic_to_frac(claim['upper'])
    _req(claimed_lo <= claimed_hi, 'TM_INT_REVERSED_CLAIM')

    deg = witness['degree']
    prec = witness['precision_bits']
    _req(type(deg) is int and 1 <= deg <= 64, 'TM_DEGREE_RANGE')
    _req(type(prec) is int and 64 <= prec <= 4096, 'TM_PREC_RANGE')

    pts = _check_partition(witness['partition'], a, b)
    pieces = witness['pieces']
    _req(type(pieces) is list and len(pieces) == len(pts) - 1, 'TM_PIECES_COUNT_MISMATCH')

    total_iv = DInterval.zero(prec)
    for i, piece_raw in enumerate(pieces):
        ram.tick()
        x0, x1 = pts[i], pts[i + 1]
        m = (x0 + x1) / 2
        h = (x1 - x0) / 2
        t_tm = TaylorModel.var_t(m, deg, h, prec)
        computed_tm = _eval_expr_tm(claim['expr'], t_tm, ram)
        claimed_tm, inward_rem = _parse_claimed_tm(piece_raw, deg, h, prec, symmetric_delta=True)
        _verify_tm_inclusion(computed_tm, claimed_tm, inward_rem)
        total_iv = total_iv.add(claimed_tm.integrate_full())

    true_lo, true_hi = total_iv.to_fracs()
    _req(claimed_lo <= true_lo and true_hi <= claimed_hi, 'TM_INT_CLAIM_DOES_NOT_CONTAIN_ENCLOSURE')
    width = claimed_hi - claimed_lo
    return {
        'verified_kind': 'definite_integral',
        'pieces_verified': len(pieces),
        'degree': deg,
        'precision_bits': prec,
        'width_lt_2_pow': (width.numerator.bit_length() - width.denominator.bit_length()) if width > 0 else -prec,
        'imported_theorems': ['FUNDAMENTAL_THEOREM_OF_CALCULUS_AND_LAGRANGE_REMAINDER'],
        'imported_theorems_grade': 'I',
        'enclosure_check_grade': 'C',
        'scope': 'EXACT_VALIDATED_DYADIC_TAYLOR_MODEL_DEFINITE_INTEGRAL',
    }


def _parse_ode_poly(raw, nvars: int, ram: RamProgress):
    _req(type(raw) is list, 'TM_ODE_POLY_LIST')
    terms = []
    for t in raw:
        ram.tick()
        _req(type(t) is dict and set(t) == {'exp', 'coeff'}, 'TM_ODE_TERM_FIELDS')
        exp = t['exp']
        _req(
            type(exp) is list
            and len(exp) == nvars
            and all(type(e) is int and 0 <= e <= 16 for e in exp),
            'TM_ODE_TERM_EXP',
        )
        c = _rat(t['coeff'])
        if c != 0:
            terms.append((tuple(exp), c))
    return terms


def _eval_ode_rhs_tm(terms, tm_vars: list[TaylorModel], deg: int, h: Fraction, prec: int, ram: RamProgress):
    acc = TaylorModel.from_frac_const(Fraction(0), deg, h, prec)
    for exp, c in terms:
        ram.tick()
        prod = TaylorModel.from_frac_const(c, deg, h, prec)
        for v_tm, e in zip(tm_vars, exp):
            if e > 0:
                prod = prod.mul(v_tm.pow_uint(e, ram), ram)
        acc = acc.add(prod)
    return acc


def _check_ode_ivp(claim, witness, ram: RamProgress):
    _req(
        set(claim) == {'kind', 'dim', 'rhs', 't0', 't_end', 'y0', 'enclosures'},
        'TM_ODE_CLAIM_FIELDS',
    )
    _req(set(witness) == {'degree', 'precision_bits', 'partition', 'steps'}, 'TM_ODE_WITNESS_FIELDS')
    dim = claim['dim']
    _req(type(dim) is int and 1 <= dim <= 16, 'TM_ODE_DIM')
    t0 = _rat(claim['t0'])
    t_end = _rat(claim['t_end'])
    _req(t0 < t_end, 'TM_ODE_TIME_ORDER')

    rhs_raw = claim['rhs']
    y0_raw = claim['y0']
    enc_raw = claim['enclosures']
    _req(
        type(rhs_raw) is list and len(rhs_raw) == dim
        and type(y0_raw) is list and len(y0_raw) == dim
        and type(enc_raw) is list and len(enc_raw) == dim,
        'TM_ODE_VECTOR_LEN',
    )
    rhs_polys = [_parse_ode_poly(p, 1 + dim, ram) for p in rhs_raw]
    y0_fracs = [_rat(v) for v in y0_raw]
    claimed_encs = []
    for e in enc_raw:
        _req(type(e) is dict and set(e) == {'lower', 'upper'}, 'TM_ODE_ENC_FIELDS')
        lo, hi = _dyadic_to_frac(e['lower']), _dyadic_to_frac(e['upper'])
        _req(lo <= hi, 'TM_ODE_REVERSED_ENC')
        claimed_encs.append((lo, hi))

    deg = witness['degree']
    prec = witness['precision_bits']
    _req(type(deg) is int and 1 <= deg <= 48, 'TM_DEGREE_RANGE')
    _req(type(prec) is int and 64 <= prec <= 4096, 'TM_PREC_RANGE')

    pts = _check_partition(witness['partition'], t0, t_end)
    steps = witness['steps']
    _req(type(steps) is list and len(steps) == len(pts) - 1, 'TM_STEPS_COUNT_MISMATCH')

    # Initial box Y_0 = {y0}
    cur_box = [DInterval.from_frac(v, prec) for v in y0_fracs]

    for i, step_raw in enumerate(steps):
        ram.tick()
        _req(type(step_raw) is list and len(step_raw) == dim, 'TM_STEP_DIM_MISMATCH')
        tau0, tau1 = pts[i], pts[i + 1]
        m = (tau0 + tau1) / 2
        h = (tau1 - tau0) / 2
        t_tm = TaylorModel.var_t(m, deg, h, prec)

        claimed_tms = []
        inward_rems = []
        for c in range(dim):
            ctm, irem = _parse_claimed_tm(step_raw[c], deg, h, prec, symmetric_delta=False)
            claimed_tms.append(ctm)
            inward_rems.append(irem)

        # Independently apply Picard operator T(U_i)(t) = Y_i + int_{tau0}^t F(s, U_i(s)) ds
        tm_vars = [t_tm] + claimed_tms
        next_box = []
        for c in range(dim):
            f_tm = _eval_ode_rhs_tm(rhs_polys[c], tm_vars, deg, h, prec, ram)
            picard_tm = f_tm.integrate_from_left(cur_box[c], ram)
            # Schauder / Picard-Lindelof contraction check: T(U_i)_c subseteq U_{i,c}
            _verify_tm_inclusion(picard_tm, claimed_tms[c], inward_rems[c])
            next_box.append(claimed_tms[c].eval_at_right_endpoint())
        cur_box = next_box

    # Verify final box Y_M is contained in claimed enclosures!
    max_width_pow = -prec
    for c in range(dim):
        tlo, thi = cur_box[c].to_fracs()
        clo, chi = claimed_encs[c]
        _req(clo <= tlo and thi <= chi, f'TM_ODE_FINAL_ENCLOSURE_VIOLATED:{c}')
        w = chi - clo
        if w > 0:
            max_width_pow = max(max_width_pow, w.numerator.bit_length() - w.denominator.bit_length())

    return {
        'verified_kind': 'ode_ivp',
        'dim': dim,
        'steps_verified': len(steps),
        'degree': deg,
        'precision_bits': prec,
        'max_width_lt_2_pow': max_width_pow,
        'imported_theorems': ['SCHAUDER_FIXED_POINT_AND_PICARD_LINDELOF_UNIQUENESS'],
        'imported_theorems_grade': 'I',
        'contraction_check_grade': 'C',
        'scope': 'EXACT_VALIDATED_PICARD_LINDELOF_TAYLOR_MODEL_ODE_ENCLOSURE',
    }


def verify(cert):
    """Fail-closed independent verifier for MATH_ENGINE_TAYLOR_MODEL_CERT_V1."""
    try:
        require_ram()
        ram = RamProgress()
        _req(
            type(cert) is dict
            and set(cert) == {'schema', 'claim', 'witness', 'checker_source_sha256', 'sha256'},
            'TM_CERT_FIELDS',
        )
        _req(cert['schema'] == CERT, 'TM_CERT_SCHEMA')
        actual_checker_sha = sha256(Path(__file__).read_bytes()).hexdigest()
        _req(cert['checker_source_sha256'] == actual_checker_sha, 'TM_CHECKER_STALE')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _req(cert['sha256'] == expected_sha, 'TM_CERT_DIGEST_MISMATCH')

        claim = cert['claim']
        witness = cert['witness']
        _req(type(claim) is dict and type(witness) is dict, 'TM_CLAIM_WITNESS_DICT')
        kind = claim.get('kind')
        if kind == 'definite_integral':
            meta = _check_definite_integral(claim, witness, ram)
        elif kind == 'ode_ivp':
            meta = _check_ode_ivp(claim, witness, ram)
        else:
            raise TaylorModelError('TM_UNKNOWN_CERT_KIND')

        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_TAYLOR_MODEL_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': cert['sha256'],
            'checker_source_sha256': actual_checker_sha,
            'solver_shared_logic': False,
            'zero_floats': True,
            **meta,
        }
    except (TaylorModelError, ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_TAYLOR_MODEL_CERTIFICATE',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
