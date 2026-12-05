"""Phase 1 (DUD-Q01): Bit-packed symplectic Pauli algebra & exact trig rings.

Pure exact arithmetic (zero floating-point trust):
  - Symplectic n-qubit Pauli strings (n >= 100 seamlessly):
      PauliString(n_qubits, x_mask, z_mask, phase_mod4) representing i^phase_mod4 * P(x_mask, z_mask)
      with P(x, z) = bigotimes_q (i^{x_q z_q} X_q^{x_q} Z_q^{z_q}).
  - O(1) bitwise multiplication, commutation, Pauli weight, normalized trace Tr(P)/2^n,
    and computational-basis expectation <0^n|P|0^n>.
  - Exact Gaussian rational field Q[i] (Fraction real/imag pairs).
  - Exact symbolic rotation ring Q[i, c_k, s_k] / (c_k^2 + s_k^2 - 1) with canonical
    reduction s_k^2 -> 1 - c_k^2, plus certified rational Taylor interval enclosures
    [lo, hi] for cos(theta), sin(theta) with proven Lagrange remainder bounds.
  - Exact Clifford (H, S, SDG, X, Y, Z, CNOT, CZ, SWAP, all 24 single-qubit Cliffords)
    and arbitrary multi-qubit Pauli rotation conjugation U^dag P U.

Untrusted producer module: all proof claims must be independently replayed by qsim_replay.py.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
from math import factorial
import json


# ---------------------------------------------------------------------------
# Canonical JSON / exact rational serialization helpers
# ---------------------------------------------------------------------------

def canon_json(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def sha256_json(obj) -> str:
    return sha256(canon_json(obj).encode('utf-8')).hexdigest()


def rat_to_pair(q: Fraction) -> list[int]:
    q = Fraction(q)
    return [q.numerator, q.denominator]


def pair_to_rat(raw) -> Fraction:
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, int) and not isinstance(raw, bool):
        return Fraction(raw, 1)
    if isinstance(raw, (list, tuple)) and len(raw) == 2:
        n, d = raw
        if type(n) is int and type(d) is int and d > 0:
            return Fraction(n, d)
    if isinstance(raw, str):
        return Fraction(raw)
    raise ValueError(f'QSIM_BAD_RATIONAL:{raw!r}')


# ---------------------------------------------------------------------------
# Exact Gaussian Rational Q[i]
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class GaussianRational:
    re: Fraction = Fraction(0)
    im: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, 're', Fraction(self.re))
        object.__setattr__(self, 'im', Fraction(self.im))

    @staticmethod
    def from_int(n: int) -> 'GaussianRational':
        return GaussianRational(Fraction(n), Fraction(0))

    @staticmethod
    def from_phase_mod4(p: int) -> 'GaussianRational':
        p &= 3
        if p == 0:
            return GR_ONE
        if p == 1:
            return GR_I
        if p == 2:
            return GR_NEG_ONE
        return GR_NEG_I

    def is_zero(self) -> bool:
        return self.re == 0 and self.im == 0

    def is_real(self) -> bool:
        return self.im == 0

    def conj(self) -> 'GaussianRational':
        return GaussianRational(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def l1_upper_abs(self) -> Fraction:
        """Exact rational upper bound |a + bi| <= |a| + |b| (exact when purely real or imag)."""
        return abs(self.re) + abs(self.im)

    def __neg__(self) -> 'GaussianRational':
        return GaussianRational(-self.re, -self.im)

    def __add__(self, other: 'GaussianRational') -> 'GaussianRational':
        return GaussianRational(self.re + other.re, self.im + other.im)

    def __sub__(self, other: 'GaussianRational') -> 'GaussianRational':
        return GaussianRational(self.re - other.re, self.im - other.im)

    def __mul__(self, other: 'GaussianRational') -> 'GaussianRational':
        return GaussianRational(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def scale(self, q: Fraction) -> 'GaussianRational':
        return GaussianRational(self.re * q, self.im * q)

    def mul_i_pow(self, p: int) -> 'GaussianRational':
        p &= 3
        if p == 0:
            return self
        if p == 1:
            return GaussianRational(-self.im, self.re)
        if p == 2:
            return GaussianRational(-self.re, -self.im)
        return GaussianRational(self.im, -self.re)

    def to_json(self) -> list[list[int]]:
        return [rat_to_pair(self.re), rat_to_pair(self.im)]

    @staticmethod
    def from_json(raw) -> 'GaussianRational':
        if not isinstance(raw, (list, tuple)) or len(raw) != 2:
            raise ValueError('QSIM_BAD_GAUSSIAN_RATIONAL')
        return GaussianRational(pair_to_rat(raw[0]), pair_to_rat(raw[1]))


GR_ZERO = GaussianRational(Fraction(0), Fraction(0))
GR_ONE = GaussianRational(Fraction(1), Fraction(0))
GR_NEG_ONE = GaussianRational(Fraction(-1), Fraction(0))
GR_I = GaussianRational(Fraction(0), Fraction(1))
GR_NEG_I = GaussianRational(Fraction(0), Fraction(-1))


# ---------------------------------------------------------------------------
# Exact Rational Interval Arithmetic & Certified Taylor cos / sin
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RatInterval:
    lo: Fraction
    hi: Fraction

    def __post_init__(self):
        lo = Fraction(self.lo)
        hi = Fraction(self.hi)
        if lo > hi:
            raise ValueError(f'QSIM_EMPTY_INTERVAL:[{lo}, {hi}]')
        object.__setattr__(self, 'lo', lo)
        object.__setattr__(self, 'hi', hi)

    @staticmethod
    def point(v: Fraction) -> 'RatInterval':
        f = Fraction(v)
        return RatInterval(f, f)

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    @property
    def midpoint(self) -> Fraction:
        return (self.lo + self.hi) / 2

    @property
    def radius(self) -> Fraction:
        return (self.hi - self.lo) / 2

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi

    def __neg__(self) -> 'RatInterval':
        return RatInterval(-self.hi, -self.lo)

    def __add__(self, other: 'RatInterval') -> 'RatInterval':
        return RatInterval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: 'RatInterval') -> 'RatInterval':
        return RatInterval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: 'RatInterval') -> 'RatInterval':
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return RatInterval(min(prods), max(prods))

    def pow_int(self, k: int) -> 'RatInterval':
        if k < 0:
            raise ValueError('QSIM_NEG_INTERVAL_POW')
        if k == 0:
            return RatInterval(Fraction(1), Fraction(1))
        if k == 1:
            return self
        if k % 2 == 0 and self.lo <= 0 <= self.hi:
            return RatInterval(Fraction(0), max(self.lo ** k, self.hi ** k))
        a, b = self.lo ** k, self.hi ** k
        return RatInterval(min(a, b), max(a, b))

    def scale(self, q: Fraction) -> 'RatInterval':
        q = Fraction(q)
        if q >= 0:
            return RatInterval(self.lo * q, self.hi * q)
        return RatInterval(self.hi * q, self.lo * q)

    def to_json(self) -> dict:
        return {'lo': rat_to_pair(self.lo), 'hi': rat_to_pair(self.hi)}


def _rat_abs_upper_sqrt(x_sq: Fraction, iterations: int = 8) -> Fraction:
    """Return exact rational u >= sqrt(x_sq) for x_sq >= 0 (verified by u*u >= x_sq)."""
    if x_sq < 0:
        raise ValueError('QSIM_SQRT_NEGATIVE')
    if x_sq == 0:
        return Fraction(0)
    # Initial upper bound via integer bit length
    num, den = x_sq.numerator, x_sq.denominator
    # x_sq = num / den; start from ceiling power-of-two upper bound
    shift = (num.bit_length() - den.bit_length() + 2) // 2
    u = Fraction(1 << max(shift, 0), 1 << max(-shift, 0))
    while u * u < x_sq:
        u *= 2
    for _ in range(iterations):
        # Heron step always stays >= sqrt(x_sq) by AM-GM!
        u = (u + x_sq / u) / 2
    assert u * u >= x_sq
    return u


def certified_cos_sin_intervals(theta: Fraction, order: int = 12) -> tuple[RatInterval, RatInterval]:
    """Certified exact rational Taylor intervals for (cos(theta), sin(theta)).

    Uses Taylor series of degree 2*order with exact Lagrange remainder:
      |cos(theta) - sum_{k=0}^{m} (-1)^k theta^{2k} / (2k)!| <= |theta|^{2m+2} / (2m+2)!
      |sin(theta) - sum_{k=0}^{m} (-1)^k theta^{2k+1} / (2k+1)!| <= |theta|^{2m+3} / (2m+3)!
    Uses exact angle halving (cos(2a)=2cos^2(a)-1, sin(2a)=2sin(a)cos(a)) when |theta| > 1/2
    so convergence is rapid and guaranteed without any floating-point pi approximation.
    """
    theta = Fraction(theta)
    if order < 1:
        raise ValueError('QSIM_TRIG_ORDER')
    if theta == 0:
        return RatInterval.point(Fraction(1)), RatInterval.point(Fraction(0))

    halvings = 0
    reduced = theta
    while abs(reduced) > Fraction(1, 2):
        reduced /= 2
        halvings += 1

    # Direct Taylor series on |reduced| <= 1/2
    c_mid = Fraction(0)
    s_mid = Fraction(0)
    r_sq = reduced * reduced
    term_c = Fraction(1)
    term_s = reduced
    for k in range(order + 1):
        c_mid += term_c
        s_mid += term_s
        if k < order:
            term_c = -term_c * r_sq / ((2 * k + 1) * (2 * k + 2))
            term_s = -term_s * r_sq / ((2 * k + 2) * (2 * k + 3))

    rem_c = (abs(reduced) ** (2 * order + 2)) / factorial(2 * order + 2)
    rem_s = (abs(reduced) ** (2 * order + 3)) / factorial(2 * order + 3)

    c_iv = RatInterval(max(Fraction(-1), c_mid - rem_c), min(Fraction(1), c_mid + rem_c))
    s_iv = RatInterval(max(Fraction(-1), s_mid - rem_s), min(Fraction(1), s_mid + rem_s))

    for _ in range(halvings):
        # Double-angle formulas in certified interval arithmetic
        new_c = c_iv.pow_int(2).scale(Fraction(2)) - RatInterval.point(Fraction(1))
        new_s = (s_iv * c_iv).scale(Fraction(2))
        c_iv = RatInterval(max(Fraction(-1), new_c.lo), min(Fraction(1), new_c.hi))
        s_iv = RatInterval(max(Fraction(-1), new_s.lo), min(Fraction(1), new_s.hi))

    return c_iv, s_iv


# ---------------------------------------------------------------------------
# Exact Symbolic Rotation Ring Q[i, c_k, s_k] / (c_k^2 + s_k^2 - 1)
# ---------------------------------------------------------------------------
# Each monomial is represented as a sorted tuple of (var_id: str, c_pow: int, s_bit: int)
# where s_bit in {0, 1} because every s_k^2 is canonically reduced to (1 - c_k^2).

TrigMonomial = tuple[tuple[str, int, int], ...]


class TrigPoly:
    """Element of Q[i, c_k, s_k] / (c_k^2 + s_k^2 - 1) in canonical reduced form."""

    __slots__ = ('terms',)

    def __init__(self, terms: dict[TrigMonomial, GaussianRational] | None = None):
        cleaned: dict[TrigMonomial, GaussianRational] = {}
        if terms:
            for mon, coeff in terms.items():
                if not coeff.is_zero():
                    cleaned[mon] = coeff
        self.terms = cleaned

    @staticmethod
    def zero() -> 'TrigPoly':
        return TrigPoly({})

    @staticmethod
    def const(val: GaussianRational) -> 'TrigPoly':
        return TrigPoly({(): val}) if not val.is_zero() else TrigPoly({})

    @staticmethod
    def cos_var(var_id: str) -> 'TrigPoly':
        return TrigPoly({((var_id, 1, 0),): GR_ONE})

    @staticmethod
    def sin_var(var_id: str) -> 'TrigPoly':
        return TrigPoly({((var_id, 0, 1),): GR_ONE})

    def is_zero(self) -> bool:
        return not self.terms

    def is_constant(self) -> bool:
        return not self.terms or (len(self.terms) == 1 and () in self.terms)

    def constant_value(self) -> GaussianRational:
        return self.terms.get((), GR_ZERO)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, TrigPoly):
            return False
        return self.terms == other.terms

    def __neg__(self) -> 'TrigPoly':
        return TrigPoly({m: -c for m, c in self.terms.items()})

    def __add__(self, other: 'TrigPoly') -> 'TrigPoly':
        out = dict(self.terms)
        for m, c in other.terms.items():
            nxt = out.get(m, GR_ZERO) + c
            if nxt.is_zero():
                out.pop(m, None)
            else:
                out[m] = nxt
        return TrigPoly(out)

    def __sub__(self, other: 'TrigPoly') -> 'TrigPoly':
        out = dict(self.terms)
        for m, c in other.terms.items():
            nxt = out.get(m, GR_ZERO) - c
            if nxt.is_zero():
                out.pop(m, None)
            else:
                out[m] = nxt
        return TrigPoly(out)

    def scale_gr(self, factor: GaussianRational) -> 'TrigPoly':
        if factor.is_zero() or not self.terms:
            return TrigPoly.zero()
        return TrigPoly({m: c * factor for m, c in self.terms.items()})

    def scale_rat(self, q: Fraction) -> 'TrigPoly':
        q = Fraction(q)
        if q == 0 or not self.terms:
            return TrigPoly.zero()
        return TrigPoly({m: c.scale(q) for m, c in self.terms.items()})

    def mul_i_pow(self, p: int) -> 'TrigPoly':
        p &= 3
        if p == 0 or not self.terms:
            return self
        return TrigPoly({m: c.mul_i_pow(p) for m, c in self.terms.items()})

    @staticmethod
    def _mul_monomials_reduced(m1: TrigMonomial, m2: TrigMonomial) -> list[tuple[TrigMonomial, int]]:
        """Multiply two canonical monomials, reducing every s_k^2 -> (1 - c_k^2)."""
        d1 = {v: (cp, sb) for v, cp, sb in m1}
        d2 = {v: (cp, sb) for v, cp, sb in m2}
        all_vars = sorted(set(d1) | set(d2))
        acc: list[tuple[list[tuple[str, int, int]], int]] = [([], 1)]
        for v in all_vars:
            c1, s1 = d1.get(v, (0, 0))
            c2, s2 = d2.get(v, (0, 0))
            cp = c1 + c2
            s_tot = s1 + s2
            if s_tot <= 1:
                if cp > 0 or s_tot > 0:
                    entry = (v, cp, s_tot)
                    for lst, _ in acc:
                        lst.append(entry)
            else:
                # s_tot == 2: s_v^2 = 1 - c_v^2
                next_acc: list[tuple[list[tuple[str, int, int]], int]] = []
                for lst, sgn in acc:
                    # branch 1: +1 * c_v^cp
                    b1 = list(lst)
                    if cp > 0:
                        b1.append((v, cp, 0))
                    next_acc.append((b1, sgn))
                    # branch 2: -1 * c_v^(cp + 2)
                    b2 = list(lst)
                    b2.append((v, cp + 2, 0))
                    next_acc.append((b2, -sgn))
                acc = next_acc
        return [(tuple(lst), sgn) for lst, sgn in acc]

    def __mul__(self, other: 'TrigPoly') -> 'TrigPoly':
        if not self.terms or not other.terms:
            return TrigPoly.zero()
        out: dict[TrigMonomial, GaussianRational] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                prod_c = c1 * c2
                for mon, sgn in self._mul_monomials_reduced(m1, m2):
                    contrib = prod_c if sgn > 0 else -prod_c
                    nxt = out.get(mon, GR_ZERO) + contrib
                    if nxt.is_zero():
                        out.pop(mon, None)
                    else:
                        out[mon] = nxt
        return TrigPoly(out)

    def eval_intervals(
        self,
        angle_map: dict[str, Fraction],
        *,
        order: int = 12,
        precomputed: dict[str, tuple[RatInterval, RatInterval]] | None = None,
    ) -> tuple[RatInterval, RatInterval]:
        """Evaluate real and imaginary parts into certified RatIntervals."""
        cache = dict(precomputed) if precomputed else {}
        re_acc = RatInterval.point(Fraction(0))
        im_acc = RatInterval.point(Fraction(0))
        for mon, coeff in self.terms.items():
            mon_iv = RatInterval.point(Fraction(1))
            for v, cp, sb in mon:
                if v not in cache:
                    if v not in angle_map:
                        raise ValueError(f'QSIM_MISSING_ANGLE_FOR_VAR:{v}')
                    cache[v] = certified_cos_sin_intervals(angle_map[v], order=order)
                c_iv, s_iv = cache[v]
                if cp > 0:
                    mon_iv = mon_iv * c_iv.pow_int(cp)
                if sb == 1:
                    mon_iv = mon_iv * s_iv
            if coeff.re != 0:
                re_acc = re_acc + mon_iv.scale(coeff.re)
            if coeff.im != 0:
                im_acc = im_acc + mon_iv.scale(coeff.im)
        return re_acc, im_acc

    def to_json(self) -> list[dict]:
        rows = []
        for mon in sorted(self.terms.keys()):
            rows.append({
                'monomial': [[v, cp, sb] for v, cp, sb in mon],
                'coeff': self.terms[mon].to_json(),
            })
        return rows

    @staticmethod
    def from_json(raw) -> 'TrigPoly':
        out: dict[TrigMonomial, GaussianRational] = {}
        for row in raw:
            mon = tuple((str(v), int(cp), int(sb)) for v, cp, sb in row['monomial'])
            c = GaussianRational.from_json(row['coeff'])
            if not c.is_zero():
                out[mon] = out.get(mon, GR_ZERO) + c
                if out[mon].is_zero():
                    out.pop(mon, None)
        return TrigPoly(out)


# ---------------------------------------------------------------------------
# Bit-Packed Symplectic Pauli String (n >= 100 natively via Python arbitrary-int)
# ---------------------------------------------------------------------------

def pauli_mul_masks(x1: int, z1: int, x2: int, z2: int) -> tuple[int, int, int]:
    """O(1) bitwise product P(x1, z1) * P(x2, z2) = i^delta * P(x3, z3)."""
    x3 = x1 ^ x2
    z3 = z1 ^ z2
    delta = (
        (x1 & z1).bit_count()
        + (x2 & z2).bit_count()
        + 2 * (z1 & x2).bit_count()
        - (x3 & z3).bit_count()
    ) & 3
    return x3, z3, delta


def pauli_commutes(x1: int, z1: int, x2: int, z2: int) -> bool:
    """O(1) symplectic inner product: True iff [P1, P2] = 0."""
    return (((x1 & z2) ^ (z1 & x2)).bit_count() & 1) == 0


def pauli_weight(x_mask: int, z_mask: int) -> int:
    """O(1) Pauli weight (number of non-identity sites)."""
    return (x_mask | z_mask).bit_count()


def pauli_normalized_trace(x_mask: int, z_mask: int) -> int:
    """Tr(P(x, z)) / 2^n == 1 iff identity, else 0."""
    return 1 if (x_mask == 0 and z_mask == 0) else 0


def pauli_zero_state_exp(x_mask: int, z_mask: int) -> int:
    """<0^n | P(x, z) | 0^n> == 1 iff x_mask == 0 (all I or Z), else 0."""
    return 1 if x_mask == 0 else 0


def pauli_skew_commutator(x1: int, z1: int, x2: int, z2: int) -> tuple[int, int, int] | None:
    """Compute [i P1, i P2] = sgn * 2 * (i P3) for Hermitian Paulis P1, P2.

    Returns (x3, z3, coeff_int) where coeff_int in {-2, +2}, or None if they commute.
    """
    if pauli_commutes(x1, z1, x2, z2):
        return None
    x3, z3, delta = pauli_mul_masks(x1, z1, x2, z2)
    # P1*P2 = i^delta * P3 with delta in {1, 3}.
    # [i P1, i P2] = -2 P1*P2 = -2 * i^delta * P3 = (-2 if delta==1 else +2) * (i P3).
    if delta == 1:
        return x3, z3, -2
    if delta == 3:
        return x3, z3, 2
    raise AssertionError('SYMPLECTIC_INVARIANT_VIOLATION')


@dataclass(frozen=True)
class PauliString:
    n_qubits: int
    x_mask: int
    z_mask: int
    phase_mod4: int = 0

    def __post_init__(self):
        if type(self.n_qubits) is not int or self.n_qubits < 1:
            raise ValueError('QSIM_INVALID_N_QUBITS')
        limit = (1 << self.n_qubits) - 1
        if self.x_mask < 0 or self.z_mask < 0 or (self.x_mask & ~limit) or (self.z_mask & ~limit):
            raise ValueError('QSIM_MASK_OUT_OF_RANGE')
        object.__setattr__(self, 'phase_mod4', self.phase_mod4 & 3)

    @staticmethod
    def identity(n_qubits: int) -> 'PauliString':
        return PauliString(n_qubits, 0, 0, 0)

    @staticmethod
    def from_label(label: str, phase_mod4: int = 0) -> 'PauliString':
        """Parse dense string like 'IXYZ' where index 0 is qubit 0."""
        s = label.strip().upper()
        n = len(s)
        if n < 1:
            raise ValueError('QSIM_EMPTY_PAULI_LABEL')
        xm = 0
        zm = 0
        for q, ch in enumerate(s):
            bit = 1 << q
            if ch == 'I':
                continue
            if ch == 'X':
                xm |= bit
            elif ch == 'Z':
                zm |= bit
            elif ch == 'Y':
                xm |= bit
                zm |= bit
            else:
                raise ValueError(f'QSIM_INVALID_PAULI_CHAR:{ch!r}')
        return PauliString(n, xm, zm, phase_mod4)

    @staticmethod
    def from_sparse(n_qubits: int, ops: dict[int, str], phase_mod4: int = 0) -> 'PauliString':
        """Parse sparse dict {qubit_idx: 'X'|'Y'|'Z'|'I'} efficiently for n >= 100."""
        xm = 0
        zm = 0
        for q, ch in ops.items():
            if type(q) is not int or not (0 <= q < n_qubits):
                raise ValueError(f'QSIM_QUBIT_OUT_OF_RANGE:{q}')
            c = ch.upper()
            bit = 1 << q
            if c == 'I':
                continue
            if c == 'X':
                xm |= bit
            elif c == 'Z':
                zm |= bit
            elif c == 'Y':
                xm |= bit
                zm |= bit
            else:
                raise ValueError(f'QSIM_INVALID_PAULI_CHAR:{ch!r}')
        return PauliString(n_qubits, xm, zm, phase_mod4)

    def to_sparse_dict(self) -> dict[int, str]:
        out: dict[int, str] = {}
        support = self.x_mask | self.z_mask
        while support:
            lsb = support & -support
            q = lsb.bit_length() - 1
            has_x = bool(self.x_mask & lsb)
            has_z = bool(self.z_mask & lsb)
            out[q] = 'Y' if (has_x and has_z) else ('X' if has_x else 'Z')
            support ^= lsb
        return out

    def to_label(self) -> str:
        chars = ['I'] * self.n_qubits
        for q, ch in self.to_sparse_dict().items():
            chars[q] = ch
        return ''.join(chars)

    def to_sparse_str(self) -> str:
        sp = self.to_sparse_dict()
        if not sp:
            return 'I'
        return '*'.join(f'{sp[q]}{q}' for q in sorted(sp))

    def weight(self) -> int:
        return pauli_weight(self.x_mask, self.z_mask)

    def normalized_trace(self) -> GaussianRational:
        if self.x_mask == 0 and self.z_mask == 0:
            return GaussianRational.from_phase_mod4(self.phase_mod4)
        return GR_ZERO

    def zero_state_exp(self) -> GaussianRational:
        if self.x_mask == 0:
            return GaussianRational.from_phase_mod4(self.phase_mod4)
        return GR_ZERO

    def commutes_with(self, other: 'PauliString') -> bool:
        if self.n_qubits != other.n_qubits:
            raise ValueError('QSIM_QUBIT_MISMATCH')
        return pauli_commutes(self.x_mask, self.z_mask, other.x_mask, other.z_mask)

    def __mul__(self, other: 'PauliString') -> 'PauliString':
        if self.n_qubits != other.n_qubits:
            raise ValueError('QSIM_QUBIT_MISMATCH')
        x3, z3, delta = pauli_mul_masks(self.x_mask, self.z_mask, other.x_mask, other.z_mask)
        return PauliString(self.n_qubits, x3, z3, (self.phase_mod4 + other.phase_mod4 + delta) & 3)

    def to_json(self) -> dict:
        return {
            'n_qubits': self.n_qubits,
            'x_hex': hex(self.x_mask),
            'z_hex': hex(self.z_mask),
            'phase_mod4': self.phase_mod4,
        }

    @staticmethod
    def from_json(raw: dict) -> 'PauliString':
        return PauliString(
            int(raw['n_qubits']),
            int(raw['x_hex'], 16) if 'x_hex' in raw else int(raw['x_mask']),
            int(raw['z_hex'], 16) if 'z_hex' in raw else int(raw['z_mask']),
            int(raw.get('phase_mod4', 0)),
        )


# ---------------------------------------------------------------------------
# Exact Clifford Gate Conjugation G^dag P G (Backward Heisenberg)
# ---------------------------------------------------------------------------

def conjugate_clifford_mask(
    gate: str,
    qubits: tuple[int, ...],
    x_mask: int,
    z_mask: int,
) -> tuple[int, int, int]:
    """Return (new_x_mask, new_z_mask, sign in {+1, -1}) for G^dag P(x, z) G."""
    g = gate.upper()
    if g == 'I':
        return x_mask, z_mask, 1
    if g in ('X', 'Y', 'Z'):
        q = qubits[0]
        bit = 1 << q
        hx = bool(x_mask & bit)
        hz = bool(z_mask & bit)
        if g == 'X':
            return x_mask, z_mask, (-1 if hz else 1)
        if g == 'Z':
            return x_mask, z_mask, (-1 if hx else 1)
        # g == 'Y': flips X and Z (i.e. hx ^ hz)
        return x_mask, z_mask, (-1 if (hx ^ hz) else 1)
    if g == 'H':
        q = qubits[0]
        bit = 1 << q
        hx = bool(x_mask & bit)
        hz = bool(z_mask & bit)
        nx = (x_mask & ~bit) | (bit if hz else 0)
        nz = (z_mask & ~bit) | (bit if hx else 0)
        return nx, nz, (-1 if (hx and hz) else 1)
    if g == 'S':
        # S^dag X S = -Y, S^dag Y S = +X, S^dag Z S = Z
        q = qubits[0]
        bit = 1 << q
        hx = bool(x_mask & bit)
        hz = bool(z_mask & bit)
        if not hx:
            return x_mask, z_mask, 1
        if not hz:
            return x_mask, z_mask | bit, -1
        return x_mask, z_mask & ~bit, 1
    if g == 'SDG':
        # S X S^dag = +Y, S Y S^dag = -X, S Z S^dag = Z
        q = qubits[0]
        bit = 1 << q
        hx = bool(x_mask & bit)
        hz = bool(z_mask & bit)
        if not hx:
            return x_mask, z_mask, 1
        if not hz:
            return x_mask, z_mask | bit, 1
        return x_mask, z_mask & ~bit, -1
    if g in ('CNOT', 'CX'):
        c, t = qubits
        bc, bt = 1 << c, 1 << t
        xc = 1 if (x_mask & bc) else 0
        zc = 1 if (z_mask & bc) else 0
        xt = 1 if (x_mask & bt) else 0
        zt = 1 if (z_mask & bt) else 0
        sign = -1 if (xc & zt & (xt ^ zc ^ 1)) else 1
        nx = x_mask ^ (bt if xc else 0)
        nz = z_mask ^ (bc if zt else 0)
        return nx, nz, sign
    if g == 'CZ':
        a, b = qubits
        ba, bb = 1 << a, 1 << b
        xa = 1 if (x_mask & ba) else 0
        za = 1 if (z_mask & ba) else 0
        xb = 1 if (x_mask & bb) else 0
        zb = 1 if (z_mask & bb) else 0
        sign = -1 if (xa & xb & (za ^ zb)) else 1
        nz = z_mask ^ (ba if xb else 0) ^ (bb if xa else 0)
        return x_mask, nz, sign
    if g == 'SWAP':
        a, b = qubits
        ba, bb = 1 << a, 1 << b
        xa = bool(x_mask & ba)
        xb = bool(x_mask & bb)
        za = bool(z_mask & ba)
        zb = bool(z_mask & bb)
        nx = x_mask
        nz = z_mask
        if xa != xb:
            nx ^= (ba | bb)
        if za != zb:
            nz ^= (ba | bb)
        return nx, nz, 1
    raise ValueError(f'QSIM_UNKNOWN_CLIFFORD_GATE:{gate!r}')


# ---------------------------------------------------------------------------
# All 24 Single-Qubit Cliffords (Exact Symplectic Lookup Table)
# ---------------------------------------------------------------------------
# Each single-qubit Clifford C is uniquely determined by the signed images
# (C^dag X C, C^dag Z C) where C^dag Y C = i (C^dag X C)(C^dag Z C).
# We generate all 24 elements cleanly from generators {H, S} and record their
# inverse indices and gate decompositions so every adaptive frame is exact
# and trivially replayable!

def _build_single_qubit_clifford_group():
    # Represent a single-qubit Clifford by its action on (X, Y, Z) -> ((p_out, sgn), ...)
    # where 1=X, 2=Y, 3=Z (encoding (x,z): 1=(1,0), 2=(1,1), 3=(0,1))
    def apply_gen(state, gen):
        out = []
        for p, s in state:
            xm = 1 if p in (1, 2) else 0
            zm = 1 if p in (2, 3) else 0
            nx, nz, ds = conjugate_clifford_mask(gen, (0,), xm, zm)
            np_ = (2 if (nx and nz) else (1 if nx else 3))
            out.append((np_, s * ds))
        return tuple(out)

    ident = ((1, 1), (2, 1), (3, 1))
    # BFS from identity using H and S
    visited = {ident: ()}
    queue = [ident]
    while queue:
        cur = queue.pop(0)
        word = visited[cur]
        for gen in ('H', 'S'):
            nxt = apply_gen(cur, gen)
            if nxt not in visited:
                visited[nxt] = word + (gen,)
                queue.append(nxt)
    assert len(visited) == 24
    # Deterministic canonical order
    states = sorted(visited.keys(), key=lambda st: (len(visited[st]), visited[st]))
    state_to_id = {st: idx for idx, st in enumerate(states)}
    words = [visited[st] for st in states]
    # Compute inverse of each Clifford: (C1 C2)^dag P (C1 C2) = C2^dag (C1^dag P C1) C2
    inverses = []
    for idx, st in enumerate(states):
        inv_map = [None, None, None]
        for src_p_idx, (dst_p, sgn) in enumerate(st):
            inv_map[dst_p - 1] = (src_p_idx + 1, sgn)
        inverses.append(state_to_id[tuple(inv_map)])
    return states, words, inverses


C1_TABLES, C1_WORDS, C1_INVERSES = _build_single_qubit_clifford_group()


def apply_c1_to_mask(c1_id: int, qubit: int, x_mask: int, z_mask: int) -> tuple[int, int, int]:
    """Conjugate P(x_mask, z_mask) on `qubit` by single-qubit Clifford C_{c1_id}."""
    if c1_id == 0:
        return x_mask, z_mask, 1
    bit = 1 << qubit
    hx = 1 if (x_mask & bit) else 0
    hz = 1 if (z_mask & bit) else 0
    if hx == 0 and hz == 0:
        return x_mask, z_mask, 1
    p_in = 2 if (hx and hz) else (1 if hx else 3)
    p_out, sgn = C1_TABLES[c1_id][p_in - 1]
    nx = (x_mask & ~bit) | (bit if p_out in (1, 2) else 0)
    nz = (z_mask & ~bit) | (bit if p_out in (2, 3) else 0)
    return nx, nz, sgn


# ---------------------------------------------------------------------------
# Exact Symbolic Pauli Rotation Conjugation in Q[i, c_k, s_k]/(c_k^2+s_k^2-1)
# ---------------------------------------------------------------------------

def conjugate_pauli_rotation_symbolic(
    obs_terms: dict[tuple[int, int], TrigPoly],
    rot_x: int,
    rot_z: int,
    var_id: str,
) -> dict[tuple[int, int], TrigPoly]:
    """Exact backward Heisenberg step U^dag O U for U = exp(-i theta_{var_id} P / 2).

    Zero floating-point error: propagates in Q[i, c_k, s_k] / (c_k^2 + s_k^2 - 1).
    """
    c_poly = TrigPoly.cos_var(var_id)
    s_poly = TrigPoly.sin_var(var_id)
    out: dict[tuple[int, int], TrigPoly] = {}

    def _add(key: tuple[int, int], poly: TrigPoly):
        if poly.is_zero():
            return
        cur = out.get(key)
        nxt = poly if cur is None else (cur + poly)
        if nxt.is_zero():
            out.pop(key, None)
        else:
            out[key] = nxt

    for (qx, qz), coeff in obs_terms.items():
        if pauli_commutes(rot_x, rot_z, qx, qz):
            _add((qx, qz), coeff)
        else:
            rx, rz, delta = pauli_mul_masks(rot_x, rot_z, qx, qz)
            # P*Q = i^delta * R (delta in {1, 3}); i*P*Q = (-1 if delta==1 else +1) * R
            _add((qx, qz), coeff * c_poly)
            branch = coeff * s_poly
            if delta == 1:
                branch = -branch
            _add((rx, rz), branch)
    return out


def conjugate_clifford_symbolic(
    obs_terms: dict[tuple[int, int], TrigPoly],
    gate: str,
    qubits: tuple[int, ...],
) -> dict[tuple[int, int], TrigPoly]:
    out: dict[tuple[int, int], TrigPoly] = {}
    for (qx, qz), coeff in obs_terms.items():
        nx, nz, sgn = conjugate_clifford_mask(gate, qubits, qx, qz)
        term = coeff if sgn > 0 else -coeff
        cur = out.get((nx, nz))
        nxt = term if cur is None else (cur + term)
        if nxt.is_zero():
            out.pop((nx, nz), None)
        else:
            out[(nx, nz)] = nxt
    return out
