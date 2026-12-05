//! Exact arbitrary-precision signed integers (base 2^32 limbs) and rationals.
//! Zero external dependencies, zero floating-point operations.

use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, Div, Mul, Neg, Sub};

const BASE: u64 = 1u64 << 32;

#[derive(Clone, Eq, PartialEq)]
pub struct BigInt {
    pub neg: bool,
    /// Little-endian base-2^32 limbs; canonical zero has neg=false and limbs empty.
    pub limbs: Vec<u32>,
}

impl BigInt {
    pub fn zero() -> Self {
        Self { neg: false, limbs: Vec::new() }
    }

    pub fn one() -> Self {
        Self { neg: false, limbs: vec![1] }
    }

    pub fn from_i64(v: i64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let neg = v < 0;
        let mag = v.unsigned_abs();
        let lo = (mag & 0xffff_ffff) as u32;
        let hi = (mag >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self { neg, limbs }
    }

    pub fn from_u64(v: u64) -> Self {
        if v == 0 {
            return Self::zero();
        }
        let lo = (v & 0xffff_ffff) as u32;
        let hi = (v >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self { neg: false, limbs }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub fn is_one(&self) -> bool {
        !self.neg && self.limbs.len() == 1 && self.limbs[0] == 1
    }

    pub fn is_negative(&self) -> bool {
        self.neg && !self.limbs.is_empty()
    }

    pub fn abs(&self) -> Self {
        Self { neg: false, limbs: self.limbs.clone() }
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    pub fn bit_len(&self) -> usize {
        if self.limbs.is_empty() {
            return 0;
        }
        let top = *self.limbs.last().unwrap();
        (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
    }

    pub fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let av = *a.get(i).unwrap_or(&0) as u64;
            let bv = *b.get(i).unwrap_or(&0) as u64;
            let sum = av + bv + carry;
            out.push((sum & 0xffff_ffff) as u32);
            carry = sum >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Assumes |a| >= |b|.
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let av = a[i] as i64;
            let bv = *b.get(i).unwrap_or(&0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += BASE as i64;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &av) in a.iter().enumerate() {
            let av = av as u64;
            if av == 0 {
                continue;
            }
            let mut carry = 0u64;
            for (j, &bv) in b.iter().enumerate() {
                let prod = av * (bv as u64) + (out[i + j] as u64) + carry;
                out[i + j] = (prod & 0xffff_ffff) as u32;
                carry = prod >> 32;
            }
            out[i + b.len()] = (out[i + b.len()] as u64 + carry) as u32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    pub fn shl(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let word_shift = bits / 32;
        let bit_shift = bits % 32;
        let mut out = vec![0u32; word_shift + self.limbs.len() + 1];
        if bit_shift == 0 {
            for (i, &v) in self.limbs.iter().enumerate() {
                out[i + word_shift] = v;
            }
        } else {
            let mut carry = 0u32;
            for (i, &v) in self.limbs.iter().enumerate() {
                out[i + word_shift] = (v << bit_shift) | carry;
                carry = v >> (32 - bit_shift);
            }
            out[word_shift + self.limbs.len()] = carry;
        }
        let mut res = Self { neg: self.neg, limbs: out };
        res.normalize();
        res
    }

    /// Arithmetic floor right shift: floor(self / 2^bits).
    pub fn shr_floor(&self, bits: usize) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        let word_shift = bits / 32;
        let bit_shift = bits % 32;
        let had_nonzero_low = if word_shift >= self.limbs.len() {
            true
        } else {
            let low_words = self.limbs[..word_shift].iter().any(|&w| w != 0);
            let low_bits = if bit_shift == 0 {
                false
            } else {
                (self.limbs[word_shift] & ((1u32 << bit_shift) - 1)) != 0
            };
            low_words || low_bits
        };
        let mag = if word_shift >= self.limbs.len() {
            Vec::new()
        } else if bit_shift == 0 {
            self.limbs[word_shift..].to_vec()
        } else {
            let mut out = Vec::with_capacity(self.limbs.len() - word_shift);
            for i in word_shift..self.limbs.len() {
                let lo = self.limbs[i] >> bit_shift;
                let hi = if i + 1 < self.limbs.len() {
                    self.limbs[i + 1] << (32 - bit_shift)
                } else {
                    0
                };
                out.push(lo | hi);
            }
            while out.last() == Some(&0) {
                out.pop();
            }
            out
        };
        let mut res = Self { neg: self.neg && !mag.is_empty(), limbs: mag };
        if self.neg && had_nonzero_low {
            res = res - BigInt::one();
        }
        res.normalize();
        res
    }

    /// Arithmetic ceil right shift: ceil(self / 2^bits) = -floor((-self) / 2^bits).
    pub fn shr_ceil(&self, bits: usize) -> Self {
        -((-self.clone()).shr_floor(bits))
    }

    /// Truncated division of magnitudes: returns (q, r) with a = q*b + r, 0 <= r < b.
    fn div_rem_mag(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        assert!(!b.is_empty(), "division by zero");
        match Self::cmp_mag(a, b) {
            Ordering::Less => return (Vec::new(), a.to_vec()),
            Ordering::Equal => return (vec![1], Vec::new()),
            Ordering::Greater => {}
        }
        if b.len() == 1 {
            let d = b[0] as u64;
            let mut q = vec![0u32; a.len()];
            let mut rem = 0u64;
            for i in (0..a.len()).rev() {
                let cur = (rem << 32) | (a[i] as u64);
                q[i] = (cur / d) as u32;
                rem = cur % d;
            }
            while q.last() == Some(&0) {
                q.pop();
            }
            let r = if rem == 0 { Vec::new() } else { vec![rem as u32] };
            return (q, r);
        }

        // Knuth Algorithm D (base 2^32)
        let n = b.len();
        let m = a.len() - n;
        let shift = b[n - 1].leading_zeros();

        let mut vn = vec![0u32; n];
        if shift == 0 {
            vn.copy_from_slice(b);
        } else {
            for i in (1..n).rev() {
                vn[i] = (b[i] << shift) | (b[i - 1] >> (32 - shift));
            }
            vn[0] = b[0] << shift;
        }

        let mut un = vec![0u32; a.len() + 1];
        if shift == 0 {
            un[..a.len()].copy_from_slice(a);
        } else {
            un[a.len()] = a[a.len() - 1] >> (32 - shift);
            for i in (1..a.len()).rev() {
                un[i] = (a[i] << shift) | (a[i - 1] >> (32 - shift));
            }
            un[0] = a[0] << shift;
        }

        let mut q = vec![0u32; m + 1];
        let vn1 = vn[n - 1] as u64;
        let vn2 = vn[n - 2] as u64;

        for j in (0..=m).rev() {
            let num = ((un[j + n] as u64) << 32) | (un[j + n - 1] as u64);
            let mut qhat = num / vn1;
            let mut rhat = num % vn1;
            while qhat >= BASE || qhat * vn2 > (rhat << 32) + (un[j + n - 2] as u64) {
                qhat -= 1;
                rhat += vn1;
                if rhat >= BASE {
                    break;
                }
            }
            // Multiply and subtract qhat * vn from un[j..=j+n]
            let mut carry = 0u64;
            let mut borrow = 0i64;
            for i in 0..n {
                let p = qhat * (vn[i] as u64) + carry;
                carry = p >> 32;
                let p_lo = (p & 0xffff_ffff) as i64;
                let diff = (un[j + i] as i64) - p_lo - borrow;
                if diff < 0 {
                    un[j + i] = (diff + BASE as i64) as u32;
                    borrow = 1;
                } else {
                    un[j + i] = diff as u32;
                    borrow = 0;
                }
            }
            let final_diff = (un[j + n] as i64) - (carry as i64) - borrow;
            if final_diff < 0 {
                // qhat was 1 too large; add back vn
                qhat -= 1;
                let mut add_carry = 0u64;
                for i in 0..n {
                    let s = (un[j + i] as u64) + (vn[i] as u64) + add_carry;
                    un[j + i] = (s & 0xffff_ffff) as u32;
                    add_carry = s >> 32;
                }
                un[j + n] = ((final_diff + BASE as i64) as u64 + add_carry) as u32;
            } else {
                un[j + n] = final_diff as u32;
            }
            q[j] = qhat as u32;
        }

        // Unnormalize remainder un[0..n] >> shift
        let mut r = vec![0u32; n];
        if shift == 0 {
            r.copy_from_slice(&un[..n]);
        } else {
            for i in 0..(n - 1) {
                r[i] = (un[i] >> shift) | (un[i + 1] << (32 - shift));
            }
            r[n - 1] = un[n - 1] >> shift;
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        while r.last() == Some(&0) {
            r.pop();
        }
        (q, r)
    }

    /// Truncated division returning (q, r) such that self = q*rhs + r, sign(r) == sign(self).
    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        let (ql, rl) = Self::div_rem_mag(&self.limbs, &rhs.limbs);
        let mut q = Self { neg: (self.neg != rhs.neg) && !ql.is_empty(), limbs: ql };
        let mut r = Self { neg: self.neg && !rl.is_empty(), limbs: rl };
        q.normalize();
        r.normalize();
        (q, r)
    }

    /// Exact floor division floor(self / rhs) for rhs > 0.
    pub fn div_floor_pos(&self, rhs: &Self) -> Self {
        assert!(!rhs.is_zero() && !rhs.neg, "rhs must be positive");
        let (q, r) = self.div_rem(rhs);
        if self.neg && !r.is_zero() {
            q - BigInt::one()
        } else {
            q
        }
    }

    /// Exact ceil division ceil(self / rhs) for rhs > 0.
    pub fn div_ceil_pos(&self, rhs: &Self) -> Self {
        assert!(!rhs.is_zero() && !rhs.neg, "rhs must be positive");
        let (q, r) = self.div_rem(rhs);
        if !self.neg && !r.is_zero() {
            q + BigInt::one()
        } else {
            q
        }
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.abs();
        let mut b = other.abs();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b);
            a = b;
            b = r;
        }
        a
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut res = BigInt::one();
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                res = res * base.clone();
            }
            exp >>= 1;
            if exp > 0 {
                base = base.clone() * base;
            }
        }
        res
    }

    pub fn from_decimal(s: &str) -> Result<Self, String> {
        let s = s.trim();
        if s.is_empty() {
            return Err("EMPTY_INT".to_string());
        }
        let (neg, digits) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = s.strip_prefix('+') {
            (false, rest)
        } else {
            (false, s)
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("BAD_DECIMAL_INT".to_string());
        }
        let mut acc = BigInt::zero();
        let chunk_base = BigInt::from_u64(1_000_000_000);
        let mut i = 0;
        let bytes = digits.as_bytes();
        while i < bytes.len() {
            let end = (i + 9).min(bytes.len());
            let mut val = 0u64;
            for &b in &bytes[i..end] {
                val = val * 10 + (b - b'0') as u64;
            }
            let mult = if end - i == 9 {
                chunk_base.clone()
            } else {
                BigInt::from_u64(10u64.pow((end - i) as u32))
            };
            acc = acc * mult + BigInt::from_u64(val);
            i = end;
        }
        if neg && !acc.is_zero() {
            acc.neg = true;
        }
        Ok(acc)
    }

    pub fn to_decimal(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        let mut cur = self.abs();
        let base = BigInt::from_u64(1_000_000_000);
        let mut chunks = Vec::new();
        while !cur.is_zero() {
            let (q, r) = cur.div_rem(&base);
            let rv = if r.limbs.is_empty() { 0u32 } else { r.limbs[0] };
            chunks.push(rv);
            cur = q;
        }
        let mut out = String::new();
        if self.neg {
            out.push('-');
        }
        let top = chunks.pop().unwrap();
        out.push_str(&top.to_string());
        while let Some(c) = chunks.pop() {
            out.push_str(&format!("{:09}", c));
        }
        out
    }

    pub fn to_i64(&self) -> Option<i64> {
        if self.limbs.is_empty() {
            return Some(0);
        }
        if self.limbs.len() > 2 {
            return None;
        }
        let mag = (self.limbs[0] as u64) | ((*self.limbs.get(1).unwrap_or(&0) as u64) << 32);
        if self.neg {
            if mag == (i64::MAX as u64) + 1 {
                Some(i64::MIN)
            } else if mag <= i64::MAX as u64 {
                Some(-(mag as i64))
            } else {
                None
            }
        } else if mag <= i64::MAX as u64 {
            Some(mag as i64)
        } else {
            None
        }
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_negative(), other.is_negative()) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for BigInt {
    type Output = Self;
    fn neg(mut self) -> Self {
        if !self.limbs.is_empty() {
            self.neg = !self.neg;
        }
        self
    }
}

impl Add for BigInt {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        if self.neg == rhs.neg {
            let mut out = Self { neg: self.neg, limbs: Self::add_mag(&self.limbs, &rhs.limbs) };
            out.normalize();
            out
        } else {
            match Self::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut out = Self { neg: self.neg, limbs: Self::sub_mag(&self.limbs, &rhs.limbs) };
                    out.normalize();
                    out
                }
                Ordering::Less => {
                    let mut out = Self { neg: rhs.neg, limbs: Self::sub_mag(&rhs.limbs, &self.limbs) };
                    out.normalize();
                    out
                }
            }
        }
    }
}

impl Sub for BigInt {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for BigInt {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = Self {
            neg: self.neg != rhs.neg,
            limbs: Self::mul_mag(&self.limbs, &rhs.limbs),
        };
        out.normalize();
        out
    }
}

impl fmt::Debug for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.to_decimal())
    }
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct BigRat {
    pub num: BigInt,
    pub den: BigInt, // always > 0, gcd(|num|, den) == 1
}

impl BigRat {
    pub fn new(mut num: BigInt, mut den: BigInt) -> Self {
        assert!(!den.is_zero(), "zero denominator");
        if num.is_zero() {
            return Self { num: BigInt::zero(), den: BigInt::one() };
        }
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        let g = num.gcd(&den);
        if !g.is_one() {
            let (qn, _) = num.div_rem(&g);
            let (qd, _) = den.div_rem(&g);
            num = qn;
            den = qd;
        }
        Self { num, den }
    }

    pub fn zero() -> Self {
        Self { num: BigInt::zero(), den: BigInt::one() }
    }

    pub fn one() -> Self {
        Self { num: BigInt::one(), den: BigInt::one() }
    }

    pub fn from_i64(v: i64) -> Self {
        Self { num: BigInt::from_i64(v), den: BigInt::one() }
    }

    pub fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    pub fn abs(&self) -> Self {
        Self { num: self.num.abs(), den: self.den.clone() }
    }
}

impl Ord for BigRat {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.num.clone() * other.den.clone()).cmp(&(other.num.clone() * self.den.clone()))
    }
}

impl PartialOrd for BigRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Neg for BigRat {
    type Output = Self;
    fn neg(self) -> Self {
        Self { num: -self.num, den: self.den }
    }
}

impl Add for BigRat {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        if self.is_zero() {
            return rhs;
        }
        if rhs.is_zero() {
            return self;
        }
        let g = self.den.gcd(&rhs.den);
        if g.is_one() {
            let num = self.num * rhs.den.clone() + rhs.num * self.den.clone();
            let den = self.den * rhs.den;
            Self::new(num, den)
        } else {
            let (d1, _) = self.den.div_rem(&g);
            let (d2, _) = rhs.den.div_rem(&g);
            let num = self.num * d2.clone() + rhs.num * d1;
            let den = self.den * d2;
            Self::new(num, den)
        }
    }
}

impl Sub for BigRat {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self + (-rhs)
    }
}

impl Mul for BigRat {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let g1 = self.num.gcd(&rhs.den);
        let g2 = rhs.num.gcd(&self.den);
        let (n1, _) = self.num.div_rem(&g1);
        let (d2, _) = rhs.den.div_rem(&g1);
        let (n2, _) = rhs.num.div_rem(&g2);
        let (d1, _) = self.den.div_rem(&g2);
        Self { num: n1 * n2, den: d1 * d2 }
    }
}

impl Div for BigRat {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        assert!(!rhs.is_zero(), "rational division by zero");
        let inv = BigRat::new(rhs.den, rhs.num);
        self * inv
    }
}
