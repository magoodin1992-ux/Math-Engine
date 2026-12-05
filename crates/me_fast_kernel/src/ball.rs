//! Arbitrary-precision outward-rounded BigInt dyadic ball arithmetic,
//! arbitrary-domain exp(x), and certified banana period Frobenius evaluator.
//! Zero floats.

use crate::bigint::{BigInt, BigRat};
use crate::poly::{compute_banana_pf, BananaPFResult};

#[derive(Clone, Debug)]
pub struct DyadicBall {
    pub lo: BigInt, // represents lo * 2^(-prec)
    pub hi: BigInt, // represents hi * 2^(-prec)
    pub prec: usize,
}

fn floor_div_pow2(num: &BigInt, den: &BigInt, prec: usize) -> BigInt {
    num.shl(prec).div_floor_pos(den)
}

fn ceil_div_pow2(num: &BigInt, den: &BigInt, prec: usize) -> BigInt {
    num.shl(prec).div_ceil_pos(den)
}

impl DyadicBall {
    pub fn from_rat(q: &BigRat, prec: usize) -> Self {
        Self {
            lo: floor_div_pow2(&q.num, &q.den, prec),
            hi: ceil_div_pow2(&q.num, &q.den, prec),
            prec,
        }
    }

    pub fn add(&self, o: &Self) -> Self {
        assert_eq!(self.prec, o.prec);
        Self {
            lo: self.lo.clone() + o.lo.clone(),
            hi: self.hi.clone() + o.hi.clone(),
            prec: self.prec,
        }
    }

    pub fn mul(&self, o: &Self) -> Self {
        assert_eq!(self.prec, o.prec);
        let p1 = self.lo.clone() * o.lo.clone();
        let p2 = self.lo.clone() * o.hi.clone();
        let p3 = self.hi.clone() * o.lo.clone();
        let p4 = self.hi.clone() * o.hi.clone();
        let lo_raw = p1.clone().min(p2.clone()).min(p3.clone()).min(p4.clone());
        let hi_raw = p1.max(p2).max(p3).max(p4);
        Self {
            lo: lo_raw.shr_floor(self.prec),
            hi: hi_raw.shr_ceil(self.prec),
            prec: self.prec,
        }
    }

    pub fn square(&self) -> Self {
        let zero = BigInt::zero();
        let (lo_raw, hi_raw) = if self.lo <= zero && zero <= self.hi {
            let a = self.lo.clone() * self.lo.clone();
            let b = self.hi.clone() * self.hi.clone();
            (zero, a.max(b))
        } else {
            let a = self.lo.clone() * self.lo.clone();
            let b = self.hi.clone() * self.hi.clone();
            (a.clone().min(b.clone()), a.max(b))
        };
        Self {
            lo: lo_raw.shr_floor(self.prec),
            hi: hi_raw.shr_ceil(self.prec),
            prec: self.prec,
        }
    }
}

pub struct ExpEnclosureResult {
    pub lower_m: BigInt,
    pub upper_m: BigInt,
    pub exp_e: i64,
    pub precision_bits: usize,
    pub halvings: usize,
    pub taylor_order: usize,
}

/// Compute arbitrary-domain certified dyadic enclosure of exp(x) for ANY rational x.
pub fn compute_exp_enclosure(x: &BigRat, target_prec: usize) -> Result<ExpEnclosureResult, String> {
    if !(32..=8192).contains(&target_prec) {
        return Err("EXP_TARGET_PREC_RANGE".to_string());
    }
    let half = BigRat::new(BigInt::one(), BigInt::from_i64(2));
    let mut s = 0usize;
    let mut u = x.clone();
    while u.abs() > half {
        u = u * half.clone();
        s += 1;
        if s > 256 {
            return Err("EXP_HALVINGS_LIMIT".to_string());
        }
    }
    // Working precision accounts for s squarings (each squaring can grow relative error by ~2x)
    // plus integer bits of exp(x) if x > 0.
    let extra_bits = s * 2 + 32;
    let work_prec = target_prec + extra_bits;

    // Pick Taylor order N so 2 * (1/2)^(N+1) / (N+1)! < 2^(-work_prec)
    let mut order = 2usize;
    let mut fact = BigInt::from_u64(2);
    loop {
        let next_f = fact.clone() * BigInt::from_u64((order + 1) as u64);
        // Check 2 / (2^(order+1) * (order+1)!) < 2^(-work_prec)
        // <=> 2^(work_prec + 1) < 2^(order+1) * (order+1)!
        if (order + 1) + next_f.bit_len() > work_prec + 4 {
            break;
        }
        fact = next_f;
        order += 1;
        if order > 2048 {
            return Err("EXP_ORDER_LIMIT".to_string());
        }
    }

    let mut acc = DyadicBall::from_rat(&BigRat::one(), work_prec);
    let mut u_pow_num = BigInt::one();
    let mut u_pow_den = BigInt::one();
    let mut f = BigInt::one();
    for k in 1..=order {
        u_pow_num = u_pow_num * u.num.clone();
        u_pow_den = u_pow_den * u.den.clone();
        f = f * BigInt::from_u64(k as u64);
        let term_rat = BigRat::new(u_pow_num.clone(), u_pow_den.clone() * f.clone());
        acc = acc.add(&DyadicBall::from_rat(&term_rat, work_prec));
    }
    let rem_num = BigInt::from_u64(2) * (u_pow_num * u.num.clone()).abs();
    let rem_den = u_pow_den * u.den.clone() * f * BigInt::from_u64((order + 1) as u64);
    let rem_hi = ceil_div_pow2(&rem_num, &rem_den, work_prec);
    let zero = BigInt::zero();
    let lo_u = (acc.lo - rem_hi.clone()).max(zero);
    let hi_u = acc.hi + rem_hi;
    let mut ball = DyadicBall { lo: lo_u, hi: hi_u, prec: work_prec };

    for _ in 0..s {
        ball = ball.square();
    }

    Ok(ExpEnclosureResult {
        lower_m: ball.lo,
        upper_m: ball.hi,
        exp_e: -(work_prec as i64),
        precision_bits: work_prec,
        halvings: s,
        taylor_order: order,
    })
}

pub struct BananaPeriodResult {
    pub pf: BananaPFResult,
    pub lower_m: BigInt,
    pub upper_m: BigInt,
    pub exp_e: i64,
    pub precision_bits: usize,
    pub truncation_n: usize,
}

fn direct_initial_a(n: usize, max_k: usize) -> Vec<BigInt> {
    let mut facts = vec![BigInt::one(); max_k + 1];
    for k in 1..=max_k {
        facts[k] = facts[k - 1].clone() * BigInt::from_u64(k as u64);
    }
    let base: Vec<BigRat> = (0..=max_k)
        .map(|m| BigRat::new(BigInt::one(), facts[m].clone() * facts[m].clone()))
        .collect();
    let mut cur = base.clone();
    for _ in 1..n {
        let mut nxt = vec![BigRat::zero(); max_k + 1];
        for i in 0..=max_k {
            for j in 0..=(max_k - i) {
                nxt[i + j] = nxt[i + j].clone() + cur[i].clone() * base[j].clone();
            }
        }
        cur = nxt;
    }
    (0..=max_k)
        .map(|k| {
            let scaled = cur[k].clone() * BigRat::new(facts[k].clone() * facts[k].clone(), BigInt::one());
            assert!(scaled.den.is_one());
            scaled.num
        })
        .collect()
}

/// Compute certified dyadic enclosure of n-edge equal-mass D=2 banana period Pi_n(t)
/// for 0 < t < 1/n^2, returning exact Sym^n(Bessel) PF proof witness + dyadic ball.
pub fn compute_banana_period(
    n: usize,
    t: &BigRat,
    precision_bits: usize,
    truncation_opt: Option<usize>,
    target_error_bits: usize,
) -> Result<BananaPeriodResult, String> {
    if !(2..=10).contains(&n) {
        return Err("BANANA_EDGE_COUNT".to_string());
    }
    let n2 = BigInt::from_u64((n * n) as u64);
    let rho = BigRat::new(n2 * t.num.clone(), t.den.clone());
    if rho <= BigRat::zero() || rho >= BigRat::one() {
        return Err("BANANA_T_OUTSIDE_CONVERGENCE_DISK".to_string());
    }
    if !(32..=8192).contains(&precision_bits) {
        return Err("BANANA_PREC_RANGE".to_string());
    }

    let pf = compute_banana_pf(n)?;
    let one_minus_rho = BigRat::one() - rho.clone();

    // Pick truncation N so rho^(N+1) / (1 - rho) <= 2^(-target_error_bits)
    let trunc_n = match truncation_opt {
        Some(v) => v,
        None => {
            let mut k = 10usize;
            let mut rho_num_pow = rho.num.pow_u32(11);
            let mut rho_den_pow = rho.den.pow_u32(11);
            loop {
                let tail_num = rho_num_pow.clone() * one_minus_rho.den.clone();
                let tail_den = rho_den_pow.clone() * one_minus_rho.num.clone();
                if tail_num.shl(target_error_bits) <= tail_den {
                    break k;
                }
                k += 1;
                if k > 20000 {
                    return Err("BANANA_TRUNCATION_LIMIT".to_string());
                }
                rho_num_pow = rho_num_pow * rho.num.clone();
                rho_den_pow = rho_den_pow * rho.den.clone();
            }
        }
    };

    let order = pf.recurrence_polys.len() - 1;
    let init_len = trunc_n.min(order.max(2));
    let mut a = direct_initial_a(n, init_len);
    a.reserve(trunc_n + 1);

    // Unroll recurrence in exact integer arithmetic (since R_m(k) in Q[k], clear denominators per step)
    for k in a.len()..=trunc_n {
        let r0 = pf.recurrence_polys[0].eval_i64(k as i64);
        if r0.is_zero() {
            return Err(format!("BANANA_SINGULAR_AT_K:{}", k));
        }
        let mut rhs = BigRat::zero();
        for m in 1..=order {
            let rm = pf.recurrence_polys[m].eval_i64(k as i64);
            let term = rm * BigRat::new(a[k - m].clone(), BigInt::one());
            rhs = rhs - term;
        }
        let ak = rhs / r0;
        if !ak.den.is_one() || ak.num.is_negative() {
            return Err(format!("BANANA_NONINTEGRAL_AT_K:{}", k));
        }
        a.push(ak.num);
    }

    // Outward-rounded Horner evaluation in DyadicBall
    let t_ball = DyadicBall::from_rat(t, precision_bits);
    let mut acc = DyadicBall {
        lo: a[trunc_n].shl(precision_bits),
        hi: a[trunc_n].shl(precision_bits),
        prec: precision_bits,
    };
    for k in (0..trunc_n).rev() {
        acc = acc.mul(&t_ball);
        let ak_s = a[k].shl(precision_bits);
        acc.lo = acc.lo + ak_s.clone();
        acc.hi = acc.hi + ak_s;
    }

    // Exact geometric tail bound
    let tail_num = rho.num.pow_u32((trunc_n + 1) as u32) * one_minus_rho.den.clone();
    let tail_den = rho.den.pow_u32((trunc_n + 1) as u32) * one_minus_rho.num.clone();
    let tail_hi = ceil_div_pow2(&tail_num, &tail_den, precision_bits);

    Ok(BananaPeriodResult {
        pf,
        lower_m: acc.lo,
        upper_m: acc.hi + tail_hi,
        exp_e: -(precision_bits as i64),
        precision_bits,
        truncation_n: trunc_n,
    })
}
