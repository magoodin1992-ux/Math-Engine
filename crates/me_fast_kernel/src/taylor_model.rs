//! PR-004C (V2-DUD-04): Untrusted native Rust Validated Dyadic Taylor-Model
//! Definite Integral and Scalar/Vector ODE IVP Producer (Picard iteration +
//! Schauder epsilon-inflation).
//!
//! NEVER proof authority: every emitted certificate MUST be independently
//! replayed by `engine/math_cipher/taylor_model_checker.py`.

use std::collections::BTreeMap;

use crate::bigint::{BigInt, BigRat};
use crate::json::Json;

// ---------------------------------------------------------------------------
// Exact Outward-Rounded Dyadic Interval [lo * 2^(-prec), hi * 2^(-prec)]
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct DIv {
    lo: BigInt,
    hi: BigInt,
    prec: usize,
}

fn floor_div_pow2(num: &BigInt, den: &BigInt, prec: usize) -> BigInt {
    num.shl(prec).div_floor_pos(den)
}

fn ceil_div_pow2(num: &BigInt, den: &BigInt, prec: usize) -> BigInt {
    num.shl(prec).div_ceil_pos(den)
}

fn dyadic_json(m: &BigInt, e: i64) -> Json {
    let mut map = BTreeMap::new();
    map.insert("m".to_string(), Json::Int(m.clone()));
    map.insert("e".to_string(), Json::Int(BigInt::from_i64(e)));
    Json::Obj(map)
}

impl DIv {
    fn zero(prec: usize) -> Self {
        Self {
            lo: BigInt::zero(),
            hi: BigInt::zero(),
            prec,
        }
    }

    fn from_i64(v: i64, prec: usize) -> Self {
        let s = BigInt::from_i64(v).shl(prec);
        Self {
            lo: s.clone(),
            hi: s,
            prec,
        }
    }

    fn from_rat(q: &BigRat, prec: usize) -> Self {
        Self {
            lo: floor_div_pow2(&q.num, &q.den, prec),
            hi: ceil_div_pow2(&q.num, &q.den, prec),
            prec,
        }
    }

    fn add(&self, o: &Self) -> Self {
        Self {
            lo: self.lo.clone() + o.lo.clone(),
            hi: self.hi.clone() + o.hi.clone(),
            prec: self.prec,
        }
    }

    fn sub(&self, o: &Self) -> Self {
        Self {
            lo: self.lo.clone() - o.hi.clone(),
            hi: self.hi.clone() - o.lo.clone(),
            prec: self.prec,
        }
    }

    fn neg(&self) -> Self {
        Self {
            lo: -self.hi.clone(),
            hi: -self.lo.clone(),
            prec: self.prec,
        }
    }

    fn mul(&self, o: &Self) -> Self {
        let p = self.prec;
        let p1 = self.lo.clone() * o.lo.clone();
        let p2 = self.lo.clone() * o.hi.clone();
        let p3 = self.hi.clone() * o.lo.clone();
        let p4 = self.hi.clone() * o.hi.clone();
        let lo_raw = p1.clone().min(p2.clone()).min(p3.clone()).min(p4.clone());
        let hi_raw = p1.max(p2).max(p3).max(p4);
        Self {
            lo: lo_raw.shr_floor(p),
            hi: hi_raw.shr_ceil(p),
            prec: p,
        }
    }

    fn mul_int_div(&self, num: i64, den: u64) -> Self {
        if num == 0 {
            return Self::zero(self.prec);
        }
        let n = BigInt::from_i64(num);
        let d = BigInt::from_u64(den);
        let a = self.lo.clone() * n.clone();
        let b = self.hi.clone() * n;
        let (lo_r, hi_r) = if a <= b { (a, b) } else { (b, a) };
        Self {
            lo: lo_r.div_floor_pos(&d),
            hi: hi_r.div_ceil_pos(&d),
            prec: self.prec,
        }
    }

    fn inv(&self) -> Result<Self, String> {
        let p = self.prec;
        let two_2p = BigInt::one().shl(2 * p);
        if self.lo > BigInt::zero() {
            Ok(Self {
                lo: two_2p.div_floor_pos(&self.hi),
                hi: two_2p.div_ceil_pos(&self.lo),
                prec: p,
            })
        } else if self.hi < BigInt::zero() {
            let a = -self.hi.clone();
            let b = -self.lo.clone();
            Ok(Self {
                lo: -two_2p.div_ceil_pos(&a),
                hi: -two_2p.div_floor_pos(&b),
                prec: p,
            })
        } else {
            Err("TM_DIV_BY_ZERO_INTERVAL".to_string())
        }
    }

    fn pow_uint(&self, k: usize) -> Self {
        if k == 0 {
            return Self::from_i64(1, self.prec);
        }
        if k == 1 {
            return self.clone();
        }
        if k % 2 == 0 && !self.lo.is_zero() && self.lo.is_negative() && !self.hi.is_negative() {
            let m = self.lo.abs().max(self.hi.abs());
            let mut cur = Self {
                lo: m.clone(),
                hi: m,
                prec: self.prec,
            };
            let mut res = Self::from_i64(1, self.prec);
            let mut e = k;
            while e > 0 {
                if e & 1 == 1 {
                    res = res.mul(&cur);
                }
                e >>= 1;
                if e > 0 {
                    cur = cur.mul(&cur);
                }
            }
            return Self {
                lo: BigInt::zero(),
                hi: res.hi,
                prec: self.prec,
            };
        }
        let mut res = Self::from_i64(1, self.prec);
        let mut base = self.clone();
        let mut e = k;
        while e > 0 {
            if e & 1 == 1 {
                res = res.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        res
    }

    fn contains(&self, o: &Self) -> bool {
        self.lo <= o.lo && o.hi <= self.hi
    }

    fn mid(&self) -> BigInt {
        (self.lo.clone() + self.hi.clone()).shr_floor(1)
    }
}

fn factorial_bigint(n: usize) -> BigInt {
    let mut f = BigInt::one();
    for k in 2..=n {
        f = f * BigInt::from_u64(k as u64);
    }
    f
}

fn exp_dyadic_point(m_int: &BigInt, prec: usize) -> Result<DIv, String> {
    let x = BigRat::new(m_int.clone(), BigInt::one().shl(prec));
    let mut s = 0usize;
    let mut u = x;
    let half = BigRat::new(BigInt::one(), BigInt::from_i64(2));
    while u.abs() > half {
        u = u / BigRat::from_i64(2);
        s += 1;
        if s > 60 {
            return Err("TM_EXP_ARG_TOO_LARGE".to_string());
        }
    }
    let work_prec = prec + s + 24;
    let mut n = 12usize;
    let mut fact_n1 = factorial_bigint(n + 1);
    while fact_n1.bit_len() + n <= work_prec {
        for k in (n + 2)..=(n + 5) {
            fact_n1 = fact_n1 * BigInt::from_u64(k as u64);
        }
        n += 4;
        if n > 2000 {
            return Err("TM_EXP_ORDER_LIMIT".to_string());
        }
    }
    let u_iv = DIv::from_rat(&u, work_prec);
    let mut acc = DIv::from_i64(1, work_prec);
    let mut term = DIv::from_i64(1, work_prec);
    for k in 1..=n {
        term = term.mul(&u_iv).mul_int_div(1, k as u64);
        acc = acc.add(&term);
    }
    let abs_u = u.abs();
    let rem_num = BigInt::from_u64(2) * abs_u.num.pow_u32((n + 1) as u32);
    let rem_den = abs_u.den.pow_u32((n + 1) as u32) * fact_n1;
    let rem_hi = ceil_div_pow2(&rem_num, &rem_den, work_prec);
    acc.lo = acc.lo - rem_hi.clone();
    acc.hi = acc.hi + rem_hi;
    for _ in 0..s {
        acc = acc.mul(&acc);
    }
    let shift = work_prec - prec;
    Ok(DIv {
        lo: acc.lo.shr_floor(shift),
        hi: acc.hi.shr_ceil(shift),
        prec,
    })
}

fn exp_interval(iv: &DIv) -> Result<DIv, String> {
    let e_lo = exp_dyadic_point(&iv.lo, iv.prec)?;
    let e_hi = exp_dyadic_point(&iv.hi, iv.prec)?;
    Ok(DIv {
        lo: e_lo.lo,
        hi: e_hi.hi,
        prec: iv.prec,
    })
}

// ---------------------------------------------------------------------------
// Exact Dyadic Taylor Model on [-h, +h]
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct TM {
    coeffs: Vec<BigInt>, // len = deg + 1, scale 2^(-prec)
    rem: DIv,
    deg: usize,
    h: BigRat,
    prec: usize,
}

impl TM {
    fn from_const_iv(iv: &DIv, deg: usize, h: &BigRat) -> Self {
        let mid = iv.mid();
        let mut coeffs = vec![BigInt::zero(); deg + 1];
        coeffs[0] = mid.clone();
        let rem = DIv {
            lo: iv.lo.clone() - mid.clone(),
            hi: iv.hi.clone() - mid,
            prec: iv.prec,
        };
        Self {
            coeffs,
            rem,
            deg,
            h: h.clone(),
            prec: iv.prec,
        }
    }

    fn from_rat_const(q: &BigRat, deg: usize, h: &BigRat, prec: usize) -> Self {
        Self::from_const_iv(&DIv::from_rat(q, prec), deg, h)
    }

    fn var_t(m: &BigRat, deg: usize, h: &BigRat, prec: usize) -> Self {
        let m_iv = DIv::from_rat(m, prec);
        let mid = m_iv.mid();
        let mut coeffs = vec![BigInt::zero(); deg + 1];
        coeffs[0] = mid.clone();
        let mut rem = DIv {
            lo: m_iv.lo - mid.clone(),
            hi: m_iv.hi - mid,
            prec,
        };
        if deg >= 1 {
            coeffs[1] = BigInt::one().shl(prec);
        } else {
            let h_iv = DIv::from_rat(h, prec);
            rem = rem.add(&DIv {
                lo: -h_iv.hi.clone(),
                hi: h_iv.hi,
                prec,
            });
        }
        Self {
            coeffs,
            rem,
            deg,
            h: h.clone(),
            prec,
        }
    }

    fn h_powers(&self) -> Vec<DIv> {
        let h_iv = DIv::from_rat(&self.h, self.prec);
        let mut pows = Vec::with_capacity(2 * self.deg + 3);
        pows.push(DIv::from_i64(1, self.prec));
        for _ in 0..(2 * self.deg + 2) {
            let next = pows.last().unwrap().mul(&h_iv);
            pows.push(next);
        }
        pows
    }

    fn poly_range(&self, hpows: &[DIv]) -> DIv {
        let p = self.prec;
        let mut acc = DIv {
            lo: self.coeffs[0].clone(),
            hi: self.coeffs[0].clone(),
            prec: p,
        };
        for k in 1..=self.deg {
            if self.coeffs[k].is_zero() {
                continue;
            }
            let hk = &hpows[k].hi;
            let u_iv = if k % 2 == 0 {
                DIv {
                    lo: BigInt::zero(),
                    hi: hk.clone(),
                    prec: p,
                }
            } else {
                DIv {
                    lo: -hk.clone(),
                    hi: hk.clone(),
                    prec: p,
                }
            };
            let c_iv = DIv {
                lo: self.coeffs[k].clone(),
                hi: self.coeffs[k].clone(),
                prec: p,
            };
            acc = acc.add(&c_iv.mul(&u_iv));
        }
        acc
    }

    fn total_range(&self) -> DIv {
        let hp = self.h_powers();
        self.poly_range(&hp).add(&self.rem)
    }

    fn eval_right(&self) -> DIv {
        let p = self.prec;
        let h_iv = DIv::from_rat(&self.h, p);
        let mut acc = DIv {
            lo: self.coeffs[self.deg].clone(),
            hi: self.coeffs[self.deg].clone(),
            prec: p,
        };
        for k in (0..self.deg).rev() {
            acc = acc.mul(&h_iv);
            acc.lo = acc.lo + self.coeffs[k].clone();
            acc.hi = acc.hi + self.coeffs[k].clone();
        }
        acc.add(&self.rem)
    }

    fn add(&self, o: &Self) -> Self {
        let coeffs: Vec<BigInt> = self
            .coeffs
            .iter()
            .zip(o.coeffs.iter())
            .map(|(a, b)| a.clone() + b.clone())
            .collect();
        Self {
            coeffs,
            rem: self.rem.add(&o.rem),
            deg: self.deg,
            h: self.h.clone(),
            prec: self.prec,
        }
    }

    fn sub(&self, o: &Self) -> Self {
        let coeffs: Vec<BigInt> = self
            .coeffs
            .iter()
            .zip(o.coeffs.iter())
            .map(|(a, b)| a.clone() - b.clone())
            .collect();
        Self {
            coeffs,
            rem: self.rem.sub(&o.rem),
            deg: self.deg,
            h: self.h.clone(),
            prec: self.prec,
        }
    }

    fn neg(&self) -> Self {
        Self {
            coeffs: self.coeffs.iter().map(|c| -c.clone()).collect(),
            rem: self.rem.neg(),
            deg: self.deg,
            h: self.h.clone(),
            prec: self.prec,
        }
    }

    fn scale_iv(&self, s: &DIv) -> Self {
        let p = self.prec;
        let hp = self.h_powers();
        let s_mid = s.mid();
        let s_err = DIv {
            lo: s.lo.clone() - s_mid.clone(),
            hi: s.hi.clone() - s_mid.clone(),
            prec: p,
        };
        let mut new_c = vec![BigInt::zero(); self.deg + 1];
        let mut rem = s_err.mul(&self.poly_range(&hp)).add(&s.mul(&self.rem));
        let unit = DIv {
            lo: BigInt::zero(),
            hi: BigInt::one(),
            prec: p,
        };
        for k in 0..=self.deg {
            let raw = s_mid.clone() * self.coeffs[k].clone();
            let q = raw.shr_floor(p);
            let res = raw - q.shl(p);
            new_c[k] = q;
            if !res.is_zero() {
                if k == 0 {
                    rem = rem.add(&unit);
                } else if k % 2 == 0 {
                    rem = rem.add(&unit.mul(&DIv {
                        lo: BigInt::zero(),
                        hi: hp[k].hi.clone(),
                        prec: p,
                    }));
                } else {
                    rem = rem.add(&unit.mul(&DIv {
                        lo: -hp[k].hi.clone(),
                        hi: hp[k].hi.clone(),
                        prec: p,
                    }));
                }
            }
        }
        Self {
            coeffs: new_c,
            rem,
            deg: self.deg,
            h: self.h.clone(),
            prec: p,
        }
    }

    fn mul(&self, o: &Self) -> Self {
        let p = self.prec;
        let d = self.deg;
        let hp = self.h_powers();
        let mut conv = vec![BigInt::zero(); 2 * d + 1];
        for i in 0..=d {
            if self.coeffs[i].is_zero() {
                continue;
            }
            for j in 0..=d {
                if !o.coeffs[j].is_zero() {
                    conv[i + j] = conv[i + j].clone() + self.coeffs[i].clone() * o.coeffs[j].clone();
                }
            }
        }
        let mut new_c = vec![BigInt::zero(); d + 1];
        let mut rem = self
            .poly_range(&hp)
            .mul(&o.rem)
            .add(&o.poly_range(&hp).mul(&self.rem))
            .add(&self.rem.mul(&o.rem));
        let unit = DIv {
            lo: BigInt::zero(),
            hi: BigInt::one(),
            prec: p,
        };
        for k in 0..=d {
            let q = conv[k].shr_floor(p);
            let res = conv[k].clone() - q.shl(p);
            new_c[k] = q;
            if !res.is_zero() {
                if k == 0 {
                    rem = rem.add(&unit);
                } else if k % 2 == 0 {
                    rem = rem.add(&unit.mul(&DIv {
                        lo: BigInt::zero(),
                        hi: hp[k].hi.clone(),
                        prec: p,
                    }));
                } else {
                    rem = rem.add(&unit.mul(&DIv {
                        lo: -hp[k].hi.clone(),
                        hi: hp[k].hi.clone(),
                        prec: p,
                    }));
                }
            }
        }
        for k in (d + 1)..=(2 * d) {
            if conv[k].is_zero() {
                continue;
            }
            let c_iv = DIv {
                lo: conv[k].shr_floor(p),
                hi: conv[k].shr_ceil(p),
                prec: p,
            };
            let u_iv = if k % 2 == 0 {
                DIv {
                    lo: BigInt::zero(),
                    hi: hp[k].hi.clone(),
                    prec: p,
                }
            } else {
                DIv {
                    lo: -hp[k].hi.clone(),
                    hi: hp[k].hi.clone(),
                    prec: p,
                }
            };
            rem = rem.add(&c_iv.mul(&u_iv));
        }
        Self {
            coeffs: new_c,
            rem,
            deg: d,
            h: self.h.clone(),
            prec: p,
        }
    }

    fn pow_uint(&self, k: usize) -> Self {
        if k == 0 {
            return Self::from_rat_const(&BigRat::one(), self.deg, &self.h, self.prec);
        }
        if k == 1 {
            return self.clone();
        }
        let mut res = Self::from_rat_const(&BigRat::one(), self.deg, &self.h, self.prec);
        let mut base = self.clone();
        let mut e = k;
        while e > 0 {
            if e & 1 == 1 {
                res = res.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        res
    }

    fn inv(&self) -> Result<Self, String> {
        let p = self.prec;
        let d = self.deg;
        if self.coeffs[0].is_zero() {
            return Err("TM_INV_ZERO_CENTER".to_string());
        }
        let c0_iv = DIv {
            lo: self.coeffs[0].clone(),
            hi: self.coeffs[0].clone(),
            prec: p,
        };
        let inv_c0 = c0_iv.inv()?;
        let mut sh_c = self.coeffs.clone();
        sh_c[0] = BigInt::zero();
        let w = Self {
            coeffs: sh_c,
            rem: self.rem.clone(),
            deg: d,
            h: self.h.clone(),
            prec: p,
        }
        .scale_iv(&inv_c0);
        let w_rng = w.total_range();
        let denom_rng = DIv::from_i64(1, p).add(&w_rng);
        let inv_denom = denom_rng.inv()?;

        let neg_w = w.neg();
        let mut acc = Self::from_rat_const(&BigRat::one(), d, &self.h, p);
        let mut pw = Self::from_rat_const(&BigRat::one(), d, &self.h, p);
        for _ in 1..=d {
            pw = pw.mul(&neg_w);
            acc = acc.add(&pw);
        }
        let tail = w_rng.neg().pow_uint(d + 1).mul(&inv_denom);
        acc.rem = acc.rem.add(&tail);
        Ok(acc.scale_iv(&inv_c0))
    }

    fn exp(&self) -> Result<Self, String> {
        let p = self.prec;
        let d = self.deg;
        let e0 = exp_dyadic_point(&self.coeffs[0], p)?;
        let mut sh_c = self.coeffs.clone();
        sh_c[0] = BigInt::zero();
        let w = Self {
            coeffs: sh_c,
            rem: self.rem.clone(),
            deg: d,
            h: self.h.clone(),
            prec: p,
        };
        let w_rng = w.total_range();

        let mut acc = Self::from_rat_const(&BigRat::one(), d, &self.h, p);
        let mut pw = Self::from_rat_const(&BigRat::one(), d, &self.h, p);
        let mut fact = BigInt::one();
        for k in 1..=d {
            pw = pw.mul(&w);
            fact = fact * BigInt::from_u64(k as u64);
            let inv_f = DIv::from_rat(&BigRat::new(BigInt::one(), fact.clone()), p);
            acc = acc.add(&pw.scale_iv(&inv_f));
        }
        let theta_w = DIv {
            lo: BigInt::zero().min(w_rng.lo.clone()),
            hi: BigInt::zero().max(w_rng.hi.clone()),
            prec: p,
        };
        let exp_theta = exp_interval(&theta_w)?;
        let fact_next = fact * BigInt::from_u64((d + 1) as u64);
        let inv_fn = DIv::from_rat(&BigRat::new(BigInt::one(), fact_next), p);
        let tail = w_rng.pow_uint(d + 1).mul(&inv_fn).mul(&exp_theta);
        acc.rem = acc.rem.add(&tail);
        Ok(acc.scale_iv(&e0))
    }

    fn integrate_full(&self) -> DIv {
        let p = self.prec;
        let hp = self.h_powers();
        let mut acc = DIv::zero(p);
        for k in (0..=self.deg).step_by(2) {
            if self.coeffs[k].is_zero() {
                continue;
            }
            let c_iv = DIv {
                lo: self.coeffs[k].clone(),
                hi: self.coeffs[k].clone(),
                prec: p,
            };
            acc = acc.add(&c_iv.mul_int_div(2, (k + 1) as u64).mul(&hp[k + 1]));
        }
        let two_h = DIv::from_rat(&(self.h.clone() * BigRat::from_i64(2)), p);
        acc.add(&two_h.mul(&self.rem))
    }

    fn integrate_from_left(&self, init_box: &DIv) -> Self {
        let p = self.prec;
        let d = self.deg;
        let hp = self.h_powers();
        let two_h = DIv::from_rat(&(self.h.clone() * BigRat::from_i64(2)), p);
        let mut rem = DIv {
            lo: BigInt::zero(),
            hi: two_h.hi,
            prec: p,
        }
        .mul(&self.rem);
        let mut new_c = vec![BigInt::zero(); d + 1];

        let mut c0_iv = init_box.clone();
        for k in 0..=d {
            if self.coeffs[k].is_zero() {
                continue;
            }
            let ck = if k % 2 == 0 {
                self.coeffs[k].clone()
            } else {
                -self.coeffs[k].clone()
            };
            let t = DIv {
                lo: ck.clone(),
                hi: ck,
                prec: p,
            }
            .mul_int_div(1, (k + 1) as u64)
            .mul(&hp[k + 1]);
            c0_iv = c0_iv.add(&t);
        }
        let mid0 = c0_iv.mid();
        new_c[0] = mid0.clone();
        rem = rem.add(&DIv {
            lo: c0_iv.lo - mid0.clone(),
            hi: c0_iv.hi - mid0,
            prec: p,
        });

        for k in 0..d {
            if self.coeffs[k].is_zero() {
                continue;
            }
            let q_iv = DIv {
                lo: self.coeffs[k].clone(),
                hi: self.coeffs[k].clone(),
                prec: p,
            }
            .mul_int_div(1, (k + 1) as u64);
            let q_mid = q_iv.mid();
            new_c[k + 1] = q_mid.clone();
            let q_err = DIv {
                lo: q_iv.lo - q_mid.clone(),
                hi: q_iv.hi - q_mid,
                prec: p,
            };
            if !q_err.lo.is_zero() || !q_err.hi.is_zero() {
                if (k + 1) % 2 == 0 {
                    rem = rem.add(&q_err.mul(&DIv {
                        lo: BigInt::zero(),
                        hi: hp[k + 1].hi.clone(),
                        prec: p,
                    }));
                } else {
                    rem = rem.add(&q_err.mul(&DIv {
                        lo: -hp[k + 1].hi.clone(),
                        hi: hp[k + 1].hi.clone(),
                        prec: p,
                    }));
                }
            }
        }
        if !self.coeffs[d].is_zero() {
            let qd = DIv {
                lo: self.coeffs[d].clone(),
                hi: self.coeffs[d].clone(),
                prec: p,
            }
            .mul_int_div(1, (d + 1) as u64);
            if (d + 1) % 2 == 0 {
                rem = rem.add(&qd.mul(&DIv {
                    lo: BigInt::zero(),
                    hi: hp[d + 1].hi.clone(),
                    prec: p,
                }));
            } else {
                rem = rem.add(&qd.mul(&DIv {
                    lo: -hp[d + 1].hi.clone(),
                    hi: hp[d + 1].hi.clone(),
                    prec: p,
                }));
            }
        }
        Self {
            coeffs: new_c,
            rem,
            deg: d,
            h: self.h.clone(),
            prec: p,
        }
    }
}

// ---------------------------------------------------------------------------
// Definite Integral Evaluator
// ---------------------------------------------------------------------------

fn eval_expr_tm(expr: &Json, t_tm: &TM) -> Result<TM, String> {
    let obj = expr.as_obj()?;
    let op = obj.get("op").ok_or("TM_OP")?.as_str()?;
    match op {
        "var" => Ok(t_tm.clone()),
        "const" => {
            let v = obj.get("value").ok_or("TM_VAL")?.as_rat()?;
            Ok(TM::from_rat_const(&v, t_tm.deg, &t_tm.h, t_tm.prec))
        }
        "neg" => Ok(eval_expr_tm(obj.get("arg").ok_or("TM_ARG")?, t_tm)?.neg()),
        "add" | "sub" | "mul" | "div" => {
            let args = obj.get("args").ok_or("TM_ARGS")?.as_arr()?;
            if args.len() != 2 {
                return Err("TM_BIN_ARITY".to_string());
            }
            let a = eval_expr_tm(&args[0], t_tm)?;
            let b = eval_expr_tm(&args[1], t_tm)?;
            match op {
                "add" => Ok(a.add(&b)),
                "sub" => Ok(a.sub(&b)),
                "mul" => Ok(a.mul(&b)),
                _ => Ok(a.mul(&b.inv()?)),
            }
        }
        "pow" => {
            let a = eval_expr_tm(obj.get("arg").ok_or("TM_ARG")?, t_tm)?;
            let e = obj.get("exp").ok_or("TM_EXP")?.as_usize()?;
            Ok(a.pow_uint(e))
        }
        "exp" => {
            let a = eval_expr_tm(obj.get("arg").ok_or("TM_ARG")?, t_tm)?;
            a.exp()
        }
        _ => Err(format!("TM_UNKNOWN_EXPR_OP:{}", op)),
    }
}

// ---------------------------------------------------------------------------
// ODE Polynomial RHS Evaluator
// ---------------------------------------------------------------------------

type OdePoly = Vec<(Vec<usize>, BigRat)>;

fn parse_ode_poly(v: &Json, nvars: usize) -> Result<OdePoly, String> {
    let arr = v.as_arr()?;
    let mut out = Vec::with_capacity(arr.len());
    for t in arr {
        let obj = t.as_obj()?;
        let earr = obj.get("exp").ok_or("TM_EXP")?.as_arr()?;
        if earr.len() != nvars {
            return Err("TM_ODE_EXP_LEN".to_string());
        }
        let mut exp = Vec::with_capacity(nvars);
        for e in earr {
            exp.push(e.as_usize()?);
        }
        let c = obj.get("coeff").ok_or("TM_COEFF")?.as_rat()?;
        if !c.is_zero() {
            out.push((exp, c));
        }
    }
    Ok(out)
}

fn eval_ode_rhs(poly: &OdePoly, vars: &[TM], deg: usize, h: &BigRat, prec: usize) -> TM {
    let mut acc = TM::from_rat_const(&BigRat::zero(), deg, h, prec);
    for (exp, c) in poly {
        let mut prod = TM::from_rat_const(c, deg, h, prec);
        for (v_tm, &e) in vars.iter().zip(exp.iter()) {
            if e > 0 {
                prod = prod.mul(&v_tm.pow_uint(e));
            }
        }
        acc = acc.add(&prod);
    }
    acc
}

// ---------------------------------------------------------------------------
// Dispatcher
// ---------------------------------------------------------------------------

pub fn dispatch(op: &str, obj: &BTreeMap<String, Json>) -> Option<Result<Json, String>> {
    match op {
        "definite_integral" => Some(handle_definite_integral(obj)),
        "ode_ivp" => Some(handle_ode_ivp(obj)),
        _ => None,
    }
}

fn handle_definite_integral(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let expr = obj.get("expr").ok_or("TM_MISSING_EXPR")?;
    let a = obj.get("a").ok_or("TM_MISSING_A")?.as_rat()?;
    let b = obj.get("b").ok_or("TM_MISSING_B")?.as_rat()?;
    if a >= b {
        return Err("TM_DOMAIN_ORDER".to_string());
    }
    let deg = obj.get("degree").map(|v| v.as_usize()).transpose()?.unwrap_or(20);
    let prec = obj.get("precision_bits").map(|v| v.as_usize()).transpose()?.unwrap_or(192);
    let num_pieces = obj.get("num_pieces").map(|v| v.as_usize()).transpose()?.unwrap_or(16);
    if num_pieces == 0 || deg == 0 || prec < 64 {
        return Err("TM_INVALID_PARAMS".to_string());
    }

    let step = (b.clone() - a.clone()) / BigRat::from_i64(num_pieces as i64);
    let mut part = Vec::with_capacity(num_pieces + 1);
    for i in 0..num_pieces {
        part.push(a.clone() + step.clone() * BigRat::from_i64(i as i64));
    }
    part.push(b.clone());

    let mut pieces_json = Vec::with_capacity(num_pieces);
    let mut total_iv = DIv::zero(prec);
    let neg_prec = -(prec as i64);

    for i in 0..num_pieces {
        let x0 = &part[i];
        let x1 = &part[i + 1];
        let m = (x0.clone() + x1.clone()) / BigRat::from_i64(2);
        let h = (x1.clone() - x0.clone()) / BigRat::from_i64(2);
        let t_tm = TM::var_t(&m, deg, &h, prec);
        let res_tm = eval_expr_tm(expr, &t_tm)?;

        // Symmetric remainder delta >= max(|lo|, |hi|) + 2 ULPs safety margin
        let delta_m = res_tm.rem.lo.abs().max(res_tm.rem.hi.abs()) + BigInt::from_u64(4);
        let sym_tm = TM {
            coeffs: res_tm.coeffs.clone(),
            rem: DIv {
                lo: -delta_m.clone(),
                hi: delta_m.clone(),
                prec,
            },
            deg,
            h: h.clone(),
            prec,
        };
        total_iv = total_iv.add(&sym_tm.integrate_full());

        let mut pmap = BTreeMap::new();
        pmap.insert(
            "coeffs".to_string(),
            Json::Arr(res_tm.coeffs.iter().map(|c| dyadic_json(c, neg_prec)).collect()),
        );
        pmap.insert("delta".to_string(), dyadic_json(&delta_m, neg_prec));
        pieces_json.push(Json::Obj(pmap));
    }

    let mut claim = BTreeMap::new();
    claim.insert("kind".to_string(), Json::Str("definite_integral".to_string()));
    claim.insert("expr".to_string(), expr.clone());
    claim.insert("a".to_string(), Json::rat(&a));
    claim.insert("b".to_string(), Json::rat(&b));
    claim.insert("lower".to_string(), dyadic_json(&total_iv.lo, neg_prec));
    claim.insert("upper".to_string(), dyadic_json(&total_iv.hi, neg_prec));

    let mut witness = BTreeMap::new();
    witness.insert("degree".to_string(), Json::Int(BigInt::from_u64(deg as u64)));
    witness.insert("precision_bits".to_string(), Json::Int(BigInt::from_u64(prec as u64)));
    witness.insert("partition".to_string(), Json::Arr(part.iter().map(Json::rat).collect()));
    witness.insert("pieces".to_string(), Json::Arr(pieces_json));

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("claim".to_string(), Json::Obj(claim));
    out.insert("witness".to_string(), Json::Obj(witness));
    Ok(Json::Obj(out))
}

fn handle_ode_ivp(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let dim = obj.get("dim").ok_or("TM_MISSING_DIM")?.as_usize()?;
    let rhs_arr = obj.get("rhs").ok_or("TM_MISSING_RHS")?.as_arr()?;
    let y0_arr = obj.get("y0").ok_or("TM_MISSING_Y0")?.as_arr()?;
    if dim == 0 || rhs_arr.len() != dim || y0_arr.len() != dim {
        return Err("TM_ODE_DIM_MISMATCH".to_string());
    }
    let t0 = obj.get("t0").ok_or("TM_MISSING_T0")?.as_rat()?;
    let t_end = obj.get("t_end").ok_or("TM_MISSING_TEND")?.as_rat()?;
    if t0 >= t_end {
        return Err("TM_ODE_TIME_ORDER".to_string());
    }
    let deg = obj.get("degree").map(|v| v.as_usize()).transpose()?.unwrap_or(14);
    let prec = obj.get("precision_bits").map(|v| v.as_usize()).transpose()?.unwrap_or(160);
    let num_steps = obj.get("num_steps").map(|v| v.as_usize()).transpose()?.unwrap_or(16);

    let mut rhs_polys = Vec::with_capacity(dim);
    for p in rhs_arr {
        rhs_polys.push(parse_ode_poly(p, 1 + dim)?);
    }
    let mut y0_rats = Vec::with_capacity(dim);
    for y in y0_arr {
        y0_rats.push(y.as_rat()?);
    }

    let step = (t_end.clone() - t0.clone()) / BigRat::from_i64(num_steps as i64);
    let mut part = Vec::with_capacity(num_steps + 1);
    for i in 0..num_steps {
        part.push(t0.clone() + step.clone() * BigRat::from_i64(i as i64));
    }
    part.push(t_end.clone());

    let mut cur_box: Vec<DIv> = y0_rats.iter().map(|y| DIv::from_rat(y, prec)).collect();
    let mut steps_json = Vec::with_capacity(num_steps);
    let neg_prec = -(prec as i64);

    for i in 0..num_steps {
        let tau0 = &part[i];
        let tau1 = &part[i + 1];
        let m = (tau0.clone() + tau1.clone()) / BigRat::from_i64(2);
        let h = (tau1.clone() - tau0.clone()) / BigRat::from_i64(2);
        let t_tm = TM::var_t(&m, deg, &h, prec);

        // 1. Polynomial Picard iteration (d + 1 sweeps) to compute exact degree-d Taylor polynomial!
        let mut poly_tms: Vec<TM> = (0..dim)
            .map(|c| TM::from_const_iv(&cur_box[c], deg, &h))
            .collect();
        for _iter in 0..=(deg + 1) {
            let mut vars = Vec::with_capacity(1 + dim);
            vars.push(t_tm.clone());
            for c in 0..dim {
                // Zero out remainder during pure polynomial Picard sweep
                let mut pure_p = poly_tms[c].clone();
                pure_p.rem = DIv::zero(prec);
                vars.push(pure_p);
            }
            let mut next_tms = Vec::with_capacity(dim);
            for c in 0..dim {
                let f_tm = eval_ode_rhs(&rhs_polys[c], &vars, deg, &h, prec);
                next_tms.push(f_tm.integrate_from_left(&cur_box[c]));
            }
            poly_tms = next_tms;
        }

        // 2. Schauder / Picard-Lindelof epsilon-inflation to find strictly contracting remainder box!
        let mut rems: Vec<DIv> = poly_tms
            .iter()
            .map(|tm| {
                let rad = tm.rem.lo.abs().max(tm.rem.hi.abs()) + BigInt::from_u64(16);
                let inflated = rad.clone() * BigInt::from_u64(2);
                DIv {
                    lo: -inflated.clone(),
                    hi: inflated,
                    prec,
                }
            })
            .collect();

        let mut contracted = false;
        let mut cand_tms = Vec::new();
        for _inflate in 0..24 {
            cand_tms = (0..dim)
                .map(|c| TM {
                    coeffs: poly_tms[c].coeffs.clone(),
                    rem: rems[c].clone(),
                    deg,
                    h: h.clone(),
                    prec,
                })
                .collect();
            let mut vars = Vec::with_capacity(1 + dim);
            vars.push(t_tm.clone());
            vars.extend(cand_tms.iter().cloned());

            let mut all_ok = true;
            let mut new_rems = Vec::with_capacity(dim);
            for c in 0..dim {
                let f_tm = eval_ode_rhs(&rhs_polys[c], &vars, deg, &h, prec);
                let picard = f_tm.integrate_from_left(&cur_box[c]);
                let diff = picard.sub(&TM {
                    coeffs: cand_tms[c].coeffs.clone(),
                    rem: DIv::zero(prec),
                    deg,
                    h: h.clone(),
                    prec,
                });
                let diff_rng = diff.total_range();
                if !rems[c].contains(&diff_rng) {
                    all_ok = false;
                    // Inflate symmetrically around diff_rng
                    let lo_m = diff_rng.lo.clone().min(rems[c].lo.clone());
                    let hi_m = diff_rng.hi.clone().max(rems[c].hi.clone());
                    let w = (hi_m.clone() - lo_m.clone()).max(BigInt::from_u64(16));
                    let pad = w.shr_ceil(1) + BigInt::from_u64(16);
                    new_rems.push(DIv {
                        lo: lo_m - pad.clone(),
                        hi: hi_m + pad,
                        prec,
                    });
                } else {
                    new_rems.push(rems[c].clone());
                }
            }
            if all_ok {
                contracted = true;
                break;
            }
            rems = new_rems;
        }
        if !contracted {
            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("UNRESOLVED".to_string()));
            out.insert(
                "reason".to_string(),
                Json::Str(format!("TM_ODE_CONTRACTION_FAILED_AT_STEP:{}", i)),
            );
            return Ok(Json::Obj(out));
        }

        // Advance initial box to right endpoint +h and serialize step!
        let mut step_arr = Vec::with_capacity(dim);
        let mut next_box = Vec::with_capacity(dim);
        for c in 0..dim {
            next_box.push(cand_tms[c].eval_right());
            let mut smap = BTreeMap::new();
            smap.insert(
                "coeffs".to_string(),
                Json::Arr(cand_tms[c].coeffs.iter().map(|v| dyadic_json(v, neg_prec)).collect()),
            );
            smap.insert("rem_lo".to_string(), dyadic_json(&cand_tms[c].rem.lo, neg_prec));
            smap.insert("rem_hi".to_string(), dyadic_json(&cand_tms[c].rem.hi, neg_prec));
            step_arr.push(Json::Obj(smap));
        }
        cur_box = next_box;
        steps_json.push(Json::Arr(step_arr));
    }

    let encs_json: Vec<Json> = cur_box
        .iter()
        .map(|iv| {
            let mut m = BTreeMap::new();
            m.insert("lower".to_string(), dyadic_json(&iv.lo, neg_prec));
            m.insert("upper".to_string(), dyadic_json(&iv.hi, neg_prec));
            Json::Obj(m)
        })
        .collect();

    let mut claim = BTreeMap::new();
    claim.insert("kind".to_string(), Json::Str("ode_ivp".to_string()));
    claim.insert("dim".to_string(), Json::Int(BigInt::from_u64(dim as u64)));
    claim.insert("rhs".to_string(), obj.get("rhs").unwrap().clone());
    claim.insert("t0".to_string(), Json::rat(&t0));
    claim.insert("t_end".to_string(), Json::rat(&t_end));
    claim.insert("y0".to_string(), obj.get("y0").unwrap().clone());
    claim.insert("enclosures".to_string(), Json::Arr(encs_json));

    let mut witness = BTreeMap::new();
    witness.insert("degree".to_string(), Json::Int(BigInt::from_u64(deg as u64)));
    witness.insert("precision_bits".to_string(), Json::Int(BigInt::from_u64(prec as u64)));
    witness.insert("partition".to_string(), Json::Arr(part.iter().map(Json::rat).collect()));
    witness.insert("steps".to_string(), Json::Arr(steps_json));

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("claim".to_string(), Json::Obj(claim));
    out.insert("witness".to_string(), Json::Obj(witness));
    Ok(Json::Obj(out))
}
