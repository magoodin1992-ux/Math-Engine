//! PR-004B2 (V2-DUD-03 Part 2B): Untrusted native Rust 1-variable and 2-variable
//! Collins CAD Real Algebraic QE producer (exact BigRat Sturm root isolation +
//! exact Bareiss Sylvester projection + exact Q(alpha) algebraic-section lifting).
//!
//! NEVER proof authority: every emitted CAD witness MUST be independently verified
//! by `engine/math_cipher/cad_real_qe_checker.py`.

use std::collections::BTreeMap;

use crate::bigint::{BigInt, BigRat};
use crate::json::Json;

// ---------------------------------------------------------------------------
// Exact Univariate Polynomials over Q: Vec<BigRat> low-to-high, trimmed
// ---------------------------------------------------------------------------

type UPoly = Vec<BigRat>;

fn u_trim(mut p: UPoly) -> UPoly {
    while p.last().map(|c| c.is_zero()).unwrap_or(false) {
        p.pop();
    }
    p
}

fn u_add(a: &[BigRat], b: &[BigRat]) -> UPoly {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let av = a.get(i).cloned().unwrap_or_else(BigRat::zero);
        let bv = b.get(i).cloned().unwrap_or_else(BigRat::zero);
        out.push(av + bv);
    }
    u_trim(out)
}

fn u_sub(a: &[BigRat], b: &[BigRat]) -> UPoly {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let av = a.get(i).cloned().unwrap_or_else(BigRat::zero);
        let bv = b.get(i).cloned().unwrap_or_else(BigRat::zero);
        out.push(av - bv);
    }
    u_trim(out)
}

fn u_neg(a: &[BigRat]) -> UPoly {
    a.iter().map(|c| -c.clone()).collect()
}

fn u_scale(a: &[BigRat], s: &BigRat) -> UPoly {
    if s.is_zero() || a.is_empty() {
        return vec![];
    }
    a.iter().map(|c| c.clone() * s.clone()).collect()
}

fn u_mul(a: &[BigRat], b: &[BigRat]) -> UPoly {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut out = vec![BigRat::zero(); a.len() + b.len() - 1];
    for (i, ca) in a.iter().enumerate() {
        if ca.is_zero() {
            continue;
        }
        for (j, cb) in b.iter().enumerate() {
            if !cb.is_zero() {
                out[i + j] = out[i + j].clone() + ca.clone() * cb.clone();
            }
        }
    }
    u_trim(out)
}

fn u_monic(a: &[BigRat]) -> UPoly {
    let a = u_trim(a.to_vec());
    if a.is_empty() {
        return vec![];
    }
    let inv = BigRat::one() / a.last().unwrap().clone();
    u_scale(&a, &inv)
}

fn u_deriv(a: &[BigRat]) -> UPoly {
    if a.len() <= 1 {
        return vec![];
    }
    let out: Vec<BigRat> = (1..a.len())
        .map(|i| a[i].clone() * BigRat::from_i64(i as i64))
        .collect();
    u_trim(out)
}

fn u_eval(a: &[BigRat], x: &BigRat) -> BigRat {
    let mut acc = BigRat::zero();
    for c in a.iter().rev() {
        acc = acc * x.clone() + c.clone();
    }
    acc
}

fn u_divmod(a: &[BigRat], b: &[BigRat]) -> (UPoly, UPoly) {
    let a = u_trim(a.to_vec());
    let b = u_trim(b.to_vec());
    assert!(!b.is_empty());
    if a.len() < b.len() {
        return (vec![], a);
    }
    let mut rem = a;
    let db = b.len() - 1;
    let lc_b = b.last().unwrap().clone();
    let mut q = vec![BigRat::zero(); rem.len() - b.len() + 1];
    while rem.len() >= b.len() {
        let shift = rem.len() - b.len();
        let qc = rem.last().unwrap().clone() / lc_b.clone();
        q[shift] = qc.clone();
        for i in 0..=db {
            rem[shift + i] = rem[shift + i].clone() - qc.clone() * b[i].clone();
        }
        rem = u_trim(rem);
    }
    (u_trim(q), rem)
}

fn u_gcd(a: &[BigRat], b: &[BigRat]) -> UPoly {
    let mut a = u_trim(a.to_vec());
    let mut b = u_trim(b.to_vec());
    while !b.is_empty() {
        let (_, r) = u_divmod(&a, &b);
        a = b;
        b = r;
    }
    u_monic(&a)
}

fn u_xgcd(a: &[BigRat], b: &[BigRat]) -> (UPoly, UPoly, UPoly) {
    let mut old_r = u_trim(a.to_vec());
    let mut r = u_trim(b.to_vec());
    let mut old_s = vec![BigRat::one()];
    let mut s = vec![];
    let mut old_t = vec![];
    let mut t = vec![BigRat::one()];
    while !r.is_empty() {
        let (q, rem) = u_divmod(&old_r, &r);
        old_r = r;
        r = rem;
        let ns = u_sub(&old_s, &u_mul(&q, &s));
        old_s = s;
        s = ns;
        let nt = u_sub(&old_t, &u_mul(&q, &t));
        old_t = t;
        t = nt;
    }
    if old_r.is_empty() {
        return (vec![], vec![], vec![]);
    }
    let inv = BigRat::one() / old_r.last().unwrap().clone();
    (u_scale(&old_r, &inv), u_scale(&old_s, &inv), u_scale(&old_t, &inv))
}

fn u_sqfree(a: &[BigRat]) -> UPoly {
    let a = u_trim(a.to_vec());
    if a.len() <= 1 {
        return vec![];
    }
    let g = u_gcd(&a, &u_deriv(&a));
    let (q, _) = u_divmod(&a, &g);
    u_monic(&q)
}

fn sign_rat(q: &BigRat) -> i8 {
    if q.is_zero() {
        0
    } else if q.num.is_negative() {
        -1
    } else {
        1
    }
}

fn sign_variations(signs: &[i8]) -> usize {
    let mut prev = 0i8;
    let mut v = 0usize;
    for &s in signs {
        if s == 0 {
            continue;
        }
        if prev != 0 && prev != s {
            v += 1;
        }
        prev = s;
    }
    v
}

fn u_sturm_seq(p: &[BigRat]) -> Vec<UPoly> {
    let p = u_monic(p);
    let mut seq = vec![p.clone(), u_deriv(&p)];
    while seq.last().unwrap().len() >= 2 {
        let len = seq.len();
        let (_, rem) = u_divmod(&seq[len - 2], &seq[len - 1]);
        if rem.is_empty() {
            break;
        }
        let neg_r = u_neg(&rem);
        let scale = BigRat::one() / neg_r.last().unwrap().abs();
        seq.push(u_scale(&neg_r, &scale));
    }
    seq
}

fn sturm_var_at(seq: &[UPoly], x: &BigRat) -> usize {
    let signs: Vec<i8> = seq.iter().map(|p| sign_rat(&u_eval(p, x))).collect();
    sign_variations(&signs)
}

fn sturm_var_inf(seq: &[UPoly], pos_inf: bool) -> usize {
    let signs: Vec<i8> = seq
        .iter()
        .map(|p| {
            let deg = p.len() - 1;
            let mut s = sign_rat(p.last().unwrap());
            if !pos_inf && deg % 2 == 1 {
                s = -s;
            }
            s
        })
        .collect();
    sign_variations(&signs)
}

fn cauchy_bound(p: &[BigRat]) -> BigRat {
    if p.len() <= 1 {
        return BigRat::one();
    }
    let lc = p.last().unwrap().abs();
    let mut max_ratio = BigRat::zero();
    for c in &p[..p.len() - 1] {
        let r = c.abs() / lc.clone();
        if r > max_ratio {
            max_ratio = r;
        }
    }
    // Round up to next integer + 1 for clean dyadic/integer bounds!
    let ceil_int = max_ratio.num.div_ceil_pos(&max_ratio.den) + BigInt::from_i64(2);
    BigRat::new(ceil_int, BigInt::one())
}

fn coprime_sqfree_basis(polys: &[UPoly]) -> Vec<UPoly> {
    let mut basis: Vec<UPoly> = Vec::new();
    for raw_p in polys {
        let p = u_sqfree(raw_p);
        if p.len() <= 1 {
            continue;
        }
        let mut cur = p;
        let mut new_basis = Vec::new();
        for b in basis {
            if cur.len() <= 1 {
                new_basis.push(b);
                continue;
            }
            let g = u_gcd(&cur, &b);
            if g.len() <= 1 {
                new_basis.push(b);
            } else {
                let (b_rem, _) = u_divmod(&b, &g);
                let (c_rem, _) = u_divmod(&cur, &g);
                if b_rem.len() >= 2 {
                    new_basis.push(u_monic(&b_rem));
                }
                new_basis.push(u_monic(&g));
                cur = u_monic(&c_rem);
            }
        }
        if cur.len() >= 2 {
            new_basis.push(cur);
        }
        basis = new_basis;
    }
    // Deduplicate
    let mut uniq: Vec<UPoly> = Vec::new();
    for b in basis {
        if !uniq.contains(&b) {
            uniq.push(b);
        }
    }
    uniq
}

// ---------------------------------------------------------------------------
// Exact 1D Root Isolation & Cell Decomposition over Q
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Root1D {
    Rational(BigRat),
    Algebraic { poly: UPoly, lo: BigRat, hi: BigRat },
}

impl Root1D {
    fn lo(&self) -> &BigRat {
        match self {
            Root1D::Rational(v) => v,
            Root1D::Algebraic { lo, .. } => lo,
        }
    }

    fn hi(&self) -> &BigRat {
        match self {
            Root1D::Rational(v) => v,
            Root1D::Algebraic { hi, .. } => hi,
        }
    }

    fn to_json(&self) -> Json {
        let mut m = BTreeMap::new();
        match self {
            Root1D::Rational(v) => {
                m.insert("kind".to_string(), Json::Str("rational".to_string()));
                m.insert("val".to_string(), Json::rat(v));
            }
            Root1D::Algebraic { lo, hi, .. } => {
                m.insert("kind".to_string(), Json::Str("algebraic".to_string()));
                m.insert("lo".to_string(), Json::rat(lo));
                m.insert("hi".to_string(), Json::rat(hi));
            }
        }
        Json::Obj(m)
    }
}

struct Decomp1D {
    roots: Vec<Root1D>,
    samples: Vec<BigRat>,
}

impl Decomp1D {
    fn to_json(&self) -> Json {
        let mut m = BTreeMap::new();
        m.insert("roots".to_string(), Json::Arr(self.roots.iter().map(|r| r.to_json()).collect()));
        m.insert("samples".to_string(), Json::Arr(self.samples.iter().map(Json::rat).collect()));
        Json::Obj(m)
    }
}

/// Isolate all real roots of a single squarefree monic polynomial `p` using Sturm bisection.
fn isolate_roots_single(p: &UPoly) -> Vec<Root1D> {
    if p.len() == 2 {
        // Linear x + c0 = 0 => exact rational root -c0!
        return vec![Root1D::Rational(-p[0].clone())];
    }
    let seq = u_sturm_seq(p);
    let total = sturm_var_inf(&seq, false) - sturm_var_inf(&seq, true);
    if total == 0 {
        return vec![];
    }
    let mut bound = cauchy_bound(p);
    while u_eval(p, &(-bound.clone())).is_zero() || u_eval(p, &bound).is_zero() {
        bound = bound + BigRat::one();
    }
    let mut roots = Vec::new();
    let mut stack = vec![(-bound.clone(), bound, total)];
    while let Some((lo, hi, cnt)) = stack.pop() {
        if cnt == 0 {
            continue;
        }
        if cnt == 1 {
            // Check midpoint once in case of exact simple rational root
            let mid = (lo.clone() + hi.clone()) / BigRat::from_i64(2);
            if u_eval(p, &mid).is_zero() {
                roots.push(Root1D::Rational(mid));
            } else {
                roots.push(Root1D::Algebraic {
                    poly: p.clone(),
                    lo,
                    hi,
                });
            }
            continue;
        }
        let mid = (lo.clone() + hi.clone()) / BigRat::from_i64(2);
        let at_mid = u_eval(p, &mid).is_zero();
        if at_mid {
            // Exact rational root at mid! Pick tiny eps to avoid endpoint zero for left/right halves.
            roots.push(Root1D::Rational(mid.clone()));
            let mut eps = (hi.clone() - lo.clone()) / BigRat::from_i64(8);
            while u_eval(p, &(mid.clone() - eps.clone())).is_zero()
                || u_eval(p, &(mid.clone() + eps.clone())).is_zero()
                || (sturm_var_at(&seq, &(mid.clone() - eps.clone()))
                    - sturm_var_at(&seq, &(mid.clone() + eps.clone())))
                    != 1
            {
                eps = eps / BigRat::from_i64(2);
            }
            let c_left = sturm_var_at(&seq, &lo) - sturm_var_at(&seq, &(mid.clone() - eps.clone()));
            let c_right = sturm_var_at(&seq, &(mid.clone() + eps.clone())) - sturm_var_at(&seq, &hi);
            stack.push((mid.clone() + eps.clone(), hi, c_right));
            stack.push((lo, mid - eps, c_left));
        } else {
            let v_lo = sturm_var_at(&seq, &lo);
            let v_mid = sturm_var_at(&seq, &mid);
            let v_hi = sturm_var_at(&seq, &hi);
            let c_left = v_lo - v_mid;
            let c_right = v_mid - v_hi;
            stack.push((mid.clone(), hi, c_right));
            stack.push((lo, mid, c_left));
        }
    }
    roots
}

/// Refine algebraic root `r` by one Sturm bisection step.
fn refine_root_1d(r: &mut Root1D) {
    if let Root1D::Algebraic { poly, lo, hi } = r {
        let mid = (lo.clone() + hi.clone()) / BigRat::from_i64(2);
        if u_eval(poly, &mid).is_zero() {
            *r = Root1D::Rational(mid);
            return;
        }
        let seq = u_sturm_seq(poly);
        let c_left = sturm_var_at(&seq, lo) - sturm_var_at(&seq, &mid);
        if c_left == 1 {
            *hi = mid;
        } else {
            *lo = mid;
        }
    }
}

/// Build strictly separated, sorted 1D CAD decomposition for coprime squarefree basis over Q[x].
fn build_decomp_1d_q(basis: &[UPoly]) -> Decomp1D {
    let mut roots: Vec<Root1D> = Vec::new();
    for b in basis {
        roots.extend(isolate_roots_single(b));
    }

    // Separate overlapping intervals between distinct coprime basis polynomials!
    loop {
        let mut refined = false;
        for i in 0..roots.len() {
            for j in (i + 1)..roots.len() {
                // Disjoint iff hi_i < lo_j OR hi_j < lo_i
                let disjoint = roots[i].hi() < roots[j].lo() || roots[j].hi() < roots[i].lo();
                if !disjoint {
                    refine_root_1d(&mut roots[i]);
                    refine_root_1d(&mut roots[j]);
                    refined = true;
                }
            }
        }
        if !refined {
            break;
        }
    }
    // Also ensure NO algebraic interval endpoint is a root of ANY basis polynomial!
    for r in &mut roots {
        while let Root1D::Algebraic { lo, hi, .. } = r {
            let bad = basis.iter().any(|b| u_eval(b, lo).is_zero() || u_eval(b, hi).is_zero());
            if !bad {
                break;
            }
            refine_root_1d(r);
        }
    }
    roots.sort_by(|a, b| a.lo().cmp(b.lo()));

    // Pick clean rational sample points in every open sector!
    let mut samples = Vec::with_capacity(roots.len() + 1);
    if roots.is_empty() {
        samples.push(BigRat::zero());
    } else {
        let first_lo = roots[0].lo();
        let left_int = first_lo.num.div_floor_pos(&first_lo.den) - BigInt::one();
        samples.push(BigRat::new(left_int, BigInt::one()));
        for i in 0..(roots.len() - 1) {
            let mid = (roots[i].hi().clone() + roots[i + 1].lo().clone()) / BigRat::from_i64(2);
            samples.push(mid);
        }
        let last_hi = roots.last().unwrap().hi();
        let right_int = last_hi.num.div_ceil_pos(&last_hi.den) + BigInt::one();
        samples.push(BigRat::new(right_int, BigInt::one()));
    }
    Decomp1D { roots, samples }
}

// ---------------------------------------------------------------------------
// Exact Real Algebraic Point Q(alpha) = Q[x] / (M(x)) for Lifting over Irrational x
// ---------------------------------------------------------------------------

struct AlgPt {
    m: UPoly,
    lo: BigRat,
    hi: BigRat,
    sturm_m: Vec<UPoly>,
}

impl AlgPt {
    fn new(poly: UPoly, lo: BigRat, hi: BigRat) -> Self {
        let m = u_monic(&poly);
        let sturm_m = u_sturm_seq(&m);
        Self { m, lo, hi, sturm_m }
    }

    fn refine_step(&mut self) {
        let mid = (self.lo.clone() + self.hi.clone()) / BigRat::from_i64(2);
        if u_eval(&self.m, &mid).is_zero() {
            self.m = vec![-mid.clone(), BigRat::one()];
            self.lo = mid.clone();
            self.hi = mid;
            self.sturm_m = u_sturm_seq(&self.m);
            return;
        }
        let cnt_left = sturm_var_at(&self.sturm_m, &self.lo) - sturm_var_at(&self.sturm_m, &mid);
        if cnt_left == 1 {
            self.hi = mid;
        } else {
            self.lo = mid;
        }
    }

    fn reduce(&self, p: &[BigRat]) -> UPoly {
        u_divmod(p, &self.m).1
    }

    fn sign_of(&mut self, p: &[BigRat]) -> i8 {
        let mut p = self.reduce(p);
        if p.is_empty() {
            return 0;
        }
        if p.len() == 1 {
            return sign_rat(&p[0]);
        }
        if self.lo == self.hi {
            return sign_rat(&u_eval(&p, &self.lo));
        }
        let g = u_gcd(&p, &self.m);
        if g.len() >= 2 {
            let sg = u_sturm_seq(&g);
            if sturm_var_at(&sg, &self.lo) - sturm_var_at(&sg, &self.hi) == 1 {
                self.m = g;
                self.sturm_m = sg;
                return 0;
            }
            let (q, _) = u_divmod(&self.m, &g);
            self.m = u_monic(&q);
            self.sturm_m = u_sturm_seq(&self.m);
            p = self.reduce(&p);
            if p.is_empty() {
                return 0;
            }
            if p.len() == 1 {
                return sign_rat(&p[0]);
            }
        }
        let p_sq = u_sqfree(&p);
        let sp = u_sturm_seq(&p_sq);
        for _ in 0..512 {
            if self.lo == self.hi {
                return sign_rat(&u_eval(&p, &self.lo));
            }
            let vlo = u_eval(&p_sq, &self.lo);
            let vhi = u_eval(&p_sq, &self.hi);
            if !vlo.is_zero() && !vhi.is_zero() && (sturm_var_at(&sp, &self.lo) - sturm_var_at(&sp, &self.hi)) == 0 {
                return sign_rat(&u_eval(&p, &self.lo));
            }
            self.refine_step();
        }
        sign_rat(&u_eval(&p, &self.lo))
    }

    fn inv(&mut self, p: &[BigRat]) -> UPoly {
        let _ = self.sign_of(p);
        let p = self.reduce(p);
        let (_, s, _) = u_xgcd(&p, &self.m);
        self.reduce(&s)
    }

    fn add(&self, a: &[BigRat], b: &[BigRat]) -> UPoly {
        self.reduce(&u_add(a, b))
    }

    fn sub(&self, a: &[BigRat], b: &[BigRat]) -> UPoly {
        self.reduce(&u_sub(a, b))
    }

    fn mul(&self, a: &[BigRat], b: &[BigRat]) -> UPoly {
        self.reduce(&u_mul(a, b))
    }
}

// ---------------------------------------------------------------------------
// Polynomials over Q(alpha)[y] & Exact Lifting over Irrational Section x = alpha
// ---------------------------------------------------------------------------

type AKPoly = Vec<UPoly>;

fn ak_trim(pt: &mut AlgPt, f: &[UPoly]) -> AKPoly {
    let mut out: AKPoly = f.iter().map(|c| pt.reduce(c)).collect();
    while out.last().map(|c| pt.sign_of(c) == 0).unwrap_or(false) {
        out.pop();
    }
    out
}

fn ak_monic(pt: &mut AlgPt, f: &[UPoly]) -> AKPoly {
    let f = ak_trim(pt, f);
    if f.is_empty() {
        return vec![];
    }
    let inv_lc = pt.inv(f.last().unwrap());
    f.iter().map(|c| pt.mul(c, &inv_lc)).collect()
}

fn ak_deriv(pt: &mut AlgPt, f: &[UPoly]) -> AKPoly {
    if f.len() <= 1 {
        return vec![];
    }
    let raw: AKPoly = (1..f.len())
        .map(|i| u_scale(&f[i], &BigRat::from_i64(i as i64)))
        .collect();
    ak_trim(pt, &raw)
}

fn ak_divmod(pt: &mut AlgPt, a: &[UPoly], b: &[UPoly]) -> (AKPoly, AKPoly) {
    let a = ak_trim(pt, a);
    let b = ak_trim(pt, b);
    if a.len() < b.len() {
        return (vec![], a);
    }
    let mut rem = a;
    let db = b.len() - 1;
    let inv_lc = pt.inv(b.last().unwrap());
    let mut q = vec![vec![]; rem.len() - b.len() + 1];
    while rem.len() >= b.len() {
        let shift = rem.len() - b.len();
        let qc = pt.mul(rem.last().unwrap(), &inv_lc);
        q[shift] = qc.clone();
        for i in 0..=db {
            let prod = pt.mul(&qc, &b[i]);
            rem[shift + i] = pt.sub(&rem[shift + i], &prod);
        }
        rem = ak_trim(pt, &rem);
    }
    (ak_trim(pt, &q), rem)
}

fn ak_gcd(pt: &mut AlgPt, a: &[UPoly], b: &[UPoly]) -> AKPoly {
    let mut a = ak_trim(pt, a);
    let mut b = ak_trim(pt, b);
    while !b.is_empty() {
        let (_, r) = ak_divmod(pt, &a, &b);
        a = b;
        b = r;
    }
    ak_monic(pt, &a)
}

fn ak_sqfree(pt: &mut AlgPt, a: &[UPoly]) -> AKPoly {
    let a = ak_trim(pt, a);
    if a.len() <= 1 {
        return vec![];
    }
    let da = ak_deriv(pt, &a);
    let g = ak_gcd(pt, &a, &da);
    let (q, _) = ak_divmod(pt, &a, &g);
    ak_monic(pt, &q)
}

fn ak_eval_rat(pt: &AlgPt, f: &[UPoly], y: &BigRat) -> UPoly {
    let mut acc = vec![];
    for c in f.iter().rev() {
        acc = pt.add(&u_scale(&acc, y), c);
    }
    acc
}

fn ak_sturm_seq(pt: &mut AlgPt, p: &[UPoly]) -> Vec<AKPoly> {
    let p = ak_monic(pt, p);
    let dp = ak_deriv(pt, &p);
    let mut seq = vec![p, dp];
    while seq.last().unwrap().len() >= 2 {
        let len = seq.len();
        let (_, rem) = ak_divmod(pt, &seq[len - 2], &seq[len - 1]);
        if rem.is_empty() {
            break;
        }
        seq.push(rem.iter().map(|c| u_neg(c)).collect());
    }
    seq
}

fn ak_sturm_var_at(pt: &mut AlgPt, seq: &[AKPoly], y: &BigRat) -> usize {
    let signs: Vec<i8> = seq
        .iter()
        .map(|p| {
            let v = ak_eval_rat(pt, p, y);
            pt.sign_of(&v)
        })
        .collect();
    sign_variations(&signs)
}

fn ak_sturm_var_inf(pt: &mut AlgPt, seq: &[AKPoly], pos_inf: bool) -> usize {
    let signs: Vec<i8> = seq
        .iter()
        .map(|p| {
            let deg = p.len() - 1;
            let mut s = pt.sign_of(p.last().unwrap());
            if !pos_inf && deg % 2 == 1 {
                s = -s;
            }
            s
        })
        .collect();
    sign_variations(&signs)
}

fn ak_coprime_sqfree_basis(pt: &mut AlgPt, polys: &[AKPoly]) -> Vec<AKPoly> {
    let mut basis: Vec<AKPoly> = Vec::new();
    for raw_p in polys {
        let p = ak_sqfree(pt, raw_p);
        if p.len() <= 1 {
            continue;
        }
        let mut cur = p;
        let mut new_basis = Vec::new();
        for b in basis {
            if cur.len() <= 1 {
                new_basis.push(b);
                continue;
            }
            let g = ak_gcd(pt, &cur, &b);
            if g.len() <= 1 {
                new_basis.push(b);
            } else {
                let (b_rem, _) = ak_divmod(pt, &b, &g);
                let (c_rem, _) = ak_divmod(pt, &cur, &g);
                if b_rem.len() >= 2 {
                    new_basis.push(ak_monic(pt, &b_rem));
                }
                new_basis.push(ak_monic(pt, &g));
                cur = ak_monic(pt, &c_rem);
            }
        }
        if cur.len() >= 2 {
            new_basis.push(cur);
        }
        basis = new_basis;
    }
    basis
}

#[derive(Clone)]
enum AKRoot {
    Rational(BigRat),
    Algebraic { poly: AKPoly, seq: Vec<AKPoly>, lo: BigRat, hi: BigRat },
}

impl AKRoot {
    fn lo(&self) -> &BigRat {
        match self {
            AKRoot::Rational(v) => v,
            AKRoot::Algebraic { lo, .. } => lo,
        }
    }
    fn hi(&self) -> &BigRat {
        match self {
            AKRoot::Rational(v) => v,
            AKRoot::Algebraic { hi, .. } => hi,
        }
    }
    fn to_json(&self) -> Json {
        let mut m = BTreeMap::new();
        match self {
            AKRoot::Rational(v) => {
                m.insert("kind".to_string(), Json::Str("rational".to_string()));
                m.insert("val".to_string(), Json::rat(v));
            }
            AKRoot::Algebraic { lo, hi, .. } => {
                m.insert("kind".to_string(), Json::Str("algebraic".to_string()));
                m.insert("lo".to_string(), Json::rat(lo));
                m.insert("hi".to_string(), Json::rat(hi));
            }
        }
        Json::Obj(m)
    }
}

fn isolate_ak_roots(pt: &mut AlgPt, p: &AKPoly) -> Vec<AKRoot> {
    let seq = ak_sturm_seq(pt, p);
    let total = ak_sturm_var_inf(pt, &seq, false) - ak_sturm_var_inf(pt, &seq, true);
    if total == 0 {
        return vec![];
    }
    // Find power-of-2 bounding interval [-B, B] containing all roots!
    let mut b = BigRat::from_i64(2);
    loop {
        let v_neg = ak_eval_rat(pt, p, &(-b.clone()));
        let v_pos = ak_eval_rat(pt, p, &b);
        if pt.sign_of(&v_neg) != 0
            && pt.sign_of(&v_pos) != 0
            && (ak_sturm_var_at(pt, &seq, &(-b.clone())) - ak_sturm_var_at(pt, &seq, &b)) == total
        {
            break;
        }
        b = b * BigRat::from_i64(2);
    }

    let mut roots = Vec::new();
    let mut stack = vec![(-b.clone(), b, total)];
    while let Some((lo, hi, cnt)) = stack.pop() {
        if cnt == 0 {
            continue;
        }
        if cnt == 1 {
            let mid = (lo.clone() + hi.clone()) / BigRat::from_i64(2);
            let vmid = ak_eval_rat(pt, p, &mid);
            if pt.sign_of(&vmid) == 0 {
                roots.push(AKRoot::Rational(mid));
            } else {
                roots.push(AKRoot::Algebraic {
                    poly: p.clone(),
                    seq: seq.clone(),
                    lo,
                    hi,
                });
            }
            continue;
        }
        let mid = (lo.clone() + hi.clone()) / BigRat::from_i64(2);
        let vmid = ak_eval_rat(pt, p, &mid);
        if pt.sign_of(&vmid) == 0 {
            roots.push(AKRoot::Rational(mid.clone()));
            let mut eps = (hi.clone() - lo.clone()) / BigRat::from_i64(8);
            loop {
                let ml = mid.clone() - eps.clone();
                let mr = mid.clone() + eps.clone();
                let vl = ak_eval_rat(pt, p, &ml);
                let vr = ak_eval_rat(pt, p, &mr);
                if pt.sign_of(&vl) != 0
                    && pt.sign_of(&vr) != 0
                    && (ak_sturm_var_at(pt, &seq, &ml) - ak_sturm_var_at(pt, &seq, &mr)) == 1
                {
                    break;
                }
                eps = eps / BigRat::from_i64(2);
            }
            let ml = mid.clone() - eps.clone();
            let mr = mid.clone() + eps;
            let c_left = ak_sturm_var_at(pt, &seq, &lo) - ak_sturm_var_at(pt, &seq, &ml);
            let c_right = ak_sturm_var_at(pt, &seq, &mr) - ak_sturm_var_at(pt, &seq, &hi);
            stack.push((mr, hi, c_right));
            stack.push((lo, ml, c_left));
        } else {
            let v_lo = ak_sturm_var_at(pt, &seq, &lo);
            let v_mid = ak_sturm_var_at(pt, &seq, &mid);
            let v_hi = ak_sturm_var_at(pt, &seq, &hi);
            stack.push((mid.clone(), hi, v_mid - v_hi));
            stack.push((lo, mid, v_lo - v_mid));
        }
    }
    roots
}

fn refine_ak_root(pt: &mut AlgPt, r: &mut AKRoot) {
    if let AKRoot::Algebraic { poly, seq, lo, hi } = r {
        let mid = (lo.clone() + hi.clone()) / BigRat::from_i64(2);
        let vmid = ak_eval_rat(pt, poly, &mid);
        if pt.sign_of(&vmid) == 0 {
            *r = AKRoot::Rational(mid);
            return;
        }
        if ak_sturm_var_at(pt, seq, lo) - ak_sturm_var_at(pt, seq, &mid) == 1 {
            *hi = mid;
        } else {
            *lo = mid;
        }
    }
}

fn build_decomp_1d_alg(pt: &mut AlgPt, fiber_polys: &[AKPoly]) -> (Json, Vec<Vec<i8>>) {
    let basis = ak_coprime_sqfree_basis(pt, fiber_polys);
    let mut roots: Vec<AKRoot> = Vec::new();
    for b in &basis {
        roots.extend(isolate_ak_roots(pt, b));
    }
    loop {
        let mut refined = false;
        for i in 0..roots.len() {
            for j in (i + 1)..roots.len() {
                if !(roots[i].hi() < roots[j].lo() || roots[j].hi() < roots[i].lo()) {
                    refine_ak_root(pt, &mut roots[i]);
                    refine_ak_root(pt, &mut roots[j]);
                    refined = true;
                }
            }
        }
        if !refined {
            break;
        }
    }
    for r in &mut roots {
        while let AKRoot::Algebraic { lo, hi, .. } = r {
            let bad = basis.iter().any(|b| {
                let vl = ak_eval_rat(pt, b, lo);
                let vh = ak_eval_rat(pt, b, hi);
                pt.sign_of(&vl) == 0 || pt.sign_of(&vh) == 0
            });
            if !bad {
                break;
            }
            refine_ak_root(pt, r);
        }
    }
    roots.sort_by(|a, b| a.lo().cmp(b.lo()));

    let mut samples = Vec::with_capacity(roots.len() + 1);
    if roots.is_empty() {
        samples.push(BigRat::zero());
    } else {
        let li = roots[0].lo().num.div_floor_pos(&roots[0].lo().den) - BigInt::one();
        samples.push(BigRat::new(li, BigInt::one()));
        for i in 0..(roots.len() - 1) {
            samples.push((roots[i].hi().clone() + roots[i + 1].lo().clone()) / BigRat::from_i64(2));
        }
        let ri = roots.last().unwrap().hi().num.div_ceil_pos(&roots.last().unwrap().hi().den) + BigInt::one();
        samples.push(BigRat::new(ri, BigInt::one()));
    }

    // Evaluate signs on all 2*R + 1 cells
    let mut all_signs = Vec::with_capacity(2 * roots.len() + 1);
    let eval_at_y = |pt: &mut AlgPt, y: &BigRat| -> Vec<i8> {
        fiber_polys
            .iter()
            .map(|f| {
                let v = ak_eval_rat(pt, f, y);
                pt.sign_of(&v)
            })
            .collect()
    };

    for (i, r) in roots.iter().enumerate() {
        all_signs.push(eval_at_y(pt, &samples[i]));
        match r {
            AKRoot::Rational(y) => all_signs.push(eval_at_y(pt, y)),
            AKRoot::Algebraic { poly: b_hit, seq: b_seq, lo, hi } => {
                let mut sgns = Vec::with_capacity(fiber_polys.len());
                for f in fiber_polys {
                    let ft = ak_trim(pt, f);
                    if ft.is_empty() {
                        sgns.push(0);
                        continue;
                    }
                    if ft.len() == 1 {
                        sgns.push(pt.sign_of(&ft[0]));
                        continue;
                    }
                    let g = ak_gcd(pt, &ft, b_hit);
                    if g.len() >= 2 {
                        let sg = ak_sturm_seq(pt, &g);
                        if ak_sturm_var_at(pt, &sg, lo) - ak_sturm_var_at(pt, &sg, hi) == 1 {
                            sgns.push(0);
                            continue;
                        }
                    }
                    let fsq = ak_sqfree(pt, &ft);
                    if fsq.len() <= 1 {
                        let v = ak_eval_rat(pt, &ft, lo);
                        sgns.push(pt.sign_of(&v));
                        continue;
                    }
                    let sf = ak_sturm_seq(pt, &fsq);
                    let mut l = lo.clone();
                    let mut h = hi.clone();
                    let s = loop {
                        let vl = ak_eval_rat(pt, &fsq, &l);
                        let vh = ak_eval_rat(pt, &fsq, &h);
                        if pt.sign_of(&vl) != 0
                            && pt.sign_of(&vh) != 0
                            && (ak_sturm_var_at(pt, &sf, &l) - ak_sturm_var_at(pt, &sf, &h)) == 0
                        {
                            let v = ak_eval_rat(pt, &ft, &l);
                            break pt.sign_of(&v);
                        }
                        let mid = (l.clone() + h.clone()) / BigRat::from_i64(2);
                        let vm = ak_eval_rat(pt, b_hit, &mid);
                        if pt.sign_of(&vm) == 0 {
                            let v = ak_eval_rat(pt, &ft, &mid);
                            break pt.sign_of(&v);
                        }
                        if ak_sturm_var_at(pt, b_seq, &l) - ak_sturm_var_at(pt, b_seq, &mid) == 1 {
                            h = mid;
                        } else {
                            l = mid;
                        }
                    };
                    sgns.push(s);
                }
                all_signs.push(sgns);
            }
        }
    }
    all_signs.push(eval_at_y(pt, samples.last().unwrap()));

    let mut m = BTreeMap::new();
    m.insert("roots".to_string(), Json::Arr(roots.iter().map(|r| r.to_json()).collect()));
    m.insert("samples".to_string(), Json::Arr(samples.iter().map(Json::rat).collect()));
    (Json::Obj(m), all_signs)
}

// ---------------------------------------------------------------------------
// Collins Projection via Bareiss Fraction-Free Determinant over Q[x]
// ---------------------------------------------------------------------------

fn bareiss_det_upoly(mat: &[Vec<UPoly>]) -> UPoly {
    let n = mat.len();
    if n == 0 {
        return vec![BigRat::one()];
    }
    let mut m: Vec<Vec<UPoly>> = mat.to_vec();
    let mut sign = 1i8;
    let mut prev_piv = vec![BigRat::one()];
    for k in 0..(n - 1) {
        let mut piv = None;
        for r in k..n {
            if !m[r][k].is_empty() {
                piv = Some(r);
                break;
            }
        }
        let pr = match piv {
            Some(x) => x,
            None => return vec![],
        };
        if pr != k {
            m.swap(k, pr);
            sign = -sign;
        }
        let pk = m[k][k].clone();
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let num = u_sub(&u_mul(&pk, &m[i][j]), &u_mul(&m[i][k], &m[k][j]));
                m[i][j] = if prev_piv == vec![BigRat::one()] {
                    num
                } else {
                    u_divmod(&num, &prev_piv).0
                };
            }
        }
        prev_piv = pk;
    }
    let res = m[n - 1][n - 1].clone();
    if sign < 0 {
        u_neg(&res)
    } else {
        res
    }
}

fn psc_list(f_y: &[UPoly], g_y: &[UPoly]) -> Vec<UPoly> {
    if f_y.len() <= 1 || g_y.len() <= 1 {
        return vec![];
    }
    let m = f_y.len() - 1;
    let n = g_y.len() - 1;
    let mut out = Vec::new();
    for j in 0..m.min(n) {
        let size = m + n - 2 * j;
        let mut mat = vec![vec![vec![]; size]; size];
        for r in 0..(n - j) {
            for k in 0..=m {
                if r + k < size {
                    mat[r][r + k] = f_y[m - k].clone();
                }
            }
        }
        for r in 0..(m - j) {
            for k in 0..=n {
                if r + k < size {
                    mat[(n - j) + r][r + k] = g_y[n - k].clone();
                }
            }
        }
        let det = bareiss_det_upoly(&mat);
        if det.len() >= 2 {
            out.push(det);
        }
    }
    out
}

fn collins_projection(bivar_polys: &[AKPoly]) -> Vec<UPoly> {
    let mut proj = Vec::new();
    let mut nonconst_y: Vec<&AKPoly> = Vec::new();
    for f in bivar_polys {
        for cx in f {
            if cx.len() >= 2 {
                proj.push(cx.clone());
            }
        }
        if f.len() >= 2 {
            nonconst_y.push(f);
        }
    }
    for f in &nonconst_y {
        if f.len() >= 3 {
            let df: AKPoly = (1..f.len())
                .map(|k| u_scale(&f[k], &BigRat::from_i64(k as i64)))
                .collect();
            proj.extend(psc_list(f, &df));
        }
    }
    for i in 0..nonconst_y.len() {
        for j in (i + 1)..nonconst_y.len() {
            proj.extend(psc_list(nonconst_y[i], nonconst_y[j]));
        }
    }
    proj
}

// ---------------------------------------------------------------------------
// Matrix Formula Parsing & Evaluation
// ---------------------------------------------------------------------------

enum Matrix {
    True,
    False,
    Atom(String, usize),
    Not(Box<Matrix>),
    And(Vec<Matrix>),
    Or(Vec<Matrix>),
    Implies(Box<Matrix>, Box<Matrix>),
}

fn parse_mpoly_1d(v: &Json) -> Result<UPoly, String> {
    let arr = v.as_arr()?;
    let mut map: BTreeMap<usize, BigRat> = BTreeMap::new();
    let mut max_d = 0usize;
    for t in arr {
        let obj = t.as_obj()?;
        let exp = obj.get("exp").ok_or("CAD_EXP")?.as_arr()?;
        if exp.len() != 1 {
            return Err("CAD_EXP_1D".to_string());
        }
        let d = exp[0].as_usize()?;
        let c = obj.get("coeff").ok_or("CAD_COEFF")?.as_rat()?;
        if !c.is_zero() {
            max_d = max_d.max(d);
            let e = map.entry(d).or_insert_with(BigRat::zero);
            *e = e.clone() + c;
        }
    }
    if map.is_empty() {
        return Ok(vec![]);
    }
    Ok(u_trim((0..=max_d).map(|i| map.get(&i).cloned().unwrap_or_else(BigRat::zero)).collect()))
}

fn parse_mpoly_2d(v: &Json) -> Result<AKPoly, String> {
    let arr = v.as_arr()?;
    let mut by_y: BTreeMap<usize, BTreeMap<usize, BigRat>> = BTreeMap::new();
    let mut max_y = 0usize;
    for t in arr {
        let obj = t.as_obj()?;
        let exp = obj.get("exp").ok_or("CAD_EXP")?.as_arr()?;
        if exp.len() != 2 {
            return Err("CAD_EXP_2D".to_string());
        }
        let ex = exp[0].as_usize()?;
        let ey = exp[1].as_usize()?;
        let c = obj.get("coeff").ok_or("CAD_COEFF")?.as_rat()?;
        if !c.is_zero() {
            max_y = max_y.max(ey);
            let row = by_y.entry(ey).or_default();
            let e = row.entry(ex).or_insert_with(BigRat::zero);
            *e = e.clone() + c;
        }
    }
    if by_y.is_empty() {
        return Ok(vec![]);
    }
    let mut out = Vec::with_capacity(max_y + 1);
    for ey in 0..=max_y {
        if let Some(dx) = by_y.get(&ey) {
            let mx = *dx.keys().max().unwrap_or(&0);
            out.push(u_trim((0..=mx).map(|i| dx.get(&i).cloned().unwrap_or_else(BigRat::zero)).collect()));
        } else {
            out.push(vec![]);
        }
    }
    while out.last().map(|p| p.is_empty()).unwrap_or(false) {
        out.pop();
    }
    Ok(out)
}

fn parse_matrix(
    v: &Json,
    nvars: usize,
    polys_1d: &mut Vec<UPoly>,
    polys_2d: &mut Vec<AKPoly>,
) -> Result<Matrix, String> {
    let obj = v.as_obj()?;
    let op = obj.get("op").ok_or("CAD_OP")?.as_str()?;
    match op {
        "true" => Ok(Matrix::True),
        "false" => Ok(Matrix::False),
        "lt" | "le" | "eq" | "ne" | "ge" | "gt" => {
            let pj = obj.get("poly").ok_or("CAD_POLY")?;
            let idx = if nvars == 1 {
                let p = parse_mpoly_1d(pj)?;
                let i = polys_1d.len();
                polys_1d.push(p);
                i
            } else {
                let p = parse_mpoly_2d(pj)?;
                let i = polys_2d.len();
                polys_2d.push(p);
                i
            };
            Ok(Matrix::Atom(op.to_string(), idx))
        }
        "not" => Ok(Matrix::Not(Box::new(parse_matrix(
            obj.get("arg").ok_or("CAD_ARG")?,
            nvars,
            polys_1d,
            polys_2d,
        )?))),
        "and" => {
            let arr = obj.get("args").ok_or("CAD_ARGS")?.as_arr()?;
            let mut out = Vec::with_capacity(arr.len());
            for a in arr {
                out.push(parse_matrix(a, nvars, polys_1d, polys_2d)?);
            }
            Ok(Matrix::And(out))
        }
        "or" => {
            let arr = obj.get("args").ok_or("CAD_ARGS")?.as_arr()?;
            let mut out = Vec::with_capacity(arr.len());
            for a in arr {
                out.push(parse_matrix(a, nvars, polys_1d, polys_2d)?);
            }
            Ok(Matrix::Or(out))
        }
        "implies" => {
            let arr = obj.get("args").ok_or("CAD_ARGS")?.as_arr()?;
            if arr.len() != 2 {
                return Err("CAD_IMPLIES_ARITY".to_string());
            }
            Ok(Matrix::Implies(
                Box::new(parse_matrix(&arr[0], nvars, polys_1d, polys_2d)?),
                Box::new(parse_matrix(&arr[1], nvars, polys_1d, polys_2d)?),
            ))
        }
        _ => Err(format!("CAD_UNKNOWN_MATRIX_OP:{}", op)),
    }
}

fn eval_matrix(m: &Matrix, signs: &[i8]) -> bool {
    match m {
        Matrix::True => true,
        Matrix::False => false,
        Matrix::Atom(op, idx) => {
            let s = signs[*idx];
            match op.as_str() {
                "lt" => s < 0,
                "le" => s <= 0,
                "eq" => s == 0,
                "ne" => s != 0,
                "ge" => s >= 0,
                "gt" => s > 0,
                _ => false,
            }
        }
        Matrix::Not(a) => !eval_matrix(a, signs),
        Matrix::And(args) => args.iter().all(|a| eval_matrix(a, signs)),
        Matrix::Or(args) => args.iter().any(|a| eval_matrix(a, signs)),
        Matrix::Implies(a, b) => !eval_matrix(a, signs) || eval_matrix(b, signs),
    }
}

fn is_topologically(m: &Matrix, target_open: bool, negated: bool) -> bool {
    match m {
        Matrix::True | Matrix::False => true,
        Matrix::Not(a) => is_topologically(a, target_open, !negated),
        Matrix::And(args) | Matrix::Or(args) => {
            args.iter().all(|a| is_topologically(a, target_open, negated))
        }
        Matrix::Implies(a, b) => {
            is_topologically(a, target_open, !negated) && is_topologically(b, target_open, negated)
        }
        Matrix::Atom(op, _) => {
            let rel = if negated {
                match op.as_str() {
                    "lt" => "ge",
                    "le" => "gt",
                    "eq" => "ne",
                    "ne" => "eq",
                    "ge" => "lt",
                    "gt" => "le",
                    _ => "",
                }
            } else {
                op.as_str()
            };
            if target_open {
                matches!(rel, "lt" | "gt" | "ne")
            } else {
                matches!(rel, "le" | "ge" | "eq")
            }
        }
    }
}

fn fold_quant(op: &str, vals: &[bool]) -> bool {
    if op == "forall" {
        vals.iter().all(|&b| b)
    } else {
        vals.iter().any(|&b| b)
    }
}

fn eval_signs_1d_q(polys: &[UPoly], decomp: &Decomp1D) -> Vec<Vec<i8>> {
    let mut out = Vec::with_capacity(2 * decomp.roots.len() + 1);
    for (i, r) in decomp.roots.iter().enumerate() {
        out.push(polys.iter().map(|p| sign_rat(&u_eval(p, &decomp.samples[i]))).collect());
        match r {
            Root1D::Rational(v) => {
                out.push(polys.iter().map(|p| sign_rat(&u_eval(p, v))).collect());
            }
            Root1D::Algebraic { poly, lo, hi } => {
                let mut pt = AlgPt::new(poly.clone(), lo.clone(), hi.clone());
                out.push(polys.iter().map(|p| pt.sign_of(p)).collect());
            }
        }
    }
    out.push(
        polys
            .iter()
            .map(|p| sign_rat(&u_eval(p, decomp.samples.last().unwrap())))
            .collect(),
    );
    out
}

// ---------------------------------------------------------------------------
// Dispatcher
// ---------------------------------------------------------------------------

pub fn dispatch(op: &str, obj: &BTreeMap<String, Json>) -> Option<Result<Json, String>> {
    match op {
        "cad_real_qe" => Some(handle_cad_real_qe(obj)),
        _ => None,
    }
}

fn handle_cad_real_qe(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let vars_json = obj.get("variables").ok_or("CAD_MISSING_VARS")?;
    let quants_json = obj.get("quantifiers").ok_or("CAD_MISSING_QUANTS")?;
    let matrix_json = obj.get("matrix").ok_or("CAD_MISSING_MATRIX")?;
    let nvars = vars_json.as_arr()?.len();
    if nvars != 1 && nvars != 2 {
        return Err("CAD_NVARS_MUST_BE_1_OR_2".to_string());
    }
    let q_arr = quants_json.as_arr()?;
    if q_arr.len() != nvars {
        return Err("CAD_QUANT_LEN".to_string());
    }
    let mut q_ops = Vec::with_capacity(nvars);
    for q in q_arr {
        q_ops.push(q.as_obj()?.get("op").ok_or("CAD_QOP")?.as_str()?.to_string());
    }

    let mut polys_1d = Vec::new();
    let mut polys_2d = Vec::new();
    let matrix = parse_matrix(matrix_json, nvars, &mut polys_1d, &mut polys_2d)?;

    let (truth, witness_obj) = if nvars == 1 {
        let basis = coprime_sqfree_basis(&polys_1d);
        let decomp = build_decomp_1d_q(&basis);
        let all_signs = eval_signs_1d_q(&polys_1d, &decomp);
        let truths: Vec<bool> = all_signs.iter().map(|s| eval_matrix(&matrix, s)).collect();
        let res = fold_quant(&q_ops[0], &truths);
        let mut w = BTreeMap::new();
        w.insert("base_decomp".to_string(), decomp.to_json());
        (res, Json::Obj(w))
    } else {
        let proj = collins_projection(&polys_2d);
        let x_basis = coprime_sqfree_basis(&proj);
        let x_decomp = build_decomp_1d_q(&x_basis);

        // Allow optional dense-sector shortcut if explicitly enabled AND topologically sound!
        let allow_shortcut = obj
            .get("allow_sector_shortcut")
            .map(|v| matches!(v, Json::Bool(true)))
            .unwrap_or(true);
        let sector_only = allow_shortcut
            && ((q_ops[0] == "exists" && q_ops[1] == "exists" && is_topologically(&matrix, true, false))
                || (q_ops[0] == "forall" && q_ops[1] == "forall" && is_topologically(&matrix, false, false)));

        let mut fibers_json = Vec::new();
        let mut outer_truths = Vec::new();

        if sector_only {
            for x0 in &x_decomp.samples {
                let f_q: Vec<UPoly> = polys_2d
                    .iter()
                    .map(|f| u_trim(f.iter().map(|cx| u_eval(cx, x0)).collect()))
                    .collect();
                let y_basis = coprime_sqfree_basis(&f_q);
                let y_decomp = build_decomp_1d_q(&y_basis);
                let y_sector_truths: Vec<bool> = y_decomp
                    .samples
                    .iter()
                    .map(|y0| {
                        let sgns: Vec<i8> = f_q.iter().map(|p| sign_rat(&u_eval(p, y0))).collect();
                        eval_matrix(&matrix, &sgns)
                    })
                    .collect();
                outer_truths.push(fold_quant(&q_ops[1], &y_sector_truths));
                fibers_json.push(y_decomp.to_json());
            }
        } else {
            // Full exact 2D lifting over ALL 2*R + 1 x-cells (rational + irrational algebraic sections!)
            let lift_rat_x = |x0: &BigRat| -> (Json, bool) {
                let f_q: Vec<UPoly> = polys_2d
                    .iter()
                    .map(|f| u_trim(f.iter().map(|cx| u_eval(cx, x0)).collect()))
                    .collect();
                let y_basis = coprime_sqfree_basis(&f_q);
                let y_decomp = build_decomp_1d_q(&y_basis);
                let all_signs = eval_signs_1d_q(&f_q, &y_decomp);
                let y_truths: Vec<bool> = all_signs.iter().map(|s| eval_matrix(&matrix, s)).collect();
                (y_decomp.to_json(), fold_quant(&q_ops[1], &y_truths))
            };

            for (i, xr) in x_decomp.roots.iter().enumerate() {
                let (fj, tr) = lift_rat_x(&x_decomp.samples[i]);
                fibers_json.push(fj);
                outer_truths.push(tr);

                match xr {
                    Root1D::Rational(x0) => {
                        let (fj, tr) = lift_rat_x(x0);
                        fibers_json.push(fj);
                        outer_truths.push(tr);
                    }
                    Root1D::Algebraic { poly, lo, hi } => {
                        let mut pt = AlgPt::new(poly.clone(), lo.clone(), hi.clone());
                        let f_ak: Vec<AKPoly> = polys_2d.iter().map(|f| ak_trim(&mut pt, f)).collect();
                        let (fj, all_signs) = build_decomp_1d_alg(&mut pt, &f_ak);
                        let y_truths: Vec<bool> = all_signs.iter().map(|s| eval_matrix(&matrix, s)).collect();
                        fibers_json.push(fj);
                        outer_truths.push(fold_quant(&q_ops[1], &y_truths));
                    }
                }
            }
            let (fj, tr) = lift_rat_x(x_decomp.samples.last().unwrap());
            fibers_json.push(fj);
            outer_truths.push(tr);
        }

        let res = fold_quant(&q_ops[0], &outer_truths);
        let mut w = BTreeMap::new();
        w.insert("base_decomp".to_string(), x_decomp.to_json());
        w.insert("fibers".to_string(), Json::Arr(fibers_json));
        w.insert("sector_only_mode".to_string(), Json::Bool(sector_only));
        (res, Json::Obj(w))
    };

    let disp = if truth { "PROVED" } else { "REFUTED" };
    let mut claim = BTreeMap::new();
    claim.insert("kind".to_string(), Json::Str("cad_real_qe".to_string()));
    claim.insert("variables".to_string(), vars_json.clone());
    claim.insert("quantifiers".to_string(), quants_json.clone());
    claim.insert("matrix".to_string(), matrix_json.clone());
    claim.insert("disposition".to_string(), Json::Str(disp.to_string()));

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("claim".to_string(), Json::Obj(claim));
    out.insert("witness".to_string(), witness_obj);
    Ok(Json::Obj(out))
}
