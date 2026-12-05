//! PR-004B1 (V2-DUD-03): Untrusted native Rust Baikov D-module syzygy finder
//! and multi-scale Laporta IBP reducer over Q(params).
//!
//! NEVER proof authority: every emitted syzygy and IBP reduction certificate
//! MUST be independently verified by `engine/math_cipher/laporta_baikov_checker.py`.

use std::collections::{BTreeMap, BTreeSet};

use crate::bigint::{BigInt, BigRat};
use crate::json::Json;

// ---------------------------------------------------------------------------
// Sparse Exact Multivariate Polynomial over Q: BTreeMap<Vec<u32>, BigRat>
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Poly {
    nvars: usize,
    terms: BTreeMap<Vec<u32>, BigRat>,
}

impl Poly {
    fn zero(nvars: usize) -> Self {
        Self {
            nvars,
            terms: BTreeMap::new(),
        }
    }

    fn one(nvars: usize) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(vec![0; nvars], BigRat::one());
        Self { nvars, terms }
    }

    fn constant(nvars: usize, c: BigRat) -> Self {
        if c.is_zero() {
            return Self::zero(nvars);
        }
        let mut terms = BTreeMap::new();
        terms.insert(vec![0; nvars], c);
        Self { nvars, terms }
    }

    fn var(nvars: usize, idx: usize) -> Self {
        let mut e = vec![0; nvars];
        e[idx] = 1;
        let mut terms = BTreeMap::new();
        terms.insert(e, BigRat::one());
        Self { nvars, terms }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    fn from_json(v: &Json, nvars: usize) -> Result<Self, String> {
        let arr = v.as_arr()?;
        let mut p = Self::zero(nvars);
        for item in arr {
            let obj = item.as_obj()?;
            let earr = obj.get("exp").ok_or("IBP_MISSING_EXP")?.as_arr()?;
            if earr.len() != nvars {
                return Err("IBP_EXP_LEN".to_string());
            }
            let mut exp = Vec::with_capacity(nvars);
            for e in earr {
                exp.push(e.as_usize()? as u32);
            }
            let c = obj.get("coeff").ok_or("IBP_MISSING_COEFF")?.as_rat()?;
            p.add_term(exp, c);
        }
        Ok(p)
    }

    fn to_json(&self) -> Json {
        let mut arr = Vec::with_capacity(self.terms.len());
        for (exp, c) in &self.terms {
            let mut obj = BTreeMap::new();
            obj.insert(
                "exp".to_string(),
                Json::Arr(exp.iter().map(|&e| Json::Int(BigInt::from_u64(e as u64))).collect()),
            );
            obj.insert("coeff".to_string(), Json::rat(c));
            arr.push(Json::Obj(obj));
        }
        Json::Arr(arr)
    }

    fn add_term(&mut self, exp: Vec<u32>, c: BigRat) {
        if c.is_zero() {
            return;
        }
        let nv = match self.terms.get(&exp) {
            Some(old) => old.clone() + c,
            None => c,
        };
        if nv.is_zero() {
            self.terms.remove(&exp);
        } else {
            self.terms.insert(exp, nv);
        }
    }

    fn add(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (e, c) in &other.terms {
            out.add_term(e.clone(), c.clone());
        }
        out
    }

    fn sub(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (e, c) in &other.terms {
            out.add_term(e.clone(), -c.clone());
        }
        out
    }

    fn neg(&self) -> Self {
        let mut terms = BTreeMap::new();
        for (e, c) in &self.terms {
            terms.insert(e.clone(), -c.clone());
        }
        Self {
            nvars: self.nvars,
            terms,
        }
    }

    fn scale(&self, s: &BigRat) -> Self {
        if s.is_zero() || self.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut terms = BTreeMap::new();
        for (e, c) in &self.terms {
            terms.insert(e.clone(), c.clone() * s.clone());
        }
        Self {
            nvars: self.nvars,
            terms,
        }
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut out = Self::zero(self.nvars);
        for (ea, ca) in &self.terms {
            for (eb, cb) in &other.terms {
                let mut e = Vec::with_capacity(self.nvars);
                for i in 0..self.nvars {
                    e.push(ea[i] + eb[i]);
                }
                out.add_term(e, ca.clone() * cb.clone());
            }
        }
        out
    }

    fn deriv(&self, var_idx: usize) -> Self {
        let mut out = Self::zero(self.nvars);
        for (e, c) in &self.terms {
            let k = e[var_idx];
            if k > 0 {
                let mut ne = e.clone();
                ne[var_idx] = k - 1;
                out.add_term(ne, c.clone() * BigRat::from_i64(k as i64));
            }
        }
        out
    }

    fn permute_z(&self, nparams: usize, perm: &[usize]) -> Self {
        let mut out = Self::zero(self.nvars);
        for (e, c) in &self.terms {
            let mut ne = Vec::with_capacity(self.nvars);
            ne.extend_from_slice(&e[..nparams]);
            for &p in perm {
                ne.push(e[nparams + p]);
            }
            out.add_term(ne, c.clone());
        }
        out
    }

    /// Leading term in reverse-lex order (largest exponent vector in BTreeMap).
    fn lt(&self) -> Option<(&Vec<u32>, &BigRat)> {
        self.terms.iter().next_back()
    }

    /// Normalize so leading coefficient is 1.
    fn monic(&self) -> Self {
        match self.lt() {
            Some((_, lc)) => self.scale(&(BigRat::one() / lc.clone())),
            None => self.clone(),
        }
    }

    /// Degree in variable `v`.
    fn deg_var(&self, v: usize) -> u32 {
        self.terms.keys().map(|e| e[v]).max().unwrap_or(0)
    }

    /// Exact polynomial division: returns Some(q) iff self == q * rhs.
    fn exact_div(&self, rhs: &Self) -> Option<Self> {
        if rhs.is_zero() {
            return None;
        }
        if self.is_zero() {
            return Some(Self::zero(self.nvars));
        }
        let (rlm, rlc) = rhs.lt().unwrap();
        let mut rem = self.clone();
        let mut q = Self::zero(self.nvars);
        while let Some((lm, lc)) = rem.lt() {
            let lm = lm.clone();
            let lc = lc.clone();
            let mut diff = Vec::with_capacity(self.nvars);
            for i in 0..self.nvars {
                if lm[i] < rlm[i] {
                    return None;
                }
                diff.push(lm[i] - rlm[i]);
            }
            let qc = lc / rlc.clone();
            q.add_term(diff.clone(), qc.clone());
            // rem -= qc * x^diff * rhs
            for (re, rc) in &rhs.terms {
                let mut e = Vec::with_capacity(self.nvars);
                for i in 0..self.nvars {
                    e.push(diff[i] + re[i]);
                }
                rem.add_term(e, -(qc.clone() * rc.clone()));
            }
        }
        Some(q)
    }
}

// ---------------------------------------------------------------------------
// Recursive Exact Multivariate Polynomial GCD over Q[x_0, ..., x_{k-1}]
// ---------------------------------------------------------------------------

/// Split polynomial `p` (with `nvars` variables) as univariate in variable `v`
/// with coefficients being `Poly` in the remaining variables (same `nvars` with slot `v` = 0).
fn poly_to_univar_coeffs(p: &Poly, v: usize) -> Vec<Poly> {
    if p.is_zero() {
        return vec![];
    }
    let d = p.deg_var(v) as usize;
    let mut coeffs: Vec<Poly> = (0..=d).map(|_| Poly::zero(p.nvars)).collect();
    for (e, c) in &p.terms {
        let k = e[v] as usize;
        let mut ne = e.clone();
        ne[v] = 0;
        coeffs[k].add_term(ne, c.clone());
    }
    coeffs
}

fn univar_coeffs_to_poly(coeffs: &[Poly], v: usize, nvars: usize) -> Poly {
    let mut out = Poly::zero(nvars);
    for (k, cp) in coeffs.iter().enumerate() {
        for (e, c) in &cp.terms {
            let mut ne = e.clone();
            ne[v] = k as u32;
            out.add_term(ne, c.clone());
        }
    }
    out
}

/// Pseudo-remainder of `a` mod `b` viewed as polynomials in variable `v`.
fn pseudo_rem_var(a: &Poly, b: &Poly, v: usize) -> Poly {
    if a.is_zero() || b.is_zero() {
        return Poly::zero(a.nvars);
    }
    let db = b.deg_var(v) as usize;
    let mut rem = a.clone();
    let bc = poly_to_univar_coeffs(b, v);
    let lc_b = &bc[db];
    while !rem.is_zero() {
        let dr = rem.deg_var(v) as usize;
        if dr < db {
            break;
        }
        let rc = poly_to_univar_coeffs(&rem, v);
        let lc_r = &rc[dr];
        let shift = (dr - db) as u32;
        // rem = lc_b * rem - lc_r * x_v^shift * b
        let mut x_shift = Poly::zero(a.nvars);
        let mut e = vec![0; a.nvars];
        e[v] = shift;
        x_shift.add_term(e, BigRat::one());
        rem = lc_b.mul(&rem).sub(&lc_r.mul(&x_shift).mul(b));
    }
    rem
}

/// Exact monic multivariate GCD over Q[x_0..x_{active_vars-1}] using primitive PRS.
fn poly_gcd_rec(a: &Poly, b: &Poly, active_vars: usize) -> Poly {
    if a.is_zero() {
        return b.monic();
    }
    if b.is_zero() {
        return a.monic();
    }
    if active_vars == 0 {
        return Poly::one(a.nvars);
    }
    let v = active_vars - 1;
    // If neither uses variable v, drop down immediately!
    if a.deg_var(v) == 0 && b.deg_var(v) == 0 {
        return poly_gcd_rec(a, b, v);
    }
    // Extract content in the lower variables 0..v
    let content_of = |p: &Poly| -> Poly {
        let cs = poly_to_univar_coeffs(p, v);
        let mut g = Poly::zero(p.nvars);
        for c in &cs {
            if !c.is_zero() {
                g = poly_gcd_rec(&g, c, v);
                if g.terms.len() == 1 && g.terms.keys().next().unwrap().iter().all(|&e| e == 0) {
                    return Poly::one(p.nvars);
                }
            }
        }
        g
    };

    let ca = content_of(a);
    let cb = content_of(b);
    let cg = poly_gcd_rec(&ca, &cb, v);
    let mut pa = a.exact_div(&ca).unwrap_or_else(|| a.clone()).monic();
    let mut pb = b.exact_div(&cb).unwrap_or_else(|| b.clone()).monic();

    if pa.deg_var(v) < pb.deg_var(v) {
        std::mem::swap(&mut pa, &mut pb);
    }
    while !pb.is_zero() {
        if pb.deg_var(v) == 0 {
            // Primitive part has degree 0 -> gcd of primitive parts is 1!
            return cg.monic();
        }
        let r = pseudo_rem_var(&pa, &pb, v);
        if r.is_zero() {
            break;
        }
        let cr = content_of(&r);
        let pr = r.exact_div(&cr).unwrap_or(r).monic();
        pa = pb;
        pb = pr;
    }
    let _ = univar_coeffs_to_poly;
    cg.mul(&pb).monic()
}

fn poly_gcd(a: &Poly, b: &Poly) -> Poly {
    poly_gcd_rec(a, b, a.nvars)
}

// ---------------------------------------------------------------------------
// Exact Multivariate Rational Function over Q(params)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct RatFunc {
    num: Poly,
    den: Poly, // nonzero, monic
}

impl RatFunc {
    fn zero(nparams: usize) -> Self {
        Self {
            num: Poly::zero(nparams),
            den: Poly::one(nparams),
        }
    }

    fn one(nparams: usize) -> Self {
        Self {
            num: Poly::one(nparams),
            den: Poly::one(nparams),
        }
    }

    fn from_poly(p: Poly) -> Self {
        let n = p.nvars;
        Self {
            num: p,
            den: Poly::one(n),
        }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn new(num: Poly, den: Poly) -> Self {
        let n = num.nvars;
        if num.is_zero() {
            return Self::zero(n);
        }
        let g = poly_gcd(&num, &den);
        let (rn, rd) = if g.terms.len() > 1 || g.terms.keys().next().map(|e| e.iter().any(|&x| x > 0)).unwrap_or(false) {
            match (num.exact_div(&g), den.exact_div(&g)) {
                (Some(qn), Some(qd)) => (qn, qd),
                _ => (num, den),
            }
        } else {
            (num, den)
        };
        // Make denominator monic so representation is canonical!
        let lc = rd.lt().unwrap().1.clone();
        let inv = BigRat::one() / lc;
        Self {
            num: rn.scale(&inv),
            den: rd.scale(&inv),
        }
    }

    fn neg(&self) -> Self {
        Self {
            num: self.num.neg(),
            den: self.den.clone(),
        }
    }

    fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.den == other.den {
            return Self::new(self.num.add(&other.num), self.den.clone());
        }
        let g = poly_gcd(&self.den, &other.den);
        let d1 = self.den.exact_div(&g).unwrap_or_else(|| self.den.clone());
        let d2 = other.den.exact_div(&g).unwrap_or_else(|| other.den.clone());
        let num = self.num.mul(&d2).add(&other.num.mul(&d1));
        let den = self.den.mul(&d2);
        Self::new(num, den)
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero(self.num.nvars);
        }
        // Cross-cancel gcds before multiplying!
        let g1 = poly_gcd(&self.num, &other.den);
        let g2 = poly_gcd(&other.num, &self.den);
        let n1 = self.num.exact_div(&g1).unwrap_or_else(|| self.num.clone());
        let d2 = other.den.exact_div(&g1).unwrap_or_else(|| other.den.clone());
        let n2 = other.num.exact_div(&g2).unwrap_or_else(|| other.num.clone());
        let d1 = self.den.exact_div(&g2).unwrap_or_else(|| self.den.clone());
        Self::new(n1.mul(&n2), d1.mul(&d2))
    }

    fn div(&self, other: &Self) -> Self {
        assert!(!other.is_zero());
        self.mul(&Self {
            num: other.den.clone(),
            den: other.num.clone(),
        })
    }

    fn to_json(&self) -> Json {
        let mut m = BTreeMap::new();
        m.insert("num".to_string(), self.num.to_json());
        m.insert("den".to_string(), self.den.to_json());
        Json::Obj(m)
    }
}

// ---------------------------------------------------------------------------
// Exact Baikov Syzygy Generator via BigRat Nullspace over Q[params, z]
// ---------------------------------------------------------------------------

fn gen_monomials(nvars: usize, active_slots: &[usize], max_deg: u32) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    let mut cur = vec![0u32; nvars];
    fn rec(
        idx: usize,
        rem_deg: u32,
        active_slots: &[usize],
        cur: &mut Vec<u32>,
        out: &mut Vec<Vec<u32>>,
    ) {
        if idx == active_slots.len() {
            out.push(cur.clone());
            return;
        }
        let slot = active_slots[idx];
        for d in 0..=rem_deg {
            cur[slot] = d;
            rec(idx + 1, rem_deg - d, active_slots, cur, out);
        }
        cur[slot] = 0;
    }
    rec(0, max_deg, active_slots, &mut cur, &mut out);
    out
}

/// Find basis of Baikov syzygies (a_1..a_nz, b) satisfying sum_i a_i dB/dz_i + b B = 0
/// with deg(a_i) <= max_a_deg and deg(b) <= max_b_deg over the variables actually appearing in B.
fn find_baikov_syzygies(
    b_poly: &Poly,
    nparams: usize,
    nz: usize,
    max_a_deg: u32,
    max_b_deg: u32,
) -> Vec<(Vec<Poly>, Poly)> {
    let ntot = nparams + nz;
    // Active variables: all z_vars plus any param actually occurring in B!
    let mut active = Vec::new();
    for p in 0..nparams {
        if b_poly.deg_var(p) > 0 {
            active.push(p);
        }
    }
    for i in 0..nz {
        active.push(nparams + i);
    }

    let a_mons = gen_monomials(ntot, &active, max_a_deg);
    let b_mons = gen_monomials(ntot, &active, max_b_deg);
    let num_cols = nz * a_mons.len() + b_mons.len();

    let db_dz: Vec<Poly> = (0..nz).map(|i| b_poly.deriv(nparams + i)).collect();

    // Map every output monomial to a row index
    let mut row_map: BTreeMap<Vec<u32>, usize> = BTreeMap::new();
    let mut triplets: Vec<(usize, usize, BigRat)> = Vec::new();

    for i in 0..nz {
        for (m_idx, am) in a_mons.iter().enumerate() {
            let col = i * a_mons.len() + m_idx;
            for (de, dc) in &db_dz[i].terms {
                let mut e = vec![0u32; ntot];
                for k in 0..ntot {
                    e[k] = am[k] + de[k];
                }
                let next_id = row_map.len();
                let r = *row_map.entry(e).or_insert(next_id);
                triplets.push((r, col, dc.clone()));
            }
        }
    }
    for (m_idx, bm) in b_mons.iter().enumerate() {
        let col = nz * a_mons.len() + m_idx;
        for (be, bc) in &b_poly.terms {
            let mut e = vec![0u32; ntot];
            for k in 0..ntot {
                e[k] = bm[k] + be[k];
            }
            let next_id = row_map.len();
            let r = *row_map.entry(e).or_insert(next_id);
            triplets.push((r, col, bc.clone()));
        }
    }

    let num_rows = row_map.len();
    let mut mat = vec![vec![BigRat::zero(); num_cols]; num_rows];
    for (r, c, v) in triplets {
        mat[r][c] = mat[r][c].clone() + v;
    }

    // Exact BigRat RREF to extract nullspace basis
    let mut pivot_cols = Vec::new();
    let mut r = 0;
    for c in 0..num_cols {
        if r >= num_rows {
            break;
        }
        let mut piv = None;
        for rr in r..num_rows {
            if !mat[rr][c].is_zero() {
                piv = Some(rr);
                break;
            }
        }
        let pr = match piv {
            Some(x) => x,
            None => continue,
        };
        mat.swap(r, pr);
        let pv = mat[r][c].clone();
        for col in c..num_cols {
            if !mat[r][col].is_zero() {
                mat[r][col] = mat[r][col].clone() / pv.clone();
            }
        }
        for rr in 0..num_rows {
            if rr == r || mat[rr][c].is_zero() {
                continue;
            }
            let f = mat[rr][c].clone();
            for col in c..num_cols {
                if !mat[r][col].is_zero() {
                    let delta = f.clone() * mat[r][col].clone();
                    mat[rr][col] = mat[rr][col].clone() - delta;
                }
            }
        }
        pivot_cols.push((r, c));
        r += 1;
    }

    let piv_set: BTreeSet<usize> = pivot_cols.iter().map(|&(_, c)| c).collect();
    let mut syzygies = Vec::new();
    for free_c in 0..num_cols {
        if piv_set.contains(&free_c) {
            continue;
        }
        let mut vec_x = vec![BigRat::zero(); num_cols];
        vec_x[free_c] = BigRat::one();
        for &(pr, pc) in &pivot_cols {
            if !mat[pr][free_c].is_zero() {
                vec_x[pc] = -mat[pr][free_c].clone();
            }
        }
        // Clear denominators for clean integer-coeff syzygies
        let mut lcm_den = BigInt::one();
        for x in &vec_x {
            if !x.is_zero() {
                let g = lcm_den.gcd(&x.den);
                let (q, _) = lcm_den.div_rem(&g);
                lcm_den = q * x.den.clone();
            }
        }
        let scale = BigRat::new(lcm_den, BigInt::one());
        let mut a_polys: Vec<Poly> = (0..nz).map(|_| Poly::zero(ntot)).collect();
        for i in 0..nz {
            for (m_idx, am) in a_mons.iter().enumerate() {
                let c = vec_x[i * a_mons.len() + m_idx].clone() * scale.clone();
                if !c.is_zero() {
                    a_polys[i].add_term(am.clone(), c);
                }
            }
        }
        let mut b_res = Poly::zero(ntot);
        for (m_idx, bm) in b_mons.iter().enumerate() {
            let c = vec_x[nz * a_mons.len() + m_idx].clone() * scale.clone();
            if !c.is_zero() {
                b_res.add_term(bm.clone(), c);
            }
        }
        syzygies.push((a_polys, b_res));
    }
    syzygies
}

// ---------------------------------------------------------------------------
// Laporta Sparse Rational-Function Gaussian Elimination with Cofactor Tracking
// ---------------------------------------------------------------------------

fn expand_ibp_rel(
    a_polys: &[Poly],
    b_poly: &Poly,
    gamma_poly: &Poly,
    seed_nu: &[i32],
    nparams: usize,
    nz: usize,
) -> BTreeMap<Vec<i32>, Poly> {
    let mut terms: BTreeMap<Vec<i32>, Poly> = BTreeMap::new();
    let add_poly = |terms: &mut BTreeMap<Vec<i32>, Poly>, p: &Poly, base_nu: &[i32]| {
        for (efull, c) in &p.terms {
            let p_exp = efull[..nparams].to_vec();
            let idx: Vec<i32> = (0..nz).map(|j| base_nu[j] - (efull[nparams + j] as i32)).collect();
            let entry = terms.entry(idx.clone()).or_insert_with(|| Poly::zero(nparams));
            entry.add_term(p_exp, c.clone());
            if entry.is_zero() {
                terms.remove(&idx);
            }
        }
    };

    // (sum da_i/dz_i - gamma * b) * z^{-seed_nu}
    let mut div_a = Poly::zero(nparams + nz);
    for i in 0..nz {
        div_a = div_a.add(&a_polys[i].deriv(nparams + i));
    }
    let front = div_a.sub(&gamma_poly.mul(b_poly));
    add_poly(&mut terms, &front, seed_nu);

    // - sum nu_i * a_i * z^{-seed_nu - e_i}
    for i in 0..nz {
        if seed_nu[i] == 0 || a_polys[i].is_zero() {
            continue;
        }
        let mut shifted = seed_nu.to_vec();
        shifted[i] += 1;
        let scaled = a_polys[i].scale(&BigRat::from_i64(-(seed_nu[i] as i64)));
        add_poly(&mut terms, &scaled, &shifted);
    }
    terms
}

/// Complexity key for Laporta integral ordering (larger = eliminated FIRST; masters = lowest).
fn integral_weight(nu: &[i32], master_set: &BTreeSet<Vec<i32>>) -> (u8, i32, i32, i32, Vec<i32>) {
    if master_set.contains(nu) {
        return (0, 0, 0, 0, nu.to_vec());
    }
    let num_pos: i32 = nu.iter().filter(|&&x| x > 0).count() as i32;
    let sum_pos: i32 = nu.iter().map(|&x| x.max(0)).sum();
    let sum_neg: i32 = nu.iter().map(|&x| (-x).max(0)).sum();
    (1, num_pos, sum_pos + sum_neg, sum_pos, nu.to_vec())
}

#[derive(Clone)]
enum RawRelMeta {
    Ibp { syzygy_index: usize, seed_nu: Vec<i32> },
    Sym { perm: Vec<usize>, nu: Vec<i32> },
}

fn find_baikov_symmetries(b_poly: &Poly, nparams: usize, nz: usize) -> Vec<Vec<usize>> {
    if nz < 2 || nz > 4 {
        return vec![];
    }
    let mut perms = Vec::new();
    let mut cur: Vec<usize> = (0..nz).collect();
    fn gen_p(k: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k == cur.len() {
            out.push(cur.clone());
            return;
        }
        for i in k..cur.len() {
            cur.swap(k, i);
            gen_p(k + 1, cur, out);
            cur.swap(k, i);
        }
    }
    gen_p(0, &mut cur, &mut perms);
    let id: Vec<usize> = (0..nz).collect();
    perms
        .into_iter()
        .filter(|p| *p != id && b_poly.permute_z(nparams, p) == *b_poly)
        .collect()
}

fn syz_to_json(a_polys: &[Poly], b_poly: &Poly) -> Json {
    let mut m = BTreeMap::new();
    m.insert("a".to_string(), Json::Arr(a_polys.iter().map(|p| p.to_json()).collect()));
    m.insert("b".to_string(), b_poly.to_json());
    Json::Obj(m)
}

// ---------------------------------------------------------------------------
// Dispatcher
// ---------------------------------------------------------------------------

pub fn dispatch(op: &str, obj: &BTreeMap<String, Json>) -> Option<Result<Json, String>> {
    match op {
        "baikov_syzygy" => Some(handle_baikov_syzygy(obj)),
        "ibp_reduction" => Some(handle_ibp_reduction(obj)),
        _ => None,
    }
}

fn handle_baikov_syzygy(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let params_json = obj.get("params").ok_or("IBP_MISSING_PARAMS")?;
    let z_json = obj.get("z_vars").ok_or("IBP_MISSING_Z_VARS")?;
    let nparams = params_json.as_arr()?.len();
    let nz = z_json.as_arr()?.len();
    let b_poly = Poly::from_json(obj.get("B").ok_or("IBP_MISSING_B")?, nparams + nz)?;
    let max_a_deg = obj.get("max_a_deg").map(|v| v.as_usize()).transpose()?.unwrap_or(1) as u32;
    let max_b_deg = obj.get("max_b_deg").map(|v| v.as_usize()).transpose()?.unwrap_or(0) as u32;

    let syzs = find_baikov_syzygies(&b_poly, nparams, nz, max_a_deg, max_b_deg);
    let (a_polys, b_res) = syzs.into_iter().next().ok_or("IBP_NO_SYZYGY_FOUND")?;

    let mut claim = BTreeMap::new();
    claim.insert("kind".to_string(), Json::Str("baikov_syzygy".to_string()));
    claim.insert("params".to_string(), params_json.clone());
    claim.insert("z_vars".to_string(), z_json.clone());
    claim.insert("B".to_string(), b_poly.to_json());

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("claim".to_string(), Json::Obj(claim));
    out.insert("witness".to_string(), syz_to_json(&a_polys, &b_res));
    Ok(Json::Obj(out))
}

fn parse_nu(v: &Json, nz: usize) -> Result<Vec<i32>, String> {
    let arr = v.as_arr()?;
    if arr.len() != nz {
        return Err("IBP_NU_LEN".to_string());
    }
    let mut out = Vec::with_capacity(nz);
    for x in arr {
        out.push(x.as_int()?.to_i64().ok_or("IBP_NU_RANGE")? as i32);
    }
    Ok(out)
}

fn handle_ibp_reduction(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let params_json = obj.get("params").ok_or("IBP_MISSING_PARAMS")?;
    let z_json = obj.get("z_vars").ok_or("IBP_MISSING_Z_VARS")?;
    let params_arr = params_json.as_arr()?;
    let nparams = params_arr.len();
    let nz = z_json.as_arr()?.len();
    let ntot = nparams + nz;

    let mut d_idx = None;
    for (i, p) in params_arr.iter().enumerate() {
        if p.as_str()? == "D" {
            d_idx = Some(i);
            break;
        }
    }
    let d_idx = d_idx.ok_or("IBP_PARAMS_MISSING_D")?;

    let b_poly = Poly::from_json(obj.get("B").ok_or("IBP_MISSING_B")?, ntot)?;
    let gamma_obj = obj.get("gamma").ok_or("IBP_MISSING_GAMMA")?.as_obj()?;
    let g_const = gamma_obj.get("const").ok_or("IBP_GAMMA_CONST")?.as_rat()?;
    let g_d = gamma_obj.get("D_coeff").ok_or("IBP_GAMMA_D")?.as_rat()?;
    let gamma_poly = Poly::constant(ntot, g_const).add(&Poly::var(ntot, d_idx).scale(&g_d));

    let target_nu = parse_nu(obj.get("target_index").ok_or("IBP_MISSING_TARGET")?, nz)?;
    let masters_arr = obj.get("masters").ok_or("IBP_MISSING_MASTERS")?.as_arr()?;
    let mut masters = Vec::with_capacity(masters_arr.len());
    for m in masters_arr {
        masters.push(parse_nu(m, nz)?);
    }
    let master_set: BTreeSet<Vec<i32>> = masters.iter().cloned().collect();

    let max_a_deg = obj.get("max_a_deg").map(|v| v.as_usize()).transpose()?.unwrap_or(1) as u32;
    let max_b_deg = obj.get("max_b_deg").map(|v| v.as_usize()).transpose()?.unwrap_or(0) as u32;
    let use_sym = obj.get("use_symmetries").map(|v| match v {
        Json::Bool(b) => Ok(*b),
        _ => Err("IBP_USE_SYM_BOOL".to_string()),
    }).transpose()?.unwrap_or(true);

    // 1. Automatically discover Baikov syzygies!
    let mut syzygies = find_baikov_syzygies(&b_poly, nparams, nz, max_a_deg, max_b_deg);
    if syzygies.is_empty() && max_b_deg == 0 {
        syzygies = find_baikov_syzygies(&b_poly, nparams, nz, max_a_deg, 1);
    }
    if syzygies.is_empty() {
        return Err("IBP_NO_SYZYGIES_DISCOVERED".to_string());
    }

    // 2. Automatically discover Baikov permutation symmetries (if enabled)
    let perms = if use_sym {
        find_baikov_symmetries(&b_poly, nparams, nz)
    } else {
        vec![]
    };

    // 3. Build seed box covering all sub-sectors from 0 up to max(target_nu, masters)
    let mut max_pos = vec![1i32; nz];
    for i in 0..nz {
        max_pos[i] = max_pos[i].max(target_nu[i]);
        for m in &masters {
            max_pos[i] = max_pos[i].max(m[i]);
        }
    }
    // Also allow symmetric permutations of max_pos
    let global_max = *max_pos.iter().max().unwrap_or(&1);
    let sum_cap: i32 = target_nu.iter().map(|&x| x.max(0)).sum::<i32>().max(2);

    let mut seeds: Vec<Vec<i32>> = Vec::new();
    let mut cur = vec![0i32; nz];
    fn gen_seeds(
        idx: usize,
        rem_sum: i32,
        global_max: i32,
        cur: &mut Vec<i32>,
        out: &mut Vec<Vec<i32>>,
    ) {
        if idx == cur.len() {
            if cur.iter().any(|&x| x > 0) {
                out.push(cur.clone());
            }
            return;
        }
        let hi = rem_sum.min(global_max);
        for v in 0..=hi {
            cur[idx] = v;
            gen_seeds(idx + 1, rem_sum - v, global_max, cur, out);
        }
        cur[idx] = 0;
    }
    gen_seeds(0, sum_cap, global_max, &mut cur, &mut seeds);
    // Ensure target_nu itself and shifted-down seeds are present
    if !seeds.contains(&target_nu) {
        seeds.push(target_nu.clone());
    }

    // 4. Generate raw linear relations (IBP + symmetry)
    let mut raw_meta: Vec<RawRelMeta> = Vec::new();
    let mut raw_eqs: Vec<BTreeMap<Vec<i32>, RatFunc>> = Vec::new();
    let mut seen_integrals: BTreeSet<Vec<i32>> = BTreeSet::new();

    for seed in &seeds {
        for (sidx, (a_p, b_p)) in syzygies.iter().enumerate() {
            let expanded = expand_ibp_rel(a_p, b_p, &gamma_poly, seed, nparams, nz);
            if expanded.is_empty() {
                continue;
            }
            let mut row = BTreeMap::new();
            for (idx, p) in expanded {
                seen_integrals.insert(idx.clone());
                row.insert(idx, RatFunc::from_poly(p));
            }
            raw_meta.push(RawRelMeta::Ibp {
                syzygy_index: sidx,
                seed_nu: seed.clone(),
            });
            raw_eqs.push(row);
        }
    }
    // Add symmetry equations I(nu) - I(pi(nu)) = 0 for every seen integral where nu != pi(nu)
    for perm in &perms {
        let integrals_snap: Vec<Vec<i32>> = seen_integrals.iter().cloned().collect();
        for nu in integrals_snap {
            let nu_p: Vec<i32> = (0..nz).map(|i| nu[perm[i]]).collect();
            if nu_p != nu {
                let mut row = BTreeMap::new();
                row.insert(nu.clone(), RatFunc::one(nparams));
                row.insert(nu_p, RatFunc::from_poly(Poly::constant(nparams, BigRat::from_i64(-1))));
                raw_meta.push(RawRelMeta::Sym {
                    perm: perm.clone(),
                    nu,
                });
                raw_eqs.push(row);
            }
        }
    }

    // 5. Sparse Laporta Gauss-Jordan elimination over Q(params) with exact trace tracking!
    // Each reduced row is keyed by its pivot integral `piv` (highest weight non-master in the row).
    // Invariant: row_terms == sum_{r} row_trace[r] * raw_eqs[r]
    let mut pivots: BTreeMap<Vec<i32>, (BTreeMap<Vec<i32>, RatFunc>, BTreeMap<usize, RatFunc>)> =
        BTreeMap::new();

    let reduce_row = |mut row: BTreeMap<Vec<i32>, RatFunc>,
                      mut trace: BTreeMap<usize, RatFunc>,
                      pivots: &BTreeMap<Vec<i32>, (BTreeMap<Vec<i32>, RatFunc>, BTreeMap<usize, RatFunc>)>|
     -> (BTreeMap<Vec<i32>, RatFunc>, BTreeMap<usize, RatFunc>) {
        loop {
            // Find any integral in `row` that is already a pivot
            let hit = row.keys().find(|k| pivots.contains_key(*k)).cloned();
            let piv_k = match hit {
                Some(k) => k,
                None => break,
            };
            let factor = row.get(&piv_k).unwrap().clone();
            let (prow, ptrace) = pivots.get(&piv_k).unwrap();
            for (k, v) in prow {
                let delta = factor.mul(v);
                let nv = match row.get(k) {
                    Some(old) => old.sub(&delta),
                    None => delta.neg(),
                };
                if nv.is_zero() {
                    row.remove(k);
                } else {
                    row.insert(k.clone(), nv);
                }
            }
            for (ridx, rv) in ptrace {
                let delta = factor.mul(rv);
                let nv = match trace.get(ridx) {
                    Some(old) => old.sub(&delta),
                    None => delta.neg(),
                };
                if nv.is_zero() {
                    trace.remove(ridx);
                } else {
                    trace.insert(*ridx, nv);
                }
            }
        }
        (row, trace)
    };

    for (ridx, eq) in raw_eqs.into_iter().enumerate() {
        let mut init_trace = BTreeMap::new();
        init_trace.insert(ridx, RatFunc::one(nparams));
        let (mut row, mut trace) = reduce_row(eq, init_trace, &pivots);
        if row.is_empty() {
            continue;
        }
        // Choose highest-weight non-master integral as pivot
        let best_piv = row
            .keys()
            .filter(|k| !master_set.contains(*k))
            .max_by_key(|k| integral_weight(k, &master_set))
            .cloned();
        let piv_k = match best_piv {
            Some(k) => k,
            None => continue, // relation purely among masters
        };
        let pv = row.get(&piv_k).unwrap().clone();
        for v in row.values_mut() {
            *v = v.div(&pv);
        }
        for v in trace.values_mut() {
            *v = v.div(&pv);
        }

        // Back-substitute `piv_k` out of all existing pivot rows!
        let existing_keys: Vec<Vec<i32>> = pivots.keys().cloned().collect();
        for ek in existing_keys {
            let has_piv = pivots.get(&ek).unwrap().0.contains_key(&piv_k);
            if !has_piv {
                continue;
            }
            let (erow, etrace) = pivots.get_mut(&ek).unwrap();
            let factor = erow.get(&piv_k).unwrap().clone();
            for (k, v) in &row {
                let delta = factor.mul(v);
                let nv = match erow.get(k) {
                    Some(old) => old.sub(&delta),
                    None => delta.neg(),
                };
                if nv.is_zero() {
                    erow.remove(k);
                } else {
                    erow.insert(k.clone(), nv);
                }
            }
            for (ri, rv) in &trace {
                let delta = factor.mul(rv);
                let nv = match etrace.get(ri) {
                    Some(old) => old.sub(&delta),
                    None => delta.neg(),
                };
                if nv.is_zero() {
                    etrace.remove(ri);
                } else {
                    etrace.insert(*ri, nv);
                }
            }
        }
        pivots.insert(piv_k, (row, trace));
    }

    // 6. Check if `target_nu` is completely reduced to `masters`!
    let (trow, ttrace) = match pivots.get(&target_nu) {
        Some(pair) => pair,
        None => {
            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("UNRESOLVED".to_string()));
            out.insert("reason".to_string(), Json::Str("IBP_TARGET_NOT_REDUCED".to_string()));
            return Ok(Json::Obj(out));
        }
    };
    // Ensure all other integrals in trow belong to `masters`
    for k in trow.keys() {
        if *k != target_nu && !master_set.contains(k) {
            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("UNRESOLVED".to_string()));
            out.insert(
                "reason".to_string(),
                Json::Str(format!("IBP_UNREDUCED_INTEGRAL:{:?}", k)),
            );
            return Ok(Json::Obj(out));
        }
    }

    // trow has: 1 * I(target) + sum_{m} row[m] * I(m) == sum_r trace[r] * Rel_r
    // => I(target) - sum_{m} (-row[m]) * I(m) == sum_r trace[r] * Rel_r
    let mut coeffs_json = Vec::with_capacity(masters.len());
    for m in &masters {
        let c_rf = match trow.get(m) {
            Some(v) => v.neg(),
            None => RatFunc::zero(nparams),
        };
        coeffs_json.push(c_rf.to_json());
    }

    let mut rels_json = Vec::new();
    let mut syms_json = Vec::new();
    for (&ridx, mult) in ttrace {
        if mult.is_zero() {
            continue;
        }
        match &raw_meta[ridx] {
            RawRelMeta::Ibp { syzygy_index, seed_nu } => {
                let mut rm = BTreeMap::new();
                rm.insert("syzygy_index".to_string(), Json::Int(BigInt::from_u64(*syzygy_index as u64)));
                rm.insert(
                    "seed_nu".to_string(),
                    Json::Arr(seed_nu.iter().map(|&x| Json::Int(BigInt::from_i64(x as i64))).collect()),
                );
                rm.insert("multiplier".to_string(), mult.to_json());
                rels_json.push(Json::Obj(rm));
            }
            RawRelMeta::Sym { perm, nu } => {
                let mut sm = BTreeMap::new();
                sm.insert(
                    "perm".to_string(),
                    Json::Arr(perm.iter().map(|&x| Json::Int(BigInt::from_u64(x as u64))).collect()),
                );
                sm.insert(
                    "nu".to_string(),
                    Json::Arr(nu.iter().map(|&x| Json::Int(BigInt::from_i64(x as i64))).collect()),
                );
                sm.insert("multiplier".to_string(), mult.to_json());
                syms_json.push(Json::Obj(sm));
            }
        }
    }

    let mut claim = BTreeMap::new();
    claim.insert("kind".to_string(), Json::Str("ibp_reduction".to_string()));
    claim.insert("params".to_string(), params_json.clone());
    claim.insert("z_vars".to_string(), z_json.clone());
    claim.insert("B".to_string(), b_poly.to_json());
    claim.insert("gamma".to_string(), obj.get("gamma").unwrap().clone());
    claim.insert(
        "target_index".to_string(),
        Json::Arr(target_nu.iter().map(|&x| Json::Int(BigInt::from_i64(x as i64))).collect()),
    );
    claim.insert(
        "masters".to_string(),
        Json::Arr(
            masters
                .iter()
                .map(|m| Json::Arr(m.iter().map(|&x| Json::Int(BigInt::from_i64(x as i64))).collect()))
                .collect(),
        ),
    );
    claim.insert("coefficients".to_string(), Json::Arr(coeffs_json));

    let mut witness = BTreeMap::new();
    witness.insert(
        "syzygies".to_string(),
        Json::Arr(syzygies.iter().map(|(a, b)| syz_to_json(a, b)).collect()),
    );
    witness.insert("relations".to_string(), Json::Arr(rels_json));
    witness.insert("symmetries".to_string(), Json::Arr(syms_json));

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("claim".to_string(), Json::Obj(claim));
    out.insert("witness".to_string(), Json::Obj(witness));
    Ok(Json::Obj(out))
}
