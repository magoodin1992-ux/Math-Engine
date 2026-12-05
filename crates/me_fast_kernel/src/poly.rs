//! Multivariate sparse polynomials over BigRat, Buchberger Gröbner basis with
//! cofactor tracking, ideal membership, and Sym^n(Bessel) Picard-Fuchs solver.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::bigint::{BigInt, BigRat};
use crate::json::Json;

pub type Exp = Vec<usize>;

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
pub enum MonomialOrder {
    Lex,
    Grlex,
}

pub fn cmp_exp(a: &Exp, b: &Exp, order: MonomialOrder) -> Ordering {
    match order {
        MonomialOrder::Lex => a.cmp(b),
        MonomialOrder::Grlex => {
            let sa: usize = a.iter().sum();
            let sb: usize = b.iter().sum();
            sa.cmp(&sb).then_with(|| a.cmp(b))
        }
    }
}

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct MPoly {
    pub nvars: usize,
    pub terms: BTreeMap<Exp, BigRat>,
}

impl MPoly {
    pub fn zero(nvars: usize) -> Self {
        Self { nvars, terms: BTreeMap::new() }
    }

    pub fn constant(nvars: usize, c: BigRat) -> Self {
        let mut p = Self::zero(nvars);
        if !c.is_zero() {
            p.terms.insert(vec![0; nvars], c);
        }
        p
    }

    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn add_term(&mut self, exp: Exp, c: BigRat) {
        if c.is_zero() {
            return;
        }
        let next = match self.terms.remove(&exp) {
            Some(old) => old + c,
            None => c,
        };
        if !next.is_zero() {
            self.terms.insert(exp, next);
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (e, c) in &other.terms {
            out.add_term(e.clone(), c.clone());
        }
        out
    }

    pub fn sub(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (e, c) in &other.terms {
            out.add_term(e.clone(), -c.clone());
        }
        out
    }

    pub fn scale(&self, s: &BigRat) -> Self {
        if s.is_zero() || self.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut out = Self::zero(self.nvars);
        for (e, c) in &self.terms {
            out.terms.insert(e.clone(), c.clone() * s.clone());
        }
        out
    }

    pub fn mul_term(&self, shift: &Exp, s: &BigRat) -> Self {
        if s.is_zero() || self.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut out = Self::zero(self.nvars);
        for (e, c) in &self.terms {
            let ne: Exp = e.iter().zip(shift.iter()).map(|(x, y)| x + y).collect();
            out.terms.insert(ne, c.clone() * s.clone());
        }
        out
    }

    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero(self.nvars);
        }
        let mut out = Self::zero(self.nvars);
        for (e1, c1) in &self.terms {
            for (e2, c2) in &other.terms {
                let ne: Exp = e1.iter().zip(e2.iter()).map(|(x, y)| x + y).collect();
                out.add_term(ne, c1.clone() * c2.clone());
            }
        }
        out
    }

    pub fn leading_term(&self, order: MonomialOrder) -> Option<(Exp, BigRat)> {
        self.terms
            .iter()
            .max_by(|(e1, _), (e2, _)| cmp_exp(e1, e2, order))
            .map(|(e, c)| (e.clone(), c.clone()))
    }

    pub fn from_json(v: &Json, nvars: usize) -> Result<Self, String> {
        let arr = v.as_arr()?;
        let mut out = Self::zero(nvars);
        for item in arr {
            let obj = item.as_obj()?;
            let exp_arr = obj.get("exp").ok_or("POLY_MISSING_EXP")?.as_arr()?;
            if exp_arr.len() != nvars {
                return Err("POLY_EXP_LEN".to_string());
            }
            let mut exp = Vec::with_capacity(nvars);
            for e in exp_arr {
                exp.push(e.as_usize()?);
            }
            let coeff = obj.get("coeff").ok_or("POLY_MISSING_COEFF")?.as_rat()?;
            out.add_term(exp, coeff);
        }
        Ok(out)
    }

    pub fn to_json(&self) -> Json {
        let mut items = Vec::with_capacity(self.terms.len());
        for (e, c) in &self.terms {
            let mut obj = BTreeMap::new();
            obj.insert(
                "exp".to_string(),
                Json::Arr(e.iter().map(|&x| Json::Int(BigInt::from_u64(x as u64))).collect()),
            );
            obj.insert("coeff".to_string(), Json::rat(c));
            items.push(Json::Obj(obj));
        }
        Json::Arr(items)
    }
}

fn exp_divisible(a: &Exp, b: &Exp) -> Option<Exp> {
    let mut diff = Vec::with_capacity(a.len());
    for (x, y) in a.iter().zip(b.iter()) {
        if x < y {
            return None;
        }
        diff.push(x - y);
    }
    Some(diff)
}

fn exp_coprime(a: &Exp, b: &Exp) -> bool {
    a.iter().zip(b.iter()).all(|(&x, &y)| x == 0 || y == 0)
}

fn exp_lcm(a: &Exp, b: &Exp) -> Exp {
    a.iter().zip(b.iter()).map(|(&x, &y)| x.max(y)).collect()
}

/// Multivariate division: returns (quotients, remainder) with f = sum_i q_i * divs[i] + r
/// and LM(q_i * divs[i]) <= LM(f) for all nonzero q_i.
pub fn poly_divmod(
    f: &MPoly,
    divs: &[MPoly],
    order: MonomialOrder,
) -> (Vec<MPoly>, MPoly) {
    let n = f.nvars;
    let mut q: Vec<MPoly> = (0..divs.len()).map(|_| MPoly::zero(n)).collect();
    let mut r = MPoly::zero(n);
    let mut p = f.clone();
    let lts: Vec<Option<(Exp, BigRat)>> = divs.iter().map(|d| d.leading_term(order)).collect();

    while let Some((lm_p, lc_p)) = p.leading_term(order) {
        let mut divided = false;
        for (i, lt_opt) in lts.iter().enumerate() {
            if let Some((lm_d, lc_d)) = lt_opt {
                if let Some(shift) = exp_divisible(&lm_p, lm_d) {
                    let factor = lc_p.clone() / lc_d.clone();
                    q[i].add_term(shift.clone(), factor.clone());
                    let subtrahend = divs[i].mul_term(&shift, &factor);
                    p = p.sub(&subtrahend);
                    divided = true;
                    break;
                }
            }
        }
        if !divided {
            p.terms.remove(&lm_p);
            r.add_term(lm_p, lc_p);
        }
    }
    (q, r)
}

pub fn s_poly(g1: &MPoly, g2: &MPoly, order: MonomialOrder) -> (MPoly, Exp, BigRat, Exp, BigRat) {
    let (lm1, lc1) = g1.leading_term(order).unwrap();
    let (lm2, lc2) = g2.leading_term(order).unwrap();
    let lcm = exp_lcm(&lm1, &lm2);
    let sh1: Exp = lcm.iter().zip(lm1.iter()).map(|(l, a)| l - a).collect();
    let sh2: Exp = lcm.iter().zip(lm2.iter()).map(|(l, b)| l - b).collect();
    let inv1 = BigRat::one() / lc1;
    let inv2 = BigRat::one() / lc2;
    let s = g1.mul_term(&sh1, &inv1).sub(&g2.mul_term(&sh2, &inv2));
    (s, sh1, inv1, sh2, inv2)
}

pub struct GroebnerResult {
    pub basis: Vec<MPoly>,
    pub basis_from_generators: Vec<Vec<MPoly>>,
    pub generators_from_basis: Vec<Vec<MPoly>>,
    pub s_poly_cofactors: BTreeMap<String, Vec<MPoly>>,
}

/// Buchberger's algorithm with exact cofactor tracking.
pub fn compute_groebner_basis(
    gens: &[MPoly],
    order: MonomialOrder,
    max_steps: usize,
) -> Result<GroebnerResult, String> {
    if gens.is_empty() {
        return Err("GB_EMPTY_GENERATORS".to_string());
    }
    let n = gens[0].nvars;
    let m = gens.len();
    let mut basis: Vec<MPoly> = Vec::new();
    let mut cofs: Vec<Vec<MPoly>> = Vec::new();

    for (idx, g) in gens.iter().enumerate() {
        if g.is_zero() {
            continue;
        }
        let (_, lc) = g.leading_term(order).unwrap();
        let inv = BigRat::one() / lc;
        basis.push(g.scale(&inv));
        let mut row: Vec<MPoly> = (0..m).map(|_| MPoly::zero(n)).collect();
        row[idx] = MPoly::constant(n, inv);
        cofs.push(row);
    }
    if basis.is_empty() {
        return Err("GB_ALL_GENERATORS_ZERO".to_string());
    }

    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for i in 0..basis.len() {
        for j in (i + 1)..basis.len() {
            pairs.push((i, j));
        }
    }

    let mut steps = 0usize;
    let mut cursor = 0usize;
    while cursor < pairs.len() {
        steps += 1;
        if steps > max_steps {
            return Err("GB_STEP_BUDGET_EXCEEDED".to_string());
        }
        let (i, j) = pairs[cursor];
        cursor += 1;
        let lm_i = basis[i].leading_term(order).unwrap().0;
        let lm_j = basis[j].leading_term(order).unwrap().0;
        if exp_coprime(&lm_i, &lm_j) {
            continue;
        }
        let (sp, sh1, inv1, sh2, inv2) = s_poly(&basis[i], &basis[j], order);
        if sp.is_zero() {
            continue;
        }
        let (q, rem) = poly_divmod(&sp, &basis, order);
        if !rem.is_zero() {
            let (_, lc_r) = rem.leading_term(order).unwrap();
            let inv_r = BigRat::one() / lc_r;
            // Compute exact cofactors of rem in terms of original generators:
            // rem = sh1*inv1*basis[i] - sh2*inv2*basis[j] - sum_k q[k]*basis[k]
            let mut new_cof: Vec<MPoly> = (0..m).map(|_| MPoly::zero(n)).collect();
            for col in 0..m {
                let mut acc = cofs[i][col]
                    .mul_term(&sh1, &inv1)
                    .sub(&cofs[j][col].mul_term(&sh2, &inv2));
                for k in 0..basis.len() {
                    if !q[k].is_zero() && !cofs[k][col].is_zero() {
                        acc = acc.sub(&q[k].mul(&cofs[k][col]));
                    }
                }
                new_cof[col] = acc.scale(&inv_r);
            }
            let new_idx = basis.len();
            basis.push(rem.scale(&inv_r));
            cofs.push(new_cof);
            for prev in 0..new_idx {
                pairs.push((prev, new_idx));
            }
        }
    }

    // Compute F <= <G> cofactors
    let mut f_from_g = Vec::with_capacity(m);
    for f in gens {
        let (q, r) = poly_divmod(f, &basis, order);
        if !r.is_zero() {
            return Err("GB_INTERNAL_F_NOT_REDUCED".to_string());
        }
        f_from_g.push(q);
    }

    // Compute Buchberger S-poly reduction cofactors for all non-coprime pairs
    let mut s_map = BTreeMap::new();
    for i in 0..basis.len() {
        let lm_i = basis[i].leading_term(order).unwrap().0;
        for j in (i + 1)..basis.len() {
            let lm_j = basis[j].leading_term(order).unwrap().0;
            if exp_coprime(&lm_i, &lm_j) {
                continue;
            }
            let (sp, _, _, _, _) = s_poly(&basis[i], &basis[j], order);
            let (q, r) = poly_divmod(&sp, &basis, order);
            if !r.is_zero() {
                return Err("GB_INTERNAL_SPOLY_NONZERO".to_string());
            }
            s_map.insert(format!("{},{}", i, j), q);
        }
    }

    Ok(GroebnerResult {
        basis,
        basis_from_generators: cofs,
        generators_from_basis: f_from_g,
        s_poly_cofactors: s_map,
    })
}

// ============================================================================
// Univariate Q[X] and Q(X) exact algebra for Sym^n(Bessel) Picard-Fuchs solver
// ============================================================================

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct UPoly {
    pub c: Vec<BigRat>, // ascending powers; canonical zero = vec![0]
}

impl UPoly {
    pub fn zero() -> Self {
        Self { c: vec![BigRat::zero()] }
    }

    pub fn one() -> Self {
        Self { c: vec![BigRat::one()] }
    }

    pub fn from_vec(mut c: Vec<BigRat>) -> Self {
        while c.len() > 1 && c.last().unwrap().is_zero() {
            c.pop();
        }
        if c.is_empty() {
            c.push(BigRat::zero());
        }
        Self { c }
    }

    pub fn is_zero(&self) -> bool {
        self.c.len() == 1 && self.c[0].is_zero()
    }

    pub fn deg(&self) -> usize {
        self.c.len() - 1
    }

    pub fn lc(&self) -> &BigRat {
        self.c.last().unwrap()
    }

    pub fn add(&self, o: &Self) -> Self {
        let n = self.c.len().max(o.c.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let a = self.c.get(i).cloned().unwrap_or_else(BigRat::zero);
            let b = o.c.get(i).cloned().unwrap_or_else(BigRat::zero);
            out.push(a + b);
        }
        Self::from_vec(out)
    }

    pub fn sub(&self, o: &Self) -> Self {
        let n = self.c.len().max(o.c.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let a = self.c.get(i).cloned().unwrap_or_else(BigRat::zero);
            let b = o.c.get(i).cloned().unwrap_or_else(BigRat::zero);
            out.push(a - b);
        }
        Self::from_vec(out)
    }

    pub fn scale(&self, s: &BigRat) -> Self {
        if s.is_zero() || self.is_zero() {
            return Self::zero();
        }
        Self::from_vec(self.c.iter().map(|v| v.clone() * s.clone()).collect())
    }

    pub fn mul(&self, o: &Self) -> Self {
        if self.is_zero() || o.is_zero() {
            return Self::zero();
        }
        let mut out = vec![BigRat::zero(); self.c.len() + o.c.len() - 1];
        for (i, a) in self.c.iter().enumerate() {
            if a.is_zero() {
                continue;
            }
            for (j, b) in o.c.iter().enumerate() {
                if !b.is_zero() {
                    out[i + j] = out[i + j].clone() + a.clone() * b.clone();
                }
            }
        }
        Self::from_vec(out)
    }

    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut res = Self::one();
        let mut base = self.clone();
        while exp > 0 {
            if exp & 1 == 1 {
                res = res.mul(&base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        res
    }

    pub fn divmod(&self, b: &Self) -> (Self, Self) {
        assert!(!b.is_zero(), "UPoly division by zero");
        let mut a = self.c.clone();
        let db = b.deg();
        if a.len() - 1 < db {
            return (Self::zero(), Self::from_vec(a));
        }
        let mut q = vec![BigRat::zero(); a.len() - db];
        let b_lc = b.lc().clone();
        for i in (db..a.len()).rev() {
            let factor = a[i].clone() / b_lc.clone();
            q[i - db] = factor.clone();
            if !factor.is_zero() {
                for j in 0..=db {
                    a[i - db + j] = a[i - db + j].clone() - factor.clone() * b.c[j].clone();
                }
            }
        }
        (Self::from_vec(q), Self::from_vec(a))
    }

    pub fn gcd(&self, other: &Self) -> Self {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            let (_, r) = a.divmod(&b);
            a = b;
            b = r;
        }
        if a.is_zero() {
            a
        } else {
            a.scale(&(BigRat::one() / a.lc().clone()))
        }
    }

    pub fn eval_i64(&self, k: i64) -> BigRat {
        let kv = BigRat::from_i64(k);
        let mut acc = BigRat::zero();
        for coeff in self.c.iter().rev() {
            acc = acc * kv.clone() + coeff.clone();
        }
        acc
    }

    pub fn to_json(&self) -> Json {
        Json::Arr(self.c.iter().map(Json::rat).collect())
    }
}

#[derive(Clone, Debug)]
struct RatFunc {
    n: UPoly,
    d: UPoly,
}

impl RatFunc {
    fn new(n: UPoly, d: UPoly) -> Self {
        assert!(!d.is_zero());
        if n.is_zero() {
            return Self { n: UPoly::zero(), d: UPoly::one() };
        }
        let g = n.gcd(&d);
        let (qn, _) = n.divmod(&g);
        let (qd, _) = d.divmod(&g);
        let inv_lc = BigRat::one() / qd.lc().clone();
        Self { n: qn.scale(&inv_lc), d: qd.scale(&inv_lc) }
    }

    fn zero() -> Self {
        Self { n: UPoly::zero(), d: UPoly::one() }
    }

    fn one() -> Self {
        Self { n: UPoly::one(), d: UPoly::one() }
    }

    fn is_zero(&self) -> bool {
        self.n.is_zero()
    }

    fn add(&self, o: &Self) -> Self {
        Self::new(self.n.mul(&o.d).add(&o.n.mul(&self.d)), self.d.mul(&o.d))
    }

    fn sub(&self, o: &Self) -> Self {
        Self::new(self.n.mul(&o.d).sub(&o.n.mul(&self.d)), self.d.mul(&o.d))
    }

    fn mul(&self, o: &Self) -> Self {
        Self::new(self.n.mul(&o.n), self.d.mul(&o.d))
    }

    fn div(&self, o: &Self) -> Self {
        Self::new(self.n.mul(&o.d), self.d.mul(&o.n))
    }

    fn neg(&self) -> Self {
        Self { n: self.n.scale(&BigRat::from_i64(-1)), d: self.d.clone() }
    }
}

fn theta_bessel_step(poly: &BTreeMap<(usize, usize, usize), BigRat>) -> BTreeMap<(usize, usize, usize), BigRat> {
    let mut out: BTreeMap<(usize, usize, usize), BigRat> = BTreeMap::new();
    let mut add = |k: (usize, usize, usize), v: BigRat| {
        if v.is_zero() {
            return;
        }
        let next = match out.remove(&k) {
            Some(old) => old + v,
            None => v,
        };
        if !next.is_zero() {
            out.insert(k, next);
        }
    };
    for (&(px, py, pdy), c) in poly {
        if px > 0 {
            add((px, py, pdy), c.clone() * BigRat::from_i64((2 * px) as i64));
        }
        if py > 0 {
            add((px, py - 1, pdy + 1), c.clone() * BigRat::from_i64(py as i64));
        }
        if pdy > 0 {
            add((px + 1, py + 1, pdy - 1), c.clone() * BigRat::from_i64((4 * pdy) as i64));
        }
    }
    out
}

pub struct BananaPFResult {
    pub edge_count: usize,
    pub bessel_operator_b: Vec<UPoly>,
    pub recurrence_polys: Vec<UPoly>,
    pub common_factor_poly: UPoly,
}

/// Exact Sym^n(Bessel) Weyl-algebra nullspace solver over Q(X) + Borel-squared Picard-Fuchs recurrence.
pub fn compute_banana_pf(n: usize) -> Result<BananaPFResult, String> {
    if !(2..=10).contains(&n) {
        return Err("PF_EDGE_COUNT_RANGE".to_string());
    }
    let mut derivs: Vec<BTreeMap<(usize, usize, usize), BigRat>> = Vec::with_capacity(n + 2);
    let mut y_n = BTreeMap::new();
    y_n.insert((0, n, 0), BigRat::one());
    derivs.push(y_n);
    for _ in 0..=n {
        derivs.push(theta_bessel_step(derivs.last().unwrap()));
    }

    // Build (n+1) x (n+2) matrix over Q(X)
    let mut mat: Vec<Vec<RatFunc>> = vec![vec![RatFunc::zero(); n + 2]; n + 1];
    for k in 0..=(n + 1) {
        for (&(px, _, pdy), c) in &derivs[k] {
            let mut p = vec![BigRat::zero(); px + 1];
            p[px] = c.clone();
            let rf = RatFunc::new(UPoly::from_vec(p), UPoly::one());
            mat[pdy][k] = mat[pdy][k].add(&rf);
        }
    }

    // RREF over Q(X)
    for col in 0..=n {
        let piv = (col..=n)
            .find(|&r| !mat[r][col].is_zero())
            .ok_or("PF_SINGULAR_SYMN_BASIS")?;
        mat.swap(col, piv);
        let p = mat[col][col].clone();
        for c2 in 0..=(n + 1) {
            mat[col][c2] = mat[col][c2].div(&p);
        }
        for r in 0..=n {
            if r != col && !mat[r][col].is_zero() {
                let f = mat[r][col].clone();
                for c2 in 0..=(n + 1) {
                    let sub = f.mul(&mat[col][c2]);
                    mat[r][c2] = mat[r][c2].sub(&sub);
                }
            }
        }
    }

    let mut coeffs: Vec<RatFunc> = (0..=n).map(|k| mat[k][n + 1].neg()).collect();
    coeffs.push(RatFunc::one());

    let mut lcm_d = UPoly::one();
    for c in &coeffs {
        let g = lcm_d.gcd(&c.d);
        let (q, _) = c.d.divmod(&g);
        lcm_d = lcm_d.mul(&q);
    }
    let b_polys: Vec<UPoly> = coeffs
        .iter()
        .map(|c| c.n.mul(&lcm_d).divmod(&c.d).0)
        .collect();

    // Derive Borel-squared recurrence S_m(k)
    let max_m = b_polys.iter().map(|p| p.c.len()).max().unwrap_or(1) - 1;
    let mut s_polys = Vec::with_capacity(max_m + 1);
    for m in 0..=max_m {
        let mut falling = UPoly::one();
        for i in 0..m {
            falling = falling.mul(&UPoly::from_vec(vec![
                BigRat::from_i64(-(i as i64)),
                BigRat::one(),
            ]));
        }
        let falling_sq = falling.mul(&falling);
        let mut inner = UPoly::zero();
        let lin_2km = UPoly::from_vec(vec![
            BigRat::from_i64(-2 * (m as i64)),
            BigRat::from_i64(2),
        ]);
        for (j, px) in b_polys.iter().enumerate() {
            if m < px.c.len() && !px.c[m].is_zero() {
                let term = lin_2km.pow_u32(j as u32).scale(&px.c[m]);
                inner = inner.add(&term);
            }
        }
        s_polys.push(falling_sq.mul(&inner));
    }

    // Factor out polynomial GCD C(k) and scale so R_0(k) is monic
    let mut g_poly = s_polys[0].clone();
    for sp in &s_polys[1..] {
        if !sp.is_zero() {
            g_poly = g_poly.gcd(sp);
        }
    }
    let mut r_polys: Vec<UPoly> = s_polys.iter().map(|sp| sp.divmod(&g_poly).0).collect();
    // Make R_0(k) monic by absorbing R_0.lc() into common_factor_poly
    let r0_lc = r_polys[0].lc().clone();
    let inv_r0_lc = BigRat::one() / r0_lc.clone();
    for rp in &mut r_polys {
        *rp = rp.scale(&inv_r0_lc);
    }
    let common_factor = g_poly.scale(&r0_lc);

    Ok(BananaPFResult {
        edge_count: n,
        bessel_operator_b: b_polys,
        recurrence_polys: r_polys,
        common_factor_poly: common_factor,
    })
}
