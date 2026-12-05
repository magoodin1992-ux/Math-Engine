//! PR-004B2 (V2-DUD-03 Part 2A): Untrusted native Rust automated exact rational
//! SOS / Positivstellensatz synthesizer (Peyrl-Parrilo SDP alternating projections
//! + exact BigRat affine-subspace projection + exact BigRat LDL^T factorization).
//!
//! NEVER proof authority: every emitted SOS / Positivstellensatz witness is
//! formatted directly for and independently replayed by
//! `engine/math_cipher/poly_syzygy_checker.py` (`kind = "positivstellensatz_sos"`).

use std::collections::BTreeMap;

use crate::bigint::{BigInt, BigRat};
use crate::json::Json;

// ---------------------------------------------------------------------------
// Exact Sparse Multivariate Polynomial over Q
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

    fn from_json(v: &Json, nvars: usize) -> Result<Self, String> {
        let arr = v.as_arr()?;
        let mut p = Self::zero(nvars);
        for item in arr {
            let obj = item.as_obj()?;
            let earr = obj.get("exp").ok_or("SOS_MISSING_EXP")?.as_arr()?;
            if earr.len() != nvars {
                return Err("SOS_EXP_LEN".to_string());
            }
            let mut exp = Vec::with_capacity(nvars);
            for e in earr {
                exp.push(e.as_usize()? as u32);
            }
            let c = obj.get("coeff").ok_or("SOS_MISSING_COEFF")?.as_rat()?;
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

    fn total_deg(&self) -> u32 {
        self.terms
            .keys()
            .map(|e| e.iter().copied().sum::<u32>())
            .max()
            .unwrap_or(0)
    }
}

fn bigrat_to_f64(r: &BigRat) -> f64 {
    let n: f64 = r.num.to_decimal().parse().unwrap_or(0.0);
    let d: f64 = r.den.to_decimal().parse().unwrap_or(1.0);
    n / d
}

fn f64_to_bigrat(x: f64, scale: i64) -> BigRat {
    let scaled = (x * (scale as f64)).round() as i64;
    BigRat::new(BigInt::from_i64(scaled), BigInt::from_i64(scale))
}

fn gen_monomials(nvars: usize, max_deg: u32) -> Vec<Vec<u32>> {
    let mut out = Vec::new();
    let mut cur = vec![0u32; nvars];
    fn rec(idx: usize, rem: u32, cur: &mut Vec<u32>, out: &mut Vec<Vec<u32>>) {
        if idx == cur.len() {
            out.push(cur.clone());
            return;
        }
        for d in 0..=rem {
            cur[idx] = d;
            rec(idx + 1, rem - d, cur, out);
        }
        cur[idx] = 0;
    }
    rec(0, max_deg, &mut cur, &mut out);
    out
}

/// Prune basis monomials using the Newton-polytope axis box of `f` (for global_nonnegative).
fn newton_pruned_basis(f: &Poly) -> Vec<Vec<u32>> {
    let n = f.nvars;
    let max_tot = f.total_deg();
    let half_tot = max_tot / 2;
    let mut min_e = vec![u32::MAX; n];
    let mut max_e = vec![0u32; n];
    for e in f.terms.keys() {
        for i in 0..n {
            min_e[i] = min_e[i].min(e[i]);
            max_e[i] = max_e[i].max(e[i]);
        }
    }
    if f.terms.is_empty() {
        return vec![vec![0; n]];
    }
    let min_tot = f
        .terms
        .keys()
        .map(|e| e.iter().copied().sum::<u32>())
        .min()
        .unwrap_or(0);
    let all = gen_monomials(n, half_tot);
    let mut kept: Vec<Vec<u32>> = all
        .into_iter()
        .filter(|m| {
            let td: u32 = m.iter().copied().sum();
            2 * td >= min_tot
                && 2 * td <= max_tot
                && (0..n).all(|i| 2 * m[i] >= min_e[i] && 2 * m[i] <= max_e[i])
        })
        .collect();
    if kept.is_empty() {
        kept.push(vec![0; n]);
    }
    kept
}

// ---------------------------------------------------------------------------
// Jacobi Symmetric Eigendecomposition (f64) -> PSD Cone Projection
// ---------------------------------------------------------------------------

fn project_psd_f64(mat: &mut [f64], dim: usize, min_eig: f64) {
    if dim == 0 {
        return;
    }
    if dim == 1 {
        if mat[0] < min_eig {
            mat[0] = min_eig;
        }
        return;
    }
    // Symmetrize
    let mut a = vec![0.0f64; dim * dim];
    for i in 0..dim {
        a[i * dim + i] = mat[i * dim + i];
        for j in (i + 1)..dim {
            let v = 0.5 * (mat[i * dim + j] + mat[j * dim + i]);
            a[i * dim + j] = v;
            a[j * dim + i] = v;
        }
    }
    // Eigenvectors V = I
    let mut v = vec![0.0f64; dim * dim];
    for i in 0..dim {
        v[i * dim + i] = 1.0;
    }
    // Cyclic Jacobi sweeps
    for _sweep in 0..60 {
        let mut max_off = 0.0f64;
        for p in 0..dim {
            for q in (p + 1)..dim {
                let apq = a[p * dim + q];
                if apq.abs() > max_off {
                    max_off = apq.abs();
                }
                if apq.abs() < 1e-14 {
                    continue;
                }
                let app = a[p * dim + p];
                let aqq = a[q * dim + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p * dim + p] = app - t * apq;
                a[q * dim + q] = aqq + t * apq;
                a[p * dim + q] = 0.0;
                a[q * dim + p] = 0.0;
                for r in 0..dim {
                    if r == p || r == q {
                        continue;
                    }
                    let arp = a[r * dim + p];
                    let arq = a[r * dim + q];
                    a[r * dim + p] = c * arp - s * arq;
                    a[p * dim + r] = a[r * dim + p];
                    a[r * dim + q] = s * arp + c * arq;
                    a[q * dim + r] = a[r * dim + q];
                }
                for r in 0..dim {
                    let vrp = v[r * dim + p];
                    let vrq = v[r * dim + q];
                    v[r * dim + p] = c * vrp - s * vrq;
                    v[r * dim + q] = s * vrp + c * vrq;
                }
            }
        }
        if max_off < 1e-13 {
            break;
        }
    }
    // Reconstruct V * diag(max(eig, min_eig)) * V^T
    for i in 0..dim {
        for j in i..dim {
            let mut sum = 0.0f64;
            for k in 0..dim {
                let lam = a[k * dim + k].max(min_eig);
                sum += lam * v[i * dim + k] * v[j * dim + k];
            }
            mat[i * dim + j] = sum;
            mat[j * dim + i] = sum;
        }
    }
}

// ---------------------------------------------------------------------------
// Exact BigRat LDL^T Factorization (Q = L D L^T, L lower-triangular, D >= 0)
// ---------------------------------------------------------------------------

fn exact_ldlt(q: &[Vec<BigRat>]) -> Option<(Vec<Vec<BigRat>>, Vec<BigRat>)> {
    let n = q.len();
    let mut l = vec![vec![BigRat::zero(); n]; n];
    let mut d = vec![BigRat::zero(); n];
    for i in 0..n {
        l[i][i] = BigRat::one();
    }
    for j in 0..n {
        let mut dj = q[j][j].clone();
        for k in 0..j {
            if !d[k].is_zero() && !l[j][k].is_zero() {
                dj = dj - d[k].clone() * l[j][k].clone() * l[j][k].clone();
            }
        }
        if dj.num.is_negative() {
            return None;
        }
        d[j] = dj.clone();
        for i in (j + 1)..n {
            let mut s = q[i][j].clone();
            for k in 0..j {
                if !d[k].is_zero() && !l[i][k].is_zero() && !l[j][k].is_zero() {
                    s = s - d[k].clone() * l[i][k].clone() * l[j][k].clone();
                }
            }
            if dj.is_zero() {
                if !s.is_zero() {
                    return None; // Not PSD (0 pivot with nonzero off-diagonal residual)
                }
                l[i][j] = BigRat::zero();
            } else {
                l[i][j] = s / dj.clone();
            }
        }
    }
    Some((l, d))
}

fn sos_block_to_json(basis: &[Vec<u32>], l: &[Vec<BigRat>], d: &[BigRat]) -> Json {
    let basis_json: Vec<Json> = basis
        .iter()
        .map(|exp| {
            let mut term = BTreeMap::new();
            term.insert(
                "exp".to_string(),
                Json::Arr(exp.iter().map(|&e| Json::Int(BigInt::from_u64(e as u64))).collect()),
            );
            term.insert("coeff".to_string(), Json::rat(&BigRat::one()));
            Json::Arr(vec![Json::Obj(term)])
        })
        .collect();
    let l_json: Vec<Json> = l
        .iter()
        .map(|row| Json::Arr(row.iter().map(Json::rat).collect()))
        .collect();
    let d_json: Vec<Json> = d.iter().map(Json::rat).collect();

    let mut m = BTreeMap::new();
    m.insert("basis".to_string(), Json::Arr(basis_json));
    m.insert("L".to_string(), Json::Arr(l_json));
    m.insert("D".to_string(), Json::Arr(d_json));
    Json::Obj(m)
}

// ---------------------------------------------------------------------------
// Unified Peyrl-Parrilo Rational SDP Engine (Affine Subspace + PSD Blocks)
// ---------------------------------------------------------------------------

struct BlockSpec {
    basis: Vec<Vec<u32>>,
    offset: usize, // start index in decision vector y
}

/// Solve exact rational Positivstellensatz / SOS system:
///   target == slack + sigma_0 + sum_i sigma_i * g_i + sum_j q_j * h_j
/// where each sigma_k = v_k^T Q_k v_k with Q_k >= 0 (exact BigRat LDL^T).
#[allow(clippy::too_many_arguments)]
fn synthesize_sos_system(
    nvars: usize,
    target: &Poly,
    ineqs: &[Poly],
    eqs: &[Poly],
    bases: Vec<Vec<Vec<u32>>>, // len = 1 + ineqs.len()
    eq_bases: Vec<Vec<Vec<u32>>>,
    slack: &BigRat,
) -> Option<(Vec<(Vec<Vec<u32>>, Vec<Vec<BigRat>>, Vec<BigRat>)>, Vec<Poly>)> {
    // 1. Lay out decision variables:
    //    For each PSD block k of dim d_k: upper-triangular entries (i <= j), count = d_k*(d_k+1)/2
    //    For each equality cofactor j: one scalar per monomial in eq_bases[j]
    let mut blocks = Vec::new();
    let mut offset = 0usize;
    for b in bases {
        let d = b.len();
        blocks.push(BlockSpec { basis: b, offset });
        offset += d * (d + 1) / 2;
    }
    let mut eq_offsets = Vec::new();
    for eb in &eq_bases {
        eq_offsets.push(offset);
        offset += eb.len();
    }
    let num_vars = offset;
    if num_vars == 0 {
        return None;
    }

    // 2. Build exact linear system A * y = rhs over BigRat (one row per output monomial!)
    let mut row_map: BTreeMap<Vec<u32>, usize> = BTreeMap::new();
    let mut triplets: Vec<(usize, usize, BigRat)> = Vec::new();

    let mut get_row = |exp: Vec<u32>| -> usize {
        let next = row_map.len();
        *row_map.entry(exp).or_insert(next)
    };

    // Ensure all target monomials have rows
    for exp in target.terms.keys() {
        get_row(exp.clone());
    }
    if !slack.is_zero() {
        get_row(vec![0; nvars]);
    }

    // Helper: index of (i, j) with i <= j in block of dim d
    let tri_idx = |d: usize, i: usize, j: usize| -> usize { i * d - i * (i.saturating_sub(1)) / 2 + (j - i) };

    // Block 0: sigma_0 (multiplied by 1)
    {
        let blk = &blocks[0];
        let d = blk.basis.len();
        for i in 0..d {
            for j in i..d {
                let mut e = vec![0u32; nvars];
                for v in 0..nvars {
                    e[v] = blk.basis[i][v] + blk.basis[j][v];
                }
                let r = get_row(e);
                let col = blk.offset + tri_idx(d, i, j);
                let mult = if i == j { BigRat::one() } else { BigRat::from_i64(2) };
                triplets.push((r, col, mult));
            }
        }
    }

    // Blocks 1..=ineqs.len(): sigma_k * g_{k-1}
    for (g_idx, g) in ineqs.iter().enumerate() {
        let blk = &blocks[1 + g_idx];
        let d = blk.basis.len();
        for i in 0..d {
            for j in i..d {
                let col = blk.offset + tri_idx(d, i, j);
                let mult = if i == j { BigRat::one() } else { BigRat::from_i64(2) };
                for (ge, gc) in &g.terms {
                    let mut e = vec![0u32; nvars];
                    for v in 0..nvars {
                        e[v] = blk.basis[i][v] + blk.basis[j][v] + ge[v];
                    }
                    let r = get_row(e);
                    triplets.push((r, col, gc.clone() * mult.clone()));
                }
            }
        }
    }

    // Equality cofactors: q_j * h_j
    for (h_idx, h) in eqs.iter().enumerate() {
        let eb = &eq_bases[h_idx];
        let base_col = eq_offsets[h_idx];
        for (m_idx, me) in eb.iter().enumerate() {
            let col = base_col + m_idx;
            for (he, hc) in &h.terms {
                let mut e = vec![0u32; nvars];
                for v in 0..nvars {
                    e[v] = me[v] + he[v];
                }
                let r = get_row(e);
                triplets.push((r, col, hc.clone()));
            }
        }
    }

    let num_rows = row_map.len();
    let mut mat = vec![vec![BigRat::zero(); num_vars + 1]; num_rows];
    for (r, c, v) in triplets {
        mat[r][c] = mat[r][c].clone() + v;
    }
    for (exp, r) in &row_map {
        let mut rhs_v = target.terms.get(exp).cloned().unwrap_or_else(BigRat::zero);
        if exp.iter().all(|&x| x == 0) {
            rhs_v = rhs_v - slack.clone();
        }
        mat[*r][num_vars] = rhs_v;
    }

    // 3. Exact BigRat RREF of [A | b] to check affine consistency and parameterize ALL exact solutions!
    let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
    let mut r = 0;
    for c in 0..num_vars {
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
        for col in c..=num_vars {
            if !mat[r][col].is_zero() {
                mat[r][col] = mat[r][col].clone() / pv.clone();
            }
        }
        for rr in 0..num_rows {
            if rr == r || mat[rr][c].is_zero() {
                continue;
            }
            let f = mat[rr][c].clone();
            for col in c..=num_vars {
                if !mat[r][col].is_zero() {
                    let delta = f.clone() * mat[r][col].clone();
                    mat[rr][col] = mat[rr][col].clone() - delta;
                }
            }
        }
        pivot_cols.push((r, c));
        r += 1;
    }
    // Check consistency: any zero row with nonzero rhs => impossible!
    for rr in r..num_rows {
        if !mat[rr][num_vars].is_zero() {
            return None;
        }
    }

    let is_piv: Vec<bool> = {
        let mut v = vec![false; num_vars];
        for &(_, c) in &pivot_cols {
            v[c] = true;
        }
        v
    };
    let free_cols: Vec<usize> = (0..num_vars).filter(|&c| !is_piv[c]).collect();

    // Helper: reconstruct exact BigRat decision vector `y` from exact BigRat values of `free_cols`,
    // then verify exact LDL^T on EVERY PSD block!
    let try_exact_from_free = |free_vals: &[BigRat]| -> Option<(Vec<(Vec<Vec<u32>>, Vec<Vec<BigRat>>, Vec<BigRat>)>, Vec<Poly>)> {
        let mut y = vec![BigRat::zero(); num_vars];
        for (fi, &fc) in free_cols.iter().enumerate() {
            y[fc] = free_vals[fi].clone();
        }
        for &(pr, pc) in &pivot_cols {
            let mut val = mat[pr][num_vars].clone();
            for (fi, &fc) in free_cols.iter().enumerate() {
                if !mat[pr][fc].is_zero() && !free_vals[fi].is_zero() {
                    val = val - mat[pr][fc].clone() * free_vals[fi].clone();
                }
            }
            y[pc] = val;
        }
        // Check exact LDL^T on every PSD block!
        let mut out_blocks = Vec::with_capacity(blocks.len());
        for blk in &blocks {
            let d = blk.basis.len();
            let mut q = vec![vec![BigRat::zero(); d]; d];
            for i in 0..d {
                for j in i..d {
                    let val = y[blk.offset + tri_idx(d, i, j)].clone();
                    q[i][j] = val.clone();
                    q[j][i] = val;
                }
            }
            let (l, diag) = exact_ldlt(&q)?;
            out_blocks.push((blk.basis.clone(), l, diag));
        }
        // Extract equality cofactors
        let mut out_eqs = Vec::with_capacity(eqs.len());
        for (h_idx, eb) in eq_bases.iter().enumerate() {
            let mut qp = Poly::zero(nvars);
            for (m_idx, me) in eb.iter().enumerate() {
                qp.add_term(me.clone(), y[eq_offsets[h_idx] + m_idx].clone());
            }
            out_eqs.push(qp);
        }
        Some((out_blocks, out_eqs))
    };

    // Fast path: if 0 free variables, unique solution!
    if free_cols.is_empty() {
        return try_exact_from_free(&[]);
    }
    // Fast path: try all free_vals = 0 first (catches diagonal/simple SOS instantly!)
    if let Some(sol) = try_exact_from_free(&vec![BigRat::zero(); free_cols.len()]) {
        return Some(sol);
    }

    // 4. Build f64 orthonormal basis for the affine subspace projection:
    //    y = y_part + sum_k alpha_k * u_k   (where {u_k} is Gram-Schmidt orthonormal basis of nullspace)
    let mut y_part = vec![0.0f64; num_vars];
    for &(pr, pc) in &pivot_cols {
        y_part[pc] = bigrat_to_f64(&mat[pr][num_vars]);
    }
    let mut null_basis: Vec<Vec<f64>> = Vec::with_capacity(free_cols.len());
    for &fc in &free_cols {
        let mut v = vec![0.0f64; num_vars];
        v[fc] = 1.0;
        for &(pr, pc) in &pivot_cols {
            v[pc] = -bigrat_to_f64(&mat[pr][fc]);
        }
        // Modified Gram-Schmidt orthonormalization
        for u in &null_basis {
            let dot: f64 = v.iter().zip(u.iter()).map(|(a, b)| a * b).sum();
            for i in 0..num_vars {
                v[i] -= dot * u[i];
            }
        }
        let norm: f64 = v.iter().map(|a| a * a).sum::<f64>().sqrt();
        if norm > 1e-12 {
            for x in &mut v {
                *x /= norm;
            }
            null_basis.push(v);
        }
    }

    let project_affine = |y: &mut [f64]| {
        // y_proj = y_part + sum_k ((y - y_part) . u_k) * u_k
        let mut diff = vec![0.0f64; num_vars];
        for i in 0..num_vars {
            diff[i] = y[i] - y_part[i];
        }
        y.copy_from_slice(&y_part);
        for u in &null_basis {
            let dot: f64 = diff.iter().zip(u.iter()).map(|(a, b)| a * b).sum();
            for i in 0..num_vars {
                y[i] += dot * u[i];
            }
        }
    };

    // 5. Alternating projections with interior margin schedule (strictly interior first -> boundary fallback)
    for &eig_margin in &[0.05f64, 1e-3, 1e-6, 0.0] {
        let mut y = y_part.clone();
        // Initialize blocks to scaled identity to encourage strict interior
        for blk in &blocks {
            let d = blk.basis.len();
            for i in 0..d {
                y[blk.offset + tri_idx(d, i, i)] += 1.0;
            }
        }
        project_affine(&mut y);

        let mut converged = false;
        for iter in 0..800 {
            let prev = y.clone();
            // Project each block onto PSD cone (with min eigenvalue = eig_margin)
            for blk in &blocks {
                let d = blk.basis.len();
                let mut m = vec![0.0f64; d * d];
                for i in 0..d {
                    for j in i..d {
                        let val = y[blk.offset + tri_idx(d, i, j)];
                        m[i * d + j] = val;
                        m[j * d + i] = val;
                    }
                }
                project_psd_f64(&mut m, d, eig_margin);
                for i in 0..d {
                    for j in i..d {
                        y[blk.offset + tri_idx(d, i, j)] = m[i * d + j];
                    }
                }
            }
            // Project back onto exact affine subspace
            project_affine(&mut y);

            let diff_norm: f64 = y
                .iter()
                .zip(prev.iter())
                .map(|(a, b)| (a - b) * (a - b))
                .sum::<f64>()
                .sqrt();
            if diff_norm < 1e-11 || (iter > 100 && iter % 100 == 0 && diff_norm < 1e-5) {
                // Attempt exact rational rounding of free variables at increasing denominator scales!
                for &scale in &[1i64, 12, 100, 10000, 1_000_000] {
                    let free_rats: Vec<BigRat> = free_cols
                        .iter()
                        .map(|&fc| f64_to_bigrat(y[fc], scale))
                        .collect();
                    if let Some(sol) = try_exact_from_free(&free_rats) {
                        return Some(sol);
                    }
                }
                if diff_norm < 1e-11 {
                    converged = true;
                    break;
                }
            }
        }
        if converged {
            for &scale in &[1i64, 12, 100, 10000, 1_000_000] {
                let free_rats: Vec<BigRat> = free_cols
                    .iter()
                    .map(|&fc| f64_to_bigrat(y[fc], scale))
                    .collect();
                if let Some(sol) = try_exact_from_free(&free_rats) {
                    return Some(sol);
                }
            }
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Dispatcher
// ---------------------------------------------------------------------------

pub fn dispatch(op: &str, obj: &BTreeMap<String, Json>) -> Option<Result<Json, String>> {
    match op {
        "sos_synthesize" => Some(handle_sos_synthesize(obj)),
        _ => None,
    }
}

fn handle_sos_synthesize(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let mode = obj.get("mode").ok_or("SOS_MISSING_MODE")?.as_str()?;
    if mode != "global_nonnegative" && mode != "semialgebraic_refutation" {
        return Err(format!("SOS_UNSUPPORTED_MODE:{}", mode));
    }
    let vars_json = obj.get("variables").ok_or("SOS_MISSING_VARIABLES")?;
    let nvars = vars_json.as_arr()?.len();
    if nvars == 0 {
        return Err("SOS_EMPTY_VARIABLES".to_string());
    }

    let target = if mode == "semialgebraic_refutation" {
        let mut p = Poly::zero(nvars);
        p.add_term(vec![0; nvars], BigRat::from_i64(-1));
        p
    } else {
        Poly::from_json(obj.get("target").ok_or("SOS_MISSING_TARGET")?, nvars)?
    };

    let ineqs_arr = obj
        .get("inequalities")
        .map(|v| v.as_arr())
        .transpose()?
        .cloned()
        .unwrap_or_default();
    let eqs_arr = obj
        .get("equalities")
        .map(|v| v.as_arr())
        .transpose()?
        .cloned()
        .unwrap_or_default();

    let mut ineqs = Vec::with_capacity(ineqs_arr.len());
    for g in &ineqs_arr {
        ineqs.push(Poly::from_json(g, nvars)?);
    }
    let mut eqs = Vec::with_capacity(eqs_arr.len());
    for h in &eqs_arr {
        eqs.push(Poly::from_json(h, nvars)?);
    }

    let max_half_deg = obj
        .get("max_half_degree")
        .map(|v| v.as_usize())
        .transpose()?
        .unwrap_or(2) as u32;
    let slack = obj
        .get("strict_slack")
        .map(|v| v.as_rat())
        .transpose()?
        .unwrap_or_else(BigRat::zero);

    let result = if mode == "global_nonnegative" && ineqs.is_empty() && eqs.is_empty() {
        let basis0 = newton_pruned_basis(&target);
        synthesize_sos_system(nvars, &target, &[], &[], vec![basis0], vec![], &slack)
    } else {
        // Try increasing half-degrees from 1 up to max_half_deg
        let mut found = None;
        for hd in 1..=max_half_deg {
            let max_d = 2 * hd;
            let mut bases = vec![gen_monomials(nvars, hd)];
            for g in &ineqs {
                let dg = g.total_deg();
                let bh = if max_d >= dg { (max_d - dg) / 2 } else { 0 };
                bases.push(gen_monomials(nvars, bh));
            }
            let mut eq_bases = Vec::new();
            for h in &eqs {
                let dh = h.total_deg();
                let bd = max_d.saturating_sub(dh);
                eq_bases.push(gen_monomials(nvars, bd));
            }
            if let Some(sol) =
                synthesize_sos_system(nvars, &target, &ineqs, &eqs, bases, eq_bases, &slack)
            {
                found = Some(sol);
                break;
            }
        }
        found
    };

    let (blocks, eq_cofs) = match result {
        Some(sol) => sol,
        None => {
            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("UNRESOLVED".to_string()));
            out.insert("reason".to_string(), Json::Str("SOS_NOT_FOUND_OR_NOT_SOS".to_string()));
            return Ok(Json::Obj(out));
        }
    };

    let mut claim = BTreeMap::new();
    claim.insert("kind".to_string(), Json::Str("positivstellensatz_sos".to_string()));
    claim.insert("mode".to_string(), Json::Str(mode.to_string()));
    claim.insert("variables".to_string(), vars_json.clone());
    claim.insert("target".to_string(), target.to_json());
    claim.insert(
        "inequalities".to_string(),
        Json::Arr(ineqs.iter().map(|p| p.to_json()).collect()),
    );
    claim.insert(
        "equalities".to_string(),
        Json::Arr(eqs.iter().map(|p| p.to_json()).collect()),
    );

    let (b0, l0, d0) = &blocks[0];
    let ineq_sigmas: Vec<Json> = blocks[1..]
        .iter()
        .map(|(b, l, d)| sos_block_to_json(b, l, d))
        .collect();
    let eq_cofs_json: Vec<Json> = eq_cofs.iter().map(|p| p.to_json()).collect();

    let mut witness = BTreeMap::new();
    witness.insert("sigma0".to_string(), sos_block_to_json(b0, l0, d0));
    witness.insert("ineq_sigmas".to_string(), Json::Arr(ineq_sigmas));
    witness.insert("eq_cofactors".to_string(), Json::Arr(eq_cofs_json));
    witness.insert("strict_slack".to_string(), Json::rat(&slack));

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("claim".to_string(), Json::Obj(claim));
    out.insert("witness".to_string(), Json::Obj(witness));
    Ok(Json::Obj(out))
}
