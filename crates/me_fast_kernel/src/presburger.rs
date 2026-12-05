//! PR-004A (V2-DUD-07): Untrusted native Rust O(witness) Presburger proof-tree
//! producer (exact BigRat Simplex Farkas refuter, Chvatal-Gomory cuts, GCD
//! modular obstructions, Cooper/Euclidean-division Skolem witness synthesizer).
//!
//! NEVER proof authority: every emitted proof tree MUST be independently verified
//! by `engine/math_cipher/presburger_witness_checker.py`.

use std::collections::{BTreeMap, BTreeSet};

use crate::bigint::{BigInt, BigRat};
use crate::json::Json;

// ---------------------------------------------------------------------------
// Linear Integer Expressions & Formulas
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct LinExpr {
    c: BigInt,
    coeffs: BTreeMap<String, BigInt>, // nonzero only
}

impl LinExpr {
    fn zero() -> Self {
        Self {
            c: BigInt::zero(),
            coeffs: BTreeMap::new(),
        }
    }

    fn from_const(c: BigInt) -> Self {
        Self {
            c,
            coeffs: BTreeMap::new(),
        }
    }

    fn var(name: &str, coeff: BigInt) -> Self {
        let mut coeffs = BTreeMap::new();
        if !coeff.is_zero() {
            coeffs.insert(name.to_string(), coeff);
        }
        Self {
            c: BigInt::zero(),
            coeffs,
        }
    }

    fn from_json(v: &Json) -> Result<Self, String> {
        let obj = v.as_obj()?;
        let c = obj.get("const").ok_or("PW_MISSING_CONST")?.as_int()?.clone();
        let cmap = obj.get("coeffs").ok_or("PW_MISSING_COEFFS")?.as_obj()?;
        let mut coeffs = BTreeMap::new();
        for (k, val) in cmap {
            let ci = val.as_int()?.clone();
            if !ci.is_zero() {
                coeffs.insert(k.clone(), ci);
            }
        }
        Ok(Self { c, coeffs })
    }

    fn to_json(&self) -> Json {
        let mut cmap = BTreeMap::new();
        for (k, v) in &self.coeffs {
            if !v.is_zero() {
                cmap.insert(k.clone(), Json::Int(v.clone()));
            }
        }
        let mut obj = BTreeMap::new();
        obj.insert("const".to_string(), Json::Int(self.c.clone()));
        obj.insert("coeffs".to_string(), Json::Obj(cmap));
        Json::Obj(obj)
    }

    fn neg(&self) -> Self {
        let mut coeffs = BTreeMap::new();
        for (k, v) in &self.coeffs {
            coeffs.insert(k.clone(), -v.clone());
        }
        Self {
            c: -self.c.clone(),
            coeffs,
        }
    }

    fn scale(&self, s: &BigInt) -> Self {
        if s.is_zero() {
            return Self::zero();
        }
        let mut coeffs = BTreeMap::new();
        for (k, v) in &self.coeffs {
            coeffs.insert(k.clone(), v.clone() * s.clone());
        }
        Self {
            c: self.c.clone() * s.clone(),
            coeffs,
        }
    }

    fn add_scaled(&self, other: &Self, s: &BigInt) -> Self {
        if s.is_zero() {
            return self.clone();
        }
        let mut coeffs = self.coeffs.clone();
        for (k, v) in &other.coeffs {
            let nv = coeffs.get(k).cloned().unwrap_or_else(BigInt::zero) + v.clone() * s.clone();
            if nv.is_zero() {
                coeffs.remove(k);
            } else {
                coeffs.insert(k.clone(), nv);
            }
        }
        Self {
            c: self.c.clone() + other.c.clone() * s.clone(),
            coeffs,
        }
    }

    fn add_const(&self, dc: &BigInt) -> Self {
        Self {
            c: self.c.clone() + dc.clone(),
            coeffs: self.coeffs.clone(),
        }
    }

    fn coeff_of(&self, v: &str) -> BigInt {
        self.coeffs.get(v).cloned().unwrap_or_else(BigInt::zero)
    }

    fn subst(&self, var: &str, repl: &Self) -> Self {
        let a = self.coeff_of(var);
        if a.is_zero() {
            return self.clone();
        }
        let mut base = self.clone();
        base.coeffs.remove(var);
        base.add_scaled(repl, &a)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Formula {
    True,
    False,
    Le(LinExpr),
    Eq(LinExpr),
    Divides(BigInt, LinExpr),
    NotDivides(BigInt, LinExpr),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
    Implies(Box<Formula>, Box<Formula>),
    Forall(String, Box<Formula>),
    Exists(String, Box<Formula>),
}

impl Formula {
    fn from_json(v: &Json) -> Result<Self, String> {
        let obj = v.as_obj()?;
        let op = obj.get("op").ok_or("PW_MISSING_OP")?.as_str()?;
        match op {
            "true" => Ok(Formula::True),
            "false" => Ok(Formula::False),
            "le" => Ok(Formula::Le(LinExpr::from_json(
                obj.get("expr").ok_or("PW_MISSING_EXPR")?,
            )?)),
            "eq" => Ok(Formula::Eq(LinExpr::from_json(
                obj.get("expr").ok_or("PW_MISSING_EXPR")?,
            )?)),
            "divides" => {
                let m = obj.get("m").ok_or("PW_MISSING_M")?.as_int()?.clone();
                if m <= BigInt::zero() {
                    return Err("PW_MODULUS_NONPOS".to_string());
                }
                let e = LinExpr::from_json(obj.get("expr").ok_or("PW_MISSING_EXPR")?)?;
                Ok(Formula::Divides(m, e))
            }
            "not_divides" => {
                let m = obj.get("m").ok_or("PW_MISSING_M")?.as_int()?.clone();
                if m <= BigInt::zero() {
                    return Err("PW_MODULUS_NONPOS".to_string());
                }
                let e = LinExpr::from_json(obj.get("expr").ok_or("PW_MISSING_EXPR")?)?;
                Ok(Formula::NotDivides(m, e))
            }
            "not" => Ok(Formula::Not(Box::new(Formula::from_json(
                obj.get("arg").ok_or("PW_MISSING_ARG")?,
            )?))),
            "and" => {
                let arr = obj.get("args").ok_or("PW_MISSING_ARGS")?.as_arr()?;
                let mut out = Vec::with_capacity(arr.len());
                for a in arr {
                    out.push(Formula::from_json(a)?);
                }
                Ok(Formula::And(out))
            }
            "or" => {
                let arr = obj.get("args").ok_or("PW_MISSING_ARGS")?.as_arr()?;
                let mut out = Vec::with_capacity(arr.len());
                for a in arr {
                    out.push(Formula::from_json(a)?);
                }
                Ok(Formula::Or(out))
            }
            "implies" => {
                let arr = obj.get("args").ok_or("PW_MISSING_ARGS")?.as_arr()?;
                if arr.len() != 2 {
                    return Err("PW_IMPLIES_ARITY".to_string());
                }
                Ok(Formula::Implies(
                    Box::new(Formula::from_json(&arr[0])?),
                    Box::new(Formula::from_json(&arr[1])?),
                ))
            }
            "forall" => {
                let var = obj.get("var").ok_or("PW_MISSING_VAR")?.as_str()?.to_string();
                let body = Formula::from_json(obj.get("body").ok_or("PW_MISSING_BODY")?)?;
                Ok(Formula::Forall(var, Box::new(body)))
            }
            "exists" => {
                let var = obj.get("var").ok_or("PW_MISSING_VAR")?.as_str()?.to_string();
                let body = Formula::from_json(obj.get("body").ok_or("PW_MISSING_BODY")?)?;
                Ok(Formula::Exists(var, Box::new(body)))
            }
            _ => Err(format!("PW_UNKNOWN_OP:{}", op)),
        }
    }

    fn negate(&self) -> Formula {
        match self {
            Formula::True => Formula::False,
            Formula::False => Formula::True,
            Formula::Le(e) => Formula::Le(e.neg().add_const(&BigInt::one())),
            Formula::Eq(e) => Formula::Or(vec![
                Formula::Le(e.add_const(&BigInt::one())),
                Formula::Le(e.neg().add_const(&BigInt::one())),
            ]),
            Formula::Divides(m, e) => Formula::NotDivides(m.clone(), e.clone()),
            Formula::NotDivides(m, e) => Formula::Divides(m.clone(), e.clone()),
            Formula::Not(a) => (**a).clone(),
            Formula::And(args) => Formula::Or(args.iter().map(|a| a.negate()).collect()),
            Formula::Or(args) => Formula::And(args.iter().map(|a| a.negate()).collect()),
            Formula::Implies(a, b) => Formula::And(vec![(**a).clone(), b.negate()]),
            Formula::Forall(v, b) => Formula::Exists(v.clone(), Box::new(b.negate())),
            Formula::Exists(v, b) => Formula::Forall(v.clone(), Box::new(b.negate())),
        }
    }

    fn subst(&self, var: &str, repl: &LinExpr) -> Formula {
        match self {
            Formula::True => Formula::True,
            Formula::False => Formula::False,
            Formula::Le(e) => Formula::Le(e.subst(var, repl)),
            Formula::Eq(e) => Formula::Eq(e.subst(var, repl)),
            Formula::Divides(m, e) => Formula::Divides(m.clone(), e.subst(var, repl)),
            Formula::NotDivides(m, e) => Formula::NotDivides(m.clone(), e.subst(var, repl)),
            Formula::Not(a) => Formula::Not(Box::new(a.subst(var, repl))),
            Formula::And(args) => Formula::And(args.iter().map(|a| a.subst(var, repl)).collect()),
            Formula::Or(args) => Formula::Or(args.iter().map(|a| a.subst(var, repl)).collect()),
            Formula::Implies(a, b) => {
                Formula::Implies(Box::new(a.subst(var, repl)), Box::new(b.subst(var, repl)))
            }
            Formula::Forall(v, b) => {
                if v == var {
                    self.clone()
                } else {
                    Formula::Forall(v.clone(), Box::new(b.subst(var, repl)))
                }
            }
            Formula::Exists(v, b) => {
                if v == var {
                    self.clone()
                } else {
                    Formula::Exists(v.clone(), Box::new(b.subst(var, repl)))
                }
            }
        }
    }

    fn eval_ground(&self) -> Option<bool> {
        match self {
            Formula::True => Some(true),
            Formula::False => Some(false),
            Formula::Le(e) => {
                if e.coeffs.is_empty() {
                    Some(e.c <= BigInt::zero())
                } else {
                    None
                }
            }
            Formula::Eq(e) => {
                if e.coeffs.is_empty() {
                    Some(e.c.is_zero())
                } else {
                    None
                }
            }
            Formula::Divides(m, e) => {
                if e.coeffs.is_empty() {
                    let (_, rem) = e.c.div_rem(m);
                    Some(rem.is_zero())
                } else {
                    None
                }
            }
            Formula::NotDivides(m, e) => {
                if e.coeffs.is_empty() {
                    let (_, rem) = e.c.div_rem(m);
                    Some(!rem.is_zero())
                } else {
                    None
                }
            }
            Formula::Not(a) => a.eval_ground().map(|b| !b),
            Formula::And(args) => {
                let mut res = true;
                for a in args {
                    res &= a.eval_ground()?;
                }
                Some(res)
            }
            Formula::Or(args) => {
                let mut res = false;
                for a in args {
                    res |= a.eval_ground()?;
                }
                Some(res)
            }
            Formula::Implies(a, b) => Some(!a.eval_ground()? || b.eval_ground()?),
            Formula::Forall(_, _) | Formula::Exists(_, _) => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Exact BigRat Phase-I Simplex -> Farkas Multipliers OR Rational Model
// ---------------------------------------------------------------------------

enum LpOutcome {
    /// Nonnegative rational multipliers `(fact_index, mult)` with sum mult * L_i = c > 0.
    UnsatFarkas(Vec<(usize, BigRat)>),
    /// Exact rational point satisfying all `le` constraints.
    SatPoint(BTreeMap<String, BigRat>),
}

/// Exact Phase-I Simplex minimizing t >= 0 s.t. a_i . (u - v) - t + s_i = -c_i.
/// Uses Bland's rule for guaranteed finite termination with zero cycling.
fn solve_lp_farkas(le_facts: &[(usize, &LinExpr)], max_pivots: usize) -> Result<LpOutcome, String> {
    if le_facts.is_empty() {
        return Ok(LpOutcome::SatPoint(BTreeMap::new()));
    }
    // Check trivial constant contradiction first: 0 + c <= 0 with c > 0
    for (fidx, expr) in le_facts {
        if expr.coeffs.is_empty() && expr.c > BigInt::zero() {
            return Ok(LpOutcome::UnsatFarkas(vec![(*fidx, BigRat::one())]));
        }
    }

    // Collect variables
    let mut var_set = BTreeSet::new();
    for (_, expr) in le_facts {
        for v in expr.coeffs.keys() {
            var_set.insert(v.clone());
        }
    }
    let vars: Vec<String> = var_set.into_iter().collect();
    let n = vars.len();
    let m = le_facts.len();

    // Check if x = 0 is already feasible (all c_i <= 0)
    let mut worst_row = None;
    let mut worst_c = BigInt::zero();
    for (r, (_, expr)) in le_facts.iter().enumerate() {
        if expr.c > worst_c {
            worst_c = expr.c.clone();
            worst_row = Some(r);
        }
    }
    if worst_row.is_none() {
        let mut pt = BTreeMap::new();
        for v in &vars {
            pt.insert(v.clone(), BigRat::zero());
        }
        return Ok(LpOutcome::SatPoint(pt));
    }

    // Columns:
    //   0..n       : u_j (x_j+)
    //   n..2n      : v_j (x_j-)
    //   2n         : t   (auxiliary infeasibility variable)
    //   2n+1..2n+1+m : s_i (slacks for row i)
    //   rhs        : last column (index ncols)
    let col_t = 2 * n;
    let col_s0 = 2 * n + 1;
    let ncols = col_s0 + m;

    // Tableau has m constraint rows + 1 objective row at index m.
    // Objective row represents:  -t + sum_j obj[j] * w_j = obj[rhs]  (we minimize t = -obj[rhs] + sum obj[j]*w_j)
    // Initially: t - (1)*t = 0 => row m has coef -1 at col_t, 0 elsewhere, rhs 0.
    // Wait: let's be crystal clear on sign!
    // Let row m store coefficients of z = t:
    //   z - sum_j tab[m][j] * w_j = tab[m][rhs]
    // No — even cleaner: store row m as the linear equation:
    //   (-z) + sum_j tab[m][j] * w_j = tab[m][rhs]
    // Initially z = t  <=>  -z + 1*t = 0, so tab[m][col_t] = 1, all else 0, tab[m][rhs] = 0.
    // When we eliminate basic variable t using a constraint row, tab[m][col_t] becomes 0,
    // and the equation becomes:
    //   -z + sum_{j nonbasic} tab[m][j] * w_j = tab[m][rhs]
    // i.e. z = -tab[m][rhs] + sum_{j nonbasic} tab[m][j] * w_j!
    // So:
    //   - Current objective value is z = -tab[m][rhs].
    //   - If some nonbasic variable j has tab[m][j] < 0, increasing w_j DECREASES z!
    //   - At optimality, tab[m][j] >= 0 for ALL j, and z* = -tab[m][rhs] >= 0.
    //   - Since row m was formed by adding row_m_init (= +t) + sum_i lambda_i * (a_i.(u-v) - t + s_i = -c_i):
    //     at optimality, tab[m][col_s0 + i] == lambda_i >= 0,
    //     tab[m][col_t] = 1 - sum_i lambda_i = 0 => sum lambda_i = 1,
    //     tab[m][rhs] = sum_i lambda_i * (-c_i) = -z* < 0 => sum_i lambda_i * c_i = z* > 0!
    let mut tab: Vec<Vec<BigRat>> = vec![vec![BigRat::zero(); ncols + 1]; m + 1];
    let mut basis: Vec<usize> = (0..m).map(|i| col_s0 + i).collect();

    for (i, (_, expr)) in le_facts.iter().enumerate() {
        for (j, vname) in vars.iter().enumerate() {
            let a = expr.coeff_of(vname);
            if !a.is_zero() {
                tab[i][j] = BigRat::new(a.clone(), BigInt::one());
                tab[i][n + j] = BigRat::new(-a, BigInt::one());
            }
        }
        tab[i][col_t] = BigRat::from_i64(-1);
        tab[i][col_s0 + i] = BigRat::one();
        tab[i][ncols] = BigRat::new(-expr.c.clone(), BigInt::one());
    }
    tab[m][col_t] = BigRat::one();

    // Helper closure for Gauss-Jordan pivot on (piv_r, piv_c)
    let pivot = |tab: &mut Vec<Vec<BigRat>>, basis: &mut Vec<usize>, piv_r: usize, piv_c: usize| {
        let pv = tab[piv_r][piv_c].clone();
        for col in 0..=ncols {
            if !tab[piv_r][col].is_zero() {
                tab[piv_r][col] = tab[piv_r][col].clone() / pv.clone();
            }
        }
        for r in 0..=m {
            if r == piv_r {
                continue;
            }
            let f = tab[r][piv_c].clone();
            if f.is_zero() {
                continue;
            }
            for col in 0..=ncols {
                if !tab[piv_r][col].is_zero() {
                    let delta = f.clone() * tab[piv_r][col].clone();
                    tab[r][col] = tab[r][col].clone() - delta;
                }
            }
        }
        basis[piv_r] = piv_c;
    };

    // Initial feasibility pivot: bring col_t into the most violated row
    pivot(&mut tab, &mut basis, worst_row.unwrap(), col_t);

    // Bland's rule simplex loop
    for _step in 0..max_pivots {
        // If current objective value z = -tab[m][rhs] == 0, we already found a feasible point!
        if tab[m][ncols].is_zero() {
            break;
        }
        // Entering column: smallest column index with tab[m][c] < 0
        let mut enter = None;
        for c in 0..ncols {
            if tab[m][c].num.is_negative() {
                enter = Some(c);
                break;
            }
        }
        let enter_c = match enter {
            Some(c) => c,
            None => break, // Optimal!
        };

        // Leaving row: minimum ratio rhs / tab[r][enter_c] for tab[r][enter_c] > 0, tie-break by smallest basis[r]
        let mut leave: Option<(usize, BigRat)> = None;
        for r in 0..m {
            let a = &tab[r][enter_c];
            if !a.is_zero() && !a.num.is_negative() {
                let ratio = tab[r][ncols].clone() / a.clone();
                let better = match &leave {
                    None => true,
                    Some((lr, lratio)) => {
                        ratio < *lratio || (ratio == *lratio && basis[r] < basis[*lr])
                    }
                };
                if better {
                    leave = Some((r, ratio));
                }
            }
        }
        let (leave_r, _) = leave.ok_or("PW_LP_UNBOUNDED_UNEXPECTED")?;
        pivot(&mut tab, &mut basis, leave_r, enter_c);
    }

    // Check optimality / feasibility: z = -tab[m][ncols]
    let z = -tab[m][ncols].clone();
    if !z.is_zero() && !z.num.is_negative() {
        // Verify we actually reached optimality (all tab[m][c] >= 0)
        for c in 0..ncols {
            if tab[m][c].num.is_negative() {
                return Err("PW_LP_PIVOT_BUDGET_EXCEEDED".to_string());
            }
        }
        // Extract exact Farkas multipliers from slack columns!
        let mut mults = Vec::new();
        for (i, (fidx, _)) in le_facts.iter().enumerate() {
            let lam = tab[m][col_s0 + i].clone();
            if !lam.is_zero() {
                mults.push((*fidx, lam));
            }
        }
        return Ok(LpOutcome::UnsatFarkas(mults));
    }

    // Extract rational point x_j = u_j - v_j
    let mut vals = vec![BigRat::zero(); ncols];
    for r in 0..m {
        vals[basis[r]] = tab[r][ncols].clone();
    }
    let mut pt = BTreeMap::new();
    for (j, vname) in vars.iter().enumerate() {
        pt.insert(vname.clone(), vals[j].clone() - vals[n + j].clone());
    }
    Ok(LpOutcome::SatPoint(pt))
}

// ---------------------------------------------------------------------------
// Proof-Tree Context & Automated Proof Synthesizer
// ---------------------------------------------------------------------------

struct Prover {
    fresh_counter: usize,
    node_budget: usize,
    nodes_used: usize,
}

impl Prover {
    fn new(node_budget: usize) -> Self {
        Self {
            fresh_counter: 0,
            node_budget,
            nodes_used: 0,
        }
    }

    fn fresh_var(&mut self, prefix: &str, used: &BTreeSet<String>) -> String {
        loop {
            self.fresh_counter += 1;
            let cand = format!("__{}_{}", prefix, self.fresh_counter);
            if !used.contains(&cand) {
                return cand;
            }
        }
    }

    fn tick(&mut self) -> Result<(), String> {
        self.nodes_used += 1;
        if self.nodes_used > self.node_budget {
            Err("PW_PROOF_BUDGET_EXCEEDED".to_string())
        } else {
            Ok(())
        }
    }

    fn add_fact(facts: &mut Vec<Formula>, f: &Formula) {
        match f {
            Formula::True => {}
            Formula::And(args) => {
                for a in args {
                    Self::add_fact(facts, a);
                }
            }
            Formula::Eq(e) => {
                facts.push(Formula::Le(e.clone()));
                facts.push(Formula::Le(e.neg()));
                facts.push(Formula::Eq(e.clone()));
            }
            Formula::Not(a) => {
                Self::add_fact(facts, &a.negate());
            }
            _ => facts.push(f.clone()),
        }
    }

    fn j_node(rule: &str, fields: Vec<(&str, Json)>) -> Json {
        let mut m = BTreeMap::new();
        m.insert("rule".to_string(), Json::Str(rule.to_string()));
        for (k, v) in fields {
            m.insert(k.to_string(), v);
        }
        Json::Obj(m)
    }

    /// Try to prove `false` (UNSAT) from `facts`, returning a proof tree JSON.
    fn prove_unsat(
        &mut self,
        facts: &[Formula],
        scope: &BTreeSet<String>,
        bb_depth: usize,
    ) -> Result<Json, String> {
        self.tick()?;

        // 1. Direct false hypothesis
        for (i, f) in facts.iter().enumerate() {
            if matches!(f, Formula::False) {
                return Ok(Self::j_node(
                    "HYPOTHESIS",
                    vec![("fact_index", Json::Int(BigInt::from_u64(i as u64)))],
                ));
            }
        }

        // 2. Direct GCD modular obstruction on any divides or eq fact
        for (i, f) in facts.iter().enumerate() {
            match f {
                Formula::Divides(m, e) => {
                    let mut g = m.clone();
                    for coeff in e.coeffs.values() {
                        g = g.gcd(&coeff.abs());
                    }
                    let (_, rem) = e.c.div_rem(&g);
                    if !rem.is_zero() {
                        return Ok(Self::j_node(
                            "MODULAR_UNSAT",
                            vec![("fact_index", Json::Int(BigInt::from_u64(i as u64)))],
                        ));
                    }
                }
                Formula::Eq(e) => {
                    let mut g = BigInt::zero();
                    for coeff in e.coeffs.values() {
                        g = g.gcd(&coeff.abs());
                    }
                    let obstructed = if g.is_zero() {
                        !e.c.is_zero()
                    } else {
                        let (_, rem) = e.c.div_rem(&g);
                        !rem.is_zero()
                    };
                    if obstructed {
                        return Ok(Self::j_node(
                            "MODULAR_UNSAT",
                            vec![("fact_index", Json::Int(BigInt::from_u64(i as u64)))],
                        ));
                    }
                }
                _ => {}
            }
        }

        // 3. Try direct Farkas LP refutation BEFORE expanding disjunctions or moduli (fast path!)
        let le_facts: Vec<(usize, &LinExpr)> = facts
            .iter()
            .enumerate()
            .filter_map(|(i, f)| match f {
                Formula::Le(e) => Some((i, e)),
                _ => None,
            })
            .collect();
        if let Ok(LpOutcome::UnsatFarkas(mults)) = solve_lp_farkas(&le_facts, 2000) {
            return Ok(Self::make_farkas_unsat(&mults));
        }

        // 4. Eliminate any uneliminated `divides` fact
        for (i, f) in facts.iter().enumerate() {
            if let Formula::Divides(m, e) = f {
                // Check if already expanded (an eq matching e - m*k) — track by removing?
                // Wait: facts list is immutable for indices; just check if a later eq uses a fresh k for it,
                // OR only expand `divides` not already present as a witness!
                // Simple: keep a marker or check if `e` has any exact `eq(e - m*k)` in facts.
                let already = facts.iter().any(|g| {
                    if let Formula::Eq(eqe) = g {
                        // check if eqe - e = -m * k for some single var k
                        let diff = eqe.add_scaled(e, &BigInt::from_i64(-1));
                        diff.c.is_zero()
                            && diff.coeffs.len() == 1
                            && diff.coeffs.values().next().unwrap().abs() == *m
                    } else {
                        false
                    }
                });
                if !already {
                    let k_var = self.fresh_var("divk", scope);
                    let eq_e = e.add_scaled(&LinExpr::var(&k_var, m.clone()), &BigInt::from_i64(-1));
                    let mut nf = facts.to_vec();
                    Self::add_fact(&mut nf, &Formula::Eq(eq_e));
                    let mut ns = scope.clone();
                    ns.insert(k_var.clone());
                    let child = self.prove_unsat(&nf, &ns, bb_depth)?;
                    return Ok(Self::j_node(
                        "DIVIDES_ELIM",
                        vec![
                            ("fact_index", Json::Int(BigInt::from_u64(i as u64))),
                            ("k_var", Json::Str(k_var)),
                            ("child", child),
                        ],
                    ));
                }
            }
        }

        // 5. Split any `or` fact
        for (i, f) in facts.iter().enumerate() {
            if let Formula::Or(alts) = f {
                // Avoid re-splitting if one of alts is already directly in facts
                let already = alts.iter().any(|a| facts.contains(a));
                if !already {
                    let mut branches = Vec::with_capacity(alts.len());
                    for alt in alts {
                        let mut nf = facts.to_vec();
                        Self::add_fact(&mut nf, alt);
                        branches.push(self.prove_unsat(&nf, scope, bb_depth)?);
                    }
                    return Ok(Self::j_node(
                        "OR_ELIM",
                        vec![
                            ("fact_index", Json::Int(BigInt::from_u64(i as u64))),
                            ("branches", Json::Arr(branches)),
                        ],
                    ));
                }
            }
        }

        // 6. Eliminate any `not_divides` fact
        for (i, f) in facts.iter().enumerate() {
            if let Formula::NotDivides(m, e) = f {
                let m_usize = m.to_i64().ok_or("PW_NDIV_TOO_LARGE")?;
                if m_usize < 2 || m_usize > 64 {
                    return Err("PW_NDIV_RANGE".to_string());
                }
                let k_var = self.fresh_var("ndivk", scope);
                let mut ns = scope.clone();
                ns.insert(k_var.clone());
                let mut branches = Vec::with_capacity((m_usize - 1) as usize);
                for r in 1..m_usize {
                    let eq_e = e
                        .add_scaled(&LinExpr::var(&k_var, m.clone()), &BigInt::from_i64(-1))
                        .add_const(&BigInt::from_i64(-r));
                    let mut nf = facts.to_vec();
                    Self::add_fact(&mut nf, &Formula::Eq(eq_e));
                    branches.push(self.prove_unsat(&nf, &ns, bb_depth)?);
                }
                return Ok(Self::j_node(
                    "NOT_DIVIDES_ELIM",
                    vec![
                        ("fact_index", Json::Int(BigInt::from_u64(i as u64))),
                        ("k_var", Json::Str(k_var)),
                        ("branches", Json::Arr(branches)),
                    ],
                ));
            }
        }

        // 7. Try Chvatal-Gomory INTEGRAL_CUT on any `le` row whose coefficients share gcd d > 1 and d !| c
        for (i, f) in facts.iter().enumerate() {
            if let Formula::Le(e) = f {
                if e.coeffs.is_empty() {
                    continue;
                }
                let mut g = BigInt::zero();
                for coeff in e.coeffs.values() {
                    g = g.gcd(&coeff.abs());
                }
                if g > BigInt::one() {
                    let (_, rem) = e.c.div_rem(&g);
                    if !rem.is_zero() {
                        let new_c = e.c.div_ceil_pos(&g);
                        let mut new_coeffs = BTreeMap::new();
                        for (k, v) in &e.coeffs {
                            let (q, _) = v.div_rem(&g);
                            new_coeffs.insert(k.clone(), q);
                        }
                        let cut_f = Formula::Le(LinExpr {
                            c: new_c,
                            coeffs: new_coeffs,
                        });
                        if !facts.contains(&cut_f) {
                            let mut nf = facts.to_vec();
                            nf.push(cut_f);
                            let child = self.prove_unsat(&nf, scope, bb_depth)?;
                            return Ok(Self::j_node(
                                "INTEGRAL_CUT",
                                vec![
                                    ("fact_index", Json::Int(BigInt::from_u64(i as u64))),
                                    ("divisor", Json::Int(g)),
                                    ("child", child),
                                ],
                            ));
                        }
                    }
                }
            }
        }

        // 8. Run Simplex LP again; if fractional point, emit integer Branch-and-Bound CASE_SPLIT!
        let le_facts: Vec<(usize, &LinExpr)> = facts
            .iter()
            .enumerate()
            .filter_map(|(i, f)| match f {
                Formula::Le(e) => Some((i, e)),
                _ => None,
            })
            .collect();
        match solve_lp_farkas(&le_facts, 2000)? {
            LpOutcome::UnsatFarkas(mults) => Ok(Self::make_farkas_unsat(&mults)),
            LpOutcome::SatPoint(pt) => {
                // Find first fractional variable
                let frac = pt.iter().find(|(_, r)| !r.den.is_one());
                let (vname, val) = match frac {
                    Some((k, r)) => (k.clone(), r.clone()),
                    None => return Err("PW_CONTEXT_INTEGER_SAT".to_string()),
                };
                if bb_depth == 0 {
                    return Err("PW_BB_DEPTH_EXCEEDED".to_string());
                }
                let fl = val.num.div_floor_pos(&val.den);
                // Split on: vname - fl <= 0   VS   -vname + fl + 1 <= 0 (i.e. vname >= fl + 1)
                let split_expr = LinExpr::var(&vname, BigInt::one()).add_const(&(-fl));
                let mut nf1 = facts.to_vec();
                nf1.push(Formula::Le(split_expr.clone()));
                let b1 = self.prove_unsat(&nf1, scope, bb_depth - 1)?;

                let mut nf2 = facts.to_vec();
                nf2.push(Formula::Le(split_expr.neg().add_const(&BigInt::one())));
                let b2 = self.prove_unsat(&nf2, scope, bb_depth - 1)?;

                Ok(Self::j_node(
                    "CASE_SPLIT",
                    vec![
                        ("expr", split_expr.to_json()),
                        ("le_branch", b1),
                        ("gt_branch", b2),
                    ],
                ))
            }
        }
    }

    fn make_farkas_unsat(mults: &[(usize, BigRat)]) -> Json {
        let terms: Vec<Json> = mults
            .iter()
            .map(|(idx, r)| {
                let mut m = BTreeMap::new();
                m.insert("fact_index".to_string(), Json::Int(BigInt::from_u64(*idx as u64)));
                m.insert("mult".to_string(), Json::rat(r));
                Json::Obj(m)
            })
            .collect();
        Self::j_node("FARKAS_UNSAT", vec![("terms", Json::Arr(terms))])
    }

    /// Try to prove a `divides m target` goal directly via CONGRUENCE_PROVE.
    fn try_congruence_prove(&self, m: &BigInt, target: &LinExpr, facts: &[Formula]) -> Option<Json> {
        // Case 1: target itself has all coeffs and const divisible by m
        let mut all_div = target.c.div_rem(m).1.is_zero();
        if all_div {
            for v in target.coeffs.values() {
                if !v.div_rem(m).1.is_zero() {
                    all_div = false;
                    break;
                }
            }
        }
        if all_div {
            let mut q_coeffs = BTreeMap::new();
            for (k, v) in &target.coeffs {
                let (q, _) = v.div_rem(m);
                if !q.is_zero() {
                    q_coeffs.insert(k.clone(), q);
                }
            }
            let (qc, _) = target.c.div_rem(m);
            let quot = LinExpr {
                c: qc,
                coeffs: q_coeffs,
            };
            return Some(Self::j_node(
                "CONGRUENCE_PROVE",
                vec![
                    ("quotient", quot.to_json()),
                    ("fact_terms", Json::Arr(vec![])),
                ],
            ));
        }
        // Case 2: target == eq_fact * (+/- 1) + m * quot
        for (i, f) in facts.iter().enumerate() {
            let f_expr = match f {
                Formula::Eq(e) => e,
                Formula::Divides(fm, e) if fm.div_rem(m).1.is_zero() => e,
                _ => continue,
            };
            for sign in [1i64, -1i64] {
                let rem_e = target.add_scaled(f_expr, &BigInt::from_i64(-sign));
                if rem_e.c.div_rem(m).1.is_zero()
                    && rem_e.coeffs.values().all(|v| v.div_rem(m).1.is_zero())
                {
                    let mut q_coeffs = BTreeMap::new();
                    for (k, v) in &rem_e.coeffs {
                        let (q, _) = v.div_rem(m);
                        if !q.is_zero() {
                            q_coeffs.insert(k.clone(), q);
                        }
                    }
                    let (qc, _) = rem_e.c.div_rem(m);
                    let quot = LinExpr {
                        c: qc,
                        coeffs: q_coeffs,
                    };
                    let mut term = BTreeMap::new();
                    term.insert("fact_index".to_string(), Json::Int(BigInt::from_u64(i as u64)));
                    term.insert("mult".to_string(), Json::Int(BigInt::from_i64(sign)));
                    return Some(Self::j_node(
                        "CONGRUENCE_PROVE",
                        vec![
                            ("quotient", quot.to_json()),
                            ("fact_terms", Json::Arr(vec![Json::Obj(term)])),
                        ],
                    ));
                }
            }
        }
        None
    }

    /// Main recursive proof-tree builder for `facts |- goal`.
    fn prove(
        &mut self,
        facts: &[Formula],
        scope: &BTreeSet<String>,
        goal: &Formula,
    ) -> Result<Json, String> {
        self.tick()?;

        if let Some(true) = goal.eval_ground() {
            return Ok(Self::j_node("GROUND_EVAL", vec![]));
        }

        match goal {
            Formula::True => Ok(Self::j_node("TRUE_INTRO", vec![])),
            Formula::False => self.prove_unsat(facts, scope, 24),
            Formula::Forall(v, body) => {
                let mut ns = scope.clone();
                ns.insert(v.clone());
                let child = self.prove(facts, &ns, body)?;
                Ok(Self::j_node("FORALL_INTRO", vec![("child", child)]))
            }
            Formula::Implies(a, b) => {
                let mut nf = facts.to_vec();
                Self::add_fact(&mut nf, a);
                let child = self.prove(&nf, scope, b)?;
                Ok(Self::j_node("IMPLIES_INTRO", vec![("child", child)]))
            }
            Formula::And(args) => {
                let mut children = Vec::with_capacity(args.len());
                for a in args {
                    children.push(self.prove(facts, scope, a)?);
                }
                Ok(Self::j_node("AND_INTRO", vec![("children", Json::Arr(children))]))
            }
            Formula::Not(a) => {
                let mut nf = facts.to_vec();
                Self::add_fact(&mut nf, a);
                let child = self.prove_unsat(&nf, scope, 24)?;
                Ok(Self::j_node("NOT_INTRO", vec![("child", child)]))
            }
            Formula::Divides(m, e) => {
                if let Some(node) = self.try_congruence_prove(m, e, facts) {
                    return Ok(node);
                }
                let mut nf = facts.to_vec();
                Self::add_fact(&mut nf, &goal.negate());
                let child = self.prove_unsat(&nf, scope, 24)?;
                Ok(Self::j_node("ASSUME_NEGATION", vec![("child", child)]))
            }
            Formula::Le(_) | Formula::Eq(_) | Formula::NotDivides(_, _) | Formula::Or(_) => {
                let mut nf = facts.to_vec();
                Self::add_fact(&mut nf, &goal.negate());
                let child = self.prove_unsat(&nf, scope, 24)?;
                Ok(Self::j_node("ASSUME_NEGATION", vec![("child", child)]))
            }
            Formula::Exists(y, body) => self.prove_exists(facts, scope, y, body),
        }
    }

    /// Synthesize Cooper / Euclidean-division Skolem proof for `facts |- exists y. body`.
    fn prove_exists(
        &mut self,
        facts: &[Formula],
        scope: &BTreeSet<String>,
        y: &str,
        body: &Formula,
    ) -> Result<Json, String> {
        // 0. If context is already UNSAT (vacuous region!), close immediately via RAA!
        if let Ok(unsat_proof) = self.prove_unsat(facts, scope, 8) {
            return Ok(Self::j_node("ASSUME_NEGATION", vec![("child", unsat_proof)]));
        }

        // Flatten body conjuncts (if conjunction)
        let mut conjuncts = Vec::new();
        Self::collect_conjuncts(body, &mut conjuncts);

        // If scope is empty and body is quantifier-free, search for a concrete integer point!
        if scope.is_empty() && conjuncts.iter().all(|c| !matches!(c, Formula::Forall(_, _) | Formula::Exists(_, _))) {
            if let Ok(y_val) = self.find_concrete_int_witness(y, &conjuncts) {
                let term = LinExpr::from_const(y_val);
                let inst = body.subst(y, &term);
                let child = self.prove(facts, scope, &inst)?;
                return Ok(Self::j_node(
                    "EXISTS_WITNESS",
                    vec![("term", term.to_json()), ("child", child)],
                ));
            }
        }

        // Partition constraints on `y`:
        //   lower bounds: a * y >= L(x)  <=>  L(x) - a * y <= 0   (a > 0)
        //   upper bounds: b * y <= U(x)  <=>  b * y - U(x) <= 0   (b > 0)
        //   equalities:   a * y == E(x)  <=>  a * y - E(x) == 0   (a > 0)
        //   congruences:  m | (c * y + E(x))
        let mut lowers: Vec<(BigInt, LinExpr)> = Vec::new();
        let mut uppers: Vec<(BigInt, LinExpr)> = Vec::new();
        let mut eqs: Vec<(BigInt, LinExpr)> = Vec::new();
        let mut congs: Vec<(BigInt, BigInt, LinExpr)> = Vec::new();

        for c in &conjuncts {
            match c {
                Formula::Le(e) => {
                    let ay = e.coeff_of(y);
                    if ay.is_negative() {
                        // L(x) - a*y <= 0 with a = -ay > 0
                        let mut l_expr = e.clone();
                        l_expr.coeffs.remove(y);
                        lowers.push((-ay, l_expr));
                    } else if !ay.is_zero() {
                        // b*y - U(x) <= 0 => U(x) = -(e without y)
                        let mut rest = e.clone();
                        rest.coeffs.remove(y);
                        uppers.push((ay, rest.neg()));
                    }
                }
                Formula::Eq(e) => {
                    let ay = e.coeff_of(y);
                    if !ay.is_zero() {
                        let mut rest = e.clone();
                        rest.coeffs.remove(y);
                        if ay.is_negative() {
                            eqs.push((-ay, rest));
                        } else {
                            eqs.push((ay, rest.neg()));
                        }
                    }
                }
                Formula::Divides(m, e) => {
                    let cy = e.coeff_of(y);
                    let mut rest = e.clone();
                    rest.coeffs.remove(y);
                    if !cy.is_zero() {
                        congs.push((m.clone(), cy, rest));
                    }
                }
                _ => {}
            }
        }

        // Case A: Direct equality a*y == E(x)
        if let Some((a, e_expr)) = eqs.first() {
            if a.is_one() {
                let inst = body.subst(y, e_expr);
                let child = self.prove(facts, scope, &inst)?;
                return Ok(Self::j_node(
                    "EXISTS_WITNESS",
                    vec![("term", e_expr.to_json()), ("child", child)],
                ));
            }
            let q_var = self.fresh_var("eqq", scope);
            let y_term = LinExpr::var(&q_var, BigInt::one());
            let mut nf = facts.to_vec();
            let dq_minus_num = LinExpr::var(&q_var, a.clone()).add_scaled(e_expr, &BigInt::from_i64(-1));
            let num_minus_dq_rem = e_expr
                .add_scaled(&LinExpr::var(&q_var, a.clone()), &BigInt::from_i64(-1))
                .add_const(&(-(a.clone() - BigInt::one())));
            nf.push(Formula::Le(dq_minus_num));
            nf.push(Formula::Le(num_minus_dq_rem));
            let mut ns = scope.clone();
            ns.insert(q_var.clone());
            let inst = body.subst(y, &y_term);
            if let Ok(child) = self.prove(&nf, &ns, &inst) {
                return Ok(Self::j_node(
                    "EXISTS_SKOLEM",
                    vec![
                        ("q_var", Json::Str(q_var)),
                        ("numerator", e_expr.to_json()),
                        ("denominator", Json::Int(a.clone())),
                        ("scale", Json::Int(BigInt::one())),
                        ("offset", LinExpr::zero().to_json()),
                        ("child", child),
                    ],
                ));
            }
        }

        // Case B: Handle any congruence with non-constant `e_expr` via RESIDUE_SPLIT first!
        for (m, _cy, e_expr) in &congs {
            if !e_expr.coeffs.is_empty() {
                let m_i64 = m.to_i64().ok_or("PW_CONG_MOD_LARGE")?;
                if (2..=64).contains(&m_i64) {
                    let k_var = self.fresh_var("resk", scope);
                    let mut ns = scope.clone();
                    ns.insert(k_var.clone());
                    let mut branches = Vec::with_capacity(m_i64 as usize);
                    for r in 0..m_i64 {
                        let eq_e = e_expr
                            .add_scaled(&LinExpr::var(&k_var, m.clone()), &BigInt::from_i64(-1))
                            .add_const(&BigInt::from_i64(-r));
                        let mut nf = facts.to_vec();
                        Self::add_fact(&mut nf, &Formula::Eq(eq_e));
                        // Substitute e_expr -> m*k_var + r conceptually by simplifying congruences?
                        // Even better: rewrite `body` with the same congruence modulo m using constant r!
                        let sub_body = Self::replace_cong_expr(body, m, e_expr, r);
                        // Wait: we must prove the ORIGINAL `body`! And `CONGRUENCE_PROVE` handles
                        // `e_expr == m*k + r` via `facts` automatically!
                        // Just recurse on original `exists y. body` with known residue for `e_expr`!
                        let _ = sub_body;
                        branches.push(self.prove_exists_with_known_residues(
                            &nf,
                            &ns,
                            y,
                            body,
                            &lowers,
                            &uppers,
                            &congs,
                            &[(e_expr.clone(), m.clone(), r)],
                        )?);
                    }
                    return Ok(Self::j_node(
                        "RESIDUE_SPLIT",
                        vec![
                            ("expr", e_expr.to_json()),
                            ("m", Json::Int(m.clone())),
                            ("k_var", Json::Str(k_var)),
                            ("branches", Json::Arr(branches)),
                        ],
                    ));
                }
            }
        }

        self.prove_exists_with_known_residues(facts, scope, y, body, &lowers, &uppers, &congs, &[])
    }

    fn replace_cong_expr(body: &Formula, _m: &BigInt, _e: &LinExpr, _r: i64) -> Formula {
        body.clone()
    }

    #[allow(clippy::too_many_arguments)]
    fn prove_exists_with_known_residues(
        &mut self,
        facts: &[Formula],
        scope: &BTreeSet<String>,
        y: &str,
        body: &Formula,
        lowers: &[(BigInt, LinExpr)],
        uppers: &[(BigInt, LinExpr)],
        congs: &[(BigInt, BigInt, LinExpr)],
        known_res: &[(LinExpr, BigInt, i64)],
    ) -> Result<Json, String> {
        // Compute lcm M of all congruence moduli
        let mut big_m = BigInt::one();
        for (m, _, _) in congs {
            let g = big_m.gcd(m);
            let (q, _) = big_m.div_rem(&g);
            big_m = q * m.clone();
        }
        let m_i64 = big_m.to_i64().ok_or("PW_LCM_MOD_LARGE")?;
        if m_i64 > 256 {
            return Err("PW_LCM_MOD_TOO_LARGE".to_string());
        }

        // Find all residues r in 0..M satisfying every congruence c_k * r + e_k == 0 (mod m_k)
        let mut valid_residues = Vec::new();
        for r in 0..m_i64 {
            let mut ok = true;
            for (mk, cy, ex) in congs {
                let eval_e = if ex.coeffs.is_empty() {
                    ex.c.clone()
                } else if let Some((_, _, kr)) = known_res.iter().find(|(ke, km, _)| ke == ex && km == mk) {
                    BigInt::from_i64(*kr)
                } else {
                    ok = false;
                    break;
                };
                let lhs = cy.clone() * BigInt::from_i64(r) + eval_e;
                if !lhs.div_rem(mk).1.is_zero() {
                    ok = false;
                    break;
                }
            }
            if ok {
                valid_residues.push(r);
            }
        }
        if valid_residues.is_empty() {
            return Err("PW_NO_VALID_RESIDUE_FOR_EXISTS".to_string());
        }

        // If we have lower bounds, split to select the dominant lower bound L_i / a_i!
        if !lowers.is_empty() {
            return self.prove_exists_max_lower(
                facts,
                scope,
                y,
                body,
                lowers,
                0,
                1,
                &big_m,
                &valid_residues,
            );
        }

        // If only upper bounds, pick min upper bound similarly (or first upper bound)
        if let Some((b, u_expr)) = uppers.first() {
            for &r in &valid_residues {
                let denom = b.clone() * big_m.clone();
                let num = u_expr.add_const(&(-(b.clone() * BigInt::from_i64(r))));
                if let Ok(node) = self.try_skolem_witness(
                    facts,
                    scope,
                    y,
                    body,
                    &num,
                    &denom,
                    &big_m,
                    &LinExpr::from_const(BigInt::from_i64(r)),
                ) {
                    return Ok(node);
                }
            }
        }

        // No bounds: try constant witness y = r
        for &r in &valid_residues {
            let term = LinExpr::from_const(BigInt::from_i64(r));
            let inst = body.subst(y, &term);
            if let Ok(child) = self.prove(facts, scope, &inst) {
                return Ok(Self::j_node(
                    "EXISTS_WITNESS",
                    vec![("term", term.to_json()), ("child", child)],
                ));
            }
        }

        Err("PW_EXISTS_SKOLEM_SYNTH_FAILED".to_string())
    }

    /// Recursive binary `CASE_SPLIT` tree comparing `lowers[best]` against `lowers[idx..]`
    /// so at every leaf `lowers[best]` is provably the maximum lower bound!
    #[allow(clippy::too_many_arguments)]
    fn prove_exists_max_lower(
        &mut self,
        facts: &[Formula],
        scope: &BTreeSet<String>,
        y: &str,
        body: &Formula,
        lowers: &[(BigInt, LinExpr)],
        best: usize,
        next_idx: usize,
        big_m: &BigInt,
        valid_residues: &[i64],
    ) -> Result<Json, String> {
        // Prune vacuous regions immediately!
        if let Ok(unsat) = self.prove_unsat(facts, scope, 4) {
            return Ok(Self::j_node("ASSUME_NEGATION", vec![("child", unsat)]));
        }

        if next_idx >= lowers.len() {
            let (a, l_expr) = &lowers[best];
            let denom = a.clone() * big_m.clone();
            // Smallest y = M*q + r >= L/a is:
            //   q = ceil((L - a*r) / (a*M)) = floor((L - a*r + a*M - 1) / (a*M))
            for &r in valid_residues {
                let shift = denom.clone() - BigInt::one() - a.clone() * BigInt::from_i64(r);
                let num = l_expr.add_const(&shift);
                if let Ok(node) = self.try_skolem_witness(
                    facts,
                    scope,
                    y,
                    body,
                    &num,
                    &denom,
                    big_m,
                    &LinExpr::from_const(BigInt::from_i64(r)),
                ) {
                    return Ok(node);
                }
            }
            return Err("PW_SKOLEM_LEAF_FAILED".to_string());
        }

        // Compare lowers[best] = (a1, L1) vs lowers[next_idx] = (a2, L2):
        //   L2/a2 <= L1/a1  <=>  a1 * L2 - a2 * L1 <= 0
        let (a1, l1) = &lowers[best];
        let (a2, l2) = &lowers[next_idx];
        let cmp_expr = l2.scale(a1).add_scaled(l1, &(-a2.clone()));

        // Check if one side is ALREADY implied (i.e. its negation is UNSAT) to avoid redundant splits!
        let mut test_gt = facts.to_vec();
        test_gt.push(Formula::Le(cmp_expr.neg().add_const(&BigInt::one())));
        if self.prove_unsat(&test_gt, scope, 2).is_ok() {
            // cmp_expr <= 0 always holds; keep `best` without splitting!
            return self.prove_exists_max_lower(
                facts,
                scope,
                y,
                body,
                lowers,
                best,
                next_idx + 1,
                big_m,
                valid_residues,
            );
        }
        let mut test_le = facts.to_vec();
        test_le.push(Formula::Le(cmp_expr.clone()));
        if self.prove_unsat(&test_le, scope, 2).is_ok() {
            // cmp_expr >= 1 always holds; `next_idx` dominates without splitting!
            return self.prove_exists_max_lower(
                facts,
                scope,
                y,
                body,
                lowers,
                next_idx,
                next_idx + 1,
                big_m,
                valid_residues,
            );
        }

        // Genuine split needed!
        let mut nf_le = facts.to_vec();
        nf_le.push(Formula::Le(cmp_expr.clone()));
        let le_branch = self.prove_exists_max_lower(
            &nf_le,
            scope,
            y,
            body,
            lowers,
            best,
            next_idx + 1,
            big_m,
            valid_residues,
        )?;

        let mut nf_gt = facts.to_vec();
        nf_gt.push(Formula::Le(cmp_expr.neg().add_const(&BigInt::one())));
        let gt_branch = self.prove_exists_max_lower(
            &nf_gt,
            scope,
            y,
            body,
            lowers,
            next_idx,
            next_idx + 1,
            big_m,
            valid_residues,
        )?;

        Ok(Self::j_node(
            "CASE_SPLIT",
            vec![
                ("expr", cmp_expr.to_json()),
                ("le_branch", le_branch),
                ("gt_branch", gt_branch),
            ],
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_skolem_witness(
        &mut self,
        facts: &[Formula],
        scope: &BTreeSet<String>,
        y: &str,
        body: &Formula,
        num: &LinExpr,
        denom: &BigInt,
        scale: &BigInt,
        offset: &LinExpr,
    ) -> Result<Json, String> {
        let q_var = self.fresh_var("q", scope);
        let q_lin = LinExpr::var(&q_var, BigInt::one());
        let dq_minus_num = q_lin.scale(denom).add_scaled(num, &BigInt::from_i64(-1));
        let num_minus_dq_rem = num
            .add_scaled(&q_lin, &(-denom.clone()))
            .add_const(&(-(denom.clone() - BigInt::one())));
        let y_term = q_lin.scale(scale).add_scaled(offset, &BigInt::one());
        let inst = body.subst(y, &y_term);

        let mut nf = facts.to_vec();
        nf.push(Formula::Le(dq_minus_num));
        nf.push(Formula::Le(num_minus_dq_rem));
        let mut ns = scope.clone();
        ns.insert(q_var.clone());
        let child = self.prove(&nf, &ns, &inst)?;
        Ok(Self::j_node(
            "EXISTS_SKOLEM",
            vec![
                ("q_var", Json::Str(q_var)),
                ("numerator", num.to_json()),
                ("denominator", Json::Int(denom.clone())),
                ("scale", Json::Int(scale.clone())),
                ("offset", offset.to_json()),
                ("child", child),
            ],
        ))
    }

    fn collect_conjuncts(f: &Formula, out: &mut Vec<Formula>) {
        match f {
            Formula::And(args) => {
                for a in args {
                    Self::collect_conjuncts(a, out);
                }
            }
            Formula::True => {}
            _ => out.push(f.clone()),
        }
    }

    fn find_concrete_int_witness(&self, y: &str, conjuncts: &[Formula]) -> Result<BigInt, String> {
        // Simple 1-var exact integer model finder for closed `exists y. conjuncts`
        let mut lo: Option<BigInt> = None;
        let mut hi: Option<BigInt> = None;
        for c in conjuncts {
            if let Formula::Le(e) = c {
                if e.coeffs.len() == 1 {
                    let ay = e.coeff_of(y);
                    if ay.is_negative() {
                        // -a*y + c <= 0 => a*y >= c => y >= ceil(c/a)
                        let bound = e.c.div_ceil_pos(&(-ay));
                        lo = Some(match lo {
                            Some(cur) => cur.max(bound),
                            None => bound,
                        });
                    } else if !ay.is_zero() {
                        // a*y + c <= 0 => y <= floor(-c/a)
                        let bound = (-e.c.clone()).div_floor_pos(&ay);
                        hi = Some(match hi {
                            Some(cur) => cur.min(bound),
                            None => bound,
                        });
                    }
                }
            } else if let Formula::Eq(e) = c {
                if e.coeffs.len() == 1 {
                    let ay = e.coeff_of(y);
                    if !ay.is_zero() {
                        let (q, rem) = (-e.c.clone()).div_rem(&ay);
                        if rem.is_zero() {
                            return Ok(q);
                        }
                    }
                }
            }
        }
        let start = lo.unwrap_or_else(|| hi.clone().unwrap_or_else(BigInt::zero));
        let end = hi.unwrap_or_else(|| start.clone() + BigInt::from_i64(256));
        let mut cur = start.clone();
        let mut tries = 0;
        while cur <= end && tries < 512 {
            let term = LinExpr::from_const(cur.clone());
            if conjuncts
                .iter()
                .all(|f| f.subst(y, &term).eval_ground().unwrap_or(false))
            {
                return Ok(cur);
            }
            cur = cur + BigInt::one();
            tries += 1;
        }
        Err("PW_NO_CONCRETE_WITNESS".to_string())
    }
}

// ---------------------------------------------------------------------------
// Dispatcher
// ---------------------------------------------------------------------------

pub fn dispatch(op: &str, obj: &BTreeMap<String, Json>) -> Option<Result<Json, String>> {
    match op {
        "presburger_prove" => Some(handle_presburger_prove(obj)),
        _ => None,
    }
}

fn handle_presburger_prove(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let formula_json = obj.get("formula").ok_or("PW_MISSING_FORMULA")?;
    let formula = Formula::from_json(formula_json)?;
    let budget = obj
        .get("node_budget")
        .map(|v| v.as_usize())
        .transpose()?
        .unwrap_or(4096);

    // Attempt 1: prove `formula` directly -> PROVED
    let mut p1 = Prover::new(budget);
    if let Ok(proof) = p1.prove(&[], &BTreeSet::new(), &formula) {
        let mut claim = BTreeMap::new();
        claim.insert("kind".to_string(), Json::Str("presburger_sentence".to_string()));
        claim.insert("formula".to_string(), formula_json.clone());
        claim.insert("disposition".to_string(), Json::Str("PROVED".to_string()));

        let mut witness = BTreeMap::new();
        witness.insert("proof".to_string(), proof);

        let mut out = BTreeMap::new();
        out.insert("status".to_string(), Json::Str("OK".to_string()));
        out.insert("claim".to_string(), Json::Obj(claim));
        out.insert("witness".to_string(), Json::Obj(witness));
        return Ok(Json::Obj(out));
    }

    // Attempt 2: prove `not formula` -> REFUTED
    let mut p2 = Prover::new(budget);
    if let Ok(proof) = p2.prove(&[], &BTreeSet::new(), &formula.negate()) {
        let mut claim = BTreeMap::new();
        claim.insert("kind".to_string(), Json::Str("presburger_sentence".to_string()));
        claim.insert("formula".to_string(), formula_json.clone());
        claim.insert("disposition".to_string(), Json::Str("REFUTED".to_string()));

        let mut witness = BTreeMap::new();
        witness.insert("proof".to_string(), proof);

        let mut out = BTreeMap::new();
        out.insert("status".to_string(), Json::Str("OK".to_string()));
        out.insert("claim".to_string(), Json::Obj(claim));
        out.insert("witness".to_string(), Json::Obj(witness));
        return Ok(Json::Obj(out));
    }

    // Honest UNRESOLVED (never fake a proof)
    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("UNRESOLVED".to_string()));
    out.insert(
        "reason".to_string(),
        Json::Str("PW_SYNTHESIS_BUDGET_OR_UNSUPPORTED_ALTERNATION".to_string()),
    );
    Ok(Json::Obj(out))
}
