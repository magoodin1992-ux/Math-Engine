//! Native Rust bit-packed symplectic Pauli & 100+ qubit Trotter commutator hot path.
//!
//! Zero external dependencies, zero floats, arbitrary qubit count via Vec<u64> bitmasks.
//! Untrusted producer only: every output is verified independently by Python `qsim_replay.py`.

use std::collections::{BTreeMap, BTreeSet};

use crate::bigint::{BigInt, BigRat};
use crate::json::Json;

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct BitMask {
    words: Vec<u64>,
}

impl BitMask {
    fn from_hex(s: &str, n_words: usize) -> Result<Self, String> {
        let hex_str = s.strip_prefix("0x").ok_or("QSIM_RUST_HEX_PREFIX")?;
        if hex_str.is_empty() {
            return Err("QSIM_RUST_HEX_EMPTY".to_string());
        }
        let mut words = vec![0u64; n_words];
        let bytes = hex_str.as_bytes();
        for (i, &b) in bytes.iter().rev().enumerate() {
            let nibble: u64 = match b {
                b'0'..=b'9' => (b - b'0') as u64,
                b'a'..=b'f' => (b - b'a' + 10) as u64,
                b'A'..=b'F' => (b - b'A' + 10) as u64,
                _ => return Err("QSIM_RUST_BAD_HEX_CHAR".to_string()),
            };
            let bit_pos = i * 4;
            let w_idx = bit_pos / 64;
            let shift = bit_pos % 64;
            if w_idx >= n_words {
                if nibble != 0 {
                    return Err("QSIM_RUST_HEX_OVERFLOW".to_string());
                }
            } else {
                words[w_idx] |= nibble << shift;
            }
        }
        Ok(Self { words })
    }

    fn to_hex(&self) -> String {
        let mut hi = self.words.len();
        while hi > 0 && self.words[hi - 1] == 0 {
            hi -= 1;
        }
        if hi == 0 {
            return "0x0".to_string();
        }
        let mut out = format!("0x{:x}", self.words[hi - 1]);
        for i in (0..(hi - 1)).rev() {
            out.push_str(&format!("{:016x}", self.words[i]));
        }
        out
    }

    fn is_zero(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    fn xor(&self, other: &Self) -> Self {
        let words = self.words.iter().zip(other.words.iter()).map(|(&a, &b)| a ^ b).collect();
        Self { words }
    }

    fn and_popcount(&self, other: &Self) -> i64 {
        let mut total: i64 = 0;
        for (&a, &b) in self.words.iter().zip(other.words.iter()) {
            total += (a & b).count_ones() as i64;
        }
        total
    }

    fn or_popcount(&self, other: &Self) -> i64 {
        let mut total: i64 = 0;
        for (&a, &b) in self.words.iter().zip(other.words.iter()) {
            total += (a | b).count_ones() as i64;
        }
        total
    }

    fn support_qubits(&self, other: &Self) -> Vec<usize> {
        let mut qs = Vec::new();
        for (wi, (&a, &b)) in self.words.iter().zip(other.words.iter()).enumerate() {
            let mut m = a | b;
            while m != 0 {
                let tz = m.trailing_zeros() as usize;
                qs.push(wi * 64 + tz);
                m &= m - 1;
            }
        }
        qs
    }
}

fn symp_commutes(x1: &BitMask, z1: &BitMask, x2: &BitMask, z2: &BitMask) -> bool {
    let mut parity: u32 = 0;
    for i in 0..x1.words.len() {
        let v = (x1.words[i] & z2.words[i]) ^ (z1.words[i] & x2.words[i]);
        parity ^= v.count_ones();
    }
    (parity & 1) == 0
}

fn symp_mul(x1: &BitMask, z1: &BitMask, x2: &BitMask, z2: &BitMask) -> (BitMask, BitMask, i64) {
    let x3 = x1.xor(x2);
    let z3 = z1.xor(z2);
    let d = x1.and_popcount(z1)
        + x2.and_popcount(z2)
        + 2 * z1.and_popcount(x2)
        - x3.and_popcount(&z3);
    let delta = d.rem_euclid(4);
    (x3, z3, delta)
}

fn symp_skew_comm(x1: &BitMask, z1: &BitMask, x2: &BitMask, z2: &BitMask) -> Option<(BitMask, BitMask, i64)> {
    if symp_commutes(x1, z1, x2, z2) {
        return None;
    }
    let (x3, z3, delta) = symp_mul(x1, z1, x2, z2);
    let coeff = if delta == 1 { -2 } else { 2 };
    Some((x3, z3, coeff))
}

fn handle_symplectic_mul(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let n_qubits = obj.get("n_qubits").ok_or("MISSING_N_QUBITS")?.as_usize()?;
    if n_qubits == 0 {
        return Err("INVALID_N_QUBITS".to_string());
    }
    let n_words = (n_qubits + 63) / 64;
    let x1 = BitMask::from_hex(obj.get("x1_hex").ok_or("MISSING_X1")?.as_str()?, n_words)?;
    let z1 = BitMask::from_hex(obj.get("z1_hex").ok_or("MISSING_Z1")?.as_str()?, n_words)?;
    let x2 = BitMask::from_hex(obj.get("x2_hex").ok_or("MISSING_X2")?.as_str()?, n_words)?;
    let z2 = BitMask::from_hex(obj.get("z2_hex").ok_or("MISSING_Z2")?.as_str()?, n_words)?;
    let (x3, z3, delta) = symp_mul(&x1, &z1, &x2, &z2);
    let comm = symp_commutes(&x1, &z1, &x2, &z2);
    let w3 = x3.or_popcount(&z3);

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("x3_hex".to_string(), Json::Str(x3.to_hex()));
    out.insert("z3_hex".to_string(), Json::Str(z3.to_hex()));
    out.insert("delta_phase".to_string(), Json::Int(BigInt::from_i64(delta)));
    out.insert("commutes".to_string(), Json::Bool(comm));
    out.insert("weight_product".to_string(), Json::Int(BigInt::from_i64(w3)));
    Ok(Json::Obj(out))
}

fn handle_trotter_bounds(obj: &BTreeMap<String, Json>) -> Result<Json, String> {
    let n_qubits = obj.get("n_qubits").ok_or("MISSING_N_QUBITS")?.as_usize()?;
    if n_qubits == 0 {
        return Err("INVALID_N_QUBITS".to_string());
    }
    let n_words = (n_qubits + 63) / 64;
    let abs_t = obj.get("time").ok_or("MISSING_TIME")?.as_rat()?.abs();
    let r = obj.get("trotter_steps").ok_or("MISSING_STEPS")?.as_usize()?;
    if r == 0 {
        return Err("INVALID_TROTTER_STEPS".to_string());
    }
    let order = obj.get("order").map(|v| v.as_usize()).transpose()?.unwrap_or(2);
    if order != 1 && order != 2 {
        return Err("INVALID_TROTTER_ORDER".to_string());
    }

    let raw_terms = obj.get("hamiltonian").ok_or("MISSING_HAMILTONIAN")?.as_arr()?;
    let mut terms: Vec<(BitMask, BitMask, BigRat, BigRat)> = Vec::with_capacity(raw_terms.len());
    let mut site_to_terms: Vec<Vec<usize>> = vec![Vec::new(); n_qubits];

    for (idx, item) in raw_terms.iter().enumerate() {
        let tobj = item.as_obj()?;
        let xm = BitMask::from_hex(tobj.get("x_hex").ok_or("MISSING_X")?.as_str()?, n_words)?;
        let zm = BitMask::from_hex(tobj.get("z_hex").ok_or("MISSING_Z")?.as_str()?, n_words)?;
        let c = tobj.get("coeff").ok_or("MISSING_COEFF")?.as_rat()?;
        let d = match tobj.get("delta") {
            Some(v) => v.as_rat()?,
            None => BigRat::zero(),
        };
        for q in xm.support_qubits(&zm) {
            if q < n_qubits {
                site_to_terms[q].push(idx);
            }
        }
        terms.push((xm, zm, c, d));
    }

    let mut delta_sum = BigRat::zero();
    for (_, _, _, d) in &terms {
        delta_sum = delta_sum + d.clone();
    }
    let gen_drift = abs_t.clone() * delta_sum.clone();

    let mut alpha1_col = BigRat::zero();
    let mut alpha1_pair = BigRat::zero();
    let mut alpha2_t1 = BigRat::zero();
    let mut alpha2_t2 = BigRat::zero();

    for g1 in 0..terms.len() {
        let (ref x1, ref z1, ref c1, _) = terms[g1];
        if c1.is_zero() || (x1.is_zero() && z1.is_zero()) {
            continue;
        }
        let mut cands2: BTreeSet<usize> = BTreeSet::new();
        for q in x1.support_qubits(z1) {
            for &j in &site_to_terms[q] {
                if j > g1 {
                    cands2.insert(j);
                }
            }
        }

        let mut inner: BTreeMap<(BitMask, BitMask), BigRat> = BTreeMap::new();
        for g2 in cands2 {
            let (ref x2, ref z2, ref c2, _) = terms[g2];
            if c2.is_zero() {
                continue;
            }
            if let Some((xc, zc, sk)) = symp_skew_comm(x2, z2, x1, z1) {
                let val = BigRat::from_i64(-sk) * c2.clone() * c1.clone();
                alpha1_pair = alpha1_pair + val.abs();
                let key = (xc, zc);
                let cur = inner.remove(&key).unwrap_or_else(BigRat::zero);
                let nxt = cur + val;
                if !nxt.is_zero() {
                    inner.insert(key, nxt);
                }
            }
        }
        if inner.is_empty() {
            continue;
        }
        for v in inner.values() {
            alpha1_col = alpha1_col + v.abs();
        }

        if order == 2 {
            let mut nt1: BTreeMap<(BitMask, BitMask), BigRat> = BTreeMap::new();
            let mut nt2: BTreeMap<(BitMask, BitMask), BigRat> = BTreeMap::new();
            for ((xq, zq), vq) in &inner {
                if let Some((xr, zr, sk2)) = symp_skew_comm(x1, z1, xq, zq) {
                    let val2 = BigRat::from_i64(sk2) * c1.clone() * vq.clone();
                    let key = (xr, zr);
                    let cur = nt2.remove(&key).unwrap_or_else(BigRat::zero);
                    let nxt = cur + val2;
                    if !nxt.is_zero() {
                        nt2.insert(key, nxt);
                    }
                }
                let mut cands3: BTreeSet<usize> = BTreeSet::new();
                for q in xq.support_qubits(zq) {
                    for &j in &site_to_terms[q] {
                        if j > g1 {
                            cands3.insert(j);
                        }
                    }
                }
                for g3 in cands3 {
                    let (ref x3, ref z3, ref c3, _) = terms[g3];
                    if c3.is_zero() {
                        continue;
                    }
                    if let Some((xr, zr, sk3)) = symp_skew_comm(x3, z3, xq, zq) {
                        let val3 = BigRat::from_i64(sk3) * c3.clone() * vq.clone();
                        let key = (xr, zr);
                        let cur = nt1.remove(&key).unwrap_or_else(BigRat::zero);
                        let nxt = cur + val3;
                        if !nxt.is_zero() {
                            nt1.insert(key, nxt);
                        }
                    }
                }
            }
            for v in nt1.values() {
                alpha2_t1 = alpha2_t1 + v.abs();
            }
            for v in nt2.values() {
                alpha2_t2 = alpha2_t2 + v.abs();
            }
        }
    }

    let r_rat = BigRat::from_i64(r as i64);
    let t2 = abs_t.clone() * abs_t.clone();
    let eps1 = (t2.clone() * alpha1_col.clone()) / (BigRat::from_i64(2) * r_rat.clone());
    let eps1_p = (t2.clone() * alpha1_pair.clone()) / (BigRat::from_i64(2) * r_rat.clone());

    let mut out = BTreeMap::new();
    out.insert("status".to_string(), Json::Str("OK".to_string()));
    out.insert("alpha1_collected".to_string(), Json::rat(&alpha1_col));
    out.insert("alpha1_pairwise".to_string(), Json::rat(&alpha1_pair));
    out.insert("eps_trotter_1st".to_string(), Json::rat(&eps1));
    out.insert("eps_trotter_1st_pairwise".to_string(), Json::rat(&eps1_p));
    out.insert("generator_delta_sum".to_string(), Json::rat(&delta_sum));
    out.insert("generator_uncertainty_drift".to_string(), Json::rat(&gen_drift));
    if order == 2 {
        let a2_comb = alpha2_t1.clone() / BigRat::from_i64(12)
            + alpha2_t2.clone() / BigRat::from_i64(24);
        let t3 = t2 * abs_t;
        let eps2 = (t3 * a2_comb.clone()) / (r_rat.clone() * r_rat);
        out.insert("alpha2_term1".to_string(), Json::rat(&alpha2_t1));
        out.insert("alpha2_term2".to_string(), Json::rat(&alpha2_t2));
        out.insert("alpha2_combined".to_string(), Json::rat(&a2_comb));
        out.insert("eps_trotter_2nd".to_string(), Json::rat(&eps2));
    }
    Ok(Json::Obj(out))
}

pub fn dispatch(op: &str, obj: &BTreeMap<String, Json>) -> Option<Result<Json, String>> {
    match op {
        "qsim_symplectic_mul" => Some(handle_symplectic_mul(obj)),
        "qsim_trotter_bounds" => Some(handle_trotter_bounds(obj)),
        _ => None,
    }
}
