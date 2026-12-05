//! Math Engine v2.0 Untrusted High-Speed Native Rust Witness Producer.
//!
//! Reads one canonical JSON request from stdin, writes one JSON witness response
//! to stdout. NEVER proof authority: all outputs must be independently replayed
//! by the pure-Python v0 checkers (poly_syzygy_checker.py / dyadic_ball_checker.py).

mod ball;
mod bigint;
mod cad;
mod ibp;
mod json;
mod poly;
mod presburger;
mod qsim;
mod sos;
mod taylor_model;

use std::collections::BTreeMap;
use std::io::{self, Read};

use bigint::BigInt;
use json::Json;
use poly::{compute_banana_pf, compute_groebner_basis, poly_divmod, MPoly, MonomialOrder};

fn parse_order(s: &str) -> Result<MonomialOrder, String> {
    match s {
        "lex" => Ok(MonomialOrder::Lex),
        "grlex" => Ok(MonomialOrder::Grlex),
        _ => Err("UNSUPPORTED_ORDER".to_string()),
    }
}

fn dyadic_json(m: BigInt, e: i64) -> Json {
    let mut map = BTreeMap::new();
    map.insert("m".to_string(), Json::Int(m));
    map.insert("e".to_string(), Json::Int(BigInt::from_i64(e)));
    Json::Obj(map)
}

fn pf_to_claim_witness(pf: &poly::BananaPFResult) -> (Json, Json) {
    let mut claim = BTreeMap::new();
    claim.insert("kind".to_string(), Json::Str("bessel_sym_power_pf".to_string()));
    claim.insert("edge_count".to_string(), Json::Int(BigInt::from_u64(pf.edge_count as u64)));
    claim.insert(
        "recurrence_polys".to_string(),
        Json::Arr(pf.recurrence_polys.iter().map(|p| p.to_json()).collect()),
    );
    claim.insert("common_factor_poly".to_string(), pf.common_factor_poly.to_json());

    let mut witness = BTreeMap::new();
    witness.insert(
        "bessel_operator_B".to_string(),
        Json::Arr(pf.bessel_operator_b.iter().map(|p| p.to_json()).collect()),
    );
    (Json::Obj(claim), Json::Obj(witness))
}

fn handle(req: &Json) -> Result<Json, String> {
    let obj = req.as_obj()?;
    let op = obj.get("op").ok_or("MISSING_OP")?.as_str()?;
    match op {
        "groebner_basis" => {
            let vars_json = obj.get("variables").ok_or("MISSING_VARIABLES")?;
            let nvars = vars_json.as_arr()?.len();
            let order_str = obj.get("order").ok_or("MISSING_ORDER")?.as_str()?;
            let order = parse_order(order_str)?;
            let max_steps = obj.get("max_steps").map(|v| v.as_usize()).transpose()?.unwrap_or(5000);
            let gens_arr = obj.get("generators").ok_or("MISSING_GENERATORS")?.as_arr()?;
            let mut gens = Vec::with_capacity(gens_arr.len());
            for g in gens_arr {
                gens.push(MPoly::from_json(g, nvars)?);
            }
            let res = compute_groebner_basis(&gens, order, max_steps)?;

            let mut claim = BTreeMap::new();
            claim.insert("kind".to_string(), Json::Str("groebner_basis".to_string()));
            claim.insert("variables".to_string(), vars_json.clone());
            claim.insert("order".to_string(), Json::Str(order_str.to_string()));
            claim.insert("generators".to_string(), Json::Arr(gens.iter().map(|p| p.to_json()).collect()));
            claim.insert("basis".to_string(), Json::Arr(res.basis.iter().map(|p| p.to_json()).collect()));

            let mut witness = BTreeMap::new();
            witness.insert(
                "basis_from_generators".to_string(),
                Json::Arr(
                    res.basis_from_generators
                        .iter()
                        .map(|row| Json::Arr(row.iter().map(|p| p.to_json()).collect()))
                        .collect(),
                ),
            );
            witness.insert(
                "generators_from_basis".to_string(),
                Json::Arr(
                    res.generators_from_basis
                        .iter()
                        .map(|row| Json::Arr(row.iter().map(|p| p.to_json()).collect()))
                        .collect(),
                ),
            );
            let mut smap = BTreeMap::new();
            for (k, row) in &res.s_poly_cofactors {
                smap.insert(k.clone(), Json::Arr(row.iter().map(|p| p.to_json()).collect()));
            }
            witness.insert("s_poly_cofactors".to_string(), Json::Obj(smap));

            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("OK".to_string()));
            out.insert("claim".to_string(), Json::Obj(claim));
            out.insert("witness".to_string(), Json::Obj(witness));
            Ok(Json::Obj(out))
        }
        "ideal_membership" => {
            let vars_json = obj.get("variables").ok_or("MISSING_VARIABLES")?;
            let nvars = vars_json.as_arr()?.len();
            let order_str = obj.get("order").map(|v| v.as_str()).transpose()?.unwrap_or("grlex");
            let order = parse_order(order_str)?;
            let max_steps = obj.get("max_steps").map(|v| v.as_usize()).transpose()?.unwrap_or(5000);
            let target = MPoly::from_json(obj.get("target").ok_or("MISSING_TARGET")?, nvars)?;
            let gens_arr = obj.get("generators").ok_or("MISSING_GENERATORS")?.as_arr()?;
            let mut gens = Vec::with_capacity(gens_arr.len());
            for g in gens_arr {
                gens.push(MPoly::from_json(g, nvars)?);
            }
            let gb = compute_groebner_basis(&gens, order, max_steps)?;
            let (q_gb, rem) = poly_divmod(&target, &gb.basis, order);
            if !rem.is_zero() {
                let mut out = BTreeMap::new();
                out.insert("status".to_string(), Json::Str("NOT_IN_IDEAL".to_string()));
                out.insert("remainder".to_string(), rem.to_json());
                return Ok(Json::Obj(out));
            }
            let mut cofactors: Vec<MPoly> = (0..gens.len()).map(|_| MPoly::zero(nvars)).collect();
            for (k, qk) in q_gb.iter().enumerate() {
                if qk.is_zero() {
                    continue;
                }
                for j in 0..gens.len() {
                    if !gb.basis_from_generators[k][j].is_zero() {
                        cofactors[j] = cofactors[j].add(&qk.mul(&gb.basis_from_generators[k][j]));
                    }
                }
            }
            let mut claim = BTreeMap::new();
            claim.insert("kind".to_string(), Json::Str("ideal_membership".to_string()));
            claim.insert("variables".to_string(), vars_json.clone());
            claim.insert("target".to_string(), target.to_json());
            claim.insert("generators".to_string(), Json::Arr(gens.iter().map(|p| p.to_json()).collect()));

            let mut witness = BTreeMap::new();
            witness.insert(
                "cofactors".to_string(),
                Json::Arr(cofactors.iter().map(|p| p.to_json()).collect()),
            );

            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("OK".to_string()));
            out.insert("claim".to_string(), Json::Obj(claim));
            out.insert("witness".to_string(), Json::Obj(witness));
            Ok(Json::Obj(out))
        }
        "bessel_sym_power_pf" => {
            let n = obj.get("edge_count").ok_or("MISSING_EDGE_COUNT")?.as_usize()?;
            let pf = compute_banana_pf(n)?;
            let (claim, witness) = pf_to_claim_witness(&pf);
            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("OK".to_string()));
            out.insert("claim".to_string(), claim);
            out.insert("witness".to_string(), witness);
            Ok(Json::Obj(out))
        }
        "exp_enclosure" => {
            let x = obj.get("x").ok_or("MISSING_X")?.as_rat()?;
            let prec = obj.get("precision_bits").ok_or("MISSING_PRECISION_BITS")?.as_usize()?;
            let res = ball::compute_exp_enclosure(&x, prec)?;

            let mut claim = BTreeMap::new();
            claim.insert("kind".to_string(), Json::Str("exp_enclosure".to_string()));
            claim.insert("x".to_string(), Json::rat(&x));
            claim.insert("lower".to_string(), dyadic_json(res.lower_m, res.exp_e));
            claim.insert("upper".to_string(), dyadic_json(res.upper_m, res.exp_e));

            let mut witness = BTreeMap::new();
            witness.insert("precision_bits".to_string(), Json::Int(BigInt::from_u64(res.precision_bits as u64)));
            witness.insert("halvings".to_string(), Json::Int(BigInt::from_u64(res.halvings as u64)));
            witness.insert("taylor_order".to_string(), Json::Int(BigInt::from_u64(res.taylor_order as u64)));

            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("OK".to_string()));
            out.insert("claim".to_string(), Json::Obj(claim));
            out.insert("witness".to_string(), Json::Obj(witness));
            Ok(Json::Obj(out))
        }
        "banana_period_enclosure" => {
            let n = obj.get("edge_count").ok_or("MISSING_EDGE_COUNT")?.as_usize()?;
            let t = obj.get("t").ok_or("MISSING_T")?.as_rat()?;
            let prec = obj.get("precision_bits").ok_or("MISSING_PRECISION_BITS")?.as_usize()?;
            let trunc = obj.get("truncation_N").map(|v| v.as_usize()).transpose()?;
            let target_err = obj.get("target_error_bits").map(|v| v.as_usize()).transpose()?.unwrap_or(prec.saturating_sub(24));
            let res = ball::compute_banana_period(n, &t, prec, trunc, target_err)?;
            let (pf_claim, pf_witness) = pf_to_claim_witness(&res.pf);

            let mut claim = BTreeMap::new();
            claim.insert("kind".to_string(), Json::Str("banana_period_enclosure".to_string()));
            claim.insert("edge_count".to_string(), Json::Int(BigInt::from_u64(n as u64)));
            claim.insert("t".to_string(), Json::rat(&t));
            claim.insert("lower".to_string(), dyadic_json(res.lower_m, res.exp_e));
            claim.insert("upper".to_string(), dyadic_json(res.upper_m, res.exp_e));

            let mut out = BTreeMap::new();
            out.insert("status".to_string(), Json::Str("OK".to_string()));
            out.insert("claim".to_string(), Json::Obj(claim));
            out.insert("pf_claim".to_string(), pf_claim);
            out.insert("pf_witness".to_string(), pf_witness);
            out.insert("precision_bits".to_string(), Json::Int(BigInt::from_u64(res.precision_bits as u64)));
            out.insert("truncation_N".to_string(), Json::Int(BigInt::from_u64(res.truncation_n as u64)));
            Ok(Json::Obj(out))
        }
        _ => {
            // PR-004 producer modules (each returns None for ops it does not own).
            let dispatchers: [fn(&str, &BTreeMap<String, Json>) -> Option<Result<Json, String>>; 6] = [
                presburger::dispatch,
                ibp::dispatch,
                sos::dispatch,
                cad::dispatch,
                taylor_model::dispatch,
                qsim::dispatch,
            ];
            for d in dispatchers.iter() {
                if let Some(r) = d(op, obj) {
                    return r;
                }
            }
            Err(format!("UNKNOWN_OP:{}", op))
        }
    }
}

fn main() {
    let mut buf = String::new();
    if let Err(e) = io::stdin().read_to_string(&mut buf) {
        println!("{{\"status\":\"ERROR\",\"reason\":\"STDIN_READ:{}\"}}", e);
        std::process::exit(1);
    }
    let result = json::parse(&buf).and_then(|v| handle(&v));
    match result {
        Ok(resp) => println!("{}", resp.to_canonical_string()),
        Err(reason) => {
            let mut err = BTreeMap::new();
            err.insert("status".to_string(), Json::Str("ERROR".to_string()));
            err.insert("reason".to_string(), Json::Str(reason));
            println!("{}", Json::Obj(err).to_canonical_string());
            std::process::exit(1);
        }
    }
}
