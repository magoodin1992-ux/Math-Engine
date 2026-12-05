"""PR-004B1 (V2-DUD-03): Independent fail-closed v0 checker for Baikov D-module
syzygies and multi-scale Laporta IBP reductions over Q(params).

Strict solver/checker separation: ZERO imports from any solver, Rust bridge,
or subprocess module. Pure Python standard library (`int`, `fractions.Fraction`);
ZERO floats.

Mathematical foundations:
  Baikov family: I(nu) = int d^n z B(z)^gamma prod_{i=1}^n z_i^{-nu_i},
  with gamma = gamma_0 + gamma_D * D (exact rational affine function of D)
  and B(z) in Q[params][z_1, ..., z_n].

  1. `baikov_syzygy` (Grade C): verifies sum_{i=1}^n a_i * dB/dz_i + b * B == 0
     identically in Q[params, z] with (a_1, ..., a_n, b) != 0.
  2. `ibp_reduction` (Grade C algebra + explicit Grade I dim-reg axiom):
     - Independently re-verifies every Baikov syzygy (a_1..a_n, b) in the witness.
     - Independently expands each total-derivative IBP relation
         sum_i d/dz_i (a_i * z^{-nu} * B^gamma)
         = B^gamma * [ sum_i (da_i/dz_i) z^{-nu} - sum_i nu_i a_i z^{-nu-e_i} - gamma * b * z^{-nu} ]
       from (syzygy, seed_nu) without trusting producer-expanded relations.
     - Independently verifies any declared Baikov variable-permutation symmetry
       pi by checking B(pi(z)) == B(z) identically in Q[params, z], giving
       I(nu) - I(pi(nu)) = 0 (dummy integration variable relabeling).
     - Verifies exact equality in Q(params) for EVERY integral index nu:
         I(nu_target) - sum_k c_k * I(master_k)
           == sum_r lambda_r * Rel_r + sum_s mu_s * (I(nu_s) - I(pi_s(nu_s))).
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_memory_guard import RamProgress, require_ram

CERT = 'MATH_ENGINE_LAPORTA_BAIKOV_CERT_V1'
REPLAY = 'MATH_ENGINE_LAPORTA_BAIKOV_REPLAY_V1'


class IbpCheckerError(ValueError):
    pass


def _req(cond, code):
    if not cond:
        raise IbpCheckerError(code)


def _canon(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False
    )


def _digest(obj):
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _rat(raw):
    _req(
        type(raw) is list
        and len(raw) == 2
        and type(raw[0]) is int
        and type(raw[1]) is int
        and raw[1] > 0,
        'IBP_INVALID_RATIONAL',
    )
    return Fraction(raw[0], raw[1])


# ---------------------------------------------------------------------------
# Sparse exact multivariate polynomials over Q: dict[tuple[int, ...], Fraction]
# ---------------------------------------------------------------------------

def _parse_poly(raw, nvars: int, ram: RamProgress):
    _req(type(raw) is list, 'IBP_POLY_NOT_LIST')
    poly = {}
    for term in raw:
        ram.tick()
        _req(type(term) is dict and set(term) == {'exp', 'coeff'}, 'IBP_TERM_FIELDS')
        exp = term['exp']
        _req(
            type(exp) is list
            and len(exp) == nvars
            and all(type(e) is int and e >= 0 for e in exp),
            'IBP_TERM_EXP',
        )
        c = _rat(term['coeff'])
        if c == 0:
            continue
        key = tuple(exp)
        nv = poly.get(key, Fraction(0)) + c
        if nv == 0:
            poly.pop(key, None)
        else:
            poly[key] = nv
    return poly


def _poly_add(a, b, ram: RamProgress):
    out = dict(a)
    for e, c in b.items():
        ram.tick()
        nv = out.get(e, Fraction(0)) + c
        if nv == 0:
            out.pop(e, None)
        else:
            out[e] = nv
    return out


def _poly_sub(a, b, ram: RamProgress):
    out = dict(a)
    for e, c in b.items():
        ram.tick()
        nv = out.get(e, Fraction(0)) - c
        if nv == 0:
            out.pop(e, None)
        else:
            out[e] = nv
    return out


def _poly_scale(a, s: Fraction, ram: RamProgress):
    if s == 0 or not a:
        return {}
    out = {}
    for e, c in a.items():
        ram.tick()
        out[e] = c * s
    return out


def _poly_mul(a, b, ram: RamProgress):
    if not a or not b:
        return {}
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            ram.tick()
            e = tuple(x + y for x, y in zip(ea, eb))
            nv = out.get(e, Fraction(0)) + ca * cb
            if nv == 0:
                out.pop(e, None)
            else:
                out[e] = nv
    return out


def _poly_deriv(p, var_idx: int, ram: RamProgress):
    out = {}
    for e, c in p.items():
        ram.tick()
        k = e[var_idx]
        if k > 0:
            ne = list(e)
            ne[var_idx] = k - 1
            out[tuple(ne)] = c * k
    return out


def _poly_permute_z(p, nparams: int, perm, ram: RamProgress):
    """Apply permutation `perm` to the z-variable slots [nparams .. nparams+nz-1]."""
    out = {}
    for e, c in p.items():
        ram.tick()
        p_part = e[:nparams]
        z_part = e[nparams:]
        new_z = tuple(z_part[perm[i]] for i in range(len(perm)))
        out[p_part + new_z] = c
    return out


# ---------------------------------------------------------------------------
# Exact Rational Functions over Q(params): (num_poly, den_poly), den_poly != {}
# ---------------------------------------------------------------------------

def _parse_ratfunc(raw, nparams: int, ram: RamProgress):
    _req(type(raw) is dict and set(raw) == {'num', 'den'}, 'IBP_RATFUNC_FIELDS')
    num = _parse_poly(raw['num'], nparams, ram)
    den = _parse_poly(raw['den'], nparams, ram)
    _req(bool(den), 'IBP_RATFUNC_ZERO_DENOMINATOR')
    if not num:
        return ({}, {(0,) * nparams: Fraction(1)})
    return (num, den)


def _rf_add(rf1, rf2, ram: RamProgress):
    n1, d1 = rf1
    n2, d2 = rf2
    if not n1:
        return rf2
    if not n2:
        return rf1
    if d1 == d2:
        ns = _poly_add(n1, n2, ram)
        if not ns:
            nparams = len(next(iter(d1)))
            return ({}, {(0,) * nparams: Fraction(1)})
        return (ns, d1)
    num = _poly_add(_poly_mul(n1, d2, ram), _poly_mul(n2, d1, ram), ram)
    if not num:
        nparams = len(next(iter(d1)))
        return ({}, {(0,) * nparams: Fraction(1)})
    den = _poly_mul(d1, d2, ram)
    return (num, den)


def _rf_neg(rf, ram: RamProgress):
    n, d = rf
    return (_poly_scale(n, Fraction(-1), ram), d)


def _rf_mul_poly(rf, p, ram: RamProgress):
    n, d = rf
    if not n or not p:
        nparams = len(next(iter(d)))
        return ({}, {(0,) * nparams: Fraction(1)})
    return (_poly_mul(n, p, ram), d)


def _rf_is_zero(rf):
    return not rf[0]


# ---------------------------------------------------------------------------
# Verification helpers
# ---------------------------------------------------------------------------

def _parse_var_names(raw, code):
    _req(
        type(raw) is list
        and all(type(v) is str and len(v) > 0 for v in raw)
        and len(set(raw)) == len(raw),
        code,
    )
    return raw


def _verify_syzygy(B, nparams: int, nz: int, syz_raw, ram: RamProgress):
    """Independently verify sum_{i=1}^{nz} a_i * dB/dz_i + b * B == 0."""
    _req(type(syz_raw) is dict and set(syz_raw) == {'a', 'b'}, 'IBP_SYZYGY_FIELDS')
    a_raw = syz_raw['a']
    _req(type(a_raw) is list and len(a_raw) == nz, 'IBP_SYZYGY_A_LEN')
    ntot = nparams + nz
    a_polys = [_parse_poly(p, ntot, ram) for p in a_raw]
    b_poly = _parse_poly(syz_raw['b'], ntot, ram)
    _req(any(bool(p) for p in a_polys) or bool(b_poly), 'IBP_SYZYGY_TRIVIAL_ZERO')

    acc = _poly_mul(b_poly, B, ram)
    for i in range(nz):
        if not a_polys[i]:
            continue
        dB_dzi = _poly_deriv(B, nparams + i, ram)
        acc = _poly_add(acc, _poly_mul(a_polys[i], dB_dzi, ram), ram)
    _req(not acc, 'IBP_SYZYGY_RESIDUAL_NONZERO')
    return a_polys, b_poly


def _expand_ibp_relation(a_polys, b_poly, gamma_poly, seed_nu, nparams: int, nz: int, ram: RamProgress):
    """Independently expand total-derivative Baikov IBP relation for (a, b) at seed_nu:
      0 = sum_i d/dz_i(a_i * z^{-nu} * B^gamma)
        = B^gamma * [ (sum_i da_i/dz_i - gamma * b) * z^{-nu}
                      - sum_i nu_i * a_i * z^{-nu - e_i} ].
    Returns dict[tuple[int, ...], poly_in_params] mapping shifted integral index -> coeff in Q[params].
    """
    terms = {}  # integral_idx -> poly over params

    def add_poly_at_shift(poly_pz, base_nu):
        for exp_full, coeff in poly_pz.items():
            ram.tick()
            p_exp = exp_full[:nparams]
            z_exp = exp_full[nparams:]
            # z^{z_exp} * z^{-base_nu} = z^{-(base_nu - z_exp)}
            idx = tuple(base_nu[j] - z_exp[j] for j in range(nz))
            cur = terms.get(idx)
            if cur is None:
                terms[idx] = {p_exp: coeff}
            else:
                nv = cur.get(p_exp, Fraction(0)) + coeff
                if nv == 0:
                    cur.pop(p_exp, None)
                    if not cur:
                        terms.pop(idx, None)
                else:
                    cur[p_exp] = nv

    # 1. (sum_i da_i/dz_i - gamma * b) * z^{-seed_nu}
    div_a = {}
    for i in range(nz):
        div_a = _poly_add(div_a, _poly_deriv(a_polys[i], nparams + i, ram), ram)
    gamma_b = _poly_mul(gamma_poly, b_poly, ram)
    front = _poly_sub(div_a, gamma_b, ram)
    add_poly_at_shift(front, seed_nu)

    # 2. - sum_i nu_i * a_i * z^{-seed_nu - e_i}
    for i in range(nz):
        nu_i = seed_nu[i]
        if nu_i == 0 or not a_polys[i]:
            continue
        shifted_nu = list(seed_nu)
        shifted_nu[i] = nu_i + 1
        scaled_a = _poly_scale(a_polys[i], Fraction(-nu_i), ram)
        add_poly_at_shift(scaled_a, tuple(shifted_nu))

    return terms


def _check_baikov_syzygy(claim, witness, ram: RamProgress):
    _req(set(claim) == {'kind', 'params', 'z_vars', 'B'}, 'IBP_SYZ_CLAIM_FIELDS')
    params = _parse_var_names(claim['params'], 'IBP_PARAMS')
    z_vars = _parse_var_names(claim['z_vars'], 'IBP_Z_VARS')
    _req(len(z_vars) >= 1 and not (set(params) & set(z_vars)), 'IBP_VAR_DISJOINT')
    nparams, nz = len(params), len(z_vars)
    B = _parse_poly(claim['B'], nparams + nz, ram)
    _req(bool(B), 'IBP_ZERO_BAIKOV_POLY')
    _verify_syzygy(B, nparams, nz, witness, ram)
    return {
        'verified_kind': 'baikov_syzygy',
        'params': params,
        'z_vars': z_vars,
        'imported_axioms': [],
        'evidence_grade': 'C',
        'scope': 'EXACT_BAIKOV_D_MODULE_SYZYGY_IDENTITY',
    }


def _check_ibp_reduction(claim, witness, ram: RamProgress):
    _req(
        set(claim) == {'kind', 'params', 'z_vars', 'B', 'gamma', 'target_index', 'masters', 'coefficients'},
        'IBP_RED_CLAIM_FIELDS',
    )
    _req(
        set(witness) == {'syzygies', 'relations', 'symmetries'},
        'IBP_RED_WITNESS_FIELDS',
    )
    params = _parse_var_names(claim['params'], 'IBP_PARAMS')
    z_vars = _parse_var_names(claim['z_vars'], 'IBP_Z_VARS')
    _req(len(z_vars) >= 1 and len(params) >= 1 and 'D' in params and not (set(params) & set(z_vars)),
         'IBP_PARAMS_MUST_CONTAIN_D')
    nparams, nz = len(params), len(z_vars)
    ntot = nparams + nz
    d_idx = params.index('D')

    B = _parse_poly(claim['B'], ntot, ram)
    _req(bool(B), 'IBP_ZERO_BAIKOV_POLY')

    # Parse gamma = gamma_const + gamma_D * D as a polynomial in Q[params, z]
    g_raw = claim['gamma']
    _req(type(g_raw) is dict and set(g_raw) == {'const', 'D_coeff'}, 'IBP_GAMMA_FIELDS')
    g_const = _rat(g_raw['const'])
    g_d = _rat(g_raw['D_coeff'])
    gamma_poly = {}
    if g_const != 0:
        gamma_poly[(0,) * ntot] = g_const
    if g_d != 0:
        e_d = [0] * ntot
        e_d[d_idx] = 1
        gamma_poly[tuple(e_d)] = g_d

    # Parse target_index, masters, coefficients
    def parse_nu(raw, code):
        _req(type(raw) is list and len(raw) == nz and all(type(x) is int for x in raw), code)
        return tuple(raw)

    target_nu = parse_nu(claim['target_index'], 'IBP_TARGET_INDEX')
    masters_raw = claim['masters']
    coeffs_raw = claim['coefficients']
    _req(
        type(masters_raw) is list
        and type(coeffs_raw) is list
        and len(masters_raw) == len(coeffs_raw),
        'IBP_MASTERS_COEFFS_LEN',
    )
    masters = [parse_nu(m, 'IBP_MASTER_INDEX') for m in masters_raw]
    coeffs = [_parse_ratfunc(c, nparams, ram) for c in coeffs_raw]

    # 1. Independently verify EVERY syzygy in witness
    syz_list_raw = witness['syzygies']
    _req(type(syz_list_raw) is list and len(syz_list_raw) >= 1, 'IBP_NO_SYZYGIES')
    verified_syz = [_verify_syzygy(B, nparams, nz, s, ram) for s in syz_list_raw]

    # 2. Build LHS = I(target_nu) - sum_k c_k * I(master_k)
    one_rf = ({(0,) * nparams: Fraction(1)}, {(0,) * nparams: Fraction(1)})
    residual = {target_nu: one_rf}
    for m_nu, c_rf in zip(masters, coeffs):
        neg_c = _rf_neg(c_rf, ram)
        if m_nu in residual:
            residual[m_nu] = _rf_add(residual[m_nu], neg_c, ram)
        else:
            residual[m_nu] = neg_c

    # 3. Subtract sum_r lambda_r * Rel_r (each Rel_r independently expanded from verified syzygy!)
    rels_raw = witness['relations']
    _req(type(rels_raw) is list and len(rels_raw) >= 1, 'IBP_NO_RELATIONS')
    for rel in rels_raw:
        ram.tick()
        _req(type(rel) is dict and set(rel) == {'syzygy_index', 'seed_nu', 'multiplier'}, 'IBP_REL_FIELDS')
        sidx = rel['syzygy_index']
        _req(type(sidx) is int and 0 <= sidx < len(verified_syz), 'IBP_REL_SYZ_INDEX')
        seed_nu = parse_nu(rel['seed_nu'], 'IBP_REL_SEED_NU')
        lam_rf = _parse_ratfunc(rel['multiplier'], nparams, ram)
        if _rf_is_zero(lam_rf):
            continue
        a_polys, b_poly = verified_syz[sidx]
        expanded = _expand_ibp_relation(a_polys, b_poly, gamma_poly, seed_nu, nparams, nz, ram)
        for idx, coeff_p in expanded.items():
            term_rf = _rf_neg(_rf_mul_poly(lam_rf, coeff_p, ram), ram)
            if idx in residual:
                residual[idx] = _rf_add(residual[idx], term_rf, ram)
            else:
                residual[idx] = term_rf

    # 4. Subtract any checked permutation symmetry relations:
    #    Each entry: {'perm': [p_0..p_{nz-1}], 'nu': [...], 'multiplier': ratfunc}
    #    Checker verifies perm is a bijection and B(pi(z)) == B(z) identically!
    syms_raw = witness['symmetries']
    _req(type(syms_raw) is list, 'IBP_SYMMETRIES_LIST')
    verified_perms = set()
    for sym in syms_raw:
        ram.tick()
        _req(type(sym) is dict and set(sym) == {'perm', 'nu', 'multiplier'}, 'IBP_SYM_FIELDS')
        perm = sym['perm']
        _req(
            type(perm) is list
            and len(perm) == nz
            and sorted(perm) == list(range(nz)),
            'IBP_SYM_INVALID_PERM',
        )
        ptup = tuple(perm)
        if ptup not in verified_perms:
            B_perm = _poly_permute_z(B, nparams, ptup, ram)
            _req(B_perm == B, 'IBP_SYM_BAIKOV_NOT_INVARIANT')
            verified_perms.add(ptup)
        nu = parse_nu(sym['nu'], 'IBP_SYM_NU')
        nu_perm = tuple(nu[ptup[i]] for i in range(nz))
        mu_rf = _parse_ratfunc(sym['multiplier'], nparams, ram)
        if _rf_is_zero(mu_rf):
            continue
        # Subtract mu * (I(nu) - I(nu_perm))
        residual[nu] = _rf_add(residual[nu], _rf_neg(mu_rf, ram), ram) if nu in residual else _rf_neg(mu_rf, ram)
        residual[nu_perm] = _rf_add(residual[nu_perm], mu_rf, ram) if nu_perm in residual else mu_rf

    # 5. Verify residual == 0 for EVERY integral index!
    for idx, rf in residual.items():
        _req(_rf_is_zero(rf), f'IBP_REDUCTION_RESIDUAL_NONZERO:{list(idx)}')

    return {
        'verified_kind': 'ibp_reduction',
        'params': params,
        'z_vars': z_vars,
        'target_index': list(target_nu),
        'master_count': len(masters),
        'syzygies_verified': len(verified_syz),
        'relations_verified': len(rels_raw),
        'symmetries_verified': len(syms_raw),
        'imported_axioms': ['DIMREG_TOTAL_DERIVATIVE_AND_BAIKOV_BOUNDARY_VANISH'],
        'imported_axioms_grade': 'I',
        'algebraic_identity_grade': 'C',
        'scope': 'EXACT_SYMBOLIC_BAIKOV_LAPORTA_IBP_REDUCTION_OVER_Q_PARAMS',
    }


def verify(cert):
    """Fail-closed independent verifier for MATH_ENGINE_LAPORTA_BAIKOV_CERT_V1."""
    try:
        require_ram()
        ram = RamProgress()
        _req(
            type(cert) is dict
            and set(cert) == {'schema', 'claim', 'witness', 'checker_source_sha256', 'sha256'},
            'IBP_CERT_FIELDS',
        )
        _req(cert['schema'] == CERT, 'IBP_CERT_SCHEMA')
        actual_checker_sha = sha256(Path(__file__).read_bytes()).hexdigest()
        _req(cert['checker_source_sha256'] == actual_checker_sha, 'IBP_CHECKER_STALE')
        expected_sha = _digest({k: v for k, v in cert.items() if k != 'sha256'})
        _req(cert['sha256'] == expected_sha, 'IBP_CERT_DIGEST_MISMATCH')

        claim = cert['claim']
        witness = cert['witness']
        _req(type(claim) is dict and type(witness) is dict, 'IBP_CLAIM_WITNESS_DICT')
        kind = claim.get('kind')
        if kind == 'baikov_syzygy':
            meta = _check_baikov_syzygy(claim, witness, ram)
        elif kind == 'ibp_reduction':
            meta = _check_ibp_reduction(claim, witness, ram)
        else:
            raise IbpCheckerError('IBP_UNKNOWN_CERT_KIND')

        return {
            'schema': REPLAY,
            'disposition': 'CERTIFIED_LAPORTA_BAIKOV_REPLAYED',
            'mathematical_disposition': 'PROVED',
            'certificate_sha256': cert['sha256'],
            'checker_source_sha256': actual_checker_sha,
            'solver_shared_logic': False,
            'zero_floats': True,
            **meta,
        }
    except (IbpCheckerError, ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {
            'schema': REPLAY,
            'disposition': 'REJECTED_INVALID_LAPORTA_BAIKOV_CERTIFICATE',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err),
            'no_mathematical_conclusion': True,
        }
