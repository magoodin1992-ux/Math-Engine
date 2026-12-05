"""Exact, finite certificate calculus for banana-family original momentum IBPs.

Scope: formal-D polynomial-weighted total divergences only.  This checks
membership in the original-source relation span; it DOES NOT decide that
these rows span the complete integral quotient, or certify physical periods.

No evaluated integrals, external CAS, automated runner, or external archive.
"""
from __future__ import annotations
from fractions import Fraction
import hashlib
import json

TASK = 'MATH_ENGINE_WEIGHTED_IBP_TASK_V1'
CERT = 'MATH_ENGINE_WEIGHTED_IBP_CERT_V1'
MAX_FLUX = 12
MAX_POLY = 96
MAX_DEGREE = 9
MAX_OUTPUT = 12000

class IBPError(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise IBPError(reason)


def canonical_json(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False)


def sha(obj):
    return hashlib.sha256(canonical_json(obj).encode('utf-8')).hexdigest()


def fraction(obj):
    require(type(obj) is list and len(obj) == 2 and
            all(type(v) is int and abs(v).bit_length() <= 512 for v in obj) and
            obj[1] != 0, 'IBP_INVALID_EXACT_RATIONAL')
    return Fraction(*obj)


def pair(raw, n):
    require(type(raw) is list and len(raw) == 2 and
            all(type(v) is int and 0 <= v < n for v in raw), 'IBP_INVALID_Z_PAIR')
    return tuple(sorted(raw))


def parse(task):
    expected_keys={'schema','action','edge_count','flux'}
    require(type(task) is dict and set(task) in (expected_keys,expected_keys|{'zero_masses'}),
            'IBP_TASK_SHAPE')
    require(task['schema'] == TASK and task['action'] == 'derive', 'IBP_TASK_SCHEMA')
    n = task['edge_count']
    require(type(n) is int and 3 <= n <= 7, 'IBP_EDGE_COUNT_LIMIT')
    zeros=task.get('zero_masses',[])
    require(type(zeros) is list and
            all(type(v) is int and 0<=v<n for v in zeros) and
            len(zeros)==len(set(zeros)),
            'IBP_ZERO_MASS_SPECIALIZATION')
    flux = task['flux']
    require(type(flux) is list and 1 <= len(flux) <= MAX_FLUX, 'IBP_FLUX_LIMIT')
    parsed = []
    for entry in flux:
        require(type(entry) is dict and set(entry) ==
                {'loop','vector','indices','numerator'}, 'IBP_FLUX_SHAPE')
        i, t, a = entry['loop'], entry['vector'], entry['indices']
        require(type(i) is int and 1 <= i < n and type(t) is int and 0 <= t < n,
                'IBP_LOOP_OR_VECTOR')
        require(type(a) is list and len(a) == n and
                all(type(v) is int and -12 <= v <= 12 for v in a),
                'IBP_INDICES_LIMIT')
        poly = entry['numerator']
        require(type(poly) is list and 1 <= len(poly) <= MAX_POLY,
                'IBP_NUMERATOR_SIZE')
        parsed_poly = []
        for mon in poly:
            require(type(mon) is dict and set(mon) == {'coefficient','pairs'},
                    'IBP_MONOMIAL_SHAPE')
            c = fraction(mon['coefficient'])
            z = mon['pairs']
            require(type(z) is list and len(z) <= MAX_DEGREE, 'IBP_DEGREE_LIMIT')
            parsed_poly.append((c, tuple(sorted(pair(x,n) for x in z))))
        parsed.append((i,t,tuple(a),parsed_poly))
    return n,parsed,tuple(sorted(zeros))


def c_i(i,r):
    return (1 if i == r else 0) - (1 if r == 0 else 0)


def add_term(out, a, pairs, params, c, n):
    """Normal-order all diagonal Z_rr = P_r-mu_r (not an integral identity)."""
    if not c: return
    diag = next((j for j, z in enumerate(pairs) if z[0] == z[1]), None)
    if diag is not None:
        r = pairs[diag][0]
        remainder = pairs[:diag] + pairs[diag+1:]
        b = list(a); b[r] -= 1
        add_term(out, tuple(b), remainder, params, c, n)
        add_term(out, a, remainder, tuple(sorted(params + (f'mu{r}',))), -c, n)
        return
    key = (a, tuple(sorted(pairs)), params)
    out[key] = out.get(key, Fraction(0)) + c
    if not out[key]: del out[key]
    require(len(out) <= MAX_OUTPUT, 'IBP_OUTPUT_LIMIT')


def derive_terms(n, flux):
    out = {}
    for i,t,a,polynomial in flux:
        ct = c_i(i,t)
        for q,z in polynomial:
            if ct:
                add_term(out,a,z,('D',), q*ct,n)
            for j,(u,v) in enumerate(z):
                tail = z[:j]+z[j+1:]
                cu,cv = c_i(i,u),c_i(i,v)
                if cu:
                    add_term(out,a,tail+(tuple(sorted((t,v))),),(),q*cu,n)
                if cv:
                    add_term(out,a,tail+(tuple(sorted((t,u))),),(),q*cv,n)
            for r,ar in enumerate(a):
                cr=c_i(i,r)
                if not cr or not ar:continue
                b=list(a);b[r]+=1
                add_term(out,tuple(b),z+(tuple(sorted((t,r))),),(),q*(-2*ar*cr),n)
    return out


def specialize_zero_masses(terms, zeros):
    """Evaluate the formal parameter polynomial under mu_r=0 exactly."""
    forbidden={f'mu{r}' for r in zeros}
    return {key:c for key,c in terms.items() if forbidden.isdisjoint(key[2])}


def serialize(terms):
    rows=[]
    for (a,z,params),c in sorted(terms.items()):
        rows.append({'indices':list(a),'pairs':[list(p) for p in z],
                     'parameters':list(params),
                     'coefficient':[c.numerator,c.denominator]})
    return rows


def validate_rows(rows,n):
    require(type(rows) is list and len(rows) <= MAX_OUTPUT, 'IBP_ROWS_LIMIT')
    out={}
    for row in rows:
        require(type(row) is dict and set(row)==
                {'indices','pairs','parameters','coefficient'}, 'IBP_ROW_SHAPE')
        a,z,params=row['indices'],row['pairs'],row['parameters']
        require(type(a) is list and len(a)==n and all(type(v) is int for v in a),
                'IBP_ROW_INDICES')
        require(type(z) is list and len(z)<= MAX_DEGREE+1,'IBP_ROW_POLY_DEGREE')
        pz=tuple(sorted(pair(p,n) for p in z))
        require(all(u!=v for u,v in pz),'IBP_DIAGONAL_NOT_NORMALIZED')
        require(type(params) is list and len(params)<= MAX_DEGREE+1 and
                all(type(p) is str and p in (['D']+[f'mu{x}' for x in range(n)])
                    for p in params),'IBP_ROW_PARAMETER')
        coefficient=fraction(row['coefficient'])
        key=(tuple(a),pz,tuple(sorted(params)))
        require(key not in out,'IBP_DUPLICATE_CANONICAL_ROW')
        require(coefficient!=0,'IBP_ZERO_ROW')
        out[key]=coefficient
    require(serialize(out)==rows,'IBP_ROWS_NOT_CANONICAL')
    return out


def operate(task):
    try:
        n,flux,zeros=parse(task)
        rows=serialize(specialize_zero_masses(derive_terms(n,flux),zeros))
        cert={'schema':CERT,'source_task':task,'relation':rows,
              'scope':'FORMAL_D_ORIGINAL_POLYNOMIAL_WEIGHTED_TOTAL_DIVERGENCE',
              'meaning':'Sum of listed integral terms is zero modulo the original IBP source span; no completeness or physical-period assertion.'}
        cert['sha256']=sha(cert)
        return {'disposition':'CERTIFIED_SOURCE_RELATION','certificate':cert,
                'terms':len(rows),'proof_authority':'EXACT_SYMBOLIC_PRODUCT_RULE'}
    except (IBPError,OverflowError) as e:
        return {'disposition':'FAIL_CLOSED','reason':str(e),
                'no_mathematical_conclusion':True}


def replay(cert):
    try:
        require(type(cert) is dict and set(cert)==
                {'schema','source_task','relation','scope','meaning','sha256'},
                'IBP_CERT_SHAPE')
        require(cert['schema']==CERT and cert['scope']==
                'FORMAL_D_ORIGINAL_POLYNOMIAL_WEIGHTED_TOTAL_DIVERGENCE',
                'IBP_CERT_SCHEMA')
        require(type(cert['meaning']) is str and cert['meaning']==
                'Sum of listed integral terms is zero modulo the original IBP source span; no completeness or physical-period assertion.',
                'IBP_CERT_SCOPE_TAMPER')
        require(sha({k:v for k,v in cert.items() if k!='sha256'}) == cert['sha256'],
                'IBP_CERT_DIGEST_MISMATCH')
        n,flux,zeros=parse(cert['source_task'])
        witness=validate_rows(cert['relation'],n)
        actual=specialize_zero_masses(derive_terms(n,flux),zeros)
        require(witness==actual,'IBP_CERT_SOURCE_MISMATCH')
        return {'disposition':'CERTIFIED_SOURCE_RELATION_REPLAYED',
                'sha256':cert['sha256'],'terms':len(witness),
                'proof_authority':'DIRECT_ORIGINAL_FLUX_EXPANSION'}
    except (IBPError,OverflowError,KeyError,TypeError) as e:
        return {'disposition':'REJECTED_INVALID_IBP_CERTIFICATE',
                'reason':str(e),'no_mathematical_conclusion':True}
