"""ME-F06: bounded failure-driven proof-method synthesis over Z[n].

The failed F05 coefficientwise divisibility test motivates a strictly stronger
integer-valued-polynomial criterion. For a polynomial Q of degree d, Newton's
identity Q(n) = sum(j=0..d) Delta^j Q(0) * binom(n,j) is checked by exact
coefficient reconstruction, never by numerical sampling. Every binom(n,j) is
integer for n>=0; thus all integer-valued forward differences divisible by m
prove Q(n)=0 (mod m) universally. Source-qualified methods are replayed at
EVERY use; they are not arbitrary theorems, source edits, or shared-ledger writes.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_transformations import (REQUEST as F05_REQUEST, solve as f05_solve,
                                  poly, add, mult, affine_substitute,
                                  encoded)
from math_proof_dag import canonical, digest, exact, require, frac, pair

REQUEST = 'MATH_ENGINE_METHOD_SYNTHESIS_REQUEST_V1'
CERTIFICATE = 'MATH_ENGINE_METHOD_SYNTHESIS_CERT_V1'
RESULT = 'MATH_ENGINE_METHOD_SYNTHESIS_RESULT_V1'
METHOD_CATALOG = 'MATH_ENGINE_F06_METHOD_SCHEMAS_V1'
METHOD_ID = 'NEWTON_FINITE_DIFFERENCE_MODULAR_DESCENT'
MAX_DEGREE = 12
MAX_BYTES = 50000
MAX_STEP = 100000
MAX_MODULUS = 1000000


def _source_hash():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def _catalog_path():
    return Path(__file__).resolve().parent / 'knowledge' / 'MATH_ENGINE_F06_METHOD_SCHEMAS_V1.json'


def read_admitted_method():
    path = _catalog_path()
    require(path.is_file() and path.stat().st_size < 16000, 'F06_NO_ADMITTED_METHOD')
    record = json.loads(path.read_text(encoding='utf-8'))
    exact(record, {'schema','id','N','R','H','checker_sha256','origin_failure',
                   'epistemic_scope','admission_sha256'}, 'F06_CATALOG_SHAPE')
    require(record['schema']==METHOD_CATALOG and record['id']==METHOD_ID,
            'F06_METHOD_NOT_REGISTERED')
    require(record['checker_sha256']==_source_hash(), 'F06_METHOD_CHECKER_STALE')
    require(record['admission_sha256']==digest({k:v for k,v in record.items()
                                               if k!='admission_sha256'}),
            'F06_METHOD_RECORD_CORRUPT')
    require(record['N']=='F05_COEFFICIENTWISE_MODULAR_INVARIANCE_NOT_PROVED' and
            record['R']=='INTEGER_COEFFICIENT_POLYNOMIAL_ON_NATURAL_NUMBERS' and
            record['H']=='EXACT_NEWTON_FORWARD_DIFFERENCES_WITH_BINOMIAL_BASIS_RECONSTRUCTION' and
            record['epistemic_scope']=='CHECKED_REUSABLE_TACTIC_NOT_UNRESTRICTED_THEOREM',
            'F06_METHOD_MEANING_INVALID')
    # A published method must retain an actual checked source failure and a
    # sound source-domain repair, not just a catalog title and matching digest.
    origin=record['origin_failure']
    exact(origin,{'polynomial','step','modulus','f05_result','failed_sufficient_test'},
          'F06_ORIGIN_SHAPE')
    p=poly(origin['polynomial'])
    k,m=origin['step'],origin['modulus']
    require(type(k) is int and k>0 and type(m) is int and m>1 and
            all(v.denominator==1 for v in p), 'F06_ORIGIN_DOMAIN')
    original=f05_solve(None,{'schema':F05_REQUEST,
            'nodes':[{'id':'descent','kind':'descent','step':k,'modulus':m,
                      'invariant_coefficients':encoded(p)}],
            'root':'descent','budget':64})
    require(original['mathematical_disposition']==origin['f05_result']=='UNRESOLVED' and
            original['reason']==record['N'] and
            origin['failed_sufficient_test']=='coefficientwise',
            'F06_ORIGINAL_FAILURE_NOT_REPLAYED')
    q=add(affine_substitute(p,Fraction(1),Fraction(k)),[-v for v in p])
    col=_difference_column([_values_at_nonnegative(q,n) for n in range(len(q))])
    require(_reconstruct(col)==q and all(v%m==0 for v in col),
            'F06_ORIGIN_METHOD_NOT_CHECKED')
    return record


def _request(req):
    exact(req, {'schema','polynomial','step','modulus','budget'}, 'F06_REQUEST_FIELDS')
    require(req['schema']==REQUEST, 'F06_REQUEST_SCHEMA')
    require(type(req['step']) is int and 1<=req['step']<=MAX_STEP,
            'F06_INVALID_POSITIVE_DESCENT_STEP')
    require(type(req['modulus']) is int and 2<=req['modulus']<=MAX_MODULUS,
            'F06_INVALID_MODULUS')
    require(type(req['budget']) is int and 1<=req['budget']<=100000,
            'F06_INVALID_BUDGET')
    require(len(canonical(req).encode('utf-8')) <= MAX_BYTES,
            'F06_REQUEST_RESOURCE')
    coeff = poly(req['polynomial'])
    require(all(v.denominator==1 for v in coeff), 'F06_EXPECTED_INTEGER_POLYNOMIAL')
    require(all(abs(v.numerator).bit_length() <= 256 for v in coeff),
            'F06_INTEGER_COEFFICIENT_BOUND')
    return coeff


def _values_at_nonnegative(poly_coeff, n):
    out = 0
    for c in reversed(poly_coeff):
        out = out*n + c
    require(out.denominator==1, 'F06_NONINTEGER_EVALUATION')
    return out.numerator


def _binomial_polynomial(j):
    result=[Fraction(1)]
    factorial=1
    for t in range(j):
        result=mult(result,[Fraction(-t),Fraction(1)])
        factorial*=t+1
    return [x/factorial for x in result]


def _difference_column(values):
    layer=values[:]
    col=[]
    while layer:
        col.append(layer[0])
        layer=[layer[i+1]-layer[i] for i in range(len(layer)-1)]
    return col


def _reconstruct(col):
    reconstruction=[Fraction(0)]
    for j,c in enumerate(col):
        reconstruction=add(reconstruction,[Fraction(c)*v for v in _binomial_polynomial(j)])
    return poly(encoded(reconstruction))


def _evaluate(req, stored_failure=None):
    p=_request(req)
    k,m=req['step'],req['modulus']
    # The older F05 checker is not modified. Capture its exact failure status.
    old={'schema':F05_REQUEST,'nodes':[{'id':'descent','kind':'descent',
            'step':k,'modulus':m,'invariant_coefficients':encoded(p)}],
            'root':'descent','budget':req['budget']}
    observed=f05_solve(None,old)
    if stored_failure is not None:
        require(stored_failure==observed,'F06_FAILURE_RECEIPT_CHANGED')
    if observed['mathematical_disposition']=='PROVED':
        return {'mathematical_disposition':'ALREADY_PROVED_BY_F05',
                'source_f05_disposition':observed,'no_new_method_needed':True},None
    require(observed['reason']=='F05_COEFFICIENTWISE_MODULAR_INVARIANCE_NOT_PROVED',
            'F06_NOT_A_RECOGNIZED_FAILURE')
    # Q(r)=P(r+k)-P(r), for r in N. Universal periodicity is exactly Q(r)=0 mod m.
    q=add(affine_substitute(p,Fraction(1),Fraction(k)),[-v for v in p])
    d=len(q)-1
    require(req['budget'] >= d+1,'F06_RESOURCE_DEFERRED_REQUIRES_DEGREE_PLUS_ONE')
    vals=[_values_at_nonnegative(q,n) for n in range(d+1)]
    col=_difference_column(vals)
    reconstruction=_reconstruct(col)
    require(reconstruction==q,'F06_NEWTON_POLYNOMIAL_IDENTITY_FAILED')
    # A failing value within d+1 points is an ACTUAL counterexample to the
    # proposed universal periodicity, unlike failure of F05's sufficient test.
    violating=next((r for r,v in enumerate(vals) if v%m),None)
    evidence={'old_f05_failure':observed,'difference_polynomial':encoded(q),
              'newton_coefficients':col,
              'newton_reconstructed_coefficients':encoded(reconstruction),
              'degree':d,'method_id':METHOD_ID,'method_rule':'Q(r)=SUM(DELTA^jQ(0)*BINOM(r,j))',
              'domain':'ALL_NATURAL_R_GE_0','source_polynomial':encoded(p),
              'step':k,'modulus':m}
    if violating is not None:
        n=violating+k
        return {'mathematical_disposition':'REFUTED', 'exact_claim':
                'FOR_ALL_N_GE_STEP_P(N)_CONGRUENT_P(N_MINUS_STEP)_MOD_MODULUS',
                'proof_scope':'SINGLE_EXPLICIT_INTEGER_COUNTEREXAMPLE_TO_UNIVERSAL_CONGRUENCE',
                'counterexample':{'n':n,'preceding_n':violating,
                'P_n':_values_at_nonnegative(p,n),
                'P_preceding_n':_values_at_nonnegative(p,violating),
                'difference_modulus':vals[violating]%m},
                'method_discovery':'FAILURE_PROVED_TO_BE_REAL_NOT_MISSING_METHOD',
                'proof_evidence':evidence,'source_f05_disposition':observed},observed
    method=read_admitted_method()
    require(all(c%m==0 for c in col), 'F06_FORWARD_DIFFERENCE_MODULAR_GAP')
    result={'mathematical_disposition':'PROVED',
            'exact_claim':'FOR_ALL_N_GE_0_P(N)_CONGRUENT_P(N_MOD_STEP)_MOD_MODULUS',
            'method_discovery':'F05_SUFFICIENT_CRITERION_FAILED; NEWTON_METHOD_SUCCESSFULLY_SYNTHESIZED_AND_REPLAYED',
            'method_id':METHOD_ID,'admitted_method_sha256':method['admission_sha256'],
            'proof_evidence':evidence,
            'proof_scope':'ALL_NATURAL_N_INTEGER_POLYNOMIAL_AND_POSITIVE_FIXED_STEP_AND_MODULUS',
            'assumptions':['POLYNOMIAL_HAS_INTEGER_COEFFICIENTS','STEP_POSITIVE_INTEGER',
                           'MODULUS_GREATER_THAN_ONE','BINOMIAL_N_J_INTEGER_FOR_N_GE_0'],
            'unresolved_obligations':[], 'not_unrestricted_conjecture_proof':True}
    return result,observed


def solve(engine, req):
    try:
        result,old=_evaluate(req)
        if old is None:
            return {'schema':RESULT,**result,'proof_authority':{'replay_accepted':False},
                    'no_universal_proof_claim':result['mathematical_disposition']!='PROVED'}
        cert={'schema':CERTIFICATE,'request':req,'original_failure':old,
              'result_sha256':digest(result),'checker_source_sha256':_source_hash()}
        cert['sha256']=digest(cert)
        replay=verify(engine,cert)
        require(replay['disposition']=='CERTIFIED_METHOD_SYNTHESIS_REPLAYED',
                'F06_INTERNAL_CERT_REPLAY_FAILED')
        return {'schema':RESULT,**result,'certificate':cert,
                'proof_authority':{'replay_accepted':True,'independent_replay':replay}}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as e:
        msg=str(e)
        return {'schema':RESULT,'mathematical_disposition':
                'RESOURCE_DEFERRED' if msg=='F06_RESOURCE_DEFERRED_REQUIRES_DEGREE_PLUS_ONE'
                else 'INVALID_INPUT' if msg.startswith(('F06_REQUEST','F06_INVALID','F06_EXPECTED','F06_INTEGER','F05_'))
                else 'UNRESOLVED', 'reason':msg[:180],
                'proof_authority':{'replay_accepted':False},'no_mathematical_conclusion':True}


def verify(engine, cert):
    try:
        exact(cert,{'schema','request','original_failure','result_sha256',
                    'checker_source_sha256','sha256'},'F06_CERT_FIELDS')
        require(cert['schema']==CERTIFICATE and
                cert['sha256']==digest({k:v for k,v in cert.items() if k!='sha256'}),
                'F06_CERT_DIGEST')
        require(cert['checker_source_sha256']==_source_hash(),'F06_CERT_CHECKER_STALE')
        result,old=_evaluate(cert['request'],cert['original_failure'])
        require(old is not None and result['mathematical_disposition'] in ('PROVED','REFUTED') and
                digest(result)==cert['result_sha256'],'F06_CERT_RESULT_UNTRUSTED')
        return {'schema':'MATH_ENGINE_METHOD_SYNTHESIS_CHECK_V1',
                'disposition':'CERTIFIED_METHOD_SYNTHESIS_REPLAYED',
                'certificate_sha256':cert['sha256'],'result_sha256':digest(result),
                'scope':result['proof_scope']}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as e:
        return {'schema':'MATH_ENGINE_METHOD_SYNTHESIS_CHECK_V1',
                'disposition':'FAIL_CLOSED','reason':str(e)[:180],
                'no_mathematical_conclusion':True}
