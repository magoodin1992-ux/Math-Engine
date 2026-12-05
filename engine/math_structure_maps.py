"""ME-F08: exact, checked maps between bounded polynomial structures.

The discovery algorithm uses leading coefficients to exhaust all rational
invertible affine maps Q(t)=P(a*t+b) for nonconstant Q-polynomials. A second
edge checks reduction Z[t] -> (Z/mZ)[t] without claiming injectivity. Native
sign transport is delegated to the unchanged F05 checker and replayed again.
No samples, floating point, external theorem prover, or shared-journal write.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path

from math_proof_dag import canonical, digest, exact, frac, pair, require
from math_transformations import (poly, encoded, add, mult, affine_substitute,
                                  REQUEST as F05_REQUEST, solve as f05_solve,
                                  verify as f05_verify)

REQUEST = 'MATH_ENGINE_STRUCTURE_MAP_REQUEST_V1'
CERTIFICATE = 'MATH_ENGINE_STRUCTURE_MAP_CERT_V1'
RESULT = 'MATH_ENGINE_STRUCTURE_MAP_RESULT_V1'
CHECK = 'MATH_ENGINE_STRUCTURE_MAP_CHECK_V1'
MAX_DEGREE = 12
MAX_BYTES = 60000


def source_sha():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def bounded_poly(values, integer=False):
    p = poly(values)
    require(all(abs(c.numerator).bit_length() <= 128 and
                c.denominator.bit_length() <= 128 for c in p), 'F08_COEFFICIENT_LIMIT')
    if integer:
        require(all(c.denominator == 1 for c in p), 'F08_INTEGER_POLYNOMIAL_REQUIRED')
    return p


def validate(req):
    require(type(req) is dict and len(canonical(req).encode('utf-8')) <= MAX_BYTES,
            'F08_REQUEST_BYTE_BOUND')
    kind = req.get('kind')
    expected = {'schema','kind','source','target','budget'}
    if kind == 'discover_symmetry':
        expected = {'schema','kind','source','budget'}
    elif kind == 'modular_quotient':
        expected = {'schema','kind','source','target','modulus','budget'}
    elif kind == 'discover_sign_transport':
        expected = {'schema','kind','source','target','interval','op','budget'}
    elif kind != 'discover_affine_equivalence':
        raise ValueError('F08_UNKNOWN_OPERATION')
    exact(req,expected,'F08_REQUEST_FIELDS')
    require(req['schema']==REQUEST,'F08_REQUEST_SCHEMA')
    require(type(req['budget']) is int and 1<=req['budget']<=10000,'F08_BUDGET')
    bounded_poly(req['source'],kind=='modular_quotient')
    if 'target' in req:
        bounded_poly(req['target'],kind=='modular_quotient')
    if kind == 'modular_quotient':
        require(type(req['modulus']) is int and 2<=req['modulus']<=1000000,
                'F08_MODULUS')
    if kind == 'discover_sign_transport':
        require(type(req['interval']) is list and len(req['interval'])==2 and
                frac(req['interval'][0])<=frac(req['interval'][1]),'F08_INTERVAL')
        require(req['op'] in ('>','>='),'F08_SIGN_OPERATOR')


def perfect_nth_nonnegative(x,n):
    require(type(x) is int and x>=0 and 1<=n<=MAX_DEGREE,'F08_NTH_ROOT_ARGS')
    low, high = 0, max(1, 1 << ((x.bit_length()+n-1)//n))
    while low <= high:
        mid=(low+high)//2
        power=mid**n
        if power == x:
            return mid
        if power < x:
            low=mid+1
        else:
            high=mid-1
    return None


def rational_nth_roots(q,n):
    require(q != 0,'F08_ZERO_LEADING_RATIO')
    if q < 0 and n%2==0:
        return []
    numerator = perfect_nth_nonnegative(abs(q.numerator),n)
    denominator = perfect_nth_nonnegative(q.denominator,n)
    if numerator is None or denominator is None:
        return []
    positive = Fraction(numerator,denominator)
    if q < 0:
        return [-positive]
    return [positive,-positive] if n%2==0 else [positive]


def discover(source,target):
    p,q = bounded_poly(source),bounded_poly(target)
    if len(p)==1 or len(q)==1:
        return None, 'CONSTANT_POLYNOMIAL_OR_DEGREE_MISMATCH'
    if len(p)!=len(q):
        return None, 'DEGREE_INVARIANT_PRECLUDES_INVERTIBLE_AFFINE_MAP'
    d=len(p)-1
    roots=rational_nth_roots(q[-1]/p[-1],d)
    for a in roots:
        b=(q[d-1]/a**(d-1)-p[d-1])/(d*p[-1])
        if affine_substitute(p,a,b)!=q:
            continue
        require(affine_substitute(q,1/a,-b/a)==p,
                'F08_INVERSE_IDENTITY_FAILED')
        return {'slope':pair(a),'shift':pair(b),
                'inverse_slope':pair(1/a),'inverse_shift':pair(-b/a),
                'source_coefficients':encoded(p),'target_coefficients':encoded(q),
                'forward_identity':'Q(t)=P(a*t+b) for every real or rational t',
                'inverse_identity':'P(s)=Q((s-b)/a) for every real or rational s',
                'mapping':'INVERTIBLE_Q_AFFINE_AUTOMORPHISM_OF_Q[T]',
                'proof':'EXACT_FORWARD_AND_INVERSE_COEFFICIENT_IDENTITIES'}, None
    return None, ('LEADING_RATIO_NOT_RATIONAL_DEGREE_ROOT' if not roots else
                  'EXHAUSTIVE_RATIONAL_AFFINE_CANDIDATES_FAIL_EXACT_IDENTITY')


def evaluate(engine,req,native_certificate=None):
    validate(req)
    kind=req['kind']
    if kind in ('discover_affine_equivalence','discover_sign_transport'):
        mapping,obstruction=discover(req['source'],req['target'])
        if mapping is None:
            return {'mathematical_disposition':'UNRESOLVED',
                    'reason':'NO_INVERTIBLE_RATIONAL_AFFINE_EQUIVALENCE',
                    'exact_obstruction':obstruction,
                    'scope':'ONLY_NONZERO_RATIONAL_AFFINE_POLYNOMIAL_SUBSTITUTION',
                    'no_general_nonisomorphism_claim':True},None
        if kind=='discover_affine_equivalence':
            return {'mathematical_disposition':'PROVED','map':mapping,
                    'scope':'EXACT_FORWARD_AND_INVERSE_AFFINE_POLYNOMIAL_IDENTITIES_OVER_Q_AND_R',
                    'unresolved_obligations':[]},None
        # F05 derives P(s)>0 on the image of the interval only after native
        # real-polynomial sign certification of the mapped target Q(t).
        a,b=map(frac,(mapping['slope'],mapping['shift']))
        f05={'schema':F05_REQUEST,'nodes':[
            {'id':'P','kind':'polynomial','coefficients':encoded(bounded_poly(req['source']))},
            {'id':'map','kind':'substitution','source':'P','slope':pair(a),'shift':pair(b)},
            {'id':'positive','kind':'native_sign','source':'map','interval':req['interval'],
             'op':req['op']},
            {'id':'back','kind':'sign_pullback','substitution':'map','sign':'positive'}],
            'root':'back','budget':req['budget']}
        if native_certificate is None:
            nested=f05_solve(engine,f05)
            native_certificate=nested.get('certificate')
        else:
            nested={'mathematical_disposition':'PROVED'} if f05_verify(
                engine,native_certificate).get('disposition')=='CERTIFIED_TRANSFORMATION_REPLAYED' else {}
            require(type(native_certificate) is dict and
                    native_certificate.get('request')==f05,
                    'F08_NESTED_CERT_INPUT_MISMATCH')
        if nested.get('mathematical_disposition')!='PROVED' or native_certificate is None:
            return {'mathematical_disposition':nested.get('mathematical_disposition','UNRESOLVED'),
                    'reason':'NATIVE_SIGN_TRANSPORT_NOT_ESTABLISHED',
                    'mapping':mapping,'native':nested,
                    'no_mathematical_conclusion':True},None
        require(f05_verify(engine,native_certificate).get('disposition')==
                'CERTIFIED_TRANSFORMATION_REPLAYED','F08_NATIVE_CERTIFICATE_UNTRUSTED')
        return {'mathematical_disposition':'PROVED','map':mapping,
                'transported_claim':native_certificate['request']['nodes'][-1],
                'transported_theorem':f05_verify(engine,native_certificate)['scope'],
                'scope':'DISCOVERED_Q_AFFINE_ISOMORPHISM_AND_NATIVE_CHECKED_REAL_SIGN_PULLBACK',
                'unresolved_obligations':[]},native_certificate
    if kind=='discover_symmetry':
        p=bounded_poly(req['source'])
        if len(p)==1:
            return {'mathematical_disposition':'UNRESOLVED',
                    'reason':'CONSTANT_POLYNOMIAL_HAS_NONUNIQUE_AFFINE_SYMMETRIES'},None
        d=len(p)-1
        if d%2:
            return {'mathematical_disposition':'UNRESOLVED',
                    'reason':'ODD_DEGREE_HAS_NO_NONTRIVIAL_RATIONAL_AFFINE_SYMMETRY',
                    'scope':'INVERTIBLE_RATIONAL_AFFINE_SYMMETRIES_ONLY'},None
        center=-p[d-1]/(d*p[-1])
        # Derive the sole nontrivial possibility from top two coefficients.
        shift=2*center
        if affine_substitute(p,Fraction(-1),shift)!=p:
            return {'mathematical_disposition':'UNRESOLVED',
                    'reason':'NO_NONTRIVIAL_RATIONAL_AFFINE_REFLECTION',
                    'center':pair(center)},None
        require(affine_substitute(p,Fraction(-1),shift)==p,'F08_REFLECTION_RECHECK')
        return {'mathematical_disposition':'PROVED',
                'reflection':{'slope':[-1,1],'shift':pair(shift),
                              'center':pair(center),'inverse_equals_forward':True},
                'polynomial':encoded(p),
                'scope':'FOR_ALL_REAL_T_P(T)=P(2_CENTER-T)_EXACT_COEFFICIENT_IDENTITY',
                'unresolved_obligations':[]},None
    if kind=='modular_quotient':
        p=bounded_poly(req['source'],True)
        q=bounded_poly(req['target'],True)
        m=req['modulus']
        def reduction(coeff):
            return [int(x.numerator % m) for x in coeff]
        # Native source ring Z[t] and coefficient quotient (Z/mZ)[t].
        summed=add(p,q)
        product=mult(p,q)
        require(reduction(summed)==reduction(add(p,q)) and
                reduction(product)==reduction(mult(p,q)),
                'F08_RING_LAWS_RECONSTRUCTION')
        # Explicitly check quotient arithmetic, not just identical formulas.
        rp,rq=reduction(p),reduction(q)
        qadd=[(x+y)%m for x,y in zip(rp+[0]*max(0,len(rq)-len(rp)),
                                           rq+[0]*max(0,len(rp)-len(rq)))]
        qproduct=[0]*(len(rp)+len(rq)-1)
        for i,x in enumerate(rp):
            for j,y in enumerate(rq):
                qproduct[i+j]=(qproduct[i+j]+x*y)%m
        require(qadd==reduction(summed) and qproduct==reduction(product),
                'F08_QUOTIENT_RING_CHECK')
        return {'mathematical_disposition':'PROVED',
                'source':encoded(p),'target':encoded(q),'modulus':m,
                'reduced_source':rp,'reduced_target':rq,
                'sum_reduction':qadd,'product_reduction':qproduct,
                'witness_noninjective':{'distinct_Z_polynomials':[[0],[m]],
                                        'same_reduction':[0]},
                'scope':'EXACT_Z_POLYNOMIAL_PAIR_ADDITION_AND_MULTIPLICATION_PRESERVED_MOD_M',
                'does_not_claim_isomorphism':True,
                'does_not_claim_injective_quotient':True,
                'unresolved_obligations':[]},None
    raise ValueError('F08_UNREACHABLE')


def solve(engine,req):
    try:
        result,nested=evaluate(engine,req)
        if result['mathematical_disposition']!='PROVED':
            return {'schema':RESULT,**result,
                    'proof_authority':{'replay_accepted':False}}
        certificate={'schema':CERTIFICATE,'request':req,
                     'native_certificate':nested,'result_sha256':digest(result),
                     'checker_source_sha256':source_sha()}
        certificate['sha256']=digest(certificate)
        replay=verify(engine,certificate)
        require(replay['disposition']=='CERTIFIED_STRUCTURE_MAP_REPLAYED',
                'F08_INTERNAL_REPLAY_FAILED')
        return {'schema':RESULT,**result,'certificate':certificate,
                'proof_authority':{'replay_accepted':True,'replay':replay}}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as ex:
        return {'schema':RESULT,'mathematical_disposition':'INVALID_INPUT',
                'reason':str(ex)[:180],'no_mathematical_conclusion':True,
                'proof_authority':{'replay_accepted':False}}


def verify(engine,cert):
    try:
        exact(cert,{'schema','request','native_certificate','result_sha256',
                    'checker_source_sha256','sha256'},'F08_CERT_FIELDS')
        require(cert['schema']==CERTIFICATE and
                cert['sha256']==digest({k:v for k,v in cert.items() if k!='sha256'}),
                'F08_CERT_DIGEST')
        require(cert['checker_source_sha256']==source_sha(),'F08_CERT_SOURCE_STALE')
        outcome,_=evaluate(engine,cert['request'],cert['native_certificate'])
        require(outcome['mathematical_disposition']=='PROVED' and
                digest(outcome)==cert['result_sha256'], 'F08_CERT_RESULT_INVALID')
        return {'schema':CHECK,'disposition':'CERTIFIED_STRUCTURE_MAP_REPLAYED',
                'certificate_sha256':cert['sha256'],
                'result_sha256':digest(outcome),'scope':outcome['scope']}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as ex:
        return {'schema':CHECK,'disposition':'FAIL_CLOSED',
                'reason':str(ex)[:180],'no_mathematical_conclusion':True}
