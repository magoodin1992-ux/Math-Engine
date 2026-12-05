"""ME-F05 exact, source-pinned proof-preserving transformation edges.

Not a solver. Polynomial ring operations below check universal rational identities;
the existing native polynomial-sign checker supplies sign claims. Constant-step
natural descent uses an explicit strict natural measure and a coefficient-wise
integer congruence sufficient condition, never an arbitrary induction oracle.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json

from math_cipher.research_goal import TASK
from math_proof_dag import checked_native, digest, canonical, require, exact, frac, pair

REQUEST = 'MATH_ENGINE_TRANSFORMATION_REQUEST_V1'
CERTIFICATE = 'MATH_ENGINE_TRANSFORMATION_CERT_V1'
MAX_NODES = 32
MAX_DEGREE = 12
MAX_REQUEST_BYTES = 110000


def poly(values):
    require(type(values) is list and 1 <= len(values) <= MAX_DEGREE + 1,
            'F05_POLYNOMIAL_SIZE')
    return trim([frac(v) for v in values])


def trim(values):
    while len(values) > 1 and values[-1] == 0:
        values.pop()
    return values


def add(a, b):
    result = [Fraction(0)] * max(len(a), len(b))
    for i, v in enumerate(a):
        result[i] += v
    for i, v in enumerate(b):
        result[i] += v
    return trim(result)


def mult(a, b):
    result = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            result[i + j] += v * w
    return trim(result)


def affine_substitute(source, slope, shift):
    # Horner in Q[t]. Every operation is exact, no samples or approximate equality.
    transformed = [Fraction(0)]
    for coefficient in reversed(source):
        transformed = add(mult(transformed, [shift, slope]), [coefficient])
    require(len(transformed) <= MAX_DEGREE + 1, 'F05_TRANSFORM_DEGREE')
    require(all(len(str(abs(x.numerator))) <= 250 and
                len(str(x.denominator)) <= 250 for x in transformed),
            'F05_COEFFICIENT_GROWTH')
    return transformed


def encoded(values):
    return [pair(x) for x in values]


def check_request(req):
    exact(req, {'schema','nodes','root','budget'}, 'F05_REQUEST_FIELDS')
    require(req['schema'] == REQUEST, 'F05_REQUEST_SCHEMA')
    require(type(req['budget']) is int and 1 <= req['budget'] <= 100000,
            'F05_BUDGET')
    require(type(req['nodes']) is list and 1 <= len(req['nodes']) <= MAX_NODES,
            'F05_NODE_BUDGET')
    require(len(canonical(req).encode()) <= MAX_REQUEST_BYTES, 'F05_BYTE_BUDGET')
    seen = set()
    for node in req['nodes']:
        require(type(node) is dict and type(node.get('id')) is str and
                node['id'].isascii() and node['id'].isidentifier() and
                len(node['id']) <= 48 and node['id'] not in seen,
                'F05_NODE_ID')
        kind = node.get('kind')
        if kind == 'polynomial':
            exact(node, {'id','kind','coefficients'}, 'F05_POLY_FIELDS')
            poly(node['coefficients'])
        elif kind == 'substitution':
            exact(node, {'id','kind','source','slope','shift'}, 'F05_SUB_FIELDS')
            require(type(node['source']) is str and node['source'] in seen,
                    'F05_SUB_SOURCE')
            frac(node['slope']); frac(node['shift'])
        elif kind == 'native_sign':
            exact(node, {'id','kind','source','interval','op'}, 'F05_SIGN_FIELDS')
            require(type(node['source']) is str and node['source'] in seen and
                    node['op'] in ('>','>='), 'F05_SIGN_SOURCE')
            require(type(node['interval']) is list and len(node['interval']) == 2 and
                    frac(node['interval'][0]) <= frac(node['interval'][1]),
                    'F05_SIGN_INTERVAL')
        elif kind == 'sign_pullback':
            exact(node, {'id','kind','substitution','sign'}, 'F05_PULLBACK_FIELDS')
            require(type(node['substitution']) is str and node['substitution'] in seen and
                    type(node['sign']) is str and node['sign'] in seen,
                    'F05_PULLBACK_PREREQUISITE')
        elif kind == 'identity':
            exact(node, {'id','kind','left','right'}, 'F05_IDENTITY_FIELDS')
            require(type(node['left']) is str and node['left'] in seen and
                    type(node['right']) is str and node['right'] in seen,
                    'F05_IDENTITY_SOURCE')
        elif kind == 'invariant':
            exact(node, {'id','kind','source','substitution'}, 'F05_INVARIANT_FIELDS')
            require(type(node['source']) is str and node['source'] in seen and
                    type(node['substitution']) is str and node['substitution'] in seen,
                    'F05_INVARIANT_SOURCE')
        elif kind == 'descent':
            exact(node, {'id','kind','step','modulus','invariant_coefficients'},
                  'F05_DESCENT_FIELDS')
            require(type(node['step']) is int and 1 <= node['step'] <= 1000000 and
                    type(node['modulus']) is int and 2 <= node['modulus'] <= 1000000,
                    'F05_DESCENT_POSITIVE_STEP_AND_MODULUS')
            coefficients = poly(node['invariant_coefficients'])
            require(all(c.denominator == 1 for c in coefficients),
                    'F05_DESCENT_INTEGER_INVARIANT')
        elif kind == 'all_certified':
            exact(node, {'id','kind','sources'}, 'F05_ALL_FIELDS')
            require(type(node['sources']) is list and
                    1 <= len(node['sources']) <= MAX_NODES and
                    all(type(x) is str and x in seen for x in node['sources']) and
                    len(node['sources']) == len(set(node['sources'])),
                    'F05_ALL_SOURCES')
        else:
            raise ValueError('F05_UNKNOWN_KIND')
        seen.add(node['id'])
    require(req['root'] in seen, 'F05_ROOT_NOT_FOUND')


def evaluate(engine, req, certificates=None):
    check_request(req)
    sign_ids = {n['id'] for n in req['nodes'] if n['kind'] == 'native_sign'}
    if certificates is not None:
        require(type(certificates) is dict and set(certificates) == sign_ids,
                'F05_NATIVE_CERT_SET')
    derived, stored = {}, {}
    for node in req['nodes']:
        kind, ident = node['kind'], node['id']
        if kind == 'polynomial':
            derived[ident] = {'kind':kind,'status':'DEFINED',
                              'coefficients':encoded(poly(node['coefficients'])),
                              'scope':'EXACT_RATIONAL_POLYNOMIAL_DEFINITION_ONLY'}
        elif kind == 'substitution':
            src = derived[node['source']]
            require('coefficients' in src, 'F05_SUB_NOT_POLYNOMIAL')
            a,b = frac(node['slope']),frac(node['shift'])
            new = affine_substitute(poly(src['coefficients']),a,b)
            derived[ident] = {'kind':kind,'status':'IDENTITY_VERIFIED',
                              'coefficients':encoded(new),
                              'source_coefficients':src['coefficients'],
                              'slope':pair(a),'shift':pair(b),
                              'depends_on':node['source'],
                              'scope':'FOR_ALL_REAL_T_Q_POLYNOMIAL_COMPOSITION_IDENTITY'}
        elif kind == 'native_sign':
            src = derived[node['source']]
            require('coefficients' in src, 'F05_SIGN_NOT_POLYNOMIAL')
            interval = [pair(frac(v)) for v in node['interval']]
            goal = {'relation':'polynomial_sign', 'coefficients':src['coefficients'],
                    'interval':interval, 'op':node['op']}
            checked, cert = checked_native(engine, {'schema':TASK,'goal':goal},
                certificates[ident] if certificates is not None else None, req['budget'])
            if checked['status'] != 'PROVED':
                return {'mathematical_disposition':('RESOURCE_DEFERRED' if
                        checked['status']=='RESOURCE_DEFERRED' else 'UNRESOLVED'),
                        'reason':'F05_NATIVE_SIGN_DEPENDENCY_OPEN',
                        'at_node':ident,'native':checked,'completed_nodes':list(derived)},None
            derived[ident] = {'kind':kind,'status':'PROVED',
                              'source':node['source'],'coefficients':src['coefficients'],
                              'interval':interval,'op':node['op'],
                              'scope':checked['scope'],
                              'certificate_sha256':checked['certificate_sha256']}
            stored[ident] = cert
        elif kind == 'sign_pullback':
            sub,sign=derived[node['substitution']],derived[node['sign']]
            require(sub['kind']=='substitution' and sign['kind']=='native_sign' and
                    sign['source']==node['substitution'] and sign['status']=='PROVED',
                    'F05_PULLBACK_UNLINKED_PROOF')
            a,b=frac(sub['slope']),frac(sub['shift'])
            require(a!=0, 'F05_PULLBACK_NONINVERTIBLE_MAP')
            endpoints=sorted([a*frac(v)+b for v in sign['interval']])
            derived[ident]={'kind':kind,'status':'PROVED',
                            'coefficients':sub['source_coefficients'],
                            'interval':encoded(endpoints),'op':sign['op'],
                            'domain':'ALL_REAL_S_IN_AFFINE_IMAGE_OF_CHECKED_CLOSED_INTERVAL',
                            'quantifier':'FOR_ALL_REAL_S_IN_CLOSED_INTERVAL',
                            'substitution':node['substitution'],
                            'depends_on':[node['substitution'],node['sign']],
                            'scope':'BIJECTIVE_RATIONAL_AFFINE_CHANGE_OF_VARIABLE_AND_CHECKED_NATIVE_SIGN'}
        elif kind == 'identity':
            left,right=derived[node['left']],derived[node['right']]
            require('coefficients' in left and 'coefficients' in right,
                    'F05_IDENTITY_POLYNOMIAL_PREREQUISITES')
            if poly(left['coefficients']) != poly(right['coefficients']):
                return {'mathematical_disposition':'UNRESOLVED',
                        'reason':'F05_POLYNOMIAL_IDENTITY_NOT_ESTABLISHED',
                        'at_node':ident, 'completed_nodes':list(derived)},None
            derived[ident]={'kind':kind,'status':'PROVED',
                            'coefficients':left['coefficients'],
                            'depends_on':[node['left'],node['right']],
                            'scope':'EXACT_COEFFICIENT_IDENTITY_ALL_REAL_ARGUMENTS'}
        elif kind == 'invariant':
            orig,sub=derived[node['source']],derived[node['substitution']]
            require(sub['kind']=='substitution' and
                    sub['depends_on']==node['source'] and 'coefficients' in orig,
                    'F05_INVARIANT_UNLINKED')
            if poly(orig['coefficients']) != poly(sub['coefficients']):
                return {'mathematical_disposition':'UNRESOLVED',
                        'reason':'F05_INVARIANT_NOT_ESTABLISHED',
                        'at_node':ident,'completed_nodes':list(derived)},None
            derived[ident]={'kind':kind,'status':'PROVED',
                            'polynomial':orig['coefficients'],
                            'map':{'slope':sub['slope'],'shift':sub['shift']},
                            'depends_on':[node['source'],node['substitution']],
                            'scope':'EXACT_ALL_REAL_POLYNOMIAL_AFFINE_INVARIANCE'}
        elif kind == 'descent':
            k,m=node['step'],node['modulus']
            p=poly(node['invariant_coefficients'])
            shifted=affine_substitute(p,Fraction(1),Fraction(-k))
            difference=add(p,[-x for x in shifted])
            if not all(v.denominator==1 and v.numerator % m==0
                       for v in difference):
                return {'mathematical_disposition':'UNRESOLVED',
                        'reason':'F05_COEFFICIENTWISE_MODULAR_INVARIANCE_NOT_PROVED',
                        'at_node':ident,'completed_nodes':list(derived)},None
            derived[ident]={'kind':kind,'status':'PROVED','step':k,'modulus':m,
                            'invariant_coefficients':encoded(p),
                            'shift_difference_coefficients':encoded(difference),
                            'source_domain':'NATURAL_NUMBERS_N_GE_0',
                            'transition':'IF_N_GE_STEP_THEN_N_MINUS_STEP',
                            'measure':'N_IN_NAT_STRICTLY_DECREASES_BY_POSITIVE_STEP',
                            'termination':'EXACT_REMAINDER_R_N_MOD_STEP_LESS_THAN_STEP',
                            'invariant': 'FOR_ALL_N_GE_0_P(N)_CONGRUENT_P(N_MOD_STEP)_MOD_MODULUS',
                            'scope':'WELL_FOUNDED_CONSTANT_POSITIVE_STEP_DESCENT_WITH_EXACT_INTEGER_POLYNOMIAL_CONGRUENCE',
                            'does_not_prove_arbitrary_property_of_residues':True}
        elif kind == 'all_certified':
            children=[derived[x] for x in node['sources']]
            require(all(x['status']=='PROVED' for x in children),
                    'F05_CONJUNCTION_REQUIRES_PROOFS')
            derived[ident]={'kind':kind,'status':'PROVED',
                            'claims':[{'node':i,'exact_claim':v} for i,v in zip(node['sources'],children)],
                            'scope':'CONJUNCTION_WITH_INDEPENDENT_SCOPES_PRESERVED'}
    root=derived[req['root']]
    require(root['status']=='PROVED','F05_ROOT_NOT_PROVED')
    return {'mathematical_disposition':'PROVED',
            'root':req['root'],'theorem':root,'nodes':derived,
            'unresolved_obligations':[],
            'proof_scope':root['scope'],
            'not_general_mathematical_completeness':True},stored


def solve(engine, req):
    try:
        result,certs=evaluate(engine,req)
        if certs is None:
            return {'schema':'MATH_ENGINE_TRANSFORMATION_RESULT_V1',**result,
                    'proof_authority':{'replay_accepted':False}}
        cert={'schema':CERTIFICATE,'request':req,'native_certificates':certs,
              'result_sha256':digest(result),
              'checker_source_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
        cert['sha256']=digest(cert)
        replay=verify(engine,cert)
        require(replay['disposition']=='CERTIFIED_TRANSFORMATION_REPLAYED',
                'F05_INTERNAL_REPLAY_FAILURE')
        return {'schema':'MATH_ENGINE_TRANSFORMATION_RESULT_V1',**result,
                'certificate':cert,'proof_authority':{'replay_accepted':True,
                                                      'independent_replay':replay}}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as e:
        return {'schema':'MATH_ENGINE_TRANSFORMATION_RESULT_V1',
                'mathematical_disposition':'INVALID_INPUT' if str(e).startswith(
                    ('F05_REQUEST','F05_NODE','F05_BUDGET','F05_UNKNOWN_KIND','F05_ROOT_NOT_FOUND'))
                    else 'UNRESOLVED',
                'reason':str(e)[:180],
                'unresolved_obligations':[str(e)[:180]],
                'proof_authority':{'replay_accepted':False},
                'no_mathematical_conclusion':True}


def verify(engine, cert):
    try:
        exact(cert,{'schema','request','native_certificates','result_sha256',
                    'checker_source_sha256','sha256'},'F05_CERT_FIELDS')
        require(cert['schema']==CERTIFICATE and
                cert['sha256']==digest({k:v for k,v in cert.items() if k!='sha256'}),
                'F05_CERT_DIGEST')
        require(cert['checker_source_sha256']==sha256(Path(__file__).read_bytes()).hexdigest(),
                'F05_CHECKER_SOURCE_STALE')
        result,_=evaluate(engine,cert['request'],cert['native_certificates'])
        require(result['mathematical_disposition']=='PROVED' and
                digest(result)==cert['result_sha256'], 'F05_CERT_RESULT_UNTRUSTED')
        return {'schema':'MATH_ENGINE_TRANSFORMATION_CHECK_V1',
                'disposition':'CERTIFIED_TRANSFORMATION_REPLAYED',
                'result_sha256':digest(result),'certificate_sha256':cert['sha256'],
                'scope':result['proof_scope']}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as e:
        return {'schema':'MATH_ENGINE_TRANSFORMATION_CHECK_V1',
                'disposition':'FAIL_CLOSED','reason':str(e)[:180],
                'no_mathematical_conclusion':True}
