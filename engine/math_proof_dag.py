"""ME-F04: checked finite cross-domain proof composition.

A narrowly declared bridge joins exact rational linear-system *unique solutions*
to exact rational polynomial coefficients, then separately checked native real
polynomial sign theorems to a finite closed-interval coverage theorem. All
source nodes and logical edges are replayed, including after a digest rewrite.
This module is a proof-DAG verifier/dispatcher, NOT an alternative solver and
NOT a general arithmetic/FOL translation.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

from math_cipher.research_goal import TASK
from math_public_contract import _positive_replay

REQUEST = 'MATH_ENGINE_COMPOSED_PROOF_REQUEST_V1'
CERTIFICATE = 'MATH_ENGINE_COMPOSED_PROOF_CERT_V1'
MAX_NODES = 48
MAX_COEFFS = 18
MAX_SOURCE_BYTES = 150000


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def digest(obj):
    return sha256(canonical(obj).encode('utf-8')).hexdigest()


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def exact(value, keys, reason):
    require(type(value) is dict and set(value) == set(keys), reason)


def frac(value):
    require(type(value) is int or (type(value) is list and len(value) == 2 and
            all(type(v) is int for v in value) and value[1] > 0), 'BAD_EXACT_RATIONAL')
    vals = (value, 1) if type(value) is int else value
    require(all(len(str(abs(v))) <= 100 for v in vals), 'RATIONAL_SIZE_BUDGET')
    return Fraction(*vals)


def pair(value):
    return [value.numerator, value.denominator]


def request_check(request):
    exact(request, {'schema', 'nodes', 'root', 'budget'}, 'DAG_REQUEST_FIELDS')
    require(request['schema'] == REQUEST, 'DAG_REQUEST_SCHEMA')
    require(type(request['budget']) is int and 1 <= request['budget'] <= 100000,
            'DAG_BUDGET')
    require(type(request['nodes']) is list and 1 <= len(request['nodes']) <= MAX_NODES,
            'DAG_NODE_COUNT')
    require(len(canonical(request).encode('utf-8')) <= MAX_SOURCE_BYTES, 'DAG_SOURCE_BUDGET')
    seen = set()
    for node in request['nodes']:
        require(type(node) is dict and type(node.get('id')) is str and
                node['id'].isascii() and node['id'].isidentifier() and
                len(node['id']) <= 60 and node['id'] not in seen,
                'DAG_INVALID_OR_DUPLICATE_ID')
        kind = node.get('kind')
        if kind == 'linear_system':
            exact(node, {'id','kind','goal'}, 'DAG_LINEAR_FIELDS')
            require(type(node['goal']) is dict and node['goal'].get('relation') == 'linear_system',
                    'DAG_LINEAR_GOAL')
        elif kind == 'native_proof':
            exact(node, {'id','kind','goal'}, 'DAG_NATIVE_FIELDS')
            require(type(node['goal']) is dict and type(node['goal'].get('relation')) is str,
                    'DAG_NATIVE_GOAL')
        elif kind == 'affine_polynomial':
            exact(node, {'id','kind','source','coefficients'}, 'DAG_AFFINE_FIELDS')
            require(node['source'] in seen and type(node['coefficients']) is list and
                    1 <= len(node['coefficients']) <= MAX_COEFFS, 'DAG_AFFINE_SOURCE')
        elif kind == 'polynomial_sign':
            exact(node, {'id','kind','source','interval','op'}, 'DAG_SIGN_FIELDS')
            require(node['source'] in seen and node['op'] in ('>','>='), 'DAG_SIGN_SOURCE')
            require(type(node['interval']) is list and len(node['interval']) == 2 and
                    frac(node['interval'][0]) <= frac(node['interval'][1]),
                    'DAG_FINITE_CLOSED_INTERVAL')
        elif kind == 'interval_cover':
            exact(node, {'id','kind','sources','interval'}, 'DAG_COVER_FIELDS')
            require(type(node['sources']) is list and 1 <= len(node['sources']) <= MAX_NODES and
                    len(set(node['sources'])) == len(node['sources']) and
                    all(type(s) is str and s in seen for s in node['sources']),
                    'DAG_COVER_SOURCES')
            require(type(node['interval']) is list and len(node['interval']) == 2 and
                    frac(node['interval'][0]) <= frac(node['interval'][1]),
                    'DAG_COVER_INTERVAL')
        elif kind == 'all_certified':
            exact(node, {'id','kind','sources'}, 'DAG_ALL_FIELDS')
            require(type(node['sources']) is list and 1 <= len(node['sources']) <= MAX_NODES and
                    len(set(node['sources'])) == len(node['sources']) and
                    all(type(s) is str and s in seen for s in node['sources']),
                    'DAG_ALL_SOURCES')
        else:
            raise ValueError('DAG_UNKNOWN_EDGE_KIND')
        seen.add(node['id'])
    require(request['root'] in seen, 'DAG_ROOT_NOT_FOUND')


def affine_coefficients(node, source):
    require(source.get('kind') == 'linear_system' and source.get('status') == 'PROVED',
            'DAG_AFFINE_NEEDS_CHECKED_SYSTEM')
    result = source['native_result']
    require(result.get('nullspace') == [], 'DAG_LINEAR_SOLUTION_NOT_UNIQUE')
    names = result['variables']
    values = result['particular']
    require(type(names) is list and type(values) is list and len(names) == len(values) and
            len(set(names)) == len(names), 'DAG_LINEAR_SOLUTION_SHAPE')
    mapping = {name: frac(value) for name,value in zip(names,values)}
    coeffs = []
    for entry in node['coefficients']:
        exact(entry, {'constant','terms'}, 'DAG_AFFINE_COEFFICIENT_FIELDS')
        terms = entry['terms']
        require(type(terms) is dict and len(terms) <= 32 and
                all(type(k) is str and k in mapping for k in terms),
                'DAG_AFFINE_UNKNOWN_VARIABLE')
        value = frac(entry['constant'])
        for name,factor in terms.items():
            value += frac(factor) * mapping[name]
        coeffs.append(pair(value))
    return coeffs


def cover(sources, interval):
    require(all(node['kind'] == 'polynomial_sign' and node['status'] == 'PROVED'
                for node in sources), 'DAG_COVER_UNPROVEN_SEGMENT')
    first = sources[0]
    require(all(node['coefficients'] == first['coefficients'] and node['op'] == first['op']
                for node in sources), 'DAG_COVER_MIXED_POLYNOMIAL_OR_OPERATOR')
    segments = sorted((frac(n['interval'][0]),frac(n['interval'][1])) for n in sources)
    target_lo,target_hi = map(frac,interval)
    require(segments[0][0] <= target_lo, 'DAG_COVER_START_GAP')
    reached = segments[0][1]
    for lo,hi in segments[1:]:
        require(lo <= reached, 'DAG_COVER_INTERIOR_GAP')
        reached = max(reached,hi)
    require(reached >= target_hi, 'DAG_COVER_END_GAP')
    return {'kind':'interval_cover','status':'PROVED',
            'coefficients':first['coefficients'],'op':first['op'],
            'interval':[pair(target_lo),pair(target_hi)],
            'domain':'REAL_CLOSED_RATIONAL_INTERVAL',
            'quantifier':'FOR_ALL_REAL_T_IN_CLOSED_INTERVAL',
            'reason':'FINITE_CLOSED_INTERVAL_UNION_AND_INDEPENDENT_NATIVE_SIGN_PROOFS'}


def checked_native(engine, task, supplied=None, budget=64):
    if supplied is None:
        native = engine.solve({**task, 'budget':budget}, learn=False)
        cert = native.get('certificate') if type(native) is dict else None
        if type(cert) is not dict:
            return {'status':'RESOURCE_DEFERRED' if native.get('disposition') in
                    ('RESOURCE_INCOMPLETE','RESOURCE_DEFERRED') else 'UNRESOLVED',
                    'reason':native.get('reason'), 'frontier':native.get('frontier')}, None
    else:
        cert=supplied
    require(type(cert) is dict and cert.get('goal') == task['goal'], 'DAG_CERT_GOAL_MISMATCH')
    replay = engine.verify(cert)
    require(_positive_replay(replay), 'DAG_NATIVE_CERTIFICATE_UNTRUSTED')
    native_status=cert.get('result',{}).get('status')
    require(native_status in ('PROVED','REFUTED'), 'DAG_NATIVE_STATUS_UNSUPPORTED')
    return {'status':('PROVED' if native_status=='PROVED' else 'REFUTED_SCOPED'),
            'result':cert['result'], 'scope':cert.get('scope'),
            'certificate_sha256':digest(cert), 'replay':replay}, cert


def evaluate(engine, request, certificates=None):
    request_check(request)
    if certificates is not None:
        require(type(certificates) is dict and set(certificates) ==
                {n['id'] for n in request['nodes'] if n['kind'] in
                 ('linear_system','native_proof','polynomial_sign')},
                'DAG_CERTIFICATE_NODE_SET')
    derived, stored = {}, {}
    for node in request['nodes']:
        kind, ident = node['kind'],node['id']
        if kind in ('linear_system','native_proof'):
            task={'schema':TASK,'goal':node['goal']}
            checked,cert=checked_native(engine,task,
                 certificates[ident] if certificates is not None else None, request['budget'])
            if checked['status'] != 'PROVED':
                return {'mathematical_disposition':('RESOURCE_DEFERRED' if
                        checked['status']=='RESOURCE_DEFERRED' else 'UNRESOLVED'),
                        'reason':'NATIVE_DEPENDENCY_OPEN', 'at_node':ident,
                        'native':checked, 'completed_nodes':list(derived)},None
            derived[ident]={'kind':kind,'status':'PROVED','native_result':checked['result'],
                            'goal':node['goal'],'scope':checked['scope']}
            stored[ident]=cert
        elif kind == 'affine_polynomial':
            source = derived[node['source']]
            derived[ident]={'kind':kind,'status':'PROVED',
                            'coefficients':affine_coefficients(node,source),
                            'depends_on':node['source'],
                            'scope':'UNIQUE_RATIONAL_LINEAR_SYSTEM_COEFFICIENT_SUBSTITUTION'}
        elif kind == 'polynomial_sign':
            source=derived[node['source']]
            require(source['kind'] == 'affine_polynomial', 'DAG_SIGN_REQUIRES_AFFINE_POLYNOMIAL')
            goal={'relation':'polynomial_sign','coefficients':source['coefficients'],
                  'interval':node['interval'],'op':node['op']}
            checked,cert=checked_native(engine,{'schema':TASK,'goal':goal},
                 certificates[ident] if certificates is not None else None,request['budget'])
            if checked['status'] != 'PROVED':
                return {'mathematical_disposition':('RESOURCE_DEFERRED' if
                        checked['status']=='RESOURCE_DEFERRED' else 'UNRESOLVED'),
                        'reason':'POLYNOMIAL_SIGN_DEPENDENCY_NOT_PROVED', 'at_node':ident,
                        'native':checked, 'completed_nodes':list(derived)},None
            derived[ident]={'kind':kind,'status':'PROVED','coefficients':source['coefficients'],
                            'interval':[pair(frac(x)) for x in node['interval']],
                            'op':node['op'],'scope':checked['scope'],
                            'depends_on':node['source']}
            stored[ident]=cert
        elif kind == 'interval_cover':
            pieces=[derived[s] for s in node['sources']]
            derived[ident]={**cover(pieces,node['interval']),
                            'depends_on':list(node['sources'])}
        else:
            children=[derived[s] for s in node['sources']]
            require(all(child['status']=='PROVED' for child in children),
                    'DAG_CONJUNCTION_UNPROVED_CHILD')
            # Logical conjunction of exact scoped checked claims, not a
            # coercion into one theory or an unconditional theorem.
            derived[ident]={'kind':'all_certified','status':'PROVED',
                            'claims':[{'node':key,'exact_claim':value}
                                      for key,value in zip(node['sources'],children)],
                            'depends_on':list(node['sources']),
                            'scope':'CONJUNCTION_OF_INDEPENDENT_EXACT_SCOPED_PROOFS',
                            'no_cross_domain_semantic_COERCION':True}
    root=derived[request['root']]
    require(root['kind'] in ('interval_cover','polynomial_sign','all_certified'),
            'DAG_ROOT_NOT_A_COMPOSED_SIGN_THEOREM')
    if root['kind'] == 'polynomial_sign':
        root={**root,'quantifier':'FOR_ALL_REAL_T_IN_CLOSED_INTERVAL',
              'domain':'REAL_CLOSED_RATIONAL_INTERVAL'}
    return {'mathematical_disposition':'PROVED',
            'claim_kind':('CONJUNCTION_OF_EXACT_SCOPED_PROOFS' if
                          root['kind']=='all_certified' else
                          'CHECKED_LINEAR_RATIONAL_TO_REAL_POLYNOMIAL_SIGN_DAG'),
            'root':request['root'], 'theorem':root,
            'nodes':derived, 'unresolved_obligations':[],
            'scope':('CONJUNCTION_OF_EXACT_SCOPED_CERTIFICATES' if
                     root['kind']=='all_certified' else
                     'UNIQUE_RATIONAL_LINEAR_SOLUTION_AND_REAL_POLYNOMIAL_SIGN_ON_EXACT_CLOSED_INTERVAL'),
            'proof_edges':'EACH_NATIVE_CERTIFICATE_REPLAYED_AND_ALL_CROSS_DOMAIN_BINDINGS_RECOMPUTED',
            'not_general_cross_domain_completeness':True},stored


def solve(engine, request):
    try:
        result, certs=evaluate(engine,request)
        if certs is None:
            return {'schema':'MATH_ENGINE_COMPOSED_RESULT_V1',**result,
                    'proof_authority':{'replay_accepted':False}}
        cert={'schema':CERTIFICATE,'request':request,'native_certificates':certs,
              'result_sha256':digest(result),
              'composer_source_sha256':sha256(Path(__file__).read_bytes()).hexdigest()}
        cert['sha256']=digest(cert)
        replay=verify(engine,cert)
        require(replay['disposition']=='CERTIFIED_COMPOSED_PROOF_REPLAYED',
                'DAG_INTERNAL_REPLAY_NOT_ACCEPTED')
        return {'schema':'MATH_ENGINE_COMPOSED_RESULT_V1',**result,
                'certificate':cert,'proof_authority':{'replay_accepted':True,
                    'independent_replay':replay}}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as error:
        message=str(error)[:180]
        invalid = message.startswith(('DAG_REQUEST_','DAG_NODE_','DAG_INVALID_',
                                       'DAG_UNKNOWN_EDGE_KIND','DAG_BUDGET',
                                       'DAG_ROOT_NOT_FOUND','DAG_SOURCE_BUDGET'))
        return {'schema':'MATH_ENGINE_COMPOSED_RESULT_V1',
                'mathematical_disposition':'INVALID_INPUT' if invalid else 'UNRESOLVED',
                'reason':str(error)[:180], 'proof_authority':{'replay_accepted':False},
                'unresolved_obligations':[{'reason':str(error)[:180]}],
                'no_mathematical_conclusion':True}


def verify(engine, certificate):
    try:
        exact(certificate, {'schema','request','native_certificates','result_sha256',
                            'composer_source_sha256','sha256'}, 'DAG_CERT_FIELDS')
        require(certificate['schema'] == CERTIFICATE and
                certificate['sha256'] == digest({k:v for k,v in certificate.items() if k!='sha256'}),
                'DAG_CERT_HASH')
        require(certificate['composer_source_sha256'] == sha256(Path(__file__).read_bytes()).hexdigest(),
                'DAG_CHECKER_SOURCE_STALE')
        result,_=evaluate(engine,certificate['request'],certificate['native_certificates'])
        require(result['mathematical_disposition']=='PROVED' and
                digest(result)==certificate['result_sha256'], 'DAG_REPLAY_RESULT_MISMATCH')
        return {'schema':'MATH_ENGINE_COMPOSED_REPLAY_V1',
                'disposition':'CERTIFIED_COMPOSED_PROOF_REPLAYED',
                'result_sha256':digest(result), 'certificate_sha256':certificate['sha256'],
                'scope':result['scope']}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as error:
        return {'schema':'MATH_ENGINE_COMPOSED_REPLAY_V1','disposition':'FAIL_CLOSED',
                'reason':str(error)[:180], 'no_mathematical_conclusion':True}
