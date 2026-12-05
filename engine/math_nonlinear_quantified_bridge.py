"""QA-04b: proof-carrying native nonlinear modular theorem bridge.

Restricted, mathematically sound composition rule:
  F06 independently verifies P(n+k) == P(n) (mod m) for ALL n >= 0.
  If independent ground checks establish P(r) == 0 (mod m) for
  EVERY integer 0 <= r < k, then division n=qk+r proves
  forall n in N, P(n) == 0 (mod m).

The checked N/R/H method must be CURRENT; no historical/retracted tactic may
become new authority.  A second arithmetic verifier reconstructs the
finite-difference polynomial identity without trusting the F06 result flag.
The exact target is a closed typed, nonlinear arithmetic claim.  No FOL or
rational cast is used.  Arbitrary nonlinear theorem composition is not claimed.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_method_synthesis import REQUEST as F06_REQUEST, solve as f06_solve, verify as f06_verify
from math_method_learning import status as method_status
from math_memory_guard import require_ram

REQUEST = 'MATH_ENGINE_QA04B_NONLINEAR_MODULAR_BRIDGE_REQUEST_V1'
CERT = 'MATH_ENGINE_QA04B_NONLINEAR_MODULAR_BRIDGE_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04B_NONLINEAR_MODULAR_BRIDGE_REPLAY_V1'
RESULT = 'MATH_ENGINE_QA04B_NONLINEAR_MODULAR_BRIDGE_RESULT_V1'


def _exact(obj, keys, reason):
    if type(obj) is not dict or set(obj) != set(keys):
        raise ValueError(reason)


def _coefficients(task):
    _exact(task, {'schema','polynomial','step','modulus','budget'}, 'QA04B_TASK_FIELDS')
    if task['schema'] != F06_REQUEST:
        raise ValueError('QA04B_REGISTERED_METHOD_REQUIRED')
    raw = task['polynomial']
    if type(raw) is not list or not raw:
        raise ValueError('QA04B_POLYNOMIAL_REQUIRED')
    coeff = []
    for pair in raw:
        if type(pair) is not list or len(pair) != 2 or any(type(x) is not int for x in pair):
            raise ValueError('QA04B_INTEGER_COEFFICIENT_ENCODING')
        if pair[1] != 1:
            raise ValueError('QA04B_ONLY_INTEGER_COEFFICIENTS')
        coeff.append(pair[0])
    if type(task['step']) is not int or task['step'] < 1 or type(task['modulus']) is not int or task['modulus'] < 2:
        raise ValueError('QA04B_STEP_MODULUS_DOMAIN')
    if type(task['budget']) is not int or task['budget'] < 1:
        raise ValueError('QA04B_POSITIVE_FOREGROUND_BUDGET')
    while len(coeff)>1 and coeff[-1]==0:
        coeff.pop()
    return coeff


def _num(x):
    return {'op':'num','sort':'Z','value':x}


def _poly_term(coeff):
    v={'op':'cast','to':'Z','arg':{'op':'var','name':'n'}}
    out=_num(coeff[-1])
    for c in reversed(coeff[:-1]):
        out={'op':'add','args':[{'op':'mul','args':[out,v]},_num(c)]}
    return out


def exact_source(task):
    p=_coefficients(task)
    return {'schema':IR,
            'signature':{'sorts':{'N':'natural','Z':'integer'},
                         'constants':{},'functions':{},'predicates':{}},
            'definitions':{},'parameters':{},'assumptions':{},
            'statement':{'op':'forall','var':'n','sort':'N',
                         'body':{'op':'congruent',
                                 'args':[_poly_term(p),_num(0)],
                                 'modulus':task['modulus']}}}


def _source_check(source, task):
    expected=exact_source(task)
    # Byte-independent normalized typed structure allows harmless binder renaming
    # while forbidding type/domain change, new assumptions and any weakened claim.
    original=compile_goal(source)
    replay_semantics(source,original)
    canonical=compile_goal(expected)
    if (original['semantics']['sorts'] != canonical['semantics']['sorts'] or
        original['semantics']['parameters'] or original['semantics']['assumptions'] or
        original['semantics']['statement'] != canonical['semantics']['statement'] or
        original['semantics']['definitions_expanded'] or
        original['source_schema'] != IR):
        raise ValueError('QA04B_TARGET_NOT_EXACT_REGISTERED_NATURAL_THEOREM')
    return digest(source)


def _evaluate(coeff,n):
    out=0
    for x in reversed(coeff):
        out=out*n+x
    return out


def _independent_newton_check(coeff,step,modulus):
    """Separate symbolic certificate: Newton reconstruction and residue cover.

    Shifted polynomial Q(X)=P(X+step)-P(X) is computed by binomial theorem.
    For all n in N, Q(n)=sum_j Delta^j Q(0)*binom(n,j).  Integer binomial
    coefficients, so divisibility of all Delta values certifies periodicity.
    """
    degree=len(coeff)-1
    diff=[0]*(degree+1)
    for i,c in enumerate(coeff):
        for j in range(i+1):
            diff[j]+=c*comb(i,j)*step**(i-j)
        diff[i]-=c
    while len(diff)>1 and diff[-1]==0:
        diff.pop()
    d=len(diff)-1
    values=[_evaluate(diff,x) for x in range(d+1)]
    forward=[]
    layer=values
    while layer:
        forward.append(layer[0])
        layer=[layer[j+1]-layer[j] for j in range(len(layer)-1)]
    # Independently reconstruct the polynomial coefficient-by-coefficient:
    # binom(X,j) = X(X-1)...(X-j+1)/j! over exact Q[X].
    rebuilt=[Fraction(0) for _ in range(d+1)]
    basis=[Fraction(1)]
    for j,c in enumerate(forward):
        for i,v in enumerate(basis):
            rebuilt[i]+=c*v
        if j<d:
            next_basis=[Fraction(0) for _ in range(len(basis)+1)]
            for i,v in enumerate(basis):
                next_basis[i]+=-Fraction(j,j+1)*v
                next_basis[i+1]+=Fraction(1,j+1)*v
            basis=next_basis
    if rebuilt!=[Fraction(v) for v in diff]:
        raise ValueError('QA04B_NEWTON_IDENTITY_NOT_RECONSTRUCTED')
    if any(x%modulus for x in forward):
        raise ValueError('QA04B_PERIODICITY_NOT_PROVED')
    residues=[]
    for r in range(step):
        if not (r&255):require_ram()
        val=_evaluate(coeff,r)
        if val%modulus:
            raise ValueError('QA04B_BASE_RESIDUE_NOT_PROVED:'+str(r))
        residues.append(val)
    return {'finite_difference_coefficients':forward,
            'difference_polynomial':diff,'residue_values':residues,
            'step':step,'modulus':modulus,
            'newton_reconstruction_exact':True,
            'all_residue_classes_covered':True}


def verify(certificate, engine):
    _exact(certificate, {'schema','source','task','f06_certificate',
                         'method_record_id','method_revision','method_checker_sha256',
                         'bridge_checker_sha256','basis','claim'}, 'QA04B_CERT_FIELDS')
    if certificate['schema'] != CERT or certificate['claim']!='PROVED':
        raise ValueError('QA04B_CERTIFICATE_SCHEMA')
    if certificate['bridge_checker_sha256']!=sha256(Path(__file__).read_bytes()).hexdigest():
        raise ValueError('QA04B_BRIDGE_CHECKER_STALE')
    from math_method_synthesis import _source_hash as f06_hash
    if certificate['method_checker_sha256'] != f06_hash():
        raise ValueError('QA04B_F06_PROOF_SOURCE_STALE')
    task=certificate['task']
    coeff=_coefficients(task)
    _source_check(certificate['source'],task)
    s=method_status(engine)
    if (s['disposition']!='CHECKED_METHOD_CURRENT' or
        s['record_id'] != certificate['method_record_id'] or
        s['method_revision'] != certificate['method_revision']):
        raise ValueError('QA04B_METHOD_NOT_CURRENT_OR_RETRACTED')
    f06=certificate['f06_certificate']
    if f06.get('request') != task:
        raise ValueError('QA04B_F06_REQUEST_SWAPPED')
    replay=f06_verify(None,f06)
    if replay.get('disposition')!='CERTIFIED_METHOD_SYNTHESIS_REPLAYED':
        raise ValueError('QA04B_F06_PROOF_REPLAY_FAILED')
    basis=_independent_newton_check(coeff,task['step'],task['modulus'])
    if basis!=certificate['basis']:
        raise ValueError('QA04B_BASE_OR_NEWTON_PROOF_FORGED')
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'scope':'EXACT_FORALL_NATURAL_INTEGER_COEFFICIENT_POLYNOMIAL_MODULAR_THEOREM',
            'source_sha256':digest(certificate['source']),
            'method_revision':s['method_revision'],'method_record_id':s['record_id'],
            'finite_difference_identity_reconstructed':True,
            'every_base_residue_checked':True,'quantifier_domain':'NATURAL',
            'source_current':True,'historical_proof_not_promoted_after_retraction':True}


def prove(request, engine):
    _exact(request,{'schema','source','task'},'QA04B_REQUEST_FIELDS')
    if request['schema']!=REQUEST:
        raise ValueError('QA04B_REQUEST_SCHEMA')
    task=request['task']
    coeff=_coefficients(task)
    _source_check(request['source'],task)
    current=method_status(engine)
    if current['disposition']!='CHECKED_METHOD_CURRENT':
        return {'schema':RESULT,'mathematical_disposition':'SOURCE_UNTRUSTED',
                'reason':'QA04B_CHECKED_METHOD_NOT_CURRENT'}
    native=f06_solve(None,task)
    if native.get('mathematical_disposition')!='PROVED' or 'certificate' not in native:
        return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                'reason':'QA04B_REGISTERED_F06_PROOF_NOT_AVAILABLE',
                'native_disposition':native.get('mathematical_disposition')}
    try:
        basis=_independent_newton_check(coeff,task['step'],task['modulus'])
    except ValueError as exc:
        return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                'reason':str(exc),'no_mathematical_conclusion':True}
    from math_method_synthesis import _source_hash as f06_hash
    certificate={'schema':CERT,'source':request['source'],'task':task,
                 'f06_certificate':native['certificate'],
                 'method_record_id':current['record_id'],
                 'method_revision':current['method_revision'],
                 'method_checker_sha256':f06_hash(),
                 'bridge_checker_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
                 'basis':basis,'claim':'PROVED'}
    checked=verify(certificate,engine)
    return {'schema':RESULT,'mathematical_disposition':'PROVED',
            'certificate':certificate,'replay':checked,
            'proof_authority':{'source_pinned':True,'native_method_current':True,
                               'exact_all_natural_numbers':True,
                               'independent_newton_reconstruction':True}}
