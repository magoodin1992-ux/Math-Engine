"""QA04b/QA03/QA06: proof-carrying residue/stride induction over naturals.

Mathematical rule, for start=b>=0, stride=m>=1 and an interpreted P(n):
  P(b), ..., P(b+m-1),
  forall n:N. ((n>=b AND P(n)) -> P(n+m))
  ---------------------------------------------------
  forall n:N. (n>=b -> P(n)) [b>0], or forall n:N. P(n) [b=0].

Soundness: every n>=b has a unique representation b+r+qm with 0<=r<m,
q>=0. This is the well-ordering/Euclidean-division induction principle.
All inputs are exactly typed IR sources. The independent checker reconstructs
all m+1 proof obligations and replays their current certifiers. Search or a
claimed solver status is never proof authority. No unattended runner.
"""
from __future__ import annotations
from copy import deepcopy
from hashlib import sha256
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_memory_guard import require_ram
from math_arithmetic_sequent import _source as legacy_source, _check as legacy_check
from math_quantified_instance_checker import CERT as QINST_CERT, verify as check_qinst
from math_arithmetic_goal_reduction import CERT as REDUCE_CERT, verify as check_reduction
from math_presburger_qe import solve as presburger_solve
from math_presburger_qe_checker import verify as presburger_check

REQUEST = 'MATH_ENGINE_QA04B_STRIDE_INDUCTION_REQUEST_V1'
CERT = 'MATH_ENGINE_QA04B_STRIDE_INDUCTION_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04B_STRIDE_INDUCTION_REPLAY_V1'
RESULT = 'MATH_ENGINE_QA04B_STRIDE_INDUCTION_RESULT_V1'


def need(ok, error):
    if not ok:
        raise ValueError(error)


def exact(obj, fields, error):
    need(type(obj) is dict and set(obj) == set(fields), error)


def proof_source(proof):
    need(type(proof) is dict, 'INDUCTION_PROOF_OBJECT_REQUIRED')
    schema = proof.get('schema')
    if schema in (CERT, QINST_CERT, REDUCE_CERT):
        return proof['target']
    return legacy_source(proof)


def replay_proof(proof, engine):
    schema = proof.get('schema')
    if schema == CERT:
        return verify(proof, engine)
    if schema == QINST_CERT:
        return check_qinst(proof, engine)
    if schema == REDUCE_CERT:
        return check_reduction(proof, engine)
    return legacy_check(proof, engine)


def checked_source(source):
    comp = compile_goal(source)
    replay_semantics(source, comp)
    need(not source['definitions'] and not source['parameters'] and not source['assumptions']
         and not comp['semantics']['parameters'], 'INDUCTION_REQUIRES_UNCONDITIONAL_CLOSED_IR')
    need(not any(source['signature'][key] for key in ('functions', 'predicates', 'constants')),
         'INDUCTION_UNINTERPRETED_SYMBOLS_OPEN')
    need(all(v in ('natural','integer','positive_integer','rational')
             for v in source['signature']['sorts'].values()),
         'INDUCTION_NON_ARITHMETIC_SORT')
    return source


def subst(value, name, term, hidden=False):
    require_ram()
    if type(value) is list:
        return [subst(v,name,term,hidden) for v in value]
    if type(value) is not dict:
        return value
    if value.get('op')=='var' and value.get('name')==name and not hidden:
        return deepcopy(term)
    if value.get('op') in ('forall','exists'):
        result={k:deepcopy(v) for k,v in value.items() if k not in ('body','domain')}
        if 'domain' in value:
            result['domain']=subst(value['domain'],name,term,hidden)
        result['body']=subst(value['body'],name,term,hidden or value['var']==name)
        return result
    return {k:subst(v,name,term,hidden) for k,v in value.items()}


def obligation_sources(target, start, stride):
    checked_source(target)
    need(type(start) is int and start >= 0 and type(stride) is int and stride > 0,
         'INDUCTION_NONNEGATIVE_START_POSITIVE_STRIDE_REQUIRED')
    head=target['statement']
    need(type(head) is dict and head.get('op')=='forall' and
         set(head)=={'op','var','sort','body'} and
         target['signature']['sorts'].get(head['sort'])=='natural',
         'INDUCTION_NATURAL_UNRESTRICTED_TOP_BINDER_REQUIRED')
    name=head['var']; sort=head['sort']
    v={'op':'var','name':name}
    def num(n):return {'op':'num','sort':sort,'value':n}
    guard={'op':'ge','args':[deepcopy(v),num(start)]}
    if start:
        stated=head['body']
        need(type(stated) is dict and stated.get('op')=='implies' and
             stated.get('args',[None])[0]==guard and len(stated.get('args',[]))==2,
             'INDUCTION_START_GUARD_MUST_BE_EXACT')
        property_formula=stated['args'][1]
    else:
        property_formula=head['body']
    # Typed IR preflight above rules out free and ill-sorted variables; repeated
    # term substitution only changes the originally bound outer variable.
    frame={k:deepcopy(target[k]) for k in ('schema','signature','definitions','parameters','assumptions')}
    bases=[]
    for delta in range(stride):
        require_ram()
        formula=subst(property_formula,name,num(start+delta))
        item={**frame,'statement':formula}
        checked_source(item)
        bases.append(item)
    advanced={'op':'add','args':[deepcopy(v),num(stride)]}
    next_property=subst(property_formula,name,advanced)
    antecedent=({'op':'and','args':[guard,deepcopy(property_formula)]}
                if start else deepcopy(property_formula))
    step={**frame,'statement':{'op':'forall','var':name,'sort':sort,
          'body':{'op':'implies','args':[antecedent,next_property]}}}
    checked_source(step)
    return bases,step


def verify(certificate, engine):
    exact(certificate,{'schema','target','start','stride','base_proofs','step_proof',
                        'checker_sha256','claim'},'INDUCTION_CERT_FIELDS')
    need(certificate['schema']==CERT and certificate['claim']=='PROVED',
         'INDUCTION_CERT_CLAIM')
    need(certificate['checker_sha256']==sha256(Path(__file__).read_bytes()).hexdigest(),
         'INDUCTION_CHECKER_SOURCE_STALE')
    bases,step=obligation_sources(certificate['target'],certificate['start'],certificate['stride'])
    supplied=certificate['base_proofs']
    need(type(supplied) is list and len(supplied)==len(bases),
         'INDUCTION_INCOMPLETE_BASE_RESIDUE_COVERAGE')
    for i,(proof,required) in enumerate(zip(supplied,bases)):
        require_ram()
        need(proof_source(proof)==required, 'INDUCTION_BASE_SOURCE_OR_TYPE_MISMATCH')
        replay=replay_proof(proof,engine)
        need(replay.get('mathematical_disposition')=='PROVED',
             'INDUCTION_BASE_NOT_INDEPENDENTLY_PROVED')
    need(proof_source(certificate['step_proof'])==step,
         'INDUCTION_STEP_SOURCE_OR_TYPE_MISMATCH')
    step_replay=replay_proof(certificate['step_proof'],engine)
    need(step_replay.get('mathematical_disposition')=='PROVED',
         'INDUCTION_STEP_NOT_INDEPENDENTLY_PROVED')
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'trusted_rule':'WELL_FOUNDED_NATURAL_STRIDE_INDUCTION',
            'target_sha256':digest(certificate['target']),
            'base_count':len(bases),'start':certificate['start'],
            'stride':certificate['stride'],
            'all_bases_and_step_independently_replayed':True,
            'integer_euclidean_division_covers_all_n_ge_start':True,
            'exact_binder_sort_and_assumptions':True,'external_lean_verified':False}


def _presburger_attempt(source):
    if any(v not in ('natural','integer','positive_integer')
           for v in source['signature']['sorts'].values()):
        return None
    try:
        proof=presburger_solve(source)
        replay=presburger_check(proof)
    except (ValueError,TypeError,OverflowError) as error:
        if 'RESOURCE_DEFERRED' in str(error):
            raise
        return None
    return proof if replay.get('mathematical_disposition')=='PROVED' else None


def prove(request,engine):
    exact(request,{'schema','target','start','stride','base_proofs','step_proof',
                   'auto_discharge'}, 'INDUCTION_REQUEST_FIELDS')
    need(request['schema']==REQUEST and type(request['auto_discharge']) is bool,
         'INDUCTION_REQUEST_SCHEMA')
    bases,step=obligation_sources(request['target'],request['start'],request['stride'])
    supplied=request['base_proofs']
    need(type(supplied) is list and len(supplied)==len(bases),
         'INDUCTION_REQUEST_BASE_SLOTS_REQUIRED')
    proofs=[]
    missing=[]
    for i,source in enumerate(bases):
        require_ram()
        proof=supplied[i]
        if proof is None and request['auto_discharge']:
            proof=_presburger_attempt(source)
        if proof is None:
            missing.append({'base_residue':i,'obligation':source})
        else:
            need(proof_source(proof)==source,'INDUCTION_SUPPLIED_BASE_MISMATCH')
            need(replay_proof(proof,engine).get('mathematical_disposition')=='PROVED',
                 'INDUCTION_SUPPLIED_BASE_UNPROVED')
        proofs.append(proof)
    step_proof=request['step_proof']
    if step_proof is None and request['auto_discharge']:
        step_proof=_presburger_attempt(step)
    if step_proof is None:
        missing.append({'step':'forall n>=start. P(n) implies P(n+stride)',
                        'obligation':step})
    else:
        need(proof_source(step_proof)==step,'INDUCTION_SUPPLIED_STEP_MISMATCH')
        need(replay_proof(step_proof,engine).get('mathematical_disposition')=='PROVED',
             'INDUCTION_SUPPLIED_STEP_UNPROVED')
    if missing:
        return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                'exact_root_sha256':digest(request['target']),
                'open_obligations':missing,'no_inference_from_failed_search':True,
                'explicit_foreground_request':True}
    cert={'schema':CERT,'target':request['target'],'start':request['start'],
          'stride':request['stride'],'base_proofs':proofs,'step_proof':step_proof,
          'checker_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),'claim':'PROVED'}
    replay=verify(cert,engine)
    return {'schema':RESULT,'mathematical_disposition':'PROVED','certificate':cert,
            'replay':replay,'explicit_foreground_request':True}
