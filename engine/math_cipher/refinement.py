"""Proof-carrying refinement over a deliberately bounded, formal fragment.

The supplied Universal Refinement Equation motivates three root-checked duties:
prior-policy authorization; establishment of every surviving guarantee; goal
relative progress. This native implementation does NOT decide arbitrary program
semantics, authenticate external source claims, or implement exhaustive fair
search over all finite programs. It checks finite supplied paths and universal
exact-Q equalities for a typed affine algorithm family.

No eval/exec, no network, no file access, and no automatic mutation of the
Math Engine Cipher or its parent engines. The returned certified state is an
admissible endpoint for a separate transactional commit interface.
"""
from __future__ import annotations
from fractions import Fraction
from copy import deepcopy
import hashlib
import json
import re

TASK = 'MATH_ENGINE_REFINEMENT_TASK_V1'
CERT = 'MATH_ENGINE_REFINEMENT_CERT_V1'
STATE = 'MATH_ENGINE_REFINEMENT_STATE_V1'
MAX_CANDIDATES = 12
MAX_PATH = 8
MAX_RECORDS = 32
MAX_BYTES = 180000
NAME = re.compile(r'^[A-Za-z][A-Za-z0-9_.:-]{0,63}$')
PROOF_RULES = ['AUTHORIZED_BY_PRESTATE', 'REESTABLISH_ALL', 'PINNED_GOAL_ADVANCE']

class RefinementError(ValueError):
    pass

def require(ok, reason):
    if not ok:
        raise RefinementError(reason)

def canon(o):
    return json.dumps(o,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)

def sha(o):
    return hashlib.sha256(canon(o).encode('utf-8')).hexdigest()

def name(x):
    require(type(x) is str and NAME.fullmatch(x) is not None, 'REF_INVALID_NAME')
    return x

def keys(obj, expected, msg):
    require(type(obj) is dict and set(obj)==set(expected),msg)

def rational(v):
    require(type(v) is list and len(v)==2 and all(type(x) is int and abs(x).bit_length()<=256 for x in v)
            and 0<v[1] and v[0]==Fraction(v[0],v[1]).numerator
            and v[1]==Fraction(v[0],v[1]).denominator, 'REF_NONCANONICAL_RATIONAL')
    return Fraction(v[0],v[1])

def affine(obj):
    keys(obj,('kind','coefficients'),'REF_AFFINE_SHAPE')
    require(obj['kind']=='affine_Q' and type(obj['coefficients']) is list
            and len(obj['coefficients'])==2,'REF_AFFINE_KIND')
    return tuple(rational(x) for x in obj['coefficients'])

def exact_equal(a,b):
    """For all x in Q, a*x+b == c*x+d iff both coefficients agree."""
    return a==b

def evidence(e, verify_native):
    keys(e,('kind','source','version','location','scope','payload'),'REF_EVIDENCE_SHAPE')
    for k in ('source','version','location','scope'):
        require(type(e[k]) is str and 0<len(e[k])<=256,'REF_EVIDENCE_PROVENANCE')
    if e['kind']=='source_record':
        require(type(e['payload']) is str and len(e['payload'])<=4096,'REF_SOURCE_RECORD')
        # Source records establish only that a source has been recorded.
        return {'kind':'SOURCE_RECORD_ONLY','scope':e['scope']}
    if e['kind']=='native_certificate':
        require(type(e['payload']) is dict and e['payload'].get('schema')=='MATH_ENGINE_WEIGHTED_IBP_CERT_V1',
                'REF_NATIVE_CERTIFICATE_SCOPE')
        require(verify_native is not None, 'REF_NATIVE_VERIFIER_MISSING')
        receipt=verify_native(e['payload'])
        require(type(receipt) is dict and receipt.get('disposition')=='CERTIFIED_SOURCE_RELATION_REPLAYED',
                'REF_NATIVE_CERTIFICATE_REJECTED')
        return {'kind':'IBP_ORIGINAL_SOURCE_RELATION','scope':e['scope'],
                'source_certificate_sha256':e['payload']['sha256'],
                'native_verification':'CERTIFIED_SOURCE_RELATION_REPLAYED'}
    raise RefinementError('REF_EVIDENCE_KIND_UNSUPPORTED')

def validate_state(s,verify_native):
    keys(s,('schema','revision','algorithms','constraints','evidence','goal','guarantees','refiner'),'REF_STATE_SHAPE')
    require(s['schema']==STATE and type(s['revision']) is int and 0<=s['revision']<1000000,'REF_STATE_VERSION')
    require(type(s['algorithms']) is dict and len(s['algorithms'])<=MAX_RECORDS,'REF_ALGORITHMS_LIMIT')
    for k,v in s['algorithms'].items():
        name(k);affine(v)
    require(type(s['guarantees']) is dict and len(s['guarantees'])<=MAX_RECORDS,'REF_GUARANTEES_LIMIT')
    for k,c in s['guarantees'].items():
        name(k);keys(c,('algorithm','coefficients'),'REF_GUARANTEE_SHAPE')
        alg=name(c['algorithm'])
        require(alg in s['algorithms'],'REF_GUARANTEE_MISSING_ALGORITHM')
        require(type(c['coefficients']) is list and len(c['coefficients'])==2,'REF_GUARANTEE_COEFFICIENTS')
        expected=tuple(rational(x) for x in c['coefficients'])
        require(exact_equal(affine(s['algorithms'][alg]),expected),'REF_UNPROVEN_PROTECTED_GUARANTEE:'+k)
    c=s['constraints']
    keys(c,('mutable_algorithms','retirable_guarantees','allow_new_algorithms','allow_new_guarantees','allow_refiner_edit'),
         'REF_CONSTRAINTS_SHAPE')
    for k in ('mutable_algorithms','retirable_guarantees'):
        a=c[k]
        require(type(a) is list and len(a)<=MAX_RECORDS and all(type(v) is str and NAME.fullmatch(v) is not None for v in a)
                and len(a)==len(set(a)), 'REF_POLICY_SET')
    require(all(x in s['algorithms'] for x in c['mutable_algorithms']) and
            all(x in s['guarantees'] for x in c['retirable_guarantees']), 'REF_POLICY_TARGET_UNKNOWN')
    for k in ('allow_new_algorithms','allow_new_guarantees','allow_refiner_edit'):
        require(type(c[k]) is bool,'REF_POLICY_BOOLEAN')
    r=s['refiner']
    keys(r,('proposal_order',),'REF_REFINER_SHAPE')
    require(r['proposal_order'] in ('lex','reverse_lex'),'REF_REFINER_UNSUPPORTED')
    require(type(s['evidence']) is dict and len(s['evidence'])<=MAX_RECORDS,'REF_EVIDENCE_LIMIT')
    for k,e in s['evidence'].items():
        name(k);evidence(e,verify_native)
    g=s['goal'];keys(g,('targets',),'REF_GOAL_SHAPE')
    require(type(g['targets']) is list and 1<=len(g['targets'])<=MAX_RECORDS,'REF_GOAL_LIMIT')
    seen=set()
    for target in g['targets']:
        require(type(target) is dict and 'kind' in target,'REF_GOAL_TARGET')
        kind=target['kind']
        if kind=='affine_Q':
            keys(target,('kind','id','algorithm','coefficients'),'REF_AFFINE_GOAL')
            name(target['algorithm']);require(type(target['coefficients']) is list and len(target['coefficients'])==2,'REF_GOAL_RATIONAL')
            for v in target['coefficients']:rational(v)
        elif kind=='evidence_record':
            keys(target,('kind','id','record_id'),'REF_RECORD_GOAL');name(target['record_id'])
        elif kind=='refiner':
            keys(target,('kind','id','proposal_order'),'REF_REFINER_GOAL')
            require(target['proposal_order'] in ('lex','reverse_lex'),'REF_GOAL_REFINER_ORDER')
        else:raise RefinementError('REF_GOAL_KIND_UNSUPPORTED')
        name(target['id']);require(target['id'] not in seen,'REF_DUPLICATE_GOAL_ID');seen.add(target['id'])
    return True

def goal_ledger(s):
    result=[]
    for target in s['goal']['targets']:
        kind=target['kind'];ok=False
        if kind=='affine_Q':
            alg=s['algorithms'].get(target['algorithm'])
            if alg is not None:
                ok=exact_equal(affine(alg),tuple(rational(z) for z in target['coefficients']))
        elif kind=='evidence_record':ok=target['record_id'] in s['evidence']
        elif kind=='refiner':ok=s['refiner']['proposal_order']==target['proposal_order']
        result.append({'target_id':target['id'],'certified_complete':bool(ok),
                       'reason':'EXACT_GOAL_JUDGMENT' if ok else 'NO_ACCEPTED_GOAL_WITNESS'})
    return result

def _step(state, op, root_verify):
    require(type(op) is dict and 'kind' in op,'REF_STEP')
    k=op['kind'];c=state['constraints']
    if k=='set_affine':
        keys(op,('kind','id','algorithm'),'REF_STEP_SET_AFFINE');name(op['id'])
        require(op['id'] in state['algorithms'] and op['id'] in c['mutable_algorithms'],
                'REF_POLICY_ALGORITHM_NOT_MUTABLE')
        affine(op['algorithm'])
        state['algorithms'][op['id']]=deepcopy(op['algorithm'])
    elif k=='new_affine':
        keys(op,('kind','id','algorithm'),'REF_STEP_NEW_AFFINE');name(op['id'])
        require(c['allow_new_algorithms'] and op['id'] not in state['algorithms'], 'REF_POLICY_NEW_ALGORITHM')
        affine(op['algorithm']);state['algorithms'][op['id']]=deepcopy(op['algorithm'])
    elif k=='add_guarantee':
        keys(op,('kind','id','guarantee'),'REF_STEP_ADD_GUARANTEE');name(op['id'])
        require(c['allow_new_guarantees'] and op['id'] not in state['guarantees'],'REF_POLICY_ADD_GUARANTEE')
        state['guarantees'][op['id']]=deepcopy(op['guarantee'])
    elif k=='retire_guarantee':
        keys(op,('kind','id'),'REF_STEP_RETIRE');name(op['id'])
        require(op['id'] in c['retirable_guarantees'] and op['id'] in state['guarantees'],
                'REF_POLICY_UNAUTHORIZED_RETIREMENT')
        del state['guarantees'][op['id']]
        state['constraints']['retirable_guarantees'].remove(op['id'])
    elif k=='add_evidence':
        keys(op,('kind','id','record'),'REF_STEP_EVIDENCE');name(op['id'])
        require(op['id'] not in state['evidence'],'REF_EVIDENCE_DUPLICATE')
        evidence(op['record'],root_verify)
        state['evidence'][op['id']]=deepcopy(op['record'])
    elif k=='set_refiner':
        keys(op,('kind','proposal_order'),'REF_STEP_REFINER')
        require(c['allow_refiner_edit'] and op['proposal_order'] in ('lex','reverse_lex'),
                'REF_POLICY_REFINER_IMMUTABLE')
        state['refiner']={'proposal_order':op['proposal_order']}
    else:raise RefinementError('REF_UNSUPPORTED_CHANGE_KIND')
    require(len(state['algorithms'])<=MAX_RECORDS and len(state['guarantees'])<=MAX_RECORDS
            and len(state['evidence'])<=MAX_RECORDS,'REF_STATE_RESOURCE_LIMIT')
    # Important: the proposal may never directly edit constraints or goals.
    return state

def check_path(start, candidate, root_verify, stage):
    keys(candidate,('id','steps','witness'),'REF_CANDIDATE_SHAPE')
    name(candidate['id'])
    steps=candidate['steps']
    require(type(steps) is list and 1<=len(steps)<=MAX_PATH,'REF_PATH_LENGTH')
    require(len(canon(candidate).encode('utf-8'))<=stage,'REF_STAGE_ENCODING_BUDGET')
    wit=candidate['witness']
    keys(wit,('judgments','step_commitments'),'REF_PATH_WITNESS')
    require(wit['judgments']==PROOF_RULES,'REF_TRIPLE_JUDGMENT_MISSING')
    require(type(wit['step_commitments']) is list and len(wit['step_commitments'])==len(steps),
            'REF_PRESERVATION_WITNESS_LENGTH')
    current=deepcopy(start);trace=[]
    for idx,op in enumerate(steps):
        previous=deepcopy(current)
        _step(current,op,root_verify)
        # Retirement scopes were granted in the PRE-step policy. It may not
        # modify the goal or grant itself a new permission.
        require(current['goal']==start['goal'],'REF_POLICY_SELF_AUTHORIZATION_GOAL_CHANGE')
        require(current['constraints']['mutable_algorithms']==previous['constraints']['mutable_algorithms']
                and all(current['constraints'][k]==previous['constraints'][k]
                        for k in ('allow_new_algorithms','allow_new_guarantees','allow_refiner_edit')),
                'REF_POLICY_SELF_AUTHORIZATION_MUTATION')
        all_committed=sorted(current['guarantees'])
        require(wit['step_commitments'][idx]==all_committed,'REF_INCOMPLETE_PRESERVATION_WITNESS')
        validate_state(current,root_verify)
        trace.append({'step':idx,'kind':op['kind'],'authorization':'PRE_STEP_POLICY_CHECKED',
                      'reestablished':all_committed,'guarantee_proof':'EXACT_AFFINE_COEFFICIENT_IDENTITY',
                      'endpoint_digest':sha(current)})
    initial=goal_ledger(start);final=goal_ledger(current)
    before=sum(g['certified_complete'] for g in initial)
    after=sum(g['certified_complete'] for g in final)
    require(after>before,'REF_NO_PINNED_GOAL_ADVANCE')
    current['revision']+=len(steps)
    result={'candidate_id':candidate['id'],'endpoint':current,'endpoint_hash':sha(current),
            'trace':trace,'goal_before':initial,'goal_after':final,
            'progress':after-before,'completed':after==len(final),
            'unresolved':[x['target_id'] for x in final if not x['certified_complete']]}
    return result

def _derive(task,root_verify):
    keys(task,('schema','action','stage_budget','state','candidates'),'REF_TASK_SHAPE')
    require(task['schema']==TASK and task['action']=='search','REF_TASK_SCHEMA')
    budget=task['stage_budget']
    require(type(budget) is int and 256<=budget<=32768,'REF_STAGE_LIMIT')
    require(len(canon(task).encode('utf-8'))<=MAX_BYTES,'REF_TASK_BYTES_LIMIT')
    validate_state(task['state'],root_verify)
    cand=task['candidates']
    require(type(cand) is list and 1<=len(cand)<=MAX_CANDIDATES,'REF_CANDIDATE_LIMIT')
    require(len({c.get('id') for c in cand if type(c) is dict})==len(cand),
            'REF_CANDIDATE_IDS')
    accepted=[];rejected=[]
    for candidate in cand:
        try:
            accepted.append(check_path(task['state'],candidate,root_verify,budget))
        except (RefinementError,ValueError,OverflowError,TypeError,KeyError) as err:
            rejected.append({'candidate_id':candidate.get('id','INVALID') if type(candidate) is dict else 'INVALID',
                             'reason':str(err)})
    # Root priority is immutable: any completed path > any progress > hold.
    # Candidate-refiner preferences may only break ties.
    reverse=task['state']['refiner']['proposal_order']=='reverse_lex'
    accepted.sort(key=lambda x:x['candidate_id'],reverse=reverse)
    accepted.sort(key=lambda x:(not x['completed'],-x['progress'],len(x['trace'])))
    selected=accepted[0] if accepted else None
    report={'schema':'MATH_ENGINE_REFINEMENT_REPORT_V1',
            'disposition':'CERTIFIED_PATH_SELECTED' if selected else 'HOLD_NO_CERTIFIED_ADVANCE',
            'base_state_sha256':sha(task['state']),
            'selected':selected,'rejected':rejected,
            'unresolved':selected['unresolved'] if selected else
                  [x['target_id'] for x in goal_ledger(task['state']) if not x['certified_complete']],
            'scope':'EXACT_Q_AFFINE_TOTAL_CORRECTNESS_AND_REPLAYED_BANANA_ORIGINAL_SOURCE_CERTIFICATES',
            'search_scope':'FINITE_SUPPLIED_CANDIDATES_ONLY_NOT_FAIR_GLOBAL_ENUMERATION',
            'root_checker':'NATIVE_FIXED_CHECKER_CANDIDATE_MAY_NOT_MODIFY_ROOT'}
    return report

def operate(task,root_verify):
    try:
        result=_derive(task,root_verify)
        cert={'schema':CERT,'task':deepcopy(task),'report':result,
              'meaning':'Finite supplied proof-carrying refinement path. Exact Q-affine and scoped native source certificates only.'}
        cert['sha256']=sha(cert)
        return {'disposition':result['disposition'],'report':result,'certificate':cert}
    except (RefinementError,ValueError,OverflowError,TypeError,KeyError,RecursionError) as err:
        return {'disposition':'FAIL_CLOSED','reason':str(err),'no_mathematical_conclusion':True}

def replay(cert,root_verify):
    try:
        keys(cert,('schema','task','report','meaning','sha256'),'REF_CERTIFICATE_SHAPE')
        require(cert['schema']==CERT and cert['meaning']==
                'Finite supplied proof-carrying refinement path. Exact Q-affine and scoped native source certificates only.',
                'REF_CERTIFICATE_SCHEMA')
        require(sha({k:v for k,v in cert.items() if k!='sha256'})==cert['sha256'],
                'REF_CERTIFICATE_HASH')
        # In the replay route, re-evaluate every submitted proof path, including
        # the supposed winner, all protected guarantees, and each original
        # source certificate, rather than trusting the submitter's report.
        actual=_derive(cert['task'],root_verify)
        require(actual==cert['report'],'REF_CERTIFICATE_PROOF_OR_SELECTION_MISMATCH')
        return {'disposition':'CERTIFIED_REFINEMENT_REPLAYED',
                'sha256':cert['sha256'],'selected':actual['selected']['candidate_id'] if actual['selected'] else None,
                'scope':actual['scope'],'no_general_program_semantics_claim':True}
    except (RefinementError,ValueError,OverflowError,TypeError,KeyError,RecursionError) as err:
        return {'disposition':'REJECTED_INVALID_REFINEMENT_CERTIFICATE','reason':str(err),
                'no_mathematical_conclusion':True}
