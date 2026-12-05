"""QA-06 manually resumed, exact-goal checkpoints for constructed witnesses.

A checkpoint is an integrity record, not proof authority. Inspection always
replays the latest independently checked recurrence certificate. No scheduler.
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
from math_goal_ir import compile_goal,digest,canonical
from math_arithmetic_semantics import replay_semantics
from math_constructive_induction_checker import CERT,verify

STEP='MATH_ENGINE_QA06_CONSTRUCTIVE_INDUCTION_STEP_V1'
INSPECT='MATH_ENGINE_QA06_CONSTRUCTIVE_INDUCTION_INSPECT_V1'
CHECKPOINT='MATH_ENGINE_QA06_CONSTRUCTIVE_INDUCTION_CHECKPOINT_V1'
RESULT='MATH_ENGINE_QA06_CONSTRUCTIVE_INDUCTION_RESULT_V1'


def need(ok,error):
    if not ok:raise ValueError(error)


def exact(obj,fields,error):
    need(type(obj) is dict and set(obj)==set(fields),error)


def seal(item):
    return sha256(canonical(item).encode('utf-8')).hexdigest()


def current():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def revision(engine):
    return engine.shared_knowledge_revision() if engine is not None else None


def inspect(goal,cp,engine):
    exact(cp,{'schema','goal','root_sha256','source_pin','opened_revision',
              'history','certificate','status','sha256'},'CI_FRONTIER_FIELDS')
    need(cp['schema']==CHECKPOINT and cp['source_pin']==current(), 'CI_FRONTIER_STALE')
    replay_semantics(goal,compile_goal(goal))
    need(cp['goal']==goal and cp['root_sha256']==digest(goal),'CI_FRONTIER_CHANGED_GOAL')
    need(cp['sha256']==seal({k:v for k,v in cp.items() if k!='sha256'}),
         'CI_FRONTIER_BAD_HASH')
    history=cp['history']
    need(type(history) is list and bool(history) and
         all(type(h) is dict and set(h)=={'allocation','note','certificate_sha256','status'}
             and type(h['allocation']) is int and h['allocation']>0 and
             type(h['note']) is str and h['status'] in ('PROVED','UNRESOLVED')
             for h in history),'CI_FRONTIER_BAD_HISTORY')
    certificate=cp['certificate']
    if certificate is None:
        need(cp['status']=='UNRESOLVED' and history[-1]['status']=='UNRESOLVED'
             and history[-1]['certificate_sha256'] is None,'CI_FRONTIER_FORGED_PROVED')
        status='UNRESOLVED'
    else:
        need(type(certificate) is dict and certificate.get('schema')==CERT
             and certificate.get('target')==goal and cp['status']=='PROVED'
             and history[-1]['status']=='PROVED'
             and history[-1]['certificate_sha256']==seal(certificate),
             'CI_FRONTIER_WRONG_CERTIFICATE')
        status=verify(certificate,engine)['mathematical_disposition']
        need(status=='PROVED','CI_FRONTIER_SOURCE_PROOF_REVOKED')
    return {'schema':RESULT,'mathematical_disposition':status,
            'exact_goal_sha256':digest(goal),'current_knowledge_revision':revision(engine),
            'opened_revision':cp['opened_revision'],
            'allocated_units':sum(h['allocation'] for h in history),
            'allocation_not_measured_cpu':True,
            'independently_replayed':certificate is not None,
            'manual_foreground_only':True}


def step(request,engine):
    allowed={'schema','goal','allocation','note'}
    need(type(request) is dict and allowed <= set(request)
         and set(request)<=allowed | {'previous','candidate'},'CI_FRONTIER_REQUEST_FIELDS')
    need(request['schema']==STEP and type(request['allocation']) is int
         and request['allocation']>0 and type(request['note']) is str,
         'CI_FRONTIER_REQUEST_SCHEMA')
    goal=request['goal']; replay_semantics(goal,compile_goal(goal))
    before=request.get('previous')
    if before is None:
        history=[];opened=revision(engine)
    else:
        need(inspect(goal,before,engine)['mathematical_disposition']=='UNRESOLVED',
             'CI_FRONTIER_CANNOT_REOPEN_PROVED')
        history=list(before['history']);opened=before['opened_revision']
    candidate=request.get('candidate')
    if candidate is None:
        status='UNRESOLVED'
    else:
        need(type(candidate) is dict and candidate.get('schema')==CERT
             and candidate.get('target')==goal,'CI_FRONTIER_CANDIDATE_GOAL')
        status=verify(candidate,engine)['mathematical_disposition']
        need(status=='PROVED','CI_FRONTIER_INVALID_CANDIDATE')
    history.append({'allocation':request['allocation'],'note':request['note'],
                    'certificate_sha256':seal(candidate) if candidate is not None else None,
                    'status':status})
    cp={'schema':CHECKPOINT,'goal':goal,'root_sha256':digest(goal),
        'source_pin':current(),'opened_revision':opened,'history':history,
        'certificate':candidate,'status':status}
    cp['sha256']=seal(cp)
    checked=inspect(goal,cp,engine)
    return {'schema':RESULT,'mathematical_disposition':status,'checkpoint':cp,
            'replay':checked,'manual_foreground_only':True}
