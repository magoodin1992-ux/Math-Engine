"""Exact-goal, foreground research checkpoint for induction and reasoning DAGs.

No scheduler or unattended execution. Hashes protect corruption, not proof
truth. The only proof authority is independent replay of the complete current
induction or reasoning graph certificate at each inspect/resume.
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
from math_goal_ir import compile_goal,digest,canonical
from math_arithmetic_semantics import replay_semantics
from math_quantified_induction import CERT as IND_CERT,verify as check_ind
from math_arithmetic_reasoning_graph import CERT as GRAPH_CERT,verify as check_graph

STEP='MATH_ENGINE_QA06_INDUCTIVE_REASONING_STEP_V1'
INSPECT='MATH_ENGINE_QA06_INDUCTIVE_REASONING_INSPECT_V1'
CHECKPOINT='MATH_ENGINE_QA06_INDUCTIVE_REASONING_CHECKPOINT_V1'
RESULT='MATH_ENGINE_QA06_INDUCTIVE_REASONING_RESULT_V1'


def need(ok,why):
    if not ok:raise ValueError(why)


def exact(x,fields,why):
    need(type(x) is dict and set(x)==set(fields),why)


def seal(x):return sha256(canonical(x).encode('utf-8')).hexdigest()


def version():return sha256(Path(__file__).read_bytes()).hexdigest()


def revision(engine):
    return engine.shared_knowledge_revision() if engine is not None else None


def replay(proof,engine):
    need(type(proof) is dict,'INDUCTIVE_FRONTIER_PROOF_REQUIRED')
    schema=proof.get('schema')
    need(schema in (IND_CERT,GRAPH_CERT),'INDUCTIVE_FRONTIER_UNSUPPORTED_PROOF')
    return (check_ind(proof,engine) if schema==IND_CERT else check_graph(proof,engine))


def inspect(goal,checkpoint,engine):
    exact(checkpoint,{'schema','goal','root_sha256','checker_sha256','opened_revision',
                      'history','proof','status','sha256'},'INDUCTIVE_FRONTIER_CHECKPOINT_FIELDS')
    need(checkpoint['schema']==CHECKPOINT and checkpoint['checker_sha256']==version(),
         'INDUCTIVE_FRONTIER_CHECKER_STALE')
    comp=compile_goal(goal);replay_semantics(goal,comp)
    need(not comp['semantics']['parameters'] and goal==checkpoint['goal'] and
         digest(goal)==checkpoint['root_sha256'], 'INDUCTIVE_FRONTIER_CHANGED_ROOT')
    need(checkpoint['sha256']==seal({k:v for k,v in checkpoint.items() if k!='sha256'}),
         'INDUCTIVE_FRONTIER_CORRUPT_CHECKPOINT')
    history=checkpoint['history']
    need(type(history) is list and len(history)>0 and
         all(type(h) is dict and set(h)=={'allocation','note','proof_sha256','state'} and
             type(h['allocation']) is int and h['allocation']>0 and
             type(h['note']) is str and h['state'] in ('UNRESOLVED','PROVED')
             for h in history),'INDUCTIVE_FRONTIER_INVALID_HISTORY')
    if checkpoint['proof'] is None:
        need(checkpoint['status']=='UNRESOLVED' and history[-1]['state']=='UNRESOLVED' and
             history[-1]['proof_sha256'] is None,'INDUCTIVE_FRONTIER_FORGED_CLOSURE')
        state='UNRESOLVED'
    else:
        p=checkpoint['proof']
        need(p.get('target')==goal and checkpoint['status']=='PROVED' and
             history[-1]['state']=='PROVED' and history[-1]['proof_sha256']==seal(p),
             'INDUCTIVE_FRONTIER_PROOF_ROOT_MISMATCH')
        state=replay(p,engine)['mathematical_disposition']
        need(state=='PROVED','INDUCTIVE_FRONTIER_PROOF_NOT_CURRENT')
    return {'schema':RESULT,'mathematical_disposition':state,
            'exact_root_sha256':digest(goal),'independent_replay':state=='PROVED',
            'allocated_budget_total':sum(h['allocation'] for h in history),
            'allocation_is_not_cpu_measurement':True,
            'opened_revision':checkpoint['opened_revision'],
            'current_revision':revision(engine),'no_automatic_execution':True}


def step(request,engine):
    need(type(request) is dict and set(request) in (
        {'schema','goal','allocation','note'},
        {'schema','goal','allocation','note','candidate'},
        {'schema','goal','allocation','note','previous'},
        {'schema','goal','allocation','note','candidate','previous'}),
        'INDUCTIVE_FRONTIER_REQUEST_FIELDS')
    need(request['schema']==STEP and type(request['allocation']) is int and
         request['allocation']>0 and type(request['note']) is str,
         'INDUCTIVE_FRONTIER_REQUEST_SCHEMA')
    goal=request['goal'];comp=compile_goal(goal);replay_semantics(goal,comp)
    need(not comp['semantics']['parameters'],'INDUCTIVE_FRONTIER_GOAL_NOT_CLOSED')
    old=request.get('previous')
    if old is not None:
        need(inspect(goal,old,engine)['mathematical_disposition']=='UNRESOLVED',
             'INDUCTIVE_FRONTIER_ALREADY_PROVED')
        history=list(old['history']);rev=old['opened_revision']
    else:
        history=[];rev=revision(engine)
    proof=request.get('candidate')
    if proof is None:
        state='UNRESOLVED'
    else:
        need(proof.get('target')==goal,'INDUCTIVE_FRONTIER_CANDIDATE_CHANGED_GOAL')
        state=replay(proof,engine)['mathematical_disposition']
        need(state=='PROVED','INDUCTIVE_FRONTIER_UNPROVED_CANDIDATE')
    history.append({'allocation':request['allocation'],'note':request['note'],
                    'proof_sha256':seal(proof) if proof is not None else None,
                    'state':state})
    cp={'schema':CHECKPOINT,'goal':goal,'root_sha256':digest(goal),
        'checker_sha256':version(),'opened_revision':rev,
        'history':history,'proof':proof,'status':state}
    cp['sha256']=seal(cp)
    checked=inspect(goal,cp,engine)
    return {'schema':RESULT,'mathematical_disposition':state,
            'checkpoint':cp,'replay':checked,'no_background_execution':True}
