"""QA06 explicit, goal-pinned foreground frontier for quantified instantiations.

Separate schema/source authority from existing revision-pinned QA06 checkpoints.
This is NOT a scheduler or automatic solver. Each step is a user-initiated call.
A candidate succeeds only after the current quantified-instance proof checker
replays its originating theorem through the original registered authority.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
from math_goal_ir import compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_quantified_instance_checker import CERT as INSTANCE_CERT, verify as check_instance

STEP='MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_STEP_V1'
INSPECT='MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_INSPECT_V1'
CHECKPOINT='MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_CHECKPOINT_V1'
RESULT='MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_RESULT_V1'


def need(ok,code):
    if not ok: raise ValueError(code)


def exact(x,keys,code):
    need(type(x) is dict and set(x)==set(keys),code)


def hash_obj(obj):
    return hashlib.sha256(json.dumps(obj,sort_keys=True,separators=(',',':'),
        ensure_ascii=False,allow_nan=False).encode('utf-8')).hexdigest()


def self_hash():
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def exact_goal(goal):
    c=compile_goal(goal)
    replay_semantics(goal,c)
    need(not c['semantics']['parameters'], 'QA06_QUANTIFIED_OPEN_PARAMETERS')
    return digest(goal)


def inspect(goal, checkpoint, engine):
    exact(checkpoint,{'schema','goal','root_sha256','checker_sha256',
                     'opened_at_revision','history','proof','status','open_obligations','sha256'},
          'QA06_QUANTIFIED_CHECKPOINT_FIELDS')
    need(checkpoint['schema']==CHECKPOINT and checkpoint['checker_sha256']==self_hash(),
         'QA06_QUANTIFIED_CHECKPOINT_OR_CHECKER_STALE')
    need(goal==checkpoint['goal'] and exact_goal(goal)==checkpoint['root_sha256'],
         'QA06_QUANTIFIED_CHANGED_ROOT')
    need(checkpoint['sha256']==hash_obj({k:v for k,v in checkpoint.items() if k!='sha256'}),
         'QA06_QUANTIFIED_CHECKPOINT_CORRUPT')
    hist=checkpoint['history']
    need(type(hist) is list and hist and
         all(type(h) is dict and set(h)=={'allocation','note','candidate_sha256','state'} and
             type(h['allocation']) is int and h['allocation']>0 and
             type(h['note']) is str and h['state'] in ('UNRESOLVED','PROVED')
             for h in hist), 'QA06_QUANTIFIED_HISTORY_INVALID')
    need(type(checkpoint['opened_at_revision']) is int and
         checkpoint['opened_at_revision']>=0,'QA06_QUANTIFIED_REVISION_INVALID')
    if checkpoint['proof'] is None:
        need(checkpoint['status']=='UNRESOLVED' and checkpoint['open_obligations']==
             ['CHECKED_QUANTIFIED_INSTANCE_NOT_YET_SUPPLIED'] and
             hist[-1]['state']=='UNRESOLVED' and hist[-1]['candidate_sha256'] is None,
             'QA06_QUANTIFIED_FALSE_CLOSURE')
        state='UNRESOLVED'
    else:
        proof=checkpoint['proof']
        need(type(proof) is dict and proof.get('schema')==INSTANCE_CERT and
             proof.get('target')==goal and checkpoint['open_obligations']==[] and
             hist[-1]['state']=='PROVED' and hist[-1]['candidate_sha256']==hash_obj(proof),
             'QA06_QUANTIFIED_PROOF_ROOT_OR_HISTORY_FORGED')
        state=check_instance(proof,engine)['mathematical_disposition']
        need(state=='PROVED' and checkpoint['status']==state,
             'QA06_QUANTIFIED_CURRENT_CERTIFICATE_NOT_PROVED')
    return {'schema':RESULT,'mathematical_disposition':state,
            'exact_goal_sha256':digest(goal),'current_independent_replay':
            checkpoint['proof'] is not None,
            'allocated_budget_total':sum(h['allocation'] for h in hist),
            'allocation_is_not_measured_cpu_work':True,
            'current_nrh_revision':engine.shared_knowledge_revision(),
            'original_revision':checkpoint['opened_at_revision'],
            'automatic_execution':False}


def step(req, engine):
    need(type(req) is dict and set(req) in (
        {'schema','goal','allocation','note'},
        {'schema','goal','allocation','note','candidate'},
        {'schema','goal','allocation','note','previous'},
        {'schema','goal','allocation','note','candidate','previous'}),
        'QA06_QUANTIFIED_STEP_FIELDS')
    need(req['schema']==STEP and type(req['allocation']) is int and
         req['allocation']>0 and type(req['note']) is str,
         'QA06_QUANTIFIED_STEP_SCHEMA')
    goal=req['goal']; root=exact_goal(goal)
    previous=req.get('previous')
    if previous is not None:
        result=inspect(goal,previous,engine)
        need(result['mathematical_disposition']=='UNRESOLVED',
             'QA06_QUANTIFIED_ALREADY_COMPLETED')
        history=list(previous['history'])
        revision=previous['opened_at_revision']
    else:
        history=[]
        revision=engine.shared_knowledge_revision()
    proof=req.get('candidate')
    if proof is None:
        state='UNRESOLVED';open_items=['CHECKED_QUANTIFIED_INSTANCE_NOT_YET_SUPPLIED']
    else:
        need(type(proof) is dict and proof.get('schema')==INSTANCE_CERT and
             proof.get('target')==goal,'QA06_QUANTIFIED_CANDIDATE_TARGET_SWAP')
        state=check_instance(proof,engine)['mathematical_disposition']
        need(state=='PROVED','QA06_QUANTIFIED_CANDIDATE_UNPROVED')
        open_items=[]
    history.append({'allocation':req['allocation'],'note':req['note'],
                    'candidate_sha256':hash_obj(proof) if proof is not None else None,
                    'state':state})
    checkpoint={'schema':CHECKPOINT,'goal':goal,'root_sha256':root,
                'checker_sha256':self_hash(),'opened_at_revision':revision,
                'history':history,'proof':proof,'status':state,
                'open_obligations':open_items}
    checkpoint['sha256']=hash_obj(checkpoint)
    replay=inspect(goal,checkpoint,engine)
    return {'schema':RESULT,'mathematical_disposition':state,
            'checkpoint':checkpoint,'replay':replay,
            'no_background_execution':True}
