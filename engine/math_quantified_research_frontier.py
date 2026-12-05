"""QA-06 scoped manually resumed arithmetic research checkpoints.

No background execution, theorem generation, or implied work from budget units.
The caller controls each foreground research step.  An untrusted checkpoint
stores the exact typed root, the open obligation, allocation metadata, and
at most a checked proof candidate.  Each re-inspection independently replays
any alleged proof; SHA-256 alone is NEVER proof or execution provenance.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

from math_goal_ir import compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_rational_qe_checker import CERT as Q_CERT, verify as q_check
from math_presburger_qe_checker import CERT as Z_CERT, verify as z_check
from math_quantified_witness_checker import CERT as W_CERT, verify as w_check
from math_arithmetic_theorem_graph import CERT as A_CERT, verify as a_check
from math_nonlinear_quantified_bridge import CERT as B_CERT, verify as b_check
from math_nonlinear_affine_transport import CERT as AFF_CERT, verify as aff_check
from math_cross_theory_conjunction import CERT as CONJ_CERT, verify as conj_check
from math_arithmetic_sequent import CERT as SEQUENT_CERT, verify as sequent_check
from math_arithmetic_refutation import CERT as NEG_CERT, verify as neg_check
from math_memory_guard import require_ram

STEP = 'MATH_ENGINE_QA06_FOREGROUND_ARITHMETIC_STEP_V1'
INSPECT = 'MATH_ENGINE_QA06_ARITHMETIC_CHECKPOINT_INSPECT_V1'
CHECKPOINT = 'MATH_ENGINE_QA06_ARITHMETIC_RESEARCH_CHECKPOINT_V1'
RESULT = 'MATH_ENGINE_QA06_ARITHMETIC_RESEARCH_RESULT_V1'


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _exact(obj, fields, message):
    _require(type(obj) is dict and set(obj) == set(fields), message)


def _bytes(obj):
    return json.dumps(obj,sort_keys=True,separators=(',',':'),
                      ensure_ascii=False,allow_nan=False).encode('utf-8')


def _sha(obj):
    return hashlib.sha256(_bytes(obj)).hexdigest()


def _source_stamp():
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def _typed_root(goal):
    compiled=compile_goal(goal)
    replay_semantics(goal,compiled)
    _require(not compiled['semantics']['parameters'], 'QA06_EXPLICIT_CLOSED_ROOT_REQUIRED')
    return digest(goal)


def _replay_proof(goal, proof, engine):
    schema=proof.get('schema') if type(proof) is dict else None
    if schema == Q_CERT:
        _require(proof.get('source') == goal,'QA06_ROOT_SWAPPED')
        replay=q_check(proof)
    elif schema == Z_CERT:
        _require(proof.get('source') == goal,'QA06_ROOT_SWAPPED')
        replay=z_check(proof)
    elif schema == W_CERT:
        _require(proof.get('source') == goal,'QA06_ROOT_SWAPPED')
        replay=w_check(proof)
    elif schema == A_CERT:
        _require(proof.get('target') == goal,'QA06_ROOT_SWAPPED')
        replay=a_check(proof)
    elif schema == B_CERT:
        _require(proof.get('source') == goal,'QA06_ROOT_SWAPPED')
        replay=b_check(proof,engine)
    elif schema == AFF_CERT:
        _require(proof.get('target') == goal,'QA06_ROOT_SWAPPED')
        replay=aff_check(proof,engine)
    elif schema == CONJ_CERT:
        _require(proof.get('target') == goal,'QA06_ROOT_SWAPPED')
        replay=conj_check(proof,engine)
    elif schema == SEQUENT_CERT:
        _require(proof.get('target') == goal,'QA06_ROOT_SWAPPED')
        replay=sequent_check(proof,engine)
    elif schema == NEG_CERT:
        _require(proof.get('source') == goal,'QA06_ROOT_SWAPPED')
        replay=neg_check(proof)
    else:
        raise ValueError('QA06_UNKNOWN_OR_UNVERIFIED_CERTIFICATE')
    state=replay.get('mathematical_disposition')
    _require(state in ('PROVED','REFUTED'), 'QA06_NONMATHEMATICAL_CERTIFICATE')
    return state


def inspect(goal,checkpoint,engine):
    _exact(checkpoint, {'schema','goal','root_sha256','checker_source_sha256',
                        'opened_at_ledger_revision','attempts','allocated_budget',
                        'history','proof','open_obligations','last_disposition','sha256'},
           'QA06_CHECKPOINT_FIELDS')
    _require(checkpoint['schema']==CHECKPOINT, 'QA06_CHECKPOINT_SCHEMA')
    _require(checkpoint['checker_source_sha256']==_source_stamp(), 'QA06_CHECKER_STALE')
    root=_typed_root(goal)
    _require(goal==checkpoint['goal'] and root==checkpoint['root_sha256'],
             'QA06_CHANGED_ROOT_CANNOT_REUSE_FRONTIER')
    _require(_sha({k:v for k,v in checkpoint.items() if k!='sha256'})==checkpoint['sha256'],
             'QA06_CHECKPOINT_DIGEST')
    h=checkpoint['history']
    _require(type(h) is list and h and checkpoint['attempts']==len(h),
             'QA06_HISTORY_COUNT')
    _require(all(type(x) is dict and set(x)=={'allocated_budget','candidate_sha256',
                                             'disposition','note'} and
                 type(x['allocated_budget']) is int and x['allocated_budget']>0 and
                 x['disposition'] in ('UNRESOLVED','PROVED','REFUTED') and
                 type(x['note']) is str and type(x['candidate_sha256']) in (str,type(None))
                 for x in h),'QA06_HISTORY_ENTRIES')
    _require(sum(x['allocated_budget'] for x in h)==checkpoint['allocated_budget'],
             'QA06_BUDGET_LEDGER_WRONG')
    _require(type(checkpoint['opened_at_ledger_revision']) is int and
             checkpoint['opened_at_ledger_revision']>=0,
             'QA06_JOURNAL_ORIGIN_INVALID')
    _require(type(checkpoint['open_obligations']) is list and
             all(type(x) is str and x for x in checkpoint['open_obligations']),
             'QA06_MALFORMED_OPEN_OBLIGATIONS')
    proof=checkpoint['proof']
    if proof is None:
        _require(checkpoint['last_disposition']=='UNRESOLVED' and
                 checkpoint['open_obligations'] and
                 h[-1]['candidate_sha256'] is None and
                 h[-1]['disposition']=='UNRESOLVED',
                 'QA06_OPEN_CHECKPOINT_MASQUERADING_AS_PROVED')
        state='UNRESOLVED'
    else:
        _require(not checkpoint['open_obligations'] and
                 h[-1]['candidate_sha256']==_sha(proof),
                 'QA06_PROOF_HISTORY_BINDING')
        state=_replay_proof(goal,proof,engine)
        _require(checkpoint['last_disposition']==state and h[-1]['disposition']==state,
                 'QA06_REPLAY_CLASSIFICATION_CHANGED')
    return {'schema':'MATH_ENGINE_QA06_ARITHMETIC_INSPECTION_RESULT_V1',
            'mathematical_disposition':state,'root_sha256':root,
            'current_independent_replay':proof is not None,
            'currently_open_obligations':checkpoint['open_obligations'],
            'allocated_budget_total':checkpoint['allocated_budget'],
            'actual_work_measured':False,
            'ledger_revision_at_open':checkpoint['opened_at_ledger_revision'],
            'ledger_revision_now':engine.shared_knowledge_revision(),
            'checkpoint_sha_is_not_execution_authentication':True,
            'automatic_execution':False}


def step(request,engine):
    _require(type(request) is dict and set(request) in
             ({'schema','goal','allocated_budget','note'},
              {'schema','goal','allocated_budget','note','candidate'},
              {'schema','goal','allocated_budget','note','previous'},
              {'schema','goal','allocated_budget','note','candidate','previous'}),
             'QA06_STEP_FIELDS')
    _require(request['schema']==STEP and type(request['allocated_budget']) is int
             and request['allocated_budget']>0 and type(request['note']) is str,
             'QA06_STEP_SCHEMA_OR_BUDGET')
    goal=request['goal']; root=_typed_root(goal)
    before=request.get('previous')
    if before is not None:
        old=inspect(goal,before,engine)
        _require(old['mathematical_disposition']=='UNRESOLVED',
                 'QA06_CANNOT_CONTINUE_COMPLETED_PROOF')
        history=list(before['history'])
        origin=before['opened_at_ledger_revision']
    else:
        history=[];origin=engine.shared_knowledge_revision()
    candidate=request.get('candidate')
    if candidate is None:
        state='UNRESOLVED'; opened=['EXACT_ROOT_ARITHMETIC_PROOF_NOT_YET_SUPPLIED'];proof=None
    else:
        state=_replay_proof(goal,candidate,engine)
        proof=candidate;opened=[]
    history.append({'allocated_budget':request['allocated_budget'],
                    'candidate_sha256':_sha(proof) if proof is not None else None,
                    'disposition':state,'note':request['note']})
    checkpoint={'schema':CHECKPOINT,'goal':goal,'root_sha256':root,
                'checker_source_sha256':_source_stamp(),
                'opened_at_ledger_revision':origin,
                'attempts':len(history),
                'allocated_budget':sum(h['allocated_budget'] for h in history),
                'history':history,'proof':proof,'open_obligations':opened,
                'last_disposition':state}
    checkpoint['sha256']=_sha(checkpoint)
    checked=inspect(goal,checkpoint,engine)
    return {'schema':RESULT,'mathematical_disposition':state,
            'checkpoint':checkpoint,'checked':checked,
            'independent_mathematical_progress':bool(proof),
            'budget_means_allocation_not_work':True,
            'manual_next_step_only':True}
