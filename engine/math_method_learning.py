"""ME-F06 reconciliation: checked method admission and live N/R/H retrieval.

A method is a source-scoped reusable tactic, never an unrestricted theorem.
The existing native journal alone owns admission, revision, supersession and
retraction. Every use verifies its live source, admission evidence and native
mathematical certificate; historical results keep their mathematical scope.
"""
from __future__ import annotations
from copy import deepcopy
from math_proof_dag import digest, exact, require
from math_method_synthesis import (METHOD_ID, REQUEST as F06_REQUEST, METHOD_CATALOG,
    read_admitted_method, solve as f06_solve, verify as f06_verify)
from math_cipher.shared_nrh import base
from math_cipher.shared_ledger import EFFECT_SCHEMA

NAMESPACE = 'math-method'
ADDRESS = 'method:' + METHOD_ID
SCOPE = 'MATH_ENGINE_F06_REUSABLE_TACTIC'
PAYLOAD = 'MATH_ENGINE_F06_CHECKED_ADMISSION_V1'
USE_REQUEST = 'MATH_ENGINE_F06_LEARNED_METHOD_REQUEST_V1'
USE_CERT = 'MATH_ENGINE_F06_LEARNED_METHOD_CERT_V1'
USE_RESULT = 'MATH_ENGINE_F06_LEARNED_METHOD_RESULT_V1'


def _source_goal(record):
    origin = record['origin_failure']
    return {'schema':F06_REQUEST,'polynomial':origin['polynomial'],
            'step':origin['step'],'modulus':origin['modulus'],'budget':32}


def make_payload():
    method = read_admitted_method()
    proof = f06_solve(None, _source_goal(method))
    require(proof.get('mathematical_disposition')=='PROVED', 'F06_ADMISSION_NO_SOURCE_PROOF')
    replay = f06_verify(None, proof['certificate'])
    require(replay.get('disposition')=='CERTIFIED_METHOD_SYNTHESIS_REPLAYED',
            'F06_ADMISSION_SOURCE_REPLAY_FAILED')
    return {'schema':PAYLOAD,'method':deepcopy(method),
            'origin_certificate':deepcopy(proof['certificate']),
            'origin_result_sha256':replay['result_sha256']}


def validate_effect(effect):
    """Only the exact checked F06 source tactic can gain NATIVE_CHECKED status."""
    require(type(effect) is dict, 'F06_ADMISSION_EFFECT_REQUIRED')
    require(effect.get('schema')==EFFECT_SCHEMA and
            effect.get('namespace')==NAMESPACE and effect.get('address')==ADDRESS and
            effect.get('scope')==SCOPE and effect.get('source')=='MathEngine' and
            effect.get('layer')=='MATHEMATICAL' and effect.get('kind')=='RESULT' and
            effect.get('mode')=='NATIVE_CHECKED' and
            effect.get('value_type')==base('CheckedMethodSchema') and
            effect.get('dependencies')==[], 'F06_ADMISSION_WRONG_EFFECT_CLASS')
    p=effect.get('payload')
    exact(p,{'schema','method','origin_certificate','origin_result_sha256'},
          'F06_ADMISSION_PAYLOAD_SHAPE')
    require(p['schema']==PAYLOAD and p['method']==read_admitted_method(),
            'F06_ADMISSION_METHOD_CHANGED')
    require(p==make_payload(), 'F06_ADMISSION_SOURCE_PROOF_CHANGED')
    return {'method_id':METHOD_ID,'source_replay':'CHECKED',
            'origin_certificate_sha256':p['origin_certificate']['sha256']}


def admit(engine, *, expected_revision, submission_id, supersedes=None):
    effect={'schema':EFFECT_SCHEMA,'namespace':NAMESPACE,'address':ADDRESS,
            'scope':SCOPE,'layer':'MATHEMATICAL','kind':'RESULT',
            'source':'MathEngine','mode':'NATIVE_CHECKED',
            'value_type':base('CheckedMethodSchema'),'payload':make_payload(),
            'dependencies':[],'supersedes':supersedes}
    return engine._shared.admit_checked_method(effect,
        expected_revision=expected_revision, submission_id=submission_id)


def retract(engine, *, expected_revision, submission_id):
    previous=engine.shared_knowledge_read(NAMESPACE,ADDRESS,SCOPE)
    require(previous is not None and previous['disposition']=='EFFECTIVE',
            'F06_NO_EFFECTIVE_METHOD_TO_RETRACT')
    effect={'schema':EFFECT_SCHEMA,'namespace':NAMESPACE,'address':ADDRESS,
            'scope':SCOPE,'layer':'UNRESOLVED','kind':'RETRACTION',
            'source':'MathEngine','mode':'SOURCE_SUPPLIED',
            'value_type':base('CheckedMethodSchema'),'payload':None,
            'dependencies':[],'supersedes':previous['record_id']}
    return engine.learn_shared_source(effect,expected_revision=expected_revision,
                                      submission_id=submission_id)


def status(engine):
    entry=engine.shared_knowledge_read(NAMESPACE,ADDRESS,SCOPE)
    if entry is None or entry['disposition']!='EFFECTIVE':
        return {'disposition':'METHOD_NOT_EFFECTIVE',
                'ledger_revision':engine.shared_knowledge_revision(),
                'latest_record_id':None if entry is None else entry['record_id']}
    try:
        validate_effect(entry['effect'])
    except (ValueError,TypeError,KeyError) as exc:
        return {'disposition':'SOURCE_STALE_OR_INVALID','reason':str(exc)[:180],
                'ledger_revision':engine.shared_knowledge_revision(),
                'latest_record_id':entry['record_id']}
    return {'disposition':'CHECKED_METHOD_CURRENT',
            'method_id':METHOD_ID,'ledger_revision':engine.shared_knowledge_revision(),
            'method_revision':entry['revision'], 'record_id':entry['record_id']}


def use(engine, request):
    try:
        exact(request,{'schema','task'},'F06_LEARNED_REQUEST_SHAPE')
        require(request['schema']==USE_REQUEST,'F06_LEARNED_REQUEST_SCHEMA')
        current=status(engine)
        require(current['disposition']=='CHECKED_METHOD_CURRENT',
                'F06_METHOD_NOT_ADMITTED_OR_SOURCE_STALE')
        result=f06_solve(engine,request['task'])
        if result.get('mathematical_disposition')!='PROVED':
            return {'schema':USE_RESULT, 'mathematical_disposition':
                    result.get('mathematical_disposition','UNRESOLVED'),
                    'native_result':result,'admission_current':True,
                    'no_proof_of_requested_universal_claim':True}
        cert={'schema':USE_CERT,'task':request['task'],
              'native_certificate':result['certificate'],
              'method_record_id':current['record_id'],
              'method_revision':current['method_revision']}
        cert['sha256']=digest(cert)
        replay=verify_use(engine,cert)
        require(replay['disposition']=='ADMITTED_METHOD_PROOF_REPLAYED_CURRENT',
                'F06_LEARNED_REPLAY_FAILED')
        return {'schema':USE_RESULT,'mathematical_disposition':'PROVED',
                'native_result':result,'certificate':cert,'replay':replay,
                'proof_scope':result['proof_scope'],
                'method_admitted_in_shared_nrh':True}
    except (ValueError,KeyError,TypeError) as exc:
        return {'schema':USE_RESULT,'mathematical_disposition':'UNRESOLVED',
                'reason':str(exc)[:180], 'no_mathematical_conclusion':True}


def verify_use(engine,cert):
    try:
        exact(cert,{'schema','task','native_certificate','method_record_id',
                    'method_revision','sha256'},'F06_LEARNED_CERT_SHAPE')
        require(cert['schema']==USE_CERT and
                cert['sha256']==digest({k:v for k,v in cert.items() if k!='sha256'}),
                'F06_LEARNED_CERT_DIGEST')
        replay=f06_verify(engine,cert['native_certificate'])
        require(replay['disposition']=='CERTIFIED_METHOD_SYNTHESIS_REPLAYED' and
                cert['native_certificate']['request']==cert['task'],
                'F06_LEARNED_NATIVE_REPLAY_FAILED')
        historical=engine.shared_knowledge_read(NAMESPACE,ADDRESS,SCOPE,
                                                 revision=cert['method_revision'])
        require(historical is not None and historical['record_id']==cert['method_record_id']
                and historical['disposition']=='EFFECTIVE' and
                historical['effect']['mode']=='NATIVE_CHECKED',
                'F06_LEARNED_HISTORICAL_ADMISSION_UNKNOWN')
        current=status(engine)
        effective=(current['disposition']=='CHECKED_METHOD_CURRENT' and
                   current['record_id']==cert['method_record_id'])
        return {'schema':'MATH_ENGINE_F06_LEARNED_METHOD_CHECK_V1',
                'disposition':('ADMITTED_METHOD_PROOF_REPLAYED_CURRENT' if effective
                              else 'HISTORICAL_PROOF_REPLAYED_METHOD_NOT_CURRENT'),
                'native_proof_replayed':True,'method_eligible_now':effective,
                'method_record_id':cert['method_record_id']}
    except (ValueError,TypeError,KeyError,IndexError) as exc:
        return {'schema':'MATH_ENGINE_F06_LEARNED_METHOD_CHECK_V1',
                'disposition':'FAIL_CLOSED','reason':str(exc)[:180],
                'no_mathematical_conclusion':True}
