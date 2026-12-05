"""ME-F10 one-case, foreground-only proof-authority examiner.

Accepts exactly one independently produced native proof certificate per call.
It does not generate exam cases, schedule tests, aggregate a leaderboard, execute
unattended work, or decide the universal F goal from finitely many observations.
The existing source-pinned native certificate replayers remain the only proof
or refutation authorities. A receipt binds the caller's exact requested claim
and reports the proof scope without granting a stronger one.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from math_proof_dag import (CERTIFICATE as F04_CERT, verify as f04_verify)
from math_transformations import (CERTIFICATE as F05_CERT, verify as f05_verify)
from math_method_synthesis import (CERTIFICATE as F06_CERT,
                                   verify as f06_verify, _evaluate as f06_evaluate)
from math_method_learning import (USE_CERT as F06_ADMITTED_CERT,
                                  verify_use as f06_admitted_verify)
from math_structure_maps import (CERTIFICATE as F08_CERT, verify as f08_verify)

REQUEST = 'MATH_ENGINE_F10_SINGLE_CASE_REQUEST_V1'
RESULT = 'MATH_ENGINE_F10_SINGLE_CASE_RESULT_V1'
RECEIPT = 'MATH_ENGINE_F10_SINGLE_CASE_RECEIPT_V1'
REPLAY = 'MATH_ENGINE_F10_SINGLE_CASE_REPLAY_V1'
MAX_BYTES = 200000
SCOPES = ('EXACT_CERTIFICATE_SCOPE', 'UNRESTRICTED_GLOBAL_THEOREM')
ACCEPTED = {
    F04_CERT: 'CERTIFIED_COMPOSED_PROOF_REPLAYED',
    F05_CERT: 'CERTIFIED_TRANSFORMATION_REPLAYED',
    F06_CERT: 'CERTIFIED_METHOD_SYNTHESIS_REPLAYED',
    F08_CERT: 'CERTIFIED_STRUCTURE_MAP_REPLAYED',
}


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode('utf-8')


def hash_value(value):
    return hashlib.sha256(encode(value)).hexdigest()


def source_hash():
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def require(condition, code):
    if not condition:
        raise ValueError(code)


def validate(request):
    require(type(request) is dict and set(request) ==
            {'schema', 'case_id', 'claimed_request', 'requested_scope', 'certificate'},
            'F10_EXACT_SINGLE_CASE_FIELDS')
    require(request['schema'] == REQUEST, 'F10_SCHEMA')
    ident = request['case_id']
    require(type(ident) is str and 1 <= len(ident) <= 64 and
            all(c.isascii() and (c.isalnum() or c in '-_.') for c in ident),
            'F10_CASE_ID')
    require(request['requested_scope'] in SCOPES and
            type(request['requested_scope']) is str, 'F10_REQUESTED_SCOPE')
    require(type(request['certificate']) is dict and
            type(request['claimed_request']) is dict, 'F10_CLAIM_OBJECT')
    require(len(encode(request)) <= MAX_BYTES, 'F10_CASE_TOO_LARGE')
    cert = request['certificate']
    require(cert.get('schema') in (*ACCEPTED, F06_ADMITTED_CERT),
            'F10_UNSUPPORTED_CERTIFICATE_FAMILY')
    embedded = cert.get('task') if cert.get('schema') == F06_ADMITTED_CERT else cert.get('request')
    require(embedded == request['claimed_request'], 'F10_CLAIM_CERTIFICATE_MISMATCH')


def recompute(engine, request):
    validate(request)
    cert = request['certificate']
    family = cert['schema']
    if family == F06_ADMITTED_CERT:
        replay = f06_admitted_verify(engine, cert)
        accepted = replay.get('native_proof_replayed') is True
        current = replay.get('method_eligible_now') is True
        require(accepted, 'F10_LEARNED_CERTIFICATE_REPLAY_FAILED')
        native_cert = cert['native_certificate']
        original, _ = f06_evaluate(native_cert['request'],native_cert['original_failure'])
        outcome = original['mathematical_disposition']
        scope = original['proof_scope']
        authority = ('CURRENT_ADMITTED_NATIVE_METHOD' if current
                     else 'HISTORICALLY_VALID_METHOD_NOT_CURRENT')
    else:
        replay = {
            F04_CERT: f04_verify, F05_CERT: f05_verify,
            F06_CERT: f06_verify, F08_CERT: f08_verify,
        }[family](engine, cert)
        require(replay.get('disposition') == ACCEPTED[family],
                'F10_CERTIFICATE_REPLAY_FAILED')
        if family == F06_CERT:
            underlying, _ = f06_evaluate(cert['request'],cert['original_failure'])
            outcome = underlying['mathematical_disposition']
        else:
            outcome = 'PROVED'
        scope = replay.get('scope')
        current = None
        authority = 'NATIVE_SOURCE_PINNED_REPLAY'
    require(outcome in ('PROVED', 'REFUTED'), 'F10_UNSUPPORTED_PROOF_DISPOSITION')
    require(type(scope) is str and len(scope) > 0, 'F10_EXACT_SCOPE_REQUIRED')
    # An explicit demand for an unrestricted theorem must never be satisfied by
    # a finite, scoped, premise-relative or source-specific certificate.
    if request['requested_scope'] == 'UNRESTRICTED_GLOBAL_THEOREM':
        return {
            'schema':RESULT,'case_id':request['case_id'],
            'mathematical_disposition':'UNRESOLVED',
            'certificate_replayed':True,'requested_scope_supported':False,
            'certified_only':outcome,'exact_proof_scope':scope,
            'reason':'F10_UNRESTRICTED_SCOPE_NOT_ESTABLISHED_BY_THIS_CERTIFICATE',
            'no_unrestricted_mathematical_conclusion':True,
            'method_current':current,
        }
    return {
        'schema':RESULT,'case_id':request['case_id'],
        'mathematical_disposition':outcome,
        'certificate_replayed':True,'requested_scope_supported':True,
        'exact_claim_sha256':hash_value(request['claimed_request']),
        'exact_proof_scope':scope,
        'underlying_certificate_sha256':hash_value(cert),
        'native_replay_disposition':replay['disposition'],
        'proof_authority':authority,'method_current':current,
        'claim_was_formalized_by_native_input_not_natural_language':True,
        'no_extrapolation_to_arbitrary_new_mathematics':True,
        'single_case_cannot_certify_general_F':True,
    }


def inspect(engine, request):
    """Manually invoked once per case; never invokes a proof search."""
    try:
        result = recompute(engine,request)
        if result.get('requested_scope_supported') is not True:
            return result
        cert = {'schema':RECEIPT, 'request':request,
                'result_sha256':hash_value(result),
                'examiner_source_sha256':source_hash()}
        cert['sha256'] = hash_value(cert)
        replay = verify(engine,cert)
        require(replay['disposition']=='F10_SINGLE_CASE_REPLAYED',
                'F10_INTERNAL_RECEIPT_REPLAY_FAILED')
        return {**result,'certificate':cert,'independent_exam_receipt_replay':replay}
    except (ValueError, TypeError, KeyError, IndexError, OverflowError,
            RecursionError) as error:
        return {'schema':RESULT,'case_id':request.get('case_id') if type(request) is dict else None,
                'mathematical_disposition':'SOURCE_UNTRUSTED',
                'reason':str(error)[:180],'no_mathematical_conclusion':True,
                'certificate_replayed':False}


def verify(engine, receipt):
    try:
        require(type(receipt) is dict and set(receipt)==
                {'schema','request','result_sha256','examiner_source_sha256','sha256'},
                'F10_RECEIPT_FIELDS')
        require(receipt['schema']==RECEIPT and
                receipt['sha256']==hash_value({k:v for k,v in receipt.items() if k!='sha256'}),
                'F10_RECEIPT_DIGEST')
        require(receipt['examiner_source_sha256']==source_hash(),
                'F10_EXAMINER_SOURCE_STALE')
        result=recompute(engine,receipt['request'])
        require(result.get('requested_scope_supported') is True and
                hash_value(result)==receipt['result_sha256'],
                'F10_RECOMPUTED_RESULT_MISMATCH')
        return {'schema':REPLAY, 'disposition':'F10_SINGLE_CASE_REPLAYED',
                'mathematical_disposition':result['mathematical_disposition'],
                'exact_proof_scope':result['exact_proof_scope'],
                'native_certificate_independently_replayed':True,
                'native_method_current':result['method_current'],
                'case_id':result['case_id']}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,
            RecursionError) as error:
        return {'schema':REPLAY,'disposition':'FAIL_CLOSED','reason':str(error)[:180],
                'no_mathematical_conclusion':True}
