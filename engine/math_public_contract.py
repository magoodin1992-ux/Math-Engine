"""ME-F01 public proof-authority envelope; never a mathematical checker.

All mathematical warrants come from registered native solvers and their separately
invoked native certificate replayers. This module only reports their exact scope.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path

SCHEMA = 'MATH_ENGINE_PUBLIC_RESULT_V1'
API_VERSION = '1.11.6'


def descriptor(engine, task):
    """Return the source-pinned registered operation, or no claimed method."""
    if type(task) is not dict or type(task.get('schema')) is not str:
        return None
    return next((row for row in engine.capability_manifest()
                 if row['request_schema'] == task['schema']), None)


def _result_status(native):
    if type(native) is dict and type(native.get('result')) is dict:
        return native['result'].get('status')
    return None


def _positive_replay(replay):
    """Only explicit native replay dispositions establish a checked result."""
    if type(replay) is not dict:
        return False
    status = replay.get('disposition')
    return type(status) is str and not any(
        word in status for word in ('NOT_VERIFIED', 'UNVERIFIED', 'FAIL_', 'REJECTED',
                                   'INVALID', 'UNTRUSTED')) and (
        status.startswith('CERTIFIED_') and status.endswith('_REPLAYED')
        or status.endswith('_VERIFIED')
        or status in ('VERIFIED', 'PROOF_VERIFIED', 'CERTIFIED', 'VALID'))


def contract(engine, tool, task, native, *, budget=None, certificate=None):
    """Report one typed claim without expanding its quantifiers or proof scope."""
    method = descriptor(engine, task)
    cert = certificate if certificate is not None else (
        native.get('certificate') if type(native) is dict else None)
    replay = engine.verify(cert) if type(cert) is dict and tool != 'math_check' else (
        native if tool == 'math_check' else None)
    valid = _positive_replay(replay)
    native_disposition = native.get('disposition') if type(native) is dict else None
    native_status = _result_status(native) if tool != 'math_check' else (
        cert.get('result', {}).get('status') if type(cert) is dict
        and type(cert.get('result')) is dict else None)
    if tool == 'math_check':
        state = 'PROVED' if valid and native_status == 'PROVED' else (
            'REFUTED' if valid and native_status == 'REFUTED' else
            'VERIFIED_SCOPED' if valid else 'SOURCE_UNTRUSTED')
    elif valid:
        state = ('PROVED' if native_status == 'PROVED' else
                 'REFUTED' if native_status == 'REFUTED' else 'VERIFIED_SCOPED')
    elif native_disposition in ('RESOURCE_INCOMPLETE', 'RESOURCE_DEFERRED'):
        state = 'RESOURCE_DEFERRED'
    elif native_disposition in ('UNRESOLVED', 'OPEN_USE', 'OPEN'):
        state = 'UNRESOLVED'
    elif native_disposition == 'FAIL_CLOSED':
        state = 'SOURCE_UNTRUSTED'
    elif type(cert) is dict:
        state = 'SOURCE_UNTRUSTED'
    else:
        state = 'UNRESOLVED'
    frontier = native.get('frontier') if type(native) is dict else None
    obligation = native.get('obligation') if type(native) is dict else None
    if state in ('UNRESOLVED', 'RESOURCE_DEFERRED') and obligation is None:
        obligation = task
    assumptions = method.get('assumptions', []) if method else []
    scope = cert.get('scope') if type(cert) is dict else None
    if scope is None and type(native) is dict:
        scope = native.get('scope')
    source_pins = Path(__file__).resolve().parent / 'SOURCE_PINS.json'
    return {
        'schema': SCHEMA, 'api_version': API_VERSION, 'tool': tool,
        'mathematical_disposition': state,
        'disposition_scope': 'EXACT_TYPED_INPUT_ONLY; NO_IMPLICIT_UNIVERSAL_GENERALIZATION',
        'claim': cert.get('goal') if tool == 'math_check' and type(cert) is dict else task,
        'domain_and_quantifiers': {
            'native_scope': scope or (method.get('native_scope') if method else None),
            'from_typed_input': True, 'natural_language_compiled': False,
            'quantifiers_not_present_in_input': 'NOT_INFERRED',
        },
        'assumptions': assumptions,
        'method': ({key: method.get(key) for key in
                    ('address', 'request_schema', 'proof_schema', 'family', 'source_module',
                     'source_sha256', 'checker_module', 'checker_sha256', 'resource_contract')}
                   if method else None),
        'proof_authority': {
            'certificate_scope': scope,
            'certificate_sha256': cert.get('sha256') if type(cert) is dict else None,
            'native_disposition': native_disposition,
            'native_result_status': native_status,
            'independent_native_replay': replay,
            'replay_accepted': valid,
            'replay_type': 'SEPARATE_REGISTERED_NATIVE_CHECKER; NOT_EXTERNAL_FORMALIZATION',
        },
        'unresolved_obligations': [obligation] if obligation is not None else [],
        'resources': {'work_budget': budget, 'wall_timeout_seconds': None,
                      'resumable_frontier': frontier,
                      'reason': (native.get('reason') or
                                 (native.get('result', {}).get('reason')
                                  if type(native.get('result')) is dict else None))
                      if type(native) is dict else None},
        'provenance': {'source_pins_sha256': hashlib.sha256(source_pins.read_bytes()).hexdigest(),
                       'authority': 'LOCAL_COMPACT_PINNED_NATIVE_MATH_ENGINE',
                       'chatgpt_host_registration_verified': False},
        'native_result': native,
        'no_unstated_mathematical_conclusion': True,
    }


def invalid(tool, task, error):
    return {'schema': SCHEMA, 'api_version': API_VERSION, 'tool': tool,
            'mathematical_disposition': 'INVALID_INPUT', 'claim': task,
            'reason': str(error)[:160], 'no_mathematical_conclusion': True,
            'unresolved_obligations': [], 'proof_authority': {'replay_accepted': False}}


def untrusted(tool, task, error):
    return {'schema': SCHEMA, 'api_version': API_VERSION, 'tool': tool,
            'mathematical_disposition': 'SOURCE_UNTRUSTED', 'claim': task,
            'reason': str(error)[:160], 'no_mathematical_conclusion': True,
            'unresolved_obligations': [], 'proof_authority': {'replay_accepted': False}}


def content(output):
    return {'content': [{'type': 'text', 'text': json.dumps(output, sort_keys=True,
                separators=(',', ':'), ensure_ascii=False, allow_nan=False)}],
            'structuredContent': output,
            'isError': output.get('mathematical_disposition') in
            ('INVALID_INPUT', 'SOURCE_UNTRUSTED')}
