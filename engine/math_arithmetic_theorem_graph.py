"""ME-QA-04a: source-pinned applicability of already checked arithmetic theorems.

This module never treats database entries, solver flags, or index digests as
mathematical proof. Each application separately replays (a) the registered
original arithmetic theorem and (b) an interpreted arithmetic implication
from that exact theorem to the requested closed claim. Failure of (b) is
NOT a refutation of the requested theorem. No N/R/H writes occur.

Scoped: pure first-order Presburger (Z/N/N+) OR pure ordered linear Q,
closed source and target claims in an identical typed signature/definitions.
Nonlinear/mixed-theory bridging belongs to QA-04b.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_memory_guard import require_ram
from math_presburger_qe import solve as solve_z
from math_presburger_qe_checker import CERT as Z_CERT, verify as check_z
from math_rational_qe import solve as solve_q
from math_rational_qe_checker import CERT as Q_CERT, verify as check_q
from math_quantified_witness_checker import CERT as W_CERT, verify as check_w

REQUEST = 'MATH_ENGINE_QA04A_REGISTERED_ARITHMETIC_APPLICABILITY_REQUEST_V1'
CERT = 'MATH_ENGINE_QA04A_REGISTERED_ARITHMETIC_APPLICABILITY_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04A_REGISTERED_ARITHMETIC_APPLICABILITY_REPLAY_V1'
CATALOG = 'MATH_ENGINE_QA04A_REGISTERED_ARITHMETIC_THEOREMS_V1'
CATALOG_PATH = Path(__file__).resolve().parent / 'knowledge' / (CATALOG + '.json')


def _exact(obj, keys, problem):
    if type(obj) is not dict or set(obj) != set(keys):
        raise ValueError(problem)


def _source_core(src):
    compiled = compile_goal(src)
    replay_semantics(src, compiled)
    if compiled['semantics']['parameters']:
        raise ValueError('QA04A_NO_IMPLICIT_PARAMETER_CLOSURE')
    return compiled


def _theory(src):
    sorts = set(src['signature']['sorts'].values())
    if sorts and sorts <= {'integer', 'natural', 'positive_integer'}:
        return 'PRESBURGER_Z'
    if sorts == {'rational'}:
        return 'LINEAR_Q'
    raise ValueError('QA04A_NO_MIXED_OR_UNINTERPRETED_BRIDGE')


def _positive_replay(cert, expected_src):
    if type(cert) is not dict or cert.get('source') != expected_src:
        raise ValueError('QA04A_REGISTERED_CERT_SOURCE_MISMATCH')
    schema = cert.get('schema')
    if schema == Z_CERT:
        replay = check_z(cert)
    elif schema == Q_CERT:
        replay = check_q(cert)
    elif schema == W_CERT:
        replay = check_w(cert)
    else:
        raise ValueError('QA04A_UNREGISTERED_PROOF_AUTHORITY')
    if replay.get('mathematical_disposition') != 'PROVED':
        raise ValueError('QA04A_REGISTERED_SOURCE_NOT_PROVED')
    return replay


def _catalog(path=CATALOG_PATH):
    require_ram()
    obj = json.loads(Path(path).read_text(encoding='utf-8'))
    _exact(obj, {'schema', 'records'}, 'QA04A_CATALOG_FIELDS')
    if obj['schema'] != CATALOG or type(obj['records']) is not list:
        raise ValueError('QA04A_CATALOG_SCHEMA')
    records = {}
    for row in obj['records']:
        _exact(row, {'id','source','certificate','record_sha256'}, 'QA04A_RECORD_FIELDS')
        expected = digest({'source':row['source'], 'certificate':row['certificate']})
        if row['id'] != 'arithmetic:'+expected or row['record_sha256'] != expected:
            raise ValueError('QA04A_CATALOG_RECORD_PIN_TAMPERED')
        if row['id'] in records:
            raise ValueError('QA04A_DUPLICATE_THEOREM_ID')
        records[row['id']] = row
    return records


def _conclusion(src):
    """An entailment P1,..,Pk |- C proves the closed theorem (and Pi)->C."""
    premise = [src['assumptions'][name] for name in sorted(src['assumptions'])]
    if not premise:
        return src['statement']
    antecedent = premise[0] if len(premise)==1 else {'op':'and','args':premise}
    return {'op':'implies','args':[antecedent,src['statement']]}


def _bridge(record_source, target):
    """Build raw, hygienic implication in exactly the submitted semantics."""
    _source_core(record_source)
    _source_core(target)
    if (record_source['signature'] != target['signature'] or
        record_source['definitions'] != target['definitions']):
        raise ValueError('QA04A_SIGNATURE_OR_DEFINITION_MISMATCH')
    theory = _theory(record_source)
    if _theory(target) != theory:
        raise ValueError('QA04A_THEORY_MISMATCH')
    # Alpha-normalization by the usual compiler is independent for nested
    # source and target binders; neither clause acquires free variables.
    return theory, {
        'schema':IR,
        'signature':record_source['signature'],
        'definitions':record_source['definitions'],
        'parameters':{},'assumptions':{},
        'statement':{'op':'implies','args':[
            _conclusion(record_source), _conclusion(target)]},
    }


def prove(request):
    _exact(request, {'schema','record_id','source'}, 'QA04A_REQUEST_FIELDS')
    if request['schema'] != REQUEST or type(request['record_id']) is not str:
        raise ValueError('QA04A_REQUEST_SCHEMA')
    row = _catalog().get(request['record_id'])
    if row is None:
        raise ValueError('QA04A_UNREGISTERED_THEOREM')
    source_replay = _positive_replay(row['certificate'], row['source'])
    theory,bridge = _bridge(row['source'], request['source'])
    bridge_cert = solve_z(bridge) if theory == 'PRESBURGER_Z' else solve_q(bridge)
    bridge_replay = (check_z(bridge_cert) if theory == 'PRESBURGER_Z'
                     else check_q(bridge_cert))
    if bridge_cert.get('source') != bridge:
        raise ValueError('QA04A_BRIDGE_CERT_SOURCE_MISMATCH')
    if bridge_replay['mathematical_disposition'] != 'PROVED':
        return {'schema':'MATH_ENGINE_QA04A_RESULT_V1',
                'mathematical_disposition':'UNRESOLVED',
                'reason':'REGISTERED_THEOREM_DOES_NOT_DISCHARGE_EXACT_TARGET',
                'source_replay':source_replay, 'bridge_replay':bridge_replay,
                'proof_authority':{'replay_accepted':False}}
    cert = {'schema':CERT,'record_id':row['id'],
            'registered_record_sha256':row['record_sha256'],
            'target':request['source'], 'bridge':bridge_cert,
            'checker_source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'claim':'PROVED'}
    independent=verify(cert)
    return {'schema':'MATH_ENGINE_QA04A_RESULT_V1',
            'mathematical_disposition':'PROVED','certificate':cert,
            'replay':independent,
            'proof_authority':{'replay_accepted':True,
                               'registered_source_independently_replayed':True,
                               'arithmetic_implication_independently_replayed':True}}


def verify(cert):
    _exact(cert, {'schema','record_id','registered_record_sha256','target',
                  'bridge','checker_source_sha256','claim'}, 'QA04A_CERT_FIELDS')
    if cert['schema'] != CERT or cert['claim'] != 'PROVED':
        raise ValueError('QA04A_CERT_SCHEMA_OR_CLAIM')
    own_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if cert['checker_source_sha256'] != own_sha:
        raise ValueError('QA04A_CHECKER_SOURCE_STALE')
    row=_catalog().get(cert['record_id'])
    if row is None or row['record_sha256'] != cert['registered_record_sha256']:
        raise ValueError('QA04A_REGISTERED_AUTHORITY_STALE')
    source_replay=_positive_replay(row['certificate'],row['source'])
    theory,bridge=_bridge(row['source'],cert['target'])
    if cert['bridge'].get('source') != bridge:
        raise ValueError('QA04A_BRIDGE_GOAL_SWAPPED')
    bridge_replay=_positive_replay(cert['bridge'],bridge)
    if bridge_replay['mathematical_disposition'] != 'PROVED':
        raise ValueError('QA04A_BRIDGE_NOT_PROVED')
    return {'schema':REPLAY, 'mathematical_disposition':'PROVED',
            'disposition':'SOURCE_BOUND_INTERPRETED_ARITHMETIC_APPLICABILITY_REPLAYED',
            'theory':theory,'registered_theorem_id':row['id'],
            'registered_statement_sha256':digest(row['source']),
            'exact_target_sha256':digest(cert['target']),
            'source_checker_replay':source_replay,
            'implication_checker_replay':bridge_replay,
            'assumptions_preserved':True,'binder_and_domain_scope_preserved':True,
            'no_interpreted_to_uninterpreted_promotion':True,
            'native_nrh_mutated':False, 'lean_kernel_verified':False}
