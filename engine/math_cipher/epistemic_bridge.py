"""DGR-MU-4: proof-preserving Math Engine / UMERT E1-E2 result contract.

One data-only certificate/epistemic envelope over the existing Math Engine
solvers and independently implemented checkers. No additional proof calculus,
English inference engine, global P0-P5 authority, or learning admission.
The UMERT manuscript's P0-P5 are *regime labels*, not inferred licenses.
A recorded Define observation is an external-source premise, never a proven
real-world assertion. Certificates are checked by Math Engine's native replay.
"""
from __future__ import annotations
from copy import deepcopy
from hashlib import sha256
from .shared_nrh import _canonical, _safe_json
from .capability_registry import CapabilityError

SCHEMA = 'MATH_ENGINE_MU4_EPISTEMIC_RECEIPT_V1'
REGIMES = ('P0','P1','P2','P3','P4','P5','NATIVE_SCOPED')
UMERT_STATUSES = ('SETTLED','WITNESSED','EXACT-ALTERNATIVES','CONDITIONAL',
                  'OPEN-USE','PROOF-PENDING','UNDEFINED','CONFLICT')
NON_SUCCESS = ('RESOURCE_INCOMPLETE', 'PROOF_PENDING', 'OPEN-USE', 'UNDEFINED', 'CONFLICT')
# Only actual native replay can supply the checked side of a mathematical claim.
_POSITIVE_REPLAY = ('EXACT_CERTIFICATE_REPLAY_VERIFIED',)

class EpistemicBridgeError(ValueError):
    pass


def require(condition, code):
    if not condition:
        raise EpistemicBridgeError(code)


def digest(value):
    return sha256(_canonical(value).encode('utf-8')).hexdigest()


def _positive(replay):
    if type(replay) is not dict or replay.get('no_mathematical_conclusion') is True:
        return False
    status = replay.get('disposition', replay.get('status'))
    if type(status) is not str:
        return False
    bad = ('FAIL', 'UNKNOWN', 'INCOMPLETE', 'PENDING', 'UNVERIFIED', 'NO_MATHEMATICAL',
           'UNSUPPORTED', 'NOT_CHECKED', 'NOT_VERIFIED', 'OPEN_')
    if any(word in status for word in bad):
        return False
    return status in _POSITIVE_REPLAY or status.startswith('CERTIFIED_') or status.endswith('_VERIFIED')


def _records(records):
    require(type(records) is list and len(records) <= 256, 'INVALID_DEPENDENCY_LIST')
    checked = []
    seen = set()
    for obj in records:
        require(type(obj) is dict and set(obj) ==
                {'address','version','scope','layer','mode','source'},
                'INVALID_DEPENDENCY_RECORD')
        require(all(type(obj[k]) is str and obj[k] for k in
                    ('address','scope','layer','mode','source')),
                'INVALID_DEPENDENCY_FIELD')
        require(type(obj['version']) is int and obj['version'] >= 0,
                'INVALID_DEPENDENCY_VERSION')
        key = (obj['address'],obj['version'],obj['scope'],obj['layer'],obj['mode'],obj['source'])
        require(key not in seen, 'DUPLICATE_DEPENDENCY_RECORD')
        seen.add(key)
        checked.append(deepcopy(obj))
    return checked


def _source_records(receipt):
    require(type(receipt) is dict and receipt.get('schema') ==
            'MATH_ENGINE_MU3_NAMED_OPERAND_V1', 'MISSING_UMERT_SOURCE_RECEIPT')
    refs = receipt.get('bindings')
    require(type(refs) is list and refs, 'NO_OBSERVED_LEXICAL_BINDING')
    require(not receipt.get('unresolved'), 'UNRESOLVED_UMERT_BINDINGS')
    scope = receipt.get('scope')
    revision = receipt.get('requested_revision')
    require(type(scope) is str and bool(scope) and type(revision) is int and revision >= 0,
            'INVALID_UMERT_SOURCE_CONTEXT')
    deps = []
    for ref in refs:
        require(type(ref) is dict and ref.get('scope') == scope and
                type(ref.get('defined_revision')) is int and
                0 <= ref['defined_revision'] <= revision and
                ref.get('source_mode') == 'WITNESSED_DEFINE_OBSERVATION' and
                ref.get('interpretive_authority') == 'SOURCE_SUPPLIED_NOT_INDEPENDENTLY_ADJUDICATED' and
                all(type(ref.get(x)) is str and ref[x] for x in
                    ('use_id','source','define_observation','term_sha256','frame_type_sha256')),
                'INVALID_UMERT_DEFINE_WITNESS')
        deps.append({'address':ref['use_id'], 'version':ref['defined_revision'],
                     'scope':scope, 'layer':'SOURCE_ATTRIBUTED',
                     'mode':'DEFINE_OBSERVATION_NOT_WORLD_FACT', 'source':ref['source']})
    return _records(deps)


def _checked_native(engine, task, native_result, registry):
    entry = registry.request(task)
    require(type(native_result) is dict, 'NOT_A_NATIVE_RESULT')
    _safe_json(native_result)
    cert = native_result.get('certificate')
    # Native specialists may carry their independently replayable proof as
    # `graph` rather than `certificate` (e.g. a mixed-kernel composition DAG).
    # Select it only when the current authority registry names that exact
    # proof schema. This is representation dispatch, not a second proof rule.
    if cert is None and entry.proof_schema is not None:
        graph = native_result.get('graph')
        if type(graph) is dict and graph.get('schema') == entry.proof_schema:
            cert = graph
    if cert is None:
        reason = native_result.get('disposition', 'NO_CERTIFICATE')
        if reason == 'RESOURCE_INCOMPLETE':
            return ('RESOURCE_INCOMPLETE', None, None, entry)
        return ('PROOF_PENDING', None, None, entry)
    require(type(cert) is dict and entry.proof_schema is not None and
            cert.get('schema') == entry.proof_schema,
            'CERTIFICATE_SCHEMA_NOT_BOUND_TO_REQUEST')
    require(native_result.get('no_mathematical_conclusion') is not True,
            'NO_CLAIM_RESULT_CARRIES_CERTIFICATE')
    try:
        proof_entry = registry.proof(cert)
    except CapabilityError as exc:
        raise EpistemicBridgeError('UNREGISTERED_CERTIFICATE') from exc
    require(proof_entry.address == entry.address, 'WRONG_NATIVE_CERTIFICATE_AUTHORITY')
    # The checker is the already-registered, separately implemented native path.
    try:
        replay = engine.verify(deepcopy(cert))
    except Exception as exc:
        raise EpistemicBridgeError('NATIVE_CERTIFICATE_REPLAY_REJECTED') from exc
    require(_positive(replay), 'NATIVE_CHECKER_DID_NOT_CERTIFY')
    if 'replay' in native_result:
        require(native_result['replay'] == replay, 'NATIVE_REPLAY_RECEIPT_MISMATCH')
    if 'status' in replay and 'disposition' in native_result:
        require(native_result['disposition'] == replay['status'],
                'NATIVE_REPLAY_STATUS_MISMATCH')
    if cert is native_result.get('graph') and 'result' in native_result:
        require(native_result['result'] == replay,
                'NATIVE_GRAPH_RECEIPT_RESULT_MISMATCH')
    # Where a native certificate explicitly carries the solved payload, reject
    # a result-wrapper mismatch. Otherwise claim only certificate authority.
    if 'result' in cert and 'result' in native_result:
        require(cert['result'] == native_result['result'], 'CERTIFIED_PAYLOAD_MISMATCH')
    return ('NATIVE_CERTIFIED_SCOPED', deepcopy(cert), deepcopy(replay), entry)


def _package(body):
    _safe_json(body)
    require(type(body) is dict and 'fingerprint' not in body, 'INVALID_BODY')
    out = deepcopy(body)
    out['fingerprint'] = digest(body)
    return out


def native_receipt(engine, task, *, registry, version, scope, layer='MATHEMATICAL',
                   supplied_dependencies=None):
    """Solve through original Math Engine; never infer proof from a producer flag."""
    require(type(version) is int and version >= 0 and
            type(scope) is str and scope and type(layer) is str and layer,
            'INVALID_EFFECTIVE_CONTEXT')
    _safe_json(task)
    deps = _records(supplied_dependencies if supplied_dependencies is not None else [])
    native_result = engine.solve(deepcopy(task), learn=False)
    verdict, cert, replay, entry = _checked_native(engine, task, native_result, registry)
    # A proof over an attributed/teacher-supplied premise proves only a conditional
    # mathematical consequence. Native evidence status remains separately visible.
    # Native proof checks do not themselves certify a UMERT selected-reading
    # carrier, nonempty joint support, or all-reading cover (D4-S). Never map
    # a native certificate to UMERT SETTLED merely from the proof replay.
    status = 'CONDITIONAL' if verdict == 'NATIVE_CERTIFIED_SCOPED' else 'PROOF-PENDING'
    return _package({
        'schema':SCHEMA, 'origin':'NATIVE', 'regime':'NATIVE_SCOPED',
        'status':status, 'evidence_status':verdict,
        'version':version, 'scope':scope, 'layer':layer,
        'capability':entry.address,
        'authority':{'request_schema':entry.request_schema,
                     'proof_schema':entry.proof_schema,
                     'solver_sha256':entry.source_hash,
                     'checker_sha256':entry.checker_hash},
        'requested_goal':deepcopy(task), 'requested_goal_sha256':digest(task),
        'result':deepcopy(native_result), 'result_sha256':digest(native_result),
        'certificate':cert, 'replay':replay,
        'dependencies':deps,
        # Native source is certified *within its mathematical license*. UMERT's
        # stronger nonempty-selected-English-cover test is intentionally absent.
        'umert_settled_authorized':False,
        'assumptions':list(entry.assumptions),
        'resource_contract':entry.resource_contract,
        'unresolved':([] if verdict == 'NATIVE_CERTIFIED_SCOPED'
                      else [str(native_result.get('disposition','UNVERIFIED_NATIVE_RESULT'))]),
    })


def umert_operand_receipt(engine, typed_task, *, registry, umert_database, scope, revision):
    """UMERT E1/E2 Define -> native proof, retaining source conditionality."""
    from .operand_resolution import prepare_native_request
    from .shared_nrh import encode_native_request, decode_native_request
    resolved, source_receipt = prepare_native_request(
        typed_task, umert_database=umert_database, scope=scope,
        revision=revision, registry=registry)
    if resolved is None:
        return _package({'schema':SCHEMA, 'origin':'UMERT_E1E2', 'regime':'P0',
                         'status':'OPEN-USE', 'evidence_status':'OPEN-USE',
                         'version':revision,'scope':scope,'layer':'SOURCE_ATTRIBUTED',
                         'capability':registry.request(typed_task).address,
                         'requested_goal':deepcopy(typed_task),
                         'requested_goal_sha256':digest(typed_task),
                         'operand_receipt':deepcopy(source_receipt),
                         'native':None,'dependencies':[],
                         'unresolved':deepcopy(source_receipt['unresolved']),
                         'no_mathematical_conclusion':True,
                         'umert_settled_authorized':False})
    graph = encode_native_request(resolved, registry)
    checked_input = decode_native_request(graph, registry, graph.roots[0])
    require(checked_input == resolved, 'NATIVE_INVERSE_FAILED')
    refs = _source_records(source_receipt)
    native = native_receipt(engine, resolved, registry=registry,
                            version=revision, scope=scope,
                            layer='MATHEMATICAL_WITH_SUPPLIED_LEXICAL_PREMISE',
                            supplied_dependencies=refs)
    return _package({'schema':SCHEMA, 'origin':'UMERT_E1E2', 'regime':'P0',
                     'status':native['status'],
                     'evidence_status':native['evidence_status'],
                     'version':revision,'scope':scope,'layer':'SOURCE_ATTRIBUTED',
                     'capability':native['capability'],
                     'requested_goal':deepcopy(typed_task),
                     'requested_goal_sha256':digest(typed_task),
                     'operand_receipt':deepcopy(source_receipt),
                     'native':native,'dependencies':refs,'unresolved':[],
                     'no_mathematical_conclusion':native['evidence_status'] != 'NATIVE_CERTIFIED_SCOPED',
                     'umert_settled_authorized':False})


def pending_umert_receipt(*, regime, proposed_status, typed_goal, version,
                          scope, layer, dependencies=None, reason):
    """Losslessly preserve an unsupported UMERT proof claim without admitting it.

    UMERT's manuscript P0-P5 names are not executable checker credentials.
    An independently specified proposed outcome, including SETTLED or
    CONFLICT, remains recorded as a *proposal*. The effective outcome is
    PROOF-PENDING until an authorized, separately verified proof is supplied.
    This hook is useful before E3/E4/E5 are runtime-qualified.
    """
    require(regime in REGIMES[:-1] and proposed_status in UMERT_STATUSES,
            'INVALID_UMERT_PROOF_PROPOSAL')
    require(type(version) is int and version >= 0 and
            type(scope) is str and scope and type(layer) is str and layer and
            type(reason) is str and bool(reason), 'INVALID_PENDING_CONTEXT')
    _safe_json(typed_goal)
    return _package({'schema':SCHEMA,'origin':'UMERT_UNCHECKED',
                     'regime':regime,'proposed_status':proposed_status,
                     'status':'PROOF-PENDING',
                     'evidence_status':'SUPPLIED_UNCHECKED',
                     'version':version,'scope':scope,'layer':layer,
                     'requested_goal':deepcopy(typed_goal),
                     'requested_goal_sha256':digest(typed_goal),
                     'dependencies':_records(dependencies or []),
                     'reason':reason,'no_mathematical_conclusion':True,
                     'umert_settled_authorized':False})


def check_receipt(engine, receipt, *, registry, umert_database=None):
    """Check all provided pins, classifications and native proof evidence.

    UMERT source binding may be rechecked from actual read-only SQLite when a
    source path is supplied; without it the source side is NOT independently
    verified. This never establishes an empirical English language license.
    """
    require(type(receipt) is dict and type(receipt.get('fingerprint')) is str,
            'MALFORMED_EPISTEMIC_RECEIPT')
    body = {k:v for k,v in receipt.items() if k!='fingerprint'}
    require(body.get('schema') == SCHEMA and digest(body) == receipt['fingerprint'],
            'RECEIPT_TAMPERED')
    require(body.get('regime') in REGIMES and body.get('status') in UMERT_STATUSES and
            type(body.get('version')) is int and body['version'] >= 0 and
            type(body.get('scope')) is str and bool(body['scope']),
            'BAD_EPISTEMIC_SCOPE_OR_STATUS')
    _records(body.get('dependencies',[]))
    origin = body.get('origin')
    if origin == 'UMERT_UNCHECKED':
        require(set(body) == {'schema','origin','regime','proposed_status',
                              'status','evidence_status','version','scope','layer',
                              'requested_goal','requested_goal_sha256',
                              'dependencies','reason','no_mathematical_conclusion',
                              'umert_settled_authorized'}, 'UNCHECKED_RECEIPT_SHAPE')
        require(body['regime'] in REGIMES[:-1] and
                body['proposed_status'] in UMERT_STATUSES and
                body['status'] == 'PROOF-PENDING' and
                body['evidence_status'] == 'SUPPLIED_UNCHECKED' and
                body['no_mathematical_conclusion'] is True and
                body['umert_settled_authorized'] is False and
                type(body['layer']) is str and bool(body['layer']) and
                type(body['reason']) is str and bool(body['reason']) and
                digest(body['requested_goal']) == body['requested_goal_sha256'],
                'UNCHECKED_UMERT_CLAIM_PROMOTED')
        return {'native_certificate':'NOT_RUN',
                'source_evidence':'SUPPLIED_UNCHECKED',
                'scope':body['scope'],'version':body['version'],
                'status':'PROOF-PENDING','unrestricted_english_settled':False}
    if origin == 'NATIVE':
        require(set(body) == {'schema','origin','regime','status','evidence_status',
                              'version','scope','layer','capability','authority',
                              'requested_goal','requested_goal_sha256','result',
                              'result_sha256','certificate','replay','dependencies',
                              'umert_settled_authorized','assumptions',
                              'resource_contract','unresolved'}, 'NATIVE_RECEIPT_SHAPE')
        require(body['regime'] == 'NATIVE_SCOPED' and
                type(body.get('layer')) is str and bool(body['layer']),
                'NATIVE_PROOF_REGIME_MISMATCH')
        require(digest(body['requested_goal']) == body['requested_goal_sha256'] and
                digest(body['result']) == body['result_sha256'], 'NATIVE_CONTENT_PIN_MISMATCH')
        verdict, cert, replay, entry = _checked_native(
            engine, body['requested_goal'], body['result'], registry)
        require(verdict == body['evidence_status'] and cert == body['certificate'] and
                replay == body['replay'] and body['capability'] == entry.address and
                body['assumptions'] == list(entry.assumptions) and
                body['resource_contract'] == entry.resource_contract and
                body['authority'] == {'request_schema':entry.request_schema,
                                     'proof_schema':entry.proof_schema,
                                     'solver_sha256':entry.source_hash,
                                     'checker_sha256':entry.checker_hash},
                'NATIVE_RECEIPT_AUTHORITY_MISMATCH')
        require(body['status'] == ('CONDITIONAL' if verdict == 'NATIVE_CERTIFIED_SCOPED'
                                   else 'PROOF-PENDING') and body['umert_settled_authorized'] is False,
                'INVALID_NATIVE_TO_UMERT_PROMOTION')
        return {'native_certificate':'CHECKED' if cert is not None else 'ABSENT',
                'source_evidence':'SUPPLIED_NOT_ADJUDICATED' if body['dependencies'] else 'NOT_REQUIRED',
                'scope':body['scope'],'version':body['version'],
                'status':body['status'], 'unrestricted_english_settled':False}
    require(origin == 'UMERT_E1E2' and body['regime'] == 'P0', 'UNSUPPORTED_UMERT_PROOF_REGIME')
    require(set(body) == {'schema','origin','regime','status','evidence_status',
                          'version','scope','layer','capability','requested_goal',
                          'requested_goal_sha256','operand_receipt','native',
                          'dependencies','unresolved','no_mathematical_conclusion',
                          'umert_settled_authorized'}, 'UMERT_E1E2_RECEIPT_SHAPE')
    require(body['status'] in ('OPEN-USE','CONDITIONAL','PROOF-PENDING') and
            body['layer'] == 'SOURCE_ATTRIBUTED' and
            body['umert_settled_authorized'] is False and
            digest(body['requested_goal']) == body['requested_goal_sha256'],
            'INVALID_UMERT_STATUS_PROMOTION')
    require(umert_database is not None, 'UMERT_SOURCE_RECHECK_REQUIRED')
    from .operand_resolution import prepare_native_request
    resolved, source_receipt = prepare_native_request(
        body['requested_goal'],umert_database=umert_database,
        scope=body['scope'],revision=body['version'],registry=registry)
    require(body['operand_receipt'] == source_receipt, 'UMERT_SOURCE_RECHECK_MISMATCH')
    if resolved is None:
        require(body['status'] == 'OPEN-USE' and body['native'] is None and
                body['dependencies'] == [] and body['no_mathematical_conclusion'] is True,
                'OPEN_USE_PROMOTED')
        require(body['unresolved'] == source_receipt['unresolved'] and
                body['evidence_status'] == 'OPEN-USE' and
                body['capability'] == registry.request(body['requested_goal']).address,
                'OPEN_USE_FIELD_MISMATCH')
        return {'native_certificate':'NOT_RUN','source_evidence':'OPEN-USE',
                'scope':body['scope'],'version':body['version'],
                'status':'OPEN-USE','unrestricted_english_settled':False}
    require(body['dependencies'] == _source_records(source_receipt) and
            type(body['native']) is dict and body['native']['requested_goal'] == resolved and
            body['unresolved'] == [] and body['capability'] == body['native']['capability'],
            'UMERT_OPERAND_BINDING_MISMATCH')
    checked = check_receipt(engine,body['native'],registry=registry)
    require(body['status'] == body['native']['status'] and
            body['evidence_status'] == body['native']['evidence_status'] and
            body['no_mathematical_conclusion'] == (body['native']['evidence_status'] != 'NATIVE_CERTIFIED_SCOPED'),
            'UMERT_CONDITIONAL_AUTHORITY_MISMATCH')
    return {'native_certificate':checked['native_certificate'],
            'source_evidence':'CHECKED_OBSERVATION_NOT_WORLD_TRUTH',
            'scope':body['scope'],'version':body['version'],
            'status':body['status'], 'unrestricted_english_settled':False}
