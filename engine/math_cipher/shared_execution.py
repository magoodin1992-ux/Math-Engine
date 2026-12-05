"""MU-7: one synchronous typed goal boundary into existing Math Engine authority.

No English parser, independent solver, autonomous worker, second database or
new mathematical axiom. The native solver/checker, MU-5 journal and MU-6 replay
implement every executable path. Unqualified UMERT P0-P5 requests remain pending.
"""
from __future__ import annotations
from copy import deepcopy
from .shared_ledger import require, digest, _text, _textblob
from .shared_replay import GOAL_SCHEMA, _validate_goal

GOAL = 'MATH_ENGINE_MU7_TYPED_GOAL_V1'
RESULT = 'MATH_ENGINE_MU7_TYPED_RESULT_V1'
MODES = frozenset({'NATIVE','SOURCE_BOUND','REGISTERED_GOAL','UMERT_PENDING'})


def _validate(goal):
    require(type(goal) is dict and set(goal) == {'schema','mode','scope','payload'} and
            goal['schema'] == GOAL and goal['mode'] in MODES and
            _text(goal['scope']) and type(goal['payload']) is dict,
            'MU7_INVALID_TYPED_GOAL')
    expected = {
        'NATIVE': {'task'},
        'SOURCE_BOUND': {'task','bindings','observes','support_sets'},
        'REGISTERED_GOAL': {'goal_id'},
        'UMERT_PENDING': {'regime','proposed_status','typed_goal','layer','reason','dependencies'},
    }[goal['mode']]
    require(set(goal['payload']) == expected, 'MU7_INVALID_GOAL_PAYLOAD')
    if goal['mode'] == 'NATIVE':
        require(type(goal['payload']['task']) is dict, 'MU7_INVALID_NATIVE_TASK')
    if goal['mode'] == 'REGISTERED_GOAL':
        require(_text(goal['payload']['goal_id']), 'MU7_INVALID_GOAL_ID')
    if goal['mode'] == 'UMERT_PENDING':
        require(type(goal['payload']['dependencies']) is list,
                'MU7_INVALID_PENDING_DEPENDENCIES')
    _textblob(goal)
    return deepcopy(goal)


def _external_gaps(footprints):
    """Check *all* reachable external references before executing a bound goal."""
    result=[]
    def walk(node):
        if type(node) is not dict:
            return
        if 'external' in node and node.get('status') != 'MATCH':
            result.append({'source':node['external'],
                           'reason':'EXTERNAL_'+node.get('status','UNCHECKED')})
        for child in node.get('dependencies',[]): walk(child)
    for entry in footprints: walk(entry)
    return result


def _registered_external_gaps(engine, goal_id, snapshot, pins, visited=None):
    """Check prerequisites as well as direct source pins before any solve."""
    visited=set() if visited is None else visited
    require(goal_id not in visited and len(visited) < 64,
            'MU7_REGISTERED_DEPENDENCY_CYCLE')
    spec=engine._replay._goal(goal_id)
    footprints,_,_=engine._replay._snapshot(spec,snapshot,pins,{})
    gaps=_external_gaps(footprints)
    for parent in spec['upstream']:
        gaps.extend(_registered_external_gaps(engine,parent,snapshot,pins,
                                             visited | {goal_id}))
    return gaps


def _wrap(mode, snapshot, scope, goal, *, status, evidence, output,
          resolved_task=None,
          native_receipt=None, pending_receipt=None, authority=None,
          dependencies=None, unresolved=None, cached=False):
    body={'schema':RESULT,'mode':mode,'snapshot':snapshot,'scope':scope,
          'input':deepcopy(goal),'input_sha256':digest(goal),
          'status':status,'evidence_status':evidence,
          'outcome':deepcopy(output),'resolved_task':deepcopy(resolved_task),
          'native_receipt':deepcopy(native_receipt),
          'pending_receipt':deepcopy(pending_receipt),
          'authority':deepcopy(authority),'dependencies':deepcopy(dependencies or []),
          'unresolved':deepcopy(unresolved or []),'cache_reused':bool(cached),
          'settled_english':False,'learning_effect':'NONE'}
    _textblob(body)
    body['fingerprint']=digest(body)
    return body


def evaluate(engine, snapshot, typed_goal, *, external_pins=None, selective=True):
    """One typed entrypoint, pinned to an existing shared-knowledge revision.

    Only source-bound finite exact-integer substitution is presently executable.
    Later UMERT regimes enter as exact unresolved obligations. Running an
    evaluation never admits learning effects or asserts English truth.
    """
    engine._ready()
    goal=_validate(typed_goal)
    require(type(snapshot) is int and 0 <= snapshot <= engine.shared_knowledge_revision(),
            'MU7_UNKNOWN_SNAPSHOT')
    require(type(selective) is bool, 'MU7_INVALID_REPLAY_POLICY')
    pins={} if external_pins is None else deepcopy(external_pins)
    require(type(pins) is dict and all(type(k) is str and type(v) is str and
            len(v)==64 and all(c in '0123456789abcdef' for c in v)
            for k,v in pins.items()), 'MU7_INVALID_EXTERNAL_PINS')
    mode=goal['mode']; payload=goal['payload']; scope=goal['scope']

    if mode == 'NATIVE':
        from .shared_nrh import encode_native_request, decode_native_request
        task=payload['task']
        encoded=encode_native_request(task,engine._mu7_registry())
        task_inverse=decode_native_request(encoded,engine._mu7_registry(),encoded.roots[0])
        require(task_inverse == task, 'MU7_NATIVE_REQUEST_INVERSE_FAILED')
        receipt=engine.solve_with_epistemic_receipt(task_inverse,scope=scope,
                                                    version=snapshot)
        check=engine.verify_epistemic_receipt(receipt)
        require(check['status']==receipt['status'], 'MU7_NATIVE_REPLAY_DISAGREES')
        return _wrap(mode,snapshot,scope,goal,status=receipt['status'],
             evidence=receipt['evidence_status'],output=receipt['result'],
             resolved_task=task_inverse,
             native_receipt=receipt,authority=receipt['authority'],
             dependencies=receipt['dependencies'],unresolved=receipt['unresolved'])

    if mode == 'UMERT_PENDING':
        pending=engine.stage_umert_proof_obligation(
             regime=payload['regime'],proposed_status=payload['proposed_status'],
             typed_goal=payload['typed_goal'],version=snapshot,scope=scope,
             layer=payload['layer'],reason=payload['reason'],
             dependencies=payload['dependencies'])
        check=engine.verify_epistemic_receipt(pending)
        require(check['status']=='PROOF-PENDING','MU7_UNCHECKED_PROOF_UPGRADE')
        return _wrap(mode,snapshot,scope,goal,status='PROOF-PENDING',
             evidence='SUPPLIED_UNCHECKED',output=None,pending_receipt=pending,
             dependencies=pending['dependencies'],
             unresolved=[{'reason':pending['reason']}])

    if mode == 'REGISTERED_GOAL':
        spec=engine._replay._goal(payload['goal_id'])
        require(spec['scope']==scope, 'MU7_REGISTERED_GOAL_SCOPE_MISMATCH')
        # Existing MU-6 engine owns the goal planner and persistent cache.
        # External pins missing from required evidence do not certify a result.
        gaps=_registered_external_gaps(engine,payload['goal_id'],snapshot,pins)
        if gaps:
            return _wrap(mode,snapshot,scope,goal,status='PROOF-PENDING',
                evidence='EXTERNAL_SOURCE_UNVERIFIED',output=None,
                unresolved=gaps)
        replay=engine.replay_shared_goal(payload['goal_id'],revision=snapshot,
                                         external_pins=pins,selective=selective)
        outcome=replay['outcome']
        gaps=_external_gaps(outcome['dependency_footprints'])
        if gaps:
            return _wrap(mode,snapshot,scope,goal,status='PROOF-PENDING',
                evidence='EXTERNAL_SOURCE_UNVERIFIED',output=None,
                dependencies=outcome['dependency_footprints'],unresolved=gaps)
        receipt=outcome['native_receipt']
        if receipt is not None:
            checked=engine.verify_epistemic_receipt(receipt)
            require(checked['status']==receipt['status'],'MU7_REGISTERED_REPLAY_INVALID')
        return _wrap(mode,snapshot,scope,goal,status=outcome['status'],
            evidence=(receipt['evidence_status'] if receipt is not None else 'UNRESOLVED'),
            output=(receipt['result'] if receipt is not None else None),
            resolved_task=outcome['resolved_task'],native_receipt=receipt,
            authority=(receipt['authority'] if receipt is not None else None),
            dependencies=outcome['dependency_footprints'],
            unresolved=outcome['unresolved'],cached=replay['reused'])

    # SOURCE_BOUND directly uses the MU-6 typed goal planner and source
    # resolution, without manufacturing a permanent registered goal or cache.
    spec=_validate_goal({'schema':GOAL_SCHEMA,
        'id':'mu7:'+digest({'scope':scope,'payload':payload}),
        'scope':scope,'task':payload['task'],
        'bindings':payload['bindings'],'observes':payload['observes'],
        'support_sets':payload['support_sets'],'upstream':[]})
    footprints,authority,_=engine._replay._snapshot(spec,snapshot,pins,{})
    gaps=_external_gaps(footprints)
    if gaps:
        return _wrap(mode,snapshot,scope,goal,status='PROOF-PENDING',
            evidence='EXTERNAL_SOURCE_UNVERIFIED',output=None,
            authority=authority,dependencies=footprints,unresolved=gaps)
    outcome=engine._replay._calculate(spec,snapshot,footprints,{})
    receipt=outcome['native_receipt']
    if receipt is not None:
        check=engine.verify_epistemic_receipt(receipt)
        require(check['status']==receipt['status'],'MU7_SOURCE_NATIVE_REPLAY_INVALID')
    return _wrap(mode,snapshot,scope,goal,status=outcome['status'],
        evidence=(receipt['evidence_status'] if receipt is not None else 'UNRESOLVED'),
        output=(receipt['result'] if receipt is not None else None),
        resolved_task=outcome['resolved_task'],native_receipt=receipt,
        authority=(receipt['authority'] if receipt is not None else authority),
        dependencies=footprints,unresolved=outcome['unresolved'])


def verify(engine, result):
    """Validate wrapper, status ceiling and original native proof evidence."""
    engine._ready()
    require(type(result) is dict and type(result.get('fingerprint')) is str,
            'MU7_MALFORMED_RESULT')
    body={k:deepcopy(v) for k,v in result.items() if k!='fingerprint'}
    require(set(body) == {
            'schema','mode','snapshot','scope','input','input_sha256','status',
            'evidence_status','outcome','resolved_task','native_receipt',
            'pending_receipt','authority','dependencies','unresolved',
            'cache_reused','settled_english','learning_effect'},
            'MU7_RESULT_FIELDS_CHANGED')
    require(body.get('schema')==RESULT and digest(body)==result['fingerprint'],
            'MU7_RESULT_TAMPERED')
    goal=_validate(body['input'])
    require(body['input_sha256']==digest(goal) and
            body['mode']==goal['mode'] and body['scope']==goal['scope'] and
            type(body['snapshot']) is int and
            0<=body['snapshot']<=engine.shared_knowledge_revision() and
            body['settled_english'] is False and body['learning_effect']=='NONE' and
            type(body['dependencies']) is list and
            type(body['unresolved']) is list and
            type(body['cache_reused']) is bool and
            body['status'] in ('CONDITIONAL','PROOF-PENDING','OPEN-USE'),
            'MU7_RESULT_STATUS_FORGERY')
    receipt=body['native_receipt']
    pending=body['pending_receipt']
    require(not (receipt is not None and pending is not None),
            'MU7_AMBIGUOUS_RECEIPT')
    if receipt is not None:
        check=engine.verify_epistemic_receipt(receipt)
        require(check['status']==body['status'] and
                receipt['scope']==body['scope'] and
                receipt['version']==body['snapshot'] and
                receipt['evidence_status']==body['evidence_status'] and
                receipt['requested_goal']==body['resolved_task'] and
                receipt['result']==body['outcome'] and
                body['authority']==receipt['authority'] and
                (goal['mode']!='NATIVE' or
                 (receipt['requested_goal']==goal['payload']['task'] and
                  body['dependencies']==receipt['dependencies'] and
                  body['unresolved']==receipt['unresolved'] and
                  body['cache_reused'] is False)),
                'MU7_NATIVE_STATUS_OR_SCOPE_MISMATCH')
    elif pending is not None:
        check=engine.verify_epistemic_receipt(pending)
        require(check['status']=='PROOF-PENDING' and
                body['status']=='PROOF-PENDING' and
                pending['scope']==body['scope'] and
                pending['version']==body['snapshot'] and
                goal['mode']=='UMERT_PENDING' and
                pending['requested_goal']==goal['payload']['typed_goal'] and
                body['evidence_status']=='SUPPLIED_UNCHECKED' and
                body['outcome'] is None and
                body['resolved_task'] is None and
                body['authority'] is None and
                body['dependencies']==pending['dependencies'] and
                body['unresolved']==[{'reason':pending['reason']}] and
                body['cache_reused'] is False,
                'MU7_PENDING_PROOF_FORGERY')
    else:
        require(body['status'] in ('OPEN-USE','PROOF-PENDING') and
                body['evidence_status'] in ('UNRESOLVED','EXTERNAL_SOURCE_UNVERIFIED') and
                body['outcome'] is None and body['resolved_task'] is None and
                body['cache_reused'] is False,
                'MU7_UNSUPPORTED_STATUS_PROMOTION')
    return {'schema':RESULT,'status':body['status'],'native_checked':receipt is not None and
            receipt['evidence_status']=='NATIVE_CERTIFIED_SCOPED',
            'settled_english':False,'fingerprint':result['fingerprint']}
