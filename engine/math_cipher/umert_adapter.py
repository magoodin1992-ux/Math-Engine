"""MU-8: source/force-preserving, bidirectional UMERT boundary for Math Engine.

An independent UMERT runtime can export witnessed chart results as data. They
are *not* independently certified English-to-mathematics translations. Exact
typed mathematical requests use the existing MU-7 evaluator; source-witnessed
finite integer teaching/correction uses MU-5. Unsupported linguistic claims
enter the MU-4 pending route. No extra solver, grammar, database or worker.
"""
from __future__ import annotations

from copy import deepcopy

from .shared_ledger import digest, require, _text, _textblob
from .shared_execution import GOAL as MU7_GOAL, RESULT as MU7_RESULT, _external_gaps

PACKET = 'MATH_ENGINE_MU8_UMERT_PACKET_V1'
INTERPRETATION = 'MATH_ENGINE_MU8_UMERT_INTERPRETATION_V1'
RESPONSE = 'MATH_ENGINE_MU8_UMERT_RESPONSE_V1'
READBACK = 'MATH_ENGINE_MU8_UMERT_READBACK_V1'
KINDS = frozenset({'TYPED_QUERY', 'READING', 'TEACH_INTEGER', 'CORRECT_INTEGER'})
FORCES = frozenset({'ASK', 'ASSERT', 'DIRECT', 'DEFINE', 'MENTION', 'INCOMPLETE', 'TYPED_MATH'})


def _reading_snapshot(reading, encode, depth=0):
    require(depth <= 48, 'MU8_READING_DEPTH_LIMIT')
    return {
        'category':reading.category,
        'start':reading.start, 'end':reading.end,
        'term':None if reading.term is None else encode(reading.term),
        'force':reading.force,
        'origins':list(reading.origins),
        'evidence':list(reading.evidence),
        'branches':list(reading.branches),
        'unresolved':list(reading.unresolved),
        'joint':[list(x) for x in reading.joint],
        'qualifications':encode(reading.qualifications),
        'children':[_reading_snapshot(r, encode, depth+1) for r in reading.children],
    }


def export_interpretation(interpretation):
    """Freeze an actual UMERT E3 Interpretation without importing its code at startup.

    The output is an *observation record*, not a proof that its linguistic
    choices are warranted. Called by the independent UMERT client when present.
    """
    from umert.english import Interpretation as SourceInterpretation
    from umert.codec import encode
    require(isinstance(interpretation, SourceInterpretation),
            'MU8_NOT_AN_UMERT_INTERPRETATION')
    source = {
        'schema':INTERPRETATION,
        'utterance':interpretation.utterance,
        'tokens':[list(t) for t in interpretation.tokens],
        'revision':interpretation.revision,
        'scope':interpretation.scope,
        'category':interpretation.category,
        'status':interpretation.status,
        'readings':[_reading_snapshot(r,encode) for r in interpretation.readings],
        'fragments':[_reading_snapshot(r,encode) for r in interpretation.fragments],
        'residuals':[list(x) for x in interpretation.residuals],
        'indexed_forms':[list(x) for x in interpretation.indexed_forms],
    }
    _textblob(source)
    source['fingerprint'] = digest(source)
    return source


def _check_interpretation(value, scope, revision):
    if value is None:
        return None
    require(type(value) is dict and set(value) == {
        'schema','utterance','tokens','revision','scope','category','status',
        'readings','fragments','residuals','indexed_forms','fingerprint'},
        'MU8_INVALID_INTERPRETATION_SHAPE')
    require(value['schema']==INTERPRETATION and value['scope']==scope and
            value['revision']==revision and type(value['utterance']) is str and
            type(value['category']) is str and type(value['status']) is str and
            all(type(value[k]) is list for k in ('tokens','readings','fragments',
            'residuals','indexed_forms')), 'MU8_INTERPRETATION_CONTEXT_MISMATCH')
    body={k:v for k,v in value.items() if k!='fingerprint'}
    _textblob(body)
    require(value['fingerprint']==digest(body),'MU8_INTERPRETATION_HASH_MISMATCH')
    return deepcopy(value)


def _validate_request(packet):
    require(type(packet) is dict and set(packet) == {
        'schema','kind','force','scope','math_snapshot','umert_revision',
        'interpretation','goal','use_id','expected_revision','submission_id'},
        'MU8_INVALID_PACKET_SHAPE')
    kind=packet['kind']
    require(packet['schema']==PACKET and kind in KINDS and
            packet['force'] in FORCES and _text(packet['scope']) and
            type(packet['math_snapshot']) is int and packet['math_snapshot']>=0 and
            type(packet['umert_revision']) is int and packet['umert_revision']>=0,
            'MU8_INVALID_PACKET_CONTEXT')
    _check_interpretation(packet['interpretation'],packet['scope'],packet['umert_revision'])
    if kind == 'TYPED_QUERY':
        require(packet['force'] in ('ASK','TYPED_MATH') and
                type(packet['goal']) is dict and packet['goal'].get('schema')==MU7_GOAL and
                packet['goal'].get('scope')==packet['scope'] and
                packet['use_id'] is None and packet['submission_id'] is None and
                packet['expected_revision'] is None,
                'MU8_INVALID_TYPED_QUERY')
    elif kind == 'READING':
        require(packet['interpretation'] is not None and packet['goal'] is None and
                packet['use_id'] is None and packet['expected_revision'] is None and
                packet['submission_id'] is None,
                'MU8_INVALID_READING_PACKET')
    else:
        require(packet['force']=='DEFINE' and packet['goal'] is None and
                _text(packet['use_id']) and
                type(packet['expected_revision']) is int and
                packet['expected_revision']>=0 and
                packet['math_snapshot']==packet['expected_revision'] and
                _text(packet['submission_id']), 'MU8_INVALID_LEARNING_PACKET')
    _textblob(packet)
    return deepcopy(packet)


def _package(packet, status, *, underlying=None, learning=None, unresolved=None):
    body = {
        'schema':RESPONSE, 'kind':packet['kind'], 'scope':packet['scope'],
        'force':packet['force'], 'math_snapshot':packet['math_snapshot'],
        'umert_revision':packet['umert_revision'],
        'request':deepcopy(packet), 'request_sha256':digest(packet),
        'status':status, 'underlying':deepcopy(underlying),
        'learning':deepcopy(learning), 'interpretation':deepcopy(packet['interpretation']),
        'unresolved':deepcopy(unresolved or []),
        'settled_english':False,
        'learning_effect':'ADMITTED' if learning is not None else 'NONE',
    }
    _textblob(body)
    return dict(body, fingerprint=digest(body))


def _pending_goal(request, reason):
    interpretation=request['interpretation']
    return {'schema':MU7_GOAL, 'mode':'UMERT_PENDING', 'scope':request['scope'],
            'payload':{
                'regime':'P0',
                'proposed_status':('WITNESSED' if interpretation['status']=='CLOSED'
                                   else 'OPEN-USE'),
                'typed_goal':{'interpretation_sha256':interpretation['fingerprint'],
                              'requested_native_goal':request['goal'],
                              'force':request['force'],
                              'umert_source_revision':request['umert_revision']},
                'layer':'SOURCE_ATTRIBUTED', 'reason':reason,
                'dependencies':[],
            }}


def _live_umert_pins(engine, request, umert_database, external_pins):
    """Re-read exact E1/E2 source evidence instead of trusting a supplied hash.

    The native shared ledger and UMERT remain separate. For the currently
    qualified finite-integer fragment, only an independently witnessed source
    record matching the ledger's complete effective effect can license a pin.
    Missing source access remains pending; conflicting evidence fails closed.
    """
    pins={} if external_pins is None else deepcopy(external_pins)
    goal=request['goal']
    if goal['mode'] not in ('SOURCE_BOUND','REGISTERED_GOAL'):
        return pins
    if goal['mode']=='SOURCE_BOUND':
        spec=goal['payload']
    else:
        spec=engine._replay._goal(goal['payload']['goal_id'])
    refs=[x['ref'] for x in spec['bindings']]+spec['observes']
    for group in spec['support_sets']:
        refs.extend(group)
    for ref in refs:
        if ref['namespace']!='umert':
            continue
        row=engine.shared_knowledge_read('umert',ref['address'],ref['scope'],
                                         revision=request['math_snapshot'])
        if row is None:
            continue
        effect=row['effect']
        for dep in effect['dependencies']:
            if dep['origin']!='EXTERNAL' or dep['namespace']!='umert_source':
                continue
            key=':'.join((dep['namespace'],dep['address'],dep['scope']))
            # A claimed matching pin has no authority without reading UMERT.
            pins.pop(key,None)
            if umert_database is None:
                continue
            from .shared_ledger import witnessed_umert_integer_effect
            actual=witnessed_umert_integer_effect(
                umert_database,use_id=ref['address'],scope=ref['scope'],
                source_revision=request['umert_revision'],
                supersedes=effect['supersedes'])
            require(actual==effect and
                    actual['dependencies']==[dep],
                    'MU8_LIVE_UMERT_SOURCE_DISAGREES_WITH_LEDGER')
            pins[key]=dep['source_digest']
    return pins


def dispatch(engine, packet, *, umert_database=None, external_pins=None):
    """Execute one manually submitted boundary record, with no silent imports.

    Typed queries cannot carry an E3 chart reading into native mathematics until
    a separately verified English-to-native translation checker exists. A
    source-witnessed UMERT Definition is admitted only through MU-5 and always
    stays source-attributed. An attributed assertion or imperative never
    becomes a mathematical premise by force type alone.
    """
    engine._ready()
    request=_validate_request(packet)
    kind=request['kind']; snapshot=request['math_snapshot']
    require(snapshot <= engine.shared_knowledge_revision(), 'MU8_UNKNOWN_SHARED_SNAPSHOT')
    if kind == 'TYPED_QUERY':
        if request['interpretation'] is not None:
            reason='E3_READING_TO_NATIVE_GOAL_EQUIVALENCE_NOT_CERTIFIED'
            pending=engine.evaluate(snapshot,_pending_goal(request,reason))
            engine.verify_shared_evaluation(pending)
            return _package(request,'PROOF-PENDING',underlying=pending,
                            unresolved=[{'reason':reason}])
        pins=_live_umert_pins(engine,request,umert_database,external_pins)
        result=engine.evaluate(snapshot,request['goal'],external_pins=pins)
        engine.verify_shared_evaluation(result)
        return _package(request,result['status'],underlying=result,
                        unresolved=result['unresolved'])
    if kind == 'READING':
        reading=request['interpretation']
        reason='E3_READING_SOURCE_LICENSE_NOT_CERTIFIED_FOR_MERGER'
        pending=engine.evaluate(snapshot,_pending_goal(request,reason))
        engine.verify_shared_evaluation(pending)
        unresolved=[{'reason':reason,
                     'reading_status':reading['status'],
                     'residuals':deepcopy(reading['residuals'])}]
        return _package(request,'PROOF-PENDING',underlying=pending,
                        unresolved=unresolved)
    require(umert_database is not None,'MU8_UMERT_SOURCE_DATABASE_REQUIRED')
    # A previously committed submission must reproduce the same source effect,
    # including its historical supersession target, before replaying its
    # immutable disposition. This avoids making a retry look like a correction.
    old=engine._shared.db.execute('''SELECT effect_content,revision,record_id,disposition
                 FROM submissions WHERE submission_id=?''',
                 (request['submission_id'],)).fetchone()
    if old is not None:
        import json
        from .shared_ledger import witnessed_umert_integer_effect
        prior_effect=json.loads(old[0])
        require(prior_effect.get('namespace')=='umert' and
                prior_effect.get('address')==request['use_id'] and
                prior_effect.get('scope')==request['scope'] and
                type(old[1]) is int and old[1] >= 1,
                'MU8_IDEMPOTENCY_KEY_COLLISION')
        expected=witnessed_umert_integer_effect(
            umert_database,use_id=request['use_id'],scope=request['scope'],
            source_revision=request['umert_revision'],
            supersedes=prior_effect['supersedes'])
        require(expected==prior_effect and old[1]==snapshot+1,
                'MU8_IDEMPOTENCY_SOURCE_OR_REVISION_CHANGED')
        return _package(request,'SOURCE-ATTRIBUTED',learning={
            'revision':old[1], 'record_id':old[2], 'disposition':old[3],
            'idempotent_replay':True})
    prior=engine.shared_knowledge_read('umert',request['use_id'],request['scope'],
                                       revision=snapshot)
    require((prior is None) if kind=='TEACH_INTEGER' else (prior is not None),
            'MU8_TEACH_OR_CORRECT_HISTORY_MISMATCH')
    result=engine.learn_shared_umert_integer(
        umert_database=umert_database, use_id=request['use_id'],
        scope=request['scope'], source_revision=request['umert_revision'],
        expected_revision=request['expected_revision'],
        submission_id=request['submission_id'])
    return _package(request,'SOURCE-ATTRIBUTED',learning=result)


def readback(engine, response, *, umert_database=None):
    """Check and reconstruct complete typed scope, status, alternatives, proof fields.

    This is an exact UMERT-facing *typed* readback, not an unconstrained English
    paraphrase, or automatic certification of every external English license.
    """
    engine._ready()
    require(type(response) is dict and set(response) == {
        'schema','kind','scope','force','math_snapshot','umert_revision','request',
        'request_sha256','status','underlying','learning','interpretation',
        'unresolved','settled_english','learning_effect','fingerprint'},
        'MU8_INVALID_RESPONSE_SHAPE')
    body={k:v for k,v in response.items() if k!='fingerprint'}
    require(response['schema']==RESPONSE and response['fingerprint']==digest(body),
            'MU8_RESPONSE_TAMPERED')
    packet=_validate_request(response['request'])
    require(response['request_sha256']==digest(packet) and
            all(response[k]==packet[k] for k in ('kind','scope','force',
            'math_snapshot','umert_revision')) and
            response['interpretation']==packet['interpretation'] and
            response['settled_english'] is False,
            'MU8_RESPONSE_CONTEXT_CHANGED')
    if packet['kind']=='TYPED_QUERY' and packet['interpretation'] is None:
        underlying=response['underlying']
        require(type(underlying) is dict and underlying.get('schema')==MU7_RESULT and
                response['learning'] is None and
                response['learning_effect']=='NONE' and
                response['status']==underlying['status'] and
                response['unresolved']==underlying['unresolved'] and
                underlying['input']==packet['goal'] and
                underlying['snapshot']==packet['math_snapshot'] and
                underlying['scope']==packet['scope'],
                'MU8_TYPED_RESULT_MISMATCH')
        engine.verify_shared_evaluation(underlying)
        # When the independent source is available, checked source-bound
        # results must still refer to the *actual* effective UMERT evidence.
        # A native proof alone does not authenticate a caller-edited dependency
        # footprint or a later change to the external definition.
        if (umert_database is not None and
                packet['goal']['mode']=='SOURCE_BOUND' and
                underlying['native_receipt'] is not None):
            from .shared_replay import GOAL_SCHEMA, _validate_goal
            payload=packet['goal']['payload']
            spec=_validate_goal({
                'schema':GOAL_SCHEMA,
                'id':'mu7:'+digest({'scope':packet['scope'],'payload':payload}),
                'scope':packet['scope'],'task':payload['task'],
                'bindings':payload['bindings'], 'observes':payload['observes'],
                'support_sets':payload['support_sets'], 'upstream':[]})
            live_pins=_live_umert_pins(engine,packet,umert_database,None)
            footprints,authority,_=engine._replay._snapshot(
                spec,packet['math_snapshot'],live_pins,{})
            require(underlying['dependencies']==footprints and
                    underlying['authority']==underlying['native_receipt']['authority'] and
                    not _external_gaps(footprints),
                    'MU8_SOURCE_RESULT_EVIDENCE_MISMATCH')
    elif packet['kind'] in ('TYPED_QUERY','READING'):
        pending=response['underlying']
        reason=('E3_READING_TO_NATIVE_GOAL_EQUIVALENCE_NOT_CERTIFIED'
                if packet['kind']=='TYPED_QUERY' else
                'E3_READING_SOURCE_LICENSE_NOT_CERTIFIED_FOR_MERGER')
        require(type(pending) is dict and pending.get('schema')==MU7_RESULT and
                pending.get('input')==_pending_goal(packet,reason) and
                pending.get('status')=='PROOF-PENDING' and
                pending.get('native_receipt') is None and
                pending.get('snapshot')==packet['math_snapshot'] and
                response['learning'] is None and
                response['learning_effect']=='NONE' and
                response['status']=='PROOF-PENDING',
                'MU8_UNCHECKED_READING_PROMOTED')
        expected_unresolved = ([{'reason':reason}] if packet['kind']=='TYPED_QUERY'
            else [{'reason':reason,
                   'reading_status':packet['interpretation']['status'],
                   'residuals':deepcopy(packet['interpretation']['residuals'])}])
        require(response['unresolved']==expected_unresolved,
                'MU8_READING_RESIDUAL_MISMATCH')
        engine.verify_shared_evaluation(pending)
    else:
        learning=response['learning']
        require(response['underlying'] is None and type(learning) is dict and
                response['learning_effect']=='ADMITTED' and
                response['status']=='SOURCE-ATTRIBUTED' and
                response['unresolved']==[] and
                type(learning.get('revision')) is int,
                'MU8_UNCHECKED_LEARNING_PROMOTED')
        record=engine.shared_knowledge_read('umert',packet['use_id'],packet['scope'],
                                            revision=learning['revision'])
        require(record is not None and record['revision']==learning['revision'] and
                record['record_id']==learning.get('record_id') and
                record['effect']['source'] and
                record['effect']['layer']=='SOURCE_ATTRIBUTED' and
                record['effect']['address']==packet['use_id'] and
                record['effect']['scope']==packet['scope'],
                'MU8_LEARNING_RECORD_MISSING')
        # Verify the named source evidence when the external UMERT store is available.
        if umert_database is not None:
            from .shared_ledger import witnessed_umert_integer_effect
            expected=witnessed_umert_integer_effect(umert_database,
                use_id=packet['use_id'],scope=packet['scope'],
                source_revision=packet['umert_revision'],
                supersedes=record['effect']['supersedes'])
            require(expected==record['effect'],'MU8_LEARNING_SOURCE_CHANGED')
    return {'schema':READBACK,'kind':response['kind'],'scope':response['scope'],
            'force':response['force'],'math_snapshot':response['math_snapshot'],
            'umert_revision':response['umert_revision'],
            'status':response['status'],
            'interpretation':deepcopy(response['interpretation']),
            'mathematical_result':deepcopy(response['underlying']),
            'learning':deepcopy(response['learning']),
            'unresolved':deepcopy(response['unresolved']),
            'settled_english':False, 'response_sha256':response['fingerprint']}
