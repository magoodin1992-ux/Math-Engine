"""MU-6: versioned, exact-dependency selective replay over the MU-5 journal.

Only explicit, supported typed native tasks and finite exact-integer source
bindings are executable. A recorded source is never thereby a world fact.
The cache lives in the *same* shared SQLite ledger. Inputs with no validated
coverage/English proof remain conditional, never English SETTLED.

No autonomous worker, polling, scheduled job, task runner or background loop.
Every evaluation is an explicit synchronous API call.
"""
from __future__ import annotations
from copy import deepcopy
from hashlib import sha256
import json

from .shared_ledger import SharedLedgerError, require, digest, _text, _textblob
from .shared_nrh import base, _canonical

GOAL_SCHEMA = 'MATH_ENGINE_MU6_GOAL_V1'
RESULT_SCHEMA = 'MATH_ENGINE_MU6_REPLAY_RESULT_V1'
ROLES = frozenset({'DEFINITION','SOURCE','EVIDENCE','GUARD','COVER','POLICY',
                   'FRAME','PREMISE','PROOF','OPERATOR','SCOPE'})
CONTROL = frozenset({'schema','kind','action','mode','operation','method','domain'})
MAX_GOALS = 1024
MAX_REFS = 256


def _ref(ref):
    require(type(ref) is dict and set(ref) == {'namespace','address','scope','role'} and
            all(_text(ref[x]) for x in ('namespace','address','scope')) and
            ref['role'] in ROLES, 'MU6_INVALID_DEPENDENCY_REFERENCE')
    return deepcopy(ref)


def _key(ref):
    return (ref['namespace'],ref['address'],ref['scope'])


def _validate_goal(spec):
    require(type(spec) is dict and set(spec) == {'schema','id','scope','task',
                'bindings','observes','support_sets','upstream'}, 'MU6_BAD_GOAL_SHAPE')
    require(spec['schema'] == GOAL_SCHEMA and _text(spec['id']) and _text(spec['scope'])
            and type(spec['task']) is dict and type(spec['bindings']) is list and
            type(spec['observes']) is list and type(spec['support_sets']) is list and
            type(spec['upstream']) is list, 'MU6_BAD_GOAL')
    require(len(spec['bindings']) <= MAX_REFS and len(spec['observes']) <= MAX_REFS and
            len(spec['support_sets']) <= MAX_REFS and len(spec['upstream']) <= MAX_REFS,
            'MU6_GOAL_RESOURCE_LIMIT')
    require(len(set(spec['upstream'])) == len(spec['upstream']) and
            all(_text(x) and x != spec['id'] for x in spec['upstream']),
            'MU6_BAD_GOAL_DEPENDENCY')
    refs = [_ref(ref) for ref in spec['observes']]
    require(len({_key(r) + (r['role'],) for r in refs}) == len(refs),
            'MU6_DUPLICATE_OBSERVATION')
    for group in spec['support_sets']:
        require(type(group) is list and 0 < len(group) <= MAX_REFS,
                'MU6_INVALID_SUPPORT_SET')
        checked = [_ref(r) for r in group]
        require(len({_key(r) + (r['role'],) for r in checked}) == len(checked),
                'MU6_DUPLICATE_SUPPORT')
    paths = set()
    for b in spec['bindings']:
        require(type(b) is dict and set(b) == {'ref','path'} and
                type(b['path']) is list and 1 <= len(b['path']) <= 16,
                'MU6_INVALID_OPERAND_BINDING')
        source = _ref(b['ref'])
        require(source['role'] == 'DEFINITION', 'MU6_OPERAND_REQUIRES_DEFINITION')
        path = b['path']
        require(all((type(p) is str and bool(p) and p not in CONTROL) or
                    (type(p) is int and p >= 0) for p in path),
                'MU6_CONTROL_FIELD_BINDING_FORBIDDEN')
        require(_canonical(path) not in paths, 'MU6_DUPLICATE_BINDING_PATH')
        paths.add(_canonical(path))
        node = spec['task']
        for p in path:
            require((type(node) is dict and type(p) is str and p in node) or
                    (type(node) is list and type(p) is int and p < len(node)),
                    'MU6_OPERAND_PATH_NOT_FOUND')
            node = node[p]
        require(node == {'$shared_integer': ':'.join(_key(source))},
                'MU6_MISMATCHED_OPERAND_PLACEHOLDER')
    _textblob(spec)
    return deepcopy(spec)


class SharedReplay:
    """Synchronous query registry and evidence-sensitive memoization on one ledger."""
    def __init__(self, ledger, engine, registry):
        self.ledger = ledger
        self.engine = engine
        self.registry = registry
        self.db = ledger.db
        self.ledger.verify_integrity()
        # Replay metadata are not learning admissions. The MU-5 immutable
        # knowledge revision/hash chain is preserved byte-for-byte.
        self.db.execute('''CREATE TABLE IF NOT EXISTS replay_goals(
            goal_id TEXT PRIMARY KEY, spec TEXT NOT NULL, spec_sha256 TEXT NOT NULL)''')
        self.db.execute('''CREATE TABLE IF NOT EXISTS replay_snapshots(
            goal_id TEXT NOT NULL REFERENCES replay_goals(goal_id),
            revision INTEGER NOT NULL, context_sha256 TEXT NOT NULL,
            dependency_sha256 TEXT NOT NULL, outcome TEXT NOT NULL,
            outcome_sha256 TEXT NOT NULL,
            PRIMARY KEY(goal_id,revision,context_sha256))''')
        self.ledger._check_shape()

    def register(self, goal):
        spec = _validate_goal(goal)
        sid = spec['id']
        self.registry.request(spec['task'])
        # Reject missing upstream goals, including forward references and cycles.
        for dep in spec['upstream']:
            require(self.db.execute('SELECT 1 FROM replay_goals WHERE goal_id=?',
                                    (dep,)).fetchone() is not None,
                    'MU6_MISSING_UPSTREAM_GOAL')
        serialized = _textblob(spec)
        h = sha256(serialized.encode()).hexdigest()
        self.db.execute('BEGIN IMMEDIATE')
        try:
            prior = self.db.execute('SELECT spec_sha256 FROM replay_goals WHERE goal_id=?',
                                    (sid,)).fetchone()
            require(prior is None or prior[0] == h, 'MU6_IMMUTABLE_GOAL_ID')
            if prior is None:
                self.db.execute('INSERT INTO replay_goals VALUES(?,?,?)',(sid,serialized,h))
            self.db.execute('COMMIT')
        except BaseException:
            self.db.execute('ROLLBACK')
            raise
        return {'goal_id':sid,'spec_sha256':h,'registered':prior is None}

    def _goal(self, goal_id):
        require(_text(goal_id), 'MU6_BAD_GOAL_ID')
        row=self.db.execute('SELECT spec,spec_sha256 FROM replay_goals WHERE goal_id=?',
                            (goal_id,)).fetchone()
        require(row is not None and sha256(row[0].encode()).hexdigest()==row[1],
                'MU6_UNKNOWN_OR_TAMPERED_GOAL')
        spec=_validate_goal(json.loads(row[0]))
        require(spec['id']==goal_id and row[0]==_textblob(spec),
                'MU6_GOAL_CONTENT_TAMPERED')
        return spec

    def _source(self, ref, revision, external_pins, visited=None):
        """Complete transitive local-dependency footprint; no silent revision drift."""
        if visited is None: visited=set()
        key=_key(ref)
        current=self.ledger._latest(*key,revision)
        if current is None:
            return {'key':list(key),'role':ref['role'],'record':None,'state':'MISSING',
                    'dependencies':[]}
        record=current['effect']
        require(current['record_id'] == 'record:' +
                digest({'effect':record,'revision':current['revision']}),
                'MU6_SOURCE_RECORD_TAMPERED')
        fingerprint={'key':list(key),'role':ref['role'],
                     'record':current['record_id'],'revision':current['revision'],
                     'state':current['disposition']}
        if current['record_id'] in visited:
            raise SharedLedgerError('MU6_CYCLIC_SOURCE_DEPENDENCY')
        require(len(visited)<512,'MU6_DEPENDENCY_DEPTH_LIMIT')
        children=[]
        stale=False
        for dep in record['dependencies']:
            if dep['origin']=='LOCAL':
                child_ref={'namespace':dep['namespace'],'address':dep['address'],
                           'scope':dep['scope'],'role':'SOURCE'}
                child=self._source(child_ref,revision,external_pins,
                                   visited | {current['record_id']})
                if child.get('revision') != dep['revision'] or child['state'] != 'EFFECTIVE':
                    stale=True
                children.append(child)
            else:
                external_key=':'.join((dep['namespace'],dep['address'],dep['scope']))
                pin=external_pins.get(external_key)
                # Absent live recheck is recorded, not treated as a verified
                # match. When a pin is supplied, a mismatch invalidates.
                if pin is not None and pin != dep['source_digest']:
                    stale=True
                children.append({'external':external_key,'source_revision':dep['revision'],
                                 'pinned_digest':dep['source_digest'],
                                 'observed_digest':pin,
                                 'status':'UNCHECKED' if pin is None else
                                          ('MATCH' if pin==dep['source_digest'] else 'CHANGED')})
        fingerprint['dependencies']=children
        fingerprint['state']='STALE_DEPENDENCY' if stale else current['disposition']
        return fingerprint

    def _snapshot(self, spec, revision, external_pins, upstream):
        refs=[]
        for b in spec['bindings']:
            refs.append(b['ref'])
        refs += spec['observes']
        for group in spec['support_sets']:
            refs.extend(group)
        seen=set(); footprints=[]
        for ref in refs:
            key= _key(ref) + (ref['role'],)
            if key not in seen:
                seen.add(key)
                footprints.append(self._source(ref,revision,external_pins))
        capability=self.registry.request(spec['task'])
        authority={'address':capability.address,
                   'request_schema':capability.request_schema,
                   'proof_schema':capability.proof_schema,
                   'solver_sha256':capability.source_hash,
                   'checker_sha256':capability.checker_hash}
        parts={'goal':digest(spec),'dependencies':footprints,'authority':authority,
               'upstream':[[key,digest(value['outcome'])] for key,value in upstream.items()]}
        return footprints, authority, digest(parts)

    def _calculate(self, spec, revision, footprints, upstream):
        by_key={tuple(fp['key']):fp for fp in footprints}
        unresolved=[]
        required_keys={_key(b['ref']) for b in spec['bindings']}
        required_keys.update(_key(ref) for ref in spec['observes'])
        for fp in footprints:
            # Independent alternative supports are not all simultaneous
            # premises. One withdrawn witness must not cancel a second,
            # independently sufficient and still-effective witness.
            if fp['state'] != 'EFFECTIVE' and tuple(fp['key']) in required_keys:
                unresolved.append({'source':fp['key'],'role':fp['role'],
                                   'reason':fp['state']})
        for upstream_id, prior in upstream.items():
            if prior['outcome']['status'] != 'CONDITIONAL':
                unresolved.append({'upstream':upstream_id,
                                   'reason':'UPSTREAM_UNRESOLVED'})
        supports=[]
        for group in spec['support_sets']:
            alive=all(by_key[_key(ref)]['state']=='EFFECTIVE' for ref in group)
            supports.append({'source_keys':[list(_key(ref)) for ref in group],
                             'available':alive})
        if supports and not any(g['available'] for g in supports):
            unresolved.append({'reason':'NO_SURVIVING_INDEPENDENT_SUPPORT'})
        if unresolved:
            status='OPEN-USE' if any(x.get('role')=='DEFINITION' and
                                     x.get('reason') in ('MISSING','OPEN')
                                     for x in unresolved) else 'PROOF-PENDING'
            return {'status':status,'scope':spec['scope'],'native_receipt':None,
                    'resolved_task':None,'unresolved':unresolved,
                    'support_sets':supports,'settled_english':False,
                    'dependency_footprints':footprints}
        task=deepcopy(spec['task'])
        for binding in spec['bindings']:
            ref=binding['ref']
            row=self.ledger._latest(*_key(ref),revision)
            effect=row['effect']
            require(effect['kind']=='DEFINITION' and
                    effect['value_type']==base('ExactInteger') and
                    type(effect['payload']) is dict and
                    type(effect['payload'].get('value')) is int,
                    'MU6_BINDING_TYPE_NOT_CERTIFIED')
            target=task
            for segment in binding['path'][:-1]: target=target[segment]
            target[binding['path'][-1]]=effect['payload']['value']
        # Native request checking/solving remains the existing independent path.
        receipt=self.engine.solve_with_epistemic_receipt(task,
                                                         scope=spec['scope'],
                                                         version=revision)
        checked=self.engine.verify_epistemic_receipt(receipt)
        require(checked['status'] == receipt['status'],
                'MU6_NATIVE_RECEIPT_REPLAY_MISMATCH')
        return {'status':'CONDITIONAL' if receipt['evidence_status']=='NATIVE_CERTIFIED_SCOPED'
                           else 'PROOF-PENDING',
                'scope':spec['scope'],'native_receipt':receipt,
                'resolved_task':task,'unresolved':receipt['unresolved'],
                'support_sets':supports,'settled_english':False,
                'dependency_footprints':footprints}

    def replay(self, goal_id, *, revision=None, external_pins=None,
               selective=True, _stack=None):
        """One synchronous, explicitly requested goal replay; no background work."""
        spec=self._goal(goal_id)
        at=self.ledger.revision() if revision is None else revision
        require(type(at) is int and 0<=at<=self.ledger.revision(),
                'MU6_UNAVAILABLE_SNAPSHOT')
        pins=deepcopy(external_pins) if external_pins is not None else {}
        require(type(pins) is dict and all(type(k) is str and type(v) is str and
                        len(v)==64 for k,v in pins.items()),'MU6_INVALID_EXTERNAL_PINS')
        stack=() if _stack is None else _stack
        require(goal_id not in stack and len(stack)<64,'MU6_GOAL_DEPENDENCY_CYCLE')
        upstream={k:self.replay(k,revision=at,external_pins=pins,
                                selective=selective,_stack=stack+(goal_id,))
                  for k in spec['upstream']}
        footprints,authority,fp=self._snapshot(spec,at,pins,upstream)
        context=digest({'external_pins':pins})
        row=self.db.execute('''SELECT dependency_sha256,outcome,outcome_sha256
            FROM replay_snapshots WHERE goal_id=? AND revision=? AND context_sha256=?''',
            (goal_id,at,context)).fetchone()
        if row:
            require(digest(json.loads(row[1])) == row[2],
                    'MU6_CACHED_OUTCOME_TAMPERED')
            require(row[0] == fp,'MU6_SNAPSHOT_DEPENDENCY_FINGERPRINT_CONFLICT')
        if selective:
            candidate=self.db.execute('''SELECT outcome,outcome_sha256 FROM replay_snapshots
                WHERE goal_id=? AND dependency_sha256=? ORDER BY revision DESC LIMIT 1''',
                (goal_id,fp)).fetchone()
            if candidate:
                outcome=json.loads(candidate[0])
                require(digest(outcome)==candidate[1],'MU6_REUSED_OUTCOME_TAMPERED')
                # A mathematical proof is replayed against the CURRENT checker
                # before it can be reused; previous status alone is insufficient.
                if outcome['native_receipt'] is not None:
                    check=self.engine.verify_epistemic_receipt(outcome['native_receipt'])
                    require(check['status']==outcome['native_receipt']['status'],
                            'MU6_CACHED_NATIVE_PROOF_INVALID')
                    # Transport the *same checked* native proof to the new
                    # effective snapshot only when all dependencies and native
                    # authority pins matched. Repackage + recheck the receipt,
                    # preserving exact version in the observable result.
                    from .epistemic_bridge import _package
                    body={k:v for k,v in outcome['native_receipt'].items()
                          if k!='fingerprint'}
                    body['version']=at
                    outcome['native_receipt']=_package(body)
                    self.engine.verify_epistemic_receipt(outcome['native_receipt'])
                self._save(goal_id,at,context,fp,outcome)
                return {'schema':RESULT_SCHEMA,'goal_id':goal_id,'revision':at,
                        'dependency_sha256':fp,'outcome':outcome,'reused':True}
        outcome=self._calculate(spec,at,footprints,upstream)
        _textblob(outcome)
        self._save(goal_id,at,context,fp,outcome)
        return {'schema':RESULT_SCHEMA,'goal_id':goal_id,'revision':at,
                'dependency_sha256':fp,'outcome':outcome,'reused':False}

    def _save(self,goal_id,revision,context,fp,outcome):
        serialized=_textblob(outcome)
        digest_out=digest(outcome)
        self.db.execute('BEGIN IMMEDIATE')
        try:
            prior=self.db.execute('''SELECT dependency_sha256,outcome_sha256 FROM
                replay_snapshots WHERE goal_id=? AND revision=? AND context_sha256=?''',
                (goal_id,revision,context)).fetchone()
            if prior is not None and prior!=(fp,digest_out):
                original=self.db.execute('''SELECT outcome FROM replay_snapshots
                    WHERE goal_id=? AND revision=? AND context_sha256=?''',
                    (goal_id,revision,context)).fetchone()[0]
                require(prior[0]==fp and self._observables(json.loads(original))==
                        self._observables(outcome),
                        'MU6_NONDETERMINISTIC_REPLAY_OR_CHANGED_CONTEXT')
            if prior is None:
                self.db.execute('INSERT INTO replay_snapshots VALUES(?,?,?,?,?,?)',
                                (goal_id,revision,context,fp,serialized,digest_out))
            self.db.execute('COMMIT')
        except BaseException:
            self.db.execute('ROLLBACK')
            raise

    @staticmethod
    def _observables(outcome):
        receipt=outcome['native_receipt']
        checked=None if receipt is None else {
            'result':receipt['result'],'certificate':receipt['certificate'],
            'evidence_status':receipt['evidence_status'],
            'status':receipt['status'],'scope':receipt['scope'],
            'assumptions':receipt['assumptions']}
        return {'status':outcome['status'],'scope':outcome['scope'],
                'native':checked,'task':outcome['resolved_task'],
                'unresolved':outcome['unresolved'],
                'support_sets':outcome['support_sets'],
                'settled_english':outcome['settled_english'],
                'dependency_footprints':outcome['dependency_footprints']}

    def affected(self, from_revision, to_revision, *, external_before=None,
                 external_after=None):
        """Conservative declared-dependency candidate set; replay still checks pins."""
        require(type(from_revision) is int and type(to_revision) is int and
                0<=from_revision<=to_revision<=self.ledger.revision(),
                'MU6_INVALID_REVISION_RANGE')
        changed=set()
        for ns,ad,sc in self.db.execute('''SELECT DISTINCT namespace,address,scope
            FROM records WHERE revision>? AND revision<=?''',
            (from_revision,to_revision)):
            changed.add((ns,ad,sc))
        before={} if external_before is None else external_before
        after={} if external_after is None else external_after
        require(type(before) is dict and type(after) is dict,
                'MU6_BAD_EXTERNAL_CHANGE_CONTEXT')
        rows=self.db.execute('SELECT goal_id FROM replay_goals ORDER BY goal_id').fetchall()
        affected=set()
        for (goal_id,) in rows:
            spec=self._goal(goal_id)
            refs=[b['ref'] for b in spec['bindings']]+spec['observes']
            for group in spec['support_sets']:refs.extend(group)
            if any(digest(self._source(ref,from_revision,before)) !=
                   digest(self._source(ref,to_revision,after)) for ref in refs):
                affected.add(goal_id)
        # Transitive dependency closure; upstream ids were required to exist at
        # registration, so no unknown or cyclical references can appear here.
        while True:
            new={gid for (gid,) in rows if gid not in affected and
                 any(dep in affected for dep in self._goal(gid)['upstream'])}
            if not new: break
            affected.update(new)
        return {'changed_addresses':sorted(changed),'affected_goals':sorted(affected),
                'note':'Declared direct/dependent candidates; nested source pins checked at replay.'}

    def verify(self):
        journal=self.ledger.verify_integrity()
        goals=self.db.execute('SELECT goal_id,spec,spec_sha256 FROM replay_goals').fetchall()
        for key,data,pin in goals:
            require(sha256(data.encode()).hexdigest()==pin and
                    _validate_goal(json.loads(data))['id']==key,
                    'MU6_REGISTERED_GOAL_TAMPERED')
        count=0
        for (goal_id,version,ctx,fp,outcome,pin) in self.db.execute('''SELECT
            goal_id,revision,context_sha256,dependency_sha256,outcome,outcome_sha256
            FROM replay_snapshots'''):
            count+=1
            require(self.db.execute('SELECT 1 FROM replay_goals WHERE goal_id=?',
                                    (goal_id,)).fetchone() and
                    version<=journal['revision'] and digest(json.loads(outcome))==pin and
                    len(fp)==len(ctx)==64,
                    'MU6_SNAPSHOT_INTEGRITY_FAILURE')
        return {'journal':journal,'registered_goals':len(goals),
                'stored_snapshots':count,'status':'MU6_SCOPED_REPLAY_INDEX_INTEGRITY_OK'}
