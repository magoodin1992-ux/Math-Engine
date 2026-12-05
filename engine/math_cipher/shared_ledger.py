"""DGR-MU-5: one logical, revisioned Math Engine / UMERT admission journal.

This is a knowledge *state*, not a theorem prover or English interpreter.
Native mathematical authority remains the existing MathEngine verifier; a
source-observed definition is only a source-attributed local stipulation.
No original UMERT or Math Engine parent/learning database is written here.

The journal stores full typed effects, supports exact historic reads, retries,
content-sensitive deduplication, explicit supersession and atomic CAS commits.
Source-checked native results can be admitted only through admit_native(),
which invokes the separately implemented MU-4 replay checker.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import json
import sqlite3

from .shared_nrh import _canonical, _safe_json, normalize_type, base, SharedNRH

SCHEMA = 'MATH_ENGINE_UMERT_SHARED_KNOWLEDGE_LEDGER_V1'
EFFECT_SCHEMA = 'MATH_ENGINE_MU5_EFFECT_V1'
KINDS = frozenset({'DEFINITION','EVIDENCE','PREMISE','OPEN','RETRACTION','RESULT'})
MODES = frozenset({'SOURCE_SUPPLIED','UNVERIFIED','OPEN','NATIVE_CHECKED'})
LAYERS = frozenset({'SOURCE_ATTRIBUTED','MATHEMATICAL','HYPOTHETICAL',
                    'QUOTED','OBSERVATION','UNRESOLVED'})
MAX_BLOB = 1048576
MAX_DEPENDENCIES = 256

class SharedLedgerError(ValueError):
    pass


def require(check, reason):
    if not check:
        raise SharedLedgerError(reason)


def digest(obj):
    return sha256(_canonical(obj).encode('utf-8')).hexdigest()


def _text(value):
    return type(value) is str and 0 < len(value) <= 256 and '\x00' not in value


def _textblob(obj):
    encoded = _canonical(obj)
    require(len(encoded.encode('utf-8')) <= MAX_BLOB, 'EFFECT_RESOURCE_LIMIT')
    return encoded


def _dependencies(entries):
    require(type(entries) is list and len(entries) <= MAX_DEPENDENCIES,
            'INVALID_DEPENDENCIES')
    seen = set()
    out = []
    for dep in entries:
        require(type(dep) is dict and set(dep) ==
                {'namespace','address','scope','revision','origin','source_digest'},
                'INVALID_DEPENDENCY_SHAPE')
        require(all(_text(dep[k]) for k in ('namespace','address','scope','origin')) and
                type(dep['revision']) is int and dep['revision'] >= 0 and
                dep['origin'] in ('LOCAL','EXTERNAL'), 'INVALID_DEPENDENCY_ID')
        require((dep['origin'] == 'LOCAL' and dep['source_digest'] is None) or
                (dep['origin'] == 'EXTERNAL' and type(dep['source_digest']) is str and
                 len(dep['source_digest']) == 64 and
                 all(c in '0123456789abcdef' for c in dep['source_digest'])),
                'INVALID_EXTERNAL_SOURCE_PIN')
        key = (dep['namespace'],dep['address'],dep['scope'],dep['revision'],dep['origin'])
        require(key not in seen, 'DUPLICATE_DEPENDENCY')
        seen.add(key)
        out.append(deepcopy(dep))
    return out


def _effect(effect, *, native_allowed=False):
    require(type(effect) is dict and set(effect) == {
        'schema','namespace','address','scope','layer','kind','source',
        'mode','value_type','payload','dependencies','supersedes'},
        'INVALID_EFFECT_SHAPE')
    require(effect['schema'] == EFFECT_SCHEMA, 'UNKNOWN_EFFECT_SCHEMA')
    require(all(_text(effect[k]) for k in ('namespace','address','scope','source')),
            'INVALID_EFFECT_IDENTITY')
    require(effect['layer'] in LAYERS and effect['kind'] in KINDS and
            effect['mode'] in MODES, 'INVALID_EFFECT_CLASSIFICATION')
    require(effect['mode'] != 'NATIVE_CHECKED' or native_allowed,
            'UNVERIFIED_NATIVE_STATUS_FORBIDDEN')
    require(effect['mode'] != 'NATIVE_CHECKED' or effect['kind'] == 'RESULT',
            'NATIVE_PROOF_WRONG_EFFECT_KIND')
    require(effect['kind'] != 'RESULT' or effect['mode'] in ('NATIVE_CHECKED','UNVERIFIED'),
            'UNVERIFIED_RESULT_STATUS_REQUIRED')
    require(effect['kind'] != 'OPEN' or effect['mode'] == 'OPEN', 'OPEN_STATUS_REQUIRED')
    require(effect['kind'] != 'RETRACTION' or effect['payload'] is None,
            'RETRACTION_HAS_NO_ASSERTIVE_PAYLOAD')
    require(effect['supersedes'] is None or _text(effect['supersedes']),
            'INVALID_SUPERSESSION_ID')
    declared = normalize_type(effect['value_type'])
    require(declared == effect['value_type'], 'NONCANONICAL_EFFECT_TYPE')
    # A structurally typed payload is not an interpreted English assertion.
    # For the finite exact-integer bridge, reject silent int/string coercion.
    if effect['kind'] == 'DEFINITION' and declared == base('ExactInteger'):
        require(type(effect['payload']) is dict and
                type(effect['payload'].get('value')) is int,
                'EXACT_INTEGER_TYPE_VIOLATION')
    if type(effect['payload']) is dict and effect['payload'].get('schema') == 'MATH_ENGINE_UMERT_SHARED_NRH_V1':
        graph = SharedNRH.from_snapshot(effect['payload'])
        require(graph.serialize() == effect['payload'], 'BAD_SHARED_NRH_PAYLOAD')
    _textblob(effect)
    out = deepcopy(effect)
    out['dependencies'] = _dependencies(effect['dependencies'])
    return out


class SharedKnowledgeLedger:
    """Serializable local journal with no mutation of protected source stores."""
    def __init__(self, path, *, create=False):
        self.path = path
        self.memory = str(path) == ':memory:'
        if not self.memory:
            path = Path(path)
            if create:
                require(not path.exists(), 'LEDGER_ALREADY_EXISTS')
                path.parent.mkdir(parents=True, exist_ok=True)
            else:
                require(path.is_file(), 'LEDGER_NOT_FOUND')
        self.db = sqlite3.connect(str(path), isolation_level=None, timeout=5)
        self.db.execute('PRAGMA foreign_keys=ON')
        self.db.execute('PRAGMA busy_timeout=5000')
        self.db.execute('PRAGMA journal_mode=DELETE')
        try:
            if create or self.memory:
                self.db.executescript('''
                    CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
                    CREATE TABLE revisions(
                        revision INTEGER PRIMARY KEY, parent INTEGER,
                        submission_id TEXT NOT NULL UNIQUE, effect_hash TEXT NOT NULL,
                        prev_hash TEXT NOT NULL, event_hash TEXT NOT NULL);
                    CREATE TABLE records(
                        record_id TEXT PRIMARY KEY, revision INTEGER NOT NULL UNIQUE
                            REFERENCES revisions(revision),
                        namespace TEXT NOT NULL, address TEXT NOT NULL,
                        scope TEXT NOT NULL, layer TEXT NOT NULL,
                        kind TEXT NOT NULL, mode TEXT NOT NULL, source TEXT NOT NULL,
                        content TEXT NOT NULL, content_hash TEXT NOT NULL,
                        supersedes TEXT REFERENCES records(record_id));
                    CREATE INDEX record_lookup ON records(namespace,address,scope,revision DESC);
                    CREATE TABLE submissions(
                        submission_id TEXT PRIMARY KEY, effect_hash TEXT NOT NULL,
                        effect_content TEXT NOT NULL,
                        revision INTEGER NOT NULL, record_id TEXT NOT NULL,
                        disposition TEXT NOT NULL);
                ''')
                self.db.execute("INSERT INTO meta VALUES('schema',?)", (SCHEMA,))
                self.db.execute("INSERT INTO meta VALUES('revision','0')")
                self.db.execute("INSERT INTO meta VALUES('head_hash',?)", ('0'*64,))
            self._check_shape()
        except BaseException:
            self.db.close()
            raise

    def close(self):
        self.db.close()

    def __enter__(self):
        return self

    def __exit__(self,*_):
        self.close()

    def _check_shape(self):
        tables = {'meta','revisions','records','submissions'}
        actual = {r[0] for r in self.db.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        # MU-6 adds *index/cache tables*, not a second knowledge journal.
        # Legacy MU-5 ledgers remain readable before the replay index is installed.
        replay_tables = {'replay_goals','replay_snapshots'}
        require(actual == tables or actual == tables | replay_tables,
                'LEDGER_SCHEMA_TABLE_MISMATCH')
        meta = dict(self.db.execute('SELECT key,value FROM meta'))
        require(set(meta) == {'schema','revision','head_hash'} and meta['schema'] == SCHEMA,
                'LEDGER_SCHEMA_MISMATCH')
        require(meta['revision'].isdigit() and len(meta['head_hash']) == 64,
                'LEDGER_HEAD_MALFORMED')
        return meta

    def revision(self):
        return int(self._check_shape()['revision'])

    def _latest(self, namespace, address, scope, at):
        row = self.db.execute('''SELECT record_id,revision,content FROM records
            WHERE namespace=? AND address=? AND scope=? AND revision<=?
            ORDER BY revision DESC LIMIT 1''', (namespace,address,scope,at)).fetchone()
        if row is None:
            return None
        content = json.loads(row[2])
        return {'record_id':row[0],'revision':row[1],'effect':content,
                'disposition':'RETRACTED' if content['kind'] == 'RETRACTION' else
                ('OPEN' if content['kind'] == 'OPEN' else 'EFFECTIVE')}

    def read(self, namespace, address, scope, *, revision=None):
        require(all(_text(x) for x in (namespace,address,scope)), 'BAD_READ_ADDRESS')
        self.db.execute('BEGIN')
        try:
            head = self.revision()
            at = head if revision is None else revision
            require(type(at) is int and 0 <= at <= head, 'UNKNOWN_LEDGER_REVISION')
            result = self._latest(namespace,address,scope,at)
            self.db.execute('ROLLBACK')
            return deepcopy(result)
        except BaseException:
            self.db.execute('ROLLBACK')
            raise

    def admit(self, effect, *, expected_revision, submission_id):
        """CAS + idempotent exactly-once effect; no native-proof promotion."""
        return self._admit(effect, expected_revision=expected_revision,
                           submission_id=submission_id, native_allowed=False)

    def admit_native(self, effect, *, expected_revision, submission_id,
                     engine, registry):
        """Native-certified entries require live MU-4 re-verification."""
        effect = _effect(effect, native_allowed=True)
        require(effect['kind'] == 'RESULT' and effect['mode'] == 'NATIVE_CHECKED' and
                effect['layer'] == 'MATHEMATICAL', 'INVALID_NATIVE_ADMISSION_CLASS')
        receipt = effect['payload']
        from .epistemic_bridge import check_receipt
        checked = check_receipt(engine, receipt, registry=registry)
        require(receipt['origin'] == 'NATIVE' and
                checked['native_certificate'] == 'CHECKED' and
                checked['status'] == 'CONDITIONAL' and
                receipt['umert_settled_authorized'] is False,
                'NATIVE_CERTIFICATE_NOT_CHECKED')
        require(receipt['scope'] == effect['scope'], 'NATIVE_SCOPE_MISMATCH')
        return self._admit(effect, expected_revision=expected_revision,
                           submission_id=submission_id, native_allowed=True)

    def admit_checked_method(self, effect, *, expected_revision, submission_id):
        """Admit one independently rechecked tactic to this SAME N/R/H journal.

        Mathematical RESULT receipts still use the original MU-4 checker;
        checked tactics have a separate narrow validator and cannot become
        unrestricted theorems through this path.
        """
        from math_method_learning import validate_effect
        validate_effect(_effect(effect, native_allowed=True))
        return self._admit(effect, expected_revision=expected_revision,
                           submission_id=submission_id, native_allowed=True)

    def _admit(self, effect, *, expected_revision, submission_id, native_allowed):
        checked = _effect(effect, native_allowed=native_allowed)
        require(type(expected_revision) is int and expected_revision >= 0 and
                _text(submission_id), 'INVALID_SUBMISSION')
        encoded = _textblob(checked)
        h = sha256(encoded.encode('utf-8')).hexdigest()
        self.db.execute('BEGIN IMMEDIATE')
        try:
            old = self.db.execute('''SELECT effect_hash,revision,record_id,disposition
                 FROM submissions WHERE submission_id=?''', (submission_id,)).fetchone()
            if old is not None:
                require(old[0] == h, 'IDEMPOTENCY_KEY_COLLISION')
                self.db.execute('COMMIT')
                return {'revision':old[1],'record_id':old[2],
                        'disposition':old[3], 'idempotent_replay':True}
            head = self.revision()
            require(head == expected_revision, 'REVISION_CONFLICT')
            latest = self._latest(checked['namespace'],checked['address'],checked['scope'],head)
            require((latest is None and checked['supersedes'] is None) or
                    (latest is not None and checked['supersedes'] == latest['record_id']),
                    'SUPERSESSION_TARGET_MISMATCH')
            for dep in checked['dependencies']:
                require(dep['origin'] != 'LOCAL' or
                        (dep['revision'] <= head and
                         (self._latest(dep['namespace'],dep['address'],dep['scope'],
                                       dep['revision']) or {}).get('revision') == dep['revision']),
                        'MISSING_LOCAL_DEPENDENCY')
            # No-op only for complete same-source, same-mode, same-payload equality.
            # Independent witnesses are distinct source/evidence records.
            if latest is not None:
                prev = deepcopy(latest['effect'])
                prev['supersedes'] = checked['supersedes']
                if prev == checked:
                    self.db.execute('INSERT INTO submissions VALUES(?,?,?,?,?,?)',
                                    (submission_id,h,encoded,latest['revision'],latest['record_id'],
                                     'ALREADY_EFFECTIVE'))
                    self.db.execute('COMMIT')
                    return {'revision':latest['revision'],'record_id':latest['record_id'],
                            'disposition':'ALREADY_EFFECTIVE','idempotent_replay':False}
            new = head + 1
            record_id = 'record:' + digest({'effect':checked,'revision':new})
            prior = self._check_shape()['head_hash']
            evhash = digest({'previous':prior,'revision':new,'submission_id':submission_id,
                             'effect_hash':h,'record_id':record_id})
            self.db.execute('INSERT INTO revisions VALUES(?,?,?,?,?,?)',
                            (new,head,submission_id,h,prior,evhash))
            self.db.execute('''INSERT INTO records VALUES(?,?,?,?,?,?,?,?,?,?,?,?)''',
                            (record_id,new,checked['namespace'],checked['address'],
                             checked['scope'],checked['layer'],checked['kind'],
                             checked['mode'],checked['source'],encoded,h,checked['supersedes']))
            self.db.execute('INSERT INTO submissions VALUES(?,?,?,?,?,?)',
                            (submission_id,h,encoded,new,record_id,'ADMITTED'))
            self.db.execute("UPDATE meta SET value=? WHERE key='revision'", (str(new),))
            self.db.execute("UPDATE meta SET value=? WHERE key='head_hash'", (evhash,))
            self.db.execute('COMMIT')
            return {'revision':new,'record_id':record_id,
                    'disposition':'ADMITTED','idempotent_replay':False}
        except BaseException:
            self.db.execute('ROLLBACK')
            raise

    def verify_integrity(self):
        require(self.db.execute('PRAGMA integrity_check').fetchone()[0] == 'ok',
                'SQLITE_INTEGRITY_FAILURE')
        require(not self.db.execute('PRAGMA foreign_key_check').fetchone(),
                'SQLITE_FOREIGN_KEY_FAILURE')
        meta = self._check_shape()
        previous = '0'*64
        seen = {}
        count = 0
        for revision,parent,sid,effect_hash,prev,evhash in self.db.execute('''
            SELECT revision,parent,submission_id,effect_hash,prev_hash,event_hash
            FROM revisions ORDER BY revision'''):
            count += 1
            require(revision == count and parent == count-1 and prev == previous,
                    'JOURNAL_REVISION_CHAIN_BROKEN')
            rec = self.db.execute('SELECT record_id,content,content_hash FROM records WHERE revision=?',
                                  (revision,)).fetchone()
            require(rec is not None and sha256(rec[1].encode('utf-8')).hexdigest() == rec[2] == effect_hash,
                    'JOURNAL_CONTENT_HASH_MISMATCH')
            effect = _effect(json.loads(rec[1]), native_allowed=True)
            require(rec[1] == _textblob(effect) and
                    rec[0] == 'record:' + digest({'effect':effect,'revision':revision}),
                    'JOURNAL_RECORD_TAMPERED')
            for dep in effect['dependencies']:
                if dep['origin'] == 'LOCAL':
                    found = self._latest(dep['namespace'],dep['address'],
                                         dep['scope'],dep['revision'])
                    require(found is not None and found['revision'] == dep['revision'] and
                            found['revision'] < revision,
                            'JOURNAL_LOCAL_DEPENDENCY_BROKEN')
            required = digest({'previous':prev,'revision':revision,'submission_id':sid,
                               'effect_hash':effect_hash,'record_id':rec[0]})
            require(evhash == required, 'JOURNAL_EVENT_HASH_MISMATCH')
            key = (effect['namespace'],effect['address'],effect['scope'])
            require((key not in seen and effect['supersedes'] is None) or
                    (key in seen and effect['supersedes'] == seen[key]),
                    'JOURNAL_SUPERSESSION_BROKEN')
            seen[key] = rec[0]
            previous = evhash
        require(count == int(meta['revision']) and previous == meta['head_hash'],
                'JOURNAL_HEAD_MISMATCH')
        for sid,eh,content,rev,rid,disposition in self.db.execute('''
            SELECT submission_id,effect_hash,effect_content,revision,record_id,disposition FROM submissions'''):
            row = self.db.execute('SELECT content,revision FROM records WHERE record_id=?',(rid,)).fetchone()
            require(row is not None and row[1] == rev and
                    eh == sha256(content.encode('utf-8')).hexdigest() and
                    disposition in ('ADMITTED','ALREADY_EFFECTIVE'),
                    'JOURNAL_SUBMISSION_TAMPERED')
            source = _effect(json.loads(content), native_allowed=True)
            prior = _effect(json.loads(row[0]), native_allowed=True)
            if disposition == 'ALREADY_EFFECTIVE':
                prior['supersedes'] = source['supersedes']
            require(source == prior, 'JOURNAL_DEDUP_WARRANT_MISMATCH')
        return {'schema':SCHEMA,'revision':count,
                'records':count,'submission_count':self.db.execute('SELECT COUNT(*) FROM submissions').fetchone()[0],
                'head_hash':previous}

    def verify_native_records(self, *, engine, registry):
        """Replay source-current claims; retain historic receipts without promotion.

        A stored mathematical certificate may still replay after the native
        implementation evolves, but its *old source authority hash* must not
        be rewritten or reported as current. This is a version boundary, not a
        reason to discard the journal's historical proof and revisions.
        """
        from .epistemic_bridge import check_receipt, EpistemicBridgeError, digest as receipt_digest
        summary=self.verify_integrity()
        replayed=0
        stale=0
        checked_methods=0
        stale_methods=0
        current_methods=0
        for (content,) in self.db.execute('''SELECT content FROM records
                                             WHERE mode='NATIVE_CHECKED' ORDER BY revision'''):
            effect=_effect(json.loads(content),native_allowed=True)
            if effect['namespace']=='math-method':
                from math_method_learning import validate_effect
                try:
                    validate_effect(effect)
                    checked_methods+=1
                    active=self._latest(effect['namespace'],effect['address'],
                                        effect['scope'],self.revision())
                    if active is not None and active['effect']==effect:
                        current_methods+=1
                except (ValueError,KeyError,TypeError):
                    # Preserve the immutable historical event but never report
                    # a stale tactic as currently usable.
                    stale_methods+=1
                continue
            receipt=effect['payload']
            try:
                verdict=check_receipt(engine,receipt,registry=registry)
            except EpistemicBridgeError as error:
                if str(error)!='NATIVE_RECEIPT_AUTHORITY_MISMATCH':
                    raise
                # The receipt and complete immutable journal remain pinned to
                # their original authority, which is *not* silently updated.
                body={key:value for key,value in receipt.items() if key!='fingerprint'}
                require(receipt_digest(body)==receipt.get('fingerprint') and
                        body.get('origin')=='NATIVE' and
                        body.get('status')=='CONDITIONAL' and
                        body.get('evidence_status')=='NATIVE_CERTIFIED_SCOPED' and
                        body.get('umert_settled_authorized') is False and
                        body.get('result_sha256')==receipt_digest(body.get('result')) and
                        body.get('requested_goal_sha256')==receipt_digest(body.get('requested_goal')),
                        'STORED_HISTORICAL_RECEIPT_TAMPERED')
                stored=body['result']
                certificate=body['certificate']
                require(type(stored) is dict and type(certificate) is dict and
                        stored.get('certificate')==certificate and
                        certificate.get('goal')==body['requested_goal'].get('goal') and
                        stored.get('disposition')=='CERTIFIED_RESEARCH_GOAL',
                        'STORED_HISTORICAL_CERTIFICATE_NOT_WITNESSED')
                replay=engine.verify(certificate)
                require(type(replay) is dict and
                        replay.get('disposition')=='CERTIFIED_RESEARCH_GOAL_REPLAYED' and
                        replay==body['replay'] and
                        replay.get('result')==stored.get('result') and
                        body.get('scope') in (certificate['scope'],
                                              'MATH_ENGINE_RESEARCH:'+certificate['scope']),
                        'STORED_HISTORICAL_CERTIFICATE_NOT_REPLAYABLE')
                stale+=1
                continue
            require(verdict['native_certificate'] == 'CHECKED' and
                    verdict['status'] == 'CONDITIONAL',
                    'STORED_NATIVE_CERTIFICATE_LOST_AUTHORITY')
            replayed+=1
        summary['native_receipts_independently_replayed']=replayed
        summary['historical_receipts_rechecked_but_source_authority_stale']=stale
        summary['method_records_source_replayed']=checked_methods
        summary['method_records_currently_effective']=current_methods
        summary['method_records_source_stale']=stale_methods
        summary['all_receipts_current_authority']=(stale==0)
        summary['source_claims_promoted_to_world_facts']=0
        return summary


def witnessed_umert_integer_effect(umert_database, *, use_id, scope,
                                   source_revision, supersedes=None):
    """Read actual UMERT E1/E2 Define evidence; never assert worldly truth.

    Only an exact finite integer with a properly attributed Define observation
    can become an effective shared definition. The source store stays read-only.
    """
    from .operand_resolution import ScopedUseReader
    reader = ScopedUseReader(umert_database, source_revision, scope)
    try:
        value = reader.resolve(use_id,scope)
        refs = deepcopy(reader.referenced)
        require(value is not None and len(refs) == 1 and
                refs[0]['use_id'] == use_id, 'UMERT_USE_IS_NOT_WITNESSED_INTEGER')
        receipt = refs[0]
        require(receipt['frame_name'] and receipt['read_revision'] == source_revision,
                'INVALID_UMERT_DEFINITION_SOURCE')
        pin = digest({'use_id':use_id,'scope':scope,
                      'term_sha256':receipt['term_sha256'],
                      'frame_type_sha256':receipt['frame_type_sha256'],
                      'source':receipt['source'],
                      'observation':receipt['define_observation'],
                      'defined_revision':receipt['defined_revision']})
        return {'schema':EFFECT_SCHEMA, 'namespace':'umert',
                'address':use_id, 'scope':scope,'layer':'SOURCE_ATTRIBUTED',
                'kind':'DEFINITION','source':receipt['source'],
                'mode':'SOURCE_SUPPLIED','value_type':base('ExactInteger'),
                'payload':{'value':value,'warrant':receipt,
                           'source_pin_sha256':pin},
                'dependencies':[{'namespace':'umert_source',
                                 'address':receipt['define_observation'],
                                 'scope':scope,'revision':receipt['defined_revision'],
                                 'origin':'EXTERNAL','source_digest':pin}],
                'supersedes':supersedes}
    finally:
        reader.close()
