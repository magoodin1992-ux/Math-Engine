"""E08: local, versioned typed teaching source ledger with proof replay and invalidation.

All bodies and typed tasks are caller-supplied; no natural-language parsing, network
fetching, axioms, or unverified theorem promotion. Proof status is supplied solely
by independently replayed E07 certificates. Source-to-formalization fidelity is
NOT proven by a digest or a formal proof of the interpreted statement.
"""
from __future__ import annotations
from copy import deepcopy
from pathlib import Path
import hashlib,json,sqlite3,re
from .e07_transport import signature as e07_signature, TASK as E07_TASK, digest, canon
from .e07_replay import replay as e07_replay, CERT as E07_CERT

TASK='MATH_ENGINE_E08_SOURCE_REQUEST_V1'
RESULT='MATH_ENGINE_E08_SOURCE_RESULT_V1'
STORE='MATH_ENGINE_E08_SOURCE_LEDGER_V1'
class E08Error(ValueError): pass

def require(pred,msg):
    if not pred:raise E08Error(msg)
def allowed(s):return type(s) is str and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]{0,39}',s) is not None

def validate_packet(packet):
    require(type(packet) is dict and set(packet)=={'source_id','revision','label','body','media_type','formalizations'},'E08_PACKET_FIELDS')
    source_id=packet['source_id'];rev=packet['revision'];body=packet['body']
    require(allowed(source_id) and type(rev) is int and 1<=rev<=1000000,'E08_SOURCE_ID_VERSION')
    require(type(packet['label']) is str and 1<=len(packet['label'])<=200,'E08_LABEL')
    require(type(body) is str and 0<=len(body.encode('utf8'))<=65536,'E08_BODY_BYTES')
    require(packet['media_type'] in ('text/plain','application/json'),'E08_MEDIA_TYPE')
    if packet['media_type']=='application/json':
        try:json.loads(body)
        except ValueError:raise E08Error('E08_BAD_JSON_BODY')
    formalizations=packet['formalizations']
    require(type(formalizations) is list and len(formalizations)<=12,'E08_FORMALIZATION_BUDGET')
    seen=set();read=[]
    for claim in formalizations:
        require(type(claim) is dict and set(claim)=={'id','task','certificate'},'E08_CLAIM_FIELDS')
        name=claim['id'];require(allowed(name) and name not in seen,'E08_CLAIM_ID');seen.add(name)
        task=claim['task'];require(type(task) is dict and task.get('kind')=='transport_equation','E08_ONLY_TYPED_E07_THEORY')
        e07_signature(task)
        cert=claim['certificate']
        if cert is None:status='CANDIDATE_UNPROVEN'
        else:
            require(type(cert) is dict and cert.get('schema')==E07_CERT and cert.get('task')==task,'E08_CERT_TASK_MISMATCH')
            receipt=e07_replay(cert)
            status={'CERTIFIED_Q_TRANSPORT_THEOREM':'CERTIFIED_SCOPED',
                    'CONDITIONAL_EQUATIONAL_TRANSPORT':'CONDITIONAL_ON_SOURCE_LAWS'}[receipt['status']]
        read.append({'id':name,'proof_status':status,'source_alignment':'EXTERNALLY_SUPPLIED_UNVERIFIED',
                     'certificate_sha256':digest(cert) if cert is not None else None})
    return {'source_id':source_id,'revision':rev,'body_sha256':hashlib.sha256(body.encode('utf8')).hexdigest(),
            'packet_sha256':digest(packet),'claims':read}

class SourceStore:
    def __init__(self,path):
        self.path=Path(path);self.path.parent.mkdir(parents=True,exist_ok=True)
        self.db=sqlite3.connect(str(self.path),timeout=5,isolation_level=None)
        self.db.execute('PRAGMA busy_timeout=5000');self.db.execute('PRAGMA journal_mode=DELETE')
        self.db.executescript('''CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY,value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS versions(source_id TEXT NOT NULL, revision INTEGER NOT NULL,
                packet TEXT NOT NULL, packet_sha TEXT NOT NULL, PRIMARY KEY(source_id,revision));
            CREATE TABLE IF NOT EXISTS heads(source_id TEXT PRIMARY KEY,revision INTEGER NOT NULL,
                active INTEGER NOT NULL);
            CREATE TABLE IF NOT EXISTS journal(seq INTEGER PRIMARY KEY AUTOINCREMENT, event_kind TEXT NOT NULL,
                source_id TEXT NOT NULL,revision INTEGER NOT NULL,packet_sha TEXT NOT NULL,
                prev_hash TEXT NOT NULL,event_hash TEXT NOT NULL);''')
        try:
            row=self.db.execute("SELECT value FROM meta WHERE key='schema'").fetchone()
            if row is None:
                self.db.execute("INSERT INTO meta VALUES('schema',?)",(STORE,))
            else:require(row[0]==STORE,'E08_STORE_SCHEMA')
            self.verify_all()
        except BaseException:
            self.db.close()
            raise
    def close(self):self.db.close()
    def __enter__(self):return self
    def __exit__(self,*_):self.close()
    def _head(self,source_id):
        row=self.db.execute('SELECT revision,active FROM heads WHERE source_id=?',(source_id,)).fetchone()
        return tuple(row) if row else None
    def _event(self,kind,source_id,revision,psha):
        latest=self.db.execute('SELECT seq,event_hash FROM journal ORDER BY seq DESC LIMIT 1').fetchone()
        seq=latest[0]+1 if latest else 1;prev=latest[1] if latest else '0'*64
        require(seq<=512,'E08_EVENT_CAP')
        event=digest({'seq':seq,'kind':kind,'source_id':source_id,'revision':revision,'packet_sha':psha,'prev':prev})
        self.db.execute('INSERT INTO journal(event_kind,source_id,revision,packet_sha,prev_hash,event_hash) VALUES(?,?,?,?,?,?)',
                        (kind,source_id,revision,psha,prev,event))
    def admit(self,packet,expected_revision=None,*,inject_abort=False):
        parsed=validate_packet(packet);sid=parsed['source_id'];rev=parsed['revision']
        require(expected_revision is None or type(expected_revision) is int and expected_revision>=1,'E08_EXPECTED_HEAD')
        self.db.execute('BEGIN IMMEDIATE')
        try:
            head=self._head(sid)
            if head and head[0]==rev and head[1]==1:
                stored=self.db.execute('SELECT packet_sha FROM versions WHERE source_id=? AND revision=?',(sid,rev)).fetchone()
                require(stored and stored[0]==parsed['packet_sha256'],'E08_REVISION_CONFLICT')
                require(expected_revision in (rev,rev-1),'E08_STALE_WRITE')
                self.db.execute('COMMIT')
                return {'schema':RESULT,'disposition':'DEDUPLICATED_SOURCE_REVISION',**parsed,'active':True}
            require((head[0] if head else None)==expected_revision,'E08_CONCURRENT_REVISION_CONFLICT')
            require(rev==(head[0]+1 if head else 1),'E08_REVISION_MUST_INCREMENT')
            self.db.execute('INSERT INTO versions VALUES(?,?,?,?)',(sid,rev,canon(packet),parsed['packet_sha256']))
            if head:self.db.execute('UPDATE heads SET revision=?,active=1 WHERE source_id=?',(rev,sid))
            else:self.db.execute('INSERT INTO heads VALUES(?,?,1)',(sid,rev))
            self._event('ADMIT',sid,rev,parsed['packet_sha256'])
            if inject_abort:raise E08Error('E08_INJECTED_ABORT')
            self.db.execute('COMMIT')
        except BaseException:
            self.db.execute('ROLLBACK');raise
        return {'schema':RESULT,'disposition':'ADMITTED_TYPED_SOURCE_REVISION',**parsed,
                'previous_revision_invalidated':head[0] if head else None,'active':True,
                'source_claim_not_proved':True}
    def revoke(self,source_id,expected_revision):
        require(allowed(source_id) and type(expected_revision) is int,'E08_REVOKE_PARAMS')
        self.db.execute('BEGIN IMMEDIATE')
        try:
            head=self._head(source_id);require(head==(expected_revision,1),'E08_REVOKE_STALE_OR_INACTIVE')
            row=self.db.execute('SELECT packet_sha FROM versions WHERE source_id=? AND revision=?',(source_id,expected_revision)).fetchone()
            require(row is not None,'E08_MISSING_SOURCE')
            self.db.execute('UPDATE heads SET active=0 WHERE source_id=?',(source_id,))
            self._event('REVOKE',source_id,expected_revision,row[0]);self.db.execute('COMMIT')
        except BaseException:self.db.execute('ROLLBACK');raise
        return {'schema':RESULT,'disposition':'SOURCE_REVOKED','source_id':source_id,'revision':expected_revision,
                'live_source_licenses':0}
    def current(self,source_id):
        require(allowed(source_id),'E08_SOURCE_ID')
        h=self._head(source_id)
        if not h:return {'schema':RESULT,'disposition':'SOURCE_NOT_FOUND','source_id':source_id}
        packet=json.loads(self.db.execute('SELECT packet FROM versions WHERE source_id=? AND revision=?',(source_id,h[0])).fetchone()[0])
        info=validate_packet(packet)
        return {'schema':RESULT,'disposition':'ACTIVE_SOURCE_REVISION' if h[1] else 'REVOKED_SOURCE_REVISION',
                **info,'active':bool(h[1]),'source_claim_not_proved':True,
                'live_claims':info['claims'] if h[1] else []}
    def verify_all(self):
        require(self.db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','E08_SQLITE_CORRUPTION')
        require(dict(self.db.execute('SELECT key,value FROM meta'))=={'schema':STORE},'E08_META_TAMPER')
        rows=list(self.db.execute('SELECT source_id,revision,packet,packet_sha FROM versions ORDER BY source_id,revision'))
        require(len(rows)<=512,'E08_VERSION_CAP')
        parsed={}
        for sid,rev,stored,h in rows:
            p=json.loads(stored);info=validate_packet(p)
            require(sid==info['source_id'] and rev==info['revision'] and h==info['packet_sha256'] and stored==canon(p),'E08_PACKET_TAMPER')
            parsed[(sid,rev)]=info
        events=list(self.db.execute('SELECT seq,event_kind,source_id,revision,packet_sha,prev_hash,event_hash FROM journal ORDER BY seq'))
        require(len(events)<=512,'E08_JOURNAL_CAP');prev='0'*64;heads={};version_set=set()
        for ix,(seq,kind,sid,rev,psha,old,hh) in enumerate(events,1):
            require(seq==ix and kind in ('ADMIT','REVOKE') and old==prev and (sid,rev) in parsed and psha==parsed[(sid,rev)]['packet_sha256'],'E08_JOURNAL_LINK')
            require(hh==digest({'seq':seq,'kind':kind,'source_id':sid,'revision':rev,'packet_sha':psha,'prev':old}),'E08_JOURNAL_HASH')
            prior=heads.get(sid)
            if kind=='ADMIT':
                require((sid,rev) not in version_set and rev==(prior[0]+1 if prior else 1),'E08_JOURNAL_BAD_ADMIT')
                heads[sid]=(rev,1);version_set.add((sid,rev))
            else:
                require(prior==(rev,1),'E08_JOURNAL_BAD_REVOKE');heads[sid]=(rev,0)
            prev=hh
        require(version_set==set(parsed),'E08_ORPHAN_VERSION')
        require(heads=={sid:(v,a) for sid,v,a in self.db.execute('SELECT source_id,revision,active FROM heads')},'E08_HEAD_TAMPER')
        live=sum(len(parsed[(sid,rev)]['claims']) for sid,(rev,a) in heads.items() if a)
        return {'schema':STORE,'sources':len(heads),'versions':len(rows),'events':len(events),
                'live_formalizations':live,'journal_verified':True,'certificates_replayed':True}

def run(req,store):
    require(type(req) is dict and req.get('schema')==TASK and type(req.get('action')) is str,'E08_REQUEST_SCHEMA')
    act=req['action']
    if act=='admit':
        require(set(req)=={'schema','action','packet','expected_revision'},'E08_ADMIT_REQUEST')
        return store.admit(req['packet'],req['expected_revision'])
    if act=='current':
        require(set(req)=={'schema','action','source_id'},'E08_CURRENT_REQUEST')
        return store.current(req['source_id'])
    if act=='revoke':
        require(set(req)=={'schema','action','source_id','expected_revision'},'E08_REVOKE_REQUEST')
        return store.revoke(req['source_id'],req['expected_revision'])
    if act=='verify':
        require(set(req)=={'schema','action'},'E08_VERIFY_REQUEST')
        return store.verify_all()
    raise E08Error('E08_UNKNOWN_ACTION')
