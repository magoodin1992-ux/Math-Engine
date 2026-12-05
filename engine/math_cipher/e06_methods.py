"""E06 transactional Math Engine N/R/H H-method store (one native brain).
Method entries are reusable certified *tactics*, never assertions or axioms.
Immutable append-only hash chain; each source proof independently replayed.
"""
from __future__ import annotations
import json,sqlite3,pathlib,hashlib
from .e06_discovery import canon,digest,method_key,require,E06Error
from .e06_replay import replay

class MethodStore:
    def __init__(self,path):
        self.path=pathlib.Path(path);self.path.parent.mkdir(parents=True,exist_ok=True)
        self.db=sqlite3.connect(str(path),timeout=5,isolation_level=None)
        self.db.execute('PRAGMA busy_timeout=5000')
        self.db.execute('PRAGMA journal_mode=DELETE')
        self.db.executescript('''CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY,value TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS methods(method_id TEXT PRIMARY KEY, template TEXT NOT NULL, source_certificate TEXT NOT NULL, payload_hash TEXT NOT NULL);
        CREATE TABLE IF NOT EXISTS journal(seq INTEGER PRIMARY KEY AUTOINCREMENT,method_id TEXT NOT NULL UNIQUE REFERENCES methods(method_id),prev_hash TEXT NOT NULL, event_hash TEXT NOT NULL);
        ''')
        self.db.execute('PRAGMA foreign_keys=ON')
        if self.db.execute('SELECT COUNT(*) FROM meta').fetchone()[0]==0:
            self.db.execute("INSERT INTO meta VALUES ('schema','MATH_ENGINE_E06_NRH_METHODS_V1')")
        try:self.verify_all()
        except BaseException:
            self.db.close()
            raise
    def close(self):self.db.close()
    def __enter__(self):return self
    def __exit__(self,*_):self.close()
    def verify_all(self):
        require(self.db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','E06_STORE_INTEGRITY')
        require(dict(self.db.execute('SELECT key,value FROM meta'))=={'schema':'MATH_ENGINE_E06_NRH_METHODS_V1'},'E06_STORE_META_MISMATCH')
        rows=list(self.db.execute('SELECT method_id,template,source_certificate,payload_hash FROM methods ORDER BY method_id'))
        hist=list(self.db.execute('SELECT seq,method_id,prev_hash,event_hash FROM journal ORDER BY seq'))
        require(len(rows)==len(hist)<=256,'E06_STORE_METHOD_CAP_OR_CHAIN')
        byid={x[0]:x for x in rows};prev='0'*64
        for i,(seq,mid,old,h) in enumerate(hist,1):
            require(seq==i and mid in byid and old==prev,'E06_STORE_JOURNAL_INVALID')
            record=byid[mid];cert=json.loads(record[2]);template=json.loads(record[1]);key,expect=method_key(cert['task'])
            require(mid==key and template==expect and record[3]==digest({'id':mid,'template':template,'certificate':cert}),'E06_STORE_SOURCE_TAMPERED')
            require(replay(cert)['disposition']=='EXACT_E06_CERTIFICATE_VERIFIED' and cert['proof']['mode']=='CEGIS_PROVED_BY_COEFFICIENT_IDENTITY','E06_STORE_UNVERIFIED_METHOD')
            event=digest({'seq':seq,'method_id':mid,'prev':prev,'payload':record[3]})
            require(h==event,'E06_STORE_EVENT_TAMPERED');prev=h
        return {'methods':len(rows),'journal_events':len(hist),'head_hash':prev,'source_certificates_replayed':len(rows)}
    def lookup(self,task):
        key,_=method_key(task)
        row=self.db.execute('SELECT source_certificate,template,payload_hash FROM methods WHERE method_id=?',(key,)).fetchone()
        if row is None:return None
        cert=json.loads(row[0]);expect=method_key(cert['task'])
        require(expect[0]==key and json.loads(row[1])==expect[1] and row[2]==digest({'id':key,'template':expect[1],'certificate':cert}),'E06_METHOD_LOOKUP_TAMPER')
        replay(cert)
        return cert
    def admit(self,task,cert,*,fail_before_commit=False):
        require(cert['task']==task and cert['result']['status']=='CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY','E06_UNLICENSED_METHOD')
        replay(cert)
        key,template=method_key(task)
        self.db.execute('BEGIN IMMEDIATE')
        try:
            row=self.db.execute('SELECT source_certificate FROM methods WHERE method_id=?',(key,)).fetchone()
            if row is not None:
                self.db.execute('COMMIT')
                return {'status':'DEDUPLICATED_REPLAYABLE_METHOD','method_id':key}
            seq=self.db.execute('SELECT COUNT(*) FROM journal').fetchone()[0]+1
            require(seq<=256,'E06_STORE_METHOD_CAP')
            prev=self.db.execute('SELECT event_hash FROM journal ORDER BY seq DESC LIMIT 1').fetchone()
            prev=prev[0] if prev else '0'*64
            payload=digest({'id':key,'template':template,'certificate':cert})
            self.db.execute('INSERT INTO methods VALUES (?,?,?,?)',(key,canon(template),canon(cert),payload))
            event=digest({'seq':seq,'method_id':key,'prev':prev,'payload':payload})
            self.db.execute('INSERT INTO journal(method_id,prev_hash,event_hash) VALUES(?,?,?)',(key,prev,event))
            if fail_before_commit:raise E06Error('E06_INJECTED_ABORT')
            self.db.execute('COMMIT')
            return {'status':'ADMITTED_VERIFIED_METHOD','method_id':key}
        except BaseException:
            self.db.execute('ROLLBACK');raise
