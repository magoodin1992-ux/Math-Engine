"""E04 transactional tactic templates, licensed by original independently checked proofs.

A tactic descriptor schedules a *checker-replayed algorithm*, not a source-world
axiom, theorem assertion, or novel inference rule.  Tactic transfer is across
unfamiliar symbol names and formal signatures.  Original proof and source pin
are retained and validated before a tactic can be applied after restart.
"""
from __future__ import annotations
import hashlib,json,sqlite3,pathlib
from .e01_reasoning import require

SCHEMA='MATH_ENGINE_E04_TACTIC_DB_V1'

def _json(v):return json.dumps(v,sort_keys=True,separators=(',',':'))
def sha(v):return hashlib.sha256(_json(v).encode()).hexdigest()

def used_rules(claim):
    steps={s['id']:s for s in claim['steps']}
    found=[];done=set()
    def visit(sid):
        if sid in done:return
        require(sid in steps,'E04_METHOD_BROKEN_DAG')
        done.add(sid)
        for dep in steps[sid].get('deps',[]):visit(dep)
        found.append(steps[sid]['rule'])
    visit(claim['conclusion_id'])
    return found

def derive_profile(claim):
    rules=used_rules(claim)
    require({'FORALL_E','AND_I','IMP_E'}.issubset(set(rules)),'E04_METHOD_NOT_GENERAL_HORN')
    # General proof tactic: term/type driven search for conjunctive Horn rules,
    # NOT a theorem generalized from a single concrete trace.
    return {'schema':'MATH_ENGINE_E04_TACTIC_V1','kind':'CONJUNCTIVE_HORN_FORWARD',
            'required_native_rules':['AND_I','FORALL_E','IMP_E'],
            'license':'VERIFIED_PROOF_TACTIC_NOT_THEOREM','scope':'RANGE_RESTRICTED_TYPED_FIRST_ORDER_HORN',
            'algorithm':'BOUND_FAIR_HORN_SATURATION_AND_NATIVE_REPLAY'}

class TacticStore:
    def __init__(self,path,source_hash,read_only=False):
        self.path=pathlib.Path(path);self.source_hash=source_hash;self.db=None;self.read_only=read_only
    def __enter__(self):
        if self.read_only:
            require(self.path.exists(),'E04_TACTIC_DB_MISSING')
            self.db=sqlite3.connect('file:'+str(self.path)+'?mode=ro',uri=True,timeout=15,isolation_level=None)
            self.db.execute('PRAGMA query_only=ON')
            return self
        self.path.parent.mkdir(parents=True,exist_ok=True)
        self.db=sqlite3.connect(str(self.path),timeout=15,isolation_level=None)
        self.db.execute('PRAGMA busy_timeout=15000')
        self.db.execute('PRAGMA journal_mode=WAL')
        self.db.execute('PRAGMA synchronous=FULL')
        self.db.execute('''CREATE TABLE IF NOT EXISTS methods(
            method_id TEXT PRIMARY KEY, profile_json TEXT NOT NULL,
            origin_proof_json TEXT NOT NULL, origin_pack_sha TEXT NOT NULL,
            origin_proof_sha TEXT NOT NULL, source_hash TEXT NOT NULL)''')
        return self
    def __exit__(self,*args):
        if self.db:self.db.close()
    def learn(self,profile,proof):
        origin=sha(proof)
        require(type(proof) is dict and type(proof.get('pack_sha256')) is str,'E04_METHOD_ORIGIN')
        mid=sha(profile)
        self.db.execute('BEGIN IMMEDIATE')
        try:
            old=self.db.execute('SELECT profile_json,source_hash FROM methods WHERE method_id=?',(mid,)).fetchone()
            if old:
                require(old==(_json(profile),self.source_hash),'E04_METHOD_COLLISION_OR_SOURCE_REVISION')
            else:
                self.db.execute('INSERT INTO methods VALUES (?,?,?,?,?,?)',(mid,_json(profile),_json(proof),proof['pack_sha256'],origin,self.source_hash))
            self.db.execute('COMMIT')
        except Exception:
            self.db.execute('ROLLBACK');raise
        return {'method_id':mid,'admission':'DEDUPLICATED_VERIFIED_TACTIC' if old else 'TRANSACTIONALLY_ADMITTED_VERIFIED_TACTIC'}
    def get(self,method_id):
        row=self.db.execute('SELECT profile_json,origin_proof_json,origin_pack_sha,origin_proof_sha,source_hash FROM methods WHERE method_id=?',(method_id,)).fetchone()
        require(row is not None,'E04_METHOD_UNKNOWN')
        profile,proof,packsha,proofsha,source=row
        require(source==self.source_hash,'E04_METHOD_SOURCE_REVISION')
        p=json.loads(proof);g=json.loads(profile)
        require(sha(p)==proofsha and p['pack_sha256']==packsha and sha(g)==method_id,'E04_METHOD_DB_TAMPERED')
        return g,p
    def list(self):
        rows=self.db.execute('SELECT method_id FROM methods ORDER BY method_id').fetchall()
        return [self.get(i[0])[0] | {'method_id':i[0]} for i in rows]
