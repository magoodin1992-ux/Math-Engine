"""N/R/H proof-event admission for finite-kernel methods in existing Math Engine DB.

Each stored fact is a checked finite instance, not a promoted axiom or a claim
that the source manuscript mechanically proves general measurable-space laws.
Only method *capability* schemas are registered, pinned to the native checker
and explicit scope. The journal is append-only and independently audited.
"""
from __future__ import annotations
from .probability_kernels import CERT,replay,digest,canon,KINDS,SCOPE
from hashlib import sha256
from pathlib import Path
import json,sqlite3

TASK='MATH_ENGINE_FINITE_KERNEL_KNOWLEDGE_V1'
MAX_EVENTS=128
RULES={
 'identity':('N:finite_typed_probability_space','R:Dirac_identity','H:stochastic_unit'),
 'deterministic':('N:finite_typed_map','R:Dirac_embedding','H:deterministic_as_stochastic'),
 'compose':('N:finite_exact_probability_kernel','R:typed_composition','H:finite_kernel_composition'),
 'product':('N:joint_finite_transition','R:tensor_product','H:independent_kernel_product'),
 'controlled':('N:controlled_finite_state_model','R:policy_registration_composition','H:controlled_and_generalized_CAMATA'),
 'data_processing':('N:finite_distribution','R:total_variation_nonexpansion','H:finite_TV_data_processing'),
 'observability':('N:finite_transcript_law','R:operational_equivalence','H:policy_menu_partition_refinement'),
 'lumpability':('N:finite_markov_chain','R:quotient_congruence','H:strong_markov_lumpability'),
 'nonunique_factorization':('N:latent_response','R:same_composite_kernel','H:augmentation_nonidentifiability'),
 'capacity':('N:finite_deterministic_record','R:pigeonhole_collision','H:capacity_guarded_nonidentification'),
}
class RegistryError(ValueError):pass

def need(a,why):
    if not a:raise RegistryError(why)

def checker_pin():
    return sha256((Path(__file__).parent/'probability_kernels.py').read_bytes()).hexdigest()

def tables(db):
    db.execute('''CREATE TABLE IF NOT EXISTS kernel_proof_events (
       seq INTEGER PRIMARY KEY AUTOINCREMENT,
       cert_sha TEXT NOT NULL UNIQUE,
       kind TEXT NOT NULL,
       scoped_nrh TEXT NOT NULL,
       checker_pin TEXT NOT NULL,
       certificate_json TEXT NOT NULL,
       prev_sha TEXT NOT NULL,
       event_sha TEXT NOT NULL)''')

def exists(db):
    return db.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='kernel_proof_events'").fetchone() is not None

def audit(db):
    if not exists(db):return {'registered_methods':0,'admitted_instance_proofs':0,'store':'NOT_INITIALIZED','scope':SCOPE}
    need(db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','KERNEL_KNOWLEDGE_CORRUPT_DB')
    rows=list(db.execute('SELECT seq,cert_sha,kind,scoped_nrh,checker_pin,certificate_json,prev_sha,event_sha FROM kernel_proof_events ORDER BY seq'))
    need(len(rows)<=MAX_EVENTS,'KERNEL_KNOWLEDGE_EVENT_LIMIT')
    prior='0'*64;kinds=set()
    for index,(seq,cert_hash,kind,nrh,codepin,certjson,prev,ev) in enumerate(rows,1):
        need(seq==index and prev==prior and kind in KINDS,'KERNEL_JOURNAL_CHAIN')
        need(codepin==checker_pin(),'KERNEL_CHECKER_REVISION_REVALIDATION_REQUIRED')
        doc=json.loads(nrh)
        expected={'N':RULES[kind][0],'R':RULES[kind][1],'H':RULES[kind][2],
                  'scope':SCOPE,'proof_status':'CERTIFIED_FINITE_INSTANCE_NOT_UNBOUNDED_AXIOM'}
        need(doc==expected,'KERNEL_NRH_TAMPER')
        cert=json.loads(certjson)
        need(cert['sha256']==cert_hash and cert['claim']['kind']==kind,'KERNEL_CERT_STORAGE')
        check=replay(cert)
        need(check.get('disposition')=='CERTIFIED_FINITE_KERNEL_REPLAYED','KERNEL_STORED_PROOF_FAILED')
        h=digest({'seq':seq,'certificate_sha256':cert_hash,'kind':kind,'nrh':doc,'checker_pin':codepin,'prev':prior})
        need(ev==h,'KERNEL_EVENT_SHA')
        kinds.add(kind);prior=ev
    return {'registered_methods':len(kinds),'admitted_instance_proofs':len(rows),
            'journal_head_sha256':prior,'store':'MATH_ENGINE_LEARNING.sqlite',
            'scope':SCOPE,'method_axioms_added':0}

def operate(request,db,*,allow_writes=True):
    try:
        need(type(request) is dict and request.get('schema')==TASK,'KERNEL_KNOWLEDGE_TASK_SCHEMA')
        act=request.get('action')
        if act=='audit':
            need(set(request)=={'schema','action'},'KERNEL_AUDIT_FIELDS')
            return {'disposition':'CERTIFIED_KERNEL_KNOWLEDGE_AUDIT','receipt':audit(db)}
        if act=='lookup':
            need(set(request)=={'schema','action','kind'},'KERNEL_LOOKUP_FIELDS')
            kind=request['kind'];need(type(kind) is str and kind in RULES,'KERNEL_LOOKUP_KIND')
            audit(db)
            if not exists(db):
                return {'disposition':'KERNEL_METHOD_NOT_YET_ADMITTED','kind':kind}
            row=db.execute('SELECT COUNT(*),MIN(scoped_nrh) FROM kernel_proof_events WHERE kind=?',(kind,)).fetchone()
            if not row or row[0]==0:return {'disposition':'KERNEL_METHOD_NOT_YET_ADMITTED','kind':kind}
            return {'disposition':'CERTIFIED_SCOPED_KERNEL_METHOD_RETRIEVED','kind':kind,
                    'method':json.loads(row[1]),'checked_instance_receipts':row[0],
                    'checker_pin_sha256':checker_pin(),
                    'not_axiom':True,'store':'MATH_ENGINE_LEARNING.sqlite'}
        if act=='admit':
            need(set(request)=={'schema','action','certificate'},'KERNEL_ADMISSION_FIELDS')
            need(allow_writes,'KERNEL_KNOWLEDGE_READONLY')
            cert=request['certificate'];check=replay(cert)
            need(check.get('disposition')=='CERTIFIED_FINITE_KERNEL_REPLAYED','KERNEL_UNVERIFIED_CERTIFICATE')
            curr=audit(db)
            tables(db)
            c=cert['sha256'];kind=cert['claim']['kind']
            priorrow=db.execute('SELECT 1 FROM kernel_proof_events WHERE cert_sha=?',(c,)).fetchone()
            if priorrow:
                return {'disposition':'CERTIFIED_KERNEL_PROOF_ALREADY_ADMITTED','certificate_sha256':c,'kind':kind,
                        'store':'MATH_ENGINE_LEARNING.sqlite'}
            db.execute('BEGIN IMMEDIATE')
            try:
                count=db.execute('SELECT COUNT(*) FROM kernel_proof_events').fetchone()[0]
                need(count<MAX_EVENTS,'KERNEL_JOURNAL_FULL')
                prev=db.execute('SELECT event_sha FROM kernel_proof_events ORDER BY seq DESC LIMIT 1').fetchone()
                old=prev[0] if prev else '0'*64
                nrh={'N':RULES[kind][0],'R':RULES[kind][1],'H':RULES[kind][2],
                     'scope':SCOPE,'proof_status':'CERTIFIED_FINITE_INSTANCE_NOT_UNBOUNDED_AXIOM'}
                seq=count+1;cp=checker_pin()
                ev=digest({'seq':seq,'certificate_sha256':c,'kind':kind,'nrh':nrh,'checker_pin':cp,'prev':old})
                db.execute('INSERT INTO kernel_proof_events VALUES (?,?,?,?,?,?,?,?)',
                           (seq,c,kind,canon(nrh),cp,canon(cert),old,ev))
                db.execute('COMMIT')
            except BaseException:
                db.execute('ROLLBACK');raise
            return {'disposition':'CERTIFIED_KERNEL_PROOF_ADMITTED','certificate_sha256':c,
                    'kind':kind,'nrh':nrh,'event_sha256':ev,'method_axioms_added':0,
                    'store':'MATH_ENGINE_LEARNING.sqlite'}
        raise RegistryError('KERNEL_KNOWLEDGE_ACTION')
    except (RegistryError,KeyError,TypeError,ValueError,OverflowError,sqlite3.DatabaseError,RecursionError) as e:
        return {'disposition':'FAIL_CLOSED','reason':str(e)[:160],'no_mathematical_conclusion':True}
