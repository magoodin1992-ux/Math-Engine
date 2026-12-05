"""Source-pinned scoped geometry proof event journal in Math Engine's existing SQLite.
No standalone store and no conversion from external prose into axioms.
"""
from __future__ import annotations
from pathlib import Path
from hashlib import sha256
import json,sqlite3
from .variational_geometry import TASK as GEOMETRY_TASK,CERT,replay,digest,canon,KINDS,SCOPE
TASK='MATH_ENGINE_GEOMETRY_KNOWLEDGE_V1'
RULES={
 'oscillator_normal_form':('N:damped_linear_second_order_equation','R:friction_removal','H:exact_time_dependent_oscillator_normal_form'),
 'variation_nd':('N:coordinate_Lagrangian_density','R:multi_axis_Euler_Lagrange','H:partial_derivative_multi_field_variation'),
 'variation_1d':('N:typed_autonomous_Laurent_Lagrangian','R:Euler_Lagrange_and_constraint','H:formal_variational_differential_and_noether'),
 'flrw_curvature':('N:orthonormal_isotropic_curvature','R:full_index_contraction','H:dimension_parametric_FLRW_curvature'),
 'quadratic_elimination':('N:invertible_symmetric_quadratic_form','R:stationary_and_induced_action','H:exact_Gaussian_field_elimination'),
 'monomial_elimination':('N:conditional_monomial_relation','R:guarded_parameter_elimination','H:exact_ratio_inference'),
 'laurent_identity':('N:finite_Laurent_polynomial','R:canonical_polynomial_equality','H:formal_identity_normalization'),
 'polynomial_specialization':('N:Laurent_polynomial_representation','R:domain_guarded_simultaneous_substitution','H:formal_specialization'),
 'scalar_green':('N:quadratic_scalar_source_operator','R:conditional_symbol_inverse','H:exact_tree_level_Green_quadratic_elimination'),
 'dimension_audit':('N:mass_dimension_contract','R:dimensional_homogeneity','H:natural_units_dimension_proof')}
MAX_EVENTS=80
class KnowledgeError(ValueError):pass

def need(b,why):
    if not b:raise KnowledgeError(why)
def checker_pin():return sha256((Path(__file__).parent/'variational_geometry.py').read_bytes()).hexdigest()
def origin_pin():
    """Core variational geometry origin pin bound strictly to variational_geometry.py."""
    return checker_pin()
def exists(db):return db.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='geometry_proof_events'").fetchone() is not None
def tables(db):
    db.execute('''CREATE TABLE IF NOT EXISTS geometry_proof_events (
        seq INTEGER PRIMARY KEY AUTOINCREMENT, cert_sha TEXT NOT NULL UNIQUE,
        kind TEXT NOT NULL, scoped_nrh TEXT NOT NULL, checker_pin TEXT NOT NULL,
        certificate_json TEXT NOT NULL, previous_sha TEXT NOT NULL, event_sha TEXT NOT NULL)''')
def audit(db):
    if not exists(db):return {'registered_methods':0,'admitted_proofs':0,'scope':SCOPE,'status':'NOT_INITIALIZED'}
    need(db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','VG_DB_INTEGRITY')
    rows=list(db.execute('SELECT seq,cert_sha,kind,scoped_nrh,checker_pin,certificate_json,previous_sha,event_sha FROM geometry_proof_events ORDER BY seq'))
    need(len(rows)<=MAX_EVENTS,'VG_STORE_CAP')
    prev='0'*64;kinds=set()
    for i,(seq,h,kind,nrh,pin,content,prior,ev) in enumerate(rows,1):
        need(i==seq and prior==prev and kind in RULES,'VG_JOURNAL_CHAIN')
        need(pin==checker_pin(),'VG_CHECKER_CHANGED_REVALIDATION_REQUIRED')
        doc=json.loads(nrh)
        expected={'N':RULES[kind][0],'R':RULES[kind][1],'H':RULES[kind][2],
                  'scope':SCOPE,'epistemic':'CHECKED_SCOPED_INSTANCE_NOT_A_PHYSICAL_AXIOM','external_origin_sha256':origin_pin()}
        need(doc==expected,'VG_NRH_SCOPE')
        cert=json.loads(content)
        need(cert['sha256']==h and cert['claim']['kind']==kind,'VG_CERT_IDENTITY')
        need(replay(cert).get('disposition')=='CERTIFIED_VARIATIONAL_GEOMETRY_REPLAYED','VG_STORED_CERT_INVALID')
        need(digest({'seq':i,'sha':h,'kind':kind,'nrh':doc,'checker_pin':pin,'previous_sha':prev})==ev,'VG_EVENT_HASH')
        kinds.add(kind);prev=ev
    return {'registered_methods':len(kinds),'admitted_proofs':len(rows),'scope':SCOPE,
            'status':'VERIFIED','journal_head_sha256':prev,'axioms_added':0,
            'store':'MATH_ENGINE_LEARNING.sqlite'}
def operate(request,db,*,allow_writes=True):
    try:
        need(type(request) is dict and request.get('schema')==TASK,'VG_REGISTRY_SCHEMA')
        act=request.get('action')
        if act=='audit':
            need(set(request)=={'schema','action'},'VG_AUDIT_FIELDS')
            return {'disposition':'CERTIFIED_GEOMETRY_KNOWLEDGE_AUDIT','audit':audit(db)}
        if act=='lookup':
            need(set(request)=={'schema','action','kind'} and request['kind'] in RULES,'VG_LOOKUP_FIELDS')
            audit(db)
            kind=request['kind']
            if not exists(db):return {'disposition':'GEOMETRY_METHOD_NOT_ADMITTED','kind':kind}
            row=db.execute('SELECT COUNT(*) FROM geometry_proof_events WHERE kind=?',(kind,)).fetchone()
            if not row or not row[0]:return {'disposition':'GEOMETRY_METHOD_NOT_ADMITTED','kind':kind}
            return {'disposition':'CERTIFIED_GEOMETRY_METHOD_RETRIEVED','kind':kind,'checked_instances':row[0],
                    'method':{'N':RULES[kind][0],'R':RULES[kind][1],'H':RULES[kind][2],'scope':SCOPE},
                    'checker_pin_sha256':checker_pin(),'not_axiom':True}
        if act=='admit':
            need(set(request)=={'schema','action','certificate'},'VG_ADMIT_FIELDS')
            need(allow_writes,'VG_READ_ONLY')
            cert=request['certificate']
            need(replay(cert).get('disposition')=='CERTIFIED_VARIATIONAL_GEOMETRY_REPLAYED','VG_CERT_REQUIRED')
            audit(db);tables(db)
            h=cert['sha256'];kind=cert['claim']['kind']
            if db.execute('SELECT 1 FROM geometry_proof_events WHERE cert_sha=?',(h,)).fetchone():
                return {'disposition':'CERTIFIED_GEOMETRY_ALREADY_ADMITTED','certificate_sha256':h,'kind':kind}
            db.execute('BEGIN IMMEDIATE')
            try:
                count=db.execute('SELECT COUNT(*) FROM geometry_proof_events').fetchone()[0]
                need(count<MAX_EVENTS,'VG_EVENT_LIMIT')
                prevrow=db.execute('SELECT event_sha FROM geometry_proof_events ORDER BY seq DESC LIMIT 1').fetchone()
                prev=prevrow[0] if prevrow else '0'*64
                nrh={'N':RULES[kind][0],'R':RULES[kind][1],'H':RULES[kind][2],
                     'scope':SCOPE,'epistemic':'CHECKED_SCOPED_INSTANCE_NOT_A_PHYSICAL_AXIOM','external_origin_sha256':origin_pin()}
                pin=checker_pin();seq=count+1
                ev=digest({'seq':seq,'sha':h,'kind':kind,'nrh':nrh,'checker_pin':pin,'previous_sha':prev})
                db.execute('INSERT INTO geometry_proof_events VALUES (?,?,?,?,?,?,?,?)',
                           (seq,h,kind,canon(nrh),pin,canon(cert),prev,ev))
                db.execute('COMMIT')
            except BaseException:
                db.execute('ROLLBACK');raise
            return {'disposition':'CERTIFIED_GEOMETRY_PROOF_ADMITTED','certificate_sha256':h,'kind':kind,
                    'event_sha256':ev,'store':'MATH_ENGINE_LEARNING.sqlite','axioms_added':0}
        raise KnowledgeError('VG_ACTION')
    except (KnowledgeError,KeyError,TypeError,ValueError,OverflowError,RecursionError,sqlite3.DatabaseError) as e:
        return {'disposition':'FAIL_CLOSED','reason':str(e)[:160],'no_mathematical_conclusion':True}
