"""E09: one-brain, network-free, content-addressed portable evidence contract.

Replays through existing independent E05/E06/E07 proof checkers. A portable
artifact is *not* a new proof authority; it is a transport envelope for an
existing verified certificate with full task, status, context, and source pins.
"""
from __future__ import annotations
import hashlib,json
from copy import deepcopy
from pathlib import Path
from .e05_algorithms import TASK as E05_TASK,CERT as E05_CERT
from .e06_discovery import TASK as E06_TASK,CERT as E06_CERT
from .e07_transport import TASK as E07_TASK,CERT as E07_CERT

SCHEMA='MATH_ENGINE_E09_PORTABLE_EVIDENCE_V1'
CLIENT='MATH_ENGINE_E09_CLIENT_V1'
class PortableError(ValueError):pass

def canonical(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(obj):return hashlib.sha256(canonical(obj).encode()).hexdigest()
def insist(pred,msg):
    if not pred:raise PortableError(msg)

def _pin(root):
    b=(Path(root)/'SOURCE_PINS.json').read_bytes()
    return hashlib.sha256(b).hexdigest()

def make_artifact(typed_request,response,brain,root):
    insist(type(typed_request) is dict and typed_request.get('schema') in (E05_TASK,E06_TASK,E07_TASK),'E09_ONLY_CERTIFIED_NATIVE_FRAGMENTS')
    insist(typed_request.get('action')=='submit' and set(typed_request)=={'schema','action','task'},'E09_SUBMIT_TASK_REQUIRED')
    insist(type(response) is dict and type(response.get('certificate')) is dict,'E09_NO_PROOF_CERTIFICATE')
    status=response.get('disposition')
    insist(type(status) is str and (status.startswith('CERTIFIED_') or status=='ZERO_ZERO_GCD_CONVENTION'),'E09_NOT_CERTIFIED_STATUS')
    cert=deepcopy(response['certificate'])
    insist(cert.get('schema') in (E05_CERT,E06_CERT,E07_CERT),'E09_UNKNOWN_CERTIFICATE_FAMILY')
    families={E05_TASK:E05_CERT,E06_TASK:E06_CERT,E07_TASK:E07_CERT}
    insist(cert['schema']==families[typed_request['schema']],'E09_TASK_CERTIFICATE_FAMILY_MISMATCH')
    insist(cert.get('task')==typed_request['task'],'E09_TASK_CERTIFICATE_CONTENT_MISMATCH')
    insist(cert.get('result',{}).get('status')==status,'E09_CERTIFICATE_STATUS_MISMATCH')
    checked=brain.verify(cert)
    insist('VERIFIED' in checked.get('disposition',''),'E09_CERTIFICATE_NOT_VERIFIED')
    body={'schema':SCHEMA,'task':deepcopy(typed_request),'certificate':cert,
          'certified_disposition':status,'certificate_schema':cert['schema'],
          'source_pins_sha256':_pin(root),
          'epistemic_scope':'NATIVE_SCOPED_INDEPENDENTLY_REPLAYED',
          'external_api_dependencies':0,'new_axioms':0}
    return {**body,'evidence_sha256':digest(body)}

def replay_artifact(evidence,brain,root):
    insist(type(evidence) is dict and set(evidence)=={'schema','task','certificate','certified_disposition','certificate_schema','source_pins_sha256','epistemic_scope','external_api_dependencies','new_axioms','evidence_sha256'},'E09_ENVELOPE_FIELDS')
    insist(evidence['schema']==SCHEMA,'E09_ENVELOPE_SCHEMA')
    insist(evidence['evidence_sha256']==digest({k:v for k,v in evidence.items() if k!='evidence_sha256'}),'E09_ARTIFACT_DIGEST')
    insist(evidence['source_pins_sha256']==_pin(root),'E09_SOURCE_PIN_MISMATCH')
    insist(evidence['external_api_dependencies']==0 and evidence['new_axioms']==0,'E09_AUTHORITY_ESCALATION')
    insist(evidence['epistemic_scope']=='NATIVE_SCOPED_INDEPENDENTLY_REPLAYED','E09_SCOPE_ESCALATION')
    req=evidence['task'];cert=evidence['certificate']
    insist(type(req) is dict and req.get('schema') in (E05_TASK,E06_TASK,E07_TASK) and req.get('action')=='submit' and set(req)=={'schema','action','task'},'E09_BAD_TASK')
    family={E05_TASK:E05_CERT,E06_TASK:E06_CERT,E07_TASK:E07_CERT}[req['schema']]
    insist(type(cert) is dict and cert.get('schema')==family and family==evidence['certificate_schema'],'E09_FAMILY_CONFLICT')
    insist(cert.get('task')==req['task'],'E09_REPLAY_TASK_MISMATCH')
    insist(cert.get('result',{}).get('status')==evidence['certified_disposition'],'E09_REPLAY_STATUS_MISMATCH')
    insist(evidence['certified_disposition'].startswith('CERTIFIED_') or evidence['certified_disposition']=='ZERO_ZERO_GCD_CONVENTION','E09_NONCERTIFIED_EVIDENCE')
    receipt=brain.verify(cert)
    insist(type(receipt) is dict and 'VERIFIED' in receipt.get('disposition',''),'E09_INDEPENDENT_REPLAY_FAILED')
    return {'schema':'MATH_ENGINE_E09_REPLAY_RECEIPT_V1','disposition':'PORTABLE_CERTIFICATE_INDEPENDENTLY_VERIFIED',
            'evidence_sha256':evidence['evidence_sha256'],'certified_disposition':evidence['certified_disposition'],
            'source_pins_sha256':evidence['source_pins_sha256'],'native_replay':receipt,
            'new_axioms':0,'offline':True}

def handle(request,brain,root):
    insist(type(request) is dict and request.get('schema')==CLIENT,'E09_CLIENT_SCHEMA')
    action=request.get('action')
    if action=='export':
        insist(set(request)=={'schema','action','task'},'E09_EXPORT_FIELDS')
        result=brain.solve(request['task'],learn=False)
        if type(result) is not dict or 'certificate' not in result:
            return {'schema':CLIENT,'disposition':'NO_PORTABLE_PROOF','native_result':result,
                    'no_mathematical_conclusion':True}
        artifact=make_artifact(request['task'],result,brain,root)
        return {'schema':CLIENT,'disposition':'PORTABLE_EVIDENCE_EXPORTED','artifact':artifact}
    if action=='replay':
        insist(set(request)=={'schema','action','artifact'},'E09_REPLAY_FIELDS')
        return replay_artifact(request['artifact'],brain,root)
    raise PortableError('E09_UNKNOWN_CLIENT_ACTION')
