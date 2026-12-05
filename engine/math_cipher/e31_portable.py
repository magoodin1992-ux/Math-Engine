"""E31 portable evidence and independent client transport: local-only JSON.

The envelope is content addressed, not cryptographically authenticated. The
mathematical meaning is checked by the separate native E31 replay implementation.
"""
from __future__ import annotations
from copy import deepcopy
from pathlib import Path
from .e31_cross_solver import TASK,CERT,canonical,digest,source_pin
from .e31_cross_replay import replay as check_e31

CLIENT='MATH_ENGINE_E31_CLIENT_V1';PORTABLE='MATH_ENGINE_E31_PORTABLE_V1'
class ExchangeError(ValueError):pass

def check(c,msg):
 if not c:raise ExchangeError(msg)

def export(task,engine):
 check(type(task) is dict and task.get('schema')==TASK and task.get('action')=='submit' and set(task)=={'schema','action','task'},'E31_TYPED_SOURCE_REQUIRED')
 response=engine.solve(task,learn=False)
 if response.get('disposition') not in ('PROVEN','CONDITIONAL'):
  return {'schema':CLIENT,'disposition':'NO_PORTABLE_CERTIFIED_PROOF','native_result':response,'no_mathematical_conclusion':True}
 cert=response['certificate'];checked=engine.verify(cert)
 check(checked['disposition']=='INDEPENDENT_MIXED_THEORY_DAG_VERIFIED','E31_EXPORT_NOT_CHECKED')
 body={'schema':PORTABLE,'typed_request':deepcopy(task),'certificate':deepcopy(cert),
       'task_sha256':digest(task),'certificate_sha256':digest(cert),
       'source_pins_sha256':source_pin(), 'status':response['disposition'],
       'family_count':checked['distinct_families'],'scope':'BOUNDED_CERTIFIED_Q_EQUATION_TO_DISTINCT_NATIVE_FAMILIES',
       'external_api_dependencies':0,'new_axioms':0}
 return {'schema':CLIENT,'disposition':'PORTABLE_E31_EXPORTED','artifact':{**body,'portable_sha256':digest(body)}}

def import_artifact(artifact):
 check(type(artifact) is dict and set(artifact)=={'schema','typed_request','certificate','task_sha256','certificate_sha256','source_pins_sha256','status','family_count','scope','external_api_dependencies','new_axioms','portable_sha256'},'E31_ENVELOPE_FIELDS')
 check(artifact['schema']==PORTABLE and artifact['portable_sha256']==digest({k:v for k,v in artifact.items() if k!='portable_sha256'}),'E31_PORTABLE_DIGEST')
 check(artifact['external_api_dependencies']==0 and artifact['new_axioms']==0,'E31_EXTERNAL_AUTHORITY_FORGED')
 check(artifact['source_pins_sha256']==source_pin(),'E31_SOURCE_CHANGED')
 task=artifact['typed_request'];cert=artifact['certificate']
 check(type(task) is dict and task.get('schema')==TASK and task.get('action')=='submit' and set(task)=={'schema','action','task'},'E31_NOT_TYPED_TASK')
 check(cert['schema']==CERT and task['task']==cert['task'],'E31_TASK_EQUIVALENCE')
 check(artifact['task_sha256']==digest(task) and artifact['certificate_sha256']==digest(cert),'E31_PORTABLE_CHILD_HASH')
 checked=check_e31(cert)
 check(checked['disposition']=='INDEPENDENT_MIXED_THEORY_DAG_VERIFIED','E31_NOT_MATH_CERTIFIED')
 check(artifact['status']==cert['claim']['status'] and artifact['family_count']==checked['distinct_families'],'E31_SCOPE_PROMOTION')
 check(artifact['scope']==cert['claim']['scope'],'E31_SCOPE_CHANGE')
 return {'schema':'MATH_ENGINE_E31_PORTABLE_REPLAY_RECEIPT_V1','disposition':'PORTABLE_E31_INDEPENDENTLY_VERIFIED',
         'portable_sha256':artifact['portable_sha256'],'source_pins_sha256':artifact['source_pins_sha256'],
         'native_replay':checked,'new_axioms':0,'offline':True}

def handle(req,engine):
 check(type(req) is dict and req.get('schema')==CLIENT,'E31_CLIENT_SCHEMA')
 if req.get('action')=='export':
  check(set(req)=={'schema','action','task'},'E31_EXPORT_FIELDS');return export(req['task'],engine)
 if req.get('action')=='import':
  check(set(req)=={'schema','action','artifact'},'E31_IMPORT_FIELDS');return import_artifact(req['artifact'])
 raise ExchangeError('E31_CLIENT_ACTION')
