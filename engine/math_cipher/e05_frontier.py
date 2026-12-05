"""One Math Engine E05 typed solve/check contract; offline, no adapters or APIs."""
from __future__ import annotations
from copy import deepcopy
from .e05_algorithms import TASK,RESULT,CERT,E05Error,E05Limit,exact,must,digest,solve
from .e05_replay import replay

def operate(req):
    must(type(req) is dict and req.get('schema')==TASK,'E05_REQUEST_SCHEMA')
    action=req.get('action')
    if action=='replay':
        exact(req,('schema','action','certificate'),'E05_REPLAY_REQUEST_FIELDS')
        return replay(req['certificate'])
    must(action=='submit','E05_UNKNOWN_ACTION')
    exact(req,('schema','action','task'),'E05_SUBMIT_REQUEST_FIELDS')
    task=deepcopy(req['task'])
    try:result=solve(task)
    except E05Limit as e:return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(e),'no_mathematical_conclusion':True}
    cert={'schema':CERT,'task':task,'task_sha256':digest(task),'result':result}
    if result.get('status') in ('RESOURCE_INCOMPLETE','UNKNOWN_NOT_REFUTED'):
        return {'schema':RESULT,'disposition':result['status'],'result':result,
                'no_mathematical_conclusion':True}
    checked=replay(cert)
    must(checked['disposition']=='EXACT_CERTIFICATE_REPLAY_VERIFIED','E05_LOCAL_INDEPENDENT_REPLAY_FAILED')
    return {'schema':RESULT,'disposition':result['status'],'result':result,'certificate':cert,
            'replay':checked,'scope':'E05_BOUNDED_EXACT_SCOPED','axioms_added':0}
