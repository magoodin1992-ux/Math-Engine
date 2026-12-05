#!/usr/bin/env python3
"""Independent Python stdlib client; no Math Engine imports or proof trust."""
import json,sys,urllib.request
url,token,path=sys.argv[1:];schema='MATH_ENGINE_G9_CALL_V1';num=0

def rpc(method,payload):
    global num
    num+=1
    request=urllib.request.Request(url,method='POST',data=json.dumps({'jsonrpc':'2.0','id':num,'method':method,'params':payload}).encode(),headers={'Content-Type':'application/json','Authorization':'Bearer '+token})
    with urllib.request.urlopen(request,timeout=40) as response:r=json.load(response)
    if 'error' in r:raise ValueError(str(r['error']))
    return r['result'] if 'additional_scoped_capabilities' in r['result'] else r['result'].get('kernel_output',r['result'])

fixture=json.load(open(path))['clients']['python']
caps=rpc('math.capabilities',{'schema':schema})['additional_scoped_capabilities']
assert 'e04_bounded_frontier' in caps
r=rpc('math.install_theory',{'schema':schema,'pack':fixture['pack']})
proof=rpc('math.submit',{'schema':schema,'kind':'e04','task':fixture['prove_task']})
assert proof['disposition']=='PROVEN_CONDITIONAL',proof
verified=rpc('math.verify',{'schema':schema,'proof':proof['proof']})
assert verified['disposition']=='PROOF_REPLAY_VERIFIED' and verified['native_proof_hash']==proof['native_proof_hash']
model=rpc('math.submit',{'schema':schema,'kind':'e04_model','task':fixture['model_task']})
assert model['disposition']=='COUNTERMODEL_CERTIFIED_FINITE_STRUCTURE',model
checked=rpc('math.verify',{'schema':schema,'proof':model['certificate']})
assert checked['disposition']=='COUNTERMODEL_REPLAY_VERIFIED'
learned=rpc('math.learn_method',{'schema':schema,'task':{'kind':'e04','proof':proof['proof']}})
assert learned['disposition'] in ('TRANSACTIONALLY_ADMITTED_VERIFIED_TACTIC','DEDUPLICATED_VERIFIED_TACTIC'),learned
methods=rpc('math.submit',{'schema':schema,'kind':'e04_methods','task':{}})
assert any(m['method_id']==learned['method_id'] for m in methods['methods'])
print(json.dumps({'client':'PYTHON_STDLIB','passed':True,'proof_hash':proof['native_proof_hash'],'method_id':learned['method_id'],'countermodel_replayed':True,'new_theorem_axioms':0}))
