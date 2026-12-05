#!/usr/bin/env python3
"""Independent E01 HTTP client with no Math Engine imports."""
import json,sys,urllib.request
url,token,path=sys.argv[1:]
schema='MATH_ENGINE_G9_CALL_V1';seq=0
def rpc(method,params):
 global seq
 seq+=1
 body=json.dumps({'jsonrpc':'2.0','id':seq,'method':method,'params':params}).encode()
 req=urllib.request.Request(url,data=body,method='POST',headers={'Content-Type':'application/json','Authorization':'Bearer '+token})
 with urllib.request.urlopen(req,timeout=25) as f:res=json.load(f)
 if 'error' in res:raise RuntimeError(res['error'])
 return res['result']
cap=rpc('math.capabilities',{'schema':schema})
assert cap['additional_scoped_capabilities']['e01_theory_reasoning']['kind']=='e01'
task=json.load(open(path))['task']
out=rpc('math.submit',{'schema':schema,'kind':'e01','task':task})['kernel_output']
assert out['disposition']=='PROVEN_CONDITIONAL',out
replay=rpc('math.verify',{'schema':schema,'proof':out['proof']})['kernel_output']
assert replay['disposition']=='PROOF_REPLAY_VERIFIED',replay
print(json.dumps({'client':'PYTHON_STDLIB','pass':True,'proof_hash':out['native_proof_hash'],'steps':out['steps_checked']}))
