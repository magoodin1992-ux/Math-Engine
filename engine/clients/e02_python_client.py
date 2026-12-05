#!/usr/bin/env python3
"""Independent stdlib HTTP client without Math Engine imports."""
import json,sys,urllib.request
url,token,path=sys.argv[1:];seq=0;schema='MATH_ENGINE_G9_CALL_V1'
def rpc(method,params):
 global seq
 seq+=1
 body=json.dumps({'jsonrpc':'2.0','id':seq,'method':method,'params':params}).encode()
 req=urllib.request.Request(url,data=body,method='POST',headers={'Content-Type':'application/json','Authorization':'Bearer '+token})
 with urllib.request.urlopen(req,timeout=45) as stream:r=json.load(stream)
 if 'error' in r:raise RuntimeError(str(r['error']))
 return r['result']
cap=rpc('math.capabilities',{'schema':schema})
assert cap['additional_scoped_capabilities']['e02_bounded_foundations']['kind']=='e02'
task=json.load(open(path))['task']
r=rpc('math.submit',{'schema':schema,'kind':'e02','task':task})['kernel_output']
assert r['disposition']=='CERTIFIED_TYPED_CONSTRUCTION'
p=rpc('math.verify',{'schema':schema,'proof':r['proof']})['kernel_output']
assert p['disposition']=='INDEPENDENT_REPLAY_VERIFIED'
print(json.dumps({'client':'PYTHON_STDLIB','passed':True,'normal_form':r['result']['normal_form'],'scope':r['result']['scope']}))
