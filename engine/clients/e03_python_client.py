#!/usr/bin/env python3
"""Independent Python stdlib G9/E03 client: no imported engine modules."""
import json,sys,urllib.request
url,token,path=sys.argv[1:];schema='MATH_ENGINE_G9_CALL_V1';count=0

def rpc(method,params):
    global count
    count+=1
    payload=json.dumps({'jsonrpc':'2.0','id':count,'method':method,'params':params}).encode()
    request=urllib.request.Request(url,method='POST',data=payload,headers={
        'Content-Type':'application/json','Authorization':'Bearer '+token})
    with urllib.request.urlopen(request,timeout=30) as response:answer=json.load(response)
    if 'error' in answer:raise ValueError(str(answer['error']))
    return answer['result']

caps=rpc('math.capabilities',{'schema':schema})['additional_scoped_capabilities']
assert caps['e03_structural_generalization']['kind']=='e03'
task=json.load(open(path))['task']
claim=rpc('math.submit',{'schema':schema,'kind':'e03','task':task})['kernel_output']
assert claim['disposition']=='PROVEN_CONDITIONAL' and claim['root_premises_used']==['given'],claim
replay=rpc('math.verify',{'schema':schema,'proof':claim['proof']})['kernel_output']
assert replay['disposition']=='PROOF_REPLAY_VERIFIED' and replay['root_premises_used']==['given'],replay
match={'pack_id':'TheoryG4Seed@1.0',
       'pattern':['pred','ObservedG4Seed',[['meta','m','LocationG4Seed']]],
       'target':['pred','ObservedG4Seed',[['fun','locateG4Seed',[
            ['const','witnessG4Seed'],['const','artifactG4Seed']]]]],
       'metavariables':{'m':'LocationG4Seed'}}
m=rpc('math.submit',{'schema':schema,'kind':'e03_match','task':match})['kernel_output']
assert m['disposition']=='MATCHED_TYPED_PATTERN_NOT_THEOREM' and m['no_mathematical_conclusion']
print(json.dumps({'client':'PYTHON_STDLIB','passed':True,'proof_hash':claim['native_proof_hash'],'matched_only':True}))
