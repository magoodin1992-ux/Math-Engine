#!/usr/bin/env python3
"""Independent HTTP client; uses only published G9 RPC and Python stdlib."""
import argparse,json,urllib.request,urllib.error

def call(url,token,method,params,n):
    body=json.dumps({'jsonrpc':'2.0','id':n,'method':method,'params':params}).encode()
    req=urllib.request.Request(url,data=body,headers={'Authorization':'Bearer '+token,
       'Content-Type':'application/json'},method='POST')
    with urllib.request.urlopen(req,timeout=30) as stream:return json.load(stream)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--url',required=True);p.add_argument('--token',required=True)
    p.add_argument('--task',required=True)
    a=p.parse_args();schema='MATH_ENGINE_G9_CALL_V1'
    caps=call(a.url,a.token,'math.capabilities',{'schema':schema},1)
    assert caps['result']['kernel_output']['disposition']=='DECLARED_VERIFIED_G8_CAPABILITIES'
    task=json.load(open(a.task))['task']
    proof=call(a.url,a.token,'math.submit',{'schema':schema,'kind':'broad','task':task},2)
    assert proof['result']['kernel_output']['disposition'].startswith('CERTIFIED_'),proof
    replay=call(a.url,a.token,'math.verify',{'schema':schema,'proof':proof['result']['kernel_output']['proof']},3)
    assert replay['result']['kernel_output']['verified'],replay
    print(json.dumps({'client':'INDEPENDENT_PYTHON_STDLIB','status':'PASS',
                      'proof_sha256':proof['result']['kernel_output']['proof_sha256'],
                      'verified':replay['result']['kernel_output']['verified']},sort_keys=True))
if __name__=='__main__':main()
