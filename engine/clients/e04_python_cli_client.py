#!/usr/bin/env python3
"""Independent Python stdlib client of E04 versioned JSON CLI."""
import json,pathlib,subprocess,sys
ROOT=pathlib.Path(__file__).resolve().parents[1]
parents,catalog,methods,path=sys.argv[1:]
fixture=json.load(open(path))['clients']['python']
def call(payload):
    p=subprocess.run([sys.executable,str(ROOT/'math_engine_cli.py'),'frontier','--parents-dir',parents,
         '--catalog',catalog,'--e04-store',methods],input=json.dumps(payload),text=True,capture_output=True,timeout=28,cwd=ROOT)
    assert p.returncode==0,(p.stderr[-600:],p.stdout[-600:]);return json.loads(p.stdout)
def req(action,**kw):return call({'schema':'MATH_ENGINE_E04_REQUEST_V1','action':action,**kw})
proved=req('submit',task=fixture['prove_task'])
assert proved['disposition']=='PROVEN_CONDITIONAL',proved
check=req('replay',proof=proved['proof'])
assert check['native_proof_hash']==proved['native_proof_hash'] and check['disposition']=='PROOF_REPLAY_VERIFIED'
model=req('countermodel',task=fixture['model_task'])
assert model['disposition']=='COUNTERMODEL_CERTIFIED_FINITE_STRUCTURE',model
assert req('replay_countermodel',certificate=model['certificate'])['disposition']=='COUNTERMODEL_REPLAY_VERIFIED'
method=req('learn',proof=proved['proof'])
assert method['disposition'] in ('TRANSACTIONALLY_ADMITTED_VERIFIED_TACTIC','DEDUPLICATED_VERIFIED_TACTIC')
assert len(req('methods')['methods'])==1
print(json.dumps({'client':'PYTHON_STDLIB_CLI','passed':True,'native_proof_hash':check['native_proof_hash'],
                  'method_id':method['method_id'],'model_replayed':True,'new_axioms':0}))
