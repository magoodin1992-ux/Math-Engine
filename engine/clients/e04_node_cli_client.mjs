// Independent JavaScript CLI client, no Math Engine imports.
import fs from 'node:fs';
import cp from 'node:child_process';
const [parents,catalog,methods,path,methodId]=process.argv.slice(2);
const fixture=JSON.parse(fs.readFileSync(path,'utf8')).clients.node;
const cwd=process.cwd();
function call(action,fields){
 const args=['math_engine_cli.py','frontier','--parents-dir',parents,'--catalog',catalog,'--e04-store',methods];
 const p=cp.spawnSync('python',args,{cwd,input:JSON.stringify({schema:'MATH_ENGINE_E04_REQUEST_V1',action,...fields}),encoding:'utf8',timeout:30000});
 if(p.error||p.status!==0)throw Error('CLI_ERROR '+p.stderr);
 return JSON.parse(p.stdout);
}
const proved=call('apply',{method_id:methodId,task:fixture.prove_task});
if(proved.disposition!=='PROVEN_CONDITIONAL'||!proved.method_transfer_checked)throw Error('CROSS_SIGNATURE_TACTIC_FAILED:'+JSON.stringify(proved));
const replay=call('replay',{proof:proved.proof});
if(replay.disposition!=='PROOF_REPLAY_VERIFIED'||replay.native_proof_hash!==proved.native_proof_hash)throw Error('REPLAY_FAIL');
const m=call('countermodel',{task:fixture.model_task});
if(m.disposition!=='COUNTERMODEL_CERTIFIED_FINITE_STRUCTURE')throw Error('MODEL_FAIL');
if(call('replay_countermodel',{certificate:m.certificate}).disposition!=='COUNTERMODEL_REPLAY_VERIFIED')throw Error('MODEL_REPLAY_FAIL');
console.log(JSON.stringify({client:'NODE_JAVASCRIPT_CLI',passed:true,proof_hash:proved.native_proof_hash,
 method_id:methodId,cross_signature_transfer:true,model_replayed:true}));
