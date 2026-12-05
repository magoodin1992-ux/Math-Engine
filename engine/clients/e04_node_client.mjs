// Independent Node client: no Math Engine modules, direct JSON-RPC.
import fs from 'node:fs';
const [url,token,path,methodId]=process.argv.slice(2);
const schema='MATH_ENGINE_G9_CALL_V1';let n=0;
async function rpc(method,params){
const response=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json',Authorization:'Bearer '+token},body:JSON.stringify({jsonrpc:'2.0',id:++n,method,params})});
 if(response.status!==200)throw Error('HTTP_'+response.status);
 const r=await response.json();if(r.error)throw Error(JSON.stringify(r.error));return r.result.kernel_output??r.result;
}
const fixture=JSON.parse(fs.readFileSync(path,'utf8')).clients.node;
await rpc('math.install_theory',{schema,pack:fixture.pack});
const answer=await rpc('math.submit',{schema,kind:'e04_apply',task:{method_id:methodId,task:fixture.prove_task}});
if(answer.disposition!=='PROVEN_CONDITIONAL'||!answer.method_transfer_checked)throw Error('TACTIC_TRANSFER_FAILED:'+JSON.stringify(answer));
const proof=await rpc('math.verify',{schema,proof:answer.proof});
if(proof.disposition!=='PROOF_REPLAY_VERIFIED'||proof.native_proof_hash!==answer.native_proof_hash)throw Error('PROOF_REPLAY_FAILED');
console.log(JSON.stringify({client:'NODE_JAVASCRIPT',passed:true,proof_hash:answer.native_proof_hash,method_id:methodId,cross_signature_tactic_reused:true,proof_replayed:true}));process.exit(0);
