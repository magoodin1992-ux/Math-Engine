// Independent Node JS client: no Math Engine imports.
import fs from 'node:fs';
const [url,token,path]=process.argv.slice(2);const schema='MATH_ENGINE_G9_CALL_V1';let id=0;
async function rpc(method,params){
 const response=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json',Authorization:'Bearer '+token},
   body:JSON.stringify({jsonrpc:'2.0',id:++id,method,params})});
 if(response.status!==200)throw Error('HTTP_'+response.status);
 const payload=await response.json();if(payload.error)throw Error(JSON.stringify(payload.error));return payload.result;
}
const task=JSON.parse(fs.readFileSync(path,'utf8')).task;
const claim=(await rpc('math.submit',{schema,kind:'e03',task})).kernel_output;
if(claim.disposition!=='PROVEN_CONDITIONAL'||claim.root_premises_used.join()!=='given')throw Error('SUBMIT_FAILED');
const check=(await rpc('math.verify',{schema,proof:claim.proof})).kernel_output;
if(check.disposition!=='PROOF_REPLAY_VERIFIED')throw Error('REPLAY_FAILED');
console.log(JSON.stringify({client:'NODE_JAVASCRIPT',passed:true,proof_hash:claim.native_proof_hash}));
