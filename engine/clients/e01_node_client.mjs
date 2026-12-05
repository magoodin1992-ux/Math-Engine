// Independent JavaScript JSON-RPC client; no Math Engine imports.
import fs from 'node:fs';
const [url,token,path]=process.argv.slice(2),schema='MATH_ENGINE_G9_CALL_V1';let i=0;
async function rpc(method,params){
 const r=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json',Authorization:'Bearer '+token},
   body:JSON.stringify({jsonrpc:'2.0',id:++i,method,params})});
 if(r.status!==200)throw Error('HTTP '+r.status);const x=await r.json();if(x.error)throw Error(JSON.stringify(x.error));return x.result;
}
const task=JSON.parse(fs.readFileSync(path,'utf8')).task;
const x=(await rpc('math.submit',{schema,kind:'e01',task})).kernel_output;
if(x.disposition!=='PROVEN_CONDITIONAL')throw Error('WRONG_STATUS');
const r=(await rpc('math.verify',{schema,proof:x.proof})).kernel_output;
if(r.disposition!=='PROOF_REPLAY_VERIFIED')throw Error('UNVERIFIED_PROOF');
console.log(JSON.stringify({client:'NODE_JAVASCRIPT',pass:true,proof_hash:x.native_proof_hash,steps:x.steps_checked}));
