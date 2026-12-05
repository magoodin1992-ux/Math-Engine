// Independent JavaScript AI HTTP client: no Python engine modules imported.
import fs from 'node:fs';
const [url, token, taskPath] = process.argv.slice(2);
if (!url || !token || !taskPath) throw Error('USAGE: URL TOKEN TASK_JSON');
let id=100;
async function rpc(method,params){
 const response=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json',Authorization:`Bearer ${token}`},
  body:JSON.stringify({jsonrpc:'2.0',id:id++,method,params})});
 if(response.status!==200)throw Error(`HTTP ${response.status}`);
 const obj=await response.json();if(obj.error)throw Error(JSON.stringify(obj.error));return obj.result;
}
const schema='MATH_ENGINE_G9_CALL_V1';
const caps=await rpc('math.capabilities',{schema});
if(caps.kernel_output.disposition!=='DECLARED_VERIFIED_G8_CAPABILITIES')throw Error('BAD_DISCOVERY');
const task=JSON.parse(fs.readFileSync(taskPath,'utf8')).task;
const out=await rpc('math.submit',{schema,kind:'broad',task});
if(!out.kernel_output.disposition.startsWith('CERTIFIED_'))throw Error('UNCERTIFIED_RESULT');
const replay=await rpc('math.verify',{schema,proof:out.kernel_output.proof});
if(replay.kernel_output.verified!==true)throw Error('INVALID_REPLAY');
console.log(JSON.stringify({client:'INDEPENDENT_NODE_JAVASCRIPT',status:'PASS',
 proof_sha256:out.kernel_output.proof_sha256,verified:replay.kernel_output.verified}));
