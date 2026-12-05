import fs from 'node:fs';
const [url,token,path]=process.argv.slice(2),schema='MATH_ENGINE_G9_CALL_V1';let seq=0;
async function rpc(method,params){
 const raw=await fetch(url,{method:'POST',headers:{'Content-Type':'application/json',Authorization:'Bearer '+token},
  body:JSON.stringify({jsonrpc:'2.0',id:++seq,method,params})});
 if(!raw.ok)throw Error('HTTP '+raw.status);const reply=await raw.json();if(reply.error)throw Error(JSON.stringify(reply.error));return reply.result;
}
const task=JSON.parse(fs.readFileSync(path,'utf8')).task;
const x=(await rpc('math.submit',{schema,kind:'e02',task})).kernel_output;
if(x.disposition!=='CERTIFIED_TYPED_CONSTRUCTION')throw Error('FALSE_TYPED_CONSTRUCTION');
const y=(await rpc('math.verify',{schema,proof:x.proof})).kernel_output;
if(y.disposition!=='INDEPENDENT_REPLAY_VERIFIED')throw Error('REPLAY_FAILED');
console.log(JSON.stringify({client:'NODE_JAVASCRIPT',passed:true,normal_form:x.result.normal_form,scope:x.result.scope}));
