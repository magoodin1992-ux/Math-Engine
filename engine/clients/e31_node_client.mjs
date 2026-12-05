/** E31 independent Node JSON client, offline; no HTTP and no native proof claims.
 * The Node client checks transport integrity and delegates mathematical replay
 * to the local Math Engine's independently implemented replay kernel.
 * Usage: node clients/e31_node_client.mjs replay artifact.json
 */
import fs from 'node:fs';
import crypto from 'node:crypto';
import {spawnSync} from 'node:child_process';
function stable(obj){
 if(Array.isArray(obj)) return `[${obj.map(stable).join(',')}]`;
 if(obj!==null && typeof obj==='object') return `{${Object.keys(obj).sort().map(k=>`${JSON.stringify(k)}:${stable(obj[k])}`).join(',')}}`;
 return JSON.stringify(obj);
}
function digest(v){return crypto.createHash('sha256').update(stable(v),'utf8').digest('hex');}
try{
 if(process.argv.length!==4 || process.argv[2]!=='replay') throw Error('E31_NODE_CLI_ARGS');
 const evidence=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
 const {portable_sha256, ...body}=evidence;
 if(evidence.schema!=='MATH_ENGINE_E31_PORTABLE_V1' || portable_sha256!==digest(body)) throw Error('E31_NODE_ENVELOPE_DIGEST');
 if(evidence.certificate_sha256!==digest(evidence.certificate) || evidence.task_sha256!==digest(evidence.typed_request)) throw Error('E31_NODE_CHILD_HASH');
 if(evidence.external_api_dependencies!==0 || evidence.new_axioms!==0)throw Error('E31_NODE_TRUST_ESCALATION');
 const p=spawnSync(process.env.E31_PYTHON||'python3',['-m','math_cipher.e31_client_cli','replay'],{input:JSON.stringify(evidence),encoding:'utf8',maxBuffer:1024*1024*6,timeout:45000});
 if(p.status!==0)throw Error('E31_NATIVE_PROOF_REJECTED:'+p.stderr.slice(0,160));
 const receipt=JSON.parse(p.stdout);
 if(receipt.disposition!=='PORTABLE_E31_INDEPENDENTLY_VERIFIED')throw Error('E31_NATIVE_NOT_CERTIFIED');
 console.log(JSON.stringify({client:'E31_NODE_OFFLINE',disposition:'CLIENT_EXCHANGED_INDEPENDENTLY_REPLAYED',portable_sha256,receipt}));
}catch(e){console.error(String(e));process.exitCode=2;}
