#!/usr/bin/env python3
"""G9 AI-agnostic, bounded Math Engine bridge.

JSON-RPC 2.0 over local HTTP or newline-delimited stdio; optional minimal
MCP tools façade over stdio. No mathematical claim is certified here: every
proof is produced/replayed by the pinned, unmodified native Math Engine CLI.
"""
from __future__ import annotations
import argparse, copy, hashlib, hmac, json, os, pathlib, secrets, signal, subprocess, sys, threading, time, uuid
from dataclasses import dataclass, field
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from concurrent.futures import ThreadPoolExecutor

ROOT=pathlib.Path(__file__).resolve().parent
SCHEMA='MATH_ENGINE_G9_CALL_V1'
RESULT='MATH_ENGINE_G9_RESULT_V1'
MAX_INPUT=300_000
MAX_OUTPUT=2_000_000
MAX_JOBS=16
MAX_CALLS=2
MAX_WALL=18
METHODS=('math.health','math.capabilities','math.submit','math.verify','math.methods',
         'math.learn_method','math.install_theory','math.start','math.poll','math.cancel')

def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def object_pairs_no_duplicates(pairs):
    d={}
    for k,v in pairs:
        if k in d:raise ValueError('DUPLICATE_JSON_KEY')
        d[k]=v
    return d

def strict_loads(data):
    def no_constant(v):raise ValueError('NONFINITE_JSON_NUMBER')
    if len(data.encode('utf-8') if isinstance(data,str) else data)>MAX_INPUT:raise ValueError('REQUEST_TOO_LARGE')
    return json.loads(data,object_pairs_hook=object_pairs_no_duplicates,parse_constant=no_constant)

def require(x,keys,label):
    if type(x) is not dict or set(x)!=set(keys):raise ValueError('BAD_'+label+'_FIELDS')

class RPCError(Exception):
    def __init__(self,code,message):super().__init__(message);self.code=code

@dataclass
class Job:
    handle:str
    state:str='QUEUED'
    created:float=field(default_factory=time.monotonic)
    result:object=None
    process:subprocess.Popen|None=None
    cancelled:bool=False

class Engine:
    def __init__(self,parents,allow_writes=False,state_dir=None,max_wall=MAX_WALL):
        self.parents=pathlib.Path(parents).resolve()
        self.max_wall=max(1,min(int(max_wall),MAX_WALL))
        self.allow_writes=allow_writes
        self.state_dir=pathlib.Path(state_dir).resolve() if state_dir else None
        if not self.parents.is_dir():raise ValueError('PINNED_PARENTS_DIRECTORY_REQUIRED')
        # Verify pins at the outset; later CLI calls also verify through ParentKernels.
        pins=json.loads((ROOT/'SOURCE_PINS.json').read_text())['sources']
        for name,entry in pins.items():
            path=self.parents/entry['archive_filename']
            if not path.is_file():raise ValueError('PARENT_MISSING:'+entry['archive_filename'])
            h=hashlib.sha256()
            with path.open('rb') as f:
                for chunk in iter(lambda:f.read(1<<20),b''):h.update(chunk)
            if h.hexdigest()!=entry['archive_sha256']:
                raise ValueError('PARENT_SOURCE_PIN_MISMATCH:'+name)
        if allow_writes:
            if not self.state_dir or self.state_dir==ROOT or ROOT in self.state_dir.parents:
                raise ValueError('WRITE_STATE_MUST_BE_EXTERNAL_TO_SEALED_CHECKPOINT')
            self.state_dir.mkdir(parents=True,exist_ok=True)
            for file in ('MATH_ENGINE_LEARNING.sqlite','MATH_ENGINE_METHODS.sqlite',
                         'MATH_ENGINE_THEORY_CATALOG.json','MATH_ENGINE_FAMILY_CATALOG.json',
                         'MATH_ENGINE_E04_TACTICS.sqlite'):
                dest=self.state_dir/file
                if not dest.exists():dest.write_bytes((ROOT/'knowledge'/file).read_bytes())
        self.pool=ThreadPoolExecutor(max_workers=MAX_CALLS,thread_name_prefix='math_engine_g9')
        self.slots=threading.BoundedSemaphore(MAX_CALLS)
        self.lock=threading.RLock()
        self.state_gate=threading.RLock()
        self.jobs={}

    def _command(self,method,p):
        # Field validation, explicit allowlist: client never selects executable,
        # filesystem paths, parent archives or trusted certificate semantics.
        if method=='math.submit':
            require(p,('schema','kind','task'),'SUBMIT')
            kind=p['kind']
            if kind=='e04_apply':
                require(p['task'],('method_id','task'),'E04_APPLY')
                return 'frontier',{'schema':'MATH_ENGINE_E04_REQUEST_V1','action':'apply',**p['task']},False
            if kind=='e04_methods':
                require(p['task'],(),'E04_METHODS')
                return 'frontier',{'schema':'MATH_ENGINE_E04_REQUEST_V1','action':'methods'},False
            if kind=='e04':return 'frontier',{'schema':'MATH_ENGINE_E04_REQUEST_V1','action':'submit','task':p['task']},False
            if kind=='e04_model':return 'frontier',{'schema':'MATH_ENGINE_E04_REQUEST_V1','action':'countermodel','task':p['task']},False
            if kind=='e03_match':return 'generalize',{'schema':'MATH_ENGINE_E03_REQUEST_V1','action':'match','task':p['task']},False
            if kind=='e03':return 'generalize',{'schema':'MATH_ENGINE_E03_REQUEST_V1','action':'submit','task':p['task']},False
            if kind=='e02':return 'foundations',{'schema':'MATH_ENGINE_E02_REQUEST_V1','action':'submit','task':p['task']},False
            if kind=='e01':return 'reason',{'schema':'MATH_ENGINE_E01_REASONING_V1','action':'submit','task':p['task']},False
            if kind=='broad':return 'broad',{'schema':'MATH_ENGINE_G8_REQUEST_V1','action':'submit','task':p['task']},False
            if kind=='synthesize':return 'synthesize',{'schema':'MATH_ENGINE_G6_REQUEST_V1','task':p['task']},False
            if kind=='method':return 'method',{'schema':'MATH_ENGINE_G7_REQUEST_V1','action':'solve','task':p['task']},False
            if kind=='family':return 'family',{'schema':'MATH_ENGINE_G5_REQUEST_V1','action':'submit','task':p['task']},False
            if kind=='legacy':return 'task',p['task'],False
            if kind=='theory':
                require(p['task'],('pack_id','goal'),'THEORY_QUERY')
                return 'theory',{'schema':'MATH_ENGINE_THEORY_REQUEST_G4_V1','action':'submit',
                                 'pack_id':p['task']['pack_id'],'goal':p['task']['goal']},False
            raise RPCError(-32602,'UNSUPPORTED_MATHEMATICAL_TASK_KIND')
        if method=='math.verify':
            require(p,('schema','proof'),'VERIFY')
            if type(p['proof']) is dict and p['proof'].get('schema')=='MATH_ENGINE_E04_COUNTERMODEL_V1':
                return 'frontier',{'schema':'MATH_ENGINE_E04_REQUEST_V1','action':'replay_countermodel','certificate':p['proof']},False
            if type(p['proof']) is dict and p['proof'].get('schema')=='MATH_ENGINE_E04_NATIVE_PROOF_V1':
                return 'frontier',{'schema':'MATH_ENGINE_E04_REQUEST_V1','action':'replay','proof':p['proof']},False
            if type(p['proof']) is dict and p['proof'].get('schema')=='MATH_ENGINE_E03_PROOF_V1':
                return 'generalize',{'schema':'MATH_ENGINE_E03_REQUEST_V1','action':'replay','proof':p['proof']},False
            if type(p['proof']) is dict and p['proof'].get('schema')=='MATH_ENGINE_E02_PROOF_V1':
                return 'foundations',{'schema':'MATH_ENGINE_E02_REQUEST_V1','action':'replay','proof':p['proof']},False
            if type(p['proof']) is dict and set(p['proof'])=={'pack_id','pack_sha256','claim'}:
                return 'reason',{'schema':'MATH_ENGINE_E01_REASONING_V1','action':'replay','proof':p['proof']},False
            return 'broad',{'schema':'MATH_ENGINE_G8_REQUEST_V1','action':'replay','proof':p['proof']},False
        if method=='math.capabilities':
            require(p,('schema',),'CAPABILITIES')
            return 'broad',{'schema':'MATH_ENGINE_G8_REQUEST_V1','action':'inspect'},False
        if method=='math.methods':
            require(p,('schema',),'METHODS')
            return 'method',{'schema':'MATH_ENGINE_G7_REQUEST_V1','action':'inspect'},False
        if method=='math.learn_method':
            require(p,('schema','task'),'LEARN_METHOD')
            if type(p['task']) is dict and p['task'].get('kind')=='e04':
                require(p['task'],('kind','proof'),'E04_LEARN')
                return 'frontier',{'schema':'MATH_ENGINE_E04_REQUEST_V1','action':'learn','proof':p['task']['proof']},True
            return 'method',{'schema':'MATH_ENGINE_G7_REQUEST_V1','action':'learn','task':p['task']},True
        if method=='math.install_theory':
            require(p,('schema','pack'),'INSTALL_THEORY')
            return 'theory',{'schema':'MATH_ENGINE_THEORY_REQUEST_G4_V1','action':'install','pack':p['pack']},True
        raise RPCError(-32601,'METHOD_NOT_FOUND')

    def _invoke(self,method,params,job=None):
        command,body,writes=self._command(method,params)
        if writes and not self.allow_writes:raise RPCError(-32003,'READ_ONLY_GATEWAY; EXPLICIT_STATE_REQUIRED')
        args=[sys.executable,str(ROOT/'math_engine_cli.py'),command,'--parents-dir',str(self.parents)]
        if writes:
            args+=['--e04-store',str(self.state_dir/'MATH_ENGINE_E04_TACTICS.sqlite'),
                   '--store',str(self.state_dir/'MATH_ENGINE_LEARNING.sqlite'),
                   '--method-store',str(self.state_dir/'MATH_ENGINE_METHODS.sqlite'),
                   '--catalog',str(self.state_dir/'MATH_ENGINE_THEORY_CATALOG.json'),
                   '--family-catalog',str(self.state_dir/'MATH_ENGINE_FAMILY_CATALOG.json')]
        else:
            args+=['--no-learn']
            if self.allow_writes:
                args+=['--e04-store',str(self.state_dir/'MATH_ENGINE_E04_TACTICS.sqlite'),
                   '--store',str(self.state_dir/'MATH_ENGINE_LEARNING.sqlite'),
                       '--method-store',str(self.state_dir/'MATH_ENGINE_METHODS.sqlite'),
                       '--catalog',str(self.state_dir/'MATH_ENGINE_THEORY_CATALOG.json'),
                       '--family-catalog',str(self.state_dir/'MATH_ENGINE_FAMILY_CATALOG.json')]
        env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1'}
        def limits():
            try:
                import resource
                resource.setrlimit(resource.RLIMIT_CPU,(max(2,int(self.max_wall)),max(3,int(self.max_wall)+2)))
                resource.setrlimit(resource.RLIMIT_NOFILE,(64,64))
                resource.setrlimit(resource.RLIMIT_AS,(2_000_000_000,2_000_000_000))
            except (ImportError,ValueError,OSError):pass
        if not self.slots.acquire(blocking=False):raise RPCError(-32002,'RESOURCE_INCOMPLETE:ALL_WORKER_SLOTS_BUSY')
        # In writable mode, serialize all catalog readers/writers. Immutable
        # parent kernels remain available independently, never mutated.
        if self.allow_writes:self.state_gate.acquire()
        try:
            proc=subprocess.Popen(args,cwd=str(ROOT),stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                text=True,env=env,start_new_session=True,preexec_fn=limits if os.name=='posix' else None)
            if job is not None:
                with self.lock:
                    if job.cancelled:
                        proc.kill();raise RPCError(-32005,'CANCELLED')
                    job.process=proc;job.state='RUNNING'
            try:out,err=proc.communicate(canon(body),timeout=self.max_wall)
            except subprocess.TimeoutExpired:
                if os.name=='posix':os.killpg(proc.pid,signal.SIGKILL)
                else:proc.kill()
                proc.communicate();raise RPCError(-32001,'RESOURCE_INCOMPLETE:WALL_BUDGET_EXHAUSTED')
            if job is not None and job.cancelled:raise RPCError(-32005,'CANCELLED')
            if len(out.encode())>MAX_OUTPUT:raise RPCError(-32001,'RESOURCE_INCOMPLETE:OUTPUT_BUDGET_EXHAUSTED')
            if proc.returncode!=0:
                if proc.returncode in (-signal.SIGKILL,-signal.SIGXCPU):
                    raise RPCError(-32001,'RESOURCE_INCOMPLETE:WORKER_KILLED_BY_RESOURCE_BOUND')
                raise RPCError(-32004,'ENGINE_REJECTED:'+err[-200:]+out[-350:])
            try:result=strict_loads(out)
            except ValueError:raise RPCError(-32004,'ENGINE_INVALID_RESPONSE')
            # Never manufacture proof or theorem status in the transport.
            return {'schema':RESULT,'kernel_output':result,
                    'epistemic_authority':'PINNED_NATIVE_KERNELS_ONLY',
                    'gateway_asserts_no_mathematical_theorems':True}
        finally:
            if self.allow_writes:self.state_gate.release()
            self.slots.release()
            if job is not None:
                with self.lock:job.process=None

    def dispatch(self,method,params):
        if type(params) is not dict or params.get('schema')!=SCHEMA:
            raise RPCError(-32602,'G9_VERSIONED_REQUEST_SCHEMA_REQUIRED')
        if method=='math.health':
            require(params,('schema',),'HEALTH')
            return {'schema':RESULT,'ready':True,'protocol':'JSON_RPC_2_0','mathematical_scope':'G8_SCOPED_PLUS_E01_E02_E03_PLUS_E04_BOUNDED_FRONTIER',
                    'generalized_F_star':'OPEN'}
        if method=='math.start':
            require(params,('schema','operation','request'),'START')
            if params['operation'] not in ('math.submit','math.verify'):
                raise RPCError(-32602,'UNSUPPORTED_ASYNC_OPERATION')
            if type(params['request']) is not dict or params['request'].get('schema')!=SCHEMA:
                raise RPCError(-32602,'MISSING_ASYNC_REQUEST_SCHEMA')
            with self.lock:
                if len(self.jobs)>=MAX_JOBS:
                    # Bounded history and active handles.
                    for key,obj in list(self.jobs.items()):
                        if obj.state in ('DONE','FAILED','CANCELLED') and time.monotonic()-obj.created>30:
                            del self.jobs[key]
                    if len(self.jobs)>=MAX_JOBS:raise RPCError(-32002,'RESOURCE_INCOMPLETE:JOB_CAPACITY')
                handle=uuid.uuid4().hex;job=Job(handle);self.jobs[handle]=job
            def run():
                with self.lock:
                    if job.cancelled:return
                    job.state='RUNNING'
                try:
                    output=self._invoke(params['operation'],params['request'],job)
                    with self.lock:
                        if not job.cancelled:job.result=output;job.state='DONE'
                except RPCError as ex:
                    with self.lock:
                        if not job.cancelled:job.state='FAILED';job.result={'code':ex.code,'message':str(ex)}
                except Exception:
                    with self.lock:
                        if not job.cancelled:job.state='FAILED';job.result={'code':-32603,'message':'INTERNAL_FAIL_CLOSED'}
            self.pool.submit(run)
            return {'schema':RESULT,'job_handle':handle,'state':'ACCEPTED','mathematical_claim':False}
        if method in ('math.poll','math.cancel'):
            require(params,('schema','job_handle'),'JOB')
            with self.lock:
                job=self.jobs.get(params['job_handle'])
                if not job:raise RPCError(-32602,'UNKNOWN_JOB_HANDLE')
                if method=='math.cancel' and job.state not in ('DONE','FAILED','CANCELLED'):
                    job.cancelled=True;job.state='CANCELLED'
                    proc=job.process
                    if proc and proc.poll() is None:
                        try:
                            if os.name=='posix':os.killpg(proc.pid,signal.SIGKILL)
                            else:proc.kill()
                        except ProcessLookupError:pass
                return {'schema':RESULT,'job_handle':job.handle,'state':job.state,
                        'output':copy.deepcopy(job.result) if job.state in ('DONE','FAILED') else None,
                        'mathematical_claim':False}
        if method not in METHODS:raise RPCError(-32601,'METHOD_NOT_FOUND')
        output=self._invoke(method,params)
        if method=='math.capabilities':
            output['additional_scoped_capabilities']={
                'e04_bounded_frontier':{'kinds':['e04','e04_model','e04_apply','e04_methods'],
                    'operations':['finite_many_sorted_countermodel_witness',
                    'bounded_horn_clause_saturation_native_proof_replay',
                    'transactional_proof_tactic_transfer'],
                    'exhaustive_FOL_claimed':False,'new_trusted_axioms':0},
                'e03_structural_generalization':{'kind':'e03','operations':['typed_first_order_pattern_matching',
                    'equality_congruence_and_transitivity','finite_successor_instance_chaining',
                    'checked_quantifier_witnesses'],'unbounded_induction':False,
                    'two_independent_proof_replays':True,'inference_axioms_added':0},
                'e01_theory_reasoning':{'kind':'e01','logic_systems':['INTUITIONISTIC_FIRST_ORDER','CLASSICAL_FIRST_ORDER'],
                    'operations':['typed_first_order_construct','two_checker_proof_replay'],
                    'caller_premises':'EXPLICITLY_CONDITIONAL','partial_functions':'REJECT_UNLICENSED',
                    'generalized_mathematics_F_star':'OPEN'},
                'e02_bounded_foundations':{'kind':'e02','operations':['bounded_dependent_vector_construction',
                    'native_checked_classical_and_intuitionistic_policy','finite_typed_sets',
                    'free_equality_monoids_groups','guarded_exact_partial_functions'],
                    'scope':'BOUNDED_FORMAL_FRAGMENTS','world_assumptions_automatically_proven':False}}
        return output

    def rpc(self,obj):
        identifier=obj.get('id') if type(obj) is dict else None
        try:
            if type(obj) is not dict or set(obj)-{'jsonrpc','id','method','params'}:
                raise RPCError(-32600,'INVALID_JSON_RPC_OBJECT')
            if obj.get('jsonrpc')!='2.0' or not (type(obj.get('id')) in (str,int) and type(obj.get('id')) is not bool):
                raise RPCError(-32600,'INVALID_JSON_RPC_ID_OR_VERSION')
            if type(obj.get('method')) is not str:raise RPCError(-32600,'INVALID_METHOD')
            result=self.dispatch(obj['method'],obj.get('params',{}))
            return {'jsonrpc':'2.0','id':identifier,'result':result}
        except RPCError as ex:
            return {'jsonrpc':'2.0','id':identifier,'error':{'code':ex.code,'message':str(ex)}}
        except (ValueError,TypeError,KeyError) as ex:
            return {'jsonrpc':'2.0','id':identifier,'error':{'code':-32602,'message':str(ex)}}
        except Exception:
            return {'jsonrpc':'2.0','id':identifier,'error':{'code':-32603,'message':'INTERNAL_FAIL_CLOSED'}}

def openapi():
    return {'openapi':'3.1.0','info':{'title':'Math Engine G9 JSON-RPC Gateway','version':'1.0.0',
            'description':'Typed requests; independent parent-kernel replay; G8 plus E01 FOL and E02 bounded typed foundations.'},
            'servers':[{'url':'http://127.0.0.1'}],
            'paths':{'/v1/rpc':{'post':{'operationId':'mathEngineRPC','summary':'JSON-RPC 2.0 mathematical calls',
                'security':[{'BearerToken':[]}],
                'requestBody':{'required':True,'content':{'application/json':{'schema':{'type':'object',
                    'required':['jsonrpc','id','method','params'],'properties':{'jsonrpc':{'const':'2.0'},
                    'id':{'oneOf':[{'type':'integer'},{'type':'string'}]},
                    'method':{'type':'string','enum':list(METHODS)},'params':{'type':'object'}}}}}},
                'responses':{'200':{'description':'JSON-RPC result or fail-closed error'}}}}},
            'components':{'securitySchemes':{'BearerToken':{'type':'http','scheme':'bearer'}}}}

def mcp_tools():
    common={'type':'object','required':['schema'],'properties':{'schema':{'type':'string','const':SCHEMA}},
            'additionalProperties':False}
    tools=[]
    for name,desc,props,required in [
        ('math_capabilities','Discover verified mathematical domains and source types',{},[]),
        ('math_methods','Inspect independently replayed learned proof methods',{},[]),
        ('math_submit','Submit typed mathematical goal for native proof construction',{'kind':{'enum':['broad','synthesize','method','family','legacy','theory','e01','e02','e03','e03_match','e04','e04_model','e04_apply','e04_methods']},'task':{'type':'object'}},['kind','task']),
        ('math_verify','Independently replay a complete Math Engine G8 proof',{'proof':{'type':'object'}},['proof'])]:
        schema=copy.deepcopy(common);schema['properties'].update(props);schema['required']+=required
        tools.append({'name':name,'description':desc,'inputSchema':schema})
    return tools

def mcp_message(engine,obj,modern=False):
    if type(obj) is not dict:return {'jsonrpc':'2.0','id':None,'error':{'code':-32600,'message':'INVALID_REQUEST'}}
    ident=obj.get('id');method=obj.get('method')
    if method=='notifications/initialized':return None
    if method=='initialize':
        return {'jsonrpc':'2.0','id':ident,'result':{'protocolVersion':'2025-11-25',
            'capabilities':{'tools':{'listChanged':False}},'serverInfo':{'name':'math-engine','version':'G9'}}}
    if method=='server/discover':
        return {'jsonrpc':'2.0','id':ident,'result':{'resultType':'complete',
            'supportedVersions':['2026-07-28'], 'protocolVersion':'2026-07-28',
            'capabilities':{'tools':{'listChanged':False}},
            '_meta':{'io.modelcontextprotocol/serverInfo':{'name':'math-engine','version':'G9'}},
            'instructions':'Typed, proof-qualified mathematics. Only kernel replay establishes a theorem.',
            'cacheScope':'public','ttlMs':3600000}}
    if method=='ping':return {'jsonrpc':'2.0','id':ident,'result':{}}
    if method=='tools/list':return {'jsonrpc':'2.0','id':ident,'result':{'resultType':'complete','tools':mcp_tools()}}
    if method=='tools/call':
        params=obj.get('params',{})
        if type(params) is not dict:return {'jsonrpc':'2.0','id':ident,'error':{'code':-32602,'message':'BAD_TOOL_PARAMS'}}
        name=params.get('name');args=params.get('arguments',{})
        mapping={'math_submit':'math.submit','math_verify':'math.verify','math_capabilities':'math.capabilities','math_methods':'math.methods'}
        if name not in mapping:return {'jsonrpc':'2.0','id':ident,'error':{'code':-32601,'message':'UNKNOWN_TOOL'}}
        resp=engine.rpc({'jsonrpc':'2.0','id':ident,'method':mapping[name],'params':args})
        if 'error' in resp:
            content={'error':resp['error'],'mathematical_claim':False}
            return {'jsonrpc':'2.0','id':ident,'result':{'resultType':'complete','content':[{'type':'text','text':canon(content)}],
                'structuredContent':content,'isError':True}}
        result=resp['result']
        return {'jsonrpc':'2.0','id':ident,'result':{'resultType':'complete','content':[{'type':'text','text':canon(result)}],
            'structuredContent':result,'isError':False}}
    return {'jsonrpc':'2.0','id':ident,'error':{'code':-32601,'message':'UNKNOWN_MCP_METHOD'}}

def serve_stdio(engine,mcp=False):
    # Bound memory even for a client sending one unterminated giant line.
    while True:
        raw=sys.stdin.buffer.readline(MAX_INPUT+1)
        if not raw:break
        if len(raw)>MAX_INPUT:
            if not raw.endswith(b'\n'):
                while True:
                    fragment=sys.stdin.buffer.readline(MAX_INPUT+1)
                    if not fragment or fragment.endswith(b'\n'):break
            answer={'jsonrpc':'2.0','id':None,'error':{'code':-32600,'message':'REQUEST_TOO_LARGE'}}
        else:
            try:
                obj=strict_loads(raw.decode('utf-8'))
                answer=mcp_message(engine,obj) if mcp else engine.rpc(obj)
            except Exception:
                answer={'jsonrpc':'2.0','id':None,'error':{'code':-32700,'message':'PARSE_ERROR'}}
        if answer is not None:sys.stdout.write(canon(answer)+'\n');sys.stdout.flush()

def serve_http(engine,host,port,token):
    if host not in ('127.0.0.1','localhost','::1'):
        raise ValueError('NON_LOOPBACK_BIND_REJECTED; DEPLOY_THROUGH_AUTHENTICATED_PROXY')
    class Handler(BaseHTTPRequestHandler):
        def log_message(self,*args):pass
        def _allowed_origin_host(self):
            port=self.server.server_port
            allowed_hosts={f'127.0.0.1:{port}',f'localhost:{port}',f'[::1]:{port}'}
            host=self.headers.get('Host','')
            origin=self.headers.get('Origin')
            allowed_origins={f'http://{name}' for name in allowed_hosts}
            return host in allowed_hosts and (origin is None or origin in allowed_origins)
        def _authorized(self):
            supplied=self.headers.get('Authorization','')
            return bool(token) and hmac.compare_digest(supplied,'Bearer '+token)
        def _reply(self,status,obj):
            body=canon(obj).encode();self.send_response(status)
            self.send_header('Content-Type','application/json');self.send_header('Cache-Control','no-store')
            self.send_header('X-Content-Type-Options','nosniff');self.send_header('Content-Length',str(len(body)))
            self.end_headers();self.wfile.write(body)
        def do_GET(self):
            if not self._allowed_origin_host():return self._reply(403,{'error':'HOST_OR_ORIGIN_REJECTED'})
            if not self._authorized():return self._reply(401,{'error':'UNAUTHORIZED'})
            if self.path=='/health':return self._reply(200,{'ready':True,'scope':'G8','F_star':'OPEN'})
            if self.path=='/v1/openapi.json':return self._reply(200,openapi())
            return self._reply(404,{'error':'NOT_FOUND'})
        def do_POST(self):
            if not self._allowed_origin_host():return self._reply(403,{'error':'HOST_OR_ORIGIN_REJECTED'})
            if not self._authorized():return self._reply(401,{'error':'UNAUTHORIZED'})
            if self.path!='/v1/rpc':return self._reply(404,{'error':'NOT_FOUND'})
            if self.headers.get('Content-Type','').split(';')[0].strip()!='application/json':
                return self._reply(415,{'error':'JSON_REQUIRED'})
            try:n=int(self.headers.get('Content-Length','-1'))
            except ValueError:n=-1
            if not 0<n<=MAX_INPUT:return self._reply(413,{'error':'INVALID_OR_OVERSIZED_LENGTH'})
            try:request=strict_loads(self.rfile.read(n).decode('utf-8'))
            except Exception:return self._reply(400,{'jsonrpc':'2.0','id':None,'error':{'code':-32700,'message':'PARSE_ERROR'}})
            return self._reply(200,engine.rpc(request))
    server=ThreadingHTTPServer((host,port),Handler)
    print(canon({'event':'LISTENING','host':host,'port':server.server_port,'transport':'G9_JSON_RPC_HTTP'}),file=sys.stderr,flush=True)
    try:server.serve_forever(poll_interval=.1)
    finally:server.server_close()

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--parents-dir')
    a.add_argument('--transport',choices=('http','stdio','mcp-stdio','native-mcp-stdio'),default='stdio')
    a.add_argument('--host',default='127.0.0.1');a.add_argument('--port',type=int,default=0)
    a.add_argument('--token-env',default='MATH_ENGINE_API_TOKEN');a.add_argument('--max-wall',type=int,default=MAX_WALL)
    a.add_argument('--allow-writes',action='store_true');a.add_argument('--state-dir')
    opts=a.parse_args()
    if opts.transport=='native-mcp-stdio':
        # ME-F01: the compact, direct-native public interface. No G9 18s clamp,
        # parent ZIPs, subprocess pool, background jobs, or mutation gateway.
        from math_goal_tool import serve as serve_native
        return serve_native()
    if not opts.parents_dir:
        a.error('--parents-dir is required only for legacy G9 transports')
    token=os.environ.get(opts.token_env)
    if opts.transport=='http' and not token:raise SystemExit('HTTP_BEARER_TOKEN_REQUIRED')
    engine=Engine(opts.parents_dir,opts.allow_writes,opts.state_dir,opts.max_wall)
    if opts.transport=='http':serve_http(engine,opts.host,opts.port,token)
    else:serve_stdio(engine,mcp=opts.transport=='mcp-stdio')
if __name__=='__main__':main()
