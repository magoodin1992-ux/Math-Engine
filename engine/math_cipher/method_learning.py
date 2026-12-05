"""G7 — proof-checked, source-parametric native mathematical tactic learning.

A learned method is a *verified recipe for attempting a proof*, never an
asserted theorem or axiom. The recipe is extracted from an independently
checked G6 derivation, abstracts the names of licensed source capabilities and
rational instantiations, and is independently replayed at EVERY use by the
unaltered Calculation and Logic kernels. No source-semantic acquisition or
unrestricted mathematical theorem synthesis is claimed.
"""
from __future__ import annotations
from copy import deepcopy
from pathlib import Path
import hashlib, json, sqlite3
from collections import Counter, defaultdict

from .core import envelope, ident
from .goal_synthesis import (execute as g6_execute, rewrite_derived_fact,
    valid_rational, source_select, SynthesisError, SynthesisIncomplete,
    MAX_INSTANCE_TERMS, SCHEMA as G6_SCHEMA)
from .family_capabilities import (commitment, canon, verify_certificate,
    compose as logic_compose, FamilyError)
from .planner import ce_step, claim_ce

SCHEMA = 'MATH_ENGINE_G7_MATHEMATICAL_METHOD_STORE_V1'
METHOD_SCHEMA = 'MATH_ENGINE_G7_NRH_PROOF_PROGRAM_V1'
RESULT_SCHEMA = 'MATH_ENGINE_G7_METHOD_RESULT_V1'
MAX_METHODS = 64
MAX_PROGRAM_STEPS = 128
MAX_PROGRAM_BYTES = 30_000

class MethodError(ValueError): pass
class NotApplicable(Exception): pass

def require(ok, message):
    if not ok: raise MethodError(message)

def _family_role(cid, catalog, seen):
    record=catalog['entries'][cid]
    families=record['verified_summary']['families']
    require(len(families)==1, 'G7_NON_SINGLE_FAMILY_SOURCE')
    f=families[0]
    index=seen[f];seen[f]+=1
    return f+'#'+str(index)

def _subpaths(obj, target, path=()):
    if obj==target: yield list(path)
    if type(obj) is dict and len(obj)==1:
        k=next(iter(obj))
        if k in ('and','imp','or') and type(obj[k]) is list:
            for i,item in enumerate(obj[k]):
                yield from _subpaths(item,target,(*path,k,i))

def _at(formula, path):
    item=formula
    for seg in path:
        if type(item) is dict and type(seg) is str and seg in item:item=item[seg]
        elif type(item) is list and type(seg) is int and not isinstance(seg,bool) and 0<=seg<len(item):item=item[seg]
        else:raise NotApplicable('G7_GUARD_PATH_NOT_APPLICABLE')
    return deepcopy(item)

def compile_program(task, result, catalog, kernels):
    """Compile the actually used proof DAG into a parameterized tactic."""
    require(result.get('disposition') in ('PROVEN_CLOSED','PROVEN_CONDITIONAL'),
            'G7_CANNOT_LEARN_UNPROVED_RESULT')
    cert=result['certificate']
    license=verify_certificate(cert,kernels)
    require(license['families']==result['actual_mathematical_families'],
            'G7_G6_CERTIFICATE_LICENSE_DIFFERENCE')
    steps=cert['steps'];byid={s['id']:s for s in steps}
    require(len(byid)==len(steps) and len(steps)<=MAX_PROGRAM_STEPS,'G7_SOURCE_STEPS')
    roles={};seen=defaultdict(int)
    for i,cid in enumerate(task['source_capability_ids']):roles[i]=_family_role(cid,catalog,seen)
    roots={s['id']:roles[int(s['parameters']['certificate'][7:])]
           for s in steps if s['rule'].startswith('CERT_') and
           s['parameters'].get('certificate','').startswith('source_')}
    require(len(roots)==len(cert['evidence']),'G7_SOURCED_ROOT_MISMATCH')
    instances=[valid_rational(token) for token in task['instances']]
    # Canonical DFS from conclusion makes irrelevant G6 search order and step
    # identifiers disappear, retaining the mathematical dependency order.
    ordered=[];visited=set();active=set()
    def walk(sid):
        require(sid in byid and sid not in active,'G7_CYCLIC_OR_MISSING_PROOF')
        if sid in visited:return
        active.add(sid)
        for dep in byid[sid]['deps']:walk(dep)
        active.remove(sid);visited.add(sid);ordered.append(sid)
    walk(cert['goal_step'])
    aliases={sid:'p'+str(i) for i,sid in enumerate(ordered)}
    program=[];prior=[]
    for sid in ordered:
        step=byid[sid];rule=step['rule'];form=step['formula']
        part={'id':aliases[sid],'rule':rule,'deps':[aliases[x] for x in step['deps']]}
        if rule.startswith('CERT_'):
            require(sid in roots,'G7_UNKNOWN_CERTIFICATE_ROOT')
            part['source_role']=roots[sid]
        elif rule=='FORALL_ELIM':
            found=[i for i,t in enumerate(instances) if step['parameters']=={'term':t}]
            require(bool(found),'G7_UNPARAMETERIZED_FORALL_ELIM')
            part['instance_slot']=found[0]
        elif rule=='ARITH':
            # A guard is *extracted from its certified source context*, not
            # lifted into an unconditional reusable arithmetic axiom.
            paths=[]
            for old in prior:
                supplier=byid[old]
                if supplier['rule'] not in ('FORALL_ELIM','IMP_ELIM','AND_LEFT','AND_RIGHT'):
                    continue
                for path in _subpaths(supplier['formula'],form):
                    paths.append((len(path),aliases[old],path))
            require(bool(paths),'G7_GUARD_WITHOUT_SOURCE_CONTEXT')
            # Prefer hypotheses of a checked implication over its conclusion.
            # This keeps guard origins aligned with the actual source conditions.
            _,source,path=min(paths,key=lambda x:(0 if x[2][:2]==['imp',0] else 1,
                                                      x[0],x[1],str(x[2])))
            part['guard_provider']=source;part['guard_path']=path
        elif rule=='EQ_TO_LE':
            part['reverse']=bool(step['parameters'].get('reverse',False))
        elif rule not in ('IMP_ELIM','AND_INTRO','AND_LEFT','AND_RIGHT',
                          'LE_ADD','LE_TRANS','EQ_SYM'):
            raise MethodError('G7_UNSUPPORTED_REUSABLE_RULE:'+rule)
        program.append(part);prior.append(sid)
    method={'schema':METHOD_SCHEMA,'N':'CERTIFIED_DERIVATION_RECIPE',
            'R':{'source_roles':sorted(set(roots.values())),
                 'instance_slots':len(instances)},
            'H':{'steps':program,'conclusion':aliases[cert['goal_step']]},
            'epistemic_status':'VERIFIED_TACTIC_NOT_A_UNIVERSAL_THEOREM'}
    require(len(canon(method).encode())<=MAX_PROGRAM_BYTES,'G7_PROGRAM_RESOURCE')
    # The generalized program must independently reconstruct its source proof;
    # knowing only the historical result is not sufficient.
    replay=execute_program(method,task,catalog,kernels)
    require(replay['disposition']==result['disposition'] and
            replay['goal']==cert['goal'] and
            replay['actual_mathematical_families']==result['actual_mathematical_families'] and
            len(replay['certificate']['steps'])==len(ordered) and
            all(byid[sid]['rule']==row['rule'] and
                byid[sid]['formula']==row['formula']
                for sid,row in zip(ordered,replay['certificate']['steps'])),
            'G7_PROGRAM_CANNOT_REPRODUCE_SOURCE_PROOF')
    return method

def _source_bindings(method, task, catalog, kernels):
    require(type(task) is dict and task.get('schema')==G6_SCHEMA,'G7_BAD_TASK_SCHEMA')
    require(set(task)=={'schema','task_id','source_capability_ids','instances',
              'mathematical_goal','logic_goal','external_h','budget','minimum_distinct_families'},
              'G7_TASK_FIELDS')
    ident(task['task_id']);envelope(task,max_nodes=7000,max_depth=65)
    b=task['budget']
    require(type(b) is dict and set(b)=={'max_steps','max_depth'} and
            type(b['max_steps']) is int and 8<=b['max_steps']<=128 and
            type(b['max_depth']) is int and 1<=b['max_depth']<=24,'G7_BUDGET')
    entries,context=source_select(catalog,task['source_capability_ids'],kernels)
    instances=[valid_rational(x) for x in task['instances']]
    require(len(instances)<=MAX_INSTANCE_TERMS and
            len({commitment(x) for x in instances})==len(instances),'G7_INSTANCE_LIMIT')
    roles={};seen=defaultdict(int)
    for cid,cert,license in entries:
        role=_family_role(cid,catalog,seen)
        roles[role]=(cid,cert,license)
    if sorted(roles)!=method['R']['source_roles'] or len(instances)!=method['R']['instance_slots']:
        raise NotApplicable('G7_METHOD_SOURCE_SIGNATURE_DIFFERENT')
    kernels.calc.formula_type(task['mathematical_goal'],context)
    return roles,context,instances

def execute_program(method,task,catalog,kernels):
    """Apply a proof program using NEW licensed sources and NEW input values.

    Every generated step, mathematical source witness, and the final logical
    deduction are independently replayed; a stored program is never trusted.
    """
    require(type(method) is dict and method.get('schema')==METHOD_SCHEMA,
            'G7_BAD_METHOD_SCHEMA')
    roles,context,instances=_source_bindings(method,task,catalog,kernels)
    program=method['H']['steps'];budget=task['budget']
    require(len(program)<=MAX_PROGRAM_STEPS,'G7_METHOD_LENGTH')
    if len(program)>budget['max_steps']:raise NotApplicable('G7_STEP_BUDGET')
    generated=[];formula={};depth={};evidence={};used_source_ids={}
    for index,part in enumerate(program):
        require(type(part) is dict and part['id']=='p'+str(index),'G7_METHOD_STEP_ORDER')
        rule=part['rule'];deps=part['deps']
        require(all(d in formula for d in deps),'G7_METHOD_DEPENDENCY_INVALID')
        stepdepth=1+max((depth[d] for d in deps),default=0)
        if stepdepth>budget['max_depth']:raise NotApplicable('G7_DEPTH_BUDGET')
        params={}
        if rule.startswith('CERT_'):
            role=part['source_role'];cid,cert,license=roles[role]
            src=cert['steps'][0]
            require(src['rule']==rule and not deps,'G7_SOURCE_RULE_CHANGED')
            evname='method_source_'+str(index)
            params=deepcopy(src['parameters']);params['certificate']=evname
            f=deepcopy(src['formula']);evidence[evname]=deepcopy(next(iter(cert['evidence'].values())))
            used_source_ids[part['id']]=cid
        elif rule=='FORALL_ELIM':
            require(len(deps)==1 and 'forall' in formula[deps[0]],'G7_FORALL_SOURCE')
            slot=part['instance_slot'];require(type(slot) is int and 0<=slot<len(instances),'G7_INSTANCE_SLOT')
            term=instances[slot];univ=formula[deps[0]]['forall']
            f=kernels.calc.substituted(univ['body'],univ['var'],term)
            params={'term':term}
        elif rule=='ARITH':
            require(not deps and part['guard_provider'] in formula,'G7_UNLICENSED_ARITH')
            f=_at(formula[part['guard_provider']],part['guard_path'])
            require(type(f) is dict and set(f) in ({'le'},{'eq'}),'G7_ARITH_NOT_GROUND_RELATION')
            a,b=f[next(iter(f))]
            try:x=kernels.calc.exact_value(a);y=kernels.calc.exact_value(b)
            except (TypeError,ValueError,KeyError,ZeroDivisionError) as e:
                raise NotApplicable('G7_GUARD_NOT_EXACT') from e
            if not (x<=y if 'le' in f else x==y):
                raise NotApplicable('G7_GUARD_FALSE')
            params={'formula':f}
        elif rule=='AND_INTRO':
            require(len(deps)==2,'G7_AND_INTRO_DEPS')
            f={'and':[formula[deps[0]],formula[deps[1]]]}
        elif rule in ('AND_LEFT','AND_RIGHT'):
            require(len(deps)==1 and 'and' in formula[deps[0]],'G7_AND_ELIM_DEPS')
            f=deepcopy(formula[deps[0]]['and'][0 if rule=='AND_LEFT' else 1])
        elif rule=='IMP_ELIM':
            require(len(deps)==2 and 'imp' in formula[deps[0]],'G7_IMP_DEPS')
            lhs,rhs=formula[deps[0]]['imp']
            require(lhs==formula[deps[1]],'G7_IMP_ANTECEDENT_MISMATCH')
            f=deepcopy(rhs)
        elif rule=='EQ_TO_LE':
            require(len(deps)==1 and 'eq' in formula[deps[0]],'G7_EQ_CONVERSION_DEPS')
            a,b=formula[deps[0]]['eq'];rev=part['reverse']
            params={'reverse':rev};f={'le':[b,a] if rev else [a,b]}
        elif rule=='EQ_SYM':
            require(len(deps)==1 and 'eq' in formula[deps[0]],'G7_EQ_SYM_DEPS')
            a,b=formula[deps[0]]['eq'];f={'eq':[b,a]}
        elif rule=='LE_ADD':
            require(len(deps)==2 and all('le' in formula[d] for d in deps),'G7_LE_ADD_DEPS')
            a,b=formula[deps[0]]['le'];c,d=formula[deps[1]]['le']
            f={'le':[{'add':[a,c]},{'add':[b,d]}]}
        elif rule=='LE_TRANS':
            require(len(deps)==2 and all('le' in formula[d] for d in deps),'G7_LE_TRANS_DEPS')
            a,b=formula[deps[0]]['le'];c,d=formula[deps[1]]['le']
            require(b==c,'G7_TRANSITIVITY_MIDDLE_MISMATCH')
            f={'le':[a,d]}
        else:raise MethodError('G7_UNSUPPORTED_REPLAY_RULE:'+rule)
        generated.append(ce_step(part['id'],rule,f,deps,params))
        formula[part['id']]=f;depth[part['id']]=stepdepth
    finish=method['H']['conclusion']
    if formula[finish]!=task['mathematical_goal']:
        raise NotApplicable('G7_LEARNED_PROOF_DOES_NOT_MATCH_NEW_GOAL')
    cert=claim_ce(context,generated)
    cert['goal_step']=finish;cert['goal']=deepcopy(task['mathematical_goal']);cert['evidence']=evidence
    cert['source_and_rules_binding']=kernels.calc.sha({'context':cert['context'],
            'evidence':cert['evidence'],'steps':cert['steps'],'goal_step':finish})
    qualified=verify_certificate(cert,kernels)
    minimum=task['minimum_distinct_families']
    require(type(minimum) is int and 2<=minimum<=4,'G7_FAMILY_THRESHOLD')
    if len(qualified['families'])<minimum:
        raise NotApplicable('G7_INSUFFICIENT_ACTUAL_SOURCE_SUPPORT')
    native=kernels.calc.replay(cert)
    require(native['verified'] and native['open_assumptions']==[],'G7_NATIVE_CE_REPLAY_FAILED')
    cap_id=qualified['id']
    logic_task={'schema':'MATH_ENGINE_G5_CROSS_FAMILY_TASK_V1','task_id':task['task_id'],
        'capability_ids':[cap_id],
        'goal':rewrite_derived_fact(task['logic_goal'],cap_id),
        'external_h':deepcopy(task['external_h']),'budget':deepcopy(budget),
        'minimum_distinct_families':minimum}
    logic=logic_compose(logic_task,{'entries':{cap_id:{'certificate':cert,
         'verified_summary':qualified}}},kernels)
    if logic['disposition'] not in ('PROVEN_CLOSED','PROVEN_CONDITIONAL'):
        raise NotApplicable('G7_LOGICAL_CONSEQUENCE_NOT_DERIVED')
    require(cap_id in logic['mathematical_capabilities_actually_used'],
            'G7_LOGIC_DID_NOT_ACTUALLY_USE_MATHEMATICAL_PROOF')
    return {'schema':RESULT_SCHEMA,'disposition':logic['disposition'],
            'no_mathematical_conclusion':False,'goal':deepcopy(task['mathematical_goal']),
            'actual_mathematical_families':qualified['families'],
            'source_certificates_used':sorted(used_source_ids.values()),
            'mathematical_native_steps_checked':native['checked_steps'],
            'logical_steps_checked':logic['native_logic_steps_checked'],
            'method_template_used':True,'fresh_CE_and_LC_replay':True,
            'unasserted_external_conditions':logic['unasserted_external_conditions'],
            'source_world_truth_claimed':False,'certificate':cert,'logic_result':logic}

class MethodStore:
    def __init__(self,path,pins_sha256,g6_baseline_sha256,*,create=False):
        self.path=Path(path);self.pins=pins_sha256;self.g6_pin=g6_baseline_sha256
        if create:
            self.path.parent.mkdir(parents=True,exist_ok=True)
            require(not self.path.exists(),'G7_STORE_ALREADY_EXISTS')
        else:require(self.path.is_file(),'G7_STORE_NOT_FOUND')
        self.db=sqlite3.connect(str(self.path),timeout=8,isolation_level=None)
        self.db.execute('PRAGMA busy_timeout=8000')
        self.db.execute('PRAGMA foreign_keys=ON')
        self.db.execute('PRAGMA journal_mode=DELETE')
        if create:
            self.db.executescript('''
            CREATE TABLE meta(key TEXT PRIMARY KEY,value TEXT NOT NULL);
            CREATE TABLE methods(method_id TEXT PRIMARY KEY,method_key TEXT UNIQUE NOT NULL,
             program TEXT NOT NULL,source_task TEXT NOT NULL,source_result TEXT NOT NULL);
            CREATE TABLE journal(seq INTEGER PRIMARY KEY AUTOINCREMENT,method_id TEXT NOT NULL
              REFERENCES methods(method_id),event TEXT NOT NULL,payload_sha256 TEXT NOT NULL,
              encounter TEXT NOT NULL,prev_hash TEXT NOT NULL,event_hash TEXT NOT NULL);
            ''')
            self.db.executemany('INSERT INTO meta VALUES(?,?)',[
                ('schema',SCHEMA),('pins_sha256',self.pins),('g6_baseline_sha256',self.g6_pin)])
        try:self.validate()
        except BaseException:self.db.close();raise

    def close(self):self.db.close()
    def __enter__(self):return self
    def __exit__(self,*_):self.close()
    def validate(self):
        require(self.db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','G7_DB_CORRUPTED')
        expected={'schema':SCHEMA,'pins_sha256':self.pins,'g6_baseline_sha256':self.g6_pin}
        require(dict(self.db.execute('SELECT key,value FROM meta'))==expected,'G7_STORE_PIN_MISMATCH')
        methods=list(self.db.execute('SELECT method_id,method_key,program,source_task,source_result FROM methods ORDER BY method_id'))
        require(len(methods)<=MAX_METHODS,'G7_METHOD_LIMIT')
        byid={x[0]:x for x in methods}
        for mid,key,p,t,r in methods:
            program=json.loads(p)
            require(mid=='method:'+key and commitment(program)==key and
                    program['schema']==METHOD_SCHEMA,'G7_METHOD_ID_OR_TEMPLATE_TAMPER')
            require(len(p.encode())<=MAX_PROGRAM_BYTES,'G7_STORED_PROGRAM_LARGE')
        journal=list(self.db.execute('SELECT seq,method_id,event,payload_sha256,encounter,prev_hash,event_hash FROM journal ORDER BY seq'))
        prev='0'*64;adds=Counter();dups=0
        for index,(seq,mid,kind,payload,encounter,old,evhash) in enumerate(journal,1):
            require(seq==index and mid in byid and old==prev,'G7_JOURNAL_ORDER')
            require(kind in ('ADMIT','DEDUP'),'G7_JOURNAL_EVENT_KIND')
            row=byid[mid]
            expected_payload=commitment({'method_id':mid,'method_key':row[1],
               'program':json.loads(row[2]),'source_task':json.loads(row[3]),
               'source_result':json.loads(row[4])})
            # ADMIT records bind the exact persistent method payload. DEDUP
            # records bind the same verified method identity, not a false new theorem.
            require(payload==expected_payload,'G7_JOURNAL_PAYLOAD_TAMPER')
            receipt=json.loads(encounter)
            require(type(receipt) is dict and set(receipt)=={'task','result_sha256'} and
                    type(receipt['result_sha256']) is str and len(receipt['result_sha256'])==64,
                    'G7_JOURNAL_ENCOUNTER_SHAPE')
            if kind=='ADMIT':
                require(receipt['task']==json.loads(row[3]) and
                        receipt['result_sha256']==commitment(json.loads(row[4])),
                        'G7_ADMISSION_ENCOUNTER_SOURCE_MISMATCH')
            require(evhash==commitment({'seq':seq,'method_id':mid,'event':kind,
                    'payload':payload,'encounter_sha256':commitment(receipt),
                    'prev':old}),'G7_JOURNAL_CHAIN_TAMPER')
            if kind=='ADMIT':adds[mid]+=1
            else:dups+=1
            prev=evhash
        require(len(adds)==len(methods) and all(c==1 for c in adds.values()),'G7_METHOD_ADMISSION_LEDGER_INCONSISTENT')
        return {'methods':len(methods),'journal_events':len(journal),
                'deduplicated_encounters':dups,'head_hash':prev}

    def verify_all(self,catalog,kernels):
        status=self.validate()
        checked={}
        for mid,p,t,r in self.db.execute('SELECT method_id,program,source_task,source_result FROM methods ORDER BY method_id'):
            task=json.loads(t);source=json.loads(r);program=json.loads(p)
            recomputed=g6_execute(task,catalog,kernels)
            require(source==recomputed,'G7_ORIGINAL_G6_CONSTRUCTION_CHANGED:'+mid)
            replay=execute_program(program,task,catalog,kernels)
            require(replay['disposition']==source['disposition'] and
                    replay['goal']==source['certificate']['goal'] and
                    replay['actual_mathematical_families']==source['actual_mathematical_families'] and
                    replay['unasserted_external_conditions']==source['unasserted_external_conditions'],
                    'G7_LEARNED_SOURCE_NO_LONGER_REPLAYABLE:'+mid)
            checked[mid]=program
        for mid,encounter in self.db.execute('SELECT method_id,encounter FROM journal WHERE event=? ORDER BY seq',('DEDUP',)):
            item=json.loads(encounter)
            encountered=g6_execute(item['task'],catalog,kernels)
            require(commitment(encountered)==item['result_sha256'],
                    'G7_DEDUP_ENCOUNTER_PROOF_CHANGED:'+mid)
            require(commitment(compile_program(item['task'],encountered,catalog,kernels))==
                    commitment(checked[mid]),'G7_DEDUP_ENCOUNTER_NOT_ACTUALLY_SAME_METHOD:'+mid)
        return status

    def admit(self,task,catalog,kernels,*,fail_before_commit=False):
        source=g6_execute(task,catalog,kernels)
        require(source.get('disposition') in ('PROVEN_CLOSED','PROVEN_CONDITIONAL'),
                'G7_SOURCE_HAS_NO_VERIFIED_PROOF')
        program=compile_program(task,source,catalog,kernels)
        key=commitment(program);mid='method:'+key
        self.db.execute('BEGIN IMMEDIATE')
        try:
            self.validate()
            row=self.db.execute('SELECT program,source_task,source_result FROM methods WHERE method_id=?',(mid,)).fetchone()
            if row:
                require(json.loads(row[0])==program,'G7_HASH_COLLISION_OR_TAMPER')
                disposition='DEDUPLICATED_VERIFIED_TACTIC';kind='DEDUP'
            else:
                require(self.db.execute('SELECT COUNT(*) FROM methods').fetchone()[0]<MAX_METHODS,'G7_METHOD_CAP')
                self.db.execute('INSERT INTO methods VALUES(?,?,?,?,?)',(mid,key,canon(program),canon(task),canon(source)))
                disposition='ADMITTED_REPLAYABLE_MATH_TACTIC';kind='ADMIT'
            tail=self.db.execute('SELECT seq,event_hash FROM journal ORDER BY seq DESC LIMIT 1').fetchone()
            seq=tail[0]+1 if tail else 1;prev=tail[1] if tail else '0'*64
            stored=self.db.execute('SELECT method_key,program,source_task,source_result FROM methods WHERE method_id=?',(mid,)).fetchone()
            payload=commitment({'method_id':mid,'method_key':stored[0],
                       'program':json.loads(stored[1]),'source_task':json.loads(stored[2]),
                       'source_result':json.loads(stored[3])})
            encounter={'task':deepcopy(task),'result_sha256':commitment(source)}
            event=commitment({'seq':seq,'method_id':mid,'event':kind,'payload':payload,
                              'encounter_sha256':commitment(encounter),'prev':prev})
            self.db.execute('INSERT INTO journal(seq,method_id,event,payload_sha256,encounter,prev_hash,event_hash) VALUES(?,?,?,?,?,?,?)',
                            (seq,mid,kind,payload,canon(encounter),prev,event))
            if fail_before_commit:raise RuntimeError('G7_INJECTED_TX_ABORT')
            self.db.execute('COMMIT')
        except BaseException:
            self.db.execute('ROLLBACK')
            raise
        return {'schema':RESULT_SCHEMA,'disposition':disposition,
                'method_id':mid,'epistemic_status':'CHECKED_REUSABLE_TACTIC_NOT_THEOREM',
                'store':self.validate()}

    def solve(self,task,catalog,kernels):
        # Do not trust a stored hash or status; replay the source at least once
        # per task and replay the fresh target separately under parent kernels.
        self.verify_all(catalog,kernels)
        for mid,p in self.db.execute('SELECT method_id,program FROM methods ORDER BY method_id'):
            try:
                answer=execute_program(json.loads(p),task,catalog,kernels)
            except NotApplicable:continue
            answer['method_id']=mid
            answer['method_learned_then_reused']=True
            return answer
        return {'schema':RESULT_SCHEMA,'disposition':'UNKNOWN_NO_REUSABLE_PROOF_PROGRAM_APPLIES',
                'no_mathematical_conclusion':True,'method_learned_then_reused':False}
