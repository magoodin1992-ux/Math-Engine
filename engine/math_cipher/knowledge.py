"""G3: transactional, content-addressed Math Engine-only N/R/H proof recipes.

A recipe is a *candidate strategy*, not an assertion of a theorem or axiom.
It is learned only from a parent-checked mixed proof. Its original source proof
is replayed on recovery and every fresh instantiation is independently checked
before any statement becomes CERTIFIED. Stores no changes in parent databases.
"""
from __future__ import annotations
from copy import deepcopy
import json,hashlib,sqlite3,pathlib
from .composition import digest, canon, replay_dag
from .support import actual_support

STORE_SCHEMA='MATH_ENGINE_G3_PROOF_RECIPE_STORE_V1'
MAX_METHODS=256
class KnowledgeError(ValueError): pass

def require(v,r):
    if not v:raise KnowledgeError(r)

def _pred_walk(f,transform):
    if type(f) is not list or not f:raise KnowledgeError('BAD_METHOD_FORMULA')
    if f[0]=='pred':
        require(len(f)==3 and type(f[1]) is str and f[2]==[], 'METHOD_ONLY_NULLARY_PREDICATES')
        return ['pred',transform(f[1]),[]]
    if f[0] in ('top','bot'):
        require(len(f)==1,'BAD_METHOD_CONSTANT');return deepcopy(f)
    require(f[0] in ('and','or','imp') and len(f)==3,'METHOD_CONNECTIVE_OUT_OF_SCOPE')
    return [f[0],_pred_walk(f[1],transform),_pred_walk(f[2],transform)]

def _roots(claim,bindings):
    roots=claim['premises']
    require(set(roots)==set(bindings),'METHOD_PREMISE_BINDING_MISMATCH')
    return sorted(roots,key=lambda k:(0 if bindings[k]['kind']=='UPSTREAM' else 1,k))

def canonical_recipe(node):
    claim=node['claim'];bindings=node['bindings']
    order=_roots(claim,bindings)
    identities={}
    def rename(name):
        if name not in identities:identities[name]='P'+str(len(identities))
        return identities[name]
    normalized_roots=[]
    for old in order:
        normalized_roots.append({'role':bindings[old]['kind'],
                                 'formula':_pred_walk(claim['premises'][old],rename)})
    goal=_pred_walk(claim['goal'],rename)
    steps=[];stepmap={x['id']:'s'+str(i) for i,x in enumerate(claim['steps'])}
    rootmap={x:'r'+str(i) for i,x in enumerate(order)}
    for s in claim['steps']:
        row={'id':stepmap[s['id']],'rule':s['rule'],
             'deps':[stepmap[d] for d in s['deps']],
             'formula':_pred_walk(s['formula'],rename)}
        if 'premise_id' in s:row['premise_id']=rootmap[s['premise_id']]
        if 'assumption_id' in s:row['assumption_id']=stepmap[s['assumption_id']]
        steps.append(row)
    return {'schema':'MATH_ENGINE_NRH_LOGIC_METHOD_V1','N':'PROOF_RECIPE','R':normalized_roots,
            'H':{'proof_steps':steps,'goal':goal,'conclusion_id':stepmap[claim['conclusion_id']]},
            'logic_system':claim['logic']}

def _unify(expected,actual,mapping,reverse):
    if type(expected) is not list or type(actual) is not list or not expected or not actual:return False
    if expected[0]!=actual[0]:return False
    if expected[0]=='pred':
        if len(expected)!=3 or len(actual)!=3 or expected[2]!=[] or actual[2]!=[]:return False
        a,b=expected[1],actual[1]
        if a in mapping:return mapping[a]==b
        if b in reverse:return False
        mapping[a]=b;reverse[b]=a;return True
    if expected[0] in ('top','bot'):return expected==actual
    if expected[0] not in ('and','or','imp') or len(expected)!=3 or len(actual)!=3:return False
    return _unify(expected[1],actual[1],mapping,reverse) and _unify(expected[2],actual[2],mapping,reverse)

def instantiate(original,new_roots,new_goal,new_bindings):
    claim=original['claim'];old_bind=original['bindings']
    past=_roots(claim,old_bind);future=_roots({'premises':new_roots},new_bindings)
    if len(past)!=len(future):return None
    mapping={};reverse={};rootmap={}
    for x,y in zip(past,future):
        if old_bind[x]['kind']!=new_bindings[y]['kind']:return None
        if not _unify(claim['premises'][x],new_roots[y],mapping,reverse):return None
        rootmap[x]=y
    if not _unify(claim['goal'],new_goal,mapping,reverse):return None
    def transplant(f):
        return _pred_walk(f,lambda name:mapping[name])
    steps=[]
    for step in claim['steps']:
        try:
            s=deepcopy(step);s['formula']=transplant(s['formula'])
            if 'premise_id' in s:s['premise_id']=rootmap[s['premise_id']]
        except (KeyError,KnowledgeError):return None
        steps.append(s)
    return steps,claim['conclusion_id']

class KnowledgeStore:
    def __init__(self,path,source_pins_sha256,*,create=False):
        self.path=pathlib.Path(path)
        self.pins_hash=source_pins_sha256
        if create:
            self.path.parent.mkdir(parents=True,exist_ok=True)
            require(not self.path.exists(),'STORE_ALREADY_EXISTS')
        else:require(self.path.is_file(),'MISSING_AUTHORITATIVE_STORE')
        self.db=sqlite3.connect(str(self.path),timeout=5,isolation_level=None)
        self.db.execute('PRAGMA busy_timeout=5000')
        self.db.execute('PRAGMA journal_mode=DELETE')
        self.db.execute('PRAGMA foreign_keys=ON')
        if create:
            self.db.executescript('''
                CREATE TABLE meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE methods(method_id TEXT PRIMARY KEY, method_key TEXT NOT NULL UNIQUE,
                    source_graph TEXT NOT NULL, source_receipt TEXT NOT NULL, template TEXT NOT NULL,
                    status TEXT NOT NULL);
                CREATE TABLE journals(seq INTEGER PRIMARY KEY AUTOINCREMENT,method_id TEXT NOT NULL UNIQUE
                    REFERENCES methods(method_id),payload_sha256 TEXT NOT NULL,prev_hash TEXT NOT NULL,event_hash TEXT NOT NULL);
            ''')
            self.db.execute("INSERT INTO meta VALUES('schema',?)",(STORE_SCHEMA,))
            self.db.execute("INSERT INTO meta VALUES('parent_source_pins',?)",(source_pins_sha256,))
        try:self.validate_structure()
        except BaseException:
            self.db.close()
            raise

    def close(self):self.db.close()
    def __enter__(self):return self
    def __exit__(self,*_):self.close()

    def validate_structure(self):
        require(self.db.execute('PRAGMA integrity_check').fetchone()[0]=='ok','DB_INTEGRITY_FAILED')
        rows=dict(self.db.execute('SELECT key,value FROM meta'))
        require(rows=={'schema':STORE_SCHEMA,'parent_source_pins':self.pins_hash},'DB_PROVENANCE_SCOPE_MISMATCH')
        methods=list(self.db.execute('SELECT method_id,method_key,source_graph,source_receipt,template,status FROM methods ORDER BY method_id'))
        require(len(methods)<=MAX_METHODS,'STORE_METHOD_RESOURCE_LIMIT')
        journal=list(self.db.execute('SELECT seq,method_id,payload_sha256,prev_hash,event_hash FROM journals ORDER BY seq'))
        require(len(methods)==len(journal),'STORE_JOURNAL_METHOD_COUNT_MISMATCH')
        byid={x[0]:x for x in methods}
        prev='0'*64
        for idx,(seq,mid,payload,old,ev_hash) in enumerate(journal,1):
            require(seq==idx and mid in byid and old==prev,'STORE_JOURNAL_CHAIN_INVALID')
            row=byid[mid]
            actual=digest({'method_id':mid,'method_key':row[1],'graph':json.loads(row[2]),
                           'receipt':json.loads(row[3]),'template':json.loads(row[4]),'status':row[5]})
            require(actual==payload,'STORE_METHOD_TAMPERED')
            expected=digest({'prev':prev,'seq':seq,'method_id':mid,'payload':payload})
            require(expected==ev_hash,'STORE_JOURNAL_TAMPERED')
            original_node=next((n for n in json.loads(row[2])['nodes'] if n['engine']=='logic'),None)
            require(original_node is not None,'STORE_MISSING_LOGIC_PROOF')
            template=canonical_recipe(original_node)
            require(digest(template)==row[1] and template==json.loads(row[4]),'STORE_TEMPLATE_TAMPERED')
            require(mid=='method:'+row[1],'STORE_METHOD_ID_TAMPERED')
            prev=ev_hash
        return {'methods':len(methods),'journal_events':len(journal),'head_hash':prev}

    def verify_all(self,kernels):
        summary=self.validate_structure()
        for mid,g,r in self.db.execute('SELECT method_id,source_graph,source_receipt FROM methods ORDER BY method_id'):
            graph=json.loads(g);receipt=json.loads(r)
            require(replay_dag(graph,kernels)==receipt,'STORED_SOURCE_PROOF_REPLAY_FAILED:'+mid)
        return summary

    def find_instance(self,new_roots,new_goal,new_bindings,kernels):
        self.validate_structure()
        for mid,g,r in self.db.execute('SELECT method_id,source_graph,source_receipt FROM methods ORDER BY method_id'):
            graph=json.loads(g)
            # Check source independently before applying a stored method: a
            # stored receipt/claim never becomes authoritative by being cached.
            require(replay_dag(graph,kernels)==json.loads(r),'SAVED_METHOD_NO_LONGER_VERIFIABLE')
            source=next(n for n in graph['nodes'] if n['engine']=='logic')
            candidate=instantiate(source,new_roots,new_goal,new_bindings)
            if candidate is not None:
                steps,conclusion=candidate
                # Candidate will be independently checked in the fresh DAG.
                return steps,conclusion,mid
        return None

    def admit(self,graph,receipt,kernels,*,fail_before_commit=False):
        require(replay_dag(graph,kernels)==receipt,'UNLICENSED_GRAPH_ADMISSION')
        require(actual_support(graph,kernels)['goal_support']['actual_cross_edges'],'NO_ACTUALLY_USED_CROSS_ENGINE_EVIDENCE')
        source=next((n for n in graph['nodes'] if n['engine']=='logic'),None)
        require(source is not None,'NO_LOGIC_SOURCE_METHOD')
        template=canonical_recipe(source);key=digest(template);mid='method:'+key
        status='CHECKED_CLOSED_EXAMPLE_RECIPE' if not receipt['open_assumptions'] else 'CHECKED_CONDITIONAL_EXAMPLE_RECIPE'
        evidence={'method_id':mid,'method_key':key,'graph':graph,'receipt':receipt,'template':template,'status':status}
        payload=digest(evidence)
        self.db.execute('BEGIN IMMEDIATE')
        try:
            old=self.db.execute('SELECT method_id FROM methods WHERE method_key=?',(key,)).fetchone()
            if old:
                self.db.execute('COMMIT');return {'disposition':'DEDUPLICATED','method_id':old[0]}
            number=self.db.execute('SELECT COUNT(*) FROM methods').fetchone()[0]
            require(number<MAX_METHODS,'STORE_METHOD_LIMIT')
            self.db.execute('INSERT INTO methods VALUES(?,?,?,?,?,?)',
                            (mid,key,canon(graph),canon(receipt),canon(template),status))
            tail=self.db.execute('SELECT seq,event_hash FROM journals ORDER BY seq DESC LIMIT 1').fetchone()
            nextseq=(tail[0]+1) if tail else 1;prev=tail[1] if tail else '0'*64
            ev_hash=digest({'prev':prev,'seq':nextseq,'method_id':mid,'payload':payload})
            self.db.execute('INSERT INTO journals(seq,method_id,payload_sha256,prev_hash,event_hash) VALUES(?,?,?,?,?)',
                            (nextseq,mid,payload,prev,ev_hash))
            if fail_before_commit:raise RuntimeError('INJECTED_TX_ABORT')
            self.db.execute('COMMIT')
            return {'disposition':'ADMITTED_SCOPED_REPLAYABLE_METHOD','method_id':mid,'evidence_status':status}
        except BaseException:
            self.db.execute('ROLLBACK')
            raise
