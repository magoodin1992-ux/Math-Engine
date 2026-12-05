"""E01: bounded theory-parametric first-order proof construction.

Inputs are explicitly typed and assumed; a caller premise is never promoted to an
axiom. Closed G4 methods are inlined as proofs, not imported as oracle claims.
All positive conclusions are independently checked by the source-pinned LC kernel.
No arbitrary executable theory plugins, implicit rational semantics or partial functions.
"""
from __future__ import annotations
from copy import deepcopy
import hashlib,json
from .theory_packs import load_catalog, _scan_partial, commitment, TheoryError
from .core import import_logic, CipherError, envelope
from .e01_secondary import replay as secondary_replay, SecondaryError

SCHEMA='MATH_ENGINE_E01_REASONING_V1'
RESULT='MATH_ENGINE_E01_RESULT_V1'
MAX_PREMISES=32
MAX_STEPS=200
MAX_TERMS=28
MAX_DEPTH=6

class E01Error(ValueError): pass
class E01Limit(E01Error): pass

def require(ok,reason):
    if not ok: raise E01Error(reason)

def exact_shape(v,fields,reason):
    require(type(v) is dict and set(v)==set(fields),reason)

def _terms_term(t):
    yield t
    if t[0]=='fun':
        for v in t[2]:yield from _terms_term(v)

def _terms_formula(f):
    op=f[0]
    if op=='pred':
        for v in f[2]:yield from _terms_term(v)
    elif op=='eq':
        yield from _terms_term(f[1]);yield from _terms_term(f[2])
    elif op=='not':yield from _terms_formula(f[1])
    elif op in ('and','or','imp'):
        yield from _terms_formula(f[1]);yield from _terms_formula(f[2])
    elif op in ('forall','exists'):
        yield f[1];yield from _terms_formula(f[2])

def _unsafe_partial(pack,formulas):
    return any(_scan_partial(pack,f) for f in formulas)

def _partial_term(pack,t):
    if type(t) not in (list,tuple) or not t:return True
    if t[0]=='fun':
        return pack['function_contracts'].get(t[1],{}).get('partial',True) or any(_partial_term(pack,a) for a in t[2])
    return False

def _partial_metadata(pack,steps):
    return any(('term' in s and _partial_term(pack,s['term'])) or
               ('eigen' in s and _partial_term(pack,s['eigen'])) or
               ('template' in s and _scan_partial(pack,s['template']))
               for s in steps)

class Constructor:
    def __init__(self,kernels,pack,root,goal,methods,max_steps):
        self.kernels=kernels; self.sig=kernels.logic.Signature(pack['signature'])
        self.pack=pack;self.goal=self.sig.formula(goal)
        self.max_steps=max_steps
        self.logic=pack['logic_system']
        self.roots={p:self.sig.formula(v) for p,v in root.items()}
        self.steps=[]; self.facts={}; self.dedup={}; self.term_bank={}
        for f in [self.goal,*self.roots.values(),*(self.sig.formula(m['goal']) for m in methods)]:
            for t in _terms_formula(f):self.add_term(t)
        for n in pack['signature']['constants']:self.add_term(('const',n,pack['signature']['constants'][n]))
        for m in methods:
            for s in m['proof_steps']:
                sf=self.sig.formula(s['formula'])
                for t in _terms_formula(sf):self.add_term(t)
        if len(self.term_bank)>MAX_TERMS:raise E01Limit('E01_TERM_BUDGET')
        self.add_checked_methods(methods)
        for id,form in self.roots.items():self.add('PREMISE',form,premise_id=id)

    def external(self,item):
        if type(item) is tuple:return self.kernels.logic.output(item)
        if type(item) is list:return [self.external(x) for x in item]
        return item
    def key(self,f):return self.kernels.logic.alpha_key(f)
    def add_term(self,t):
        # The native signature validates all declared terms and their sorts.
        t=self.sig.term(self.kernels.logic.output(t))
        self.term_bank[t]=t
    def add(self,rule,formula,deps=(),force=False,**extra):
        f=self.sig.formula(self.external(formula))
        k=self.key(f)
        if not force and k in self.facts:return self.facts[k]
        if len(self.steps)>=self.max_steps:raise E01Limit('E01_STEP_BUDGET')
        sid='e'+str(len(self.steps)+1)
        row={'id':sid,'rule':rule,'formula':self.kernels.logic.output(f),'deps':list(deps)}
        row.update(extra)
        self.steps.append(row)
        self.dedup[sid]=f
        if not force:self.facts[k]=sid
        return sid
    def duplicate_step(self,sid):
        old=next(s for s in self.steps if s['id']==sid)
        meta={k:v for k,v in old.items() if k not in ('id','rule','formula','deps')}
        return self.add(old['rule'],old['formula'],old.get('deps',[]),force=True,**meta)

    def add_checked_methods(self,methods):
        # Inline exact G4 proof steps and map their premise ids to explicit caller
        # roots; reuse any old assumption only when formulas alpha-match.
        for m in methods:
            if _partial_metadata(self.pack,m['proof_steps']):continue
            if any(s['rule'] not in ('PREMISE','ASSUME','TOP_I','AND_I','AND_EL','AND_ER','IMP_E','IMP_I','FORALL_E','FORALL_I','EQ_REFL','EQ_SUBST','EXISTS_I','OR_IL','OR_IR') for s in m['proof_steps']):
                continue # Unsupported by the separate E01 checker: keep old G4 license, do not transport.
            root_map={}
            for pid in m['required_premises']:
                original=self.sig.formula(self.pack['assumptions'][pid]['formula'])
                found=next((rid for rid,f in self.roots.items() if self.key(f)==self.key(original)),None)
                if found is None:break
                root_map[pid]=found
            if len(root_map)!=len(m['required_premises']):continue
            idmap={}
            for step in m['proof_steps']:
                kw={k:v for k,v in step.items() if k not in ('id','rule','formula','deps','context')}
                if 'premise_id' in kw:kw['premise_id']=root_map[kw['premise_id']]
                for key in ('assumption_id','left_assumption_id','right_assumption_id'):
                    if key in kw:kw[key]=idmap[kw[key]]
                sid=self.add(step['rule'],self.sig.formula(step['formula']),
                    deps=[idmap[d] for d in step.get('deps',[])],force=True,**kw)
                idmap[step['id']]=sid
            # Only the independently qualified terminal method is entered as a
            # reusable fact; transient ASSUME/PREMISE and intermediate nodes
            # must not be used by the new planner outside their proof scope.
            last=idmap[m['proof_steps'][-1]['id']]
            self.facts.setdefault(self.key(self.sig.formula(m['goal'])),last)

    def saturate(self):
        # Bounded fair repeated closure over checked natural-deduction rules.
        # Input formulas and symbol names are data: there is no theorem-specific dispatch.
        for _ in range(MAX_DEPTH):
            before=len(self.steps)
            items=list(self.facts.items())
            for key,id in items:
                f=self.dedup[id];op=f[0]
                if op=='and':
                    self.add('AND_EL',f[1],[id]);self.add('AND_ER',f[2],[id])
                elif op=='forall':
                    for term in list(self.term_bank):
                        if term[-1]==f[1][-1]:
                            result=self.kernels.logic.subst(f[2],f[1],term)
                            self.add('FORALL_E',result,[id],term=self.kernels.logic.output(term))
                elif op=='imp':
                    ant=self.facts.get(self.key(f[1]))
                    if ant:self.add('IMP_E',f[2],[id,ant])
            if len(self.steps)==before:break
            if self.key(self.goal) in self.facts:break

    def equality_transport(self,goal):
        # Goal-directed congruence through licensed equality substitution.
        # Restrict to atomic formulas; generalized rewriting under binders is
        # intentionally deferred until stronger capture/definedness contracts.
        if goal[0] not in ('pred','eq'):return None
        for eqid in list(self.facts.values()):
            equality=self.dedup[eqid]
            if equality[0]!='eq':continue
            lhs,rhs=equality[1],equality[2]
            fresh=['var','_E01_eq_template',lhs[-1]]
            def edits_term(t):
                if t==rhs:yield fresh
                if t[0]=='fun':
                    for i,arg in enumerate(t[2]):
                        for new in edits_term(arg):
                            seq=[self.kernels.logic.output(v) for v in t[2]]
                            seq[i]=new
                            yield ['fun',t[1],seq]
            if goal[0]=='pred':
                candidates=[]
                for i,arg in enumerate(goal[2]):
                    for new in edits_term(arg):
                        terms=[self.kernels.logic.output(v) for v in goal[2]]
                        terms[i]=new;candidates.append(['pred',goal[1],terms])
            else:
                candidates=[]
                for i in (1,2):
                    for new in edits_term(goal[i]):
                        terms=[self.kernels.logic.output(v) for v in goal[1:]]
                        terms[i-1]=new;candidates.append(['eq',*terms])
            for template in candidates:
                tmpl=self.sig.formula(template)
                source=self.kernels.logic.subst(tmpl,self.sig.term(fresh),lhs)
                from_id=self.facts.get(self.key(source))
                if from_id:
                    return self.add('EQ_SUBST',goal,[eqid,from_id],variable=fresh,template=template)
        return None

    def try_goal(self,goal,depth=0):
        if depth>5:raise E01Limit('E01_GOAL_DEPTH_BUDGET')
        goal=self.sig.formula(self.external(goal));key=self.key(goal)
        if key in self.facts:return self.facts[key]
        op=goal[0]
        if op=='top':return self.add('TOP_I',goal)
        transferred=self.equality_transport(goal)
        if transferred:return transferred
        if op=='eq' and goal[1]==goal[2]:return self.add('EQ_REFL',goal)
        if op=='and':
            a=self.try_goal(goal[1],depth+1);b=self.try_goal(goal[2],depth+1)
            if a and b:
                if a==b:b=self.duplicate_step(b)
                return self.add('AND_I',goal,[a,b])
            return None
        if op=='imp':
            assumption=self.add('ASSUME',goal[1],force=True)
            previous=self.facts.copy();self.facts[self.key(goal[1])]=assumption
            try:
                self.saturate();body=self.try_goal(goal[2],depth+1)
                if body:
                    # A ∧ B ⇒ B uses the assumption even when B was already
                    # established; this makes native discharge explicit and sound.
                    conj=self.add('AND_I',['and',goal[1],goal[2]],[assumption,body],force=True)
                    body_with_assumption=self.add('AND_ER',goal[2],[conj],force=True)
                    return self.add('IMP_I',goal,[body_with_assumption],assumption_id=assumption)
            finally:self.facts=previous
            return None
        if op=='forall':
            body=self.try_goal(goal[2],depth+1)
            if body:return self.add('FORALL_I',goal,[body])
        if op=='exists':
            for t in self.term_bank:
                if t[-1]==goal[1][-1]:
                    instance=self.kernels.logic.subst(goal[2],goal[1],t)
                    witness=self.try_goal(instance,depth+1)
                    if witness:return self.add('EXISTS_I',goal,[witness],term=self.kernels.logic.output(t))
        if op=='or':
            left=self.try_goal(goal[1],depth+1)
            if left:return self.add('OR_IL',goal,[left])
            right=self.try_goal(goal[2],depth+1)
            if right:return self.add('OR_IR',goal,[right])
        return self.facts.get(key)

    def finish(self):
        self.saturate()
        ref=self.try_goal(self.goal)
        if ref is None:return {'schema':RESULT,'disposition':'UNKNOWN_IN_BOUNDED_FOL_FRAGMENT',
                                'no_mathematical_conclusion':True,'steps_attempted':len(self.steps)}
        # Need final step to be goal; append a duplicate only if necessary using
        # harmless AND construction? Native accepts explicit conclusion_id.
        claim={'logic':self.logic,'signature':deepcopy(self.pack['signature']),
               'context':'E01_TYPED_THEORY',
               'premises':{rid:self.kernels.logic.output(f) for rid,f in self.roots.items()},
               'steps':self.steps,'goal':self.kernels.logic.output(self.goal),'conclusion_id':ref}
        # A separate, newly implemented scoped natural-deduction replayer must
        # agree with the immutable source-pinned native kernel on premise support.
        secondary=secondary_replay(claim,self.sig)
        check=self.kernels.logic_kernel.verify(claim)
        if check.get('status')=='RESOURCE_INCOMPLETE':raise E01Limit('E01_NATIVE_CHECKER_RESOURCE')
        require(check.get('status')=='CERTIFIED_DERIVATION','E01_SOURCE_KERNEL_REJECTED:'+str(check.get('reason',check)))
        used=check['root_premises_used']
        require(secondary==used,'E01_INDEPENDENT_REPLAY_DISAGREEMENT')
        return {'schema':RESULT,'disposition':'PROVEN_CONDITIONAL' if used else 'PROVEN_CLOSED',
                'root_premises_used':used,'steps_checked':check['steps_checked'],
                'native_proof_hash':check['proof_hash'],'proof':claim,
                'source_kernel':'LC_FOL_V37_PINNED','independent_secondary_checker':'E01_ND_SUPPORT_V1',
                'source_world_truth_claimed':False,
                'no_new_axioms':True}


def operate(req,kernels,catalog_path,source_hash):
    exact_shape(req,('schema','action','task') if req.get('action')=='submit' else ('schema','action','proof'), 'E01_REQUEST_SHAPE')
    require(req['schema']==SCHEMA,'E01_SCHEMA')
    if req['action']=='replay':
        proof=req['proof'];exact_shape(proof,('pack_id','pack_sha256','claim'),'E01_PROOF_SHAPE')
        try:envelope(proof,max_nodes=40000,max_depth=80)
        except CipherError as ex:raise E01Limit('E01_REPLAY_INPUT_RESOURCE:'+str(ex)) from ex
        catalog,reg=load_catalog(catalog_path,kernels,source_hash)
        require(proof['pack_id'] in catalog['packs'],'E01_UNKNOWN_PACK')
        pack=catalog['packs'][proof['pack_id']]['pack']
        require(commitment(pack)==proof['pack_sha256'],'E01_PACK_PIN_MISMATCH')
        claim=proof['claim']
        require(claim.get('signature')==pack['signature'] and claim.get('logic')==pack['logic_system'],'E01_PROOF_THEORY_MISMATCH')
        require(type(claim) is dict and type(claim.get('steps')) is list,'E01_REPLAY_CLAIM_SHAPE')
        require(not _partial_metadata(pack,claim['steps']),'E01_PARTIAL_PROOF_METADATA_UNLICENSED')
        for f in [claim.get('goal'),*claim.get('premises',{}).values(),*(s.get('formula') for s in claim['steps'])]:
            require(f is not None and not _scan_partial(pack,f),'E01_PARTIAL_FUNCTION_UNLICENSED')
        try:independent=secondary_replay(claim,kernels.logic.Signature(pack['signature']))
        except (SecondaryError,KeyError,IndexError,TypeError,ValueError) as ex:
            raise E01Error('E01_SECONDARY_REPLAY_REJECTED:'+str(ex)) from ex
        check=kernels.logic_kernel.verify(claim)
        require(check.get('status')=='CERTIFIED_DERIVATION','E01_REPLAY_REJECTED:'+str(check.get('reason',check)))
        require(independent==check['root_premises_used'],'E01_REPLAY_DISAGREEMENT')
        return {'schema':RESULT,'disposition':'PROOF_REPLAY_VERIFIED',
                'root_premises_used':check['root_premises_used'],
                'native_proof_hash':check['proof_hash'], 'source_world_truth_claimed':False}
    exact_shape(req['task'],('pack_id','premises','goal','max_steps'),'E01_TASK_SHAPE')
    task=req['task']
    require(type(task['pack_id']) is str,'E01_PACK_ID')
    require(type(task['premises']) is dict and len(task['premises'])<=MAX_PREMISES,'E01_PREMISE_BUDGET')
    require(type(task['max_steps']) is int and 1<=task['max_steps']<=MAX_STEPS,'E01_STEP_BUDGET')
    try:envelope(req,max_nodes=12000,max_depth=70)
    except CipherError as e:raise E01Error(str(e)) from e
    catalog,reg=load_catalog(catalog_path,kernels,source_hash)
    require(task['pack_id'] in catalog['packs'],'E01_UNKNOWN_PACK')
    pack=catalog['packs'][task['pack_id']]['pack']
    sig=kernels.logic.Signature(pack['signature'])
    formulas=[task['goal'],*task['premises'].values()]
    for f in formulas:
        try:
            sig.formula(f)
            import_logic(f,pack['signature'],source_id='E01_Query',logic_system=pack['logic_system'],source_sha256=commitment(pack))
        except (ValueError,TypeError,CipherError,KeyError) as e:raise E01Error('E01_ILL_TYPED_FORMULA:'+str(e)) from e
    require(not _unsafe_partial(pack,formulas),'E01_PARTIAL_FUNCTION_UNLICENSED')
    for p in task['premises']:
        require(type(p) is str and p.isidentifier() and len(p)<=100,'E01_INVALID_PREMISE_ID')
    try:
        c=Constructor(kernels,pack,task['premises'],task['goal'],pack['methods'],task['max_steps'])
        out=c.finish()
    except E01Limit as e:
        return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(e),
                'no_mathematical_conclusion':True}
    if 'proof' in out:
        out['proof']={'pack_id':task['pack_id'],'pack_sha256':commitment(pack),'claim':out['proof']}
    out['pack_id']=task['pack_id'];out['pack_sha256']=commitment(pack)
    return out
