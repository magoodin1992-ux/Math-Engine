"""E03 manually engineered, scoped structural matching and checked FOL proof construction.

F11: typed binder-safe first-order pattern matching, no theorem assertion.
F12: goal-directed equality symmetry/transitivity/congruence and atomic rewriting,
     with *only* native LC FOL EQ_REFL/EQ_SUBST proof steps.
F13: finite successor-chain induction instances from explicitly stated base and
     universally quantified step; no unbounded induction schema asserted.
F14: typed quantified instantiation and existential witness construction via
     the pinned LC kernel, with explicit assumption support.

The proof constructor does not grant a new trusted inference rule. Every accepted
proof is rechecked by the independent E01 replay and the immutable LC kernel.
"""
from __future__ import annotations
from copy import deepcopy
import hashlib, json
from collections import deque
from .e01_reasoning import (Constructor, E01Error, E01Limit, _unsafe_partial,
                           _partial_metadata, _terms_formula, exact_shape, require)
from .e01_secondary import replay as secondary_replay
from .theory_packs import load_catalog, commitment, alpha_normalize
from .core import envelope, CipherError

SCHEMA='MATH_ENGINE_E03_REQUEST_V1'
RESULT='MATH_ENGINE_E03_RESULT_V1'
PROOF='MATH_ENGINE_E03_PROOF_V1'
MAX_STEPS=220
MAX_REWRITE=5

class E03Error(E01Error): pass


def _replace_meta(term, meta):
    """Produce a typed FOL term suitable for the native Signature checker."""
    if term[0]=='meta':
        require(len(term)==3 and term[1] in meta and term[2]==meta[term[1]],'E03_META_UNDECLARED')
        return ['var','_E03meta_'+term[1],term[2]]
    if term[0]=='fun':return ['fun',term[1],[_replace_meta(x,meta) for x in term[2]]]
    return term


def _pattern_formula(formula,meta):
    op=formula[0]
    if op=='pred':return ['pred',formula[1],[_replace_meta(t,meta) for t in formula[2]]]
    if op=='eq':return ['eq',_replace_meta(formula[1],meta),_replace_meta(formula[2],meta)]
    if op=='not':return ['not',_pattern_formula(formula[1],meta)]
    if op in ('and','or','imp'):return [op,_pattern_formula(formula[1],meta),_pattern_formula(formula[2],meta)]
    if op in ('forall','exists'):return [op,formula[1],_pattern_formula(formula[2],meta)]
    return formula


def _has_bound(term):
    if type(term) not in (list,tuple):return False
    return bool(term and (term[0]=='bound' or any(_has_bound(x) for x in term[1:])))


def _match_node(p,t,meta,bindings):
    if type(p) is not list or type(t) is not list:return p==t
    if len(p)==3 and p[0]=='var' and p[1].startswith('_E03meta_'):
        label=p[1][len('_E03meta_'):]
        if label not in meta or p[2]!=meta[label] or _has_bound(t):return False
        prev=bindings.get(label)
        if prev is not None:return prev==t
        bindings[label]=deepcopy(t);return True
    if len(p)!=len(t):return False
    return all(_match_node(a,b,meta,bindings) for a,b in zip(p,t))


def structural_match(pattern,target,metas,kernels,pack):
    require(type(metas) is dict and len(metas)<=12,'E03_META_COUNT')
    require(all(type(k) is str and k.isidentifier() and type(v) is str and v in pack['signature']['sorts']
                for k,v in metas.items()),'E03_META_DECLARATION')
    sig=kernels.logic.Signature(pack['signature'])
    require(type(pattern) is list and type(target) is list,'E03_MATCH_FORMULA')
    material=_pattern_formula(pattern,metas)
    # Meta-variable freshness prevents accidental aliasing with user binders.
    def _binder_collision(f):
        if type(f) is not list or not f:return False
        if f[0] in ('forall','exists'):
            if f[1][1] in ('_E03meta_'+m for m in metas):return True
            return _binder_collision(f[2])
        return any(_binder_collision(x) for x in f[1:] if type(x) is list)
    require(not _binder_collision(material),'E03_META_BINDER_COLLISION')
    sig.formula(material);sig.formula(target)
    require(not _unsafe_partial(pack,[material,target]),'E03_PARTIAL_UNLICENSED')
    p=alpha_normalize(material);t=alpha_normalize(target)
    bindings={};matched=_match_node(p,t,metas,bindings)
    # Meta bindings must have the declared sort and must not contain bound terms.
    if matched:
        for label,term in bindings.items():
            require(term[0]!='bound' and sig.term(term)[-1]==metas[label],'E03_META_SORT_MISMATCH')
    return {'matched':matched,'bindings':bindings if matched else {},'alpha_aware':True,
            'under_binder_capture_forbidden':True,'epistemic_status':'STRUCTURAL_MATCH_NOT_A_THEOREM'}


def _first_term_edit(frm,target,make):
    """One differing typed subterm of a formula, paired with its substitution template."""
    if frm==target:return None
    if frm[0]=='fun' and target[0]=='fun' and frm[1]==target[1] and len(frm[2])==len(target[2]):
        for index,(a,b) in enumerate(zip(frm[2],target[2])):
            if a!=b:
                def wrap(v,i=index):
                    terms=deepcopy(frm[2]);terms[i]=v
                    return make(['fun',frm[1],terms])
                return _first_term_edit(a,b,wrap)
    return (frm,target,make)


def first_formula_edit(source,target):
    if source[0]!=target[0]:return None
    if source[0]=='pred':
        if source[1]!=target[1] or len(source[2])!=len(target[2]):return None
        for i,(a,b) in enumerate(zip(source[2],target[2])):
            if a!=b:
                def wrap(v,i=i):
                    args=deepcopy(source[2]);args[i]=v
                    return ['pred',source[1],args]
                return _first_term_edit(a,b,wrap)
    if source[0]=='eq':
        for i in (1,2):
            if source[i]!=target[i]:
                def wrap(v,i=i):
                    row=deepcopy(source);row[i]=v;return row
                return _first_term_edit(source[i],target[i],wrap)
    return None


def _ground_match(pattern, target, variables, bindings):
    """First-order matching of a rule consequent to a goal, never inference.

    Quantified binder variables are holes. Only ground terms are selected as
    witnesses, so instantiation cannot introduce an unscoped eigenvariable.
    """
    if type(pattern) is not tuple or type(target) is not tuple:return pattern==target
    if pattern[0]=='var' and pattern in variables:
        if target[0] in ('var','eigen') or (target[0]=='fun' and any(_term_has_variable(x) for x in target[2])):
            return False
        if target[-1]!=pattern[-1]:return False
        if pattern in bindings:return bindings[pattern]==target
        bindings[pattern]=target;return True
    if len(pattern)!=len(target):return False
    if pattern[0] in ('pred','fun'):
        return pattern[0]==target[0] and pattern[1]==target[1] and len(pattern[2])==len(target[2]) and all(
            _ground_match(a,b,variables,bindings) for a,b in zip(pattern[2],target[2]))
    if pattern[0]=='eq' and target[0]=='eq':
        return _ground_match(pattern[1],target[1],variables,bindings) and _ground_match(pattern[2],target[2],variables,bindings)
    if pattern[0] in ('imp','and','or') and target[0]==pattern[0]:
        return _ground_match(pattern[1],target[1],variables,bindings) and _ground_match(pattern[2],target[2],variables,bindings)
    if pattern[0]=='not' and target[0]=='not':return _ground_match(pattern[1],target[1],variables,bindings)
    return pattern==target


def _term_has_variable(t):
    return t[0] in ('var','eigen') or (t[0]=='fun' and any(_term_has_variable(x) for x in t[2]))


class E03Constructor(Constructor):
    def __init__(self,*args,**kw):
        super().__init__(*args,**kw)
        self._eq_visiting=set()
        self._goal_visiting=set()

    def _term_eq(self,a,b,depth=0):
        if depth>=8:return None
        a=self.sig.term(self.external(a));b=self.sig.term(self.external(b))
        if a[-1]!=b[-1]:return None
        goal=('eq',a,b)
        direct=self.facts.get(self.key(goal))
        if direct:return direct
        if a==b:return self.add('EQ_REFL',goal)
        visit=(a,b)
        if visit in self._eq_visiting:return None
        self._eq_visiting.add(visit)
        try:
            # Search evidence-bearing equality premises; path is bounded and
            # every symmetry/transitivity edge is elaborated as EQ_SUBST.
            adj={}
            for k,sid in list(self.facts.items()):
                f=self.dedup[sid]
                if f[0]=='eq':
                    adj.setdefault(f[1],[]).append((f[2],sid,False))
                    adj.setdefault(f[2],[]).append((f[1],sid,True))
            pending=deque([(a,[])]);used={a};found=None
            while pending and len(used)<=80:
                x,path=pending.popleft()
                if x==b:found=path;break
                if len(path)>=8:continue
                for y,sid,reverse in adj.get(x,[]):
                    if y not in used:used.add(y);pending.append((y,path+[(x,y,sid,reverse)]))
            if found:
                current=a;chain=None
                for x,y,sid,reverse in found:
                    edge=sid
                    if reverse:
                        # from y=x prove x=y by substituting y->x in y=y.
                        original=self.dedup[sid]
                        left,right=original[1],original[2]  # y=x
                        reflex=self.add('EQ_REFL',('eq',left,left))
                        var=['var','_E03_sym_'+str(len(self.steps)),left[-1]]
                        template=['eq',var,self.external(left)]
                        edge=self.add('EQ_SUBST',('eq',right,left),[sid,reflex],variable=var,template=template)
                    if chain is None:chain=edge
                    else:
                        var=['var','_E03_trans_'+str(len(self.steps)),x[-1]]
                        template=['eq',self.external(a),var]
                        chain=self.add('EQ_SUBST',('eq',a,y),[edge,chain],variable=var,template=template)
                    current=y
                if chain is not None:return chain
            # General function congruence by independent, typed child proofs.
            if a[0]=='fun' and b[0]=='fun' and a[1]==b[1] and len(a[2])==len(b[2]):
                current=a;chain=self.add('EQ_REFL',('eq',a,a))
                for i,(old,new) in enumerate(zip(a[2],b[2])):
                    if old==new:continue
                    eqid=self._term_eq(old,new,depth+1)
                    if not eqid:return None
                    terms=list(current[2]);terms[i]=new;next_term=('fun',a[1],tuple(terms),a[-1])
                    var=['var','_E03_cong_'+str(len(self.steps)),old[-1]]
                    tmpl_right=[self.external(v) for v in current[2]];tmpl_right[i]=var
                    template=['eq',self.external(a),['fun',a[1],tmpl_right]]
                    chain=self.add('EQ_SUBST',('eq',a,next_term),[eqid,chain],variable=var,template=template)
                    current=next_term
                return chain
            return None
        finally:self._eq_visiting.remove(visit)

    def _rewrite_goal(self,goal):
        if goal[0] not in ('pred','eq'):return None
        for sid in list(self.facts.values()):
            current=self.dedup[sid]
            if current[0]!=goal[0] or (current[0]=='pred' and current[1]!=goal[1]):continue
            work=current;proof=sid
            for _ in range(MAX_REWRITE):
                if work==goal:return proof
                edit=first_formula_edit(self.external(work),self.external(goal))
                if not edit:break
                old,new,wrap=edit
                try:
                    oldt=self.sig.term(old);newt=self.sig.term(new)
                    eqid=self._term_eq(oldt,newt)
                    if not eqid:break
                    var=['var','_E03_sub_'+str(len(self.steps)),oldt[-1]]
                    template=wrap(var)
                    next_formula=self.sig.formula(wrap(new))
                    proof=self.add('EQ_SUBST',next_formula,[eqid,proof],variable=var,template=template)
                    work=next_formula
                except (ValueError,KeyError,IndexError,TypeError):break
        return None

    def _prove_from_instantiated_rule(self,goal,depth):
        # Backward-chaining is selected by typed consequent matching, not by
        # known predicate/function names (covers finite successor induction).
        for sid in list(self.facts.values()):
            formula=self.dedup[sid];binders=[];body=formula
            while body[0]=='forall' and len(binders)<5:
                binders.append(body[1]);body=body[2]
            if not binders or body[0]!='imp':continue
            solutions={}
            if not _ground_match(body[2],goal,set(binders),solutions):continue
            if len(solutions)!=len(binders):continue
            cur=formula;curid=sid
            for binder in binders:
                witness=solutions[binder]
                result=self.kernels.logic.subst(cur[2],cur[1],witness)
                curid=self.add('FORALL_E',result,[curid],term=self.kernels.logic.output(witness))
                cur=self.sig.formula(self.external(result))
            if cur[0]!='imp':continue
            hypothesis=self.try_goal(cur[1],depth+1)
            if hypothesis:
                return self.add('IMP_E',goal,[curid,hypothesis])
        return None

    def try_goal(self,goal,depth=0):
        if depth>12:raise E01Limit('E03_GOAL_DEPTH_BUDGET')
        goal=self.sig.formula(self.external(goal))
        key=self.key(goal)
        if key in self.facts:return self.facts[key]
        if key in self._goal_visiting:return None
        self._goal_visiting.add(key)
        try:
            if goal[0]=='exists' and goal[2][0] in ('pred','eq'):
                # A witness may be a genuinely new term created by quantified
                # derivation, not a pre-enumerated term in the original goal.
                for sid in list(self.facts.values()):
                    known=self.dedup[sid];bindings={}
                    if _ground_match(goal[2],known,{goal[1]},bindings) and goal[1] in bindings:
                        witness=bindings[goal[1]]
                        instance=self.kernels.logic.subst(goal[2],goal[1],witness)
                        if self.key(instance)==self.key(known):
                            return self.add('EXISTS_I',goal,[sid],term=self.kernels.logic.output(witness))
            if goal[0]=='eq':
                proved=self._term_eq(goal[1],goal[2])
                if proved:return proved
            if goal[0] in ('pred','eq'):
                proof=self._rewrite_goal(goal)
                if proof:return proof
                proof=self._prove_from_instantiated_rule(goal,depth)
                if proof:return proof
            # E01 covers introduction/discharge and existential witnesses,
            # while the added atomic subgoals use this new strategy.
            return super().try_goal(goal,min(depth,5))
        finally:self._goal_visiting.remove(key)


def operate(req,kernels,catalog_path,source_hash):
    require(type(req) is dict and req.get('schema')==SCHEMA,'E03_REQUEST_SCHEMA')
    action=req.get('action')
    require(action in ('submit','match','replay'),'E03_ACTION')
    exact_shape(req,('schema','action','proof') if action=='replay' else ('schema','action','task'),'E03_REQUEST_FIELDS')
    try:envelope(req,max_nodes=16000,max_depth=70)
    except CipherError as ex:raise E03Error('E03_RESOURCE:'+str(ex)) from ex
    catalog,_=load_catalog(catalog_path,kernels,source_hash)
    if action=='replay':
        proof=req['proof'];exact_shape(proof,('schema','pack_id','pack_sha256','claim'),'E03_REPLAY_FIELDS')
        require(proof['schema']==PROOF,'E03_PROOF_SCHEMA')
        require(proof['pack_id'] in catalog['packs'],'E03_UNKNOWN_PACK')
        pack=catalog['packs'][proof['pack_id']]['pack']
        require(commitment(pack)==proof['pack_sha256'],'E03_SOURCE_PIN_MISMATCH')
        claim=proof['claim']
        require(type(claim) is dict and claim.get('signature')==pack['signature'] and claim.get('logic')==pack['logic_system'],'E03_REPLAY_SIGNATURE')
        require(type(claim.get('steps')) is list and not _partial_metadata(pack,claim['steps']),'E03_REPLAY_PARTIAL')
        require(not _unsafe_partial(pack,[claim.get('goal'),*claim.get('premises',{}).values(),*(s.get('formula') for s in claim['steps'])]),'E03_REPLAY_PARTIAL_FORMULA')
        secondary=secondary_replay(claim,kernels.logic.Signature(pack['signature']))
        check=kernels.logic_kernel.verify(claim)
        require(check.get('status')=='CERTIFIED_DERIVATION' and secondary==check.get('root_premises_used'),'E03_REPLAY_FAILED')
        return {'schema':RESULT,'disposition':'PROOF_REPLAY_VERIFIED','root_premises_used':secondary,
                'native_proof_hash':check['proof_hash'],'new_axioms':0}
    task=req['task'];require(type(task) is dict,'E03_TASK_TYPE')
    if action=='match':
        exact_shape(task,('pack_id','pattern','target','metavariables'),'E03_MATCH_TASK_FIELDS')
    else:
        exact_shape(task,('pack_id','premises','goal','max_steps'),'E03_PROVE_TASK_FIELDS')
    require(task['pack_id'] in catalog['packs'],'E03_UNKNOWN_PACK')
    pack=catalog['packs'][task['pack_id']]['pack']
    if action=='match':
        outcome=structural_match(task['pattern'],task['target'],task['metavariables'],kernels,pack)
        return {'schema':RESULT,'disposition':'MATCHED_TYPED_PATTERN_NOT_THEOREM' if outcome['matched'] else 'NO_STRUCTURAL_MATCH',
                **outcome,'pack_sha256':commitment(pack),'no_mathematical_conclusion':True}
    require(type(task['premises']) is dict and len(task['premises'])<=32 and all(type(k) is str and k.isidentifier() for k in task['premises']),'E03_PREMISES')
    require(type(task['max_steps']) is int and 1<=task['max_steps']<=MAX_STEPS,'E03_MAX_STEPS')
    sig=kernels.logic.Signature(pack['signature'])
    for f in [task['goal'],*task['premises'].values()]:sig.formula(f)
    require(not _unsafe_partial(pack,[task['goal'],*task['premises'].values()]),'E03_PARTIAL_UNLICENSED')
    try:
        builder=E03Constructor(kernels,pack,task['premises'],task['goal'],pack['methods'],min(task['max_steps'],200))
        result=builder.finish()
    except E01Limit as ex:
        return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(ex),'no_mathematical_conclusion':True}
    if 'proof' in result:
        result['proof']={'schema':PROOF,'pack_id':task['pack_id'],'pack_sha256':commitment(pack),'claim':result['proof']}
    result['schema']=RESULT
    result['pack_id']=task['pack_id'];result['pack_sha256']=commitment(pack)
    result['F13_scope']='FINITE_SUCCESSOR_INSTANCES_ONLY_NOT_UNBOUNDED_INDUCTION'
    result['F11_scope']='FIRST_ORDER_TYPED_MATCHING_WITH_NO_CAPTURE'
    return result
