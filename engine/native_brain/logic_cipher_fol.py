#!/usr/bin/env python3
"""Logic Cipher FOL v0.2: typed natural-deduction certificate checker.

Untrusted proposed proofs are replayed by an explicit small kernel. Input is a
formal AST, not English. Proof claims are conditional on supplied premises.
Not a complete first-order theorem prover, decision procedure, or world model.
"""
from __future__ import annotations
from dataclasses import dataclass
import hashlib, json, re, sqlite3
from pathlib import Path

DB = Path(__file__).resolve().parent / 'LOGIC_CIPHER_WORKING.sqlite'
NAME = re.compile(r'^[A-Za-z_][A-Za-z_0-9:.-]{0,127}$')
RULES = ('PREMISE','ASSUME','TOP_I','AND_I','AND_EL','AND_ER','OR_IL','OR_IR','OR_E',
         'IMP_E','IMP_I','NOT_E','NOT_I','BOT_E','FORALL_E','FORALL_I',
         'EXISTS_I','EXISTS_E','EQ_REFL','EQ_SUBST','DNE')

class LogicalError(ValueError):pass

class VerificationResourceLimit(RuntimeError):pass

def _proof_input_envelope(value,max_depth=192,max_nodes=500000):
    """Iteratively bound untrusted proof input before recursive formula handling.

    The envelope concerns computation, not validity: exceeding it cannot be
    interpreted as invalidity, logical entailment, or non-entailment.
    """
    stack=[(value,0)]
    seen=set()
    count=0
    while stack:
        item,depth=stack.pop()
        count+=1
        if count>max_nodes:
            raise VerificationResourceLimit('VERIFICATION_NODE_BUDGET')
        if depth>max_depth:
            raise VerificationResourceLimit('VERIFICATION_DEPTH_BUDGET')
        if isinstance(item,(dict,list,tuple)):
            identity=id(item)
            if identity in seen:continue
            seen.add(identity)
            children=list(item.values()) if isinstance(item,dict) else item
            stack.extend((child,depth+1) for child in children)

def require(condition, reason):
    if not condition:raise LogicalError(reason)

def ident(s):
    require(isinstance(s,str) and NAME.fullmatch(s) is not None, 'BAD_IDENTIFIER')
    return s

def canonical(v):return json.dumps(v,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)

def digest(v):return hashlib.sha256(canonical(v).encode('utf8')).hexdigest()

class Signature:
    def __init__(self,obj):
        require(isinstance(obj,dict) and set(obj)=={'sorts','constants','functions','predicates'},'BAD_SIGNATURE_SHAPE')
        require(isinstance(obj['sorts'],list) and obj['sorts'] and len(set(map(str,obj['sorts'])))==len(obj['sorts']),'BAD_SORTS')
        self.sorts=set(ident(x) for x in obj['sorts'])
        self.constants={}
        self.functions={}
        self.predicates={}
        for category in ('constants','functions','predicates'):
            require(isinstance(obj[category],dict),'BAD_SYMBOL_CATALOG')
        for name,sort in obj['constants'].items():self.constants[ident(name)]=self.sort(sort)
        for name,v in obj['functions'].items():
            require(isinstance(v,dict) and set(v)=={'args','result'} and isinstance(v['args'],list),'BAD_FUNCTION_SIGNATURE')
            self.functions[ident(name)]=(tuple(self.sort(x) for x in v['args']),self.sort(v['result']))
        for name,v in obj['predicates'].items():
            require(isinstance(v,list),'BAD_PREDICATE_SIGNATURE')
            self.predicates[ident(name)]=tuple(self.sort(x) for x in v)
        require(not (set(self.constants)&set(self.functions) or set(self.functions)&set(self.predicates) or set(self.constants)&set(self.predicates)),'SYMBOL_KIND_COLLISION')
        self.obj=obj
    def sort(self,s):
        require(ident(s) in self.sorts,'UNKNOWN_SORT')
        return s
    def term(self,x):
        require(isinstance(x,(list,tuple)) and x,'BAD_TERM')
        op=x[0]
        if op=='var':
            require(len(x)==3,'BAD_VARIABLE_ARITY')
            return ('var',ident(x[1]),self.sort(x[2]))
        if op=='eigen':
            require(len(x)==3,'BAD_EIGEN_ARITY')
            return ('eigen',ident(x[1]),self.sort(x[2]))
        if op=='const':
            require(len(x)==2 and ident(x[1]) in self.constants,'UNKNOWN_CONSTANT')
            return ('const',x[1],self.constants[x[1]])
        if op=='fun':
            require(len(x)==3 and ident(x[1]) in self.functions and isinstance(x[2],(list,tuple)),'UNKNOWN_FUNCTION')
            args=tuple(self.term(y) for y in x[2]);expected,result=self.functions[x[1]]
            require(tuple(y[-1] for y in args)==expected,'FUNCTION_SORT_MISMATCH')
            return ('fun',x[1],args,result)
        raise LogicalError('BAD_TERM_OPERATOR')
    def formula(self,x):
        require(isinstance(x,(list,tuple)) and x,'BAD_FORMULA')
        op=x[0]
        if op in ('top','bot'):
            require(len(x)==1,'BAD_NULLARY_ARITY');return (op,)
        if op=='pred':
            require(len(x)==3 and ident(x[1]) in self.predicates and isinstance(x[2],(list,tuple)),'UNKNOWN_PREDICATE')
            args=tuple(self.term(y) for y in x[2])
            require(tuple(y[-1] for y in args)==self.predicates[x[1]],'PREDICATE_SORT_MISMATCH')
            return ('pred',x[1],args)
        if op=='eq':
            require(len(x)==3,'BAD_EQ_ARITY');a,b=self.term(x[1]),self.term(x[2])
            require(a[-1]==b[-1],'EQUALITY_SORT_MISMATCH')
            return ('eq',a,b)
        if op=='not':
            require(len(x)==2,'BAD_NOT_ARITY');return ('not',self.formula(x[1]))
        if op in ('and','or','imp'):
            require(len(x)==3,'BAD_BINARY_ARITY');return (op,self.formula(x[1]),self.formula(x[2]))
        if op in ('forall','exists'):
            require(len(x)==3,'BAD_QUANTIFIER_ARITY');v=self.term(x[1]);require(v[0]=='var','BINDER_MUST_BE_VARIABLE')
            return (op,v,self.formula(x[2]))
        raise LogicalError('UNKNOWN_FORMULA_OPERATOR')

def output(t):
    if not isinstance(t,tuple):return t
    if t[0] in ('var','eigen'):return list(t)
    if t[0]=='const':return ['const',t[1]]
    if t[0]=='fun':return ['fun',t[1],[output(x) for x in t[2]]]
    if t[0]=='pred':return ['pred',t[1],[output(x) for x in t[2]]]
    return [output(x) for x in t]

def term_vars(t):
    if t[0]=='var':return {(t[1],t[2])}
    if t[0]=='fun':return set().union(*(term_vars(z) for z in t[2])) if t[2] else set()
    return set()

def term_eigens(t):
    if t[0]=='eigen':return {(t[1],t[2])}
    if t[0]=='fun':return set().union(*(term_eigens(z) for z in t[2])) if t[2] else set()
    return set()

def free_vars(f):
    op=f[0]
    if op=='pred':return set().union(*(term_vars(t) for t in f[2])) if f[2] else set()
    if op=='eq':return term_vars(f[1])|term_vars(f[2])
    if op in ('top','bot'):return set()
    if op=='not':return free_vars(f[1])
    if op in ('and','or','imp'):return free_vars(f[1])|free_vars(f[2])
    if op in ('forall','exists'):return free_vars(f[2])-{(f[1][1],f[1][2])}
    raise LogicalError('BAD_INTERNAL_FORMULA')

def eigens(f):
    op=f[0]
    if op=='pred':return set().union(*(term_eigens(t) for t in f[2])) if f[2] else set()
    if op=='eq':return term_eigens(f[1])|term_eigens(f[2])
    if op in ('top','bot'):return set()
    if op=='not':return eigens(f[1])
    if op in ('and','or','imp'):return eigens(f[1])|eigens(f[2])
    if op in ('forall','exists'):return eigens(f[2])
    raise LogicalError('BAD_INTERNAL_FORMULA')

def all_bound_vars(f):
    op=f[0]
    if op in ('top','bot','pred','eq'):return set()
    if op=='not':return all_bound_vars(f[1])
    if op in ('and','or','imp'):return all_bound_vars(f[1])|all_bound_vars(f[2])
    return {(f[1][1],f[1][2])}|all_bound_vars(f[2])

def alpha_key(f,env=()):
    def term_key(t):
        if t[0]=='var':
            key=(t[1],t[2]);pos=next((i for i,z in enumerate(reversed(env)) if z==key),None)
            return ('bound',pos,t[2]) if pos is not None else ('free',t[1],t[2])
        if t[0]=='fun':return ('fun',t[1],tuple(term_key(z) for z in t[2]),t[3])
        return t
    op=f[0]
    if op=='pred':return ('pred',f[1],tuple(term_key(z) for z in f[2]))
    if op=='eq':return ('eq',term_key(f[1]),term_key(f[2]))
    if op in ('top','bot'):return (op,)
    if op=='not':return ('not',alpha_key(f[1],env))
    if op in ('and','or','imp'):return (op,alpha_key(f[1],env),alpha_key(f[2],env))
    if op in ('forall','exists'):
        return (op,f[1][2],alpha_key(f[2],env+((f[1][1],f[1][2]),)))
    raise LogicalError('BAD_INTERNAL_FORMULA')

def alpha_eq(a,b):return alpha_key(a)==alpha_key(b)

def sub_term(t,v,replace):
    if t[0]=='var' and t==v:return replace
    if t[0]=='fun':return ('fun',t[1],tuple(sub_term(z,v,replace) for z in t[2]),t[3])
    return t

def rename_bound_body(f,old,new):
    """Rename free occurrences of old in this binder's body; do not cross shadowing binder."""
    op=f[0]
    if op=='pred':return ('pred',f[1],tuple(sub_term(t,old,new) for t in f[2]))
    if op=='eq':return ('eq',sub_term(f[1],old,new),sub_term(f[2],old,new))
    if op in ('top','bot'):return f
    if op=='not':return ('not',rename_bound_body(f[1],old,new))
    if op in ('and','or','imp'):return (op,rename_bound_body(f[1],old,new),rename_bound_body(f[2],old,new))
    if f[1]==old:return f
    return (op,f[1],rename_bound_body(f[2],old,new))

def subst(f,v,t):
    require(v[0]=='var' and v[-1]==t[-1],'SUBSTITUTION_SORT_MISMATCH')
    op=f[0]
    if op=='pred':return ('pred',f[1],tuple(sub_term(z,v,t) for z in f[2]))
    if op=='eq':return ('eq',sub_term(f[1],v,t),sub_term(f[2],v,t))
    if op in ('top','bot'):return f
    if op=='not':return ('not',subst(f[1],v,t))
    if op in ('and','or','imp'):return (op,subst(f[1],v,t),subst(f[2],v,t))
    binder,body=f[1],f[2]
    if binder==v:return f
    if (v[1],v[2]) not in free_vars(body):return f
    if (binder[1],binder[2]) in term_vars(t):
        avoid=free_vars(body)|all_bound_vars(body)|term_vars(t)|{(v[1],v[2])}
        i=0
        while (f'_fresh{i}',binder[2]) in avoid:i+=1
        fresh=('var',f'_fresh{i}',binder[2]);body=rename_bound_body(body,binder,fresh);binder=fresh
    return (op,binder,subst(body,v,t))

@dataclass(frozen=True)
class Judgement:
    formula:tuple
    support:frozenset

class FOLKernel:
    def __init__(self,db_path=DB):self.db_path=Path(db_path)
    def _admitted(self):
        c=sqlite3.connect('file:'+str(self.db_path.resolve())+'?mode=ro',uri=True)
        try:
            row=c.execute("SELECT value_json FROM metadata WHERE key='fol_checker_hash'").fetchone()
            require(row is not None, 'UNPINNED_FOL_CHECKER_CODE')
            expected=json.loads(row[0])['sha256']
            actual=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
            require(actual==expected,'FOL_CHECKER_CODE_DRIFT_REQUIRES_READMISSION')
            return {r[0] for r in c.execute("SELECT code FROM fol_h_rules WHERE status='VERIFIED_ND_V1'")}
        finally:c.close()
    def verify(self,claim):
        try:
            _proof_input_envelope(claim)
            return self._verify(claim)
        except VerificationResourceLimit as ex:
            return {'status':'RESOURCE_INCOMPLETE','reason':str(ex),
                    'no_logical_conclusion':True}
        except RecursionError:
            return {'status':'RESOURCE_INCOMPLETE','reason':'VERIFICATION_RECURSION_LIMIT',
                    'no_logical_conclusion':True}
        except (LogicalError,KeyError,IndexError,TypeError,ValueError,sqlite3.Error) as ex:
            return {'status':'REJECTED','reason':str(ex) or type(ex).__name__}
    def _verify(self,claim):
        require(isinstance(claim,dict) and claim.get('logic') in ('INTUITIONISTIC_FIRST_ORDER','CLASSICAL_FIRST_ORDER'),'UNSUPPORTED_LOGIC_SYSTEM')
        signature=Signature(claim['signature']);ctx=ident(claim.get('context','USER_ASSUMPTIONS'))
        require(isinstance(claim['premises'],dict),'PREMISES_MUST_BE_MAP')
        roots={ident(k):signature.formula(v) for k,v in claim['premises'].items()}
        require(isinstance(claim['steps'],list) and len(claim['steps'])<=10000,'STEP_BUDGET_OR_SHAPE')
        require(len(claim['steps'])>0,'EMPTY_PROOF')
        admitted=self._admitted();seen={};opened={};trace=[]
        for i,step in enumerate(claim['steps']):
            require(isinstance(step,dict),'BAD_STEP');sid=ident(step['id'])
            require(sid not in seen,'DUPLICATE_STEP_ID')
            rule=ident(step['rule']);require(rule in admitted,'RULE_NOT_ADMITTED:'+rule)
            sf=signature.formula(step['formula'])
            require(step.get('context',ctx)==ctx,'CROSS_CONTEXT_PROOF')
            depids=step.get('deps',[])
            require(isinstance(depids,list) and len(set(depids))==len(depids),'DUPLICATE_DEPENDENCIES')
            require(all(isinstance(d,str) and d in seen for d in depids),'FORWARD_OR_MISSING_DEPENDENCY')
            deps=[seen[d] for d in depids]; supp=frozenset().union(*(d.support for d in deps)); arity=len(deps)
            def ar(n):require(arity==n,'WRONG_RULE_ARITY:'+rule)
            def target(f):require(alpha_eq(sf,f),'WRONG_RULE_CONCLUSION:'+rule)
            def getassm():
                aid=ident(step['assumption_id']);require(aid in opened,'UNKNOWN_LOCAL_ASSUMPTION')
                require(('local',aid) in supp,'ASSUMPTION_NOT_USED_BY_BRANCH')
                return aid,opened[aid]
            if rule=='PREMISE':
                ar(0);pid=ident(step['premise_id']);require(pid in roots,'UNDECLARED_PREMISE');target(roots[pid]);supp=frozenset({('root',pid)})
            elif rule=='ASSUME':
                ar(0);opened[sid]=sf;supp=frozenset({('local',sid)})
            elif rule=='TOP_I':ar(0);target(('top',));supp=frozenset()
            elif rule=='AND_I':ar(2);target(('and',deps[0].formula,deps[1].formula))
            elif rule in ('AND_EL','AND_ER'):
                ar(1);f=deps[0].formula;require(f[0]=='and','EXPECTED_CONJUNCTION');target(f[1 if rule=='AND_EL' else 2])
            elif rule=='IMP_E':
                ar(2);f=deps[0].formula;require(f[0]=='imp' and alpha_eq(f[1],deps[1].formula),'IMPLICATION_MISMATCH');target(f[2])
            elif rule=='IMP_I':
                ar(1);aid,af=getassm();target(('imp',af,deps[0].formula));supp=supp-{('local',aid)}
            elif rule=='OR_IL':ar(1);require(sf[0]=='or','EXPECTED_DISJUNCTION');require(alpha_eq(sf[1],deps[0].formula),'LEFT_DISJUNCT_MISMATCH')
            elif rule=='OR_IR':ar(1);require(sf[0]=='or','EXPECTED_DISJUNCTION');require(alpha_eq(sf[2],deps[0].formula),'RIGHT_DISJUNCT_MISMATCH')
            elif rule=='OR_E':
                ar(3);or_f=deps[0].formula;require(or_f[0]=='or','EXPECTED_DISJUNCTION');la=ident(step['left_assumption_id']);ra=ident(step['right_assumption_id'])
                require(la!=ra and la in opened and ra in opened,'INVALID_BRANCH_ASSUMPTIONS')
                require(alpha_eq(opened[la],or_f[1]) and alpha_eq(opened[ra],or_f[2]),'BRANCH_ASSUMPTION_MISMATCH')
                require(('local',la) in deps[1].support and ('local',ra) in deps[2].support,'BRANCH_ASSUMPTION_NOT_USED')
                require(('local',ra) not in deps[1].support and ('local',la) not in deps[2].support,'INTERMINGLED_BRANCHES')
                require(('local',la) not in deps[0].support and ('local',ra) not in deps[0].support,'DISJUNCTION_DEPENDS_ON_BRANCH')
                target(deps[1].formula);require(alpha_eq(deps[1].formula,deps[2].formula),'BRANCH_RESULTS_DIFFER')
                supp=supp-{('local',la),('local',ra)}
            elif rule=='NOT_E':
                ar(2);f=deps[1].formula;require(f[0]=='not' and alpha_eq(f[1],deps[0].formula),'NEGATION_MISMATCH');target(('bot',))
            elif rule=='NOT_I':
                ar(1);aid,af=getassm();require(deps[0].formula[0]=='bot','NO_CONTRADICTION');target(('not',af));supp=supp-{('local',aid)}
            elif rule=='BOT_E':ar(1);require(deps[0].formula[0]=='bot','EXPECTED_BOTTOM')
            elif rule=='FORALL_E':
                ar(1);f=deps[0].formula;require(f[0]=='forall','EXPECTED_UNIVERSAL');t=signature.term(step['term']);target(subst(f[2],f[1],t))
            elif rule=='FORALL_I':
                ar(1);require(sf[0]=='forall','EXPECTED_UNIVERSAL');target(sf)
                require(alpha_eq(deps[0].formula,sf[2]),'UNIVERSAL_BODY_MISMATCH')
                x=(sf[1][1],sf[1][2]);require(all(x not in free_vars(roots[z[1]] if z[0]=='root' else opened[z[1]]) for z in supp),'UNIVERSAL_VARIABLE_IN_OPEN_ASSUMPTION')
            elif rule=='EXISTS_I':
                ar(1);require(sf[0]=='exists','EXPECTED_EXISTENTIAL');t=signature.term(step['term']);require(t[-1]==sf[1][-1],'EXISTENTIAL_WITNESS_SORT_MISMATCH');target(sf)
                require(alpha_eq(deps[0].formula,subst(sf[2],sf[1],t)),'EXISTENTIAL_WITNESS_MISMATCH')
            elif rule=='EXISTS_E':
                ar(2);ef=deps[0].formula;require(ef[0]=='exists','EXPECTED_EXISTENTIAL')
                aid,af=getassm();w=signature.term(step['eigen']);require(w[0]=='eigen','EXISTENTIAL_EIGEN_REQUIRED')
                require(w[-1]==ef[1][-1],'EIGEN_SORT_MISMATCH')
                require(alpha_eq(af,subst(ef[2],ef[1],w)),'EXISTENTIAL_BRANCH_WITNESS_MISMATCH')
                require(('local',aid) not in deps[0].support,'EXISTENTIAL_DEPENDS_ON_WITNESS_BRANCH')
                require(not (eigens(ef)|eigens(sf))&{(w[1],w[2])},'EIGEN_ESCAPES_CONCLUSION_OR_EXISTENTIAL')
                target(deps[1].formula);supp=supp-{('local',aid)}
                for z in supp:
                    context_formula=roots[z[1]] if z[0]=='root' else opened[z[1]]
                    require((w[1],w[2]) not in eigens(context_formula),'EIGEN_IN_OPEN_ASSUMPTION')
            elif rule=='EQ_REFL':
                ar(0);require(sf[0]=='eq' and sf[1]==sf[2],'REFLEXIVITY_MISMATCH');supp=frozenset()
            elif rule=='EQ_SUBST':
                ar(2);ef=deps[0].formula;require(ef[0]=='eq','EXPECTED_EQUALITY')
                v=signature.term(step['variable']);require(v[0]=='var','EQUALITY_TEMPLATE_VARIABLE_REQUIRED')
                template=signature.formula(step['template']);require(v[-1]==ef[1][-1],'EQUALITY_TRANSPORT_SORT_MISMATCH')
                require(alpha_eq(deps[1].formula,subst(template,v,ef[1])),'EQUALITY_LEFT_INSTANCE_MISMATCH')
                require(alpha_eq(sf,subst(template,v,ef[2])),'EQUALITY_RIGHT_INSTANCE_MISMATCH')
            elif rule=='DNE':
                ar(1);require(claim['logic']=='CLASSICAL_FIRST_ORDER','DNE_CLASSICAL_ONLY')
                f=deps[0].formula;require(f[0]=='not' and f[1][0]=='not','EXPECTED_DOUBLE_NEGATION');target(f[1][1])
            else:raise LogicalError('UNIMPLEMENTED_ADMITTED_RULE:'+rule)
            seen[sid]=Judgement(sf,frozenset(supp))
            trace.append({'id':sid,'rule':rule,'formula':output(sf),'support':sorted([list(z) for z in supp])})
        goal=signature.formula(claim['goal']);last=seen[ident(claim.get('conclusion_id',claim['steps'][-1]['id']))]
        require(alpha_eq(goal,last.formula),'FINAL_GOAL_MISMATCH')
        require(not any(s[0]=='local' for s in last.support),'UNDISCHARGED_LOCAL_ASSUMPTION')
        used_roots=sorted(s[1] for s in last.support)
        return {'status':'CERTIFIED_DERIVATION','logic_system':claim['logic'],'context':ctx,
                'conditional_on_premises':True,'root_premises_used':used_roots,
                'steps_checked':len(trace),'proof_hash':digest(claim),
                'signature_hash':digest(signature.obj),'proof_trace':trace,
                'world_truth_asserted':False}

if __name__=='__main__':
    import sys
    checker=FOLKernel()
    for raw in sys.stdin:
        if raw.strip():
            try:print(canonical(checker.verify(json.loads(raw))))
            except (ValueError,TypeError) as ex:print(canonical({'status':'REJECTED','reason':str(ex)}))
