"""E01 independent scoped natural-deduction replay.

Distinct implementation from the immutable LC source verifier. This checks
support, substitution, discharge and final goal for E01's generated fragment;
LC remains the authoritative independent native kernel. Unknown rules fail closed.
"""
from __future__ import annotations
from .theory_packs import alpha_normalize

class SecondaryError(ValueError):pass

def must(p,why):
    if not p:raise SecondaryError(why)

def equal(a,b):return alpha_normalize(a)==alpha_normalize(b)

def term_free(t):
    if t[0]=='var':return {(t[1],t[2])}
    if t[0]=='fun':return set().union(*(term_free(x) for x in t[2])) if t[2] else set()
    return set()

def eigens_term(t):
    if t[0]=='eigen':return {(t[1],t[2])}
    if t[0]=='fun':return set().union(*(eigens_term(x) for x in t[2])) if t[2] else set()
    return set()

def free(f):
    op=f[0]
    if op=='pred':return set().union(*(term_free(t) for t in f[2])) if f[2] else set()
    if op=='eq':return term_free(f[1])|term_free(f[2])
    if op in ('top','bot'):return set()
    if op=='not':return free(f[1])
    if op in ('and','or','imp'):return free(f[1])|free(f[2])
    return free(f[2])-{(f[1][1],f[1][2])}

def eigens(f):
    op=f[0]
    if op=='pred':return set().union(*(eigens_term(t) for t in f[2])) if f[2] else set()
    if op=='eq':return eigens_term(f[1])|eigens_term(f[2])
    if op in ('top','bot'):return set()
    if op=='not':return eigens(f[1])
    if op in ('and','or','imp'):return eigens(f[1])|eigens(f[2])
    return eigens(f[2])

def binder_names(f):
    op=f[0]
    if op in ('pred','eq','top','bot'):return set()
    if op=='not':return binder_names(f[1])
    if op in ('and','or','imp'):return binder_names(f[1])|binder_names(f[2])
    return {(f[1][1],f[1][2])}|binder_names(f[2])

def term_replace(t,old,new):
    if t[0]=='var' and t==old:return new
    if t[0]=='fun':return ['fun',t[1],[term_replace(q,old,new) for q in t[2]]]
    return t

def rename_scope(f,old,new):
    op=f[0]
    if op=='pred':return ['pred',f[1],[term_replace(t,old,new) for t in f[2]]]
    if op=='eq':return ['eq',term_replace(f[1],old,new),term_replace(f[2],old,new)]
    if op in ('top','bot'):return f
    if op=='not':return ['not',rename_scope(f[1],old,new)]
    if op in ('and','or','imp'):return [op,rename_scope(f[1],old,new),rename_scope(f[2],old,new)]
    if f[1]==old:return f
    return [op,f[1],rename_scope(f[2],old,new)]

def _sort(term):
    if term[0] in ('var','eigen'):return term[2]
    # For a const/fun its sort must be supplied from a signature. Callers
    # validate using the separate checked signature before calling substitute.
    return None

def _typed_sub(f,old,new,sorts):
    tnew=_sort(new) if new[0] in ('var','eigen') else sorts.term(new)[-1]
    must(old[2]==tnew,'SUBSTITUTE_SORT')
    # substitute's extra sort check is implemented on the outer boundary.
    return substitute_unchecked(f,old,new)

def substitute_unchecked(f,old,new):
    op=f[0]
    if op=='pred':return ['pred',f[1],[term_replace(t,old,new) for t in f[2]]]
    if op=='eq':return ['eq',term_replace(f[1],old,new),term_replace(f[2],old,new)]
    if op in ('top','bot'):return f
    if op=='not':return ['not',substitute_unchecked(f[1],old,new)]
    if op in ('and','or','imp'):return [op,substitute_unchecked(f[1],old,new),substitute_unchecked(f[2],old,new)]
    binder,body=f[1],f[2]
    if binder==old or (old[1],old[2]) not in free(body):return f
    if (binder[1],binder[2]) in term_free(new):
        avoid=free(body)|binder_names(body)|term_free(new)|{(old[1],old[2])}
        k=0
        while ('_e01fresh'+str(k),binder[2]) in avoid:k+=1
        fresh=['var','_e01fresh'+str(k),binder[2]]
        body=rename_scope(body,binder,fresh);binder=fresh
    return [op,binder,substitute_unchecked(body,old,new)]

def replay(claim,sort_checker):
    must(type(claim) is dict and type(claim.get('steps')) is list and len(claim['steps'])<=200,'REPLAY_SHAPE')
    roots={k:v for k,v in claim['premises'].items()};seen={};opened={}
    # Exact rule semantics are independently reproduced for the E01 fragment.
    for row in claim['steps']:
        must(type(row) is dict and row['id'] not in seen,'STEP_ID')
        f=row['formula'];sort_checker.formula(f)
        ids=row.get('deps',[])
        must(type(ids) is list and len(set(ids))==len(ids) and all(id in seen for id in ids),'INVALID_DEPS')
        deps=[seen[d] for d in ids]
        support=set().union(*(d[1] for d in deps));rule=row['rule']
        def eq(x):must(equal(f,x),'SECONDARY_WRONG_CONCLUSION:'+rule)
        def ar(n):must(len(deps)==n,'SECONDARY_ARITY:'+rule)
        if rule=='PREMISE':
            ar(0);pid=row['premise_id'];must(pid in roots,'PREMISE_UNDECLARED');eq(roots[pid]);support={('root',pid)}
        elif rule=='ASSUME':
            ar(0);opened[row['id']]=f;support={('local',row['id'])}
        elif rule=='TOP_I':ar(0);eq(['top']);support=set()
        elif rule=='AND_I':ar(2);eq(['and',deps[0][0],deps[1][0]])
        elif rule in ('AND_EL','AND_ER'):
            ar(1);must(deps[0][0][0]=='and','NOT_AND');eq(deps[0][0][1 if rule=='AND_EL' else 2])
        elif rule=='IMP_E':
            ar(2);imp=deps[0][0];must(imp[0]=='imp' and equal(imp[1],deps[1][0]),'IMP_BAD_ANTECEDENT');eq(imp[2])
        elif rule=='IMP_I':
            ar(1);aid=row['assumption_id'];must(aid in opened and ('local',aid) in support,'IMP_LOCAL_NOT_USED');eq(['imp',opened[aid],deps[0][0]]);support.remove(('local',aid))
        elif rule=='FORALL_E':
            ar(1);prior=deps[0][0];must(prior[0]=='forall','FORALL_BAD_SOURCE');sort_checker.term(row['term'])
            eq(_typed_sub(prior[2],prior[1],row['term'],sort_checker))
        elif rule=='FORALL_I':
            ar(1);must(f[0]=='forall' and equal(deps[0][0],f[2]),'FORALL_BAD_GENERALIZATION')
            x=(f[1][1],f[1][2]);must(all(x not in free(roots[y] if t=='root' else opened[y]) for t,y in support),'FORALL_FREE_IN_CONTEXT')
        elif rule=='EQ_REFL':ar(0);must(f[0]=='eq' and f[1]==f[2],'NOT_REFLEXIVE');support=set()
        elif rule=='EQ_SUBST':
            ar(2);a=deps[0][0];must(a[0]=='eq','EQ_SOURCE_NOT_EQ');v=row['variable'];must(v[0]=='var','EQ_TEMPLATE_VAR')
            template=row['template'];sort_checker.formula(template)
            eq(_typed_sub(template,v,a[2],sort_checker))
            must(equal(deps[1][0],_typed_sub(template,v,a[1],sort_checker)),'EQ_LEFT_INVALID')
        elif rule=='EXISTS_I':
            ar(1);must(f[0]=='exists','EXISTS_TARGET');sort_checker.term(row['term'])
            must(equal(deps[0][0],_typed_sub(f[2],f[1],row['term'],sort_checker)),'EXISTS_WITNESS_INVALID')
        elif rule in ('OR_IL','OR_IR'):
            ar(1);must(f[0]=='or','OR_TARGET');must(equal(f[1 if rule=='OR_IL' else 2],deps[0][0]),'OR_SOURCE')
        else:raise SecondaryError('SECONDARY_UNSUPPORTED_RULE:'+str(rule))
        seen[row['id']]=(f,support)
    cid=claim.get('conclusion_id',claim['steps'][-1]['id'])
    must(cid in seen and equal(seen[cid][0],claim['goal']),'FINAL_GOAL_MISMATCH')
    final=seen[cid][1];must(all(t=='root' for t,_ in final),'OPEN_ASSUMPTION')
    return sorted(y for _,y in final)
