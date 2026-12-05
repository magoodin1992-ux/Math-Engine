"""E02 verifier: independently re-evaluates scoped mathematical certificates.

No proof is trusted from the caller. Source-pinned LC replays logical steps;
this checker separately checks the exact fixed rule family and premise policy.
For other families this uses separately implemented evaluators or witnesses.
"""
from __future__ import annotations
from fractions import Fraction
from math import isqrt
from .e02_foundations import E02Error,must,shape,rational,out_rat,validate_theory,name

def _ind_type(term,th,ctx):
    op=term[0]
    if op=='nat':must(len(term)==2 and type(term[1]) is int and 0<=term[1]<=32,'E02_INDEPENDENT_NAT');return ['base','Nat']
    if op=='const':must(len(term)==2 and term[1] in th['constants'],'E02_INDEPENDENT_CONST');return th['constants'][term[1]]
    if op=='var':must(len(term)==2 and term[1] in ctx,'E02_INDEPENDENT_VAR');return ctx[term[1]]
    if op=='lambda':
        must(len(term)==4 and term[1] not in ctx,'E02_INDEPENDENT_BINDER')
        return ['pi',term[1],term[2],_ind_type(term[3],th,{**ctx,term[1]:term[2]})]
    if op=='apply':
        f=_ind_type(term[1],th,ctx);a=_ind_type(term[2],th,ctx)
        must(f[0]=='pi' and f[2]==a,'E02_INDEPENDENT_APPLICATION')
        return _ind_ty_sub(f[3],f[1],term[2])
    if op=='repeat':
        must(term[1] in th['families'] and _ind_type(term[2],th,ctx)==['base','Nat'] and
             _ind_type(term[3],th,ctx)==['base',th['families'][term[1]]],'E02_INDEPENDENT_REPEAT')
        return ['family',term[1],term[2]]
    if op=='vector':
        must(type(term[2]) is list and len(term[2])<=32 and term[1] in th['families'],'E02_INDEPENDENT_VECTOR')
        must(all(_ind_type(e,th,ctx)==['base',th['families'][term[1]]] for e in term[2]),'E02_INDEPENDENT_VEC_ELEMENT')
        return ['family',term[1],['nat',len(term[2])]]
    raise E02Error('E02_INDEPENDENT_UNKNOWN_TERM')

def _ind_term_sub(term,var,new):
    op=term[0]
    if op=='var':return new if term[1]==var else term
    if op in ('nat','const'):return term
    if op=='lambda':
        if term[1]==var:return term
        must(term[1] not in _ind_fv(new),'E02_INDEPENDENT_CAPTURE')
        return ['lambda',term[1],term[2],_ind_term_sub(term[3],var,new)]
    if op=='apply':return ['apply',_ind_term_sub(term[1],var,new),_ind_term_sub(term[2],var,new)]
    if op=='repeat':return ['repeat',term[1],_ind_term_sub(term[2],var,new),_ind_term_sub(term[3],var,new)]
    if op=='vector':return ['vector',term[1],[_ind_term_sub(x,var,new) for x in term[2]]]
    raise E02Error('E02_INDEPENDENT_SUB_TERM')

def _ind_fv(term):
    if term[0]=='var':return {term[1]}
    if term[0]=='lambda':return _ind_fv(term[3])-{term[1]}
    if term[0] in ('const','nat'):return set()
    if term[0]=='apply':return _ind_fv(term[1])|_ind_fv(term[2])
    if term[0]=='repeat':return _ind_fv(term[2])|_ind_fv(term[3])
    if term[0]=='vector':return set().union(*(_ind_fv(x) for x in term[2])) if term[2] else set()
    raise E02Error('E02_INDEPENDENT_FREE_VAR')

def _ind_ty_sub(ty,var,arg):
    if ty[0]=='family':return ['family',ty[1],_ind_term_sub(ty[2],var,arg)]
    if ty[0]=='pi':
        must(ty[1] not in _ind_fv(arg),'E02_INDEPENDENT_PI_CAPTURE')
        return ['pi',ty[1],_ind_ty_sub(ty[2],var,arg),_ind_ty_sub(ty[3],var,arg)]
    return ty

def _ind_eval(term,environment):
    op=term[0]
    if op=='nat':return ('NAT',term[1])
    if op=='const':return ('CON',term[1])
    if op=='var':must(term[1] in environment,'E02_INDEPENDENT_FREE_TERM');return environment[term[1]]
    if op=='lambda':return ('CLOSURE',term[1],term[3],environment.copy())
    if op=='apply':
        f=_ind_eval(term[1],environment);a=_ind_eval(term[2],environment)
        must(f[0]=='CLOSURE','E02_INDEPENDENT_NONFUNCTION')
        return _ind_eval(f[2],{**f[3],f[1]:a})
    if op=='repeat':
        n=_ind_eval(term[2],environment);must(n[0]=='NAT' and n[1]<=32,'E02_INDEPENDENT_REPEAT_NUMBER')
        val=_ind_eval(term[3],environment)
        return ('VEC',term[1],tuple(val for _ in range(n[1])))
    if op=='vector':return ('VEC',term[1],tuple(_ind_eval(x,environment) for x in term[2]))
    raise E02Error('E02_INDEPENDENT_EVAL')

def _ind_encode(v):
    if v[0]=='NAT':return ['nat',v[1]]
    if v[0]=='CON':return ['const',v[1]]
    if v[0]=='VEC':return ['vector',v[1],[_ind_encode(x) for x in v[2]]]
    raise E02Error('E02_INDEPENDENT_OPEN_CLOSURE')

def _ind_set(task):
    carrier=task['carrier'];must(len(set(carrier))==len(carrier),'E02_INDEPENDENT_DUP_CARRIER')
    def run(e):
        if e[0]=='literal':
            must(len(e)==2 and len(set(e[1]))==len(e[1]) and all(item in carrier for item in e[1]),'E02_INDEPENDENT_LITERAL')
            return [x for x in carrier if x in e[1]]
        if e[0]=='complement':return [x for x in carrier if x not in run(e[1])]
        a=run(e[1]);b=run(e[2])
        if e[0]=='union':return [x for x in carrier if x in a or x in b]
        if e[0]=='intersect':return [x for x in carrier if x in a and x in b]
        if e[0]=='difference':return [x for x in carrier if x in a and x not in b]
        raise E02Error('E02_INDEPENDENT_SET_OP')
    a=run(task['left']);b=run(task['right']);rel=task['relation']
    if rel=='equal':good=all(x in a for x in b) and all(x in b for x in a);bad=[x for x in carrier if (x in a)!=(x in b)]
    elif rel=='subset':good=all(x in b for x in a);bad=[x for x in carrier if x in a and x not in b]
    elif rel=='disjoint':good=all(x not in b for x in a);bad=[x for x in carrier if x in a and x in b]
    else:raise E02Error('E02_INDEPENDENT_SET_REL')
    return good,sorted(a),sorted(b),sorted(bad)[0] if bad else None

def _ind_algebra(tree,group):
    # Compute words using a separate iterative stack walk, then reduce.
    stack=[(tree,1)];flat=[]
    while stack:
        node,sign=stack.pop()
        op=node[0]
        if op=='one':continue
        if op=='gen':flat.append((node[1],sign));continue
        if op=='inv':
            must(group=='GROUP','E02_INDEPENDENT_UNLICENSED_INVERSE')
            stack.append((node[1],-sign));continue
        must(op=='mul','E02_INDEPENDENT_NOT_MUL')
        if sign==1:stack.extend(((node[2],sign),(node[1],sign)))
        else:stack.extend(((node[1],sign),(node[2],sign)))
    if group=='COMMUTATIVE_MONOID':return sorted(flat)
    if group=='MONOID':return flat
    reduced=[]
    for letter in flat:
        if reduced and reduced[-1]==(letter[0],-letter[1]):reduced.pop()
        else:reduced.append(letter)
    return reduced



def _ind_map(t):
    domain=t['domain'];codomain=t['codomain'];m=t['mapping'];property=t['property']
    must(type(m) is dict and len(domain)==len(set(domain)) and set(m)==set(domain) and
         all(y in codomain for y in m.values()),'E02_INDEPENDENT_MAP_CONTRACT')
    collisions=[]
    for a in domain:
        for b in domain:
            if a!=b and domain.index(a)<domain.index(b) and m[a]==m[b]:collisions.append((a,b))
    missing=[x for x in codomain if not any(v==x for v in m.values())]
    injective=not collisions;surjective=not missing
    holds={'injective':injective,'surjective':surjective,'bijective':injective and surjective}[property]
    if property=='surjective' and not surjective:w={'type':'missing','output':missing[0]}
    elif collisions:w={'type':'collision','inputs':list(collisions[0]),'output':m[collisions[0][0]]}
    elif missing:w={'type':'missing','output':missing[0]}
    else:w=None
    return holds,None if holds else w

def _ind_relation(t):
    c=t['carrier'];rows=t['edges'];p=t['property'];edges=set(tuple(v) for v in rows)
    must(len(edges)==len(rows) and all(a in c and b in c for a,b in edges),'E02_INDEPENDENT_REL_DOMAIN')
    if p=='reflexive':fails=[[x,x] for x in c if (x,x) not in edges]
    elif p=='symmetric':fails=[[x,y] for x,y in sorted(edges) if (y,x) not in edges]
    else:
        fails=[[a,b,c] for a,b in sorted(edges) for u,c in sorted(edges) if b==u and (a,c) not in edges]
    return len(fails)==0, fails[0] if fails else None

def _ind_ring(expr,commutative,allow_neg):
    def expand(t):
        op=t[0]
        if op=='zero':return {}
        if op=='one':return {():1}
        if op=='gen':return {(t[1],):1}
        if op=='neg':
            must(allow_neg,'E02_INDEPENDENT_RING_NEGATION')
            return {word:-v for word,v in expand(t[1]).items()}
        must(op in ('add','mul'),'E02_INDEPENDENT_RING_OP')
        x=expand(t[1]);y=expand(t[2]);acc={}
        if op=='add':
            for word,v in x.items():acc[word]=acc.get(word,0)+v
            for word,v in y.items():acc[word]=acc.get(word,0)+v
        else:
            for a,u in x.items():
                for b,v in y.items():
                    word=tuple(sorted(a+b)) if commutative else a+b
                    acc[word]=acc.get(word,0)+u*v
        must(len(acc)<=500,'E02_INDEPENDENT_RING_RESOURCE')
        return {word:v for word,v in acc.items() if v}
    return [[v,list(word)] for word,v in sorted(expand(expr).items())]

def _ind_partial(task,result):
    op=task['operation'];branch=task['branch'];arg=task['argument']
    if op=='reciprocal':
        must(branch=='exact_rational','E02_INDEPENDENT_RECIP_BRANCH')
        x=rational(arg)
        if x==0:must(result['status']=='UNDEFINED_ZERO_DENOMINATOR' and result['defined'] is False,'E02_RECIP_UNDEFINED_FALSE')
        else:must(result['status']=='CERTIFIED_DEFINED_VALUE' and result['defined'] is True and rational(result['value'])*x==1,'E02_RECIP_WITNESS_FALSE')
    elif op=='principal_sqrt':
        must(branch=='principal_real','E02_INDEPENDENT_SQRT_BRANCH')
        x=rational(arg)
        if x<0:must(result['status']=='UNDEFINED_OUTSIDE_REAL_DOMAIN' and result['defined'] is False,'E02_SQRT_FALSE_UNDEFINED')
        elif result['status']=='CERTIFIED_DEFINED_VALUE':
            y=rational(result['value']);must(y>=0 and y*y==x and result['defined'] is True,'E02_SQRT_WRONG_BRANCH_OR_VALUE')
        else:
            must(result['status']=='UNKNOWN_EXACT_ROOT' and result['defined'] is True and result.get('no_exact_claim') is True,'E02_SQRT_FALSE_UNKNOWN')
            must(isqrt(x.numerator)**2 != x.numerator or isqrt(x.denominator)**2 != x.denominator,'E02_SQRT_MISSED_SQUARE')
    elif op=='matrix_inverse':
        must(branch=='exact_rational','E02_INDEPENDENT_MATRIX_BRANCH')
        a=[[rational(v) for v in row] for row in arg];n=len(a)
        if result['status']=='CERTIFIED_DEFINED_VALUE':
            b=[[rational(v) for v in row] for row in result['value']]
            must(len(b)==n and all(len(row)==n for row in b),'E02_INDEPENDENT_MATRIX_SHAPE')
            for i in range(n):
                for j in range(n):
                    must(sum((a[i][k]*b[k][j] for k in range(n)),Fraction(0))==int(i==j),'E02_INDEPENDENT_MATRIX_NOT_INVERSE')
        else:
            must(result['status']=='UNDEFINED_SINGULAR_MATRIX' and result['defined'] is False,'E02_INDEPENDENT_SINGULAR_CLAIM')
            # Independent determinant computation using Leibniz expansion (small n).
            from itertools import permutations
            det=Fraction(0)
            for perm in permutations(range(n)):
                inversions=sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
                p=Fraction((-1)**inversions)
                for i,j in enumerate(perm):p*=a[i][j]
                det+=p
            must(det==0,'E02_INDEPENDENT_FALSE_SINGULAR')
    else:raise E02Error('E02_INDEPENDENT_PARTIAL_OP')

def check(task,result,claim,kernels):
    must(type(result) is dict and type(task) is dict and task.get('kind') in ('dependent','logic','sets','finite_map','finite_relation','algebra','partial'),'E02_INDEPENDENT_SHAPE')
    kind=task['kind']
    if kind=='dependent':
        shape(task,('kind','theory','term','expected_type'),'E02_DEP_TASK_SHAPE')
        shape(result,('status','type','normal_form','scope'),'E02_DEP_RESULT_SHAPE')
        must(result['scope']=='BOUNDED_DEPENDENT_FINITE_VECTOR_FRAGMENT','E02_FALSE_TYPE_SCOPE')
        th=task['theory'];validate_theory(th);ty=_ind_type(task['term'],th,{})
        must(ty==task['expected_type']==result.get('type') and result.get('status')=='CERTIFIED_TYPED_CONSTRUCTION','E02_INDEPENDENT_TYPE_FALSE')
        must(_ind_encode(_ind_eval(task['term'],{}))==result.get('normal_form'),'E02_INDEPENDENT_NORMAL_FALSE')
        must(claim is None,'E02_SPURIOUS_LOGIC_CLAIM')
    elif kind=='logic':
        policy=task['logic'];rule=task['rule']
        shape(task,('kind','logic','signature','proposition','rule'),'E02_LOGIC_TASK_SHAPE')
        if policy=='INTUITIONISTIC_FIRST_ORDER' and rule in ('excluded_middle','double_negation'):
            must(result=={'status':'UNKNOWN_IN_INTUITIONISTIC_FRAGMENT','no_mathematical_conclusion':True} and claim is None,'E02_INTUITIONISTIC_CLASSICAL_LEAK')
        else:
            shape(result,('status','goal','root_premises_used','native_proof_hash','scope','checker'),'E02_LOGIC_RESULT_SHAPE')
            must(result['scope']==policy and result['checker']=='LC_FOL_V37_PINNED','E02_LOGIC_SCOPE_FORGED')
            must(result['status']==('PROVEN_CONDITIONAL' if rule=='double_negation' else 'PROVEN_CLOSED'),'E02_LOGIC_STATUS_FORGED')
            must(type(claim) is dict and claim['logic']==policy,'E02_LOGIC_POLICY_MISMATCH')
            chk=kernels.logic_kernel.verify(claim)
            must(chk.get('status')=='CERTIFIED_DERIVATION' and chk['root_premises_used']==result['root_premises_used'],'E02_INDEPENDENT_NATIVE_LOGIC_REJECTED')
            must(claim['goal']==result['goal'] and chk['proof_hash']==result['native_proof_hash'],'E02_LOGIC_TAMPERED')
            # Explicit rule-specific structural policy prevents re-labelling arbitrary proofs.
            last=claim['steps'][-1];must(last['formula']==claim['goal'],'E02_LOGIC_LAST_NOT_GOAL')
            if rule=='excluded_middle':
                must(last['rule']=='DNE' and policy=='CLASSICAL_FIRST_ORDER' and len(claim['steps'])==9 and not claim['premises'] and
                     claim['goal']==['or',task['proposition'],['not',task['proposition']]],'E02_INDEPENDENT_EM_SHAPE')
            elif rule=='identity':must(last['rule']=='IMP_I' and claim['goal']==['imp',task['proposition'],task['proposition']] and not claim['premises'],'E02_INDEPENDENT_ID_SHAPE')
            else:must(last['rule']=='DNE' and policy=='CLASSICAL_FIRST_ORDER' and claim['premises']=={'double_negation_premise':['not',['not',task['proposition']]]},'E02_INDEPENDENT_DNE_SHAPE')
    elif kind=='sets':
        shape(task,('kind','sort','carrier','left','relation','right'),'E02_SET_TASK_SHAPE')
        shape(result,('status','holds','left','right','counterexample','scope'),'E02_SET_RESULT_SHAPE')
        must(result['scope']=='DECLARED_FINITE_CARRIER_ONLY','E02_SET_SCOPE_FORGED')
        good,a,b,witness=_ind_set(task)
        must(result['holds']==good and result['left']==a and result['right']==b and result['counterexample']==witness,'E02_INDEPENDENT_SET_FALSE')
        must(result['status']==('PROVEN_IN_DECLARED_FINITE_MODEL' if good else 'REFUTED_IN_DECLARED_FINITE_MODEL') and claim is None,'E02_SET_SCOPE_INVALID')
    elif kind in ('finite_map','finite_relation'):
        if kind=='finite_map':
            shape(task,('kind','domain_sort','codomain_sort','domain','codomain','mapping','property'),'E02_IND_MAP_TASK')
            must(task['property'] in ('injective','surjective','bijective') and
                 type(task['domain_sort']) is str and type(task['codomain_sort']) is str,'E02_IND_MAP_TYPE')
            holds,witness=_ind_map(task);scope='DECLARED_FINITE_TOTAL_FUNCTION'
        else:
            shape(task,('kind','sort','carrier','edges','property'),'E02_IND_REL_TASK')
            must(task['property'] in ('reflexive','symmetric','transitive'),'E02_IND_REL_PROPERTY')
            holds,witness=_ind_relation(task);scope='DECLARED_FINITE_BINARY_RELATION'
        shape(result,('status','holds','witness','scope'),'E02_IND_FINITE_RESULT_SHAPE')
        must(result['scope']==scope and result['holds']==holds and result['witness']==witness and claim is None,
             'E02_IND_FINITE_PROOF_REJECTED')
        must(result['status']==('PROVEN_IN_DECLARED_FINITE_MODEL' if holds else 'REFUTED_IN_DECLARED_FINITE_MODEL'),
             'E02_IND_FINITE_STATUS_FORGED')
    elif kind=='algebra':
        shape(task,('kind','structure','generators','left','right'),'E02_ALGEBRA_TASK_SHAPE')
        shape(result,('status','normal_left','normal_right','scope'),'E02_ALGEBRA_RESULT_SHAPE')
        must(result['scope']=='UNIVERSAL_EQUATIONS_OF_DECLARED_ABSTRACT_STRUCTURE','E02_ALGEBRA_SCOPE_FORGED')
        structure=task['structure'];g=task['generators'];must(all(v in g for v in _gens(task['left'])+_gens(task['right'])),'E02_INDEPENDENT_ALGEBRA_UNKNOWN_SYMBOL')
        if structure in ('RING','COMMUTATIVE_RING','SEMIRING'):
            l=_ind_ring(task['left'],structure=='COMMUTATIVE_RING',structure!='SEMIRING')
            r=_ind_ring(task['right'],structure=='COMMUTATIVE_RING',structure!='SEMIRING')
        else:
            l=[list(x) for x in _ind_algebra(task['left'],structure)]
            r=[list(x) for x in _ind_algebra(task['right'],structure)]
        must(result['normal_left']==l and result['normal_right']==r,'E02_INDEPENDENT_ALGEBRA_FALSE_WORD')
        must(result['status']==('PROVEN_EQUATIONAL_IDENTITY' if l==r else 'FREE_STRUCTURE_COUNTERMODEL') and claim is None,'E02_INDEPENDENT_ALGEBRA_FALSE_CLAIM')
    else:
        shape(task,('kind','operation','argument','branch'),'E02_PARTIAL_TASK_SHAPE')
        expected=({'status','defined','scope'} if result['status'].startswith('UNDEFINED') else
                  {'status','defined','no_exact_claim','scope'} if result['status']=='UNKNOWN_EXACT_ROOT' else
                  {'status','defined','value','scope'})
        shape(result,expected,'E02_PARTIAL_RESULT_SHAPE')
        scope={'reciprocal':'EXACT_RATIONAL','principal_sqrt':'PRINCIPAL_REAL_BRANCH',
               'matrix_inverse':'EXACT_RATIONAL_MATRIX'}[task['operation']]
        must(result['scope']==scope,'E02_PARTIAL_SCOPE_FORGED')
        must(claim is None,'E02_PARTIAL_NO_LOGIC_PROOF');_ind_partial(task,result)
    return True

def _gens(x):
    if x[0]=='gen':return [x[1]]
    if x[0] in ('mul','add'):return _gens(x[1])+_gens(x[2])
    if x[0]=='neg':return _gens(x[1])
    if x[0]=='inv':return _gens(x[1])
    return []
