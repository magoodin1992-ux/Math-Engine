"""E02: data-driven bounded typed foundations; no new unlicensed axioms.

Five scoped families: dependent finite-vector construction, constructive/classical
native logic, finite set extensionality, abstract free equational theories, and
exact guarded partial functions. Submitted structures are never asserted as
external-world facts. The source-pinned Logic Engine checks logical proofs.
"""
from __future__ import annotations
from copy import deepcopy
from fractions import Fraction
from math import isqrt
import hashlib,json,re
from .core import envelope,CipherError

SCHEMA='MATH_ENGINE_E02_REQUEST_V1'; RESULT='MATH_ENGINE_E02_RESULT_V1'; PROOF='MATH_ENGINE_E02_PROOF_V1'
MAX_SIZE=12000
class E02Error(ValueError):pass
class E02Limit(E02Error):pass

def must(x,reason):
    if not x:raise E02Error(reason)
def shape(v,keys,reason):must(type(v) is dict and set(v)==set(keys),reason)
def canonical(v):return json.dumps(v,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(v):return hashlib.sha256(canonical(v).encode()).hexdigest()
def name(v):must(type(v) is str and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]{0,70}',v),'E02_IDENTIFIER');return v
def resource(v):
    must(len(canonical(v).encode())<=MAX_SIZE,'E02_INPUT_BYTE_LIMIT')
    try:envelope(v,max_nodes=2500,max_depth=45)
    except CipherError as ex:raise E02Limit('E02_INPUT_RESOURCE:'+str(ex)) from ex

def type_sub(ty,var,value):
    if ty[0]=='family':return ['family',ty[1],term_sub(ty[2],var,value)]
    if ty[0]=='pi':
        if ty[1]==var:return ty
        # E02 dependent binder uses explicit fresh convention checked at type boundary.
        must(ty[1] not in free_term(value),'E02_PI_CAPTURE');return ['pi',ty[1],type_sub(ty[2],var,value),type_sub(ty[3],var,value)]
    if ty[0]=='set':return ['set',type_sub(ty[1],var,value)]
    return ty

def free_term(t):
    if type(t) is not list or not t:return set()
    if t[0]=='var':return {t[1]}
    if t[0]=='lambda':return free_term(t[3])-{t[1]}
    return set().union(*(free_term(v) for v in t[1:] if type(v) is list)) if len(t)>1 else set()

def term_sub(t,var,value):
    if t[0]=='var':return deepcopy(value) if t[1]==var else t
    if t[0]=='lambda':
        if t[1]==var:return t
        must(t[1] not in free_term(value),'E02_LAMBDA_CAPTURE')
        return ['lambda',t[1],t[2],term_sub(t[3],var,value)]
    if t[0] in ('nat','const'):return t
    if t[0]=='apply':return ['apply',term_sub(t[1],var,value),term_sub(t[2],var,value)]
    if t[0]=='repeat':return ['repeat',t[1],term_sub(t[2],var,value),term_sub(t[3],var,value)]
    if t[0]=='vector':return ['vector',t[1],[term_sub(a,var,value) for a in t[2]]]
    raise E02Error('E02_BAD_TERM_SUB')

def checked_type(ty,th,ctx):
    must(type(ty) is list and ty,'E02_TYPE_SHAPE');op=ty[0]
    if op=='base':must(len(ty)==2 and ty[1] in th['sorts'],'E02_UNKNOWN_BASE_SORT');return
    if op=='family':
        must(len(ty)==3 and ty[1] in th['families'],'E02_UNKNOWN_FAMILY')
        must(infer(ty[2],th,ctx)==['base','Nat'],'E02_FAMILY_INDEX_TYPE');return
    if op=='pi':
        must(len(ty)==4 and name(ty[1]) and ty[1] not in ctx,'E02_PI_BINDER')
        checked_type(ty[2],th,ctx)
        checked_type(ty[3],th,{**ctx,ty[1]:ty[2]});return
    if op=='set':must(len(ty)==2,'E02_SET_TYPE');checked_type(ty[1],th,ctx);return
    raise E02Error('E02_TYPE_UNSUPPORTED:'+str(op))

def validate_theory(th):
    shape(th,('sorts','constants','families'),'E02_THEORY_SHAPE')
    must(type(th['sorts']) is list and 'Nat' in th['sorts'] and len(th['sorts'])<=24,'E02_SORTS')
    must(all(name(s) for s in th['sorts']) and len(set(th['sorts']))==len(th['sorts']),'E02_SORT_DUPLICATE')
    must(type(th['constants']) is dict and len(th['constants'])<=40,'E02_CONSTANTS')
    must(type(th['families']) is dict and len(th['families'])<=24,'E02_FAMILIES')
    for f,s in th['families'].items():name(f);must(s in th['sorts'],'E02_FAMILY_ELEMENT_SORT')
    for c,t in th['constants'].items():name(c);checked_type(t,th,{})

def infer(t,th,ctx):
    must(type(t) is list and t,'E02_TERM_SHAPE');op=t[0]
    if op=='nat':must(len(t)==2 and type(t[1]) is int and 0<=t[1]<=32,'E02_NAT_BUDGET');return ['base','Nat']
    if op=='const':must(len(t)==2 and t[1] in th['constants'],'E02_UNKNOWN_CONSTANT');return th['constants'][t[1]]
    if op=='var':must(len(t)==2 and t[1] in ctx,'E02_FREE_VARIABLE');return ctx[t[1]]
    if op=='lambda':
        must(len(t)==4 and name(t[1]) and t[1] not in ctx,'E02_LAMBDA_BINDER')
        checked_type(t[2],th,ctx)
        return ['pi',t[1],t[2],infer(t[3],th,{**ctx,t[1]:t[2]})]
    if op=='apply':
        must(len(t)==3,'E02_APPLY_ARITY')
        func=infer(t[1],th,ctx);arg=infer(t[2],th,ctx)
        must(func[0]=='pi' and func[2]==arg,'E02_APPLY_TYPE_MISMATCH')
        return type_sub(func[3],func[1],t[2])
    if op=='repeat':
        must(len(t)==4 and t[1] in th['families'],'E02_REPEAT_FAMILY')
        must(infer(t[2],th,ctx)==['base','Nat'],'E02_REPEAT_INDEX')
        must(infer(t[3],th,ctx)==['base',th['families'][t[1]]],'E02_REPEAT_ELEMENT')
        return ['family',t[1],t[2]]
    if op=='vector':
        must(len(t)==3 and t[1] in th['families'] and type(t[2]) is list and len(t[2])<=32,'E02_VECTOR_SHAPE')
        for el in t[2]:must(infer(el,th,ctx)==['base',th['families'][t[1]]],'E02_VECTOR_ELEMENT')
        return ['family',t[1],['nat',len(t[2])]]
    raise E02Error('E02_TERM_UNSUPPORTED:'+str(op))

def normalize(t):
    op=t[0]
    if op in ('nat','const','var'):return deepcopy(t)
    if op=='lambda':return ['lambda',t[1],t[2],t[3]]
    if op=='apply':
        fn=normalize(t[1]);arg=normalize(t[2]);must(fn[0]=='lambda','E02_NOT_REDUCIBLE')
        return normalize(term_sub(fn[3],fn[1],arg))
    if op=='repeat':
        n=normalize(t[2]);val=normalize(t[3]);must(n[0]=='nat','E02_SYMBOLIC_NORMAL_FORM_UNKNOWN')
        must(n[1]*(len(canonical(val))+4)<9000,'E02_NORMAL_FORM_RESOURCE_BUDGET')
        return ['vector',t[1],[deepcopy(val) for _ in range(n[1])]]
    if op=='vector':return ['vector',t[1],[normalize(a) for a in t[2]]]
    raise E02Error('E02_NORMALIZE_RULE')

def rational(v):
    must(type(v) is list and len(v)==3 and v[0]=='rat' and all(type(x) is int and abs(x)<10**8 for x in v[1:]),'E02_RATIONAL_SHAPE')
    must(v[2]!=0,'E02_INVALID_RATIONAL_DENOMINATOR')
    return Fraction(v[1],v[2])
def out_rat(q):return ['rat',q.numerator,q.denominator]

def matrix_inv(data):
    must(type(data) is list and 1<=len(data)<=4 and all(type(r) is list and len(r)==len(data) for r in data),'E02_MATRIX_DIMENSION')
    n=len(data);a=[[rational(x) for x in r]+[Fraction(int(i==j)) for j in range(n)] for i,r in enumerate(data)]
    for col in range(n):
        pivot=next((i for i in range(col,n) if a[i][col]!=0),None)
        if pivot is None:return None
        a[col],a[pivot]=a[pivot],a[col]
        scale=a[col][col];a[col]=[v/scale for v in a[col]]
        for row in range(n):
            if row!=col:
                c=a[row][col];a[row]=[v-c*w for v,w in zip(a[row],a[col])]
    return [[out_rat(x) for x in row[n:]] for row in a]

def word_normal(t,structure,generators):
    must(type(t) is list and t,'E02_ALGEBRA_TERM');op=t[0]
    if op=='one':must(len(t)==1,'E02_ID_ARITY');return []
    if op=='gen':must(len(t)==2 and t[1] in generators,'E02_UNKNOWN_GENERATOR');return [(t[1],1)]
    if op=='mul':must(len(t)==3,'E02_MUL_ARITY');seq=word_normal(t[1],structure,generators)+word_normal(t[2],structure,generators)
    elif op=='inv':
        must(len(t)==2 and structure=='GROUP','E02_INVERSE_NOT_LICENSED')
        seq=[(n,-e) for n,e in reversed(word_normal(t[1],structure,generators))]
    else:raise E02Error('E02_UNKNOWN_ALGEBRA_TERM')
    if structure=='COMMUTATIVE_MONOID':return sorted(seq)
    if structure=='GROUP':
        out=[]
        for n,e in seq:
            if out and out[-1]==(n,-e):out.pop()
            else:out.append((n,e))
        return out
    return seq


def ring_normal(t,structure,generators):
    """Exact canonical Z-polynomial in free associative/commutative ring.

    This is an equational-theory algorithm, not an assertion about external
    objects. A distinct normal form witnesses inequivalence in the free ring.
    """
    def poly(x):
        must(type(x) is list and x,'E02_RING_TERM')
        op=x[0]
        if op=='zero':must(len(x)==1,'E02_RING_ZERO_ARITY');return {}
        if op=='one':must(len(x)==1,'E02_RING_ONE_ARITY');return {():1}
        if op=='gen':must(len(x)==2 and x[1] in generators,'E02_RING_GENERATOR');return {(x[1],):1}
        if op=='neg':
            must(len(x)==2 and structure!='SEMIRING','E02_RING_NEG_UNLICENSED')
            return {k:-v for k,v in poly(x[1]).items()}
        must(op in ('add','mul') and len(x)==3,'E02_RING_OP')
        left=poly(x[1]);right=poly(x[2]);out={}
        if op=='add':
            for k,v in [*left.items(),*right.items()]:out[k]=out.get(k,0)+v
        else:
            for w,a in left.items():
                for z,b in right.items():
                    key=tuple(sorted((*w,*z))) if structure=='COMMUTATIVE_RING' else (*w,*z)
                    out[key]=out.get(key,0)+a*b
        must(len(out)<500,'E02_RING_POLYNOMIAL_BUDGET')
        return {k:v for k,v in out.items() if v}
    return [[v,list(k)] for k,v in sorted(poly(t).items()) if v]

def evaluate_sets(task):
    shape(task,('kind','sort','carrier','left','relation','right'),'E02_SET_TASK')
    name(task['sort']);carrier=task['carrier'];must(type(carrier) is list and len(carrier)<=48 and all(type(v) is str and name(v) for v in carrier) and len(set(carrier))==len(carrier),'E02_FINITE_CARRIER')
    def evalset(x):
        must(type(x) is list and x,'E02_SET_EXPR');op=x[0]
        if op=='literal':
            must(len(x)==2 and type(x[1]) is list and len(x[1])==len(set(x[1])) and set(x[1])<=set(carrier),'E02_INVALID_SET_LITERAL')
            return set(x[1])
        if op=='complement':must(len(x)==2,'E02_SET_COMPLEMENT');return set(carrier)-evalset(x[1])
        must(len(x)==3,'E02_SET_BINARY')
        a=evalset(x[1]);b=evalset(x[2]);must(op in ('union','intersect','difference'),'E02_SET_OPERATION')
        return {'union':lambda:a|b,'intersect':lambda:a&b,'difference':lambda:a-b}[op]()
    a=evalset(task['left']);b=evalset(task['right'])
    rel=task['relation'];must(rel in ('equal','subset','disjoint'),'E02_SET_RELATION')
    valid={'equal':a==b,'subset':a<=b,'disjoint':not bool(a&b)}[rel]
    witness=sorted((a^b) if rel=='equal' else (a-b) if rel=='subset' else (a&b))
    return {'holds':valid,'left':sorted(a),'right':sorted(b),'counterexample':witness[0] if not valid else None,
            'scope':'DECLARED_FINITE_CARRIER_ONLY'}


def finite_carrier(values):
    must(type(values) is list and len(values)<=48 and len(values)==len(set(values)) and
         all(type(x) is str and name(x) for x in values),'E02_FINITE_DOMAIN')
    return values

def evaluate_finite_map(t):
    shape(t,('kind','domain_sort','codomain_sort','domain','codomain','mapping','property'),'E02_FINITE_MAP_SHAPE')
    name(t['domain_sort']);name(t['codomain_sort'])
    domain=finite_carrier(t['domain']);codomain=finite_carrier(t['codomain'])
    f=t['mapping'];must(type(f) is dict and set(f)==set(domain) and set(f.values())<=set(codomain),'E02_FINITE_MAP_TOTAL')
    prop=t['property'];must(prop in ('injective','surjective','bijective'),'E02_FINITE_MAP_PROPERTY')
    collisions=next(((a,b) for i,a in enumerate(domain) for b in domain[i+1:] if f[a]==f[b]),None)
    missing=next((y for y in codomain if y not in set(f.values())),None)
    holds=(collisions is None if prop=='injective' else missing is None if prop=='surjective'
           else collisions is None and missing is None)
    witness={'type':'collision','inputs':list(collisions),'output':f[collisions[0]]} if collisions else (
            {'type':'missing','output':missing} if missing is not None else None)
    if prop=='surjective' and missing is not None:witness={'type':'missing','output':missing}
    return {'status':'PROVEN_IN_DECLARED_FINITE_MODEL' if holds else 'REFUTED_IN_DECLARED_FINITE_MODEL',
            'holds':holds,'witness':None if holds else witness,'scope':'DECLARED_FINITE_TOTAL_FUNCTION'}

def evaluate_finite_relation(t):
    shape(t,('kind','sort','carrier','edges','property'),'E02_FINITE_REL_SHAPE')
    name(t['sort']);c=finite_carrier(t['carrier']);edges=t['edges']
    must(type(edges) is list and len(edges)<=48*48 and all(type(e) is list and len(e)==2 and all(x in c for x in e) for e in edges),'E02_FINITE_REL_EDGES')
    must(len(set(map(tuple,edges)))==len(edges),'E02_FINITE_REL_EDGE_DUPLICATE')
    prop=t['property'];must(prop in ('reflexive','symmetric','transitive'),'E02_FINITE_REL_PROPERTY')
    E=set(map(tuple,edges));fail=None
    if prop=='reflexive':fail=next(([x,x] for x in c if (x,x) not in E),None)
    if prop=='symmetric':fail=next(([a,b] for a,b in sorted(E) if (b,a) not in E),None)
    if prop=='transitive':fail=next(([a,b,d] for a,b in sorted(E) for v,d in sorted(E) if v==b and (a,d) not in E),None)
    holds=fail is None
    return {'status':'PROVEN_IN_DECLARED_FINITE_MODEL' if holds else 'REFUTED_IN_DECLARED_FINITE_MODEL',
            'holds':holds,'witness':fail,'scope':'DECLARED_FINITE_BINARY_RELATION'}

def build_logic(task,kernels):
    shape(task,('kind','logic','signature','proposition','rule'),'E02_LOGIC_TASK')
    must(task['logic'] in ('CLASSICAL_FIRST_ORDER','INTUITIONISTIC_FIRST_ORDER'),'E02_LOGIC_POLICY')
    sig=kernels.logic.Signature(task['signature']);p=kernels.logic.output(sig.formula(task['proposition']))
    must(task['rule'] in ('identity','excluded_middle','double_negation'),'E02_LOGIC_RULE')
    if task['rule']=='excluded_middle' and task['logic']!='CLASSICAL_FIRST_ORDER':
        return {'status':'UNKNOWN_IN_INTUITIONISTIC_FRAGMENT','no_mathematical_conclusion':True},None
    if task['rule']=='double_negation' and task['logic']!='CLASSICAL_FIRST_ORDER':
        return {'status':'UNKNOWN_IN_INTUITIONISTIC_FRAGMENT','no_mathematical_conclusion':True},None
    steps=[]
    def put(rule,formula,deps=(),**kw):
        row={'id':'s'+str(len(steps)+1),'rule':rule,'formula':formula,'deps':list(deps)};row.update(kw);steps.append(row);return row['id']
    if task['rule']=='identity':
        a=put('ASSUME',p);conclusion=['imp',p,p];last=put('IMP_I',conclusion,[a],assumption_id=a);roots={}
    elif task['rule']=='double_negation':
        n=['not',['not',p]];a=put('PREMISE',n,premise_id='double_negation_premise')
        last=put('DNE',p,[a]);conclusion=p;roots={'double_negation_premise':n}
    else:
        disj=['or',p,['not',p]];a=put('ASSUME',['not',disj]);b=put('ASSUME',p)
        c=put('OR_IL',disj,[b]);d=put('NOT_E',['bot'],[c,a]);e=put('NOT_I',['not',p],[d],assumption_id=b)
        f=put('OR_IR',disj,[e]);g=put('NOT_E',['bot'],[f,a]);h=put('NOT_I',['not',['not',disj]],[g],assumption_id=a)
        last=put('DNE',disj,[h]);conclusion=disj;roots={}
    claim={'logic':task['logic'],'signature':task['signature'],'context':'E02_LICENSED_LOGIC_POLICY',
           'premises':roots,'steps':steps,'goal':conclusion,'conclusion_id':last}
    result=kernels.logic_kernel.verify(claim)
    must(result.get('status')=='CERTIFIED_DERIVATION','E02_PINNED_LOGIC_REJECTED:'+str(result))
    must(result['root_premises_used']==sorted(roots),'E02_LOGIC_ROOT_SUPPORT')
    return {'status':'PROVEN_CONDITIONAL' if roots else 'PROVEN_CLOSED', 'goal':conclusion,
            'root_premises_used':result['root_premises_used'],'native_proof_hash':result['proof_hash'],
            'scope':task['logic'],'checker':'LC_FOL_V37_PINNED'},claim

def construct(task,kernels):
    must(type(task) is dict and type(task.get('kind')) is str,'E02_TASK_SHAPE')
    kind=task['kind']
    if kind=='dependent':
        shape(task,('kind','theory','term','expected_type'),'E02_DEPENDENT_TASK')
        th=task['theory'];validate_theory(th);ty=infer(task['term'],th,{})
        checked_type(task['expected_type'],th,{})
        must(ty==task['expected_type'],'E02_EXPECTED_TYPE_INCORRECT')
        normal=normalize(task['term'])
        must(infer(normal,th,{})==ty,'E02_NORMAL_TYPE_NOT_PRESERVED')
        return {'status':'CERTIFIED_TYPED_CONSTRUCTION','type':ty,'normal_form':normal,
                'scope':'BOUNDED_DEPENDENT_FINITE_VECTOR_FRAGMENT'},None
    if kind=='logic':return build_logic(task,kernels)
    if kind=='sets':
        res=evaluate_sets(task)
        return {'status':'PROVEN_IN_DECLARED_FINITE_MODEL' if res['holds'] else 'REFUTED_IN_DECLARED_FINITE_MODEL',**res},None
    if kind=='finite_map':return evaluate_finite_map(task),None
    if kind=='finite_relation':return evaluate_finite_relation(task),None
    if kind=='algebra':
        shape(task,('kind','structure','generators','left','right'),'E02_ALGEBRA_TASK')
        structure=task['structure'];must(structure in ('MONOID','COMMUTATIVE_MONOID','GROUP','RING','COMMUTATIVE_RING','SEMIRING'),'E02_ALGEBRA_STRUCTURE')
        gen=task['generators'];must(type(gen) is list and len(gen)<=30 and len(gen)==len(set(gen)) and all(name(g) for g in gen),'E02_GENERATORS')
        if structure in ('RING','COMMUTATIVE_RING','SEMIRING'):
            a=ring_normal(task['left'],structure,gen);b=ring_normal(task['right'],structure,gen)
        else:
            a=[list(z) for z in word_normal(task['left'],structure,gen)]
            b=[list(z) for z in word_normal(task['right'],structure,gen)]
        return {'status':'PROVEN_EQUATIONAL_IDENTITY' if a==b else 'FREE_STRUCTURE_COUNTERMODEL',
                'normal_left':a,'normal_right':b,
                'scope':'UNIVERSAL_EQUATIONS_OF_DECLARED_ABSTRACT_STRUCTURE'},None
    if kind=='partial':
        shape(task,('kind','operation','argument','branch'),'E02_PARTIAL_TASK')
        op=task['operation'];arg=task['argument'];branch=task['branch']
        must(op in ('reciprocal','principal_sqrt','matrix_inverse'),'E02_PARTIAL_OPERATION')
        if op=='matrix_inverse':
            must(branch=='exact_rational','E02_MATRIX_BRANCH')
            inv=matrix_inv(arg)
            return ({'status':'UNDEFINED_SINGULAR_MATRIX','defined':False,'scope':'EXACT_RATIONAL_MATRIX'} if inv is None else
                    {'status':'CERTIFIED_DEFINED_VALUE','defined':True,'value':inv,'scope':'EXACT_RATIONAL_MATRIX'}),None
        x=rational(arg)
        if op=='reciprocal':
            must(branch=='exact_rational','E02_RECIPROCAL_BRANCH')
            return ({'status':'UNDEFINED_ZERO_DENOMINATOR','defined':False,'scope':'EXACT_RATIONAL'} if x==0 else
                    {'status':'CERTIFIED_DEFINED_VALUE','defined':True,'value':out_rat(1/x),'scope':'EXACT_RATIONAL'}),None
        must(branch=='principal_real','E02_SQRT_BRANCH')
        if x<0:return {'status':'UNDEFINED_OUTSIDE_REAL_DOMAIN','defined':False,'scope':'PRINCIPAL_REAL_BRANCH'},None
        a=isqrt(x.numerator);b=isqrt(x.denominator)
        if a*a!=x.numerator or b*b!=x.denominator:
            return {'status':'UNKNOWN_EXACT_ROOT','defined':True,'no_exact_claim':True,'scope':'PRINCIPAL_REAL_BRANCH'},None
        return {'status':'CERTIFIED_DEFINED_VALUE','defined':True,'value':out_rat(Fraction(a,b)),'scope':'PRINCIPAL_REAL_BRANCH'},None
    raise E02Error('E02_UNKNOWN_KIND')

def operate(req,kernels,source_pins_hash):
    resource(req);must(type(req) is dict and req.get('schema')==SCHEMA,'E02_SCHEMA')
    action=req.get('action');must(action in ('submit','replay'),'E02_ACTION')
    if action=='submit':
        shape(req,('schema','action','task'),'E02_SUBMIT_SHAPE')
        task=req['task'];res,claim=construct(task,kernels)
        from .e02_independent import check
        check(task,res,claim,kernels)
        proof={'schema':PROOF,'task':deepcopy(task),'result':deepcopy(res),'native_claim':claim,
               'source_pins_sha256':source_pins_hash,'task_sha256':digest(task)}
        return {'schema':RESULT,'disposition':res['status'],'result':res,'proof':proof,
                'independent_replay':'E02_STRUCTURAL_CHECKER_V1','source_world_truth_claimed':False}
    shape(req,('schema','action','proof'),'E02_REPLAY_SHAPE')
    p=req['proof'];shape(p,('schema','task','result','native_claim','source_pins_sha256','task_sha256'),'E02_PROOF_SHAPE')
    must(p['schema']==PROOF and p['source_pins_sha256']==source_pins_hash and p['task_sha256']==digest(p['task']),'E02_PROOF_PIN_MISMATCH')
    from .e02_independent import check
    check(p['task'],p['result'],p['native_claim'],kernels)
    return {'schema':RESULT,'disposition':'INDEPENDENT_REPLAY_VERIFIED',
            'underlying_disposition':p['result']['status'],'source_world_truth_claimed':False}
