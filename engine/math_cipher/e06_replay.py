"""Independent E06 checker. Formal equality is proven by a finite tensor grid:
for Q-polynomials of known per-variable degree <= d, equality on d+1 distinct
rational values in each variable implies equality as a formal polynomial.
The checker does NOT call the E06 polynomial solver or its interpolation.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import product
import hashlib,json,re

class ReplayError(ValueError): pass

def ok(cond,reason):
    if not cond:raise ReplayError(reason)
def q(v):
    ok(type(v) is list and len(v)==2 and all(type(x) is int and abs(x).bit_length()<=384 for x in v) and v[1]!=0,'E06_REPLAY_BAD_RATIONAL')
    return Q(*v)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False,ensure_ascii=False)
def sha(x):return hashlib.sha256(canonical(x).encode()).hexdigest()
def degree(e):
    if e[0]=='const':return 0
    if e[0]=='var':return 1
    if e[0] in ('add','sub'):return max(degree(e[1]),degree(e[2]))
    if e[0]=='mul':return degree(e[1])+degree(e[2])
    if e[0]=='pow':return degree(e[1])*e[2]
    raise ReplayError('E06_REPLAY_UNSUPPORTED_OP')
def value(e,point,indices):
    op=e[0]
    if op=='const':return q(e[1])
    if op=='var':return point[indices[e[1]]]
    if op=='add':return value(e[1],point,indices)+value(e[2],point,indices)
    if op=='sub':return value(e[1],point,indices)-value(e[2],point,indices)
    if op=='mul':return value(e[1],point,indices)*value(e[2],point,indices)
    if op=='pow':return value(e[1],point,indices)**e[2]
    raise ReplayError('E06_REPLAY_UNSUPPORTED_OP')
def terms_ref(e,indices,n):
    zero=(0,)*n
    def add(a,b,sgn=1):
        z=a.copy()
        for k,x in b.items():z[k]=z.get(k,Q(0))+sgn*x
        return {k:v for k,v in z.items() if v}
    def prod(a,b):
        z={}
        for i,x in a.items():
            for j,y in b.items():
                k=tuple(u+v for u,v in zip(i,j));z[k]=z.get(k,Q(0))+x*y
        return {k:v for k,v in z.items() if v}
    op=e[0]
    if op=='const':return {zero:q(e[1])} if q(e[1]) else {}
    if op=='var':return {tuple(int(i==indices[e[1]]) for i in range(n)):Q(1)}
    if op=='add':return add(terms_ref(e[1],indices,n),terms_ref(e[2],indices,n))
    if op=='sub':return add(terms_ref(e[1],indices,n),terms_ref(e[2],indices,n),-1)
    if op=='mul':return prod(terms_ref(e[1],indices,n),terms_ref(e[2],indices,n))
    if op=='pow':
        out={zero:Q(1)};part=terms_ref(e[1],indices,n)
        for _ in range(e[2]):out=prod(out,part)
        return out
    raise ReplayError('E06_REPLAY_UNSUPPORTED_OP')
def monomials(n,d):return sorted((v for v in product(range(d+1),repeat=n) if sum(v)<=d),key=lambda p:(sum(p),p))
def normalize(t):
    ok(type(t) is dict and set(t)=={'kind','variables','expression','degree_bound','max_rounds'} and t['kind']=='discover_polynomial_normal_form','E06_REPLAY_TASK_SCHEMA')
    names=t['variables'];d=t['degree_bound'];r=t['max_rounds']
    ok(type(names) is list and 1<=len(names)<=3 and len(set(names))==len(names) and all(type(s) is str and re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,23}',s) for s in names),'E06_REPLAY_VARIABLES')
    ok(type(d) is int and 0<=d<=4 and type(r) is int and 1<=r<=40,'E06_REPLAY_BUDGET')
    used=[0]
    def parse(e,depth):
        used[0]+=1
        ok(type(e) is list and e and used[0]<=65 and depth<=12,'E06_REPLAY_TREE_BUDGET')
        if e[0]=='var':ok(len(e)==2 and e[1] in names,'E06_REPLAY_VAR')
        elif e[0]=='const':ok(len(e)==2,'E06_REPLAY_CONST');q(e[1])
        elif e[0] in ('add','sub','mul'):
            ok(len(e)==3,'E06_REPLAY_BINARY');parse(e[1],depth+1);parse(e[2],depth+1)
        elif e[0]=='pow':
            ok(len(e)==3 and type(e[2]) is int and 0<=e[2]<=5,'E06_REPLAY_POWER');parse(e[1],depth+1)
        else:raise ReplayError('E06_REPLAY_OPCODE')
    parse(t['expression'],0)
    ok(degree(t['expression'])<=8,'E06_REPLAY_DEGREE_GRID_BUDGET')
    return names,d

def ref_pattern(e,names):
    m={}
    def visit(x):
        if x[0]=='var':
            if x[1] not in m:m[x[1]]=len(m)
            return ['v',m[x[1]]]
        if x[0]=='const':return ['c',[q(x[1]).numerator,q(x[1]).denominator]]
        if x[0]=='pow':return ['pow',visit(x[1]),x[2]]
        return [x[0],visit(x[1]),visit(x[2])]
    return {'tree':visit(e),'declared_count':len(names),'used_count':len(m)}
def key(t):return 'e06:'+sha({'field':'Q','degree_bound':t['degree_bound'],'pattern':ref_pattern(t['expression'],t['variables'])})

def checked_terms(raw,n,d):
    ok(type(raw) is list and len(raw)<=40,'E06_REPLAY_TERMS')
    prev=(-1,())
    result={}
    for item in raw:
        ok(type(item) is list and len(item)==2 and type(item[0]) is list and len(item[0])==n,'E06_REPLAY_MONOMIAL')
        exp=tuple(item[0]);ok(all(type(i) is int and i>=0 for i in exp) and sum(exp)<=d,'E06_REPLAY_MONOMIAL_DEGREE')
        order=(sum(exp),exp);ok(order>prev,'E06_REPLAY_DUPLICATE_OR_UNSORTED_TERM')
        val=q(item[1]);ok(val!=0,'E06_REPLAY_ZERO_TERM');result[exp]=val;prev=order
    return result

def ev_terms(p,point):
    total=Q(0)
    for powers,c in p.items():
        factor=c
        for a,k in zip(point,powers):factor*=a**k
        total+=factor
    return total

def method_rename(old,new):
    def appears(e,arr):
        if e[0]=='var':
            if e[1] not in arr:arr.append(e[1])
        elif e[0]=='pow':appears(e[1],arr)
        elif e[0] in ('add','sub','mul'):appears(e[1],arr);appears(e[2],arr)
    before=[];after=[];appears(old['expression'],before);appears(new['expression'],after)
    ok(len(before)==len(after),'E06_REPLAY_METHOD_VAR_COUNT')
    mapping=dict(zip(before,after));return mapping

def replay(cert,*,allow_method=True):
    ok(type(cert) is dict and set(cert)=={'schema','task','task_sha256','result','proof'} and cert['schema']=='MATH_ENGINE_E06_CERTIFICATE_V1','E06_REPLAY_CERT_SCHEMA')
    t=cert['task'];ok(sha(t)==cert['task_sha256'],'E06_REPLAY_SOURCE_PIN')
    if t.get('kind')=='classify_fragment':
        from .e06_boundaries import replay_boundary
        return replay_boundary(cert)
    vars,d=normalize(t);indices={v:i for i,v in enumerate(vars)}
    result=cert['result'];proof=cert['proof']
    ok(type(proof) is dict and type(result) is dict,'E06_REPLAY_OUTPUT_SHAPE')
    if result.get('status')=='CERTIFIED_NOT_IN_DECLARED_POLYNOMIAL_BASIS':
        ok(set(result)=={'status','witness','basis_degree'} and result['basis_degree']==d,'E06_REPLAY_OBSTRUCTION_FIELDS')
        ok(proof=={'mode':'COEFFICIENT_OBSTRUCTION','trace':[]},'E06_REPLAY_OBSTRUCTION_PROOF')
        w=result['witness'];ok(type(w) is dict and set(w)=={'exponents','coefficient'},'E06_REPLAY_OBSTRUCTION_WITNESS')
        exps=w['exponents'];ok(type(exps) is list and len(exps)==len(vars) and all(type(i) is int and i>=0 for i in exps) and sum(exps)>d,'E06_REPLAY_FALSE_OUTSIDE_BASIS')
        actual=terms_ref(t['expression'],indices,len(vars))
        ok(actual.get(tuple(exps),Q(0))==q(w['coefficient']) and q(w['coefficient'])!=0,'E06_REPLAY_FALSE_COEFFICIENT_WITNESS')
        return {'schema':'MATH_ENGINE_E06_REPLAY_V1','disposition':'EXACT_E06_CERTIFICATE_VERIFIED','verified_kind':'FINITE_POLYNOMIAL_BASIS_OBSTRUCTION','independent_replay':True,'new_axioms':0}
    ok(result.get('status')=='CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY' and set(result)=={'status','normal_form','degree_bound','rounds','counterexamples'} and result['degree_bound']==d,'E06_REPLAY_IDENTITY_FIELDS')
    nf=checked_terms(result['normal_form'],len(vars),d)
    ok(type(result['rounds']) is int and 0<=result['rounds']<=t['max_rounds'] and type(result['counterexamples']) is int and result['counterexamples']>=0,'E06_REPLAY_COUNT_FIELDS')
    # Finite tensor grid gives an independent *formal* identity proof over Q.
    grid_d=max(degree(t['expression']),d)
    ok(grid_d<=8 and (grid_d+1)**len(vars)<=729,'E06_REPLAY_GRID_BUDGET')
    for tup in product(range(grid_d+1),repeat=len(vars)):
        vals=tuple(Q(x) for x in tup)
        ok(value(t['expression'],vals,indices)==ev_terms(nf,vals),'E06_REPLAY_FORMAL_IDENTITY_FALSE')
    mode=proof.get('mode')
    if mode=='CEGIS_PROVED_BY_COEFFICIENT_IDENTITY':
        ok(set(proof)=={'mode','trace'} and type(proof['trace']) is list and len(proof['trace'])==result['rounds'] and len(proof['trace'])>=1,'E06_REPLAY_TRACE_LENGTH')
        basis=monomials(len(vars),d);samples=[(tuple([Q(0)]*len(vars)),value(t['expression'],tuple([Q(0)]*len(vars)),indices))]
        cex=0
        for i,step in enumerate(proof['trace']):
            ok(type(step) is dict and set(step)=={'candidate','counterexample'} and type(step['candidate']) is list and len(step['candidate'])==len(basis),'E06_REPLAY_TRACE_SHAPE')
            coeffs=[q(x) for x in step['candidate']];poly={k:v for k,v in zip(basis,coeffs) if v}
            ok(all(ev_terms(poly,point)==target for point,target in samples),'E06_REPLAY_CANDIDATE_NOT_FITTED')
            if i==len(proof['trace'])-1:
                ok(step['counterexample'] is None and poly==nf,'E06_REPLAY_FINAL_CANDIDATE_FALSE')
            else:
                raw=step['counterexample'];ok(type(raw) is list and len(raw)==len(vars),'E06_REPLAY_COUNTEREXAMPLE_FIELDS')
                point=tuple(q(x) for x in raw)
                ok(all(v.denominator==1 and 0<=v<=grid_d for v in point),'E06_REPLAY_COUNTEREXAMPLE_OUTSIDE_GRID')
                target=value(t['expression'],point,indices)
                ok(target!=ev_terms(poly,point) and point not in [a for a,_ in samples],'E06_REPLAY_INVALID_COUNTEREXAMPLE')
                samples.append((point,target));cex+=1
        ok(result['counterexamples']==cex,'E06_REPLAY_COUNTEREXAMPLE_COUNT')
    elif mode=='METHOD_INSTANTIATION':
        ok(allow_method and set(proof)=={'mode','method_id','source_certificate','trace'} and proof['trace']==[],'E06_REPLAY_METHOD_FIELDS')
        source=proof['source_certificate']
        ok(type(source) is dict and type(source.get('proof')) is dict and source['proof'].get('mode')=='CEGIS_PROVED_BY_COEFFICIENT_IDENTITY','E06_REPLAY_METHOD_RECURSIVE_SOURCE')
        replay(source,allow_method=False)
        old=source['task'];normalize(old)
        ok(ref_pattern(old['expression'],old['variables'])==ref_pattern(t['expression'],vars) and old['degree_bound']==d,'E06_REPLAY_METHOD_STRUCTURE')
        ok(proof['method_id']==key(t)==key(old),'E06_REPLAY_METHOD_ID')
        renamed=method_rename(old,t);translated={}
        for e,coeff in source['result']['normal_form']:
            mapped=[0]*len(vars)
            for i,v in enumerate(old['variables']):
                if v in renamed:mapped[vars.index(renamed[v])]=e[i]
                else:ok(e[i]==0,'E06_REPLAY_METHOD_UNUSED_VARIABLE')
            mapped=tuple(mapped)
            translated[mapped]=translated.get(mapped,Q(0))+q(coeff)
        ok({k:v for k,v in translated.items() if v}==nf,'E06_REPLAY_WRONG_METHOD_INSTANTIATION')
        ok(result['rounds']==0 and result['counterexamples']==0,'E06_REPLAY_METHOD_COUNTERS')
    else:raise ReplayError('E06_REPLAY_UNKNOWN_PROOF_MODE')
    return {'schema':'MATH_ENGINE_E06_REPLAY_V1','disposition':'EXACT_E06_CERTIFICATE_VERIFIED',
            'verified_kind':'FORMAL_Q_POLYNOMIAL_IDENTITY','independent_replay':True,'formal_grid_points':(grid_d+1)**len(vars),'new_axioms':0}
