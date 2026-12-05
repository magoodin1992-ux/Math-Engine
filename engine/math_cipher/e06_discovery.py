"""E06: bounded exact counterexample-guided polynomial-method discovery.

A solver creates candidate normal forms by interpolation, receives concrete
counterexamples, and only asserts formal equality after exact coefficient proof.
No natural-language source interpretation or external service is used.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import product
from copy import deepcopy
import hashlib, json, re

TASK='MATH_ENGINE_E06_REQUEST_V1'
CERT='MATH_ENGINE_E06_CERTIFICATE_V1'
RESULT='MATH_ENGINE_E06_RESULT_V1'
class E06Error(ValueError): pass
class E06Limit(E06Error): pass

def require(ok, reason):
    if not ok:raise E06Error(reason)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(x):return hashlib.sha256(canon(x).encode()).hexdigest()
def rational(v):
    require(type(v) is list and len(v)==2 and all(type(x) is int and abs(x).bit_length()<=160 for x in v) and v[1]!=0,'E06_INVALID_RATIONAL')
    return Q(v[0],v[1])
def enc(q):
    q=Q(q)
    if q.numerator.bit_length()>384 or q.denominator.bit_length()>384:raise E06Limit('E06_COEFFICIENT_BIT_BUDGET')
    return [q.numerator,q.denominator]

def validate(t):
    require(type(t) is dict and set(t)=={'kind','variables','expression','degree_bound','max_rounds'},'E06_TASK_SCHEMA')
    require(t['kind']=='discover_polynomial_normal_form','E06_UNSUPPORTED_TASK')
    vars=t['variables'];require(type(vars) is list and 1<=len(vars)<=3 and all(type(v) is str and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]{0,23}',v) for v in vars) and len(set(vars))==len(vars),'E06_VARIABLE_SIGNATURE')
    degree=t['degree_bound'];rounds=t['max_rounds']
    require(type(degree) is int and 0<=degree<=4,'E06_BASIS_DEGREE')
    require(type(rounds) is int and 1<=rounds<=40,'E06_ROUND_BUDGET')
    count=[0]
    def walk(e,depth):
        count[0]+=1
        require(count[0]<=65 and depth<=12 and type(e) is list and e,'E06_EXPR_BUDGET')
        op=e[0]
        if op=='var':require(len(e)==2 and type(e[1]) is str and e[1] in vars,'E06_VAR_UNDECLARED')
        elif op=='const':require(len(e)==2,'E06_CONST_SHAPE');rational(e[1])
        elif op in ('add','sub','mul'):
            require(len(e)==3,'E06_BINARY_ARITY');walk(e[1],depth+1);walk(e[2],depth+1)
        elif op=='pow':
            require(len(e)==3 and type(e[2]) is int and 0<=e[2]<=5,'E06_POWER');walk(e[1],depth+1)
        else:raise E06Error('E06_INVALID_EXPR_OPCODE')
    walk(t['expression'],0)
    def bound(e):
        if e[0]=='const':return 0
        if e[0]=='var':return 1
        if e[0] in ('add','sub'):return max(bound(e[1]),bound(e[2]))
        if e[0]=='mul':return bound(e[1])+bound(e[2])
        return bound(e[1])*e[2]
    require(bound(t['expression'])<=8,'E06_FORMAL_PROOF_DEGREE_LIMIT')
    return vars,degree,rounds

def monomials(n,degree):
    return sorted((e for e in product(range(degree+1),repeat=n) if sum(e)<=degree),key=lambda x:(sum(x),x))

def expand(expr,vars):
    n=len(vars);z=(0,)*n;unit={z:Q(1)}
    def add(a,b,mult=1):
        c=a.copy()
        for k,v in b.items():c[k]=c.get(k,Q(0))+mult*v
        return {k:enc(v) and v for k,v in c.items() if v}
    def mul(a,b):
        c={}
        for x,u in a.items():
            for y,v in b.items():
                key=tuple(i+j for i,j in zip(x,y))
                require(sum(key)<=12,'E06_SYMBOLIC_DEGREE_LIMIT')
                c[key]=c.get(key,Q(0))+u*v
        if len(c)>150:raise E06Limit('E06_SYMBOLIC_TERM_LIMIT')
        return {k:enc(v) and v for k,v in c.items() if v}
    def walk(e):
        op=e[0]
        if op=='const':return {z:rational(e[1])} if rational(e[1]) else {}
        if op=='var':
            ix=vars.index(e[1]);key=tuple(int(j==ix) for j in range(n))
            return {key:Q(1)}
        if op=='add':return add(walk(e[1]),walk(e[2]))
        if op=='sub':return add(walk(e[1]),walk(e[2]),-1)
        if op=='mul':return mul(walk(e[1]),walk(e[2]))
        if op=='pow':
            base=walk(e[1]);out=unit
            for _ in range(e[2]):out=mul(out,base)
            return out
        raise E06Error('E06_EXPR_NOT_VALIDATED')
    return walk(expr)

def evaluate(expr,values,vars):
    op=expr[0]
    if op=='const':return rational(expr[1])
    if op=='var':return values[vars.index(expr[1])]
    if op=='add':return evaluate(expr[1],values,vars)+evaluate(expr[2],values,vars)
    if op=='sub':return evaluate(expr[1],values,vars)-evaluate(expr[2],values,vars)
    if op=='mul':return evaluate(expr[1],values,vars)*evaluate(expr[2],values,vars)
    if op=='pow':return evaluate(expr[1],values,vars)**expr[2]
    raise E06Error('E06_EXPR_NOT_VALIDATED')
def polynomial_at(coeffs,basis,point):
    return sum((c*__import__('math').prod(v**e for v,e in zip(point,mono)) for c,mono in zip(coeffs,basis)),Q(0))

def fit(samples,basis):
    """Solve interpolation constraints with free coefficients canonically zero."""
    d=len(basis);a=[]
    for point,val in samples:
        a.append([Q(__import__('math').prod(v**e for v,e in zip(point,mono))) for mono in basis]+[val])
    pivot=[];row=0
    for col in range(d):
        i=next((j for j in range(row,len(a)) if a[j][col]),None)
        if i is None:continue
        a[row],a[i]=a[i],a[row];v=a[row][col]
        a[row]=[x/v for x in a[row]]
        for r in range(len(a)):
            if r!=row:
                factor=a[r][col]
                if factor:a[r]=[x-factor*y for x,y in zip(a[r],a[row])]
        pivot.append(col);row+=1
        if row==len(a):break
    if any(all(v==0 for v in r[:d]) and r[d] for r in a):raise E06Error('E06_CONFLICTING_EXAMPLES')
    ans=[Q(0)]*d
    for i,col in enumerate(pivot):ans[col]=a[i][d]
    return ans

def formal_terms(poly):return [[list(k),enc(poly[k])] for k in sorted(poly,key=lambda k:(sum(k),k)) if poly[k]]
def form_poly(basis,values):return {k:v for k,v in zip(basis,values) if v}

def pattern(expr,vars):
    seen={}
    def visit(e):
        if e[0]=='var':
            name=e[1]
            if name not in seen:seen[name]=len(seen)
            return ['v',seen[name]]
        if e[0]=='const':return ['c',enc(rational(e[1]))]
        if e[0]=='pow':return ['pow',visit(e[1]),e[2]]
        return [e[0],visit(e[1]),visit(e[2])]
    return {'tree':visit(expr),'declared_count':len(vars),'used_count':len(seen)}

def method_key(t):
    template={'field':'Q','degree_bound':t['degree_bound'], 'pattern':pattern(t['expression'],t['variables'])}
    return 'e06:'+digest(template),template

def emit_new(t):
    vars,degree,max_rounds=validate(t)
    pol=expand(t['expression'],vars);basis=monomials(len(vars),degree)
    excess=sorted(((k,v) for k,v in pol.items() if k not in basis),key=lambda z:(sum(z[0]),z[0]))
    if excess:
        k,v=excess[0]
        return {'status':'CERTIFIED_NOT_IN_DECLARED_POLYNOMIAL_BASIS','witness':{'exponents':list(k),'coefficient':enc(v)},'basis_degree':degree}, {'mode':'COEFFICIENT_OBSTRUCTION','trace':[]}
    samples=[(tuple(Q(0) for _ in vars),evaluate(t['expression'],[Q(0)]*len(vars),vars))]
    trace=[];grid_max=max(degree,max((sum(x) for x in pol),default=0))
    # Nonzero Q polynomial of degree <= d cannot vanish on a grid with >d coordinates each.
    for _ in range(max_rounds):
        candidate=fit(samples,basis)
        actual=form_poly(basis,candidate)
        rec={'candidate':[enc(x) for x in candidate],'counterexample':None}
        if actual==pol:
            trace.append(rec)
            result={'status':'CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY','normal_form':formal_terms(pol),'degree_bound':degree,'rounds':len(trace),'counterexamples':len(trace)-1}
            return result,{'mode':'CEGIS_PROVED_BY_COEFFICIENT_IDENTITY','trace':trace}
        point=None
        for raw in product(range(grid_max+1),repeat=len(vars)):
            p=tuple(Q(v) for v in raw)
            if evaluate(t['expression'],p,vars)!=polynomial_at(candidate,basis,p):point=p;break
        if point is None:raise E06Limit('E06_FAILED_TO_FIND_COUNTEREXAMPLE_WITHIN_CERTIFIED_GRID')
        rec['counterexample']=[enc(x) for x in point];trace.append(rec)
        samples.append((point,evaluate(t['expression'],point,vars)))
    raise E06Limit('E06_CEGIS_ROUND_BUDGET')

def apply_method(t,source):
    """Instantiate a learned polynomial rewrite under a bijective variable rename."""
    from .e06_replay import replay
    replay(source)
    old=source['task'];oldpat=pattern(old['expression'],old['variables'])
    newpat=pattern(t['expression'],t['variables'])
    require(oldpat==newpat and old['degree_bound']==t['degree_bound'],'E06_METHOD_PATTERN_MISMATCH')
    def appearance(e,found):
        if e[0]=='var' and e[1] not in found:found.append(e[1])
        elif e[0]=='pow':appearance(e[1],found)
        elif e[0] in ('add','sub','mul'):appearance(e[1],found);appearance(e[2],found)
    a=[];b=[];appearance(old['expression'],a);appearance(t['expression'],b)
    require(len(a)==len(b),'E06_METHOD_ARITY')
    renamed=dict(zip(a,b))
    terms=[]
    for exps,coeff in source['result']['normal_form']:
        dst=[0]*len(t['variables'])
        for i,v in enumerate(old['variables']):
            if v in renamed:dst[t['variables'].index(renamed[v])]=exps[i]
            else:require(exps[i]==0,'E06_UNUSED_VARIABLE_COEFFICIENT')
        terms.append((tuple(dst),rational(coeff)))
    poly=dict(terms)
    result={'status':'CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY','normal_form':formal_terms(poly),'degree_bound':t['degree_bound'],'rounds':0,'counterexamples':0}
    key,_=method_key(t)
    return result,{'mode':'METHOD_INSTANTIATION','method_id':key,'source_certificate':deepcopy(source),'trace':[]}

def run(req,store=None,learn=True):
    require(type(req) is dict and req.get('schema')==TASK,'E06_REQUEST_SCHEMA')
    if req.get('action')=='replay':
        require(set(req)=={'schema','action','certificate'},'E06_REPLAY_FIELDS')
        from .e06_replay import replay
        return replay(req['certificate'])
    require(req.get('action')=='submit' and set(req)=={'schema','action','task'},'E06_SUBMIT_FIELDS')
    t=deepcopy(req['task'])
    if type(t) is dict and t.get('kind')=='classify_fragment':
        from .e06_boundaries import boundary
        return boundary(t)
    validate(t)
    existing=store.lookup(t) if store else None
    try:
        if existing:result,proof=apply_method(t,existing)
        else:result,proof=emit_new(t)
    except E06Limit as e:
        return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(e),'no_mathematical_conclusion':True}
    cert={'schema':CERT,'task':t,'task_sha256':digest(t),'result':result,'proof':proof}
    from .e06_replay import replay
    receipt=replay(cert)
    require(receipt['disposition']=='EXACT_E06_CERTIFICATE_VERIFIED','E06_INDEPENDENT_REPLAY_FAILURE')
    ans={'schema':RESULT,'disposition':result['status'],'result':result,'certificate':cert,'replay':receipt,
         'scope':'EXACT_Q_MULTIVARIATE_BOUNDED_POLYNOMIALS','new_axioms':0}
    if store and learn and result['status']=='CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY':
        ans['method_admission']=store.admit(t,cert)
    return ans
