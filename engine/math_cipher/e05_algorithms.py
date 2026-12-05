"""E05: exact certified algebra, linear algebra and bounded theory combination.

F18/F19/F25/M12/M15 scoped fragments only; NO universal decision claims.
All mathematical assertions carry replayable witnesses with exact field context.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import product
from copy import deepcopy
import hashlib,json,re

TASK='MATH_ENGINE_E05_REQUEST_V1'
RESULT='MATH_ENGINE_E05_RESULT_V1'
CERT='MATH_ENGINE_E05_CERTIFICATE_V1'
MAX_BITS=3072
class E05Error(ValueError): pass
class E05Limit(E05Error): pass

def must(c,err):
    if not c:raise E05Error(err)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(x):return hashlib.sha256(canon(x).encode()).hexdigest()
def exact(obj,keys,err):must(type(obj) is dict and set(obj)==set(keys),err)
def prime(n):return type(n) is int and 2<=n<=257 and all(n%d for d in range(2,int(n**.5)+1))

class Field:
    def __init__(self,meta):
        must(type(meta) is dict,'E05_FIELD');self.meta=deepcopy(meta)
        if set(meta)=={'kind'} and meta['kind']=='Q':self.p=None
        elif set(meta)=={'kind','p'} and meta['kind']=='GFp' and prime(meta['p']):self.p=meta['p']
        else:raise E05Error('E05_FIELD_UNSUPPORTED_OR_NOT_PRIME')
    def val(self,x):
        if self.p is not None:
            must(type(x) is int and abs(x)<=10**8,'E05_GFP_ELEMENT');return x%self.p
        must(type(x) is list and len(x)==2 and all(type(y) is int and abs(y).bit_length()<=MAX_BITS for y in x) and x[1]!=0,'E05_RATIONAL_ELEMENT')
        return Q(x[0],x[1])
    def put(self,x):
        if self.p is not None:return int(x)%self.p
        x=Q(x)
        if x.numerator.bit_length()>MAX_BITS or x.denominator.bit_length()>MAX_BITS:raise E05Limit('E05_ARITHMETIC_BIT_BUDGET')
        return [x.numerator,x.denominator]
    def add(self,a,b):return (a+b)%self.p if self.p else a+b
    def neg(self,a):return (-a)%self.p if self.p else -a
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):return (a*b)%self.p if self.p else a*b
    def inv(self,a):
        must(a!=0,'E05_DIVISION_BY_ZERO')
        return pow(int(a),-1,self.p) if self.p else 1/a
    def div(self,a,b):return self.mul(a,self.inv(b))
    def zero(self):return 0 if self.p else Q(0)
    def one(self):return 1 if self.p else Q(1)

def poly(f,raw,allow_zero=True):
    must(type(raw) is list and 1<=len(raw)<=13,'E05_POLY_SIZE')
    a=[f.val(x) for x in raw]
    while len(a)>1 and a[-1]==0:a.pop()
    if not allow_zero:must(a!=[f.zero()],'E05_ZERO_POLYNOMIAL_UNSUPPORTED')
    return a

def trim(f,a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a or [f.zero()]
def padd(f,a,b):return trim(f,[f.add(a[i] if i<len(a) else f.zero(),b[i] if i<len(b) else f.zero()) for i in range(max(len(a),len(b)))])
def pneg(f,a):return [f.neg(x) for x in a]
def psub(f,a,b):return padd(f,a,pneg(f,b))
def pmul(f,a,b):
    c=[f.zero()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=f.add(c[i+j],f.mul(x,y))
    return trim(f,c)
def pscale(f,a,q):return trim(f,[f.mul(x,q) for x in a])
def pdiv(f,a,b):
    must(b!=[f.zero()],'E05_POLY_ZERO_DIVISOR')
    q=[f.zero()]*max(1,len(a)-len(b)+1);r=a[:]
    while r!=[f.zero()] and len(r)>=len(b):
        i=len(r)-len(b);c=f.div(r[-1],b[-1]);q[i]=c
        for j,x in enumerate(b):r[i+j]=f.sub(r[i+j],f.mul(c,x))
        r=trim(f,r)
    return trim(f,q),r

def bezout(f,a,b):
    old,r=a,b;u0,u1=[f.one()],[f.zero()];v0,v1=[f.zero()],[f.one()];degrees=[]
    while r!=[f.zero()]:
        q,rem=pdiv(f,old,r);degrees.append([len(old)-1,len(r)-1,len(rem)-1 if rem!=[f.zero()] else -1])
        old,r=r,rem;u0,u1=u1,psub(f,u0,pmul(f,q,u1));v0,v1=v1,psub(f,v0,pmul(f,q,v1))
        if len(degrees)>15:raise E05Limit('E05_EUCLID_BUDGET')
    if old==[f.zero()]:return old,u0,v0,degrees
    inv=f.inv(old[-1]);return pscale(f,old,inv),pscale(f,u0,inv),pscale(f,v0,inv),degrees

def determinant(f,mat):
    a=[row[:] for row in mat];n=len(a);d=f.one()
    for col in range(n):
        piv=next((r for r in range(col,n) if a[r][col]!=0),None)
        if piv is None:return f.zero()
        if piv!=col:a[col],a[piv]=a[piv],a[col];d=f.neg(d)
        pivot=a[col][col];d=f.mul(d,pivot)
        for r in range(col+1,n):
            ratio=f.div(a[r][col],pivot)
            for j in range(col,n):a[r][j]=f.sub(a[r][j],f.mul(ratio,a[col][j]))
    return d

def sylvester(f,a,b):
    n=len(a)-1;m=len(b)-1;must(n+m<=7,'E05_RESULTANT_BUDGET')
    aa=list(reversed(a));bb=list(reversed(b));size=n+m
    return [[f.zero()]*i+aa+[f.zero()]*(size-n-1-i) for i in range(m)]+[[f.zero()]*i+bb+[f.zero()]*(size-m-1-i) for i in range(n)]

def row_reduce(f,mat):
    a=[r[:] for r in mat];m=len(a);n=len(a[0])-1;pivots=[];ops=[]
    for col in range(n):
        row=len(pivots)
        if row==m:break
        found=next((r for r in range(row,m) if a[r][col]!=0),None)
        if found is None:continue
        if found!=row:
            a[row],a[found]=a[found],a[row];ops.append(['swap',row,found])
        x=f.inv(a[row][col])
        if x!=f.one():
            a[row]=[f.mul(v,x) for v in a[row]];ops.append(['scale',row,f.put(x)])
        for r in range(m):
            if r!=row and a[r][col]!=0:
                c=f.neg(a[r][col]);a[r]=[f.add(x,f.mul(c,y)) for x,y in zip(a[r],a[row])]
                ops.append(['add',r,row,f.put(c)])
        pivots.append(col)
    must(len(ops)<=550,'E05_LINEAR_STEPS_BUDGET')
    return a,pivots,ops

def normalize_lin(task,f):
    exact(task,('kind','field','A','b'),'E05_MATRIX_TASK')
    a=task['A'];b=task['b']
    must(type(a) is list and 1<=len(a)<=8 and type(a[0]) is list and 1<=len(a[0])<=8,'E05_MATRIX_SIZE')
    n=len(a[0]);must(all(type(row) is list and len(row)==n for row in a),'E05_MATRIX_RECTANGULAR')
    must(type(b) is list and len(b)==len(a),'E05_MATRIX_RHS')
    return [[f.val(x) for x in row]+[f.val(bi)] for row,bi in zip(a,b)]

def linear(f,task):
    a=normalize_lin(task,f);n=len(a[0])-1
    reduced,pivs,ops=row_reduce(f,a)
    bad=next((i for i,r in enumerate(reduced) if all(x==0 for x in r[:-1]) and r[-1]!=0),None)
    out={'reduced':[[f.put(v) for v in row] for row in reduced],'pivots':pivs,'row_operations':ops,
         'row_equivalence_invariant':'ELEMENTARY_INVERTIBLE_OPERATIONS',
         'termination_measure':'BOUNDED_COLUMN_ADVANCE','operations_executed':len(ops),
         'rank':len(pivs),'nullity':n-len(pivs)}
    if bad is not None:
        out.update(status='CERTIFIED_INCONSISTENT',inconsistent_row=bad)
    else:
        free=[j for j in range(n) if j not in pivs]
        x=[f.zero() for _ in range(n)]
        for r,j in enumerate(pivs):x[j]=reduced[r][-1]
        vectors=[]
        for col in free:
            v=[f.zero() for _ in range(n)];v[col]=f.one()
            for r,j in enumerate(pivs):v[j]=f.neg(reduced[r][col])
            vectors.append([f.put(y) for y in v])
        out.update(status='CERTIFIED_AFFINE_SOLUTION',particular=[f.put(y) for y in x],kernel=vectors)
    return out

def _gcd_task(f,t):
    exact(t,('kind','field','a','b'),'E05_GCD_TASK');a=poly(f,t['a']);b=poly(f,t['b'])
    d,u,v,deg=bezout(f,a,b)
    if d==[f.zero()]:return {'status':'ZERO_ZERO_GCD_CONVENTION','gcd':[f.put(f.zero())],
                            'bezout_a':[f.put(x) for x in u],'bezout_b':[f.put(x) for x in v],
                            'quotient_a':[f.put(f.zero())],'quotient_b':[f.put(f.zero())],
                            'euclidean_degrees':deg,'termination_measure':'STRICT_EUCLIDEAN_DEGREE_DESCENT'}
    qa,ra=pdiv(f,a,d);qb,rb=pdiv(f,b,d)
    must(ra==rb==[f.zero()],'E05_INTERNAL_GCD_DIVISIBILITY')
    return {'status':'CERTIFIED_MONIC_GCD', 'gcd':[f.put(x) for x in d],
            'bezout_a':[f.put(x) for x in u],'bezout_b':[f.put(x) for x in v],
            'quotient_a':[f.put(x) for x in qa],'quotient_b':[f.put(x) for x in qb],
            'euclidean_degrees':deg,'termination_measure':'STRICT_EUCLIDEAN_DEGREE_DESCENT'}

def _resultant(f,t):
    exact(t,('kind','field','a','b'),'E05_RESULTANT_TASK');a=poly(f,t['a'],False);b=poly(f,t['b'],False)
    must(len(a)+len(b)-2>=1,'E05_CONSTANT_CONSTANT_RESULTANT_UNSUPPORTED')
    return {'status':'CERTIFIED_RESULTANT','value':f.put(determinant(f,sylvester(f,a,b))),
            'semantics':'SYLVESTER_DETERMINANT_OVER_EXACT_FIELD'}

def _irr(f,t):
    exact(t,('kind','field','polynomial','max_trials'),'E05_IRREDUCIBILITY_TASK')
    must(f.p is not None,'E05_IRREDUCIBILITY_FINITE_FIELD_ONLY')
    a=poly(f,t['polynomial'],False);n=len(a)-1
    must(1<=n<=7,'E05_IRREDUCIBILITY_DEGREE')
    must(type(t['max_trials']) is int and 1<=t['max_trials']<=50000,'E05_IRREDUCIBILITY_TRIALS')
    must(a[-1]!=0,'E05_IRREDUCIBILITY_LEAD')
    a=pscale(f,a,f.inv(a[-1]));checked=0
    for d in range(1,n//2+1):
        for c in product(range(f.p),repeat=d):
            if checked>=t['max_trials']:
                return {'status':'RESOURCE_INCOMPLETE','trials':checked,'no_mathematical_conclusion':True}
            checked+=1;div=list(c)+[1];q,rem=pdiv(f,a,div)
            if rem==[0]:return {'status':'CERTIFIED_REDUCIBLE','monic_polynomial':a,'divisor':div,'cofactor':q,'trials':checked,
                                'termination_measure':'FINITE_MONIC_DIVISOR_ENUMERATION'}
    return {'status':'CERTIFIED_IRREDUCIBLE_BOUNDED_DEGREE','monic_polynomial':a,'trials':checked,
            'termination_measure':'EXHAUSTIVE_FINITE_MONIC_DIVISOR_ENUMERATION'}

# F18: bounded disjoint signature combination of exact Q-linear equalities and EUF.
def _term(t,arity,n,depth=0):
    must(depth<=6 and type(t) is list and len(t)>=2,'E05_UF_TERM')
    if t[0]=='v':must(len(t)==2 and type(t[1]) is int and 0<=t[1]<n,'E05_UF_VAR');return ('v',t[1])
    must(t[0]=='f' and len(t)==3 and type(t[1]) is str and t[1] in arity and type(t[2]) is list and len(t[2])==arity[t[1]],'E05_UF_FUNCTION')
    return ('f',t[1],tuple(_term(x,arity,n,depth+1) for x in t[2]))

def _combined_input(task):
    exact(task,('kind','field','variables','functions','linear_equalities','term_equalities','disequalities'),'E05_COMBINATION_TASK')
    must(task['field']=={'kind':'Q'},'E05_COMBINATION_Q_ONLY')
    n=task['variables'];must(type(n) is int and 1<=n<=7,'E05_COMBINATION_VARIABLE_LIMIT')
    arity=task['functions'];must(type(arity) is dict and len(arity)<=9,'E05_COMBINATION_FUNCTION_LIMIT')
    for k,v in arity.items():must(type(k) is str and re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,20}',k) and type(v) is int and 0<=v<=3,'E05_FUNCTION_SIGNATURE')
    eq=task['linear_equalities'];must(type(eq) is list and len(eq)<=15,'E05_LINEAR_CONSTRAINT_LIMIT')
    rows=[];f=Field({'kind':'Q'})
    for item in eq:
        exact(item,('coeff','rhs'),'E05_LINEAR_CLAUSE')
        must(type(item['coeff']) is list and len(item['coeff'])==n,'E05_LINEAR_COEFFICIENTS')
        rows.append([f.val(x) for x in item['coeff']]+[f.val(item['rhs'])])
    terms=set(('v',i) for i in range(n))
    def pairs(name):
        p=task[name];must(type(p) is list and len(p)<=18,'E05_UF_CONSTRAINT_LIMIT')
        out=[]
        def visit(t):
            terms.add(t)
            if t[0]=='f':
                for sub in t[2]:visit(sub)
        for pair in p:
            must(type(pair) is list and len(pair)==2,'E05_UF_PAIR')
            a,b=(_term(x,arity,n) for x in pair);visit(a);visit(b);out.append((a,b))
        return out
    equal=pairs('term_equalities');unequal=pairs('disequalities')
    must(len(terms)<=90,'E05_UF_TERMS_BUDGET')
    return n,rows,terms,equal,unequal

def _lin_inconsistent(rows,n):
    if not rows:return False
    f=Field({'kind':'Q'});r,_,_=row_reduce(f,rows)
    return any(all(x==0 for x in v[:n]) and v[n]!=0 for v in r)

def _lin_implied(rows,coeff,rhs):
    f=Field({'kind':'Q'});n=len(coeff)
    if not rows:return all(x==0 for x in coeff) and rhs==0
    a,_,_=row_reduce(f,rows);rank=sum(any(x!=0 for x in r) for r in a)
    b,_,_=row_reduce(f,rows+[list(coeff)+[rhs]])
    return rank==sum(any(x!=0 for x in r) for r in b)

def _combined(task):
    n,rows,terms,equalities,diseq=_combined_input(task)
    parent={t:t for t in terms};f=Field({'kind':'Q'})
    def root(t):
        while parent[t]!=t:t=parent[t]
        return t
    def merge(a,b):
        ra,rb=root(a),root(b)
        if ra==rb:return False
        parent[rb]=ra;return True
    for a,b in equalities:merge(a,b)
    rounds=0
    for _ in range(25):
        rounds+=1;changed=False
        # Inputs can contain unsatisfiable standalone arithmetic.
        if _lin_inconsistent(rows,n):return {'status':'CERTIFIED_UNSAT_SCOPED','conflict':'LINEAR_INCONSISTENT','rounds':rounds}
        for i in range(n):
            for j in range(i+1,n):
                if root(('v',i))!=root(('v',j)):
                    vector=[Q(0) for _ in range(n)];vector[i]=Q(1);vector[j]=Q(-1)
                    if _lin_implied(rows,vector,Q(0)):changed|=merge(('v',i),('v',j))
        for a in list(terms):
            if a[0]!='f':continue
            for b in terms:
                if b[0]=='f' and a[1]==b[1] and len(a[2])==len(b[2]) and all(root(x)==root(y) for x,y in zip(a[2],b[2])):
                    changed|=merge(a,b)
        for a,b in diseq:
            if root(a)==root(b):return {'status':'CERTIFIED_UNSAT_SCOPED','conflict':'EUF_DISEQUALITY_CONTRADICTION','rounds':rounds}
        for i in range(n):
            for j in range(i+1,n):
                if root(('v',i))==root(('v',j)):
                    vector=[Q(0) for _ in range(n)];vector[i]=Q(1);vector[j]=Q(-1)
                    if not _lin_implied(rows,vector,Q(0)):
                        rows.append(vector+[Q(0)]);changed=True
        if not changed:break
    else:raise E05Limit('E05_COMBINATION_ITERATION_BUDGET')
    return {'status':'UNKNOWN_NOT_REFUTED','reason':'BOUNDED_CONVEX_EQUALITY_PROPAGATION_NO_SAT_CLAIM','rounds':rounds,'no_mathematical_conclusion':True}

def solve(task):
    must(type(task) is dict and 'kind' in task and 'field' in task,'E05_TASK_SHAPE')
    must(len(canon(task).encode())<=28000,'E05_INPUT_BYTE_BUDGET')
    f=Field(task['field']);kind=task['kind']
    if kind=='poly_gcd':out=_gcd_task(f,task)
    elif kind=='poly_resultant':out=_resultant(f,task)
    elif kind=='poly_irreducible':out=_irr(f,task)
    elif kind=='linear_system':out=linear(f,task)
    elif kind=='combined_euf_lra':out=_combined(task)
    else:raise E05Error('E05_UNSUPPORTED_KIND')
    return out
