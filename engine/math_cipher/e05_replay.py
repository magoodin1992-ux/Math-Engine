"""E05 independent exact mathematical certificate replay.

Distinct proof algorithms: Bézout verification, Leibniz determinant, exhaustive
finite-field divisors, row-operation replay, independent EUF+Q elimination.
No production solver success flag is accepted as authority.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import permutations,product
from math import prod
from .e05_algorithms import (Field,E05Error,E05Limit,must,exact,poly,digest,
                             _combined_input,CERT,canon)

def _mul(f,a,b):
    res=[f.zero()]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):res[i+j]=f.add(res[i+j],f.mul(v,w))
    while len(res)>1 and res[-1]==0:res.pop()
    return res

def _divide_ref(f,a,b):
    must(b!=[f.zero()],'E05_REPLAY_ZERO_DIVISOR')
    a=a[:];q=[f.zero()]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b) and a!=[f.zero()]:
        shift=len(a)-len(b);c=f.div(a[-1],b[-1]);q[shift]=c
        for j,x in enumerate(b):a[j+shift]=f.sub(a[j+shift],f.mul(x,c))
        while len(a)>1 and a[-1]==0:a.pop()
    return q,a

def _poly_eq(f,a,b):
    n=max(len(a),len(b))
    return all(f.sub(a[i] if i<len(a) else f.zero(),b[i] if i<len(b) else f.zero())==0 for i in range(n))

def _poly_gcd(cert,f,t,o):
    exact(o,('status','gcd','bezout_a','bezout_b','quotient_a','quotient_b','euclidean_degrees','termination_measure'),'E05_REPLAY_GCD_FIELDS')
    must(o['termination_measure']=='STRICT_EUCLIDEAN_DEGREE_DESCENT','E05_GCD_TERMINATION_CONTRACT')
    a=poly(f,t['a']);b=poly(f,t['b']);g=poly(f,o['gcd']);u=poly(f,o['bezout_a']);v=poly(f,o['bezout_b']);qa=poly(f,o['quotient_a']);qb=poly(f,o['quotient_b'])
    lhs1=_mul(f,u,a);lhs2=_mul(f,v,b)
    k=max(len(lhs1),len(lhs2));c=[f.add(lhs1[i] if i<len(lhs1) else f.zero(),lhs2[i] if i<len(lhs2) else f.zero()) for i in range(k)]
    must(_poly_eq(f,c,g),'E05_BROKEN_BEZOUT')
    if a==b==[f.zero()]:
        must(o['status']=='ZERO_ZERO_GCD_CONVENTION' and g==[f.zero()],'E05_ZERO_GCD_CONVENTION')
    else:
        must(o['status']=='CERTIFIED_MONIC_GCD' and g[-1]==f.one(),'E05_GCD_MONIC')
        must(_poly_eq(f,_mul(f,qa,g),a) and _poly_eq(f,_mul(f,qb,g),b),'E05_GCD_DIVISIBILITY')
    x,y=a,b;record=[]
    while y!=[f.zero()]:
        _,rem=_divide_ref(f,x,y)
        record.append([len(x)-1,len(y)-1,len(rem)-1 if rem!=[f.zero()] else -1]);x,y=y,rem
        must(len(record)<=15,'E05_REPLAY_GCD_BUDGET')
    must(record==o['euclidean_degrees'],'E05_GCD_FALSE_TERMINATION_TRACE')

def _resultant(cert,f,t,o):
    exact(o,('status','value','semantics'),'E05_REPLAY_RESULTANT_FIELDS')
    must(o['status']=='CERTIFIED_RESULTANT' and o['semantics']=='SYLVESTER_DETERMINANT_OVER_EXACT_FIELD','E05_REPLAY_RESULTANT_STATUS')
    a=poly(f,t['a'],False);b=poly(f,t['b'],False)
    n=len(a)-1;m=len(b)-1;d=n+m
    must(1<=d<=7,'E05_REPLAY_SYLVESTER_RESOURCE')
    ar=list(reversed(a));br=list(reversed(b));zero=f.zero()
    mat=[]
    for j in range(m):mat.append([zero]*j+ar+[zero]*(d-n-j-1))
    for j in range(n):mat.append([zero]*j+br+[zero]*(d-m-j-1))
    value=zero
    for perm in permutations(range(d)):
        sign=(-1)**sum(perm[i]>perm[j] for i in range(d) for j in range(i+1,d))
        term=f.one() if sign==1 else f.neg(f.one())
        for i,j in enumerate(perm):term=f.mul(term,mat[i][j])
        value=f.add(value,term)
    must(value==f.val(o['value']),'E05_RESULTANT_LEIBNIZ_FAILED')

def _irred(cert,f,t,o):
    must(f.p is not None,'E05_REPLAY_NOT_FINITE_FIELD')
    a=poly(f,t['polynomial'],False)
    p=f.p;norm=[f.mul(x,f.inv(a[-1])) for x in a]
    must(type(o) is dict and o.get('monic_polynomial')==norm and o.get('termination_measure') in
         ('FINITE_MONIC_DIVISOR_ENUMERATION','EXHAUSTIVE_FINITE_MONIC_DIVISOR_ENUMERATION'),'E05_REPLAY_IRREDUCIBILITY_FIELDS')
    expected={'CERTIFIED_REDUCIBLE':{'status','monic_polynomial','divisor','cofactor','trials','termination_measure'},
              'CERTIFIED_IRREDUCIBLE_BOUNDED_DEGREE':{'status','monic_polynomial','trials','termination_measure'}}
    must(o.get('status') in expected and set(o)==expected[o['status']],'E05_REPLAY_IRREDUCIBILITY_SHAPE')
    checked=0
    for d in range(1,(len(norm)-1)//2+1):
        for cs in product(range(p),repeat=d):
            checked+=1
            if checked>t['max_trials']:raise E05Error('E05_IRREDUCIBILITY_TRIAL_BUDGET_FALSE')
            div=list(cs)+[1];_,rem=_divide_ref(f,norm,div)
            if rem==[0]:
                must(o['status']=='CERTIFIED_REDUCIBLE' and checked==o['trials'] and o['divisor']==div,'E05_IRREDUCIBILITY_MISSED_FACTOR')
                quotient=poly(f,o['cofactor'])
                must(_poly_eq(f,_mul(f,div,quotient),norm),'E05_IRREDUCIBILITY_WRONG_QUOTIENT')
                return
    must(o['status']=='CERTIFIED_IRREDUCIBLE_BOUNDED_DEGREE' and checked==o['trials'],'E05_IRREDUCIBILITY_NOT_EXHAUSTED')

def _linear(cert,f,t,o):
    a=t['A'];b=t['b'];must(type(a) is list and 1<=len(a)<=8,'E05_LINEAR_REPLAY_MATRIX')
    mat=[[f.val(v) for v in row]+[f.val(bi)] for row,bi in zip(a,b)]
    n=len(mat[0])-1;m=len(mat)
    must(type(o.get('row_operations')) is list and len(o['row_operations'])<=550,'E05_REPLAY_OP_BOUND')
    for op in o['row_operations']:
        must(type(op) is list and len(op)>=3,'E05_REPLAY_ROW_OP')
        if op[0]=='swap':
            must(len(op)==3 and all(type(x) is int and 0<=x<m for x in op[1:]),'E05_REPLAY_SWAP')
            mat[op[1]],mat[op[2]]=mat[op[2]],mat[op[1]]
        elif op[0]=='scale':
            must(len(op)==3 and type(op[1]) is int and 0<=op[1]<m,'E05_REPLAY_SCALE')
            coeff=f.val(op[2]);must(coeff!=0,'E05_REPLAY_NONINVERTIBLE_ROW_SCALE')
            mat[op[1]]=[f.mul(coeff,x) for x in mat[op[1]]]
        elif op[0]=='add':
            must(len(op)==4 and all(type(v) is int and 0<=v<m for v in op[1:3]) and op[1]!=op[2],'E05_REPLAY_ADD')
            coeff=f.val(op[3]);row=mat[op[1]];other=mat[op[2]]
            mat[op[1]]=[f.add(u,f.mul(coeff,v)) for u,v in zip(row,other)]
        else:raise E05Error('E05_REPLAY_OP_UNKNOWN')
    exact_field={'reduced','pivots','row_operations','row_equivalence_invariant','termination_measure','operations_executed','rank','nullity','status'}
    if o.get('status')=='CERTIFIED_INCONSISTENT':exact_field.add('inconsistent_row')
    elif o.get('status')=='CERTIFIED_AFFINE_SOLUTION':exact_field.update(('particular','kernel'))
    else:raise E05Error('E05_LINEAR_FALSE_STATUS')
    exact(o,exact_field,'E05_LINEAR_OUTPUT_FIELDS')
    must(o['row_equivalence_invariant']=='ELEMENTARY_INVERTIBLE_OPERATIONS' and o['termination_measure']=='BOUNDED_COLUMN_ADVANCE' and o['operations_executed']==len(o['row_operations']),'E05_LINEAR_ALGO_CONTRACT')
    must([[f.put(v) for v in row] for row in mat]==o['reduced'],'E05_ROW_REPLAY_MISMATCH')
    piv=[];last=-1;seen_zero=False
    for i,row in enumerate(mat):
        col=next((j for j in range(n) if row[j]!=0),None)
        if col is None:seen_zero=True;continue
        must(not seen_zero and col>last and row[col]==f.one(),'E05_RREF_INCORRECT_PIVOTS')
        must(all(mat[k][col]==0 for k in range(m) if k!=i),'E05_RREF_NOT_REDUCED')
        piv.append(col);last=col
    must(o['pivots']==piv and o['rank']==len(piv) and o['nullity']==n-len(piv),'E05_RANK_OR_NULLITY_INCORRECT')
    bad=[i for i,row in enumerate(mat) if all(v==0 for v in row[:n]) and row[n]!=0]
    if bad:
        must(o['status']=='CERTIFIED_INCONSISTENT' and o['inconsistent_row'] in bad,'E05_FALSE_INCONSISTENCY_CERT')
    else:
        must(o['status']=='CERTIFIED_AFFINE_SOLUTION' and type(o['particular']) is list and len(o['particular'])==n,'E05_MISSING_SOLUTION')
        x=[f.val(v) for v in o['particular']]
        A=[[f.val(v) for v in row] for row in a];B=[f.val(v) for v in b]
        must(all(sum_field(f,[f.mul(v,w) for v,w in zip(row,x)])==rhs for row,rhs in zip(A,B)),'E05_BAD_PARTICULAR_SOLUTION')
        must(type(o['kernel']) is list and len(o['kernel'])==n-len(piv),'E05_NULLSPACE_DIMENSION')
        free=[j for j in range(n) if j not in piv]
        for index,raw in enumerate(o['kernel']):
            must(type(raw) is list and len(raw)==n,'E05_KERNEL_SHAPE')
            vec=[f.val(v) for v in raw]
            must(all(sum_field(f,[f.mul(v,w) for v,w in zip(row,vec)])==0 for row in A),'E05_FALSE_KERNEL_VECTOR')
            must([vec[j] for j in free]==[f.one() if i==index else f.zero() for i in range(len(free))],'E05_KERNEL_NOT_FULL_BASIS')

def sum_field(f,seq):
    res=f.zero()
    for v in seq:res=f.add(res,v)
    return res

def _rank(rows):
    if not rows:return 0
    a=[list(map(Q,r)) for r in rows];m=len(a);n=len(a[0]);r=0
    for col in range(n):
        p=next((i for i in range(r,m) if a[i][col]),None)
        if p is None:continue
        a[r],a[p]=a[p],a[r];s=a[r][col];a[r]=[v/s for v in a[r]]
        for k in range(r+1,m):
            c=a[k][col]
            if c:a[k]=[x-c*y for x,y in zip(a[k],a[r])]
        r+=1
        if r==m:break
    return r

def _combined_reference(t):
    n,rows,terms,equals,diseqs=_combined_input(t)
    # Independent equivalence closure representation: set partition rather than
    # producer's union-find. No call to the E05 production solver.
    group={v:frozenset((v,)) for v in terms}
    def unify(a,b):
        if group[a]==group[b]:return False
        both=group[a]|group[b]
        for v in both:group[v]=both
        return True
    for a,b in equals:unify(a,b)
    def bad(rows):return _rank([r[:n] for r in rows])!=_rank(rows)
    def linear_eq(i,j):
        req=[Q(int(k==i)-int(k==j)) for k in range(n)]+[Q(0)]
        return _rank(rows)==_rank(rows+[req])
    for _ in range(25):
        if bad(rows):return 'LINEAR_INCONSISTENT'
        change=False
        for i in range(n):
            for j in range(i+1,n):
                if linear_eq(i,j):change|=unify(('v',i),('v',j))
        for a in terms:
            if a[0]=='f':
                for b in terms:
                    if b[0]=='f' and a[1]==b[1] and all(group[u]==group[v] for u,v in zip(a[2],b[2])):
                        change|=unify(a,b)
        if any(group[a]==group[b] for a,b in diseqs):return 'EUF_DISEQUALITY_CONTRADICTION'
        for i in range(n):
            for j in range(i+1,n):
                if group[('v',i)]==group[('v',j)] and not linear_eq(i,j):
                    rows.append([Q(int(k==i)-int(k==j)) for k in range(n)]+[Q(0)]);change=True
        if not change:return None
    raise E05Limit('E05_INDEPENDENT_COMBINATION_LIMIT')

def replay(cert):
    exact(cert,('schema','task','task_sha256','result'),'E05_CERT_FIELDS')
    must(cert['schema']==CERT and digest(cert['task'])==cert['task_sha256'],'E05_CERT_SOURCE_PIN_FAILED')
    t=cert['task'];o=cert['result']
    must(type(t) is dict and type(o) is dict,'E05_REPLAY_SHAPE')
    f=Field(t['field']);kind=t['kind']
    if o.get('status')=='RESOURCE_INCOMPLETE' or o.get('status')=='UNKNOWN_NOT_REFUTED':
        # Never convert a missing proof into a certified mathematical outcome.
        must(o.get('no_mathematical_conclusion') is True,'E05_REPLAY_FALSE_UNKNOWN')
        return {'schema':'MATH_ENGINE_E05_REPLAY_V1','disposition':'NO_MATHEMATICAL_CLAIM_CHECKED','epistemic_status':'UNKNOWN'}
    if kind=='poly_gcd':_poly_gcd(cert,f,t,o)
    elif kind=='poly_resultant':_resultant(cert,f,t,o)
    elif kind=='poly_irreducible':_irred(cert,f,t,o)
    elif kind=='linear_system':_linear(cert,f,t,o)
    elif kind=='combined_euf_lra':
        exact(o,('status','conflict','rounds'),'E05_COMBINATION_OUTPUT_FIELDS')
        must(o['status']=='CERTIFIED_UNSAT_SCOPED' and o['conflict']==_combined_reference(t),'E05_FALSE_COMBINED_UNSAT')
    else:raise E05Error('E05_CERT_UNSUPPORTED_KIND')
    return {'schema':'MATH_ENGINE_E05_REPLAY_V1','disposition':'EXACT_CERTIFICATE_REPLAY_VERIFIED',
            'verified_kind':kind,'scope':'BOUNDED_EXACT_FIELDS_OR_GROUND_EUF_Q_LINEAR_EQUALITIES',
            'independent_replay':True,'task_sha256':cert['task_sha256'],'new_axioms':0}
