"""Independent replay for E15--E17 certificates; never invokes production solvers.

Reconstructs mathematical side conditions, exact claims and status from inputs.
Uses alternate determinant/minor and coefficient recurrences where appropriate.
"""
from __future__ import annotations
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial,comb,gcd,lcm
from .e12_e14_solver import q,enc,digest
from .e15_e17_solver import CERT

class CheckError(ValueError):pass
def ck(ok,msg):
    if not ok:raise CheckError(msg)
def same(a,b,msg):ck(a==b,msg)
def qa(v):return [q(x) for x in v]
def E(v):return enc(v)
def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def mm(a,b):return [[dot(row,[b[k][j] for k in range(len(b))]) for j in range(len(b[0]))] for row in a]
def mv(a,v):return [dot(row,v) for row in a]
def poly(a,x):
    y=F(0)
    for v in reversed(a):y=y*x+v
    return y
def determinant(a):
    n=len(a)
    if n==0:return F(1)
    if n==1:return a[0][0]
    return sum(((-1)**j*a[0][j]*determinant([row[:j]+row[j+1:] for row in a[1:]]) for j in range(n)),F(0))
def rankmin(a):
    m=len(a);n=len(a[0]) if a else 0
    for k in range(min(m,n),0,-1):
        for ii in combinations(range(m),k):
            for jj in combinations(range(n),k):
                if determinant([[a[i][j] for j in jj] for i in ii]):return k
    return 0

def complex_add(a,b):return a[0]+b[0],a[1]+b[1]
def complex_mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def complex_poly(p,z):
    s=(F(0),F(0))
    for v in reversed(p):s=complex_add(complex_mul(s,z),v)
    return s
def cq(z):return tuple(q(v) for v in z)
def ce(z):return [E(v) for v in z]

def verify_claim(t,c):
    kind=t['kind']
    if kind=='real_function':
        a=qa(t['coefficients']);lo,hi=qa(t['interval']);ck(lo<hi,'INTERVAL')
        d=[i*a[i] for i in range(1,len(a))]
        shifted=[]
        for i in range(len(d)):
            # Differentiate powers after Taylor shift; coefficient by binomial derivative.
            shifted.append(sum((d[j]*comb(j,i)*lo**(j-i) for j in range(i,len(d))),F(0)))
        direction=t['direction'];sgn={'increasing':1,'decreasing':-1}.get(direction)
        ck(sgn is not None and all(sgn*x>=0 for x in shifted),'DERIVATIVE_SIGN_NOT_CERTIFIED')
        expected={'status':'PROVEN','direction':direction,'shifted_derivative':[E(x) for x in shifted],
                  'endpoint_values':[E(poly(a,lo)),E(poly(a,hi))],
                  'scope':'Q_POLYNOMIAL_INTERVAL_SUFFICIENT_MONOTONICITY_CERTIFICATE'}
    elif kind=='complex_rational':
        n=[cq(v) for v in t['numerator']];d=[cq(v) for v in t['denominator']];z=cq(t['point'])
        p=complex_poly(n,z);den=complex_poly(d,z)
        ck(den!=(0,0),'EXCLUDED_COMPLEX_POLE')
        pp=complex_poly([tuple(i*v for v in a) for i,a in enumerate(n)][1:],z) if len(n)>1 else (F(0),F(0))
        dp=complex_poly([tuple(i*v for v in a) for i,a in enumerate(d)][1:],z) if len(d)>1 else (F(0),F(0))
        def divide(x,y):
            s=y[0]**2+y[1]**2;ck(s!=0,'POLE')
            return (x[0]*y[0]+x[1]*y[1])/s,(x[1]*y[0]-x[0]*y[1])/s
        derivative=divide(complex_add(complex_mul(pp,den),tuple(-v for v in complex_mul(p,dp))),complex_mul(den,den))
        expected={'status':'PROVEN','value':ce(divide(p,den)),'derivative':ce(derivative),
                  'nonzero_denominator':ce(den),'scope':'Q_I_RATIONAL_FUNCTION_LOCAL_HOLOMORPHIC_NONPOLE'}
    elif kind=='summation':
        n=t['terms'];ck(type(n) is int and 1<=n<=256,'N_BUDGET')
        # Telescoping 1/k - 1/(k+1), not direct series evaluator.
        s=sum((F(1,k)-F(1,k+1) for k in range(1,n+1)),F(0))
        expected={'status':'PROVEN','partial':E(s),'limit':E(F(1)),
                  'tail_upper_bound':E(F(1,n+1)),'scope':'TELESCOPING_SERIES_EXACT_EPSILON_TAIL'}
    elif kind=='topology':
        pts=t['points'];P=frozenset(pts);ck(len(P)==len(pts) and 1<=len(pts)<=7,'TOPOLOGY_CARRIER')
        op=t['opens'];ck(all(type(x) is list for x in op),'OPEN_SHAPE')
        U=[frozenset(x) for x in op];opens=set(U)
        ck(len(U)==len(opens) and all(v<=P for v in opens),'OPEN_SORT')
        ck(frozenset() in opens and P in opens,'OPEN_ZERO_UNIT')
        ck(all(a&b in opens and a|b in opens for a in opens for b in opens),'TOPOLOGY_AXIOMS')
        connected=not any(a and b and not (a&b) and a|b==P for a in opens for b in opens)
        expected={'status':'PROVEN','connected':connected,'open_count':len(opens),'compact':True,
                  'scope':'FINITE_TOPOLOGICAL_SPACE_COMPACT_CONNECTEDNESS'}
        if 'map' in t:
            tar=t['target'];T=frozenset(tar['points']);W={frozenset(o) for o in tar['opens']}
            ck(len(tar['points'])==len(T) and frozenset() in W and T in W,'TARGET_TOPOLOGY')
            ck(all(a&b in W and a|b in W for a in W for b in W),'TARGET_OPEN_FAMILY')
            f=t['map'];ck(set(f)==P and all(v in T for v in f.values()),'CONTINUOUS_MAP_SHAPE')
            ck(all(frozenset(p for p in P if f[p] in V) in opens for V in W),'NONCONTINUOUS')
            expected.update(continuous=True,target_open_count=len(W),scope='FINITE_TOPOLOGY_CONTINUOUS_MAP_AND_COMPACTNESS')
    elif kind=='geometry':
        pts=[qa(v) for v in t['points']];A=[qa(v) for v in t['linear']];b=qa(t['translation'])
        ck(all(len(v)==2 for v in pts) and len(A)==2 and all(len(v)==2 for v in A) and len(b)==2,'R2_SHAPE')
        ck(all(dot([A[0][i],A[1][i]],[A[0][j],A[1][j]])==int(i==j) for i in range(2) for j in range(2)),'ISOMETRY_ORTHOGONALITY')
        dst=[[dot(A[k],p)+b[k] for k in range(2)] for p in pts]
        ds=[]
        for i,j in combinations(range(len(pts)),2):
            x=[a-b for a,b in zip(pts[i],pts[j])];y=[a-b for a,b in zip(dst[i],dst[j])]
            same(dot(x,x),dot(y,y),'ISOMETRY_DISTANCE');ds.append(E(dot(x,x)))
        expected={'status':'PROVEN','images':[[E(v) for v in p] for p in dst],
                  'squared_distances':ds,'determinant':E(determinant(A)),
                  'scope':'Q_EUCLIDEAN_R2_AFFINE_ISOMETRY'}
    elif kind=='crt':
        a=t['residues'];m=t['moduli'];ck(len(a)==len(m) and all(type(i) is int and i>0 for i in m),'CRT_SHAPE')
        # Pairwise criterion and a witness; uniqueness modulo lcm.
        ck(all((a[i]-a[j])%gcd(m[i],m[j])==0 for i,j in combinations(range(len(m)),2)),'CRT_INCONSISTENT')
        x=c['solution'];period=c['period'];ck(type(x) is int and type(period) is int,'CRT_INTEGER_WITNESS')
        ck(period==lcm(*m) and 0<=x<period and all(x%mi==ai%mi for ai,mi in zip(a,m)),'CRT_CONGRUENCE_FALSE')
        expected={'status':'PROVEN','solution':x,'period':period,'scope':'GENERALIZED_INTEGER_CRT_COMPATIBLE_CONGRUENCES'}
    elif kind=='ideal':
        g=qa(t['generator']);p=qa(t['polynomial'])
        ck(any(g),'ZERO_IDEAL_GENERATOR')
        quotient=qa(c['quotient']);remainder=qa(c['remainder'])
        conv=[F(0)]*(len(g)+len(quotient)-1)
        for i,gv in enumerate(g):
            for j,qv in enumerate(quotient):conv[i+j]+=gv*qv
        for j,rv in enumerate(remainder):
            if j>=len(conv):conv.extend([F(0)]*(j-len(conv)+1))
            conv[j]+=rv
        def trim(x):
            while len(x)>1 and x[-1]==0:x.pop()
            return x
        same(trim(conv),trim(p[:]),'POLYNOMIAL_BEZOUT_QUOTIENT')
        ck(trim(remainder[:])==[0] or len(trim(remainder[:]))<len(trim(g[:])),'DIVISION_REMAINDER_DEGREE')
        expected={'status':'PROVEN','member':trim(remainder[:])==[0],'quotient':c['quotient'],
                  'remainder':c['remainder'],'scope':'Q_X_PRINCIPAL_IDEAL_MEMBERSHIP_EXACT_DIVISION'}
    elif kind=='finite_ring':
        carrier=t['elements'];d={x:i for i,x in enumerate(carrier)};N=len(carrier);R=range(N)
        ck(len(d)==N,'RING_CARRIER')
        add=[[d[v] for v in row] for row in t['addition']];mul=[[d[v] for v in row] for row in t['multiplication']]
        ck(len(add)==N==len(mul) and all(len(row)==N for row in add+mul),'RING_TABLE_SHAPE')
        ck(all(add[i][j]==add[j][i] and add[add[i][j]][k]==add[i][add[j][k]] for i,j,k in product(R,repeat=3)),'RING_ADDITIVE_LAWS')
        zero=[z for z in R if all(add[z][i]==i==add[i][z] for i in R)]
        ck(len(zero)==1 and all(any(add[i][j]==zero[0] for j in R) for i in R),'RING_ADDITIVE_GROUP')
        ck(all(mul[mul[i][j]][k]==mul[i][mul[j][k]] and mul[i][add[j][k]]==add[mul[i][j]][mul[i][k]] and mul[add[i][j]][k]==add[mul[i][k]][mul[j][k]] for i,j,k in product(R,repeat=3)),'RING_DISTRIBUTIVITY')
        one=[z for z in R if all(mul[z][i]==i==mul[i][z] for i in R)]
        expected={'status':'PROVEN','zero':carrier[zero[0]],'unity':carrier[one[0]] if one else None,
                  'commutative':all(mul[i][j]==mul[j][i] for i,j in product(R,repeat=2)),
                  'scope':'FINITE_ASSOCIATIVE_RING_WITH_OPTIONAL_UNITY'}
    elif kind=='lie':
        C=[[[q(u) for u in row] for row in slice] for slice in t['constants']];N=len(C);R=range(N)
        ck(all(C[i][j][k]==-C[j][i][k] for i,j,k in product(R,repeat=3)),'LIE_SKEW')
        def bracket(x,y):return [sum((x[i]*y[j]*C[i][j][k] for i,j in product(R,repeat=2)),F(0)) for k in R]
        base=[[F(i==j) for i in R] for j in R]
        ck(all(all(z==0 for z in [a+b+c for a,b,c in zip(bracket(base[i],bracket(base[j],base[k])),bracket(base[j],bracket(base[k],base[i])),bracket(base[k],bracket(base[i],base[j])))]) for i,j,k in product(R,repeat=3)),'LIE_JACOBI')
        vectors=[bracket(base[i],base[j]) for i in R for j in R]
        expected={'status':'PROVEN','dimension':N,'derived_subalgebra_dimension':rankmin(vectors),
                  'scope':'FINITE_DIMENSION_Q_LIE_BRACKET_JACOBI'}
    elif kind=='chain':
        b=[[q(v) for v in row] for row in t['d1']];a=[[q(v) for v in row] for row in t['d2']]
        ck(len(b[0])==len(a) and all(all(v==0 for v in row) for row in mm(b,a)),'CHAIN_D2')
        rb=rankmin(b);ra=rankmin(a);dims=[len(b),len(b[0]),len(a[0])]
        expected={'status':'PROVEN','dimensions':dims,'betti':[dims[0]-rb,dims[1]-rb-ra,dims[2]-ra],
                  'euler_characteristic':dims[0]-dims[1]+dims[2],
                  'scope':'FINITE_Q_CHAIN_COMPLEX_HOMOLOGY_BETTI'}
        ck(all(v>=0 for v in expected['betti']),'CHAIN_INVALID_RANK')
    elif kind=='k0_rank':
        P=[[[q(v) for v in row] for row in p] for p in t['idempotents']]
        ranks=[]
        for p in P:
            ck(len(p)==len(p[0]) and mm(p,p)==p,'K0_IDEMPOTENT')
            trace=sum((p[i][i] for i in range(len(p))),F(0))
            ck(trace.denominator==1 and 0<=trace<=len(p),'K0_INTEGER_TRACE')
            same(int(trace),rankmin(p),'K0_IMAGE_RANK')
            ranks.append(int(trace))
        expected={'status':'PROVEN','ranks':ranks,'direct_sum_rank':sum(ranks),
                  'scope':'K0_Q_FINITE_IDEMPOTENT_RANK_INVARIANT_ONLY'}
    elif kind=='ode':
        A=[[q(v) for v in row] for row in t['matrix']];y=qa(t['initial']);n=len(y)
        ck(len(A)==n and all(len(row)==n for row in A),'ODE_IVP_SQUARE')
        powers=[[[F(i==j) for j in range(n)] for i in range(n)]]
        for _ in range(n):powers.append(mm(A,powers[-1]))
        ck(all(not v for row in powers[-1] for v in row),'ODE_NOT_NILPOTENT')
        coefficients=[[q(z) for z in row] for row in c['polynomial_coefficients']]
        ck(len(coefficients)==n and all(len(row)==n for row in coefficients),'ODE_POLYNOMIAL_SHAPE')
        same(coefficients[0],y,'ODE_INITIAL_CONDITION')
        ck(all([(k+1)*z for z in coefficients[k+1]]==mv(A,coefficients[k]) for k in range(n-1)),'ODE_DIFFERENTIAL_EQUATION')
        ck(not any(mv(A,coefficients[-1])),'ODE_TERMINAL_TERM')
        expected={'status':'PROVEN','polynomial_coefficients':c['polynomial_coefficients'],'nilpotency_bound':n,
                  'scope':'EXACT_NILPOTENT_LINEAR_AUTONOMOUS_ODE_GLOBAL_POLYNOMIAL_SOLUTION'}
    elif kind=='recurrence':
        a=q(t['a']);b=q(t['b']);s0=q(t['x0']);s1=q(t['x1']);n=t['index']
        ck(type(n) is int and 0<=n<=128,'RECURRENCE_BUDGET')
        # Independent transfer matrix exponentiation, logarithmic steps.
        T=[[a,b],[F(1),F(0)]];result=[[F(1),F(0)],[F(0),F(1)]];k=max(0,n-1)
        while k:
            if k&1:result=mm(result,T)
            T=mm(T,T);k//=2
        value=s0 if n==0 else mv(result,[s1,s0])[0]
        expected={'status':'PROVEN','value':E(value),'index':n,'scope':'EXACT_ORDER_TWO_Q_LINEAR_RECURRENCE'}
    elif kind=='gram':
        vectors=[qa(v) for v in t['vectors']];ck(len(vectors)>=2 and len({len(v) for v in vectors})==1,'GRAM_SHAPE')
        columns=list(zip(*vectors));G=[[dot(v,w) for w in vectors] for v in vectors]
        # Positive-semidefinite: all principal minors of Gram are nonnegative.
        ck(all(determinant([[G[i][j] for j in inds] for i in inds])>=0 for size in range(1,len(G)+1) for inds in combinations(range(len(G)),size)),'GRAM_PSD')
        expected={'status':'PROVEN','gram':[[E(v) for v in row] for row in G],
                  'rank':rankmin(vectors),'cauchy_schwarz_slack':E(G[0][0]*G[1][1]-G[0][1]**2),
                  'scope':'FINITE_Q_EUCLIDEAN_GRAM_POSITIVE_SEMIDEFINITE'}
    elif kind=='spectral':
        A=[[q(x) for x in row] for row in t['operator']];v=qa(t['eigenvector']);lam=q(t['eigenvalue']);n=len(A)
        ck(len(v)==n and any(v) and all(len(row)==n for row in A),'SPECTRAL_DIMENSION')
        ck(all(A[i][j]==A[j][i] for i,j in product(range(n),repeat=2)),'SPECTRAL_SELFADJOINT')
        ck(mv(A,v)==[lam*x for x in v],'SPECTRAL_EIGENPAIR')
        bound=max(sum((abs(u) for u in row),F(0)) for row in A)
        ck(abs(lam)<=bound,'SPECTRAL_NORM_BOUND')
        expected={'status':'PROVEN','eigenvalue':E(lam),'eigenvector_norm_squared':E(dot(v,v)),
                  'operator_spectral_radius_bound':E(bound),
                  'scope':'FINITE_Q_SELFADJOINT_RATIONAL_EIGENPAIR_AND_NORM_BOUND'}
    elif kind=='spectral_recurrence':
        A=[[q(x) for x in row] for row in t['operator']];v=qa(t['eigenvector']);lam=q(t['eigenvalue']);n=t['index']
        ck(type(n) is int and 0<=n<=64 and len(A)==len(v) and any(v) and all(len(row)==len(v) for row in A),'SPECTRAL_RECURRENCE_BUDGET_AND_SHAPE')
        ck(all(A[i][j]==A[j][i] for i,j in product(range(len(v)),repeat=2)),'SPECTRAL_RECURRENCE_SELFADJOINT')
        ck(mv(A,v)==[lam*x for x in v],'SPECTRAL_RECURRENCE_EIGENPAIR')
        # Independently compute A^n v, not the scalar-power solver route.
        w=v[:]
        for _ in range(n):w=mv(A,w)
        observable=dot(v,w)
        expected={'status':'PROVEN','value':E(observable),'index':n,'eigenvalue':E(lam),
                  'eigenvector_norm_squared':E(dot(v,v)),
                  'eigenpair_scope':'FINITE_Q_SELFADJOINT_RATIONAL_EIGENPAIR_AND_NORM_BOUND',
                  'scope':'FINITE_Q_SELFADJOINT_SPECTRAL_RECURRENCE_COMPOSITION'}
    else:raise CheckError('UNKNOWN_CERTIFICATE_DOMAIN')
    same(c,expected,'MATHEMATICAL_CLAIM_MISMATCH')

def replay(cert):
    ck(type(cert) is dict and set(cert)=={'schema','task','task_sha256','claim'},'CERTIFICATE_FORMAT')
    ck(cert['schema']==CERT,'CERTIFICATE_SCHEMA')
    task=cert['task'];ck(type(task) is dict and type(task.get('kind')) is str,'TASK_FORMAT')
    ck(digest(task)==cert['task_sha256'],'TASK_SOURCE_HASH')
    claim=cert['claim'];ck(type(claim) is dict and claim.get('status')=='PROVEN','CERTIFICATE_STATUS')
    try:verify_claim(task,claim)
    except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError,AssertionError,OverflowError) as ex:raise CheckError('INVALID_OR_MALFORMED_CERTIFICATE: '+str(ex)) from ex
    return {'disposition':'INDEPENDENT_EXACT_REPLAY_VERIFIED','certified_kind':task['kind'],
            'scope':claim['scope'],'new_axioms':0}
