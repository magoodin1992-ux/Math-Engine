"""E15--E17 unified finite, exact certificate-producing mathematical fragments.

One offline Math Engine; no parent service, no floating-point proof claims.
All successful tasks are independently replayed before release.
"""
from __future__ import annotations
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, gcd, lcm
from copy import deepcopy
from .e12_e14_solver import q,enc,digest,DomainError,BudgetError,exact_keys,fail_if

TASK='MATH_ENGINE_E15_E17_REQUEST_V1'
CERT='MATH_ENGINE_E15_E17_CERT_V1'
RESULT='MATH_ENGINE_E15_E17_RESULT_V1'

def vec(v,lim=8):
    fail_if(type(v) is not list or not 1<=len(v)<=lim,'VECTOR_DIMENSION')
    return [q(x) for x in v]

def mat(v,maxdim=8,cols=None):
    fail_if(type(v) is not list or not 1<=len(v)<=maxdim or type(v[0]) is not list,'MATRIX_DIMENSION')
    n=len(v[0]);fail_if(not 1<=n<=maxdim or (cols is not None and cols!=n) or any(type(row) is not list or len(row)!=n for row in v),'MATRIX_RECTANGULAR_REQUIRED')
    return [[q(a) for a in row] for row in v]

def Mmul(a,b):
    fail_if(len(a[0])!=len(b),'MATRIX_COMPOSITION_DIMENSION')
    return [[sum((a[i][k]*b[k][j] for k in range(len(b))),F(0)) for j in range(len(b[0]))] for i in range(len(a))]

def Mvec(a,v):return [sum((x*y for x,y in zip(row,v)),F(0)) for row in a]

def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]

def rank(a):
    a=[list(row) for row in a]
    if not a:return 0
    rows=len(a);cols=len(a[0]);i=0
    for j in range(cols):
        pivot=next((r for r in range(i,rows) if a[r][j]),None)
        if pivot is None:continue
        a[i],a[pivot]=a[pivot],a[i]
        den=a[i][j];a[i]=[v/den for v in a[i]]
        for r in range(i+1,rows):
            f=a[r][j]
            if f:a[r]=[a[r][k]-f*a[i][k] for k in range(cols)]
        i+=1
        if i==rows:break
    return i

def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
def pval(a,x):return sum((v*x**i for i,v in enumerate(a)),F(0))
def pmul(a,b):
    z=[F(0)]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,d in enumerate(b):z[i+j]+=c*d
    return z

def pol(v):
    fail_if(type(v) is not list or not 1<=len(v)<=12,'POLYNOMIAL_BUDGET')
    return [q(x) for x in v]

def puntrim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a

def pdiv(a,b):
    a=puntrim(a[:]);b=puntrim(b[:]);fail_if(b==[0],'POLYNOMIAL_DIVISION_ZERO')
    z=[F(0)]*max(1,len(a)-len(b)+1)
    while a!=[0] and len(a)>=len(b):
        k=len(a)-len(b);c=a[-1]/b[-1];z[k]+=c
        for j in range(len(b)):a[k+j]-=c*b[j]
        puntrim(a)
    return puntrim(z),a

def addc(a,b):return (a[0]+b[0],a[1]+b[1])
def mulc(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def divc(a,b):
    den=b[0]*b[0]+b[1]*b[1];fail_if(not den,'COMPLEX_POLE')
    return ((a[0]*b[0]+a[1]*b[1])/den,(a[1]*b[0]-a[0]*b[1])/den)
def cv(v):
    fail_if(type(v) is not list or len(v)!=2,'GAUSSIAN_RATIONAL_PAIR')
    return q(v[0]),q(v[1])
def cpval(a,x):
    s=(F(0),F(0));power=(F(1),F(0))
    for c in a:s=addc(s,mulc(c,power));power=mulc(power,x)
    return s
def ce(a):return [enc(a[0]),enc(a[1])]

def real_function(t):
    exact_keys(t,['kind','coefficients','interval','direction'])
    a=pol(t['coefficients']);fail_if(type(t['interval']) is not list or len(t['interval'])!=2,'INTERVAL_SHAPE')
    lo,hi=map(q,t['interval']);fail_if(lo>=hi,'NONEMPTY_INTERVAL_REQUIRED')
    sign={'increasing':F(1),'decreasing':F(-1)}.get(t['direction']);fail_if(sign is None,'MONOTONICITY_DIRECTION')
    # Expand derivative f'(lo+t) into powers of t; all nonnegative signed coefficients
    d=[(i+1)*a[i+1] for i in range(len(a)-1)]
    shifted=[sum((d[j]*comb(j,k)*lo**(j-k) for j in range(k,len(d))),F(0)) for k in range(len(d))]
    fail_if(any(sign*v<0 for v in shifted),'MONOTONICITY_NOT_CERTIFIED_BY_SHIFTED_COEFFICIENTS')
    return {'status':'PROVEN','direction':t['direction'],'shifted_derivative':[enc(v) for v in shifted],
            'endpoint_values':[enc(pval(a,lo)),enc(pval(a,hi))],
            'scope':'Q_POLYNOMIAL_INTERVAL_SUFFICIENT_MONOTONICITY_CERTIFICATE'}

def complex_rational(t):
    exact_keys(t,['kind','numerator','denominator','point'])
    fail_if(type(t['numerator']) is not list or type(t['denominator']) is not list or
            not 1<=len(t['numerator'])<=8 or not 1<=len(t['denominator'])<=8,'COMPLEX_RATIONAL_DEGREE')
    n=[cv(a) for a in t['numerator']];d=[cv(a) for a in t['denominator']];x=cv(t['point'])
    u,v=cpval(n,x),cpval(d,x);fail_if(v==(0,0),'COMPLEX_RATIONAL_POLE')
    np=cpval([mulc((F(i),0),a) for i,a in enumerate(n)][1:],x) if len(n)>1 else (F(0),F(0))
    dp=cpval([mulc((F(i),0),a) for i,a in enumerate(d)][1:],x) if len(d)>1 else (F(0),F(0))
    num=addc(mulc(np,v),mulc((-u[0],-u[1]),dp))
    value=divc(u,v);deriv=divc(num,mulc(v,v))
    return {'status':'PROVEN','value':ce(value),'derivative':ce(deriv),'nonzero_denominator':ce(v),
            'scope':'Q_I_RATIONAL_FUNCTION_LOCAL_HOLOMORPHIC_NONPOLE'}

def summation(t):
    exact_keys(t,['kind','terms'])
    n=t['terms'];fail_if(type(n) is not int or not 1<=n<=256,'SUMMATION_N_BUDGET')
    partial=sum((F(1,k*(k+1)) for k in range(1,n+1)),F(0))
    return {'status':'PROVEN','partial':enc(partial),'limit':enc(F(1)),
            'tail_upper_bound':enc(F(1,n+1)),'scope':'TELESCOPING_SERIES_EXACT_EPSILON_TAIL'}

def topology(t):
    exact_keys(t,['kind','points','opens'],['map','target'])
    pts=t['points'];fail_if(type(pts) is not list or not 1<=len(pts)<=7 or any(type(x) is not str for x in pts) or len(set(pts))!=len(pts),'FINITE_TOPOLOGY_POINTS')
    opens=t['opens'];fail_if(type(opens) is not list or not 1<=len(opens)<=128,'FINITE_TOPOLOGY_OPENS')
    def canon(op):
        fail_if(type(op) is not list or len(set(op))!=len(op) or any(type(x) is not str or x not in pts for x in op),'OPEN_SET_INVALID')
        return frozenset(op)
    os={canon(o) for o in opens}
    fail_if(len(os)!=len(opens) or frozenset() not in os or frozenset(pts) not in os,'TOPOLOGY_ZERO_UNIT')
    fail_if(any(a|b not in os or a&b not in os for a in os for b in os),'TOPOLOGY_UNION_INTERSECTION')
    connected=all(not(a and b and (a|b)==frozenset(pts) and not(a&b)) for a in os for b in os)
    out={'status':'PROVEN','connected':connected,'open_count':len(os),'compact':True,
         'scope':'FINITE_TOPOLOGICAL_SPACE_COMPACT_CONNECTEDNESS'}
    if 'map' in t or 'target' in t:
        fail_if(not all(k in t for k in ('map','target')),'CONTINUITY_TARGET_INCOMPLETE')
        tar=t['target'];fail_if(type(tar) is not dict or set(tar)!={'points','opens'},'TOPOLOGY_TARGET_SHAPE')
        target=topology({'kind':'topology',**tar});f=t['map']
        fail_if(type(f) is not dict or set(f)!=set(pts) or any(x not in tar['points'] for x in f.values()),'TOPOLOGY_FUNCTION')
        fail_if(any(frozenset(p for p in pts if f[p] in v) not in os for v in tar['opens']),'CONTINUITY_PREIMAGE_NOT_OPEN')
        out['continuous']=True;out['target_open_count']=target['open_count'];out['scope']='FINITE_TOPOLOGY_CONTINUOUS_MAP_AND_COMPACTNESS'
    return out

def geometry(t):
    exact_keys(t,['kind','points','linear','translation'])
    p=t['points'];fail_if(type(p) is not list or not 2<=len(p)<=8,'GEOMETRY_POINT_BUDGET')
    pts=[vec(x,2) for x in p];fail_if(any(len(x)!=2 for x in pts),'GEOMETRY_R2_ONLY')
    a=mat(t['linear'],2,2);fail_if(len(a)!=2,'GEOMETRY_R2_MATRIX')
    tr=vec(t['translation'],2);fail_if(len(tr)!=2,'GEOMETRY_R2_TRANSLATION')
    fail_if(any(sum((a[k][i]*a[k][j] for k in range(2)),F(0))!=int(i==j) for i in range(2) for j in range(2)),'GEOMETRY_NOT_ORTHOGONAL')
    transformed=[[dot(row,pt)+tr[i] for i,row in enumerate(a)] for pt in pts]
    ds=[dot([x-y for x,y in zip(pts[i],pts[j])],[x-y for x,y in zip(pts[i],pts[j])]) for i,j in combinations(range(len(pts)),2)]
    return {'status':'PROVEN','images':[[enc(v) for v in pt] for pt in transformed],
            'squared_distances':[enc(v) for v in ds],
            'determinant':enc(a[0][0]*a[1][1]-a[0][1]*a[1][0]),
            'scope':'Q_EUCLIDEAN_R2_AFFINE_ISOMETRY'}

def extended(a,b):
    x0,x1,y0,y1=1,0,0,1
    while b:
        d=a//b;a,b=b,a%b;x0,x1=x1,x0-d*x1;y0,y1=y1,y0-d*y1
    return a,x0,y0

def crt(t):
    exact_keys(t,['kind','residues','moduli'])
    a=t['residues'];m=t['moduli'];fail_if(type(a) is not list or type(m) is not list or not 1<=len(a)==len(m)<=12 or any(type(x) is not int or abs(x).bit_length()>64 for x in a) or any(type(x) is not int or not 1<=x<=2**32 for x in m),'CRT_INPUT')
    x=0;mod=1
    for b,n in zip(a,m):
        g,s,_=extended(mod,n)
        fail_if((b-x)%g!=0,'CRT_INCONSISTENT_RESIDUES')
        k=(((b-x)//g)*s)%(n//g)
        x=(x+mod*k)%(mod*(n//g));mod*=n//g
    return {'status':'PROVEN','solution':x,'period':mod,'scope':'GENERALIZED_INTEGER_CRT_COMPATIBLE_CONGRUENCES'}

def ideal(t):
    exact_keys(t,['kind','generator','polynomial'])
    g=pol(t['generator']);p=pol(t['polynomial']);Q,R=pdiv(p,g)
    return {'status':'PROVEN','member':R==[0],'quotient':[enc(v) for v in Q],
            'remainder':[enc(v) for v in R],'scope':'Q_X_PRINCIPAL_IDEAL_MEMBERSHIP_EXACT_DIVISION'}

def finite_ring(t):
    exact_keys(t,['kind','elements','addition','multiplication'])
    els=t['elements'];fail_if(type(els) is not list or not 1<=len(els)<=7 or any(type(x) is not str or not x for x in els) or len(set(els))!=len(els),'RING_CARRIER')
    n=len(els);idx={x:i for i,x in enumerate(els)}
    def table(v):
        fail_if(type(v) is not list or len(v)!=n or any(type(row) is not list or len(row)!=n or any(x not in idx for x in row) for row in v),'RING_TABLE')
        return [[idx[x] for x in row] for row in v]
    a=table(t['addition']);m=table(t['multiplication']);r=range(n)
    fail_if(any(a[i][j]!=a[j][i] for i in r for j in r) or any(a[a[i][j]][k]!=a[i][a[j][k]] for i in r for j in r for k in r),'ADDITION_NOT_ABELIAN_ASSOCIATIVE')
    z=[i for i in r if all(a[i][j]==j==a[j][i] for j in r)];fail_if(len(z)!=1,'RING_ZERO')
    zero=z[0];fail_if(any(not any(a[i][j]==zero for j in r) for i in r),'ADDITIVE_INVERSES')
    fail_if(any(m[m[i][j]][k]!=m[i][m[j][k]] or m[i][a[j][k]]!=a[m[i][j]][m[i][k]] or m[a[i][j]][k]!=a[m[i][k]][m[j][k]] for i in r for j in r for k in r),'MULTIPLICATION_OR_DISTRIBUTIVITY')
    units=[i for i in r if all(m[i][j]==j==m[j][i] for j in r)]
    return {'status':'PROVEN','zero':els[zero],'unity':els[units[0]] if units else None,
            'commutative':all(m[i][j]==m[j][i] for i in r for j in r),
            'scope':'FINITE_ASSOCIATIVE_RING_WITH_OPTIONAL_UNITY'}

def lie(t):
    exact_keys(t,['kind','constants'])
    v=t['constants'];fail_if(type(v) is not list or not 1<=len(v)<=4,'LIE_DIMENSION')
    n=len(v)
    fail_if(any(type(v[i]) is not list or len(v[i])!=n or any(type(v[i][j]) is not list or len(v[i][j])!=n for j in range(n)) for i in range(n)),'LIE_TENSOR_SHAPE')
    c=[[[q(z) for z in v[i][j]] for j in range(n)] for i in range(n)]
    fail_if(any(c[i][j][k]!=-c[j][i][k] for i,j,k in product(range(n),repeat=3)),'LIE_SKEW')
    fail_if(any(sum((c[i][j][h]*c[h][k][l]+c[j][k][h]*c[h][i][l]+c[k][i][h]*c[h][j][l] for h in range(n)),F(0)) for i,j,k,l in product(range(n),repeat=4)),'LIE_JACOBI')
    derived=rank([[c[i][j][k] for k in range(n)] for i in range(n) for j in range(n)])
    return {'status':'PROVEN','dimension':n,'derived_subalgebra_dimension':derived,
            'scope':'FINITE_DIMENSION_Q_LIE_BRACKET_JACOBI'}

def chain(t):
    exact_keys(t,['kind','d2','d1'])
    b=mat(t['d1'],5);a=mat(t['d2'],5)
    fail_if(len(b[0])!=len(a),'CHAIN_BOUNDARY_SHAPES')
    fail_if(any(v!=0 for row in Mmul(b,a) for v in row),'CHAIN_D_SQUARED_NONZERO')
    r1=rank(b);r2=rank(a)
    return {'status':'PROVEN','dimensions':[len(b),len(b[0]),len(a[0])],
            'betti':[len(b)-r1,len(b[0])-r1-r2,len(a[0])-r2],
            'euler_characteristic':len(b)-len(b[0])+len(a[0]),
            'scope':'FINITE_Q_CHAIN_COMPLEX_HOMOLOGY_BETTI'}

def k0_rank(t):
    exact_keys(t,['kind','idempotents'])
    ps=t['idempotents'];fail_if(type(ps) is not list or not 1<=len(ps)<=4,'K0_PROJECTION_COUNT')
    ranks=[]
    for p in ps:
        a=mat(p,6);fail_if(len(a)!=len(a[0]) or Mmul(a,a)!=a,'K0_Q_IDEMPOTENT_REQUIRED')
        ranks.append(rank(a))
    return {'status':'PROVEN','ranks':ranks,'direct_sum_rank':sum(ranks),
            'scope':'K0_Q_FINITE_IDEMPOTENT_RANK_INVARIANT_ONLY'}

def ode(t):
    exact_keys(t,['kind','matrix','initial'])
    a=mat(t['matrix'],5);fail_if(len(a)!=len(a[0]),'ODE_SQUARE_MATRIX');n=len(a);v=vec(t['initial'],5);fail_if(len(v)!=n,'ODE_IVP_DIMENSION')
    power=eye(n);coeff=[];av=v[:]
    for k in range(n):
        coeff.append([enc(z/F(factorial(k))) for z in av]);power=Mmul(power,a);av=Mvec(a,av)
    fail_if(power!=[[F(0)]*n for _ in range(n)],'ODE_NOT_NILPOTENT_BOUNDED')
    return {'status':'PROVEN','polynomial_coefficients':coeff,'nilpotency_bound':n,
            'scope':'EXACT_NILPOTENT_LINEAR_AUTONOMOUS_ODE_GLOBAL_POLYNOMIAL_SOLUTION'}

def recurrence(t):
    exact_keys(t,['kind','a','b','x0','x1','index'])
    a=q(t['a']);b=q(t['b']);x=q(t['x0']);y=q(t['x1']);n=t['index']
    fail_if(type(n) is not int or not 0<=n<=128,'RECURRENCE_INDEX_BUDGET')
    series=[x,y]
    for k in range(2,n+1):series.append(a*series[-1]+b*series[-2])
    return {'status':'PROVEN','value':enc(series[n]),'index':n,'scope':'EXACT_ORDER_TWO_Q_LINEAR_RECURRENCE'}

def gram(t):
    exact_keys(t,['kind','vectors'])
    vs=t['vectors'];fail_if(type(vs) is not list or not 2<=len(vs)<=6,'GRAM_VECTOR_COUNT')
    vs=[vec(v,8) for v in vs];fail_if(any(len(v)!=len(vs[0]) for v in vs),'GRAM_INNER_PRODUCT_DIMENSION')
    g=[[dot(a,b) for b in vs] for a in vs]
    return {'status':'PROVEN','gram':[[enc(x) for x in row] for row in g],
            'rank':rank(vs),'cauchy_schwarz_slack':enc(g[0][0]*g[1][1]-g[0][1]**2),
            'scope':'FINITE_Q_EUCLIDEAN_GRAM_POSITIVE_SEMIDEFINITE'}

def spectral(t):
    exact_keys(t,['kind','operator','eigenvalue','eigenvector'])
    a=mat(t['operator'],6);n=len(a);fail_if(n!=len(a[0]),'OPERATOR_SQUARE');v=vec(t['eigenvector'],6);fail_if(len(v)!=n or not any(v),'OPERATOR_NONZERO_EIGENVECTOR')
    fail_if(any(a[i][j]!=a[j][i] for i in range(n) for j in range(n)),'OPERATOR_SELF_ADJOINT_REQUIRED')
    lam=q(t['eigenvalue']);fail_if(Mvec(a,v)!=[lam*x for x in v],'OPERATOR_FALSE_EIGENPAIR')
    bound=max(sum(abs(x) for x in row) for row in a)
    return {'status':'PROVEN','eigenvalue':enc(lam),'eigenvector_norm_squared':enc(dot(v,v)),
            'operator_spectral_radius_bound':enc(bound),
            'scope':'FINITE_Q_SELFADJOINT_RATIONAL_EIGENPAIR_AND_NORM_BOUND'}

def spectral_recurrence(t):
    """Coupled E17 M39/M46/M47: certified eigenpair -> scalar recurrence."""
    exact_keys(t,['kind','operator','eigenvalue','eigenvector','index'])
    n=t['index'];fail_if(type(n) is not int or not 0<=n<=64,'SPECTRAL_RECURRENCE_BUDGET')
    evidence=spectral({'kind':'spectral','operator':t['operator'],'eigenvalue':t['eigenvalue'],'eigenvector':t['eigenvector']})
    v=vec(t['eigenvector'],6);lam=q(t['eigenvalue']);norm=dot(v,v)
    # Scalar observable <v,A^n v> = lambda^n <v,v>.
    return {'status':'PROVEN','value':enc(norm*lam**n),'index':n,'eigenvalue':enc(lam),
            'eigenvector_norm_squared':enc(norm),'eigenpair_scope':evidence['scope'],
            'scope':'FINITE_Q_SELFADJOINT_SPECTRAL_RECURRENCE_COMPOSITION'}

DISPATCH={'real_function':real_function,'complex_rational':complex_rational,'summation':summation,
          'topology':topology,'geometry':geometry,'crt':crt,'ideal':ideal,'finite_ring':finite_ring,
          'lie':lie,'chain':chain,'k0_rank':k0_rank,'ode':ode,'recurrence':recurrence,
          'gram':gram,'spectral':spectral,'spectral_recurrence':spectral_recurrence}

def operate(req):
    fail_if(type(req) is not dict or req.get('schema')!=TASK,'E15_E17_TASK_SCHEMA')
    if req.get('action')=='replay':
        exact_keys(req,['schema','action','certificate'])
        from .e15_e17_replay import replay
        return replay(req['certificate'])
    exact_keys(req,['schema','action','task'])
    fail_if(req['action']!='submit' or type(req['task']) is not dict,'E15_E17_ACTION')
    task=deepcopy(req['task']);kind=task.get('kind')
    if kind not in DISPATCH:return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':'UNSUPPORTED_KIND','no_mathematical_conclusion':True}
    try:claimed=DISPATCH[kind](task)
    except BudgetError as ex:return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(ex),'no_mathematical_conclusion':True}
    except (DomainError,TypeError,KeyError,IndexError,ValueError) as ex:return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':str(ex),'no_mathematical_conclusion':True}
    cert={'schema':CERT,'task':task,'task_sha256':digest(task),'claim':claimed}
    from .e15_e17_replay import replay
    checked=replay(cert)
    return {'schema':RESULT,'disposition':'PROVEN','result':claimed,'certificate':cert,'replay':checked,'axioms_added':0,
            'scope':'E15_E17_FINITE_EXACT_SCOPED'}
