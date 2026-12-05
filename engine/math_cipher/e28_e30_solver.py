"""E28–E30 unified offline, exact cross-field constructions (13 bounded fragments).

All numbers arrive as exact [numerator,denominator] pairs; no floating point,
remote service, external parent archive or heuristic claim promotion.
Physical/IID/security interpretations are explicitly assumption-conditional.
"""
from __future__ import annotations
from fractions import Fraction as Q
from math import factorial, comb, isqrt
from itertools import product
from copy import deepcopy
from .e12_e14_solver import q, enc, digest, exact_keys

TASK='MATH_ENGINE_E28_E30_REQUEST_V1'
CERT='MATH_ENGINE_E28_E30_CERT_V1'
RESULT='MATH_ENGINE_E28_E30_RESULT_V1'
class Invalid(ValueError):pass

def require(ok, reason):
    if not ok: raise Invalid(reason)
def rational_vector(value, lo=1, hi=9):
    require(type(value) is list and lo <= len(value) <= hi,'VECTOR_SHAPE')
    return [q(x) for x in value]
def rational_matrix(value, rows=None, cols=None, limit=9):
    require(type(value) is list and 1<=len(value)<=limit,'MATRIX_SHAPE')
    v=[rational_vector(row,lo=1,hi=limit) for row in value]
    require(all(len(row)==len(v[0]) for row in v),'MATRIX_RECTANGULAR')
    if rows is not None:require(len(v)==rows,'MATRIX_ROW_COUNT')
    if cols is not None:require(len(v[0])==cols,'MATRIX_COL_COUNT')
    return v
def E(x):return enc(x)
def EV(v):return [E(x) for x in v]
def EM(M):return [EV(row) for row in M]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def transpose(a):return [list(x) for x in zip(*a)]
def mvec(a,x):return [dot(row,x) for row in a]
def multiply(a,b):return [[dot(row,col) for col in zip(*b)] for row in a]
def polyder(a):return [i*a[i] for i in range(1,len(a))] or [Q(0)]
def psub(a,b):return [(a[i] if i<len(a) else Q(0))-(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))]
def polynomial(a,x):return sum((c*x**i for i,c in enumerate(a)),Q(0))
def exact_det(A):
    n=len(A)
    if n==1:return A[0][0]
    return sum((Q((-1)**j))*A[0][j]*exact_det([row[:j]+row[j+1:] for row in A[1:]]) for j in range(n))
def linear_solve(A,b):
    n=len(A);a=[row[:]+[b[i]] for i,row in enumerate(A)]
    for j in range(n):
        k=next((i for i in range(j,n) if a[i][j]!=0),None)
        require(k is not None,'SINGULAR_LINEAR_SYSTEM')
        a[j],a[k]=a[k],a[j];u=a[j][j];a[j]=[z/u for z in a[j]]
        for i in range(n):
            if i!=j:
                d=a[i][j];a[i]=[x-d*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]
def gram_positive(H):
    return H==transpose(H) and all(exact_det([row[:i] for row in H[:i]])>0 for i in range(1,len(H)+1))
def chi4_dft():
    chi=[0,1,0,-1];root=[(1,0),(0,-1),(-1,0),(0,1)];out=[]
    for k in range(4):
        out.append([sum(chi[j]*root[(j*k)%4][part] for j in range(4)) for part in range(2)])
    return out
def dft_real(z):
    root=[(Q(1),Q(0)),(Q(0),Q(-1)),(Q(-1),Q(0)),(Q(0),Q(1))]
    return [(sum((z[j]*root[j*k%4][0] for j in range(4)),Q(0)),sum((z[j]*root[j*k%4][1] for j in range(4)),Q(0))) for k in range(4)]
def hermite(n):
    a=[Q(0)]*(n+1)
    for k in range(n//2+1):
        a[n-2*k]+=Q((-1)**k*factorial(n)*2**(n-2*k),factorial(k)*factorial(n-2*k))
    return a

def topology_measure(t):
    exact_keys(t,['kind','distance','weights','function','lipschitz']);D=rational_matrix(t['distance'],limit=8)
    n=len(D);require(all(len(row)==n for row in D),'METRIC_SQUARE')
    w=rational_vector(t['weights'],lo=n,hi=n);f=rational_vector(t['function'],lo=n,hi=n);L=q(t['lipschitz'])
    require(sum(w)==1 and all(z>=0 for z in w) and L>=0,'MEASURE_OR_LIPSCHITZ')
    for i in range(n):
        require(D[i][i]==0,'METRIC_DIAGONAL')
        for j in range(n):
            require(D[i][j]==D[j][i] and (i==j or D[i][j]>0),'METRIC_SYMMETRY_POSITIVITY')
            require(abs(f[i]-f[j])<=L*D[i][j],'LIPSCHITZ_OBLIGATION')
            for k in range(n):require(D[i][k]<=D[i][j]+D[j][k],'TRIANGLE')
    mean=dot(w,f)
    return {'integral':E(mean),'minimum':E(min(f)),'maximum':E(max(f)),'sup_integral_bound':True,'finite_compact':True,'finite_borel_measurable':True}

def graph_heat(t):
    exact_keys(t,['kind','edge_weights','state','diffusivity']);W=rational_matrix(t['edge_weights'],limit=7);n=len(W)
    require(all(len(z)==n for z in W),'GRAPH_SQUARE');f=rational_vector(t['state'],lo=n,hi=n);k=q(t['diffusivity'])
    require(k>0,'POSITIVE_DIFFUSIVITY')
    require(all(W[i][j]==W[j][i] and W[i][j]>=0 and (i!=j or W[i][j]==0) for i in range(n) for j in range(n)),'GRAPH_NONNEGATIVE_SYMMETRIC')
    slope=[-k*sum((W[i][j]*(f[i]-f[j]) for j in range(n)),Q(0)) for i in range(n)]
    drop=2*k*sum((W[i][j]*(f[i]-f[j])**2 for i in range(n) for j in range(i+1,n)),Q(0))
    require(2*dot(f,slope)==-drop and sum(slope)==0,'GRAPH_ENERGY_IDENTITY')
    return {'time_derivative':EV(slope),'norm_squared_derivative':E(-drop),'dirichlet_dissipation':E(drop),'mass_rate':E(0)}

def cyclic_heat(t):
    exact_keys(t,['kind','signal','diffusivity','laplace_s']);f=rational_vector(t['signal'],lo=4,hi=4);k=q(t['diffusivity']);s=q(t['laplace_s'])
    require(k>=0 and s>0,'SEMIDISCRETE_HEAT_DOMAIN')
    df=[k*(f[(j-1)%4]+f[(j+1)%4]-2*f[j]) for j in range(4)]
    F=dft_real(f);G=dft_real(df);lam=[Q(0),2*k,4*k,2*k]
    require(all(G[j]==(-lam[j]*F[j][0],-lam[j]*F[j][1]) for j in range(4)),'FOURIER_EIGEN_IDENTITY')
    return {'initial_fourier':[EV(pair) for pair in F],'derivative_fourier':[EV(pair) for pair in G],
            'laplace_resolvent':[EV([x/(s+lam[j]) for x in F[j]]) for j in range(4)],'eigenvalues':EV(lam)}

def hermite_asymptotic(t):
    exact_keys(t,['kind','degree','x']);n=t['degree'];require(type(n) is int and 2<=n<=14,'HERMITE_DEGREE')
    x=q(t['x']);require(abs(x)>=1,'ASYMPTOTIC_DOMAIN')
    a=hermite(n);res=psub(psub(polyder(polyder(a)),[Q(0)]+[2*z for z in polyder(a)]),[-2*n*z for z in a]);require(not any(res),'HERMITE_ODE')
    lead=(2*x)**n;actual=polynomial(a,x);bound=sum((Q(factorial(n),factorial(k)*factorial(n-2*k)*4**k)*abs(x)**(-2*k) for k in range(1,n//2+1)),Q(0))
    require(abs(actual/lead-1)<=bound,'ASYMPTOTIC_BOUND')
    return {'coefficients':EV(a),'value':E(actual),'leading_term':E(lead),'relative_error':E(actual/lead-1),'relative_error_bound':E(bound),'ode_residual_zero':True}

def chi4_harmonic(t):
    exact_keys(t,['kind','z','blocks']);z=q(t['z']);n=t['blocks'];require(Q(0)<=z<1 and type(n) is int and 1<=n<=24,'DIRICHLET_SERIES_DOMAIN')
    partial=sum((z**(4*k+1)-z**(4*k+3) for k in range(n)),Q(0));total=z/(1+z*z);tail=z**(4*n+1)/(1+z*z)
    require(partial+tail==total and tail<=z**(4*n+1),'CHARACTER_SUM_REMAINDER')
    return {'character_dft':chi4_dft(),'partial_sum':E(partial),'infinite_generating_value':E(total),'exact_tail':E(tail),'tail_upper_bound':E(z**(4*n+1))}

def quantified_linear(t):
    exact_keys(t,['kind','domain','slope','intercept','bound']);xs=t['domain'];require(type(xs) is list and 1<=len(xs)<=24 and all(type(x) is int and abs(x)<=50 for x in xs) and len(set(xs))==len(xs),'FINITE_QUANTIFIER_DOMAIN')
    a,b,c=q(t['slope']),q(t['intercept']),q(t['bound']);vals=[a*x+b for x in xs];bad=next((i for i,y in enumerate(vals) if y<c),None)
    return {'for_all':bad is None,'evaluations':EV(vals),'witness':None if bad is None else {'element':xs[bad],'value':E(vals[bad])},'minimum':E(min(vals))}

def is_prime(p):
    return type(p) is int and p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def curve_points(t):
    exact_keys(t,['kind','prime','a','b']);p=t['prime'];require(is_prime(p) and 5<=p<=31,'PRIME_FIELD_LIMIT')
    a=t['a'];b=t['b'];require(type(a) is int and type(b) is int and abs(a)<=100 and abs(b)<=100,'CURVE_COEFFICIENTS')
    require((4*a**3+27*b*b)%p!=0,'SINGULAR_CUBIC')
    points=[[x,y] for x in range(p) for y in range(p) if (y*y-x*x*x-a*x-b)%p==0]
    return {'affine_points':points,'projective_count':len(points)+1,'frobenius_trace':p-len(points),'nonsingular':True}

def sampled_mean(t):
    exact_keys(t,['kind','values','probabilities','draws','threshold']);f=rational_vector(t['values'],lo=2,hi=5);n=len(f);pr=rational_vector(t['probabilities'],lo=n,hi=n);k=t['draws'];threshold=q(t['threshold'])
    require(type(k) is int and 1<=k<=4 and n**k<=625 and all(p>=0 for p in pr) and sum(pr)==1,'IID_FINITE_SAMPLING_SCOPE')
    mean=dot(f,pr);var=dot([(z-mean)**2 for z in f],pr)/k;tail=Q(0)
    for draws in product(range(n),repeat=k):
        avg=sum((f[i] for i in draws),Q(0))/k
        if avg>=threshold:
            prob=Q(1)
            for i in draws:prob*=pr[i]
            tail+=prob
    return {'population_mean':E(mean),'sampling_mean':E(mean),'sampling_variance':E(var),'sample_mean_upper_tail':E(tail),'iid_assumption_external':True}

def lqr_optimum(t):
    exact_keys(t,['kind','a','b','state_weight','control_weight','terminal_weight','initial_state','horizon'])
    a,b,qq,r,g,x=[q(t[k]) for k in ('a','b','state_weight','control_weight','terminal_weight','initial_state')];n=t['horizon']
    require(type(n) is int and 1<=n<=5 and qq>=0 and r>0 and g>=0,'LQR_POSITIVE_SCOPE')
    B=[[Q(0)]*n for _ in range(n+1)];C=[x]
    for j in range(n):
        C.append(a*C[-1]);B[j+1]=[a*z for z in B[j]];B[j+1][j]=b
    # J(u)=u^T H u+2 h^T u+base ; H strictly positive by rI.
    H=[[Q(i==j)*r+sum((qq*B[k][i]*B[k][j] for k in range(n)),Q(0))+g*B[-1][i]*B[-1][j] for j in range(n)] for i in range(n)]
    h=[sum((qq*C[k]*B[k][i] for k in range(n)),Q(0))+g*C[-1]*B[-1][i] for i in range(n)]
    require(gram_positive(H),'CONTROL_HESSIAN_NOT_POSITIVE')
    u=linear_solve(H,[-z for z in h]);states=[C[k]+dot(B[k],u) for k in range(n+1)]
    cost=sum((qq*states[k]**2+r*u[k]**2 for k in range(n)),Q(0))+g*states[-1]**2
    require(mvec(H,u)==[-z for z in h],'CONTROL_GRADIENT')
    return {'controls':EV(u),'states':EV(states),'optimal_cost':E(cost),'half_hessian':EM(H),'strict_convexity':True}

def birthdeath(t):
    exact_keys(t,['kind','capacity','birth_rate','death_rate','state_probabilities']);N=t['capacity'];require(type(N) is int and 1<=N<=8,'BIO_CAPACITY')
    birth=q(t['birth_rate']);death=q(t['death_rate']);pi=rational_vector(t['state_probabilities'],lo=N+1,hi=N+1)
    require(birth>=0 and death>=0 and birth+death>0 and all(z>=0 for z in pi) and sum(pi)==1,'BIO_GENERATOR')
    dp=[Q(0)]*(N+1)
    for i,p in enumerate(pi):
        if i<N:
            flux=p*birth*(N-i);dp[i]-=flux;dp[i+1]+=flux
        if i>0:
            flux=p*death*i;dp[i]-=flux;dp[i-1]+=flux
    m=sum((i*pi[i] for i in range(N+1)),Q(0));slope=sum((i*dp[i] for i in range(N+1)),Q(0))
    require(sum(dp)==0 and slope==birth*(N-m)-death*m,'BIO_EXPECTATION_ODE')
    return {'state_derivative':EV(dp),'expected_population':E(m),'mean_ode_derivative':E(slope),'stationary_mean':E(N*birth/(birth+death)),'reaction_model_external':True}

def gf2_rank(M):
    a=[row[:] for row in M];n=len(a);m=len(a[0]);k=0
    for col in range(m):
        pivot=next((r for r in range(k,n) if a[r][col]),None)
        if pivot is None:continue
        a[k],a[pivot]=a[pivot],a[k]
        for j in range(n):
            if j!=k and a[j][col]:a[j]=[a[j][h]^a[k][h] for h in range(m)]
        k+=1
        if k==n:break
    return k
def binary_rows(value,kmax=5,nmax=10):
    require(type(value) is list and 1<=len(value)<=kmax and all(type(r) is list for r in value),'BINARY_ROWS')
    n=len(value[0]);require(1<=n<=nmax and all(len(row)==n and all(type(x) is int and x in (0,1) for x in row) for row in value),'BINARY_MATRIX')
    return value
def linear_code(t):
    exact_keys(t,['kind','generator','crossover']);G=binary_rows(t['generator']);k=len(G);n=len(G[0]);p=q(t['crossover'])
    require(k<=n and gf2_rank(G)==k and 0<=p<=Q(1,2),'LINEAR_CODE_OR_CHANNEL_SCOPE')
    words=[]
    for msg in product((0,1),repeat=k):words.append([sum(msg[i]*G[i][j] for i in range(k))%2 for j in range(n)])
    require(len({tuple(w) for w in words})==2**k,'CODE_RANK')
    distance=min(sum(bit for bit in word) for word in words[1:]) if k else 0
    radius=(distance-1)//2
    success=sum((comb(n,j)*p**j*(1-p)**(n-j) for j in range(radius+1)),Q(0))
    return {'codewords':words,'length':n,'dimension':k,'minimum_distance':distance,'guaranteed_correction_radius':radius,'bsc_success_lower_bound':E(success),'channel_assumption_external':True}

def density_psd(A):return A==transpose(A) and A[0][0]>=0 and A[1][1]>=0 and exact_det(A)>=0
def quantum_channel(t):
    exact_keys(t,['kind','density','kraus']);rho=rational_matrix(t['density'],2,2,limit=2);Ks=t['kraus']
    require(type(Ks) is list and 1<=len(Ks)<=4,'KRAUS_COUNT');Ks=[rational_matrix(z,2,2,limit=2) for z in Ks]
    require(density_psd(rho) and rho[0][0]+rho[1][1]==1,'DENSITY_MATRIX_POSITIVE_TRACE')
    accum=[[Q(0)]*2 for _ in range(2)];out=[[Q(0)]*2 for _ in range(2)]
    for K in Ks:
        Kt=transpose(K);term=multiply(Kt,K);image=multiply(multiply(K,rho),Kt)
        for i in range(2):
            for j in range(2):accum[i][j]+=term[i][j];out[i][j]+=image[i][j]
    require(accum==[[1,0],[0,1]] and density_psd(out) and out[0][0]+out[1][1]==1,'KRAUS_CPTP_CONTRACT')
    purity=lambda A:sum((A[i][j]*A[j][i] for i in range(2) for j in range(2)),Q(0))
    return {'output_density':EM(out),'input_purity':E(purity(rho)),'output_purity':E(purity(out)),'trace_preserved':True,'completely_positive_via_kraus':True}

def universal_hash(t):
    exact_keys(t,['kind','input_bits','tag_bits','first','second']);n=t['input_bits'];m=t['tag_bits'];x=t['first'];y=t['second']
    require(type(n) is int and type(m) is int and 1<=n<=5 and 1<=m<=3 and n*m<=12,'UNIVERSAL_HASH_BUDGET')
    require(type(x) is list and type(y) is list and len(x)==len(y)==n and all(type(z) is int and z in (0,1) for z in x+y) and x!=y,'DISTINCT_BINARY_MESSAGES')
    d=[x[i]^y[i] for i in range(n)];count=0
    for H in product((0,1),repeat=m*n):
        if all(sum(H[j*n+i]*d[i] for i in range(n))%2==0 for j in range(m)):count+=1
    total=2**(m*n);require(Q(count,total)==Q(1,2**m),'HASH_COLLISION_IDENTITY')
    return {'keyspace_size':total,'colliding_keys':count,'collision_probability':E(Q(count,total)),
            'independent_uniform_secret_key_assumption_external':True,'real_world_security_certified':False}

DISPATCH={
 'topology_measure_transport':topology_measure,'graph_heat_energy':graph_heat,'fourier_heat_resolvent':cyclic_heat,
 'hermite_ode_asymptotic':hermite_asymptotic,'chi4_harmonic_dirichlet':chi4_harmonic,
 'finite_quantified_linear':quantified_linear,'finite_curve_count':curve_points,'iid_sample_mean':sampled_mean,
 'scalar_lqr_optimum':lqr_optimum,'finite_birthdeath_mean':birthdeath,'binary_linear_code':linear_code,
 'real_qubit_kraus':quantum_channel,'gf2_universal_hash_collision':universal_hash}
CYCLES=['X05','X06','X07','X13','X14','X02','X03','X08','X10','X21','M94','X16','X22']
KIND_CYCLE=dict(zip(DISPATCH,CYCLES))
DEPENDENCIES={
 'topology_measure_transport':['M54:FINITE_METRIC_COMPACTNESS','M46:FINITE_LIPSCHITZ','M28:FINITE_ATOMIC_INTEGRAL'],
 'graph_heat_energy':['M46:FINITE_QUADRATIC_ENERGY','M35:GRAPH_DIFFUSION_SEMIDISCRETE'],
 'fourier_heat_resolvent':['M42:FOURIER_4','M35:GRAPH_HEAT','M44:LAPLACE_RESOLVENT'],
 'hermite_ode_asymptotic':['M34:SPECIAL_FUNCTION_ODE','M33:HERMITE','M41:EXACT_ASYMPTOTIC_BOUND'],
 'chi4_harmonic_dirichlet':['M11:DIRICHLET_CHARACTER_MOD4','M42:FOURIER_4','M30:CONVERGENT_GENERATING_FUNCTION'],
 'finite_quantified_linear':['M03:FINITE_QUANTIFIER_PROOF','M11:EXACT_RATIONAL_ARITHMETIC','M15:LINEAR_INEQUALITY'],
 'finite_curve_count':['M11:PRIME_FIELD','M14:NONSINGULAR_CUBIC','F19:POLYNOMIAL_WITNESS'],
 'iid_sample_mean':['M28:FINITE_MEASURE','M60:IID_PRODUCT_PROBABILITY','M62:EXACT_SAMPLING_STATISTICS'],
 'scalar_lqr_optimum':['M52:POSITIVE_QUADRATIC','M90:OPTIMALITY','M93:LINEAR_CONTROL'],
 'finite_birthdeath_mean':['M92:FINITE_REACTION_NETWORK','M60:CTMC_GENERATOR','M34:EXPECTATION_ODE'],
 'binary_linear_code':['M94:GF2_CODE','M68:HAMMING_DISTANCE','M60:BERNOULLI_CHANNEL'],
 'real_qubit_kraus':['M15:PSD_MATRIX','M81:QUANTUM_DENSITY','M94:FINITE_CHANNEL'],
 'gf2_universal_hash_collision':['M94:GF2_LINEAR_HASH','M11:FINITE_FIELD','M68:COUNTING','SECURITY:CONDITIONAL_KEY_MODEL']}
CONDITIONAL={'iid_sample_mean','scalar_lqr_optimum','finite_birthdeath_mean','binary_linear_code','gf2_universal_hash_collision'}
SCOPES={k:'FINITE_EXACT_CROSS_FIELD_'+KIND_CYCLE[k]+'_'+k.upper() for k in DISPATCH}

def operate(req):
    require(type(req) is dict and req.get('schema')==TASK,'SCHEMA')
    if req.get('action')=='replay':
        exact_keys(req,['schema','action','certificate']);from .e28_e30_replay import replay
        return replay(req['certificate'])
    exact_keys(req,['schema','action','task']);require(req['action']=='submit' and type(req['task']) is dict,'SUBMIT')
    t=deepcopy(req['task']);k=t.get('kind')
    if k not in DISPATCH:
        return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':'UNKNOWN_KIND','no_mathematical_conclusion':True}
    try:
        data=DISPATCH[k](t);status='CONDITIONAL' if k in CONDITIONAL else 'PROVEN'
        if k=='finite_quantified_linear' and not data['for_all']:status='REFUTED_WITH_WITNESS'
        claim={'status':status,'scope':SCOPES[k],'cycle':KIND_CYCLE[k],'dependencies':DEPENDENCIES[k],
               'values':data,'external_model_assumptions':k in CONDITIONAL}
        cert={'schema':CERT,'task':t,'task_sha256':digest(t),'claim':claim}
        from .e28_e30_replay import replay
        replay(cert)
        return {'schema':RESULT,'disposition':status,'result':claim,'certificate':cert,'axioms_added':0}
    except (ValueError,KeyError,IndexError,TypeError,OverflowError,ZeroDivisionError,RecursionError) as err:
        return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':str(err)[:160],
                'no_mathematical_conclusion':True}
