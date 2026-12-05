"""Independent E28–E30 proof checker: exact rational derivations, not a solver call.

Reconstructs every obligation and result from the typed task; rejects weakened
assumptions, altered dependency lists, unsupported domains and status upgrades.
"""
from __future__ import annotations
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt
from .e12_e14_solver import q, enc, digest
from .e28_e30_solver import CERT,SCOPES,DEPENDENCIES,KIND_CYCLE,CONDITIONAL
class CheckError(ValueError):pass

def check(truth,why):
    if not truth:raise CheckError(why)
def Q(x):return q(x)
def V(a):return [Q(z) for z in a]
def M(a):return [V(z) for z in a]
def E(a):return enc(a)
def EV(a):return [E(z) for z in a]
def EM(a):return [EV(row) for row in a]
def inner(a,b):return sum((a[i]*b[i] for i in range(len(a))),F(0))
def product_matrix(A,B):return [[sum((A[i][k]*B[k][j] for k in range(len(B))),F(0)) for j in range(len(B[0]))] for i in range(len(A))]
def trace(A):return sum(A[i][i] for i in range(len(A)))
def trans(A):return [list(col) for col in zip(*A)]
def det(A):
    if len(A)==1:return A[0][0]
    return sum(((-1)**i)*v*det([row[:i]+row[i+1:] for row in A[1:]]) for i,v in enumerate(A[0]))
def pder(a):return [i*a[i] for i in range(1,len(a))] or [F(0)]
def peval(a,x):
    out=F(0)
    for z in a[::-1]:out=out*x+z
    return out
def parse_task(t,k):
    fields={
    'topology_measure_transport':'distance weights function lipschitz',
    'graph_heat_energy':'edge_weights state diffusivity',
    'fourier_heat_resolvent':'signal diffusivity laplace_s',
    'hermite_ode_asymptotic':'degree x',
    'chi4_harmonic_dirichlet':'z blocks',
    'finite_quantified_linear':'domain slope intercept bound',
    'finite_curve_count':'prime a b',
    'iid_sample_mean':'values probabilities draws threshold',
    'scalar_lqr_optimum':'a b state_weight control_weight terminal_weight initial_state horizon',
    'finite_birthdeath_mean':'capacity birth_rate death_rate state_probabilities',
    'binary_linear_code':'generator crossover',
    'real_qubit_kraus':'density kraus',
    'gf2_universal_hash_collision':'input_bits tag_bits first second'}
    check(k in fields and set(t)==set(fields[k].split())|{'kind'},'TASK_FIELDS')
    return k

def verify_values(t,k,v):
    if k=='topology_measure_transport':
        D=M(t['distance']);n=len(D);w=V(t['weights']);f=V(t['function']);L=Q(t['lipschitz'])
        check(1<=n<=8 and all(len(row)==n for row in D) and len(w)==len(f)==n,'FINITE_METRIC_SHAPE')
        check(L>=0 and all(z>=0 for z in w) and sum(w)==1,'POSITIVE_PROBABILITY_MEASURE')
        for i in range(n):
            for j in range(n):
                check(D[i][i]==0 and D[i][j]==D[j][i] and (i==j or D[i][j]>0),'METRIC_POSITIVITY_SYMMETRY')
                check(abs(f[i]-f[j])<=L*D[i][j],'LIPSCHITZ_CERT')
                for h in range(n):check(D[i][h]<=D[i][j]+D[j][h],'TRIANGLE_CERT')
        integral=inner(f,w);check(min(f)<=integral<=max(f),'FINITE_INTEGRAL_BOUND')
        expected={'integral':E(integral),'minimum':E(min(f)),'maximum':E(max(f)),'sup_integral_bound':True,'finite_compact':True,'finite_borel_measurable':True}
    elif k=='graph_heat_energy':
        W=M(t['edge_weights']);x=V(t['state']);c=Q(t['diffusivity']);n=len(x)
        check(1<=n<=7 and c>0 and len(W)==n and all(len(row)==n for row in W),'GRAPH_SCOPE')
        check(all(W[i][i]==0 and W[i][j]==W[j][i] and W[i][j]>=0 for i in range(n) for j in range(n)),'WEIGHTED_UNDIRECTED_GRAPH')
        diff=[c*sum((W[j][i]*(x[j]-x[i]) for j in range(n)),F(0)) for i in range(n)]
        dissip=-2*inner(x,diff)
        pair_energy=2*c*sum((W[i][j]*(x[i]-x[j])**2 for i in range(n) for j in range(i)),F(0))
        check(sum(diff)==0 and dissip==pair_energy and dissip>=0,'GRAPH_HEAT_ENERGY_DISSIPATION')
        expected={'time_derivative':EV(diff),'norm_squared_derivative':E(-dissip),'dirichlet_dissipation':E(dissip),'mass_rate':E(0)}
    elif k=='fourier_heat_resolvent':
        x=V(t['signal']);c=Q(t['diffusivity']);s=Q(t['laplace_s']);check(len(x)==4 and c>=0 and s>0,'FINITE_HEAT_SCOPE')
        # DFT computed as powers of the exact Gaussian unit (-i).
        unit=[(F(1),F(0)),(F(0),F(-1)),(F(-1),F(0)),(F(0),F(1))]
        def DFT(y):
            return [[sum((y[j]*unit[(j*k)%4][part] for j in range(4)),F(0)) for part in range(2)] for k in range(4)]
        Fhat=DFT(x);velocity=[c*(x[(j-1)%4]+x[(j+1)%4]-2*x[j]) for j in range(4)];Vhat=DFT(velocity)
        eig=[F(0),2*c,4*c,2*c]
        check(all(Vhat[j][i]==-eig[j]*Fhat[j][i] for i in range(2) for j in range(4)),'HEAT_FOURIER_DIAGONALIZATION')
        # The rational Laplace-mode transform solves (s+eigenvalue)*Y=Fhat.
        Y=[[z/(s+eig[j]) for z in Fhat[j]] for j in range(4)]
        check(all((s+eig[j])*Y[j][i]==Fhat[j][i] for j in range(4) for i in range(2)),'LAPLACE_RESOLVENT')
        expected={'initial_fourier':[EV(z) for z in Fhat],'derivative_fourier':[EV(z) for z in Vhat],
                  'laplace_resolvent':[EV(z) for z in Y],'eigenvalues':EV(eig)}
    elif k=='hermite_ode_asymptotic':
        n=t['degree'];x=Q(t['x']);check(type(n) is int and 2<=n<=14 and abs(x)>=1,'HERMITE_ASYMPTOTIC_SCOPE')
        # Independent three-term recurrence H_{n+1}=2x H_n-2n H_{n-1}, as coefficient vectors.
        before=[F(1)];now=[F(0),F(2)]
        for j in range(1,n):
            xx=[F(0)]+[2*z for z in now];length=max(len(xx),len(before));new=[(xx[k] if k<len(xx) else 0)-(2*j*before[k] if k<len(before) else 0) for k in range(length)]
            before,now=now,new
        d1=pder(now);d2=pder(d1)
        check(all((d2[i] if i<len(d2) else 0)-(2*d1[i-1] if 0<=i-1<len(d1) else 0)+2*n*(now[i] if i<len(now) else 0)==0 for i in range(len(now))),'HERMITE_DIFFERENTIAL_EQUATION')
        value=peval(now,x);lead=(2*x)**n
        bound=sum((F(factorial(n),factorial(j)*factorial(n-2*j)*4**j)*abs(x)**(-2*j) for j in range(1,n//2+1)),F(0))
        check(abs((value-lead)/lead)<=bound,'HERMITE_RELATIVE_REMAINDER')
        expected={'coefficients':EV(now),'value':E(value),'leading_term':E(lead),'relative_error':E(value/lead-1),'relative_error_bound':E(bound),'ode_residual_zero':True}
    elif k=='chi4_harmonic_dirichlet':
        z=Q(t['z']);n=t['blocks'];check(0<=z<1 and type(n) is int and 1<=n<=24,'CHARACTER_SERIES_SCOPE')
        # From chi_4(0,1,2,3)=(0,1,0,-1), DFT_4 is (0,-2i,0,2i).
        Fourier=[[0,1 if False else 0],[0,-2],[0,0],[0,2]]
        ps=sum((z**(4*j+1)-z**(4*j+3) for j in range(n)),F(0))
        tot=z/(1+z*z);tail=tot-ps
        check(tail==z**(4*n+1)/(1+z*z) and 0<=tail<=z**(4*n+1),'DIRICHLET_GEOMETRIC_TAIL')
        expected={'character_dft':Fourier,'partial_sum':E(ps),'infinite_generating_value':E(tot),'exact_tail':E(tail),'tail_upper_bound':E(z**(4*n+1))}
    elif k=='finite_quantified_linear':
        xs=t['domain'];check(type(xs) is list and 1<=len(xs)<=24 and all(type(x) is int and abs(x)<=50 for x in xs) and len(set(xs))==len(xs),'LOGICAL_FINITE_DOMAIN')
        a,b,c=Q(t['slope']),Q(t['intercept']),Q(t['bound']);ys=[a*x+b for x in xs];bad=[i for i in range(len(xs)) if ys[i]<c]
        witness=None if not bad else {'element':xs[bad[0]],'value':E(ys[bad[0]])}
        expected={'for_all':not bad,'evaluations':EV(ys),'witness':witness,'minimum':E(min(ys))}
    elif k=='finite_curve_count':
        p=t['prime'];a=t['a'];b=t['b'];check(type(p) is int and 5<=p<=31 and all(p%d!=0 for d in range(2,isqrt(p)+1)),'PRIME_FIELD_CERT')
        check(type(a) is int and type(b) is int and abs(a)<=100 and abs(b)<=100 and (4*a**3+27*b*b)%p!=0,'SMOOTH_WEIERSTRASS_CUBIC')
        # For each x, test each square y^2 in GF(p), not solver's two-loop expression.
        square_roots={h:[y for y in range(p) if (y*y-h)%p==0] for h in range(p)}
        points=sorted([[x,y] for x in range(p) for y in square_roots[(x*x*x+a*x+b)%p]])
        expected={'affine_points':points,'projective_count':len(points)+1,'frobenius_trace':p-len(points),'nonsingular':True}
    elif k=='iid_sample_mean':
        values=V(t['values']);P=V(t['probabilities']);n=len(values);m=t['draws'];threshold=Q(t['threshold'])
        check(2<=n<=5 and len(P)==n and type(m) is int and 1<=m<=4 and n**m<=625 and all(p>=0 for p in P) and sum(P)==1,'EXACT_IID_FINITE_MODEL')
        # Compute expectation and dispersion directly by finite product enumeration.
        avg=F(0);avg2=F(0);tail=F(0)
        for indices in product(range(n),repeat=m):
            prob=F(1)
            for i in indices:prob*=P[i]
            a=sum((values[i] for i in indices),F(0))/m
            avg+=prob*a;avg2+=prob*a*a
            if a>=threshold:tail+=prob
        population=inner(values,P);variance=avg2-avg*avg
        check(avg==population and variance>=0,'IID_EXPECTATION_VARIANCE')
        expected={'population_mean':E(population),'sampling_mean':E(avg),'sampling_variance':E(variance),'sample_mean_upper_tail':E(tail),'iid_assumption_external':True}
    elif k=='scalar_lqr_optimum':
        a,b,qw,r,terminal,x0=[Q(t[z]) for z in ('a','b','state_weight','control_weight','terminal_weight','initial_state')]
        n=t['horizon'];check(type(n) is int and 1<=n<=5 and qw>=0 and r>0 and terminal>=0,'FINITE_CONVEX_CONTROL_MODEL')
        # Reconstruct J(u) by evaluating the original state recurrence on basis vectors.
        def objective(u):
            s=x0;total=F(0)
            for j in range(n):
                total+=qw*s*s+r*u[j]*u[j]
                s=a*s+b*u[j]
            return total+terminal*s*s
        zero=[F(0)]*n;J0=objective(zero);Jplus=[];Jminus=[]
        for i in range(n):
            u=zero[:];u[i]=1;Jplus.append(objective(u))
            u[i]=-1;Jminus.append(objective(u))
        H=[[F(0)]*n for _ in range(n)];h=[]
        for i in range(n):
            H[i][i]=(Jplus[i]+Jminus[i]-2*J0)/2;h.append((Jplus[i]-Jminus[i])/4)
        for i in range(n):
            for j in range(i):
                u=zero[:];u[i]=u[j]=1
                H[i][j]=H[j][i]=(objective(u)-Jplus[i]-Jplus[j]+J0)/2
        check(all(det([row[:j] for row in H[:j]])>0 for j in range(1,n+1)),'CONVEX_QUADRATIC_SPD')
        u=V(v['controls']);check(len(u)==n,'CONTROL_DIMENSION')
        check(all(sum((H[i][j]*u[j] for j in range(n)),F(0))+h[i]==0 for i in range(n)),'GLOBAL_STATIONARITY')
        state=x0;states=[state]
        for ui in u:state=a*state+b*ui;states.append(state)
        expected={'controls':EV(u),'states':EV(states),'optimal_cost':E(objective(u)),'half_hessian':EM(H),'strict_convexity':True}
    elif k=='finite_birthdeath_mean':
        n=t['capacity'];lam=Q(t['birth_rate']);mu=Q(t['death_rate'])
        check(type(n) is int and 1<=n<=8 and lam>=0 and mu>=0 and lam+mu>0,'BIRTHDEATH_GENERATOR_SCOPE')
        pi=V(t['state_probabilities']);check(len(pi)==n+1 and all(p>=0 for p in pi) and sum(pi)==1,'EXACT_INITIAL_PROBABILITY')
        # Derive forward Kolmogorov equations as inflow minus outflow.
        dp=[]
        for j in range(n+1):
            d=-(lam*(n-j)+mu*j)*pi[j]
            if j>0:d+=lam*(n-j+1)*pi[j-1]
            if j<n:d+=mu*(j+1)*pi[j+1]
            dp.append(d)
        mean=sum((j*pi[j] for j in range(n+1)),F(0))
        rate=sum((j*dp[j] for j in range(n+1)),F(0))
        check(sum(dp)==0 and rate==lam*(n-mean)-mu*mean,'BIO_EXPECTATION_MASTER_EQUATION')
        expected={'state_derivative':EV(dp),'expected_population':E(mean),'mean_ode_derivative':E(rate),'stationary_mean':E(n*lam/(lam+mu)),'reaction_model_external':True}
    elif k=='binary_linear_code':
        G=t['generator'];kdim=len(G);n=len(G[0]);p=Q(t['crossover'])
        check(1<=kdim<=5 and 1<=n<=10 and kdim<=n and all(len(row)==n and all(type(z) is int and z in (0,1) for z in row) for row in G) and 0<=p<=F(1,2),'GF2_LINEAR_CHANNEL_SCOPE')
        # Independent rank proof via injectivity of the full codebook.
        codebook=sorted([[sum((m[i]*G[i][j] for i in range(kdim)))%2 for j in range(n)] for m in product((0,1),repeat=kdim)])
        check(len({tuple(z) for z in codebook})==2**kdim,'CODE_DIMENSION_FAILURE')
        d=min(sum(z) for z in codebook if any(z));radius=(d-1)//2
        success=sum((comb(n,j)*p**j*(1-p)**(n-j) for j in range(radius+1)),F(0))
        expected={'codewords':[[sum(msg[i]*G[i][j] for i in range(kdim))%2 for j in range(n)] for msg in product((0,1),repeat=kdim)],
                  'length':n,'dimension':kdim,'minimum_distance':d,'guaranteed_correction_radius':radius,
                  'bsc_success_lower_bound':E(success),'channel_assumption_external':True}
    elif k=='real_qubit_kraus':
        rho=M(t['density']);Ks=[M(z) for z in t['kraus']]
        check(len(rho)==2 and all(len(row)==2 for row in rho) and 1<=len(Ks)<=4 and all(len(K)==2 and all(len(row)==2 for row in K) for K in Ks),'TWO_LEVEL_Q_CHANNEL')
        def PSD(A):return A==trans(A) and A[0][0]>=0 and A[1][1]>=0 and det(A)>=0
        check(PSD(rho) and trace(rho)==1,'INPUT_DENSITY')
        sumkk=[[F(0)]*2 for _ in range(2)];out=[[F(0)]*2 for _ in range(2)]
        for K in Ks:
            a=product_matrix(trans(K),K);b=product_matrix(product_matrix(K,rho),trans(K))
            for i in range(2):
                for j in range(2):sumkk[i][j]+=a[i][j];out[i][j]+=b[i][j]
        check(sumkk==[[1,0],[0,1]] and PSD(out) and trace(out)==1,'KRAUS_TRACE_PRESERVING_CP')
        purity=lambda A:trace(product_matrix(A,A))
        expected={'output_density':EM(out),'input_purity':E(purity(rho)),'output_purity':E(purity(out)),
                  'trace_preserved':True,'completely_positive_via_kraus':True}
    elif k=='gf2_universal_hash_collision':
        n=t['input_bits'];m=t['tag_bits'];x=t['first'];y=t['second']
        check(type(n) is int and type(m) is int and 1<=n<=5 and 1<=m<=3 and n*m<=12,'HASH_RESOURCE_BUDGET')
        check(type(x) is list and type(y) is list and len(x)==len(y)==n and x!=y and all(type(z) is int and z in (0,1) for z in x+y),'DISTINCT_MESSAGES')
        # Exact independent row-counting proof: for each nonzero difference,
        # one freely chosen pivot column determines each row's parity.
        d=[x[i]^y[i] for i in range(n)];check(any(d),'NONZERO_DIFFERENCE')
        total=2**(m*n);count=(2**(n-1))**m
        # Additional independent sample test directly enumerates for small n*m.
        got=sum(all(sum((bits[j*n+i]*d[i] for i in range(n)))%2==0 for j in range(m)) for bits in product((0,1),repeat=m*n))
        check(got==count,'GF2_COLLISION_ENUMERATION')
        expected={'keyspace_size':total,'colliding_keys':count,'collision_probability':E(F(1,2**m)),
                  'independent_uniform_secret_key_assumption_external':True,'real_world_security_certified':False}
    else:raise CheckError('UNKNOWN_CERTIFICATE_FAMILY')
    check(v==expected,'INDEPENDENT_CERTIFICATE_VALUE_MISMATCH')

def replay(c):
    check(type(c) is dict and set(c)=={'schema','task','task_sha256','claim'} and c.get('schema')==CERT,'CERTIFICATE_SCHEMA')
    task=c['task'];claim=c['claim'];check(type(task) is dict and type(claim) is dict,'CERTIFICATE_OBJECTS')
    check(digest(task)==c['task_sha256'],'HASH_PIN')
    k=task.get('kind');check(k in SCOPES and set(claim)=={'status','scope','cycle','dependencies','values','external_model_assumptions'},'CERTIFICATE_FIELDS')
    check(claim['scope']==SCOPES[k] and claim['cycle']==KIND_CYCLE[k] and claim['dependencies']==DEPENDENCIES[k],'EVIDENCE_DEPENDENCIES_OR_SCOPE')
    check(claim['external_model_assumptions'] is (k in CONDITIONAL),'MODEL_ASSUMPTION_FLAG')
    if k=='finite_quantified_linear':
        correct='PROVEN' if claim['values']['for_all'] is True else 'REFUTED_WITH_WITNESS'
    else:correct='CONDITIONAL' if k in CONDITIONAL else 'PROVEN'
    check(claim['status']==correct,'INVALID_EPISTEMIC_PROMOTION')
    try:
        parse_task(task,k)
        verify_values(task,k,claim['values'])
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,ZeroDivisionError,RecursionError,AssertionError) as error:
        raise CheckError('EXACT_REPLAY_REJECTED: '+str(error)) from error
    return {'disposition':'INDEPENDENT_EXACT_REPLAY_VERIFIED','certified_kind':k,'cycle':KIND_CYCLE[k],
            'scope':SCOPES[k],'new_axioms':0}
