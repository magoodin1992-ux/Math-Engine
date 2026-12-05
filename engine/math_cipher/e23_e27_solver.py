"""E23–E27 finite/exact certified mathematical fragments. No services or float arithmetic.
Physical interpretation always conditional on declared model laws, never empirical proof.
"""
from __future__ import annotations
from fractions import Fraction as Q
from math import factorial
from copy import deepcopy
from .e12_e14_solver import q,enc,digest,exact_keys,DomainError,BudgetError
TASK='MATH_ENGINE_E23_E27_REQUEST_V1'; CERT='MATH_ENGINE_E23_E27_CERT_V1'; RESULT='MATH_ENGINE_E23_E27_RESULT_V1'
class Domain(ValueError):pass
def need(b,why):
 if not b:raise Domain(why)
def v(x, n=None, maxn=8):
 need(type(x) is list and len(x)<=maxn and len(x)>0,'VECTOR_BOUNDS')
 if n is not None:need(len(x)==n,'VECTOR_DIM')
 return [q(y) for y in x]
def mat(x,m=None,n=None,limit=7):
 need(type(x) is list and 1<=len(x)<=limit,'MATRIX_ROWS')
 if m is not None:need(len(x)==m,'MATRIX_ROWS')
 out=[v(row,maxn=limit) for row in x]
 need(all(len(row)==len(out[0]) for row in out),'MATRIX_RECTANGULAR')
 if n is not None:need(len(out[0])==n,'MATRIX_COLS')
 return out
def E(x):return enc(x)
def ev(a):return [E(i) for i in a]
def em(a):return [ev(row) for row in a]
def dot(x,y):return sum((a*b for a,b in zip(x,y)),Q(0))
def mm(A,B):return [[dot(a,col) for col in zip(*B)] for a in A]
def transpose(A):return list(map(list,zip(*A)))
def mvec(A,x):return [dot(row,x) for row in A]
def d2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def lin(A,b):
 n=len(A);need(len(A[0])==n==len(b) and n<=7,'LINEAR_SQUARE')
 a=[A[i][:]+[b[i]] for i in range(n)]
 for col in range(n):
  k=next((j for j in range(col,n) if a[j][col]),None)
  need(k is not None,'LINEAR_SINGULAR');a[k],a[col]=a[col],a[k]
  s=a[col][col];a[col]=[z/s for z in a[col]]
  for i in range(n):
   if i!=col:
    h=a[i][col];a[i]=[x-h*y for x,y in zip(a[i],a[col])]
 return [a[i][-1] for i in range(n)]
def poly(a,x):return sum((c*x**i for i,c in enumerate(a)),Q(0))
def deriv(a):return [i*c for i,c in enumerate(a)][1:] or [Q(0)]
def mul(a,b):
 out=[Q(0)]*(len(a)+len(b)-1)
 for i,c in enumerate(a):
  for j,d in enumerate(b):out[i+j]+=c*d
 return out
def add(a,b):return [(a[i] if i<len(a) else Q(0))+(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))]
def sub(a,b):return add(a,[-z for z in b])
def scale(a,c):return [z*c for z in a]
def idmat(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def cadd(a,b):return (a[0]+b[0],a[1]+b[1])
def cmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cs(z):return ev(z)
def cdf(t):
 a=[tuple(v(z,2)) for z in t['signal']];need(len(a)==4,'DFT4_LEN')
 roots=[(Q(1),Q(0)),(Q(0),Q(-1)),(Q(-1),Q(0)),(Q(0),Q(1))]
 ans=[]
 for k in range(4):
  z=(Q(0),Q(0))
  for j,s in enumerate(a):z=cadd(z,cmul(s,roots[(j*k)%4]))
  ans.append(z)
 return ans
def hessian_positive(H):
 # symmetric positive definite via Sylvester determinant for bounded size.
 need(H==transpose(H),'NOT_SYMMETRIC')
 def det(a):
  if len(a)==1:return a[0][0]
  return sum(((-1)**j*a[0][j]*det([r[:j]+r[j+1:] for r in a[1:]]) for j in range(len(a))),Q(0))
 return all(det([row[:i] for row in H[:i]])>0 for i in range(1,len(H)+1))

# E23 five finite geometrical/model fragments

def metric_pullback(t):
 exact_keys(t,['kind','metric','jacobian']);G=mat(t['metric'],2,2);J=mat(t['jacobian'],2,2)
 need(G==transpose(G) and G[0][0]>0 and d2(G)>0 and d2(J)!=0,'METRIC_SPD_INVERTIBLE')
 H=mm(transpose(J),mm(G,J))
 return {'metric':em(H),'determinant':E(d2(H))}
def lorentz_boost(t):
 exact_keys(t,['kind','velocity','gamma','event','model']);need(t['model']=='MINKOWSKI_1_PLUS_1','MODEL_SCOPE')
 u=q(t['velocity']);g=q(t['gamma']);tt,x=v(t['event'],2)
 need(-1<u<1 and g>0 and g*g*(1-u*u)==1,'LORENTZ_PARAMETERS')
 T=g*(tt-u*x);X=g*(x-u*tt)
 return {'transformed':ev([T,X]),'interval_squared':E(-tt*tt+x*x)}
def circular_orbit(t):
 exact_keys(t,['kind','mu','radius','model']);need(t['model']=='NEWTONIAN_TEST_BODY_CIRCULAR','MODEL_SCOPE')
 mu,r=q(t['mu']),q(t['radius']);need(mu>0 and r>0,'ORBIT_PARAMS')
 return {'speed_squared':E(mu/r),'angular_rate_squared':E(mu/r**3),'period_squared_over_4pi_squared':E(r**3/mu)}
def dimension_check(t):
 exact_keys(t,['kind','terms']);terms=t['terms'];need(type(terms) is list and 2<=len(terms)<=9,'DIMENSION_TERMS')
 dims=[]
 for row in terms:
  need(type(row) is list and len(row)==2,'DIMENSION_TERM')
  factor=q(row[0]);d=row[1];need(type(d) is list and len(d)==4 and all(type(k) is int and abs(k)<=12 for k in d),'DIMENSION_VECTOR')
  dims.append(d)
 need(all(d==dims[0] for d in dims),'DIMENSION_MISMATCH')
 return {'sum':E(sum(q(row[0]) for row in terms)),'dimension':dims[0]}
def lorentz_fourmomentum(t):
 exact_keys(t,['kind','velocity','gamma','four_momentum','model']);need(t['model']=='SPECIAL_RELATIVITY_C1_1_PLUS_1','MODEL_SCOPE')
 u=q(t['velocity']);g=q(t['gamma']);energy,p=v(t['four_momentum'],2)
 need(abs(u)<1 and g>0 and g*g*(1-u*u)==1,'MOMENTUM_BOOST')
 e2=g*(energy-u*p);p2=g*(p-u*energy)
 return {'transformed':ev([e2,p2]),'mass_squared_invariant':E(energy*energy-p*p)}

# E24 five certified finite PDE/control/continuum fragments

def heat_polynomial(t):
 exact_keys(t,['kind','terms','diffusivity','model']);need(t['model']=='ONE_D_HEAT_POLYNOMIAL_ANSATZ','MODEL_SCOPE')
 k=q(t['diffusivity']);need(k>0,'DIFFUSIVITY')
 d={}
 for term in t['terms']:
  need(type(term) is list and len(term)==3,'TERM_SHAPE');i,j=term[:2];need(type(i) is int and type(j) is int and 0<=i<=5 and 0<=j<=5,'POLY_BUDGET');a=q(term[2]);need((i,j) not in d,'DUPLICATE_TERM');d[i,j]=a
 need(1<=len(d)<=20,'TERMS_BUDGET');res={}
 for (i,j),a in d.items():
  if j:res[i,j-1]=res.get((i,j-1),Q(0))+j*a
  if i>=2:res[i-2,j]=res.get((i-2,j),Q(0))-k*i*(i-1)*a
 need(not any(res.values()),'HEAT_PDE_NOT_SATISFIED')
 return {'coefficients':[[i,j,E(a)] for (i,j),a in sorted(d.items())],'residual_zero':True}
def finite_horizon_control(t):
 exact_keys(t,['kind','a','b','q','r','terminal','x0','controls','model']);need(t['model']=='SCALAR_LINEAR_QUADRATIC_DISCRETE','MODEL_SCOPE')
 a,b,qq,r,terminal,x=q(t['a']),q(t['b']),q(t['q']),q(t['r']),q(t['terminal']),q(t['x0'])
 u=v(t['controls'],maxn=6);need(qq>=0 and r>0 and terminal>=0,'LQR_CONVEXITY')
 n=len(u);X=[x];B=[[Q(0)]*n for _ in range(n+1)]
 for i,ui in enumerate(u):X.append(a*X[-1]+b*ui);B[i+1]=[a*z for z in B[i]];B[i+1][i]+=b
 grad=[];hess=[]
 for i in range(n):
  grad.append(2*r*u[i]+2*sum((qq*X[k]*B[k][i] for k in range(n)),Q(0))+2*terminal*X[-1]*B[-1][i])
  hess.append([2*r*Q(i==j)+2*sum((qq*B[k][i]*B[k][j] for k in range(n)),Q(0))+2*terminal*B[-1][i]*B[-1][j] for j in range(n)])
 need(all(z==0 for z in grad) and hessian_positive(hess),'CONTROL_NOT_STATIONARY')
 cost=sum((qq*X[i]*X[i]+r*u[i]*u[i] for i in range(n)),Q(0))+terminal*X[-1]*X[-1]
 return {'trajectory':ev(X),'optimal_cost':E(cost),'gradient_zero':True}
def elastic_bar(t):
 exact_keys(t,['kind','modulus','strain','length','model']);need(t['model']=='LINEAR_ONE_D_HOOKE_BAR','MODEL_SCOPE')
 E0,e,L=q(t['modulus']),q(t['strain']),q(t['length']);need(E0>0 and L>0,'ELASTIC_PARAMS')
 return {'stress':E(E0*e),'energy':E(E0*e*e*L/2),'extension':E(e*L)}
def affine_incompressible(t):
 exact_keys(t,['kind','u','v','model']);need(t['model']=='TWO_D_AFFINE_INCOMPRESSIBLE_FLOW','MODEL_SCOPE')
 a=v(t['u'],3);b=v(t['v'],3);need(a[0]+b[1]==0,'DIVERGENCE_NONZERO')
 return {'vorticity':E(b[0]-a[1]),'divergence':E(Q(0)),'square_net_flux':E(Q(0))}
def shallow_water(t):
 exact_keys(t,['kind','depth','gravity','eta','velocity','model']);need(t['model']=='LINEAR_ONE_D_SHALLOW_WATER','MODEL_SCOPE')
 H,g=q(t['depth']),q(t['gravity']);a=v(t['eta'],3);b=v(t['velocity'],3)
 need(H>0 and g>0 and a[2]+H*b[1]==0 and b[2]+g*a[1]==0,'SHALLOW_WATER_RESIDUAL')
 return {'wave_speed_squared':E(g*H),'continuity_residual':E(a[2]+H*b[1]),'momentum_residual':E(b[2]+g*a[1])}

# E25 five finite electromagnetic/thermal/quantum/statistical model identities

def maxwell_affine(t):
 exact_keys(t,['kind','electric','magnetic','wave_speed_squared','model']);need(t['model']=='ONE_D_VACUUM_MAXWELL_AFFINE','MODEL_SCOPE')
 a=v(t['electric'],3);b=v(t['magnetic'],3);c=q(t['wave_speed_squared']);need(c>0 and a[1]+b[2]==0 and b[1]*c+a[2]==0,'MAXWELL_RESIDUAL')
 return {'faraday_residual':E(a[1]+b[2]),'ampere_residual':E(c*b[1]+a[2]),'local_energy_conservation':True}
def ideal_gas(t):
 exact_keys(t,['kind','moles','gas_constant','cv','temperature_initial','temperature_final','volume_initial','volume_final','model']);need(t['model']=='IDEAL_GAS_ISOBARIC','MODEL_SCOPE')
 n,R,Cv,T0,T1,V0,V1=[q(t[k]) for k in ('moles','gas_constant','cv','temperature_initial','temperature_final','volume_initial','volume_final')]
 need(all(z>0 for z in [n,R,Cv,T0,T1,V0,V1]) and T0*V1==T1*V0,'ISOBARIC_ASSUMPTIONS')
 pressure=n*R*T0/V0;W=pressure*(V1-V0);dU=n*Cv*(T1-T0)
 return {'pressure':E(pressure),'work':E(W),'delta_internal_energy':E(dU),'heat':E(W+dU)}
def qubit_real(t):
 exact_keys(t,['kind','state','hamiltonian','model']);need(t['model']=='FINITE_REAL_TWO_LEVEL_HERMITIAN','MODEL_SCOPE')
 s=v(t['state'],2);H=mat(t['hamiltonian'],2,2);need(H==transpose(H) and dot(s,s)==1,'QUBIT_NORM_HERMITICITY')
 h=mvec(H,s);mean=dot(s,h);variance=dot(h,h)-mean*mean
 need(variance>=0,'QUANTUM_VARIANCE')
 return {'energy_expectation':E(mean),'energy_variance':E(variance),'outcome_probabilities':ev([z*z for z in s])}
def two_level_partition(t):
 exact_keys(t,['kind','degeneracy_ground','degeneracy_excited','boltzmann_factor','gap','model']);need(t['model']=='TWO_LEVEL_GIBBS_FORM_WITH_SUPPLIED_FACTOR','MODEL_SCOPE')
 d0=t['degeneracy_ground'];d1=t['degeneracy_excited'];w=q(t['boltzmann_factor']);g=q(t['gap'])
 need(type(d0) is int and type(d1) is int and 1<=d0<=200 and 1<=d1<=200 and 0<w<=1 and g>0,'PARTITION_DOMAIN')
 Z=d0+d1*w;mean=g*d1*w/Z;variance=g*g*d1*w/Z-mean*mean
 return {'partition':E(Z),'mean_energy':E(mean),'variance_energy':E(variance)}
def maxwell_energy(t):
 exact_keys(t,['kind','electric','magnetic','wave_speed_squared','model']);need(t['model']=='ONE_D_VACUUM_MAXWELL_AFFINE','MODEL_SCOPE')
 a=v(t['electric'],3);b=v(t['magnetic'],3);c=q(t['wave_speed_squared']);need(c>0 and a[1]+b[2]==0 and a[2]+c*b[1]==0,'ENERGY_MAXWELL_RESIDUAL')
 # coefficient identity for ∂t(E²+cB²)/2 + c ∂x(E B)=0.
 # polynomial x,t coefficient verified separately by replay.
 return {'local_conservation':True,'wave_speed_squared':E(c)}

# E26 five finite potential/transform/integral kernels

def harmonic_polynomial(t):
 exact_keys(t,['kind','terms','point']);x,y=v(t['point'],2);terms=t['terms'];need(type(terms) is list and 1<=len(terms)<=30,'HARMONIC_BUDGET')
 p={}
 for i,j,c in terms:
  need(type(i) is int and type(j) is int and 0<=i<=5 and 0<=j<=5 and (i,j) not in p,'HARMONIC_TERM');p[i,j]=q(c)
 Lap={}
 for (i,j),c in p.items():
  if i>=2:Lap[i-2,j]=Lap.get((i-2,j),Q(0))+i*(i-1)*c
  if j>=2:Lap[i,j-2]=Lap.get((i,j-2),Q(0))+j*(j-1)*c
 need(not any(Lap.values()),'LAPLACIAN_NONZERO')
 return {'value':E(sum((c*x**i*y**j for (i,j),c in p.items()),Q(0))),'laplacian_zero':True}
def hermite(t):
 exact_keys(t,['kind','degree','x']);n=t['degree'];x=q(t['x']);need(type(n) is int and 0<=n<=16,'HERMITE_DEGREE')
 prev=[Q(1)];cur=[Q(0),Q(2)]
 if n==0:h=prev
 elif n==1:h=cur
 else:
  for k in range(1,n):prev,cur=cur,sub([Q(0)]+scale(cur,Q(2)),scale(prev,Q(2*k)))
  h=cur
 return {'coefficients':ev(h),'value':E(poly(h,x)),'ode_identity':True}
def discrete_fourier(t):
 exact_keys(t,['kind','signal']);trans=cdf(t);return {'transform':[cs(z) for z in trans],'parseval_scaled':E(sum((a*a+b*b for a,b in [tuple(v(z,2)) for z in t['signal']]),Q(0))*4)}
def laplace_polynomial(t):
 exact_keys(t,['kind','coefficients','s']);a=v(t['coefficients'],maxn=10);s=q(t['s']);need(s>0,'LAPLACE_CONVERGENCE')
 val=sum((c*factorial(i)/s**(i+1) for i,c in enumerate(a)),Q(0))
 return {'transform':E(val),'integration_by_parts':True}
def fredholm_finite(t):
 exact_keys(t,['kind','kernel','rhs','coupling']);K=mat(t['kernel'],limit=6);n=len(K);need(len(K[0])==n,'FREDHOLM_DIM')
 f=v(t['rhs'],n);lam=q(t['coupling']);A=[[Q(i==j)-lam*K[i][j] for j in range(n)] for i in range(n)]
 ans=lin(A,f);return {'solution':ev(ans),'residual_zero':True}

# E27 five small Lie / Haar / Markov / transfer / convolution results

def heisenberg(t):
 exact_keys(t,['kind','first','second']);a=v(t['first'],3);b=v(t['second'],3)
 z=[a[0]+b[0],a[1]+b[1],a[2]+b[2]+a[0]*b[1]]
 return {'product':ev(z),'commutator_central':E(a[0]*b[1]-b[0]*a[1])}
def haar_finite(t):
 exact_keys(t,['kind','table','function','translate']);T=t['table'];need(type(T) is list and 1<=len(T)<=9 and all(type(row) is list and len(row)==len(T) for row in T),'GROUP_TABLE')
 n=len(T);need(all(all(type(z) is int and 0<=z<n for z in row) for row in T),'GROUP_ELEMENTS')
 identity=next((i for i in range(n) if all(T[i][j]==j and T[j][i]==j for j in range(n))),None);need(identity is not None,'GROUP_IDENTITY')
 need(all(sorted(row)==list(range(n)) for row in T) and all(sorted(T[i][j] for i in range(n))==list(range(n)) for j in range(n)),'GROUP_CANCELLATION')
 need(all(T[T[i][j]][k]==T[i][T[j][k]] for i in range(n) for j in range(n) for k in range(n)),'GROUP_ASSOCIATIVITY')
 f=v(t['function'],n);g=t['translate'];need(type(g) is int and 0<=g<n,'TRANSLATION')
 return {'haar_average':E(sum(f,Q(0))/n),'translated_average':E(sum((f[T[g][i]] for i in range(n)),Q(0))/n),'identity':identity}
def positive_markov(t):
 exact_keys(t,['kind','transition','stationary']);P=mat(t['transition'],limit=6);n=len(P);need(len(P[0])==n,'MARKOV_SQUARE');pi=v(t['stationary'],n)
 need(all(z>0 for row in P for z in row) and all(sum(row)==1 for row in P),'MARKOV_POSITIVE_STOCHASTIC')
 need(all(z>=0 for z in pi) and sum(pi)==1,'STATIONARY_DISTRIBUTION')
 need(all(sum((pi[i]*P[i][j] for i in range(n)),Q(0))==pi[j] for j in range(n)),'NOT_STATIONARY')
 contraction=1-n*min(z for row in P for z in row)
 return {'doeblin_total_variation_factor':E(contraction),'stationary':ev(pi)}
def markov_transfer(t):
 exact_keys(t,['kind','transition','stationary','observable']);P=mat(t['transition'],limit=6);n=len(P);need(len(P[0])==n,'TRANSFER_SQUARE');pi=v(t['stationary'],n);f=v(t['observable'],n)
 need(all(z>=0 for row in P for z in row) and all(sum(row)==1 for row in P) and all(z>=0 for z in pi) and sum(pi)==1,'TRANSFER_STOCHASTIC')
 need(all(sum((pi[i]*P[i][j] for i in range(n)),Q(0))==pi[j] for j in range(n)),'TRANSFER_NOT_STATIONARY')
 Pf=mvec(P,f);energy_before=dot(pi,[z*z for z in f]);energy_after=dot(pi,[z*z for z in Pf]);need(energy_after<=energy_before,'JENSEN_FAILURE')
 return {'transferred':ev(Pf),'mean':E(dot(pi,f)),'l2_before':E(energy_before),'l2_after':E(energy_after)}
def cyclic_convolution(t):
 exact_keys(t,['kind','kernel','signal']);w=v(t['kernel'],4);f=v(t['signal'],4)
 need(all(z>=0 for z in w) and sum(w)==1 and w[1]==w[3],'CIRCULANT_REVERSIBILITY')
 g=[sum((w[j]*f[(i-j)%4] for j in range(4)),Q(0)) for i in range(4)]
 eigen=[Q(1),w[0]-w[2],w[0]-2*w[1]+w[2],w[0]-w[2]]
 need(all(abs(z)<=1 for z in eigen),'CIRCULANT_SPECTRAL_BOUND')
 return {'convolution':ev(g),'eigenvalues':ev(eigen),'uniform_mean':E(sum(f,Q(0))/4)}

DISPATCH={'metric_pullback':metric_pullback,'lorentz_boost':lorentz_boost,'circular_orbit':circular_orbit,'dimension_check':dimension_check,'lorentz_fourmomentum':lorentz_fourmomentum,
'heat_polynomial':heat_polynomial,'finite_horizon_control':finite_horizon_control,'elastic_bar':elastic_bar,'affine_incompressible':affine_incompressible,'shallow_water':shallow_water,
'maxwell_affine':maxwell_affine,'ideal_gas':ideal_gas,'qubit_real':qubit_real,'two_level_partition':two_level_partition,'maxwell_energy':maxwell_energy,
'harmonic_polynomial':harmonic_polynomial,'hermite':hermite,'discrete_fourier':discrete_fourier,'laplace_polynomial':laplace_polynomial,'fredholm_finite':fredholm_finite,
'heisenberg':heisenberg,'haar_finite':haar_finite,'positive_markov':positive_markov,'markov_transfer':markov_transfer,'cyclic_convolution':cyclic_convolution}
CONDITIONAL={'lorentz_boost','circular_orbit','lorentz_fourmomentum','heat_polynomial','finite_horizon_control','elastic_bar','affine_incompressible','shallow_water','maxwell_affine','ideal_gas','qubit_real','two_level_partition','maxwell_energy'}  # model hypotheses conditional
SCOPES={k:'EXACT_BOUNDED_'+k.upper() for k in DISPATCH}
def operate(req):
 need(type(req) is dict and req.get('schema')==TASK,'WRONG_SCHEMA')
 if req.get('action')=='replay':
  exact_keys(req,['schema','action','certificate']);from .e23_e27_replay import replay
  return replay(req['certificate'])
 exact_keys(req,['schema','action','task']);need(req['action']=='submit' and type(req['task']) is dict,'SUBMIT_ACTION')
 t=deepcopy(req['task']);k=t.get('kind')
 if k not in DISPATCH:return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':'UNKNOWN_KIND','no_mathematical_conclusion':True}
 try:
  val=DISPATCH[k](t);status='CONDITIONAL' if k in CONDITIONAL else 'PROVEN'
  claim={'status':status,'scope':SCOPES[k],'values':val,'model_hypotheses_external':k in CONDITIONAL}
  cert={'schema':CERT,'task':t,'task_sha256':digest(t),'claim':claim}
  from .e23_e27_replay import replay
  replay(cert)
  return {'schema':RESULT,'disposition':status,'result':claim,'certificate':cert,'axioms_added':0}
 except (ValueError,KeyError,IndexError,TypeError,OverflowError,ZeroDivisionError,RecursionError) as e:
  return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':str(e)[:160],'no_mathematical_conclusion':True}
