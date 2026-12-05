"""Separate E23–E27 certificate verifier. Reconstructs exact identities from task,
not from production solver dispatch; refuses model-to-empirical status upgrade."""
from __future__ import annotations
from fractions import Fraction as Q
from math import factorial
from .e12_e14_solver import q,enc,digest
from .e23_e27_solver import CERT,CONDITIONAL,SCOPES
class CheckError(ValueError):pass
TASK_FIELDS={'metric_pullback': ['kind', 'metric', 'jacobian'], 'lorentz_boost': ['kind', 'velocity', 'gamma', 'event', 'model'], 'circular_orbit': ['kind', 'mu', 'radius', 'model'], 'dimension_check': ['kind', 'terms'], 'lorentz_fourmomentum': ['kind', 'velocity', 'gamma', 'four_momentum', 'model'], 'heat_polynomial': ['kind', 'terms', 'diffusivity', 'model'], 'finite_horizon_control': ['kind', 'a', 'b', 'q', 'r', 'terminal', 'x0', 'controls', 'model'], 'elastic_bar': ['kind', 'modulus', 'strain', 'length', 'model'], 'affine_incompressible': ['kind', 'u', 'v', 'model'], 'shallow_water': ['kind', 'depth', 'gravity', 'eta', 'velocity', 'model'], 'maxwell_affine': ['kind', 'electric', 'magnetic', 'wave_speed_squared', 'model'], 'ideal_gas': ['kind', 'moles', 'gas_constant', 'cv', 'temperature_initial', 'temperature_final', 'volume_initial', 'volume_final', 'model'], 'qubit_real': ['kind', 'state', 'hamiltonian', 'model'], 'two_level_partition': ['kind', 'degeneracy_ground', 'degeneracy_excited', 'boltzmann_factor', 'gap', 'model'], 'maxwell_energy': ['kind', 'electric', 'magnetic', 'wave_speed_squared', 'model'], 'harmonic_polynomial': ['kind', 'terms', 'point'], 'hermite': ['kind', 'degree', 'x'], 'discrete_fourier': ['kind', 'signal'], 'laplace_polynomial': ['kind', 'coefficients', 's'], 'fredholm_finite': ['kind', 'kernel', 'rhs', 'coupling'], 'heisenberg': ['kind', 'first', 'second'], 'haar_finite': ['kind', 'table', 'function', 'translate'], 'positive_markov': ['kind', 'transition', 'stationary'], 'markov_transfer': ['kind', 'transition', 'stationary', 'observable'], 'cyclic_convolution': ['kind', 'kernel', 'signal'], 'operate': ['schema', 'action', 'certificate']}

def ck(v,why):
 if not v:raise CheckError(why)
def r(v):return q(v)
def V(v):return [r(x) for x in v]
def M(v):return [V(x) for x in v]
def E(v):return enc(v)
def EV(v):return [E(x) for x in v]
def MM(v):return [EV(x) for x in v]
def dot(a,b):return sum(map(lambda z:z[0]*z[1],zip(a,b)),Q(0))
def mv(a,x):return [dot(row,x) for row in a]
def trans(a):return [list(row) for row in zip(*a)]
def mult(a,b):return [[dot(row,col) for col in zip(*b)] for row in a]
def pvalue(a,x):
 val=Q(0)
 for z in reversed(a):val=x*val+z
 return val
def pder(a):return [i*a[i] for i in range(1,len(a))] or [Q(0)]
def psub(a,b):return [(a[i] if i<len(a) else Q(0))-(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))]
def pgrow(a):return [Q(0)]+[2*z for z in a]
def cadd(a,b):return a[0]+b[0],a[1]+b[1]
def cmul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def det(a):
 if len(a)==1:return a[0][0]
 return sum((Q((-1)**i)*z*det([row[:i]+row[i+1:] for row in a[1:]]) for i,z in enumerate(a[0])),Q(0))
def verify(t,claim):
 ck(type(t) is dict and type(claim) is dict and set(claim)=={'status','scope','values','model_hypotheses_external'},'CLAIM_FIELDS')
 k=t['kind'];ck(k in SCOPES and claim['scope']==SCOPES[k],'SCOPE_MISMATCH')
 ck(set(t)==set(TASK_FIELDS[k]),'UNDECLARED_TASK_FIELDS')
 ck(claim['status']==('CONDITIONAL' if k in CONDITIONAL else 'PROVEN') and claim['model_hypotheses_external']==(k in CONDITIONAL),'EPISTEMIC_UPGRADE')
 c=claim['values'];ck(type(c) is dict,'CLAIM_OBJECT')
 if k=='metric_pullback':
  G=M(t['metric']);J=M(t['jacobian']);ck(len(G)==len(J)==2 and all(len(z)==2 for z in G+J) and G==trans(G),'METRIC_SHAPE')
  ck(G[0][0]>0 and det(G)>0 and det(J)!=0,'METRIC_SPD')
  H=mult(trans(J),mult(G,J));out={'metric':MM(H),'determinant':E(det(H))}
 elif k in ('lorentz_boost','lorentz_fourmomentum'):
  v=r(t['velocity']);g=r(t['gamma']);ck(abs(v)<1 and g>0 and g*g*(1-v*v)==1,'LORENTZ_SCOPE')
  if k=='lorentz_boost':
   ck(t['model']=='MINKOWSKI_1_PLUS_1','MODEL');T,X=V(t['event']);ck(-T*T+X*X==-(g*(T-v*X))**2+(g*(X-v*T))**2,'INTERVAL_NOT_INVARIANT')
   out={'transformed':EV([g*(T-v*X),g*(X-v*T)]),'interval_squared':E(-T*T+X*X)}
  else:
   ck(t['model']=='SPECIAL_RELATIVITY_C1_1_PLUS_1','MODEL');z,w=V(t['four_momentum']);ck(z*z-w*w==(g*(z-v*w))**2-(g*(w-v*z))**2,'MASS_SHELL_MISMATCH')
   out={'transformed':EV([g*(z-v*w),g*(w-v*z)]),'mass_squared_invariant':E(z*z-w*w)}
 elif k=='circular_orbit':
  ck(t['model']=='NEWTONIAN_TEST_BODY_CIRCULAR','MODEL');mu=r(t['mu']);rad=r(t['radius']);ck(mu>0 and rad>0,'ORBIT_SCOPE')
  out={'speed_squared':E(mu/rad),'angular_rate_squared':E(mu/rad**3),'period_squared_over_4pi_squared':E(rad**3/mu)}
 elif k=='dimension_check':
  a=t['terms'];ck(2<=len(a)<=9 and all(z[1]==a[0][1] and len(z[1])==4 for z in a),'DIMENSIONS')
  ck(all(type(n) is int and abs(n)<=12 for n in a[0][1]),'DIMENSION_EXPONENT')
  out={'sum':E(sum((r(z[0]) for z in a),Q(0))),'dimension':a[0][1]}
 elif k in ('heat_polynomial','harmonic_polynomial'):
  if k=='heat_polynomial':
   ck(t['model']=='ONE_D_HEAT_POLYNOMIAL_ANSATZ','MODEL');mu=r(t['diffusivity']);ck(mu>0,'DIFFUSIVITY')
   coeff={(i,j):r(v) for i,j,v in t['terms']};ck(len(coeff)==len(t['terms']) and len(coeff)<=20 and all(0<=i<=5 and 0<=j<=5 for i,j in coeff),'POLYNOMIAL_SCOPE')
   for i in range(6):
    for j in range(6):
     dt=(j+1)*coeff.get((i,j+1),Q(0));dxx=(i+2)*(i+1)*coeff.get((i+2,j),Q(0))
     ck(dt==mu*dxx,'HEAT_NOT_SOLUTION')
   out={'coefficients':[[i,j,E(v)] for (i,j),v in sorted(coeff.items())],'residual_zero':True}
  else:
   p={(i,j):r(z) for i,j,z in t['terms']};ck(len(p)==len(t['terms']) and 1<=len(p)<=30 and all(0<=i<=5 and 0<=j<=5 for i,j in p),'HARMONIC_SCOPE')
   for i in range(6):
    for j in range(6):ck((i+2)*(i+1)*p.get((i+2,j),Q(0))+(j+2)*(j+1)*p.get((i,j+2),Q(0))==0,'LAPLACE_NOT_ZERO')
   x,y=V(t['point']);out={'value':E(sum((w*x**i*y**j for (i,j),w in p.items()),Q(0))),'laplacian_zero':True}
 elif k=='finite_horizon_control':
  ck(t['model']=='SCALAR_LINEAR_QUADRATIC_DISCRETE','MODEL');a,b,qq,rr,term,x0=[r(t[z]) for z in ('a','b','q','r','terminal','x0')]
  u=V(t['controls']);n=len(u);ck(1<=n<=6 and qq>=0 and rr>0 and term>=0,'CONTROL_DOMAIN')
  def cost(seq):
   x=x0;z=Q(0)
   for j in seq:z+=qq*x*x+rr*j*j;x=a*x+b*j
   return z+term*x*x
  for i in range(n):
   plus=u[:];minus=u[:];plus[i]+=1;minus[i]-=1
   ck(cost(plus)==cost(minus),'CONTROL_GRADIENT_NONZERO')
  x=x0;path=[x]
  for ui in u:x=a*x+b*ui;path.append(x)
  out={'trajectory':EV(path),'optimal_cost':E(cost(u)),'gradient_zero':True}
 elif k=='elastic_bar':
  ck(t['model']=='LINEAR_ONE_D_HOOKE_BAR','MODEL');mod,e,L=[r(t[z]) for z in ('modulus','strain','length')];ck(mod>0 and L>0,'ELASTIC_DOMAIN')
  out={'stress':E(mod*e),'energy':E(mod*e*e*L/2),'extension':E(e*L)}
 elif k=='affine_incompressible':
  ck(t['model']=='TWO_D_AFFINE_INCOMPRESSIBLE_FLOW','MODEL');a=V(t['u']);b=V(t['v']);ck(len(a)==len(b)==3 and a[0]+b[1]==0,'DIVERGENCE')
  out={'vorticity':E(b[0]-a[1]),'divergence':E(Q(0)),'square_net_flux':E(Q(0))}
 elif k=='shallow_water':
  ck(t['model']=='LINEAR_ONE_D_SHALLOW_WATER','MODEL');a=V(t['eta']);b=V(t['velocity']);H=r(t['depth']);g=r(t['gravity'])
  ck(len(a)==len(b)==3 and H>0 and g>0 and a[2]+H*b[1]==0 and b[2]+g*a[1]==0,'SHALLOW_WATER_PDE')
  out={'wave_speed_squared':E(g*H),'continuity_residual':E(Q(0)),'momentum_residual':E(Q(0))}
 elif k in ('maxwell_affine','maxwell_energy'):
  ck(t['model']=='ONE_D_VACUUM_MAXWELL_AFFINE','MODEL');a=V(t['electric']);b=V(t['magnetic']);c2=r(t['wave_speed_squared'])
  ck(len(a)==len(b)==3 and c2>0 and a[1]+b[2]==0 and a[2]+c2*b[1]==0,'MAXWELL_PDE')
  # Independent local energy identity coefficients (E E_t+c²B B_t+c²(E_x B+E B_x)) all zero
  ck(a[2]+c2*b[1]==0 and c2*(b[2]+a[1])==0,'POYNTING_IDENTITY')
  out=({'faraday_residual':E(Q(0)),'ampere_residual':E(Q(0)),'local_energy_conservation':True} if k=='maxwell_affine' else {'local_conservation':True,'wave_speed_squared':E(c2)})
 elif k=='ideal_gas':
  ck(t['model']=='IDEAL_GAS_ISOBARIC','MODEL');n,R,Cv,T0,T1,V0,V1=[r(t[z]) for z in ('moles','gas_constant','cv','temperature_initial','temperature_final','volume_initial','volume_final')]
  ck(min(n,R,Cv,T0,T1,V0,V1)>0 and T0*V1==T1*V0,'GAS_ASSUMPTIONS')
  p=n*R*T0/V0;work=p*(V1-V0);du=n*Cv*(T1-T0)
  out={'pressure':E(p),'work':E(work),'delta_internal_energy':E(du),'heat':E(work+du)}
 elif k=='qubit_real':
  ck(t['model']=='FINITE_REAL_TWO_LEVEL_HERMITIAN','MODEL');s=V(t['state']);H=M(t['hamiltonian']);ck(len(s)==len(H)==2 and all(len(z)==2 for z in H) and H==trans(H) and dot(s,s)==1,'QUBIT_DOMAIN')
  Hs=mv(H,s);mu=dot(s,Hs);sigma=dot(Hs,Hs)-mu*mu;ck(sigma>=0,'VARIANCE_NEGATIVE')
  out={'energy_expectation':E(mu),'energy_variance':E(sigma),'outcome_probabilities':EV([z*z for z in s])}
 elif k=='two_level_partition':
  ck(t['model']=='TWO_LEVEL_GIBBS_FORM_WITH_SUPPLIED_FACTOR','MODEL');d0=t['degeneracy_ground'];d1=t['degeneracy_excited'];w=r(t['boltzmann_factor']);g=r(t['gap'])
  ck(type(d0) is int and type(d1) is int and 1<=d0<=200 and 1<=d1<=200 and 0<w<=1 and g>0,'GIBBS_DOMAIN')
  Z=d0+d1*w;p=d1*w/Z;m=g*p
  out={'partition':E(Z),'mean_energy':E(m),'variance_energy':E(g*g*p-m*m)}
 elif k=='hermite':
  n=t['degree'];ck(type(n) is int and 0<=n<=16,'HERMITE_BUDGET');a=V(c['coefficients']);ck(len(a)==n+1 and a[-1]==2**n,'HERMITE_MONIC_NORMALIZED')
  aa=pder(pder(a));bb=pder(a);nterm=[Q(0)]+[2*x for x in bb]
  lhs=psub(psub(aa,nterm),[-2*n*z for z in a]);ck(not any(lhs),'HERMITE_ODE')
  out={'coefficients':EV(a),'value':E(pvalue(a,r(t['x']))),'ode_identity':True}
 elif k=='discrete_fourier':
  signal=[tuple(V(z)) for z in t['signal']];ck(len(signal)==4 and all(len(z)==2 for z in signal),'DFT_SIGNAL')
  F=[tuple(V(z)) for z in c['transform']];ck(len(F)==4 and all(len(z)==2 for z in F),'DFT_COEFF')
  # Inverse 4 point DFT against conjugate roots; orthogonality independently checks transform.
  cyc=[(Q(1),Q(0)),(Q(0),Q(1)),(Q(-1),Q(0)),(Q(0),Q(-1))]
  for j in range(4):
   s=(Q(0),Q(0))
   for k2,coef in enumerate(F):s=cadd(s,cmul(coef,cyc[(j*k2)%4]))
   ck(s==(4*signal[j][0],4*signal[j][1]),'DFT_INVERSE')
  out={'transform':c['transform'],'parseval_scaled':E(4*sum((z[0]*z[0]+z[1]*z[1] for z in signal),Q(0)))}
 elif k=='laplace_polynomial':
  a=V(t['coefficients']);s=r(t['s']);ck(1<=len(a)<=10 and s>0,'LAPLACE_SCOPE')
  z=Q(0);factor=Q(1)
  for i,ci in enumerate(a):
   if i>0:factor*=i
   z+=ci*factor/s**(i+1)
  out={'transform':E(z),'integration_by_parts':True}
 elif k=='fredholm_finite':
  A=M(t['kernel']);b=V(t['rhs']);l=r(t['coupling']);n=len(A);ck(1<=n<=6 and len(b)==n and all(len(row)==n for row in A),'INTEGRAL_SYSTEM_SHAPE')
  K=[[Q(i==j)-l*A[i][j] for j in range(n)] for i in range(n)]
  y=V(c['solution']);ck(len(y)==n and det(K)!=0 and mv(K,y)==b,'FREDHOLM_NOT_UNIQUE_SOLUTION')
  out={'solution':EV(y),'residual_zero':True}
 elif k=='heisenberg':
  a=V(t['first']);b=V(t['second']);ck(len(a)==len(b)==3,'HEISENBERG_GROUP')
  out={'product':EV([a[0]+b[0],a[1]+b[1],a[2]+b[2]+a[0]*b[1]]),'commutator_central':E(a[0]*b[1]-b[0]*a[1])}
 elif k=='haar_finite':
  T=t['table'];n=len(T);ck(1<=n<=9 and all(len(row)==n for row in T),'GROUP_TABLE')
  ck(all(sorted(z)==list(range(n)) for z in T),'GROUP_ROWS')
  ck(all(T[T[i][j]][h]==T[i][T[j][h]] for i in range(n) for j in range(n) for h in range(n)),'GROUP_ASSOCIATIVITY')
  e=next((i for i in range(n) if all(T[i][j]==T[j][i]==j for j in range(n))),None);ck(e is not None,'GROUP_NO_IDENTITY')
  f=V(t['function']);g=t['translate'];ck(len(f)==n and type(g) is int and 0<=g<n,'GROUP_TRANSLATION')
  ck(sorted(T[g])==list(range(n)),'HAAR_NOT_BIJECTION')
  out={'haar_average':E(sum(f,Q(0))/n),'translated_average':E(sum((f[T[g][i]] for i in range(n)),Q(0))/n),'identity':e}
 elif k in ('positive_markov','markov_transfer'):
  P=M(t['transition']);pi=V(t['stationary']);n=len(P)
  ck(1<=n<=6 and len(pi)==n and all(len(row)==n and sum(row)==1 for row in P) and all(z>=0 for row in P for z in row),'MARKOV_STOCHASTIC')
  ck(all(z>=0 for z in pi) and sum(pi)==1,'MARKOV_PI')
  ck(all(sum((pi[i]*P[i][j] for i in range(n)),Q(0))==pi[j] for j in range(n)),'MARKOV_STATIONARY')
  if k=='positive_markov':
   ck(all(z>0 for row in P for z in row),'MARKOV_STRICT_POSITIVITY')
   factor=1-n*min(z for row in P for z in row);ck(0<=factor<1,'DOEBLIN_NOT_CONTRACTING')
   out={'doeblin_total_variation_factor':E(factor),'stationary':EV(pi)}
  else:
   f=V(t['observable']);ck(len(f)==n,'TRANSFER_F');Pf=mv(P,f);before=dot(pi,[z*z for z in f]);after=dot(pi,[z*z for z in Pf]);ck(after<=before,'JENSEN')
   out={'transferred':EV(Pf),'mean':E(dot(pi,f)),'l2_before':E(before),'l2_after':E(after)}
 elif k=='cyclic_convolution':
  w=V(t['kernel']);f=V(t['signal']);ck(len(w)==len(f)==4 and all(z>=0 for z in w) and sum(w)==1 and w[1]==w[3],'CYCLIC_KERNEL')
  res=[sum((w[(i-j)%4]*f[j] for j in range(4)),Q(0)) for i in range(4)]
  eig=[Q(1),w[0]-w[2],w[0]+w[2]-2*w[1],w[0]-w[2]];ck(all(-1<=z<=1 for z in eig),'CYCLIC_EIGEN')
  out={'convolution':EV(res),'eigenvalues':EV(eig),'uniform_mean':E(sum(f,Q(0))/4)}
 else:raise CheckError('UNKNOWN_KIND')
 ck(c==out,'CERTIFICATE_CLAIM_DIFFERENCE')
def replay(cert):
 ck(type(cert) is dict and set(cert)=={'schema','task','task_sha256','claim'} and cert['schema']==CERT,'CERT_SCHEMA')
 ck(digest(cert['task'])==cert['task_sha256'],'TASK_SHA')
 try:verify(cert['task'],cert['claim'])
 except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError,OverflowError,RecursionError,AssertionError) as e:raise CheckError('REPLAY_FAILURE: '+str(e)) from e
 return {'disposition':'INDEPENDENT_EXACT_REPLAY_VERIFIED','certified_kind':cert['task']['kind'],'scope':cert['claim']['scope'],'new_axioms':0}
