"""Independent certificate replay for E18–E22 bounded exact fragments.

Recomputes evidence from original typed input, not via production DISPATCH;
rejects fabricated claims, invalid domains, missing hypotheses, and scope drift.
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb
from .e12_e14_solver import q,enc,digest
from .e18_e22_solver import CERT
class CheckError(ValueError):pass
def ck(ok,msg):
 if not ok:raise CheckError(msg)
def same(a,b,msg):ck(a==b,msg)
def V(x):return [q(y) for y in x]
def M(a):return [V(row) for row in a]
def E(x):return enc(x)
def EV(x):return [E(y) for y in x]
def dot(a,b):return sum((x*y for x,y in zip(a,b)),Q(0))
def vec(a,x):return [dot(row,x) for row in a]
def mult(a,b):return [[dot(row,col) for col in zip(*b)] for row in a]
def dterm(A):
 n=len(A)
 if n==0:return Q(1)
 if n==1:return A[0][0]
 return sum((Q((-1)**j)*A[0][j]*dterm([row[:j]+row[j+1:] for row in A[1:]]) for j in range(n)),Q(0))
def poly(a,x):
 y=Q(0)
 for c in reversed(a):y=y*x+c
 return y
def pmul(a,b):
 out=[Q(0)]*(len(a)+len(b)-1)
 for i,c in enumerate(a):
  for j,d in enumerate(b):out[i+j]+=c*d
 return out
def trim(a):
 while len(a)>1 and a[-1]==0:a.pop()
 return a
def euclid(a,b):
 a=trim(a[:]);b=trim(b[:]);ck(b!=[0],'DIVIDE_ZERO')
 while a!=[0] and len(a)>=len(b):
  d=a[-1]/b[-1];k=len(a)-len(b)
  for j in range(len(b)):a[k+j]-=d*b[j]
  trim(a)
 return a
def rr(A):
 a=[row[:] for row in A];n=len(a);m=len(a[0]) if a else 0;r=0
 for j in range(m):
  k=next((i for i in range(r,n) if a[i][j]),None)
  if k is None:continue
  a[r],a[k]=a[k],a[r];s=a[r][j]
  for i in range(r+1,n):
   f=a[i][j]/s
   for col in range(j,m):a[i][col]-=f*a[r][col]
  r+=1
  if r>=n:break
 return r
def rank2(cols):
 piv=[]
 for c in cols:
  z=c
  for a in piv:z=min(z,z^a)
  if z:piv.append(z);piv.sort(reverse=True)
 return len(piv)
def cc(a,b):return a[0]+b[0],a[1]+b[1]
def cm(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def cp(z,n):
 w=(Q(1),Q(0))
 for _ in range(n):w=cm(w,z)
 return w
def cplx(z):return tuple(V(z))
def ncomp(n,edges):
 adj=[set() for _ in range(n)]
 for a,b in edges:adj[a].add(b);adj[b].add(a)
 seen=set();count=0
 for i in range(n):
  if i in seen:continue
  count+=1;stack=[i];seen.add(i)
  while stack:
   for v in adj[stack.pop()]:
    if v not in seen:seen.add(v);stack.append(v)
 return count

def verify_claim(t,c):
 ck(type(t) is dict and type(c) is dict and type(t.get('kind')) is str,'TYPED_INPUT');k=t['kind']
 if k=='interval_linear':
  A=M(t['matrix']);b=V(t['rhs']);a=V(t['approximate']);n=len(A);x=V(c['solution'])
  ck(1<=n<=4 and all(len(row)==n for row in A) and len(b)==len(a)==len(x)==n,'MATRIX_DIMENSION')
  ck(dterm(A)!=0 and vec(A,x)==b,'LINEAR_SOLUTION')
  res=[dot(row,a)-b[i] for i,row in enumerate(A)];err=max((abs(u-v) for u,v in zip(x,a)),default=Q(0))
  # Exact solver residual/error interval proof; verifier separately checks enclosure.
  ck(q(c['absolute_error_bound'])>=err,'LINEAR_ERROR_UNDERBOUND')
  exp={'status':'PROVEN','solution':EV(x),'residual':EV(res),'absolute_error_bound':c['absolute_error_bound'],
       'scope':'Q_SQUARE_INVERTIBLE_LINEAR_RESIDUAL_ENCLOSURE'}
 elif k=='interpolation':
  x=V(t['nodes']);y=V(t['values']);a=V(c['coefficients']);n=len(x)
  ck(1<=n<=7 and n==len(y)==len(a) and len(set(x))==n,'INTERPOLATION_SHAPE')
  ck(all(poly(a,z)==w for z,w in zip(x,y)),'INTERPOLATION_NODE_MISMATCH')
  exp={'status':'PROVEN','coefficients':EV(a),'degree_upper_bound':n-1,
       'scope':'UNIQUE_Q_POLYNOMIAL_INTERPOLANT_DISTINCT_NODES'}
 elif k=='root_enclosure':
  p=V(t['coefficients']);lo,hi=V(t['interval']);ck(1<=len(p)<=10 and lo<hi,'ROOT_INTERVAL')
  f,g=poly(p,lo),poly(p,hi);ck(f*g<=0,'IVT_NOT_APPLICABLE')
  exp={'status':'PROVEN','endpoint_values':EV([f,g]),'root_exists':True,
       'scope':'IVT_EXISTENTIAL_ROOT_Q_POLYNOMIAL_BRACKET_NOT_UNIQUE'}
 elif k=='interval_round':
  a=V(t['a']);b=V(t['b']);op=t['operation'];digits=t['digits']
  ck(len(a)==len(b)==2 and a[0]<=a[1] and b[0]<=b[1] and type(digits) is int and 0<=digits<=20,'INTERVAL_DOMAIN')
  if op=='add':lo,hi=a[0]+b[0],a[1]+b[1]
  elif op=='sub':lo,hi=a[0]-b[1],a[1]-b[0]
  elif op in ('mul','div'):
   if op=='div':ck(b[0]>0 or b[1]<0,'INTERVAL_ZERO_DIVISION');b=[1/b[1],1/b[0]]
   vals=[i*j for i in a for j in b];lo,hi=min(vals),max(vals)
  else:raise CheckError('INTERVAL_BAD_OP')
  factor=10**digits;lower=Q((lo*factor).__floor__(),factor);upper=Q((hi*factor).__ceil__(),factor)
  exp={'status':'CERTIFIED_ENCLOSURE','rounded_interval':[E(lower),E(upper)],'exact_interval':[E(lo),E(hi)],'digits':digits,
       'scope':'Q_INTERVAL_OUTWARD_DECIMAL_ROUNDING'}
 elif k=='shortest_path':
  n=t['vertices'];s=t['source'];edges=t['edges'];D=c['distances'];pred=c['predecessors']
  ck(type(n) is int and 1<=n<=9 and type(s) is int and 0<=s<n and len(D)==len(pred)==n and len(edges)<=30,'GRAPH_SHAPE')
  ed={(a,b):q(w) for a,b,w in edges}
  ck(len(ed)==len(edges) and all(0<=a<n and 0<=b<n and a!=b and w>=0 for (a,b),w in ed.items()),'GRAPH_EDGE_INVALID')
  d=[q(x) if x is not None else None for x in D]
  ck(d[s]==0 and pred[s] is None,'SHORTEST_SOURCE')
  for (a,b),w in ed.items():
   if d[a] is not None:ck(d[b] is not None and d[b]<=d[a]+w,'SHORTEST_POTENTIAL')
  for v in range(n):
   if v==s or d[v] is None:ck(pred[v] is None,'PREDECESSOR_ON_UNREACHABLE');continue
   w=v;visited=set()
   while w!=s:
    ck(w not in visited,'PREDECESSOR_CYCLE');visited.add(w)
    p=pred[w];ck(type(p) is int and (p,w) in ed and d[p] is not None and d[p]+ed[(p,w)]==d[w],'PREDECESSOR_NOT_TIGHT');w=p
  exp={'status':'PROVEN','distances':[E(z) if z is not None else None for z in d],'predecessors':pred,
       'scope':'FINITE_NONNEGATIVE_DIRECTED_SHORTEST_PATHS'}
 elif k=='convex_combo':
  pts=[V(v) for v in t['points']];p=V(t['point']);w=V(t['weights']);n=len(p)
  ck(n in (2,3) and 1<=len(pts)<=8 and len(w)==len(pts) and all(len(z)==n for z in pts),'CONVEX_SHAPE')
  ck(all(v>=0 for v in w) and sum(w)==1 and [sum((w[i]*pts[i][j] for i in range(len(w))),Q(0)) for j in range(n)]==p,'CONVEX_NOT_CERTIFIED')
  exp={'status':'PROVEN','dimension':n,'point':EV(p),'weight_sum':E(Q(1)),'scope':'FINITE_Q_CONVEX_HULL_MEMBERSHIP_WITNESS'}
 elif k=='linear_program':
  A=M(t['A']);b=V(t['b']);v=V(t['c']);x=V(t['primal']);y=V(t['dual']);m=len(A);n=len(A[0]);ck(1<=m<=6 and 1<=n<=6 and all(len(z)==n for z in A) and len(b)==len(y)==m and len(v)==len(x)==n,'LP_DIMENSION')
  ck(all(z>=0 for z in x+y),'LP_NEGATIVE');ck(all(dot(row,x)>=b[i] for i,row in enumerate(A)),'LP_PRIMAL')
  ck(all(sum((A[i][j]*y[i] for i in range(m)),Q(0))<=v[j] for j in range(n)),'LP_DUAL')
  val=dot(v,x);ck(val==dot(b,y),'LP_DUALITY_GAP')
  exp={'status':'PROVEN','optimum':E(val),'scope':'FINITE_Q_LP_PRIMAL_DUAL_EQUALITY_STRONG_CERTIFICATE'}
 elif k=='control_invariant':
  A=M(t['A']);K=M(t['K']);lo=V(t['lower']);hi=V(t['upper']);off=V(t['offset']);n=len(A)
  ck(1<=n<=5 and len(A[0])==len(K)==len(K[0])==len(lo)==len(hi)==len(off)==n,'CONTROL_MATRIX_SHAPE')
  ck(all(x<=y for x,y in zip(lo,hi)),'CONTROL_EMPTY_BOX')
  for corner in product(*[(lo[i],hi[i]) for i in range(n)]):
   at=[sum(((A[i][j]+K[i][j])*corner[j] for j in range(n)),Q(0))+off[i] for i in range(n)]
   ck(all(lo[i]<=at[i]<=hi[i] for i in range(n)),'CONTROL_NOT_INVARIANT')
  exp={'status':'PROVEN','vertex_count':2**n,'scope':'FINITE_Q_AFFINE_DISCRETE_BOX_FORWARD_INVARIANCE'}
 elif k=='maxflow':
  n=t['vertices'];s=t['source'];z=t['sink'];edges=t['edges'];f=V(c['flow']);cut=c['cut']
  ck(type(n) is int and 2<=n<=9 and s!=z and 0<=s<n and 0<=z<n and len(f)==len(edges)<=24,'FLOW_DOMAIN')
  ck(all(len(e)==3 and 0<=e[0]<n and 0<=e[1]<n and e[0]!=e[1] for e in edges),'FLOW_EDGES')
  ck(len({(e[0],e[1]) for e in edges})==len(edges),'FLOW_DUPLICATE_EDGE')
  cap=[q(e[2]) for e in edges];ck(all(0<=f[i]<=cap[i] for i in range(len(f))),'FLOW_CAPACITY')
  balances=[Q(0)]*n
  for (a,b,w),flow in zip(edges,f):balances[a]-=flow;balances[b]+=flow
  ck(all(balances[i]==0 for i in range(n) if i not in (s,z)) and balances[s]==-balances[z],'FLOW_CONSERVATION')
  ck(type(cut) is list and len(set(cut))==len(cut) and all(type(v) is int and 0<=v<n for v in cut) and s in cut and z not in cut,'CUT_SHAPE')
  S=set(cut);cv=sum((q(w) for a,b,w in edges if a in S and b not in S),Q(0))
  value=balances[z];ck(cv==value,'FLOW_CUT_DUALITY')
  exp={'status':'PROVEN','flow':EV(f),'cut':sorted(S),'value':E(value),'scope':'FINITE_Q_DIRECTED_MAXFLOW_MINCUT_CERTIFICATE'}
 elif k=='rational_variety':
  f=V(t['polynomial']);r=q(t['root']);m=c['multiplicity'];h=V(c['quotient']);ck(1<=len(f)<=12 and any(f) and type(m) is int and m>=1 and m<=len(f)-1,'VARIETY_DOMAIN')
  basis=[Q(1)]
  for _ in range(m):basis=pmul(basis,[-r,Q(1)])
  ck(trim(pmul(basis,h))==trim(f) and poly(h,r)!=0,'VARIETY_MULTIPLICITY')
  exp={'status':'PROVEN','multiplicity':m,'quotient':EV(h),'scope':'Q_AFFINE_UNIVARIATE_VARITY_RATIONAL_POINT_MULTIPLICITY'}
 elif k=='surface_metric':
  u=V(t['tangent_u']);v=V(t['tangent_v']);ck(2<=len(u)==len(v)<=6,'METRIC_AMBIENT')
  A=dot(u,u);B=dot(u,v);C=dot(v,v);d=A*C-B**2;ck(d>0,'METRIC_NOT_IMMERSION')
  exp={'status':'PROVEN','metric':[[E(A),E(B)],[E(B),E(C)]],'area_squared':E(d),
       'scope':'Q_AFFINE_SURFACE_INDUCED_FLAT_METRIC_RANK_TWO'}
 elif k=='simplicial_complex':
  n=t['vertices'];edges=[tuple(e) for e in t['edges']];faces=[tuple(f) for f in t['triangles']]
  ck(type(n) is int and 1<=n<=9 and len(edges)<=25 and len(faces)<=18 and len(set(edges))==len(edges) and len(set(faces))==len(faces),'SIMPLICIAL_SIZE')
  ck(all(len(e)==2 and 0<=e[0]<e[1]<n for e in edges),'SIMPLICIAL_EDGES')
  ck(all(len(f)==3 and 0<=f[0]<f[1]<f[2]<n and all(e in edges for e in combinations(f,2)) for f in faces),'SIMPLICIAL_FACES')
  b1=[(1<<a)^(1<<b) for a,b in edges];b2=[sum((1<<edges.index(e) for e in combinations(f,2)),0) for f in faces]
  r1=rank2(b1);r2=rank2(b2);betti=[n-r1,len(edges)-r1-r2,len(faces)-r2];ck(all(v>=0 for v in betti),'SIMPLICIAL_NEGATIVE_BETTI')
  exp={'status':'PROVEN','betti_f2':betti,'euler_characteristic':n-len(edges)+len(faces),
       'scope':'FINITE_SIMPLICIAL_COMPLEX_F2_BETTI_HOMOLOGY'}
 elif k=='resultant_elimination':
  f=trim(V(t['f']));g=trim(V(t['g']));ck(f!=[0] and g!=[0] and 1<=len(f)<=5 and 1<=len(g)<=5 and len(f)+len(g)>2,'RESULTANT_DOMAIN')
  a=list(reversed(f));b=list(reversed(g));m=len(f)-1;n=len(g)-1
  S=[([Q(0)]*i+a+[Q(0)]*(n-1-i)) for i in range(n)]+[([Q(0)]*i+b+[Q(0)]*(m-1-i)) for i in range(m)]
  d=dterm(S);h=f[:];j=g[:]
  while j!=[0]:h,j=j,euclid(h,j)
  shared=len(h)>1
  ck((d==0)==shared,'RESULTANT_GCD')
  exp={'status':'PROVEN','resultant':E(d),'common_algebraic_root':shared,
       'scope':'Q_UNIVARIATE_SYLVESTER_RESULTANT_ELIMINATION'}
 elif k=='closed_surface':
  n=t['vertices'];faces=[tuple(f) for f in t['triangles']];ck(type(n) is int and 4<=n<=12 and 4<=len(faces)<=24 and len(set(faces))==len(faces),'MANIFOLD_BUDGET')
  ck(all(len(f)==3 and 0<=f[0]<f[1]<f[2]<n for f in faces),'MANIFOLD_TRIANGLE')
  edges={}
  for face in faces:
   for e in combinations(face,2):edges[e]=edges.get(e,0)+1
  ck(all(x==2 for x in edges.values()) and ncomp(n,edges)==1,'MANIFOLD_CLOSED_CONNECTED')
  for i in range(n):
   link=[tuple(v for v in face if v!=i) for face in faces if i in face];verts=sorted({v for p in link for v in p})
   ck(len(link)>=3 and len(verts)==len(link) and all(sum(v in p for p in link)==2 for v in verts) and ncomp(len(verts),[(verts.index(a),verts.index(b)) for a,b in link])==1,'MANIFOLD_LINK_CIRCLE')
  exp={'status':'PROVEN','vertices':n,'edges':len(edges),'faces':len(faces),'euler_characteristic':n-len(edges)+len(faces),
       'scope':'FINITE_CLOSED_CONNECTED_2D_SIMPLICIAL_MANIFOLD_LINK_CHECK'}
 elif k=='chain_map':
  a=M(t['source_d1']);b=M(t['source_d2']);c0=M(t['target_d1']);d=M(t['target_d2']);f0=M(t['f0']);f1=M(t['f1']);f2=M(t['f2'])
  ck(len(a[0])==len(b) and len(c0[0])==len(d),'CHAIN_DOMAINS')
  ck(len(f0)==len(c0) and len(f0[0])==len(a) and len(f1)==len(c0[0]) and len(f1[0])==len(a[0]) and len(f2)==len(d[0]) and len(f2[0])==len(b[0]),'CHAIN_MAP_DIMENSION')
  ck(all(not any(row) for row in mult(a,b)+mult(c0,d)) and mult(c0,f1)==mult(f0,a) and mult(d,f2)==mult(f1,b),'CHAIN_COMMUTATION')
  exp={'status':'PROVEN','source_euler':len(a)-len(a[0])+len(b[0]),'target_euler':len(c0)-len(c0[0])+len(d[0]),
       'scope':'FINITE_Q_3_TERM_CHAIN_MAP_CHAIN_COMMUTATION'}
 elif k=='holomorphic2':
  z=cplx(t['z']);w=cplx(t['w']);terms=t['terms'];ck(1<=len(terms)<=14,'COMPLEX_TERMS')
  outs=[(Q(0),Q(0)) for _ in range(3)];used=set()
  for i,j,raw in terms:
   ck(type(i) is int and type(j) is int and 0<=i<=4 and 0<=j<=4 and (i,j) not in used,'COMPLEX_EXPONENT');used.add((i,j));v=cplx(raw)
   for h,(di,dj,fac) in enumerate(((0,0,1),(1,0,i),(0,1,j))):
    if not fac:continue
    powv=cm(cp(z,i-di),cp(w,j-dj));u=cm(v,powv);outs[h]=cc(outs[h],(fac*u[0],fac*u[1]))
  exp={'status':'PROVEN','value':EV(outs[0]),'dz':EV(outs[1]),'dw':EV(outs[2]),
       'scope':'Q_I_TWO_COMPLEX_VARIABLE_POLYNOMIAL_HOLOMORPHIC_PARTIALS'}
 elif k=='graph_laplacian':
  n=t['vertices'];ed=t['edges'];ck(type(n) is int and 1<=n<=9 and len(ed)<=28,'LAPLACIAN_DOMAIN')
  ck(all(0<=a<b<n and q(w)>=0 for a,b,w in ed) and len({(a,b) for a,b,w in ed})==len(ed),'LAPLACIAN_EDGES')
  L=[[Q(0)]*n for _ in range(n)]
  for a,b,ww in ed:
   w=q(ww);L[a][a]+=w;L[b][b]+=w;L[a][b]-=w;L[b][a]-=w
  ck(all(sum(row)==0 for row in L),'LAPLACIAN_CONSTANT_KERNEL')
  # PSD follows x'Lx=sum_{edge} w*(x_a-x_b)^2 and kernel components.
  components=ncomp(n,[(a,b) for a,b,w in ed if q(w)>0])
  exp={'status':'PROVEN','laplacian':[[E(x) for x in row] for row in L],'kernel_dimension':components,
       'scope':'FINITE_NONNEGATIVE_Q_WEIGHTED_GRAPH_LAPLACIAN_PSD_KERNEL'}
 elif k=='binomial_tail':
  n=t['trials'];z=t['successes_at_least'];p=q(t['probability'])
  ck(type(n) is int and type(z) is int and 0<=z<=n<=120 and 0<=p<=1,'BINOMIAL_SCOPE')
  # Recursive PMF ratio avoided at p=0/1 by direct binomial formula.
  tail=sum((Q(comb(n,j))*p**j*(1-p)**(n-j) for j in range(z,n+1)),Q(0))
  exp={'status':'PROVEN','tail_probability':E(tail),'scope':'IID_BERNOULLI_Q_EXACT_BINOMIAL_FINITE_SAMPLE_TAIL'}
 elif k=='zero_sum':
  A=M(t['payoffs']);p=V(t['row_mix']);qmix=V(t['column_mix']);ck(1<=len(A)<=4 and 1<=len(A[0])<=4 and len(p)==len(A) and len(qmix)==len(A[0]),'GAME_SHAPE')
  ck(all(v>=0 for v in p+qmix) and sum(p)==sum(qmix)==1,'GAME_SIMPLEX')
  value=dot(p,vec(A,qmix));ck(all(x<=value for x in vec(A,qmix)) and all(sum((A[i][j]*p[i] for i in range(len(p))),Q(0))>=value for j in range(len(qmix))),'GAME_NOT_EQUILIBRIUM')
  exp={'status':'PROVEN','game_value':E(value),'scope':'FINITE_Q_ZERO_SUM_GAME_MIXED_NASH_SADDLE_CERTIFICATE'}
 elif k=='reaction_step':
  S=M(t['stoichiometry']);rates=V(t['rates']);pop=V(t['population']);w=V(t['conserved_weights']);dt=q(t['dt']);m=len(S[0]);n=len(S)
  ck(1<=n<=7 and 1<=m<=7 and len(rates)==m and len(pop)==len(w)==n and dt>=0 and all(z>=0 for z in rates+pop+w),'REACTION_SHAPE')
  ck(all(sum((w[i]*S[i][j] for i in range(n)),Q(0))==0 for j in range(m)),'REACTION_CONSERVATION')
  result=[pop[i]+dt*sum((S[i][j]*rates[j] for j in range(m)),Q(0)) for i in range(n)]
  ck(all(z>=0 for z in result),'REACTION_NEGATIVE')
  exp={'status':'PROVEN','next_population':EV(result),'conserved_mass':E(dot(w,pop)),
       'scope':'FINITE_Q_STOICHIOMETRIC_SINGLE_EULER_STEP_CONSERVATION_ONLY'}
 elif k=='causal_adjustment':
  ck(t['assumptions']=={'causal_sufficiency':True,'backdoor_Z_blocks':True,'consistency':True},'CAUSAL_HYPOTHESES_MISSING')
  records=t['joint'];T=t['treatment'];ck(type(T) is int and T in (0,1) and 1<=len(records)<=36,'CAUSAL_DOMAIN')
  cells={};total=Q(0)
  for z,tr,y,v in records:
   ck(type(z) is str and type(tr) is int and type(y) is int and tr in (0,1) and y in (0,1) and (z,tr,y) not in cells,'CAUSAL_CELL');p=q(v);ck(p>=0,'CAUSAL_NEGATIVE');cells[(z,tr,y)]=p;total+=p
  ck(total==1,'CAUSAL_NOT_NORMALIZED');result=Q(0)
  for z in sorted({a for a,b,c in cells}):
   wz=sum((p for (a,b,c),p in cells.items() if a==z),Q(0));wt=sum((p for (a,b,c),p in cells.items() if a==z and b==T),Q(0))
   ck(wt>0,'CAUSAL_POSITIVITY');result+=wz*cells.get((z,T,1),Q(0))/wt
  exp={'status':'CONDITIONAL','identified_probability_y1':E(result),
       'hypotheses':['causal_sufficiency','backdoor_Z_blocks','consistency','positivity'],
       'scope':'BINARY_DISCRETE_BACKDOOR_ADJUSTMENT_CONDITIONAL_ON_UNTESTABLE_CAUSAL_HYPOTHESES'}
 else:raise CheckError('UNKNOWN_CERTIFICATE_KIND')
 same(c,exp,'E18_E22_MATHEMATICAL_CLAIM_MISMATCH')

def replay(cert):
 ck(type(cert) is dict and set(cert)=={'schema','task','task_sha256','claim'} and cert.get('schema')==CERT,'CERTIFICATE_FORMAT')
 ck(digest(cert['task'])==cert['task_sha256'],'SOURCE_HASH_MISMATCH')
 try:verify_claim(cert['task'],cert['claim'])
 except (ValueError,TypeError,KeyError,IndexError,ZeroDivisionError,OverflowError,AssertionError,RecursionError) as e:raise CheckError('INVALID_CERTIFICATE: '+str(e)) from e
 return {'disposition':'INDEPENDENT_EXACT_REPLAY_VERIFIED','certified_kind':cert['task']['kind'],
         'scope':cert['claim']['scope'],'new_axioms':0}
