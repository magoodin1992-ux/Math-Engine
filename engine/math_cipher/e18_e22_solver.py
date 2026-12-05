"""E18–E22 unified offline bounded mathematical certificate constructors.

Each PROVEN claim is checked independently in e18_e22_replay.  Assertions on
model interpretations are conditional, never promoted to physical/causal truth.
No service dependency, external mathematical oracle, or new trusted axiom.
"""
from __future__ import annotations
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb,factorial
from .e12_e14_solver import q,enc,digest,exact_keys,fail_if,DomainError,BudgetError

TASK='MATH_ENGINE_E18_E22_REQUEST_V1'; CERT='MATH_ENGINE_E18_E22_CERT_V1'; RESULT='MATH_ENGINE_E18_E22_RESULT_V1'
def valid(v,why):fail_if(not v,why)
def es(x):return enc(x)
def esv(x):return [es(v) for v in x]
def qv(v,maxlen=9):
 valid(type(v) is list and 1<=len(v)<=maxlen,'VECTOR_BUDGET')
 return [q(x) for x in v]
def qm(v,maxdim=9):
 valid(type(v) is list and 1<=len(v)<=maxdim and type(v[0]) is list,'MATRIX_BUDGET')
 n=len(v[0]);valid(1<=n<=maxdim and all(type(row) is list and len(row)==n for row in v),'MATRIX_SHAPE')
 return [[q(x) for x in row] for row in v]
def dot(u,v):return sum((a*b for a,b in zip(u,v)),Q(0))
def mv(A,v):return [dot(row,v) for row in A]
def mm(A,B):return [[dot(row,[B[k][j] for k in range(len(B))]) for j in range(len(B[0]))] for row in A]
def lin(A,b):
 """Exact RREF, unique square or rectangular system; None if singular/inconsistent."""
 m=len(A);n=len(A[0]);z=[list(A[i])+[b[i]] for i in range(m)];piv=[];r=0
 for j in range(n):
  p=next((k for k in range(r,m) if z[k][j]),None)
  if p is None:continue
  z[r],z[p]=z[p],z[r];f=z[r][j];z[r]=[x/f for x in z[r]]
  for k in range(m):
   if k!=r:
    f=z[k][j];z[k]=[a-f*b for a,b in zip(z[k],z[r])]
  piv.append(j);r+=1
  if r==m:break
 if any(not any(row[:n]) and row[n] for row in z):return None
 if len(piv)!=n:return None
 return [z[piv.index(i)][n] for i in range(n)]
def det(A):
 a=[row[:] for row in A];n=len(a);sign=Q(1);d=Q(1)
 for k in range(n):
  t=next((i for i in range(k,n) if a[i][k]),None)
  if t is None:return Q(0)
  if t!=k:a[t],a[k]=a[k],a[t];sign=-sign
  v=a[k][k];d*=v
  for i in range(k+1,n):
   f=a[i][k]/v
   for j in range(k+1,n):a[i][j]-=f*a[k][j]
 return sign*d
def rank(A):
 if not A:return 0
 a=[row[:] for row in A];n=len(a);m=len(a[0]);r=0
 for j in range(m):
  k=next((i for i in range(r,n) if a[i][j]),None)
  if k is None:continue
  a[r],a[k]=a[k],a[r];v=a[r][j]
  for i in range(r+1,n):
   f=a[i][j]/v
   for l in range(j,m):a[i][l]-=f*a[r][l]
  r+=1
  if r==n:break
 return r
def poly(a,x):return sum((v*x**i for i,v in enumerate(a)),Q(0))
def ptrim(a):
 while len(a)>1 and a[-1]==0:a.pop()
 return a
def pdiv(a,b):
 a=ptrim(a[:]);b=ptrim(b[:]);valid(b!=[0],'ZERO_POLYNOMIAL')
 out=[Q(0)]*max(1,len(a)-len(b)+1)
 while a!=[0] and len(a)>=len(b):
  k=len(a)-len(b);c=a[-1]/b[-1];out[k]+=c
  for j in range(len(b)):a[k+j]-=c*b[j]
  ptrim(a)
 return ptrim(out),a
def pgcd(a,b):
 while b!=[0]:_,c=pdiv(a,b);a,b=b,c
 return [v/a[-1] for v in a] if a!=[0] else [Q(0)]
def connected(n,edges):
 parent=list(range(n))
 def find(x):
  while x!=parent[x]:x=parent[x]
  return x
 for a,b in edges:parent[find(a)]=find(b)
 return len({find(i) for i in range(n)})
def gf2rank(cols):
 basis={}
 for x in cols:
  while x:
   j=x.bit_length()-1
   if j not in basis:basis[j]=x;break
   x^=basis[j]
 return len(basis)
def ijoin(a,b):return [es(a),es(b)]

# E18: 65/41/X17/V08

def interval_linear(t):
 exact_keys(t,['kind','matrix','rhs','approximate']);a=qm(t['matrix'],4);b=qv(t['rhs'],4);x=qv(t['approximate'],4);n=len(a)
 valid(n==len(a[0])==len(b)==len(x),'LINEAR_DIMENSIONS')
 z=lin(a,b);valid(z is not None,'SINGULAR_OR_INCONSISTENT')
 residual=[dot(row,x)-rhs for row,rhs in zip(a,b)]
 inv=[]
 for j in range(n):
  e=[Q(i==j) for i in range(n)];col=lin(a,e);valid(col is not None,'INVERSE_UNDEFINED');inv.append(col)
 bound=max((sum((abs(inv[j][i]) for j in range(n)),Q(0)) for i in range(n)))*max(map(abs,residual))
 return {'status':'PROVEN','solution':esv(z),'residual':esv(residual),'absolute_error_bound':es(bound),
         'scope':'Q_SQUARE_INVERTIBLE_LINEAR_RESIDUAL_ENCLOSURE'}
def interpolation(t):
 exact_keys(t,['kind','nodes','values']);xs=qv(t['nodes'],7);ys=qv(t['values'],7);n=len(xs)
 valid(n==len(ys) and len(set(xs))==n,'INTERPOLATION_DUPLICATE_NODE')
 A=[[x**j for j in range(n)] for x in xs];coeff=lin(A,ys);valid(coeff is not None,'INTERPOLATION_SINGULAR')
 return {'status':'PROVEN','coefficients':esv(coeff),'degree_upper_bound':n-1,
         'scope':'UNIQUE_Q_POLYNOMIAL_INTERPOLANT_DISTINCT_NODES'}
def root_enclosure(t):
 exact_keys(t,['kind','coefficients','interval']);a=qv(t['coefficients'],10);z=qv(t['interval'],2)
 valid(len(z)==2 and z[0]<z[1],'ROOT_INTERVAL');fa,fb=poly(a,z[0]),poly(a,z[1]);valid(fa*fb<=0,'NO_IVT_SIGN_CHANGE')
 return {'status':'PROVEN','endpoint_values':esv([fa,fb]),'root_exists':True,
         'scope':'IVT_EXISTENTIAL_ROOT_Q_POLYNOMIAL_BRACKET_NOT_UNIQUE'}
def interval_round(t):
 exact_keys(t,['kind','a','b','operation','digits']);a=qv(t['a'],2);b=qv(t['b'],2)
 valid(len(a)==len(b)==2 and a[0]<=a[1] and b[0]<=b[1],'INTERVAL_BOUNDS')
 op=t['operation'];digits=t['digits'];valid(type(digits) is int and 0<=digits<=20,'ROUNDING_BUDGET')
 if op=='add':lo,hi=a[0]+b[0],a[1]+b[1]
 elif op=='sub':lo,hi=a[0]-b[1],a[1]-b[0]
 elif op in ('mul','div'):
  if op=='div':valid(b[0]>0 or b[1]<0,'INTERVAL_DIVISION_ZERO');b=[1/b[1],1/b[0]]
  v=[x*y for x in a for y in b];lo,hi=min(v),max(v)
 else:raise DomainError('INTERVAL_UNKNOWN_OPERATION')
 m=10**digits;L=Q((lo*m).__floor__(),m);U=Q((hi*m).__ceil__(),m)
 return {'status':'CERTIFIED_ENCLOSURE','rounded_interval':ijoin(L,U),'exact_interval':ijoin(lo,hi),'digits':digits,
         'scope':'Q_INTERVAL_OUTWARD_DECIMAL_ROUNDING'}

# E19: M68 M52 M90 M93 X11

def edges_raw(t,n,limit=30):
 e=t['edges'];valid(type(e) is list and len(e)<=limit,'EDGE_BUDGET');out=[]
 for v in e:
  valid(type(v) is list and len(v)==3,'EDGE_FORMAT');a,b,w=v
  valid(type(a) is int and type(b) is int and 0<=a<n and 0<=b<n and a!=b,'EDGE_ENDPOINT')
  w=q(w);valid(w>=0,'NEGATIVE_EDGE_WEIGHT');out.append((a,b,w))
 valid(len({(a,b) for a,b,w in out})==len(out),'DUPLICATE_EDGE')
 return out
def shortest_path(t):
 exact_keys(t,['kind','vertices','edges','source']);n=t['vertices'];s=t['source'];valid(type(n) is int and 1<=n<=9 and type(s) is int and 0<=s<n,'GRAPH_BUDGET')
 edges=edges_raw(t,n);ds=[None]*n;pred=[None]*n;ds[s]=Q(0);seen=set()
 for _ in range(n):
  available=[(d,i) for i,d in enumerate(ds) if d is not None and i not in seen]
  if not available:break
  d,i=min(available);seen.add(i)
  for a,b,w in edges:
   if a==i and (ds[b] is None or ds[b]>d+w):ds[b]=d+w;pred[b]=a
 return {'status':'PROVEN','distances':[es(d) if d is not None else None for d in ds],'predecessors':pred,
         'scope':'FINITE_NONNEGATIVE_DIRECTED_SHORTEST_PATHS'}
def convex_combo(t):
 exact_keys(t,['kind','points','point','weights']);points=t['points'];valid(type(points) is list and 1<=len(points)<=8,'CONVEX_VERTICES')
 pts=[qv(v,3) for v in points];x=qv(t['point'],3);w=qv(t['weights'],8);n=len(x)
 valid(n in (2,3) and len(w)==len(pts) and all(len(p)==n for p in pts),'CONVEX_DIMENSIONS')
 valid(all(z>=0 for z in w) and sum(w)==1 and [sum((w[i]*pts[i][k] for i in range(len(w))),Q(0)) for k in range(n)]==x,'INVALID_CONVEX_WITNESS')
 return {'status':'PROVEN','dimension':n,'point':esv(x),'weight_sum':es(Q(1)),'scope':'FINITE_Q_CONVEX_HULL_MEMBERSHIP_WITNESS'}
def linear_program(t):
 exact_keys(t,['kind','A','b','c','primal','dual']);A=qm(t['A'],6);b=qv(t['b'],6);c=qv(t['c'],6);x=qv(t['primal'],6);y=qv(t['dual'],6);m=len(A);n=len(A[0])
 valid(len(b)==len(y)==m and len(c)==len(x)==n,'LP_DIMENSIONS')
 valid(all(v>=0 for v in x+y),'LP_NONNEGATIVE_REQUIRED')
 valid(all(dot(row,x)>=b[i] for i,row in enumerate(A)),'LP_PRIMAL_INFEASIBLE')
 valid(all(sum((A[i][j]*y[i] for i in range(m)),Q(0))<=c[j] for j in range(n)),'LP_DUAL_INFEASIBLE')
 v=dot(c,x);valid(v==dot(b,y),'LP_DUALITY_GAP')
 return {'status':'PROVEN','optimum':es(v),'scope':'FINITE_Q_LP_PRIMAL_DUAL_EQUALITY_STRONG_CERTIFICATE'}
def control_invariant(t):
 exact_keys(t,['kind','A','K','lower','upper','offset']);A=qm(t['A'],5);K=qm(t['K'],5);lo=qv(t['lower'],5);hi=qv(t['upper'],5);off=qv(t['offset'],5);n=len(A)
 valid(len(A[0])==len(K)==len(K[0])==len(lo)==len(hi)==len(off)==n,'CONTROL_DIMENSIONS')
 valid(all(a<=b for a,b in zip(lo,hi)),'CONTROL_BOX')
 B=[[A[i][j]+K[i][j] for j in range(n)] for i in range(n)]
 for z in product(*[(lo[i],hi[i]) for i in range(n)]):
  w=[dot(B[i],z)+off[i] for i in range(n)]
  valid(all(lo[i]<=w[i]<=hi[i] for i in range(n)),'CONTROL_NOT_INVARIANT')
 return {'status':'PROVEN','vertex_count':2**n,'scope':'FINITE_Q_AFFINE_DISCRETE_BOX_FORWARD_INVARIANCE'}
def maxflow(t):
 exact_keys(t,['kind','vertices','edges','source','sink']);n=t['vertices'];s=t['source'];tgt=t['sink']
 valid(type(n) is int and 2<=n<=9 and type(s) is int and type(tgt) is int and 0<=s<n and 0<=tgt<n and s!=tgt,'FLOW_VERTICES')
 edges=edges_raw(t,n,24);cap={(u,v):w for u,v,w in edges};f={(u,v):Q(0) for u,v,w in edges}
 for _ in range(100):
  parent={s:None};queue=[s]
  for u in queue:
   for (a,b),c in cap.items():
    if a==u and b not in parent and c-f[(a,b)]>0:parent[b]=(u,(a,b),1);queue.append(b)
    if b==u and a not in parent and f[(a,b)]>0:parent[a]=(u,(a,b),-1);queue.append(a)
    if tgt in parent:break
   if tgt in parent:break
  if tgt not in parent:break
  path=[];v=tgt
  while v!=s:step=parent[v];path.append(step);v=step[0]
  delta=min(cap[e]-f[e] if sign==1 else f[e] for _,e,sign in path)
  for _,e,sgn in path:f[e]+=sgn*delta
 else:raise BudgetError('FLOW_AUGMENTATION_LIMIT')
 # Vertices reachable in positive residual network certify minimum cut.
 reachable={s};queue=[s]
 for u in queue:
  for (a,b),c in cap.items():
   if a==u and c-f[(a,b)]>0 and b not in reachable:reachable.add(b);queue.append(b)
   if b==u and f[(a,b)]>0 and a not in reachable:reachable.add(a);queue.append(a)
 valid(tgt not in reachable,'FLOW_RESIDUAL_PATH_REMAINS')
 value=sum((f[e] for e in f if e[0]==s),Q(0))-sum((f[e] for e in f if e[1]==s),Q(0))
 return {'status':'PROVEN','flow':[es(f[(a,b)]) for a,b,w in edges],'cut':sorted(reachable),'value':es(value),
         'scope':'FINITE_Q_DIRECTED_MAXFLOW_MINCUT_CERTIFICATE'}

# E20: M14 M53 M55 X19

def rational_variety(t):
 exact_keys(t,['kind','polynomial','root']);a=qv(t['polynomial'],12);r=q(t['root']);valid(any(a),'ZERO_POLYNOMIAL_UNBOUNDED_VARIETY')
 cur=ptrim(a[:]);multiplicity=0
 while len(cur)>1:
  z,rem=pdiv(cur,[-r,Q(1)])
  if rem!=[0]:break
  cur=z;multiplicity+=1
 valid(multiplicity>0,'NOT_A_POLYNOMIAL_ROOT')
 return {'status':'PROVEN','multiplicity':multiplicity,'quotient':esv(cur),'scope':'Q_AFFINE_UNIVARIATE_VARITY_RATIONAL_POINT_MULTIPLICITY'}
def surface_metric(t):
 exact_keys(t,['kind','tangent_u','tangent_v']);u=qv(t['tangent_u'],6);v=qv(t['tangent_v'],6)
 valid(len(u)==len(v) and 2<=len(u)<=6,'IMMERSION_AMBIENT_DIMENSION')
 E=dot(u,u);F=dot(u,v);G=dot(v,v);area2=E*G-F*F;valid(area2>0,'SURFACE_DEGENERATE_IMMERSION')
 return {'status':'PROVEN','metric':[[es(E),es(F)],[es(F),es(G)]],'area_squared':es(area2),
         'scope':'Q_AFFINE_SURFACE_INDUCED_FLAT_METRIC_RANK_TWO'}
def simplicial_complex(t):
 exact_keys(t,['kind','vertices','edges','triangles']);n=t['vertices'];valid(type(n) is int and 1<=n<=9,'SIMPLICIAL_VERTEX_BUDGET')
 edges=[tuple(p) for p in t['edges']];tris=[tuple(p) for p in t['triangles']]
 valid(len(edges)<=25 and len(tris)<=18 and len(set(edges))==len(edges) and len(set(tris))==len(tris),'SIMPLICIAL_DUPLICATE_BUDGET')
 valid(all(len(e)==2 and 0<=e[0]<e[1]<n and all(type(x) is int for x in e) for e in edges),'SIMPLICIAL_EDGE')
 valid(all(len(f)==3 and 0<=f[0]<f[1]<f[2]<n and all(type(x) is int for x in f) for f in tris),'SIMPLICIAL_TRIANGLE')
 ei={e:i for i,e in enumerate(edges)};valid(all(e in ei for f in tris for e in combinations(f,2)),'SIMPLICIAL_FACE_MISSING')
 b1=[(1<<a)^(1<<b) for a,b in edges];b2=[sum((1<<ei[e] for e in combinations(f,2)),0) for f in tris]
 r1=gf2rank(b1);r2=gf2rank(b2)
 betti=[n-r1,len(edges)-r1-r2,len(tris)-r2];valid(all(x>=0 for x in betti),'SIMPLICIAL_NEGATIVE_BETTI')
 return {'status':'PROVEN','betti_f2':betti,'euler_characteristic':n-len(edges)+len(tris),
         'scope':'FINITE_SIMPLICIAL_COMPLEX_F2_BETTI_HOMOLOGY'}
def resultant_elimination(t):
 exact_keys(t,['kind','f','g']);f=ptrim(qv(t['f'],5));g=ptrim(qv(t['g'],5));valid(f!=[0] and g!=[0],'RESULTANT_ZERO_POLYNOMIAL')
 m=len(f)-1;n=len(g)-1;valid(m+n>=1,'RESULTANT_BOTH_CONSTANT')
 # Sylvester matrix of coefficients in descending power order.
 a=list(reversed(f));b=list(reversed(g))
 M=[]
 for shift in range(n):M.append([Q(0)]*shift+a+[Q(0)]*(n-1-shift))
 for shift in range(m):M.append([Q(0)]*shift+b+[Q(0)]*(m-1-shift))
 res=det(M);shared=(len(pgcd(f,g))>1)
 valid((res==0)==shared,'RESULTANT_GCD_INCONSISTENCY')
 return {'status':'PROVEN','resultant':es(res),'common_algebraic_root':shared,
         'scope':'Q_UNIVARIATE_SYLVESTER_RESULTANT_ELIMINATION'}

# E21: M57 X04 M32 M58

def closed_surface(t):
 exact_keys(t,['kind','vertices','triangles']);n=t['vertices'];tris=t['triangles']
 valid(type(n) is int and 4<=n<=12 and type(tris) is list and 4<=len(tris)<=24,'CLOSED_SURFACE_BUDGET')
 tri=[tuple(f) for f in tris];valid(len(set(tri))==len(tri),'DUPLICATE_TRIANGLE')
 valid(all(type(f) is list and len(f)==3 and all(type(k) is int for k in f) and 0<=f[0]<f[1]<f[2]<n for f in tris),'TRIANGLE_SHAPE')
 edge_count={}
 for f in tri:
  for e in combinations(f,2):edge_count[e]=edge_count.get(e,0)+1
 valid(all(v==2 for v in edge_count.values()),'CLOSED_SURFACE_EDGE_TWO_FACES')
 for p in range(n):
  links=[]
  for f in tri:
   if p in f:links.append(tuple(k for k in f if k!=p))
  valid(len(links)>=3,'MANIFOLD_VERTEX_LINK_NONCYCLE')
  verts={x for e in links for x in e};degree={v:0 for v in verts}
  for a,b in links:degree[a]+=1;degree[b]+=1
  valid(len(verts)==len(links) and all(v==2 for v in degree.values()) and connected(len(verts),[(list(sorted(verts)).index(a),list(sorted(verts)).index(b)) for a,b in links])==1,'MANIFOLD_VERTEX_LINK_NOT_CIRCLE')
 valid(connected(n,list(edge_count))==1,'MANIFOLD_NOT_CONNECTED')
 return {'status':'PROVEN','vertices':n,'edges':len(edge_count),'faces':len(tri),'euler_characteristic':n-len(edge_count)+len(tri),
         'scope':'FINITE_CLOSED_CONNECTED_2D_SIMPLICIAL_MANIFOLD_LINK_CHECK'}
def chain_map(t):
 exact_keys(t,['kind','source_d1','source_d2','target_d1','target_d2','f0','f1','f2']);a=qm(t['source_d1'],7);b=qm(t['source_d2'],7);c=qm(t['target_d1'],7);d=qm(t['target_d2'],7)
 F0=qm(t['f0'],7);F1=qm(t['f1'],7);F2=qm(t['f2'],7)
 valid(len(a[0])==len(b) and len(c[0])==len(d),'CHAIN_COMPLEX_SHAPES')
 valid(len(F0)==len(c) and len(F0[0])==len(a) and len(F1)==len(c[0]) and len(F1[0])==len(a[0]) and len(F2)==len(d[0]) and len(F2[0])==len(b[0]),'CHAIN_MAP_DIMENSIONS')
 valid(all(all(x==0 for x in row) for row in mm(a,b)+mm(c,d)),'NOT_CHAIN_COMPLEX')
 valid(mm(c,F1)==mm(F0,a) and mm(d,F2)==mm(F1,b),'CHAIN_MAP_DOES_NOT_COMMUTE')
 return {'status':'PROVEN','source_euler':len(a)-len(a[0])+len(b[0]),
         'target_euler':len(c)-len(c[0])+len(d[0]),'scope':'FINITE_Q_3_TERM_CHAIN_MAP_CHAIN_COMMUTATION'}
def cq(z):
 valid(type(z) is list and len(z)==2,'GAUSSIAN_RATIONAL');return (q(z[0]),q(z[1]))
def cmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cpow(z,n):
 v=(Q(1),Q(0))
 for _ in range(n):v=cmul(v,z)
 return v
def holomorphic2(t):
 exact_keys(t,['kind','terms','z','w']);z=cq(t['z']);w=cq(t['w']);valid(type(t['terms']) is list and 1<=len(t['terms'])<=14,'HOLOMORPHIC_TERMS')
 result=[(Q(0),Q(0)) for _ in range(3)];used=set()
 for term in t['terms']:
  valid(type(term) is list and len(term)==3,'HOLOMORPHIC_TERM');i,j,raw=term
  valid(type(i) is int and type(j) is int and 0<=i<=4 and 0<=j<=4 and (i,j) not in used,'HOLOMORPHIC_EXPONENT');used.add((i,j))
  a=cq(raw)
  for k,fac in enumerate([Q(1),Q(i),Q(j)]):
   if k==1 and i==0 or k==2 and j==0:continue
   ii=i-(k==1);jj=j-(k==2)
   v=cmul(a,cmul(cpow(z,ii),cpow(w,jj)))
   result[k]=(result[k][0]+fac*v[0],result[k][1]+fac*v[1])
 return {'status':'PROVEN','value':esv(result[0]),'dz':esv(result[1]),'dw':esv(result[2]),
         'scope':'Q_I_TWO_COMPLEX_VARIABLE_POLYNOMIAL_HOLOMORPHIC_PARTIALS'}
def graph_laplacian(t):
 exact_keys(t,['kind','vertices','edges']);n=t['vertices'];valid(type(n) is int and 1<=n<=9,'GRAPH_LAPLACIAN_N')
 e=edges_raw(t,n,28);valid(all(a<b for a,b,w in e),'GRAPH_UNDIRECTED_CANONICAL_EDGE')
 L=[[Q(0)]*n for _ in range(n)]
 for u,v,w in e:L[u][u]+=w;L[v][v]+=w;L[u][v]-=w;L[v][u]-=w
 components=connected(n,[(a,b) for a,b,w in e if w>0])
 return {'status':'PROVEN','laplacian':[[es(x) for x in row] for row in L], 'kernel_dimension':components,
         'scope':'FINITE_NONNEGATIVE_Q_WEIGHTED_GRAPH_LAPLACIAN_PSD_KERNEL'}

# E22 M62 M91 M92 X20

def binomial_tail(t):
 exact_keys(t,['kind','trials','successes_at_least','probability']);n=t['trials'];k=t['successes_at_least'];p=q(t['probability'])
 valid(type(n) is int and 0<=n<=120 and type(k) is int and 0<=k<=n and 0<=p<=1,'BINOMIAL_PARAMETERS')
 value=sum((Q(comb(n,j))*p**j*(1-p)**(n-j) for j in range(k,n+1)),Q(0))
 return {'status':'PROVEN','tail_probability':es(value),'scope':'IID_BERNOULLI_Q_EXACT_BINOMIAL_FINITE_SAMPLE_TAIL'}
def zero_sum(t):
 exact_keys(t,['kind','payoffs','row_mix','column_mix']);A=qm(t['payoffs'],4);p=qv(t['row_mix'],4);v=qv(t['column_mix'],4)
 valid(len(A)==len(p) and len(A[0])==len(v) and all(x>=0 for x in p+v) and sum(p)==sum(v)==1,'GAME_MIXED_STRATEGY')
 value=dot(p,mv(A,v));rows=mv(A,v);cols=[sum((p[i]*A[i][j] for i in range(len(p))),Q(0)) for j in range(len(v))]
 valid(all(x<=value for x in rows) and all(x>=value for x in cols),'GAME_NOT_SADDLE_POINT')
 return {'status':'PROVEN','game_value':es(value),'scope':'FINITE_Q_ZERO_SUM_GAME_MIXED_NASH_SADDLE_CERTIFICATE'}
def reaction_step(t):
 exact_keys(t,['kind','stoichiometry','rates','population','dt','conserved_weights']);S=qm(t['stoichiometry'],7);r=qv(t['rates'],7);x=qv(t['population'],7);w=qv(t['conserved_weights'],7);dt=q(t['dt'])
 n=len(S);m=len(S[0]);valid(len(r)==m and len(x)==len(w)==n and dt>=0 and all(z>=0 for z in r+x+w),'REACTION_INPUT')
 valid(all(sum((w[i]*S[i][j] for i in range(n)),Q(0))==0 for j in range(m)),'REACTION_NOT_CONSERVATIVE')
 y=[x[i]+dt*sum((S[i][j]*r[j] for j in range(m)),Q(0)) for i in range(n)]
 valid(all(z>=0 for z in y),'REACTION_NEGATIVE_POPULATION')
 return {'status':'PROVEN','next_population':esv(y),'conserved_mass':es(dot(w,x)),'scope':'FINITE_Q_STOICHIOMETRIC_SINGLE_EULER_STEP_CONSERVATION_ONLY'}
def causal_adjustment(t):
 exact_keys(t,['kind','joint','treatment','assumptions']);ass=t['assumptions'];valid(type(ass) is dict and ass=={'causal_sufficiency':True,'backdoor_Z_blocks':True,'consistency':True},'UNVERIFIED_CAUSAL_STRUCTURE_REQUIRES_EXPLICIT_HYPOTHESES')
 records=t['joint'];valid(type(records) is list and 1<=len(records)<=36,'JOINT_BUDGET');T=t['treatment'];valid(type(T) is int and T in (0,1),'TREATMENT_BINARY')
 vals={};total=Q(0)
 for rec in records:
  valid(type(rec) is list and len(rec)==4,'JOINT_SHAPE');z,tr,y,p=rec
  valid(type(z) is str and 0<len(z)<=40 and type(tr) is int and tr in (0,1) and type(y) is int and y in (0,1),'JOINT_TYPED_CELLS')
  prob=q(p);valid(prob>=0 and (z,tr,y) not in vals,'JOINT_DUPLICATE_NEGATIVE');vals[(z,tr,y)]=prob;total+=prob
 valid(total==1,'JOINT_NOT_NORMALIZED');Z=sorted({z for z,tr,y in vals});val=Q(0)
 for z in Z:
  pz=sum((w for (zz,tr,y),w in vals.items() if zz==z),Q(0));ptz=sum((w for (zz,tr,y),w in vals.items() if zz==z and tr==T),Q(0));
  valid(ptz>0,'CAUSAL_POSITIVITY_REQUIRED');py=vals.get((z,T,1),Q(0));val+=pz*py/ptz
 return {'status':'CONDITIONAL','identified_probability_y1':es(val),'hypotheses':['causal_sufficiency','backdoor_Z_blocks','consistency','positivity'],
         'scope':'BINARY_DISCRETE_BACKDOOR_ADJUSTMENT_CONDITIONAL_ON_UNTESTABLE_CAUSAL_HYPOTHESES'}

DISPATCH={'interval_linear':interval_linear,'interpolation':interpolation,'root_enclosure':root_enclosure,'interval_round':interval_round,
'shortest_path':shortest_path,'convex_combo':convex_combo,'linear_program':linear_program,'control_invariant':control_invariant,'maxflow':maxflow,
'rational_variety':rational_variety,'surface_metric':surface_metric,'simplicial_complex':simplicial_complex,'resultant_elimination':resultant_elimination,
'closed_surface':closed_surface,'chain_map':chain_map,'holomorphic2':holomorphic2,'graph_laplacian':graph_laplacian,
'binomial_tail':binomial_tail,'zero_sum':zero_sum,'reaction_step':reaction_step,'causal_adjustment':causal_adjustment}

def operate(req):
 fail_if(type(req) is not dict or req.get('schema')!=TASK,'E18_E22_SCHEMA')
 if req.get('action')=='replay':
  exact_keys(req,['schema','action','certificate'])
  from .e18_e22_replay import replay
  return replay(req['certificate'])
 exact_keys(req,['schema','action','task']);fail_if(req['action']!='submit' or type(req['task']) is not dict,'E18_E22_ACTION')
 t=deepcopy(req['task']);k=t.get('kind')
 if k not in DISPATCH:return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':'UNKNOWN_KIND','no_mathematical_conclusion':True}
 try:
  claim=DISPATCH[k](t)
  cert={'schema':CERT,'task':t,'task_sha256':digest(t),'claim':claim}
  from .e18_e22_replay import replay
  evidence=replay(cert)
  valid(evidence['disposition']=='INDEPENDENT_EXACT_REPLAY_VERIFIED','SELF_CHECK_FAIL')
  return {'schema':RESULT,'disposition':claim['status'],'result':claim,'certificate':cert,'replay':evidence,'axioms_added':0,'scope':'E18_E22_BOUNDED_EXACT_CERTIFIED'}
 except BudgetError as e:return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(e),'no_mathematical_conclusion':True}
 except (DomainError,TypeError,KeyError,IndexError,ValueError,ZeroDivisionError,OverflowError) as e:
  return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':str(e),'no_mathematical_conclusion':True}
