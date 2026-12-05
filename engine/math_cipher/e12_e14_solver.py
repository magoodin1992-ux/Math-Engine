"""E12--E14 bounded, exact, proof-producing math primitives. No external libraries/services.

All inputs are typed rational pairs, never floating point. Incomplete computations
are not proofs; the verifier separately replays certificates.
"""
from __future__ import annotations
from fractions import Fraction as Q
from math import factorial, comb
from itertools import product
from copy import deepcopy
import hashlib,json

TASK='MATH_ENGINE_E12_E14_REQUEST_V1'
CERT='MATH_ENGINE_E12_E14_CERT_V1'
RESULT='MATH_ENGINE_E12_E14_RESULT_V1'
class DomainError(ValueError):pass
class BudgetError(DomainError):pass

def fail_if(cond,reason):
    if cond:raise DomainError(reason)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(x):return hashlib.sha256(canonical(x).encode()).hexdigest()
def q(v):
    fail_if(type(v) is not list or len(v)!=2 or any(type(i) is not int or abs(i).bit_length()>256 for i in v) or v[1]==0,'EXACT_RATIONAL_PAIR_REQUIRED')
    return Q(v[0],v[1])
def enc(v):
    v=Q(v)
    if v.numerator.bit_length()>16000 or v.denominator.bit_length()>16000:raise BudgetError('INTERMEDIATE_BIT_BUDGET')
    return [v.numerator,v.denominator]
def exact_keys(t,required,optional=()):
    fail_if(type(t) is not dict or not set(required)<=set(t) or not set(t)<=set(required)|set(optional),'MALFORMED_TYPED_TASK')
def is_unique_names(v,maxsize):
    fail_if(type(v) is not list or not (1<=len(v)<=maxsize) or any(type(x) is not str or not x or len(x)>40 for x in v) or len(set(v))!=len(v),'FINITE_SORT_INVALID')
def epsilon(v):
    a=q(v);fail_if(a<=0,'EPSILON_MUST_BE_POSITIVE');return a

def iadd(a,b):return (a[0]+b[0],a[1]+b[1])
def imul(a,b):
    z=[a[i]*b[j] for i in (0,1) for j in (0,1)]
    return (min(z),max(z))
def isq(a):return imul(a,a) if a[0]>=0 or a[1]<=0 else (Q(0),max(a[0]*a[0],a[1]*a[1]))
def itransform(a,k):return (min(k*a[0],k*a[1]),max(k*a[0],k*a[1]))
def interval(v):return [enc(v[0]),enc(v[1])]

def taylor_exp(y,n):
    fail_if(abs(y)>Q(1,2),'EXP_REDUCTION_INVALID')
    a=sum((y**j/Q(factorial(j)) for j in range(n)),Q(0))
    e=2*abs(y)**n/Q(factorial(n))
    return (a-e,a+e)
def log_unit(x,n):
    fail_if(not (Q(1)<=x<=Q(2)),'LOG_REDUCTION_INVALID')
    z=(x-1)/(x+1)
    s=2*sum((z**(2*j+1)/Q(2*j+1) for j in range(n)),Q(0))
    rem=2*z**(2*n+1)/(Q(2*n+1)*(1-z*z))
    return s,s+rem
def sincos_unit(y,n):
    fail_if(abs(y)>1,'TRIG_REDUCTION_INVALID')
    s=sum(((-1)**j*y**(2*j+1)/Q(factorial(2*j+1)) for j in range(n)),Q(0))
    c=sum(((-1)**j*y**(2*j)/Q(factorial(2*j)) for j in range(n)),Q(0))
    es=abs(y)**(2*n+1)/Q(factorial(2*n+1))
    ec=abs(y)**(2*n)/Q(factorial(2*n))
    return (s-es,s+es),(c-ec,c+ec)
def analytic(t):
    exact_keys(t,['kind','function','x','terms','epsilon'])
    func=t['function'];fail_if(func not in ('exp','log','sin','cos'),'TRANSCENDENTAL_KIND')
    x=q(t['x']);n=t['terms'];eps=epsilon(t['epsilon'])
    fail_if(type(n) is not int or not 2<=n<=36,'TAYLOR_TERMS_OUT_OF_BOUNDS')
    if abs(x)>64:raise BudgetError('INPUT_MAGNITUDE_LIMIT')
    k=0
    if func=='exp':
        negative=x<0;y=abs(x)
        while y>Q(1,2):y/=2;k+=1
        if k>12:raise BudgetError('EXP_SCALE_BUDGET')
        a=taylor_exp(y,n)
        for _ in range(k):a=imul(a,a)
        if negative:
            fail_if(a[0]<=0,'EXP_LOWER_BOUND_NONPOSITIVE')
            a=(1/a[1],1/a[0])
    elif func=='log':
        fail_if(x<=0,'LOG_NONPOSITIVE_DOMAIN')
        y=x
        while y>=2:y/=2;k+=1
        while y<1:y*=2;k-=1
        if abs(k)>64:raise BudgetError('LOG_SCALE_BUDGET')
        a=iadd(log_unit(y,n),itransform(log_unit(Q(2),n),k))
    else:
        y=x
        while abs(y)>1:y/=2;k+=1
        if k>12:raise BudgetError('TRIG_SCALE_BUDGET')
        a,b=sincos_unit(y,n)
        for _ in range(k):
            a,b=imul((2*a[0],2*a[1]),b),iadd(isq(b),itransform(isq(a),-1))
        a=a if func=='sin' else b
    if a[1]-a[0]>eps:raise BudgetError('CERTIFIED_ENCLOSURE_EXCEEDS_EPSILON')
    return {'status':'CERTIFIED_ENCLOSURE','function':func,'interval':interval(a),'scope':'RATIONAL_ARGUMENT_RIGOROUS_INTERVAL','taylor_terms':n,'reduction_steps':k,'epsilon':enc(eps)}

def complex_exact(t):
    exact_keys(t,['kind','operation','a','b'])
    fail_if(t['operation'] not in ('add','sub','mul','div'),'COMPLEX_OPERATION')
    fail_if(type(t['a']) is not list or len(t['a'])!=2 or type(t['b']) is not list or len(t['b'])!=2,'COMPLEX_PAIR')
    a,b=map(q,t['a']);c,d=map(q,t['b']);op=t['operation']
    if op=='add':re,im=a+c,b+d
    elif op=='sub':re,im=a-c,b-d
    elif op=='mul':re,im=a*c-b*d,a*d+b*c
    else:
        den=c*c+d*d;fail_if(den==0,'COMPLEX_ZERO_DIVISOR')
        re,im=(a*c+b*d)/den,(b*c-a*d)/den
    return {'status':'PROVEN','operation':op,'value':[enc(re),enc(im)],'scope':'EXACT_Q_I_COMPLEX'}

def geometric(t):
    exact_keys(t,['kind','ratio','epsilon','max_terms'])
    r=q(t['ratio']);e=epsilon(t['epsilon']);m=t['max_terms']
    fail_if(type(m) is not int or not 0<=m<=256,'SERIES_TERM_BUDGET')
    fail_if(abs(r)>=1,'GEOMETRIC_CONVERGENCE_REQUIRES_ABS_R_LT_1')
    lim=1/(1-r)
    for k in range(m+1):
        tail=abs(r)**k/abs(1-r)
        if tail<=e:
            partial=(1-r**k)/(1-r)
            return {'status':'PROVEN','limit':enc(lim),'terms':k,'partial':enc(partial),'tail_bound':enc(tail),'epsilon':enc(e),'scope':'GEOMETRIC_SERIES_ABS_R_LT_1'}
    raise BudgetError('EPSILON_WITNESS_SEARCH_BUDGET')

def binomial(t):
    exact_keys(t,['kind','m','n','k'])
    m,n,k=t['m'],t['n'],t['k']
    fail_if(any(type(z) is not int or z<0 or z>50 for z in (m,n,k)),'COUNTING_BUDGET')
    lhs=comb(m+n,k) if k<=m+n else 0
    terms=[(comb(m,j) if j<=m else 0)*(comb(n,k-j) if 0<=k-j<=n else 0) for j in range(k+1)]
    fail_if(lhs!=sum(terms),'INTERNAL_COUNTING_INVARIANT')
    return {'status':'PROVEN','vandermonde':lhs,'summands':terms,'scope':'FINITE_BINOMIAL_COEFFICIENT_IDENTITY'}

def lattice(t):
    exact_keys(t,['kind','elements','order'],['map'])
    els=t['elements'];is_unique_names(els,10);ix={x:i for i,x in enumerate(els)};n=len(els)
    fail_if(type(t['order']) is not list or len(t['order'])>n*n,'ORDER_RELATION_SIZE')
    try:rel={(ix[a],ix[b]) for a,b in t['order'] if type(a) is str and type(b) is str}
    except KeyError:raise DomainError('ORDER_UNKNOWN_ELEMENT')
    fail_if(any(type(edge) is not list or len(edge)!=2 for edge in t['order']),'ORDER_PAIR_SHAPE')
    fail_if(any((a,a) not in rel for a in range(n)) or any(a!=b and (a,b) in rel and (b,a) in rel for a in range(n) for b in range(n)) or any((a,c) not in rel for a,b in rel for d,c in rel if b==d),'ORDER_NOT_PARTIAL')
    joins=[];meets=[]
    for a in range(n):
        jr=[];mr=[]
        for b in range(n):
            ups=[u for u in range(n) if (a,u) in rel and (b,u) in rel]
            low=[u for u in range(n) if (u,a) in rel and (u,b) in rel]
            ju=[u for u in ups if all((u,v) in rel for v in ups)]
            me=[u for u in low if all((v,u) in rel for v in low)]
            fail_if(len(ju)!=1 or len(me)!=1,'ORDER_NOT_LATTICE')
            jr.append(els[ju[0]]);mr.append(els[me[0]])
        joins.append(jr);meets.append(mr)
    out={'status':'PROVEN','join':joins,'meet':meets,'scope':'FINITE_PARTIAL_ORDER_LATTICE'}
    if 'map' in t:
        f=t['map'];fail_if(type(f) is not dict or set(f)!=set(els) or any(v not in ix for v in f.values()),'MONOTONE_MAP_NOT_TOTAL')
        fail_if(any((ix[f[els[a]]],ix[f[els[b]]]) not in rel for a,b in rel),'MAP_NOT_MONOTONE')
        bot=[v for v in range(n) if all((v,w) in rel for w in range(n))]
        fail_if(len(bot)!=1,'LATTICE_BOTTOM_UNIQUE_REQUIRED')
        seq=[els[bot[0]]]
        for _ in range(n+1):
            nxt=f[seq[-1]]
            if nxt==seq[-1]:break
            seq.append(nxt)
        else:raise DomainError('MONOTONE_ITERATION_FAILED')
        out['least_fixed_point']=seq[-1];out['iteration']=seq
    return out

def group(t):
    exact_keys(t,['kind','elements','table'],['action'])
    els=t['elements'];is_unique_names(els,10);n=len(els);ix={a:i for i,a in enumerate(els)}
    tab=t['table'];fail_if(type(tab) is not list or len(tab)!=n or any(type(row) is not list or len(row)!=n or any(x not in ix for x in row) for row in tab),'GROUP_TABLE_INVALID')
    a=[[ix[x] for x in row] for row in tab]
    unit=[u for u in range(n) if all(a[u][x]==x and a[x][u]==x for x in range(n))]
    fail_if(len(unit)!=1 or any(not any(a[i][j]==unit[0] and a[j][i]==unit[0] for j in range(n)) for i in range(n)),'GROUP_IDENTITY_INVERSE')
    fail_if(any(a[a[i][j]][k]!=a[i][a[j][k]] for i in range(n) for j in range(n) for k in range(n)),'GROUP_NOT_ASSOCIATIVE')
    result={'status':'PROVEN','identity':els[unit[0]],'order':n,'scope':'EXACT_FINITE_GROUP_TABLE'}
    if 'action' in t:
        spec=t['action'];fail_if(type(spec) is not dict or set(spec)!={'points','maps'},'GROUP_ACTION_SHAPE')
        points=spec['points'];is_unique_names(points,12);maps=spec['maps']
        fail_if(type(maps) is not dict or set(maps)!=set(els) or any(type(maps[g]) is not list or len(maps[g])!=len(points) or set(maps[g])!=set(points) for g in els),'GROUP_ACTION_NOT_PERMUTATIONS')
        pi={p:i for i,p in enumerate(points)};perm=[[pi[x] for x in maps[g]] for g in els]
        fail_if(any(perm[a[i][j]][x]!=perm[i][perm[j][x]] for i in range(n) for j in range(n) for x in range(len(points))),'GROUP_ACTION_LAW_FAILED')
        orbits=[];seen=set()
        for x in range(len(points)):
            if x in seen:continue
            orb={perm[g][x] for g in range(n)};seen.update(orb)
            orbits.append([points[z] for z in sorted(orb)])
            fail_if(len(orb)*sum(perm[g][x]==x for g in range(n))!=n,'ORBIT_STABILIZER_INVARIANT')
        result['orbits']=orbits;result['action_scope']='EXACT_FINITE_GROUP_ACTION_ORBIT_STABILIZER'
    return result

def metric(t):
    exact_keys(t,['kind','points','distance'],['map','target','lipschitz'])
    pts=t['points'];is_unique_names(pts,12);n=len(pts)
    d=t['distance'];fail_if(type(d) is not list or len(d)!=n or any(type(row) is not list or len(row)!=n for row in d),'METRIC_MATRIX_SHAPE')
    d=[[q(x) for x in row] for row in d]
    fail_if(any(d[i][i]!=0 or any(d[i][j]<0 or d[i][j]!=d[j][i] or (i!=j and d[i][j]==0) for j in range(n)) for i in range(n)),'METRIC_SYMMETRY_OR_SEPARATION_FAILED')
    fail_if(any(d[i][j]>d[i][k]+d[k][j] for i in range(n) for j in range(n) for k in range(n)),'METRIC_TRIANGLE_FAILED')
    out={'status':'PROVEN','diameter':enc(max(y for row in d for y in row)),'scope':'EXACT_FINITE_METRIC'}
    if 'map' in t or 'target' in t or 'lipschitz' in t:
        fail_if(not all(k in t for k in ('map','target','lipschitz')),'LIPSCHITZ_CONTRACT_INCOMPLETE')
        target=t['target'];f=t['map'];L=q(t['lipschitz']);fail_if(L<0,'LIPSCHITZ_NEGATIVE')
        fail_if(type(f) is not list or len(f)!=n or any(type(k) is not int or k<0 or k>=len(target.get('points',[])) for k in f),'METRIC_MAP_SHAPE')
        tt={'kind':'metric','points':target['points'],'distance':target['distance']}
        metric(tt)
        z=[[q(x) for x in row] for row in target['distance']]
        fail_if(any(z[f[i]][f[j]]>L*d[i][j] for i in range(n) for j in range(n)),'LIPSCHITZ_BOUND_FALSE')
        out['L']=enc(L);out['map']=f;out['map_scope']='FINITE_LIPSCHITZ_CONTINUITY'
    return out

def finite_measure(t):
    exact_keys(t,['kind','weights','values','event'],['comparison'])
    w=[q(x) for x in t['weights']];v=[q(x) for x in t['values']];n=len(w)
    fail_if(not 1<=n<=20 or len(v)!=n or any(x<0 for x in w),'FINITE_MEASURE_DOMAIN')
    ev=t['event'];fail_if(type(ev) is not list or any(type(i) is not int or i<0 or i>=n for i in ev) or len(set(ev))!=len(ev),'MEASURABLE_EVENT')
    mass=sum((w[i] for i in ev),Q(0));integ=sum((w[i]*v[i] for i in ev),Q(0))
    out={'status':'PROVEN','event_mass':enc(mass),'event_integral':enc(integ),'total_mass':enc(sum(w,Q(0))),'scope':'FINITE_ATOMIC_MEASURE_INTEGRAL'}
    if 'comparison' in t:
        c=[q(x) for x in t['comparison']];fail_if(len(c)!=n,'AE_COMPARISON_LENGTH')
        bad=[i for i in range(n) if w[i]>0 and c[i]!=v[i]]
        out['almost_everywhere_equal']=(len(bad)==0);out['positive_mass_disagreement']=bad
        out['ae_scope']='FINITE_AE_EQUIVALENCE_WITH_EXPLICIT_NULL_SET'
    return out

def probability(t):
    exact_keys(t,['kind','weights','values','event_a','event_b','threshold'])
    w=[q(x) for x in t['weights']];v=[q(x) for x in t['values']];n=len(w)
    fail_if(not 1<=n<=20 or len(v)!=n or any(x<0 for x in w) or sum(w,Q(0))!=1,'FINITE_PROBABILITY_DOMAIN')
    a,b=t['event_a'],t['event_b']
    fail_if(any(type(e) is not list or len(set(e))!=len(e) or any(type(i) is not int or i<0 or i>=n for i in e) for e in (a,b)),'PROBABILITY_EVENT')
    threshold=epsilon(t['threshold']);pa=sum((w[i] for i in a),Q(0));pb=sum((w[i] for i in b),Q(0))
    inter=sum((w[i] for i in (set(a)&set(b))),Q(0));mean=sum((wi*vi for wi,vi in zip(w,v)),Q(0))
    var=sum((wi*(vi-mean)**2 for wi,vi in zip(w,v)),Q(0))
    bound=min(Q(1),var/threshold**2)
    tail=sum((wi for wi,vi in zip(w,v) if abs(vi-mean)>=threshold),Q(0))
    fail_if(tail>bound,'CHEBYSHEV_INTERNAL_ERROR')
    out={'status':'PROVEN','P_A':enc(pa),'P_B':enc(pb),'P_intersection':enc(inter),
         'independent':inter==pa*pb,'expectation':enc(mean),'variance':enc(var),
         'chebyshev_bound':enc(bound),'exact_tail_probability':enc(tail),
         'threshold':enc(threshold),'scope':'EXACT_FINITE_PROBABILITY_AND_CHEBYSHEV'}
    if pb>0:out['P_A_given_B']=enc(inter/pb)
    else:out['conditional_disposition']='UNDEFINED_NULL_CONDITION'
    return out

def orbit_probability(t):
    """Joint E13 group-action and E14 finite probability: prove orbit invariance."""
    exact_keys(t,['kind','group','weights'])
    g=deepcopy(t['group'])
    fail_if(type(g) is not dict or g.get('kind')!='group' or 'action' not in g,'ORBIT_PROB_GROUP_ACTION_REQUIRED')
    gr=group(g)
    points=g['action']['points'];w=[q(x) for x in t['weights']]
    fail_if(len(w)!=len(points) or any(z<0 for z in w) or sum(w,Q(0))!=1,'ORBIT_PROB_WEIGHTS')
    pi={p:i for i,p in enumerate(points)}
    fail_if(any(w[i]!=w[pi[dst]] for perm in g['action']['maps'].values() for i,dst in enumerate(perm)),'ORBIT_PROB_NOT_INVARIANT')
    orbits=gr['orbits']
    masses=[enc(sum((w[pi[p]] for p in orbit),Q(0))) for orbit in orbits]
    return {'status':'PROVEN','orbits':orbits,'orbit_masses':masses,
            'scope':'FINITE_GROUP_INVARIANT_PROBABILITY_ORBIT_STABILIZER',
            'conditional_scope':'EXACT_Q_PROBABILITY_WITH_MEASURE_PRESERVING_ACTION'}

DISPATCH={'complex':complex_exact,'transcendental':analytic,'geometric':geometric,'binomial':binomial,
          'lattice':lattice,'group':group,'metric':metric,'measure':finite_measure,'probability':probability,'orbit_probability':orbit_probability}

def operate(req):
    fail_if(type(req) is not dict or req.get('schema')!=TASK,'E12_E14_TYPED_INTERFACE')
    if req.get('action')=='replay':
        exact_keys(req,['schema','action','certificate'])
        from .e12_e14_replay import replay
        return replay(req['certificate'])
    exact_keys(req,['schema','action','task'])
    fail_if(req['action']!='submit' or type(req['task']) is not dict,'E12_E14_ACTION')
    task=deepcopy(req['task']);kind=task.get('kind')
    fail_if(kind not in DISPATCH,'E12_E14_UNSUPPORTED_KIND')
    try:
        result=DISPATCH[kind](task)
    except BudgetError as ex:
        return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(ex),
                'no_mathematical_conclusion':True,'scope':'E12_E14_BOUNDED'}
    except DomainError as ex:
        return {'schema':RESULT,'disposition':'UNSUPPORTED_OR_INVALID_ASSUMPTIONS','reason':str(ex),
                'no_mathematical_conclusion':True,'scope':'E12_E14_BOUNDED'}
    except (OverflowError,ZeroDivisionError) as ex:
        return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':type(ex).__name__,
                'no_mathematical_conclusion':True,'scope':'E12_E14_BOUNDED'}
    cert={'schema':CERT,'task':task,'task_sha256':digest(task),'claim':result}
    from .e12_e14_replay import replay
    checked=replay(cert)
    fail_if(checked['disposition']!='INDEPENDENT_EXACT_REPLAY_VERIFIED','E12_E14_SELF_CHECK_FAILED')
    return {'schema':RESULT,'disposition':result['status'],'result':result,'certificate':cert,
            'replay':checked,'axioms_added':0,'scope':'E12_E14_FINITE_EXACT_OR_CERTIFIED_INTERVAL'}
