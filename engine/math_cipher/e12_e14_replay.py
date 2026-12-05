"""Independent exact E12--E14 certificate checker.

No call to production solve functions. Checks every stated claim from original
input and exact mathematical witnesses; transcendental enclosures are rebuilt
from distinct rational interval recurrences with explicit analytic tail lemmas.
"""
from __future__ import annotations
from fractions import Fraction as F
from math import factorial,comb
from itertools import product
from .e12_e14_solver import CERT,digest,q,enc,DomainError

class CheckError(ValueError):pass
def check(x,label):
    if not x:raise CheckError(label)
def eq(a,b,label):check(a==b,label)
def pair(x):return enc(x)
def bounds(a):return [pair(a[0]),pair(a[1])]
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def times(a,b):
    c=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]);return min(c),max(c)
def square(a):return (F(0) if a[0]<=0<=a[1] else min(a[0]**2,a[1]**2),max(a[0]**2,a[1]**2))
def k_times(a,k):return (min(a[0]*k,a[1]*k),max(a[0]*k,a[1]*k))

def numeric(t,c):
    fn=t['function'];x=q(t['x']);n=t['terms'];eps=q(t['epsilon'])
    check(c['function']==fn and c['taylor_terms']==n and c['epsilon']==pair(eps) and c['scope']=='RATIONAL_ARGUMENT_RIGOROUS_INTERVAL','NUMERIC_HEADER')
    steps=0
    if fn=='exp':
        y=abs(x)
        while y>F(1,2):steps+=1;y/=2
        # Monotone term recurrence, not production solver's factorial-power sum.
        term=F(1);total=F(0)
        for j in range(n):
            total+=term;term=term*y/F(j+1)
        delta=2*abs(term) # e^y <= 1/(1-y) <=2 for 0<=y<=1/2
        a=(total-delta,total+delta)
        for _ in range(steps):a=times(a,a)
        if x<0:
            check(a[0]>0,'NEGATIVE_EXP_DOMAIN');a=(1/a[1],1/a[0])
    elif fn=='log':
        check(x>0,'LOG_DOMAIN');y=x;power=0
        while y>=2:y/=2;power+=1
        while y<1:y*=2;power-=1
        def unit(v):
            z=(v-1)/(v+1);numerator=z;total=F(0)
            for j in range(n):
                total+=2*numerator/F(2*j+1);numerator*=z*z
            # series tail 2 sum_{k>=n} z^(2k+1)/(2k+1)
            tail=2*numerator/(F(2*n+1)*(1-z*z))
            return total,total+tail
        a=plus(unit(y),k_times(unit(F(2)),power));steps=power
    else:
        y=x
        while abs(y)>1:steps+=1;y/=2
        s=F(0);term_s=y
        c0=F(0);term_c=F(1)
        for j in range(n):
            s+=term_s;c0+=term_c
            term_s=-(term_s*y*y)/F((2*j+2)*(2*j+3))
            term_c=-(term_c*y*y)/F((2*j+1)*(2*j+2))
        # alternating remainder dominated by first omitted term for |y|<=1.
        sa=(s-abs(term_s),s+abs(term_s));ca=(c0-abs(term_c),c0+abs(term_c))
        for _ in range(steps):
            sn=times(k_times(sa,2),ca)
            cn=plus(square(ca),k_times(square(sa),-1))
            sa,ca=sn,cn
        a=sa if fn=='sin' else ca
    eq(c['reduction_steps'],steps,'REDUCTION_COUNT')
    eq(c['interval'],bounds(a),'INTERVAL_CLAIM_FORGED')
    check(a[1]>=a[0] and a[1]-a[0]<=eps,'ENCLOSURE_NOT_CERTIFIED')
    eq(c['status'],'CERTIFIED_ENCLOSURE','NUMERIC_EPISTEMIC_STATUS')

def group_check(t,c):
    els=t['elements'];n=len(els);idx={x:i for i,x in enumerate(els)}
    check(len(idx)==n and n<=10,'GROUP_SORT')
    tab=t['table'];check(len(tab)==n and all(len(row)==n for row in tab),'GROUP_TABLE')
    check(all(v in idx for row in tab for v in row),'GROUP_CLOSURE')
    prod=lambda i,j:idx[tab[i][j]]
    units=[u for u in range(n) if all(prod(u,x)==x==prod(x,u) for x in range(n))]
    check(len(units)==1,'GROUP_IDENTITY');e=units[0]
    check(all(any(prod(x,y)==e and prod(y,x)==e for y in range(n)) for x in range(n)),'GROUP_INVERSES')
    check(all(prod(prod(x,y),z)==prod(x,prod(y,z)) for x,y,z in product(range(n),repeat=3)),'GROUP_ASSOC')
    eq(c['identity'],els[e],'GROUP_IDENTITY_FORGED');eq(c['order'],n,'GROUP_ORDER')
    eq(c['scope'],'EXACT_FINITE_GROUP_TABLE','GROUP_SCOPE')
    if 'action' in t:
        points=t['action']['points'];act=t['action']['maps'];look={x:i for i,x in enumerate(points)}
        check(len(look)==len(points) and set(act)==set(els),'ACTION_SORT')
        perm={g:[look[p] for p in act[g]] for g in els}
        check(all(sorted(p)==list(range(len(points))) for p in perm.values()),'ACTION_PERM')
        check(all(perm[els[prod(g,h)]][i]==perm[els[g]][perm[els[h]][i]] for g,h in product(range(n),repeat=2) for i in range(len(points))),'ACTION_LAW')
        unseen=set(range(len(points)));orbits=[]
        while unseen:
            start=min(unseen);orbit={perm[g][start] for g in els};unseen-=orbit
            check(len(orbit)*sum(perm[g][start]==start for g in els)==n,'ORBIT_STAB')
            orbits.append([points[i] for i in sorted(orbit)])
        eq(c['orbits'],orbits,'ORBIT_CLAIM');eq(c['action_scope'],'EXACT_FINITE_GROUP_ACTION_ORBIT_STABILIZER','ACTION_SCOPE')

def lattice_check(t,c):
    els=t['elements'];n=len(els);ix={e:i for i,e in enumerate(els)}
    rel={(ix[x],ix[y]) for x,y in t['order']}
    check(len(ix)==n and n<=10,'POSORT')
    check(all((i,i) in rel for i in range(n)),'POREFL')
    check(all(not ((j,i) in rel) or i==j for i,j in rel),'POANTISYM')
    check(all((i,k) in rel for i,j in rel for jj,k in rel if j==jj),'POTRANS')
    joins=[];meets=[]
    for i in range(n):
        ju=[];me=[]
        for j in range(n):
            upp=[v for v in range(n) if (i,v) in rel and (j,v) in rel]
            low=[v for v in range(n) if (v,i) in rel and (v,j) in rel]
            mins=[v for v in upp if all((v,z) in rel for z in upp)]
            maxs=[v for v in low if all((z,v) in rel for z in low)]
            check(len(mins)==len(maxs)==1,'LATTICE_EXISTENCE')
            ju.append(els[mins[0]]);me.append(els[maxs[0]])
        joins.append(ju);meets.append(me)
    eq(c['join'],joins,'JOIN_WRONG');eq(c['meet'],meets,'MEET_WRONG')
    if 'map' in t:
        f=t['map'];check(set(f)==set(els) and set(f.values())<=set(els),'MAP_TOTAL')
        check(all((ix[f[els[i]]],ix[f[els[j]]]) in rel for i,j in rel),'MAP_MONOTONE')
        bottoms=[i for i in range(n) if all((i,j) in rel for j in range(n))]
        check(len(bottoms)==1,'BOTTOM')
        seq=[els[bottoms[0]]]
        for _ in range(n):
            nxt=f[seq[-1]]
            if nxt==seq[-1]:break
            seq.append(nxt)
        else:raise CheckError('FIXPOINT_BUDGET')
        eq(c['iteration'],seq,'FIXPOINT_CHAIN');eq(c['least_fixed_point'],seq[-1],'FIXPOINT_VALUE')

def metric_check(t,c):
    pts=t['points'];d=[[q(v) for v in row] for row in t['distance']];n=len(pts)
    check(1<=n<=12 and len(set(pts))==n and len(d)==n and all(len(row)==n for row in d),'METRIC_INPUT')
    check(all(d[i][j]>=0 and d[i][j]==d[j][i] and (d[i][j]==0)==(i==j) for i,j in product(range(n),repeat=2)),'METRIC_AXIOMS')
    check(all(d[i][j]<=d[i][k]+d[k][j] for i,j,k in product(range(n),repeat=3)),'METRIC_TRIANGLE')
    eq(c['diameter'],pair(max(v for row in d for v in row)),'DIAMETER')
    if 'map' in t:
        target=t['target'];n2=len(target['points']);dt=[[q(v) for v in row] for row in target['distance']]
        check(len(dt)==n2 and all(len(row)==n2 for row in dt),'TARGET_MATRIX')
        check(all(dt[i][j]>=0 and dt[i][j]==dt[j][i] and (dt[i][j]==0)==(i==j) for i,j in product(range(n2),repeat=2)),'TARGET_METRIC')
        check(all(dt[i][j]<=dt[i][k]+dt[k][j] for i,j,k in product(range(n2),repeat=3)),'TARGET_TRIANGLE')
        f=t['map'];L=q(t['lipschitz']);check(L>=0 and len(f)==n and all(0<=j<n2 for j in f),'LIPSCHITZ_ARGS')
        check(all(dt[f[i]][f[j]]<=L*d[i][j] for i,j in product(range(n),repeat=2)),'LIPSCHITZ_FALSE')
        eq(c['L'],pair(L),'LIPSCHITZ_L');eq(c['map'],f,'LIPSCHITZ_MAP')

def measure_check(t,c):
    w=list(map(q,t['weights']));v=list(map(q,t['values']));e=t['event'];n=len(w)
    check(1<=n<=20 and len(v)==n and all(x>=0 for x in w) and len(set(e))==len(e) and all(type(z) is int and 0<=z<n for z in e),'MEASURE_DOMAIN')
    eq(c['total_mass'],pair(sum(w,F(0))),'TOTAL_MASS')
    eq(c['event_mass'],pair(sum((w[j] for j in e),F(0))),'EVENT_MASS')
    eq(c['event_integral'],pair(sum((w[j]*v[j] for j in e),F(0))),'EVENT_INTEGRAL')
    if 'comparison' in t:
        z=list(map(q,t['comparison']));check(len(z)==n,'AE_LENGTH')
        bad=[i for i,(wi,vi,zi) in enumerate(zip(w,v,z)) if wi>0 and vi!=zi]
        eq(c['positive_mass_disagreement'],bad,'AE_WITNESS')
        eq(c['almost_everywhere_equal'],len(bad)==0,'AE_RESULT')

def probability_check(t,c):
    w=list(map(q,t['weights']));v=list(map(q,t['values']));n=len(w)
    check(1<=n<=20 and n==len(v) and all(a>=0 for a in w) and sum(w,F(0))==1,'PROB_MASS')
    a=t['event_a'];b=t['event_b'];threshold=q(t['threshold'])
    check(threshold>0 and all(len(set(e))==len(e) and all(type(i) is int and 0<=i<n for i in e) for e in (a,b)),'PROB_EVENTS')
    pa=sum((w[i] for i in a),F(0));pb=sum((w[i] for i in b),F(0));ab=sum((w[i] for i in set(a)&set(b)),F(0))
    mean=sum((w[i]*v[i] for i in range(n)),F(0));variance=sum((w[i]*(v[i]-mean)**2 for i in range(n)),F(0))
    actual=sum((w[i] for i in range(n) if abs(v[i]-mean)>=threshold),F(0))
    bound=min(F(1),variance/threshold**2)
    check(actual<=bound,'CHEBYSHEV_NOT_TRUE')
    expected={'P_A':pair(pa),'P_B':pair(pb),'P_intersection':pair(ab),'independent':ab==pa*pb,
       'expectation':pair(mean),'variance':pair(variance),'exact_tail_probability':pair(actual),
       'chebyshev_bound':pair(bound),'threshold':pair(threshold)}
    for key,val in expected.items():eq(c[key],val,'PROB_'+key)
    if pb:
        eq(c.get('P_A_given_B'),pair(ab/pb),'CONDITIONAL_FORGED')
        check('conditional_disposition' not in c,'CONDITIONAL_FALSE_NULL')
    else:
        eq(c.get('conditional_disposition'),'UNDEFINED_NULL_CONDITION','NULL_CONDITION_STATUS')
        check('P_A_given_B' not in c,'NULL_CONDITIONAL_FORGED')

def replay(cert):
    check(type(cert) is dict and set(cert)=={'schema','task','task_sha256','claim'},'CERT_FIELDS')
    eq(cert['schema'],CERT,'CERT_SCHEMA')
    t=cert['task'];c=cert['claim']
    eq(cert['task_sha256'],digest(t),'CERT_TASK_PIN')
    check(type(t) is dict and type(c) is dict and type(t.get('kind')) is str,'CERT_TYPED_TASK')
    kind=t['kind'];check(kind in ('complex','transcendental','geometric','binomial','lattice','group','metric','measure','probability','orbit_probability'),'CERT_KIND')
    required={
      'complex':{'kind','operation','a','b'},
      'transcendental':{'kind','function','x','terms','epsilon'},
      'geometric':{'kind','ratio','epsilon','max_terms'},
      'binomial':{'kind','m','n','k'},
      'lattice':{'kind','elements','order'},
      'group':{'kind','elements','table'},
      'metric':{'kind','points','distance'},
      'measure':{'kind','weights','values','event'},
      'probability':{'kind','weights','values','event_a','event_b','threshold'},
      'orbit_probability':{'kind','group','weights'}}
    optional={'lattice':{'map'},'group':{'action'},'metric':{'map','target','lipschitz'},'measure':{'comparison'}}
    check(required[kind]<=set(t)<=required[kind]|optional.get(kind,set()),'TASK_FIELD_LICENSE')
    if kind=='transcendental':
        check(type(t['terms']) is int and 2<=t['terms']<=36 and abs(q(t['x']))<=64 and q(t['epsilon'])>0,'NUMERIC_RESOURCE_LICENSE')
    if kind=='geometric':check(type(t['max_terms']) is int and 0<=t['max_terms']<=256,'SERIES_RESOURCE_LICENSE')
    check(c.get('status') in ('PROVEN','CERTIFIED_ENCLOSURE'),'CERT_STATUS')
    # Exhaustive claim key shape prevents fake claims riding alongside checked facts.
    scope={'complex':'EXACT_Q_I_COMPLEX','transcendental':'RATIONAL_ARGUMENT_RIGOROUS_INTERVAL',
           'geometric':'GEOMETRIC_SERIES_ABS_R_LT_1','binomial':'FINITE_BINOMIAL_COEFFICIENT_IDENTITY',
           'lattice':'FINITE_PARTIAL_ORDER_LATTICE','group':'EXACT_FINITE_GROUP_TABLE',
           'metric':'EXACT_FINITE_METRIC','measure':'FINITE_ATOMIC_MEASURE_INTEGRAL',
           'probability':'EXACT_FINITE_PROBABILITY_AND_CHEBYSHEV',
           'orbit_probability':'FINITE_GROUP_INVARIANT_PROBABILITY_ORBIT_STABILIZER'}
    eq(c.get('scope'),scope[kind],'CLAIM_SCOPE')
    if kind!='transcendental':eq(c['status'],'PROVEN','CERT_EPISTEMIC_STATUS')
    if kind=='transcendental':
        check(set(c)=={'status','function','interval','scope','taylor_terms','reduction_steps','epsilon'},'NUMERIC_FIELDS');numeric(t,c)
    elif kind=='complex':
        check(set(c)=={'status','operation','value','scope'},'COMPLEX_FIELDS')
        a,b=map(q,t['a']);z,w=map(q,t['b']);op=t['operation']
        if op=='add':v=(a+z,b+w)
        elif op=='sub':v=(a-z,b-w)
        elif op=='mul':v=(a*z-b*w,a*w+b*z)
        else:
            d=z*z+w*w;check(d>0,'COMPLEX_DIV_ZERO');v=((a*z+b*w)/d,(b*z-a*w)/d)
        eq(c['value'],[pair(v[0]),pair(v[1])],'COMPLEX_VALUE')
    elif kind=='geometric':
        check(set(c)=={'status','limit','terms','partial','tail_bound','epsilon','scope'},'GEOMETRIC_FIELDS')
        r=q(t['ratio']);e=q(t['epsilon']);n=c['terms'];budget=t['max_terms']
        check(abs(r)<1 and e>0 and type(n) is int and 0<=n<=budget,'GEOMETRIC_DOMAIN')
        lim=1/(1-r);partial=sum((r**i for i in range(n)),F(0))
        tail=abs(r)**n/abs(1-r)
        eq(c['limit'],pair(lim),'SERIES_LIMIT')
        eq(c['partial'],pair(partial),'SERIES_PARTIAL')
        eq(c['tail_bound'],pair(tail),'SERIES_TAIL')
        eq(c['epsilon'],pair(e),'SERIES_EPS')
        check(tail<=e,'SERIES_TAIL_FAILURE')
        if n>0:check(abs(r)**(n-1)/abs(1-r)>e,'SERIES_NOT_MINIMAL')
    elif kind=='binomial':
        check(set(c)=={'status','vandermonde','summands','scope'},'BINOMIAL_FIELDS')
        m,n,k=t['m'],t['n'],t['k'];check(all(type(v) is int and 0<=v<=50 for v in (m,n,k)),'BINOMIAL_SCOPE')
        a=[(comb(m,j) if j<=m else 0)*(comb(n,k-j) if 0<=k-j<=n else 0) for j in range(k+1)]
        eq(c['summands'],a,'VANDERMONDE_SUMMANDS');eq(c['vandermonde'],sum(a),'VANDERMONDE_CLAIM')
        eq(c['vandermonde'],comb(m+n,k) if k<=m+n else 0,'VANDERMONDE_IDENTITY')
    elif kind=='group':
        check(set(c)==({'status','identity','order','scope','orbits','action_scope'} if 'action' in t else {'status','identity','order','scope'}),'GROUP_FIELDS')
        group_check(t,c)
    elif kind=='lattice':
        check(set(c)==({'status','join','meet','scope','least_fixed_point','iteration'} if 'map' in t else {'status','join','meet','scope'}),'LATTICE_FIELDS')
        lattice_check(t,c)
    elif kind=='metric':
        check(set(c)==({'status','diameter','scope','L','map','map_scope'} if 'map' in t else {'status','diameter','scope'}),'METRIC_FIELDS')
        metric_check(t,c)
    elif kind=='measure':
        check(set(c)==({'status','event_mass','event_integral','total_mass','scope','almost_everywhere_equal','positive_mass_disagreement','ae_scope'} if 'comparison' in t else {'status','event_mass','event_integral','total_mass','scope'}),'MEASURE_FIELDS')
        measure_check(t,c)
    elif kind=='orbit_probability':
        check(set(c)=={'status','orbits','orbit_masses','scope','conditional_scope'},'ORBIT_PROB_FIELDS')
        g=t['group'];check(type(g) is dict and g.get('kind')=='group' and 'action' in g,'ORBIT_PROB_GROUP')
        check(set(g)=={'kind','elements','table','action'},'ORBIT_PROB_GROUP_FIELDS')
        # An independent group checker validates the group operation and action;
        # orbit data are reconstructed, not copied from the producer.
        check(len(g['action']['points'])<=12,'ORBIT_PROB_SIZE')
        gc={'identity':g['elements'][0],'order':len(g['elements']),'scope':'EXACT_FINITE_GROUP_TABLE',
            'orbits':c['orbits'],'action_scope':'EXACT_FINITE_GROUP_ACTION_ORBIT_STABILIZER'}
        # Find the identity directly to avoid a fixed-name assumption.
        els=g['elements'];table=g['table'];u=[x for i,x in enumerate(els) if all(table[i][j]==els[j]==table[j][i] for j in range(len(els)))]
        check(len(u)==1,'ORBIT_PROB_GROUP_IDENTITY');gc['identity']=u[0]
        group_check(g,gc)
        points=g['action']['points'];w=list(map(q,t['weights']))
        check(len(w)==len(points) and all(x>=0 for x in w) and sum(w,F(0))==1,'ORBIT_PROB_MASS')
        lookup={x:i for i,x in enumerate(points)}
        check(all(w[i]==w[lookup[z]] for mapping in g['action']['maps'].values() for i,z in enumerate(mapping)),'ORBIT_PROB_INVARIANCE')
        eq(c['orbit_masses'],[pair(sum((w[lookup[z]] for z in orbit),F(0))) for orbit in c['orbits']],'ORBIT_PROB_MASS_CLAIM')
        eq(c['conditional_scope'],'EXACT_Q_PROBABILITY_WITH_MEASURE_PRESERVING_ACTION','ORBIT_PROB_SCOPE')
    elif kind=='probability':
        check(set(c)==({'status','P_A','P_B','P_intersection','independent','expectation','variance','chebyshev_bound','exact_tail_probability','threshold','scope'}|({'P_A_given_B'} if sum((q(t['weights'][i]) for i in t['event_b']),F(0))>0 else {'conditional_disposition'})),'PROB_FIELDS')
        probability_check(t,c)
    return {'schema':'MATH_ENGINE_E12_E14_REPLAY_V1','disposition':'INDEPENDENT_EXACT_REPLAY_VERIFIED','certified_kind':kind,
            'certified_status':c['status'],'independent_replay':True,'new_axioms':0}
