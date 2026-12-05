"""INDEPENDENT UCEC Stage 03 mathematical proof verifier.
Uses Python stdlib exact rational operations only; NEVER imports ucec_stage03,
its proof-authoring dispatch, or its fixture generation. Every claim is rebuilt
from the certificate's pinned original input and declared semantics.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import product,combinations
from math import comb
import json,hashlib,copy,sys,pathlib
Q=Fraction

def require(cond,code):
    if not cond:raise ValueError('INDEPENDENT_VERIFY_'+code)

def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def hashobj(x):return hashlib.sha256(canon(x).encode()).hexdigest()
def rat(x):
    require(type(x) not in (bool,float,complex),'EXACT_NUMBER');return Q(x)
def dot(a,b):return sum((rat(x)*rat(y) for x,y in zip(a,b)),Q(0))

def norm_polynomial(c):
    require(isinstance(c,list) and 0<len(c)<=25,'POLY_DOMAIN')
    cc=[rat(x) for x in c]
    while len(cc)>1 and cc[-1]==0:cc.pop()
    return cc

def add_poly(a,b):
    a=norm_polynomial(a);b=norm_polynomial(b)
    return norm_polynomial([str((a[k] if k<len(a) else 0)+(b[k] if k<len(b) else 0)) for k in range(max(len(a),len(b)))])
def mul_poly(a,b):
    a=norm_polynomial(a);b=norm_polynomial(b);p=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):p[i+j]+=x*y
    return norm_polynomial([str(z) for z in p])
def eval_poly(p,x):
    x=rat(x);return sum((v*x**i for i,v in enumerate(p)),Q(0))
def divided(a,b):
    a=norm_polynomial(a);b=norm_polynomial(b);require(any(b),'DIVIDED_BY_ZERO')
    if len(a)<len(b):return [Q(0)],a
    quot=[Q(0)]*(len(a)-len(b)+1)
    for shift in range(len(a)-len(b),-1,-1):
        scalar=a[len(b)-1+shift]/b[-1];quot[shift]=scalar
        for j,v in enumerate(b):a[shift+j]-=scalar*v
    return norm_polynomial([str(z) for z in quot]),norm_polynomial([str(z) for z in a])
def sturm(poly):
    f=norm_polynomial(poly);require(len(f)>1,'STURM_CONSTANT')
    g=[Q(i)*f[i] for i in range(1,len(f))]
    x,y=f,g
    while any(y):
        _,r=divided(x,y);x,y=y,r
    gcd=[a/x[-1] for a in x]
    sf,rem=divided(f,gcd);require(not any(rem),'BAD_GCD')
    terms=[sf,[Q(i)*sf[i] for i in range(1,len(sf))]]
    while any(terms[-1]):
        _,r=divided(terms[-2],terms[-1]);
        if not any(r):break
        terms.append([-z for z in r])
    return terms

def vars_at(seq,x):
    a=[eval_poly(q,x) for q in seq];signs=[1 if t>0 else -1 for t in a if t]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def enclosure(poly,lo,hi):
    lower=upper=Q(0);lo=rat(lo);hi=rat(hi)
    require(lo<=hi,'INTERVAL_ORDER')
    for a in norm_polynomial(poly)[::-1]:
        v=[lower*lo,lower*hi,upper*lo,upper*hi];lower,upper=min(v)+a,max(v)+a
    return lower,upper

def det(m):
    if not m:return Q(1)
    if len(m)==1:return m[0][0]
    return sum(((-1)**i*m[0][i]*det([z[:i]+z[i+1:] for z in m[1:]]) for i in range(len(m))),Q(0))


# CE_STATE_MACHINE: CE.UCEC.STAGE03_INDEPENDENT_PROOF_DAG_REPLAY
def independent_graph(d):
    w=d['world_ids'];h=d['admissible_worlds'];ctx=d['context'];
    require(len(set(w))==len(w) and len(set(h))==len(h) and set(h)<=set(w) and bool(h),'GRAPH_WORLDS')
    claims={x['id']:set(x['true_worlds']) for x in d['atomic_claims']};require(len(claims)==len(d['atomic_claims']),'GRAPH_CLAIM_DUP')
    require(all(x<=set(w) for x in claims.values()),'GRAPH_TRUTH_SET')
    require(0<len(d['steps'])<=128,'GRAPH_RESOURCE')
    explicit='goal_step' in d
    if explicit:
        # Independent recursive DFS checks every edge and detects cycles.
        # It imports neither the shared IR nor the native author's planner.
        records={row['id']:row for row in d['steps']}
        require(len(records)==len(d['steps']),'GRAPH_STEP_DUP')
        goal=d['goal_step'];require(type(goal) is str and goal in records,'GRAPH_GOAL')
        require(ctx['source_epoch']==d['source_epoch'],'GRAPH_EPOCH')
        dependencies={}
        visiting=set();visited=set()
        def visit(k):
            if k in visiting:raise ValueError('INDEPENDENT_VERIFY_GRAPH_CYCLE')
            if k in visited:return
            if k not in records:raise ValueError('INDEPENDENT_VERIFY_GRAPH_UNKNOWN_STEP')
            visiting.add(k)
            deps=records[k]['depends_on']
            require(type(deps) is list and len(deps)==len(set(deps)),'GRAPH_DEPENDENCY_LIST')
            for p in deps:visit(p)
            visiting.remove(k);visited.add(k);dependencies[k]=set(deps)
        for k in sorted(records):visit(k)
        # Deterministic dependency-first order by a separately implemented
        # exhaustive ready-set scan, not the native heap planner.
        finished=set();ids=[]
        while len(finished)<len(records):
            candidates=sorted(k for k in records if k not in finished and dependencies[k]<=finished)
            require(bool(candidates),'GRAPH_CYCLE')
            nxt=candidates[0];finished.add(nxt);ids.append(nxt)
        ordered=[records[k] for k in ids]
    else:
        ordered=d['steps'];goal=d['steps'][-1]['id'];ids=[]
    previous={}
    for x in ordered:
        k=x['id'];deps=x['depends_on'];claim=x['claim'];rule=x['rule'];require(k not in previous and len(set(deps))==len(deps) and set(deps)<=set(previous),'GRAPH_TOPOLOGY')
        require(claim in claims,'GRAPH_NO_CLAIM')
        if rule=='EXACT_PREMISE':require(not deps and claim in ctx['licensed_premises'] and set(h)<=claims[claim],'GRAPH_PREMISE')
        elif rule=='FINITE_ENTAIL':require(not deps and set(h)<=claims[claim],'GRAPH_ENTAILMENT')
        elif rule=='REUSE_IDENTICAL':require(len(deps)==1 and previous[deps[0]]==claim and ctx['source_epoch']==d['source_epoch'],'GRAPH_REUSE')
        elif rule=='AND_INTRO':require(len(deps)==2 and claims[claim]==claims[previous[deps[0]]]&claims[previous[deps[1]]],'GRAPH_AND_INTRO')
        elif rule=='AND_ELIM':require(len(deps)==1 and claims[previous[deps[0]]]<=claims[claim],'GRAPH_AND_ELIM')
        else:raise ValueError('GRAPH_UNSUPPORTED_RULE')
        require(set(h)<=claims[claim],'GRAPH_FALSE_CONCLUSION')
        previous[k]=claim
        if not explicit:ids.append(k)
    result={'kind':'FINITE_PROOF_DAG','topological_ids':ids,'final_claim':previous[goal],
            'source_epoch':ctx['source_epoch'],
            'rule_registry':['EXACT_PREMISE','FINITE_ENTAIL','REUSE_IDENTICAL','AND_INTRO','AND_ELIM'],
            'semantic_soundness':'EACH_STEP_CHECKED_OVER_SUPPLIED_ADMISSIBLE_CLASS'}
    if explicit:
        # Independently rebuild the structural hash payload instead of using
        # IR's implementation. It is a *structural* fingerprint, not a proof.
        node_list=[{'id':k,'sort':'Prop','unit':{}} for k in sorted(records)]
        edge_list=sorted([{'owner':k,'target':dep,'role':'PREMISE'}
                          for k,row in records.items() for dep in row['depends_on']],
                         key=lambda e:(e['owner'],e['target'],e['role']))
        model_digest=hashobj({'world_ids':d['world_ids'],
                              'admissible_worlds':d['admissible_worlds'],
                              'atomic_claims':d['atomic_claims']})
        payload={'schema':'CE_TYPED_STRUCTURAL_PROOF_DAG_V1','nodes':node_list,
                 'edges':edge_list,'dependencies':{k:sorted(dependencies[k]) for k in sorted(records)},
                 'context':{'scope':'UCEC_STAGE03_FINITE_PROOF_DAG',
                            'source_epoch':d['source_epoch'],'model_digest':model_digest},
                 'source_truth_verified':False,
                 'cross_domain_translation_licensed':False,'inference_soundness_checked':False}
        structure=hashobj(payload)
        obligation={'schema':'CE_FINITE_PROOF_OBLIGATION_V1',
                    'structure':structure,'goal_step':goal,'context':ctx,
                    'steps':sorted(d['steps'],key=lambda row:row['id'])}
        result.update({'selected_goal_step':goal,
                       'structural_dependency_fingerprint':structure,
                       'proof_obligation_fingerprint':hashobj(obligation)})
    return result

# CE_STATE_MACHINE: CE.UCEC.STAGE03_PROOF_REPLAY_DISPATCH
def check_math(mode,data):
    if mode=='PROOF_DAG':return independent_graph(data)
    if mode in ('SAT_WITNESS','UNSAT_EXHAUSTIVE'):
        names,cs=data['variables'],data['clauses']
        require(len(names)<=12 and len(set(names))==len(names),'SAT_VARS')
        require(all(isinstance(cl,list) and all(type(t) is int and t!=0 and abs(t)<=len(names) for t in cl) for cl in cs),'SAT_CLAUSES')
        nmodel=[]
        for w in product((False,True),repeat=len(names)):
            if all(any(w[abs(z)-1]==(z>0) for z in cl) for cl in cs):nmodel.append(list(w))
        if mode=='SAT_WITNESS':return {'kind':mode,'status':'SAT' if nmodel else 'UNSAT','witness':nmodel[0] if nmodel else None,'model_count':len(nmodel),'complete':True}
        require(not nmodel,'FAKE_UNSAT')
        return {'kind':mode,'status':'UNSAT','checked_assignments':2**len(names),'exhaustion_order':'BINARY_LEX_FALSE_FIRST'}
    if mode in ('LP_SHARP_MAX','FARKAS_EMPTY'):
        A=data['A'];b=data['b'];c=data.get('c',[]);n=len(A[0]);l=data['multipliers']
        require(len(A)==len(b)==len(l) and all(len(row)==n for row in A),'LP_DIMENSIONS')
        require(all(rat(x)>=0 for x in l),'LP_NEGATIVE_MULTIPLIERS')
        if mode=='LP_SHARP_MAX':
            x=data['point'];require(len(x)==len(c)==n,'LP_DIM')
            require(all(dot(row,x)<=rat(rhs) for row,rhs in zip(A,b)),'LP_PRIMAL_NOT_FEASIBLE')
            require(all(dot([row[j] for row in A],l)==rat(c[j]) for j in range(n)),'LP_DUAL_BAD')
            value=dot(c,x);upper=dot(b,l);require(value==upper,'LP_NOT_SHARP')
            return {'kind':mode,'point':x,'multipliers':l,'primal_value':str(value),'dual_value':str(upper),'orientation':'A_x_le_b'}
        require(all(dot([row[j] for row in A],l)==0 for j in range(n)),'FARKAS_LEFT')
        rhs=dot(b,l);require(rhs<0,'FARKAS_RHS')
        return {'kind':mode,'multipliers':l,'weighted_rhs':str(rhs)}
    if mode=='INTEGER_MIN_EXHAUSTIVE':
        n=data['n'];require(type(n) is int and 0<n<=12,'INTEGER_CAP')
        A=data['A'];b=data['b'];c=data['c'];require(len(c)==n and len(A)==len(b) and all(len(x)==n for x in A),'INTEGER_INPUTS')
        cand=[]
        for bits in product((0,1),repeat=n):
            if all(dot(row,bits)>=rat(bound) for row,bound in zip(A,b)):cand.append((dot(c,bits),list(bits)))
        require(bool(cand),'NO_INTEGER_FEASIBLE')
        cand.sort(key=lambda x:(x[0],x[1]));score,point=cand[0]
        return {'kind':mode,'optimum':str(score),'point':point,'examined_assignments':2**n,'feasible_count':len(cand),'complete':True}
    if mode=='RATIONAL_IDENTITY':
        x=data['mode'];require(x in ('IDENTITY','RATIONAL_FUNCTION_IDENTITY'),'IDENTITY_MODE')
        if x=='IDENTITY':require(norm_polynomial(data['lhs'])==norm_polynomial(data['rhs']),'POLYNOMIAL_NOT_IDENTICAL');guards=[]
        else:
            l=mul_poly(data['left_num'],data['right_den']);r=mul_poly(data['right_num'],data['left_den']);require(l==r,'RATIONAL_IDENTITY_FALSE')
            guards=[]
            for denominator in (data['left_den'],data['right_den']):
                lo,hi=enclosure(denominator,*data['domain']);require(lo>0 or hi<0,'DENOMINATOR_UNGUARDED')
                guards.append([str(lo),str(hi)])
        return {'kind':'RATIONAL_IDENTITY','mode':x,'identity':True,'pole_guards':guards}
    if mode=='STURM_ISOLATION':
        p=norm_polynomial(data['polynomial']);seq=sturm(p);intervals=data['intervals'];previous=None;counts=[];variations=[]
        require(0<len(intervals)<=32,'ISOLATION_LIMIT')
        for lo,hi in intervals:
            x,y=rat(lo),rat(hi);require(x<y and (previous is None or previous<x),'ISOLATION_OVERLAP');previous=y
            require(all(eval_poly(z,x)!=0 and eval_poly(z,y)!=0 for z in seq),'ISOLATION_ROOT_ENDPOINT')
            v1,v2=vars_at(seq,x),vars_at(seq,y);require(v1-v2==1,'ISOLATION_COUNT')
            variations.append([v1,v2]);counts.append(1)
        if 'bound' in data:
            bound=rat(data['bound']);require(bound>1+max((abs(x)/abs(p[-1]) for x in p[:-1]),default=Q(0)),'BAD_CAUCHY')
            require(all(-bound<rat(lo)<rat(hi)<bound for lo,hi in intervals),'ISOLATION_BOUND_SCOPE')
            require(vars_at(seq,-bound)-vars_at(seq,bound)==len(intervals),'NOT_ALL_REAL_ROOTS')
        bounds=[]
        if 'bound' in data:
            B=rat(data['bound']);bounds=[(-B,rat(intervals[0][0]))]+[(rat(intervals[i][1]),rat(intervals[i+1][0])) for i in range(len(intervals)-1)]+[(rat(intervals[-1][1]),B)]
        else:bounds=[(rat(intervals[i][1]),rat(intervals[i+1][0])) for i in range(len(intervals)-1)]
        # Independent Sturm-count check is required for sign-cell authority.
        # A nonzero midpoint is not sufficient: roots may occur elsewhere.
        sign_cells=[];unresolved=[]
        for l,h in bounds:
            require(l<h,'INVALID_SIGN_CELL')
            remaining=vars_at(seq,l)-vars_at(seq,h)
            require(remaining>=0,'NEGATIVE_GAP_ROOT_COUNT')
            if remaining:
                require('bound' not in data,'BOUND_ROOT_COUNT_CONTRADICTION')
                unresolved.append({'interval':[str(l),str(h)],'root_count':remaining})
            else:
                mid=(l+h)/2;v=eval_poly(p,mid)
                require(v!=0,'ZERO_SIGN_ON_ROOT_FREE_GAP')
                sign_cells.append({'interval':[str(l),str(h)],'sample':str(mid),'sign':1 if v>0 else -1})
        result={'kind':mode,'polynomial':data['polynomial'],'intervals':intervals,'root_counts':counts,'all_roots_in_bound':'bound' in data,'variations_at_endpoints':variations,'sign_cells':sign_cells}
        if unresolved:result['unresolved_root_gaps']=unresolved
        return result
    if mode=='PSD_GRAM_SOS':
        G=[[rat(x) for x in row] for row in data['gram']];n=len(G);require(0<n<=4 and all(len(x)==n for x in G),'GRAM_ARITY')
        require(all(G[i][j]==G[j][i] for i in range(n) for j in range(n)),'GRAM_NOT_SYMMETRIC')
        minors=[]
        for k in range(1,n+1):
            for idx in combinations(range(n),k):
                value=det([[G[i][j] for j in idx] for i in idx]);require(value>=0,'GRAM_NONPSD');minors.append(str(value))
        coeff=[Q(0)]*(2*n-1)
        for i in range(n):
            for j in range(n):coeff[i+j]+=G[i][j]
        require(norm_polynomial(data['polynomial'])==norm_polynomial([str(x) for x in coeff]),'GRAM_POLYNOMIAL_IDENTITY')
        return {'kind':mode,'principal_minors':minors,'polynomial':data['polynomial'],'identity':True}
    if mode=='FINITE_CLOSED_COVER':
        l,h=map(rat,data['domain']);require(l<h,'COVER_DOMAIN')
        intervals=sorted((rat(a),rat(b)) for a,b in data['intervals']);require(bool(intervals),'COVER_EMPTY')
        cur=l
        for a,b in intervals:
            require(a<=b,'COVER_BAD_INTERVAL')
            if b<cur:continue
            require(a<=cur,'COVER_GAP');cur=max(cur,b)
        require(cur>=h,'COVER_TAIL')
        return {'kind':mode,'complete':True,'domain':data['domain'],'intervals':data['intervals']}
    if mode=='FINITE_BELLMAN_MIN':
        states={x['id']:x for x in data['states']};require(len(states)==len(data['states'])<=32,'BELLMAN_STATES')
        cache={};active=set();actions={};best={}
        def value(s):
            require(s in states and s not in active,'BELLMAN_CYCLE_OR_UNKNOWN')
            if s in cache:return cache[s]
            active.add(s);rec=states[s]
            if rec.get('terminal',False):v=rat(rec['value']);actions[s]={};best[s]=None;require(rec.get('actions',[])==[],'TERMINAL_BRANCH')
            else:
                rows={}
                for a in rec['actions']:
                    require(a['id'] not in rows,'BELLMAN_DUP_ACTION')
                    br=a['branches'];require(bool(br),'BELLMAN_NO_BRANCHES')
                    require(all(rat(x['probability'])>=0 for x in br) and sum((rat(x['probability']) for x in br),Q(0))==1,'BELLMAN_PROBS')
                    # Zero-weight edges carry no value dependency. All successors are
                    # still checked for existence by the final link audit.
                    rows[a['id']]=rat(a['cost'])+sum((rat(x['probability'])*value(x['next'])
                                                    for x in br if rat(x['probability'])>0),Q(0))
                require(bool(rows),'BELLMAN_NO_ACTIONS');v=min(rows.values());actions[s]={k:str(x) for k,x in rows.items()};best[s]=[a for a,x in rows.items() if x==v]
            cache[s]=v;active.remove(s);return v
        for s in states:value(s)
        require(all(x['next'] in states for rec in states.values() for a in rec.get('actions',[]) for x in a['branches']),'BELLMAN_LINK')
        return {'kind':mode,'value_by_state':{k:str(cache[k]) for k in states},'optimal_actions':best,'action_values':actions}
    if mode in ('FIXED_N_COVERAGE','ANYTIME_VILLE'):
        require(data['mode']==('FIXED_N' if mode=='FIXED_N_COVERAGE' else 'ANYTIME_MARTINGALE'),'STAT_MODE')
        if mode=='FIXED_N_COVERAGE':
            n=data['n'];p=rat(data['p']);alpha=rat(data['alpha']);ks=data['bad_counts']
            require(type(n) is int and 0<=n<=12 and 0<=p<=1 and 0<=alpha<=1,'SAMPLE_DOMAIN')
            require(len(set(ks))==len(ks) and all(type(k) is int and 0<=k<=n for k in ks),'SAMPLE_BAD_EVENT')
            risk=sum((Q(comb(n,k))*p**k*(1-p)**(n-k) for k in ks),Q(0));require(risk<=alpha,'SAMPLE_COVERAGE_FAIL')
            return {'kind':mode,'risk':str(risk),'confidence_lower_bound':str(1-risk),'not_anytime':True}
        # Distinct independent verifier: DFS with cycle stack, rather than
        # the author IR's dependency-first topological schedule.
        records={}
        for node in data['nodes']:
            key=node['id'];require(key not in records,'DUP_MARTINGALE_NODE')
            require(rat(node['value'])>=0,'MARTINGALE_NEGATIVE')
            records[key]=node
        verified={};active=set()
        def check_value(key):
            require(key in records,'MARTINGALE_UNKNOWN_REFERENCE')
            require(key not in active,'MARTINGALE_EFFECTIVE_CYCLE')
            if key in verified:return verified[key]
            active.add(key)
            node=records[key];children=node['children']
            if children:
                require(all(rat(x['probability'])>=0 for x in children) and
                        sum((rat(x['probability']) for x in children),Q(0))==1,'MARTINGALE_BAD_PROBS')
                require(all(x['next'] in records for x in children),'MARTINGALE_UNKNOWN_REFERENCE')
                expect=sum((rat(x['probability'])*check_value(x['next'])
                            for x in children if rat(x['probability'])>0),Q(0))
                require(expect<=rat(node['value']),'MARTINGALE_SUPER_FAIL')
            active.remove(key)
            verified[key]=rat(node['value'])
            return verified[key]
        for key in records:check_value(key)
        threshold=rat(data['threshold'])
        require(data['levels'] and threshold>=1 and verified[data['levels'][-1]]==1,'MARTINGALE_ROOT')
        return {'kind':mode,'threshold':str(threshold),'maximal_crossing_risk_bound':str(1/threshold),'filtration':'DECLARED_FINITE_TREE','not_fixed_n_substitution':True}
    if mode=='SHARED_MODEL_CONTRAST':
        rows=data['models'];require(0<len(rows)<=512,'CONTRAST_CAP')
        marg=[]
        for row in rows:
            w=row['weights'];a=row['A'];b=row['B'];require(len(w)==len(a)==len(b)>0,'CONTRAST_ARITY')
            require(all(rat(x)>=0 for x in w) and sum((rat(x) for x in w),Q(0))==1,'CONTRAST_WEIGHTS')
            marg.append((dot(w,a),dot(w,b)))
        contrasts=[b-a for a,b in marg];lower=min(contrasts);upper=max(contrasts)
        outer=[min(y for x,y in marg)-max(x for x,y in marg),max(y for x,y in marg)-min(x for x,y in marg)]
        return {'kind':mode,'sharp_lower':str(lower),'sharp_upper':str(upper),'attaining_lower':contrasts.index(lower),
                'attaining_upper':contrasts.index(upper),'marginal_outer':[str(x) for x in outer],
                'marginal_outer_is_sharp':outer==[lower,upper],'physical_truth_verified':False}
    if mode=='INCOMPLETE':
        require(data['status'] in ('UNSUPPORTED_CLASS','RESOURCE_LIMIT') and not data['asserted_unsat'],'INCOMPLETE_NOT_UNSAT')
        return {'kind':'UNSUPPORTED_NOT_FALSE','status':data['status'],'no_unsat_claim':True}
    if mode=='TYPED_COMPOSE':
        certs=data['certificates'];require(2<=len(certs)<=16,'COMPOSITION_SIZE')
        require(len({z['node'] for z in certs})==len(certs),'COMPOSITION_DUP')
        require(all(c['context']['source_epoch']==data['source_epoch'] for c in certs),'COMPOSITION_SOURCE_EPOCH')
        rows=[]
        for sub in certs:
            replay(sub)
            require(sub['dialect'] not in ('TYPED_COMPOSE','REUSE_PINNED','PROOF_DAG','INCOMPLETE'),'COMPOSITION_RULE_SCOPE')
            rows.append({'node':sub['node'],'dialect':sub['dialect'],'source_epoch':sub['context']['source_epoch'],
            'authority':sub['context']['authority'],'scope':sub['context']['scope'],
            'input_binding':sub['input_binding'],'proof_digest':sub['proof_digest']})
        return {'kind':'SCOPED_TYPED_CONJUNCTION','source_epoch':data['source_epoch'],
                'verified_ingredients':rows,'unlicensed_cross_domain_translation':False,
                'does_not_claim_physical_truth':True,'conclusion':'CONJUNCTION_OF_SEPARATELY_SCOPED_CERTIFIED_JUDGMENTS'}
    if mode=='REUSE_PINNED':
        old,new=data['old'],data['new']
        require(old['dialect']==new['dialect'] and canon(old['inputs'])==canon(new['inputs']) and canon(old['context'])==canon(new['context']),'REUSE_NOT_EQUIVALENT')
        replay(old);replay(new)
        return {'kind':'PINNED_EQUIVALENCE','old_proof_digest':old['proof_digest'],'reused_only_under_identical_context':True}
    raise ValueError('UNSUPPORTED_PROOF_DIALECT')

def replay(cert):
    require(type(cert) is dict and set(cert)=={'schema','node','dialect','context','inputs','proof','input_binding','proof_digest','real_world_truth_certified'},'PROOF_SHAPE')
    require(cert['schema']=='UCEC_STAGE03_PROOF_V1' and cert['real_world_truth_certified'] is False,'PROOF_SCOPE')
    ctx=cert['context'];require(set(ctx)=={'model','premises','source_epoch','source_version','authority','scope'},'CTX_SHAPE')
    need_stat=cert['dialect'] in ('FIXED_N_COVERAGE','ANYTIME_VILLE')
    require((ctx['authority']=='CONDITIONAL_STATISTICAL')==need_stat and ctx['authority'] in ('CONDITIONAL_STATISTICAL','FINITE_EXHAUSTIVE','EXACT_FORMAL'),'AUTHORITY_MISMATCH')
    if cert['dialect']=='PROOF_DAG':
        require(ctx['source_epoch']==cert['inputs']['context']['source_epoch']==cert['inputs']['source_epoch'],'GRAPH_SOURCE_EPOCH_BINDING')
    expected_hash=hashobj({'context':ctx,'inputs':cert['inputs'],'dialect':cert['dialect']})
    require(expected_hash==cert['input_binding'],'INPUT_BINDING')
    expected=check_math(cert['dialect'],cert['inputs'])
    require(canon(expected)==canon(cert['proof']),'MATHEMATICAL_PROOF_MISMATCH')
    require(hashobj(expected)==cert['proof_digest'],'PROOF_HASH')
    return {'node':cert['node'],'dialect':cert['dialect'],'verified':True}

def replay_all(path):
    data=json.load(open(path));require(data['schema']=='UCEC_STAGE03_CERTIFICATES_V1','FILE_SCHEMA')
    result=[replay(x) for x in data['cases']]
    require(len(result)>=16 and len({x['node'] for x in result})==16,'ALL_GATES_NOT_COVERED')
    return result

if __name__=='__main__':
    f=sys.argv[1] if len(sys.argv)>1 else 'CERTIFICATES.json'
    checks=replay_all(f)
    print(json.dumps({'independent_verifier':'PASS','certificate_cases':len(checks),'gates':len(set(x['node'] for x in checks)),
    'dialects':sorted(set(x['dialect'] for x in checks))},indent=2))
