"""G8: proof-carrying breadth over six genuinely different mathematical domains.

Typed, declarative certificate admission; proof-producing interval expression
planner; no imported unchecked operator names, float reasoning, or new axioms.
Proofs and source certificates are independently replayed in broad_replay.py.
"""
from __future__ import annotations
from copy import deepcopy
from fractions import Fraction
from math import factorial, comb
import hashlib,json
from .core import envelope,ident,unit,add_units
from .family_capabilities import verify_certificate

SCHEMA='MATH_ENGINE_G8_BROAD_TASK_V1'
RESULT='MATH_ENGINE_G8_BROAD_RESULT_V1'
SOURCE='MATH_ENGINE_G8_BROAD_SOURCE_V1'
FAMILIES={
 'poly':'EXACT_ALGEBRA',
 'matrix':'EXACT_LINEAR_ALGEBRA',
 'graph':'FINITE_GRAPH_THEORY',
 'binomial':'FINITE_COMBINATORICS',
 'lp':'CERTIFIED_OPTIMIZATION',
 'sqrt':'RIGOROUS_NUMERICAL_ANALYSIS',
 'exp':'RIGOROUS_NUMERICAL_ANALYSIS',
}
class BroadError(ValueError): pass
class BroadResource(BroadError): pass

def need(ok,code):
    if not ok:raise BroadError(code)
def canonical(x):return json.dumps(x,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)
def digest(x):return hashlib.sha256(canonical(x).encode()).hexdigest()
def rat(x):
    need(type(x) is str and 1<=len(x)<=100,'G8_NONCANONICAL_RATIONAL')
    try:f=Fraction(x)
    except (ValueError,ZeroDivisionError,TypeError) as e:raise BroadError('G8_BAD_RATIONAL') from e
    need(str(f)==x and f.numerator.bit_length()<=512 and f.denominator.bit_length()<=512,'G8_NONCANONICAL_OR_BIG_RATIONAL')
    return f
def qstr(q):
    if q.numerator.bit_length()>1024 or q.denominator.bit_length()>1024:raise BroadResource('G8_RATIONAL_GROWTH_BUDGET')
    return str(q)
def shape(d,keys,code='G8_SOURCE_SHAPE'):
    need(type(d) is dict and set(d)==set(keys),code)
def poly_eval(coeffs,x):
    p=Fraction(0)
    for a in reversed(coeffs):p=p*x+a
    return p
def poly_mul(a,b):
    z=[Fraction(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]+=x*y
    return z

def source_result(source,kernels,family_catalog):
    shape(source,('schema','id','kind','data','unit'))
    need(source['schema']==SOURCE,'G8_SOURCE_VERSION')
    ident(source['id']);kind=source['kind'];need(kind in FAMILIES,'G8_UNKNOWN_FAMILY')
    u=unit(source['unit']);d=source['data'];need(type(d) is dict,'G8_DATA_OBJECT')
    # Sources representing pure dimensionless formal scalars cannot receive
    # arbitrary physical units by metadata alone. Graph edge weights alone
    # carry one consistent explicitly declared common distance unit.
    need(kind=='graph' or not u,'G8_UNLICENSED_SOURCE_UNITS')
    value=None;lo=None;hi=None;verified={}
    if kind=='poly':
        shape(d,('factors','expanded','point','value'))
        factors=d['factors'];need(type(factors) is list and 1<=len(factors)<=4,'G8_POLY_FACTORS')
        expanded=[rat(v) for v in d['expanded']]
        need(1<=len(expanded)<=22,'G8_POLY_EXPANDED_BUDGET')
        product=[Fraction(1)]
        for raw in factors:
            need(type(raw) is list and 1<=len(raw)<=8,'G8_POLY_DEGREE')
            product=poly_mul(product,[rat(v) for v in raw])
        need(product==expanded,'G8_FALSE_POLYNOMIAL_IDENTITY')
        x=rat(d['point']);value=poly_eval(expanded,x)
        need(value==rat(d['value']),'G8_FALSE_POLYNOMIAL_VALUE')
        verified={'identity_coefficient_count':len(expanded),'evaluation_point':d['point']}
    elif kind=='matrix':
        shape(d,('A','b','x','det','index'))
        raw=d['A'];need(type(raw) is list and 1<=len(raw)<=4,'G8_MATRIX_DIMENSION')
        n=len(raw);need(all(type(row) is list and len(row)==n for row in raw),'G8_NOT_SQUARE')
        a=[[rat(v) for v in row] for row in raw]
        b=[rat(v) for v in d['b']];x=[rat(v) for v in d['x']]
        need(len(b)==n and len(x)==n,'G8_MATRIX_SOLUTION_DIM')
        # Fraction-safe Gaussian elimination determines nonsingularity.
        m=[row[:] for row in a];det=Fraction(1)
        for i in range(n):
            pivot=next((j for j in range(i,n) if m[j][i]),None)
            need(pivot is not None,'G8_SINGULAR_MATRIX')
            if pivot!=i:m[i],m[pivot]=m[pivot],m[i];det=-det
            p=m[i][i];det*=p
            for j in range(i+1,n):
                f=m[j][i]/p
                for k in range(i,n):m[j][k]-=f*m[i][k]
        need(det==rat(d['det']),'G8_WRONG_DETERMINANT')
        need(all(sum((a[i][j]*x[j] for j in range(n)),Fraction(0))==b[i] for i in range(n)),'G8_FALSE_LINEAR_SYSTEM_SOLUTION')
        j=d['index'];need(type(j) is int and 0<=j<n,'G8_BAD_COMPONENT')
        value=x[j];verified={'dimension':n,'nonsingular':True,'exact_system_verified':True}
    elif kind=='graph':
        shape(d,('nodes','edges','start','finish','path','potentials','distance'))
        nodes=d['nodes'];need(type(nodes) is list and 2<=len(nodes)<=12,'G8_GRAPH_NODES')
        need(all(type(n) is str and n==ident(n) for n in nodes) and len(set(nodes))==len(nodes),'G8_GRAPH_IDS')
        s=d['start'];t=d['finish'];need(s in nodes and t in nodes and s!=t,'G8_GRAPH_ENDPOINTS')
        rawedges=d['edges'];need(type(rawedges) is list and 1<=len(rawedges)<=55,'G8_GRAPH_EDGE_BUDGET')
        edges={}
        for e in rawedges:
            shape(e,('u','v','w'),'G8_EDGE_SHAPE');need(e['u'] in nodes and e['v'] in nodes,'G8_GRAPH_EDGE_NODE')
            w=rat(e['w']);need(w>=0 and (e['u'],e['v']) not in edges,'G8_NEGATIVE_OR_DUPLICATE_EDGE')
            edges[e['u'],e['v']]=w
        potentials=d['potentials'];need(type(potentials) is dict and set(potentials)==set(nodes),'G8_DUAL_POTENTIAL_COVERAGE')
        p={v:rat(potentials[v]) for v in nodes};need(p[s]==0,'G8_DUAL_ANCHOR')
        need(all(p[v]<=p[u]+w for (u,v),w in edges.items()),'G8_FALSE_SHORTEST_PATH_DUAL')
        path=d['path'];need(type(path) is list and len(path)>=2 and len(path)<=13 and path[0]==s and path[-1]==t,'G8_GRAPH_PATH')
        need(len(set(path))==len(path),'G8_GRAPH_PATH_REPEATS')
        need(all((u,v) in edges for u,v in zip(path,path[1:])),'G8_MISSING_PATH_EDGE')
        length=sum((edges[u,v] for u,v in zip(path,path[1:])),Fraction(0))
        value=rat(d['distance']);need(length==value and p[t]==value,'G8_FALSE_SHORTEST_PATH')
        verified={'primal_path_edges':len(path)-1,'dual_constraints':len(edges),'nonnegative_weights':True}
    elif kind=='binomial':
        shape(d,('n','k','value'))
        n=d['n'];k=d['k'];need(type(n) is int and type(k) is int and 0<=k<=n<=40,'G8_BINOMIAL_RANGE')
        row=[1]
        for _ in range(n):row=[1]+[row[i]+row[i+1] for i in range(len(row)-1)]+[1]
        value=Fraction(row[k]);need(value==rat(d['value']),'G8_FALSE_BINOMIAL_COEFFICIENT')
        verified={'pascal_rows_checked':n+1,'finite_combinatorics':True}
    elif kind=='lp':
        shape(d,('capability_id','instance','slack'))
        cid=d['capability_id'];need(type(cid) is str and cid in family_catalog['entries'],'G8_MISSING_PARENT_CAPABILITY')
        entry=family_catalog['entries'][cid];qualified=verify_certificate(entry['certificate'],kernels)
        need(qualified==entry['verified_summary'] and qualified['families']==['EXACT_LINEAR_OPTIMIZATION'],'G8_NOT_PINNED_LP_LICENSE')
        cert=entry['certificate'];f=cert['goal'];need('forall' in f,'G8_LP_REQUIRES_CERTIFIED_FORALL')
        x=rat(d['instance']);body=kernels.calc.substituted(f['forall']['body'],f['forall']['var'],{'rat':str(x)})
        if 'imp' in body:
            premise,conclusion=body['imp']
            def ground_true(formula):
                if 'and' in formula:return all(ground_true(y) for y in formula['and'])
                if 'le' in formula:
                    a,b=formula['le'];return kernels.calc.exact_value(a)<=kernels.calc.exact_value(b)
                if 'eq' in formula:
                    a,b=formula['eq'];return kernels.calc.exact_value(a)==kernels.calc.exact_value(b)
                raise BroadError('G8_LP_UNSUPPORTED_GUARD')
            need(ground_true(premise),'G8_LP_GUARD_NOT_DISCHARGED')
        else:conclusion=body
        need('le' in conclusion,'G8_LP_NOT_INEQUALITY')
        a,b=conclusion['le'];value=kernels.calc.exact_value(b)-kernels.calc.exact_value(a)
        need(value>=0 and value==rat(d['slack']),'G8_LP_SLACK_INVALID')
        verified={'parent_kernel_replayed':True,'CE_source_sha256':qualified['certificate_sha256'],'side_condition_checked':True}
    elif kind=='sqrt':
        shape(d,('q','lower','upper'))
        q=rat(d['q']);lo=rat(d['lower']);hi=rat(d['upper'])
        need(q>=0 and 0<=lo<=hi and lo*lo<=q<=hi*hi,'G8_SQRT_ENCLOSURE_INVALID')
        verified={'analytic_lemma':'sqrt monotone on Q_nonnegative; squared endpoint comparisons exact'}
    elif kind=='exp':
        shape(d,('x','order','lower','upper'))
        x=rat(d['x']);n=d['order'];need(type(n) is int and 2<=n<=20 and abs(x)<=Fraction(1,2),'G8_EXP_DOMAIN')
        partial=sum((x**k/factorial(k) for k in range(n+1)),Fraction(0))
        rem=2*abs(x)**(n+1)/factorial(n+1)
        lo=rat(d['lower']);hi=rat(d['upper'])
        need(lo<=partial-rem and hi>=partial+rem,'G8_EXP_REMAINDER_BOUND_INVALID')
        verified={'analytic_lemma':'Taylor Lagrange remainder <= e^|x| |x|^(n+1)/(n+1)! < 2 |x|^(n+1)/(n+1)! on |x|<=1/2',
                  'order':n,'remainder_upper':qstr(rem)}
    if value is not None:lo=hi=value
    need(lo is not None and hi is not None,'G8_MISSING_RESULT')
    qstr(lo);qstr(hi)
    return {'id':source['id'],'family':FAMILIES[kind],'kind':kind,'unit':u,
            'lower':qstr(lo),'upper':qstr(hi),'source_sha256':digest(source),
            'source_proof':verified,'claim_semantics':'EXACT_VALUE' if lo==hi else 'CERTIFIED_REAL_ENCLOSURE'}

def join_unit(a,b,subtract=False):
    return add_units(a,{k:(-v if subtract else v) for k,v in b.items()})

def interval_op(op,args):
    if op in ('add','sub'):
        a,b=args;need(a['unit']==b['unit'],'G8_UNIT_ADDITION_MISMATCH')
        l1,h1=rat(a['lower']),rat(a['upper']);l2,h2=rat(b['lower']),rat(b['upper'])
        return (l1+l2,h1+h2,a['unit']) if op=='add' else (l1-h2,h1-l2,a['unit'])
    if op=='mul':
        a,b=args;aa=(rat(a['lower']),rat(a['upper']));bb=(rat(b['lower']),rat(b['upper']))
        nums=[v*w for v in aa for w in bb]
        return min(nums),max(nums),join_unit(a['unit'],b['unit'])
    if op=='div':
        a,b=args;aa=(rat(a['lower']),rat(a['upper']));bb=(rat(b['lower']),rat(b['upper']))
        need(not (bb[0]<=0<=bb[1]),'G8_DIVISION_INTERVAL_CROSSES_ZERO')
        nums=[v/w for v in aa for w in bb]
        return min(nums),max(nums),join_unit(a['unit'],b['unit'],subtract=True)
    raise BroadError('G8_UNKNOWN_COMPOSITION_OPERATOR')

def execute(task,kernels,family_catalog):
    shape(task,('schema','task_id','sources','expression','budget','minimum_distinct_families'),'G8_TASK_SHAPE')
    need(task['schema']==SCHEMA,'G8_TASK_VERSION');ident(task['task_id'])
    envelope(task,max_nodes=25000,max_depth=60)
    need(len(canonical(task).encode())<=250000,'G8_TASK_PAYLOAD')
    budget=task['budget'];shape(budget,('max_steps','max_depth'),'G8_BUDGET_SHAPE')
    need(type(budget['max_steps']) is int and 1<=budget['max_steps']<=128 and
         type(budget['max_depth']) is int and 1<=budget['max_depth']<=24,'G8_BUDGET')
    sources=task['sources'];need(type(sources) is list and 1<=len(sources)<=24,'G8_SOURCE_COUNT')
    source_index={}
    for item in sources:
        src=source_result(item,kernels,family_catalog)
        need(src['id'] not in source_index,'G8_DUPLICATE_SOURCE')
        source_index[src['id']]=src
    steps=[];used=set()
    def rec(expr,depth):
        if depth>budget['max_depth']:raise BroadResource('G8_DEPTH_EXHAUSTED')
        if len(steps)>=budget['max_steps']:raise BroadResource('G8_STEP_BUDGET')
        if type(expr) is not dict:raise BroadError('G8_EXPRESSION_SHAPE')
        if set(expr)=={'ref'}:
            k=expr['ref'];need(type(k) is str and k in source_index,'G8_UNKNOWN_EXPRESSION_SOURCE')
            src=source_index[k];used.add(k);recval={z:deepcopy(src[z]) for z in ('unit','lower','upper')}
            step={'id':'P'+str(len(steps)),'rule':'SOURCE','deps':[], 'expr':deepcopy(expr),'result':recval}
        else:
            shape(expr,('op','args'),'G8_EXPRESSION_SHAPE')
            op=expr['op'];need(op in ('add','sub','mul','div') and type(expr['args']) is list and len(expr['args'])==2,'G8_OPERATOR_ARITY')
            child=[rec(item,depth+1) for item in expr['args']]
            lo,hi,u=interval_op(op,[steps[i]['result'] for i in child]);recval={'lower':qstr(lo),'upper':qstr(hi),'unit':u}
            step={'id':'P'+str(len(steps)),'rule':op.upper(),'deps':['P'+str(i) for i in child], 'expr':deepcopy(expr),'result':recval}
        index=len(steps);steps.append(step)
        return index
    root=rec(task['expression'],0)
    active_families=sorted({source_index[x]['family'] for x in used})
    minimum=task['minimum_distinct_families']
    need(type(minimum) is int and 1<=minimum<=6,'G8_FAMILY_MINIMUM')
    if len(active_families)<minimum:
        return {'schema':RESULT,'disposition':'INSUFFICIENT_ACTUAL_CROSS_DOMAIN_SUPPORT',
                'no_mathematical_conclusion':True,'families':active_families,'required':minimum}
    proof={'schema':'MATH_ENGINE_G8_PROOF_V1','sources':deepcopy(sources),'steps':steps,'goal_step':'P'+str(root),
           'task_id':task['task_id'],'budget':deepcopy(budget),'required_families':minimum}
    from .broad_replay import replay
    receipt=replay(proof,kernels,family_catalog)
    need(receipt['verified'] is True and receipt['actual_families']==active_families,'G8_REPLAY_FAILED')
    final=steps[root]['result']
    return {'schema':RESULT,'disposition':'CERTIFIED_EXACT' if final['lower']==final['upper'] else 'CERTIFIED_INTERVAL',
            'result':final,'actual_mathematical_families':active_families,'actual_source_ids':sorted(used),
            'proof_sha256':digest(proof),'proof':proof,'replay_receipt':receipt,
            'no_unqualified_numeric_result':True,'no_world_truth_claim':True,
            'provenance':'SOURCE_PINNED_FORMAL_MATHEMATICAL_CERTIFICATES'}
