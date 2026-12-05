"""Independent structural and mathematical G8 proof replay.

No trust in a submitted proof's results, families, support edges or claimed
intervals. Each source is qualified again, with second computational oracles
for poly/matrix/graph/binomial and exact analytic inequality checks for
sqrt/exp. Recomputes every rule and confirms final actual dependency graph.
"""
from __future__ import annotations
from fractions import Fraction
from math import comb, factorial
from copy import deepcopy
import heapq
from .core import envelope
from .broad_math import (BroadError,BroadResource,canonical,digest,rat,qstr,need,source_result,FAMILIES)

PROOF='MATH_ENGINE_G8_PROOF_V1'

def cofactor_det(a):
    if len(a)==1:return a[0][0]
    out=Fraction(0)
    for j,x in enumerate(a[0]):
        reduced=[row[:j]+row[j+1:] for row in a[1:]]
        out+=(-1 if j%2 else 1)*x*cofactor_det(reduced)
    return out

def oracle(source,first,kernels,family_catalog):
    k=source['kind'];d=source['data'];lo=rat(first['lower']);hi=rat(first['upper'])
    if k=='matrix':
        a=[[rat(v) for v in row] for row in d['A']];x=[rat(v) for v in d['x']]
        b=[rat(v) for v in d['b']]
        need(cofactor_det(a)==rat(d['det'])!=0,'G8_INDEPENDENT_DETERMINANT_MISMATCH')
        for i in range(len(b)):
            need(sum((a[i][j]*x[j] for j in range(len(b))),Fraction(0))==b[i],
                 'G8_INDEPENDENT_MATRIX_EQ_FAILED')
        need(lo==hi==x[d['index']],'G8_MATRIX_RESULT_MISMATCH')
    elif k=='graph':
        # Independent Dijkstra oracle, separate from the dual-potential+path
        # optimality proof in the first checker.
        nodes=d['nodes'];adj={n:[] for n in nodes}
        for e in d['edges']:adj[e['u']].append((e['v'],rat(e['w'])))
        dist={d['start']:Fraction(0)};todo=[(Fraction(0),d['start'])]
        while todo:
            cost,u=heapq.heappop(todo)
            if cost!=dist[u]:continue
            for v,w in adj[u]:
                t=cost+w
                if v not in dist or t<dist[v]:dist[v]=t;heapq.heappush(todo,(t,v))
        need(d['finish'] in dist and dist[d['finish']]==lo==hi,'G8_INDEPENDENT_GRAPH_SHORTEST_FAILED')
    elif k=='binomial':
        need(lo==hi==Fraction(comb(d['n'],d['k'])),'G8_INDEPENDENT_BINOMIAL_FAILED')
    elif k=='poly':
        x=rat(d['point']);p=Fraction(1)
        for a in d['factors']:
            p*=sum((rat(y)*x**i for i,y in enumerate(a)),Fraction(0))
        need(lo==hi==p,'G8_INDEPENDENT_POLY_EVALUATION_FAILED')
    elif k=='sqrt':
        q=rat(d['q']);need(q>=0 and 0<=lo<=hi and lo**2<=q<=hi**2,
                            'G8_INDEPENDENT_SQRT_PROOF_FAILED')
    elif k=='exp':
        x=rat(d['x']);n=d['order'];need(abs(x)<=Fraction(1,2),'G8_EXP_UNPROVED_DOMAIN')
        # Independent rational recurrence for Taylor terms; tail upper follows
        # Lagrange bound exp(|x|)<2 for |x|<=1/2 by exponential geometric majorant.
        term=Fraction(1);s=term
        for i in range(1,n+1):term*=x/Fraction(i);s+=term
        err=2*abs(x)**(n+1)/factorial(n+1)
        need(lo<=s-err and hi>=s+err,'G8_INDEPENDENT_EXP_BOUND_FAILED')
    elif k=='lp':
        # First verifier reruns the source-pinned CE proof. Revalidate exact
        # postcondition through original CE evaluator and source identification.
        cap=family_catalog['entries'][d['capability_id']]
        from .family_capabilities import verify_certificate
        summary=verify_certificate(cap['certificate'],kernels)
        need(summary==cap['verified_summary'] and summary['families']==['EXACT_LINEAR_OPTIMIZATION'],
             'G8_INDEPENDENT_OPTIMIZATION_PIN')
        need(lo==hi==rat(d['slack']) and lo>=0,'G8_INDEPENDENT_LP_SLACK')
    else:raise BroadError('G8_UNKNOWN_ORACLE')
    return True

def recompute(op,a,b):
    l1,h1=rat(a['lower']),rat(a['upper']);l2,h2=rat(b['lower']),rat(b['upper'])
    if op in ('ADD','SUB'):
        need(a['unit']==b['unit'],'G8_REPLAY_UNITS_ADD')
        return {'unit':a['unit'],'lower':qstr(l1+(l2 if op=='ADD' else -h2)),
                'upper':qstr(h1+(h2 if op=='ADD' else -l2))}
    from .core import add_units
    if op=='MUL':
        vals=(l1*l2,l1*h2,h1*l2,h1*h2)
        return {'unit':add_units(a['unit'],b['unit']),
                'lower':qstr(min(vals)),'upper':qstr(max(vals))}
    if op=='DIV':
        need(not (l2<=0<=h2),'G8_REPLAY_DIV_ZERO')
        vals=(l1/l2,l1/h2,h1/l2,h1/h2)
        return {'unit':add_units(a['unit'],{k:-v for k,v in b['unit'].items()}),
                'lower':qstr(min(vals)),'upper':qstr(max(vals))}
    raise BroadError('G8_REPLAY_UNKNOWN_RULE')

def replay(proof,kernels,family_catalog):
    need(type(proof) is dict and set(proof)=={'schema','sources','steps','goal_step','task_id','budget','required_families'},'G8_PROOF_SHAPE')
    need(proof['schema']==PROOF,'G8_PROOF_VERSION')
    envelope(proof,max_nodes=26000,max_depth=70)
    need(len(canonical(proof).encode())<=400000,'G8_PROOF_SIZE')
    src={}
    for item in proof['sources']:
        qualification=source_result(item,kernels,family_catalog)
        oracle(item,qualification,kernels,family_catalog)
        need(item['id'] not in src,'G8_REPLAY_DUP_SOURCE')
        src[item['id']]=qualification
    steps=proof['steps'];budget=proof['budget']
    need(type(steps) is list and 1<=len(steps)<=budget['max_steps'],'G8_REPLAY_STEPS')
    known={};used={};depths={}
    for i,step in enumerate(steps):
        need(type(step) is dict and set(step)=={'id','rule','deps','expr','result'},'G8_STEP_SHAPE')
        sid='P'+str(i);need(step['id']==sid,'G8_STEP_ORDER')
        kind=step['rule'];deps=step['deps'];expr=step['expr']
        if kind=='SOURCE':
            need(type(expr) is dict and set(expr)=={'ref'} and deps==[],'G8_SOURCE_RULE_CONTRACT')
            source_id=expr['ref'];need(source_id in src,'G8_SOURCE_REF')
            out={k:src[source_id][k] for k in ('lower','upper','unit')}
            used[sid]={source_id};depths[sid]=1
        else:
            need(kind in ('ADD','SUB','MUL','DIV'),'G8_RULE_UNKNOWN')
            need(type(expr) is dict and set(expr)=={'op','args'} and expr['op'].upper()==kind and
                 type(expr['args']) is list and len(expr['args'])==2,'G8_RULE_EXPRESSION')
            need(type(deps) is list and len(deps)==2 and all(v in known for v in deps),'G8_BAD_RULE_DEPS')
            need(expr['args']==[steps[int(q[1:])]['expr'] for q in deps],'G8_EXPRESSION_DEPENDENCIES')
            out=recompute(kind,known[deps[0]],known[deps[1]])
            used[sid]=used[deps[0]]|used[deps[1]]
            depths[sid]=1+max(depths[deps[0]],depths[deps[1]])
        need(out==step['result'],'G8_PROOF_FALSE_STEP:'+sid)
        need(depths[sid]<=budget['max_depth']+1,'G8_PROOF_DEPTH')
        known[sid]=out
    need(proof['goal_step']==steps[-1]['id'],'G8_PROOF_ROOT_NOT_LAST')
    # No disconnected/fake steps may be counted toward source support.
    reachable=set()
    def walk(sid):
        if sid in reachable:return
        reachable.add(sid)
        for dep in steps[int(sid[1:])]['deps']:walk(dep)
    walk(proof['goal_step'])
    need(reachable==set(known),'G8_UNUSED_PROOF_NODES')
    names=sorted({src[s]['family'] for s in used[proof['goal_step']]})
    need(len(names)>=proof['required_families'],'G8_REPLAY_NOT_ENOUGH_FAMILIES')
    root=known[proof['goal_step']]
    # Distinct parent-Logic proof demonstrates a formal consequence of this
    # *exact content-bound verified mathematical judgement*. It DOES NOT
    # assert that LC understands arbitrary real arithmetic or interval laws.
    from .planner import NativeProofSearch
    atom='G8_CERT_'+digest({'proof':proof,'result':root})[:56]
    fact=['pred',atom,[]]
    goal=['and',fact,['imp',fact,fact]]
    search=NativeProofSearch({'mathematical_certificate':fact},64,10)
    try:conclusion=search.prove(goal)
    except (ValueError,RuntimeError) as e:raise BroadError('G8_LOGIC_PLAN_INCOMPLETE:'+str(e)) from e
    logic_claim={'logic':'INTUITIONISTIC_FIRST_ORDER',
        'signature':{'sorts':['Object'],'constants':{},'functions':{},'predicates':{atom:[]}},
        'context':'G8_VERIFIED_MATH_RESULT_CONTENT_BOUND_ATOM',
        'premises':{'mathematical_certificate':fact}, 'steps':search.steps,
        'goal':goal,'conclusion_id':conclusion}
    logic_receipt=kernels.logic_kernel.verify(logic_claim)
    need(logic_receipt.get('status')=='CERTIFIED_DERIVATION' and
         set(logic_receipt.get('root_premises_used',[]))=={'mathematical_certificate'},
         'G8_ORIGINAL_LOGIC_KERNEL_REJECTED')
    return {'schema':'MATH_ENGINE_G8_PROOF_REPLAY_V1','verified':True,
            'actual_families':names,'actual_sources':sorted(used[proof['goal_step']]),
            'checked_steps':len(steps),'replayed_source_certificates':len(src),
            'exact_result':root['lower']==root['upper'], 'result':deepcopy(root),
            'proof_sha256':digest(proof),'no_unsupported_axioms':True,
            'original_logic_kernel_replayed':True,
            'logical_steps_checked':logic_receipt['steps_checked'],
            'logical_proof_sha256':logic_receipt['proof_hash'],
            'logical_interpretation':'INTUITIONISTIC_CONSEQUENCE_OF_CONTENT_BOUND_VERIFIED_RESULT_NOT_REAL_ARITHMETIC_AXIOM',
            'semantic_scope':'EXACT_Q_AND_FORMALLY_PROVED_REAL_INTERVAL_ENCLOSURES'}
