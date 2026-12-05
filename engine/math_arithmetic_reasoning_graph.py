"""QA04/06/07: general typed proof graph with induction-authority leaves.

Independent proof-checker reconstructs every leaf and inference; producer
searches only finite positive closure. Sound rules: AND_INTRO, AND_ELIM, MP,
OR_ELIM (finite full disjunction case split). No implicit axioms or coercions.
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path

from math_goal_ir import compile_goal, digest, canonical
from math_arithmetic_semantics import replay_semantics
from math_memory_guard import require_ram
from math_quantified_induction import proof_source, replay_proof
from math_cross_theory_conjunction import closed_formula

REQUEST='MATH_ENGINE_QA04B_REASONING_GRAPH_REQUEST_V1'
CERT='MATH_ENGINE_QA04B_REASONING_GRAPH_CERT_V1'
REPLAY='MATH_ENGINE_QA04B_REASONING_GRAPH_REPLAY_V1'
RESULT='MATH_ENGINE_QA04B_REASONING_GRAPH_RESULT_V1'


def need(value,error):
    if not value:raise ValueError(error)


def exact(item,fields,error):
    need(type(item) is dict and set(item)==set(fields),error)


def _formula(source):
    c=compile_goal(source);replay_semantics(source,c)
    need(not source['definitions'] and not source['parameters'] and
         not c['semantics']['parameters'], 'REASONING_GRAPH_REQUIRES_CLOSED_FORMULAS')
    need(not any(source['signature'][k] for k in ('functions','constants','predicates')),
         'REASONING_GRAPH_UNINTERPRETED_SOURCE_OPEN')
    need(all(v in ('integer','natural','positive_integer','rational')
             for v in source['signature']['sorts'].values()),
         'REASONING_GRAPH_UNINTERPRETED_SORT')
    return closed_formula(source),source['signature']['sorts']


def _sorts_into(merged, extra):
    for label,kind in extra.items():
        need(label not in merged or merged[label]==kind,
             'REASONING_GRAPH_SORT_NAME_CONFLICT')
        merged[label]=kind


def leaf(proof,engine):
    source=proof_source(proof)
    f,sorts=_formula(source)
    replay=replay_proof(proof,engine)
    need(replay.get('mathematical_disposition')=='PROVED',
         'REASONING_GRAPH_UNPROVED_OR_REVOKED_SOURCE')
    return f,sorts


def _children(step):
    kind=step['rule']
    if kind=='LEAF':return ()
    if kind=='AND_ELIM':return (step['parent'],)
    if kind=='AND_INTRO':return tuple(step['parents'])
    if kind=='MP':return (step['antecedent'],step['implication'])
    if kind=='OR_ELIM':return (step['disjunction'],*step['branches'])
    raise ValueError('REASONING_GRAPH_UNKNOWN_RULE')


def _check_steps(steps,engine):
    need(type(steps) is list and steps,'REASONING_GRAPH_EMPTY_STEPS')
    formulas=[];parents=[];sorts={}
    for i,step in enumerate(steps):
        require_ram();need(type(step) is dict,'REASONING_GRAPH_STEP_OBJECT')
        rule=step.get('rule')
        if rule=='LEAF':
            exact(step,{'rule','proof'},'REASONING_GRAPH_LEAF_FIELDS')
            formula,new_sorts=leaf(step['proof'],engine)
            _sorts_into(sorts,new_sorts)
        elif rule=='AND_ELIM':
            exact(step,{'rule','parent','index'},'REASONING_GRAPH_ELIM_FIELDS')
            p,k=step['parent'],step['index']
            need(type(p) is int and 0<=p<i and type(k) is int,
                 'REASONING_GRAPH_BAD_ELIM_REFERENCE')
            f=formulas[p]
            need(f.get('op')=='and' and type(f.get('args')) is list and 0<=k<len(f['args']),
                 'REASONING_GRAPH_BAD_ELIM_PROJECTION')
            formula=f['args'][k]
        elif rule=='AND_INTRO':
            exact(step,{'rule','parents'},'REASONING_GRAPH_INTRO_FIELDS')
            p=step['parents']
            need(type(p) is list and len(p)>=2 and
                 all(type(k) is int and 0<=k<i for k in p),
                 'REASONING_GRAPH_BAD_INTRO_REFERENCE')
            formula={'op':'and','args':[formulas[k] for k in p]}
        elif rule=='MP':
            exact(step,{'rule','antecedent','implication'},'REASONING_GRAPH_MP_FIELDS')
            a,p=step['antecedent'],step['implication']
            need(type(a) is int and 0<=a<i and type(p) is int and 0<=p<i,
                 'REASONING_GRAPH_BAD_MP_REFERENCE')
            imp=formulas[p]
            need(imp.get('op')=='implies' and len(imp.get('args',[]))==2 and
                 imp['args'][0]==formulas[a], 'REASONING_GRAPH_MP_UNPROVED_ANTECEDENT')
            formula=imp['args'][1]
        elif rule=='OR_ELIM':
            exact(step,{'rule','disjunction','branches'},'REASONING_GRAPH_CASE_FIELDS')
            d,bs=step['disjunction'],step['branches']
            need(type(d) is int and 0<=d<i and type(bs) is list and
                 all(type(k) is int and 0<=k<i for k in bs),
                 'REASONING_GRAPH_BAD_CASE_REFERENCE')
            disj=formulas[d]
            need(disj.get('op')=='or' and type(disj.get('args')) is list and
                 len(disj['args'])>=2 and len(disj['args'])==len(bs),
                 'REASONING_GRAPH_INCOMPLETE_CASE_COVERAGE')
            consequences=[]
            for case,proofid in zip(disj['args'],bs):
                imp=formulas[proofid]
                need(imp.get('op')=='implies' and type(imp.get('args')) is list and
                     len(imp['args'])==2 and imp['args'][0]==case,
                     'REASONING_GRAPH_CASE_ANTECEDENT_NOT_MATCHED')
                consequences.append(imp['args'][1])
            need(all(c==consequences[0] for c in consequences),
                 'REASONING_GRAPH_CASE_CONSEQUENTS_DISAGREE')
            formula=consequences[0]
        else:
            raise ValueError('REASONING_GRAPH_UNKNOWN_RULE')
        formulas.append(formula)
        parents.append(_children(step))
    return formulas,parents,sorts


def verify(cert,engine):
    exact(cert,{'schema','target','steps','root','checker_sha256','claim'},
          'REASONING_GRAPH_CERT_FIELDS')
    need(cert['schema']==CERT and cert['claim']=='PROVED', 'REASONING_GRAPH_SCHEMA')
    need(cert['checker_sha256']==sha256(Path(__file__).read_bytes()).hexdigest(),
         'REASONING_GRAPH_SOURCE_STALE')
    goal,goal_sorts=_formula(cert['target'])
    formulas,parents,sorts=_check_steps(cert['steps'],engine)
    _sorts_into(sorts,goal_sorts)
    need(type(cert['root']) is int and cert['root']==len(formulas)-1,
         'REASONING_GRAPH_ROOT_MUST_BE_FINAL')
    need(formulas[cert['root']]==goal,'REASONING_GRAPH_EXACT_TARGET_MISMATCH')
    visited=set();pending=[cert['root']]
    while pending:
        require_ram();i=pending.pop()
        if i in visited:continue
        visited.add(i);pending.extend(parents[i])
    need(len(visited)==len(formulas), 'REASONING_GRAPH_UNUSED_PROOF_NODE')
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'target_sha256':digest(cert['target']),'checked_nodes':len(formulas),
            'all_leaves_currently_replayed':True,
            'full_finite_case_coverage_reconstructed':True,
            'exact_types_and_premises_preserved':True,'external_lean_verified':False}


def _prune(steps,root):
    reached=set();pending=[root]
    while pending:
        i=pending.pop()
        if i in reached:continue
        reached.add(i);pending.extend(_children(steps[i]))
    order=sorted(reached);remap={x:i for i,x in enumerate(order)}
    out=[]
    for old in order:
        t=dict(steps[old])
        if t['rule']=='AND_ELIM':t['parent']=remap[t['parent']]
        if t['rule']=='AND_INTRO':t['parents']=[remap[x] for x in t['parents']]
        if t['rule']=='MP':
            t['antecedent']=remap[t['antecedent']];t['implication']=remap[t['implication']]
        if t['rule']=='OR_ELIM':
            t['disjunction']=remap[t['disjunction']]
            t['branches']=[remap[x] for x in t['branches']]
        out.append(t)
    return out,remap[root]


def prove(request,engine):
    exact(request,{'schema','target','proofs'},'REASONING_GRAPH_REQUEST_FIELDS')
    need(request['schema']==REQUEST and type(request['proofs']) is list,
         'REASONING_GRAPH_REQUEST_SCHEMA')
    goal,sorts=_formula(request['target'])
    steps=[];formulas=[];known={}
    def append(f,step):
        key=canonical(f)
        if key in known:return False
        known[key]=len(formulas);formulas.append(f);steps.append(step)
        return True
    for item in request['proofs']:
        f,s=leaf(item,engine);_sorts_into(sorts,s)
        append(f,{'rule':'LEAF','proof':item})
    key=canonical(goal)
    while key not in known:
        require_ram();changed=False
        for i,f in enumerate(tuple(formulas)):
            if f.get('op')=='and':
                for j,part in enumerate(f['args']):
                    changed|=append(part,{'rule':'AND_ELIM','parent':i,'index':j})
        needed=[goal]+[f['args'][0] for f in formulas if f.get('op')=='implies']
        for f in needed:
            if f.get('op')=='and' and all(canonical(p) in known for p in f['args']):
                ids=[known[canonical(p)] for p in f['args']]
                changed|=append(f,{'rule':'AND_INTRO','parents':ids})
        for i,f in enumerate(tuple(formulas)):
            if f.get('op')=='implies' and canonical(f['args'][0]) in known:
                changed|=append(f['args'][1],{'rule':'MP',
                    'antecedent':known[canonical(f['args'][0])],'implication':i})
        for i,f in enumerate(tuple(formulas)):
            if f.get('op')!='or' or len(f.get('args',[]))<2:continue
            options=[]
            for case in f['args']:
                options.append([(j,g['args'][1]) for j,g in enumerate(formulas)
                     if g.get('op')=='implies' and type(g.get('args')) is list and
                     len(g['args'])==2 and g['args'][0]==case])
            if not options or any(not o for o in options):continue
            for j,result in options[0]:
                branches=[j]
                for other in options[1:]:
                    matching=next((k for k,c in other if c==result),None)
                    if matching is None:break
                    branches.append(matching)
                if len(branches)==len(options):
                    changed|=append(result,{'rule':'OR_ELIM','disjunction':i,
                                             'branches':branches})
        if not changed:break
    if key not in known:
        return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                'exact_root_sha256':digest(request['target']),
                'open_obligations':[{'goal':goal,
                     'reason':'CERTIFIED_FINITE_BASIS_DOES_NOT_DISCHARGE_GOAL'}],
                'not_a_counterexample':True}
    pruned,root=_prune(steps,known[key])
    cert={'schema':CERT,'target':request['target'],'steps':pruned,'root':root,
          'checker_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
          'claim':'PROVED'}
    replay=verify(cert,engine)
    return {'schema':RESULT,'mathematical_disposition':'PROVED',
            'certificate':cert,'replay':replay,'foreground_requested':True}
