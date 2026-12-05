"""G3: bounded native mixed-domain goal planner.

Externally typed input only. The planner constructs *new* parent-native proof
certificates; it never treats formulas, rules or learned templates as axioms.
It searches a documented finite fragment (ground rational comparisons plus
nullary intuitionistic propositional logic). Every solution is replayed by the
unaltered LC/CE parent proof checkers through the G2 composite verifier.
"""
from __future__ import annotations
from copy import deepcopy
import itertools
from .composition import SCHEMA, replay_dag, math_atom, digest, CompositionError, CompositionIncomplete
from .core import CipherError, ident, envelope, import_logic, import_calculation, to_calculation, Cipher
from .support import actual_support

TASK_SCHEMA='MATH_ENGINE_TYPED_TASK_G3_V1'
SUPPORTED={'pred','top','bot','and','or','imp','fact'}
MAX_FACTS=12
MAX_EXTERNALS=12

class TaskError(ValueError): pass
class PlanIncomplete(RuntimeError): pass
class ResourceIncomplete(PlanIncomplete): pass

def check(condition,reason):
    if not condition:raise TaskError(reason)

def claim_ce(context,steps):
    check(bool(steps),'EMPTY_CE_PROOF')
    final=steps[-1]
    out={'schema':'CE_TYPED_DERIVATION_V1','context':deepcopy(context),'evidence':{},'steps':deepcopy(steps),
      'goal_step':final['id'],'goal':deepcopy(final['formula']),
      'open_assumptions':deepcopy(final['open_assumptions']),
      'source_truth_authenticated':False,'physical_truth_certified':False,
      'status':'DERIVED_CONDITIONAL' if final['open_assumptions'] else 'DERIVED_FORMAL'}
    out['source_and_rules_binding']=digest({'context':out['context'],'evidence':{},'steps':out['steps'],'goal_step':out['goal_step']})
    return out

def ce_step(name,rule,formula,deps=(),parameters=None,opens=()):
    return {'id':name,'rule':rule,'deps':list(deps),'formula':deepcopy(formula),
            'open_assumptions':list(opens),'parameters':deepcopy(parameters or {})}

def ce_context(predicates=None,hypotheses=None):
    return {'source_epoch':'MATH_ENGINE_G3','source_version':'1','variables':{},'functions':{},
            'predicates':deepcopy(predicates or {}),'hypotheses':deepcopy(hypotheses or {})}

def ce_arithmetic(formula):
    context=ce_context()
    return claim_ce(context,[ce_step('q0','ARITH',formula,parameters={'formula':formula})])

def parse_formula(formula,facts,*,max_depth=25,depth=0):
    check(depth<=max_depth,'LOGIC_FORMULA_DEPTH_LIMIT')
    check(type(formula) is list and len(formula)>0 and type(formula[0]) is str,'INVALID_LOGIC_FORMULA')
    op=formula[0]
    check(op in SUPPORTED,'UNSUPPORTED_LOGIC_CONSTRUCTOR:'+op)
    if op=='fact':
        check(len(formula)==2 and type(formula[1]) is str and formula[1] in facts,'UNKNOWN_MATH_FACT')
        return ['pred',facts[formula[1]],[]]
    if op=='pred':
        check(len(formula)==3 and type(formula[1]) is str and type(formula[2]) is list and not formula[2],
              'G3_FRAGMENT_NULLARY_PREDICATES_ONLY')
        ident(formula[1])
        return deepcopy(formula)
    if op in ('top','bot'):
        check(len(formula)==1,'LOGIC_CONSTANT_ARITY')
        return [op]
    check(len(formula)==3,'BINARY_CONNECTIVE_ARITY')
    return [op,parse_formula(formula[1],facts,max_depth=max_depth,depth=depth+1),
               parse_formula(formula[2],facts,max_depth=max_depth,depth=depth+1)]

def predicate_table(formulas):
    found={}
    def walk(x):
        if x[0]=='pred':found[x[1]]=[]
        elif x[0] in ('and','or','imp'):walk(x[1]);walk(x[2])
    for f in formulas:walk(f)
    return dict(sorted(found.items()))

def native_logic_step(i,rule,formula,deps=(),**kw):
    return {'id':i,'rule':rule,'formula':deepcopy(formula),'deps':list(deps),**kw}

class NativeProofSearch:
    """Bounded constructive natural deduction; no arbitrary FOL completeness.

    Supports premise, assumption, TOP, conjunction intro/elimination, modus
    ponens, implication introduction, disjunction introductions. Reuses known
    subgoals. The parent FOLKernel checks every constructed proof step.
    """
    def __init__(self,roots,max_steps=96,max_depth=12):
        self.steps=[];self.support={};self.max_steps=max_steps;self.max_depth=max_depth
        self.counter=0
        self.known={}
        for rid,formula in roots.items():
            name=self.add('PREMISE',formula,(),supp=frozenset({('root',rid)}),premise_id=rid)
            self.known[digest(formula)]=(deepcopy(formula),name)

    def add(self,rule,formula,deps=(),supp=None,**kwargs):
        if len(self.steps)>=self.max_steps:raise ResourceIncomplete('LOGIC_STEP_BUDGET_EXHAUSTED')
        self.counter+=1;sid='s'+str(self.counter)
        if supp is None:
            support=set()
            for dep in deps:support.update(self.support[dep])
            supp=frozenset(support)
        self.steps.append(native_logic_step(sid,rule,formula,deps,**kwargs))
        self.support[sid]=frozenset(supp)
        return sid

    def register(self,known,formula,sid):
        key=digest(formula)
        if key not in known:known[key]=(deepcopy(formula),sid);return True
        return False

    def _saturate(self,known):
        # A monotone local closure. No invalid results emerge without parent
        # checker approval; search bounded by max_steps and input envelope.
        for _ in range(self.max_steps):
            todo=list(known.values());changed=False
            for f,sid in todo:
                if f[0]=='and':
                    for side,rule in ((1,'AND_EL'),(2,'AND_ER')):
                        sub=f[side]
                        if digest(sub) not in known:
                            s=self.add(rule,sub,(sid,))
                            changed|=self.register(known,sub,s)
                elif f[0]=='imp':
                    other=known.get(digest(f[1]))
                    if other is not None and digest(f[2]) not in known:
                        s=self.add('IMP_E',f[2],(sid,other[1]))
                        changed|=self.register(known,f[2],s)
            if not changed:return
        raise ResourceIncomplete('LOGIC_FORWARD_CLOSURE_BUDGET')

    def prove(self,goal,known=None,depth=0):
        if known is None:known=self.known
        if depth>self.max_depth:raise ResourceIncomplete('LOGIC_SEARCH_DEPTH_BUDGET')
        self._saturate(known)
        prior=known.get(digest(goal))
        if prior is not None:return prior[1]
        op=goal[0]
        if op=='top':
            return self._put(known,goal,'TOP_I')
        if op=='and':
            l=self.prove(goal[1],known,depth+1)
            r=self.prove(goal[2],known,depth+1)
            return self._put(known,goal,'AND_I',(l,r))
        if op=='or':
            for side,rule in ((1,'OR_IL'),(2,'OR_IR')):
                try:
                    dep=self.prove(goal[side],known.copy(),depth+1)
                    return self._put(known,goal,rule,(dep,))
                except PlanIncomplete:continue
            raise PlanIncomplete('LOGIC_GOAL_NOT_CONSTRUCTED_IN_BOUNDED_FRAGMENT')
        if op=='imp':
            if depth>=self.max_depth:raise ResourceIncomplete('LOGIC_SEARCH_DEPTH_BUDGET')
            local=known.copy()
            aid=self.add('ASSUME',goal[1],supp=frozenset())
            self.support[aid]=frozenset({('local',aid)})
            local[digest(goal[1])]=(deepcopy(goal[1]),aid)
            dependent=self.prove(goal[2],local,depth+1)
            if ('local',aid) not in self.support[dependent]:
                # Native IMP_I requires the discharged hypothesis be used.
                # Valid intuitionistic weakening is constructively synthesized
                # using AND_I/AND_EL; independently checked by the FOL kernel.
                combined=['and',goal[2],goal[1]]
                c=self.add('AND_I',combined,(dependent,aid))
                dependent=self.add('AND_EL',goal[2],(c,))
            s=self.add('IMP_I',goal,(dependent,),assumption_id=aid,
                       supp=self.support[dependent]-{('local',aid)})
            self.register(known,goal,s)
            return s
        raise PlanIncomplete('LOGIC_GOAL_NOT_CONSTRUCTED_IN_BOUNDED_FRAGMENT')

    def _put(self,known,formula,rule,deps=()):
        sid=self.add(rule,formula,deps)
        self.register(known,formula,sid)
        return sid


def prepare_task(task):
    check(type(task) is dict and set(task)=={'schema','task_id','math_facts','logic','finish','budget'},'G3_TASK_CONTRACT')
    check(task['schema']==TASK_SCHEMA,'G3_TASK_SCHEMA')
    ident(task['task_id']);envelope(task,max_nodes=4000,max_depth=65)
    budget=task['budget'];check(type(budget) is dict and set(budget)=={'max_steps','max_depth'},'G3_BUDGET_CONTRACT')
    check(type(budget['max_steps']) is int and 1<=budget['max_steps']<=256 and
          type(budget['max_depth']) is int and 1<=budget['max_depth']<=32,'G3_BUDGET_OUT_OF_RANGE')
    facts=task['math_facts'];check(type(facts) is list and 0<len(facts)<=MAX_FACTS,'G3_MATH_FACT_LIMIT')
    fact_map={};numeric=[]
    for item in facts:
        check(type(item) is dict and set(item)=={'id','goal'},'G3_MATH_FACT_SHAPE')
        name=ident(item['id']);check(name not in fact_map,'G3_DUPLICATE_FACT_ID')
        cert=ce_arithmetic(item['goal'])
        fact_map[name]=math_atom(cert);numeric.append((name,cert))
    logic=task['logic'];check(type(logic) is dict and set(logic)=={'goal','external_h'},'G3_LOGIC_CONTRACT')
    external=logic['external_h'];check(type(external) is list and len(external)<=MAX_EXTERNALS,'G3_H_LIMIT')
    extra=[]
    for h in external:
        check(type(h) is dict and set(h)=={'id','formula'},'G3_EXTERNAL_H_SHAPE')
        name=ident(h['id']);check(name not in {x[0] for x in extra},'G3_DUPLICATE_H')
        extra.append((name,parse_formula(h['formula'],fact_map)))
    target=parse_formula(logic['goal'],fact_map)
    fin=task['finish'];check(fin is None or (type(fin) is dict and set(fin)=={'exact_goal'}),'G3_FINISH_CONTRACT')
    check(len(set(fact_map.values()))==len(fact_map),'G3_DUPLICATE_MATH_FACT_SEMANTICS')
    predicates=predicate_table([target]+[formula for _,formula in extra]+[['pred',v,[]] for v in fact_map.values()])
    signature={'sorts':['Object'],'constants':{},'functions':{},'predicates':predicates}
    import_logic(target,signature,source_id='G3_TARGET') # typed check independent of planner
    for _,v in extra:import_logic(v,signature,source_id='G3_EXTERNAL_H')
    return numeric,fact_map,extra,target,signature,budget,fin


def construct_graph(task,store=None,kernels=None):
    numeric,facts,external,target,signature,budget,fin=prepare_task(task)
    math_nodes=[];roots={};bindings={}
    for name,cert in numeric:
        nid='math_'+name
        math_nodes.append({'id':nid,'engine':'calculation','claim':cert,'bindings':{}})
        pid='mf_'+name
        roots[pid]=['pred',facts[name],[]]
        bindings[pid]={'kind':'UPSTREAM','node':nid,'bridge':'CE_GROUND_Q_TO_LC_ATOM'}
    for name,formula in external:
        pid='h_'+name;roots[pid]=formula
        bindings[pid]={'kind':'EXTERNAL','label':'H_'+name}
    method=None;steps=None;conclusion=None
    if store is not None:
        # Learned recipes are merely candidates, never logical axioms; a stored
        # source proof and every transported instance are rechecked natively.
        candidate=store.find_instance(roots,target,bindings,kernels)
        if candidate is not None:
            proposed_steps,proposed_conclusion,proposed_method=candidate
            # Reusable proof programs must obey *this request's* budget.
            # Otherwise a learned method could bypass the same restriction
            # that a fresh native derivation must respect.
            if len(proposed_steps)<=budget['max_steps'] and budget['max_depth']>=4:
                steps,conclusion,method=proposed_steps,proposed_conclusion,proposed_method
    if steps is None:
        search=NativeProofSearch(roots,budget['max_steps'],budget['max_depth'])
        conclusion=search.prove(target)
        steps=search.steps
    logic_claim={'logic':'INTUITIONISTIC_FIRST_ORDER','signature':signature,'context':'MATH_ENGINE_G3',
                 'premises':roots,'steps':steps,'goal':target,'conclusion_id':conclusion}
    logic_node={'id':'logic','engine':'logic','claim':logic_claim,'bindings':bindings}
    graph={'schema':SCHEMA,'nodes':math_nodes+[logic_node],'goal_node':'logic'}
    if fin is not None:
        record=import_logic(target,signature,source_id='G3_FINISH')
        try:converted=to_calculation(record)
        except CipherError as ex:raise TaskError('G3_FINISH_UNSUPPORTED_LOGIC:'+str(ex)) from ex
        h=converted['formula'];finish_q=deepcopy(fin['exact_goal'])
        # Preserve all predicates in the actual declared CE formula context.
        context=ce_context(converted['context']['predicates'],{'Hlogic':h})
        ce_steps=[ce_step('arithmetic','ARITH',finish_q,parameters={'formula':finish_q}),
                  ce_step('premise','ASSUME',h,parameters={'hypothesis':'Hlogic'},opens=['Hlogic']),
                  ce_step('combine','AND_INTRO',{'and':[finish_q,h]},('arithmetic','premise'),opens=['Hlogic'])]
        graph['nodes'].append({'id':'finish','engine':'calculation','claim':claim_ce(context,ce_steps),
              'bindings':{'Hlogic':{'kind':'UPSTREAM','node':'logic','bridge':'LC_FORMAL_TO_CE_TYPED_H'}}})
        graph['goal_node']='finish'
    return graph,method


def execute(task,kernels,store=None,*,learn=True):
    """Native proof-producing execution; returns typed, scoped dispositions.

    Failed search is not falsehood. A root premise is an explicit condition.
    Only checked methods are admitted, transactionally and into Math Engine only.
    """
    try:graph,method=construct_graph(task,store,kernels)
    except CipherError as exc:raise TaskError('G3_TYPED_CIPHER_INPUT_REJECTED:'+str(exc)) from exc
    try:receipt=replay_dag(graph,kernels)
    except CompositionIncomplete as ex:raise ResourceIncomplete('PARENT_REPLAY_RESOURCE_INCOMPLETE:'+str(ex)) from ex
    support=actual_support(graph,kernels)
    require_edges=len(support['goal_support']['actual_cross_edges'])
    # The source graph and receipt are complete immutable evidence for the
    # individual task. No source truth beyond explicitly declared semantics.
    # Unified proof-neutral N/R/H projection of the actual typed task. The
    # proof authority remains the separately checked G2 DAG receipt; the IR
    # itself MUST NOT be silently upgraded to certified mathematical truth.
    cipher=Cipher()
    for n in graph['nodes']:
        if n['engine']=='logic':
            r=import_logic(n['claim']['goal'],n['claim']['signature'],source_id='G3_'+n['id'])
        else:
            r=import_calculation(n['claim']['goal'],n['claim']['context'],source_id='G3_'+n['id'])
        cipher.stage(r)
    projection=cipher.snapshot()
    admission=None
    if store is not None and learn:
        admission=store.admit(graph,receipt,kernels)
    return {'schema':'MATH_ENGINE_TASK_RESULT_G3_V1',
            'task_id':task['task_id'],'task_hash':digest(task),'disposition':receipt['status'],
            'result':deepcopy(receipt),'graph':graph,'cipher_nrh':projection,'actual_support':support,
            'genuinely_mixed_bidirectional':(require_edges>=2 and {x['bridge'] for x in support['goal_support']['actual_cross_edges']}=={'CE_GROUND_Q_TO_LC_ATOM','LC_FORMAL_TO_CE_TYPED_H'}),
            'method_reused':method,
            'knowledge_admission':admission,'scope':'BOUNDED_NATIVE_GROUND_Q_AND_NULLARY_INTUITIONISTIC_LOGIC',
            'F_status':'OPEN_UNTIL_G3_CERTIFIED'}
