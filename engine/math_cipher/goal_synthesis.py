"""G6: source-licensed, bounded backward mathematical proof construction.

Search does not accept user-provided intermediate proof steps. It derives a
new CE formal proof from independently checked G5 single-family certificates
and the exact target. Constructed proof steps are independently replayed by the
unaltered CE kernel; the resulting theorem is independently used by the pinned
Logic kernel through the G5 content-bound theorem transport.

The currently declared fragment is ground exact rational mathematics, with
universally quantified one-variable sources, conjunction, implication, equality
and inequalities. This is not unrestricted proof search.
"""
from __future__ import annotations
from copy import deepcopy
import itertools
from fractions import Fraction

from .family_capabilities import (FamilyError,verify_certificate,compose,
    commitment,RESULT_SCHEMA as G5_RESULT)
from .planner import ce_step,claim_ce
from .core import envelope,ident

SCHEMA='MATH_ENGINE_G6_GOAL_SYNTHESIS_TASK_V1'
RESULT_SCHEMA='MATH_ENGINE_G6_GOAL_SYNTHESIS_RESULT_V1'
MAX_SOURCES=5
MAX_INSTANCE_TERMS=4

class SynthesisError(ValueError):pass
class SynthesisIncomplete(Exception):pass


def must(condition,message):
    if not condition:raise SynthesisError(message)


def valid_rational(token):
    must(type(token) is str and len(token)<=55,'G6_RATIONAL_TOKEN')
    try:value=Fraction(token)
    except (ValueError,ZeroDivisionError) as ex:raise SynthesisError('G6_RATIONAL_INVALID') from ex
    must(value.denominator<=10**9 and abs(value.numerator)<=10**9 and
         (token==str(value) or token==f'{value.numerator}/{value.denominator}'),
         'G6_RATIONAL_NOT_CANONICAL_OR_TOO_LARGE')
    return {'rat':str(value)}


def source_select(data,ids,kernels):
    must(type(ids) is list and 1<=len(ids)<=MAX_SOURCES and len(set(ids))==len(ids),'G6_SOURCES')
    entries=[]
    for cid in ids:
        must(type(cid) is str and cid in data['entries'],'G6_UNKNOWN_CAPABILITY')
        item=data['entries'][cid];cert=item['certificate']
        license=verify_certificate(cert,kernels)
        must(license==item['verified_summary'],'G6_UNVERIFIED_CATALOG_ENTRY')
        must(len(cert['steps'])==1 and cert['steps'][0]['rule'].startswith('CERT_')
             and len(cert['evidence'])==1 and len(license['families'])==1,
             'G6_SINGLE_SOURCE_CERTIFICATE_REQUIRED')
        must(cert['context']['hypotheses']=={} and not cert['open_assumptions'],
             'G6_SOURCE_HAS_ASSUMPTIONS')
        entries.append((cid,cert,license))
    first=entries[0][1]['context']
    for _,cert,_ in entries[1:]:
        must(cert['context']==first,'G6_CONTEXT_MISMATCH_NO_LICENSED_TRANSLATION')
    return entries,deepcopy(first)


class BackwardCE:
    def __init__(self,sources,context,instances,kernels,step_budget=96,depth_budget=16):
        self.sources=sources;self.ctx=context;self.kernels=kernels
        self.max_steps=step_budget;self.max_depth=depth_budget
        self.steps=[];self.forms={};self.source_family={};self.counters=itertools.count(1)
        self.bykey={};self.pending=set()
        self.instances=instances
        self._load_sources()

    def append(self,rule,formula,deps=(),parameters=None,source=None):
        if len(self.steps)>=self.max_steps:raise SynthesisIncomplete('G6_STEP_BUDGET')
        name='g'+str(next(self.counters))
        step=ce_step(name,rule,formula,deps,parameters)
        self.steps.append(step);self.forms[name]=deepcopy(formula)
        if source:self.source_family[name]=source
        key=commitment(formula)
        self.bykey.setdefault(key,[]).append(name)
        return name

    def _load_sources(self):
        for index,(cid,cert,license) in enumerate(self.sources):
            leaf=cert['steps'][0]
            ev_id='source_'+str(index)
            params=deepcopy(leaf['parameters']);params['certificate']=ev_id
            sid=self.append(leaf['rule'],leaf['formula'],parameters=params,
                            source={'id':cid,'evidence':deepcopy(next(iter(cert['evidence'].values()))),
                                    'key':ev_id,'families':license['families']})
            universal=leaf['formula'].get('forall')
            if universal:
                var=universal['var']
                for term in self.instances:
                    # Parent's own binding-aware substitute routine; checked again in proof replay.
                    formula=self.kernels.calc.substituted(universal['body'],var,term)
                    self.append('FORALL_ELIM',formula,[sid],{'term':term})

    def _source_ids(self,sid):
        steps={s['id']:s for s in self.steps};found=set();walked=set()
        def rec(i):
            if i in walked:return
            walked.add(i)
            if i in self.source_family:found.add(self.source_family[i]['id'])
            for dep in steps[i]['deps']:rec(dep)
        rec(sid)
        return found

    def find(self,target,require_source=False):
        candidates=[sid for sid in self.bykey.get(commitment(target),())
                    if self.forms[sid]==target]
        if require_source:candidates=[sid for sid in candidates if self._source_ids(sid)]
        # A true arithmetic guard is not a substitute for a sourced mathematical
        # derivation. Prefer the strongest actual provenance, not earliest cached formula.
        return max(candidates,key=lambda sid:len(self._source_ids(sid)),default=None)

    def prove_guard(self,goal,depth):
        if depth>self.max_depth:raise SynthesisIncomplete('G6_GUARD_DEPTH')
        existing=self.find(goal)
        if existing:return existing
        if 'and' in goal:
            l=self.prove_guard(goal['and'][0],depth+1)
            r=self.prove_guard(goal['and'][1],depth+1)
            return self.append('AND_INTRO',goal,[l,r])
        if set(goal)&{'le','eq'}:
            # Arithmetic may discharge only a mathematical antecedent of an
            # established conditional theorem, never replace the target search.
            try:
                a,b=goal.get('le',goal.get('eq'))
                va=self.kernels.calc.exact_value(a);vb=self.kernels.calc.exact_value(b)
            except (ValueError,TypeError,KeyError,ZeroDivisionError) as ex:
                raise SynthesisIncomplete('G6_GUARD_NOT_EXACT_GROUND') from ex
            if not (va<=vb if 'le' in goal else va==vb):
                raise SynthesisIncomplete('G6_FALSE_ARITHMETIC_GUARD')
            return self.append('ARITH',goal,parameters={'formula':goal})
        raise SynthesisIncomplete('G6_GUARD_OUT_OF_FRAGMENT')

    def known_consequences(self):
        # Use certified quantified sources, and prove ground guards only when
        # needed for an implication elimination justified by those sources.
        for _ in range(3):
            snapshot=list(self.steps);changed=False
            for step in snapshot:
                formula=step['formula'];sid=step['id']
                if 'imp' in formula:
                    a,b=formula['imp']
                    if self.find(b,require_source=True):continue
                    try:
                        proof=self.prove_guard(a,0)
                    except SynthesisIncomplete:continue
                    self.append('IMP_ELIM',b,[sid,proof]);changed=True
                elif 'and' in formula:
                    for k,rule in ((0,'AND_LEFT'),(1,'AND_RIGHT')):
                        child=formula['and'][k]
                        if not self.find(child):
                            self.append(rule,child,[sid]);changed=True
            if not changed:break

    def prove(self,goal,depth=0):
        if depth>self.max_depth:raise SynthesisIncomplete('G6_PROOF_DEPTH')
        existing=self.find(goal)
        if existing:return existing
        key=commitment(goal)
        if key in self.pending:raise SynthesisIncomplete('G6_CYCLE')
        self.pending.add(key)
        try:
            if 'and' in goal:
                left=self.prove(goal['and'][0],depth+1)
                right=self.prove(goal['and'][1],depth+1)
                return self.append('AND_INTRO',goal,[left,right])
            if 'le' in goal:
                left,right=goal['le']
                # First check certified equalities. Their arithmetic syntax may
                # itself contain additions; do not misidentify those terms as
                # premises of a proposed LE_ADD proof.
                for sid,form in list(self.forms.items()):
                    if 'eq' in form and goal['le'] in (form['eq'],form['eq'][::-1]):
                        return self.append('EQ_TO_LE',goal,[sid],{'reverse':goal['le']==form['eq'][::-1]})
                if 'add' in left and 'add' in right:
                    a,c=left['add'];b,d=right['add']
                    try:
                        x=self.prove({'le':[a,b]},depth+1)
                        y=self.prove({'le':[c,d]},depth+1)
                        return self.append('LE_ADD',goal,[x,y])
                    except SynthesisIncomplete as candidate_error:
                        if 'BUDGET' in str(candidate_error):raise
                        # Backtrack to other valid derivation rules; the failed
                        # candidate is never a mathematical refutation.
                        pass
                # Exact transitivity over available certified middle terms.
                for sid,form in list(self.forms.items()):
                    if 'le' not in form or form['le'][0]!=left:continue
                    mid=form['le'][1]
                    proof=self.find({'le':[mid,right]})
                    if proof:return self.append('LE_TRANS',goal,[sid,proof])
            if 'eq' in goal:
                for sid,form in list(self.forms.items()):
                    if 'eq' in form and goal['eq']==form['eq'][::-1]:
                        return self.append('EQ_SYM',goal,[sid])
            raise SynthesisIncomplete('G6_GOAL_NOT_DERIVED_IN_SUPPORTED_FRAGMENT')
        finally:self.pending.remove(key)

    def close(self,goal,goal_step):
        byid={s['id']:s for s in self.steps};used=set()
        def walk(sid):
            if sid in used:return
            used.add(sid)
            for dep in byid[sid]['deps']:walk(dep)
        walk(goal_step)
        dependencies=[s for s in self.steps if s['id'] in used]
        sources=[self.source_family[s['id']] for s in dependencies if s['id'] in self.source_family]
        evidence={s['key']:s['evidence'] for s in sources}
        cert=claim_ce(self.ctx,dependencies)
        cert['goal_step']=goal_step;cert['goal']=deepcopy(goal);cert['evidence']=evidence
        # Original G3 helper binds an empty evidence set. Recompute the CE
        # compositional source binding with the actual, independently checked witnesses.
        cert['source_and_rules_binding']=self.kernels.calc.sha({'context':cert['context'],
            'evidence':cert['evidence'],'steps':cert['steps'],'goal_step':goal_step})
        return cert


def rewrite_derived_fact(formula,derived_id):
    if type(formula) is not list or not formula:raise SynthesisError('G6_LOGIC_GOAL_SHAPE')
    if formula[0]=='fact' and len(formula)==2 and formula[1]=='derived':return ['fact',derived_id]
    if formula[0] in ('and','or','imp') and len(formula)==3:
        return [formula[0],rewrite_derived_fact(formula[1],derived_id),
                         rewrite_derived_fact(formula[2],derived_id)]
    if formula[0] in ('pred','top','bot'):return deepcopy(formula)
    raise SynthesisError('G6_LOGIC_FRAGMENT_UNSUPPORTED')


def execute(task,catalog,kernels):
    """Construct and check new CE math proof, then independent LC consequence."""
    must(type(task) is dict and set(task)=={'schema','task_id','source_capability_ids','instances',
         'mathematical_goal','logic_goal','external_h','budget','minimum_distinct_families'},'G6_TASK_FIELDS')
    must(task['schema']==SCHEMA,'G6_TASK_SCHEMA')
    ident(task['task_id']);envelope(task,max_nodes=7000,max_depth=65)
    b=task['budget'];must(type(b) is dict and set(b)=={'max_steps','max_depth'} and
        type(b['max_steps']) is int and 8<=b['max_steps']<=128 and
        type(b['max_depth']) is int and 1<=b['max_depth']<=24,'G6_BUDGET')
    terms=task['instances'];must(type(terms) is list and 1<=len(terms)<=MAX_INSTANCE_TERMS,'G6_INSTANCES')
    instances=[valid_rational(x) for x in terms];must(len(set(map(commitment,instances)))==len(instances),'G6_DUPLICATE_INSTANCE')
    sources,context=source_select(catalog,task['source_capability_ids'],kernels)
    need=task['minimum_distinct_families'];must(type(need) is int and 2<=need<=4,'G6_FAMILY_THRESHOLD')
    goal=task['mathematical_goal'];must(type(goal) is dict,'G6_GOAL_TYPE')
    # Original parent checker is the semantic arbiter even before proof search.
    kernels.calc.formula_type(goal,context)
    solver=BackwardCE(sources,context,instances,kernels,b['max_steps'],b['max_depth'])
    try:
        solver.known_consequences()
        target=solver.prove(goal)
    except SynthesisIncomplete as ex:
        return {'schema':RESULT_SCHEMA,'disposition':('RESOURCE_INCOMPLETE' if 'BUDGET' in str(ex) else 'UNKNOWN_IN_SCOPED_BACKWARD_SEARCH'),
                'reason':str(ex),'no_mathematical_conclusion':True}
    cert=solver.close(goal,target)
    native=kernels.calc.replay(cert)
    must(native['verified'] is True and native['open_assumptions']==[],
         'G6_PARENT_CALCULATION_PROOF_REJECTED')
    qualified=verify_certificate(cert,kernels)
    actual=qualified['families']
    if len(actual)<need:
        return {'schema':RESULT_SCHEMA,'disposition':'INSUFFICIENT_ACTUAL_CROSS_FAMILY_SUPPORT',
                'actual_families':actual,'required_distinct_families':need,
                'no_mathematical_conclusion':True}
    # The logic phase consumes the generated certified theorem as an exact
    # content-bound atom. Neither logic checker nor adapter assumes that it
    # understands the atom's internal ordered-field arithmetic.
    derived_id=qualified['id']
    tmp={'entries':{derived_id:{'certificate':cert,'verified_summary':qualified}}}
    logic_task={'schema':'MATH_ENGINE_G5_CROSS_FAMILY_TASK_V1','task_id':task['task_id'],
        'capability_ids':[derived_id],
        'goal':rewrite_derived_fact(task['logic_goal'],derived_id),
        'external_h':deepcopy(task['external_h']),'budget':b,
        'minimum_distinct_families':need}
    logic=compose(logic_task,tmp,kernels)
    if logic['disposition'] not in ('PROVEN_CLOSED','PROVEN_CONDITIONAL'):
        return {'schema':RESULT_SCHEMA,'disposition':logic['disposition'],
            'no_mathematical_conclusion':True,'logic_result':logic}
    must(derived_id in logic['mathematical_capabilities_actually_used'],
         'G6_MATHEMATICAL_PROOF_NOT_USED_BY_LOGIC')
    must(len(cert['steps'])<=b['max_steps'],'G6_STEP_BUDGET_EXCEEDED')
    return {'schema':RESULT_SCHEMA,'disposition':logic['disposition'],
        'no_mathematical_conclusion':False,'goal':deepcopy(goal),
        'mathematical_proof_sha256':commitment(cert),
        'mathematical_native_steps_checked':native['checked_steps'],
        'constructed_mathematical_rules':sorted({s['rule'] for s in cert['steps']}),
        'actual_mathematical_families':actual,
        'source_certificates_used':sorted({source['id'] for source in solver.source_family.values()
                                     if source['key'] in cert['evidence']}),
        'independently_replayed_parent_kernels':['CE_UCEC','CE_STAGE03','LC_FOL'],
        'logical_steps_checked':logic['native_logic_steps_checked'],
        'unasserted_external_conditions':logic['unasserted_external_conditions'],
        'exact_scope':'GROUND_RATIONAL_CERTIFICATE_LICENSED_BACKWARD_PROOF',
        'source_world_truth_claimed':False,
        'certificate':cert,
        'logic_result':logic}
