"""Independent E04 finite-structure semantic replay (different evaluator path).

Avoids calling the E04 model-search evaluator or trusting its truth assertions.
"""
from __future__ import annotations
from itertools import product
from .e01_reasoning import require
from .e04_models import _validate_interpretation

def verify(sig,model,premises,goal):
    _validate_interpretation(sig,model)
    domains=model['domains']
    ftable={name:{tuple(x):y for x,y in rows} for name,rows in model['functions'].items()}
    ptable={name:set(map(tuple,rows)) for name,rows in model['predicates'].items()}
    def eval_term(t,env):
        op=t[0]
        if op=='const':return model['constants'][t[1]]
        if op in ('var','bound'):return env[t[1]]
        if op=='fun':return ftable[t[1]][tuple(eval_term(x,env) for x in t[2])]
        raise ValueError('E04_UNKNOWN_TERM')
    def evaluate(formula,env):
        op=formula[0]
        if op=='top':return True
        if op=='bot':return False
        if op=='pred':return tuple(eval_term(t,env) for t in formula[2]) in ptable[formula[1]]
        if op=='eq':return eval_term(formula[1],env)==eval_term(formula[2],env)
        if op=='not':return not evaluate(formula[1],env)
        if op in ('and','or','imp'):
            a=evaluate(formula[1],env);b=evaluate(formula[2],env)
            if op=='and':return a and b
            if op=='or':return a or b
            return not a or b
        if op in ('forall','exists'):
            v=formula[1];s=v[2];results=[]
            for atom in domains[s]:
                e={**env,v[1]:atom};results.append(evaluate(formula[2],e))
            return all(results) if op=='forall' else any(results)
        raise ValueError('E04_BAD_FORMULA')
    require(all(evaluate(f,{}) for f in premises.values()),'E04_COUNTERMODEL_PREMISE_FALSE')
    require(not evaluate(goal,{}),'E04_COUNTERMODEL_GOAL_TRUE')
    return {'checked_premises':len(premises),'goal_value':False,
            'second_evaluator':'E04_INDEPENDENT_FINITE_SEMANTICS_V1'}
