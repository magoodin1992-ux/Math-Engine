"""E04 finite many-sorted first-order countermodel construction.

Proof of *non-entailment* is a displayed and checked interpretation, not
failure of a bounded search.  Interpretations here are finite total first-order
structures; no intended arithmetic, partial operations, or external axiom is
silently assumed.  This is deliberately not a completeness procedure.
"""
from __future__ import annotations
import itertools, hashlib, json
from .e01_reasoning import require, _unsafe_partial

class ModelLimit(ValueError): pass

MAX_ROWS=24

def _canonical(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'))

def _product(domains,sorts):
    return list(itertools.product(*(domains[s] for s in sorts)))

def _universe(sig,cardinalities):
    require(type(cardinalities) is dict and set(cardinalities)==set(sig['sorts']), 'E04_DOMAIN_SORTS')
    require(all(type(v) is int and 1<=v<=3 for v in cardinalities.values()), 'E04_DOMAIN_CARDINALITIES')
    require(sum(cardinalities.values())<=8,'E04_DOMAIN_GLOBAL_LIMIT')
    return {s:[f'{s}#{i}' for i in range(cardinalities[s])] for s in sig['sorts']}

def _validate_interpretation(sig,model):
    require(type(model) is dict and set(model)=={'domains','constants','functions','predicates'},'E04_MODEL_SHAPE')
    domains=model['domains']
    require(type(domains) is dict and set(domains)==set(sig['sorts']),'E04_DOMAIN_SORTS')
    for s,v in domains.items():
        require(type(v) is list and 1<=len(v)<=3 and len(set(v))==len(v) and all(type(x) is str and x==f'{s}#{i}' for i,x in enumerate(v)),'E04_DOMAIN_VALUES')
    require(sum(len(x) for x in domains.values())<=8,'E04_DOMAIN_GLOBAL_LIMIT')
    constants=model['constants'];functions=model['functions'];predicates=model['predicates']
    require(type(constants) is dict and set(constants)==set(sig['constants']),'E04_CONSTANTS')
    for c,s in sig['constants'].items(): require(constants[c] in domains[s],'E04_CONSTANT_VALUE')
    require(type(functions) is dict and set(functions)==set(sig['functions']),'E04_FUNCTIONS')
    require(type(predicates) is dict and set(predicates)==set(sig['predicates']),'E04_PREDICATES')
    for name,decl in sig['functions'].items():
        rows=functions[name];options=_product(domains,decl['args'])
        require(type(rows) is list and len(rows)==len(options) and len(rows)<=MAX_ROWS,'E04_FUNCTION_TABLE_SIZE')
        keys=[]
        for row in rows:
            require(type(row) is list and len(row)==2 and type(row[0]) is list and len(row[0])==len(decl['args']) and type(row[1]) is str,'E04_FUNCTION_ROW')
            for v,s in zip(row[0],decl['args']): require(v in domains[s],'E04_FUNCTION_ARG_SORT')
            require(row[1] in domains[decl['result']],'E04_FUNCTION_RESULT_SORT')
            keys.append(tuple(row[0]))
        require(set(keys)==set(options) and len(set(keys))==len(keys),'E04_FUNCTION_NON_TOTAL')
    for name,args in sig['predicates'].items():
        rows=predicates[name];allowed=set(_product(domains,args))
        require(type(rows) is list and len(rows)<=len(allowed),'E04_PREDICATE_TABLE')
        keys=[]
        for row in rows:
            require(type(row) is list and tuple(row) in allowed,'E04_PREDICATE_ILL_TYPED')
            keys.append(tuple(row))
        require(len(keys)==len(set(keys)),'E04_PREDICATE_DUPLICATE')
    return True

def _evaluate(formula,model,env=None):
    env=env or {};dom=model['domains']
    def term(t):
        if t[0]=='const':return model['constants'][t[1]]
        if t[0] in ('var','bound'):return env[t[1]]
        if t[0]=='fun':
            args=[term(a) for a in t[2]]
            return next(row[1] for row in model['functions'][t[1]] if row[0]==args)
        raise ValueError('E04_TERM_CONSTRUCTOR')
    op=formula[0]
    if op=='top':return True
    if op=='bot':return False
    if op=='pred':return [term(x) for x in formula[2]] in model['predicates'][formula[1]]
    if op=='eq':return term(formula[1])==term(formula[2])
    if op=='not':return not _evaluate(formula[1],model,env)
    if op=='and':return _evaluate(formula[1],model,env) and _evaluate(formula[2],model,env)
    if op=='or':return _evaluate(formula[1],model,env) or _evaluate(formula[2],model,env)
    if op=='imp':return (not _evaluate(formula[1],model,env)) or _evaluate(formula[2],model,env)
    if op in ('forall','exists'):
        v=formula[1];values=[]
        for x in dom[v[2]]:
            new=dict(env);new[v[1]]=x
            values.append(_evaluate(formula[2],model,new))
        return all(values) if op=='forall' else any(values)
    raise ValueError('E04_UNSUPPORTED_LOGIC_OP')

def independent_check(sig,model,premises,goal):
    """Complete totality/type validation precedes all semantic evaluation."""
    _validate_interpretation(sig,model)
    return all(_evaluate(f,model) for f in premises.values()) and not _evaluate(goal,model)

def construct(sig,premises,goal,cardinalities,max_candidates, *, pack=None):
    domains=_universe(sig,cardinalities)
    if pack is not None:require(not _unsafe_partial(pack,[goal,*premises.values()]),'E04_PARTIAL_INTERPRETATION_UNLICENSED')
    require(type(max_candidates) is int and 1<=max_candidates<=8000,'E04_MODEL_BUDGET')
    keys=[];choices=[]
    for name,s in sig['constants'].items():keys.append(('const',name));choices.append(domains[s])
    for name,decl in sig['functions'].items():
        args=_product(domains,decl['args']);require(len(args)<=MAX_ROWS,'E04_FUNCTION_ARITY_BUDGET')
        for tup in args:keys.append(('fun',name,tup));choices.append(domains[decl['result']])
    for name,args in sig['predicates'].items():
        rows=_product(domains,args);require(len(rows)<=MAX_ROWS,'E04_PREDICATE_ARITY_BUDGET')
        for tup in rows:keys.append(('pred',name,tup));choices.append([False,True])
    checked=0
    for option in itertools.product(*choices):
        if checked>=max_candidates:return {'disposition':'RESOURCE_INCOMPLETE','candidates_checked':checked,'no_mathematical_conclusion':True}
        checked+=1
        model={'domains':domains,'constants':{},'functions':{name:[] for name in sig['functions']},'predicates':{name:[] for name in sig['predicates']}}
        for k,v in zip(keys,option):
            if k[0]=='const':model['constants'][k[1]]=v
            elif k[0]=='fun':model['functions'][k[1]].append([list(k[2]),v])
            elif v:model['predicates'][k[1]].append(list(k[2]))
        if all(_evaluate(f,model) for f in premises.values()) and not _evaluate(goal,model):
            require(independent_check(sig,model,premises,goal),'E04_INTERNAL_MODEL_REPLAY_MISMATCH')
            return {'disposition':'COUNTERMODEL_CERTIFIED_FINITE_STRUCTURE','model':model,'candidates_checked':checked,
                    'scope':'FINITE_UNINTERPRETED_FIRST_ORDER_MODEL_NON_ENTAILMENT',
                    'model_sha256':hashlib.sha256(_canonical(model).encode()).hexdigest()}
    return {'disposition':'UNKNOWN_WITHIN_EXHAUSTED_FINITE_MODEL_WINDOW','candidates_checked':checked,'no_mathematical_conclusion':True}
