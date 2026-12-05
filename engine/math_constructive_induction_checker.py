"""QA03/QA04: independent proof of computable stride-recursive witnesses.

Rule: if each of m residue bases has an explicit witness and the supplied
recurrence maps EVERY satisfying witness at n>=b to one at n+m, then a
witness is constructible for EVERY n>=b. Arithmetic base and step obligations
are constructed here and must be independently proved by current checkers.
"""
from __future__ import annotations
from copy import deepcopy
from hashlib import sha256
from pathlib import Path

from math_goal_ir import compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_memory_guard import require_ram
from math_quantified_induction import checked_source, proof_source, replay_proof
from math_quantified_witness_checker import closed_formula, vars_in

CERT = 'MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_CERT_V1'
REPLAY = 'MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_REPLAY_V1'


def require(condition, code):
    if not condition:
        raise ValueError(code)


def exact(value, keys, code):
    require(type(value) is dict and set(value) == set(keys), code)


def replace(formula, bindings):
    """Simultaneous substitution; no capture because body is quantifier-free."""
    if type(formula) is list:
        return [replace(item, bindings) for item in formula]
    if type(formula) is not dict:
        return formula
    if formula.get('op') == 'var' and formula.get('name') in bindings:
        return deepcopy(bindings[formula['name']])
    return {key: replace(value, bindings) for key, value in formula.items()}


def target_parts(target, start):
    checked_source(target)
    require(type(start) is int and start >= 0, 'CI_NONNEGATIVE_START_REQUIRED')
    outer = target['statement']
    require(type(outer) is dict and set(outer) == {'op','var','sort','body'}
            and outer['op'] == 'forall', 'CI_ONE_OUTER_NATURAL_BINDER_REQUIRED')
    require(target['signature']['sorts'].get(outer['sort']) == 'natural', 'CI_OUTER_SORT_NATURAL')
    n = outer['var']; nsort = outer['sort']
    property_formula = outer['body']
    if start:
        guard = {'op':'ge','args':[{'op':'var','name':n},
                                   {'op':'num','sort':nsort,'value':start}]}
        require(type(property_formula) is dict and property_formula.get('op') == 'implies'
                and set(property_formula) == {'op','args'}
                and type(property_formula['args']) is list and len(property_formula['args']) == 2
                and property_formula['args'][0] == guard, 'CI_START_GUARD_MUST_BE_EXACT')
        property_formula = property_formula['args'][1]
    outputs = []
    while type(property_formula) is dict and property_formula.get('op') == 'exists':
        q = property_formula
        require(set(q) == {'op','var','sort','body'}, 'CI_NO_FINITE_OUTPUT_DOMAIN')
        outputs.append({'var':q['var'],'sort':q['sort']})
        property_formula = q['body']
    require(bool(outputs), 'CI_REQUIRES_EXISTENTIAL_WITNESSES')
    names = [n] + [o['var'] for o in outputs]
    require(len(set(names)) == len(names), 'CI_SHADOWED_WITNESS_OR_N')
    require(closed_formula(property_formula), 'CI_PROPERTY_MUST_BE_QUANTIFIER_FREE')
    require(vars_in(property_formula) <= set(names), 'CI_OUT_OF_SCOPE_PROPERTY')
    kinds = set(target['signature']['sorts'].values())
    require(kinds <= {'integer','natural','positive_integer'}, 'CI_INTEGER_FAMILY_ONLY')
    return n,nsort,outputs,property_formula


def obligations(target, start, stride, bases, updates):
    require(type(stride) is int and stride > 0, 'CI_POSITIVE_STRIDE_REQUIRED')
    n,nsort,outputs,formula = target_parts(target,start)
    require(type(bases) is list and len(bases) == stride, 'CI_ALL_RESIDUE_BASES_REQUIRED')
    keys = {o['var'] for o in outputs}
    exact(updates, keys, 'CI_EXACT_UPDATE_TUPLE_REQUIRED')
    types = target['signature']['sorts']
    frame = {k:deepcopy(target[k]) for k in
             ('schema','signature','definitions','parameters','assumptions')}
    base_sources = []
    for index,assignment in enumerate(bases):
        require_ram()
        exact(assignment, keys, 'CI_BASE_WITNESS_ARITY')
        for out in outputs:
            val = assignment[out['var']]
            require(type(val) is int, 'CI_INTEGER_WITNESS_VALUES_REQUIRED')
            kind = types[out['sort']]
            require(kind != 'natural' or val >= 0, 'CI_NEGATIVE_NATURAL_WITNESS')
            require(kind != 'positive_integer' or val > 0, 'CI_NONPOSITIVE_WITNESS')
        bindings = {n:{'op':'num','sort':nsort,'value':start+index}}
        bindings.update({out['var']:{'op':'num','sort':out['sort'],
                                      'value':assignment[out['var']]}
                         for out in outputs})
        source = {**frame,'statement':replace(formula,bindings)}
        checked_source(source)
        base_sources.append(source)
    for out in outputs:
        term = updates[out['var']]
        require(type(term) is dict and vars_in(term) <= set([n]) | keys,
                'CI_UPDATE_OUTSIDE_OLD_SCOPE')
        require(all(type(x) is dict for x in (term,)), 'CI_UPDATE_NOT_TERM')
    next_n = {'op':'add','args':[{'op':'var','name':n},
                                 {'op':'num','sort':nsort,'value':stride}]}
    next_bindings = {n:next_n, **updates}
    consequent = replace(formula,next_bindings)
    guard = {'op':'ge','args':[{'op':'var','name':n},
                              {'op':'num','sort':nsort,'value':start}]}
    antecedent = formula if not start else {'op':'and','args':[guard,deepcopy(formula)]}
    step_formula = {'op':'implies','args':[antecedent,consequent]}
    for o in reversed(outputs):
        step_formula = {'op':'forall','var':o['var'],'sort':o['sort'],'body':step_formula}
    step_formula = {'op':'forall','var':n,'sort':nsort,'body':step_formula}
    step_source = {**frame,'statement':step_formula}
    checked_source(step_source)
    # Check exact types including updates inside the independently derived step.
    replay_semantics(step_source,compile_goal(step_source))
    return base_sources,step_source


def verify(certificate,engine):
    exact(certificate, {'schema','target','start','stride','bases','updates',
                        'base_proofs','step_proof','checker_sha256','claim'},'CI_CERT_FIELDS')
    require(certificate['schema'] == CERT and certificate['claim'] == 'PROVED',
            'CI_CERT_SCHEMA_OR_CLAIM')
    current = sha256(Path(__file__).read_bytes()).hexdigest()
    require(certificate['checker_sha256'] == current, 'CI_CHECKER_SOURCE_STALE')
    goals,step = obligations(certificate['target'],certificate['start'],
                             certificate['stride'],certificate['bases'],
                             certificate['updates'])
    proofs = certificate['base_proofs']
    require(type(proofs) is list and len(proofs) == len(goals), 'CI_MISSING_BASE_PROOFS')
    for proof,goal in zip(proofs,goals):
        require_ram()
        require(proof_source(proof) == goal, 'CI_BASE_PROOF_SOURCE_CHANGED')
        replay = replay_proof(proof,engine)
        require(replay.get('mathematical_disposition') == 'PROVED', 'CI_BASE_PROOF_NOT_PROVED')
    require(proof_source(certificate['step_proof']) == step, 'CI_STEP_PROOF_SOURCE_CHANGED')
    replay = replay_proof(certificate['step_proof'],engine)
    require(replay.get('mathematical_disposition') == 'PROVED', 'CI_STEP_PROOF_NOT_PROVED')
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'trusted_rule':'CONSTRUCTIVE_WELL_FOUNDED_STRIDE_INDUCTION',
            'exact_goal_sha256':digest(certificate['target']),
            'residue_bases_independently_proved':len(goals),
            'universal_update_independently_proved':True,
            'executable_recurrence_certified':True,
            'source_current_at_replay':True,
            'external_lean_verified':False}
