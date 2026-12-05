"""Proof-authoritative, capture-safe universal instantiation over interpreted sorts.

A currently checked closed source theorem `forall x:S in D, P(x)` entails
`forall k:T, (G(k) and membership(t(k),D)) -> P(t(k))` whenever t is a
*total, well-sorted arithmetic term* of sort S with free variables only k.
This rule is independent of the producer's pattern unifier and works for
nonlinear formulas and nested/alternating quantifiers in the source body.

No unproved universal introduction: the source already proves P for every S,
and T quantification is sound because t is defined on every T element. A
finite domain is preserved as an explicit membership antecedent, never dropped.
"""
from __future__ import annotations
from copy import deepcopy
from hashlib import sha256
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest, name
from math_arithmetic_semantics import replay_semantics
from math_arithmetic_sequent import _source as existing_source, _check as existing_check
from math_arithmetic_goal_reduction import CERT as REDUCE_CERT, verify as check_reduction
from math_memory_guard import require_ram

CERT = 'MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_REPLAY_V1'
NUMERIC = {'integer', 'natural', 'positive_integer', 'rational'}


def need(test, code):
    if not test:
        raise ValueError(code)


def exact(obj, fields, code):
    need(type(obj) is dict and set(obj) == set(fields), code)


def source_of(proof):
    if type(proof) is dict and proof.get('schema') == REDUCE_CERT:
        return proof['target']
    return existing_source(proof)


def replay_proof(proof, engine):
    if type(proof) is dict and proof.get('schema') == REDUCE_CERT:
        return check_reduction(proof, engine)
    return existing_check(proof, engine)


def typed(source):
    comp = compile_goal(source)
    replay_semantics(source, comp)
    need(not source['parameters'] and not comp['semantics']['parameters'],
         'QA04B_INSTANCE_OPEN_PARAMETERS')
    # An explicitly proved theorem relative to named CLOSED assumptions may
    # be instantiated under precisely those same assumptions. Neither the
    # premise names nor their formulas may be dropped or strengthened.
    need(not source['definitions'],
         'QA04B_INSTANCE_NEEDS_EXPANDED_THEOREM')
    need(not any(source['signature'][k] for k in ('constants','functions','predicates')),
         'QA04B_INSTANCE_UNINTERPRETED_SOURCE')
    need(all(s in NUMERIC for s in source['signature']['sorts'].values()),
         'QA04B_INSTANCE_NONARITHMETIC_SOURCE')
    return source


def nested_names(value, result):
    if type(value) is list:
        for part in value:
            nested_names(part, result)
    elif type(value) is dict:
        if value.get('op') in ('forall','exists'):
            result.add(value['var'])
        for part in value.values():
            nested_names(part, result)


def substitute(value, bound, term, shadowed=False):
    require_ram()
    if type(value) is list:
        return [substitute(x, bound, term, shadowed) for x in value]
    if type(value) is not dict:
        return value
    if value.get('op') == 'var' and value.get('name') == bound and not shadowed:
        return deepcopy(term)
    if value.get('op') in ('forall','exists'):
        # Domain members are evaluated in the OUTER lexical environment;
        # a shadowing inner quantifier applies only to its own body.
        return {**{k:deepcopy(v) for k,v in value.items() if k not in ('body','domain')},
                'body':substitute(value['body'],bound,term,shadowed or value['var']==bound),
                **({'domain':substitute(value['domain'],bound,term,shadowed)}
                   if 'domain' in value else {})}
    return {key:substitute(part,bound,term,shadowed) for key,part in value.items()}


def derive(source, variable, sort, term, guard):
    typed(source)
    first=source['statement']
    need(type(first) is dict and first.get('op')=='forall' and
         set(first) in ({'op','var','sort','body'}, {'op','var','sort','body','domain'}),
         'QA04B_INSTANCE_SOURCE_NOT_UNIVERSAL')
    need(name(variable) and type(sort) is str and
         source['signature']['sorts'].get(sort) in NUMERIC,
         'QA04B_INSTANCE_NEW_BINDER_OR_SORT')
    bound=set()
    nested_names(source['statement'],bound)
    need(variable not in bound and variable!=first['var'],
         'QA04B_INSTANCE_CAPTURE_RISK_NEW_BINDER_NOT_FRESH')
    old_sort=first['sort']
    need(old_sort in source['signature']['sorts'], 'QA04B_INSTANCE_SOURCE_SORT')
    kind=source['signature']['sorts'][old_sort]
    literal = ([1,1] if kind=='rational' else 1) if kind=='positive_integer' else (
              [0,1] if kind=='rational' else 0)
    # Typecheck t in an independent binder-only context. This guarantees t
    # cannot capture any inner variable or depend on a future existential.
    base={k:deepcopy(source[k]) for k in ('schema','signature','definitions','parameters','assumptions')}
    eq={'op':'eq','args':[deepcopy(term),{'op':'num','sort':old_sort,'value':literal}]}
    check={**base,'statement':{'op':'forall','var':variable,'sort':sort,'body':eq}}
    compile_goal(check)
    replay_semantics(check,compile_goal(check))
    if guard is not None:
        g={**base,'statement':{'op':'forall','var':variable,'sort':sort,'body':guard}}
        replay_semantics(g,compile_goal(g))
    body=substitute(first['body'],first['var'],term)
    domain=first.get('domain')
    members=None
    if domain is not None:
        need(type(domain) is dict and set(domain)=={'members'},
             'QA04B_INSTANCE_UNINTERPRETED_DOMAIN_PREDICATE')
        members=domain['members']
        need(type(members) is list, 'QA04B_INSTANCE_FINITE_DOMAIN_SHAPE')
    premise=[]
    if guard is not None:
        premise.append(deepcopy(guard))
    if members is not None:
        equalities=[{'op':'eq','args':[deepcopy(term),deepcopy(member)]} for member in members]
        premise.append(({'op':'false'} if not equalities else equalities[0]
                        if len(equalities)==1 else {'op':'or','args':equalities}))
    if premise:
        condition=premise[0] if len(premise)==1 else {'op':'and','args':premise}
        body={'op':'implies','args':[condition,body]}
    target={**base,'statement':{'op':'forall','var':variable,'sort':sort,'body':body}}
    replay_semantics(target,compile_goal(target))
    return target


def verify(cert, engine):
    exact(cert,{'schema','source_certificate','variable','sort','term','guard',
                'target','checker_sha256','claim'},'QA04B_INSTANCE_CERT_FIELDS')
    need(cert['schema']==CERT and cert['claim']=='PROVED', 'QA04B_INSTANCE_SCHEMA')
    need(cert['checker_sha256']==sha256(Path(__file__).read_bytes()).hexdigest(),
         'QA04B_INSTANCE_STALE_CHECKER')
    proof=cert['source_certificate']
    expected=derive(source_of(proof),cert['variable'],cert['sort'],cert['term'],cert['guard'])
    need(expected==cert['target'], 'QA04B_INSTANCE_TARGET_OR_QUANTIFIER_FORGED')
    state=replay_proof(proof,engine)
    need(state.get('mathematical_disposition')=='PROVED',
         'QA04B_INSTANCE_SOURCE_UNPROVED_OR_REVOKED')
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'source_sha256':digest(source_of(proof)),
            'target_sha256':digest(expected),
            'trusted_rule':'TOTAL_TYPED_UNIVERSAL_INSTANTIATION',
            'source_proof_replayed_at_current_authority':True,
            'named_premises_preserved_exactly':True,
            'premise_relative_when_named_assumptions_present':bool(expected['assumptions']),
            'finite_domain_restriction_preserved_as_guard':True,
            'no_binder_capture_or_untyped_coercion':True,
            'external_lean_verified':False}
