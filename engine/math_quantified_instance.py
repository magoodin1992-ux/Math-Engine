"""Manually invoked producer and goal-directed syntactic matcher.

The matcher supplies *candidate* substitutions only. Independently replayed
universal-instantiation certificate rules are in the separate checker module.
An unsuccessful match returns an exact OPEN goal, never REFUTED.
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
from math_goal_ir import compile_goal, digest, canonical
from math_arithmetic_semantics import replay_semantics
from math_memory_guard import require_ram
from math_quantified_instance_checker import (CERT, verify, derive, source_of,
                                               need, exact)

REQUEST='MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_REQUEST_V1'
INFER='MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_INFER_V1'
RESULT='MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_RESULT_V1'


def _certificate(proof,variable,sort,term,guard,target,engine):
    need(derive(source_of(proof),variable,sort,term,guard)==target,
         'QA04B_INSTANCE_REQUEST_TARGET_MISMATCH')
    cert={'schema':CERT,'source_certificate':proof,'variable':variable,'sort':sort,
          'term':term,'guard':guard,'target':target,
          'checker_sha256':sha256(Path(__import__('math_quantified_instance_checker').__file__).read_bytes()).hexdigest(),
          'claim':'PROVED'}
    return cert,verify(cert,engine)


def prove(request,engine):
    exact(request,{'schema','source_certificate','variable','sort','term','guard','target'},
          'QA04B_INSTANCE_REQUEST_FIELDS')
    need(request['schema']==REQUEST,'QA04B_INSTANCE_REQUEST_SCHEMA')
    cert,replay=_certificate(request['source_certificate'],request['variable'],
          request['sort'],request['term'],request['guard'],request['target'],engine)
    return {'schema':RESULT,'mathematical_disposition':'PROVED',
            'certificate':cert,'replay':replay,'automated_background_execution':False}


def unify(source,target,original,inner_bound=None,candidate=None):
    """Syntactic (not trusted) term-pattern inference, binder-sensitive."""
    inner_bound=set() if inner_bound is None else inner_bound
    if type(source) is dict and source.get('op')=='var' and source.get('name')==original and original not in inner_bound:
        if type(target) is not dict:
            raise ValueError('QA04B_INFER_BAD_TERM_PATTERN')
        if candidate is None:
            return target
        need(candidate==target,'QA04B_INFER_INCONSISTENT_SUBSTITUTION')
        return candidate
    if type(source) is list:
        need(type(target) is list and len(source)==len(target),
             'QA04B_INFER_LIST_MISMATCH')
        for x,y in zip(source,target):
            candidate=unify(x,y,original,inner_bound,candidate)
        return candidate
    if type(source) is dict:
        need(type(target) is dict and set(source)==set(target),
             'QA04B_INFER_STRUCTURE_MISMATCH')
        if source.get('op') in ('forall','exists'):
            need(source['var']==target['var'] and source['sort']==target['sort'] and
                 source['op']==target['op'], 'QA04B_INFER_NESTED_BINDER_MISMATCH')
            for key in source:
                if key in ('body','domain'):
                    subenv = (inner_bound|{source['var']}) if key=='body' else inner_bound
                    candidate=unify(source[key],target[key],original,subenv,candidate)
                elif source[key]!=target[key]:
                    raise ValueError('QA04B_INFER_NESTED_BINDER_ALTERED')
            return candidate
        for key in source:
            candidate=unify(source[key],target[key],original,inner_bound,candidate)
        return candidate
    need(source==target,'QA04B_INFER_ATOMIC_MISMATCH')
    return candidate


def infer(request,engine):
    exact(request,{'schema','target','proofs'},'QA04B_INFER_REQUEST_FIELDS')
    need(request['schema']==INFER and type(request['proofs']) is list,
         'QA04B_INFER_REQUEST_SCHEMA')
    target=request['target']; replay_semantics(target,compile_goal(target))
    claim=target['statement']
    need(type(claim) is dict and claim.get('op')=='forall',
         'QA04B_INFER_TARGET_NOT_UNIVERSAL')
    options=[(claim['body'],None)]
    if type(claim['body']) is dict and claim['body'].get('op')=='implies':
        options.append((claim['body']['args'][1],claim['body']['args'][0]))
    considered=0
    for proof in request['proofs']:
        require_ram()
        src=source_of(proof)
        head=src['statement']
        if not (type(head) is dict and head.get('op')=='forall'):
            continue
        considered+=1
        for subtree,guard in options:
            try:
                t=unify(head['body'],subtree,head['var'])
                if t is None:
                    continue
                # A failed candidate is only a syntactic mismatch. Once
                # the exact target matches, a source replay error is a TRUST
                # failure and must never be silently swallowed by search.
                if derive(src,claim['var'],claim['sort'],t,guard)!=target:
                    continue
            except ValueError:
                continue
            cert,replay=_certificate(proof,claim['var'],claim['sort'],t,guard,target,engine)
            return {'schema':RESULT,'mathematical_disposition':'PROVED',
                    'certificate':cert,'replay':replay,
                    'discovery':'BINDER_SENSITIVE_TERM_PATTERN_MATCH',
                    'matched_checked_sources':considered,
                    'automated_background_execution':False}
    return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
            'exact_root_sha256':digest(target),
            'open_obligations':['NO_CERTIFIED_UNIVERSAL_INSTANTIATION_MATCHES_EXACT_TARGET'],
            'matched_checked_sources':considered,
            'not_a_refutation':True,'automatic_background_execution':False}
