"""QA04b general *structural* proof composition over interpreted arithmetic.

Trusted local inference rules: conjunction elimination, modus ponens. Each
premise must be a currently independently replayable registered arithmetic
proof, never an unverified asserted formula or a solver status bit. Semantic
identities are exact typed ASTs; no implicit instantiation/coercion/renaming.
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_memory_guard import require_ram
from math_cross_theory_conjunction import (exact_source as registered_source,
                                           checked as registered_check,
                                           closed_formula)

REQUEST = 'MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_REQUEST_V1'
CERT = 'MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_REPLAY_V1'
RESULT = 'MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_RESULT_V1'
RULES = ('AND_ELIM', 'MODUS_PONENS')


def _exact(obj, names, reason):
    if type(obj) is not dict or set(obj) != set(names):
        raise ValueError(reason)


def _source(proof):
    if type(proof) is dict and proof.get('schema') == CERT:
        return proof['target']
    return registered_source(proof)


def _check(proof, engine):
    if type(proof) is dict and proof.get('schema') == CERT:
        return verify(proof, engine)
    return registered_check(proof, engine)


def derive(rule, premises, index=None):
    if rule not in RULES or type(premises) is not list:
        raise ValueError('QA04B_SEQUENT_RULE_OR_PREMISES_INVALID')
    if rule == 'AND_ELIM' and (len(premises) != 1 or type(index) is not int):
        raise ValueError('QA04B_SEQUENT_PROJECTION_ARITY_OR_INDEX')
    if rule == 'MODUS_PONENS' and (len(premises) != 2 or index is not None):
        raise ValueError('QA04B_SEQUENT_MP_ARITY_OR_INDEX')
    sorts = {}
    proven = []
    for premise in premises:
        require_ram()
        source = _source(premise)
        if type(source) is not dict:
            raise ValueError('QA04B_SEQUENT_MISSING_SOURCE')
        compiled = compile_goal(source)
        replay_semantics(source, compiled)
        if compiled['semantics']['parameters'] or source['definitions']:
            raise ValueError('QA04B_SEQUENT_UNCLOSED_OR_DEFINED_SOURCE')
        for group in ('constants', 'functions', 'predicates'):
            if source['signature'][group]:
                raise ValueError('QA04B_SEQUENT_UNINTERPRETED_SYMBOLS')
        for sort, kind in source['signature']['sorts'].items():
            if kind not in ('natural', 'integer', 'positive_integer', 'rational'):
                raise ValueError('QA04B_SEQUENT_NONARITHMETIC_SORT')
            if sort in sorts and sorts[sort] != kind:
                raise ValueError('QA04B_SEQUENT_SORT_COLLISION')
            sorts[sort] = kind
        proven.append(closed_formula(source))
    if rule == 'AND_ELIM':
        root = proven[0]
        if root.get('op') != 'and' or not isinstance(root.get('args'), list) or not (0 <= index < len(root['args'])):
            raise ValueError('QA04B_SEQUENT_NOT_A_CONJUNCTION_OR_INDEX_INVALID')
        conclusion = root['args'][index]
    else:
        antecedent, implication = proven
        if implication.get('op') != 'implies' or implication.get('args') is None or len(implication['args']) != 2:
            raise ValueError('QA04B_SEQUENT_SECOND_PREMISE_NOT_IMPLICATION')
        if implication['args'][0] != antecedent:
            raise ValueError('QA04B_SEQUENT_MP_UNDISCHARGED_ANTECEDENT')
        conclusion = implication['args'][1]
    target = {'schema': IR,
              'signature': {'sorts': sorts, 'constants': {}, 'functions': {}, 'predicates': {}},
              'definitions': {}, 'parameters': {}, 'assumptions': {},
              'statement': conclusion}
    compiled = compile_goal(target)
    replay_semantics(target, compiled)
    if compiled['semantics']['parameters']:
        raise ValueError('QA04B_SEQUENT_UNCLOSED_CONCLUSION')
    return target


def verify(cert, engine):
    _exact(cert, {'schema', 'rule', 'premises', 'index', 'target', 'checker_sha256', 'claim'},
           'QA04B_SEQUENT_CERT_FIELDS')
    if cert['schema'] != CERT or cert['claim'] != 'PROVED':
        raise ValueError('QA04B_SEQUENT_CERT_INVALID')
    current = sha256(Path(__file__).read_bytes()).hexdigest()
    if cert['checker_sha256'] != current:
        raise ValueError('QA04B_SEQUENT_CHECKER_SOURCE_STALE')
    reconstructed = derive(cert['rule'], cert['premises'], cert['index'])
    if cert['target'] != reconstructed:
        raise ValueError('QA04B_SEQUENT_TARGET_OR_SCOPE_ALTERED')
    dependencies = []
    for item in cert['premises']:
        require_ram()
        verdict = _check(item, engine)
        if verdict.get('mathematical_disposition') != 'PROVED':
            raise ValueError('QA04B_SEQUENT_UNPROVED_OR_REVOKED_PREMISE')
        dependencies.append(digest(_source(item)))
    return {'schema': REPLAY, 'mathematical_disposition': 'PROVED',
            'trusted_rule': cert['rule'], 'target_sha256': digest(reconstructed),
            'premise_source_sha256': dependencies,
            'all_premises_independently_replayed_now': True,
            'exact_typed_arithmetic_scope': True,
            'no_implicit_coercion_or_axiom': True, 'lean_kernel_verified': False}


def prove(request, engine):
    _exact(request, {'schema', 'rule', 'premises', 'index', 'target'},
           'QA04B_SEQUENT_REQUEST_FIELDS')
    if request['schema'] != REQUEST:
        raise ValueError('QA04B_SEQUENT_REQUEST_SCHEMA')
    target = derive(request['rule'], request['premises'], request['index'])
    if request['target'] != target:
        raise ValueError('QA04B_SEQUENT_REQUEST_TARGET_MISMATCH')
    certificate = {'schema': CERT, 'rule': request['rule'],
                   'premises': request['premises'], 'index': request['index'],
                   'target': target, 'checker_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
                   'claim': 'PROVED'}
    replay = verify(certificate, engine)
    return {'schema': RESULT, 'mathematical_disposition': 'PROVED',
            'certificate': certificate, 'replay': replay}
