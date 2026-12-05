"""QA04b: finite-basis, goal-directed arithmetic proof-obligation reduction.

Single explicit foreground request.  Inference closure is finite: a new fact is
only a subformula of a checked source or the requested conjunction, never an
invented theorem.  Search is NOT proof authority.  `verify` independently
replays the complete returned DAG using fixed trusted inference rules.

This is sound for typed closed interpreted-arithmetic sources; it is complete
only for the positive AND/IMPLIES *closure of the supplied certified basis*,
not for general first-order consequence or automatic mathematical discovery.
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest, canonical
from math_arithmetic_semantics import replay_semantics
from math_arithmetic_sequent import _source as certified_source, _check as certified_check
from math_cross_theory_conjunction import closed_formula
from math_memory_guard import require_ram
from math_presburger_qe import solve as presburger_solve
from math_presburger_qe_checker import verify as presburger_check
from math_rational_qe import solve as rational_solve
from math_rational_qe_checker import verify as rational_check

REQUEST = 'MATH_ENGINE_QA04B_GOAL_REDUCTION_REQUEST_V1'
CERT = 'MATH_ENGINE_QA04B_GOAL_REDUCTION_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04B_GOAL_REDUCTION_REPLAY_V1'
RESULT = 'MATH_ENGINE_QA04B_GOAL_REDUCTION_RESULT_V1'
ARITHMETIC = {'integer', 'natural', 'positive_integer', 'rational'}


def _need(condition, code):
    if not condition:
        raise ValueError(code)


def _exact(obj, fields, code):
    _need(type(obj) is dict and set(obj) == set(fields), code)


def _typed(source):
    compiled = compile_goal(source)
    replay_semantics(source, compiled)
    _need(not compiled['semantics']['parameters'] and not source['parameters'],
          'QA04B_REDUCTION_REQUIRES_CLOSED_FORMULA')
    _need(not source['definitions'], 'QA04B_REDUCTION_EXPLICIT_DEFINITION_BRIDGE_REQUIRED')
    _need(not any(source['signature'][k] for k in ('constants', 'functions', 'predicates')),
          'QA04B_REDUCTION_UNINTERPRETED_SYMBOLS_NOT_ALLOWED')
    _need(all(k in ARITHMETIC for k in source['signature']['sorts'].values()),
          'QA04B_REDUCTION_INTERPRETED_ARITHMETIC_ONLY')
    return closed_formula(source), source['signature']['sorts']


def _combine_sorts(sorts, other):
    for name, kind in other.items():
        _need(name not in sorts or sorts[name] == kind,
              'QA04B_REDUCTION_SORT_NAME_COLLISION')
        sorts[name] = kind


def _key(formula):
    return canonical(formula)


def _checker_hash():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def _leaf(proof, engine):
    source = certified_source(proof)
    formula, sorts = _typed(source)
    replay = certified_check(proof, engine)
    _need(replay.get('mathematical_disposition') == 'PROVED',
          'QA04B_REDUCTION_SOURCE_NOT_CURRENTLY_PROVED')
    return formula, sorts


def _check_steps(steps, engine):
    _need(type(steps) is list and len(steps) > 0, 'QA04B_REDUCTION_EMPTY_DAG')
    conclusions = []
    dependencies = []
    sorts = {}
    for i, step in enumerate(steps):
        require_ram()
        _need(type(step) is dict, 'QA04B_REDUCTION_INVALID_STEP')
        rule = step.get('rule')
        if rule == 'LEAF':
            _exact(step, {'rule', 'proof'}, 'QA04B_REDUCTION_LEAF_FIELDS')
            formula, leaf_sorts = _leaf(step['proof'], engine)
            _combine_sorts(sorts, leaf_sorts)
            parents = ()
        elif rule == 'AND_ELIM':
            _exact(step, {'rule', 'parent', 'index'}, 'QA04B_REDUCTION_AND_ELIM_FIELDS')
            parent, index = step['parent'], step['index']
            _need(type(parent) is int and 0 <= parent < i and type(index) is int,
                  'QA04B_REDUCTION_BAD_PROOF_REFERENCE')
            source = conclusions[parent]
            _need(source.get('op') == 'and' and type(source.get('args')) is list and
                  0 <= index < len(source['args']), 'QA04B_REDUCTION_INVALID_CONJUNCTION_PROJECTION')
            formula = source['args'][index]
            parents = (parent,)
        elif rule == 'AND_INTRO':
            _exact(step, {'rule', 'parents'}, 'QA04B_REDUCTION_AND_INTRO_FIELDS')
            ids = step['parents']
            _need(type(ids) is list and len(ids) >= 2 and
                  all(type(j) is int and 0 <= j < i for j in ids),
                  'QA04B_REDUCTION_BAD_CONJUNCTION_PREMISE')
            formula = {'op': 'and', 'args': [conclusions[j] for j in ids]}
            parents = tuple(ids)
        elif rule == 'MP':
            _exact(step, {'rule', 'antecedent', 'implication'}, 'QA04B_REDUCTION_MP_FIELDS')
            a, p = step['antecedent'], step['implication']
            _need(type(a) is int and type(p) is int and 0 <= a < i and 0 <= p < i,
                  'QA04B_REDUCTION_BAD_MP_PREMISES')
            implication = conclusions[p]
            _need(implication.get('op') == 'implies' and
                  type(implication.get('args')) is list and len(implication['args']) == 2 and
                  implication['args'][0] == conclusions[a],
                  'QA04B_REDUCTION_UNPROVED_ANTECEDENT')
            formula = implication['args'][1]
            parents = (a, p)
        else:
            raise ValueError('QA04B_REDUCTION_UNREGISTERED_INFERENCE_RULE')
        conclusions.append(formula)
        dependencies.append(parents)
    return conclusions, dependencies, sorts


def verify(certificate, engine):
    _exact(certificate, {'schema', 'target', 'steps', 'root', 'checker_sha256', 'claim'},
           'QA04B_REDUCTION_CERT_FIELDS')
    _need(certificate['schema'] == CERT and certificate['claim'] == 'PROVED',
          'QA04B_REDUCTION_CERT_SCHEMA')
    _need(certificate['checker_sha256'] == _checker_hash(),
          'QA04B_REDUCTION_CHECKER_SOURCE_STALE')
    target_formula, target_sorts = _typed(certificate['target'])
    conclusions, parents, source_sorts = _check_steps(certificate['steps'], engine)
    _combine_sorts(source_sorts, target_sorts)
    root = certificate['root']
    _need(type(root) is int and root == len(conclusions)-1,
          'QA04B_REDUCTION_ROOT_MUST_BE_FINAL_STEP')
    _need(conclusions[root] == target_formula,
          'QA04B_REDUCTION_EXACT_QUANTIFIED_TARGET_MISMATCH')
    reachable = set()
    stack = [root]
    while stack:
        node = stack.pop()
        if node not in reachable:
            reachable.add(node)
            stack.extend(parents[node])
    _need(len(reachable) == len(parents),
          'QA04B_REDUCTION_UNUSED_OR_UNCHECKED_PROOF_STEP')
    return {'schema': REPLAY, 'mathematical_disposition': 'PROVED',
            'target_sha256': digest(certificate['target']),
            'trusted_inferences': len(conclusions),
            'all_proof_leaves_replayed_current': True,
            'all_intermediate_obligations_discharged': True,
            'exact_quantifier_and_sort_scope_preserved': True,
            'no_unproved_theorem_or_implicit_premise': True,
            'external_lean_verified': False}


def _prune(steps, root):
    reachable = set()
    def visit(j):
        if j in reachable:
            return
        reachable.add(j)
        s = steps[j]
        if s['rule'] == 'AND_ELIM':
            visit(s['parent'])
        elif s['rule'] == 'AND_INTRO':
            for k in s['parents']:
                visit(k)
        elif s['rule'] == 'MP':
            visit(s['antecedent']); visit(s['implication'])
    visit(root)
    order = sorted(reachable)
    remap = {old: new for new, old in enumerate(order)}
    kept = []
    for old in order:
        s = dict(steps[old])
        if s['rule'] == 'AND_ELIM':
            s['parent'] = remap[s['parent']]
        elif s['rule'] == 'AND_INTRO':
            s['parents'] = [remap[k] for k in s['parents']]
        elif s['rule'] == 'MP':
            s['antecedent'] = remap[s['antecedent']]
            s['implication'] = remap[s['implication']]
        kept.append(s)
    return kept, remap[root]


def _arithmetic_candidate(formula, sorts):
    """Use an existing certified decision procedure for a missing subgoal.

    Never turn a failed or unsupported proof attempt into a refutation.
    Only genuinely PROVED leaf certificates can enter the inference DAG.
    """
    used = set()
    pending = [formula]
    while pending:
        node = pending.pop()
        if type(node) is list:
            pending.extend(node)
        elif type(node) is dict:
            if type(node.get('sort')) is str:
                used.add(node['sort'])
            if node.get('op') == 'cast' and type(node.get('to')) is str:
                used.add(node['to'])
            pending.extend(node.values())
    if not used or not used <= set(sorts):
        return None
    subset = {name: sorts[name] for name in sorted(used)}
    kinds = set(subset.values())
    if kinds == {'rational'}:
        solver, checker = rational_solve, rational_check
    elif kinds <= {'integer', 'natural', 'positive_integer'}:
        solver, checker = presburger_solve, presburger_check
    else:
        return None
    source = {'schema': IR,
              'signature': {'sorts': subset, 'constants': {},
                            'functions': {}, 'predicates': {}},
              'definitions': {}, 'parameters': {}, 'assumptions': {},
              'statement': formula}
    try:
        cert = solver(source)
        replay = checker(cert)
    except (ValueError, TypeError, OverflowError) as error:
        if 'RESOURCE_DEFERRED' in str(error):
            raise
        return None
    return cert if replay.get('mathematical_disposition') == 'PROVED' else None


def _backward_needs(wanted, formulas):
    """Discover candidate obligations from *proved* source implications."""
    encountered = set()
    pending = [wanted]
    demands = []
    while pending:
        require_ram()
        target = pending.pop()
        key = _key(target)
        if key in encountered:
            continue
        encountered.add(key)
        if target.get('op') == 'and':
            pending.extend(target['args'])
        for known in formulas:
            if known.get('op') == 'implies' and known['args'][1] == target:
                pending.append(known['args'][0])
        demands.append(target)
    return demands


def _required_conjunctions(wanted, formulas):
    """Every nested AND prerequisite needed by a certified implication/goal."""
    pending = [wanted]
    pending.extend(f['args'][0] for f in formulas if f.get('op') == 'implies')
    identified = set()
    while pending:
        formula = pending.pop()
        if formula.get('op') != 'and':
            continue
        key = _key(formula)
        if key in identified:
            continue
        identified.add(key)
        yield formula
        pending.extend(formula['args'])


def reduce(request, engine):
    _need(type(request) is dict and set(request) in (
          {'schema', 'target', 'proofs'},
          {'schema', 'target', 'proofs', 'auto_discharge'}),
          'QA04B_REDUCTION_REQUEST_FIELDS')
    _need(request['schema'] == REQUEST and type(request['proofs']) is list and
          type(request.get('auto_discharge', False)) is bool,
          'QA04B_REDUCTION_REQUEST_SCHEMA')
    wanted, goal_sorts = _typed(request['target'])
    seen = {}
    formulas = []
    steps = []
    basis_sorts = dict(goal_sorts)

    def append(formula, step):
        key = _key(formula)
        if key in seen:
            return seen[key], False
        idx = len(steps)
        seen[key] = idx
        formulas.append(formula)
        steps.append(step)
        return idx, True

    for proof in request['proofs']:
        require_ram()
        f, sorts = _leaf(proof, engine)
        _combine_sorts(basis_sorts, sorts)
        append(f, {'rule': 'LEAF', 'proof': proof})

    goal_key = _key(wanted)
    attempted = set()
    while goal_key not in seen:
        changed = False
        initial_count = len(formulas)
        for pos in range(initial_count):
            require_ram()
            f = formulas[pos]
            if f.get('op') == 'and':
                for j, part in enumerate(f['args']):
                    _, new = append(part, {'rule': 'AND_ELIM', 'parent': pos, 'index': j})
                    changed |= new
        if request.get('auto_discharge', False):
            for obligation in _backward_needs(wanted, formulas):
                k = _key(obligation)
                if k in seen or k in attempted or k == goal_key:
                    continue
                attempted.add(k)
                proof = _arithmetic_candidate(obligation, basis_sorts)
                if proof is not None:
                    _, new = append(obligation, {'rule': 'LEAF', 'proof': proof})
                    changed |= new
        for conjunction in _required_conjunctions(wanted, formulas):
            parts = [_key(part) for part in conjunction['args']]
            if all(k in seen for k in parts):
                _, new = append(conjunction, {'rule': 'AND_INTRO',
                                              'parents': [seen[k] for k in parts]})
                changed |= new
        for pos in range(len(formulas)):
            require_ram()
            f = formulas[pos]
            if f.get('op') != 'implies':
                continue
            antecedent, consequent = f['args']
            k = _key(antecedent)
            if k in seen:
                _, new = append(consequent, {'rule': 'MP',
                                              'antecedent': seen[k], 'implication': pos})
                changed |= new
        if not changed:
            break

    if goal_key not in seen:
        # This is an obligation graph, not a speculative proof certificate.
        # Descend through the *checked* implication and conjunction sources,
        # never through a merely guessed theorem or absent inference rule.
        def open_node(formula, ancestry):
            key = _key(formula)
            if key in seen:
                return {'goal': formula, 'status': 'DISCHARGED'}
            if key in ancestry:
                return {'goal': formula, 'status': 'CYCLIC_DEPENDENCY_OPEN'}
            variants = []
            if formula.get('op') == 'and':
                variants.append({'rule': 'AND_INTRO', 'requires': [
                    open_node(part, ancestry | {key}) for part in formula['args']]})
            for proven in formulas:
                if proven.get('op') == 'implies' and proven['args'][1] == formula:
                    variants.append({'rule': 'MODUS_PONENS', 'requires': [
                        open_node(proven['args'][0], ancestry | {key})]})
            return {'goal': formula, 'status': 'OPEN',
                    'alternatives': variants,
                    'reason': ('UNDISCHARGED_CERTIFIED_PREMISE' if variants else
                               'NO_CERTIFIED_LEMMA_OR_RULE_DISCHARGES_GOAL')}
        return {'schema': RESULT, 'mathematical_disposition': 'UNRESOLVED',
                'exact_root_sha256': digest(request['target']),
                'open_obligations': [open_node(wanted, set())],
                'proof_authority': {'replay_accepted': False},
                'finite_basis_saturated': True,
                'not_a_counterexample_or_global_unprovability_claim': True}

    kept, root = _prune(steps, seen[goal_key])
    certificate = {'schema': CERT, 'target': request['target'], 'steps': kept,
                   'root': root, 'checker_sha256': _checker_hash(), 'claim': 'PROVED'}
    replay = verify(certificate, engine)
    return {'schema': RESULT, 'mathematical_disposition': 'PROVED',
            'certificate': certificate, 'replay': replay,
            'discovered_and_discharged_intermediate_obligations': sum(
                s['rule'] != 'LEAF' for s in kept),
            'automatic_background_execution': False}
