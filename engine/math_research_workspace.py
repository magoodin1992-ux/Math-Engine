"""ME-F09: bounded, foreground-only, source-pinned mathematical research checkpoints.

This is deliberately not an alternative solver, autonomous scheduler, or proof
checker. All mathematical conclusions come from MathEngine.solve and independent
MathEngine.verify. A checkpoint is caller-owned untrusted search state; a SHA-256
checksum detects accidental changes, NOT authenticity or mathematical truth.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

from math_cipher.research_goal import TASK as NATIVE_TASK, FRONTIER as NATIVE_FRONTIER
from math_cipher import research_goal
from math_public_contract import contract

REQUEST = 'MATH_ENGINE_F09_RESEARCH_STEP_REQUEST_V1'
INSPECT = 'MATH_ENGINE_F09_RESEARCH_INSPECT_REQUEST_V1'
CHECKPOINT = 'MATH_ENGINE_F09_RESEARCH_CHECKPOINT_V1'
AUDIT = 'MATH_ENGINE_F09_CHECKPOINT_AUDIT_V1'
MAX_BUDGET = 512
MAX_ALLOCATED = 8192
MAX_ATTEMPTS = 32
MAX_STATE_BYTES = 180_000


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode('utf-8')


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def source():
    root = Path(__file__).resolve().parent
    ledger = root / 'knowledge' / 'MATH_ENGINE_SHARED_LEDGER.sqlite'
    return {
        'workspace_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'native_research_sha256': hashlib.sha256((root / 'math_cipher' / 'research_goal.py').read_bytes()).hexdigest(),
        'shared_ledger_sha256': hashlib.sha256(ledger.read_bytes()).hexdigest(),
    }


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def check_checkpoint(checkpoint, goal):
    require(type(checkpoint) is dict and set(checkpoint) ==
            {'schema', 'goal_sha256', 'source', 'attempts', 'total_allocated_budget',
             'last_disposition', 'frontier', 'verified_node_count', 'history', 'sha256'},
            'F09_CHECKPOINT_FIELDS')
    require(checkpoint['schema'] == CHECKPOINT, 'F09_CHECKPOINT_SCHEMA')
    require(digest(goal) == checkpoint['goal_sha256'], 'F09_GOAL_MISMATCH')
    require(checkpoint['source'] == source(), 'F09_SOURCE_STALE')
    require(type(checkpoint['attempts']) is int and
            1 <= checkpoint['attempts'] <= MAX_ATTEMPTS,
            'F09_ATTEMPTS_INVALID')
    require(type(checkpoint['total_allocated_budget']) is int and
            1 <= checkpoint['total_allocated_budget'] <= MAX_ALLOCATED,
            'F09_BUDGET_TOTAL_INVALID')
    require(checkpoint['last_disposition'] in
            ('PROVED','REFUTED','VERIFIED_SCOPED','RESOURCE_DEFERRED','UNRESOLVED'),
            'F09_DISPOSITION_INVALID')
    require(type(checkpoint['history']) is list and
            len(checkpoint['history']) == checkpoint['attempts'],
            'F09_HISTORY_INVALID')
    require(all(type(x) is dict and set(x) == {'attempt','budget','disposition','new_checked_nodes'}
                and type(x['attempt']) is int and x['attempt'] == i + 1
                and type(x['budget']) is int and 1 <= x['budget'] <= MAX_BUDGET
                and x['disposition'] in
                ('PROVED','REFUTED','VERIFIED_SCOPED','RESOURCE_DEFERRED','UNRESOLVED')
                and type(x['new_checked_nodes']) is int and x['new_checked_nodes'] >= 0
                for i,x in enumerate(checkpoint['history'])),
            'F09_HISTORY_ENTRIES_INVALID')
    require(sum(x['budget'] for x in checkpoint['history']) ==
            checkpoint['total_allocated_budget'] and
            checkpoint['history'][-1]['disposition'] == checkpoint['last_disposition'],
            'F09_HISTORY_TOTAL_MISMATCH')
    require(type(checkpoint['verified_node_count']) is int and
            checkpoint['verified_node_count'] >= 0, 'F09_NODES_INVALID')
    frontier = checkpoint['frontier']
    if frontier is not None:
        require(checkpoint['last_disposition'] in ('RESOURCE_DEFERRED','UNRESOLVED') and
                type(frontier) is dict and frontier.get('schema') == NATIVE_FRONTIER and
                type(frontier.get('nodes')) is list,
                'F09_FRONTIER_INVALID')
        require(len(frontier['nodes']) == checkpoint['verified_node_count'],
                'F09_FRONTIER_NODE_COUNT_MISMATCH')
    require(len(canonical(checkpoint)) <= MAX_STATE_BYTES, 'F09_CHECKPOINT_TOO_LARGE')
    require(type(checkpoint['sha256']) is str and len(checkpoint['sha256']) == 64 and
            digest({k:v for k,v in checkpoint.items() if k != 'sha256'}) == checkpoint['sha256'],
            'F09_CHECKPOINT_DIGEST_MISMATCH')
    return frontier


def priorities(disposition, native, checked_nodes):
    if disposition in ('PROVED','REFUTED','VERIFIED_SCOPED'):
        return [{'priority':1,'kind':'CERTIFICATE_REPLAY','status':'COMPLETE',
                 'reason':'INDEPENDENT_NATIVE_REPLAY_ACCEPTED'}]
    goal = native.get('obligation') if type(native) is dict else None
    reason = native.get('reason') if type(native) is dict else None
    if disposition == 'RESOURCE_DEFERRED':
        return [{'priority':1,'kind':'RESUME_SAME_EXACT_OBLIGATION','status':'OPEN',
                 'reason':reason, 'goal':goal, 'checked_nodes':checked_nodes,
                 'requirement':'EXPLICIT_FUTURE_FOREGROUND_CALL_WITH_A_NEW_BUDGET'}]
    return [{'priority':1,'kind':'UNRESOLVED_MATHEMATICAL_OR_METHOD_DEPENDENCY',
             'status':'OPEN','reason':reason,'goal':goal,
             'requirement':'IDENTIFY_MISSING_LEMMA_OR_REPRESENTATION; NOT_MORE_SEARCH_BY_DEFAULT'}]


def step(engine, request):
    require(type(request) is dict and set(request) in
            ({'schema','goal','budget'}, {'schema','goal','budget','previous'}),
            'F09_REQUEST_FIELDS')
    require(request['schema'] == REQUEST, 'F09_REQUEST_SCHEMA')
    goal = request['goal']
    require(type(goal) is dict and type(goal.get('relation')) is str,
            'F09_TYPED_NATIVE_GOAL_REQUIRED')
    budget = request['budget']
    require(type(budget) is int and 1 <= budget <= MAX_BUDGET, 'F09_BUDGET_BOUND')
    previous = request.get('previous')
    if previous is not None:
        frontier = check_checkpoint(previous,goal)
        require(previous['last_disposition'] == 'RESOURCE_DEFERRED' and frontier is not None,
                'F09_ONLY_RESOURCE_DEFERRED_FRONTIERS_RESUMABLE')
        require(previous['attempts'] < MAX_ATTEMPTS and
                previous['total_allocated_budget'] + budget <= MAX_ALLOCATED,
                'F09_TOTAL_BUDGET_EXCEEDED')
        # Replay every completed node using the existing native proof rules, not
        # the checkpoint checksum. The saved search cursor remains untrusted.
        checked_prior = research_goal.checked_nodes(frontier['nodes'],engine._kernels.logic_syntax)
        initial_nodes = len(checked_prior)
    else:
        frontier = None
        initial_nodes = 0
    task = {'schema': NATIVE_TASK,'goal':goal,'budget':budget}
    if frontier is not None:
        task['resume'] = frontier
    native = engine.solve(task,learn=False)
    public = contract(engine,'math_goal',task,native,budget=budget)
    disposition = public['mathematical_disposition']
    # Do not count search cursor movement as a mathematical theorem or proof advance.
    end_frontier = public['resources']['resumable_frontier']
    end_nodes = 0
    if type(end_frontier) is dict:
        # Independent native proof-node replay is distinct from the solver
        # creating those nodes. Search-cursor changes are never counted.
        checked_new = research_goal.checked_nodes(end_frontier.get('nodes',[]),
                                                  engine._kernels.logic_syntax)
        end_nodes = len(checked_new)
    proof_accepted = public['proof_authority']['replay_accepted'] is True
    if disposition in ('PROVED','REFUTED','VERIFIED_SCOPED'):
        require(proof_accepted, 'F09_NATIVE_PROOF_REPLAY_NOT_ACCEPTED')
        end_nodes = max(initial_nodes, end_nodes)
        end_frontier = None
    elif disposition not in ('RESOURCE_DEFERRED','UNRESOLVED'):
        return {'schema':'MATH_ENGINE_F09_RESEARCH_RESULT_V1',
                'mathematical_disposition':disposition,'native_public_result':public,
                'checkpoint':None,'no_new_mathematical_authority':True}
    if disposition == 'UNRESOLVED':
        # Search saturation is not a resource-deferred obligation that can be
        # labelled as inevitable proof progress by allocating more budget.
        end_frontier = None
    new_checked_nodes = max(0,end_nodes - initial_nodes)
    history = list(previous['history']) if previous else []
    history.append({'attempt':len(history)+1,'budget':budget,
                    'disposition':disposition,'new_checked_nodes':new_checked_nodes})
    checkpoint = {
        'schema':CHECKPOINT,'goal_sha256':digest(goal),'source':source(),
        'attempts':len(history),'total_allocated_budget':sum(x['budget'] for x in history),
        'last_disposition':disposition,'frontier':end_frontier,
        'verified_node_count':end_nodes if end_frontier is not None else 0,
        'history':history,
    }
    checkpoint['sha256'] = digest(checkpoint)
    require(len(canonical(checkpoint)) <= MAX_STATE_BYTES, 'F09_CHECKPOINT_TOO_LARGE')
    return {
        'schema':'MATH_ENGINE_F09_RESEARCH_RESULT_V1',
        'mathematical_disposition':disposition,
        'proof_authority': public['proof_authority'],
        'disposition_scope':public.get('disposition_scope'),
        'native_public_result':public,
        'checkpoint':checkpoint,
        'research_dgr':{'root_goal_sha256':digest(goal),
                        'new_independently_checked_nodes':new_checked_nodes,
                        'certified_root':proof_accepted,
                        'search_cursor_movement_is_not_proof_progress':True,
                        'priorities':priorities(disposition,native,end_nodes)},
        'resource_accounting':{
            'foreground_invocations_in_session':len(history),
            'budget_this_call':budget,
            'cumulative_allocated_budget':checkpoint['total_allocated_budget'],
            'actual_native_steps_consumed':'UNINSTRUMENTED_NOT_CLAIMED',
            'wall_time_used':'UNINSTRUMENTED_NOT_CLAIMED',
            'automatic_retries':0,
            'next_invocation_requires_explicit_human_call':True},
        'checkpoint_is_authenticated':False,
        'checkpoint_digest_does_not_prove_historical_execution':True,
        'no_new_mathematical_authority':not proof_accepted,
    }


def audit(engine, request):
    """Integrity/readability audit only. Does not execute or certify a theorem."""
    require(type(request) is dict and set(request) == {'schema','goal','checkpoint'}
            and request['schema'] == INSPECT, "F09_INSPECT_REQUEST_FIELDS")
    checkpoint, goal = request['checkpoint'], request['goal']
    frontier = check_checkpoint(checkpoint,goal)
    return {'schema':AUDIT, 'disposition':'CHECKPOINT_STRUCTURALLY_INTACT_NOT_AUTHENTICATED',
            'goal_sha256':digest(goal), 'frontier_available':frontier is not None,
            'last_disposition':checkpoint['last_disposition'],
            'allocated_budget':checkpoint['total_allocated_budget'],
            'historical_execution_authenticity':'NOT_ESTABLISHED_BY_HASH',
            'mathematical_disposition':'UNRESOLVED',
            'proof_authority':{'replay_accepted':False},
            'no_mathematical_conclusion':True}
