"""QA-04b: certified conjunction of independently replayed interpreted theorems.

This composition constructs an EXACT theorem over a merged typed signature.
Each input is an actual source-pinned proof; a source's named assumptions are
retained as an antecedent rather than silently discharged.  No transfer of a
rational witness to N/Z, and no nonlinear source becomes a decision procedure.
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_presburger_qe_checker import CERT as Z_CERT, verify as verify_z
from math_rational_qe_checker import CERT as Q_CERT, verify as verify_q
from math_quantified_witness_checker import CERT as W_CERT, verify as verify_w
from math_arithmetic_theorem_graph import CERT as A_CERT, verify as verify_a
from math_nonlinear_quantified_bridge import CERT as B_CERT, verify as verify_b
from math_nonlinear_affine_transport import CERT as T_CERT, verify as verify_t
from math_memory_guard import require_ram

REQUEST = 'MATH_ENGINE_QA04B_CROSS_THEORY_CONJUNCTION_REQUEST_V1'
CERT = 'MATH_ENGINE_QA04B_CROSS_THEORY_CONJUNCTION_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04B_CROSS_THEORY_CONJUNCTION_REPLAY_V1'
RESULT = 'MATH_ENGINE_QA04B_CROSS_THEORY_CONJUNCTION_RESULT_V1'


def require(condition,reason):
    if not condition:
        raise ValueError(reason)


def exact(value,keys,reason):
    require(type(value) is dict and set(value)==set(keys),reason)


def exact_source(proof):
    schema = proof.get('schema') if type(proof) is dict else None
    if schema in (A_CERT,T_CERT,CERT):
        source=proof.get('target')
    elif schema in (Z_CERT,Q_CERT,W_CERT,B_CERT):
        source=proof.get('source')
    else:
        raise ValueError('QA04B_CONJUNCTION_UNSUPPORTED_SOURCE_PROOF_SCHEMA')
    require(type(source) is dict,'QA04B_CONJUNCTION_SOURCE_MISSING')
    compiled=compile_goal(source)
    replay_semantics(source,compiled)
    require(not compiled['semantics']['parameters'],
            'QA04B_CONJUNCTION_OPEN_PARAMETER_NEEDS_EXPLICIT_BINDER')
    require(not source['definitions'],
            'QA04B_CONJUNCTION_DEFINITIONS_REQUIRE_AN_EXPLICIT_SEMANTIC_BRIDGE')
    for family in ('constants','functions','predicates'):
        require(not source['signature'][family],
                'QA04B_CONJUNCTION_UNINTERPRETED_SIGNATURE_NOT_ADMITTED')
    require(all(k in ('integer','natural','positive_integer','rational')
                for k in source['signature']['sorts'].values()),
            'QA04B_CONJUNCTION_INTERPRETED_ARITHMETIC_ONLY')
    return source


def checked(proof,engine):
    schema=proof.get('schema') if type(proof) is dict else None
    if schema==Z_CERT:
        replay=verify_z(proof)
    elif schema==Q_CERT:
        replay=verify_q(proof)
    elif schema==W_CERT:
        replay=verify_w(proof)
    elif schema==A_CERT:
        replay=verify_a(proof)
    elif schema==B_CERT:
        replay=verify_b(proof,engine)
    elif schema==T_CERT:
        replay=verify_t(proof,engine)
    elif schema==CERT:
        # This is a genuine proof tree, not a status copied from a previous
        # checkpoint: recursively replay EVERY descendant at current source.
        replay=verify(proof,engine)
    else:
        raise ValueError('QA04B_CONJUNCTION_UNREGISTERED_PROOF')
    require(replay.get('mathematical_disposition')=='PROVED',
            'QA04B_CONJUNCTION_SOURCE_NOT_A_PROVED_THEOREM')
    return replay


def closed_formula(source):
    names=sorted(source['assumptions'])
    if not names:
        return source['statement']
    clauses=[source['assumptions'][name] for name in names]
    condition=clauses[0] if len(clauses)==1 else {'op':'and','args':clauses}
    return {'op':'implies','args':[condition,source['statement']]}


def join_sources(proofs):
    require(type(proofs) is list and len(proofs)>=2,
            'QA04B_CONJUNCTION_REQUIRES_TWO_OR_MORE_PROVEN_THEOREMS')
    sorts={}
    claims=[]
    for proof in proofs:
        require_ram()
        source=exact_source(proof)
        for name,kind in source['signature']['sorts'].items():
            require(name not in sorts or sorts[name]==kind,
                    'QA04B_CONJUNCTION_CONFLICTING_SORT_INTERPRETATION')
            sorts[name]=kind
        claims.append(closed_formula(source))
    target={'schema':IR,
            'signature':{'sorts':sorts,'constants':{},'functions':{},'predicates':{}},
            'definitions':{},'parameters':{},'assumptions':{},
            'statement':{'op':'and','args':claims}}
    compiled=compile_goal(target)
    replay_semantics(target,compiled)
    return target


def verify(cert,engine):
    exact(cert,{'schema','proofs','target','checker_sha256','claim'},
          'QA04B_CONJUNCTION_CERT_FIELDS')
    require(cert['schema']==CERT and cert['claim']=='PROVED',
            'QA04B_CONJUNCTION_CERT_SCHEMA')
    checker_sha=sha256(Path(__file__).read_bytes()).hexdigest()
    require(cert['checker_sha256']==checker_sha,
            'QA04B_CONJUNCTION_CHECKER_STALE')
    reconstructed=join_sources(cert['proofs'])
    require(cert['target']==reconstructed,
            'QA04B_CONJUNCTION_EXACT_TARGET_OR_PREMISE_SWAPPED')
    source_pins=[]
    for proof in cert['proofs']:
        require_ram()
        checked(proof,engine)
        source_pins.append(digest(exact_source(proof)))
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'source_sha256_list':source_pins,
            'target_sha256':digest(reconstructed),
            'each_source_mathematically_replayed':True,
            'assumptions_kept_as_conditional_antecedents':True,
            'all_arithmetic_sorts_preserved':True,
            'source_currentness_rechecked':True,
            'no_cross_theory_cast_inferred':True}


def prove(request,engine):
    exact(request,{'schema','proofs','target'},
          'QA04B_CONJUNCTION_REQUEST_FIELDS')
    require(request['schema']==REQUEST,'QA04B_CONJUNCTION_REQUEST_SCHEMA')
    target=join_sources(request['proofs'])
    require(target==request['target'],'QA04B_CONJUNCTION_REQUEST_TARGET_MISMATCH')
    cert={'schema':CERT,'proofs':request['proofs'],'target':target,
          'checker_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
          'claim':'PROVED'}
    replay=verify(cert,engine)
    return {'schema':RESULT,'mathematical_disposition':'PROVED',
            'certificate':cert,'replay':replay}
