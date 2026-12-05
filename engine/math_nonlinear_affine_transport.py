"""QA-04b: checked, guarded affine transport of an admitted nonlinear theorem.

From an independently replayed proof of forall n:N, P(n)=0 (mod m), infer
forall k:N, G(k) => P(a*k+b)=0 (mod m), but ONLY after an independently
replayed Presburger proof that forall k:N, G(k) => a*k+b >= 0.

This is theorem instantiation, not nonlinear quantifier elimination.  The
actual target is reconstructed from the source proof's exact formula, not
from a solver flag or a new unproved axiom.  No background execution or
learning occurs. The current N/R/H authority is rechecked on every replay.
"""
from __future__ import annotations
import hashlib
from pathlib import Path

from math_goal_ir import IR, compile_goal, digest
from math_arithmetic_semantics import replay_semantics
from math_nonlinear_quantified_bridge import (CERT as BASE_CERT,
                                                verify as verify_base)
from math_presburger_qe import solve as prove_presburger
from math_presburger_qe_checker import (CERT as DOMAIN_CERT,
                                        verify as verify_presburger)
from math_memory_guard import require_ram

REQUEST = 'MATH_ENGINE_QA04B_AFFINE_TRANSPORT_REQUEST_V1'
CERT = 'MATH_ENGINE_QA04B_AFFINE_TRANSPORT_CERT_V1'
REPLAY = 'MATH_ENGINE_QA04B_AFFINE_TRANSPORT_REPLAY_V1'
RESULT = 'MATH_ENGINE_QA04B_AFFINE_TRANSPORT_RESULT_V1'


def exact(v, fields, reason):
    if type(v) is not dict or set(v) != set(fields):
        raise ValueError(reason)


def znum(n):
    return {'op':'num','sort':'Z','value':n}


def affine_term(slope, offset):
    return {'op':'add','args':[
        {'op':'mul','args':[znum(slope),
            {'op':'cast','to':'Z','arg':{'op':'var','name':'k'}}]},
        znum(offset)]}


def substitute(body, binding, replacement):
    """Capture-safe on the certified QA04b source (one N binder, no others).

    Match the exact sort-changing cast of the bound natural variable, never
    replace names opportunistically inside unknown functions/quantifiers.
    """
    if type(body) is dict:
        if (body.get('op') == 'cast' and body.get('to') == 'Z' and
            body.get('arg') == {'op':'var','name':binding}):
            return replacement
        if body.get('op') in ('forall','exists'):
            raise ValueError('QA04B_AFFINE_UNEXPECTED_NESTED_BINDER')
        return {k:substitute(v,binding,replacement) for k,v in body.items()}
    if type(body) is list:
        return [substitute(v,binding,replacement) for v in body]
    return body


def derive(base_source, slope, offset, guard):
    if type(slope) is not int or type(offset) is not int:
        raise ValueError('QA04B_AFFINE_EXACT_INTEGER_COEFFICIENTS_REQUIRED')
    if guard is not None and type(guard) is not dict:
        raise ValueError('QA04B_AFFINE_GUARD_MUST_BE_TYPED_FORMULA')
    exact(base_source, {'schema','signature','definitions','parameters','assumptions','statement'},
          'QA04B_AFFINE_SOURCE_FIELDS')
    source=base_source['statement']
    if (source.get('op') != 'forall' or source.get('sort') != 'N' or
        set(source) != {'op','var','sort','body'} or
        source['body'].get('op') != 'congruent' or
        base_source['signature']['sorts'].get('N') != 'natural' or
        base_source['signature']['sorts'].get('Z') != 'integer' or
        base_source['parameters'] or base_source['assumptions'] or
        base_source['definitions']):
        raise ValueError('QA04B_AFFINE_NOT_A_CLOSED_CERTIFIED_NATURAL_THEOREM')
    replacement=affine_term(slope,offset)
    transferred=substitute(source['body'],source['var'],replacement)
    valid={'op':'ge','args':[replacement,znum(0)]}
    if guard is not None:
        transferred={'op':'implies','args':[guard,transferred]}
        valid={'op':'implies','args':[guard,valid]}
    signature=base_source['signature']
    prefix={'schema':IR,'signature':signature,'definitions':{},
            'parameters':{},'assumptions':{}}
    target={**prefix,'statement':{'op':'forall','var':'k','sort':'N',
                                  'body':transferred}}
    domain={**prefix,'statement':{'op':'forall','var':'k','sort':'N',
                                  'body':valid}}
    # A semantic roundtrip also catches unbound guard variables and illegal
    # sort coercions, including attempts to turn Z into Q by substitution.
    for src in (target,domain):
        compiled=compile_goal(src)
        replay_semantics(src,compiled)
        if compiled['semantics']['parameters']:
            raise ValueError('QA04B_AFFINE_UNCLOSED_TARGET')
    return target, domain


def verify(certificate,engine):
    exact(certificate, {'schema','source_certificate','slope','offset','guard',
                        'target','domain_certificate','checker_sha256','claim'},
          'QA04B_AFFINE_CERTIFICATE_FIELDS')
    if certificate['schema'] != CERT or certificate['claim'] != 'PROVED':
        raise ValueError('QA04B_AFFINE_CERTIFICATE_STATUS_INVALID')
    checker_hash=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if certificate['checker_sha256'] != checker_hash:
        raise ValueError('QA04B_AFFINE_CHECKER_SOURCE_STALE')
    original=certificate['source_certificate']
    if type(original) is not dict or original.get('schema') != BASE_CERT:
        raise ValueError('QA04B_AFFINE_ORIGINAL_NOT_REGISTERED_NONLINEAR_PROOF')
    source_replay=verify_base(original,engine)
    if source_replay['mathematical_disposition'] != 'PROVED':
        raise ValueError('QA04B_AFFINE_ORIGINAL_NOT_PROVED')
    target,domain=derive(original['source'],certificate['slope'],
                         certificate['offset'],certificate['guard'])
    if certificate['target'] != target:
        raise ValueError('QA04B_AFFINE_TARGET_OR_SCOPE_FORGED')
    domain_cert=certificate['domain_certificate']
    if (type(domain_cert) is not dict or domain_cert.get('schema') != DOMAIN_CERT or
        domain_cert.get('source') != domain):
        raise ValueError('QA04B_AFFINE_DOMAIN_CERTIFICATE_TARGET_SWAPPED')
    domain_replay=verify_presburger(domain_cert)
    if domain_replay['mathematical_disposition'] != 'PROVED':
        raise ValueError('QA04B_AFFINE_DOMAIN_COVERAGE_NOT_PROVED')
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'source_sha256':digest(original['source']),
            'target_sha256':digest(target),
            'domain_coverage_sha256':digest(domain),
            'registered_nonlinear_source_replayed':True,
            'presburger_domain_inclusion_replayed':True,
            'exact_universal_instantiation':True,
            'no_rational_or_uninterpreted_coercion':True,
            'current_nrh_authority_rechecked':True,
            'lean_kernel_verified':False}


def prove(request,engine):
    exact(request,{'schema','source_certificate','slope','offset','guard','target'},
          'QA04B_AFFINE_REQUEST_FIELDS')
    if request['schema'] != REQUEST:
        raise ValueError('QA04B_AFFINE_REQUEST_SCHEMA')
    original=request['source_certificate']
    if type(original) is not dict or original.get('schema') != BASE_CERT:
        raise ValueError('QA04B_AFFINE_SOURCE_PROOF_REQUIRED')
    target,domain=derive(original['source'],request['slope'],
                         request['offset'],request['guard'])
    if request['target'] != target:
        raise ValueError('QA04B_AFFINE_TARGET_OR_SCOPE_FORGED')
    # First independently replay the source; no theorem by mere record lookup.
    verify_base(original,engine)
    require_ram()
    domain_cert=prove_presburger(domain)
    domain_check=verify_presburger(domain_cert)
    if domain_check['mathematical_disposition'] != 'PROVED':
        return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                'reason':'AFFINE_MAP_NOT_PROVED_TO_STAY_IN_NATURAL_DOMAIN',
                'domain_replay':domain_check,'source_preserved':True}
    certificate={'schema':CERT,'source_certificate':original,
                 'slope':request['slope'],'offset':request['offset'],
                 'guard':request['guard'],'target':target,
                 'domain_certificate':domain_cert,
                 'checker_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                 'claim':'PROVED'}
    replay=verify(certificate,engine)
    return {'schema':RESULT,'mathematical_disposition':'PROVED',
            'certificate':certificate,'replay':replay}
