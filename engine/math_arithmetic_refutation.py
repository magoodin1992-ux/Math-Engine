"""ME-QA-05b: independently checked *negative* interpreted arithmetic authority.

A finite assignment is a counterexample ONLY when it falsifies the entire
quantifier-free body of a universal mathematical claim and satisfies its exact
domain guard. Nested quantifiers require a checked proof of the negation from
the unchanged QA05a checker. An uninterpreted countermodel, finite sample,
solver-reported UNSAT, or checksum is never a refutation here.

This module is a refutation *verifier*, not a decision procedure. Proof checks
are manually initiated, bounded foreground calls, and never modify N/R/H.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import hashlib
from math import gcd

from math_arithmetic_semantics import require, replay_semantics, sha
from math_arithmetic_proof import CERT as NEGATION_CERT, verify as replay_negation

CERT = 'MATH_ENGINE_QA05B_INTERPRETED_REFUTATION_CERT_V1'
REPLAY = 'MATH_ENGINE_QA05B_INTERPRETED_REFUTATION_REPLAY_V1'
MAX_NODES = 1024
MAX_DEPTH = 70
MAX_BITS = 4096


def exact_number(value, kind):
    if kind == 'rational':
        require(type(value) is list and len(value)==2 and
                all(type(z) is int and z.bit_length() <= 512 for z in value) and
                value[1] > 0 and gcd(value[0],value[1])==1,
                'QA05B_NONCANONICAL_RATIONAL_WITNESS')
        return Fraction(value[0],value[1])
    require(type(value) is int and value.bit_length() <= 512,
            'QA05B_INTEGRAL_WITNESS_REQUIRED')
    require(kind in ('integer','natural','positive_integer') and
            (kind!='natural' or value>=0) and
            (kind!='positive_integer' or value>0), 'QA05B_WITNESS_OUT_OF_DOMAIN')
    return Fraction(value)


class GroundArithmetic:
    """A separate finite interpreter; cannot enumerate any infinite domain."""
    def __init__(self, sorts, env):
        self.sorts, self.env = sorts, env
        self.nodes = 0

    def visit(self, depth):
        self.nodes += 1
        require(self.nodes <= MAX_NODES and depth <= MAX_DEPTH,
                'QA05B_GROUND_EVALUATION_RESOURCE_DEFERRED')

    def bounded(self, x):
        require(x.numerator.bit_length()<=MAX_BITS and
                x.denominator.bit_length()<=MAX_BITS,
                'QA05B_GROUND_VALUE_RESOURCE_DEFERRED')
        return x

    def number(self, t, depth=0):
        self.visit(depth)
        op = t['op']
        if op == 'num':
            return self.bounded(exact_number(t['value'],self.sorts[t['sort']]))
        if op == 'var':
            require(t['name'] in self.env, 'QA05B_OPEN_VARIABLE_UNDECIDABLE')
            return self.env[t['name']]
        if op == 'cast':
            return self.number(t['arg'],depth+1)
        if op == 'neg':
            return self.bounded(-self.number(t['arg'],depth+1))
        if op == 'add':
            value = Fraction(0)
            for arg in t['args']:
                value = self.bounded(value + self.number(arg,depth+1))
            return value
        if op == 'mul':
            value = Fraction(1)
            for arg in t['args']:
                value = self.bounded(value * self.number(arg,depth+1))
            return value
        if op == 'sub':
            return self.bounded(self.number(t['args'][0],depth+1) -
                                self.number(t['args'][1],depth+1))
        if op == 'div':
            divisor = self.number(t['args'][1],depth+1)
            require(divisor!=0,'QA05B_DIVISION_BY_ZERO')
            return self.bounded(self.number(t['args'][0],depth+1)/divisor)
        if op == 'mod':
            val=self.number(t['arg'],depth+1)
            require(val.denominator==1 and type(t['modulus']) is int and
                    t['modulus']>0, 'QA05B_INVALID_MOD')
            return Fraction(int(val) % t['modulus'])
        # Constants/functions cannot be assigned mathematical meanings here.
        raise ValueError('QA05B_UNINTERPRETED_OR_UNSUPPORTED_TERM:' + op)

    def formula(self, f, depth=0):
        self.visit(depth)
        op=f['op']
        if op=='true': return True
        if op=='false': return False
        if op in ('eq','lt','le','gt','ge','divides','congruent'):
            a,b=(self.number(t,depth+1) for t in f['args'])
            if op=='eq': return a==b
            if op=='lt': return a<b
            if op=='le': return a<=b
            if op=='gt': return a>b
            if op=='ge': return a>=b
            require(a.denominator==b.denominator==1,
                    'QA05B_NONINTEGER_NUMBER_THEORY_ATOM')
            if op=='divides': return b==0 if a==0 else b % a==0
            return (a-b) % f['modulus']==0
        if op=='not': return not self.formula(f['arg'],depth+1)
        if op=='and': return all(self.formula(x,depth+1) for x in f['args'])
        if op=='or': return any(self.formula(x,depth+1) for x in f['args'])
        if op=='implies':
            return not self.formula(f['args'][0],depth+1) or self.formula(f['args'][1],depth+1)
        if op=='iff':
            return self.formula(f['args'][0],depth+1)==self.formula(f['args'][1],depth+1)
        # A single sample cannot refute a nested universal-existential claim.
        raise ValueError('QA05B_NESTED_QUANTIFIER_OR_UNINTERPRETED_PREDICATE_REQUIRES_PROOF:' + op)


def verify(cert):
    require(type(cert) is dict and set(cert)==
            {'schema','source','compiled','kind','evidence','checker_source_sha256'},
            'QA05B_CERT_FIELDS')
    require(cert['schema']==CERT, 'QA05B_INVALID_SCHEMA')
    checker_sha=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    require(cert['checker_source_sha256']==checker_sha,'QA05B_STALE_CHECKER_SOURCE')
    semantic=replay_semantics(cert['source'],cert['compiled'])
    statement=cert['compiled']['semantics']['statement']
    assumptions=cert['compiled']['semantics']['assumptions']
    kinds=cert['compiled']['semantics']['sorts']
    evidence=cert['evidence']
    if cert['kind']=='PROOF_OF_EXACT_NEGATION':
        require(type(evidence) is dict and evidence.get('schema')==NEGATION_CERT and
                evidence.get('claim')=='REFUTED' and
                evidence.get('source')==cert['source'] and
                evidence.get('compiled')==cert['compiled'],
                'QA05B_NEGATION_PROOF_NOT_EXACT_CLAIM')
        previous=replay_negation(evidence)
        require(previous['mathematical_disposition']=='REFUTED',
                'QA05B_NEGATION_PROOF_NOT_VERIFIED')
        result_kind='CERTIFIED_PROOF_OF_EXACT_NEGATION'
        checked=previous['checked_steps']
        counterexample=None
    elif cert['kind']=='GROUND_INTERPRETED_COUNTEREXAMPLE':
        require(not assumptions and not cert['compiled']['semantics']['parameters'],
                'QA05B_COUNTEREXAMPLE_REQUIRES_CLOSED_UNCONDITIONAL_STATEMENT')
        require(statement.get('op')=='forall' and type(evidence) is dict and
                set(evidence)=={'sort','value'},
                'QA05B_COUNTEREXAMPLE_REQUIRES_UNIVERSAL_AND_EXACT_WITNESS')
        sort=statement['var']['sort']
        require(evidence['sort']==sort, 'QA05B_COUNTEREXAMPLE_WRONG_SORT')
        require(kinds[sort] in ('integer','natural','positive_integer','rational'),
                'QA05B_COUNTEREXAMPLE_NOT_INTERPRETED_ARITHMETIC')
        value=exact_number(evidence['value'],kinds[sort])
        evaluation=GroundArithmetic(kinds,{statement['var']['name']:value})
        if statement['guard'] is not None:
            require(evaluation.formula(statement['guard']),
                    'QA05B_COUNTEREXAMPLE_OUTSIDE_QUANTIFIED_DOMAIN')
        require(not evaluation.formula(statement['body']),
                'QA05B_COUNTEREXAMPLE_DOES_NOT_REFUTE_COMPLETE_BODY')
        result_kind='CERTIFIED_INTERPRETED_IN_DOMAIN_COUNTEREXAMPLE'
        checked=evaluation.nodes
        counterexample=evidence
    else:
        raise ValueError('QA05B_UNINTERPRETED_NONENTAILMENT_IS_NOT_ARITHMETIC_REFUTATION')
    return {'schema':REPLAY,'disposition':'CERTIFIED_INTERPRETED_REFUTATION_REPLAYED',
            'mathematical_disposition':'REFUTED',
            'refutation_authority':result_kind,
            'scope':('EXACT_TYPED_STATEMENT_RELATIVE_TO_NAMED_ASSUMPTIONS' if assumptions else
                     'EXACT_CLOSED_INTERPRETED_ARITHMETIC_THEOREM'),
            'exact_statement_sha256':sha(statement),
            'exact_assumptions_sha256':sha(assumptions),
            'source_sha256':semantic['source_sha256'],
            'checker_source_sha256':checker_sha,
            'counterexample':counterexample,'checked_nodes':checked,
            'uninterpreted_entailment_countermodel':False,
            'complete_quantifier_decision_procedure':False}
