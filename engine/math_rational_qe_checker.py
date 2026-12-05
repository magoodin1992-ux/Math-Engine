"""ME-QA-02b: independent exact verifier of Q-linear quantifier-elimination traces.

Trusted rule: each eliminated conjunction of linear inequalities over dense,
unbounded Q is equivalent to all pairwise lower/upper bound comparisons.
Boolean connectives are reconstructed as exact DNF; forall is dualized.
This file DOES NOT import the proof-producing Fourier--Motzkin implementation.
The trust boundary is this implementation, QA-01 source alignment, and Python's
exact fractions, not a solver result or a digest.
"""
from __future__ import annotations
from fractions import Fraction as F
from dataclasses import dataclass
from pathlib import Path
import hashlib
from math_arithmetic_semantics import replay_semantics, require, sha
from math_memory_guard import RamProgress, require_ram

CERT = 'MATH_ENGINE_QA02B_Q_LINEAR_ELIMINATION_CERT_V1'
REPLAY = 'MATH_ENGINE_QA02B_Q_LINEAR_ELIMINATION_REPLAY_V1'

@dataclass(frozen=True, order=True)
class Bound:
    coeff: tuple
    const: F
    strict: bool


def norm(coeff, const, strict, ram=None):
    coeff = tuple(sorted((str(k), F(v)) for k,v in coeff.items() if v))
    const = F(const)
    if ram is not None:
        ram.tick()
    return Bound(coeff, const, bool(strict))


def lp(x):
    return [x.numerator, x.denominator]


def serial(bound):
    return {'coeff':{k:lp(v) for k,v in bound.coeff}, 'const':lp(bound.const),
            'strict':bound.strict}


def serial_dnf(dnf):
    return [[serial(x) for x in clause] for clause in dnf]


def key(x):
    return (x.coeff, x.const, x.strict)


def prune(dnf):
    out=[]
    seen=set()
    ram=RamProgress()
    for clause in dnf:
        ram.tick()
        acc={}
        impossible=False
        for x in clause:
            if not x.coeff:
                if not (x.const < 0 if x.strict else x.const <= 0):
                    impossible=True
                    break
                continue
            # Same affine expression: strict is stronger than non-strict.
            stem=(x.coeff,x.const)
            if stem not in acc or x.strict:
                acc[stem]=x
        if impossible: continue
        normalized=tuple(sorted(acc.values(),key=lambda b:(b.coeff,b.const,b.strict)))
        if normalized not in seen:
            seen.add(normalized)
            out.append(normalized)
    return tuple(sorted(out,key=lambda clause:(len(clause),clause)))


TRUE=((),)
FALSE=()


def both(left,right):
    return prune(a+b for a in left for b in right)


def either(left,right):
    return prune(list(left)+list(right))


def flip(b):
    return norm({k:-v for k,v in b.coeff},-b.const,not b.strict)


def negate(dnf):
    result=TRUE
    for clause in dnf:
        result=both(result,prune([(flip(atom),) for atom in clause]))
    return result


def combine(x,y,sgn=1):
    terms=dict(x[0]);constant=x[1]+sgn*y[1]
    for k,v in y[0].items():terms[k]=terms.get(k,F(0))+sgn*v
    return ({k:v for k,v in terms.items() if v},constant)


def scale(poly,scalar):
    return ({k:v*scalar for k,v in poly[0].items() if v*scalar},poly[1]*scalar)


def linear(t,sorts):
    op=t['op']
    require(sorts[t['sort']]=='rational', 'QA02B_MIXED_OR_NONRATIONAL_SORT')
    if op=='num':
        value=t['value'];return ({},F(*value) if type(value) is list else F(value))
    if op=='var': return ({t['name']:F(1)},F(0))
    if op=='neg': return scale(linear(t['arg'],sorts),-1)
    if op=='cast':
        require(sorts[t['arg']['sort']]=='rational','QA02B_CAST_OUTSIDE_RATIONAL_THEORY')
        return linear(t['arg'],sorts)
    if op in ('add','sub'):
        seq=[linear(a,sorts) for a in t['args']]
        result=seq[0]
        for p in seq[1:]:result=combine(result,p,-1 if op=='sub' else 1)
        return result
    if op=='mul':
        seq=[linear(a,sorts) for a in t['args']]
        varying=[a for a in seq if a[0]]
        require(len(varying)<=1,'QA02B_NONLINEAR_PRODUCT_OUTSIDE_THEORY')
        constant=F(1)
        for a in seq:
            if not a[0]:constant*=a[1]
        return scale(varying[0],constant) if varying else ({},constant)
    if op=='div':
        a=linear(t['args'][0],sorts);b=linear(t['args'][1],sorts)
        require(not b[0] and b[1]!=0,'QA02B_VARIABLE_OR_ZERO_DIVISOR')
        return scale(a,F(1)/b[1])
    raise ValueError('QA02B_UNSUPPORTED_RATIONAL_TERM:'+str(op))


def atom(f,sorts):
    p=combine(linear(f['args'][0],sorts),linear(f['args'][1],sorts),-1)
    op=f['op']
    if op in ('le','lt','ge','gt'):
        if op in ('ge','gt'):p=scale(p,-1)
        return prune([(norm(p[0],p[1],op in ('lt','gt')), )])
    require(op=='eq','QA02B_UNINTERPRETED_OR_NONLINEAR_ATOM')
    negative=scale(p,-1)
    return prune([(norm(p[0],p[1],False),norm(negative[0],negative[1],False))])


def project(dnf,variable):
    projected=[]
    ram=RamProgress()
    for clause in dnf:
        ram.tick()
        upper=[];lower=[];remaining=[]
        for b in clause:
            coeff=dict(b.coeff);a=coeff.pop(variable,F(0))
            if a==0:
                remaining.append(b)
            else:
                # a*x + R <= 0  (strict is retained)
                bound=scale((coeff,b.const),-1/a)
                if a>0:upper.append((bound,b.strict))
                else:lower.append((bound,b.strict))
        for l,ls in lower:
            for u,us in upper:
                ram.tick()
                diff=combine(l,u,-1)  # lower <= upper; strict if either bound strict
                remaining.append(norm(diff[0],diff[1],ls or us,ram=ram))
        projected.append(tuple(remaining))
    return prune(projected)


class Replay:
    def __init__(self,sorts,steps):
        self.sorts=sorts;self.steps=steps;self.at=0;self.nodes=0

    def build(self,f,depth=0):
        self.nodes+=1
        if not (self.nodes & 255):
            require_ram()
        op=f['op']
        if op=='true':return TRUE
        if op=='false':return FALSE
        if op in ('eq','le','lt','ge','gt'):return atom(f,self.sorts)
        if op=='not':return negate(self.build(f['arg'],depth+1))
        if op in ('and','or','implies','iff'):
            seq=[self.build(a,depth+1) for a in f['args']]
            if op=='and':
                result=TRUE
                for s in seq:result=both(result,s)
                return result
            if op=='or':
                return prune(clause for s in seq for clause in s)
            require(len(seq)==2,'QA02B_ARITY_MISMATCH')
            a,b=seq
            if op=='implies':return either(negate(a),b)
            return either(both(a,b),both(negate(a),negate(b)))
        if op in ('forall','exists'):
            v=f['var'];require(self.sorts[v['sort']]=='rational',
                               'QA02B_QUANTIFIER_NOT_RATIONAL')
            guard=self.build(f['guard'],depth+1) if f['guard'] is not None else TRUE
            body=self.build(f['body'],depth+1)
            need=both(guard,body if op=='exists' else negate(body))
            eliminated=project(need,v['name'])
            result=eliminated if op=='exists' else negate(eliminated)
            require(self.at<len(self.steps),'QA02B_ELIMINATION_STEP_MISSING')
            witness=self.steps[self.at];self.at+=1
            require(type(witness) is dict and set(witness)=={'quantifier','variable','before','projected','after'},
                    'QA02B_ELIMINATION_RECORD_FIELDS')
            require(witness=={'quantifier':op,'variable':v['name'],
                              'before':serial_dnf(need),
                              'projected':serial_dnf(eliminated),
                              'after':serial_dnf(result)},
                    'QA02B_ELIMINATION_TRACE_INVALID')
            return result
        raise ValueError('QA02B_UNSUPPORTED_LOGIC:'+str(op))


def verify(certificate):
    require(type(certificate) is dict and set(certificate)=={'schema','source','compiled','checker_source_sha256','steps','reduced','claim'},
            'QA02B_CERT_FIELDS')
    require(certificate['schema']==CERT,'QA02B_CERT_SCHEMA')
    digest=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    require(certificate['checker_source_sha256']==digest,'QA02B_CHECKER_SOURCE_STALE')
    semantic=replay_semantics(certificate['source'],certificate['compiled'])
    sem=certificate['compiled']['semantics'];sorts=sem['sorts']
    require(type(certificate['steps']) is list, 'QA02B_STEP_COUNT_INVALID')
    require_ram()
    verifier=Replay(sorts,certificate['steps'])
    statement=sem['statement']
    if sem['assumptions']:
        premise={'op':'and','args':[sem['assumptions'][k] for k in sorted(sem['assumptions'])]}
        statement={'op':'implies','args':[premise,statement]}
    reduced=verifier.build(statement)
    require(verifier.at==len(certificate['steps']),'QA02B_EXTRA_UNCHECKED_ELIMINATION_STEPS')
    require(serial_dnf(reduced)==certificate['reduced'],'QA02B_REDUCED_FORMULA_FORGED')
    if sem['parameters']:
        disposition='UNRESOLVED'
        scope='PARAMETERIZED_QF_EQUIVALENCE_ONLY'
    else:
        require(all(not b.coeff for cl in reduced for b in cl),
                'QA02B_UNEXPECTED_OPEN_VARIABLE')
        disposition='PROVED' if bool(reduced) else 'REFUTED'
        scope='EXACT_CLOSED_Q_LINEAR_THEORY_RELATIVE_TO_ASSUMPTIONS'
    require(certificate['claim']==disposition,'QA02B_CLAIM_MISMATCH')
    return {'schema':REPLAY,'mathematical_disposition':disposition,
            'disposition':'INDEPENDENT_Q_LINEAR_ELIMINATION_REPLAYED',
            'source_sha256':semantic['source_sha256'],
            'checker_source_sha256':digest,
            'exact_statement_sha256':sha(sem['statement']),
            'exact_assumptions_sha256':sha(sem['assumptions']),
            'quantifier_elimination_steps':verifier.at,
            'checked_nodes':verifier.nodes,
            'semantic_scope':scope,
            'source_algorithm_trusted':False,
            'solver_replayed_as_checker':False,
            'theory':'DENSE_UNBOUNDED_ORDERED_Q_VECTOR_SPACES_WITH_EXACT_LINEAR_TERMS'}
