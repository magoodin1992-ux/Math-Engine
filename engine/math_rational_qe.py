"""ME-QA-02b: foreground certificate-producing elimination for closed linear-Q goals.

This producer is NOT a proof authority. Every trace must be independently
recomputed by math_rational_qe_checker.verify; finite search is never used.
"""
from __future__ import annotations
from fractions import Fraction as Q
from math_goal_ir import compile_goal
from math_arithmetic_semantics import replay_semantics
from math_rational_qe_checker import CERT
from math_memory_guard import RamProgress, require_ram
from pathlib import Path
import hashlib
import json


def fraction_pair(x):
    return [x.numerator,x.denominator]


def affine(t):
    op=t['op']
    if op=='num':
        v=t['value'];return {},Q(*v) if isinstance(v,list) else Q(v)
    if op=='var':return {t['name']:Q(1)},Q(0)
    if op=='cast':
        if t['arg']['sort']!=t['sort']:raise ValueError('QA02B_DIFFERENT_SORT_CAST')
        return affine(t['arg'])
    if op=='neg':return scalar(affine(t['arg']),-1)
    if op=='add':
        result=({},Q(0))
        for arg in t['args']:result=addition(result,affine(arg))
        return result
    if op=='sub':return addition(affine(t['args'][0]),scalar(affine(t['args'][1]),-1))
    if op=='mul':
        terms=[affine(a) for a in t['args']]
        nonconstant=[x for x in terms if x[0]]
        if len(nonconstant)>1:raise ValueError('QA02B_NONLINEAR_PRODUCT')
        coeff=Q(1)
        for x in terms:
            if not x[0]:coeff*=x[1]
        return scalar(nonconstant[0],coeff) if nonconstant else ({},coeff)
    if op=='div':
        numerator,denominator=affine(t['args'][0]),affine(t['args'][1])
        if denominator[0] or denominator[1]==0:raise ValueError('QA02B_NONLINEAR_OR_ZERO_DIVISOR')
        return scalar(numerator,1/denominator[1])
    raise ValueError('QA02B_UNSUPPORTED_TERM:'+op)


def addition(a,b):
    c=dict(a[0])
    for name,val in b[0].items():c[name]=c.get(name,Q(0))+val
    return {k:v for k,v in c.items() if v},a[1]+b[1]


def scalar(a,value):
    return {k:v*value for k,v in a[0].items() if v*value},a[1]*value


def L(a,strict):
    return (tuple(sorted((k,v) for k,v in a[0].items() if v)), a[1],strict)


def negative(l):return (tuple((k,-v) for k,v in l[0]),-l[1],not l[2])


def compact(dnf):
    unique=set()
    out=[]
    ram=RamProgress()
    for group in dnf:
        ram.tick()
        keep={}
        rejected=False
        for lit in group:
            if not lit[0]:
                if not (lit[1]<0 if lit[2] else lit[1]<=0):
                    rejected=True
                    break
            else:
                k=lit[:2]
                if k not in keep or lit[2]:keep[k]=lit
        if rejected:continue
        cl=tuple(sorted(keep.values(),key=lambda p:(p[0],p[1],p[2])))
        if cl not in unique:
            unique.add(cl)
            out.append(cl)
    return tuple(sorted(out,key=lambda p:(len(p),p)))


def join(a,b):
    return compact(x+y for x in a for y in b)


def union(a,b):return compact(list(a)+list(b))


def complement(dnf):
    truth=((),)
    for conj in dnf:
        truth=join(truth,compact([(negative(l),) for l in conj]))
    return truth


def encode(dnf):
    return [[{'coeff':{k:fraction_pair(v) for k,v in lit[0]},
              'const':fraction_pair(lit[1]),'strict':lit[2]} for lit in clause] for clause in dnf]


def get_atom(f):
    op=f['op']
    a=addition(affine(f['args'][0]),scalar(affine(f['args'][1]),-1))
    if op in ('ge','gt'):a=scalar(a,-1)
    if op in ('le','lt','ge','gt'):
        return compact([(L(a,op in ('lt','gt')), )])
    if op=='eq':
        return compact([(L(a,False),L(scalar(a,-1),False))])
    raise ValueError('QA02B_UNSUPPORTED_ATOM:'+op)


def eliminate(dnf,var):
    branches=[]
    ram=RamProgress()
    for clause in dnf:
        ram.tick()
        below=[];above=[];left=[]
        for lit in clause:
            terms=dict(lit[0]);coef=terms.pop(var,Q(0))
            if not coef:
                left.append(lit)
                continue
            endpoint=scalar((terms,lit[1]),-1/coef)
            (above if coef>0 else below).append((endpoint,lit[2]))
        for lower,strict_lower in below:
            for upper,strict_upper in above:
                ram.tick()
                left.append(L(addition(lower,scalar(upper,-1)),strict_lower or strict_upper))
        branches.append(tuple(left))
    return compact(branches)


class Producer:
    def __init__(self,sorts):
        self.sorts=sorts
        self.steps=[]

    def reduce(self,form):
        op=form['op']
        if op=='true':return ((),)
        if op=='false':return ()
        if op in ('eq','lt','le','gt','ge'):
            for t in form['args']:
                if self.sorts[t['sort']]!='rational':
                    raise ValueError('QA02B_NONRATIONAL_ATOM')
            return get_atom(form)
        if op=='not':return complement(self.reduce(form['arg']))
        if op in ('and','or','implies','iff'):
            args=[self.reduce(x) for x in form['args']]
            if op=='and':
                out=((),)
                for a in args:out=join(out,a)
                return out
            if op=='or':
                return compact(clause for a in args for clause in a)
            if op=='implies':return union(complement(args[0]),args[1])
            return union(join(args[0],args[1]),join(complement(args[0]),complement(args[1])))
        if op in ('exists','forall'):
            var=form['var']
            if self.sorts[var['sort']]!='rational':raise ValueError('QA02B_NONRATIONAL_QUANTIFIER')
            domain=self.reduce(form['guard']) if form['guard'] is not None else ((),)
            body=self.reduce(form['body'])
            pre=join(domain,body if op=='exists' else complement(body))
            post=eliminate(pre,var['name'])
            result=post if op=='exists' else complement(post)
            self.steps.append({'quantifier':op,'variable':var['name'],
                               'before':encode(pre),'projected':encode(post),
                               'after':encode(result)})
            return result
        raise ValueError('QA02B_NOT_IN_LINEAR_ORDERED_Q_LANGUAGE:'+op)


def solve(source):
    require_ram()
    compiled=compile_goal(source)
    replay_semantics(source,compiled)
    sem=compiled['semantics']
    producer=Producer(sem['sorts'])
    root=sem['statement']
    if sem['assumptions']:
        root={'op':'implies','args':[{'op':'and','args':[sem['assumptions'][k]
                                                     for k in sorted(sem['assumptions'])]},root]}
    reduced=producer.reduce(root)
    if sem['parameters']:
        claim='UNRESOLVED'
    else:
        if any(l[0] for clause in reduced for l in clause):
            raise ValueError('QA02B_UNBOUND_FREE_VARIABLE')
        claim='PROVED' if reduced else 'REFUTED'
    cert = {'schema':CERT,'source':source,'compiled':compiled,
            'checker_source_sha256':hashlib.sha256((Path(__file__).resolve().parent /
                'math_rational_qe_checker.py').read_bytes()).hexdigest(),
            'steps':producer.steps,'reduced':encode(reduced),'claim':claim}
    require_ram()
    return cert
