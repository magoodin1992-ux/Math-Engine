"""ME-QA-02a: exact, certificate-producing foreground Presburger quantifier elimination.

Producer is NOT proof authority. math_presburger_qe_checker re-derives every
elimination separately from source. Unbounded number-theoretic rule, bounded
only by effective RAM and actual interpreter/execution resources.

Accepted arithmetic core: Z/N/N+ linear terms, exact integer constants,
constant-modulus congruence/divisibility, arbitrary Boolean quantifier nesting.
Variable-divisor and mod-valued terms remain explicit OPEN subdependencies.
"""
from __future__ import annotations
from math import gcd, lcm
from pathlib import Path
import hashlib
from math_goal_ir import compile_goal
from math_arithmetic_semantics import replay_semantics
from math_memory_guard import RamProgress, require_ram
from math_presburger_qe_checker import CERT


def add(a,b,sign=1):
    d=dict(a[0]);
    for k,v in b[0].items():d[k]=d.get(k,0)+sign*v
    return ({k:v for k,v in d.items() if v},a[1]+sign*b[1])

def scale(a,k):
    return ({n:v*k for n,v in a[0].items() if v*k},a[1]*k)

def lin(t,sorts):
    if sorts[t['sort']] not in ('integer','natural','positive_integer'):
        raise ValueError('QA02A_NON_INTEGER_SORT')
    op=t['op']
    if op=='num':return ({},t['value'])
    if op=='var':return ({t['name']:1},0)
    if op=='cast':
        if sorts[t['arg']['sort']] not in ('integer','natural','positive_integer'):
            raise ValueError('QA02A_NONINTEGER_CAST')
        return lin(t['arg'],sorts)
    if op=='neg':return scale(lin(t['arg'],sorts),-1)
    if op in ('add','sub'):
        acc=lin(t['args'][0],sorts)
        for v in t['args'][1:]:acc=add(acc,lin(v,sorts),-1 if op=='sub' else 1)
        return acc
    if op=='mul':
        parts=[lin(t0,sorts) for t0 in t['args']]
        variable=[p for p in parts if p[0]]
        if len(variable)>1:raise ValueError('QA02A_NONLINEAR_TERM_OPEN')
        const=1
        for p in parts:
            if not p[0]:const*=p[1]
        return scale(variable[0],const) if variable else ({},const)
    raise ValueError('QA02A_OUTSIDE_PRESBURGER_TERM:'+op)


def atom(kind,poly,modulus=0,positive=True):
    return (kind,tuple(sorted((n,v) for n,v in poly[0].items() if v)),poly[1],modulus,positive)

def reverse(l):
    if l[0]=='mod':return (l[0],l[1],l[2],l[3],not l[4])
    return atom('le',add(scale((dict(l[1]),l[2]),-1),({},1)))


def clean(clauses):
    found=set();result=[];progress=RamProgress()
    for clause in clauses:
        progress.tick();keep=set();bad=False
        for lit in clause:
            k,v,c,m,pos=lit
            if k=='mod' and m<=0:raise ValueError('QA02A_BAD_MODULUS')
            if not v:
                holds=(c<=0) if k=='le' else ((c%m==0)==pos)
                if not holds:bad=True;break
                continue
            if k=='mod' and m==1:
                if pos:continue
                bad=True;break
            keep.add(lit)
        if bad:continue
        if any(reverse(l) in keep for l in keep):continue
        group=tuple(sorted(keep,key=repr))
        if group not in found:found.add(group);result.append(group)
    return tuple(sorted(result,key=repr))

TRUE=((),);FALSE=()

def AND(a,b):return clean(x+y for x in a for y in b)
def OR(a,b):return clean((*a,*b))
def NOT(a):
    out=TRUE
    for group in a:out=AND(out,clean([(reverse(l),) for l in group]))
    return out

def serialize(dnf):
    return [[{'kind':q[0],'coeff':dict(q[1]),'const':q[2],
              'modulus':q[3],'positive':q[4]} for q in clause] for clause in dnf]

def base_atom(f,sorts):
    kind=f['op']
    if kind in ('eq','lt','le','gt','ge','congruent','divides'):
        left=lin(f['args'][0],sorts);right=lin(f['args'][1],sorts)
    if kind=='divides':
        if left[0]:raise ValueError('QA02A_VARIABLE_DIVISOR_OUTSIDE_PRESBURGER')
        if left[1]==0:return AND(clean([(atom('le',right),)]),clean([(atom('le',scale(right,-1)),)]))
        return clean([(atom('mod',right,abs(left[1])),)])
    diff=add(left,right,-1)
    if kind=='congruent':return clean([(atom('mod',diff,f['modulus']),)])
    if kind=='eq':return AND(clean([(atom('le',diff),)]),clean([(atom('le',scale(diff,-1)),)]))
    if kind in ('lt','le'):
        return clean([(atom('le',add(diff,({},1 if kind=='lt' else 0))),)])
    if kind in ('gt','ge'):
        return clean([(atom('le',add(scale(diff,-1),({},1 if kind=='gt' else 0))),)])
    raise ValueError('QA02A_UNKNOWN_ATOM:'+kind)


def no_x(poly,x):
    p=dict(poly[0]);a=p.pop(x,0);return a,(p,poly[1])

def eliminate(dnf,x):
    """Residue-class elimination, with exact max-lower-bound disjunction.

    For each conjunction choose D so all modular truth values depend only on
    x mod D. Choose A=lcm of nonzero inequality x-coefficients and y=A*x.
    A lower bound L<=y, upper y<=U. For each residue r mod D, y=A*r (mod A*D).
    With maximum lower L, first admissible y is L+(A*r-L mod A*D), which is
    checked by a complete residue partition of L.
    """
    result=[];progress=RamProgress()
    for group in dnf:
        progress.tick();A=D=1
        for typ,coeff,c,m,pos in group:
            a=dict(coeff).get(x,0)
            if a:
                if typ=='le':A=lcm(A,abs(a))
                else:D=lcm(D,m//gcd(m,a))
        M=A*D
        lower=[];upper=[];fixed=[];mods=[]
        for typ,coeff,c,m,pos in group:
            a,rem=no_x((dict(coeff),c),x)
            if not a:fixed.append((typ,coeff,c,m,pos))
            elif typ=='mod':mods.append((a,rem,m,pos))
            else:
                bound=scale(rem,A//abs(a))
                (upper if a>0 else lower).append(scale(bound,-1) if a>0 else bound)
        for r in range(D):
            progress.tick()
            branch=list(fixed)
            for a,rem,m,pos in mods:
                branch.append(atom('mod',add(rem,({},a*r)),m,pos))
            if not lower or not upper:
                result.append(tuple(branch));continue
            target=A*r
            for L in lower:
                for residue in range(M):
                    progress.tick()
                    local=list(branch)
                    local.extend(atom('le',add(other,L,-1)) for other in lower)
                    local.append(atom('mod',add(L,({},-residue)),M))
                    adjustment=(target-residue)%M
                    local.extend(atom('le',add(add(L,({},adjustment)),U,-1)) for U in upper)
                    result.append(tuple(local))
        require_ram()
    return clean(result)


class Producer:
    def __init__(self,sorts):self.sorts=sorts;self.steps=[];self.mod_counter=0

    def atom_with_remainders(self,f):
        bindings=[]
        def walk(t):
            op=t['op']
            if op=='mod':
                argument=walk(t['arg']);s=t['sort'];m=t['modulus']
                if self.sorts[s]=='positive_integer':
                    raise ValueError('QA02A_POSITIVE_INTEGER_REMAINDER_SORT_INCOHERENT')
                self.mod_counter+=1
                v={'op':'var','name':'qa2a_remainder_'+str(self.mod_counter),'sort':s}
                zero={'op':'num','value':0,'sort':s}
                upper={'op':'num','value':m,'sort':s}
                constraint={'op':'and','args':[
                    {'op':'ge','args':[v,zero]},
                    {'op':'lt','args':[v,upper]},
                    {'op':'congruent','args':[argument,v],'modulus':m}]}
                bindings.append((v,constraint))
                return v
            if op in ('neg','cast'):
                q=dict(t);q['arg']=walk(t['arg']);return q
            if op in ('add','sub','mul','div','fun'):
                q=dict(t);q['args']=[walk(a) for a in t['args']];return q
            return t
        modified=dict(f)
        modified['args']=[walk(a) for a in f['args']]
        if not bindings:return None
        for v,constraint in reversed(bindings):
            modified={'op':'exists','var':v,'domain':None,'guard':None,
                      'body':{'op':'and','args':[constraint,modified]}}
        return modified

    def reduce(self,f):
        op=f['op']
        if op=='true':return TRUE
        if op=='false':return FALSE
        if op in ('eq','lt','le','gt','ge','congruent','divides'):
            expanded=self.atom_with_remainders(f)
            return self.reduce(expanded) if expanded is not None else base_atom(f,self.sorts)
        if op=='not':return NOT(self.reduce(f['arg']))
        if op in ('and','or','implies','iff'):
            vals=[self.reduce(g) for g in f['args']]
            if op=='and':
                res=TRUE
                for a in vals:res=AND(res,a)
                return res
            if op=='or':
                res=FALSE
                for a in vals:res=OR(res,a)
                return res
            if op=='implies':return OR(NOT(vals[0]),vals[1])
            return OR(AND(vals[0],vals[1]),AND(NOT(vals[0]),NOT(vals[1])))
        if op in ('exists','forall'):
            var=f['var'];x=var['name'];sort=self.sorts[var['sort']]
            if sort not in ('integer','natural','positive_integer'):
                raise ValueError('QA02A_NONINTEGER_BINDER')
            domain=TRUE
            if sort!='integer':
                domain=clean([(atom('le',({x:-1},1 if sort=='positive_integer' else 0)),)])
            if f['guard'] is not None:domain=AND(domain,self.reduce(f['guard']))
            body=self.reduce(f['body'])
            before=AND(domain,body if op=='exists' else NOT(body))
            projected=eliminate(before,x)
            after=projected if op=='exists' else NOT(projected)
            self.steps.append({'op':op,'variable':x,'before':serialize(before),
                               'projected':serialize(projected),'after':serialize(after)})
            return after
        raise ValueError('QA02A_OUTSIDE_PRESBURGER_FORMULA:'+op)


def solve(source):
    require_ram()
    compiled=compile_goal(source)
    replay_semantics(source,compiled)
    sem=compiled['semantics']
    reducer=Producer(sem['sorts'])
    root=sem['statement']
    if sem['assumptions']:
        root={'op':'implies','args':[{'op':'and','args':[sem['assumptions'][k]
               for k in sorted(sem['assumptions'])]},root]}
    reduced=reducer.reduce(root)
    if sem['parameters']:
        status='UNRESOLVED'
    else:
        if any(l[1] for group in reduced for l in group):
            raise ValueError('QA02A_FREE_VARIABLE_INTERNAL_ERROR')
        status='PROVED' if reduced else 'REFUTED'
    cert={'schema':CERT,'source':source,'compiled':compiled,
          'checker_source_sha256':hashlib.sha256((Path(__file__).parent/
                'math_presburger_qe_checker.py').read_bytes()).hexdigest(),
          'steps':reducer.steps,'reduced':serialize(reduced),'claim':status}
    require_ram()
    return cert
