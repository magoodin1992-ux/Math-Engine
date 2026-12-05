"""Independent ME-QA-02a checker for exact integer Presburger elimination.

No producer imports. The trusted rules are affine-ring identities, integer
order equivalences, complete residue partitions and the least integer in a
congruence class above an affine lower bound. A solver assertion or hash does
not establish a theorem. If implementation resources run out, defer.
"""
from __future__ import annotations
from math import gcd, lcm
from pathlib import Path
import hashlib
from math_memory_guard import RamProgress, require_ram
from math_arithmetic_semantics import replay_semantics, require, sha

CERT='MATH_ENGINE_QA02A_PRESBURGER_ELIMINATION_CERT_V1'
REPLAY='MATH_ENGINE_QA02A_PRESBURGER_REPLAY_V1'


def form(terms,const):
    return ({n:int(v) for n,v in terms.items() if v},int(const))

def plus(a,b):
    c=dict(a[0]);
    for n,v in b[0].items():c[n]=c.get(n,0)+v
    return form(c,a[1]+b[1])

def times(a,k):return form({n:v*k for n,v in a[0].items()},a[1]*k)

def subtract(a,b):return plus(a,times(b,-1))

def literal(kind,p,mod=0,pol=True):
    return kind,tuple(sorted(p[0].items())),p[1],mod,pol

def opposite(x):
    kind,coeff,constant,mod,positive=x
    if kind=='mod':return kind,coeff,constant,mod,not positive
    return literal('le',plus(times((dict(coeff),constant),-1),({},1)))


def unique(terms):
    clauses=set();memo=RamProgress()
    for sentence in terms:
        memo.tick()
        seen=set();inconsistent=False
        for node in sentence:
            k,c,b,m,positive=node
            if k not in ('le','mod') or (k=='mod' and m<=0):
                raise ValueError('QA02A_CHECKER_ATOM_INVARIANT')
            if not c:
                value=(b<=0 if k=='le' else ((b%m==0)==positive))
                if not value:inconsistent=True;break
                continue
            if k=='mod' and m==1:
                if positive:continue
                inconsistent=True;break
            seen.add(node)
        if inconsistent or any(opposite(x) in seen for x in seen):continue
        clauses.add(tuple(sorted(seen,key=repr)))
    return tuple(sorted(clauses,key=repr))

TOP=((),)
BOTTOM=()

def intersection(a,b):return unique(x+y for x in a for y in b)
def disjunction(a,b):return unique((*a,*b))
def complement(dnf):
    out=TOP
    for clause in dnf:
        out=intersection(out,unique([(opposite(l),) for l in clause]))
    return out

def dump(dnf):
    return [[{'kind':x[0],'coeff':dict(x[1]),'const':x[2],
             'modulus':x[3],'positive':x[4]} for x in clause] for clause in dnf]


def affine(t,sorts):
    require(sorts[t['sort']] in ('integer','natural','positive_integer'),'QA02A_NON_INTEGER_KIND')
    op=t['op']
    if op=='num':
        require(type(t['value']) is int,'QA02A_BAD_INTEGER_LITERAL')
        return ({},t['value'])
    if op=='var':return ({t['name']:1},0)
    if op=='cast':
        require(sorts[t['arg']['sort']] in ('integer','natural','positive_integer'),'QA02A_BAD_CAST')
        return affine(t['arg'],sorts)
    if op=='neg':return times(affine(t['arg'],sorts),-1)
    if op in ('add','sub'):
        values=[affine(a,sorts) for a in t['args']]
        result=values[0]
        for val in values[1:]:
            result=plus(result,val if op=='add' else times(val,-1))
        return result
    if op=='mul':
        values=[affine(a,sorts) for a in t['args']]
        changing=[a for a in values if a[0]]
        require(len(changing)<=1,'QA02A_NONLINEAR_PRODUCT_NOT_ADMITTED')
        factor=1
        for val in values:
            if not val[0]:factor*=val[1]
        return times(changing[0],factor) if changing else ({},factor)
    raise ValueError('QA02A_UNSUPPORTED_INTEGER_ARITHMETIC:'+op)


def compare(f,sorts):
    op=f['op']
    a=affine(f['args'][0],sorts)
    b=affine(f['args'][1],sorts)
    difference=subtract(a,b)
    if op=='divides':
        require(not a[0],'QA02A_VARIABLE_DIVISOR')
        if a[1]==0:
            return intersection(unique([(literal('le',b),)]),unique([(literal('le',times(b,-1)),)]))
        return unique([(literal('mod',b,abs(a[1])),)])
    if op=='congruent':return unique([(literal('mod',difference,f['modulus']),)])
    if op=='eq':
        return intersection(unique([(literal('le',difference),)]),
                            unique([(literal('le',times(difference,-1)),)]))
    if op in ('lt','le'):
        adjusted=plus(difference,({},int(op=='lt')))
    elif op in ('ge','gt'):
        adjusted=plus(times(difference,-1),({},int(op=='gt')))
    else:raise ValueError('QA02A_NOT_A_COMPARISON')
    return unique([(literal('le',adjusted),)])


def remove_variable(expr,var):
    q=dict(expr[0]);c=q.pop(var,0)
    return c,(q,expr[1])


def quantifier_free_exists(dnf,var):
    """Derive each existential DNF branch using all integer residue/bound cases.

    Each modular constraint has an x-period m/gcd(m,a). One complete residue
    partition modulo D is sufficient. Scale inequalities by A=lcm(abs(a));
    y=A*x then has residue A*r modulo M=A*D. If both sides bounded, some
    lower bound L is maximum. Partition L modulo M and choose the first y in
    that residue at/above L. This is necessary/sufficient for all upper bounds.
    """
    produced=[];monitor=RamProgress()
    for clause in dnf:
        monitor.tick()
        periods=[];slopes=[]
        for kind,c,k,m,positive in clause:
            rate=dict(c).get(var,0)
            if rate:
                (slopes if kind=='le' else periods).append(abs(rate) if kind=='le'
                                      else m//gcd(m,rate))
        scale_coefficient=lcm(*slopes) if slopes else 1
        period=lcm(*periods) if periods else 1
        total_period=scale_coefficient*period
        bottoms=[];tops=[];remaining=[];modular=[]
        for kind,c,k,m,positive in clause:
            rate,other=remove_variable((dict(c),k),var)
            if not rate:remaining.append((kind,c,k,m,positive));continue
            if kind=='mod':modular.append((rate,other,m,positive));continue
            transformed=times(other,scale_coefficient//abs(rate))
            if rate<0:bottoms.append(transformed)
            else:tops.append(times(transformed,-1))
        for residue in range(period):
            monitor.tick()
            modulo_condition=list(remaining)
            for rate,other,m,positive in modular:
                modulo_condition.append(literal('mod',plus(other,({},rate*residue)),m,positive))
            if not bottoms or not tops:
                produced.append(tuple(modulo_condition))
                continue
            for candidate in bottoms:
                for value in range(total_period):
                    monitor.tick()
                    required=list(modulo_condition)
                    required.extend(literal('le',subtract(other,candidate)) for other in bottoms)
                    required.append(literal('mod',plus(candidate,({},-value)),total_period))
                    delta=(scale_coefficient*residue-value)%total_period
                    required.extend(literal('le',subtract(plus(candidate,({},delta)),upper)) for upper in tops)
                    produced.append(tuple(required))
    require_ram()
    return unique(produced)


class CertifiedInterpretation:
    def __init__(self,sorts,steps):
        self.sorts=sorts;self.steps=steps;self.current=0;self.nodes=0;self.remainder_index=0

    def rewrite_remainders(self,original):
        additional=[]
        def subterm(t):
            if t['op']=='mod':
                inner=subterm(t['arg'])
                sort=t['sort'];modulus=t['modulus']
                require(self.sorts[sort]!='positive_integer',
                        'QA02A_REMAINDER_MAY_BE_ZERO_IN_POSITIVE_SORT')
                self.remainder_index+=1
                residue={'op':'var','name':'qa2a_remainder_'+str(self.remainder_index),'sort':sort}
                n0={'op':'num','sort':sort,'value':0}
                nm={'op':'num','sort':sort,'value':modulus}
                assertion={'op':'and','args':[
                    {'op':'ge','args':[residue,n0]},
                    {'op':'lt','args':[residue,nm]},
                    {'op':'congruent','modulus':modulus,'args':[inner,residue]}]}
                additional.append((residue,assertion));return residue
            if t['op'] in ('neg','cast'):
                new=dict(t);new['arg']=subterm(t['arg']);return new
            if t['op'] in ('add','sub','mul','div','fun'):
                new=dict(t);new['args']=[subterm(v) for v in t['args']];return new
            return t
        updated=dict(original)
        updated['args']=[subterm(v) for v in original['args']]
        if not additional:return None
        for identifier,assertion in reversed(additional):
            updated={'op':'exists','var':identifier,'domain':None,'guard':None,
                     'body':{'op':'and','args':[assertion,updated]}}
        return updated

    def statement(self,s):
        self.nodes+=1
        if not self.nodes%256:require_ram()
        op=s['op']
        if op=='true':return TOP
        if op=='false':return BOTTOM
        if op in ('eq','lt','le','gt','ge','congruent','divides'):
            rewritten=self.rewrite_remainders(s)
            return self.statement(rewritten) if rewritten is not None else compare(s,self.sorts)
        if op=='not':return complement(self.statement(s['arg']))
        if op in ('and','or','implies','iff'):
            sub=[self.statement(a) for a in s['args']]
            if op=='and':
                out=TOP
                for a in sub:out=intersection(out,a)
                return out
            if op=='or':
                out=BOTTOM
                for a in sub:out=disjunction(out,a)
                return out
            require(len(sub)==2,'QA02A_LOGIC_ARITY')
            if op=='implies':return disjunction(complement(sub[0]),sub[1])
            return disjunction(intersection(sub[0],sub[1]),
                               intersection(complement(sub[0]),complement(sub[1])))
        if op in ('exists','forall'):
            var=s['var'];x=var['name'];kind=self.sorts[var['sort']]
            require(kind in ('integer','natural','positive_integer'),'QA02A_BINDER_NOT_INTEGER')
            allowed=TOP
            if kind!='integer':
                allowed=unique([(literal('le',({x:-1},1 if kind=='positive_integer' else 0)),)])
            if s['guard'] is not None:
                allowed=intersection(allowed,self.statement(s['guard']))
            body=self.statement(s['body'])
            prior=intersection(allowed, body if op=='exists' else complement(body))
            after_elimination=quantifier_free_exists(prior,x)
            finished=after_elimination if op=='exists' else complement(after_elimination)
            require(self.current<len(self.steps),'QA02A_MISSING_CERTIFICATE_STEP')
            step=self.steps[self.current];self.current+=1
            require(step=={'op':op,'variable':x,'before':dump(prior),
                           'projected':dump(after_elimination),'after':dump(finished)},
                    'QA02A_INVALID_INTEGER_ELIMINATION_STEP')
            return finished
        raise ValueError('QA02A_FORMULA_OUTSIDE_CERTIFIED_FRAGMENT:'+op)


def verify(cert):
    require(type(cert) is dict and set(cert)=={
        'schema','source','compiled','checker_source_sha256','steps','reduced','claim'},
        'QA02A_CERTIFICATE_FIELDS')
    require(cert['schema']==CERT,'QA02A_CERTIFICATE_SCHEMA')
    source_hash=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    require(cert['checker_source_sha256']==source_hash,'QA02A_CHECKER_SOURCE_STALE')
    semantic=replay_semantics(cert['source'],cert['compiled'])
    sem=cert['compiled']['semantics']
    require(type(cert['steps']) is list,'QA02A_CERTIFICATE_STEPS')
    require_ram()
    replay=CertifiedInterpretation(sem['sorts'],cert['steps'])
    root=sem['statement']
    if sem['assumptions']:
        root={'op':'implies','args':[{'op':'and','args':[sem['assumptions'][k]
              for k in sorted(sem['assumptions'])]},root]}
    result=replay.statement(root)
    require(replay.current==len(cert['steps']),'QA02A_EXTRA_CERTIFICATE_STEPS')
    require(dump(result)==cert['reduced'],'QA02A_FORGED_RESULT')
    if sem['parameters']:
        classification='UNRESOLVED';scope='OPEN_PARAMETER_QF_EQUIVALENCE_ONLY'
    else:
        require(all(not l[1] for clause in result for l in clause),
                'QA02A_UNELIMINATED_INTEGER_VARIABLE')
        classification='PROVED' if result else 'REFUTED'
        scope='CLOSED_INTERPRETED_PRESBURGER_RELATIVE_TO_NAMED_ASSUMPTIONS'
    require(cert['claim']==classification,'QA02A_FORGED_TRUTH_DISPOSITION')
    return {'schema':REPLAY,'mathematical_disposition':classification,
            'source_sha256':semantic['source_sha256'],
            'checker_source_sha256':source_hash,
            'exact_statement_sha256':sha(sem['statement']),
            'exact_assumptions_sha256':sha(sem['assumptions']),
            'semantic_scope':scope,'replayed_elimination_steps':replay.current,
            'checked_formula_nodes':replay.nodes,
            'theory':'INTEGER_PRESBURGER_WITH_TYPED_NATURAL_AND_POSITIVE_INTEGER_GUARDS',
            'uninterpreted_finite_countermodel':False,'solver_self_attestation':False,
            'lean_kernel_verified':False}
