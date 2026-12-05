"""QA-03 deliberate foreground proof producer for explicit piecewise typed witnesses.

No unattended search, learning, or test harness. For each caller-supplied case,
prove coverage, existence, and correctness with current arithmetic QE and
independent replay. Unproved obligations stay OPEN, not mistaken for a proof.
"""
from pathlib import Path
import hashlib
from fractions import Fraction
from math_memory_guard import require_ram
from math_quantified_witness_checker import CERT,obligations,verify
from math_presburger_qe import solve as solve_Z
from math_presburger_qe_checker import verify as check_Z
from math_rational_qe import solve as solve_Q
from math_rational_qe_checker import verify as check_Q

REQUEST='MATH_ENGINE_QA03_CONSTRUCTIVE_WITNESS_REQUEST_V1'
RESULT='MATH_ENGINE_QA03_CONSTRUCTIVE_WITNESS_RESULT_V1'


def solve(request):
    if type(request) is not dict or set(request)!={'schema','source','branches'} or request['schema']!=REQUEST:
        raise ValueError('QA03_REQUEST_FIELDS_OR_SCHEMA')
    backend,requirements=obligations(request['source'],request['branches'])
    records=[]
    for kind,index,goal in requirements:
        require_ram()
        proof=solve_Z(goal) if backend=='PRESBURGER_Z' else solve_Q(goal)
        authority=check_Z(proof) if backend=='PRESBURGER_Z' else check_Q(proof)
        if authority['mathematical_disposition']!='PROVED':
            return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                    'reason':'WITNESS_CONSTRUCTION_FAILED_INDEPENDENT_OBLIGATION',
                    'failed_obligation':{'kind':kind,'case':index,
                                         'arithmetic_disposition':authority['mathematical_disposition'],
                                         'source':goal},
                    'proof_authority':{'replay_accepted':False,'complete_coverage':False}}
        records.append({'kind':kind,'case':index,'certificate':proof})
    checkfile=Path(__file__).parent/'math_quantified_witness_checker.py'
    certificate={'schema':CERT,'source':request['source'],
                 'branches':request['branches'],'obligations':records,
                 'checker_source_sha256':hashlib.sha256(checkfile.read_bytes()).hexdigest(),
                 'claim':'PROVED'}
    replay=verify(certificate)
    return {'schema':RESULT,'mathematical_disposition':'PROVED',
            'certificate':certificate,'replay':replay,
            'proof_authority':{'replay_accepted':True,'complete_coverage':True,
                               'explicit_typed_witnesses':True}}


def _term_value(term,values):
    """Exact evaluator for proof-carrying, pure arithmetic witness templates."""
    op=term['op']
    if op=='var':return values[term['name']]
    if op=='num':
        v=term['value']
        return Fraction(*v) if isinstance(v,list) else Fraction(v)
    if op=='cast':return _term_value(term['arg'],values)
    if op=='neg':return -_term_value(term['arg'],values)
    if op in ('add','sub','mul'):
        args=[_term_value(x,values) for x in term['args']]
        if op=='add':return sum(args,Fraction(0))
        if op=='sub':return args[0]-args[1]
        product=Fraction(1)
        for v in args:product*=v
        return product
    if op=='div':
        a,b=[_term_value(x,values) for x in term['args']]
        if b==0:raise ValueError('QA03_CONCRETE_ZERO_DIVISOR')
        return a/b
    if op=='mod':
        value=_term_value(term['arg'],values)
        if value.denominator!=1:raise ValueError('QA03_CONCRETE_NONINTEGER_MOD')
        return Fraction(int(value)%term['modulus'])
    raise ValueError('QA03_CONCRETE_TERM_NOT_EXECUTABLE:'+op)


def _formula_value(f,values):
    op=f['op']
    if op=='true':return True
    if op=='false':return False
    if op=='not':return not _formula_value(f['arg'],values)
    if op=='and':return all(_formula_value(x,values) for x in f['args'])
    if op=='or':return any(_formula_value(x,values) for x in f['args'])
    if op=='implies':return not _formula_value(f['args'][0],values) or _formula_value(f['args'][1],values)
    if op=='iff':return _formula_value(f['args'][0],values)==_formula_value(f['args'][1],values)
    if op in ('eq','lt','le','gt','ge','congruent','divides'):
        a,b=(_term_value(x,values) for x in f['args'])
        if op=='eq':return a==b
        if op=='lt':return a<b
        if op=='le':return a<=b
        if op=='gt':return a>b
        if op=='ge':return a>=b
        if a.denominator!=1 or b.denominator!=1:
            raise ValueError('QA03_CONCRETE_NONINTEGER_CONGRUENCE')
        if op=='congruent':return (a-b)%f['modulus']==0
        return a==0 and b==0 or a!=0 and b%a==0
    raise ValueError('QA03_CONCRETE_FORMULA_NEEDS_QUANTIFIED_CHECK:'+op)


def evaluate_checked_witness(certificate,inputs):
    """Compute one actual witness tuple AFTER the universal certificate replays.

    This optional evaluator does not prove the theorem or replace the checked
    whole-domain certificate. Out-of-domain inputs and unknown sorts fail closed.
    """
    from math_quantified_witness_checker import unpack
    verify(certificate)
    source=certificate['source']
    universals,antecedent,existentials,body=unpack(source)
    if set(inputs)!={u['var'] for u in universals}:
        raise ValueError('QA03_INCORRECT_INPUT_BINDINGS')
    sorts=source['signature']['sorts'];bindings={}
    for u in universals:
        name=u['var'];value=inputs[name];kind=sorts[u['sort']]
        if type(value) is int: value=Fraction(value)
        elif (kind=='rational' and type(value) in (list,tuple) and len(value)==2 and
              all(type(t) is int for t in value)):value=Fraction(*value)
        else:raise ValueError('QA03_BAD_CONCRETE_INPUT_TYPE')
        if (kind!='rational' and value.denominator!=1 or
            kind=='natural' and value<0 or kind=='positive_integer' and value<=0):
            raise ValueError('QA03_INPUT_OUTSIDE_DECLARED_DOMAIN')
        bindings[name]=value
        domain=u.get('domain')
        if domain is not None:
            if set(domain)!={'members'} or not any(
                _term_value(member,bindings)==value for member in domain['members']):
                raise ValueError('QA03_INPUT_OUTSIDE_FINITE_DOMAIN')
    if not _formula_value(antecedent,bindings):
        raise ValueError('QA03_INPUT_OUTSIDE_THEOREM_PREMISE')
    for case in certificate['branches']:
        if not _formula_value(case['guard'],bindings):continue
        result={}
        for bound,definition in zip(existentials,case['witnesses']):
            value=(_term_value(definition['term'],bindings) if definition['kind']=='term'
                   else _term_value(definition['numerator'],bindings)/definition['denominator'])
            kind=sorts[bound['sort']]
            if (kind!='rational' and value.denominator!=1 or
                kind=='natural' and value<0 or kind=='positive_integer' and value<=0):
                raise ValueError('QA03_CONSTRUCTED_WITNESS_WRONG_SORT')
            result[bound['var']]=value;bindings[bound['var']]=value
            domain=bound.get('domain')
            if domain is not None:
                if set(domain)!={'members'} or not any(
                    _term_value(member,bindings)==value for member in domain['members']):
                    raise ValueError('QA03_WITNESS_OUTSIDE_FINITE_DOMAIN')
        if not _formula_value(body,bindings):
            raise ValueError('QA03_CONSTRUCTED_WITNESS_FAILED_BODY')
        return {k:([v.numerator,v.denominator] if sorts[q['sort']]=='rational' else int(v))
                for q in existentials for k,v in [(q['var'],result[q['var']])]}
    raise ValueError('QA03_CERTIFIED_INPUT_HAS_NO_BRANCH_INTERNAL_ERROR')
