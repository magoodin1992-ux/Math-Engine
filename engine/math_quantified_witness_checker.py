"""QA-03: independently replayable, explicitly typed piecewise Skolem certificates.

This is a CHECKER, not a witness-search solver. A branch contains a finite,
ordered chain of deterministic witness terms or exact nonzero-scalar quotients.
Existence, mathematical property, and full input-domain coverage are decided
by independently replayed QA-02a/02b certificates for exact generated goals.
No finite sampling or self-reported producer status is trusted.
"""
from __future__ import annotations
from copy import deepcopy
from pathlib import Path
import hashlib
from math_arithmetic_semantics import require, sha
from math_goal_ir import compile_goal
from math_memory_guard import require_ram
from math_presburger_qe_checker import verify as check_Z, CERT as CERT_Z
from math_rational_qe_checker import verify as check_Q, CERT as CERT_Q

CERT='MATH_ENGINE_QA03_CONSTRUCTIVE_COVERAGE_CERT_V1'
REPLAY='MATH_ENGINE_QA03_CONSTRUCTIVE_COVERAGE_REPLAY_V1'


def vars_in(obj):
    if isinstance(obj,list):
        out=set()
        for item in obj:out|=vars_in(item)
        return out
    if not isinstance(obj,dict):return set()
    if obj.get('op')=='var':return {obj['name']}
    out=set()
    for val in obj.values():out|=vars_in(val)
    return out


def closed_formula(obj):
    if not isinstance(obj,dict):return False
    if obj.get('op') in ('exists','forall','pred'):return False
    return all(closed_formula(v) for v in obj.values() if isinstance(v,dict)) and all(
        closed_formula(v) for val in obj.values() if isinstance(val,list) for v in val if isinstance(v,dict))


def both(a,b):
    if a=={'op':'true'}:return b
    if b=={'op':'true'}:return a
    return {'op':'and','args':[a,b]}


def all_of(items):
    items=list(items)
    if not items:return {'op':'true'}
    return items[0] if len(items)==1 else {'op':'and','args':items}


def any_of(items):
    items=list(items)
    if not items:return {'op':'false'}
    return items[0] if len(items)==1 else {'op':'or','args':items}


def implies(a,b):
    return b if a=={'op':'true'} else {'op':'implies','args':[a,b]}


def binder(q,body):
    result={k:deepcopy(v) for k,v in q.items() if k!='body'}
    result['body']=body
    return result


def quantify(quantifiers,body):
    for q in reversed(quantifiers):body=binder(q,body)
    return body


def source_with_statement(source,statement):
    result=deepcopy(source)
    result['statement']=statement
    return result


def unpack(source):
    require(type(source) is dict and source.get('schema')=='MATH_ENGINE_GOAL_IR_V1',
            'QA03_SOURCE_SCHEMA')
    require(source.get('parameters')=={},'QA03_FREE_PARAMETERS_NEED_EXPLICIT_QUANTIFICATION')
    compile_goal(source)  # authentic source and all definitions are type-checked
    node=source['statement'];inputs=[]
    while node['op']=='forall':
        inputs.append(node);node=node['body']
    antecedent={'op':'true'}
    if node['op']=='implies':
        antecedent,node=node['args']
        require(closed_formula(antecedent),'QA03_ANTECEDENT_QUANTIFIERS_UNSUPPORTED')
    outputs=[]
    while node['op']=='exists':
        outputs.append(node);node=node['body']
    require(bool(outputs),'QA03_EXPECTED_EXISTENTIAL_WITNESS_BLOCK')
    original=[q['var'] for q in inputs+outputs]
    require(len(set(original))==len(original),'QA03_SHADOWED_PREFIX_REQUIRES_ALPHA_RENAMING')
    return inputs,antecedent,outputs,node


def graph_for(source,inputs,outputs,case):
    require(type(case) is dict and set(case)=={'guard','witnesses'},'QA03_CASE_FIELDS')
    require(type(case['guard']) is dict and closed_formula(case['guard']),
            'QA03_BRANCH_GUARD_MUST_BE_QUANTIFIER_FREE')
    require(vars_in(case['guard'])<=set(q['var'] for q in inputs),
            'QA03_GUARD_DEPENDS_ON_FUTURE_WITNESS')
    templates=case['witnesses']
    require(type(templates) is list and len(templates)==len(outputs),
            'QA03_EXACT_WITNESS_TUPLE_ARITY')
    known=set(q['var'] for q in inputs)
    sorts=source['signature']['sorts']
    formulas=[]
    for bound,template in zip(outputs,templates):
        require(type(template) is dict and template.get('kind') in ('term','exact_quotient'),
                'QA03_WITNESS_TEMPLATE_KIND')
        bound_name=bound['var'];bound_sort=bound['sort'];var={'op':'var','name':bound_name}
        if template['kind']=='term':
            require(set(template)=={'kind','term'},'QA03_TERM_TEMPLATE_FIELDS')
            require(vars_in(template['term'])<=known,'QA03_WITNESS_FUTURE_DEPENDENCY')
            formula={'op':'eq','args':[var,template['term']]}
        else:
            require(set(template)=={'kind','numerator','denominator','arithmetic_sort'},
                    'QA03_QUOTIENT_TEMPLATE_FIELDS')
            m=template['denominator'];arith=template['arithmetic_sort']
            require(type(m) is int and m!=0,'QA03_NONZERO_EXACT_DIVISOR_REQUIRED')
            require(arith in sorts and sorts[arith] in ('integer','rational'),
                    'QA03_EXACT_QUOTIENT_REQUIRES_Z_OR_Q')
            require(vars_in(template['numerator'])<=known,'QA03_WITNESS_FUTURE_DEPENDENCY')
            result_var=var if bound_sort==arith else {'op':'cast','arg':var,'to':arith}
            coefficient={'op':'num','sort':arith,'value':m if sorts[arith]=='integer' else [m,1]}
            formula={'op':'eq','args':[{'op':'mul','args':[coefficient,result_var]},
                                      template['numerator']]}
        formulas.append(formula)
        known.add(bound_name)
    return all_of(formulas)


def obligations(source,branches):
    inputs,antecedent,outputs,body=unpack(source)
    require(type(branches) is list and bool(branches),'QA03_NO_WITNESS_CASES')
    # Pure Z/N/P or pure Q, with exactly the same prior theory for each obligation.
    kinds=set(source['signature']['sorts'].values())
    require(kinds<= {'integer','natural','positive_integer'} or kinds=={'rational'},
            'QA03_MIXED_THEORY_BRIDGE_NOT_ESTABLISHED')
    backend='PRESBURGER_Z' if 'rational' not in kinds else 'LINEAR_Q'
    result=[('coverage',None,source_with_statement(source,
        quantify(inputs,implies(antecedent,any_of(case['guard'] for case in branches)))))]
    for index,case in enumerate(branches):
        graph=graph_for(source,inputs,outputs,case)
        condition=both(antecedent,case['guard'])
        define=quantify([{**{k:v for k,v in q.items() if k!='body'},'op':'exists'}
                         for q in outputs],graph)
        result.append(('existence',index,source_with_statement(source,
            quantify(inputs,implies(condition,define)))))
        assert_graph=quantify([{**{k:v for k,v in q.items() if k!='body'},'op':'forall'}
                               for q in outputs],implies(graph,body))
        result.append(('satisfaction',index,source_with_statement(source,
            quantify(inputs,implies(condition,assert_graph)))))
    # Compile every independently constructed proof obligation; this also checks
    # the exact sorts of all witness templates and conditions.
    for _,_,goal in result:compile_goal(goal)
    return backend,result


def verify(cert):
    require(type(cert) is dict and set(cert)=={
        'schema','source','branches','obligations','checker_source_sha256','claim'},
        'QA03_CERTIFICATE_FIELDS')
    require(cert['schema']==CERT and cert['claim']=='PROVED', 'QA03_CERTIFICATE_CLAIM')
    actual=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    require(cert['checker_source_sha256']==actual,'QA03_CHECKER_SOURCE_STALE')
    backend,expected=obligations(cert['source'],cert['branches'])
    ledger=cert['obligations']
    require(type(ledger) is list and len(ledger)==len(expected),
            'QA03_MISSING_BRANCH_OR_COVERAGE_PROOF')
    verified=[]
    for record,(kind,index,goal) in zip(ledger,expected):
        require(type(record) is dict and set(record)=={'kind','case','certificate'},
                'QA03_OBLIGATION_RECORD_FIELDS')
        require(record['kind']==kind and record['case']==index,
                'QA03_SWAPPED_OR_OMITTED_OBLIGATION')
        proof=record['certificate']
        require(type(proof) is dict and proof.get('source')==goal,
                'QA03_PROOF_DOES_NOT_MATCH_EXACT_OBLIGATION')
        require(proof.get('schema')==(CERT_Z if backend=='PRESBURGER_Z' else CERT_Q),
                'QA03_ARITHMETIC_BACKEND_MISMATCH')
        authority=check_Z(proof) if backend=='PRESBURGER_Z' else check_Q(proof)
        require(authority['mathematical_disposition']=='PROVED',
                'QA03_UNPROVED_WITNESS_COVERAGE_OR_CORRECTNESS:'+str(kind)+':'+str(index))
        verified.append({'kind':kind,'case':index,'authority_source':
                         authority['checker_source_sha256'],
                         'proved_goal_sha256':sha(goal['statement'])})
        require_ram()
    return {'schema':REPLAY,'mathematical_disposition':'PROVED',
            'proof_scope':'PIECEWISE_EXPLICIT_TYPED_SKOLEM_CHAIN_ALL_INPUTS',
            'exact_source_sha256':sha(cert['source']),
            'checker_source_sha256':actual,'theory':backend,
            'certified_witness_branches':len(cert['branches']),
            'verified_obligations':verified,'coverage_complete':True,
            'unique_witnesses_per_branch':True,'sampled_domain_only':False,
            'solver_self_attestation':False,'external_lean_kernel_verified':False}
