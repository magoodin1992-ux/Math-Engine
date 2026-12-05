"""QA03: manually requested exact stride-inductive witness synthesis/execution.

Producer seeks certificates for exact reconstructed base/step obligations.
Evaluator executes only after independent replay. No automated test runner.
"""
from __future__ import annotations
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from fractions import Fraction

from math_goal_ir import digest
from math_memory_guard import require_ram
from math_quantified_induction import proof_source, replay_proof, _presburger_attempt
from math_quantified_witness import _term_value, _formula_value
from math_constructive_induction_checker import (CERT,verify,obligations,target_parts,replace,
                                                   require,exact)

REQUEST = 'MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_REQUEST_V1'
RESULT = 'MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_RESULT_V1'


def prove(request,engine):
    exact(request, {'schema','target','start','stride','bases','updates',
                    'base_proofs','step_proof','auto_discharge'},'CI_REQUEST_FIELDS')
    require(request['schema'] == REQUEST and type(request['auto_discharge']) is bool,
            'CI_REQUEST_SCHEMA')
    base_goals,step_goal = obligations(request['target'],request['start'],
                                     request['stride'],request['bases'],request['updates'])
    supplied = request['base_proofs']
    require(type(supplied) is list and len(supplied) == len(base_goals),
            'CI_BASE_PROOF_SLOTS_REQUIRED')
    results=[];missing=[]
    for index,(goal,proof) in enumerate(zip(base_goals,supplied)):
        require_ram()
        if proof is None and request['auto_discharge']:
            proof=_presburger_attempt(goal)
        if proof is None:
            missing.append({'base_residue':index,'obligation':goal})
        else:
            require(proof_source(proof)==goal,'CI_SUPPLIED_BASE_SOURCE_MISMATCH')
            require(replay_proof(proof,engine)['mathematical_disposition']=='PROVED',
                    'CI_SUPPLIED_BASE_UNPROVED')
        results.append(proof)
    step_proof=request['step_proof']
    if step_proof is None and request['auto_discharge']:
        step_proof=_presburger_attempt(step_goal)
    if step_proof is None:
        missing.append({'universal_recurrence_step':True,'obligation':step_goal})
    else:
        require(proof_source(step_proof)==step_goal,'CI_SUPPLIED_STEP_SOURCE_MISMATCH')
        require(replay_proof(step_proof,engine)['mathematical_disposition']=='PROVED',
                'CI_SUPPLIED_STEP_UNPROVED')
    if missing:
        return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                'exact_goal_sha256':digest(request['target']),
                'open_obligations':missing,'no_finite_sampling_promoted':True}
    checker=Path(__file__).parent/'math_constructive_induction_checker.py'
    cert={'schema':CERT,'target':request['target'],'start':request['start'],
          'stride':request['stride'],'bases':request['bases'],
          'updates':request['updates'],'base_proofs':results,
          'step_proof':step_proof,'checker_sha256':sha256(checker.read_bytes()).hexdigest(),
          'claim':'PROVED'}
    replay=verify(cert,engine)
    return {'schema':RESULT,'mathematical_disposition':'PROVED',
            'certificate':cert,'replay':replay}


def _affine_increment(term, name,sort):
    """Recognize w'=w+c (all C >=0 where N); enables logarithmic-size n inputs."""
    if term == {'op':'var','name':name}:
        return 0
    if type(term) is dict and term.get('op') == 'add':
        args=term.get('args')
        if type(args) is list and len(args)==2:
            for i in (0,1):
                if args[i] == {'op':'var','name':name}:
                    other=args[1-i]
                    if type(other) is dict and other.get('op')=='num' and other.get('sort')==sort:
                        return other.get('value') if type(other.get('value')) is int else None
    return None


def evaluate(certificate, input_value, engine):
    """Evaluate exact recurrence at one input; universal proof is replayed FIRST."""
    verify(certificate,engine)
    start,stride=certificate['start'],certificate['stride']
    n,nsort,outputs,formula=target_parts(certificate['target'],start)
    require(type(input_value) is int and input_value>=start,
            'CI_INPUT_OUTSIDE_CERTIFIED_NATURAL_DOMAIN')
    steps,residue=divmod(input_value-start,stride)
    base=certificate['bases'][residue]
    values={key:Fraction(value) for key,value in base.items()}
    aliases={o['var']:o['sort'] for o in outputs}
    increments={key:_affine_increment(certificate['updates'][key],key,aliases[key])
                for key in values}
    if all(delta is not None for delta in increments.values()):
        for key,delta in increments.items():
            require_ram()
            values[key] += steps*delta
    else:
        for step in range(steps):
            require_ram()
            original={n:Fraction(start+residue+step*stride),**values}
            values={key:_term_value(term,original)
                    for key,term in certificate['updates'].items()}
            for out in outputs:
                value=values[out['var']]
                kind=certificate['target']['signature']['sorts'][out['sort']]
                require(value.denominator==1 and
                        (kind!='natural' or value>=0) and
                        (kind!='positive_integer' or value>0),
                        'CI_RECURRENCE_OUTPUT_SORT_FAILURE')
    for out in outputs:
        kind=certificate['target']['signature']['sorts'][out['sort']]
        val=values[out['var']]
        require(val.denominator==1 and (kind!='natural' or val>=0) and
                (kind!='positive_integer' or val>0), 'CI_OUTPUT_TYPE_FAILURE')
    require(_formula_value(formula,{n:Fraction(input_value),**values}),
            'CI_OUTPUT_FAILED_VERIFIED_PROPERTY')
    return {'schema':'MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_EVALUATION_V1',
            'mathematical_disposition':'PROVED',
            'exact_goal_sha256':digest(certificate['target']),
            'input':input_value,'witnesses':{k:int(v) for k,v in values.items()},
            'residue':residue,'recurrence_steps':steps,
            'evaluation_mode':('SYMBOLIC_AFFINE_FAST_FORWARD'
                               if all(v is not None for v in increments.values())
                               else 'EXACT_FINITE_RECURRENCE'),
            'independent_universal_certificate_replayed':True}
