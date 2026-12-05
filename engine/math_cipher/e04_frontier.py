"""E04 scoped F15/F16/F17: finite countermodels, proof-producing Horn search,
and transactionally learned type-parametric search tactics.

No new inference axioms. Positive theorems are replayed by the pinned Logic
Engine and separate natural-deduction checker; negative entailment witnesses
are concrete finite many-sorted structures independently evaluated twice.
"""
from __future__ import annotations
import hashlib, json
from .theory_packs import load_catalog,commitment
from .e01_reasoning import require,exact_shape,_unsafe_partial,_partial_metadata,E01Limit
from .e01_secondary import replay as secondary_replay
from .e04_search import E04Constructor
from .e04_models import construct,independent_check,_canonical
from .e04_countercheck import verify as independent_model_replay
from .e04_methods import TacticStore,derive_profile
from .core import envelope,CipherError

SCHEMA='MATH_ENGINE_E04_REQUEST_V1'
RESULT='MATH_ENGINE_E04_RESULT_V1'
PROOF='MATH_ENGINE_E04_NATIVE_PROOF_V1'
COUNTER='MATH_ENGINE_E04_COUNTERMODEL_V1'

class E04Error(ValueError):pass

def _validate_task(task,pack,kernels,with_model=False):
    fields=('pack_id','premises','goal','domain_sizes','max_candidates') if with_model else ('pack_id','premises','goal','max_steps')
    exact_shape(task,fields,'E04_TASK_FIELDS')
    require(type(task['premises']) is dict and len(task['premises'])<=28 and all(type(k) is str and k.isidentifier() for k in task['premises']),'E04_ROOT_PREMISES')
    sig=kernels.logic.Signature(pack['signature'])
    for f in [task['goal'],*task['premises'].values()]:sig.formula(f)
    require(not _unsafe_partial(pack,[task['goal'],*task['premises'].values()]),'E04_PARTIAL_UNLICENSED')
    if with_model:
        require(type(task['max_candidates']) is int and 1<=task['max_candidates']<=8000,'E04_MODEL_BUDGET')
    else:
        require(type(task['max_steps']) is int and 1<=task['max_steps']<=220,'E04_STEP_BUDGET')
    return sig

def _proof_replay(proof,kernels,catalog):
    exact_shape(proof,('schema','pack_id','pack_sha256','claim'),'E04_PROOF_FIELDS')
    require(proof['schema']==PROOF,'E04_PROOF_SCHEMA')
    require(proof['pack_id'] in catalog['packs'],'E04_PACK_NOT_REGISTERED')
    pack=catalog['packs'][proof['pack_id']]['pack']
    require(commitment(pack)==proof['pack_sha256'],'E04_PROOF_PACK_PIN')
    claim=proof['claim'];require(type(claim) is dict,'E04_PROOF_CLAIM')
    require(claim.get('logic')==pack['logic_system'] and claim.get('signature')==pack['signature'],'E04_PROOF_CONTEXT')
    require(type(claim.get('premises')) is dict and type(claim.get('steps')) is list,'E04_PROOF_DAG')
    for f in [claim.get('goal'),*claim['premises'].values(),*(s.get('formula') for s in claim['steps'])]:
        require(f is not None and not _unsafe_partial(pack,[f]),'E04_PROOF_PARTIAL_UNLICENSED')
    require(not _partial_metadata(pack,claim['steps']),'E04_PROOF_PARTIAL_META')
    root=secondary_replay(claim,kernels.logic.Signature(pack['signature']))
    native=kernels.logic_kernel.verify(claim)
    require(native.get('status')=='CERTIFIED_DERIVATION' and root==native.get('root_premises_used'),'E04_PROOF_REPLAY_FAILED')
    return {'disposition':'PROOF_REPLAY_VERIFIED','native_proof_hash':native['proof_hash'],
            'root_premises_used':root,'independent_checks':['E01_SCOPED_ND','PINNED_LC_FOL'],
            'no_new_axioms':True}

def _counter_replay(cert,kernels,catalog):
    exact_shape(cert,('schema','pack_id','pack_sha256','logic_system','premises','goal','model','model_sha256'),'E04_COUNTER_FIELDS')
    require(cert['schema']==COUNTER and cert['pack_id'] in catalog['packs'],'E04_COUNTER_SCHEMA_OR_PACK')
    pack=catalog['packs'][cert['pack_id']]['pack']
    require(commitment(pack)==cert['pack_sha256'] and pack['logic_system']==cert['logic_system'],'E04_COUNTER_SOURCE_OR_LOGIC_CHANGED')
    sig=kernels.logic.Signature(pack['signature'])
    require(type(cert['premises']) is dict and len(cert['premises'])<=28 and all(type(k) is str and k.isidentifier() for k in cert['premises']),'E04_COUNTER_ROOTS')
    for f in [cert['goal'],*cert['premises'].values()]:sig.formula(f)
    require(not _unsafe_partial(pack,[cert['goal'],*cert['premises'].values()]),'E04_COUNTER_PARTIAL_UNLICENSED')
    require(hashlib.sha256(_canonical(cert['model']).encode()).hexdigest()==cert['model_sha256'],'E04_COUNTER_MODEL_HASH')
    require(independent_check(pack['signature'],cert['model'],cert['premises'],cert['goal']),'E04_COUNTERMODEL_FIRST_CHECK_FAILED')
    check=independent_model_replay(pack['signature'],cert['model'],cert['premises'],cert['goal'])
    return {'disposition':'COUNTERMODEL_REPLAY_VERIFIED','source_logic':pack['logic_system'],
            'non_entailment_only':True,'finite_model_validated':True,
            'independent_checker':check['second_evaluator']}

def _prove(task,pack,kernels):
    _validate_task(task,pack,kernels)
    try:
        constructor=E04Constructor(kernels,pack,task['premises'],task['goal'],pack['methods'],task['max_steps'])
        result=constructor.finish()
    except E01Limit as ex:
        return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(ex),'no_mathematical_conclusion':True}
    if 'proof' in result:
        result['proof']={'schema':PROOF,'pack_id':task['pack_id'],'pack_sha256':commitment(pack),'claim':result['proof']}
        _proof_replay(result['proof'],kernels,{'packs':{task['pack_id']:{'pack':pack}}})
    result['schema']=RESULT;result['pack_id']=task['pack_id'];result['pack_sha256']=commitment(pack)
    result['F16_scope']='BOUNDED_RANGE_RESTRICTED_MANY_SORTED_HORN_PLUS_E03_FOL'
    return result

def operate(req,kernels,catalog_path,source_hash,method_path):
    require(type(req) is dict and req.get('schema')==SCHEMA,'E04_REQUEST_SCHEMA')
    action=req.get('action')
    require(action in ('submit','countermodel','replay','replay_countermodel','learn','apply','methods'),'E04_ACTION')
    expected={'submit':('schema','action','task'),'countermodel':('schema','action','task'),
              'replay':('schema','action','proof'),'replay_countermodel':('schema','action','certificate'),
              'learn':('schema','action','proof'),'apply':('schema','action','method_id','task'),
              'methods':('schema','action')}
    exact_shape(req,expected[action],'E04_REQUEST_FIELDS')
    try:envelope(req,max_nodes=25000,max_depth=75)
    except CipherError as ex:raise E04Error('E04_REQUEST_RESOURCE:'+str(ex)) from ex
    catalog,_=load_catalog(catalog_path,kernels,source_hash)
    if action=='replay':return {'schema':RESULT,**_proof_replay(req['proof'],kernels,catalog)}
    if action=='replay_countermodel':return {'schema':RESULT,**_counter_replay(req['certificate'],kernels,catalog)}
    if action=='methods':
        with TacticStore(method_path,source_hash,read_only=True) as db:
            methods=db.list()
        return {'schema':RESULT,'disposition':'CHECKED_TACTICS_INDEX','methods':methods,
                'tactics_are_not_axioms':True}
    if action=='learn':
        checked=_proof_replay(req['proof'],kernels,catalog)
        profile=derive_profile(req['proof']['claim'])
        with TacticStore(method_path,source_hash) as db:
            result=db.learn(profile,req['proof'])
        return {'schema':RESULT,'disposition':result['admission'],'method_id':result['method_id'],
                'profile':profile,'original_native_proof_hash':checked['native_proof_hash'],
                'tactic_is_not_axiom':True}
    task=req['task'];require(type(task) is dict and task.get('pack_id') in catalog['packs'],'E04_PACK_UNKNOWN')
    pack=catalog['packs'][task['pack_id']]['pack']
    if action=='apply':
        require(type(req['method_id']) is str and len(req['method_id'])==64,'E04_METHOD_ID')
        with TacticStore(method_path,source_hash,read_only=True) as db:profile,origin=db.get(req['method_id'])
        # License must still hold under the current pinned source catalog.
        _proof_replay(origin,kernels,catalog)
        require(profile['kind']=='CONJUNCTIVE_HORN_FORWARD','E04_METHOD_UNSUPPORTED')
        result=_prove(task,pack,kernels)
        if result['disposition'] in ('PROVEN_CONDITIONAL','PROVEN_CLOSED'):
            actual=set(s['rule'] for s in result['proof']['claim']['steps'])
            require(set(profile['required_native_rules']).issubset(actual),'E04_METHOD_NOT_USED')
            result['reused_method_id']=req['method_id'];result['method_transfer_checked']=True
        return result
    if action=='submit':return _prove(task,pack,kernels)
    _validate_task(task,pack,kernels,with_model=True)
    result=construct(pack['signature'],task['premises'],task['goal'],task['domain_sizes'],task['max_candidates'],pack=pack)
    if result['disposition']=='COUNTERMODEL_CERTIFIED_FINITE_STRUCTURE':
        cert={'schema':COUNTER,'pack_id':task['pack_id'],'pack_sha256':commitment(pack),
              'logic_system':pack['logic_system'],'premises':task['premises'],
              'goal':task['goal'],'model':result.pop('model'),'model_sha256':result['model_sha256']}
        _counter_replay(cert,kernels,catalog)
        result['certificate']=cert
    result['schema']=RESULT;result['pack_id']=task['pack_id']
    result['F15_scope']='FINITE_UNINTERPRETED_MANY_SORTED_STRUCTURE_NOT_UNIVERSAL_SAT_COMPLETENESS'
    return result
