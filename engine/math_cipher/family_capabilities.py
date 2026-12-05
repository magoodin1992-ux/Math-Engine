"""G5: proof-carrying parent capability catalog and genuine cross-family support.

A CE UCEC certificate is checked by the *unaltered pinned CE replay kernel*;
its source evidence is rechecked with the independent Stage03 mathematical
verifier, not trusted because it has a signed hash. Only closed, sourced exact
proofs may become separately named atomic propositions in the LC kernel.

The atom denotes the *exact certified CE proposition*, not its interpretation
as an arbitrary FOL theory, so this is NOT a numeric-Q -> FOL axiomatization.
The native LC checker constructs/verifies the final propositional proof and
its actual root support is required for every credited family.
"""
from __future__ import annotations
from copy import deepcopy
from pathlib import Path
import hashlib,json,os,tempfile,re
try:
    import fcntl
except ImportError:
    fcntl = None

from .core import Cipher, CipherError, import_calculation, envelope, ident
from .planner import NativeProofSearch, parse_formula, predicate_table, PlanIncomplete, ResourceIncomplete
from .composition import digest, CompositionError

CATALOG_SCHEMA='MATH_ENGINE_G5_CERTIFIED_FAMILY_CATALOG_V1'
TASK_SCHEMA='MATH_ENGINE_G5_CROSS_FAMILY_TASK_V1'
RESULT_SCHEMA='MATH_ENGINE_G5_CROSS_FAMILY_RESULT_V1'
MAX_CATALOG=64
MAX_CERT_BYTES=200_000
FAMILIES={
 'CERT_POLY':('POLYNOMIAL_IDENTITIES','RATIONAL_IDENTITY'),
 'CERT_LP':('EXACT_LINEAR_OPTIMIZATION','LP_SHARP_MAX'),
 'CERT_FARKAS':('LINEAR_INFEASIBILITY','FARKAS_EMPTY'),
 'CERT_PSD':('SEMIDEFINITE_SOS','PSD_GRAM_SOS'),
}

class FamilyError(ValueError):pass

def require(ok,why):
    if not ok:raise FamilyError(why)

def canon(value):
    return json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)

def commitment(value):
    return hashlib.sha256(canon(value).encode()).hexdigest()

def family_atom(certificate):
    """Content-bound proposition: its truth comes ONLY from checked CE replay."""
    return 'G5_CERT_'+commitment({'source_and_rules_binding':certificate['source_and_rules_binding'],
            'goal':certificate['goal'],'context':certificate['context'],
            'evidence':certificate['evidence']})

def used_step_ids(certificate):
    steps={s['id']:s for s in certificate['steps']};result=set();active=set()
    def walk(i):
        require(i in steps and i not in active,'G5_BAD_PROOF_GRAPH')
        if i in result:return
        active.add(i)
        for dep in steps[i]['deps']:walk(dep)
        active.remove(i);result.add(i)
    walk(certificate['goal_step'])
    return result


def verify_certificate(cert,kernels):
    """One generalized bridge for four already-installed parent verifier rules."""
    try:
        envelope(cert,max_nodes=22000,max_depth=90)
        require(len(canon(cert).encode())<=MAX_CERT_BYTES,'G5_CERT_RESOURCE')
        require(type(cert) is dict and cert.get('schema')=='CE_TYPED_DERIVATION_V1','G5_CERT_SHAPE')
        require(cert.get('source_truth_authenticated') is False and
                cert.get('physical_truth_certified') is False,'G5_SOURCE_AUTHORITY_NOT_GRANTED')
        require(cert.get('open_assumptions')==[] and cert['context']['hypotheses']=={},
                'G5_CONDITIONAL_CE_NOT_CLOSED')
        require(cert.get('status')=='DERIVED_FORMAL','G5_INCORRECT_CE_EPISTEMIC_STATUS')
        native=kernels.calc.replay(cert)
        require(native.get('verified') is True and native['open_assumptions']==[],
                'G5_NATIVE_CE_UNVERIFIED')
        used=used_step_ids(cert)
        source_ids=set();families=set();leaves=[]
        for step in cert['steps']:
            if step['rule'] not in FAMILIES:continue
            if step['id'] not in used:continue
            name,dialect=FAMILIES[step['rule']]
            key=step['parameters'].get('certificate')
            require(key in cert['evidence'] and type(key) is str,'G5_MISSING_SOURCE_CERT')
            item=cert['evidence'][key]
            require(type(item) is dict and item.get('dialect')==dialect,'G5_DIALECT_MISMATCH')
            # Avoid authenticating a world-model claim just because the mathematical
            # certificate is internally sound. Only premise-free formal models are
            # allowed into this closed theorem-transport fragment.
            context=item.get('context',{})
            require(context.get('model')=='formal' and context.get('premises')==[] and
                    context.get('authority') in ('EXACT_FORMAL','FINITE_EXHAUSTIVE'),
                    'G5_UNJUSTIFIED_SOURCE_PREMISES')
            require(item.get('real_world_truth_certified') is False,'G5_WORLD_TRUTH_PROMOTION')
            kernels.calc.Base.replay(item) # parent independent mathematical witness
            source_ids.add(key);families.add(name)
            leaves.append({'step':step['id'],'source_id':key,'rule':step['rule'],
                          'source_scope':context['scope'],'source_proof_sha256':commitment(item)})
        require(bool(families),'G5_NO_APPROVED_FAMILY_PROOF_LEAF')
        require(set(cert['evidence'])==source_ids,'G5_UNUSED_OR_INVISIBLE_SOURCE_EVIDENCE')
        require(len(cert['steps'])<=128,'G5_PROOF_STEP_BUDGET')
        source_pin=commitment(cert)
        record=import_calculation(cert['goal'],cert['context'],source_id='G5_'+source_pin[:24],
                                  source_sha256=source_pin)
        graph=Cipher();graph.stage(record)
        cap_id='CE_'+source_pin
        return {'id':cap_id,'engine':'calculation','kernel':'PINNED_UCEC_COMPOSITION_REPLAY',
                'families':sorted(families),'source_proof_leaves':sorted(leaves,key=lambda x:x['step']),
                'atom':family_atom(cert),'certificate_sha256':source_pin,
                'mathematical_claim_sha256':commitment({'context':cert['context'],'goal':cert['goal']}),
                'cipher_record_id':record['record_id'],'cipher_semantic_id':record['semantic_id'],
                'source_truth_authenticated':False,'epistemic_status':'SCOPED_FORMAL_THEOREM',
                'interpretation':'CLOSED_CERTIFIED_CE_PROPOSITION_QUOTED_AS_FRESH_LC_ATOM',
                'native_steps_checked':native['checked_steps']}
    except (CipherError,ValueError,TypeError,KeyError,RecursionError,OverflowError) as e:
        raise FamilyError('G5_CERT_REJECTED:'+str(e)) from e


def empty_catalog(source_pins_sha256):
    require(bool(re.fullmatch('[a-f0-9]{64}',source_pins_sha256)),'G5_PIN_SHAPE')
    return {'schema':CATALOG_SCHEMA,'source_pins_sha256':source_pins_sha256,'entries':{}}


def verify_catalog(data,kernels,source_pins_sha256):
    require(type(data) is dict and set(data)=={'schema','source_pins_sha256','entries'},'G5_CATALOG_SHAPE')
    require(data['schema']==CATALOG_SCHEMA and data['source_pins_sha256']==source_pins_sha256,'G5_CATALOG_SOURCE_PIN')
    require(type(data['entries']) is dict and len(data['entries'])<=MAX_CATALOG,'G5_CATALOG_LIMIT')
    for cid,item in data['entries'].items():
        require(type(item) is dict and set(item)=={'certificate','verified_summary'},'G5_CATALOG_ENTRY_SHAPE')
        qualified=verify_certificate(item['certificate'],kernels)
        require(qualified==item['verified_summary'] and cid==qualified['id'],'G5_STORED_LICENSE_TAMPER')
    return data


def load_catalog(path,kernels,source_pins_sha256):
    path=Path(path)
    require(path.is_file() and path.stat().st_size<=12_000_000,'G5_CATALOG_MISSING_OR_LARGE')
    try:data=json.loads(path.read_text())
    except (UnicodeError,ValueError) as e:raise FamilyError('G5_CATALOG_UNREADABLE') from e
    return verify_catalog(data,kernels,source_pins_sha256)


def admit(path,certificate,kernels,source_pins_sha256):
    """File-locked atomic append; independent replay on every reload."""
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    with open(path.with_suffix(path.suffix+'.lock'),'a+b') as lock:
        if fcntl is not None:
            fcntl.flock(lock,fcntl.LOCK_EX)
        data=(load_catalog(path,kernels,source_pins_sha256) if path.exists()
              else empty_catalog(source_pins_sha256))
        license=verify_certificate(certificate,kernels)
        key=license['id'];old=data['entries'].get(key)
        if old:
            require(old=={'certificate':certificate,'verified_summary':license},'G5_SAME_ID_DIFFERENT_SOURCE')
            return {'disposition':'DEDUPLICATED','license':license,'total':len(data['entries'])}
        require(len(data['entries'])<MAX_CATALOG,'G5_CATALOG_LIMIT')
        data['entries'][key]={'certificate':deepcopy(certificate),'verified_summary':license}
        verify_catalog(data,kernels,source_pins_sha256)
        temporary=None
        try:
            with tempfile.NamedTemporaryFile('w',encoding='utf8',prefix='.g5_catalog_',dir=path.parent,delete=False) as f:
                temporary=Path(f.name);f.write(canon(data)+'\n');f.flush();os.fsync(f.fileno())
            os.replace(temporary,path)
            if os.name == 'posix':
                fd=os.open(path.parent,os.O_RDONLY)
                try:os.fsync(fd)
                finally:os.close(fd)
        finally:
            if temporary is not None and temporary.exists():temporary.unlink()
        return {'disposition':'ADMITTED_CERTIFIED_PARENT_CAPABILITY','license':license,'total':len(data['entries'])}


def inspect(data):
    rows=[deepcopy(x['verified_summary']) for _,x in sorted(data['entries'].items())]
    families=sorted({f for row in rows for f in row['families']})
    return {'schema':RESULT_SCHEMA,'disposition':'CERTIFIED_CAPABILITY_DISCOVERY',
            'capability_count':len(rows),'mathematical_families':families,
            'source_world_truth_claimed':False,'certificates':rows}


def compose(task,data,kernels):
    """Cross-family goal planner, genuinely checked by LC; parent math is checked again."""
    require(type(task) is dict and set(task)=={'schema','task_id','capability_ids','goal','external_h','budget','minimum_distinct_families'},'G5_TASK_SHAPE')
    require(task['schema']==TASK_SCHEMA,'G5_TASK_SCHEMA')
    ident(task['task_id'])
    envelope(task,max_nodes=5000,max_depth=70)
    cap_ids=task['capability_ids'];require(type(cap_ids) is list and 1<=len(cap_ids)<=12 and
          len(set(cap_ids))==len(cap_ids),'G5_CAPABILITY_LIST')
    require(all(type(cid) is str and cid in data['entries'] for cid in cap_ids),'G5_UNKNOWN_CAPABILITY')
    min_fam=task['minimum_distinct_families']
    require(type(min_fam) is int and 1<=min_fam<=4,'G5_FAMILY_THRESHOLD_SHAPE')
    budget=task['budget'];require(type(budget) is dict and set(budget)=={'max_steps','max_depth'},'G5_BUDGET_SHAPE')
    require(type(budget['max_steps']) is int and 1<=budget['max_steps']<=256 and
            type(budget['max_depth']) is int and 1<=budget['max_depth']<=32,'G5_BUDGET_RANGE')
    h=task['external_h'];require(type(h) is list and len(h)<=12,'G5_H_LIMIT')
    facts={cid:data['entries'][cid]['verified_summary']['atom'] for cid in cap_ids}
    roots={};binding={}
    for i,cid in enumerate(cap_ids):
        qualified=verify_certificate(data['entries'][cid]['certificate'],kernels)
        require(qualified==data['entries'][cid]['verified_summary'],'G5_CATALOG_MUTATED')
        key='r'+str(i);roots[key]=['pred',facts[cid],[]];binding[key]=cid
    for i,item in enumerate(h):
        require(type(item) is dict and set(item)=={'id','formula'},'G5_EXTERNAL_H_SHAPE')
        name=ident(item['id']);key='h'+str(i)
        roots[key]=parse_formula(item['formula'],facts)
        binding[key]='H:'+name
    target=parse_formula(task['goal'],facts)
    signature={'sorts':['Object'],'constants':{},'functions':{},
               'predicates':predicate_table([target]+list(roots.values()))}
    search=NativeProofSearch(roots,budget['max_steps'],budget['max_depth'])
    try:conclusion=search.prove(target)
    except (PlanIncomplete,ResourceIncomplete) as e:
        return {'schema':RESULT_SCHEMA,'disposition':('RESOURCE_INCOMPLETE' if isinstance(e,ResourceIncomplete)
            else 'UNKNOWN_IN_SEARCH_FRAGMENT'),'reason':str(e),'no_mathematical_conclusion':True}
    claim={'logic':'INTUITIONISTIC_FIRST_ORDER','signature':signature,
           'context':'MATH_ENGINE_G5_CROSS_FAMILY','premises':roots,'steps':search.steps,
           'goal':target,'conclusion_id':conclusion}
    result=kernels.logic_kernel.verify(claim)
    require(result.get('status')=='CERTIFIED_DERIVATION','G5_PARENT_LOGIC_REJECTED:'+str(result.get('reason')))
    used=set(result['root_premises_used']);ids=sorted({binding[x] for x in used if binding[x] in data['entries']})
    employed=sorted({fam for cid in ids for fam in data['entries'][cid]['verified_summary']['families']})
    conditions=sorted({binding[x] for x in used if binding[x].startswith('H:')})
    if len(employed)<min_fam:
        return {'schema':RESULT_SCHEMA,'disposition':'INSUFFICIENT_ACTUAL_CROSS_FAMILY_SUPPORT',
          'actual_families':employed,'required_distinct_families':min_fam,
          'no_mathematical_conclusion':True}
    return {'schema':RESULT_SCHEMA,'disposition':'PROVEN_CONDITIONAL' if conditions else 'PROVEN_CLOSED',
        'certificate_sha256':commitment(claim),'native_logic_proof_sha256':result['proof_hash'],
        'native_logic_steps_checked':result['steps_checked'],
        'mathematical_capabilities_actually_used':ids,'actual_mathematical_families':employed,
        'unasserted_external_conditions':conditions,'goal':target,
        'source_world_truth_claimed':False,'original_ce_certificates_replayed':len(ids),
        'transport_scope':'CERTIFICATE_BOUND_CLOSED_CE_THEOREMS_AS_LC_ATOMS',
        'interpretation_limit':'NO_UNLICENSED_RATIONAL_OR_QUANTIFIER_TRANSFER',
        'no_mathematical_conclusion':False}
