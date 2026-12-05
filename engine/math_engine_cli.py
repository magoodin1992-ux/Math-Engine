#!/usr/bin/env python3
"""Stable JSON request interface for scoped G3 Math Engine.

Commands: init, task, status, verify. Task bodies must be typed, not prose.
All trusted source checkers are loaded read-only from pinned parent archives.
"""
import argparse,json,os,pathlib,sys
from math_cipher.parent_runtime import ParentKernels,filehash
from math_cipher.e01_reasoning import operate as e01_operate, E01Error, E01Limit, SCHEMA as E01_SCHEMA, RESULT as E01_RESULT
from math_cipher.e02_foundations import operate as e02_operate, E02Error, E02Limit, RESULT as E02_RESULT
from math_cipher.e01_secondary import SecondaryError
from math_cipher.e03_generalization import operate as e03_operate, E03Error, E01Limit, SCHEMA as E03_SCHEMA, RESULT as E03_RESULT
from math_cipher.e04_frontier import operate as e04_operate, E04Error, SCHEMA as E04_SCHEMA, RESULT as E04_RESULT
from math_cipher.broad_math import (execute as broad_execute, BroadError, BroadResource, FAMILIES, RESULT as BROAD_RESULT)
from math_cipher.broad_replay import replay as broad_replay
from math_cipher.knowledge import KnowledgeStore,KnowledgeError
from math_cipher.core import CipherError
from math_cipher.planner import execute,TaskError,PlanIncomplete,ResourceIncomplete
from math_cipher.composition import CompositionError,CompositionIncomplete
from math_cipher.theory_packs import (REQUEST_SCHEMA,RESPONSE_SCHEMA,TheoryError,install_catalog,load_catalog)
from math_cipher.goal_synthesis import (execute as synthesize_goal, SynthesisError)
from math_cipher.method_learning import (MethodStore, MethodError, NotApplicable,
    RESULT_SCHEMA as G7_RESULT)
from math_cipher.family_capabilities import (FamilyError,load_catalog as load_family_catalog,
    admit as admit_family,inspect as inspect_families,compose as compose_families,RESULT_SCHEMA as FAMILY_RESULT)
ROOT=pathlib.Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser()
    p.add_argument('command',choices=('init','task','status','verify','theory','family','synthesize','method','broad','reason','foundations','generalize','frontier'))
    p.add_argument('--store',default=str(ROOT/'knowledge'/'MATH_ENGINE_LEARNING.sqlite'))
    p.add_argument('--parents-dir',default=os.environ.get('ME_G1_PARENT_SOURCES'),required=False)
    p.add_argument('--input',help='Typed task JSON file; otherwise stdin')
    p.add_argument('--no-learn',action='store_true')
    p.add_argument('--catalog',default=str(ROOT/'knowledge'/'MATH_ENGINE_THEORY_CATALOG.json'))
    p.add_argument('--family-catalog',default=str(ROOT/'knowledge'/'MATH_ENGINE_FAMILY_CATALOG.json'))
    p.add_argument('--method-store',default=str(ROOT/'knowledge'/'MATH_ENGINE_METHODS.sqlite'))
    p.add_argument('--e04-store',default=str(ROOT/'knowledge'/'MATH_ENGINE_E04_TACTICS.sqlite'))
    a=p.parse_args()
    source_hash=filehash(ROOT/'SOURCE_PINS.json')
    if a.command=='init':
        with KnowledgeStore(a.store,source_hash,create=True) as st:
            return {'status':'MATH_ENGINE_G3_STATE_INITIALIZED','store':st.validate_structure()}
    if a.command=='status':
        with KnowledgeStore(a.store,source_hash) as st:
            return {'status':'MATH_ENGINE_G3_STATE_VALID','store':st.validate_structure(),
                    'qualification':'G3_SCOPED_AFTER_FULL_EXAM_ONLY'}
    if not a.parents_dir:raise ValueError('PINNED_PARENT_ARCHIVES_DIR_REQUIRED')
    if a.command=='frontier':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        if a.no_learn and type(req) is dict and req.get('action')=='learn':
            return {'schema':E04_RESULT,'disposition':'REJECTED_READ_ONLY_METHOD_ADMISSION',
                    'no_mathematical_conclusion':True}
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            try:return e04_operate(req,k,a.catalog,source_hash,a.e04_store)
            except E01Limit as ex:
                return {'schema':E04_RESULT,'disposition':'RESOURCE_INCOMPLETE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
            except (E04Error,SecondaryError,TheoryError,CipherError,ValueError,KeyError,TypeError,IndexError,OverflowError,RecursionError) as ex:
                return {'schema':E04_RESULT,'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
    if a.command=='generalize':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            try:return e03_operate(req,k,a.catalog,source_hash)
            except E01Limit as ex:
                return {'schema':E03_RESULT,'disposition':'RESOURCE_INCOMPLETE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
            except (E03Error,SecondaryError,TheoryError,CipherError,ValueError,KeyError,TypeError,IndexError,OverflowError) as ex:
                return {'schema':E03_RESULT,'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
    if a.command=='foundations':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            try:return e02_operate(req,k,source_hash)
            except E02Limit as ex:
                return {'schema':E02_RESULT,'disposition':'RESOURCE_INCOMPLETE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
            except (E02Error,CipherError,TypeError,ValueError,KeyError,IndexError,OverflowError) as ex:
                return {'schema':E02_RESULT,'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
    if a.command=='reason':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            try:return e01_operate(req,k,a.catalog,source_hash)
            except E01Limit as ex:
                return {'schema':E01_RESULT,'disposition':'RESOURCE_INCOMPLETE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
            except (E01Error,SecondaryError,TheoryError,CipherError,ValueError,KeyError,TypeError) as ex:
                return {'schema':E01_RESULT,'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
    if a.command=='broad':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        if type(req) is not dict or req.get('schema')!='MATH_ENGINE_G8_REQUEST_V1':
            raise BroadError('G8_REQUEST_SCHEMA')
        action=req.get('action')
        expected={'submit':{'schema','action','task'},
                  'replay':{'schema','action','proof'},
                  'inspect':{'schema','action'},'verify':{'schema','action'}}
        if action not in expected or set(req)!=expected[action]:
            raise BroadError('G8_REQUEST_FIELDS')
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            family=load_family_catalog(a.family_catalog,k,source_hash)
            if action=='inspect':
                return {'schema':BROAD_RESULT,'disposition':'DECLARED_VERIFIED_G8_CAPABILITIES',
                        'families':sorted(set(FAMILIES.values())),
                        'source_kinds':dict(FAMILIES),
                        'source_qualification':'NATIVE_CE_REPLAY_FOR_OPTIMIZATION; EXACT_G8_CERTIFICATE_CHECKERS_FOR_NEW_FAMILIES',
                        'numeric_policy':'EXACT_FRACTIONS_OR_CERTIFIED_RATIONAL_ENCLOSURES_NO_FLOAT_UPGRADES',
                        'G5_approved_parent_certificates':len(family['entries']),
                        'G3_to_G7_interfaces_preserved':True}
            try:
                if action=='submit':return broad_execute(req['task'],k,family)
                if action=='replay':return broad_replay(req['proof'],k,family)
                # Check approved parent family catalog and G7 learned methods without mutation.
                from math_cipher.method_learning import MethodStore
                baseline=filehash(ROOT/'history'/'G6_ORIGINAL_CHECKPOINT.zip')
                with MethodStore(a.method_store,source_hash,baseline) as store:
                    methods=store.verify_all(family,k)
                return {'schema':BROAD_RESULT,'disposition':'G8_PARENT_AND_METHOD_REPLAY',
                        'approved_parent_capabilities':len(family['entries']),
                        'G7_learned_methods':methods['methods'], 'new_axioms':0}
            except BroadResource as ex:
                return {'schema':BROAD_RESULT,'disposition':'RESOURCE_INCOMPLETE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
            except (BroadError,FamilyError,CipherError,ValueError,KeyError,TypeError,OverflowError) as ex:
                return {'schema':BROAD_RESULT,'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
    if a.command=='method':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        if type(req) is not dict or req.get('schema')!='MATH_ENGINE_G7_REQUEST_V1':
            raise MethodError('G7_REQUEST_SCHEMA')
        action=req.get('action')
        expected={'learn':{'schema','action','task'},'solve':{'schema','action','task'},
                  'verify':{'schema','action'},'inspect':{'schema','action'}}
        if action not in expected or set(req)!=expected[action]:
            raise MethodError('G7_REQUEST_FIELDS')
        if action=='learn' and a.no_learn:raise MethodError('G7_NO_LEARN_FORBIDS_ADMISSION')
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            family=load_family_catalog(a.family_catalog,k,source_hash)
            baseline=filehash(ROOT/'history'/'G6_ORIGINAL_CHECKPOINT.zip')
            with MethodStore(a.method_store,source_hash,baseline) as store:
                if action=='inspect':
                    checked=store.verify_all(family,k)
                    rows=store.db.execute('SELECT method_id,program FROM methods ORDER BY method_id').fetchall()
                    return {'schema':G7_RESULT,'disposition':'REPLAYED_METHOD_CAPABILITIES',
                            'store':checked,'methods':[{'method_id':mid,
                            'source_roles':json.loads(p)['R']['source_roles'],
                            'proof_program_steps':len(json.loads(p)['H']['steps']),
                            'epistemic_status':'CHECKED_REUSABLE_TACTIC_NOT_THEOREM'}
                            for mid,p in rows]}
                if action=='verify':
                    return {'schema':G7_RESULT,'disposition':'G7_METHOD_STORE_INDEPENDENT_REPLAY',
                            'store':store.verify_all(family,k),
                            'parent_kernels_pinned':True,'new_axioms_admitted':0}
                try:
                    return store.admit(req['task'],family,k) if action=='learn' else store.solve(req['task'],family,k)
                except (MethodError, SynthesisError, FamilyError, CompositionError, NotApplicable, ValueError) as ex:
                    return {'schema':G7_RESULT,'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                            'reason':str(ex),'no_mathematical_conclusion':True}
    if a.command=='synthesize':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        if type(req) is not dict or req.get('schema')!='MATH_ENGINE_G6_REQUEST_V1' or set(req)!={'schema','task'}:
            raise SynthesisError('G6_REQUEST_SHAPE')
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            family=load_family_catalog(a.family_catalog,k,source_hash)
            try:return synthesize_goal(req['task'],family,k)
            except (SynthesisError,FamilyError,CompositionError,TaskError,ValueError) as ex:
                return {'schema':'MATH_ENGINE_G6_GOAL_SYNTHESIS_RESULT_V1',
                        'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
    if a.command=='family':
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        if type(req) is not dict or req.get('schema')!='MATH_ENGINE_G5_REQUEST_V1':
            raise FamilyError('G5_INVALID_REQUEST_SCHEMA')
        action=req.get('action')
        required={'install':{'schema','action','certificate'},
            'inspect_capabilities':{'schema','action'},
            'submit':{'schema','action','task'},
            'verify':{'schema','action'}}
        if action not in required or set(req)!=required[action]:
            raise FamilyError('G5_INVALID_REQUEST_SHAPE')
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            if action=='install':
                if a.no_learn:raise FamilyError('G5_NO_LEARN_FORBIDS_ADMISSION')
                return admit_family(a.family_catalog,req['certificate'],k,source_hash)
            family=load_family_catalog(a.family_catalog,k,source_hash)
            if action=='submit':
                try:return compose_families(req['task'],family,k)
                except (FamilyError,CompositionError,TaskError) as ex:
                    return {'schema':FAMILY_RESULT,'disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                            'reason':str(ex),'no_mathematical_conclusion':True}
            if action=='verify':
                with KnowledgeStore(a.store,source_hash) as st:old=st.verify_all(k)
                _,reg=load_catalog(a.catalog,k,source_hash)
                return {'schema':FAMILY_RESULT,'disposition':'G5_CAPABILITY_CATALOG_INDEPENDENT_REPLAY',
                        'families':inspect_families(family)['mathematical_families'],
                        'family_capabilities':len(family['entries']),
                        'G4_theory_packs':len(reg.capabilities()['packs']),
                        'G3_legacy_proof_methods_replayed':old['methods'],
                        'parent_kernels_pinned':True}
            _,reg=load_catalog(a.catalog,k,source_hash)
            out=inspect_families(family)
            out['G4_theory_packs']=list(sorted(reg.capabilities()['packs']))
            return out
    if a.command=='theory':
        # A single typed Math Engine entrypoint; no source interpretation or
        # user-supplied executable plugins are permitted.
        req=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
        if type(req) is not dict or req.get('schema')!=REQUEST_SCHEMA or req.get('action') not in ('install','inspect_capabilities','submit','verify'):
            raise TheoryError('INVALID_THEORY_REQUEST_CONTRACT')
        action=req['action']
        expected={'schema','action','pack'} if action=='install' else (
            {'schema','action','pack_id','goal'} if action=='submit' else {'schema','action'})
        if set(req)!=expected:raise TheoryError('INVALID_THEORY_REQUEST_SHAPE')
        with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
            if action=='install':
                if a.no_learn:raise TheoryError('NO_LEARN_FORBIDS_CATALOG_WRITE')
                return install_catalog(a.catalog,req['pack'],k,source_hash)
            obj,reg=load_catalog(a.catalog,k,source_hash)
            if action=='submit':return reg.find(req['pack_id'],req['goal'])
            if action=='inspect_capabilities':
                with KnowledgeStore(a.store,source_hash) as st:
                    legacy=st.verify_all(k)
                out=reg.capabilities();out['g3_legacy_checked_methods']=legacy['methods']
                with KnowledgeStore(a.store,source_hash) as legacy_store:
                    rows=legacy_store.db.execute('SELECT method_id,status FROM methods ORDER BY method_id').fetchall()
                out['g3_legacy_method_descriptors']=[{'namespace':'g3_legacy',
                    'method_id':mid,'status':status,'cross_theory_transport_license':False}
                    for mid,status in rows]
                out['g3_legacy_store_status']='INDEPENDENTLY_REPLAYED'
                return out
            with KnowledgeStore(a.store,source_hash) as st:legacy=st.verify_all(k)
            return {'schema':RESPONSE_SCHEMA,'status':'G4_THEORY_CATALOG_REPLAYED',
                    'pack_count':len(obj['packs']),'parent_pins_sha256':source_hash,
                    'g3_legacy_methods_independently_replayed':legacy['methods'],
                    'pack_capabilities':reg.capabilities()}
    with ParentKernels(a.parents_dir,ROOT/'SOURCE_PINS.json') as k:
        with KnowledgeStore(a.store,source_hash) as st:
            if a.command=='verify':
                return {'status':'SCOPED_G3_STATE_NATIVE_REPLAY_VALID','store':st.verify_all(k)}
            task=json.loads(pathlib.Path(a.input).read_text() if a.input else sys.stdin.read())
            try:return execute(task,k,st,learn=not a.no_learn)
            except ResourceIncomplete as ex:
                return {'schema':'MATH_ENGINE_TASK_RESULT_G3_V1','disposition':'RESOURCE_INCOMPLETE',
                        'reason':str(ex),'no_mathematical_conclusion':True}
            except PlanIncomplete as ex:
                return {'schema':'MATH_ENGINE_TASK_RESULT_G3_V1','disposition':'UNKNOWN_IN_DECLARED_SEARCH_FRAGMENT',
                        'reason':str(ex),'no_mathematical_conclusion':True}
            except (TaskError,CompositionError,KnowledgeError) as ex:
                return {'schema':'MATH_ENGINE_TASK_RESULT_G3_V1','disposition':'REJECTED_UNVERIFIED_OR_OUT_OF_SCOPE',
                        'reason':str(ex),'no_mathematical_conclusion':True}

if __name__=='__main__':
    try:out=main();print(json.dumps(out,indent=2,sort_keys=True))
    except Exception as ex:
        print(json.dumps({'status':'MATH_ENGINE_G3_FATAL_FAIL_CLOSED','reason':str(ex)}));sys.exit(1)
