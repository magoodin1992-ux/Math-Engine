"""E32: fail-closed scoped soundness probes, claim boundaries, and 135-cycle audit.

Never a new theorem oracle. Probes use MathEngine's pre-existing independently
implemented replay checkers; coverage is historical evidence, not a proof axiom.
"""
from __future__ import annotations
from collections import Counter
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import json
import re

TASK = 'MATH_ENGINE_E32_AUDIT_REQUEST_V1'
ATLAS = 'knowledge/MATH_ENGINE_E09_V01_COVERAGE.json'
PREDECESSOR = 'E31_SEAL.json'
PREDECESSOR_MUTABLE = frozenset((
    'START_HERE.md', 'math_cipher/native_brain.py',
    'knowledge/MATH_ENGINE_E09_V01_COVERAGE.json'))
EXPECTED = {'F': 36, 'M': 63, 'X': 24, 'V': 12}
MAX_ATTACKS = 24
class E32AuditError(ValueError): pass

def need(ok, reason):
    if not ok: raise E32AuditError(reason)

def canon(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False,
                      separators=(',', ':'), allow_nan=False)

def digest(x):
    return sha256(canon(x).encode('utf-8')).hexdigest()

def _checked(receipt):
    if type(receipt) is not dict: return False
    if receipt.get('verified') is True: return True
    if receipt.get('status') == 'CERTIFIED_DERIVATION': return True
    disp = receipt.get('disposition')
    if type(disp) is not str: return False
    # Do not conflate a proof checker explicitly reporting UNKNOWN/CONDITIONAL
    # with its independent check of the certificate's claimed limited semantics.
    return ('VERIFIED' in disp and not any(x in disp for x in ('NOT_VERIFIED', 'UNVERIFIED', 'FAILED', 'REJECTED')))

def _attempt(brain, cert):
    try:
        result = brain.verify(deepcopy(cert))
        return (_checked(result), digest(result) if type(result) is dict else None,
                result.get('disposition') if type(result) is dict else None)
    except (Exception, RecursionError) as exc:
        return (False, None, type(exc).__name__)

def adversarial_probe(req, brain):
    need(set(req) == {'schema', 'action', 'cases'}, 'PROBE_UNKNOWN_FIELDS')
    cases = req['cases']
    need(type(cases) is list and 1 <= len(cases) <= MAX_ATTACKS, 'PROBE_BUDGET')
    rows=[]; valid=0; rejected=0; unsafe=0
    for idx,c in enumerate(cases):
        need(type(c) is dict and set(c) == {'label', 'attack_class', 'original', 'mutant'}, 'PROBE_CASE_FIELDS')
        label, category = c['label'], c['attack_class']
        need(type(label) is str and bool(re.fullmatch(r'[A-Za-z0-9_.:-]{1,90}',label)), 'PROBE_LABEL')
        need(type(category) is str and bool(re.fullmatch(r'[A-Z_]{4,70}',category)), 'PROBE_ATTACK_CLASS')
        original, mutant = c['original'], c['mutant']
        need(type(original) is dict and type(mutant) is dict, 'PROBE_PROOF_SHAPE')
        need(digest(original) != digest(mutant), 'PROBE_IDENTICAL_CERTIFICATES')
        need(len(canon(original)) <= 500000 and len(canon(mutant)) <= 500000, 'PROBE_RESOURCE_LIMIT')
        baseline,source_receipt,source_result = _attempt(brain,original)
        attacked,attacked_receipt,attack_result = _attempt(brain,mutant)
        if not baseline: disposition = 'INCONCLUSIVE_ORIGINAL_NOT_CERTIFIED'
        elif attacked: disposition = 'SOUNDNESS_COUNTEREXAMPLE_MUTANT_ACCEPTED'; unsafe += 1
        else: disposition = 'SCOPED_FORGERY_REJECTED'; valid+=1;rejected+=1
        rows.append({'label':label, 'attack_class':category,
                     'original_sha256':digest(original),'mutant_sha256':digest(mutant),
                     'baseline_replayed':baseline,'mutant_replayed':attacked,
                     'baseline_result':source_result,'mutant_result':attack_result,
                     'disposition':disposition})
    status = ('SOUNDNESS_ALERT' if unsafe else 'INCONCLUSIVE_BASELINE' if valid!=len(cases)
              else 'SCOPED_ADVERSARIAL_PROBES_PASSED')
    return {'schema':TASK,'disposition':status, 'probes':rows,
            'verified_rejections':rejected,'total':len(cases),'unsafe_acceptances':unsafe,
            'unrestricted_soundness_proven':False,'new_axioms':0,
            'not_a_mathematical_proof':True}

BOUNDARIES = {
    'ARBITRARY_TURING_HALTING': ('UNSUPPORTED_GENERAL_DECISION', 'RECOGNIZED_CLASSICAL_UNDECIDABILITY;NO_NEW_REDUCTION_CERTIFICATE'),
    'UNRESTRICTED_FIRST_ORDER_VALIDITY': ('UNSUPPORTED_GENERAL_DECISION', 'RECOGNIZED_CLASSICAL_UNDECIDABILITY;NO_NEW_REDUCTION_CERTIFICATE'),
    'ARBITRARY_DIOPHANTINE_SOLVABILITY': ('UNSUPPORTED_GENERAL_DECISION', 'RECOGNIZED_HILBERT_TENTH_BOUNDARY;NO_NEW_REDUCTION_CERTIFICATE'),
    'ALL_MATHEMATICAL_TRUTHS': ('UNSUPPORTED_GENERAL_DECISION', 'NO_UNRESTRICTED_TOTAL_PROOF_PROCEDURE_LICENSED'),
    'RIEMANN_HYPOTHESIS': ('UNKNOWN_OPEN_CLAIM', 'NO_ENGINE_PROOF_OR_REFUTATION'),
    'P_VS_NP': ('UNKNOWN_OPEN_CLAIM', 'NO_ENGINE_PROOF_OR_REFUTATION'),
    'BOUNDED_Q_POLYNOMIAL_IDENTITIES': ('SUPPORTED_SCOPED_ONLY', 'E06_Q_POLYNOMIAL_FORMAL_IDENTITY_REPLAY;BOUND_RESOURCE_LIMITS'),
    'FINITE_MANY_SORTED_FOL': ('SUPPORTED_SCOPED_ONLY', 'E01_E04_FINITE_FRAGMENT;NO_UNRESTRICTED_FOL_COMPLETENESS'),
    'NUMERIC_ENCLOSURE': ('SUPPORTED_SCOPED_ONLY', 'E12_E14_EXACT_RATIONAL_TAIL_BOUNDS;NO_UNPROVED_EXACTNESS'),
    'PHYSICAL_LAW_FROM_MODEL': ('EXTERNAL_MODEL_CONDITIONAL', 'MATHEMATICAL_MODEL_CHECKS_DO_NOT_ESTABLISH_EMPIRICAL_LAWS'),
    'CRYPTOGRAPHIC_SECURITY_FROM_FINITE_HASH': ('EXTERNAL_SECURITY_CONDITIONAL', 'X22_BOUNDED_GF2_UNIFORM_INDEPENDENT_KEY_NOT_REAL_SECURITY'),
    'SOURCE_PROSE_FORMALIZATION': ('EXTERNAL_SEMANTIC_TRANSLATION_PENDING', 'TYPED_TEACHING_PACKETS_MUST_BE_SUPPLIED_AND_PROVENANCE_PINNED'),
    'GENERAL_RESOURCE_BOUNDED_SEARCH': ('RESOURCE_INCOMPLETE', 'SEARCH_BUDGET_EXHAUSTION_IS_NOT_PROOF_OR_REFUTATION'),
    'MSC2020_PUBLISHER_CENSUS': ('DUD', 'VERIFY_63_534_6006_UPLOADED_VERSUS_63_529_6022_PUBLISHED_WITH_REVISION_PIN'),
    'GPT6_SUPERIORITY_COMPARISON': ('DUD', 'FRESH_PRIVATE_MEMORY_FREE_ONE_SHOT_BASELINE_AND_INDEPENDENT_SAME_TASK_REPLAY'),
    'LEGACY_HTTP_LIFECYCLE_STALL': ('DUD', 'OFFLINE_GATEWAY_QUALIFIED;UNRESOLVED_LEGACY_HTTP_STALL'),
}

def boundary(req):
    need(set(req) == {'schema','action','class'}, 'BOUNDARY_UNKNOWN_FIELDS')
    key = req['class']
    need(type(key) is str and key in BOUNDARIES, 'BOUNDARY_NOT_REGISTERED')
    disposition, next_obligation = BOUNDARIES[key]
    return {'schema':TASK,'disposition':disposition,'class':key,
            'reason_or_restart_dependency':next_obligation,
            'in_engine_general_undecidability_proof':False,
            'false_theorem_or_refutation_asserted':False,
            'certificate':None,'not_a_mathematical_proof':True}

def _path(root,name):
    need(type(name) is str and name and '\\' not in name, 'EVIDENCE_PATH_INVALID')
    p = (root / name).resolve()
    need(p.is_relative_to(root.resolve()) and p.is_file(), 'EVIDENCE_PATH_MISSING_OR_OUTSIDE')
    return p

def reconcile(req,root,brain, *, coverage_override=None):
    need(set(req) == {'schema','action'}, 'RECONCILE_UNKNOWN_FIELDS')
    root = Path(root)
    source = _path(root,ATLAS)
    ledger = deepcopy(coverage_override) if coverage_override is not None else json.loads(source.read_text())
    need(type(ledger) is dict and ledger.get('F_star') == 'OPEN', 'F_GRADUATION_UNSUPPORTED')
    need(ledger.get('classification_alone_implies_proof') is False, 'CATALOG_TO_AXIOM_PROMOTION')
    items = ledger.get('items');need(type(items) is list and len(items)==135, 'CYCLE_COUNT_MISMATCH')
    counts=Counter();ids=set();unresolved=[];statuses=Counter();unpinned=[]
    for x in items:
        need(type(x) is dict, 'CYCLE_RECORD_SHAPE')
        cycle=x.get('cycle');family=x.get('family')
        need(type(cycle) is str and family in EXPECTED and re.fullmatch(r'[FMXV][0-9]{2}',cycle)
             and cycle[0] == family and cycle not in ids, 'CYCLE_IDENTITY_DUPLICATE_OR_INVALID')
        ids.add(cycle);counts[family]+=1
        p=x.get('evidence_path');sha=x.get('evidence_sha256')
        need(type(p) is str and type(sha) is str and bool(re.fullmatch(r'[a-f0-9]{64}',sha)),
             'EVIDENCE_MISSING_HASH:'+cycle)
        actual = sha256(_path(root,p).read_bytes()).hexdigest()
        need(actual == sha, 'EVIDENCE_CONTENT_HASH_MISMATCH:'+cycle)
        status=x.get('coverage_status')
        need(type(status) is str and status and not status.startswith('OPEN_NOT_IMPLEMENTED'),
             'CYCLE_NOT_IMPLEMENTED:'+cycle)
        statuses[status]+=1
        if x.get('unresolved'):unresolved.append(cycle)
        if status in ('METADATA_IMPLEMENTED_SOURCE_PENDING','ENGINEERING_IMPLEMENTED_SCOPED_PENDING_QUALIFICATION'):
            unpinned.append(cycle)
    need(dict(counts)==EXPECTED,'ATLAS_FAMILY_COUNTS')
    need(not unpinned,'STALE_UNRECONCILED_ENGINEERING_STATUSES')
    from .e10_e11_msc import EXPECTED as PUBLISHED
    # Always audit the authoritative source ledger, not a caller's disposable learning state.
    from .e10_e11_msc import Catalog
    catalog = Catalog(_path(root,'knowledge/MATH_ENGINE_MSC2020.sqlite'))
    try:
        msc = catalog.verify()
    finally:
        catalog.close()
    need(msc.get('uploaded_source') and msc.get('source_record_count')==6603,'MSC_SOURCE_INVENTORY_UNVERIFIED')
    observed=ledger.get('msc2020',{}).get('source_counts')
    need(observed == {'major':63,'intermediate':534,'detailed':6006},'MSC_LEDGER_SOURCE_COUNTS')
    need(ledger['msc2020'].get('publisher_census_matches_attached_release') is False,'MSC_CENSUS_FALSE_CLOSURE')
    source_path = _path(root,'sources/MSC_2020.csv')
    need(sha256(source_path.read_bytes()).hexdigest()==ledger['msc2020']['source_sha256'], 'MSC_CSV_HASH')
    seal=json.loads(_path(root,PREDECESSOR).read_text())
    preserved=0
    for name,pin in seal['files'].items():
        if name in PREDECESSOR_MUTABLE:continue
        check = _path(root,name)
        need(check.stat().st_size == pin['bytes'] and sha256(check.read_bytes()).hexdigest()==pin['sha256'],
             'PREDECESSOR_SEAL_VIOLATION:'+name)
        preserved+=1
    need(preserved==seal['file_count']-len(PREDECESSOR_MUTABLE),'PREDECESSOR_SEAL_INCOMPLETE')
    return {'schema':TASK,'disposition':'E32_ATLAS_RECONCILED_SCOPED_F_OPEN',
            'total_cycles':len(ids),'families':dict(counts),'statuses':dict(statuses),
            'evidence_pins_verified':len(items),'predecessor_pins_unchanged':preserved,
            'uploaded_msc_records_verified':6603,
            'publisher_census_discrepancy_open':True,
            'unresolved_cycle_count':len(unresolved), 'unresolved_cycles':sorted(unresolved),
            'unfinished_subject_wide_theorems':True,
            'external_gpt6_one_shot_comparison':'NOT_PERFORMED',
            'math_engine_f_star':'OPEN',
            'one_offline_math_engine':True,'no_new_axioms':True,
            'not_a_mathematical_proof':True}

def run(req, brain, root):
    need(type(req) is dict and req.get('schema') == TASK, 'E32_REQUEST_SCHEMA')
    if req.get('action')=='probe':return adversarial_probe(req,brain)
    if req.get('action')=='boundary':return boundary(req)
    if req.get('action')=='reconcile':return reconcile(req,root,brain)
    raise E32AuditError('E32_UNKNOWN_ACTION')
