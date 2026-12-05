"""G4: data-only mathematical theory packs, independently checked with the pinned Logic kernel.

Trust boundaries:
- A pack is untrusted JSON. It can add sorts/symbols, conditional H, and a proof *candidate*.
- Only named, source-pinned checker implementations can authorize a proof license.
- `assumptions` and H definitions NEVER become axioms/theorems on import.
- No Python entrypoints, user-supplied checker code, callbacks or unlicensed coercions.
- Numeric Q and partial functions have no licensed interpretation in G4.
- This is a modular proof-pack registry, not yet G6 autonomous theorem discovery.
"""
from __future__ import annotations
from copy import deepcopy
import hashlib,json,re
from .core import Cipher, CipherError, import_logic, envelope, ident, sha

SCHEMA='MATH_ENGINE_THEORY_PACK_G4_V1'
REQUEST_SCHEMA='MATH_ENGINE_THEORY_REQUEST_G4_V1'
RESPONSE_SCHEMA='MATH_ENGINE_THEORY_RESPONSE_G4_V1'
CHECKER_ID='LC_FOL_V37_PINNED'
MAX_PACK_BYTES=250_000
MAX_METHODS=48
MAX_STEPS=160
MAX_H=32
MAX_ASSUMPTIONS=48

class TheoryError(ValueError):pass

def require(ok,code):
    if not ok:raise TheoryError(code)

def keys(v,k,code):
    require(type(v) is dict and set(v)==set(k),code)

def canonical(obj):
    return json.dumps(obj,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)

def commitment(obj):
    return hashlib.sha256(canonical(obj).encode()).hexdigest()

def name(v):
    try:return ident(v)
    except (CipherError,ValueError) as e:raise TheoryError('INVALID_PACK_IDENTIFIER') from e

def _alpha_term(t,env):
    op=t[0]
    if op in ('var','eigen'):
        pair=(t[1],t[2]);n=next((i for i,x in enumerate(reversed(env)) if x==pair),None)
        return ['bound' if n is not None else op,n if n is not None else t[1],t[2]]
    if op=='fun':return ['fun',t[1],[_alpha_term(v,env) for v in t[2]]]
    if op=='const':return deepcopy(t)
    raise TheoryError('G4_ALPHA_UNSUPPORTED_TERM')

def alpha_normalize(f,env=()):
    """Only alpha-renaming of typed bound variables; no invented equivalences."""
    op=f[0]
    if op in ('top','bot'):return [op]
    if op=='pred':return [op,f[1],[_alpha_term(v,env) for v in f[2]]]
    if op=='eq':return ['eq',_alpha_term(f[1],env),_alpha_term(f[2],env)]
    if op=='not':return ['not',alpha_normalize(f[1],env)]
    if op in ('imp','and','or'):return [op,alpha_normalize(f[1],env),alpha_normalize(f[2],env)]
    if op in ('forall','exists'):
        variable=f[1];require(variable[0]=='var','G4_INVALID_BINDER')
        return [op,variable[2],alpha_normalize(f[2],(*env,(variable[1],variable[2])))]
    raise TheoryError('G4_ALPHA_UNSUPPORTED_FORMULA')

def _visit_terms(formula,visit):
    """Walk native FOL terms; safe after native signature type validation."""
    op=formula[0]
    def term(t):
        visit(t)
        if t[0]=='fun':
            for child in t[2]:term(child)
    if op=='pred':
        for t in formula[2]:term(t)
    elif op=='eq':
        term(formula[1]);term(formula[2])
    elif op=='not':_visit_terms(formula[1],visit)
    elif op in ('and','or','imp'):
        _visit_terms(formula[1],visit);_visit_terms(formula[2],visit)
    elif op in ('forall','exists'):
        term(formula[1]);_visit_terms(formula[2],visit)


def _must_be_safe_formula(x,signature,kernels,system,source,sha256,hs):
    try:
        kernels.logic.Signature(signature).formula(x)
        # The ordinary G1 IR applies another independent structural type pass.
        rec=import_logic(x,signature,source_id=source,logic_system=system,
                         h_definitions=hs,source_sha256=sha256)
        return rec
    except (CipherError,KeyError,IndexError,TypeError,ValueError) as e:
        raise TheoryError('INVALID_PACK_FORMULA:'+str(e)) from e


def _scan_partial(pack,formula):
    partial={n for n,x in pack['function_contracts'].items() if x['partial']}
    found=set()
    _visit_terms(formula,lambda t:found.add(t[1]) if t[0]=='fun' and t[1] in partial else None)
    return found


def _checker_signature(pack,kernels):
    require(pack['logic_system'] in ('INTUITIONISTIC_FIRST_ORDER','CLASSICAL_FIRST_ORDER'),
            'UNSUPPORTED_PACK_LOGIC')
    sig=pack['signature']
    keys(sig,('sorts','constants','functions','predicates'),'BAD_PACK_SIGNATURE')
    require(type(sig['sorts']) is list and len(sig['sorts'])>=1 and len(sig['sorts'])<=48,'BAD_PACK_SORTS')
    require(len(sig['sorts'])==len(set(sig['sorts'])) and all(type(x) is str and name(x) for x in sig['sorts']),
            'BAD_PACK_SORTS')
    # Q is interpreted rational arithmetic in the Calculation Engine, but is
    # *uninterpreted* under the FOL kernel. Refuse an implicit identification.
    require('Q' not in sig['sorts'],'Q_INTERPRETATION_NOT_LICENSED')
    for k in ('constants','functions','predicates'):
        require(type(sig[k]) is dict and len(sig[k])<=120,'BAD_SYMBOL_TABLE')
        for v in sig[k]:name(v)
    overlap=(set(sig['constants']) & set(sig['functions'])) | (set(sig['constants']) & set(sig['predicates'])) | (set(sig['functions']) & set(sig['predicates']))
    require(not overlap,'PACK_SYMBOL_COLLISION')
    try: kernels.logic.Signature(sig)
    except (ValueError,TypeError,KeyError) as e:raise TheoryError('INVALID_NATIVE_SIGNATURE:'+str(e)) from e
    return sig


class TheoryRegistry:
    """A single read-only Cipher view spanning structurally staged source records.

    No parent mutation and no theorem admission from source/metadata alone.
    """
    def __init__(self,kernels):
        require(hasattr(kernels,'logic_kernel') and hasattr(kernels,'logic'), 'PINNED_NATIVE_CHECKER_REQUIRED')
        self.kernels=kernels
        self.cipher=Cipher()
        self._packs={}
        self._methods={}

    def admit(self,pack):
        """Verify data-only package and its licenses; store scoped certificates in registry."""
        try:
            envelope(pack,max_nodes=50000,max_depth=90)
            require(len(canonical(pack).encode())<=MAX_PACK_BYTES,'PACK_BYTE_BUDGET')
        except (CipherError,TypeError,ValueError) as e:raise TheoryError('PACK_INPUT_REJECTED:'+str(e)) from e
        keys(pack,('schema','name','version','logic_system','signature','function_contracts',
                   'h_definitions','assumptions','methods','source'),'PACK_SHAPE')
        require(pack['schema']==SCHEMA,'PACK_SCHEMA')
        packname=name(pack['name'])
        require(type(pack['version']) is str and bool(re.fullmatch(r'[1-9]\d{0,3}\.[0-9]{1,3}',pack['version'])),'PACK_VERSION')
        sig=_checker_signature(pack,self.kernels)
        src=pack['source'];keys(src,('id','sha256'),'PACK_SOURCE_CONTRACT')
        name(src['id']);require(type(src['sha256']) is str and re.fullmatch('[a-f0-9]{64}',src['sha256']),'PACK_SOURCE_HASH')
        funcs=pack['function_contracts'];require(type(funcs) is dict and set(funcs)==set(sig['functions']),'FUNCTION_CONTRACT_COVERAGE')
        for id,row in funcs.items():
            keys(row,('partial','definedness_predicate'),'FUNCTION_CONTRACT_SHAPE')
            require(type(row['partial']) is bool,'PARTIAL_FLAG_TYPE')
            if row['partial']:
                require(type(row['definedness_predicate']) is str and row['definedness_predicate'] in sig['predicates'],
                        'PARTIAL_DEFINEDNESS_PREDICATE_REQUIRED')
                require(sig['predicates'][row['definedness_predicate']]==sig['functions'][id]['args'],
                        'PARTIAL_DEFINEDNESS_SIGNATURE_MISMATCH')
            else:require(row['definedness_predicate'] is None,'TOTAL_FUNCTION_GUARD_FORBIDDEN')
        hs=pack['h_definitions'];assumptions=pack['assumptions'];methods=pack['methods']
        require(type(hs) is dict and len(hs)<=MAX_H,'H_DEFINITION_LIMIT')
        require(type(assumptions) is dict and len(assumptions)<=MAX_ASSUMPTIONS,'ASSUMPTION_LIMIT')
        require(type(methods) is list and 1<=len(methods)<=MAX_METHODS,'METHOD_LIMIT')
        for h,formula in hs.items():name(h)
        for h in assumptions:name(h)
        fingerprint=commitment(pack)
        for h,formula in hs.items():
            _must_be_safe_formula(formula,sig,self.kernels,pack['logic_system'],name(packname+'_H_'+h),fingerprint,{})
        assumed={}
        for id,row in assumptions.items():
            keys(row,('kind','formula'),'ASSUMPTION_ROW_SHAPE')
            require(row['kind'] in ('EXTERNAL','H_UNASSERTED'),'INVALID_ASSUMPTION_KIND')
            if row['kind']=='H_UNASSERTED':
                require(id in hs and row['formula']==hs[id], 'H_ASSUMPTION_MUST_MATCH_DEFINITION')
            _must_be_safe_formula(row['formula'],sig,self.kernels,pack['logic_system'],name(packname+'_A_'+id),fingerprint,hs)
            assumed[id]=deepcopy(row['formula'])
        records=[];checked=[];ids=set()
        for idx,method in enumerate(methods):
            keys(method,('id','checker_id','goal','required_premises','proof_steps'),'METHOD_SHAPE')
            mid=name(method['id']);require(mid not in ids,'DUPLICATE_METHOD_ID');ids.add(mid)
            require(method['checker_id']==CHECKER_ID,'UNTRUSTED_CHECKER_ID')
            req=method['required_premises']
            require(type(req) is list and len(req)==len(set(req)) and len(req)<=MAX_ASSUMPTIONS and
                    all(type(v) is str and v in assumed for v in req),'UNDECLARED_METHOD_ASSUMPTION')
            steps=method['proof_steps']
            require(type(steps) is list and 0<len(steps)<=MAX_STEPS,'METHOD_STEP_RESOURCE')
            for step in steps:
                require(type(step) is dict and 'formula' in step, 'METHOD_STEP_SHAPE')
            # Each step can introduce a new formula. Reject partial functions rather
            # than silently totalizing them as the FOL verifier would.
            surfaces=[method['goal'],*[assumed[q] for q in req],*[s['formula'] for s in steps],*hs.values()]
            for f in surfaces:
                _must_be_safe_formula(f,sig,self.kernels,pack['logic_system'],name(packname+'_M_'+mid),fingerprint,{})
                require(not _scan_partial(pack,f),'PARTIAL_FUNCTION_UNPROVED_DEFINEDNESS')
            claim={'logic':pack['logic_system'],'signature':deepcopy(sig),'context':'G4_'+packname,
                   'premises':{p:deepcopy(assumed[p]) for p in req},
                   'steps':deepcopy(steps),'goal':deepcopy(method['goal']),
                   'conclusion_id':steps[-1]['id']}
            answer=self.kernels.logic_kernel.verify(claim)
            require(answer['status']=='CERTIFIED_DERIVATION','NATIVE_PROOF_REJECTED:'+str(answer.get('reason',answer['status'])))
            uses=sorted(answer['root_premises_used'])
            require(uses==sorted(req),'INACCURATE_PREMISE_DEPENDENCIES')
            rec=import_logic(method['goal'],sig,source_id=name(packname+'_M_'+mid),
                             logic_system=pack['logic_system'],h_definitions={},source_sha256=fingerprint)
            records.append(rec)
            checked.append({'method_id':mid,'checker_id':CHECKER_ID,'goal':deepcopy(method['goal']),
                'semantic_id':rec['semantic_id'],'record_id':rec['record_id'],
                'alpha_key':commitment(alpha_normalize(method['goal'])),
                'certificate_sha256':commitment(claim),'kernel_proof_hash':answer['proof_hash'],
                'root_premises_used':uses,'proof_steps_checked':answer['steps_checked'],
                'epistemic_status':'PROVEN_CLOSED' if not uses else 'PROVEN_CONDITIONAL',
                'source_world_truth_claimed':False})
        key=packname+'@'+pack['version']
        require(key not in self._packs or self._packs[key]['pack_sha256']==fingerprint, 'PACK_VERSION_CONFLICT')
        if key not in self._packs:
            # Stage H definitions as separate typed, permanently unasserted N/H.
            # This avoids the G1 historical record's local-variable limitation
            # where an H has bound vars absent from its owner's formula.
            for h,hformula in hs.items():
                hrec=import_logic(hformula,sig,source_id=name(packname+'_H_'+h),
                   logic_system=pack['logic_system'],source_sha256=fingerprint)
                hid=self.cipher.stage(hrec)
                hrow={'owner':'theory:'+key,'name':h,'formula':deepcopy(hrec['formula']),
                      'record_id':hid,'asserted':False,'epistemic_status':'DEFINITION_UNASSERTED'}
                hkey=sha(hrow);self.cipher.higher[hkey]=hrow
                edge={'from':'theory:'+key,'to':'higher:'+hkey,'relation':'DEFINES_UNASSERTED_H'}
                self.cipher.relationships[sha(edge)]=edge
            for rec,license_info in zip(records,checked):
                self.cipher.stage(rec)
                cap={'kind':'PROOF_LICENSED_METHOD','owner':'theory:'+key,
                     'method_id':license_info['method_id'],
                     'checker_id':CHECKER_ID,
                     'record_id':rec['record_id'],
                     'proof_sha256':license_info['certificate_sha256'],
                     'conditions':license_info['root_premises_used'],
                     'epistemic_status':license_info['epistemic_status'],
                     'source_truth_authenticated':False}
                cap_id=sha(cap);self.cipher.higher[cap_id]=cap
                edge={'from':rec['record_id'],'to':'higher:'+cap_id,
                      'relation':'CHECKED_METHOD_LICENSE'}
                self.cipher.relationships[sha(edge)]=edge
                for premise_id in license_info['root_premises_used']:
                    premise={'from':'higher:'+cap_id,'to':'theory:'+key+':premise:'+premise_id,
                             'relation':'REQUIRES_UNASSERTED_ASSUMPTION'}
                    self.cipher.relationships[sha(premise)]=premise
            self._packs[key]={'pack_sha256':fingerprint,'source_sha256':src['sha256'],
                              'methods':checked,'h_unasserted':sorted(hs),'assumptions_unasserted':sorted(assumptions),
                              'signature':deepcopy(sig),'function_contracts':deepcopy(funcs),'logic_system':pack['logic_system']}
            self._methods[key]=checked
        return {'schema':RESPONSE_SCHEMA,'status':'PACK_QUALIFIED_WITH_SCOPE',
                'pack_id':key,'pack_sha256':fingerprint,
                'method_count':len(checked),'h_unasserted_count':len(hs),
                'method_summaries':deepcopy(checked),'source_theorems_claimed':False,'external_source_hash_authenticated':False,
                'unlicensed_partial_functions_rejected':True}

    def capabilities(self):
        return {'schema':RESPONSE_SCHEMA,'status':'CAPABILITY_DISCOVERY','packs':deepcopy(self._packs),
                'checker_ids':[CHECKER_ID], 'f_graduated':False,
                'parent_licenses_unchanged':True}

    def find(self,pack_id,goal):
        require(pack_id in self._packs,'UNKNOWN_PACK')
        settings=self._packs[pack_id]
        _must_be_safe_formula(goal,settings['signature'],self.kernels,settings['logic_system'],
                              name('G4_QUERY'),settings['pack_sha256'],{})
        require(not _scan_partial(settings,goal),
                'PARTIAL_GOAL_UNLICENSED')
        target=commitment(alpha_normalize(goal))
        matching=[deepcopy(m) for m in self._methods[pack_id] if m['alpha_key']==target]
        # Scope remains explicit. This is not a new proof constructed by G3's planner.
        return {'schema':RESPONSE_SCHEMA,'status':'METHODS_FOUND' if matching else 'NO_METHOD_IN_REGISTERED_FRAGMENT',
                'pack_id':pack_id,'matching_methods':matching,
                'no_mathematical_conclusion' : not bool(matching),
                'independently_verified_at_admission':bool(matching)}

    def snapshot(self):
        return {'schema':RESPONSE_SCHEMA,'packs':deepcopy(self._packs),'cipher':self.cipher.snapshot(),
                'untrusted_theories_not_axioms':True}

CATALOG_SCHEMA='MATH_ENGINE_G4_THEORY_CATALOG_V1'
CATALOG_MAX_PACKS=32

def empty_catalog(parent_pins_sha256):
    require(type(parent_pins_sha256) is str and re.fullmatch('[0-9a-f]{64}',parent_pins_sha256),'CATALOG_PARENT_PIN')
    return {'schema':CATALOG_SCHEMA,'parent_pins_sha256':parent_pins_sha256,'packs':{}}

def check_catalog(obj,kernels,parent_pins_sha256):
    keys(obj,('schema','parent_pins_sha256','packs'),'CATALOG_SHAPE')
    require(obj['schema']==CATALOG_SCHEMA and obj['parent_pins_sha256']==parent_pins_sha256,
            'CATALOG_PIN_MISMATCH')
    require(type(obj['packs']) is dict and len(obj['packs'])<=CATALOG_MAX_PACKS,'CATALOG_PACK_LIMIT')
    reg=TheoryRegistry(kernels)
    for id,value in sorted(obj['packs'].items()):
        keys(value,('pack_sha256','pack','qualification_sha256'),'CATALOG_ENTRY_SHAPE')
        require(value['pack_sha256']==commitment(value['pack']),'CATALOG_PACK_CONTENT_TAMPER')
        proof=reg.admit(value['pack'])
        require(proof['pack_id']==id and commitment(proof)==value['qualification_sha256'],
                'CATALOG_QUALIFICATION_CHANGED')
    return reg

def load_catalog(path,kernels,parent_pins_sha256):
    from pathlib import Path
    path=Path(path)
    require(path.is_file(),'CATALOG_MISSING')
    require(path.stat().st_size<2_000_000,'CATALOG_TOO_LARGE')
    try:obj=json.loads(path.read_text())
    except (UnicodeError,ValueError) as e:raise TheoryError('CATALOG_UNREADABLE') from e
    return obj,check_catalog(obj,kernels,parent_pins_sha256)

def install_catalog(path,pack,kernels,parent_pins_sha256):
    """Atomically persist only independently checked data. No parent writes."""
    from pathlib import Path
    import os,tempfile
    try:
        import fcntl
    except ImportError:
        fcntl = None
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    lock_path=path.with_suffix(path.suffix+'.lock')
    with open(lock_path,'a+b') as lk:
        if fcntl is not None:
            fcntl.flock(lk,fcntl.LOCK_EX)
        if path.exists():catalog,reg=load_catalog(path,kernels,parent_pins_sha256)
        else:catalog=empty_catalog(parent_pins_sha256);reg=TheoryRegistry(kernels)
        receipt=reg.admit(pack);key=receipt['pack_id']
        item={'pack_sha256':receipt['pack_sha256'],'pack':deepcopy(pack),
              'qualification_sha256':commitment(receipt)}
        prior=catalog['packs'].get(key)
        if prior is not None:
            require(prior==item,'CATALOG_VERSION_CONFLICT')
            return {'disposition':'DEDUPLICATED','qualification':receipt,'catalog_packs':len(catalog['packs'])}
        require(len(catalog['packs'])<CATALOG_MAX_PACKS,'CATALOG_PACK_LIMIT')
        catalog['packs'][key]=item
        check_catalog(catalog,kernels,parent_pins_sha256)
        # File replace is atomic within filesystem. fsync data and parent dir.
        tmp=None
        try:
            with tempfile.NamedTemporaryFile(mode='w',encoding='utf-8',prefix='.g4_catalog_',
                       dir=str(path.parent),delete=False) as f:
                tmp=Path(f.name);f.write(canonical(catalog)+'\n');f.flush();os.fsync(f.fileno())
            os.replace(tmp,path)
            if os.name == 'posix':
                fd=os.open(path.parent,os.O_RDONLY)
                try:os.fsync(fd)
                finally:os.close(fd)
        finally:
            if tmp is not None and tmp.exists():tmp.unlink()
        return {'disposition':'ADMITTED_SCOPED_THEORY_PACK','qualification':receipt,
                'catalog_packs':len(catalog['packs'])}
