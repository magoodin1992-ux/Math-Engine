"""ME-F07: scoped Lean 4 / Mathlib portable formalization, not a second solver.

Only already replayed ME-F05 exact polynomial identity / affine invariant
certificates are eligible. Rebuild the entire Lean statement from native
source bytes. The generated Lean proof is *not* a checked proof until an
explicit, local, bounded Lake/Lean invocation succeeds under the pinned
Mathlib toolchain. This module never executes arbitrary supplied Lean code.
"""
from __future__ import annotations
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import tempfile

from math_proof_dag import canonical, digest, exact, require
from math_transformations import (CERTIFICATE as NATIVE_CERT, verify as native_verify,
                                  poly, frac, add, affine_substitute)
from math_method_synthesis import (CERTIFICATE as METHOD_CERT,
                                   verify as method_verify, _evaluate as method_evaluate)

REQUEST = 'MATH_ENGINE_LEAN4_EXPORT_REQUEST_V1'
RECEIPT = 'MATH_ENGINE_LEAN4_SOURCE_RECEIPT_V1'
RESULT = 'MATH_ENGINE_LEAN4_EXPORT_RESULT_V1'
CHECK_RESULT = 'MATH_ENGINE_LEAN4_EXPORT_CHECK_V1'
PINS_SCHEMA = 'MATH_ENGINE_LEAN4_MATHLIB_PINS_V1'
EXACT_EXPORT_SCOPES = frozenset({
    'FOR_ALL_REAL_T_EXACT_POLYNOMIAL_IDENTITY',
    'FOR_ALL_REAL_T_EXACT_AFFINE_POLYNOMIAL_INVARIANCE',
})
SUBTHEOREM_EXPORT_SCOPES = frozenset({
    'ALL_INTEGER_N_EXACT_DIVISIBILITY_OF_STEP_DIFFERENCE_ONLY_NOT_FULL_DESCENT',
    'FOR_ALL_RATIONAL_R_NEWTON_DIFFERENCE_IDENTITY_ONLY_NOT_INTEGER_MODULAR_THEOREM',
})
MAX_REQUEST = 120_000
MAX_SOURCE = 24_000
MAX_SECONDS = 120


def pins():
    p = Path(__file__).resolve().parent / 'knowledge' / 'MATH_ENGINE_LEAN4_MATHLIB_PINS_V1.json'
    doc = json.loads(p.read_text(encoding='utf-8'))
    exact(doc, {'schema','toolchain','lean_archive','mathlib_archive',
                'mathlib_files','expected_lean_release','semantics'}, 'F07_PIN_FIELDS')
    require(doc['schema'] == PINS_SCHEMA and
            doc['toolchain'] == 'leanprover/lean4:v4.37.0-rc1', 'F07_PIN_TOOLCHAIN')
    return doc


def _source_hash():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def scope_relation(scope):
    """Map a *checked* formalization to its exact relation to the native claim.

    These tags describe what was actually formalized, not what the underlying
    native certificate may prove. Unknown tags fail closed; the client must not
    infer full portable theorem authority from a successful Lean process.
    """
    if scope in EXACT_EXPORT_SCOPES:
        return 'EXACT_NATIVE_CLAIM'
    if scope in SUBTHEOREM_EXPORT_SCOPES:
        return 'STRICT_SUBTHEOREM_OF_NATIVE_CLAIM'
    raise ValueError('F07_UNKNOWN_FORMALIZATION_SCOPE')


def external_disposition(kernel_accepted, scope):
    relation = scope_relation(scope)
    if not kernel_accepted:
        return 'UNRESOLVED'
    if relation == 'EXACT_NATIVE_CLAIM':
        return 'PROVED'
    return 'PARTIAL_THEOREM'


def _rat(q, scalar="ℝ"):
    value = Fraction(q)
    n, d = value.numerator, value.denominator
    # Numeric text is never interpolated from user-origin strings.
    require(abs(n).bit_length() <= 256 and d.bit_length() <= 256,
            'F07_COEFFICIENT_BIT_BUDGET')
    require(scalar != 'ℤ' or d == 1, 'F07_INTEGER_LITERAL_EXPECTED')
    return f'(({n} : {scalar}) / ({d} : {scalar}))' if d != 1 else f'({n} : {scalar})'


def _poly_expr(coeffs, v, scalar='ℝ'):
    coefficients = [c if isinstance(c,Fraction) else frac(c) for c in coeffs]
    require(1 <= len(coefficients) <= 13, 'F07_POLYNOMIAL_DEGREE_BUDGET')
    terms = [f'({_rat(c,scalar)} * ({v}) ^ {i})' for i, c in enumerate(coefficients) if c]
    return '(' + ' + '.join(terms) + ')' if terms else f'(0 : {scalar})' 


def _express(nodes, identity, v='t'):
    node = nodes[identity]
    if node['kind'] == 'polynomial':
        return _poly_expr(node['coefficients'], v)
    if node['kind'] == 'substitution':
        a, b = frac(node['slope']), frac(node['shift'])
        replacement = f'({_rat(a)} * ({v}) + {_rat(b)})'
        return _express(nodes, node['source'], replacement)
    raise ValueError('F07_EXPRESSION_KIND_UNSUPPORTED')


def _theorem(req):
    nodes = {node['id']: node for node in req['nodes']}
    root = nodes[req['root']]
    if root['kind'] == 'identity':
        left = _express(nodes, root['left'])
        right = _express(nodes, root['right'])
        scope = 'FOR_ALL_REAL_T_EXACT_POLYNOMIAL_IDENTITY'
    elif root['kind'] == 'invariant':
        sub = nodes[root['substitution']]
        require(sub['kind'] == 'substitution' and
                sub['source'] == root['source'], 'F07_INVARIANT_DEPENDENCY_MISMATCH')
        left = _express(nodes, root['source'])
        right = _express(nodes, root['substitution'])
        scope = 'FOR_ALL_REAL_T_EXACT_AFFINE_POLYNOMIAL_INVARIANCE'
    elif root['kind'] == 'descent':
        coeff = poly(root['invariant_coefficients'])
        step,mod = root['step'],root['modulus']
        require(all(v.denominator==1 for v in coeff),'F07_DESCENT_INTEGRAL_SOURCE')
        difference = add(coeff,[-v for v in affine_substitute(coeff,Fraction(1),Fraction(-step))])
        require(all(v.denominator==1 and v.numerator%mod==0 for v in difference),
                'F07_DESCENT_DIVISIBILITY_OPEN')
        quotient=[v/mod for v in difference]
        left=_poly_expr(coeff,'n','ℤ') + ' - ' + _poly_expr(coeff, f'(n - {_rat(step,"ℤ")})','ℤ')
        right=f'({_rat(mod,"ℤ")} * {_poly_expr(quotient,"n","ℤ")})'
        statement=f'∀ n : ℤ, {left} = {right}'
        scope='ALL_INTEGER_N_EXACT_DIVISIBILITY_OF_STEP_DIFFERENCE_ONLY_NOT_FULL_DESCENT'
        source = ('import Mathlib.Tactic.Ring\n'
                  'import Mathlib.Data.Real.Basic\n\n'
                  'set_option autoImplicit false\n\n'
                  '-- Exact step-difference divisibility only, not an induction theorem.\n'
                  f'theorem math_engine_portable : {statement} := by\n'
                  '  intro n\n'
                  '  ring\n')
        require(len(source.encode('utf-8')) <= MAX_SOURCE, 'F07_SOURCE_BUDGET')
        return source, statement, scope
    else:
        raise ValueError('F07_ROOT_KIND_NOT_PORTABLE_YET')
    # The statement is reconstructed from original native terms. There are no
    # free assumptions, introduced axioms, or user-provided Lean fragments.
    statement = f'∀ t : ℝ, {left} = {right}'
    source = ('import Mathlib.Tactic.Ring\n'
              'import Mathlib.Data.Real.Basic\n\n'
              'set_option autoImplicit false\n\n'
              '-- Math Engine portable scope: exact real polynomial identity.\n'
              '-- Independent Lean acceptance is required; source text alone proves nothing.\n'
              f'theorem math_engine_portable : {statement} := by\n'
              '  intro t\n'
              '  ring\n')
    require(len(source.encode('utf-8')) <= MAX_SOURCE, 'F07_SOURCE_BUDGET')
    return source, statement, scope


def _from_native(engine, native_certificate):
    require(type(native_certificate) is dict and
            native_certificate.get('schema') in (NATIVE_CERT,METHOD_CERT),
            'F07_SUPPORTED_F05_F06_CERTIFICATE_REQUIRED')
    if native_certificate['schema']==METHOD_CERT:
        replay=method_verify(engine,native_certificate)
        require(replay.get('disposition')=='CERTIFIED_METHOD_SYNTHESIS_REPLAYED',
                'F07_NATIVE_F06_SOURCE_FAILED')
        result,_=method_evaluate(native_certificate['request'],native_certificate['original_failure'])
        require(result.get('mathematical_disposition')=='PROVED',
                'F07_NATIVE_F06_NOT_A_POSITIVE_THEOREM')
        evidence=result['proof_evidence']
        original=poly(evidence['source_polynomial'])
        k=evidence['step']
        col=evidence['newton_coefficients']
        require(len(col)<=13,'F07_NEWTON_DEGREE_BUDGET')
        products=[]
        factorial=1
        for j,coefficient in enumerate(col):
            if j:
                factorial*=j
            factors=' * '.join(f'(r - {_rat(i,"ℚ")})' for i in range(j)) or '(1 : ℚ)'
            products.append(f'({_rat(Fraction(coefficient,factorial),"ℚ")} * ({factors}))')
        expanded=' + '.join(products) or '(0 : ℚ)'
        left=_poly_expr(original,f'(r + {_rat(k,"ℚ")})','ℚ') + ' - ' + _poly_expr(original,'r','ℚ')
        statement=f'∀ r : ℚ, {left} = ({expanded})'
        scope='FOR_ALL_RATIONAL_R_NEWTON_DIFFERENCE_IDENTITY_ONLY_NOT_INTEGER_MODULAR_THEOREM'
        source=('import Mathlib.Tactic.Ring\n\nset_option autoImplicit false\n\n'
                '-- Exact Newton difference identity. Integer-valued basis and modular\n'
                '-- conclusion require separately checked formal theorems.\n'
                f'theorem math_engine_portable : {statement} := by\n'
                '  intro r\n'
                '  ring\n')
        require(len(source.encode('utf-8')) <= MAX_SOURCE, 'F07_SOURCE_BUDGET')
        return source,statement,scope,replay

    replay = native_verify(engine, native_certificate)
    require(replay.get('disposition') == 'CERTIFIED_TRANSFORMATION_REPLAYED',
            'F07_NATIVE_SOURCE_PROOF_FAILED')
    req = native_certificate['request']
    require(type(req) is dict and type(req.get('nodes')) is list and
            len(req['nodes']) <= 32, 'F07_NATIVE_SOURCE_SHAPE')
    source, statement, scope = _theorem(req)
    return source, statement, scope, replay


def _check_environment():
    config = pins()
    root_text = os.environ.get('MATH_ENGINE_MATHLIB_ROOT')
    lake_text = os.environ.get('MATH_ENGINE_LAKE_BIN')
    if not root_text or not lake_text:
        return None, 'MATHLIB_ROOT_AND_LAKE_BIN_NOT_CONFIGURED'
    tool_archive=os.environ.get('MATH_ENGINE_LEAN_RELEASE_ARCHIVE')
    mathlib_archive=os.environ.get('MATH_ENGINE_MATHLIB_SOURCE_ZIP')
    if not tool_archive or not mathlib_archive:
        return None, 'RELEASE_AND_MATHLIB_SOURCE_ARCHIVE_PINS_NOT_CONFIGURED'
    lean_tar=Path(tool_archive).resolve()
    mathlib_zip=Path(mathlib_archive).resolve()
    if not lean_tar.is_file() or not mathlib_zip.is_file():
        return None, 'PINNED_SOURCE_OR_BINARY_ARCHIVE_MISSING'
    if (lean_tar.stat().st_size > 750_000_000 or
            mathlib_zip.stat().st_size > 50_000_000):
        return None, 'SOURCE_ARCHIVE_SIZE_LIMIT'
    def read_hash(path):
        h=sha256()
        with path.open('rb') as stream:
            while True:
                chunk=stream.read(1024*1024)
                if not chunk:
                    break
                h.update(chunk)
        return h.hexdigest()
    if read_hash(lean_tar)!=config['expected_lean_release']['sha256']:
        return None, 'LEAN_RELEASE_ARCHIVE_SHA256_MISMATCH'
    if read_hash(mathlib_zip)!=config['mathlib_archive']['sha256']:
        return None, 'MATHLIB_SOURCE_ARCHIVE_SHA256_MISMATCH' 
    root = Path(root_text).resolve()
    lake = Path(lake_text).resolve()
    if not root.is_dir() or not lake.is_file() or not os.access(lake, os.X_OK):
        return None, 'MATCHING_MATHLIB_ROOT_OR_EXECUTABLE_NOT_FOUND'
    # No implicit Lake dependency download or build; the user controls
    # installation and cache retrieval outside the Math Engine solve path.
    if not (root/'.lake'/'packages').is_dir() or not (
            root/'.lake'/'build'/'lib'/'lean'/'Mathlib'/'Tactic'/'Ring.olean').is_file():
        return None, 'MATHLIB_DEPENDENCIES_OR_PREBUILT_CACHE_NOT_INSTALLED'
    for relative, expected in config['mathlib_files'].items():
        path = root / relative
        if (not path.is_file() or path.stat().st_size > 1000000 or
                sha256(path.read_bytes()).hexdigest() != expected):
            return None, 'MATHLIB_PINNED_SOURCE_FILE_MISMATCH_' + relative.replace('/', '_')
    return (root, lake), None


STANDARD_LEAN_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
_FORBIDDEN_LEAN_TOKENS = re.compile(r'\b(sorry|admit|axiom|opaque)\b')
_NO_AXIOMS_RE = re.compile(r"^'([A-Za-z0-9_.]+)' does not depend on any axioms$")
_DEPENDS_AXIOMS_RE = re.compile(r"^'([A-Za-z0-9_.]+)' depends on axioms: \[([^\]]*)\]$")


def audit_lean_axioms(stdout, theorem_name='math_engine_portable'):
    """Fail-closed parser for Lean 4 `#print axioms` output.

    Accepts ONLY zero axioms or a subset of STANDARD_LEAN_AXIOMS. Rejects
    missing output, malformed lines, `sorryAx`, or any custom axiom.
    """
    if type(stdout) is not str:
        return False, [], 'F07_AXIOM_AUDIT_STDOUT_NOT_STR'
    for raw_line in stdout.splitlines():
        line = raw_line.strip()
        m_none = _NO_AXIOMS_RE.match(line)
        if m_none and m_none.group(1) == theorem_name:
            return True, [], 'OK_NO_AXIOMS'
        m_dep = _DEPENDS_AXIOMS_RE.match(line)
        if m_dep and m_dep.group(1) == theorem_name:
            items = [x.strip() for x in m_dep.group(2).split(',') if x.strip()]
            if not items:
                return False, [], 'F07_AXIOM_LIST_EMPTY_MALFORMED'
            disallowed = [ax for ax in items if ax not in STANDARD_LEAN_AXIOMS]
            if disallowed:
                return False, items, 'F07_NONSTANDARD_AXIOM_OR_SORRY:' + ','.join(disallowed)
            return True, items, 'OK_STANDARD_AXIOMS_ONLY'
    return False, [], 'F07_MISSING_PRINT_AXIOMS_RECEIPT'


def execute_kernel(source, seconds):
    """Run one explicit bounded local proof check; never build/fetch deps."""
    require(type(seconds) is int and 1 <= seconds <= MAX_SECONDS,
            'F07_BOUNDED_FOREGROUND_TIMEOUT_REQUIRED')
    if type(source) is not str or _FORBIDDEN_LEAN_TOKENS.search(source):
        return {'status':'LEAN_SOURCE_REJECTED_FORBIDDEN_TOKEN',
                'reason':'F07_SOURCE_CONTAINS_FORBIDDEN_SORRY_OR_AXIOM',
                'lean_kernel_accepted':False}
    env, problem = _check_environment()
    if problem:
        return {'status':'EXTERNAL_CHECKER_UNAVAILABLE','reason':problem,
                'lean_kernel_accepted':False}
    root,lake = env
    try:
        # Check the actual compiler version rather than trusting the archive
        # name or a user-provided executable path.
        version = subprocess.run([str(lake),'env','lean','--version'],
                                 cwd=root, capture_output=True, text=True,
                                 timeout=min(seconds, 15), check=False)
        if version.returncode != 0 or not re.search(r'Lean \(version 4\.37\.0-rc1\b', version.stdout):
            return {'status':'EXTERNAL_CHECKER_UNAVAILABLE',
                    'reason':'LEAN_TOOLCHAIN_VERSION_UNVERIFIED',
                    'version_stdout':version.stdout[:500],
                    'lean_kernel_accepted':False}
        with tempfile.TemporaryDirectory(prefix='me_f07_lean_') as tmp:
            path = Path(tmp) / 'MathEnginePortable.lean'
            audited_source = source.rstrip() + '\n\n#print axioms math_engine_portable\n'
            path.write_text(audited_source,encoding='utf-8')
            completed = subprocess.run(
                        [str(lake),'env','lean','-DwarningAsError=true',str(path)],
                        cwd=root, capture_output=True, text=True,
                        timeout=seconds,check=False)
        axioms_ok, verified_axioms, axiom_reason = audit_lean_axioms(completed.stdout)
        accepted = (completed.returncode == 0) and axioms_ok
        status = ('LEAN_KERNEL_ACCEPTED_EXACT_FORMAL_STATEMENT' if accepted else
                  'LEAN_KERNEL_REJECTED_AXIOM_AUDIT' if completed.returncode == 0 else
                  'LEAN_KERNEL_REJECTED_OR_BUILD_FAILED')
        return {'status':status,
                'lean_kernel_accepted':accepted,
                'verified_axioms':verified_axioms,
                'axiom_audit_reason':axiom_reason,
                'lean_version':version.stdout.strip()[:250],
                'exit_code':completed.returncode,
                'stdout':completed.stdout[:1000], 'stderr':completed.stderr[:1800]}
    except (subprocess.TimeoutExpired, OSError) as exc:
        return {'status':'RESOURCE_DEFERRED_OR_ENVIRONMENT_ERROR',
                'reason':type(exc).__name__, 'lean_kernel_accepted':False}


def export(engine, request):
    try:
        exact(request,{'schema','native_certificate','mode','timeout_seconds'},'F07_REQUEST_FIELDS')
        require(request['schema'] == REQUEST and
                request['mode'] in ('source_only','execute_kernel') and
                type(request['timeout_seconds']) is int and
                1 <= request['timeout_seconds'] <= MAX_SECONDS and
                len(canonical(request).encode('utf-8')) <= MAX_REQUEST,
                'F07_REQUEST_INVALID')
        source, statement, scope, replay = _from_native(engine,request['native_certificate'])
        config = pins()
        receipt = {'schema':RECEIPT,'native_certificate':request['native_certificate'],
                   'lean_source':source,'lean_statement':statement,'exact_scope':scope,
                   'toolchain':config['toolchain'],
                   'source_sha256':sha256(source.encode('utf-8')).hexdigest(),
                   'bridge_source_sha256':_source_hash()}
        receipt['sha256'] = digest(receipt)
        kernel = (execute_kernel(source,request['timeout_seconds']) if request['mode'] == 'execute_kernel'
                  else {'status':'NOT_EXECUTED','lean_kernel_accepted':False})
        accepted = kernel['lean_kernel_accepted']
        relation = scope_relation(scope)
        return {'schema':RESULT,'mathematical_disposition':external_disposition(accepted,scope),
                'native_mathematical_disposition':'PROVED',
                'portable_verification_status':kernel['status'],
                'exact_formal_statement':statement, 'original_native_scope':replay['scope'],
                'lean_scope':scope,'formalization_scope_relation':relation,
                'lean_source':source,'receipt':receipt,
                'native_certificate_replay':replay,
                'external_kernel_execution':kernel,
                'proof_authority':{'native_replay_accepted':True,
                                   'lean_kernel_accepted':accepted,
                                   'complete_native_theorem_lean_certified':
                                      accepted and relation=='EXACT_NATIVE_CLAIM'},
                'unresolved_obligations':(
                    ['EXECUTE_MATCHING_LEAN_AND_MATHLIB_TOOLCHAIN_ON_EXACT_FORMALIZATION']
                    if not accepted else
                    ['FORMALIZE_AND_CHECK_COMPLETE_NATIVE_THEOREM']
                    if relation!='EXACT_NATIVE_CLAIM' else []),
                'external_verification_not_implied_by_source_export':True}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as exc:
        return {'schema':RESULT,'mathematical_disposition':'UNRESOLVED',
                'portable_verification_status':'EXPORT_REJECTED',
                'reason':str(exc)[:180], 'proof_authority':{'native_replay_accepted':False,
                    'lean_kernel_accepted':False}}


def verify_receipt(engine, receipt, *, execute=False, timeout_seconds=60):
    try:
        exact(receipt,{'schema','native_certificate','lean_source','lean_statement',
                       'exact_scope','toolchain','source_sha256','bridge_source_sha256','sha256'},
              'F07_RECEIPT_FIELDS')
        require(receipt['schema']==RECEIPT and
                receipt['sha256']==digest({k:v for k,v in receipt.items() if k!='sha256'}) and
                receipt['bridge_source_sha256']==_source_hash(),
                'F07_RECEIPT_TAMPER_OR_SOURCE_STALE')
        source,statement,scope,replay=_from_native(engine,receipt['native_certificate'])
        require(receipt['lean_source']==source and receipt['lean_statement']==statement and
                receipt['exact_scope']==scope and
                receipt['source_sha256']==sha256(source.encode('utf-8')).hexdigest() and
                receipt['toolchain']==pins()['toolchain'],
                'F07_RECEIPT_FORMALIZATION_MISMATCH')
        kernel=(execute_kernel(source,timeout_seconds) if execute else
                {'status':'NOT_EXECUTED','lean_kernel_accepted':False})
        accepted=kernel['lean_kernel_accepted']
        relation=scope_relation(scope)
        return {'schema':CHECK_RESULT,'disposition':('LEAN_KERNEL_ACCEPTED' if accepted else
                'PORTABLE_SOURCE_REPLAYED_KERNEL_PENDING'),
                'native_proof_replayed':True,'formalization_rebuilt':True,
                'lean_kernel_accepted':accepted,'kernel':kernel,
                'mathematical_disposition':external_disposition(accepted,scope),
                'formalization_scope_relation':relation,
                'complete_native_theorem_lean_certified':
                    accepted and relation=='EXACT_NATIVE_CLAIM',
                'proof_scope':scope,'native_certificate_sha256':replay['certificate_sha256']}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as exc:
        return {'schema':CHECK_RESULT,'disposition':'FAIL_CLOSED',
                'reason':str(exc)[:180], 'lean_kernel_accepted':False,
                'native_proof_replayed':False}
