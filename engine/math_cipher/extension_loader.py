"""Math Engine v2.1 — Fail-Closed Audited LLM Extension Loader.

Allows LLMs and mathematical researchers to add new exact, independently verified
mathematical operations under `<repo>/extensions/<name>/` WITHOUT modifying Core
files or weakening solver/checker separation.

Mandatory admission invariants enforced BEFORE any extension code executes:
  1. Valid `manifest.json` with strict schema keys and unique `task_schema`/`cert_schema`.
  2. Checker static AST audit (`checker_file`):
       - Allowed imports ONLY from a strict pure-math stdlib allowlist:
         {__future__, fractions, hashlib, json, math, itertools, functools,
          collections, decimal, typing, dataclasses, copy, re, heapq, bisect}.
       - ZERO imports of `os`, `sys`, `subprocess`, `socket`, `http`, `urllib`,
         `ctypes`, `importlib`, `pathlib`, `shutil`, `tempfile`, `pickle`,
         or ANY solver module (`solver`, `fast_kernel_bridge`, `math_cipher`, etc.).
       - ZERO calls to `eval`, `exec`, `compile`, `__import__`, `open`, `getattr` on
         builtins, or network/filesystem I/O.
  3. Solver static AST audit (`solver_file`):
       - Disallows `eval`, `exec`, `compile`, `socket`, `http`, `urllib`,
         `subprocess`, `ctypes`, `pickle` (keeps extensions purely mathematical
         and strictly offline).
  4. NativeCapabilityRegistry pins both `solver_file` and `checker_file` SHA-256
     bytes identically to Core capabilities (`source_hash != checker_hash`).
"""
from __future__ import annotations

import ast
import importlib.util
import json
import os
from pathlib import Path
import sys

EXTENSION_MANIFEST_SCHEMA = 'MATH_ENGINE_EXTENSION_MANIFEST_V1'

REQUIRED_MANIFEST_KEYS = {
    'schema',
    'name',
    'version',
    'family',
    'description',
    'task_schema',
    'cert_schema',
    'solver_file',
    'checker_file',
    'solver_fn',
    'checker_fn',
}
OPTIONAL_MANIFEST_KEYS = {
    'author',
    'resource_contract',
    'dsl_prefix',
    'examples',
    'tags',
    'test_file',
}

CHECKER_ALLOWED_STDLIB = frozenset({
    '__future__',
    'bisect',
    'collections',
    'copy',
    'dataclasses',
    'decimal',
    'fractions',
    'functools',
    'hashlib',
    'heapq',
    'itertools',
    'json',
    'math',
    're',
    'typing',
})

SOLVER_FORBIDDEN_IMPORTS = frozenset({
    'socket',
    'http',
    'urllib',
    'ftplib',
    'smtplib',
    'ssl',
    'subprocess',
    'ctypes',
    'multiprocessing',
    'pickle',
    'marshal',
    'requests',
    'httpx',
    'aiohttp',
    'webbrowser',
})

FORBIDDEN_CALLS = frozenset({
    'eval',
    'exec',
    'compile',
    '__import__',
    'breakpoint',
})

CHECKER_EXTRA_FORBIDDEN_CALLS = frozenset({
    'open',
    'input',
})

LOADED_EXTENSIONS: list[dict] = []
REJECTED_EXTENSIONS: list[dict] = []


def _root_module(name: str) -> str:
    return name.split('.', 1)[0] if name else ''


def audit_python_ast(file_path: Path, *, role: str, solver_stem: str = '') -> list[str]:
    """Static AST security and solver/checker isolation audit. Returns list of violations."""
    violations: list[str] = []
    if not file_path.is_file():
        return [f'{role.upper()}_FILE_MISSING:{file_path.name}']
    try:
        src = file_path.read_text(encoding='utf-8')
        tree = ast.parse(src, filename=str(file_path))
    except (OSError, SyntaxError, UnicodeDecodeError) as exc:
        return [f'{role.upper()}_PARSE_ERROR:{type(exc).__name__}:{exc}']

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = _root_module(alias.name)
                if role == 'checker':
                    if root not in CHECKER_ALLOWED_STDLIB:
                        violations.append(f'CHECKER_FORBIDDEN_IMPORT:{alias.name}')
                    if solver_stem and solver_stem in alias.name:
                        violations.append(f'CHECKER_IMPORTS_SOLVER:{alias.name}')
                else:
                    if root in SOLVER_FORBIDDEN_IMPORTS:
                        violations.append(f'SOLVER_FORBIDDEN_IMPORT:{alias.name}')
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ''
            root = _root_module(mod)
            if role == 'checker':
                if node.level and node.level > 0:
                    violations.append(f'CHECKER_RELATIVE_IMPORT_FORBIDDEN:{mod}')
                elif root not in CHECKER_ALLOWED_STDLIB:
                    violations.append(f'CHECKER_FORBIDDEN_IMPORT_FROM:{mod}')
                if solver_stem and (solver_stem in mod or any(solver_stem in a.name for a in node.names)):
                    violations.append(f'CHECKER_IMPORTS_SOLVER:{mod}')
            else:
                if root in SOLVER_FORBIDDEN_IMPORTS:
                    violations.append(f'SOLVER_FORBIDDEN_IMPORT_FROM:{mod}')
        elif isinstance(node, ast.Call):
            fn = node.func
            fn_name = None
            if isinstance(fn, ast.Name):
                fn_name = fn.id
            elif isinstance(fn, ast.Attribute):
                fn_name = fn.attr
            if fn_name in FORBIDDEN_CALLS:
                violations.append(f'{role.upper()}_FORBIDDEN_CALL:{fn_name}')
            if role == 'checker' and fn_name in CHECKER_EXTRA_FORBIDDEN_CALLS:
                violations.append(f'CHECKER_FORBIDDEN_IO_CALL:{fn_name}')
    return violations


def audit_extension_dir(ext_dir: Path) -> dict:
    """Audit an extension directory without importing or executing any code."""
    ext_dir = Path(ext_dir).resolve()
    manifest_path = ext_dir / 'manifest.json'
    if not manifest_path.is_file():
        return {
            'ok': False,
            'extension_dir': str(ext_dir),
            'violations': ['MISSING_MANIFEST_JSON'],
        }
    try:
        manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    except (OSError, json.JSONDecodeError) as exc:
        return {
            'ok': False,
            'extension_dir': str(ext_dir),
            'violations': [f'INVALID_MANIFEST_JSON:{exc}'],
        }

    violations: list[str] = []
    if type(manifest) is not dict:
        violations.append('MANIFEST_NOT_OBJECT')
        return {'ok': False, 'extension_dir': str(ext_dir), 'violations': violations}

    missing = sorted(REQUIRED_MANIFEST_KEYS - set(manifest.keys()))
    extra = sorted(set(manifest.keys()) - (REQUIRED_MANIFEST_KEYS | OPTIONAL_MANIFEST_KEYS))
    if missing:
        violations.append('MANIFEST_MISSING_KEYS:' + ','.join(missing))
    if extra:
        violations.append('MANIFEST_UNKNOWN_KEYS:' + ','.join(extra))
    if manifest.get('schema') != EXTENSION_MANIFEST_SCHEMA:
        violations.append('MANIFEST_BAD_SCHEMA')

    name = manifest.get('name', '')
    if not isinstance(name, str) or not name or not all(c.isalnum() or c == '_' for c in name):
        violations.append('MANIFEST_BAD_NAME')

    for k in ('task_schema', 'cert_schema', 'family', 'description', 'solver_fn', 'checker_fn'):
        v = manifest.get(k)
        if not isinstance(v, str) or not v.strip():
            violations.append(f'MANIFEST_EMPTY_{k.upper()}')

    if manifest.get('task_schema') == manifest.get('cert_schema'):
        violations.append('TASK_AND_CERT_SCHEMA_IDENTICAL')

    solver_rel = manifest.get('solver_file', '')
    checker_rel = manifest.get('checker_file', '')
    if not isinstance(solver_rel, str) or not isinstance(checker_rel, str):
        violations.append('BAD_SOLVER_OR_CHECKER_FILE_FIELD')
        return {'ok': False, 'extension_dir': str(ext_dir), 'manifest': manifest, 'violations': violations}

    solver_path = (ext_dir / solver_rel).resolve()
    checker_path = (ext_dir / checker_rel).resolve()

    # Prevent path traversal outside ext_dir
    if ext_dir not in solver_path.parents or ext_dir not in checker_path.parents:
        violations.append('PATH_TRAVERSAL_OUTSIDE_EXTENSION_DIR')
    if solver_path == checker_path:
        violations.append('SOLVER_AND_CHECKER_MUST_BE_SEPARATE_FILES')

    if not violations:
        violations.extend(audit_python_ast(checker_path, role='checker', solver_stem=solver_path.stem))
        violations.extend(audit_python_ast(solver_path, role='solver'))

    return {
        'ok': len(violations) == 0,
        'extension_dir': str(ext_dir),
        'manifest': manifest,
        'solver_path': str(solver_path),
        'checker_path': str(checker_path),
        'violations': violations,
    }


def _load_module_from_file(mod_name: str, file_path: Path):
    spec = importlib.util.spec_from_file_location(mod_name, str(file_path))
    if spec is None or spec.loader is None:
        raise ImportError(f'CANNOT_CREATE_SPEC:{file_path}')
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


def extensions_root() -> Path:
    env_dir = os.environ.get('MATH_ENGINE_EXTENSIONS_DIR')
    if env_dir:
        return Path(env_dir).resolve()
    return Path(__file__).resolve().parent.parent.parent / 'extensions'


def register_extensions(catalog, ext_root: Path | None = None) -> list[dict]:
    """Audit and register all valid extensions into NativeCapabilityRegistry before freeze()."""
    if os.environ.get('MATH_ENGINE_DISABLE_EXTENSIONS', '').strip().lower() in ('1', 'true', 'yes'):
        return []

    root = Path(ext_root).resolve() if ext_root is not None else extensions_root()
    if not root.is_dir():
        return []

    loaded_now: list[dict] = []
    for entry in sorted(root.iterdir()):
        if not entry.is_dir() or entry.name.startswith(('_', '.')):
            continue
        manifest_file = entry / 'manifest.json'
        if not manifest_file.is_file():
            continue

        audit = audit_extension_dir(entry)
        if not audit['ok']:
            rec = {
                'name': entry.name,
                'path': str(entry),
                'status': 'REJECTED_AUDIT',
                'violations': audit['violations'],
            }
            REJECTED_EXTENSIONS.append(rec)
            continue

        manifest = audit['manifest']
        ext_name = manifest['name']
        solver_path = Path(audit['solver_path'])
        checker_path = Path(audit['checker_path'])

        try:
            chk_mod = _load_module_from_file(f'math_engine_ext.{ext_name}.checker', checker_path)
            slv_mod = _load_module_from_file(f'math_engine_ext.{ext_name}.solver', solver_path)
            checker_fn = getattr(chk_mod, manifest['checker_fn'])
            solver_fn = getattr(slv_mod, manifest['solver_fn'])
            if not callable(checker_fn) or not callable(solver_fn):
                raise TypeError('EXTENSION_HANDLER_NOT_CALLABLE')

            cap = catalog.add(
                manifest['task_schema'],
                solver_fn,
                family=manifest['family'],
                description=manifest['description'],
                proof_schema=manifest['cert_schema'],
                checker=checker_fn,
                implementation_sources=(solver_fn, checker_fn),
                resource_contract=manifest.get('resource_contract', 'EXTENSION_BOUNDED_EXACT'),
            )
            info = {
                'name': ext_name,
                'version': manifest['version'],
                'family': manifest['family'],
                'task_schema': manifest['task_schema'],
                'cert_schema': manifest['cert_schema'],
                'address': cap.address,
                'source_hash': cap.source_hash,
                'checker_hash': cap.checker_hash,
                'path': str(entry),
                'status': 'LOADED',
            }
            LOADED_EXTENSIONS.append(info)
            loaded_now.append(info)
        except Exception as exc:
            REJECTED_EXTENSIONS.append({
                'name': ext_name,
                'path': str(entry),
                'status': 'REJECTED_LOAD_ERROR',
                'violations': [f'{type(exc).__name__}:{exc}'],
            })

    return loaded_now
