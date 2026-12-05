#!/usr/bin/env python3
"""Math Engine v2.1 — Fail-Closed Extension Auditor & Verifier.

Audits any extension directory under `extensions/<name>/` (or custom path):
  1. Static manifest schema + path traversal check.
  2. Static AST zero-import checker isolation & solver offline safety audit.
  3. Live isolated registration into a fresh NativeCapabilityRegistry
     (verifying callable handlers + distinct SHA-256 hashes for solver & checker).
  4. Optional execution of the extension's `test_extension.py` (including
     hostile rehashed tamper controls).

Usage:
  python scripts/verify_extension.py extensions/quadratic_reciprocity
  python scripts/verify_extension.py --all
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
ENGINE_DIR = REPO_ROOT / 'engine'
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.capability_registry import NativeCapabilityRegistry
from math_cipher import extension_loader


def verify_extension(ext_dir: Path, *, run_tests: bool = True) -> dict:
    ext_dir = Path(ext_dir).resolve()
    audit = extension_loader.audit_extension_dir(ext_dir)
    report = {
        'extension_dir': str(ext_dir),
        'ast_audit_ok': audit['ok'],
        'violations': list(audit['violations']),
        'registry_load_ok': False,
        'tests_ok': None,
        'status': 'FAIL',
    }
    if not audit['ok']:
        return report

    manifest = audit['manifest']
    report['name'] = manifest['name']
    report['task_schema'] = manifest['task_schema']
    report['cert_schema'] = manifest['cert_schema']

    # Isolated registration check into a fresh registry
    try:
        reg = NativeCapabilityRegistry()
        chk_mod = extension_loader._load_module_from_file(
            f'math_engine_audit.{manifest["name"]}.checker', Path(audit['checker_path'])
        )
        slv_mod = extension_loader._load_module_from_file(
            f'math_engine_audit.{manifest["name"]}.solver', Path(audit['solver_path'])
        )
        checker_fn = getattr(chk_mod, manifest['checker_fn'])
        solver_fn = getattr(slv_mod, manifest['solver_fn'])
        cap = reg.add(
            manifest['task_schema'],
            solver_fn,
            family=manifest['family'],
            description=manifest['description'],
            proof_schema=manifest['cert_schema'],
            checker=checker_fn,
            implementation_sources=(solver_fn, checker_fn),
            resource_contract=manifest.get('resource_contract', 'EXTENSION_BOUNDED_EXACT'),
        )
        reg.freeze()
        if cap.source_hash == cap.checker_hash:
            report['violations'].append('SOLVER_AND_CHECKER_HASH_IDENTICAL')
            return report
        report['registry_load_ok'] = True
        report['source_sha256'] = cap.source_hash
        report['checker_sha256'] = cap.checker_hash
    except Exception as exc:
        report['violations'].append(f'REGISTRY_LOAD_FAILED:{type(exc).__name__}:{exc}')
        return report

    # Run extension tests if present and requested
    test_rel = manifest.get('test_file', 'test_extension.py')
    test_path = ext_dir / test_rel
    if run_tests and test_path.is_file():
        env = dict(os.environ)
        env['MATH_ENGINE_EXTENSIONS_DIR'] = str(ext_dir.parent)
        proc = subprocess.run(
            [sys.executable, str(test_path)],
            capture_output=True,
            text=True,
            timeout=60,
            env=env,
            check=False,
        )
        report['tests_ok'] = (proc.returncode == 0)
        report['test_returncode'] = proc.returncode
        if proc.returncode != 0:
            report['violations'].append('EXTENSION_TESTS_FAILED')
            report['test_stderr'] = proc.stderr[-1500:]
            report['test_stdout'] = proc.stdout[-1500:]
            return report

    report['status'] = 'PASS'
    return report


def main():
    p = argparse.ArgumentParser(description='Audit and verify Math Engine v2.1 extensions')
    p.add_argument('path', nargs='?', help='Path to an extension directory')
    p.add_argument('--all', action='store_true', help='Verify all extensions under extensions/')
    p.add_argument('--no-tests', action='store_true', help='Skip running test_extension.py')
    args = p.parse_args()

    if args.all:
        ext_root = REPO_ROOT / 'extensions'
        results = []
        if ext_root.is_dir():
            for d in sorted(ext_root.iterdir()):
                if d.is_dir() and (d / 'manifest.json').is_file():
                    results.append(verify_extension(d, run_tests=not args.no_tests))
        all_ok = all(r['status'] == 'PASS' for r in results)
        print(json.dumps({'status': 'PASS' if all_ok else 'FAIL', 'count': len(results), 'extensions': results}, indent=2))
        sys.exit(0 if all_ok else 1)

    if not args.path:
        p.error('Provide an extension directory path or --all')
    res = verify_extension(Path(args.path), run_tests=not args.no_tests)
    print(json.dumps(res, indent=2))
    sys.exit(0 if res['status'] == 'PASS' else 1)


if __name__ == '__main__':
    main()
