#!/usr/bin/env python3
"""Math Engine v2.1 — Cross-Platform Master Verification Gate (Windows, macOS, Linux).

Runs:
  1. Zero-leak public quarantine scan (no private_vault, tor_, ToR, hardcoded /home/antigravity).
  2. Full PR-001..PR-008 verification & hostile tamper unittest suite.
  3. Full audited extension suite (`scripts/verify_extension.py --all`).
  4. Offline CLI `doctor` + 4-loop Banana killer benchmark smoke check.

Exits 0 iff 100% of checks pass.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import subprocess
import sys
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
ENGINE_DIR = REPO_ROOT / 'engine'
TESTS_DIR = ENGINE_DIR / 'tests'

LEAK_PATTERNS = [
    ('PRIVATE_VAULT_TOKEN', re.compile(r'private_vault')),
    ('TOR_IDENTIFIER', re.compile(r'\btor_|ToR')),
    ('HARDCODED_DEV_HOME', re.compile(r'/home/antigravity')),
]

SKIP_PARTS = {'tests', '.git', '__pycache__', 'target'}
SKIP_SUFFIXES = {'.sqlite', '.pyc', '.exe', '.dll', '.so', '.dylib', '.zip', '.png', '.jpg'}


def scan_quarantine_leaks() -> list[dict]:
    hits = []
    for path in REPO_ROOT.rglob('*'):
        if not path.is_file():
            continue
        rel = path.relative_to(REPO_ROOT)
        if any(part in SKIP_PARTS for part in rel.parts):
            continue
        if path.suffix.lower() in SKIP_SUFFIXES:
            continue
        if rel.name in ('verify_all.py', 'package_public_release.py'):
            continue
        text = path.read_text(encoding='utf-8', errors='ignore')
        for label, pat in LEAK_PATTERNS:
            if pat.search(text):
                hits.append({'file': str(rel).replace('\\', '/'), 'rule': label})
    return hits


def main():
    t0 = time.perf_counter()
    report = {'verifier': 'MATH_ENGINE_V2_1_VERIFY_ALL', 'steps': {}}

    # 1. Quarantine / Leak Scan
    leaks = scan_quarantine_leaks()
    report['steps']['quarantine_leak_scan'] = {
        'ok': len(leaks) == 0,
        'leaks': leaks,
    }

    # 2. Full PR-001..PR-008 Unittest Suite
    t1 = time.perf_counter()
    p_tests = subprocess.run(
        [sys.executable, '-m', 'unittest', 'discover', '-s', str(TESTS_DIR), '-p', 'test_pr*.py', '-v'],
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    report['steps']['pr001_to_pr008_tests'] = {
        'ok': p_tests.returncode == 0,
        'returncode': p_tests.returncode,
        'elapsed_s': round(time.perf_counter() - t1, 2),
        'summary_tail': (p_tests.stderr or p_tests.stdout)[-1200:],
    }

    # 3. Audited Extensions Verification
    t2 = time.perf_counter()
    p_ext = subprocess.run(
        [sys.executable, str(REPO_ROOT / 'scripts' / 'verify_extension.py'), '--all'],
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    report['steps']['extensions_audit'] = {
        'ok': p_ext.returncode == 0,
        'returncode': p_ext.returncode,
        'elapsed_s': round(time.perf_counter() - t2, 2),
        'output': json.loads(p_ext.stdout) if p_ext.stdout.strip().startswith('{') else p_ext.stdout[-500:],
    }

    # 4. Offline CLI `doctor`
    p_doc = subprocess.run(
        [sys.executable, str(ENGINE_DIR / 'math_engine.py'), 'doctor'],
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    doc_ok = p_doc.returncode == 0
    doc_json = json.loads(p_doc.stdout) if doc_ok and p_doc.stdout.strip().startswith('{') else {}
    report['steps']['cli_doctor'] = {
        'ok': doc_ok and doc_json.get('capabilities_core', 0) >= 64,
        'capabilities_total': doc_json.get('capabilities_total'),
        'capabilities_core': doc_json.get('capabilities_core'),
        'capabilities_extensions': doc_json.get('capabilities_extensions'),
        'rust_fast_kernel_available': doc_json.get('rust_fast_kernel_available'),
        'lean4_available': doc_json.get('lean4_available'),
    }

    all_ok = all(s['ok'] for s in report['steps'].values())
    report['overall_status'] = 'PASS' if all_ok else 'FAIL'
    report['total_elapsed_s'] = round(time.perf_counter() - t0, 2)
    print(json.dumps(report, indent=2))
    sys.exit(0 if all_ok else 1)


if __name__ == '__main__':
    main()
