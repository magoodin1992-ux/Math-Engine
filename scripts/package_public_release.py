#!/usr/bin/env python3
"""Math Engine v2.1 — Cross-Platform Public Release Packager & Fresh-Unpack Verifier.

Packages a clean, quarantined, reproducible public archive:
  - Generates canonical `RELEASE_MANIFEST_V2_1.json` with per-file SHA-256 hashes.
  - Excludes `__pycache__`, `*.pyc`, `.git`, `private_vault`, `tor_*`, temporary files.
  - Preserves Rust crate sources (`crates/me_fast_kernel/Cargo.toml`, `src/*.rs`) AND
    prebuilt release binary (`me_fast_kernel.exe` / `me_fast_kernel`) when present.
  - Builds the distributable ZIP archive.
  - Unpacks the ZIP into a fresh temporary directory and executes `scripts/verify_all.py`
    inside the unpacked archive to prove zero host-path dependencies (`unpack_verified: true`).

Usage:
  python scripts/package_public_release.py --output ../Math_Engine_2.1.0_Public_LLM_Research_Edition.zip
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

REPO_ROOT = Path(__file__).resolve().parent.parent
MANIFEST_NAME = 'RELEASE_MANIFEST_V2_1.json'
VERSION = '2.1.0'

FORBIDDEN_NAME_RE = re.compile(r'^(tor_.*|private_vault)$', re.IGNORECASE)
SKIP_DIRS = {'__pycache__', '.git', '.pytest_cache', '.mypy_cache', '.ruff_cache', 'private_vault'}
SKIP_SUFFIXES = {'.pyc', '.pyo', '.tmp', '.log'}


def _should_include(rel: Path) -> bool:
    parts = rel.parts
    if any(p in SKIP_DIRS or FORBIDDEN_NAME_RE.match(p) for p in parts):
        return False
    if rel.suffix.lower() in SKIP_SUFFIXES:
        return False
    if rel.name == MANIFEST_NAME:
        return False
    # Inside crates/me_fast_kernel/target, include ONLY the final release binary
    if 'target' in parts:
        return (
            len(parts) >= 5
            and parts[0] == 'crates'
            and parts[1] == 'me_fast_kernel'
            and parts[2] == 'target'
            and parts[3] == 'release'
            and parts[4] in ('me_fast_kernel', 'me_fast_kernel.exe')
            and len(parts) == 5
        )
    return True


def collect_release_files(root: Path) -> list[Path]:
    files: list[Path] = []
    for path in sorted(root.rglob('*')):
        if not path.is_file():
            continue
        rel = path.relative_to(root)
        if _should_include(rel):
            files.append(rel)
    return files


def build_manifest(root: Path, files: list[Path], *, unpack_verified: bool) -> dict:
    entries = []
    total_bytes = 0
    for rel in files:
        full = root / rel
        data = full.read_bytes()
        total_bytes += len(data)
        entries.append({
            'path': rel.as_posix(),
            'bytes': len(data),
            'sha256': sha256(data).hexdigest(),
        })
    return {
        'schema': 'MATH_ENGINE_PUBLIC_RELEASE_MANIFEST_V2_1',
        'product': 'Math Engine v2.1 — Public LLM Research Edition',
        'version': VERSION,
        'built_utc': datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
        'file_count': len(entries),
        'total_bytes': total_bytes,
        'unpack_verified': unpack_verified,
        'files': entries,
    }


def write_zip(root: Path, files: list[Path], manifest: dict, out_zip: Path) -> None:
    out_zip.parent.mkdir(parents=True, exist_ok=True)
    manifest_bytes = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode('utf-8')
    # Also write manifest into root so local verification sees it
    (root / MANIFEST_NAME).write_bytes(manifest_bytes)
    with zipfile.ZipFile(out_zip, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        for rel in files:
            zf.write(root / rel, arcname=f'Math_Engine_2.1_Public/{rel.as_posix()}')
        zf.writestr(f'Math_Engine_2.1_Public/{MANIFEST_NAME}', manifest_bytes)


def verify_fresh_unpack(out_zip: Path) -> dict:
    with tempfile.TemporaryDirectory(prefix='me_v21_unpack_') as tmp:
        tmp_path = Path(tmp)
        with zipfile.ZipFile(out_zip, 'r') as zf:
            zf.extractall(tmp_path)
        unpacked_root = tmp_path / 'Math_Engine_2.1_Public'
        proc = subprocess.run(
            [sys.executable, str(unpacked_root / 'scripts' / 'verify_all.py')],
            capture_output=True,
            text=True,
            timeout=360,
            cwd=str(unpacked_root),
            check=False,
        )
        parsed = json.loads(proc.stdout) if proc.stdout.strip().startswith('{') else {'raw_stdout': proc.stdout[-1500:]}
        return {
            'ok': proc.returncode == 0 and parsed.get('overall_status') == 'PASS',
            'returncode': proc.returncode,
            'verify_all': parsed,
            'stderr': proc.stderr[-1500:] if proc.stderr else '',
        }


def main():
    p = argparse.ArgumentParser(description='Package and unpack-verify Math Engine v2.1 Public Release')
    p.add_argument(
        '--output',
        default=str(REPO_ROOT.parent / f'Math_Engine_{VERSION}_Public_LLM_Research_Edition.zip'),
        help='Destination ZIP path',
    )
    p.add_argument('--skip-unpack-verify', action='store_true')
    args = p.parse_args()

    out_zip = Path(args.output).resolve()
    files = collect_release_files(REPO_ROOT)

    # Pass 1: build archive with manifest, verify fresh unpack, then seal unpack_verified=True
    manifest = build_manifest(REPO_ROOT, files, unpack_verified=False)
    write_zip(REPO_ROOT, files, manifest, out_zip)

    unpack_res = None
    if not args.skip_unpack_verify:
        unpack_res = verify_fresh_unpack(out_zip)
        if not unpack_res['ok']:
            print(json.dumps({'status': 'FAIL_UNPACK_VERIFICATION', 'unpack': unpack_res}, indent=2))
            sys.exit(1)
        manifest = build_manifest(REPO_ROOT, files, unpack_verified=True)
        write_zip(REPO_ROOT, files, manifest, out_zip)

    zip_sha = sha256(out_zip.read_bytes()).hexdigest()
    summary = {
        'status': 'PASS',
        'version': VERSION,
        'output_zip': str(out_zip),
        'zip_bytes': out_zip.stat().st_size,
        'zip_sha256': zip_sha,
        'file_count': manifest['file_count'],
        'unpack_verified': manifest['unpack_verified'],
        'verify_all_elapsed_s': unpack_res['verify_all'].get('total_elapsed_s') if unpack_res else None,
    }
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
