#!/usr/bin/env python3
"""Canonical offline Math Engine v2.1 entry point: one brain, one interface.

No network endpoint, external gateway, external archives or API requests.

Usage:
  python engine/math_engine.py ask "sos: 2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4 >= 0"
  python engine/math_engine.py solve < task.json
  python engine/math_engine.py check < certificate.json
  python engine/math_engine.py capabilities [--family REAL] [--search sturm]
  python engine/math_engine.py describe MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1
  python engine/math_engine.py doctor
  python engine/math_engine.py benchmark [--no-lean]
  python engine/math_engine.py status
  python engine/math_engine.py verify-learning
  python engine/math_engine.py scaffold-extension my_op --description "..."
  python engine/math_engine.py verify-extension extensions/quadratic_reciprocity
"""
from __future__ import annotations

import argparse
import contextlib
import io
import json
import pathlib
import platform
import socket
import sys

ENGINE_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = ENGINE_DIR.parent
SCRIPTS_DIR = REPO_ROOT / 'scripts'
for _p in (str(ENGINE_DIR), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from math_cipher.native_brain import MathEngine, BRAIN, ROOT
from math_cipher import extension_loader, fast_kernel_bridge, lean4_v2_bridge
import math_memory_guard


# The public entrypoint has no HTTP listener and refuses any attempted socket
# connection. A system firewall is still required for a hard security sandbox.
def _offline(*args, **kwargs):
    raise RuntimeError('MATH_ENGINE_OFFLINE_NETWORK_FORBIDDEN')


@contextlib.contextmanager
def offline_only():
    old_connect = socket.socket.connect
    old_connect_ex = socket.socket.connect_ex
    old_create = socket.create_connection
    socket.socket.connect = _offline
    socket.socket.connect_ex = _offline
    socket.create_connection = _offline
    try:
        yield
    finally:
        socket.socket.connect = old_connect
        socket.socket.connect_ex = old_connect_ex
        socket.create_connection = old_create


def run_legacy(command, data, options):
    """Legacy scoped tasks execute directly in-process, never over an API."""
    from math_engine_cli import main as cli_main
    oldargv, oldstdin = sys.argv, sys.stdin
    argv = ['math_engine_cli.py', command, '--parents-dir', str(BRAIN)]
    for name in ('store', 'catalog', 'family_catalog', 'method_store', 'e04_store'):
        val = getattr(options, name, None)
        if val:
            argv.extend(['--' + name.replace('_', '-'), str(val)])
    if options.no_learn:
        argv.append('--no-learn')
    sys.argv = argv
    sys.stdin = io.StringIO(json.dumps(data) if data is not None else '')
    try:
        return cli_main()
    finally:
        sys.argv = oldargv
        sys.stdin = oldstdin


def _cmd_capabilities(brain: MathEngine, family: str | None, search: str | None) -> dict:
    fam_q = (family or '').strip().lower()
    src_q = (search or '').strip().lower()
    ext_schemas = {e['task_schema'] for e in extension_loader.LOADED_EXTENSIONS}
    items = []
    for c in brain.capability_manifest():
        if fam_q and fam_q not in c['family'].lower():
            continue
        if src_q and src_q not in (c['request_schema'] + ' ' + c['family'] + ' ' + c['description']).lower():
            continue
        items.append({
            'request_schema': c['request_schema'],
            'proof_schema': c['proof_schema'],
            'family': c['family'],
            'kind': 'extension' if c['request_schema'] in ext_schemas else 'core',
            'description': c['description'],
        })
    return {'count': len(items), 'capabilities': items}


def _cmd_describe(brain: MathEngine, target: str) -> dict:
    mf = brain.capability_manifest()
    matches = [c for c in mf if c['request_schema'] == target]
    if not matches:
        matches = [c for c in mf if target.lower() in c['request_schema'].lower()]
    if not matches:
        return {'status': 'NOT_FOUND', 'query': target}
    return {
        'capability': matches[0],
        'other_matches': [m['request_schema'] for m in matches[1:6]],
    }


def _cmd_doctor(brain: MathEngine) -> dict:
    mf = brain.capability_manifest()
    ext_schemas = {e['task_schema'] for e in extension_loader.LOADED_EXTENSIONS}
    return {
        'engine': 'MATH_ENGINE_V2.1_PUBLIC_LLM_RESEARCH_EDITION',
        'version': '2.1.0',
        'python': platform.python_version(),
        'platform': platform.platform(),
        'capabilities_total': len(mf),
        'capabilities_core': sum(1 for c in mf if c['request_schema'] not in ext_schemas),
        'capabilities_extensions': len(extension_loader.LOADED_EXTENSIONS),
        'loaded_extensions': extension_loader.LOADED_EXTENSIONS,
        'rejected_extensions': extension_loader.REJECTED_EXTENSIONS,
        'rust_fast_kernel_available': fast_kernel_bridge._DEFAULT_BIN.is_file(),
        'rust_fast_kernel_path': str(fast_kernel_bridge._DEFAULT_BIN),
        'lean4_available': lean4_v2_bridge.is_lean_available(),
        'lean4_path': str(lean4_v2_bridge._find_lean_binary()) if lean4_v2_bridge.is_lean_available() else None,
        'ram_guard': math_memory_guard.ram_status(),
        'offline_strict': True,
    }


def main():
    choices = {
        'ask', 'solve', 'check', 'status', 'verify-learning',
        'capabilities', 'describe', 'doctor', 'benchmark',
        'scaffold-extension', 'verify-extension',
        'init', 'task', 'verify', 'theory', 'family', 'synthesize',
        'method', 'broad', 'reason', 'foundations', 'generalize', 'frontier',
    }
    p = argparse.ArgumentParser(description='Math Engine v2.1 - native, exact, fully offline')
    p.add_argument('command', choices=sorted(choices))
    p.add_argument('query', nargs='?', help='DSL query (ask), schema (describe), extension name/path')
    p.add_argument('--lean', action='store_true', help='Discharge result through live Lean 4 Core kernel (for `ask`)')
    p.add_argument('--no-lean', action='store_true', help='Skip live Lean 4 binary execution (for `benchmark`)')
    p.add_argument('--family', help='Filter by family (capabilities) or set family (scaffold-extension)')
    p.add_argument('--search', help='Keyword search (for `capabilities`)')
    p.add_argument('--description', default='Custom exact mathematical operation with independent v0 replay')
    p.add_argument('--overwrite', action='store_true')
    p.add_argument('--input')
    p.add_argument('--state')
    p.add_argument('--no-learn', action='store_true')
    p.add_argument('--store')
    p.add_argument('--catalog')
    p.add_argument('--family-catalog')
    p.add_argument('--method-store')
    p.add_argument('--e04-store')
    args = p.parse_args()

    if args.command == 'scaffold-extension':
        if not args.query:
            p.error('scaffold-extension requires <name>')
        import scaffold_extension as scaf
        out = scaf.scaffold_extension(
            args.query,
            family=args.family or 'EXTENSION_CUSTOM',
            description=args.description,
            overwrite=args.overwrite,
        )
        print(json.dumps(out, indent=2, sort_keys=True))
        return out

    if args.command == 'verify-extension':
        if not args.query:
            p.error('verify-extension requires <extension_dir>')
        import verify_extension as vext
        target = pathlib.Path(args.query)
        if not target.is_absolute():
            target = REPO_ROOT / target
        out = vext.verify_extension(target, run_tests=True)
        print(json.dumps(out, indent=2, sort_keys=True))
        if out.get('status') != 'PASS':
            sys.exit(1)
        return out

    if args.command == 'benchmark':
        from benchmarks import run_banana4_killer_demo as demo
        use_lean = (not args.no_lean) and lean4_v2_bridge.is_lean_available()
        with offline_only():
            out = demo.run_benchmark(verify_lean=use_lean, run_tamper_controls=True)
        print(json.dumps(out, indent=2, sort_keys=True))
        return out

    if args.command == 'ask':
        qtext = args.query if args.query is not None else (
            pathlib.Path(args.input).read_text(encoding='utf-8') if args.input else sys.stdin.read()
        )
        data = {
            'schema': 'MATH_ENGINE_DSL_SOLVE_TASK_V1',
            'query': qtext.strip(),
            'lean_certify': bool(args.lean),
        }
    elif args.command in {'capabilities', 'describe', 'doctor', 'status', 'verify-learning', 'init', 'verify'}:
        data = json.loads(pathlib.Path(args.input).read_text(encoding='utf-8')) if args.input else None
    else:
        data = json.loads(pathlib.Path(args.input).read_text(encoding='utf-8')) if args.input else json.load(sys.stdin)

    with offline_only():
        if args.command in {'ask', 'solve', 'check', 'status', 'verify-learning', 'capabilities', 'describe', 'doctor'}:
            with MathEngine(
                args.state,
                create_state=bool(args.state and not pathlib.Path(args.state).exists()),
            ) as brain:
                if args.command in {'ask', 'solve'}:
                    out = brain.solve(data, learn=(False if args.command == 'ask' else not args.no_learn))
                elif args.command == 'check':
                    out = brain.verify(data)
                elif args.command == 'verify-learning':
                    out = brain.verify_learning()
                elif args.command == 'capabilities':
                    out = _cmd_capabilities(brain, args.family, args.search)
                elif args.command == 'describe':
                    if not args.query:
                        p.error('describe requires <schema_or_substring>')
                    out = _cmd_describe(brain, args.query)
                elif args.command == 'doctor':
                    out = _cmd_doctor(brain)
                else:
                    out = brain.status()
        else:
            out = run_legacy(args.command, data, args)
    print(json.dumps(out, indent=2, sort_keys=True))
    return out


if __name__ == '__main__':
    try:
        main()
    except Exception as e:
        print(json.dumps({
            'engine': 'MATH_ENGINE',
            'disposition': 'FAIL_CLOSED',
            'reason': str(e),
            'no_mathematical_conclusion': True,
        }))
        sys.exit(1)
