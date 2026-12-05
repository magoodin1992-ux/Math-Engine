#!/usr/bin/env python3
"""Math Engine v2.1 — LLM Extension Scaffolder.

Generates a clean, AST-isolated, tamper-tested extension package under
`extensions/<name>/` with:
  - manifest.json  (MATH_ENGINE_EXTENSION_MANIFEST_V1)
  - checker.py     (independent zero-import v0 verifier)
  - solver.py      (untrusted solver that replays through checker.py)
  - test_extension.py (positive + mandatory hostile rehashed tamper control)

Usage:
  python scripts/scaffold_extension.py my_operation --family EXTENSION_CUSTOM --description "Exact ..."
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent


def _validate_name(name: str) -> str:
    if not re.match(r'^[a-z][a-z0-9_]{1,47}$', name):
        raise ValueError('EXTENSION_NAME_MUST_BE_LOWER_SNAKE_CASE_2_TO_48_CHARS')
    return name


def scaffold_extension(
    name: str,
    *,
    family: str = 'EXTENSION_CUSTOM',
    description: str = 'Custom exact mathematical operation with independent v0 replay',
    author: str = 'LLM Researcher',
    extensions_dir: Path | None = None,
    overwrite: bool = False,
) -> dict:
    name = _validate_name(name)
    upper = name.upper()
    task_schema = f'MATH_ENGINE_EXT_{upper}_TASK_V1'
    cert_schema = f'MATH_ENGINE_EXT_{upper}_CERT_V1'
    result_schema = f'MATH_ENGINE_EXT_{upper}_RESULT_V1'
    check_schema = f'MATH_ENGINE_EXT_{upper}_CHECK_V1'

    base = Path(extensions_dir).resolve() if extensions_dir else (REPO_ROOT / 'extensions')
    ext_dir = base / name
    if ext_dir.exists() and not overwrite:
        raise FileExistsError(f'EXTENSION_ALREADY_EXISTS:{ext_dir}')
    ext_dir.mkdir(parents=True, exist_ok=True)

    manifest = {
        'schema': 'MATH_ENGINE_EXTENSION_MANIFEST_V1',
        'name': name,
        'version': '0.1.0',
        'family': family,
        'description': description,
        'task_schema': task_schema,
        'cert_schema': cert_schema,
        'solver_file': 'solver.py',
        'checker_file': 'checker.py',
        'solver_fn': 'solve',
        'checker_fn': 'verify',
        'author': author,
        'resource_contract': 'EXTENSION_BOUNDED_EXACT',
        'test_file': 'test_extension.py',
        'examples': [
            {
                'title': f'Starter exact identity test for {name}',
                'task': {'schema': task_schema, 'op': 'example_identity', 'n': 10},
            }
        ],
    }

    checker_src = f'''"""Independent zero-import v0 checker for extension `{name}`.

GOLDEN RULES (enforced by extension_loader AST audit):
  1. Import ONLY pure-math stdlib (fractions, hashlib, json, math, itertools, ...).
  2. NEVER import solver.py, os, sys, subprocess, socket, or external solvers.
  3. NEVER use floating-point numbers to certify an exact equality or inequality.
  4. Verify SHA-256 integrity AND recompute the mathematical invariant from scratch.
"""
from __future__ import annotations

from hashlib import sha256
import json

CERT = {cert_schema!r}
CHECK_RESULT = {check_schema!r}


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def verify(cert: dict) -> dict:
    """Independently replay and verify a certificate emitted by solver.py."""
    try:
        if type(cert) is not dict:
            raise ValueError('CERT_NOT_DICT')
        if set(cert.keys()) != {{'schema', 'op', 'claim', 'witness', 'sha256'}} or cert['schema'] != CERT:
            raise ValueError('CERT_SCHEMA_OR_FIELDS')
        expected = _digest({{k: v for k, v in cert.items() if k != 'sha256'}})
        if cert['sha256'] != expected:
            raise ValueError('CERT_SHA256_MISMATCH')

        op = cert['op']
        claim = cert['claim']
        witness = cert['witness']
        if type(claim) is not dict or type(witness) is not dict:
            raise ValueError('CLAIM_OR_WITNESS_NOT_DICT')

        # TODO: Replace this starter identity check with your domain's exact algebraic replay.
        if op == 'example_identity':
            n = claim.get('n')
            claimed_sum = claim.get('sum_1_to_n')
            if type(n) is not int or n < 0 or type(claimed_sum) is not int:
                raise ValueError('BAD_STARTER_TYPES')
            # Independent check: 2 * sum == n * (n + 1)
            if 2 * claimed_sum != n * (n + 1):
                raise ValueError('STARTER_GAUSS_SUM_MISMATCH')
            return {{
                'schema': CHECK_RESULT,
                'disposition': 'CERTIFIED_{upper}_REPLAYED',
                'mathematical_disposition': 'PROVED',
                'op': op,
                'replay_accepted': True,
            }}

        raise ValueError(f'UNKNOWN_OP:{{op}}')
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as err:
        return {{
            'schema': CHECK_RESULT,
            'disposition': 'REJECTED_INVALID_{upper}_CERT',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'replay_accepted': False,
        }}
'''

    solver_src = f'''"""Untrusted solver for extension `{name}`.

Computes exact witnesses, seals a canonical SHA-256 certificate, and replays
it through the independent checker `checker.py` before returning.
"""
from __future__ import annotations

from hashlib import sha256
import importlib.util
import json
from pathlib import Path

TASK = {task_schema!r}
CERT = {cert_schema!r}
RESULT = {result_schema!r}


def _load_local_checker():
    chk_path = Path(__file__).resolve().parent / 'checker.py'
    spec = importlib.util.spec_from_file_location('math_engine_ext.{name}.checker', str(chk_path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_CHECKER = _load_local_checker()


def _canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def _digest(obj) -> str:
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _seal(op: str, claim: dict, witness: dict) -> dict:
    body = {{'schema': CERT, 'op': op, 'claim': claim, 'witness': witness}}
    body['sha256'] = _digest(body)
    return body


def solve(task: dict) -> dict:
    try:
        if type(task) is not dict or task.get('schema') != TASK:
            raise ValueError('BAD_TASK_SCHEMA')
        op = task.get('op')

        # TODO: Implement your solver logic here (exact integers/Fractions only!).
        if op == 'example_identity':
            n = task.get('n')
            if type(n) is not int or n < 0:
                raise ValueError('N_MUST_BE_NONNEGATIVE_INT')
            total = n * (n + 1) // 2
            cert = _seal(op, {{'n': n, 'sum_1_to_n': total}}, {{'closed_form': 'n*(n+1)/2'}})
        else:
            raise ValueError(f'UNKNOWN_OP:{{op}}')

        replay = _CHECKER.verify(cert)
        if not replay.get('replay_accepted'):
            raise ValueError('INTERNAL_REPLAY_REJECTED:' + str(replay.get('reason')))
        return {{
            'schema': RESULT,
            'disposition': 'CERTIFIED_{upper}',
            'mathematical_disposition': replay['mathematical_disposition'],
            'certificate': cert,
            'replay': replay,
            'proof_authority': {{
                'replay_accepted': True,
                'checker_module': 'math_engine_ext.{name}.checker',
            }},
        }}
    except (ValueError, KeyError, TypeError) as err:
        return {{
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'proof_authority': {{'replay_accepted': False}},
        }}
'''

    test_src = f'''"""Positive + mandatory hostile rehashed tamper tests for extension `{name}`."""
from __future__ import annotations

import copy
from hashlib import sha256
import json
from pathlib import Path
import sys
import unittest

EXT_DIR = Path(__file__).resolve().parent
REPO_ROOT = EXT_DIR.parent.parent
ENGINE_DIR = REPO_ROOT / 'engine'
if str(ENGINE_DIR) not in sys.path:
    sys.path.insert(0, str(ENGINE_DIR))

from math_cipher.native_brain import MathEngine


def _rehash(cert: dict) -> dict:
    c = copy.deepcopy(cert)
    body = {{k: v for k, v in c.items() if k != 'sha256'}}
    c['sha256'] = sha256(
        json.dumps(body, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode('utf-8')
    ).hexdigest()
    return c


class TestExtension_{upper}(unittest.TestCase):
    def test_positive_and_hostile_tamper(self):
        with MathEngine() as eng:
            res = eng.solve({{
                'schema': {task_schema!r},
                'op': 'example_identity',
                'n': 100,
            }}, learn=False)
            self.assertEqual(res['mathematical_disposition'], 'PROVED')
            self.assertTrue(res['proof_authority']['replay_accepted'])
            self.assertTrue(eng.verify(res['certificate'])['replay_accepted'])

            # Mandatory hostile tamper control: corrupt claim + rehash SHA-256 -> MUST REJECT
            bad = copy.deepcopy(res['certificate'])
            bad['claim']['sum_1_to_n'] += 1
            rep_bad = eng.verify(_rehash(bad))
            self.assertFalse(rep_bad['replay_accepted'])
            self.assertEqual(rep_bad['mathematical_disposition'], 'SOURCE_UNTRUSTED')


if __name__ == '__main__':
    unittest.main(verbosity=2)
'''

    (ext_dir / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n', encoding='utf-8')
    (ext_dir / 'checker.py').write_text(checker_src, encoding='utf-8')
    (ext_dir / 'solver.py').write_text(solver_src, encoding='utf-8')
    (ext_dir / 'test_extension.py').write_text(test_src, encoding='utf-8')

    return {
        'status': 'SCAFFOLDED',
        'extension_dir': str(ext_dir),
        'files': [
            str(ext_dir / 'manifest.json'),
            str(ext_dir / 'checker.py'),
            str(ext_dir / 'solver.py'),
            str(ext_dir / 'test_extension.py'),
        ],
        'task_schema': task_schema,
        'cert_schema': cert_schema,
        'next_step': f'python scripts/verify_extension.py "{ext_dir}"',
    }


def main():
    p = argparse.ArgumentParser(description='Scaffold a new AST-isolated Math Engine v2.1 extension')
    p.add_argument('name', help='Lowercase snake_case extension name (e.g. modular_forms)')
    p.add_argument('--family', default='EXTENSION_CUSTOM')
    p.add_argument('--description', default='Custom exact mathematical operation with independent v0 replay')
    p.add_argument('--author', default='LLM Researcher')
    p.add_argument('--extensions-dir', default=None)
    p.add_argument('--overwrite', action='store_true')
    args = p.parse_args()
    out = scaffold_extension(
        args.name,
        family=args.family,
        description=args.description,
        author=args.author,
        extensions_dir=Path(args.extensions_dir) if args.extensions_dir else None,
        overwrite=args.overwrite,
    )
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
