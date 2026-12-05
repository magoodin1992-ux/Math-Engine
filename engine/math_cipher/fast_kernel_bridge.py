"""Untrusted Python IPC bridge to the native Rust fast kernel (`me_fast_kernel`).

Strict solver/checker separation:
  - This module is ONLY an untrusted producer adapter.
  - Every candidate claim/witness emitted by Rust is wrapped into a typed
    certificate and MUST be independently verified by poly_syzygy_checker.py
    or dyadic_ball_checker.py.
  - Neither checker imports this module or executes Rust.
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys

from math_memory_guard import require_ram
from . import poly_syzygy_checker
from . import dyadic_ball_checker

POLY_TASK = 'MATH_ENGINE_POLY_SYZYGY_TASK_V1'
POLY_CERT = poly_syzygy_checker.CERT
POLY_RESULT = 'MATH_ENGINE_POLY_SYZYGY_RESULT_V1'

BALL_TASK = 'MATH_ENGINE_DYADIC_BALL_TASK_V1'
BALL_CERT = dyadic_ball_checker.CERT
BALL_RESULT = 'MATH_ENGINE_DYADIC_BALL_RESULT_V1'

_REPO_ROOT = Path(__file__).resolve().parent.parent.parent
_BIN_NAME = 'me_fast_kernel.exe' if sys.platform == 'win32' else 'me_fast_kernel'
_DEFAULT_BIN = Path(
    os.environ.get(
        'MATH_ENGINE_FAST_KERNEL_BIN',
        str(_REPO_ROOT / 'crates' / 'me_fast_kernel' / 'target' / 'release' / _BIN_NAME),
    )
)


def _canon(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False
    )


def _digest(obj):
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def _checker_sha(mod):
    return sha256(Path(mod.__file__).read_bytes()).hexdigest()


def _call_rust(payload, *, timeout_seconds=60):
    require_ram()
    if not _DEFAULT_BIN.is_file():
        raise RuntimeError('FAST_KERNEL_BINARY_NOT_BUILT:' + str(_DEFAULT_BIN))
    raw_in = _canon(payload)
    proc = subprocess.run(
        [str(_DEFAULT_BIN)],
        input=raw_in,
        capture_output=True,
        text=True,
        timeout=timeout_seconds,
        check=False,
    )
    if proc.returncode != 0:
        detail = (proc.stdout or proc.stderr or 'RUST_KERNEL_NONZERO').strip()[:300]
        raise ValueError('FAST_KERNEL_ERROR:' + detail)
    return json.loads(proc.stdout)


def _seal_poly_cert(claim, witness):
    cert = {
        'schema': POLY_CERT,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': _checker_sha(poly_syzygy_checker),
    }
    cert['sha256'] = _digest(cert)
    return cert


def _seal_ball_cert(claim, witness):
    cert = {
        'schema': BALL_CERT,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': _checker_sha(dyadic_ball_checker),
    }
    cert['sha256'] = _digest(cert)
    return cert


def solve_poly(task):
    """Run untrusted Pillar-A producer (Rust) and independently replay via v0 checker."""
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != POLY_TASK:
            raise ValueError('POLY_TASK_SCHEMA')
        op = task.get('op')
        timeout = task.get('timeout_seconds', 60)
        if type(timeout) is not int or not (1 <= timeout <= 120):
            raise ValueError('POLY_TASK_TIMEOUT')

        if op == 'positivstellensatz_sos':
            # Accepts candidate claim/witness directly for v0 certification
            claim = task.get('claim')
            witness = task.get('witness')
            if type(claim) is not dict or type(witness) is not dict:
                raise ValueError('SOS_TASK_CLAIM_WITNESS_REQUIRED')
            cert = _seal_poly_cert(claim, witness)
        elif op in ('groebner_basis', 'ideal_membership', 'bessel_sym_power_pf'):
            rust_req = {k: v for k, v in task.items() if k not in ('schema', 'timeout_seconds')}
            resp = _call_rust(rust_req, timeout_seconds=timeout)
            if resp.get('status') == 'NOT_IN_IDEAL':
                return {
                    'schema': POLY_RESULT,
                    'disposition': 'UNRESOLVED',
                    'mathematical_disposition': 'UNRESOLVED',
                    'reason': 'TARGET_NOT_IN_IDEAL',
                    'remainder': resp.get('remainder'),
                    'proof_authority': {'replay_accepted': False},
                }
            if resp.get('status') != 'OK':
                raise ValueError('POLY_RUST_STATUS:' + str(resp.get('reason')))
            cert = _seal_poly_cert(resp['claim'], resp['witness'])
        else:
            raise ValueError('POLY_UNKNOWN_OP:' + str(op))

        replay = poly_syzygy_checker.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_POLY_SYZYGY_REPLAYED':
            return {
                'schema': POLY_RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'POLY_V0_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': POLY_RESULT,
            'disposition': 'CERTIFIED_POLY_SYZYGY',
            'mathematical_disposition': 'PROVED',
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_cipher.poly_syzygy_checker',
            },
        }
    except subprocess.TimeoutExpired:
        return {
            'schema': POLY_RESULT,
            'disposition': 'RESOURCE_DEFERRED',
            'mathematical_disposition': 'RESOURCE_DEFERRED',
            'reason': 'POLY_FAST_KERNEL_TIMEOUT',
            'proof_authority': {'replay_accepted': False},
        }
    except (ValueError, RuntimeError, KeyError, TypeError, MemoryError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg or isinstance(err, MemoryError):
            return {
                'schema': POLY_RESULT,
                'disposition': 'RESOURCE_DEFERRED',
                'mathematical_disposition': 'RESOURCE_DEFERRED',
                'reason': msg[:180],
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': POLY_RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:180],
            'proof_authority': {'replay_accepted': False},
        }


def solve_ball(task):
    """Run untrusted Pillar-B producer (Rust) and independently replay via v0 checker."""
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != BALL_TASK:
            raise ValueError('BALL_TASK_SCHEMA')
        op = task.get('op')
        timeout = task.get('timeout_seconds', 60)
        if type(timeout) is not int or not (1 <= timeout <= 120):
            raise ValueError('BALL_TASK_TIMEOUT')
        if op not in ('exp_enclosure', 'banana_period_enclosure'):
            raise ValueError('BALL_UNKNOWN_OP:' + str(op))

        rust_req = {k: v for k, v in task.items() if k not in ('schema', 'timeout_seconds')}
        resp = _call_rust(rust_req, timeout_seconds=timeout)
        if resp.get('status') != 'OK':
            raise ValueError('BALL_RUST_STATUS:' + str(resp.get('reason')))

        if op == 'exp_enclosure':
            cert = _seal_ball_cert(resp['claim'], resp['witness'])
        else:
            pf_cert = _seal_poly_cert(resp['pf_claim'], resp['pf_witness'])
            witness = {
                'pf_certificate': pf_cert,
                'precision_bits': resp['precision_bits'],
                'truncation_N': resp['truncation_N'],
            }
            cert = _seal_ball_cert(resp['claim'], witness)

        replay = dyadic_ball_checker.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_DYADIC_BALL_REPLAYED':
            return {
                'schema': BALL_RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'BALL_V0_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': BALL_RESULT,
            'disposition': 'CERTIFIED_DYADIC_BALL',
            'mathematical_disposition': 'PROVED',
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_cipher.dyadic_ball_checker',
            },
        }
    except subprocess.TimeoutExpired:
        return {
            'schema': BALL_RESULT,
            'disposition': 'RESOURCE_DEFERRED',
            'mathematical_disposition': 'RESOURCE_DEFERRED',
            'reason': 'BALL_FAST_KERNEL_TIMEOUT',
            'proof_authority': {'replay_accepted': False},
        }
    except (ValueError, RuntimeError, KeyError, TypeError, MemoryError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg or isinstance(err, MemoryError):
            return {
                'schema': BALL_RESULT,
                'disposition': 'RESOURCE_DEFERRED',
                'mathematical_disposition': 'RESOURCE_DEFERRED',
                'reason': msg[:180],
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': BALL_RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:180],
            'proof_authority': {'replay_accepted': False},
        }
