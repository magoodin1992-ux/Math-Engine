"""PR-004C (V2-DUD-04): Untrusted IPC bridge for Validated Dyadic Taylor-Model
Definite Integral and ODE IVP Enclosures.

Strict solver/checker separation:
  - This module is UNTRUSTED.
  - Every candidate enclosure emitted by Rust is sealed into
    `MATH_ENGINE_TAYLOR_MODEL_CERT_V1` and independently verified by
    `taylor_model_checker.verify()`.
"""
from __future__ import annotations
import subprocess

from math_memory_guard import require_ram
from . import fast_kernel_bridge as fkb
from . import taylor_model_checker as tmc

TASK = 'MATH_ENGINE_TAYLOR_MODEL_TASK_V1'
CERT = tmc.CERT
RESULT = 'MATH_ENGINE_TAYLOR_MODEL_RESULT_V1'


def _seal_tm_cert(claim, witness):
    cert = {
        'schema': CERT,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': fkb._checker_sha(tmc),
    }
    cert['sha256'] = fkb._digest(cert)
    return cert


def solve(task):
    """Run untrusted Rust Taylor-model producer and independently replay via v0 checker."""
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != TASK:
            raise ValueError('TM_TASK_SCHEMA')
        op = task.get('op')
        if op not in ('definite_integral', 'ode_ivp'):
            raise ValueError('TM_UNKNOWN_OP:' + str(op))
        timeout = task.get('timeout_seconds', 60)
        if type(timeout) is not int or not (1 <= timeout <= 120):
            raise ValueError('TM_TASK_TIMEOUT')

        rust_req = {k: v for k, v in task.items() if k not in ('schema', 'timeout_seconds')}
        resp = fkb._call_rust(rust_req, timeout_seconds=timeout)
        if resp.get('status') == 'UNRESOLVED':
            return {
                'schema': RESULT,
                'disposition': 'UNRESOLVED',
                'mathematical_disposition': 'UNRESOLVED',
                'reason': resp.get('reason', 'TM_UNRESOLVED'),
                'proof_authority': {'replay_accepted': False},
            }
        if resp.get('status') != 'OK':
            raise ValueError('TM_RUST_STATUS:' + str(resp.get('reason')))

        cert = _seal_tm_cert(resp['claim'], resp['witness'])
        replay = tmc.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_TAYLOR_MODEL_REPLAYED':
            return {
                'schema': RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'TM_V0_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': RESULT,
            'disposition': 'CERTIFIED_TAYLOR_MODEL',
            'mathematical_disposition': 'PROVED',
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_cipher.taylor_model_checker',
            },
        }
    except subprocess.TimeoutExpired:
        return {
            'schema': RESULT,
            'disposition': 'RESOURCE_DEFERRED',
            'mathematical_disposition': 'RESOURCE_DEFERRED',
            'reason': 'TM_FAST_KERNEL_TIMEOUT',
            'proof_authority': {'replay_accepted': False},
        }
    except (ValueError, RuntimeError, KeyError, TypeError, MemoryError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg or isinstance(err, MemoryError):
            return {
                'schema': RESULT,
                'disposition': 'RESOURCE_DEFERRED',
                'mathematical_disposition': 'RESOURCE_DEFERRED',
                'reason': msg[:180],
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:180],
            'proof_authority': {'replay_accepted': False},
        }
