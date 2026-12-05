"""PR-004B1 (V2-DUD-03): Untrusted IPC bridge for Baikov D-module syzygies
and multi-scale Laporta IBP reductions.

Strict solver/checker separation:
  - This module is UNTRUSTED.
  - Every candidate syzygy or IBP reduction emitted by Rust is sealed into
    `MATH_ENGINE_LAPORTA_BAIKOV_CERT_V1` and independently replayed by
    `laporta_baikov_checker.verify()`.
"""
from __future__ import annotations
import subprocess

from math_memory_guard import require_ram
from . import fast_kernel_bridge as fkb
from . import laporta_baikov_checker as lbc

TASK = 'MATH_ENGINE_LAPORTA_BAIKOV_TASK_V1'
CERT = lbc.CERT
RESULT = 'MATH_ENGINE_LAPORTA_BAIKOV_RESULT_V1'


def _seal_ibp_cert(claim, witness):
    cert = {
        'schema': CERT,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': fkb._checker_sha(lbc),
    }
    cert['sha256'] = fkb._digest(cert)
    return cert


def solve(task):
    """Run untrusted Rust Baikov/Laporta producer and independently verify via v0 checker."""
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != TASK:
            raise ValueError('IBP_TASK_SCHEMA')
        op = task.get('op')
        if op not in ('baikov_syzygy', 'ibp_reduction'):
            raise ValueError('IBP_UNKNOWN_OP:' + str(op))
        timeout = task.get('timeout_seconds', 60)
        if type(timeout) is not int or not (1 <= timeout <= 120):
            raise ValueError('IBP_TASK_TIMEOUT')

        rust_req = {k: v for k, v in task.items() if k not in ('schema', 'timeout_seconds')}
        resp = fkb._call_rust(rust_req, timeout_seconds=timeout)
        if resp.get('status') == 'UNRESOLVED':
            return {
                'schema': RESULT,
                'disposition': 'UNRESOLVED',
                'mathematical_disposition': 'UNRESOLVED',
                'reason': resp.get('reason', 'IBP_UNRESOLVED'),
                'proof_authority': {'replay_accepted': False},
            }
        if resp.get('status') != 'OK':
            raise ValueError('IBP_RUST_STATUS:' + str(resp.get('reason')))

        cert = _seal_ibp_cert(resp['claim'], resp['witness'])
        replay = lbc.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_LAPORTA_BAIKOV_REPLAYED':
            return {
                'schema': RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'IBP_V0_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': RESULT,
            'disposition': 'CERTIFIED_LAPORTA_BAIKOV',
            'mathematical_disposition': 'PROVED',
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_cipher.laporta_baikov_checker',
            },
        }
    except subprocess.TimeoutExpired:
        return {
            'schema': RESULT,
            'disposition': 'RESOURCE_DEFERRED',
            'mathematical_disposition': 'RESOURCE_DEFERRED',
            'reason': 'IBP_FAST_KERNEL_TIMEOUT',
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
