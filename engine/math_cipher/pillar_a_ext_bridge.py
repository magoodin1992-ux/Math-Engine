"""PR-004B2 (V2-DUD-03 Part 2): Untrusted IPC bridge for automated exact rational
SOS/Positivstellensatz synthesis and Certified Real Algebraic QE via CAD.

Strict solver/checker separation:
  - This module is UNTRUSTED.
  - `solve_sos()` runs Rust Peyrl-Parrilo SDP synthesis, seals into
    `MATH_ENGINE_POLY_SYZYGY_CERT_V1`, and replays via independent
    `poly_syzygy_checker.verify()`.
  - `solve_cad()` runs Rust Collins CAD producer, seals into
    `MATH_ENGINE_CAD_REAL_QE_CERT_V1`, and replays via independent
    `cad_real_qe_checker.verify()`.
"""
from __future__ import annotations
import subprocess

from math_memory_guard import require_ram
from . import fast_kernel_bridge as fkb
from . import poly_syzygy_checker as psc
from . import cad_real_qe_checker as cad_chk

SOS_TASK = 'MATH_ENGINE_SOS_SYNTH_TASK_V1'
SOS_CERT = psc.CERT
SOS_RESULT = 'MATH_ENGINE_SOS_SYNTH_RESULT_V1'

CAD_TASK = 'MATH_ENGINE_CAD_REAL_QE_TASK_V1'
CAD_CERT = cad_chk.CERT
CAD_RESULT = 'MATH_ENGINE_CAD_REAL_QE_RESULT_V1'


def _seal_cad_cert(claim, witness):
    cert = {
        'schema': CAD_CERT,
        'claim': claim,
        'witness': witness,
        'checker_source_sha256': fkb._checker_sha(cad_chk),
    }
    cert['sha256'] = fkb._digest(cert)
    return cert


def solve_sos(task):
    """Automatically synthesize an exact rational SOS/Positivstellensatz proof in Rust
    and independently replay via `poly_syzygy_checker.verify()`."""
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != SOS_TASK:
            raise ValueError('SOS_TASK_SCHEMA')
        timeout = task.get('timeout_seconds', 60)
        if type(timeout) is not int or not (1 <= timeout <= 120):
            raise ValueError('SOS_TASK_TIMEOUT')

        rust_req = {k: v for k, v in task.items() if k not in ('schema', 'timeout_seconds')}
        rust_req['op'] = 'sos_synthesize'
        resp = fkb._call_rust(rust_req, timeout_seconds=timeout)
        if resp.get('status') == 'UNRESOLVED':
            return {
                'schema': SOS_RESULT,
                'disposition': 'UNRESOLVED',
                'mathematical_disposition': 'UNRESOLVED',
                'reason': resp.get('reason', 'SOS_UNRESOLVED'),
                'proof_authority': {'replay_accepted': False},
            }
        if resp.get('status') != 'OK':
            raise ValueError('SOS_RUST_STATUS:' + str(resp.get('reason')))

        cert = fkb._seal_poly_cert(resp['claim'], resp['witness'])
        replay = psc.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_POLY_SYZYGY_REPLAYED':
            return {
                'schema': SOS_RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'SOS_V0_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': SOS_RESULT,
            'disposition': 'CERTIFIED_SOS_SYNTHESIS',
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
            'schema': SOS_RESULT,
            'disposition': 'RESOURCE_DEFERRED',
            'mathematical_disposition': 'RESOURCE_DEFERRED',
            'reason': 'SOS_FAST_KERNEL_TIMEOUT',
            'proof_authority': {'replay_accepted': False},
        }
    except (ValueError, RuntimeError, KeyError, TypeError, MemoryError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg or isinstance(err, MemoryError):
            return {
                'schema': SOS_RESULT,
                'disposition': 'RESOURCE_DEFERRED',
                'mathematical_disposition': 'RESOURCE_DEFERRED',
                'reason': msg[:180],
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': SOS_RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:180],
            'proof_authority': {'replay_accepted': False},
        }


def solve_cad(task):
    """Run untrusted Rust Collins CAD producer and independently replay via `cad_real_qe_checker.verify()`."""
    try:
        require_ram()
        if type(task) is not dict or task.get('schema') != CAD_TASK:
            raise ValueError('CAD_TASK_SCHEMA')
        timeout = task.get('timeout_seconds', 60)
        if type(timeout) is not int or not (1 <= timeout <= 120):
            raise ValueError('CAD_TASK_TIMEOUT')

        rust_req = {k: v for k, v in task.items() if k not in ('schema', 'timeout_seconds')}
        rust_req['op'] = 'cad_real_qe'
        resp = fkb._call_rust(rust_req, timeout_seconds=timeout)
        if resp.get('status') == 'UNRESOLVED':
            return {
                'schema': CAD_RESULT,
                'disposition': 'UNRESOLVED',
                'mathematical_disposition': 'UNRESOLVED',
                'reason': resp.get('reason', 'CAD_UNRESOLVED'),
                'proof_authority': {'replay_accepted': False},
            }
        if resp.get('status') != 'OK':
            raise ValueError('CAD_RUST_STATUS:' + str(resp.get('reason')))

        cert = _seal_cad_cert(resp['claim'], resp['witness'])
        replay = cad_chk.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_CAD_REAL_QE_REPLAYED':
            return {
                'schema': CAD_RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'CAD_V0_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': CAD_RESULT,
            'disposition': 'CERTIFIED_CAD_REAL_QE',
            'mathematical_disposition': replay['mathematical_disposition'],
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_cipher.cad_real_qe_checker',
            },
        }
    except subprocess.TimeoutExpired:
        return {
            'schema': CAD_RESULT,
            'disposition': 'RESOURCE_DEFERRED',
            'mathematical_disposition': 'RESOURCE_DEFERRED',
            'reason': 'CAD_FAST_KERNEL_TIMEOUT',
            'proof_authority': {'replay_accepted': False},
        }
    except (ValueError, RuntimeError, KeyError, TypeError, MemoryError) as err:
        msg = str(err)
        if 'RESOURCE_DEFERRED' in msg or isinstance(err, MemoryError):
            return {
                'schema': CAD_RESULT,
                'disposition': 'RESOURCE_DEFERRED',
                'mathematical_disposition': 'RESOURCE_DEFERRED',
                'reason': msg[:180],
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': CAD_RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': msg[:180],
            'proof_authority': {'replay_accepted': False},
        }
