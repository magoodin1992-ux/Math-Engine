"""Pillar C producer for unified cross-theory proof DAGs (MATH_ENGINE_V2_PROOF_DAG_TASK_V1).

Untrusted composer only: seals the DAG with checker_source_sha256 and sha256,
then immediately delegates verification to unified_proof_dag_checker.verify().
"""
from __future__ import annotations
from hashlib import sha256
from pathlib import Path
import json

from math_memory_guard import require_ram
from . import unified_proof_dag_checker as checker

TASK = 'MATH_ENGINE_V2_PROOF_DAG_TASK_V1'
CERT = checker.CERT
RESULT = 'MATH_ENGINE_V2_PROOF_DAG_RESULT_V1'


def _canon(obj):
    return json.dumps(
        obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False
    )


def _digest(obj):
    return sha256(_canon(obj).encode('utf-8')).hexdigest()


def compose(task):
    """Seal a candidate cross-theory proof DAG and independently replay it."""
    try:
        require_ram()
        if type(task) is not dict or set(task) != {'schema', 'nodes', 'root'}:
            raise ValueError('DAG_TASK_FIELDS')
        if task['schema'] != TASK:
            raise ValueError('DAG_TASK_SCHEMA')
        checker_sha = sha256(Path(checker.__file__).read_bytes()).hexdigest()
        cert = {
            'schema': CERT,
            'nodes': task['nodes'],
            'root': task['root'],
            'checker_source_sha256': checker_sha,
        }
        cert['sha256'] = _digest(cert)
        replay = checker.verify(cert)
        if replay.get('disposition') != 'CERTIFIED_V2_PROOF_DAG_REPLAYED':
            return {
                'schema': RESULT,
                'disposition': 'FAIL_CLOSED',
                'mathematical_disposition': 'SOURCE_UNTRUSTED',
                'reason': replay.get('reason', 'DAG_REPLAY_REJECTED'),
                'replay': replay,
                'proof_authority': {'replay_accepted': False},
            }
        return {
            'schema': RESULT,
            'disposition': 'CERTIFIED_V2_PROOF_DAG',
            'mathematical_disposition': 'PROVED',
            'certificate': cert,
            'replay': replay,
            'proof_authority': {
                'replay_accepted': True,
                'producer_trusted': False,
                'independent_v0_checker': 'math_cipher.unified_proof_dag_checker',
            },
        }
    except (ValueError, KeyError, TypeError, MemoryError) as err:
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'proof_authority': {'replay_accepted': False},
        }
