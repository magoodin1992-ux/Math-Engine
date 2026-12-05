"""Mandatory positive + hostile tamper tests for the Quadratic Reciprocity extension."""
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
    body = {k: v for k, v in c.items() if k != 'sha256'}
    c['sha256'] = sha256(
        json.dumps(body, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode('utf-8')
    ).hexdigest()
    return c


class TestQuadraticReciprocityExtension(unittest.TestCase):
    def test_positive_and_hostile_tamper_controls(self):
        with MathEngine() as eng:
            # 1. Quadratic Reciprocity Law for two large distinct primes
            r1 = eng.solve({
                'schema': 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_TASK_V1',
                'op': 'reciprocity_law',
                'p': 1000003,
                'q': 1000033,
            }, learn=False)
            self.assertEqual(r1['mathematical_disposition'], 'PROVED')
            self.assertTrue(r1['proof_authority']['replay_accepted'])
            self.assertEqual(eng.verify(r1['certificate'])['disposition'], 'CERTIFIED_QUADRATIC_RECIPROCITY_REPLAYED')

            # Hostile tamper 1: flip reciprocity_sign and rehash -> MUST REJECT
            bad1 = copy.deepcopy(r1['certificate'])
            bad1['claim']['reciprocity_sign'] *= -1
            self.assertFalse(eng.verify(_rehash(bad1))['replay_accepted'])

            # 2. Jacobi symbol reduction chain
            r2 = eng.solve({
                'schema': 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_TASK_V1',
                'op': 'jacobi_symbol',
                'a': 1001,
                'n': 9907,
            }, learn=False)
            self.assertEqual(r2['mathematical_disposition'], 'PROVED')
            self.assertEqual(r2['certificate']['claim']['value'], -1)

            # Hostile tamper 2: claim value=+1 and rehash -> MUST REJECT
            bad2 = copy.deepcopy(r2['certificate'])
            bad2['claim']['value'] = 1
            self.assertFalse(eng.verify(_rehash(bad2))['replay_accepted'])

            # 3. Tonelli-Shanks modular sqrt (residue & non-residue)
            r3 = eng.solve({
                'schema': 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_TASK_V1',
                'op': 'modular_sqrt',
                'a': 5,
                'p': 1000000009,
            }, learn=False)
            self.assertEqual(r3['mathematical_disposition'], 'PROVED')
            root = r3['certificate']['witness']['root']
            self.assertEqual((root * root) % 1000000009, 5)

            # Hostile tamper 3: perturb root by +1 and rehash -> MUST REJECT
            bad3 = copy.deepcopy(r3['certificate'])
            bad3['witness']['root'] = (root + 1) % 1000000009
            self.assertFalse(eng.verify(_rehash(bad3))['replay_accepted'])

            # 4. Non-residue (2 is a non-residue mod 1000003 since 1000003 == 3 mod 8)
            r4 = eng.solve({
                'schema': 'MATH_ENGINE_EXT_QUADRATIC_RECIPROCITY_TASK_V1',
                'op': 'modular_sqrt',
                'a': 2,
                'p': 1000003,
            }, learn=False)
            self.assertEqual(r4['mathematical_disposition'], 'REFUTED')
            self.assertFalse(r4['certificate']['claim']['has_sqrt'])

            # Hostile tamper 4: falsely claim composite 91=7*13 is prime -> MUST REJECT
            bad4 = copy.deepcopy(r3['certificate'])
            bad4['claim'] = {'a': 4, 'p': 91, 'has_sqrt': True}
            bad4['witness']['root'] = 2
            self.assertFalse(eng.verify(_rehash(bad4))['replay_accepted'])


if __name__ == '__main__':
    unittest.main(verbosity=2)
