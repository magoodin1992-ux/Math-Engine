"""DGR-MU-3: checked scoped UMERT E1/E2 mathematical operand resolution.

Read-only, snapshot-addressed adapter from the *actual* UMERT E1 lexical-use
journal to Math Engine's existing native request and verifier. This is operand
substitution, not English interpretation, shared learning or another solver.

The external UMERT state is never mutated or copied into Math Engine's learning
store. Definition/source records are caller-supplied boundary evidence and do
not thereby become true premises about the external world. Unsupported use
terms, operand types, tasks or scopes fail closed.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import sqlite3

from .shared_nrh import _safe_json, _canonical

SCHEMA = 'MATH_ENGINE_MU3_NAMED_OPERAND_V1'
MARKER = '$umert_ref'
_MAX_DEPTH = 40
_MAX_TERMS = 512
_MAX_BITS = 3072
_PROTECTED = frozenset({'schema', 'kind', 'action', 'proof', 'certificate',
                        'proof_schema', 'source', 'status', 'assumptions', 'logic'})

class OperandResolutionError(ValueError):
    pass


class OpenNestedUse(OperandResolutionError):
    def __init__(self, use_id, scope):
        super().__init__('UNRESOLVED_NESTED_MEANING')
        self.use_id = use_id
        self.scope = scope


def need(predicate, code):
    if not predicate:
        raise OperandResolutionError(code)


def _exact(row, keys, code):
    need(type(row) is dict and set(row) == set(keys), code)


def _encoded_tuple(row):
    _exact(row, ('$', 'items'), 'BAD_UMERT_TUPLE')
    need(row['$'] == 'tuple' and type(row['items']) is list and
         len(row['items']) <= _MAX_TERMS, 'BAD_UMERT_TUPLE')
    return row['items']


def _sort(encoded):
    _exact(encoded, ('$', 'name', 'elements'), 'BAD_UMERT_SORT')
    need(encoded['$'] == 'sort' and type(encoded['name']) is str and
         bool(encoded['name']), 'BAD_UMERT_SORT')
    elements = _encoded_tuple(encoded['elements'])
    need(0 < len(elements) <= 4096 and
         all(type(x) is int and x.bit_length() <= _MAX_BITS for x in elements)
         and len(set(elements)) == len(elements), 'NON_INTEGER_FINITE_CARRIER')
    return encoded['name'], tuple(elements)


class ScopedUseReader:
    """Immutable per-call SQLite read transaction for UMERT's E1 use schema."""
    def __init__(self, path, revision, scope):
        need(type(revision) is int and revision >= 0, 'BAD_REQUESTED_REVISION')
        need(type(scope) is str and bool(scope), 'BAD_REQUESTED_SCOPE')
        path = Path(path)
        need(path.is_file(), 'UMERT_DATABASE_NOT_FOUND')
        self.db = sqlite3.connect(path.resolve().as_uri() + '?mode=ro', uri=True,
                                  isolation_level=None, timeout=5)
        try:
            self.db.execute('PRAGMA query_only=ON')
            self.db.execute('BEGIN')
            state = self.db.execute("SELECT value FROM meta WHERE key='revision'").fetchone()
            need(state is not None and state[0].isdigit() and
                 revision <= int(state[0]), 'UMERT_REVISION_UNAVAILABLE')
            need(self.db.execute('SELECT revision FROM revisions WHERE revision=?',
                                 (revision,)).fetchone() is not None,
                 'UMERT_REVISION_NOT_COMMITTED')
        except BaseException:
            self.db.close()
            raise
        self.revision = revision
        self.scope = scope
        self.uses = {}
        self.referenced = []
        self._counter = 0

    def close(self):
        self.db.execute('ROLLBACK')
        self.db.close()

    def resolve(self, use_id, scope, stack=()):
        need(type(use_id) is str and bool(use_id), 'BAD_USE_ADDRESS')
        need(type(scope) is str and scope == self.scope, 'SCOPE_ESCAPE')
        key = (use_id, scope)
        need(key not in stack, 'CYCLIC_UMERT_DEFINITION')
        row = self.db.execute('''
            SELECT u.frame_type,n.word_form FROM lexical_use u
            JOIN lexical_n n ON n.n_id=u.n_id WHERE u.use_id=?''', (use_id,)).fetchone()
        need(row is not None, 'UNKNOWN_UMERT_USE')
        frame = json.loads(row[0]); name, carrier = _sort(frame)
        definition = self.db.execute('''
            SELECT revision,term_json,source,witness_observation
            FROM use_definitions WHERE use_id=? AND scope=? AND revision<=?
            ORDER BY revision DESC LIMIT 1''', (use_id, scope, self.revision)).fetchone()
        if definition is None:
            return None
        revision, term_json, source, witness = definition
        obs = self.db.execute('''
            SELECT revision,source,scope,force FROM observations
            WHERE observation_id=?''', (witness,)).fetchone()
        need(obs is not None and obs[0] <= revision and
             (obs[1], obs[2], obs[3]) == (source, scope, 'Define') and
             type(source) is str and bool(source), 'UNWARRANTED_DEFINITION')
        term = json.loads(term_json)
        value = self._term(term, frame, stack + (key,), 0)
        need(type(value) is int and value in carrier, 'UMERT_VALUE_OUTSIDE_CARRIER')
        receipt = {'use_id':use_id,'form':row[1], 'scope':scope,
                   'read_revision':self.revision,'defined_revision':revision,
                   'source':source,'define_observation':witness,
                   'frame_type_sha256':sha256(row[0].encode()).hexdigest(),
                   'term_sha256':sha256(term_json.encode()).hexdigest(),
                   'frame_name':name, 'source_mode':'WITNESSED_DEFINE_OBSERVATION',
                   'interpretive_authority':'SOURCE_SUPPLIED_NOT_INDEPENDENTLY_ADJUDICATED'}
        if not any(x['use_id'] == use_id and x['scope'] == scope for x in self.referenced):
            self.referenced.append(receipt)
        return value

    def _term(self, term, frame, stack, depth):
        self._counter += 1
        need(depth <= _MAX_DEPTH and self._counter <= _MAX_TERMS,
             'TERM_RESOURCE_LIMIT')
        _exact(term, ('$', 'op', 'type', 'children', 'data'), 'BAD_UMERT_TERM')
        need(term['$'] == 'term' and term['type'] == frame,
             'UMERT_TERM_TYPE_MISMATCH')
        children = _encoded_tuple(term['children'])
        _, carrier = _sort(frame)
        if term['op'] == 'literal':
            need(not children and type(term['data']) is int and
                 term['data'] in carrier, 'BAD_UMERT_LITERAL')
            return term['data']
        if term['op'] == 'sum':
            need(children and term['data'] is None, 'BAD_UMERT_SUM')
            need(all(x >= 0 for x in carrier), 'SUM_REQUIRES_NONNEGATIVE_CARRIER')
            total = 0
            for child in children:
                total += self._term(child, frame, stack, depth + 1)
                need(total.bit_length() <= _MAX_BITS, 'RESOURCE_INTEGER_LIMIT')
            need(total in carrier, 'UMERT_SUM_OUTSIDE_FINITE_CARRIER')
            return total
        if term['op'] == 'meaning_ref':
            need(not children, 'BAD_UMERT_MEANING_REF')
            address = _encoded_tuple(term['data'])
            need(len(address) == 2 and all(type(x) is str for x in address),
                 'BAD_UMERT_MEANING_REF')
            value = self.resolve(address[0], address[1], stack)
            if value is None:
                raise OpenNestedUse(address[0], address[1])
            return value
        raise OperandResolutionError('UNSUPPORTED_UMERT_TERM_CONSTRUCTOR:' + str(term['op']))


def _marker(node):
    _exact(node, (MARKER,), 'NOT_A_NAMED_OPERAND')
    m = node[MARKER]
    _exact(m, ('use_id', 'scope', 'type'), 'BAD_NAMED_OPERAND_REFERENCE')
    need(m['type'] == 'ExactInteger' and
         type(m['use_id']) is str and bool(m['use_id']) and
         type(m['scope']) is str and bool(m['scope']),
         'UNSUPPORTED_NAMED_OPERAND_TYPE')
    return m


def _has_marker(value):
    if type(value) is dict:
        return MARKER in value or any(_has_marker(x) for x in value.values())
    if type(value) is list:
        return any(_has_marker(x) for x in value)
    return False


def prepare_native_request(task, *, umert_database, scope, revision, registry):
    """Substitute named exact-integer operands; never execute or learn.

    Every substitution is made only at a caller-selected operand position.
    Structural request keys are never rewritten. The native handler retains
    its own operand/domain validator, and a canonical native-request inverse
    is checked before Math Engine executes the resulting task.
    """
    need(type(task) is dict and type(task.get('schema')) is str,
         'BAD_NATIVE_REQUEST')
    _safe_json(task)
    entry = registry.request(task)
    with_reader = ScopedUseReader(umert_database, revision, scope)
    try:
        changed = deepcopy(task)
        unresolved = []
        count = 0

        def replace(current, path=()):
            nonlocal count
            need(len(path) <= _MAX_DEPTH, 'OPERAND_PATH_LIMIT')
            if type(current) is dict:
                if MARKER in current:
                    need(path and all(not (type(p) is str and p in _PROTECTED)
                                      for p in path), 'CONTROL_FIELD_SUBSTITUTION_FORBIDDEN')
                    m = _marker(current)
                    count += 1
                    need(count <= _MAX_TERMS, 'OPERAND_COUNT_LIMIT')
                    try:
                        value = with_reader.resolve(m['use_id'], m['scope'])
                    except OpenNestedUse as open_use:
                        unresolved.append({'use_id':open_use.use_id,
                                           'scope':open_use.scope,
                                           'via':m['use_id'],
                                           'type':m['type'], 'status':'OPEN-USE'})
                        return current
                    if value is None:
                        unresolved.append({'use_id':m['use_id'], 'scope':m['scope'],
                                           'type':m['type'], 'status':'OPEN-USE'})
                        return current
                    return value
                return {k:replace(v,path+(k,)) for k,v in current.items()}
            if type(current) is list:
                return [replace(v,path+(i,)) for i,v in enumerate(current)]
            return current

        changed = replace(changed)
        need(count >= 1, 'NO_NAMED_OPERANDS')
        receipt = {'schema':SCHEMA,'native_capability':entry.address,
                   'native_source_sha256':entry.source_hash,
                   'requested_revision':revision,'scope':scope,
                   'bindings':deepcopy(with_reader.referenced),
                   'unresolved':unresolved,
                   'original_request_sha256':sha256(_canonical(task).encode()).hexdigest()}
        if unresolved:
            need(_has_marker(changed), 'UNRESOLVED_MARKER_LOST')
            return None, receipt
        need(not _has_marker(changed), 'UNRESOLVED_NAMED_OPERAND')
        need(changed.get('schema') == task.get('schema'), 'NATIVE_SCHEMA_REWRITTEN')
        receipt['resolved_request_sha256'] = sha256(_canonical(changed).encode()).hexdigest()
        return changed, receipt
    finally:
        with_reader.close()
