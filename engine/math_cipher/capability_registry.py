"""DGR-MU-1: source-addressed native Math Engine capability authority.

This is NOT another mathematical solver. Only the native registered dispatcher
executes work; checker hooks remain the separately implemented native replay
functions. Every result retains the original implementation's representation.

An explicit registration is required for every callable schema. A new Math
Engine capability is added here by its native TASK/CERT constants; UMERT never
needs a capability-specific or version-specific integration branch.
"""
from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
import hashlib
import sys


class CapabilityError(ValueError):
    pass


@dataclass(frozen=True)
class Capability:
    address: str
    request_schema: str
    operation: object
    proof_schema: str | None
    checker: object | None
    family: str
    authority: str
    mode: str
    checker_mode: str
    description: str
    source_module: str
    source_hash: str
    source_handler: str
    implementation_dependencies: tuple[tuple[str, str, str], ...]
    checker_module: str | None
    checker_hash: str | None
    checker_handler: str | None
    input_contract: str
    output_contract: str
    result_schema: str | None
    native_scope: str | None
    assumptions: tuple[str, ...]
    resource_contract: str


def _source(function):
    """Pin the actual implementation bytes, never a claimed release number."""
    module_name = function.__module__
    mod = sys.modules.get(module_name)
    filename = getattr(mod, '__file__', None)
    if not filename or not Path(filename).is_file():
        raise CapabilityError('UNPINNABLE_IMPLEMENTATION:' + module_name)
    with open(filename, 'rb') as stream:
        digest = hashlib.file_digest(stream, 'sha256').hexdigest()
    return module_name, digest


class NativeCapabilityRegistry:
    """Explicit, immutable-after-freeze schema -> native implementation map."""

    def __init__(self):
        self._requests = {}
        self._proofs = {}
        self._addresses = {}
        self._frozen = False

    def add(self, request_schema, operation, *, family, description,
            proof_schema=None, checker=None, mode='direct',
            checker_mode='direct',
            authority=None, input_contract=None, output_contract=None,
            assumptions=(), resource_contract='NATIVE_DECLARED_BOUNDS',
            implementation_sources=()):
        if self._frozen:
            raise CapabilityError('REGISTRY_FROZEN')
        if not isinstance(request_schema, str) or not request_schema:
            raise CapabilityError('BAD_REQUEST_SCHEMA')
        if request_schema in self._requests:
            raise CapabilityError('DUPLICATE_REQUEST_SCHEMA:' + request_schema)
        if (proof_schema is None) != (checker is None):
            raise CapabilityError('INCOMPLETE_CERTIFICATE_BINDING:' + request_schema)
        if proof_schema is not None and (
                not isinstance(proof_schema, str) or not proof_schema or
                proof_schema in self._proofs):
            raise CapabilityError('DUPLICATE_OR_BAD_CERTIFICATE_SCHEMA:' + str(proof_schema))
        if mode not in ('direct', 'engine') or checker_mode not in ('direct', 'engine') or not callable(operation):
            raise CapabilityError('INVALID_OPERATION:' + request_schema)
        if checker is not None and not callable(checker):
            raise CapabilityError('INVALID_CHECKER:' + request_schema)
        address = 'math:native:' + request_schema
        if address in self._addresses:
            raise CapabilityError('DUPLICATE_ADDRESS:' + address)
        source_module, source_hash = _source(operation)
        native_module = sys.modules[source_module]
        result_schema = getattr(native_module, 'RESULT', None)
        if type(result_schema) is not str:
            result_schema = None
        native_scope = getattr(native_module, 'SCOPE', None)
        if type(native_scope) is not str:
            native_scope = None
        if checker is not None:
            checker_module, checker_hash = _source(checker)
        else:
            checker_module, checker_hash = None, None
        dependency_calls = tuple(implementation_sources) + tuple(
            getattr(operation, '_native_sources', ()))
        dependency_calls += tuple(getattr(checker, '_native_sources', ())) if checker else ()
        dependencies = []
        for fn in dependency_calls:
            if not callable(fn):
                raise CapabilityError('BAD_IMPLEMENTATION_DEPENDENCY:' + request_schema)
            module_name, digest = _source(fn)
            pin = (module_name, fn.__qualname__, digest)
            if pin not in dependencies:
                dependencies.append(pin)
        capability = Capability(
            address=address, request_schema=request_schema,
            operation=operation, proof_schema=proof_schema, checker=checker,
            family=family,
            authority=authority or (
                'SCOPED_NATIVE_REPLAY' if checker is not None
                else 'NATIVE_OPERATION_NO_DIRECT_PROOF_REPLAY'),
            mode=mode, checker_mode=checker_mode, description=description,
            source_module=source_module, source_hash=source_hash,
            source_handler=operation.__qualname__,
            implementation_dependencies=tuple(dependencies),
            checker_module=checker_module, checker_hash=checker_hash,
            checker_handler=checker.__qualname__ if checker is not None else None,
            input_contract=input_contract or 'NATIVE_VALIDATOR:' + request_schema,
            output_contract=output_contract or 'ORIGINAL_NATIVE_RESULT_NO_STATUS_UPGRADE',
            result_schema=result_schema, native_scope=native_scope,
            assumptions=tuple(assumptions), resource_contract=resource_contract,
        )
        self._requests[request_schema] = capability
        self._addresses[address] = capability
        if proof_schema is not None:
            self._proofs[proof_schema] = capability
        return capability

    def freeze(self):
        if self._frozen:
            return self
        self._requests = MappingProxyType(self._requests)
        self._proofs = MappingProxyType(self._proofs)
        self._addresses = MappingProxyType(self._addresses)
        self._frozen = True
        return self

    def request(self, task):
        if type(task) is not dict or type(task.get('schema')) is not str:
            raise CapabilityError('UNREGISTERED_REQUEST:INVALID_SCHEMA')
        found = self._requests.get(task['schema'])
        if found is None:
            raise CapabilityError('UNREGISTERED_REQUEST:' + task['schema'])
        return found

    def proof(self, certificate):
        if type(certificate) is not dict or type(certificate.get('schema')) is not str:
            raise CapabilityError('UNREGISTERED_PROOF:INVALID_SCHEMA')
        found = self._proofs.get(certificate['schema'])
        if found is None:
            raise CapabilityError('UNREGISTERED_PROOF:' + certificate['schema'])
        return found

    def by_address(self, address):
        if type(address) is not str or address not in self._addresses:
            raise CapabilityError('UNKNOWN_CAPABILITY_ADDRESS')
        return self._addresses[address]

    def solve(self, engine, task, *, learn):
        entry = self.request(task)
        if entry.mode == 'direct':
            return entry.operation(task)
        return entry.operation(engine, task, learn)

    def verify(self, engine, cert):
        entry = self.proof(cert)
        if entry.checker_mode == 'direct':
            return entry.checker(cert)
        return entry.checker(engine, cert)

    def manifest(self):
        """Data-only enumeration; never exports mutable handlers or invents proof scope."""
        return tuple({
            'address': e.address,
            'request_schema': e.request_schema,
            'proof_schema': e.proof_schema,
            'family': e.family,
            'authority': e.authority,
            'description': e.description,
            'source_module': e.source_module,
            'source_sha256': e.source_hash,
            'source_handler': e.source_handler,
            'implementation_dependencies': [
                {'module': m, 'handler': fn, 'source_sha256': digest}
                for m, fn, digest in e.implementation_dependencies],
            'checker_module': e.checker_module,
            'checker_sha256': e.checker_hash,
            'checker_handler': e.checker_handler,
            'input_contract': e.input_contract,
            'output_contract': e.output_contract,
            'native_result_schema': e.result_schema,
            'native_scope': e.native_scope,
            'assumptions': list(e.assumptions),
            'resource_contract': e.resource_contract,
        } for e in sorted(self._requests.values(), key=lambda x: x.address))

    def counts(self):
        return {'requests': len(self._requests), 'explicit_proofs': len(self._proofs),
                'addresses': len(self._addresses)}
