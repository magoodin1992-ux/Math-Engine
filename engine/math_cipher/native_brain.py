"""One Math Engine: locally bundled, pinned mathematical+logical brain.

No service calls or parent paths. The independently sealed proof kernels are
implementation details, while the typed NRH, proof DAG and learning are shared.
Existing certified source checkers remain byte-identical and independently
replayed; neither half is imported as an unverified mathematical axiom.
"""
from __future__ import annotations
from contextlib import AbstractContextManager
from pathlib import Path
import tempfile
from .native_resources import NativeResources
from .knowledge import KnowledgeStore
from .planner import execute
from .composition import replay_dag
from .composition import SCHEMA as COMPOSITE_PROOF_SCHEMA
from . import research_goal
from . import integer_research
from .planner import TASK_SCHEMA as UNIFIED_TASK_SCHEMA
from .capability_registry import NativeCapabilityRegistry
from .shared_nrh import (SharedNRH, encode_native_request, decode_native_request,
                         encode_math_cipher_record, decode_math_cipher_record)
from .operand_resolution import prepare_native_request, OperandResolutionError
from .epistemic_bridge import (native_receipt as _mu4_native_receipt,
    umert_operand_receipt as _mu4_umert_receipt,
    pending_umert_receipt as _mu4_pending_umert_receipt,
    check_receipt as _mu4_check_receipt)
from .shared_ledger import (SharedKnowledgeLedger, witnessed_umert_integer_effect,
    EFFECT_SCHEMA as SHARED_EFFECT_SCHEMA)
from .shared_replay import SharedReplay
from .shared_execution import (evaluate as _mu7_evaluate,
    verify as _mu7_verify)
from .umert_adapter import (dispatch as _mu8_dispatch,
    readback as _mu8_readback,
    export_interpretation as _mu8_export_interpretation)
from .shared_nrh import base as shared_base
from .e05_frontier import operate as e05_operate
from .e05_algorithms import TASK as E05_TASK, CERT as E05_CERT
from .e05_replay import replay as e05_replay
from .e06_discovery import TASK as E06_TASK, CERT as E06_CERT, run as e06_run
from .e06_replay import replay as e06_replay
from .e06_methods import MethodStore as E06MethodStore
from .e07_transport import TASK as E07_TASK, CERT as E07_CERT, operate as e07_operate
from .e07_replay import replay as e07_replay
from .e08_sources import TASK as E08_TASK, SourceStore as E08SourceStore, run as e08_run
from .e09_portable import CLIENT as E09_CLIENT, handle as e09_handle
from .e10_e11_msc import TASK as MSC_TASK, Catalog as MSCCatalog, run as msc_run
from .e10_pedagogy import SCHEMA as PED_TASK, analyze as pedagogy_analyze
from .e12_e14_solver import TASK as E12_14_TASK, CERT as E12_14_CERT, operate as e12_14_operate
from .e12_e14_replay import replay as e12_14_replay
from .e15_e17_solver import TASK as E15_17_TASK, CERT as E15_17_CERT, operate as e15_17_operate
from .e15_e17_replay import replay as e15_17_replay
from .e18_e22_solver import TASK as E18_22_TASK, CERT as E18_22_CERT, operate as e18_22_operate
from .e18_e22_replay import replay as e18_22_replay
from .e23_e27_solver import TASK as E23_27_TASK, CERT as E23_27_CERT, operate as e23_27_operate
from .e23_e27_replay import replay as e23_27_replay

from .e28_e30_solver import TASK as E28_30_TASK, CERT as E28_30_CERT, operate as e28_30_operate
from .e28_e30_replay import replay as e28_30_replay

from .e31_cross_solver import TASK as E31_TASK, CERT as E31_CERT, operate as e31_operate
from .e31_cross_replay import replay as e31_replay
from .e31_portable import CLIENT as E31_CLIENT, handle as e31_handle
from .e32_audit import TASK as E32_TASK, run as e32_run
from .weighted_ibp import (TASK as WEIGHTED_IBP_TASK, CERT as WEIGHTED_IBP_CERT,
                           operate as weighted_ibp_operate)
from .weighted_ibp_checker import replay as weighted_ibp_replay
from .refinement import (TASK as REFINEMENT_TASK, CERT as REFINEMENT_CERT,
                         operate as refinement_operate,
                         replay as refinement_replay)
from .probability_kernels import (TASK as FINITE_KERNEL_TASK, CERT as FINITE_KERNEL_CERT,
                                  operate as finite_kernel_operate, replay as finite_kernel_replay)
from .kernel_knowledge import (TASK as FINITE_KERNEL_KNOWLEDGE_TASK,
                               operate as finite_kernel_knowledge_operate,
                               audit as finite_kernel_knowledge_audit)
from .refinement_ledger import (TASK as REFINEMENT_LEDGER_TASK,
                                operate as refinement_ledger_operate,
                                audit as refinement_ledger_audit)

from .variational_geometry import (TASK as GEOMETRY_TASK, CERT as GEOMETRY_CERT,
                                    operate as geometry_operate, replay as geometry_replay)
from .geometry_knowledge import (TASK as GEOMETRY_KNOWLEDGE_TASK,
                                 operate as geometry_knowledge_operate, audit as geometry_knowledge_audit)
import importlib.util
import os

ROOT=Path(__file__).resolve().parent.parent
BRAIN=ROOT/'native_brain'

class MathEngine(AbstractContextManager):
    """Unified, fully in-process typed task and proof interface."""
    def __init__(self, state_path=None, create_state=False, shared_ledger_path=None):
        self.state_path=Path(state_path) if state_path else ROOT/'knowledge'/'MATH_ENGINE_LEARNING.sqlite'
        self.create_state=create_state
        self.shared_ledger_path=(Path(shared_ledger_path) if shared_ledger_path else
                                 ROOT/'knowledge'/'MATH_ENGINE_SHARED_LEDGER.sqlite')
        self._kernels=None
        self._store=None
        self._shared=None
        self._replay=None
        self._e06_store=None
        self._e08_store=None
        self._msc_store=None
    def __enter__(self):
        # PINNED ARCHIVES ARE INTERNAL: no environment overrides or sockets.
        self._kernels=NativeResources(BRAIN,ROOT/'SOURCE_PINS.json')
        try:
            self._store=KnowledgeStore(self.state_path,self._kernels.pins_hash,create=self.create_state)
            e06_path=(self.state_path.with_suffix('.e06.sqlite') if self.state_path != ROOT/'knowledge'/'MATH_ENGINE_LEARNING.sqlite' else ROOT/'knowledge'/'MATH_ENGINE_E06_METHODS.sqlite')
            self._e06_store=E06MethodStore(e06_path)
            e08_path=(self.state_path.with_suffix('.e08.sqlite') if self.state_path != ROOT/'knowledge'/'MATH_ENGINE_LEARNING.sqlite' else ROOT/'knowledge'/'MATH_ENGINE_E08_SOURCES.sqlite')
            self._e08_store=E08SourceStore(e08_path)
            msc_path=(self.state_path.with_suffix('.msc.sqlite') if self.state_path != ROOT/'knowledge'/'MATH_ENGINE_LEARNING.sqlite' else ROOT/'knowledge'/'MATH_ENGINE_MSC2020.sqlite')
            self._msc_store=MSCCatalog(msc_path)
            self._shared=SharedKnowledgeLedger(
                self.shared_ledger_path, create=not self.shared_ledger_path.is_file())
            self._replay=SharedReplay(self._shared,self,NATIVE_CAPABILITIES)
            return self
        except Exception:
            self.__exit__(None,None,None)
            raise
    def __exit__(self,ex_type,ex,tb):
        self._replay=None
        if self._shared is not None:
            self._shared.close();self._shared=None
        if self._msc_store is not None:
            self._msc_store.close();self._msc_store=None
        if self._e08_store is not None:
            self._e08_store.close();self._e08_store=None
        if self._e06_store is not None:
            self._e06_store.close();self._e06_store=None
        if self._store is not None:
            self._store.close();self._store=None
        if self._kernels is not None:
            self._kernels.close();self._kernels=None
        return False
    def _ready(self):
        if self._store is None or self._kernels is None:raise RuntimeError('MATH_ENGINE_NOT_OPEN')
    def solve(self, typed_task, *, learn=True):
        self._ready()
        return NATIVE_CAPABILITIES.solve(self, typed_task, learn=learn)
    def verify(self, proof_dag):
        self._ready()
        return NATIVE_CAPABILITIES.verify(self, proof_dag)
    def capability_manifest(self):
        """Immutable, typed native contract manifest, including source pins.

        Available without opening the mutable learning state. Capability
        enumeration itself never imports a mathematical claim as an axiom.
        """
        return NATIVE_CAPABILITIES.manifest()
    def resolve_capability(self, stable_address):
        """Resolve a registered native address to its data-only descriptor."""
        match = NATIVE_CAPABILITIES.by_address(stable_address)
        return next(x for x in NATIVE_CAPABILITIES.manifest()
                    if x['address'] == match.address)
    def shared_nrh(self):
        """New empty typed Math Engine/UMERT boundary; no learning side effects."""
        return SharedNRH()
    def encode_shared_request(self, typed_task):
        """Losslessly stage a registered native request; does not run or admit it."""
        return encode_native_request(typed_task, NATIVE_CAPABILITIES)
    def decode_shared_request(self, graph, address):
        """Recover original request only when its native source authority matches."""
        return decode_native_request(graph, NATIVE_CAPABILITIES, address)
    def encode_shared_math_record(self, record):
        return encode_math_cipher_record(record)
    def decode_shared_math_record(self, graph, address):
        return decode_math_cipher_record(graph, address)
    def solve_with_umert_operands(self, typed_task, *, umert_database, scope,
                                 revision):
        """MU-3: native execution with independently witnessed UMERT E1/E2 operands.

        The caller supplies an actual UMERT journal path and exact revision;
        only typed, source-observed definitions can fill marked operands.
        No English parsing, shared ledger mutation or proof-status promotion.
        """
        self._ready()
        resolved, receipt = prepare_native_request(
            typed_task, umert_database=umert_database, scope=scope,
            revision=revision, registry=NATIVE_CAPABILITIES)
        if resolved is None:
            return {'schema':'MATH_ENGINE_MU3_NAMED_OPERAND_RESULT_V1',
                    'disposition':'OPEN_USE', 'operand_receipt':receipt,
                    'no_mathematical_conclusion':True}
        encoded = encode_native_request(resolved, NATIVE_CAPABILITIES)
        checked_input = decode_native_request(
            encoded, NATIVE_CAPABILITIES, encoded.roots[0])
        if checked_input != resolved:
            raise OperandResolutionError('NATIVE_OPERAND_INVERSE_FAILED')
        result = self.solve(checked_input, learn=False)
        certificate = result.get('certificate') if type(result) is dict else None
        replay = self.verify(certificate) if type(certificate) is dict else None
        return {'schema':'MATH_ENGINE_MU3_NAMED_OPERAND_RESULT_V1',
                'disposition':'NATIVE_RESULT_WITH_SCOPED_SOURCE_DEPENDENCIES',
                'operand_receipt':receipt, 'native_result':result,
                'independent_native_replay':replay,
                'source_warrant':'CONDITIONAL_ON_INDEPENDENTLY_SUPPLIED_UMERT_DEFINE_EVIDENCE',
                'learning_effect':'NONE'}

    def solve_with_epistemic_receipt(self, typed_task, *, scope, version,
                                    layer='MATHEMATICAL'):
        """MU-4: native solve, separately replay, and emit scoped proof receipt.

        No English-source interpretation or learning. A native checked theorem
        does NOT by itself establish UMERT all-reading settledness.
        """
        self._ready()
        return _mu4_native_receipt(self, typed_task, registry=NATIVE_CAPABILITIES,
                                   scope=scope, version=version, layer=layer)

    def solve_umert_with_epistemic_receipt(self, typed_task, *, umert_database,
                                          scope, revision):
        """MU-4: read-only E1/E2 source-witnessed operand, native proof receipt."""
        self._ready()
        return _mu4_umert_receipt(self, typed_task, registry=NATIVE_CAPABILITIES,
                                  umert_database=umert_database,
                                  scope=scope, revision=revision)

    def stage_umert_proof_obligation(self, *, regime, proposed_status, typed_goal,
                                     version, scope, layer, reason,
                                     dependencies=None):
        """Preserve unsupported P0-P5 claims as pending, never as a new proof."""
        return _mu4_pending_umert_receipt(
            regime=regime, proposed_status=proposed_status,
            typed_goal=typed_goal, version=version, scope=scope,
            layer=layer, dependencies=dependencies, reason=reason)

    def verify_epistemic_receipt(self, receipt, *, umert_database=None):
        """Independently check native replay and, if supplied, UMERT source pins."""
        self._ready()
        return _mu4_check_receipt(self, receipt, registry=NATIVE_CAPABILITIES,
                                  umert_database=umert_database)

    def shared_knowledge_revision(self):
        """Effective Math Engine / UMERT shared-journal revision."""
        self._ready()
        return self._shared.revision()

    def shared_knowledge_read(self, namespace, address, scope, *, revision=None):
        """Exact, versioned typed knowledge read; no background inference."""
        self._ready()
        return self._shared.read(namespace,address,scope,revision=revision)

    def learn_shared_source(self, effect, *, expected_revision, submission_id):
        """Atomic source/teaching/open-effect admission; no proof upgrades."""
        self._ready()
        return self._shared.admit(effect,expected_revision=expected_revision,
                                  submission_id=submission_id)

    def learn_shared_native(self, receipt, *, expected_revision, submission_id,
                            supersedes=None):
        """Admit only an independently checked native certificate as scoped math."""
        self._ready()
        effect={'schema':SHARED_EFFECT_SCHEMA,'namespace':'math',
                'address':'result:'+receipt['fingerprint'],'scope':receipt['scope'],
                'layer':'MATHEMATICAL','kind':'RESULT','source':'MathEngine',
                'mode':'NATIVE_CHECKED','value_type':shared_base('NativeProofReceipt'),
                'payload':receipt,'dependencies':[], 'supersedes':supersedes}
        return self._shared.admit_native(effect,expected_revision=expected_revision,
                                         submission_id=submission_id,engine=self,
                                         registry=NATIVE_CAPABILITIES)

    def learn_shared_umert_integer(self, *, umert_database, use_id, scope,
                                   source_revision, expected_revision, submission_id):
        """Read-only E1/E2 Definition evidence -> shared source-scoped learning."""
        self._ready()
        previous=self._shared.read('umert',use_id,scope)
        effect=witnessed_umert_integer_effect(
            umert_database,use_id=use_id,scope=scope,
            source_revision=source_revision,
            supersedes=None if previous is None else previous['record_id'])
        return self._shared.admit(effect,expected_revision=expected_revision,
                                  submission_id=submission_id)

    def verify_shared_knowledge(self):
        self._ready()
        return self._shared.verify_native_records(engine=self,
                                                  registry=NATIVE_CAPABILITIES)

    def register_shared_replay_goal(self, goal):
        """Register one declared typed goal; no English license is fabricated."""
        self._ready()
        return self._replay.register(goal)

    def replay_shared_goal(self, goal_id, *, revision=None,
                           external_pins=None, selective=True):
        """Manually triggered scoped replay; default uses dependency cache."""
        self._ready()
        return self._replay.replay(goal_id,revision=revision,
                                   external_pins=external_pins,selective=selective)

    def shared_replay_affected(self, from_revision, to_revision, *,
                               external_before=None, external_after=None):
        self._ready()
        return self._replay.affected(from_revision,to_revision,
                  external_before=external_before,external_after=external_after)

    def verify_shared_replay(self):
        self._ready()
        return self._replay.verify()

    def _mu7_registry(self):
        """Private access to the existing authoritative native capability map."""
        return NATIVE_CAPABILITIES

    def evaluate(self, snapshot, typed_goal, *, external_pins=None,
                 selective=True):
        """MU-7: single typed Math Engine/UMERT goal execution entrypoint.

        Existing native solve/verify, shared journal and replay retain their
        authority; unimplemented English proof regimes fail closed.
        """
        return _mu7_evaluate(self,snapshot,typed_goal,
                             external_pins=external_pins,selective=selective)

    def verify_shared_evaluation(self, result):
        """Recheck typed receipt against native proof authority without learning."""
        return _mu7_verify(self,result)

    def export_umert_interpretation(self, interpretation):
        """Freeze an actual independent UMERT E3 chart into a lossless packet."""
        return _mu8_export_interpretation(interpretation)

    def submit_umert_packet(self, packet, *, umert_database=None,
                            external_pins=None):
        """MU-8: one source/force-preserving typed UMERT -> Math Engine path."""
        return _mu8_dispatch(self,packet,umert_database=umert_database,
                             external_pins=external_pins)

    def readback_umert_result(self, result, *, umert_database=None):
        """Independently replay any native proof, preserve exact UMERT fields."""
        return _mu8_readback(self,result,umert_database=umert_database)

    def verify_learning(self):
        self._ready()
        base=self._store.verify_all(self._kernels)
        return {'prior_methods':base,
                'shared_native_knowledge':self.verify_shared_knowledge(),
                'e06_methods':self._e06_store.verify_all(),'e08_sources':self._e08_store.verify_all(),
                'msc_taxonomy':self._msc_store.verify(),'refinement_ledger':refinement_ledger_audit(self._store.db,self.verify),
                'finite_kernel_knowledge':finite_kernel_knowledge_audit(self._store.db),
                'variational_geometry_knowledge':geometry_knowledge_audit(self._store.db)}
    def status(self):
        self._ready()
        return {'engine':'MATH_ENGINE','offline':True,'brain_integrated':True,
                'shared_knowledge':self._shared.verify_integrity(),
                'knowledge':self._store.validate_structure(),
                'e06_methods':self._e06_store.verify_all(),
                'e08_sources':self._e08_store.verify_all(),
                'msc_taxonomy':self._msc_store.verify(),
                'refinement_ledger':refinement_ledger_audit(self._store.db,self.verify),
                'finite_kernel_knowledge':finite_kernel_knowledge_audit(self._store.db),
                'variational_geometry_knowledge':geometry_knowledge_audit(self._store.db),
                'scope':'G1-E05_PRESERVED;E06_BOUNDED_DISCOVERY;E07_Q_EQUATIONAL_TRANSPORT;E08_OFFLINE_TYPED_SOURCE_LEDGER;E09_PORTABLE_PROOFS;E10_E11_FULL_SUPPLIED_SOURCE_INVENTORY_CENSUS_RECONCILIATION_OPEN;E12_E14_FINITE_EXACT_SCOPED;E15_E17_FINITE_Q_STRUCTURES_DYNAMICS_SCOPED;E18_E22_BOUNDED_EXACT_AND_CONDITIONAL_MODEL_SCOPED;E23_E27_FINITE_EXACT_AND_CONDITIONAL_PHYSICAL_MODELS_SCOPED;E28_E30_CROSS_FIELD_EXACT_CONDITIONAL_SCOPED;E31_UNSEEN_THEORY_NATIVE_CROSS_FAMILY_SCOPED;E32_SCOPED_SOUNDNESS_BOUNDARIES_ATLAS_AUDIT;WEIGHTED_POLYNOMIAL_SOURCE_IBP_SCOPED;FINITE_EXACT_Q_KERNEL_CALCULUS_SCOPED;REFINEMENT_FINITE_PROOF_CARRYING_Q_AFFINE_AND_IBP_SCOPED;M34_WHOLE_PROOF_AUDIT_OPEN;VARIATIONAL_GEOMETRY_FINITE_EXACT_SCOPED;PUBLIC_CORE_AUDITED_EXTENSIONS;F_STAR_OPEN'}

# DGR-MU-1: An explicit native capability authority. TASK and CERT values are
# imported from their original implementations, not invented or inferred from
# linguistic labels. Every entry retains its independent source checker where
# that contract has one. Non-proof support operations remain explicitly marked.


def _build_native_capabilities():
    catalog = NativeCapabilityRegistry()

    # Native direct mathematical solvers. Their source modules validate their
    # own full operand structure; the registry does not weaken these validators.
    core_direct = (
        (WEIGHTED_IBP_TASK, weighted_ibp_operate, WEIGHTED_IBP_CERT, weighted_ibp_replay),
        (E31_TASK, e31_operate, E31_CERT, e31_replay),
        (E28_30_TASK, e28_30_operate, E28_30_CERT, e28_30_replay),
        (E23_27_TASK, e23_27_operate, E23_27_CERT, e23_27_replay),
        (E18_22_TASK, e18_22_operate, E18_22_CERT, e18_22_replay),
        (E15_17_TASK, e15_17_operate, E15_17_CERT, e15_17_replay),
        (E12_14_TASK, e12_14_operate, E12_14_CERT, e12_14_replay),
        (E07_TASK, e07_operate, E07_CERT, e07_replay),
        (E05_TASK, e05_operate, E05_CERT, e05_replay),
    )
    for request, solve_fn, proof, check_fn in core_direct:
        catalog.add(request, solve_fn, family='NATIVE_MATHEMATICAL_LOGICAL_CAPABILITIES',
                    proof_schema=proof, checker=check_fn,
                    description='Native checked mathematical capability',
                    assumptions=('SCOPE_AND_DOMAIN_ARE_THOSE_OF_NATIVE_CONTRACT',))

    # Proof-producing native operations which also consult the learning state.
    # Preserve precisely the old knowledge-reuse lookup without admitting a
    # method merely because a result contains a disposition label.
    catalog.add(GEOMETRY_TASK, _geometry_result, family='VARIATIONAL_GEOMETRY',
                description='Variational geometry with scoped knowledge reuse',
                proof_schema=GEOMETRY_CERT, checker=geometry_replay, mode='engine',
                implementation_sources=(geometry_operate, geometry_knowledge_operate))
    catalog.add(FINITE_KERNEL_TASK, _finite_result, family='FINITE_EXACT_MATH',
                description='Finite mathematical kernel and scoped knowledge reuse',
                proof_schema=FINITE_KERNEL_CERT, checker=finite_kernel_replay, mode='engine',
                implementation_sources=(finite_kernel_operate, finite_kernel_knowledge_operate))
    catalog.add(REFINEMENT_TASK, _refinement_result, family='MATHEMATICAL_REFINEMENT',
                description='Native refinement uses Math Engine proof checker',
                proof_schema=REFINEMENT_CERT, checker=_refinement_replay, mode='engine',
                checker_mode='engine',
                implementation_sources=(refinement_operate, refinement_replay))

    # State and source operations have native validation but do not advertise a
    # dedicated mathematical proof schema. Do not promote their output to PROVEN.
    knowledge = (
        (GEOMETRY_KNOWLEDGE_TASK, geometry_knowledge_operate),
        (FINITE_KERNEL_KNOWLEDGE_TASK, finite_kernel_knowledge_operate),
    )
    for task_schema, operation in knowledge:
        catalog.add(task_schema, _knowledge_result(operation),
                    family='MATH_ENGINE_METHOD_KNOWLEDGE', mode='engine',
                    description='Existing scoped method ledger transaction; not a proof',
                    authority='NATIVE_LEARNING_STORE_SCOPE',
                    assumptions=('MATH_ENGINE_LEARNING_DB_ONLY',))

    catalog.add(REFINEMENT_LEDGER_TASK, _refinement_ledger_result,
                family='MATH_ENGINE_METHOD_KNOWLEDGE', mode='engine',
                description='Existing refinement ledger with verified receipts',
                implementation_sources=(refinement_ledger_operate,))
    catalog.add(E32_TASK, _audit_result, family='SOURCE_AUDIT', mode='engine',
                description='Scoped native source and soundness audit',
                implementation_sources=(e32_run,))
    catalog.add(E31_CLIENT, _e31_client_result, family='CLIENT_ADAPTER', mode='engine',
                description='Native portable cross-family client request',
                implementation_sources=(e31_handle,))
    catalog.add(E09_CLIENT, _e09_client_result, family='CLIENT_ADAPTER', mode='engine',
                description='Native portable evidence client request',
                implementation_sources=(e09_handle,))
    catalog.add(PED_TASK, _pedagogy_result, family='PEDAGOGICAL_AUDIT', mode='engine',
                description='Native source pedagogy analysis',
                implementation_sources=(pedagogy_analyze,))
    catalog.add(MSC_TASK, _msc_result, family='SOURCE_CATALOG', mode='engine',
                description='Existing MSC source catalog operation',
                implementation_sources=(msc_run,))
    catalog.add(E08_TASK, _e08_result, family='SOURCE_CATALOG', mode='engine',
                description='Native source evidence operation',
                implementation_sources=(e08_run,))
    catalog.add(E06_TASK, _e06_result, family='MATHEMATICAL_METHOD_DISCOVERY',
                description='Native bounded reusable-method discovery',
                proof_schema=E06_CERT, checker=e06_replay, mode='engine',
                implementation_sources=(e06_run,))
    catalog.add(research_goal.TASK, _research_result,
                family='MATHEMATICAL_GOAL_SYNTHESIS',
                description='Proof-producing exact, first-order and bounded exact integer arithmetic goals',
                proof_schema=research_goal.CERT, checker=_research_replay,
                mode='engine', checker_mode='engine',
                assumptions=(research_goal.SCOPE, research_goal.theorem_discovery.SCOPE,
                             research_goal.INTEGER_SCOPE, research_goal.EXTENDED_INTEGER_SCOPE,
                             research_goal.POLYNOMIAL_INTEGER_SCOPE),
                implementation_sources=(research_goal.operate, research_goal.replay,
                                        research_goal.theorem_discovery.search, research_goal.theorem_discovery.check,
                                        research_goal.linear_constraints.search, research_goal.linear_constraints.check,
                                        research_goal.polynomial_sign.factor_witness, research_goal.polynomial_sign.check,
                                        integer_research.solve, integer_research.check,
                                        integer_research.polynomial_cover_search,
                                        integer_research.polynomial_cover_check,
                                        integer_research.residue_branch_check,
                                        integer_research.residue_atlas_check,
                                        NativeResources.logic_syntax,
                                        geometry_operate, geometry_replay, e06_run, e06_replay))

    # Existing G3 mixed logic/calculation goal planner and G2 composite proof
    # replay. The G2 certificate is part of G3; it is not its own task schema.
    catalog.add(UNIFIED_TASK_SCHEMA, _unified_result, family='UNIFIED_MATH_LOGIC',
                description='Original bounded mixed-domain G3 planner',
                proof_schema=COMPOSITE_PROOF_SCHEMA, checker=_composite_replay,
                mode='engine', checker_mode='engine',
                assumptions=('G3_BOUNDED_NATIVE_SUPPORTED_FRAGMENT',),
                implementation_sources=(execute, replay_dag))
    from .modern_capabilities import register_modern_capabilities
    register_modern_capabilities(catalog)
    return catalog.freeze()


def _knowledge_result(operate):
    def call(engine, task, learn):
        return operate(task, engine._store.db, allow_writes=learn)
    call._native_sources = (operate,)
    return call


def _geometry_result(engine, task, learn):
    result = geometry_operate(task)
    if result.get('disposition') == 'CERTIFIED_VARIATIONAL_GEOMETRY':
        saved = geometry_knowledge_operate({'schema': GEOMETRY_KNOWLEDGE_TASK,
             'action': 'lookup', 'kind': result['kind']},
            engine._store.db, allow_writes=False)
        if saved.get('disposition') == 'CERTIFIED_GEOMETRY_METHOD_RETRIEVED':
            result['knowledge_reuse'] = saved
    return result


def _finite_result(engine, task, learn):
    result = finite_kernel_operate(task)
    if result.get('disposition') == 'CERTIFIED_FINITE_KERNEL':
        saved = finite_kernel_knowledge_operate({'schema': FINITE_KERNEL_KNOWLEDGE_TASK,
             'action': 'lookup', 'kind': result['kind']},
            engine._store.db, allow_writes=False)
        if saved.get('disposition') == 'CERTIFIED_SCOPED_KERNEL_METHOD_RETRIEVED':
            result['knowledge_reuse'] = saved
    return result


def _refinement_result(engine, task, learn):
    return refinement_operate(task, engine.verify)


def _refinement_replay(engine, cert):
    return refinement_replay(cert, engine.verify)


def _refinement_ledger_result(engine, task, learn):
    return refinement_ledger_operate(task, engine._store.db, engine.verify,
                                     allow_writes=learn)


def _audit_result(engine, task, learn):
    return e32_run(task, engine, ROOT)


def _e31_client_result(engine, task, learn):
    return e31_handle(task, engine)


def _e09_client_result(engine, task, learn):
    return e09_handle(task, engine, ROOT)


def _pedagogy_result(engine, task, learn):
    return pedagogy_analyze(task, engine, ROOT)


def _msc_result(engine, task, learn):
    if not learn and task.get('action') not in ('status', 'lookup'):
        raise ValueError('MSC_READ_ONLY_REQUEST')
    return msc_run(task, engine._msc_store)


def _e08_result(engine, task, learn):
    if not learn and task.get('action') not in ('current', 'verify'):
        raise ValueError('E08_READ_ONLY_REQUEST')
    return e08_run(task, engine._e08_store)


def _e06_result(engine, task, learn):
    return e06_run(task, engine._e06_store, learn=learn)


def _unified_result(engine, task, learn):
    return execute(task, engine._kernels, engine._store, learn=learn)


def _composite_replay(engine, cert):
    return replay_dag(cert, engine._kernels)


def _research_result(engine, task, learn):
    outcome = research_goal.operate(task, logic=engine._kernels.logic_syntax)
    # The common native journal already provides a CAS, scoped N/R/H-shaped
    # receipt, independent replay, deduplication and cold-restart readback.
    # Previously this goal family ignored `learn`: correct new mathematical
    # theorems were lost after solve. Admit *only* checked claims; an unresolved
    # search frontier is not new knowledge. The proof result never depends on
    # successful journal publication.
    if (learn and outcome.get('disposition') == 'CERTIFIED_RESEARCH_GOAL' and
            outcome.get('result',{}).get('status') in ('PROVED','REFUTED')):
        certificate = outcome['certificate']
        scope = 'MATH_ENGINE_RESEARCH:' + certificate['scope']
        try:
            receipt = engine.solve_with_epistemic_receipt(
                task,scope=scope,version=1,layer='MATHEMATICAL')
            if receipt.get('evidence_status') != 'NATIVE_CERTIFIED_SCOPED':
                raise ValueError('RESEARCH_LEARNING_CERTIFICATE_NOT_CHECKED')
            admission = engine.learn_shared_native(
                receipt,expected_revision=engine.shared_knowledge_revision(),
                submission_id='research:'+receipt['fingerprint'])
            readback = engine.shared_knowledge_read(
                'math','result:'+receipt['fingerprint'],scope)
            if (readback is None or readback['record_id'] != admission['record_id']):
                raise ValueError('RESEARCH_LEARNING_INVERSE_READBACK_FAILED')
            outcome['learning'] = {'disposition':admission['disposition'],
                                   'revision':admission['revision'],
                                   'idempotent_replay':admission['idempotent_replay'],
                                   'record_id':admission['record_id'],
                                   'address':'result:'+receipt['fingerprint'],
                                   'scope':scope}
        except (ValueError, RuntimeError, KeyError) as error:
            # Mathematics retains its separate certificate even if the
            # publication path fails; never print an unverified admission.
            outcome['learning']={'disposition':'PENDING',
                                 'reason':str(error)[:160]}
    return outcome


def _research_replay(engine, certificate):
    return research_goal.replay(certificate, logic=engine._kernels.logic_syntax)


NATIVE_CAPABILITIES = _build_native_capabilities()
