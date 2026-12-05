"""Versioned, read-only MCP stdio bridge for the compact native Math Engine.

Use one manually initiated foreground session; no G9 parent archives, child
process pools, global wall-time clamp, external calls or automatic learning.
"""
from contextlib import ExitStack
import hashlib
import json
import sys

from math_engine import offline_only
from math_cipher.native_brain import MathEngine
from math_cipher.research_goal import TASK
from math_public_contract import API_VERSION, contract, content, invalid, untrusted
from math_goal_ir import compile_goal
from math_arithmetic_semantics import replay_semantics, SEMANTIC_CERT
from math_arithmetic_proof import CERT as ARITHMETIC_PROOF_CERT, verify as replay_arithmetic_proof
from math_arithmetic_refutation import CERT as ARITHMETIC_REFUTATION_CERT, verify as replay_arithmetic_refutation
from math_rational_qe import solve as solve_rational_qe
from math_rational_qe_checker import CERT as RATIONAL_QE_CERT, verify as replay_rational_qe
from math_presburger_qe import solve as solve_presburger_qe
from math_presburger_qe_checker import CERT as PRESBURGER_QE_CERT, verify as replay_presburger_qe
from math_quantified_witness import REQUEST as QA03_REQUEST, solve as construct_quantified_witness
from math_quantified_witness_checker import CERT as QA03_CERT, verify as replay_quantified_witness
from math_arithmetic_theorem_graph import (REQUEST as QA04A_REQUEST, CERT as QA04A_CERT,
                                           prove as apply_arithmetic_theorem,
                                           verify as replay_arithmetic_application)
from math_nonlinear_quantified_bridge import (REQUEST as QA04B_REQUEST, CERT as QA04B_CERT,
                                               prove as bridge_nonlinear_theorem,
                                               verify as replay_nonlinear_bridge)
from math_nonlinear_affine_transport import (
    REQUEST as QA04B_AFFINE_REQUEST, CERT as QA04B_AFFINE_CERT,
    prove as transport_nonlinear_theorem,
    verify as replay_nonlinear_transport)
from math_cross_theory_conjunction import (
    REQUEST as QA04B_CONJ_REQUEST, CERT as QA04B_CONJ_CERT,
    prove as compose_arithmetic_theorems,
    verify as replay_arithmetic_conjunction)
from math_arithmetic_sequent import (REQUEST as QA04B_SEQ_REQUEST, CERT as QA04B_SEQ_CERT,
                                      prove as compose_arithmetic_sequent,
                                      verify as replay_arithmetic_sequent)
from math_arithmetic_goal_reduction import (
    REQUEST as QA04B_REDUCE_REQUEST, CERT as QA04B_REDUCE_CERT,
    reduce as reduce_arithmetic_obligations,
    verify as replay_arithmetic_reduction)
from math_quantified_instance import (
    REQUEST as QA04B_INST_REQUEST, INFER as QA04B_INST_INFER,
    prove as prove_quantified_instance,
    infer as infer_quantified_instance)
from math_quantified_instance_checker import (
    CERT as QA04B_INST_CERT, verify as replay_quantified_instance)
from math_quantified_instance_frontier import (
    STEP as QA06_INST_STEP, INSPECT as QA06_INST_INSPECT,
    step as step_quantified_instance,
    inspect as inspect_quantified_instance)
from math_quantified_induction import (
    REQUEST as QA04B_INDUCTION_REQUEST, CERT as QA04B_INDUCTION_CERT,
    prove as prove_stride_induction, verify as replay_stride_induction)
from math_constructive_induction import (
    REQUEST as QA03_CI_REQUEST, prove as prove_constructive_induction,
    evaluate as evaluate_constructive_induction)
from math_constructive_induction_checker import (
    CERT as QA03_CI_CERT, verify as replay_constructive_induction)
from math_constructive_induction_frontier import (
    STEP as QA06_CI_STEP, INSPECT as QA06_CI_INSPECT,
    step as step_constructive_induction_frontier,
    inspect as inspect_constructive_induction_frontier)
QA03_CI_EVALUATE = 'MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_EVALUATE_V1'
from math_arithmetic_reasoning_graph import (
    REQUEST as QA04B_GRAPH_REQUEST, CERT as QA04B_GRAPH_CERT,
    prove as prove_reasoning_graph, verify as replay_reasoning_graph)
from math_inductive_research_frontier import (
    STEP as QA06_INDUCTIVE_STEP, INSPECT as QA06_INDUCTIVE_INSPECT,
    step as step_inductive_frontier, inspect as inspect_inductive_frontier)
from math_quantified_research_frontier import (STEP as QA06_STEP,
                                               INSPECT as QA06_INSPECT,
                                               step as step_qa_arithmetic,
                                               inspect as inspect_qa_arithmetic)
from math_memory_guard import require_ram
from math_theorem_graph import retrieve as retrieve_theorems
from math_proof_dag import (REQUEST as COMPOSED_REQUEST,
                            CERTIFICATE as COMPOSED_CERTIFICATE,
                            solve as compose_proof, verify as verify_composed_proof)
from math_transformations import (REQUEST as TRANSFORMATION_REQUEST,
                                  CERTIFICATE as TRANSFORMATION_CERTIFICATE,
                                  solve as transform_proof, verify as verify_transform_proof)
from math_method_synthesis import (REQUEST as SYNTHESIS_REQUEST,
                                   CERTIFICATE as SYNTHESIS_CERTIFICATE,
                                   solve as synthesize_method, verify as verify_synthesized_method)
from math_method_learning import (USE_REQUEST as LEARNED_METHOD_REQUEST,
                                  USE_CERT as LEARNED_METHOD_CERT,
                                  use as use_learned_method, verify_use as verify_learned_method)
from math_lean_bridge import (REQUEST as LEAN_REQUEST, RECEIPT as LEAN_RECEIPT,
                              export as lean_export, verify_receipt as lean_check)
from math_research_workspace import (REQUEST as F09_REQUEST, INSPECT as F09_INSPECT,
                                     step as f09_step, audit as f09_audit)
from math_generalization_audit import (REQUEST as F10_REQUEST, RECEIPT as F10_RECEIPT,
                                       inspect as f10_inspect, verify as f10_verify)
from math_structure_maps import (REQUEST as STRUCTURE_REQUEST,
                                 CERTIFICATE as STRUCTURE_CERTIFICATE,
                                 solve as discover_structure,
                                 verify as verify_structure)

TOOLS = [
    {"name": "math_goal",
     "description": ("Solve/resume a native typed relation goal, compile/solve a quantified "
                     "MATH_ENGINE_GOAL_IR_V1 statement, or independently compose/replay a "
                     "MATH_ENGINE_COMPOSED_PROOF_REQUEST_V1 cross-domain DAG or "
                     "MATH_ENGINE_TRANSFORMATION_REQUEST_V1 checked rewrite, invariant, "
                     "affine sign pullback, and natural descent DAG; or "
                     "MATH_ENGINE_METHOD_SYNTHESIS_REQUEST_V1 failure-derived, "
                     "independently replayed exact polynomial method discovery, or "
                     "MATH_ENGINE_F06_LEARNED_METHOD_REQUEST_V1 journal-pinned retrieval, or "
                     "MATH_ENGINE_LEAN4_EXPORT_REQUEST_V1 source-pinned formal export, or "
                     "MATH_ENGINE_F09_RESEARCH_STEP_REQUEST_V1 explicitly budgeted and resumable "
                     "native research checkpoints plus read-only F09 inspection, or "
                     "MATH_ENGINE_STRUCTURE_MAP_REQUEST_V1 exact affine polynomial "
                     "equivalence discovery, symmetry, native sign transport and "
                     "noninjective modular ring quotient; or "
                     "MATH_ENGINE_F10_SINGLE_CASE_REQUEST_V1 one-case independent "
                     "adversarial generalization proof-audit (no automatic exam runner); "
                     "or MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1 independently replayed "
                     "integer/natural Presburger elimination (declared affine fragment), "
                     "or MATH_ENGINE_QA02B_LINEAR_RATIONAL_REQUEST_V1 independently replayed "
                     "Q-linear quantifier elimination over exact rational arithmetic, or "
                     "MATH_ENGINE_QA03_CONSTRUCTIVE_WITNESS_REQUEST_V1 independently checked "
                     "piecewise typed Skolem construction and whole-domain coverage; or "
                     "MATH_ENGINE_QA04A_REGISTERED_ARITHMETIC_APPLICABILITY_REQUEST_V1 "
                     "source-pinned checked arithmetic theorem applicability; or "
                     "MATH_ENGINE_QA04B_NONLINEAR_MODULAR_BRIDGE_REQUEST_V1 registered "
                     "nonlinear natural-number modular proof composition; or "
                     "MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_REQUEST_V1 exact AND_ELIM/"
                     "MODUS_PONENS checked proof composition; or "
                     "MATH_ENGINE_QA04B_GOAL_REDUCTION_REQUEST_V1 finite-certified-basis "
                     "backward obligation reduction with independently checked proof DAG; or "
                     "MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_REQUEST_V1 exact typed "
                     "universal instantiation, or MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_INFER_V1 "
                     "binder-sensitive discovery of source theorem instances; or "
                     "MATH_ENGINE_QA04B_STRIDE_INDUCTION_REQUEST_V1 universal natural "
                     "stride induction with explicit base and step proofs; or "
                     "MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_REQUEST_V1 exact "
                     "residue-base witnesses and universally checked executable updates; or "
                     "MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_EVALUATE_V1 calculate "
                     "one explicitly requested witness after full proof replay; or "
                     "MATH_ENGINE_QA06_CONSTRUCTIVE_INDUCTION_STEP_V1 and INSPECT_V1 "
                     "manually resumed witness-provenance checkpoints; or "
                     "MATH_ENGINE_QA04B_REASONING_GRAPH_REQUEST_V1 mixed-theory "
                     "AND/MP/OR case inference with induction leaves; or "
                     "MATH_ENGINE_QA06_INDUCTIVE_REASONING_STEP_V1 and "
                     "MATH_ENGINE_QA06_INDUCTIVE_REASONING_INSPECT_V1 explicit "
                     "manually resumed exact-goal inductive frontiers; or "
                     "MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_STEP_V1 and "
                     "MATH_ENGINE_QA06_QUANTIFIED_INSTANCE_INSPECT_V1 explicit "
                     "goal-pinned, manually resumed quantified proof frontiers; or "
                     "MATH_ENGINE_QA06_FOREGROUND_ARITHMETIC_STEP_V1 and "
                     "MATH_ENGINE_QA06_ARITHMETIC_CHECKPOINT_INSPECT_V1 manual "
                     "goal-pinned arithmetic proof frontiers. "
                     "Arithmetic IR receives separate typed semantic and exact "
                     "expanded-roundtrip replay; this is NOT an arithmetic proof. "
                     "Arithmetic IR without a sound native "
                     "backend returns open obligations, never a manufactured proof. "
                     "Explicit positive work budget and "
                     "a source-derived resumable frontier; finite negative method results do not "
                     "refute universal statements. Returned proof scope is exact."),
     "inputSchema": {"type": "object", "additionalProperties": False,
                     "oneOf": [{"required": ["goal"]}, {"required": ["goal_ir"]},
                               {"required": ["proof_dag"]}],
                     "properties": {"goal": {"type": "object", "required": ["relation"],
                                             "properties": {"relation": {"type": "string"}}},
                                    "goal_ir": {"type": "object", "required": ["schema", "statement"]},
                                    "proof_dag": {"type": "object", "required": ["schema"],
                                                  "oneOf": [
                                                      {"required": ["schema","source"]},
                                                      {"required": ["schema","case_id","claimed_request","requested_scope","certificate"]},
                                                      {"required": ["schema","goal","checkpoint"]},
                                                      {"required": ["schema","goal","allocated_budget","note"]},
                                                      {"required": ["schema","goal","budget"]},
                                                      {"required": ["schema","nodes","root","budget"]},
                                                      {"required": ["schema","polynomial","step","modulus","budget"]},
                                                      {"required": ["schema","target","start","stride","bases","updates"]},
                                                      {"required": ["schema","certificate","input"]},
                                                      {"required": ["schema","goal","allocation","note"]},
                                                      {"required": ["schema","task"]},
                                                      {"required": ["schema","kind","source","budget"]},
                                                      {"required": ["schema","native_certificate","mode","timeout_seconds"]}],
                                                  "description": "ME-F04..F08 checked native proofs, structure discovery or deferred Lean export; each schema separately validated."},
                                    "compile_only": {"type": "boolean"},
                                    "theorem_lookup": {"type": "boolean", "description": "Replay source-pinned typed theorem applicability and all premise dependencies; no implicit theorem admission."},
                                    "budget": {"type": "integer", "minimum": 1},
                                    "resume": {"type": "object"}}}},
    {"name": "math_check", "description": "Separately replay native and ME-F04/F05/F06 proof certificates, or ME-F07 Lean export receipts, or F10 one-case examination receipts; QA01 semantic source/compiled pairs are independently replayed with NO theorem authority; QA02a Presburger and QA02b rational elimination traces and QA05a typed arithmetic proof trees are checked step by step and never inferred from solver flags; F09 integrity-only checkpoint inspection is under math_goal, not math_check; distinguish source export from actual Lean kernel acceptance; reject stale and forged bindings.",
     "inputSchema": {"type": "object", "required": ["certificate"], "additionalProperties": False,
                     "properties": {"certificate": {"type": "object"},
                                    "execute_kernel": {"type":"boolean"},
                                    "timeout_seconds": {"type":"integer","minimum":1,"maximum":120}}}},
    {"name": "math_capabilities", "description": "Discover registered native task schemas and source/checker scopes.",
     "inputSchema": {"type": "object", "additionalProperties": False,
                     "properties": {"schema": {"type": "string"}}}},
    {"name": "math_solve_native", "description": "Run a registered typed native task without admitting knowledge.",
     "inputSchema": {"type": "object", "required": ["task"], "additionalProperties": False,
                     "properties": {"task": {"type": "object"}}}},
]


def strict_loads(raw):
    require_ram()
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('DUPLICATE_JSON_KEY')
            result[key] = value
        return result
    def finite(value):
        raise ValueError('NONFINITE_JSON_NUMBER')
    return json.loads(raw, object_pairs_hook=unique, parse_constant=finite)


def call_tool(params, acquire):
    if type(params) is not dict or type(params.get('arguments')) is not dict:
        raise ValueError('TOOL_ARGUMENTS_REQUIRED')
    name, args = params.get('name'), params['arguments']
    if name not in {tool['name'] for tool in TOOLS}:
        raise ValueError('UNKNOWN_TOOL')
    engine = acquire()
    try:
        with offline_only():
            if name == 'math_goal' and set(args) == {'proof_dag'}:
                if type(args['proof_dag']) is not dict:
                    raise ValueError('PROOF_DAG_OBJECT_REQUIRED')
                if args['proof_dag'].get('schema') == QA06_STEP:
                    output=step_qa_arithmetic(args['proof_dag'],engine)
                elif args['proof_dag'].get('schema') == QA06_INSPECT:
                    item=args['proof_dag']
                    if set(item)!={'schema','goal','checkpoint'}:
                        raise ValueError('QA06_INSPECT_REQUEST_FIELDS')
                    output=inspect_qa_arithmetic(item['goal'],item['checkpoint'],engine)
                elif args['proof_dag'].get('schema') == QA06_INST_STEP:
                    output=step_quantified_instance(args['proof_dag'],engine)
                elif args['proof_dag'].get('schema') == QA06_INST_INSPECT:
                    item=args['proof_dag']
                    if set(item)!={'schema','goal','checkpoint'}:
                        raise ValueError('QA06_QUANTIFIED_INSPECT_REQUEST_FIELDS')
                    output=inspect_quantified_instance(item['goal'],item['checkpoint'],engine)
                elif args['proof_dag'].get('schema') == QA06_INDUCTIVE_STEP:
                    output=step_inductive_frontier(args['proof_dag'],engine)
                elif args['proof_dag'].get('schema') == QA06_INDUCTIVE_INSPECT:
                    item=args['proof_dag']
                    if set(item)!={'schema','goal','checkpoint'}:
                        raise ValueError('QA06_INDUCTIVE_INSPECT_REQUEST_FIELDS')
                    output=inspect_inductive_frontier(item['goal'],item['checkpoint'],engine)
                elif args['proof_dag'].get('schema') == QA04B_INDUCTION_REQUEST:
                    output=prove_stride_induction(args['proof_dag'],engine)
                elif args['proof_dag'].get('schema') == QA03_CI_REQUEST:
                    output=prove_constructive_induction(args['proof_dag'],engine)
                elif args['proof_dag'].get('schema') == QA03_CI_EVALUATE:
                    item=args['proof_dag']
                    if set(item)!={'schema','certificate','input'}:
                        raise ValueError('CI_EVALUATE_REQUEST_FIELDS')
                    output=evaluate_constructive_induction(item['certificate'],item['input'],engine)
                elif args['proof_dag'].get('schema') == QA06_CI_STEP:
                    output=step_constructive_induction_frontier(args['proof_dag'],engine)
                elif args['proof_dag'].get('schema') == QA06_CI_INSPECT:
                    item=args['proof_dag']
                    if set(item)!={'schema','goal','checkpoint'}:
                        raise ValueError('CI_FRONTIER_INSPECT_REQUEST_FIELDS')
                    output=inspect_constructive_induction_frontier(item['goal'],item['checkpoint'],engine)
                elif args['proof_dag'].get('schema') == QA04B_GRAPH_REQUEST:
                    output=prove_reasoning_graph(args['proof_dag'],engine)
                elif args['proof_dag'].get('schema') == QA04B_REQUEST:
                    try:
                        output=bridge_nonlinear_theorem(args['proof_dag'],engine)
                    except (MemoryError,RecursionError):
                        output={'schema':'MATH_ENGINE_QA04B_NONLINEAR_MODULAR_BRIDGE_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT',
                                'proof_authority':{'replay_accepted':False}}
                elif args['proof_dag'].get('schema') == QA04B_AFFINE_REQUEST:
                    try:
                        output=transport_nonlinear_theorem(args['proof_dag'],engine)
                    except (MemoryError,RecursionError):
                        output={'schema':'MATH_ENGINE_QA04B_AFFINE_TRANSPORT_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT',
                                'proof_authority':{'replay_accepted':False}}
                elif args['proof_dag'].get('schema') == QA04B_SEQ_REQUEST:
                    try:
                        output=compose_arithmetic_sequent(args['proof_dag'],engine)
                    except (MemoryError,RecursionError):
                        output={'schema':'MATH_ENGINE_QA04B_ARITHMETIC_SEQUENT_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT'}
                elif args['proof_dag'].get('schema') == QA04B_REDUCE_REQUEST:
                    try:
                        output=reduce_arithmetic_obligations(args['proof_dag'],engine)
                    except (MemoryError,RecursionError):
                        output={'schema':'MATH_ENGINE_QA04B_GOAL_REDUCTION_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT'}
                elif args['proof_dag'].get('schema') in (QA04B_INST_REQUEST, QA04B_INST_INFER):
                    try:
                        item=args['proof_dag']
                        output=(prove_quantified_instance(item,engine)
                                if item['schema']==QA04B_INST_REQUEST else
                                infer_quantified_instance(item,engine))
                    except (MemoryError,RecursionError):
                        output={'schema':'MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT'}
                elif args['proof_dag'].get('schema') == QA04B_CONJ_REQUEST:
                    try:
                        output=compose_arithmetic_theorems(args['proof_dag'],engine)
                    except (MemoryError,RecursionError):
                        output={'schema':'MATH_ENGINE_QA04B_CROSS_THEORY_CONJUNCTION_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT',
                                'proof_authority':{'replay_accepted':False}}
                elif args['proof_dag'].get('schema') == QA04A_REQUEST:
                    try:
                        output=apply_arithmetic_theorem(args['proof_dag'])
                    except (MemoryError,RecursionError):
                        output={'schema':'MATH_ENGINE_QA04A_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT',
                                'proof_authority':{'replay_accepted':False}}
                elif args['proof_dag'].get('schema') == QA03_REQUEST:
                    try:
                        output=construct_quantified_witness(args['proof_dag'])
                    except (MemoryError,RecursionError) as error:
                        output={'schema':'MATH_ENGINE_QA03_CONSTRUCTIVE_WITNESS_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'ACTUAL_MEMORY_OR_RECURSION_LIMIT',
                                'proof_authority':{'replay_accepted':False}}
                elif args['proof_dag'].get('schema') == 'MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1':
                    item=args['proof_dag']
                    if set(item) != {'schema','source'}:
                        raise ValueError('QA02A_REQUEST_FIELDS')
                    try:
                        certificate=solve_presburger_qe(item['source'])
                        replay=replay_presburger_qe(certificate)
                    except (MemoryError, RecursionError) as error:
                        output={'schema':'MATH_ENGINE_QA02A_RESULT_V1',
                                'mathematical_disposition':'RESOURCE_DEFERRED',
                                'reason':'QA02A_ACTUAL_RUNTIME_MEMORY_OR_STACK_EXHAUSTED',
                                'proof_authority':{'replay_accepted':False}}
                    except ValueError as error:
                        if 'RESOURCE_DEFERRED' in str(error):
                            output={'schema':'MATH_ENGINE_QA02A_RESULT_V1',
                                    'mathematical_disposition':'RESOURCE_DEFERRED',
                                    'reason':str(error),
                                    'proof_authority':{'replay_accepted':False}}
                        elif any(str(error).startswith(label) for label in (
                            'QA02A_NON_INTEGER_SORT','QA02A_NONINTEGER_CAST',
                            'QA02A_NONINTEGER_BINDER','QA02A_NONLINEAR_TERM_OPEN',
                            'QA02A_NONLINEAR_PRODUCT_NOT_ADMITTED',
                            'QA02A_VARIABLE_DIVISOR_OUTSIDE_PRESBURGER',
                            'QA02A_OUTSIDE_PRESBURGER_TERM',
                            'QA02A_OUTSIDE_PRESBURGER_FORMULA',
                            'QA02A_FORMULA_OUTSIDE_CERTIFIED_FRAGMENT',
                            'QA02A_REMAINDER_MAY_BE_ZERO_IN_POSITIVE_SORT',
                            'QA02A_POSITIVE_INTEGER_REMAINDER_SORT_INCOHERENT')):
                            output={'schema':'MATH_ENGINE_QA02A_RESULT_V1',
                                    'mathematical_disposition':'UNRESOLVED',
                                    'reason':'OUTSIDE_DECLARED_COMPLETE_PRESBURGER_FRAGMENT',
                                    'open_mathematical_obligation':str(error),
                                    'proof_authority':{'replay_accepted':False}}
                        else:raise
                    else:
                        output={'schema':'MATH_ENGINE_QA02A_RESULT_V1',
                                'mathematical_disposition':replay['mathematical_disposition'],
                                'certificate':certificate,'replay':replay,
                                'proof_authority':{'replay_accepted':True,
                                                   'theorem_proved':replay['mathematical_disposition']=='PROVED',
                                                   'refutation_proved':replay['mathematical_disposition']=='REFUTED',
                                                   'scope':replay['semantic_scope']}}
                elif args['proof_dag'].get('schema') == 'MATH_ENGINE_QA02B_LINEAR_RATIONAL_REQUEST_V1':
                    item=args['proof_dag']
                    if set(item) != {'schema','source'}:
                        raise ValueError('QA02B_REQUEST_FIELDS')
                    try:
                        certificate=solve_rational_qe(item['source'])
                    except (ValueError, MemoryError, RecursionError) as err:
                        if isinstance(err, (MemoryError, RecursionError)) or str(err).startswith('QA02B_RESOURCE_DEFERRED'):
                            output={'schema':'MATH_ENGINE_QA02B_QE_RESULT_V1',
                                    'mathematical_disposition':'RESOURCE_DEFERRED',
                                    'reason':('QA02B_RESOURCE_DEFERRED_RUNTIME_MEMORY_OR_STACK'
                                              if isinstance(err, (MemoryError, RecursionError)) else str(err)),
                                    'proof_authority':{'replay_accepted':False}}
                        else:
                            raise
                    else:
                        try:
                            replay=replay_rational_qe(certificate)
                        except (ValueError, MemoryError, RecursionError) as err:
                            if not (isinstance(err, (MemoryError, RecursionError)) or
                                    str(err).startswith('QA02B_RESOURCE_DEFERRED')):
                                raise
                            output={'schema':'MATH_ENGINE_QA02B_QE_RESULT_V1',
                                    'mathematical_disposition':'RESOURCE_DEFERRED',
                                    'reason':('QA02B_RESOURCE_DEFERRED_RUNTIME_MEMORY_OR_STACK'
                                              if isinstance(err, (MemoryError, RecursionError)) else str(err)),
                                    'proof_authority':{'replay_accepted':False}}
                        else:
                            output={'schema':'MATH_ENGINE_QA02B_QE_RESULT_V1',
                                    'mathematical_disposition':replay['mathematical_disposition'],
                                    'certificate':certificate,'replay':replay,
                                    'proof_authority':{'replay_accepted':True,
                                                       'theorem_proved':replay['mathematical_disposition']=='PROVED',
                                                       'refutation_proved':replay['mathematical_disposition']=='REFUTED',
                                                       'scope':replay['semantic_scope']}}
                elif args['proof_dag'].get('schema') == COMPOSED_REQUEST:
                    output = compose_proof(engine, args['proof_dag'])
                elif args['proof_dag'].get('schema') == TRANSFORMATION_REQUEST:
                    output = transform_proof(engine, args['proof_dag'])
                elif args['proof_dag'].get('schema') == SYNTHESIS_REQUEST:
                    output = synthesize_method(engine, args['proof_dag'])
                elif args['proof_dag'].get('schema') == LEARNED_METHOD_REQUEST:
                    output = use_learned_method(engine, args['proof_dag'])
                elif args['proof_dag'].get('schema') == LEAN_REQUEST:
                    output = lean_export(engine, args['proof_dag'])
                elif args['proof_dag'].get('schema') == F09_REQUEST:
                    output = f09_step(engine, args['proof_dag'])
                elif args['proof_dag'].get('schema') == F09_INSPECT:
                    output = f09_audit(engine, args['proof_dag'])
                elif args['proof_dag'].get('schema') == STRUCTURE_REQUEST:
                    output = discover_structure(engine,args['proof_dag'])
                elif args['proof_dag'].get('schema') == F10_REQUEST:
                    output = f10_inspect(engine,args['proof_dag'])
                else:
                    raise ValueError('REGISTERED_PROOF_DAG_SCHEMA_REQUIRED')
                output['api_version'] = API_VERSION
                output['tool'] = name
            elif name == 'math_goal' and 'goal_ir' in args and (
                    {'goal_ir'} <= set(args) <= {'goal_ir','budget','resume','compile_only','theorem_lookup'}):
                if type(args['goal_ir']) is not dict:
                    raise ValueError('GOAL_IR_OBJECT_REQUIRED')
                if 'budget' in args and (type(args['budget']) is not int or args['budget'] < 1):
                    raise ValueError('POSITIVE_INTEGER_BUDGET_REQUIRED')
                if 'compile_only' in args and type(args['compile_only']) is not bool:
                    raise ValueError('COMPILE_ONLY_BOOLEAN_REQUIRED')
                if args.get('compile_only', False) and 'resume' in args:
                    raise ValueError('CANNOT_RESUME_COMPILE_ONLY')
                if 'theorem_lookup' in args and type(args['theorem_lookup']) is not bool:
                    raise ValueError('THEOREM_LOOKUP_BOOLEAN_REQUIRED')
                if args.get('theorem_lookup') and args.get('compile_only'):
                    raise ValueError('THEOREM_LOOKUP_NOT_COMPILE_ONLY')
                compiled = compile_goal(args['goal_ir'])
                semantic_replay = replay_semantics(args['goal_ir'], compiled)
                route = compiled['native_backend']['native_task']
                if route is None or args.get('compile_only', False):
                    if route is None and 'resume' in args:
                        raise ValueError('NO_NATIVE_FRONTIER_FOR_INTERPRETED_IR')
                    output = {
                        'schema':'MATH_ENGINE_GOAL_IR_RESULT_V1',
                        'api_version': API_VERSION, 'tool':name,
                        'claim_kind':'FORMAL_TYPED_GOAL_COMPILATION_ONLY',
                        'claim':args['goal_ir'], 'compiled_ir':compiled,
                        'mathematical_disposition':'UNRESOLVED',
                        'reason':('COMPILE_ONLY_NOT_PROOF' if route is not None else
                                  compiled['native_backend']['reason']),
                        'unresolved_obligations':compiled['proof_obligations']['nodes'],
                        'no_mathematical_conclusion':True,
                        'proof_authority':{'replay_accepted':False},
                    }
                    output['semantic_roundtrip'] = semantic_replay
                else:
                    task = {**route}
                    if 'budget' in args:
                        task['budget'] = args['budget']
                    if 'resume' in args:
                        task['resume'] = args['resume']
                    native = engine.solve(task, learn=False)
                    output = contract(engine, name, task, native, budget=args.get('budget', 64))
                    output['claim_kind'] = 'UNINTERPRETED_FIRST_ORDER_ENTAILMENT'
                    output['claim'] = args['goal_ir']
                    output['compiled_ir'] = compiled
                    output['claim_binding'] = {
                        'input_sha256':compiled['source_sha256'],
                        'expanded_sha256':compiled['expansion_sha256'],
                        'native_task_sha256':hashlib.sha256(
                            json.dumps(route, sort_keys=True, separators=(',', ':'),
                                       ensure_ascii=False, allow_nan=False).encode('utf-8')).hexdigest(),
                    }
                    output['semantic_roundtrip'] = semantic_replay
                    output['domain_and_quantifiers']['exact_binders'] = compiled['semantics']['bound_variables']
                    output['domain_and_quantifiers']['sort_interpretations'] = compiled['semantics']['sorts']
                    output['domain_and_quantifiers']['natural_language_compiled'] = False
                    output['disposition_scope'] = ('ONLY_THE_EXACT_EXPLICIT_ENTAILMENT_IN_CLASSICAL_NONEMPTY_'
                                                   'MANY_SORTED_UNINTERPRETED_FIRST_ORDER_LOGIC')
                    native_result = native.get('result') if type(native) is dict else None
                    if type(native_result) is dict:
                        output['proof_authority']['checked_conclusion_scope'] = native_result.get('scope')
                    output['proof_authority']['refutation_interpretation'] = (
                        'FINITE_COUNTERMODEL_OF_ENTAILMENT; NOT A UNIVERSAL NEGATION PROOF'
                        if output['mathematical_disposition'] == 'REFUTED' else None)
                    output['assumptions'] = compiled['semantics']['assumptions']
                    if output['mathematical_disposition'] in ('UNRESOLVED','RESOURCE_DEFERRED'):
                        output['unresolved_obligations'] = compiled['proof_obligations']['nodes']
                if args.get('theorem_lookup'):
                    output['theorem_graph'] = retrieve_theorems(
                        engine,compiled,budget=args.get('budget',64))
            elif name == 'math_goal' and {'goal'} <= set(args) <= {'goal', 'budget', 'resume'}:
                if type(args['goal']) is not dict or type(args['goal'].get('relation')) is not str:
                    raise ValueError('GOAL_RELATION_REQUIRED')
                if 'budget' in args and (type(args['budget']) is not int or args['budget'] < 1):
                    raise ValueError('POSITIVE_INTEGER_BUDGET_REQUIRED')
                task = {**args, 'schema': TASK}
                native = engine.solve(task, learn=False)
                output = contract(engine, name, task, native, budget=args.get('budget', 64))
            elif name == 'math_check' and {'certificate'} <= set(args) <= {'certificate','execute_kernel','timeout_seconds'}:
                if type(args['certificate']) is not dict:
                    raise ValueError('CERTIFICATE_OBJECT_REQUIRED')
                if args['certificate'].get('schema') == LEAN_RECEIPT:
                    require_execute=args.get('execute_kernel',False)
                    if type(require_execute) is not bool or type(args.get('timeout_seconds',60)) is not int:
                        raise ValueError('F07_CHECK_EXECUTION_FLAGS_INVALID')
                    replay = lean_check(engine, args['certificate'],execute=require_execute,
                                        timeout_seconds=args.get('timeout_seconds',60))
                    output = {'schema':'MATH_ENGINE_LEAN4_PUBLIC_REPLAY_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':('SOURCE_UNTRUSTED' if replay['disposition']=='FAIL_CLOSED'
                                      else replay['mathematical_disposition']),
                              'portable_verification_status':replay['disposition'],
                              'replay':replay,
                              'formalization_scope_relation':replay.get('formalization_scope_relation'),
                              'proof_authority':{'lean_kernel_accepted':replay.get('lean_kernel_accepted',False),
                                                 'native_replay_accepted':replay.get('native_proof_replayed',False),
                                                 'complete_native_theorem_lean_certified':
                                                   replay.get('complete_native_theorem_lean_certified',False)}}
                elif set(args) != {'certificate'}:
                    raise ValueError('MATH_CHECK_EXTRA_ARGS_ONLY_FOR_LEAN_RECEIPT')
                elif args['certificate'].get('schema') == SEMANTIC_CERT:
                    entry = args['certificate']
                    if set(entry) != {'schema','source','compiled'}:
                        raise ValueError('QA01_CERTIFICATE_FIELDS')
                    replay = replay_semantics(entry['source'],entry['compiled'])
                    output = {'schema':'MATH_ENGINE_QA01_PUBLIC_SEMANTIC_REPLAY_V1',
                              'api_version':API_VERSION,'tool':name,
                              'semantic_disposition':replay['disposition'],
                              'mathematical_disposition':'UNRESOLVED',
                              'replay':replay,
                              'proof_authority':{'replay_accepted':False,
                                                 'typed_semantics_checked':True,
                                                 'arithmetic_theorem_proved':False}}
                elif args['certificate'].get('schema') == QA04B_CERT:
                    replay=replay_nonlinear_bridge(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'registered_native_nonlinear_method_current':True,
                                'whole_natural_domain_covered':True}}
                elif args['certificate'].get('schema') == QA04B_AFFINE_CERT:
                    replay=replay_nonlinear_transport(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_AFFINE_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'source_nonlinear_proof_replayed':True,
                                'guarded_domain_inclusion_replayed':True,
                                'exact_affine_substitution':True}}
                elif args['certificate'].get('schema') == QA04B_SEQ_CERT:
                    replay=replay_arithmetic_sequent(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_SEQUENT_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'premises_replayed_under_current_source':True,
                                'exact_typed_rule':replay['trusted_rule']}}
                elif args['certificate'].get('schema') == QA04B_REDUCE_CERT:
                    replay=replay_arithmetic_reduction(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_REDUCTION_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'independent_inference_dag_replay':True,
                                'source_leaves_rechecked_at_current_authority':True}}
                elif args['certificate'].get('schema') == QA04B_INST_CERT:
                    replay=replay_quantified_instance(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_QUANTIFIED_INSTANCE_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'exact_typed_substitution_replayed':True,
                                'source_theorem_replayed_current':True}}
                elif args['certificate'].get('schema') == QA04B_INDUCTION_CERT:
                    replay=replay_stride_induction(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_INDUCTION_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'all_residue_bases_and_universal_step_replayed':True}}
                elif args['certificate'].get('schema') == QA03_CI_CERT:
                    replay=replay_constructive_induction(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA03_CONSTRUCTIVE_INDUCTION_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'verified_residue_base_witnesses':True,
                                'verified_total_witness_recurrence':True}}
                elif args['certificate'].get('schema') == QA04B_GRAPH_CERT:
                    replay=replay_reasoning_graph(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_GRAPH_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'all_leaves_and_cases_replayed':True}}
                elif args['certificate'].get('schema') == QA04B_CONJ_CERT:
                    replay=replay_arithmetic_conjunction(args['certificate'],engine)
                    output={'schema':'MATH_ENGINE_QA04B_CONJUNCTION_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'exact_compound_theorem':True,
                                'no_implicit_theory_promotion':True}}
                elif args['certificate'].get('schema') == QA04A_CERT:
                    replay=replay_arithmetic_application(args['certificate'])
                    output={'schema':'MATH_ENGINE_QA04A_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                               'source_pinned_arithmetic_theorem':True,
                                               'semantic_bridge_checked':True}}
                elif args['certificate'].get('schema') == QA03_CERT:
                    replay=replay_quantified_witness(args['certificate'])
                    output={'schema':'MATH_ENGINE_QA03_PUBLIC_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':'PROVED','replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                'typed_constructive_witness':True,
                                'whole_domain_case_coverage':True,
                                'scope':replay['proof_scope']}}
                elif args['certificate'].get('schema') == PRESBURGER_QE_CERT:
                    replay=replay_presburger_qe(args['certificate'])
                    output={'schema':'MATH_ENGINE_QA02A_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':replay['mathematical_disposition'],
                            'replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                               'independent_integer_elimination_replay':True,
                                               'theorem_proved':replay['mathematical_disposition']=='PROVED',
                                               'refutation_proved':replay['mathematical_disposition']=='REFUTED',
                                               'scope':replay['semantic_scope']}}
                elif args['certificate'].get('schema') == RATIONAL_QE_CERT:
                    replay=replay_rational_qe(args['certificate'])
                    output={'schema':'MATH_ENGINE_QA02B_PUBLIC_CHECK_RESULT_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':replay['mathematical_disposition'],
                            'replay':replay,
                            'proof_authority':{'replay_accepted':True,
                                               'bounded_closed_Q_linear_result_replayed':True,
                                               'theorem_proved':replay['mathematical_disposition']=='PROVED',
                                               'scope':replay['semantic_scope']}}
                elif args['certificate'].get('schema') == ARITHMETIC_REFUTATION_CERT:
                    replay = replay_arithmetic_refutation(args['certificate'])
                    output = {'schema':'MATH_ENGINE_QA05B_PUBLIC_REFUTATION_REPLAY_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':'REFUTED',
                              'replay':replay,
                              'proof_authority':{'replay_accepted':True,
                                                 'independent_interpreted_refutation':True,
                                                 'refutation_kind':replay['refutation_authority'],
                                                 'scope':replay['scope'],
                                                 'uninterpreted_finite_nonentailment':False,
                                                 'complete_quantifier_decision':False}}
                elif args['certificate'].get('schema') == ARITHMETIC_PROOF_CERT:
                    replay = replay_arithmetic_proof(args['certificate'])
                    output = {'schema':'MATH_ENGINE_QA05A_PUBLIC_PROOF_REPLAY_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':replay['mathematical_disposition'],
                              'replay':replay,
                              'proof_authority':{'replay_accepted':True,
                                                 'independent_arithmetic_rules_checked':True,
                                                 'scope':replay['scope'],
                                                 'complete_presburger_or_q_decision':False}}
                elif args['certificate'].get('schema') == F10_RECEIPT:
                    replay=f10_verify(engine,args['certificate'])
                    valid=replay['disposition']=='F10_SINGLE_CASE_REPLAYED'
                    output={'schema':'MATH_ENGINE_F10_PUBLIC_REPLAY_V1',
                            'api_version':API_VERSION,'tool':name,
                            'mathematical_disposition':(
                                replay['mathematical_disposition'] if valid else 'SOURCE_UNTRUSTED'),
                            'replay':replay,
                            'proof_authority':{'replay_accepted':valid,
                                               'single_case_not_general_F_graduation':True}}
                elif args['certificate'].get('schema') == COMPOSED_CERTIFICATE:
                    replay = verify_composed_proof(engine,args['certificate'])
                    output = {'schema':'MATH_ENGINE_COMPOSED_CHECK_RESULT_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':('VERIFIED_SCOPED' if
                              replay['disposition']=='CERTIFIED_COMPOSED_PROOF_REPLAYED' else 'SOURCE_UNTRUSTED'),
                              'replay':replay,
                              'proof_authority':{'replay_accepted':replay['disposition']=='CERTIFIED_COMPOSED_PROOF_REPLAYED'}}
                elif args['certificate'].get('schema') == TRANSFORMATION_CERTIFICATE:
                    replay = verify_transform_proof(engine,args['certificate'])
                    output = {'schema':'MATH_ENGINE_TRANSFORMATION_CHECK_RESULT_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':('VERIFIED_SCOPED' if
                              replay['disposition']=='CERTIFIED_TRANSFORMATION_REPLAYED' else 'SOURCE_UNTRUSTED'),
                              'replay':replay,
                              'proof_authority':{'replay_accepted':replay['disposition']=='CERTIFIED_TRANSFORMATION_REPLAYED'}}
                elif args['certificate'].get('schema') == STRUCTURE_CERTIFICATE:
                    replay = verify_structure(engine,args['certificate'])
                    valid = replay['disposition']=='CERTIFIED_STRUCTURE_MAP_REPLAYED'
                    output = {'schema':'MATH_ENGINE_STRUCTURE_MAP_CHECK_RESULT_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':('VERIFIED_SCOPED' if valid
                                                          else 'SOURCE_UNTRUSTED'),
                              'replay':replay,
                              'proof_authority':{'replay_accepted':valid}}
                elif args['certificate'].get('schema') == SYNTHESIS_CERTIFICATE:
                    replay = verify_synthesized_method(engine,args['certificate'])
                    output = {'schema':'MATH_ENGINE_METHOD_SYNTHESIS_CHECK_RESULT_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':('VERIFIED_SCOPED' if
                              replay['disposition']=='CERTIFIED_METHOD_SYNTHESIS_REPLAYED' else 'SOURCE_UNTRUSTED'),
                              'replay':replay,
                              'proof_authority':{'replay_accepted':replay['disposition']=='CERTIFIED_METHOD_SYNTHESIS_REPLAYED'}}
                elif args['certificate'].get('schema') == LEARNED_METHOD_CERT:
                    replay = verify_learned_method(engine,args['certificate'])
                    output = {'schema':'MATH_ENGINE_F06_LEARNED_CHECK_RESULT_V1',
                              'api_version':API_VERSION,'tool':name,
                              'mathematical_disposition':(
                                  'VERIFIED_SCOPED' if replay.get('method_eligible_now') else
                                  'VERIFIED_HISTORICAL_SCOPED' if replay.get('native_proof_replayed')
                                  else 'SOURCE_UNTRUSTED'),
                              'replay':replay,
                              'proof_authority':{'replay_accepted':replay.get('native_proof_replayed',False),
                                                 'method_current':replay.get('method_eligible_now',False)}}
                else:
                    native = engine.verify(args['certificate'])
                    output = contract(engine, name, None, native, certificate=args['certificate'])
            elif name == 'math_capabilities' and set(args) <= {'schema'}:
                rows = engine.capability_manifest()
                if 'schema' in args:
                    if type(args['schema']) is not str:
                        raise ValueError('SCHEMA_STRING_REQUIRED')
                    rows = [row for row in rows if row['request_schema'] == args['schema']]
                output = {'schema': 'MATH_ENGINE_CAPABILITIES_V1', 'api_version': API_VERSION,
                          'capabilities': rows, 'source': 'NATIVE_REGISTERED_CAPABILITIES',
                          'no_mathematical_conclusion': True}
            elif name == 'math_solve_native' and set(args) == {'task'}:
                if type(args['task']) is not dict or type(args['task'].get('schema')) is not str:
                    raise ValueError('REGISTERED_TASK_SCHEMA_REQUIRED')
                native = engine.solve(args['task'], learn=False)
                output = contract(engine, name, args['task'], native)
            else:
                raise ValueError('UNKNOWN_TOOL_OR_ARGUMENTS')
    except (ValueError, TypeError, KeyError, IndexError, OverflowError,
            RuntimeError, RecursionError, MemoryError) as error:
        if ((isinstance(error, (MemoryError, RecursionError)) or
             str(error).startswith('QA02B_RESOURCE_DEFERRED')) and
            (name == 'math_check' and type(args.get('certificate')) is dict and
             args['certificate'].get('schema') == RATIONAL_QE_CERT)):
            output={'schema':'MATH_ENGINE_QA02B_PUBLIC_CHECK_RESULT_V1',
                    'mathematical_disposition':'RESOURCE_DEFERRED',
                    'reason':('QA02B_RESOURCE_DEFERRED_RUNTIME_MEMORY_OR_STACK'
                              if isinstance(error,(MemoryError,RecursionError)) else str(error)),
                    'proof_authority':{'replay_accepted':False}}
        else:
            output = (untrusted(name, args, error) if name == 'math_check'
                      else invalid(name, args, error))
    return content(output)


def reply(request, dispatch):
    if type(request) is not dict or request.get('jsonrpc') != '2.0':
        return {'jsonrpc': '2.0', 'id': None, 'error': {'code': -32600, 'message': 'INVALID_REQUEST'}}
    if 'id' not in request:
        return None
    response = {'jsonrpc': '2.0', 'id': request['id']}
    method = request.get('method')
    try:
        if method == 'initialize':
            result = {'protocolVersion': '2025-11-25', 'capabilities': {'tools': {'listChanged': False}},
                      'serverInfo': {'name': 'math-engine-goals', 'version': API_VERSION}}
        elif method == 'ping':
            result = {}
        elif method == 'tools/list':
            result = {'tools': TOOLS}
        elif method == 'tools/call':
            result = dispatch(request.get('params'))
        else:
            return {**response, 'error': {'code': -32601, 'message': 'METHOD_NOT_FOUND'}}
    except (ValueError, TypeError, KeyError, IndexError, OverflowError,
            RuntimeError, RecursionError) as error:
        return {**response, 'error': {'code': -32602, 'message': str(error)[:160]}}
    return {**response, 'result': result}


def serve():
    with ExitStack() as session:
        engine = None
        def acquire():
            nonlocal engine
            if engine is None:
                engine = session.enter_context(MathEngine())
            return engine
        def dispatch(params):
            return call_tool(params, acquire)
        while True:
            # Read one complete MCP frame in bounded I/O chunks.  There is no
            # fixed byte ceiling; only actual remaining container RAM matters.
            frame = bytearray()
            while True:
                part = sys.stdin.buffer.readline(65536)
                if not part:
                    break
                frame.extend(part)
                require_ram()
                if part.endswith(b'\n'):
                    break
            raw = bytes(frame)
            if not raw:
                return
            try:
                response = reply(strict_loads(raw.decode('utf-8')), dispatch)
            except (ValueError, UnicodeError, RecursionError):
                response = {'jsonrpc': '2.0', 'id': None,
                            'error': {'code': -32700, 'message': 'PARSE_ERROR'}}
            if response is not None:
                print(json.dumps(response, allow_nan=False, separators=(',', ':')), flush=True)


if __name__ == '__main__':
    serve()
