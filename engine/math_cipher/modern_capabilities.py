"""Unified registry bindings for modern Core QA-02..05 and ME-F04..F10 schemas.

Eliminates the v1.11.6 split-brain gap where modern proof-producing modules
bypassed NativeCapabilityRegistry and were hidden from capability_manifest().
"""
from __future__ import annotations
from pathlib import Path
import sys

_ENGINE_ROOT = str(Path(__file__).resolve().parent.parent)
if _ENGINE_ROOT not in sys.path:
    sys.path.insert(0, _ENGINE_ROOT)

import math_presburger_qe as _qa02a_solver
import math_presburger_qe_checker as _qa02a_checker
import math_rational_qe as _qa02b_solver
import math_rational_qe_checker as _qa02b_checker
import math_quantified_witness as _qa03_solver
import math_quantified_witness_checker as _qa03_checker
import math_constructive_induction as _qa03_ci_solver
import math_constructive_induction_checker as _qa03_ci_checker
import math_arithmetic_theorem_graph as _qa04a
import math_nonlinear_quantified_bridge as _qa04b_bridge
import math_nonlinear_affine_transport as _qa04b_affine
import math_cross_theory_conjunction as _qa04b_conj
import math_arithmetic_sequent as _qa04b_seq
import math_arithmetic_goal_reduction as _qa04b_reduce
import math_quantified_instance as _qa04b_inst_solver
import math_quantified_instance_checker as _qa04b_inst_checker
import math_quantified_induction as _qa04b_ind
import math_arithmetic_reasoning_graph as _qa04b_graph
import math_proof_dag as _f04
import math_transformations as _f05
import math_method_synthesis as _f06
import math_method_learning as _f06_use
import math_lean_bridge as _f07
import math_structure_maps as _f08
import math_generalization_audit as _f10


def _qa02a_solve(task):
    if type(task) is not dict or set(task) != {'schema', 'source'}:
        raise ValueError('QA02A_REQUEST_FIELDS')
    cert = _qa02a_solver.solve(task['source'])
    replay = _qa02a_checker.verify(cert)
    return {
        'schema': 'MATH_ENGINE_QA02A_RESULT_V1',
        'mathematical_disposition': replay['mathematical_disposition'],
        'certificate': cert,
        'replay': replay,
    }


def _qa02b_solve(task):
    if type(task) is not dict or set(task) != {'schema', 'source'}:
        raise ValueError('QA02B_REQUEST_FIELDS')
    cert = _qa02b_solver.solve(task['source'])
    replay = _qa02b_checker.verify(cert)
    return {
        'schema': 'MATH_ENGINE_QA02B_QE_RESULT_V1',
        'mathematical_disposition': replay['mathematical_disposition'],
        'certificate': cert,
        'replay': replay,
    }


def _engine_second(fn):
    def call(engine, task, learn):
        return fn(task, engine)
    call._native_sources = (fn,)
    return call


def _engine_second_check(fn):
    def check(engine, cert):
        return fn(cert, engine)
    check._native_sources = (fn,)
    return check


def _engine_first(fn):
    def call(engine, task, learn):
        return fn(engine, task)
    call._native_sources = (fn,)
    return call


def _engine_first_check(fn):
    def check(engine, cert):
        return fn(engine, cert)
    check._native_sources = (fn,)
    return check


def register_modern_capabilities(catalog):
    """Register all QA-02..04b and ME-F04..F10 Core schemas before freeze()."""
    catalog.add(
        'MATH_ENGINE_QA02A_PRESBURGER_REQUEST_V1',
        _qa02a_solve,
        family='QUANTIFIED_ARITHMETIC',
        description='Complete exact integer/natural Presburger QE with independent replay',
        proof_schema=_qa02a_checker.CERT,
        checker=_qa02a_checker.verify,
        implementation_sources=(_qa02a_solver.solve, _qa02a_checker.verify),
        resource_contract='DYNAMIC_RAM_GUARD_RESOURCE_DEFERRED',
    )
    catalog.add(
        'MATH_ENGINE_QA02B_LINEAR_RATIONAL_REQUEST_V1',
        _qa02b_solve,
        family='QUANTIFIED_ARITHMETIC',
        description='Complete exact linear rational QE with independent replay',
        proof_schema=_qa02b_checker.CERT,
        checker=_qa02b_checker.verify,
        implementation_sources=(_qa02b_solver.solve, _qa02b_checker.verify),
        resource_contract='DYNAMIC_RAM_GUARD_RESOURCE_DEFERRED',
    )
    catalog.add(
        _qa03_solver.REQUEST,
        _qa03_solver.solve,
        family='QUANTIFIED_ARITHMETIC',
        description='Checked piecewise typed Skolem witness coverage',
        proof_schema=_qa03_checker.CERT,
        checker=_qa03_checker.verify,
        implementation_sources=(_qa03_solver.solve, _qa03_checker.verify),
    )
    catalog.add(
        _qa03_ci_solver.REQUEST,
        _engine_second(_qa03_ci_solver.prove),
        family='QUANTIFIED_ARITHMETIC',
        description='Checked constructive stride-induction witness synthesis',
        proof_schema=_qa03_ci_checker.CERT,
        checker=_engine_second_check(_qa03_ci_checker.verify),
        mode='engine',
        checker_mode='engine',
        implementation_sources=(_qa03_ci_solver.prove, _qa03_ci_checker.verify),
    )
    catalog.add(
        _qa04a.REQUEST,
        _qa04a.prove,
        family='QUANTIFIED_ARITHMETIC',
        description='Registered arithmetic theorem applicability',
        proof_schema=_qa04a.CERT,
        checker=_qa04a.verify,
    )

    engine_second_specs = (
        (_qa04b_bridge.REQUEST, _qa04b_bridge.prove, _qa04b_bridge.CERT, _qa04b_bridge.verify,
         'Nonlinear modular quantified theorem bridge'),
        (_qa04b_affine.REQUEST, _qa04b_affine.prove, _qa04b_affine.CERT, _qa04b_affine.verify,
         'Guarded affine nonlinear theorem transport'),
        (_qa04b_conj.REQUEST, _qa04b_conj.prove, _qa04b_conj.CERT, _qa04b_conj.verify,
         'Cross-theory interpreted theorem conjunction'),
        (_qa04b_seq.REQUEST, _qa04b_seq.prove, _qa04b_seq.CERT, _qa04b_seq.verify,
         'Typed arithmetic sequent composition'),
        (_qa04b_reduce.REQUEST, _qa04b_reduce.reduce, _qa04b_reduce.CERT, _qa04b_reduce.verify,
         'Positive arithmetic goal-reduction DAG'),
        (_qa04b_inst_solver.REQUEST, _qa04b_inst_solver.prove, _qa04b_inst_checker.CERT,
         _qa04b_inst_checker.verify, 'Exact typed universal instantiation'),
        (_qa04b_ind.REQUEST, _qa04b_ind.prove, _qa04b_ind.CERT, _qa04b_ind.verify,
         'Universal natural stride induction'),
        (_qa04b_graph.REQUEST, _qa04b_graph.prove, _qa04b_graph.CERT, _qa04b_graph.verify,
         'Mixed-theory arithmetic reasoning graph'),
    )
    for req, op, cert, chk, desc in engine_second_specs:
        catalog.add(
            req,
            _engine_second(op),
            family='QUANTIFIED_ARITHMETIC',
            description=desc,
            proof_schema=cert,
            checker=_engine_second_check(chk),
            mode='engine',
            checker_mode='engine',
            implementation_sources=(op, chk),
        )

    engine_first_specs = (
        (_f04.REQUEST, _f04.solve, _f04.CERTIFICATE, _f04.verify,
         'PROOF_DAG_AND_TRANSFORM', 'ME-F04 cross-domain proof DAG'),
        (_f05.REQUEST, _f05.solve, _f05.CERTIFICATE, _f05.verify,
         'PROOF_DAG_AND_TRANSFORM', 'ME-F05 checked proof-preserving transformations'),
        (_f06.REQUEST, _f06.solve, _f06.CERTIFICATE, _f06.verify,
         'MATHEMATICAL_METHOD_DISCOVERY', 'ME-F06 failure-derived Newton modular synthesis'),
        (_f06_use.USE_REQUEST, _f06_use.use, _f06_use.USE_CERT, _f06_use.verify_use,
         'MATHEMATICAL_METHOD_DISCOVERY', 'ME-F06 journal-pinned learned method retrieval'),
        (_f07.REQUEST, _f07.export, _f07.RECEIPT, _f07.verify_receipt,
         'EXTERNAL_FORMALIZATION_BRIDGE', 'ME-F07 source-pinned Lean 4 / Mathlib export'),
        (_f08.REQUEST, _f08.solve, _f08.CERTIFICATE, _f08.verify,
         'PROOF_DAG_AND_TRANSFORM', 'ME-F08 exact polynomial structural maps'),
        (_f10.REQUEST, _f10.inspect, _f10.RECEIPT, _f10.verify,
         'SOURCE_AUDIT', 'ME-F10 single-case adversarial generalization audit'),
    )
    for req, op, cert, chk, fam, desc in engine_first_specs:
        catalog.add(
            req,
            _engine_first(op),
            family=fam,
            description=desc,
            proof_schema=cert,
            checker=_engine_first_check(chk),
            mode='engine',
            checker_mode='engine',
            implementation_sources=(op, chk),
        )

    from . import fast_kernel_bridge as _fkb
    from . import poly_syzygy_checker as _psc
    from . import dyadic_ball_checker as _dbc

    catalog.add(
        _fkb.POLY_TASK,
        _fkb.solve_poly,
        family='PILLAR_A_SYMBOLIC_ALGEBRA',
        description='Certified multivariate Gröbner bases, ideal membership, Positivstellensatz/SOS, and Sym^n(Bessel) Picard-Fuchs operators',
        proof_schema=_fkb.POLY_CERT,
        checker=_psc.verify,
        implementation_sources=(_fkb.solve_poly, _psc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )
    catalog.add(
        _fkb.BALL_TASK,
        _fkb.solve_ball,
        family='PILLAR_B_CERTIFIED_ANALYSIS',
        description='Arbitrary-precision outward-rounded dyadic ball arithmetic (exp and certified banana period enclosures)',
        proof_schema=_fkb.BALL_CERT,
        checker=_dbc.verify,
        implementation_sources=(_fkb.solve_ball, _dbc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )

    from . import unified_proof_dag as _upd
    from . import unified_proof_dag_checker as _updc

    catalog.add(
        _upd.TASK,
        _upd.compose,
        family='PILLAR_C_UNIFIED_PROOF_DAG',
        description='Unified cross-theory proof DAG composing Z/Q/R, Pillar A, and Pillar B with zero silent coercions',
        proof_schema=_upd.CERT,
        checker=_updc.verify,
        implementation_sources=(_upd.compose, _updc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_RESOURCE_DEFERRED',
    )

    from . import lean4_v2_bridge as _l4v2

    catalog.add(
        _l4v2.REQUEST,
        _l4v2.certify,
        family='PILLAR_D_LEAN4_CORE_KERNEL',
        description='Live Lean 4.37.0-rc1 Core kernel certification with -DwarningAsError=true and #print axioms audit',
        proof_schema=_l4v2.RECEIPT,
        checker=_l4v2.verify_receipt,
        implementation_sources=(_l4v2.certify, _l4v2.verify_receipt),
        resource_contract='BOUNDED_FOREGROUND_LEAN4_KERNEL',
    )

    # PR-004A (V2-DUD-07): O(witness) Presburger & Automated QA-03 Skolem Synthesis
    from . import presburger_witness_bridge as _pwb
    from . import presburger_witness_checker as _pwc

    catalog.add(
        _pwb.TASK,
        _pwb.solve,
        family='QUANTIFIED_ARITHMETIC',
        description='O(witness) Presburger proof-tree solver (Farkas/Chvatal-Gomory/GCD/Skolem/residue splits) with independent v0 replay',
        proof_schema=_pwb.CERT,
        checker=_pwc.verify,
        implementation_sources=(_pwb.solve, _pwc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )
    catalog.add(
        _pwb.QA03_AUTO_TASK,
        _pwb.auto_synthesize_qa03,
        family='QUANTIFIED_ARITHMETIC',
        description='Automated piecewise affine/exact-quotient Skolem witness synthesis emitting QA-03 certificates',
        implementation_sources=(_pwb.auto_synthesize_qa03, _qa03_checker.verify),
        resource_contract='DYNAMIC_RAM_GUARD_RESOURCE_DEFERRED',
    )

    # PR-004B (V2-DUD-03): Multi-Scale Laporta/Baikov IBP, Automated SOS Synthesis, Certified Collins CAD
    from . import laporta_baikov_bridge as _lbb
    from . import laporta_baikov_checker as _lbc
    from . import pillar_a_ext_bridge as _pae
    from . import cad_real_qe_checker as _cadc

    catalog.add(
        _lbb.TASK,
        _lbb.solve,
        family='PILLAR_A_SYMBOLIC_ALGEBRA',
        description='Certified Baikov D-module syzygy discovery and multi-scale Laporta IBP reduction over Q(D, kinematics)',
        proof_schema=_lbb.CERT,
        checker=_lbc.verify,
        implementation_sources=(_lbb.solve, _lbc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )
    catalog.add(
        _pae.SOS_TASK,
        _pae.solve_sos,
        family='PILLAR_A_SYMBOLIC_ALGEBRA',
        description='Automated Peyrl-Parrilo exact rational SOS/Positivstellensatz synthesis emitting POLY_SYZYGY certificates',
        implementation_sources=(_pae.solve_sos, _psc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )
    catalog.add(
        _pae.CAD_TASK,
        _pae.solve_cad,
        family='PILLAR_A_SYMBOLIC_ALGEBRA',
        description='Certified 1D/2D Collins CAD real algebraic quantifier elimination with exact Sturm and Q(alpha) section lifting',
        proof_schema=_pae.CAD_CERT,
        checker=_cadc.verify,
        implementation_sources=(_pae.solve_cad, _cadc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )

    # PR-004C (V2-DUD-04): Validated Dyadic Taylor-Model Definite Integrals & ODE IVPs
    from . import taylor_model_bridge as _tmb
    from . import taylor_model_checker as _tmc

    catalog.add(
        _tmb.TASK,
        _tmb.solve,
        family='PILLAR_B_CERTIFIED_ANALYSIS',
        description='Validated dyadic Taylor-model definite integrals and scalar/vector ODE Picard-Lindelof enclosures',
        proof_schema=_tmb.CERT,
        checker=_tmc.verify,
        implementation_sources=(_tmb.solve, _tmc.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )

    # PR-006: Untrusted Unified Mathematical DSL Frontend & Auto-Router
    from . import math_dsl_router as _dsl

    catalog.add(
        _dsl.TASK,
        _engine_first(_dsl.solve_dsl),
        family='UNIFIED_DSL_ROUTER',
        description='Untrusted mathematical DSL parser and auto-router across all v2.0 Pillars with optional Lean 4 Core discharge',
        mode='engine',
        implementation_sources=(_dsl.solve_dsl,),
        resource_contract='DYNAMIC_RAM_GUARD_AND_BOUNDED_IPC',
    )

    # PR-007 (DUD-Q01..Q04): Certified Algebraic Quantum Simulation Engine (math_qsim)
    from . import math_qsim as _qsim
    from . import qsim_replay as _qsim_chk

    catalog.add(
        _qsim.PAULI_TASK,
        _qsim.solve_pauli_task,
        family='ALGEBRAIC_QUANTUM_SIMULATION',
        description='Bit-packed symplectic Pauli algebra, Clifford conjugation, and exact Q[i,c,s]/(c^2+s^2-1) identities with independent v0 replay',
        proof_schema=_qsim.PAULI_CERT,
        checker=_qsim_chk.verify,
        implementation_sources=(_qsim.solve_pauli_task, _qsim_chk.verify),
        resource_contract='DYNAMIC_RAM_GUARD_RESOURCE_DEFERRED',
    )
    catalog.add(
        _qsim.DLA_TASK,
        _qsim.solve_dla_task,
        family='ALGEBRAIC_QUANTUM_SIMULATION',
        description='Exact Dynamical Lie Algebra (g-sim) closure, structure constants, and certified sparse adjoint Taylor evolution',
        proof_schema=_qsim.DLA_CERT,
        checker=_qsim_chk.verify,
        implementation_sources=(_qsim.solve_dla_task, _qsim_chk.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_MAX_DLA_DIM',
    )
    catalog.add(
        _qsim.PROP_TASK,
        _qsim.solve_prop_task,
        family='ALGEBRAIC_QUANTUM_SIMULATION',
        description='Certified backward Heisenberg Pauli propagation with adaptive local C1 frames, Pauli noise damping, and exact discarded 1-norm bounds',
        proof_schema=_qsim.PROP_CERT,
        checker=_qsim_chk.verify,
        implementation_sources=(_qsim.solve_prop_task, _qsim_chk.verify),
        resource_contract='DYNAMIC_RAM_GUARD_AND_MAX_TERMS',
    )
    catalog.add(
        _qsim.TROTTER_TASK,
        _qsim.solve_trotter_task,
        family='ALGEBRAIC_QUANTUM_SIMULATION',
        description='50-to-100+ qubit exact 1st/2nd-order Suzuki-Trotter commutator bounds and Duhamel generator-uncertainty error certificates',
        proof_schema=_qsim.TROTTER_CERT,
        checker=_qsim_chk.verify,
        implementation_sources=(_qsim.solve_trotter_task, _qsim_chk.verify),
        resource_contract='DYNAMIC_RAM_GUARD_RESOURCE_DEFERRED',
    )

    # PR-008 (v2.1 LLM Research Edition): 5 New Exact Zero-Float Research Capabilities
    from . import sturm_roots_solver as _sturm_s
    from . import sturm_roots_checker as _sturm_c
    from . import lattice_lll_solver as _lll_s
    from . import lattice_lll_checker as _lll_c
    from . import recurrence_gf_solver as _rec_s
    from . import recurrence_gf_checker as _rec_c
    from . import spectral_graph_solver as _sg_s
    from . import spectral_graph_checker as _sg_c
    from . import countermodel_hunt_solver as _cm_s
    from . import countermodel_hunt_checker as _cm_c
    from . import extension_loader as _ext_loader

    catalog.add(
        _sturm_s.TASK,
        _sturm_s.solve,
        family='REAL_ALGEBRAIC_ROOTS',
        description='Exact univariate Sturm real-root isolation, square-free factorization, rational root deflation, and arbitrary-precision rational isolating intervals over Q[x]',
        proof_schema=_sturm_s.CERT,
        checker=_sturm_c.verify,
        implementation_sources=(_sturm_s.solve, _sturm_c.verify),
        resource_contract='DYNAMIC_RAM_GUARD_BOUNDED_DEGREE',
    )
    catalog.add(
        _lll_s.TASK,
        _lll_s.solve,
        family='LATTICE_GEOMETRY_AND_DIOPHANTINE',
        description='Exact rational LLL lattice basis reduction with unimodular |det(U)|=1 Bareiss certificate, Lovasz/size-reduction check, and exact integer-relation discovery',
        proof_schema=_lll_s.CERT,
        checker=_lll_c.verify,
        implementation_sources=(_lll_s.solve, _lll_c.verify),
        resource_contract='DYNAMIC_RAM_GUARD_BOUNDED_DIM',
    )
    catalog.add(
        _rec_s.TASK,
        _rec_s.solve,
        family='COMBINATORICS_AND_RECURRENCES',
        description='Exact linear recurrence rational generating function P(x)/Q(x) convolution proof and O(k^3 log n) companion-matrix binary-squaring witness chain',
        proof_schema=_rec_s.CERT,
        checker=_rec_c.verify,
        implementation_sources=(_rec_s.solve, _rec_c.verify),
        resource_contract='DYNAMIC_RAM_GUARD_BOUNDED_ORDER',
    )
    catalog.add(
        _sg_s.TASK,
        _sg_s.solve,
        family='SPECTRAL_AND_COMBINATORIAL_GRAPHS',
        description='Exact Faddeev-LeVerrier characteristic polynomial + Cayley-Hamilton check, Kirchhoff Matrix-Tree spanning-tree count, bipartite/odd-cycle witness, and exact max-flow = min-cut duality',
        proof_schema=_sg_s.CERT,
        checker=_sg_c.verify,
        implementation_sources=(_sg_s.solve, _sg_c.verify),
        resource_contract='DYNAMIC_RAM_GUARD_BOUNDED_VERTICES',
    )
    catalog.add(
        _cm_s.TASK,
        _cm_s.solve,
        family='MOVE37_COUNTERMODEL_ENGINE',
        description='Move-37 exact countermodel hunter over Z, Q, Z/mZ, and 2x2 integer matrices (M_2(Z)) with zero-import refutation checker and honest OPEN boundary',
        proof_schema=_cm_s.CERT,
        checker=_cm_c.verify,
        implementation_sources=(_cm_s.solve, _cm_c.verify),
        resource_contract='DYNAMIC_RAM_GUARD_BOUNDED_SEARCH_BOX',
    )

    # Audited LLM-authored extensions under <repo>/extensions/<name>/manifest.json
    _ext_loader.register_extensions(catalog)
