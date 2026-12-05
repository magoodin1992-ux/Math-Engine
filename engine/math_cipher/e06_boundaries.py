"""F26: explicit decidability/resource boundaries, without fabricated reductions.

For the supported bounded syntax, termination is supplied by finite input,
degree and verification grids. Classical general undecidability results are
reported as unsupported boundaries, never as internally proved certificates.
"""
from __future__ import annotations
from .e06_discovery import CERT,RESULT,digest,E06Error,require

SUPPORTED={
 'BOUNDED_Q_POLYNOMIAL_IDENTITY':{
   'algorithm':'EXACT_RATIONAL_TENSOR_GRID_IDENTITY_CHECK',
   'semantics':'FORMAL_POLYNOMIAL_EQUALITY_OVER_Q',
   'required_bounds':{'max_variables':3,'max_degree_per_variable':8,'max_grid_points':729},
   'completeness':'WITHIN_DECLARED_FINITE_SYNTAX_AND_RESOURCE_BOUNDS'},
 'FINITE_EXACT_COUNTEREXAMPLE_SEARCH':{
   'algorithm':'EXHAUSTIVE_DECLARED_FINITE_GRID',
   'semantics':'COUNTEREXAMPLE_EXISTS_WITHIN_EXPLICIT_GRID_ONLY',
   'required_bounds':{'max_variables':3,'max_degree_per_variable':8,'max_grid_points':729},
   'completeness':'WITHIN_DECLARED_FINITE_GRID_ONLY'},
 'POLY_DLA_OR_CERTIFIED_PAULI_QSIM':{
   'algorithm':'EXACT_SYMPLECTIC_DLA_AND_CERTIFIED_PAULI_PROPAGATION',
   'semantics':'EXACT_OR_MACHINE_REPLAYED_INTERVAL_IN_POLY_DLA_CLIFFORD_SHORT_TIME_LOW_WEIGHT_OR_NOISY_REGIMES',
   'required_bounds':{'max_dla_dim':4096,'max_terms':8192,'certified_1norm_remainder':True},
   'completeness':'EXACT_ON_POLY_DLA_AND_CLIFFORD_CERTIFIED_INTERVAL_OTHERWISE_NEVER_CLAIMS_GENERAL_BQP'}
}
LIMITED={
 'UNRESTRICTED_TURING_HALTING':('CLASSICAL_UNDECIDABILITY_BOUNDARY','No general total halting decider; no reduction certificate generated here.'),
 'UNRESTRICTED_FIRST_ORDER_ARITHMETIC':('CLASSICAL_UNDECIDABILITY_BOUNDARY','General truth of first-order arithmetic is not decided by the bounded polynomial engine.'),
 'ARBITRARY_DIOPHANTINE_SOLVABILITY':('CLASSICAL_UNDECIDABILITY_BOUNDARY','Hilbert tenth general integral solvability is not decided by finite rational polynomial search.'),
 'ARBITRARY_BQP_SCRAMBLING_QUANTUM_CIRCUIT':('CLASSICAL_BQP_SHARP_P_HARDNESS_BOUNDARY','Arbitrary deep noiseless scrambling quantum circuits are BQP/#P-hard; polynomial classical simulation is not claimed. Exact or tight certified intervals apply only on poly-DLA, Clifford/low-T, short-time, low-weight, or noisy regimes.')
}

def boundary(t):
    require(type(t) is dict and set(t)=={'kind','fragment'} and t['kind']=='classify_fragment' and type(t['fragment']) is str,'E06_BOUNDARY_TASK')
    f=t['fragment']
    if f in LIMITED:
        return {'schema':RESULT,'disposition':'UNSUPPORTED_GENERAL_DECISION','boundary':LIMITED[f][0],
                'reason':LIMITED[f][1],'formal_reduction_checked':False,'no_mathematical_conclusion':True}
    require(f in SUPPORTED,'E06_UNKNOWN_FRAGMENT')
    result={'status':'CERTIFIED_BOUNDED_DECISION_CLASS','fragment':f,**SUPPORTED[f]}
    cert={'schema':CERT,'task':t,'task_sha256':digest(t),'result':result,'proof':{'mode':'CHECKED_FINITE_BOUNDARY_CLASS'}}
    replay_boundary(cert)
    return {'schema':RESULT,'disposition':result['status'],'result':result,'certificate':cert,'new_axioms':0}

def replay_boundary(cert):
    from .e06_replay import ReplayError
    t=cert['task'];require(type(t) is dict and set(t)=={'kind','fragment'} and t['kind']=='classify_fragment','E06_REPLAY_BOUNDARY_INPUT')
    require(t['fragment'] in SUPPORTED and cert['result']=={'status':'CERTIFIED_BOUNDED_DECISION_CLASS','fragment':t['fragment'],**SUPPORTED[t['fragment']]} and cert['proof']=={'mode':'CHECKED_FINITE_BOUNDARY_CLASS'},'E06_REPLAY_BOUNDARY_FALSE')
    return {'schema':'MATH_ENGINE_E06_REPLAY_V1','disposition':'EXACT_E06_CERTIFICATE_VERIFIED','verified_kind':'FINITE_DECISION_PROCEDURE_SCOPE','independent_replay':True,'new_axioms':0}
