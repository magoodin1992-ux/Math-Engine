"""G2: independently checked mixed Logic/Calculation proof DAG.

This is a deliberately small *trusted orchestration boundary*: it invokes the
unaltered parent proof verifiers, authenticates every cross-kernel premise,
tracks undischarged assumptions, and rejects bridges lacking a semantics
preserving justification. No independent user premise is upgraded to an axiom.

CE exact Q (closed arithmetic) -> Logic: a freshly constructed, content-bound
0-ary proposition denotes the certified *closed ground rational assertion*.
This does NOT imbue the Logic kernel with arithmetic or Q interpretation.

Logic -> CE: a verified intuitionistic FOL result in the CE structural fragment
can justify an explicitly typed CE H premise, subject to exact symbol contracts.
The local CE replay still reports an H assumption; the global DAG discharges
it only after the parent Logic verifier proves the upstream theorem.
"""
from __future__ import annotations
from copy import deepcopy
from fractions import Fraction
import hashlib,json,re
from .core import import_logic,to_calculation,CipherError

SCHEMA='MATH_ENGINE_CHECKED_COMPOSITION_G2_V1'
IDENT=re.compile(r'^[A-Za-z_][A-Za-z_0-9:.-]{0,127}$')
MAX_NODES=32

class CompositionError(ValueError):pass
class CompositionIncomplete(CompositionError):
    """Resource exhaustion / indeterminate verification, never refutation."""
    pass

def require(v,reason):
    if not v:raise CompositionError(reason)

def canon(v):return json.dumps(v,sort_keys=True,ensure_ascii=False,separators=(',',':'),allow_nan=False)
def digest(v):return hashlib.sha256(canon(v).encode()).hexdigest()

def math_atom(source_ce_cert):
    """Unique binding of one certified CE goal to an uninterpreted LC atom.

    Name alone does not certify the atom; replay_dag checks a zero-open CE proof,
    supported ground rational semantics, exact source identity, and LC signature.
    """
    require(type(source_ce_cert) is dict and source_ce_cert.get('schema')=='CE_TYPED_DERIVATION_V1','ATOM_SOURCE_SHAPE')
    return 'MEQ_'+digest({'context':source_ce_cert['context'],'goal':source_ce_cert['goal']})

def _atom_arithmetic_check(source,kernel):
    goal=source['claim']['goal'];ctx=source['claim']['context']
    require(type(goal) is dict and len(goal)==1,'ATOM_GOAL_SHAPE')
    op=next(iter(goal))
    require(op in ('eq','le'),'ATOM_NOT_GROUND_RATIONAL_COMPARISON')
    require(not source['open'] and not source['claim']['open_assumptions'],'ATOM_CONDITIONAL_MATH_NOT_LICENSED')
    kernel.formula_type(goal,ctx)
    try:
        a,b=(kernel.exact_value(t) for t in goal[op])
    except Exception as exc:
        raise CompositionError('ATOM_NON_GROUND_OR_NONEXACT') from exc
    require((a==b if op=='eq' else a<=b),'ATOM_MATH_FALSE')
    return op

def _ce_atom_to_lc(source,target,target_formula,kernels):
    _atom_arithmetic_check(source,kernels.calc)
    expected=['pred',math_atom(source['claim']),[]]
    require(target_formula==expected,'ATOM_PREDICATE_PROVENANCE_MISMATCH')
    sig=target['claim']['signature']
    require(type(sig) is dict and sig.get('predicates',{}).get(expected[1])==[],'ATOM_PREDICATE_SIGNATURE_MISMATCH')
    require(target['claim']['logic']=='INTUITIONISTIC_FIRST_ORDER','ATOM_CLASSICAL_NOT_LICENSED')
    return {'bridge':'CE_GROUND_Q_TO_LC_ATOM','source_node':source['id'],
            'transported':expected,'source_formula_hash':digest(source['claim']['goal']),
            'interpretation':'FRESH_ATOM_DENOTES_CLOSED_EXACT_Q_ASSERTION'}

def _lc_to_ce_h(source,target,target_formula,kernels):
    claim=source['claim']
    require(claim['logic']=='INTUITIONISTIC_FIRST_ORDER','CLASSICAL_LEMMA_NOT_CALC_TRANSPORTABLE')
    sig=claim['signature'];goal=claim['goal']
    try:
        rec=import_logic(goal,sig,source_id='G2_PROOF_TRANSPORT')
        interp=to_calculation(rec)
    except CipherError as exc:
        raise CompositionError('LC_TO_CE_NOT_REPRESENTABLE:'+str(exc)) from exc
    require(interp['formula']==target_formula,'LC_TO_CE_FORMULA_MISMATCH')
    target_ctx=target['claim']['context'];srcctx=interp['context']
    for table in ('variables','functions','predicates'):
        for symbol,decl in srcctx[table].items():
            require(target_ctx[table].get(symbol)==decl,'LC_TO_CE_SIGNATURE_MISMATCH:'+table+':'+symbol)
    kernels.calc.formula_type(target_formula,target_ctx)
    return {'bridge':'LC_FORMAL_TO_CE_TYPED_H','source_node':source['id'],
            'transported':deepcopy(target_formula),'source_formula_hash':digest(goal),
            'interpretation':'INTUITIONISTIC_FOL_ON_IDENTICAL_UNINTERPRETED_SORTS'}

def replay_dag(graph,kernels):
    """Return a checkable receipt. Invalid proofs fail closed by exception.

    Explicit external premises remain conditions; all ancestor conditions are
    propagated. A CE/LC source may be used as an upstream premise only under
    one of the two registered proof-transport contracts.
    """
    require(type(graph) is dict and set(graph)=={'schema','nodes','goal_node'} and graph['schema']==SCHEMA,'BAD_COMPOSITE_SCHEMA')
    nodes=graph['nodes'];require(type(nodes) is list and 0<len(nodes)<=MAX_NODES,'COMPOSITE_RESOURCE_LIMIT')
    index={}
    for n in nodes:
        require(type(n) is dict and set(n)=={'id','engine','claim','bindings'},'BAD_NODE_SHAPE')
        ident=n['id'];require(type(ident) is str and IDENT.fullmatch(ident),'BAD_NODE_ID')
        require(ident not in index,'DUPLICATE_NODE_ID')
        require(n['engine'] in ('logic','calculation') and type(n['bindings']) is dict,'BAD_ENGINE_OR_BINDINGS')
        index[ident]=n
    require(graph['goal_node'] in index,'MISSING_GOAL_NODE')
    checked={};visiting=set();cross=[];external_used=[]
    def prove(ident):
        if ident in checked:return checked[ident]
        require(ident in index and ident not in visiting,'DEPENDENCY_CYCLE_OR_MISSING_NODE')
        visiting.add(ident);n=index[ident]
        claim=n['claim'];kind=n['engine'];bindings=n['bindings']
        require(type(claim) is dict,'INVALID_PARENT_CLAIM')
        if kind=='calculation':
            try:res=kernels.calc.replay(claim)
            except RecursionError as exc:
                raise CompositionIncomplete('CE_PARENT_REPLAY_RESOURCE_INCOMPLETE') from exc
            except (ValueError,KeyError,TypeError) as exc:
                raise CompositionError('CE_PARENT_REPLAY_REJECTED:'+str(exc)) from exc
            require(res.get('verified') is True,'CE_PARENT_REPLAY_NOT_CERTIFIED')
            roots=claim['context']['hypotheses'];used=set(res['open_assumptions']);formula=claim['goal']
        else:
            res=kernels.logic_kernel.verify(claim)
            if res.get('status')=='RESOURCE_INCOMPLETE':
                raise CompositionIncomplete('LC_PARENT_RESOURCE_INCOMPLETE:'+res.get('reason','LIMIT'))
            require(res.get('status')=='CERTIFIED_DERIVATION','LC_PARENT_REPLAY_REJECTED:'+res.get('reason',res.get('status','UNKNOWN')))
            roots=claim['premises'];used=set(res['root_premises_used']);formula=claim['goal']
        require(set(bindings)==set(roots),'UNBOUND_OR_EXTRA_PARENT_PREMISES')
        open_=[];edges=[]
        for root_id,local_formula in roots.items():
            b=bindings[root_id]
            require(type(b) is dict and 'kind' in b,'BAD_PREMISE_BINDING')
            if b['kind']=='EXTERNAL':
                require(set(b)=={'kind','label'} and type(b['label']) is str and IDENT.fullmatch(b['label']),'BAD_EXTERNAL_BINDING')
                if root_id in used:
                    obligation={'label':b['label'],'origin_node':ident,'engine':kind,
                                'premise_id':root_id,'formula':deepcopy(local_formula),
                                'context_hash':digest(claim.get('context') if kind=='calculation' else claim['signature'])}
                    open_.append(obligation);external_used.append(obligation)
            elif b['kind']=='UPSTREAM':
                require(set(b)=={'kind','node','bridge'} and type(b['node']) is str,'BAD_UPSTREAM_BINDING')
                require(b['node']!=ident,'SELF_DEPENDENCY')
                src=prove(b['node'])
                if b['bridge']=='CE_GROUND_Q_TO_LC_ATOM':
                    require(kind=='logic' and src['engine']=='calculation','ATOM_BRIDGE_ORIENTATION')
                    edge=_ce_atom_to_lc(src,n,local_formula,kernels)
                elif b['bridge']=='LC_FORMAL_TO_CE_TYPED_H':
                    require(kind=='calculation' and src['engine']=='logic','LC_TO_CE_BRIDGE_ORIENTATION')
                    edge=_lc_to_ce_h(src,n,local_formula,kernels)
                else:raise CompositionError('BRIDGE_NOT_LICENSED:'+str(b['bridge']))
                edge.update({'destination_node':ident,'destination_premise':root_id})
                edges.append(edge);cross.append(edge)
                if root_id in used:open_.extend(deepcopy(src['open']))
            else:raise CompositionError('UNKNOWN_PREMISE_BINDING')
        # A local theorem can be closed only if its parent kernel actually
        # discharged the root. Upstream assumptions are never discarded.
        out={'id':ident,'engine':kind,'claim':claim,'native_receipt':res,'formula':formula,
             'open':list({canon(x):x for x in open_}.values()),'bridges':edges,
             'certificate_hash':digest(claim)}
        checked[ident]=out;visiting.remove(ident)
        return out
    conclusion=prove(graph['goal_node'])
    # Verify deliberately included but disconnected nodes too; no invalid
    # hidden subgraph may be smuggled into a checked-certificate envelope.
    for ident in index:prove(ident)
    used_cross=[]
    def ancestors(ident,seen):
        if ident in seen:return
        seen.add(ident)
        for edge in checked[ident]['bridges']:ancestors(edge['source_node'],seen)
    reachable=set();ancestors(graph['goal_node'],reachable)
    used_cross=[x for x in cross if x['destination_node'] in reachable]
    obligations=conclusion['open']
    return {'schema':SCHEMA,'verification':'ALL_NATIVE_PARENT_PROOFS_REPLAYED_AND_CROSS_EDGES_CHECKED',
            'status':'CERTIFIED_COMPOSITE_CONDITIONAL' if obligations else 'CERTIFIED_COMPOSITE_CLOSED',
            'goal_node':graph['goal_node'],'goal_engine':conclusion['engine'],
            'goal':deepcopy(conclusion['formula']),'open_assumptions':deepcopy(obligations),
            'proof_nodes_checked':len(checked),'cross_edges_checked':len(cross),
            'cross_edges_relevant_to_goal':len(used_cross),
            'parent_kernel_receipts':[{'id':k,'engine':v['engine'],'proof_hash':v['certificate_hash'],
                                       'native_status':('CERTIFIED_DERIVATION' if v['engine']=='logic' else 'VERIFIED_CE_DERIVATION')}
                                      for k,v in sorted(checked.items())],
            'transport_edges':sorted(cross,key=lambda v:(v['destination_node'],v['destination_premise'])),
            'graph_hash':digest(graph),'scope':'SCOPED_FORMAL_PROOF_COMPOSITION; NO_WORLD_TRUTH_CLAIM; NO_F_GRADUATION',
            'certified_source_truth_beyond_declared_semantics':False}
