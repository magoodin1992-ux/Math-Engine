"""G3 independent *actual-use* provenance analysis for the G2 mixed DAG.

G2 checks all declared edges, even edges attached to a native premise never
used by the conclusion. This additional analysis traces only dependencies
present in the parent kernel's final native proof support, preventing unused
bridges being counted as substantive cross-domain reasoning.
"""
from copy import deepcopy
from .composition import CompositionIncomplete, CompositionError,digest

class SupportError(ValueError): pass

def actual_support(graph,kernels):
    nodes={n['id']:n for n in graph['nodes']};memo={};active=set()
    def walk(nid):
        if nid in memo:return memo[nid]
        if nid in active:raise SupportError('ACTUAL_SUPPORT_CYCLE')
        active.add(nid);node=nodes[nid]
        if node['engine']=='logic':
            res=kernels.logic_kernel.verify(node['claim'])
            if res.get('status')=='RESOURCE_INCOMPLETE':raise CompositionIncomplete('SUPPORT_LOGIC_RESOURCE')
            if res.get('status')!='CERTIFIED_DERIVATION':raise SupportError('SUPPORT_INVALID_LOGIC')
            used=res['root_premises_used']
        else:
            try:res=kernels.calc.replay(node['claim'])
            except Exception as ex:raise SupportError('SUPPORT_INVALID_CALCULATION:'+str(ex)) from ex
            if res.get('verified') is not True:raise SupportError('SUPPORT_NOT_CERTIFIED')
            used=res['open_assumptions']
        cross=[];external=[];ancestors={nid}
        for rid in used:
            binding=node['bindings'][rid]
            if binding['kind']=='UPSTREAM':
                source=binding['node'];proof=walk(source)
                cross.extend(proof['actual_cross_edges'])
                external.extend(proof['actual_external'])
                ancestors.update(proof['actual_nodes'])
                cross.append({'source_node':source,'destination_node':nid,'premise_id':rid,'bridge':binding['bridge']})
            elif binding['kind']=='EXTERNAL':
                external.append({'node':nid,'premise_id':rid,'label':binding['label']})
            else:raise SupportError('SUPPORT_UNEXPECTED_BINDING')
        active.remove(nid)
        out={'actual_cross_edges':cross,'actual_external':external,'actual_nodes':sorted(ancestors)}
        memo[nid]=out
        return out
    return {'schema':'MATH_ENGINE_G3_ACTUAL_SUPPORT_V1',
            'goal_support':walk(graph['goal_node']),
            'checked_claim_hash':digest(graph)}
