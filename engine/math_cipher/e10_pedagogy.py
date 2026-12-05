"""E10 M97: proof-linked teaching metadata and dependency concept graphs.

Natural-language descriptions are caller supplied, not derived or verified as
mathematical translations. Proof attachment is checked independently, and no
learner diagnostics are promoted to a mathematical theorem.
"""
from __future__ import annotations
import hashlib,json,re
from .e09_portable import replay_artifact,digest
SCHEMA='MATH_ENGINE_E10_PEDAGOGY_V1'
class PedagogyError(ValueError):pass

def need(condition,reason):
    if not condition:raise PedagogyError(reason)

def analyze(req,brain,root):
    need(type(req) is dict and req.get('schema')==SCHEMA and set(req)=={'schema','action','lesson'},'M97_REQUEST_SCHEMA')
    need(req['action']=='verify','M97_UNSUPPORTED_ACTION')
    d=req['lesson'];need(type(d) is dict and set(d)=={'title','concepts','dependencies','alternatives','misconceptions','proof'},'M97_LESSON_FIELDS')
    need(type(d['title']) is str and 1<=len(d['title'])<=180,'M97_TITLE')
    concepts=d['concepts'];need(type(concepts) is list and 1<=len(concepts)<=64,'M97_CONCEPTS')
    names=set()
    for c in concepts:
        need(type(c) is dict and set(c)=={'id','description','role'},'M97_CONCEPT_FIELDS')
        need(type(c['id']) is str and re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]{0,39}',c['id']) and c['id'] not in names,'M97_CONCEPT_ID')
        need(type(c['description']) is str and 1<=len(c['description'])<=2000,'M97_CONCEPT_DESC')
        need(c['role'] in ('definition','example','method','theorem','explanation'),'M97_CONCEPT_ROLE')
        names.add(c['id'])
    edges=d['dependencies'];need(type(edges) is list and len(edges)<=512,'M97_EDGES')
    tree={k:set() for k in names}
    for e in edges:
        need(type(e) is list and len(e)==2 and all(type(x) is str and x in names for x in e) and e[0]!=e[1],'M97_DEPENDENCY')
        tree[e[1]].add(e[0])
    visiting=set();done=set()
    def visit(v):
        need(v not in visiting,'M97_CYCLIC_CONCEPT_DEPENDENCY')
        if v in done:return
        visiting.add(v)
        for p in tree[v]:visit(p)
        visiting.remove(v);done.add(v)
    for v in names:visit(v)
    for field in ('alternatives','misconceptions'):
        value=d[field];need(type(value) is list and len(value)<=30 and all(type(x) is str and 1<=len(x)<=1000 for x in value),'M97_ANNOTATIONS')
    artifact=d['proof']
    if artifact is None:
        need(not any(c['role']=='theorem' for c in concepts),'M97_THEOREM_WITHOUT_CERTIFICATE')
        proof_status='ILLUSTRATIVE_ONLY'
        proof_digest=None
    else:
        proof=replay_artifact(artifact,brain,root)
        proof_status=proof['disposition'];proof_digest=proof['evidence_sha256']
    return {'schema':SCHEMA,'disposition':'M97_METADATA_VALIDATED','concepts':len(concepts),'dependency_edges':len(edges),
            'proof_status':proof_status,'proof_evidence_sha256':proof_digest,
            'pedagogical_claims_independently_verified':False,
            'source_to_explanation_alignment':'EXTERNALLY_SUPPLIED_UNVERIFIED','new_axioms':0}
