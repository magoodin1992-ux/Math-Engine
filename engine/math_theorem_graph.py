"""ME-F03: source-pinned FOL theorem applicability and conditional reuse.

No assertion from a text search or N/R/H summary becomes an inference rule.
A research theorem must pass its original independent native replay. An
instantiation must separately replay in the target signature; any theorem
premises must themselves follow from the caller's explicit premises.
All database access is read-only; theorem admission remains a separate act.
"""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import sqlite3

from math_goal_ir import compile_goal, digest
from math_cipher.research_goal import TASK
from math_public_contract import _positive_replay

INDEX = 'MATH_ENGINE_THEOREM_GRAPH_V1'
CATALOG_PATH = Path(__file__).resolve().parent / 'knowledge' / 'MATH_ENGINE_THEOREM_GRAPH_V1.json'
LEDGER_PATH = Path(__file__).resolve().parent / 'knowledge' / 'MATH_ENGINE_SHARED_LEDGER.sqlite'
MAX_RECORDS = 64


def validated(native):
    return (type(native) is dict and native.get('result', {}).get('status') == 'PROVED'
            and _positive_replay(native.get('replay')))


def checked_goal(engine, goal, budget):
    """Original native solver, with a second independently invoked checker."""
    response = engine.solve({'schema': TASK, 'goal': goal, 'budget': budget}, learn=False)
    cert = response.get('certificate') if type(response) is dict else None
    replay = engine.verify(cert) if type(cert) is dict else None
    return {'status': ('PROVED' if response.get('result', {}).get('status') == 'PROVED'
                       and _positive_replay(replay) else 'NOT_PROVED'),
            'native_disposition': response.get('disposition'),
            'certificate': cert if cert is not None and _positive_replay(replay) else None,
            'replay': replay, 'frontier': response.get('frontier'),
            'reason': response.get('reason')}


def statement_shape(node):
    """Sort/name-independent but binder/operator-sensitive retrieval key."""
    if node is None:
        return None
    op = node['op']
    if op in ('var','const','true','false'):
        return [op]
    if op in ('fun','pred','add','sub','mul','eq','lt','le','gt','ge'):
        return [op,len(node['args']),[statement_shape(x) for x in node['args']]]
    if op in ('not','neg','cast'):
        return [op,statement_shape(node['arg'])]
    if op in ('forall','exists'):
        return [op,statement_shape(node['guard']),statement_shape(node['body'])]
    if op in ('and','or','implies','iff'):
        return [op,len(node['args']),[statement_shape(x) for x in node['args']]]
    raise ValueError('UNKNOWN_THEOREM_SHAPE')


def shape_fingerprint(node):
    return digest(statement_shape(node))


def _assign(mapping, source, target):
    old = mapping.get(source)
    if old is not None:
        return old == target
    mapping[source] = target
    return True


def match_term(source, target, state, bound):
    if source.get('op') != target.get('op'):
        return False
    op = source['op']
    if op == 'var':
        return (source['name'] in bound and bound[source['name']] == target['name']
                and _assign(state['sorts'], source['sort'], target['sort']))
    if op == 'const':
        return (_assign(state['sorts'], source['sort'], target['sort']) and
                _assign(state['constants'], source['name'], target['name']))
    if op == 'fun':
        return (_assign(state['sorts'], source['sort'], target['sort']) and
                _assign(state['functions'], source['name'], target['name']) and
                len(source['args']) == len(target['args']) and
                all(match_term(a,b,state,bound) for a,b in zip(source['args'],target['args'])))
    return False


def match_formula(source, target, state, bound=None):
    bound = {} if bound is None else bound
    if source.get('op') != target.get('op'):
        return False
    op = source['op']
    if op in ('true','false'):
        return True
    if op == 'pred':
        return (len(source['args']) == len(target['args']) and
                _assign(state['predicates'],source['name'],target['name']) and
                all(match_term(a,b,state,bound) for a,b in zip(source['args'],target['args'])))
    if op == 'eq':
        return all(match_term(a,b,state,bound) for a,b in zip(source['args'],target['args']))
    if op == 'not':
        return match_formula(source['arg'],target['arg'],state,bound)
    if op in ('and','or','implies','iff'):
        return (len(source['args']) == len(target['args']) and
                all(match_formula(a,b,state,bound) for a,b in zip(source['args'],target['args'])))
    if op in ('forall','exists'):
        x,y = source['var'],target['var']
        if not _assign(state['sorts'],x['sort'],y['sort']):
            return False
        inner = dict(bound); inner[x['name']] = y['name']
        a,b = source['guard'],target['guard']
        if (a is None) != (b is None):
            return False
        return ((a is None or match_formula(a,b,state,inner)) and
                match_formula(source['body'],target['body'],state,inner))
    return False


def _match(source, target, state):
    work = deepcopy(state)
    if match_formula(source, target, work):
        return work
    return None


def _complete_symbol_mapping(source, target, state):
    """Unique typed signature completion; never infer a logical premise."""
    a = source['native_backend']['native_task']['goal']['signature']
    b = target['native_backend']['native_task']['goal']['signature']
    for sort in a['sorts']:
        if sort in state['sorts']:
            continue
        compatible = [t for t in b['sorts'] if t not in state['sorts'].values()]
        if len(compatible) != 1:
            return None
        state['sorts'][sort] = compatible[0]
    for kind in ('constants','functions','predicates'):
        for symbol,spec in a[kind].items():
            if symbol in state[kind]:
                continue
            possibilities=[]
            for target_symbol,target_spec in b[kind].items():
                if target_symbol in state[kind].values():
                    continue
                if kind == 'constants':
                    compatible=state['sorts'][spec] == target_spec
                elif kind == 'predicates':
                    compatible=[state['sorts'][x] for x in spec] == target_spec
                else:
                    compatible=([state['sorts'][x] for x in spec['args']] == target_spec['args']
                                and state['sorts'][spec['result']] == target_spec['result'])
                if compatible:
                    possibilities.append(target_symbol)
            if len(possibilities) != 1:
                return None
            state[kind][symbol] = possibilities[0]
    return state


def match_theorem(source, target):
    """Alpha-safe schema mapping plus unique, sort-checked symbol completion.

    A source premise need not appear textually as an input premise: it remains
    an explicit proof obligation, independently discharged by native replay.
    Ambiguous symbol maps are never guessed into proof authority.
    """
    a,b = source['semantics'],target['semantics']
    state = {'sorts':{},'constants':{},'functions':{},'predicates':{}}
    state = _match(a['statement'], b['statement'], state)
    if state is None:
        return None
    choices=list(b['assumptions'].values())
    for premise in a['assumptions'].values():
        matching = next((trial for candidate in choices
                         if (trial := _match(premise,candidate,state)) is not None),None)
        if matching is not None:
            state=matching
    return _complete_symbol_mapping(source,target,state)


def _native_rename(node, mapping):
    if type(node) is not list:
        raise ValueError('BAD_NATIVE_THEOREM_NODE')
    op = node[0]
    if op == 'var':
        return ['var', node[1], mapping['sorts'][node[2]]]
    if op == 'const':
        return ['const',mapping['constants'][node[1]]]
    if op == 'fun':
        return ['fun',mapping['functions'][node[1]],
                [_native_rename(x,mapping) for x in node[2]]]
    if op == 'pred':
        return ['pred',mapping['predicates'][node[1]],
                [_native_rename(x,mapping) for x in node[2]]]
    if op == 'eq':
        return ['eq',_native_rename(node[1],mapping),_native_rename(node[2],mapping)]
    if op in ('top','bot'):
        return list(node)
    if op == 'not':
        return ['not',_native_rename(node[1],mapping)]
    if op in ('and','or','imp'):
        return [op,_native_rename(node[1],mapping),_native_rename(node[2],mapping)]
    if op in ('forall','exists'):
        return [op,_native_rename(node[1],mapping),_native_rename(node[2],mapping)]
    raise ValueError('UNTRUSTED_THEOREM_FORMULA')


def native_alpha_equal(left,right,bound=None):
    """Native FOL alpha-equivalence, respecting binder sort and scope."""
    bound={} if bound is None else bound
    if type(left) is not list or type(right) is not list:
        return False
    if not left or not right:
        return left == right
    if left[0] != right[0]:
        return False
    op=left[0]
    if op == 'var':
        return (left[2] == right[2] and
                (bound[left[1]] == right[1] if left[1] in bound else left[1] == right[1]))
    if op in ('forall','exists'):
        x,y=left[1],right[1]
        if x[0] != 'var' or y[0] != 'var' or x[2] != y[2]:
            return False
        inner=dict(bound);inner[x[1]]=y[1]
        return native_alpha_equal(left[2],right[2],inner)
    if len(left) != len(right):
        return False
    for a,b in zip(left[1:],right[1:]):
        if type(a) is list and type(b) is list:
            # Argument lists contain terms, not a native operator.
            if a and type(a[0]) is list and b and type(b[0]) is list:
                if len(a)!=len(b) or not all(native_alpha_equal(x,y,bound)
                                               for x,y in zip(a,b)):
                    return False
            elif not native_alpha_equal(a,b,bound):
                return False
        elif a != b:
            return False
    return True


def ledger_provenance():
    """Check journal chain in read-only mode, without promoting records."""
    uri = LEDGER_PATH.resolve().as_uri() + '?mode=ro'
    with sqlite3.connect(uri,uri=True) as db:
        if db.execute('PRAGMA integrity_check').fetchone()[0] != 'ok':
            raise ValueError('THEOREM_LEDGER_SQLITE_INTEGRITY')
        if db.execute('PRAGMA foreign_key_check').fetchone():
            raise ValueError('THEOREM_LEDGER_FOREIGN_KEYS')
        meta = dict(db.execute('SELECT key,value FROM meta'))
        rows = db.execute('''SELECT v.revision,v.parent,v.submission_id,v.effect_hash,
                            v.prev_hash,v.event_hash,r.record_id,r.content,r.content_hash,
                            r.namespace,r.address,r.scope,r.mode,r.kind
                            FROM revisions v JOIN records r ON r.revision=v.revision
                            ORDER BY v.revision''').fetchall()
    latest = {}
    prior = '0'*64
    for idx,(rev,parent,sid,eff,prev,event,rid,content,content_hash,
             ns,address,scope,mode,kind) in enumerate(rows,1):
        from hashlib import sha256
        if (rev != idx or parent != idx-1 or prev != prior or
            sha256(content.encode('utf-8')).hexdigest() != eff or
            content_hash != eff or
            rid != 'record:'+digest({'effect':json.loads(content),'revision':rev}) or
            event != digest({'previous':prev,'revision':rev,'submission_id':sid,
                             'effect_hash':eff,'record_id':rid})):
            raise ValueError('THEOREM_LEDGER_CHAIN_UNTRUSTED')
        latest[(ns,address,scope)] = (rev,rid,content_hash,mode,kind)
        prior=event
    if prior != meta.get('head_hash') or len(rows) != int(meta.get('revision',-1)):
        raise ValueError('THEOREM_LEDGER_HEAD_UNTRUSTED')
    return {'journal_revision':len(rows),'head_sha256':prior,
            'native_checked_at_admission_records':sum(1 for rev,rid,h,m,k in latest.values()
                                                       if m == 'NATIVE_CHECKED' and k == 'RESULT'),
            'currently_replayed_as_fol_theorems':0,
            'reason':'NATIVE_LEDGER_RECEIPTS_ARE_NOT_TYPED_FOL_THEOREMS; HISTORICAL_SOURCE_STALENESS_NOT_RECLASSIFIED'}


def retrieve(engine, requested, *, budget=64, catalog_path=CATALOG_PATH):
    """Independent theorem replay, exact schema mapping, checked premises and reuse."""
    result = {'schema':INDEX,'retrieval':'STRUCTURAL_ALPHA_SAFE_TYPED_MATCH_NOT_TEXT_SEARCH',
              'ledger':ledger_provenance(),'matches':[],
              'source_stale_records':[], 'mathematical_disposition':'UNRESOLVED',
              'automatic_theorem_admission':False}
    if requested['native_backend']['native_task'] is None:
        result['reason'] = 'ONLY_EXACT_UNINTERPRETED_CLOSED_FOL_THEOREMS_SUPPORTED'
        return result
    catalog = json.loads(Path(catalog_path).read_text(encoding='utf-8'))
    if type(catalog) is not dict or set(catalog) != {'schema','records'} or catalog['schema'] != INDEX:
        raise ValueError('UNTRUSTED_THEOREM_INDEX_SCHEMA')
    records = catalog['records']
    if type(records) is not list or len(records) > MAX_RECORDS:
        raise ValueError('UNTRUSTED_THEOREM_INDEX_SIZE')
    native_method = next(row for row in engine.capability_manifest() if row['request_schema'] == TASK)
    target_shape = shape_fingerprint(requested['semantics']['statement'])
    result['query_statement_shape_sha256'] = target_shape
    for record in records:
        try:
            if type(record) is not dict or set(record) != {
                'id','source_ir','source_ir_sha256','certificate','certificate_sha256',
                'native_source_sha256','native_checker_sha256','evidence_ref',
                'evidence_sha256','statement_shape_sha256'}:
                raise ValueError('UNTRUSTED_RECORD_SHAPE')
            if (digest(record['source_ir']) != record['source_ir_sha256'] or
                digest(record['certificate']) != record['certificate_sha256']):
                raise ValueError('SOURCE_CERTIFICATE_PIN_MISMATCH')
            if (native_method['source_sha256'] != record['native_source_sha256'] or
                native_method['checker_sha256'] != record['native_checker_sha256']):
                raise ValueError('CHECKER_SOURCE_STALE')
            original = compile_goal(record['source_ir'])
            if shape_fingerprint(original['semantics']['statement']) != record['statement_shape_sha256']:
                raise ValueError('THEOREM_SHAPE_PIN_MISMATCH')
            if record['statement_shape_sha256'] != target_shape:
                continue
            source_task = original['native_backend']['native_task']
            if source_task is None or record['certificate'].get('goal') != source_task['goal']:
                raise ValueError('THEOREM_CERTIFICATE_GOAL_MISMATCH')
            original_check = engine.verify(record['certificate'])
            if not (_positive_replay(original_check) and
                    record['certificate'].get('result',{}).get('status') == 'PROVED'):
                raise ValueError('THEOREM_NOT_INDEPENDENTLY_VERIFIED')
            mapping = match_theorem(original,requested)
            if mapping is None:
                continue
            target_native = requested['native_backend']['native_task']['goal']
            source_native = source_task['goal']
            imported = _native_rename(source_native['statement'],mapping)
            if not native_alpha_equal(imported,target_native['statement']):
                raise ValueError('THEOREM_INSTANTIATION_MISMATCH')
            proven_conditions = []
            for key, premise in source_native['premises'].items():
                inst = _native_rename(premise,mapping)
                checked = checked_goal(engine,{**target_native,'statement':inst},budget)
                proven_conditions.append({'source_name':key,'instantiated':inst,
                                          'status':checked['status'],
                                          'native_disposition':checked['native_disposition'],
                                          'certificate':checked['certificate'],
                                          'replay':checked['replay'],
                                          'resource_frontier':checked['frontier']})
                if checked['status'] != 'PROVED':
                    break
            if len(proven_conditions) != len(source_native['premises']) or any(
                    item['status'] != 'PROVED' for item in proven_conditions):
                result['matches'].append({'id':record['id'], 'status':'SIDE_CONDITIONS_OPEN',
                    'symbol_mapping':mapping,'side_conditions':proven_conditions,
                    'source_ir_sha256':record['source_ir_sha256'],
                    'source_certificate_sha256':record['certificate_sha256']})
                continue
            # Native checker independently proves the renamed instance, so a
            # guessed symbol substitution never becomes an authority by fiat.
            instance = checked_goal(engine,{
                **target_native,
                'premises': {('theorem_side_condition_'+str(i)): _native_rename(p,mapping)
                             for i,p in enumerate(source_native['premises'].values())},
                'statement':imported},budget)
            if instance['status'] != 'PROVED':
                result['matches'].append({'id':record['id'],'status':'INSTANTIATION_UNRESOLVED',
                    'symbol_mapping':mapping,'side_conditions':proven_conditions,
                    'instantiation':instance})
                continue
            # Do not smuggle a candidate theorem into the target premises.
            # The proof-by-lemma remains a checked meta-chain; the final
            # native verifier independently rederives directly from the
            # caller's exact premises. Cross-proof DAGs belong to ME-F04.
            final = checked_goal(engine,target_native,budget)
            status = 'APPLICABLE_REPLAYED' if final['status'] == 'PROVED' else 'UNRESOLVED'
            result['matches'].append({'id':record['id'],'status':status,
                'symbol_mapping':mapping,'side_conditions':proven_conditions,
                'instantiation':instance,'final_replay':final,
                'scope':'CLASSICAL_NONEMPTY_MANY_SORTED_UNINTERPRETED_FOL_ENTAILMENT',
                'composition_scope':'PREMISES_AND_INSTANTIATION_CHECKED; FINAL_REDERIVED_WITHOUT_ADDED_PREMISES; CROSS_PROOF_DAG_OPEN',
                'source_ir_sha256':record['source_ir_sha256'],
                'source_certificate_sha256':record['certificate_sha256'],
                'source_evidence_ref':record['evidence_ref'],
                'source_evidence_sha256':record['evidence_sha256']})
            if status == 'APPLICABLE_REPLAYED':
                result['mathematical_disposition']='PROVED_SCOPED_ENTAILMENT'
        except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError) as exc:
            result['source_stale_records'].append({'id':record.get('id') if type(record) is dict else None,
                                                     'reason':str(exc)[:150]})
    if not result['matches'] and not result['source_stale_records']:
        result['reason'] = 'NO_APPLICABLE_TYPED_THEOREM'
    return result
