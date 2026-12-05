"""DGR-MU-2: typed structural N/R/H boundary shared by Math Engine and UMERT.

A *representation* layer only. It neither licenses an English sense nor certifies
mathematical statements. Math Engine's existing `core.py`, native solvers and
independent replay checkers remain the mathematical authorities.

Bound variables use de Bruijn indices. Lexical N, occurrence N, mathematical N,
semantic H and evidence/scope identities live in disjoint namespaces. A graph
carries exactly typed operator declarations, source addresses and explicit
unresolved records. Codec inversion preserves the native request verbatim,
without executing it or expanding its proof status.
"""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
import math
import re

SCHEMA = 'MATH_ENGINE_UMERT_SHARED_NRH_V1'
_IDENT = re.compile(r'^[a-z][a-z0-9_-]*:[^\s:][^\s]{0,223}$')
_ATOM = re.compile(r'^[A-Za-z][A-Za-z_0-9.:/-]{0,127}$')
_MAX_DEPTH = 64
_MAX_ENTRIES = 100000
_KIND_PREFIX = {
    'lexeme':'lex:', 'occurrence':'occ:', 'sense':'sense:', 'math_object':'math:',
    'source':'src:', 'scope':'scope:', 'evidence':'evid:', 'open_use':'open:',
    'presentation':'pres:', 'proof':'proof:', 'reading':'read:',
    'quotation':'quote:', 'native_request':'native:', 'frame':'frame:',
    'definition':'def:', 'register':'reg:',
}
_NAMED_TYPES = {
    'lexeme':'Lexeme', 'occurrence':'Occurrence', 'source':'Source',
    'scope':'Scope', 'evidence':'Evidence', 'presentation':'Presentation',
    'proof':'Proof', 'reading':'Reading', 'quotation':'Quotation',
    'native_request':'NativeRequest', 'frame':'Frame', 'definition':'Definition',
    'register':'Register',
}
_MODES = {'STRUCTURAL_ONLY','OBSERVED','OPEN_USE','CANDIDATE',
          'CONDITIONAL','ATTRIBUTED','WARRANTED_SOURCE','NATIVE_OPAQUE'}


class SharedIRError(ValueError):
    pass


def _require(condition, code):
    if not condition:
        raise SharedIRError(code)


def _safe_json(value, depth=0):
    _require(depth <= _MAX_DEPTH, 'RESOURCE_DEPTH_LIMIT')
    if value is None or type(value) in (str, int, bool):
        if type(value) is int:
            _require(abs(value).bit_length() <= 4096, 'RESOURCE_INTEGER_LIMIT')
        return
    if type(value) is float:
        _require(math.isfinite(value), 'NONFINITE_NUMBER')
        return
    if type(value) is list:
        _require(len(value) <= _MAX_ENTRIES, 'RESOURCE_LIST_LIMIT')
        for v in value:
            _safe_json(v, depth+1)
        return
    if type(value) is dict:
        _require(len(value) <= _MAX_ENTRIES and all(type(k) is str for k in value),
                 'INVALID_JSON_OBJECT')
        for v in value.values():
            _safe_json(v, depth+1)
        return
    raise SharedIRError('NON_JSON_VALUE')


def _canonical(value):
    _safe_json(value)
    return json.dumps(value, sort_keys=True, ensure_ascii=False,
                      separators=(',', ':'), allow_nan=False)


def _digest(value):
    return sha256(_canonical(value).encode('utf-8')).hexdigest()


def _id(value, prefix=None):
    _require(type(value) is str and bool(_IDENT.fullmatch(value)), 'BAD_TYPED_ADDRESS')
    if prefix is not None:
        _require(value.startswith(prefix), 'ADDRESS_NAMESPACE_MISMATCH')
    return value


def base(name):
    _require(type(name) is str and bool(_ATOM.fullmatch(name)), 'BAD_BASE_SORT')
    return {'kind':'base', 'name':name}


def function(arg, result):
    return {'kind':'function', 'args':[normalize_type(arg)], 'result':normalize_type(result)}


def normalize_type(t, depth=0):
    _require(depth <= _MAX_DEPTH and type(t) is dict, 'INVALID_TYPE')
    kind = t.get('kind')
    if kind == 'base':
        _require(set(t) == {'kind','name'}, 'BAD_BASE_SHAPE')
        return base(t['name'])
    if kind == 'product' or kind == 'sum':
        _require(set(t) == {'kind','items'} and type(t['items']) is list
                 and 1 <= len(t['items']) <= 64, 'BAD_PRODUCT_OR_SUM')
        return {'kind':kind, 'items':[normalize_type(x,depth+1) for x in t['items']]}
    if kind == 'list':
        _require(set(t) == {'kind','element'}, 'BAD_LIST_TYPE')
        return {'kind':'list','element':normalize_type(t['element'],depth+1)}
    if kind == 'function':
        _require(set(t) == {'kind','args','result'} and type(t['args']) is list
                 and 1 <= len(t['args']) <= 64, 'BAD_FUNCTION_TYPE')
        return {'kind':'function', 'args':[normalize_type(x,depth+1) for x in t['args']],
                'result':normalize_type(t['result'],depth+1)}
    raise SharedIRError('UNKNOWN_TYPE_CONSTRUCTOR')


def _exact(value, keys, code):
    _require(type(value) is dict and set(value) == set(keys), code)


def _declared_kind(graph, address):
    _id(address)
    if address in graph.nodes:
        return graph.nodes[address]['kind']
    if address in graph.higher:
        return 'higher'
    raise SharedIRError('DANGLING_REFERENCE:' + address)


def _declared_type(graph, address):
    _id(address)
    if address in graph.nodes:
        return graph.nodes[address]['type']
    if address in graph.higher:
        return graph.higher[address]['type']
    raise SharedIRError('DANGLING_REFERENCE:' + address)


class SharedNRH:
    """Lossless checked structural graph. There is no automatic admission."""

    def __init__(self):
        self.nodes = {}
        self.relationships = {}
        self.higher = {}
        self.operators = {}
        self.relation_types = {}
        self.roots = []

    def add_node(self, address, kind, typ, payload, *, scope=None, source=None,
                 mode='STRUCTURAL_ONLY'):
        _require(kind in _KIND_PREFIX, 'UNKNOWN_NODE_KIND')
        _id(address, _KIND_PREFIX[kind])
        _require(mode in _MODES, 'BAD_EVIDENCE_MODE')
        normalized = normalize_type(typ)
        if kind in _NAMED_TYPES:
            _require(normalized == base(_NAMED_TYPES[kind]), 'NODE_TYPE_MISMATCH')
        if kind == 'math_object':
            _require(normalized not in (base('Lexeme'),base('Occurrence')),
                     'MATHEMATICAL_OBJECT_IS_NOT_LEXICAL_N')
        if kind == 'open_use':
            _require(mode in {'OPEN_USE','CANDIDATE'}, 'OPEN_USE_MUST_STAY_OPEN')
        if kind == 'native_request':
            _require(mode == 'NATIVE_OPAQUE', 'NATIVE_REQUEST_AUTHORITY_MISMATCH')
        if mode == 'WARRANTED_SOURCE':
            _require(source is not None, 'WARRANT_REQUIRES_SOURCE_ADDRESS')
        _require(type(payload) is dict, 'PAYLOAD_MUST_BE_RECORD')
        _safe_json(payload)
        if scope is not None: _id(scope,'scope:')
        if source is not None: _id(source,'src:')
        record = {'id':address,'kind':kind,'type':normalized,'payload':deepcopy(payload),
                  'scope':scope,'source':source,'mode':mode}
        _require(address not in self.higher, 'N_H_ADDRESS_COLLISION')
        if address in self.nodes:
            _require(self.nodes[address] == record, 'NODE_ADDRESS_COLLISION')
        self.nodes[address] = record
        return address

    def add_relation_type(self, label, subject_kind, object_kind):
        _require(type(label) is str and bool(_ATOM.fullmatch(label)), 'BAD_RELATION_LABEL')
        allowed=set(_KIND_PREFIX)|{'higher'}
        _require(subject_kind in allowed and object_kind in allowed, 'BAD_RELATION_ENDPOINT_KIND')
        value={'label':label,'subject_kind':subject_kind,'object_kind':object_kind}
        if label in self.relation_types:
            _require(self.relation_types[label] == value, 'RELATION_SIGNATURE_COLLISION')
        self.relation_types[label]=value
        return label

    def add_relation(self, address, label, subject, obj, *, source=None,
                     mode='STRUCTURAL_ONLY'):
        _id(address,'rel:')
        _require(label in self.relation_types, 'UNREGISTERED_RELATION')
        _id(subject);_id(obj)
        _require(mode in _MODES, 'BAD_EVIDENCE_MODE')
        if source is not None: _id(source,'src:')
        value={'id':address,'label':label,'subject':subject,'object':obj,
               'source':source,'mode':mode}
        if address in self.relationships:
            _require(self.relationships[address] == value, 'RELATION_ADDRESS_COLLISION')
        self.relationships[address]=value
        return address

    def add_operator(self, address, args, result, *, source=None, mode='STRUCTURAL_ONLY'):
        _id(address,'op:')
        _require(type(args) is list and len(args)<=64, 'BAD_OPERATOR_ARGUMENTS')
        if source is not None: _id(source,'src:')
        _require(mode in _MODES, 'BAD_EVIDENCE_MODE')
        value={'id':address,'args':[normalize_type(x) for x in args],
               'result':normalize_type(result),'source':source,'mode':mode}
        if address in self.operators:
            _require(self.operators[address] == value, 'OPERATOR_COLLISION')
        self.operators[address]=value
        return address

    def add_higher(self, address, op, result_type, arguments=(), *, data=None,
                   scope=None, source=None):
        _id(address,'h:')
        _require(type(op) is str and op in {
            'bound','lambda','apply','pair','project','alternatives','compose',
            'guarded','partial','quote_ref'}, 'UNKNOWN_HIGHER_CONSTRUCTOR')
        _require(type(arguments) in (list,tuple) and len(arguments)<=64, 'BAD_H_ARGUMENTS')
        for arg in arguments: _id(arg)
        if scope is not None:_id(scope,'scope:')
        if source is not None:_id(source,'src:')
        data = {} if data is None else data
        _require(type(data) is dict, 'BAD_H_DATA')
        _safe_json(data)
        value={'id':address,'op':op,'type':normalize_type(result_type),
               'arguments':list(arguments),'data':deepcopy(data),
               'scope':scope,'source':source}
        _require(address not in self.nodes, 'N_H_ADDRESS_COLLISION')
        if address in self.higher:
            _require(self.higher[address] == value, 'H_ADDRESS_COLLISION')
        self.higher[address]=value
        return address

    def add_root(self, address):
        _id(address)
        if address not in self.roots: self.roots.append(address)
        return address

    def validate(self):
        _require(sum(map(len,(self.nodes,self.relationships,self.higher,
                               self.operators,self.relation_types,self.roots))) <= _MAX_ENTRIES,
                 'RESOURCE_RECORD_LIMIT')
        for n in self.nodes.values():
            if n['source'] is not None:
                _require(_declared_kind(self,n['source'])=='source','SOURCE_NOT_SOURCE')
            if n['scope'] is not None:
                _require(_declared_kind(self,n['scope'])=='scope','SCOPE_NOT_SCOPE')
            if n['kind']=='sense':
                lex=n['payload'].get('lexeme')
                _require(_declared_kind(self,lex)=='lexeme','SENSE_WITHOUT_LEXEME')
                val=n['payload'].get('meaning')
                if val is not None:
                    _require(_declared_type(self,val)==n['type'],'SENSE_MEANING_TYPE_MISMATCH')
            if n['kind']=='lexeme':
                form=n['payload'].get('form',n['payload'].get('raw'))
                _require(type(form) is str and bool(form), 'LEXEME_WITHOUT_FORM')
            if n['kind']=='occurrence':
                _require(_declared_kind(self,n['payload'].get('lexeme'))=='lexeme',
                         'OCCURRENCE_WITHOUT_LEXEME')
                span=n['payload'].get('span')
                _require(type(span) is list and len(span)==2
                         and all(type(x) is int and x>=0 for x in span)
                         and span[0] < span[1], 'INVALID_OCCURRENCE_SPAN')
                observed=n['payload'].get('observed_form',n['payload'].get('surface'))
                _require(type(observed) is str and bool(observed),
                         'OCCURRENCE_WITHOUT_SURFACE')
            if n['kind']=='native_request':
                _require(set(n['payload'])=={'address','schema','request','source_sha256'},
                         'BAD_NATIVE_REQUEST_PAYLOAD')
                _require(type(n['payload']['request']) is dict and
                         n['payload']['request'].get('schema')==n['payload']['schema'],
                         'NATIVE_SCHEMA_MISMATCH')
            if n['kind']=='open_use':
                _require('constraints' in n['payload'] and type(n['payload']['constraints']) is list,
                         'OPEN_USE_WITHOUT_CONSTRAINTS')
        for r in self.relationships.values():
            spec=self.relation_types.get(r['label'])
            _require(spec is not None,'UNKNOWN_RELATION_TYPE')
            _require(_declared_kind(self,r['subject'])==spec['subject_kind']
                     and _declared_kind(self,r['object'])==spec['object_kind'],
                     'RELATION_ENDPOINT_TYPE_MISMATCH')
            if r['source'] is not None:
                _require(_declared_kind(self,r['source'])=='source','RELATION_SOURCE_TYPE_MISMATCH')
        for op in self.operators.values():
            if op['source'] is not None:
                _require(_declared_kind(self,op['source'])=='source','OPERATOR_SOURCE_TYPE_MISMATCH')
        for h in self.higher.values():
            if h['scope'] is not None:
                _require(_declared_kind(self,h['scope'])=='scope','H_SCOPE_TYPE_MISMATCH')
            if h['source'] is not None:
                _require(_declared_kind(self,h['source'])=='source','H_SOURCE_TYPE_MISMATCH')
            self._validate_h(h)
        # Every H must belong to an addressable root, and a de Bruijn reference
        # must be typed under *every* binding route where it is used.
        visited=set()
        visiting=set()
        def walk(address, env, depth):
            _require(depth<=_MAX_DEPTH,'RESOURCE_DEPTH_LIMIT')
            if address in self.nodes:return
            h=self.higher.get(address)
            _require(h is not None,'DANGLING_H')
            key=(address,tuple(_canonical(t) for t in env))
            _require(key not in visiting,'CYCLIC_HIGHER_GRAPH')
            if key in visited:return
            visiting.add(key)
            if h['op']=='bound':
                idx=h['data']['index']
                _require(idx<len(env) and env[idx]==h['type'],'UNBOUND_OR_MISTYPED_INDEX')
            child_env=(h['data']['parameter_type'],)+env if h['op']=='lambda' else env
            for arg in h['arguments']:walk(arg,child_env,depth+1)
            visiting.remove(key);visited.add(key)
        # Lexical definitions can point directly to higher-order meanings.
        # Those are semantic roots even if the caller only exports the sense N.
        implicit_roots=[]
        for n in self.nodes.values():
            key={'sense':'meaning','definition':'term','presentation':'designated',
                 'reading':'semantic'}.get(n['kind'])
            value=n['payload'].get(key) if key else None
            if type(value) is str and value in self.higher:
                implicit_roots.append(value)
        for root in self.roots+implicit_roots:walk(root,(),0)
        _require(set(self.higher).issubset({key[0] for key in visited}),
                 'UNROOTED_HIGHER_EXPRESSION')
        # Source and scopes can be kept as detached reference objects;
        # incomplete English packets can have no completed higher expression.
        return True

    def _validate_h(self,h):
        op=h['op']; a=h['arguments']; d=h['data']; t=h['type']
        types=[_declared_type(self,x) for x in a]
        if op=='bound':
            _require(not a and set(d)=={'index'} and type(d['index']) is int
                     and d['index']>=0,'BAD_BOUND_INDEX')
        elif op=='lambda':
            _require(len(a)==1 and set(d)=={'parameter_type'},'BAD_LAMBDA')
            param=normalize_type(d['parameter_type'])
            _require(param==d['parameter_type'] and t==function(param,types[0]),
                     'LAMBDA_TYPE_MISMATCH')
        elif op=='apply':
            _require(len(a)==2 and not d,'BAD_APPLICATION')
            _require(types[0]==function(types[1],t),'APPLICATION_TYPE_MISMATCH')
        elif op=='pair':
            _require(len(a)>=1 and not d and t=={'kind':'product','items':types},
                     'PAIR_TYPE_MISMATCH')
        elif op=='project':
            _require(len(a)==1 and set(d)=={'index'} and type(d['index']) is int,
                     'BAD_PROJECTION')
            _require(types[0]['kind']=='product' and 0<=d['index']<len(types[0]['items'])
                     and t==types[0]['items'][d['index']], 'PROJECTION_TYPE_MISMATCH')
        elif op=='alternatives':
            _require(len(a)>=1 and set(d) in (set(),{'choice_tags'}) and
                     all(x==t for x in types),
                     'ALTERNATIVE_TYPE_MISMATCH')
            if d:
                tags=d['choice_tags']
                _require(type(tags) is list and len(tags)==len(a) and
                         len(set(tags))==len(tags) and
                         all(_declared_kind(self,x)=='reading' for x in tags),
                         'UNLICENSED_OR_COLLAPSED_READING_TAGS')
        elif op=='compose':
            _require(set(d)=={'operator'} and d['operator'] in self.operators,
                     'UNREGISTERED_OPERATOR')
            decl=self.operators[d['operator']]
            _require(types==decl['args'] and t==decl['result'],
                     'COMPOSITION_SIGNATURE_MISMATCH')
        elif op=='guarded':
            _require(len(a)==2 and not d and types[0]==base('Bool3')
                     and types[1]==t,'GUARDED_TYPE_MISMATCH')
        elif op=='partial':
            _require(len(a)==1 and set(d)=={'reason'} and
                     type(d['reason']) is str and bool(d['reason']) and types[0]==t,
                     'PARTIAL_TYPE_MISMATCH')
        elif op=='quote_ref':
            _require(len(a)==1 and not d and
                     _declared_kind(self,a[0])=='quotation' and t==base('Quotation'),
                     'QUOTE_REFERENCE_TYPE_MISMATCH')

    def snapshot(self):
        self.validate()
        return {'schema':SCHEMA,
                'nodes':[deepcopy(self.nodes[x]) for x in sorted(self.nodes)],
                'relations':[deepcopy(self.relationships[x]) for x in sorted(self.relationships)],
                'higher':[deepcopy(self.higher[x]) for x in sorted(self.higher)],
                'operators':[deepcopy(self.operators[x]) for x in sorted(self.operators)],
                'relation_types':[deepcopy(self.relation_types[x]) for x in sorted(self.relation_types)],
                'roots':sorted(self.roots)}

    def serialize(self):
        return _canonical(self.snapshot())

    def fingerprint(self):
        return _digest(self.snapshot())

    @classmethod
    def from_snapshot(cls, payload):
        _exact(payload,('schema','nodes','relations','higher','operators','relation_types','roots'),
               'BAD_SHARED_SNAPSHOT_SHAPE')
        _require(payload['schema']==SCHEMA, 'SHARED_SCHEMA_MISMATCH')
        for field in ('nodes','relations','higher','operators','relation_types','roots'):
            _require(type(payload[field]) is list, 'INVALID_SNAPSHOT_SECTION')
        graph=cls()
        for row in payload['nodes']:
            _exact(row,('id','kind','type','payload','scope','source','mode'), 'BAD_NODE_RECORD')
            graph.add_node(row['id'],row['kind'],row['type'],row['payload'],
                           scope=row['scope'],source=row['source'],mode=row['mode'])
        for row in payload['relation_types']:
            _exact(row,('label','subject_kind','object_kind'),'BAD_RELATION_TYPE_RECORD')
            graph.add_relation_type(row['label'],row['subject_kind'],row['object_kind'])
        for row in payload['operators']:
            _exact(row,('id','args','result','source','mode'),'BAD_OPERATOR_RECORD')
            graph.add_operator(row['id'],row['args'],row['result'],
                               source=row['source'],mode=row['mode'])
        for row in payload['higher']:
            _exact(row,('id','op','type','arguments','data','scope','source'),'BAD_H_RECORD')
            graph.add_higher(row['id'],row['op'],row['type'],row['arguments'],
                             data=row['data'],scope=row['scope'],source=row['source'])
        for row in payload['relations']:
            _exact(row,('id','label','subject','object','source','mode'),'BAD_R_RECORD')
            graph.add_relation(row['id'],row['label'],row['subject'],row['object'],
                               source=row['source'],mode=row['mode'])
        for root in payload['roots']:graph.add_root(root)
        _require(graph.snapshot()==payload, 'NONCANONICAL_OR_DUPLICATED_GRAPH')
        return graph

    @classmethod
    def deserialize(cls, data):
        _require(type(data) is str,'INVALID_SERIALIZED_GRAPH')
        try:payload=json.loads(data)
        except (ValueError,TypeError) as exc:raise SharedIRError('INVALID_JSON') from exc
        _require(_canonical(payload)==data, 'NONCANONICAL_ENCODING')
        return cls.from_snapshot(payload)


def beta_instantiate(graph, abstraction, argument):
    """Pure, typed, capture-avoiding beta substitution on closed argument.

    Produces a fresh *structural* graph and root, never a mathematical theorem.
    De Bruijn indices implement binder renaming; a valid closed argument cannot
    capture an outer binder when inserted under nested lambdas.
    """
    _require(isinstance(graph,SharedNRH),'NOT_SHARED_GRAPH')
    graph.validate()
    lam=graph.higher.get(abstraction)
    _require(lam is not None and lam['op']=='lambda','NOT_AN_ABSTRACTION')
    _require(_declared_type(graph,argument)==lam['data']['parameter_type'],
             'BETA_ARGUMENT_TYPE_MISMATCH')

    def closed(ref, depth=0):
        if ref in graph.nodes:return True
        h=graph.higher.get(ref)
        _require(h is not None,'DANGLING_H')
        if h['op']=='bound':return h['data']['index']<depth
        next_depth=depth+1 if h['op']=='lambda' else depth
        return all(closed(child,next_depth) for child in h['arguments'])
    _require(closed(argument),'BETA_ARGUMENT_HAS_FREE_BINDER')
    out=SharedNRH.from_snapshot(graph.snapshot())

    def intern(proto, children, data=None):
        payload=proto['data'] if data is None else data
        content={'op':proto['op'],'type':proto['type'],'arguments':children,
                 'data':payload,'scope':proto['scope'],'source':proto['source']}
        address='h:mu2:'+_digest(content)
        out.add_higher(address,proto['op'],proto['type'],children,data=payload,
                       scope=proto['scope'],source=proto['source'])
        return address

    def substitute(ref, depth=0):
        if ref in out.nodes:return ref
        h=out.higher[ref]
        if h['op']=='bound':
            index=h['data']['index']
            if index==depth:
                # The argument is closed; no binder shifting is required.
                return argument
            if index>depth:
                return intern(h,[],{'index':index-1})
            return ref
        next_depth=depth+1 if h['op']=='lambda' else depth
        children=[substitute(x,next_depth) for x in h['arguments']]
        if children==h['arguments']:return ref
        return intern(h,children)

    result=substitute(lam['arguments'][0])
    out.add_root(result)
    out.validate()
    return out,result


def encode_native_request(task, registry):
    """Typed *opaque* embedding: preservation, not new execution authority."""
    _require(type(task) is dict,'INVALID_NATIVE_TASK')
    _safe_json(task)
    entry=registry.request(task)
    payload={'address':entry.address,'schema':entry.request_schema,
             'source_sha256':entry.source_hash,'request':deepcopy(task)}
    address='native:'+_digest(payload)
    graph=SharedNRH()
    graph.add_node(address,'native_request',base('NativeRequest'),payload,
                   mode='NATIVE_OPAQUE')
    graph.add_root(address)
    graph.validate()
    return graph


def decode_native_request(graph, registry, address):
    """Checked left inverse, including source authority and exact JSON fields."""
    _require(isinstance(graph,SharedNRH),'NOT_SHARED_GRAPH')
    graph.validate();_id(address,'native:')
    item=graph.nodes.get(address)
    _require(item is not None and item['kind']=='native_request',
             'NOT_NATIVE_REQUEST')
    payload=item['payload']
    _require(address=='native:'+_digest(payload), 'TAMPERED_NATIVE_COMMITMENT')
    entry=registry.by_address(payload['address'])
    _require(payload['schema']==entry.request_schema and
             payload['source_sha256']==entry.source_hash, 'STALE_OR_WRONG_NATIVE_AUTHORITY')
    _require(payload['request'].get('schema')==entry.request_schema,
             'NATIVE_REQUEST_SCHEMA_MISMATCH')
    return deepcopy(payload['request'])


def encode_math_cipher_record(record):
    """Embed a *validated* existing G1 Math Cipher record, without asserting it."""
    from .core import _check
    _check(record)
    address='math:core:'+record['record_id'].split(':')[-1]
    graph=SharedNRH()
    graph.add_node(address,'math_object',base('MathCipherRecord'),
                   {'record':deepcopy(record)},mode='STRUCTURAL_ONLY')
    graph.add_root(address)
    graph.validate()
    return graph


def decode_math_cipher_record(graph,address):
    """Lossless inversion after revalidating the original G1 identity pins."""
    from .core import _check
    _require(isinstance(graph,SharedNRH),'NOT_SHARED_GRAPH')
    graph.validate();_id(address,'math:core:')
    item=graph.nodes.get(address)
    _require(item is not None and item['kind']=='math_object' and
             item['type']==base('MathCipherRecord') and
             set(item['payload'])=={'record'}, 'NOT_MATH_CIPHER_RECORD')
    record=deepcopy(item['payload']['record'])
    _check(record)
    _require(address=='math:core:'+record['record_id'].split(':')[-1],
             'TAMPERED_MATH_CIPHER_ADDRESS')
    return record
