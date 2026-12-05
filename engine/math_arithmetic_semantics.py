"""ME-QA-01: separate typed semantic replay, NOT an arithmetic theorem checker.

The source compiler expands definitions and alpha-renames binders. This module
checks the resulting normalized tree against independently stated typing,
scoping, finite-domain guard and arithmetic rules, then reconstructs an
expanded source expression and recompiles it to verify exact roundtripping.
No unbounded arithmetic statement is inferred true or false by this verifier.
"""
from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path
from math_memory_guard import require_ram

RECEIPT = 'MATH_ENGINE_QA01_SEMANTIC_REPLAY_V1'
SEMANTIC_CERT = 'MATH_ENGINE_QA01_SEMANTIC_CERT_V1'
NUMERIC = ('integer','natural','positive_integer','rational')
INTEGRAL = ('integer','natural','positive_integer')

class SemanticReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise SemanticReplayError(message)


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode('utf-8')


def sha(value):
    return hashlib.sha256(encoded(value)).hexdigest()


def denorm_term(term, bound_names=None):
    bound_names = {} if bound_names is None else bound_names
    op = term['op']
    if op == 'var':
        n = term['name']
        return {'op':'var','name':n[2:] if n.startswith('p:') else bound_names[n]}
    if op == 'const':
        return {'op':'const','name':term['name']}
    if op == 'num':
        return {'op':'num','sort':term['sort'],'value':term['value']}
    if op == 'fun':
        return {'op':'fun','name':term['name'],
                'args':[denorm_term(x,bound_names) for x in term['args']]}
    if op == 'cast':
        return {'op':'cast','to':term['to'],'arg':denorm_term(term['arg'],bound_names)}
    if op == 'neg':
        return {'op':'neg','arg':denorm_term(term['arg'],bound_names)}
    if op == 'mod':
        return {'op':'mod','arg':denorm_term(term['arg'],bound_names),'modulus':term['modulus']}
    if op in ('add','sub','mul','div'):
        return {'op':op,'args':[denorm_term(x,bound_names) for x in term['args']]}
    raise SemanticReplayError('ROUNDTRIP_UNKNOWN_TERM:' + str(op))


def denorm_formula(form, bound_names=None):
    bound_names = {} if bound_names is None else bound_names
    op = form['op']
    if op in ('true','false'):
        return {'op':op}
    if op == 'pred':
        return {'op':op,'name':form['name'],
                'args':[denorm_term(x,bound_names) for x in form['args']]}
    if op in ('eq','lt','le','gt','ge','divides','congruent'):
        return {'op':op,'args':[denorm_term(x,bound_names) for x in form['args']],
                **({'modulus':form['modulus']} if op == 'congruent' else {})}
    if op == 'not':
        return {'op':'not','arg':denorm_formula(form['arg'],bound_names)}
    if op in ('and','or','implies','iff'):
        return {'op':op,'args':[denorm_formula(f,bound_names) for f in form['args']]}
    if op in ('forall','exists'):
        domain = form['domain']
        return {'op':op,'var':bound_names[form['var']['name']],
                'sort':form['var']['sort'],
                **({'domain':{'members':[denorm_term(t,bound_names) for t in domain['members']]}}
                   if domain is not None and 'members' in domain else
                   {'domain':{'predicate':domain['predicate']}}
                   if domain is not None else {}),
                'body':denorm_formula(form['body'],bound_names)}
    raise SemanticReplayError('ROUNDTRIP_UNKNOWN_FORMULA:' + str(op))


class Checker:
    def __init__(self, source):
        self.source = source
        self.sorts = source['signature']['sorts']
        self.constants = source['signature']['constants']
        self.functions = source['signature']['functions']
        self.predicates = source['signature']['predicates']
        self.bindings = []
        self.nodes = 0

    def visit(self, depth):
        self.nodes += 1
        if not (self.nodes & 255):
            require_ram()

    def term(self, t, env, depth=0):
        self.visit(depth)
        require(type(t) is dict and type(t.get('op')) is str, 'REPLAY_TERM_SHAPE')
        op = t['op']
        s = t.get('sort')
        require(s in self.sorts, 'REPLAY_TERM_UNDECLARED_SORT')
        kind = self.sorts[s]
        if op == 'var':
            require(set(t)=={'op','name','sort'} and env.get(t['name'])==s,
                    'REPLAY_VAR_SCOPE')
        elif op == 'const':
            require(set(t)=={'op','name','sort'} and self.constants.get(t['name'])==s,
                    'REPLAY_CONST_SORT')
        elif op == 'num':
            x = t.get('value')
            require(set(t)=={'op','value','sort'}, 'REPLAY_NUM_SHAPE')
            if kind == 'rational':
                require(type(x) is list and len(x)==2 and
                        all(type(z) is int for z in x) and x[1]>0 and
                        __import__('math').gcd(x[0],x[1])==1,
                        'REPLAY_RATIONAL_CANONICAL')
            else:
                require(kind in INTEGRAL and type(x) is int and
                        (kind != 'natural' or x>=0) and
                        (kind != 'positive_integer' or x>0),
                        'REPLAY_INTEGER_DOMAIN')
        elif op == 'fun':
            require(set(t)=={'op','name','args','sort'}, 'REPLAY_FUN_SHAPE')
            d = self.functions.get(t['name'])
            require(type(d) is dict and d.get('result')==s and
                    type(t['args']) is list and len(t['args'])==len(d['args']),
                    'REPLAY_FUN_SIGNATURE')
            require([self.term(a,env,depth+1) for a in t['args']]==d['args'],
                    'REPLAY_FUN_ARGS')
        elif op == 'cast':
            require(set(t)=={'op','to','arg','sort'} and t['to']==s,
                    'REPLAY_CAST_SHAPE')
            src = self.term(t['arg'],env,depth+1)
            source_kind = self.sorts[src]
            require((src==s) or
                    (source_kind=='positive_integer' and kind=='natural') or
                    (source_kind in ('natural','positive_integer') and kind=='integer') or
                    (source_kind in INTEGRAL and kind=='rational'),
                    'REPLAY_UNSOUND_CAST')
        elif op == 'neg':
            require(set(t)=={'op','arg','sort'} and kind in ('integer','rational') and
                    self.term(t['arg'],env,depth+1)==s, 'REPLAY_NEG_SORT')
        elif op in ('add','mul','sub','div'):
            require(set(t)=={'op','args','sort'} and type(t['args']) is list and
                    (len(t['args'])==2 if op in ('sub','div') else len(t['args'])>=2),
                    'REPLAY_ARITH_SHAPE')
            require(all(self.term(a,env,depth+1)==s for a in t['args']),
                    'REPLAY_ARITH_SORT')
            allowed = ('integer','rational') if op=='sub' else (
                ('rational',) if op=='div' else NUMERIC)
            require(kind in allowed, 'REPLAY_ARITH_CLOSURE')
            if op=='div':
                divisor = t['args'][1]
                require(divisor['op']=='num' and divisor['value'][0]!=0,
                        'REPLAY_DIVISOR_NONZERO')
        elif op == 'mod':
            require(set(t)=={'op','arg','modulus','sort'} and
                    kind in ('integer','natural') and
                    type(t['modulus']) is int and t['modulus']>0 and
                    self.term(t['arg'],env,depth+1)==s, 'REPLAY_MOD_DOMAIN')
        else:
            raise SemanticReplayError('REPLAY_UNKNOWN_TERM_OP:' + op)
        return s

    def formula(self, f, env, depth=0):
        self.visit(depth)
        require(type(f) is dict and type(f.get('op')) is str, 'REPLAY_FORMULA_SHAPE')
        op = f['op']
        if op in ('true','false'):
            require(set(f)=={'op'}, 'REPLAY_BOOL_SHAPE')
        elif op == 'pred':
            require(set(f)=={'op','name','args'} and type(f['args']) is list and
                    self.predicates.get(f['name']) is not None and
                    [self.term(t,env,depth+1) for t in f['args']]==self.predicates[f['name']],
                    'REPLAY_PREDICATE')
        elif op in ('eq','lt','le','gt','ge','divides','congruent'):
            require(set(f)==({'op','args','modulus'} if op=='congruent' else
                             {'op','args'}) and
                    type(f['args']) is list and len(f['args'])==2,
                    'REPLAY_ATOM_SHAPE')
            a,b = [self.term(t,env,depth+1) for t in f['args']]
            require(a==b, 'REPLAY_COMPARE_SORT')
            if op in ('lt','le','gt','ge'):
                require(self.sorts[a] in NUMERIC, 'REPLAY_ORDER_SORT')
            if op in ('divides','congruent'):
                require(self.sorts[a] in INTEGRAL, 'REPLAY_NUMBER_THEORY_SORT')
                if op=='congruent':
                    require(type(f['modulus']) is int and f['modulus']>0,
                            'REPLAY_MODULUS')
        elif op == 'not':
            require(set(f)=={'op','arg'}, 'REPLAY_NOT_SHAPE')
            self.formula(f['arg'],env,depth+1)
        elif op in ('and','or','implies','iff'):
            require(set(f)=={'op','args'} and type(f['args']) is list and
                    (len(f['args'])==2 if op in ('implies','iff') else
                     len(f['args'])>=2),
                    'REPLAY_CONNECTIVE_SHAPE')
            for sub in f['args']:
                self.formula(sub,env,depth+1)
        elif op in ('forall','exists'):
            require(set(f)=={'op','var','guard','domain','body'} and
                    type(f['var']) is dict and set(f['var'])=={'op','name','sort'}
                    and f['var']['op']=='var', 'REPLAY_QUANTIFIER_SHAPE')
            v,s = f['var']['name'],f['var']['sort']
            require(s in self.sorts and v not in env and v.startswith('b') and
                    v[1:].isdigit() and v not in self.bindings, 'REPLAY_BINDING')
            d = f['domain']
            require(d is None or type(d) is dict, 'REPLAY_DOMAIN_SHAPE')
            self.bindings.append(v)
            inner = dict(env); inner[v]=s
            expected = None
            if d is not None:
                if set(d)=={'members'}:
                    require(type(d['members']) is list,
                            'REPLAY_DOMAIN_MEMBERS')
                    members = d['members']
                    require(all(self.term(t,env,depth+1)==s for t in members),
                            'REPLAY_DOMAIN_LEXICAL_SCOPE')
                    equality = [{'op':'eq','args':[f['var'],t]} for t in members]
                    expected = ({'op':'false'} if not equality else
                                equality[0] if len(equality)==1 else
                                {'op':'or','args':equality})
                elif set(d)=={'predicate'}:
                    require(self.predicates.get(d['predicate'])==[s],
                            'REPLAY_DOMAIN_PREDICATE')
                    expected = {'op':'pred','name':d['predicate'],'args':[f['var']]}
                else:
                    raise SemanticReplayError('REPLAY_DOMAIN_UNSUPPORTED')
            require(f['guard']==expected, 'REPLAY_GUARD_MISMATCH')
            if expected is not None:
                self.formula(expected,inner,depth+1)
            self.formula(f['body'],inner,depth+1)
        else:
            raise SemanticReplayError('REPLAY_UNKNOWN_FORMULA_OP:' + op)


class SourceAlignment:
    """Independent lexical source->normal form derivation.

    In particular, this does NOT call Compiler.parse_term/parse_formula or
    accept its expansions as an oracle. Definitions are substituted using a
    fresh lexical environment; binders get globally distinct canonical IDs.
    The separate Checker above checks the resulting interpreted sorts.
    """
    def __init__(self, source):
        self.signature = source['signature']
        self.definitions = source['definitions']
        self.next_binder = 0
        self.binders = []
        self.expansions = []
        self.nodes = 0

    def visit(self):
        self.nodes += 1
        if not (self.nodes & 255):
            require_ram()

    def term(self, value, env, stack=()):
        self.visit()
        require(type(value) is dict, 'ALIGN_TERM_SHAPE')
        op = value.get('op')
        if op == 'var':
            require(set(value)=={'op','name'} and value['name'] in env,
                    'ALIGN_UNBOUND_VARIABLE')
            return env[value['name']]
        if op == 'const':
            require(set(value)=={'op','name'} and
                    value['name'] in self.signature['constants'], 'ALIGN_CONST')
            return {'op':'const','name':value['name'],
                    'sort':self.signature['constants'][value['name']]}
        if op == 'num':
            require(set(value)=={'op','sort','value'}, 'ALIGN_LITERAL_FIELDS')
            s = value['sort']
            require(s in self.signature['sorts'], 'ALIGN_LITERAL_SORT')
            kind = self.signature['sorts'][s]
            val = value['value']
            if kind == 'rational':
                require(type(val) is list and len(val)==2 and
                        all(type(x) is int for x in val) and val[1]>0,
                        'ALIGN_RATIONAL_LITERAL')
                q = Fraction(val[0],val[1])
                val = [q.numerator,q.denominator]
            else:
                require(kind in INTEGRAL and type(val) is int, 'ALIGN_INTEGER_LITERAL')
            return {'op':'num','sort':s,'value':val}
        if op == 'fun':
            require(set(value)=={'op','name','args'} and type(value['args']) is list,
                    'ALIGN_FUN_FIELDS')
            args = [self.term(x,env,stack) for x in value['args']]
            sym = value['name']
            if sym in self.definitions:
                return self.expand(sym,args,stack,'function')
            require(sym in self.signature['functions'], 'ALIGN_UNKNOWN_FUNCTION')
            return {'op':'fun','name':sym,'args':args,
                    'sort':self.signature['functions'][sym]['result']}
        if op == 'cast':
            require(set(value)=={'op','to','arg'}, 'ALIGN_CAST_FIELDS')
            arg = self.term(value['arg'],env,stack)
            return {'op':'cast','to':value['to'],'arg':arg,'sort':value['to']}
        if op == 'neg':
            require(set(value)=={'op','arg'},'ALIGN_NEG_FIELDS')
            arg = self.term(value['arg'],env,stack)
            return {'op':'neg','arg':arg,'sort':arg['sort']}
        if op == 'mod':
            require(set(value)=={'op','arg','modulus'}, 'ALIGN_MOD_FIELDS')
            arg = self.term(value['arg'],env,stack)
            return {'op':'mod','arg':arg,'modulus':value['modulus'],
                    'sort':arg['sort']}
        if op in ('add','mul','sub','div'):
            require(set(value)=={'op','args'} and type(value['args']) is list and
                    len(value['args'])>=2,'ALIGN_ARITH_FIELDS')
            args = [self.term(x,env,stack) for x in value['args']]
            return {'op':op,'args':args,'sort':args[0]['sort']}
        raise SemanticReplayError('ALIGN_UNKNOWN_TERM:' + str(op))

    def expand(self, symbol, args, stack, kind):
        require(symbol not in stack, 'ALIGN_RECURSIVE_DEFINITION')
        d = self.definitions[symbol]
        require(d['kind']==kind and len(args)==len(d['parameters']),
                'ALIGN_DEFINITION_ARITY_OR_KIND')
        require(all(t['sort']==p['sort'] for t,p in zip(args,d['parameters'])),
                'ALIGN_DEFINITION_SORT')
        self.expansions.append({'name':symbol,'arguments':args,
                                'definition_sha256':sha(d)})
        local = {p['name']:t for p,t in zip(d['parameters'],args)}
        if kind=='function':
            return self.term(d['body'],local,stack+(symbol,))
        return self.formula(d['body'],local,stack+(symbol,))

    def formula(self, value, env, stack=()):
        self.visit()
        require(type(value) is dict,'ALIGN_FORMULA_SHAPE')
        op = value.get('op')
        if op in ('true','false'):
            require(set(value)=={'op'},'ALIGN_TRUTH_FIELDS')
            return {'op':op}
        if op == 'pred':
            require(set(value)=={'op','name','args'} and type(value['args']) is list,
                    'ALIGN_PRED_FIELDS')
            args = [self.term(t,env,stack) for t in value['args']]
            symbol = value['name']
            if symbol in self.definitions:
                return self.expand(symbol,args,stack,'predicate')
            require(symbol in self.signature['predicates'],'ALIGN_UNKNOWN_PREDICATE')
            return {'op':'pred','name':symbol,'args':args}
        if op in ('eq','lt','le','gt','ge','divides','congruent'):
            fields = {'op','args','modulus'} if op=='congruent' else {'op','args'}
            require(set(value)==fields and type(value['args']) is list and
                    len(value['args'])==2,'ALIGN_ATOM_FIELDS')
            return {'op':op,'args':[self.term(t,env,stack) for t in value['args']],
                    **({'modulus':value['modulus']} if op=='congruent' else {})}
        if op == 'not':
            require(set(value)=={'op','arg'},'ALIGN_NOT_FIELDS')
            return {'op':'not','arg':self.formula(value['arg'],env,stack)}
        if op in ('and','or','implies','iff'):
            require(set(value)=={'op','args'} and type(value['args']) is list,
                    'ALIGN_CONNECTIVE_FIELDS')
            return {'op':op,'args':[self.formula(t,env,stack) for t in value['args']]}
        if op in ('forall','exists'):
            require(set(value) in ({'op','var','sort','body'},
                                    {'op','var','sort','domain','body'}),
                    'ALIGN_BINDER_FIELDS')
            name = value['var']; sort = value['sort']
            self.next_binder += 1
            var = {'op':'var','name':'b'+str(self.next_binder),'sort':sort}
            domain = value.get('domain')
            normalized_domain,guard = None,None
            if domain is not None:
                require(type(domain) is dict, 'ALIGN_DOMAIN_FIELDS')
                if set(domain)=={'members'}:
                    require(type(domain['members']) is list,'ALIGN_MEMBER_LIST')
                    # Domain terms use the old environment, BEFORE binding name.
                    terms = [self.term(t,env,stack) for t in domain['members']]
                    equals = [{'op':'eq','args':[var,t]} for t in terms]
                    guard = ({'op':'false'} if not equals else equals[0] if
                             len(equals)==1 else {'op':'or','args':equals})
                    normalized_domain = {'members':terms}
                elif set(domain)=={'predicate'}:
                    normalized_domain = {'predicate':domain['predicate']}
                    guard = {'op':'pred','name':domain['predicate'],'args':[var]}
                else:
                    raise SemanticReplayError('ALIGN_DOMAIN_UNSUPPORTED')
            inner = dict(env); inner[name] = var
            body = self.formula(value['body'],inner,stack)
            self.binders.append({'id':var['name'],'source_name':name,'sort':sort,
                                 'kind':self.signature['sorts'][sort],
                                 'quantifier':op,'guard':guard})
            return {'op':op,'var':var,'guard':guard,
                    'domain':normalized_domain,'body':body}
        raise SemanticReplayError('ALIGN_UNKNOWN_FORMULA:' + str(op))

    def check(self, source,sem):
        env = {name:{'op':'var','name':'p:'+name,'sort':sort}
               for name,sort in source['parameters'].items()}
        assumptions = {name:self.formula(src,env) for name,src in
                       sorted(source['assumptions'].items())}
        statement = self.formula(source['statement'],env)
        require(assumptions==sem['assumptions'] and statement==sem['statement'],
                'ALIGN_SOURCE_TO_NORMALIZED_SEMANTICS_FAILED')
        require(self.expansions==sem['definitions_expanded'],
                'ALIGN_DEFINITION_SUBSTITUTION_FAILED')
        binders = sorted(self.binders,key=lambda b:int(b['id'][1:]))
        require(binders==sem['bound_variables'],'ALIGN_ALPHA_SCOPE_LEDGER_FAILED')
        return {'source_alignment_nodes':self.nodes,
                'source_definition_expansions':len(self.expansions)}


def replay_semantics(source, compiled):
    """Check interpreted IR meaning without making a mathematical proof claim."""
    require(type(source) is dict and type(compiled) is dict,
            'REPLAY_OBJECTS_REQUIRED')
    require(compiled.get('schema')=='MATH_ENGINE_GOAL_IR_COMPILED_V1' and
            compiled.get('source_sha256')==sha(source), 'REPLAY_SOURCE_BINDING')
    sem = compiled.get('semantics')
    require(type(sem) is dict and sem.get('sorts')==source['signature']['sorts'] and
            sem.get('parameters')==source['parameters'], 'REPLAY_SIGNATURE_BINDING')
    require(type(sem.get('assumptions')) is dict and
            set(sem['assumptions'])==set(source['assumptions']),
            'REPLAY_ASSUMPTIONS_BINDING')
    aligned = SourceAlignment(source).check(source,sem)
    check = Checker(source)
    env = {'p:'+n:s for n,s in source['parameters'].items()}
    for key in sorted(sem['assumptions']):
        check.formula(sem['assumptions'][key],env)
    check.formula(sem['statement'],env)
    require(sorted(check.bindings,key=lambda x:int(x[1:]))==
            ['b'+str(i) for i in range(1,len(check.bindings)+1)],
            'REPLAY_BINDER_SEQUENCE')
    ledger = sem['bound_variables']
    require(type(ledger) is list and len(ledger)==len(check.bindings) and
            [v['id'] for v in ledger]==['b'+str(i) for i in range(1,len(ledger)+1)],
            'REPLAY_BINDER_LEDGER')
    require(compiled['native_backend']['native_task'] is None if
            any(v!='uninterpreted' for v in sem['sorts'].values()) else True,
            'REPLAY_ARITHMETIC_MISROUTED')
    # Fresh names must not capture any original source-level parameter, even
    # when the user named a free parameter "b1" or "qa_bound_b1".
    used = set(source['parameters'])
    bound_names = {}
    for record in ledger:
        proposed = 'qa_bound_' + record['id']
        while proposed in used:
            proposed += '_fresh'
        used.add(proposed)
        bound_names[record['id']] = proposed
    expanded = {'schema':'MATH_ENGINE_GOAL_IR_V1',
                'signature':source['signature'], 'definitions':{},
                'parameters':source['parameters'],
                'assumptions':{n:denorm_formula(f,bound_names) for n,f in sem['assumptions'].items()},
                'statement':denorm_formula(sem['statement'],bound_names)}
    from math_goal_ir import compile_goal
    original = compile_goal(source)
    # Binding the WHOLE output also protects the quantifier ledger, the OPEN
    # dependency DAG and backend authority bits from independently rehashed edits.
    require(original==compiled,
            'REPLAY_ORIGINAL_SOURCE_SEMANTIC_MISMATCH')
    recovered = compile_goal(expanded)
    require(recovered['semantics']['statement']==sem['statement'] and
            recovered['semantics']['assumptions']==sem['assumptions'],
            'REPLAY_EXPANDED_SOURCE_ROUNDTRIP_FAILED')
    return {'schema':RECEIPT, 'disposition':'SEMANTIC_ROUNDTRIP_REPLAYED',
            'source_sha256':sha(source),
            'checker_source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'compiler_source_sha256':hashlib.sha256(
                (Path(__file__).resolve().parent/'math_goal_ir.py').read_bytes()).hexdigest(),
            'normalized_sha256':sha({'statement':sem['statement'],
                                     'assumptions':sem['assumptions']}),
            'expanded_roundtrip_sha256':sha(expanded),
            'checked_nodes':check.nodes,
            **aligned,
            'bound_variable_count':len(check.bindings),
            'arithmetic_theorem_proved':False,
            'arithmetic_decision_procedure_executed':False,
            'scope':'EXACT_TYPED_EXPANDED_IR_SEMANTICS_ONLY'}


class GroundUnknown(Exception):
    """A valuation is absent or a domain is infinite/uninterpreted."""


def ground_term(t, valuation):
    """Evaluate a *ground/assigned* arithmetic term with exact integers/Q."""
    op = t['op']
    if op == 'num':
        x = t['value']
        return Fraction(*x) if type(x) is list else x
    if op == 'var':
        if t['name'] not in valuation:
            raise GroundUnknown('UNASSIGNED_VARIABLE')
        return valuation[t['name']]
    if op in ('const','fun'):
        raise GroundUnknown('UNINTERPRETED_SYMBOL')
    if op == 'cast':
        v = ground_term(t['arg'],valuation)
        return Fraction(v) if t['to'] in valuation.get('_rational_sort_labels',()) else v
    if op == 'neg':
        return -ground_term(t['arg'],valuation)
    if op in ('add','mul','sub','div'):
        a = [ground_term(x,valuation) for x in t['args']]
        if op == 'add':
            return sum(a)
        if op == 'mul':
            from math import prod
            return prod(a)
        if op == 'sub':
            return a[0]-a[1]
        return Fraction(a[0],a[1])
    if op == 'mod':
        return ground_term(t['arg'],valuation)%t['modulus']
    raise GroundUnknown('UNSUPPORTED_ARITHMETIC_TERM')


def ground_formula(f, valuation):
    """Three-valued exact evaluation; unbounded quantifiers always UNKNOWN."""
    op = f['op']
    if op in ('true','false'):
        return op == 'true'
    if op in ('eq','lt','le','gt','ge','divides','congruent'):
        try:
            a,b = [ground_term(t,valuation) for t in f['args']]
        except GroundUnknown:
            return None
        if op == 'eq': return a == b
        if op == 'lt': return a < b
        if op == 'le': return a <= b
        if op == 'gt': return a > b
        if op == 'ge': return a >= b
        if op == 'divides': return b == 0 if a == 0 else b%a == 0
        return (a-b)%f['modulus'] == 0
    if op == 'pred':
        return None
    if op == 'not':
        value = ground_formula(f['arg'],valuation)
        return None if value is None else not value
    if op in ('and','or','implies','iff'):
        values = [ground_formula(t,valuation) for t in f['args']]
        if op == 'and':
            return False if False in values else (None if None in values else True)
        if op == 'or':
            return True if True in values else (None if None in values else False)
        if op == 'implies':
            a,b = values
            return True if a is False or b is True else (False if a is True and b is False else None)
        a,b = values
        return None if a is None or b is None else a == b
    if op in ('forall','exists'):
        domain = f['domain']
        if domain is None or 'members' not in domain:
            return None
        try:
            members = [ground_term(t,valuation) for t in domain['members']]
        except GroundUnknown:
            return None
        if not members:
            return op == 'forall'
        values = []
        for v in dict.fromkeys(members):
            inner = dict(valuation)
            inner[f['var']['name']] = v
            values.append(ground_formula(f['body'],inner))
        if op == 'forall':
            return False if False in values else (None if None in values else True)
        return True if True in values else (None if None in values else False)
    raise SemanticReplayError('GROUND_UNKNOWN_FORMULA_OP:' + str(op))


def inspect_ground_formula(source, compiled):
    """Read-only, partial semantic diagnostic; NEVER a proof certificate."""
    replay_semantics(source,compiled)
    value = ground_formula(compiled['semantics']['statement'],
                           {'_rational_sort_labels':tuple(s for s,k in
                            source['signature']['sorts'].items() if k=='rational')})
    return {'schema':'MATH_ENGINE_QA01_GROUND_DIAGNOSTIC_V1',
            'statement_truth_under_closed_finite_evaluation':(
                'UNRESOLVED' if value is None else 'TRUE' if value else 'FALSE'),
            'premises_not_assumed_true':True,
            'not_a_quantifier_elimination_or_universal_proof':True}
