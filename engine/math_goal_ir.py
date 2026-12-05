"""ME-F02: faithful typed mathematical-goal IR and backward obligation compiler.

This is a compiler, not a new mathematical inference engine. A subset of
uninterpreted many-sorted first-order logic is translated into the existing
native theorem operation. Interpreted arithmetic remains explicitly pending
until a scope-preserving native arithmetic translation exists.
"""
from __future__ import annotations
import hashlib
import json
from math_memory_guard import require_ram

IR = 'MATH_ENGINE_GOAL_IR_V1'
COMPILED = 'MATH_ENGINE_GOAL_IR_COMPILED_V1'
KINDS = {'uninterpreted', 'integer', 'rational', 'natural', 'positive_integer'}
ARITHMETIC = KINDS - {'uninterpreted'}


class GoalIRError(ValueError):
    pass


def need(test, why):
    if not test:
        raise GoalIRError(why)


def exact(obj, keys, why):
    need(type(obj) is dict and set(obj) == set(keys), why)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


def digest(obj):
    return hashlib.sha256(canonical(obj).encode('utf-8')).hexdigest()


def name(text):
    return (type(text) is str and bool(text) and text.isascii()
            and text.isidentifier() and not text.startswith('__'))


class Compiler:
    def __init__(self, source):
        exact(source, {'schema', 'signature', 'definitions', 'parameters', 'assumptions', 'statement'}, 'IR_ROOT_FIELDS')
        need(source['schema'] == IR, 'IR_SCHEMA')
        require_ram()
        self.source = source
        sig = source['signature']
        exact(sig, {'sorts', 'constants', 'functions', 'predicates'}, 'IR_SIGNATURE_FIELDS')
        sorts = sig['sorts']
        need(type(sorts) is dict and bool(sorts) and
             all(name(k) and v in KINDS for k, v in sorts.items()), 'IR_SORTS')
        self.sorts = dict(sorts)
        self.constants = sig['constants']
        self.functions = sig['functions']
        self.predicates = sig['predicates']
        self.definitions = source['definitions']
        self.parameters = source['parameters']
        self.assumptions = source['assumptions']
        need(all(type(v) is dict for v in (self.constants, self.functions, self.predicates,
                                          self.definitions, self.parameters, self.assumptions)), 'IR_MAPS')
        need(all(name(n) and s in sorts for n, s in self.constants.items()), 'IR_CONSTANT_SIGNATURE')
        need(all(name(n) and type(v) is list and all(s in sorts for s in v)
                 for n, v in self.predicates.items()), 'IR_PREDICATE_SIGNATURE')
        for n, v in self.functions.items():
            need(name(n), 'IR_FUNCTION_NAME')
            exact(v, {'args', 'result'}, 'IR_FUNCTION_DECL')
            need(type(v['args']) is list and all(s in sorts for s in v['args']) and
                 v['result'] in sorts, 'IR_FUNCTION_SIGNATURE')
        need(not (set(self.constants) & set(self.functions) or
                  set(self.constants) & set(self.predicates) or
                  set(self.functions) & set(self.predicates)), 'IR_SYMBOL_CONFLICT')
        need(len(set(self.predicates) & set(self.definitions)) == 0 and
             len(set(self.functions) & set(self.definitions)) == 0, 'IR_DEFINITION_CONFLICT')
        need(all(name(n) and s in sorts for n, s in self.parameters.items()), 'IR_PARAMETERS')
        need(all(name(n) and type(f) is dict for n, f in self.assumptions.items()), 'IR_ASSUMPTIONS')
        for n, d in self.definitions.items():
            need(name(n), 'IR_DEFINITION_NAME')
            exact(d, {'kind', 'parameters', 'body', 'result'}, 'IR_DEFINITION_DECL')
            need(d['kind'] in ('function', 'predicate') and type(d['parameters']) is list and
                 type(d['body']) is dict, 'IR_DEFINITION_KIND')
            need((d['result'] is None) if d['kind'] == 'predicate' else d['result'] in sorts,
                 'IR_DEFINITION_RESULT')
            need(all(type(p) is dict and set(p) == {'name', 'sort'} and
                     name(p['name']) and p['sort'] in sorts for p in d['parameters']), 'IR_DEFINITION_PARAMS')
            need(len({p['name'] for p in d['parameters']}) == len(d['parameters']),
                 'IR_DEFINITION_DUPLICATE_PARAM')
        need(not (set(self.constants) & set(self.parameters)), 'IR_PARAMETER_CONSTANT_CONFLICT')
        self.counter = 0
        self.visits = 0
        self.expansions = []
        self.binders = []
        self.guards = []
        self.fol_compatible = all(kind == 'uninterpreted' for kind in sorts.values())

    def visit(self, depth):
        self.visits += 1
        if not (self.visits & 255):
            require_ram()

    def is_numeric(self, sort):
        return self.sorts[sort] in ARITHMETIC

    def parse_term(self, value, env, depth=0, stack=()):
        self.visit(depth)
        need(type(value) is dict and type(value.get('op')) is str, 'IR_TERM')
        op = value['op']
        if op == 'var':
            exact(value, {'op', 'name'}, 'IR_VAR_FIELDS')
            need(value['name'] in env, 'IR_UNBOUND_VARIABLE:' + str(value['name']))
            return dict(env[value['name']])
        if op == 'const':
            exact(value, {'op', 'name'}, 'IR_CONST_FIELDS')
            need(value['name'] in self.constants, 'IR_UNDECLARED_CONSTANT')
            return {'op': 'const', 'name': value['name'], 'sort': self.constants[value['name']]}
        if op == 'num':
            exact(value, {'op', 'sort', 'value'}, 'IR_NUM_FIELDS')
            s = value['sort']
            need(s in self.sorts and self.is_numeric(s), 'IR_NUMERIC_SORT')
            kind = self.sorts[s]
            x = value['value']
            if kind == 'rational':
                need(type(x) is list and len(x) == 2 and all(type(i) is int for i in x)
                     and x[1] > 0, 'IR_RATIONAL_LITERAL')
                from fractions import Fraction
                v = Fraction(x[0], x[1]); x = [v.numerator, v.denominator]
            else:
                need(type(x) is int, 'IR_INTEGER_LITERAL')
                need(kind != 'natural' or x >= 0, 'IR_NATURAL_LITERAL')
                need(kind != 'positive_integer' or x > 0, 'IR_POSITIVE_LITERAL')
            return {'op': 'num', 'value': x, 'sort': s}
        if op in ('fun', 'pred'):
            need(op == 'fun', 'IR_PREDICATE_IS_NOT_TERM')
            exact(value, {'op', 'name', 'args'}, 'IR_FUN_FIELDS')
            sym = value['name']; need(type(value['args']) is list, 'IR_FUN_ARGS')
            args = [self.parse_term(x, env, depth+1, stack) for x in value['args']]
            if sym in self.definitions:
                d = self.definitions[sym]
                need(d['kind'] == 'function', 'IR_DEF_KIND_MISMATCH')
                return self.expand(sym, args, env, depth, stack)
            need(sym in self.functions, 'IR_UNDECLARED_FUNCTION')
            sig = self.functions[sym]
            need([a['sort'] for a in args] == sig['args'], 'IR_FUNCTION_TYPE')
            return {'op': 'fun', 'name': sym, 'args': args, 'sort': sig['result']}
        if op == 'cast':
            exact(value, {'op', 'to', 'arg'}, 'IR_CAST_FIELDS')
            arg = self.parse_term(value['arg'], env, depth+1, stack)
            src = self.sorts[arg['sort']]
            target = value['to']
            need(target in self.sorts, 'IR_CAST_TARGET')
            dst = self.sorts[target]
            need((src == dst and arg['sort'] == target) or
                 (src == 'positive_integer' and dst == 'natural') or
                 (src in ('natural', 'positive_integer') and dst == 'integer') or
                 (src in ('integer', 'natural', 'positive_integer') and dst == 'rational'),
                 'IR_INVALID_COERCION')
            return {'op': 'cast', 'to': target, 'arg': arg, 'sort': target}
        if op == 'neg':
            exact(value, {'op', 'arg'}, 'IR_NEG_FIELDS')
            arg = self.parse_term(value['arg'], env, depth+1, stack)
            need(self.sorts[arg['sort']] in ('integer', 'rational'), 'IR_NEG_SORT')
            return {'op': 'neg', 'arg': arg, 'sort': arg['sort']}
        if op in ('add', 'mul', 'sub'):
            exact(value, {'op', 'args'}, 'IR_ARITH_FIELDS')
            need(type(value['args']) is list and
                 (len(value['args']) == 2 if op == 'sub' else len(value['args']) >= 2),
                 'IR_ARITH_ARITY')
            args = [self.parse_term(x, env, depth+1, stack) for x in value['args']]
            sort = args[0]['sort']
            permitted = ('integer', 'rational') if op == 'sub' else (
                'integer', 'rational', 'natural', 'positive_integer')
            need(self.sorts[sort] in permitted and
                 all(arg['sort'] == sort for arg in args), 'IR_ARITH_TYPE')
            return {'op': op, 'args': args, 'sort': sort}
        if op == 'mod':
            exact(value, {'op', 'arg', 'modulus'}, 'IR_MOD_FIELDS')
            arg = self.parse_term(value['arg'], env, depth+1, stack)
            modulus = value['modulus']
            need(self.sorts[arg['sort']] in ('integer', 'natural') and
                 type(modulus) is int and modulus > 0, 'IR_MOD_DOMAIN')
            return {'op': 'mod', 'arg': arg, 'modulus': modulus, 'sort': arg['sort']}
        if op == 'div':
            exact(value, {'op', 'args'}, 'IR_DIV_FIELDS')
            need(type(value['args']) is list and len(value['args']) == 2, 'IR_DIV_ARITY')
            a, b = [self.parse_term(t, env, depth+1, stack) for t in value['args']]
            need(a['sort'] == b['sort'] and self.sorts[a['sort']] == 'rational', 'IR_DIV_SORT')
            # Only constant nonzero divisors have total, exact semantics in this IR.
            # Variable-denominator arithmetic needs separately checked nonzero guards.
            need(b['op'] == 'num' and b['value'][0] != 0, 'IR_DIV_REQUIRES_NONZERO_CONSTANT')
            return {'op': 'div', 'args': [a, b], 'sort': a['sort']}
        raise GoalIRError('IR_UNKNOWN_TERM_OP:' + op)

    def expand(self, sym, args, env, depth, stack):
        need(sym not in stack, 'IR_RECURSIVE_DEFINITION:' + sym)
        d = self.definitions[sym]
        params = d['parameters']
        need(len(args) == len(params) and all(a['sort'] == p['sort']
             for a, p in zip(args, params)), 'IR_DEFINITION_TYPE')
        self.expansions.append({'name': sym, 'arguments': args,
                                'definition_sha256': digest(d)})
        inner = dict(zip((p['name'] for p in params), args))
        if d['kind'] == 'predicate':
            return self.parse_formula(d['body'], inner, depth+1, stack+(sym,))
        term = self.parse_term(d['body'], inner, depth+1, stack+(sym,))
        need(term['sort'] == d['result'], 'IR_DEFINITION_RESULT_TYPE')
        return term

    def parse_formula(self, value, env, depth=0, stack=()):
        self.visit(depth)
        need(type(value) is dict and type(value.get('op')) is str, 'IR_FORMULA')
        op = value['op']
        if op in ('true', 'false'):
            exact(value, {'op'}, 'IR_TRUTH_FIELDS')
            return {'op': op}
        if op == 'pred':
            exact(value, {'op', 'name', 'args'}, 'IR_PRED_FIELDS')
            sym = value['name']; need(type(value['args']) is list, 'IR_PRED_ARGS')
            args = [self.parse_term(t, env, depth+1, stack) for t in value['args']]
            if sym in self.definitions:
                need(self.definitions[sym]['kind'] == 'predicate', 'IR_DEF_KIND_MISMATCH')
                return self.expand(sym, args, env, depth, stack)
            need(sym in self.predicates and [a['sort'] for a in args] == self.predicates[sym],
                 'IR_PREDICATE_TYPE')
            return {'op': 'pred', 'name': sym, 'args': args}
        if op in ('eq', 'lt', 'le', 'gt', 'ge'):
            exact(value, {'op', 'args'}, 'IR_COMPARE_FIELDS')
            need(type(value['args']) is list and len(value['args']) == 2, 'IR_COMPARE_ARITY')
            a, b = (self.parse_term(t, env, depth+1, stack) for t in value['args'])
            need(a['sort'] == b['sort'], 'IR_COMPARE_TYPE')
            if op != 'eq':
                need(self.is_numeric(a['sort']), 'IR_ORDER_NONNUMERIC')
            return {'op': op, 'args': [a, b]}
        if op in ('congruent', 'divides'):
            fields = {'op', 'args', 'modulus'} if op == 'congruent' else {'op', 'args'}
            exact(value, fields, 'IR_NUMBER_THEORY_FIELDS')
            need(type(value['args']) is list and len(value['args']) == 2,
                 'IR_NUMBER_THEORY_ARITY')
            a, b = [self.parse_term(t, env, depth+1, stack) for t in value['args']]
            need(a['sort'] == b['sort'] and
                 self.sorts[a['sort']] in ('integer','natural','positive_integer'),
                 'IR_NUMBER_THEORY_SORT')
            if op == 'congruent':
                m = value['modulus']
                need(type(m) is int and m > 0, 'IR_CONGRUENCE_MODULUS')
                return {'op': op, 'args': [a,b], 'modulus': m}
            return {'op': op, 'args': [a,b]}
        if op == 'not':
            exact(value, {'op', 'arg'}, 'IR_NOT_FIELDS')
            return {'op': 'not', 'arg': self.parse_formula(value['arg'], env, depth+1, stack)}
        if op in ('and', 'or', 'implies', 'iff'):
            exact(value, {'op', 'args'}, 'IR_LOGICAL_FIELDS')
            need(type(value['args']) is list and
                 (len(value['args']) == 2 if op in ('implies','iff') else len(value['args']) >= 2),
                 'IR_LOGICAL_ARITY')
            return {'op': op, 'args': [self.parse_formula(f, env, depth+1, stack)
                                      for f in value['args']]}
        if op in ('forall', 'exists'):
            need(set(value) in ({'op','var','sort','body'}, {'op','var','sort','domain','body'}),
                 'IR_BINDER_FIELDS')
            v, s = value['var'], value['sort']
            need(name(v) and s in self.sorts, 'IR_BINDER')
            self.counter += 1
            newvar = {'op': 'var', 'name': 'b' + str(self.counter), 'sort': s}
            inner = dict(env); inner[v] = newvar
            domain = value.get('domain')
            guard = None
            if domain is not None:
                need(type(domain) is dict, 'IR_DOMAIN')
                if set(domain) == {'members'}:
                    need(type(domain['members']) is list,
                         'IR_DOMAIN_MEMBERS')
                    # Membership set expressions are evaluated in the OUTER scope.
                    # The newly bound variable cannot define its own domain.
                    terms = [self.parse_term(t, env, depth+1, stack) for t in domain['members']]
                    need(all(t['sort'] == s for t in terms), 'IR_DOMAIN_MEMBERS_TYPE')
                    equality = [{'op':'eq','args':[newvar,t]} for t in terms]
                    guard = ({'op':'false'} if not equality else equality[0] if len(equality) == 1
                             else {'op':'or','args':equality})
                elif set(domain) == {'predicate'}:
                    p = domain['predicate']
                    need(p in self.predicates and self.predicates[p] == [s], 'IR_DOMAIN_PREDICATE_TYPE')
                    guard = {'op':'pred','name':p,'args':[newvar]}
                else:
                    raise GoalIRError('IR_DOMAIN_UNSUPPORTED')
            body = self.parse_formula(value['body'], inner, depth+1, stack)
            self.binders.append({'id': newvar['name'], 'source_name': v, 'sort': s,
                                 'kind': self.sorts[s], 'quantifier': op,
                                 'guard': guard})
            normalized_domain = None
            if domain is not None:
                normalized_domain = ({'members': terms} if 'members' in domain else
                                     {'predicate': domain['predicate']})
            return {'op': op, 'var': newvar, 'guard': guard, 'domain': normalized_domain,
                    'body': body}
        raise GoalIRError('IR_UNKNOWN_FORMULA_OP:' + op)

    def contains_arithmetic(self, node):
        if type(node) is dict:
            if node.get('op') in ('num','cast','neg','add','mul','sub','div','mod',
                                  'lt','le','gt','ge','divides','congruent'):
                return True
            return any(self.contains_arithmetic(v) for v in node.values())
        if type(node) is list:
            return any(self.contains_arithmetic(v) for v in node)
        return False

    def native_term(self, term):
        op = term['op']
        if op == 'var': return ['var', term['name'], term['sort']]
        if op == 'const': return ['const', term['name']]
        if op == 'fun': return ['fun', term['name'], [self.native_term(x) for x in term['args']]]
        raise GoalIRError('IR_NONFOL_TERM')

    def native_formula(self, form):
        op = form['op']
        if op == 'true': return ['top']
        if op == 'false': return ['bot']
        if op == 'pred': return ['pred', form['name'], [self.native_term(x) for x in form['args']]]
        if op == 'eq': return ['eq', *[self.native_term(x) for x in form['args']]]
        if op == 'not': return ['not', self.native_formula(form['arg'])]
        if op in ('and', 'or', 'implies', 'iff'):
            parts = [self.native_formula(x) for x in form['args']]
            if op == 'iff':
                return ['and', ['imp', parts[0], parts[1]], ['imp', parts[1], parts[0]]]
            opname = 'imp' if op == 'implies' else op
            current = parts[0]
            for p in parts[1:]: current = [opname, current, p]
            return current
        if op in ('forall', 'exists'):
            body = self.native_formula(form['body'])
            if form['guard'] is not None:
                guard = self.native_formula(form['guard'])
                body = ['imp', guard, body] if op == 'forall' else ['and', guard, body]
            return [op, self.native_term(form['var']), body]
        raise GoalIRError('IR_NONFOL_FORMULA')

    def open_parameters(self, value):
        if type(value) is dict:
            if value.get('op') == 'var' and value.get('name','').startswith('p:'):
                return True
            return any(self.open_parameters(v) for v in value.values())
        if type(value) is list:
            return any(self.open_parameters(v) for v in value)
        return False

    def obligations(self, form):
        nodes = []
        def add(kind, target, children=(), **fields):
            index = 'O' + str(len(nodes)+1)
            nodes.append({'id': index, 'kind': kind, 'target': target,
                          'depends_on': list(children), 'status': 'OPEN', **fields})
            return index
        def walk(f, assumptions=()):
            op = f['op']
            if op in ('forall', 'exists'):
                v = f['var']
                if op == 'forall':
                    inner = walk(f['body'], assumptions+(f['guard'],) if f['guard'] else assumptions)
                    return add('UNIVERSAL_ARBITRARY_ELEMENT', f, [inner],
                               binder=v, domain_guard=f['guard'],
                               proof_condition='PROVE_BODY_FOR_ARBITRARY_DOMAIN_ELEMENT')
                membership = add('WITNESS_DOMAIN_MEMBERSHIP', f['guard'], [], binder=v) if f['guard'] else None
                inner = walk(f['body'], assumptions)
                return add('EXISTENTIAL_WITNESS', f, ([membership] if membership else [])+[inner],
                           binder=v, domain_guard=f['guard'],
                           proof_condition='CONSTRUCT_WITNESS_AND_VERIFY_MEMBERSHIP_AND_BODY')
            if op in ('and', 'or', 'implies', 'iff'):
                if op == 'implies':
                    children = [walk(f['args'][1], assumptions+(f['args'][0],))]
                else:
                    children = [walk(x, assumptions) for x in f['args']]
                return add({'and':'CONJUNCTION','or':'DISJUNCTION','implies':'IMPLICATION',
                            'iff':'EQUIVALENCE'}[op], f, children, assumptions=list(assumptions),
                           dependency_semantics=('ALTERNATIVE_BRANCHES' if op == 'or' else
                                                 'ASSUME_ANTECEDENT_PROVE_CONSEQUENT' if op == 'implies' else
                                                 'ALL_SUBGOALS_REQUIRED'))
            if op == 'not':
                return add('NEGATION', f, [], assumptions=list(assumptions))
            return add('ATOMIC_GOAL', f, [], assumptions=list(assumptions))
        top = walk(form)
        return {'root': top, 'nodes': nodes, 'not_a_proof': True,
                'quantified_witnesses_do_not_establish_domain_coverage': True}

    def compile(self):
        # All declarations must be total, lexically closed and well typed,
        # including those not reached by the particular statement.  Do this
        # with a separate compiler so validation does not alter the canonical
        # binder numbering or expansion receipts of the submitted claim.
        declaration_checker = Compiler(self.source)
        for symbol, declaration in sorted(self.definitions.items()):
            local = {p['name']:{'op':'var','name':'definition:'+symbol+':'+p['name'],
                                'sort':p['sort']}
                     for p in declaration['parameters']}
            if declaration['kind'] == 'function':
                result = declaration_checker.parse_term(declaration['body'], local,
                                                         stack=(symbol,))
                need(result['sort'] == declaration['result'],
                     'IR_DEFINITION_RESULT_TYPE')
            else:
                declaration_checker.parse_formula(declaration['body'], local,
                                                   stack=(symbol,))
        env = {n: {'op':'var','name':'p:'+n,'sort':s} for n,s in self.parameters.items()}
        parsed_assumptions = {n: self.parse_formula(f, env) for n,f in sorted(self.assumptions.items())}
        statement = self.parse_formula(self.source['statement'], env)
        self.binders.sort(key=lambda b: int(b['id'][1:]))
        obligations = self.obligations(statement)
        obligations['named_premises'] = list(parsed_assumptions)
        obligations['premises_are_hypotheses_not_proved_facts'] = True
        interpreted = not self.fol_compatible or self.contains_arithmetic(statement) or any(
            self.contains_arithmetic(x) for x in parsed_assumptions.values())
        open_params = self.open_parameters(statement) or any(self.open_parameters(x)
                               for x in parsed_assumptions.values())
        reason = ('INTERPRETED_ARITHMETIC_BACKEND_NOT_SCOPE_PRESERVING' if interpreted else
                  'FREE_PARAMETERS_REQUIRE_EXPLICIT_QUANTIFICATION' if open_params else None)
        native_task = None
        if reason is None:
            native_task = {'schema':'MATH_ENGINE_RESEARCH_GOAL_V1', 'goal': {
                'relation':'theorem',
                'signature': {
                    'sorts':sorted(self.sorts), 'constants':self.constants,
                    'functions':self.functions, 'predicates':self.predicates},
                'premises': {n:self.native_formula(f) for n,f in parsed_assumptions.items()},
                'statement': self.native_formula(statement)}}
        return {
            'schema':COMPILED, 'source_schema':IR,
            'source_sha256':digest(self.source),
            'expansion_sha256':digest({'statement':statement, 'assumptions':parsed_assumptions}),
            'semantics': {
                'sorts':self.sorts, 'parameters':self.parameters,
                'assumptions':parsed_assumptions, 'statement':statement,
                'definitions_expanded':self.expansions, 'bound_variables':self.binders,
                'logical_domain_guard_semantics': 'FORALL_GUARD_IMPLIES; EXISTS_GUARD_AND',
                'numeric_sorts_interpreted': True,
                'no_implicit_type_coercions_or_quantification': True},
            'proof_obligations':obligations,
            'native_backend': {
                'state':'READY' if native_task is not None else 'UNAVAILABLE',
                'reason':reason,
                'language':'CLASSICAL_NONEMPTY_MANY_SORTED_UNINTERPRETED_FOL' if native_task else None,
                'native_task':native_task,
                'proof_status':'NOT_EXECUTED',
                'source_to_native_semantics':'PRESERVED_FOR_UNINTERPRETED_FOL_ONLY' if native_task else 'NOT_TRANSLATED'},
            'mathematical_disposition':'UNRESOLVED',
            'no_mathematical_conclusion':True,
        }


def compile_goal(source):
    return Compiler(source).compile()
