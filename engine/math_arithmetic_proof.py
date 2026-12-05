"""ME-QA-05a: independent, bounded, proof-carrying interpreted arithmetic checker.

NOT a solver or a quantifier-elimination algorithm. Every rule below is a
locally justified, total inference; no hashes, solver flags, or search results
are accepted as mathematical proof. Quantifier-free polynomial equality,
coefficientwise congruence, finite domains, and residue covering are sound
fragments, not complete Presburger/Q decision procedures.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import hashlib
from math import gcd

from math_arithmetic_semantics import Checker, require, replay_semantics, sha

CERT = 'MATH_ENGINE_QA05A_ARITHMETIC_PROOF_V1'
REPLAY = 'MATH_ENGINE_QA05A_ARITHMETIC_REPLAY_V1'
MAX_NODES = 4096
MAX_DEPTH = 100
MAX_MONOMIALS = 4096
MAX_COEFF_BITS = 8192


def variables(expr):
    if isinstance(expr, dict):
        if expr.get('op') == 'var':
            return {expr['name']}
        result = set()
        for val in expr.values():
            result.update(variables(val))
        return result
    if isinstance(expr, list):
        result = set()
        for val in expr:
            result.update(variables(val))
        return result
    return set()


def binder_ids(expr):
    if isinstance(expr, dict):
        here = {expr['var']['name']} if expr.get('op') in ('forall', 'exists') else set()
        for val in expr.values():
            here.update(binder_ids(val))
        return here
    if isinstance(expr, list):
        return set().union(*(binder_ids(x) for x in expr)) if expr else set()
    return set()


def substitute(expr, identifier, replacement):
    """Capture-free for exact alpha-normalized formulas and checked witnesses."""
    if isinstance(expr, list):
        return [substitute(x, identifier, replacement) for x in expr]
    if not isinstance(expr, dict):
        return expr
    if expr.get('op') == 'var' and expr['name'] == identifier:
        return replacement
    if expr.get('op') in ('forall', 'exists') and expr['var']['name'] == identifier:
        return expr
    return {k: substitute(v, identifier, replacement) for k, v in expr.items()}


def closed_num(term):
    op = term['op']
    if op == 'num':
        value = term['value']
        return Fraction(*value) if isinstance(value, list) else Fraction(value)
    if op == 'cast':
        return closed_num(term['arg'])
    if op == 'neg':
        return -closed_num(term['arg'])
    if op in ('add', 'mul'):
        values = [closed_num(x) for x in term['args']]
        if op == 'add':
            return sum(values, Fraction(0))
        acc = Fraction(1)
        for value in values:
            acc *= value
        return acc
    if op == 'sub':
        return closed_num(term['args'][0]) - closed_num(term['args'][1])
    if op == 'div':
        divisor = closed_num(term['args'][1])
        require(divisor != 0, 'QA05A_ZERO_DIVISOR')
        return closed_num(term['args'][0]) / divisor
    if op == 'mod':
        arg = closed_num(term['arg'])
        require(arg.denominator == 1, 'QA05A_NONINTEGRAL_MOD')
        return Fraction(int(arg) % term['modulus'])
    raise ValueError('QA05A_NOT_CLOSED_NUMERIC:' + str(op))


def ground_truth(form):
    op = form['op']
    if op in ('true', 'false'):
        return op == 'true'
    if op in ('eq', 'lt', 'le', 'gt', 'ge', 'divides', 'congruent'):
        a, b = (closed_num(t) for t in form['args'])
        if op == 'eq': return a == b
        if op == 'lt': return a < b
        if op == 'le': return a <= b
        if op == 'gt': return a > b
        if op == 'ge': return a >= b
        require(a.denominator == b.denominator == 1, 'QA05A_INTEGRAL_ATOM')
        if op == 'divides': return a == 0 and b == 0 or a != 0 and b % a == 0
        return (a - b) % form['modulus'] == 0
    if op == 'not': return not ground_truth(form['arg'])
    if op == 'and': return all(ground_truth(f) for f in form['args'])
    if op == 'or': return any(ground_truth(f) for f in form['args'])
    if op == 'implies': return not ground_truth(form['args'][0]) or ground_truth(form['args'][1])
    if op == 'iff': return ground_truth(form['args'][0]) == ground_truth(form['args'][1])
    raise ValueError('QA05A_GROUND_RULE_NOT_FINITE_CLOSED:' + str(op))


def check_bound(poly):
    require(len(poly) <= MAX_MONOMIALS, 'QA05A_POLY_TERMS_LIMIT')
    require(all(c.numerator.bit_length() <= MAX_COEFF_BITS and
                c.denominator.bit_length() <= MAX_COEFF_BITS for c in poly.values()),
            'QA05A_POLY_COEFF_LIMIT')
    return {key: val for key, val in poly.items() if val}


def poly_add(a, b, sign=1):
    out = dict(a)
    for key, coeff in b.items():
        out[key] = out.get(key, Fraction(0)) + sign * coeff
    return check_bound(out)


def poly_mult(a, b):
    out = {}
    for m1,c1 in a.items():
        for m2,c2 in b.items():
            mon = tuple(sorted(m1+m2))
            require(len(mon) <= 32, 'QA05A_POLYNOMIAL_DEGREE')
            out[mon] = out.get(mon, Fraction(0)) + c1*c2
            require(len(out) <= MAX_MONOMIALS, 'QA05A_POLY_TERMS_LIMIT')
    return check_bound(out)


def poly_at_integer(poly, identifier, value):
    """Exact polynomial evaluation at an integer, leaving other vars free."""
    out = {}
    atom = ('var',identifier)
    for mon, coefficient in poly.items():
        multiplicity = mon.count(atom)
        retained = tuple(x for x in mon if x != atom)
        out[retained] = out.get(retained,Fraction(0)) + coefficient * value**multiplicity
    return check_bound(out)


def polynomial(term, source):
    """Independent exact Q[x] normalization. Conservative for nonpolynomials."""
    op = term['op']
    if op == 'num':
        val = term['value']
        return {(): Fraction(*val) if isinstance(val, list) else Fraction(val)}
    if op in ('var', 'const'):
        # Treat uninterpreted constants as opaque but fixed algebraic variables.
        return {((op,term['name']),): Fraction(1)}
    if op == 'cast':
        return polynomial(term['arg'], source)
    if op == 'neg':
        return {m:-v for m,v in polynomial(term['arg'],source).items()}
    if op == 'add':
        out = {}
        for arg in term['args']:
            out = poly_add(out, polynomial(arg,source))
        return out
    if op == 'sub':
        return poly_add(polynomial(term['args'][0],source),
                        polynomial(term['args'][1],source),-1)
    if op == 'mul':
        out = {():Fraction(1)}
        for arg in term['args']:
            out = poly_mult(out,polynomial(arg,source))
        return out
    if op == 'div':
        d = closed_num(term['args'][1])
        require(d != 0, 'QA05A_POLY_DIV_ZERO')
        return check_bound({m:c/d for m,c in polynomial(term['args'][0],source).items()})
    raise ValueError('QA05A_POLY_UNSUPPORTED:' + str(op))


def atomic_difference(form, source):
    """For inequalities return RHS-LHS in <= orientation; eq likewise."""
    op=form['op']
    require(op in ('eq','lt','le','gt','ge'), 'QA05A_COMBINATION_ATOM')
    a,b=form['args']
    left,right=polynomial(a,source),polynomial(b,source)
    return poly_add(right,left,-1) if op in ('eq','lt','le') else poly_add(left,right,-1)


def rational_weight(pair):
    require(type(pair) is list and len(pair)==2 and
            all(type(x) is int for x in pair) and pair[1]>0 and
            pair[0].bit_length() <= 256 and pair[1].bit_length()<=256,
            'QA05A_INVALID_RATIONAL_WEIGHT')
    return Fraction(*pair)


class ProofReplay:
    def __init__(self, source, compiled):
        self.source, self.compiled = source, compiled
        self.sorts = source['signature']['sorts']
        self.count = 0
        self.max_depth = 0
        self.rules = {}

    def valid_formula(self, target, env):
        Checker(self.source).formula(target, env)

    def valid_term(self, term, env):
        return Checker(self.source).term(term, env)

    def step(self, proof, target, env, hyps, depth=0):
        self.count += 1
        self.max_depth = max(self.max_depth, depth)
        require(self.count <= MAX_NODES and depth <= MAX_DEPTH, 'QA05A_PROOF_RESOURCE_LIMIT')
        require(type(proof) is dict and type(proof.get('rule')) is str,
                'QA05A_PROOF_NODE_REQUIRED')
        rule = proof['rule']
        self.rules[rule] = self.rules.get(rule, 0)+1
        self.valid_formula(target,env)
        if rule == 'assumption':
            require(set(proof)=={'rule','name'} and hyps.get(proof['name'])==target,
                    'QA05A_ASSUMPTION_NOT_AVAILABLE')
            return
        if rule == 'truth':
            require(set(proof)=={'rule'} and target=={'op':'true'}, 'QA05A_TRUTH_TARGET')
            return
        if rule == 'ground':
            require(set(proof)=={'rule'} and ground_truth(target), 'QA05A_GROUND_FALSE_OR_OPEN')
            return
        if rule == 'eq_refl':
            require(set(proof)=={'rule'} and target['op']=='eq' and
                    target['args'][0]==target['args'][1], 'QA05A_REFLEXIVITY')
            return
        if rule in ('poly_identity','poly_congruence','divides_factor'):
            require(target['op']=={'poly_identity':'eq','poly_congruence':'congruent',
                                   'divides_factor':'divides'}[rule], 'QA05A_POLY_ATOM')
            require(all(self.sorts[t['sort']] in ('integer','natural','positive_integer','rational')
                        for t in target['args']), 'QA05A_POLY_SORT')
            if rule == 'divides_factor':
                require(set(proof)=={'rule','factor'}, 'QA05A_DIVIDES_PROOF_FIELDS')
                require(self.valid_term(proof['factor'],env)==target['args'][0]['sort'],
                        'QA05A_DIVIDES_FACTOR_SORT')
                actual = poly_mult(polynomial(target['args'][0],self.source),
                                   polynomial(proof['factor'],self.source))
                expected = polynomial(target['args'][1],self.source)
                require(actual==expected, 'QA05A_DIVISIBILITY_IDENTITY_FAIL')
            else:
                require(set(proof)=={'rule'}, 'QA05A_POLY_PROOF_FIELDS')
                delta = poly_add(polynomial(target['args'][0],self.source),
                                 polynomial(target['args'][1],self.source),-1)
                if rule == 'poly_identity':
                    require(not delta, 'QA05A_POLYNOMIAL_IDENTITY_FALSE')
                else:
                    require(all(self.sorts[t['sort']] in ('integer','natural','positive_integer')
                                for t in target['args']), 'QA05A_CONGRUENCE_INTEGER_SORT')
                    require(all(c.denominator==1 and c.numerator % target['modulus']==0
                                for c in delta.values()), 'QA05A_POLYNOMIAL_CONGRUENCE_FALSE')
            return
        if rule == 'integer_no_root':
            # If P(x_1,...,x_n)=c+sum a_m*m, each monomial is integral.
            # Any integer root would require gcd(a_m : m nonconstant) | c.
            # A failed divisibility is therefore a sound universal refutation.
            require(set(proof)=={'rule'} and target['op']=='not' and
                    target['arg']['op']=='eq', 'QA05A_NO_ROOT_TARGET')
            lhs,rhs=target['arg']['args']
            require(self.sorts[lhs['sort']] in ('integer','natural','positive_integer')
                    and lhs['sort']==rhs['sort'], 'QA05A_NO_ROOT_INTEGRAL_SORT')
            delta=poly_add(polynomial(lhs,self.source),polynomial(rhs,self.source),-1)
            require(all(c.denominator==1 for c in delta.values()),
                    'QA05A_NO_ROOT_INTEGER_COEFFICIENTS')
            const=int(delta.get((),0))
            common=0
            for mon,coefficient in delta.items():
                if mon: common=gcd(common,abs(int(coefficient)))
            require((common==0 and const!=0) or
                    (common>0 and const % common != 0),
                    'QA05A_NO_ROOT_NOT_ESTABLISHED')
            return
        if rule == 'residue_congruence':
            require(set(proof)=={'rule','premise'} and target['op']=='congruent',
                    'QA05A_RESIDUE_CONGRUENCE_FIELDS')
            h=hyps.get(proof['premise'])
            require(type(h) is dict and h.get('op')=='congruent' and
                    h['modulus']==target['modulus'] and
                    h['args'][0]['op']=='var' and h['args'][1]['op']=='num',
                    'QA05A_RESIDUE_CONGRUENCE_PREMISE')
            v=h['args'][0];r=h['args'][1]
            require(v['name'] in env and env[v['name']]==v['sort'] and
                    self.sorts[v['sort']] in ('integer','natural') and
                    v['sort']==r['sort'] and type(r['value']) is int,
                    'QA05A_RESIDUE_CONGRUENCE_TYPED_PREMISE')
            difference=poly_add(polynomial(target['args'][0],self.source),
                                polynomial(target['args'][1],self.source),-1)
            substituted=poly_at_integer(difference,v['name'],r['value'])
            require(all(c.denominator==1 and c.numerator % target['modulus']==0
                        for c in substituted.values()),
                    'QA05A_RESIDUE_CONGRUENCE_INVALID_REDUCTION')
            return
        if rule == 'linear_combination':
            # Farkas-style, independently checked arithmetic consequence:
            # G=sum_i lambda_i H_i + c, where each inequality weight >=0,
            # equality weights arbitrary, and c>=0. For a strict target,
            # either c>0 or one strict premise has strictly positive weight.
            require(set(proof)=={'rule','multipliers'} and
                    type(proof['multipliers']) is dict and
                    len(proof['multipliers'])<=64 and
                    target['op'] in ('eq','le','ge','lt','gt'),
                    'QA05A_LINEAR_COMBINATION_FIELDS')
            accumulated={}
            strict=False
            for name,weight in sorted(proof['multipliers'].items()):
                premise=hyps.get(name)
                require(type(premise) is dict and premise.get('op') in
                        ('eq','le','ge','lt','gt'), 'QA05A_COMBINATION_PREMISE')
                lam=rational_weight(weight)
                if premise['op']!='eq':
                    require(lam>=0 and target['op']!='eq',
                            'QA05A_NEGATIVE_INEQUALITY_WEIGHT')
                    strict |= lam>0 and premise['op'] in ('lt','gt')
                piece=atomic_difference(premise,self.source)
                # Equality is signed, so its orientation has no consequence.
                accumulated=poly_add(accumulated,{k:lam*v for k,v in piece.items()})
            difference=poly_add(atomic_difference(target,self.source),accumulated,-1)
            require(set(difference) <= {()}, 'QA05A_COMBINATION_POLYNOMIAL_REMAINDER')
            extra=difference.get((),Fraction(0))
            if target['op']=='eq':
                require(extra==0, 'QA05A_COMBINATION_EQUALITY_REMAINDER')
            else:
                require(extra>=0 and
                        (target['op'] in ('le','ge') or extra>0 or strict),
                        'QA05A_COMBINATION_ORDER_REMAINDER')
            return
        if rule == 'and_intro':
            require(set(proof)=={'rule','proofs'} and target['op']=='and' and
                    type(proof['proofs']) is list and len(proof['proofs'])==len(target['args']),
                    'QA05A_AND_SHAPE')
            for child, sub in zip(proof['proofs'],target['args']):
                self.step(child,sub,env,hyps,depth+1)
            return
        if rule == 'or_intro':
            require(set(proof)=={'rule','index','proof'} and target['op']=='or' and
                    type(proof['index']) is int and 0 <= proof['index'] < len(target['args']),
                    'QA05A_OR_SHAPE')
            self.step(proof['proof'],target['args'][proof['index']],env,hyps,depth+1)
            return
        if rule == 'implies_intro':
            require(set(proof)=={'rule','proof'} and target['op']=='implies',
                    'QA05A_IMPLIES_SHAPE')
            local=dict(hyps);local['@antecedent:'+str(depth)]=target['args'][0]
            self.step(proof['proof'],target['args'][1],env,local,depth+1)
            return
        if rule == 'iff_intro':
            require(set(proof)=={'rule','forward','reverse'} and target['op']=='iff',
                    'QA05A_IFF_SHAPE')
            a,b=target['args']
            self.step(proof['forward'],{'op':'implies','args':[a,b]},env,hyps,depth+1)
            self.step(proof['reverse'],{'op':'implies','args':[b,a]},env,hyps,depth+1)
            return
        if rule == 'forall_intro':
            require(set(proof)=={'rule','proof'} and target['op']=='forall',
                    'QA05A_FORALL_SHAPE')
            v=target['var'];require(v['name'] not in env, 'QA05A_FORALL_EIGEN_FRESH')
            inner=dict(env);inner[v['name']]=v['sort']
            local=dict(hyps)
            if target['guard'] is not None:
                local['@domain:'+v['name']]=target['guard']
            self.step(proof['proof'],target['body'],inner,local,depth+1)
            return
        if rule == 'forall_members':
            require(set(proof)=={'rule','proofs'} and target['op']=='forall' and
                    type(target['domain']) is dict and set(target['domain'])=={'members'} and
                    type(proof['proofs']) is list and
                    len(proof['proofs'])==len(target['domain']['members']),
                    'QA05A_FINITE_FORALL_DOMAIN')
            for w,child in zip(target['domain']['members'],proof['proofs']):
                require(not (variables(w) & binder_ids(target['body'])),
                        'QA05A_FINITE_CAPTURE')
                self.step(child,substitute(target['body'],target['var']['name'],w),
                          env,hyps,depth+1)
            return
        if rule == 'exists_intro':
            require(set(proof)=={'rule','witness','body_proof','guard_proof'} and
                    target['op']=='exists','QA05A_EXISTS_SHAPE')
            w=proof['witness']
            require(self.valid_term(w,env)==target['var']['sort'] and
                    target['var']['name'] not in variables(w) and
                    not (variables(w) & binder_ids(target['body'])),
                    'QA05A_WITNESS_SORT_SCOPE_OR_CAPTURE')
            if target['guard'] is None:
                require(proof['guard_proof'] is None, 'QA05A_SUPERFLUOUS_GUARD')
            else:
                require(type(proof['guard_proof']) is dict, 'QA05A_MISSING_GUARD')
                self.step(proof['guard_proof'],substitute(target['guard'],target['var']['name'],w),
                          env,hyps,depth+1)
            self.step(proof['body_proof'],substitute(target['body'],target['var']['name'],w),
                      env,hyps,depth+1)
            return
        if rule == 'not_intro':
            require(set(proof)=={'rule','proof'} and target['op']=='not',
                    'QA05A_NOT_SHAPE')
            local=dict(hyps);local['@not:'+str(depth)]=target['arg']
            self.step(proof['proof'],{'op':'false'},env,local,depth+1)
            return
        if rule == 'not_forall':
            require(set(proof)=={'rule','witness','guard_proof','counterexample_proof'}
                    and target['op']=='not' and target['arg']['op']=='forall',
                    'QA05A_NEG_UNIVERSAL_SHAPE')
            quant=target['arg'];w=proof['witness']
            require(self.valid_term(w,env)==quant['var']['sort'] and
                    quant['var']['name'] not in variables(w) and
                    not (variables(w) & binder_ids(quant['body'])),
                    'QA05A_UNIVERSAL_COUNTEREXAMPLE_SCOPE')
            if quant['guard'] is None:
                require(proof['guard_proof'] is None, 'QA05A_COUNTEREXAMPLE_EXTRA_GUARD')
            else:
                require(type(proof['guard_proof']) is dict,
                        'QA05A_COUNTEREXAMPLE_DOMAIN_MISSING')
                self.step(proof['guard_proof'],
                          substitute(quant['guard'],quant['var']['name'],w),
                          env,hyps,depth+1)
            self.step(proof['counterexample_proof'],
                      {'op':'not','arg':substitute(quant['body'],quant['var']['name'],w)},
                      env,hyps,depth+1)
            return
        if rule == 'not_exists':
            require(set(proof)=={'rule','proof'} and target['op']=='not' and
                    target['arg']['op']=='exists', 'QA05A_NEG_EXISTENTIAL_SHAPE')
            quant=target['arg']
            universal={'op':'forall','var':quant['var'],'guard':quant['guard'],
                       'domain':quant['domain'],
                       'body':{'op':'not','arg':quant['body']}}
            self.step(proof['proof'],universal,env,hyps,depth+1)
            return
        if rule == 'contradiction':
            require(set(proof)=={'rule','positive','negative'} and target['op']=='false',
                    'QA05A_CONTRADICTION_SHAPE')
            p=hyps.get(proof['positive']);n=hyps.get(proof['negative'])
            require(type(p) is dict and n=={'op':'not','arg':p},
                    'QA05A_CONTRADICTION_PREMISES')
            return
        if rule == 'false_elim':
            require(set(proof)=={'rule','proof'}, 'QA05A_FALSE_ELIM_FIELDS')
            self.step(proof['proof'],{'op':'false'},env,hyps,depth+1)
            return
        if rule == 'cut':
            require(set(proof)=={'rule','lemma','lemma_proof','body_proof'},
                    'QA05A_CUT_FIELDS')
            lemma=proof['lemma'];self.valid_formula(lemma,env)
            self.step(proof['lemma_proof'],lemma,env,hyps,depth+1)
            local=dict(hyps);local['@cut:'+str(depth)]=lemma
            self.step(proof['body_proof'],target,env,local,depth+1)
            return
        if rule == 'equiv_transport':
            # A proposed QE/rewrite is NEVER trusted. Prove T<->R through
            # the same rules before using a proof of R to establish T.
            require(set(proof)=={'rule','reduced','equivalence_proof','reduced_proof'},
                    'QA05A_EQUIV_TRANSPORT_FIELDS')
            reduced=proof['reduced'];self.valid_formula(reduced,env)
            equivalence={'op':'iff','args':[target,reduced]}
            self.step(proof['equivalence_proof'],equivalence,env,hyps,depth+1)
            self.step(proof['reduced_proof'],reduced,env,hyps,depth+1)
            return
        if rule == 'residue_cases':
            require(set(proof)=={'rule','variable','modulus','proofs'} and
                    type(proof['modulus']) is int and 2<=proof['modulus']<=32 and
                    type(proof['proofs']) is list and len(proof['proofs'])==proof['modulus'],
                    'QA05A_RESIDUE_SHAPE')
            v=proof['variable'];m=proof['modulus']
            require(v in env and self.sorts[env[v]] in ('integer','natural'),
                    'QA05A_RESIDUE_VAR_NOT_IN_SCOPE')
            for r,child in enumerate(proof['proofs']):
                atom={'op':'congruent','args':[{'op':'var','name':v,'sort':env[v]},
                                                {'op':'num','sort':env[v],'value':r}],
                      'modulus':m}
                local=dict(hyps);local['@residue:'+v+':'+str(depth)]=atom
                self.step(child,target,env,local,depth+1)
            return
        if rule == 'forall_elim':
            require(set(proof)=={'rule','source','witness','guard_proof'},
                    'QA05A_FORALL_ELIM_FIELDS')
            premise=hyps.get(proof['source'])
            require(type(premise) is dict and premise.get('op')=='forall',
                    'QA05A_NOT_UNIVERSAL_PREMISE')
            w=proof['witness']
            require(self.valid_term(w,env)==premise['var']['sort'] and
                    not (variables(w) & binder_ids(premise['body'])),
                    'QA05A_FORALL_WITNESS_INVALID')
            require(substitute(premise['body'],premise['var']['name'],w)==target,
                    'QA05A_FORALL_ELIM_CONCLUSION')
            if premise['guard'] is None:
                require(proof['guard_proof'] is None, 'QA05A_FORALL_ELIM_EXTRA_GUARD')
            else:
                require(type(proof['guard_proof']) is dict, 'QA05A_FORALL_ELIM_GUARD_MISSING')
                self.step(proof['guard_proof'],
                          substitute(premise['guard'],premise['var']['name'],w),
                          env,hyps,depth+1)
            return
        raise ValueError('QA05A_UNKNOWN_OR_UNJUSTIFIED_PROOF_RULE:' + rule)


def verify(cert):
    """Independently replay an untrusted proof, never execute a producing solver."""
    require(type(cert) is dict and set(cert)=={
        'schema','source','compiled','claim','proof','checker_source_sha256'},
            'QA05A_CERT_FIELDS')
    require(cert['schema']==CERT and cert['claim'] in ('PROVED','REFUTED'),
            'QA05A_CERT_SCHEMA_OR_CLAIM')
    actual_hash=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    require(cert['checker_source_sha256']==actual_hash,'QA05A_CHECKER_SOURCE_STALE')
    semantic=replay_semantics(cert['source'],cert['compiled'])
    normalized=cert['compiled']['semantics']
    source=cert['source']
    require(any(x in ('integer','natural','positive_integer','rational') for x in
                normalized['sorts'].values()), 'QA05A_NOT_ARITHMETIC_THEORY')
    target=normalized['statement']
    if cert['claim']=='REFUTED':
        target={'op':'not','arg':target}
    p=ProofReplay(source,cert['compiled'])
    env={'p:'+key:sort for key,sort in normalized['parameters'].items()}
    p.step(cert['proof'],target,env,dict(normalized['assumptions']))
    return {'schema':REPLAY,'disposition':'INDEPENDENT_ARITHMETIC_PROOF_REPLAYED',
            'mathematical_disposition':cert['claim'],
            'exact_statement_sha256':sha(normalized['statement']),
            'exact_assumptions_sha256':sha(normalized['assumptions']),
            'source_sha256':semantic['source_sha256'],
            'checker_source_sha256':actual_hash,
            'checked_steps':p.count,'max_depth':p.max_depth,
            'checked_rules':p.rules,
            'scope':'EXACT_SUBMITTED_TYPED_CLAIM_RELATIVE_TO_NAMED_ASSUMPTIONS',
            'not_a_complete_decision_procedure':True,
            'unproved_quantifier_elimination_not_accepted':True}
