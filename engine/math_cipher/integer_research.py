"""Finite, exact, proof-replayed integer-arithmetic research primitives.

This module makes no assertion about unbounded Diophantine solvability. Certificates
are independently checked from the original input, not from search traces.
"""
from __future__ import annotations
from fractions import Fraction
from functools import reduce
from itertools import product
from math import comb, gcd, isqrt, lcm
from . import variational_geometry as geo
from . import polynomial_sign

# Existing proof scope is immutable: changing this string invalidates
# certificates created by earlier certified releases.
SCOPE = 'EXACT_INTEGER_CRT_FAMILIES_DIVISOR_RATIOS_FINITE_BOXES_AND_UNIT_FRACTIONS'
EXTENDED_SCOPE = 'EXACT_INTEGER_QUANTIFIED_RESIDUE_COVERS_MODULAR_OBSTRUCTIONS_AND_AFFINE_SEARCH_SCOPED'
POLYNOMIAL_SCOPE = 'EXACT_INTEGER_UNBOUNDED_POLYNOMIAL_WITNESS_ELIMINATION_AND_INTEGER_VALUE_CHECK_SCOPED'
ALGEBRAIC_SCOPE = 'EXACT_INTEGER_QUADRATIC_PIVOT_MODULAR_UNIVERSAL_REFUTATION_AND_SCALING_SCOPED'
INDUCTIVE_SCOPE = 'EXACT_INTEGER_POLYNOMIAL_INDUCTION_WITH_INVARIANT_IDEAL_CERTIFICATES_SCOPED'
COMPACT_ATLAS_SCOPE = 'EXACT_INTEGER_COMPACT_CONGRUENCE_COVER_TRANSPORT_SCOPED'
SPARSE_ATLAS_SCOPE = 'EXACT_INTEGER_INDEPENDENT_CRT_RESIDUE_EXTENSION_WITH_UNCOVERED_COUNT_SCOPED'
SPECIALIZED_FAMILY_SCOPE = 'EXACT_INTEGER_CERTIFIED_POLYNOMIAL_FAMILY_PARAMETER_SPECIALIZATION_SCOPED'
FRACTION_SHIFT_SCOPE = 'EXACT_RATIONAL_UNIT_FRACTION_SHIFT_PARTITION_FAMILIES_SCOPED'
DIVISOR_BRIDGE_SCOPE = 'EXACT_RATIONAL_UNIT_FRACTION_DIVISOR_CONGRUENCE_BRIDGE_SCOPED'
PRIME_REDUCTION_SCOPE = 'CONDITIONAL_INTEGER_PRIME_DIVISOR_DESCENT_WITH_VERIFIED_HOMOGENEOUS_TRANSPORT'
FIXED_SHELL_SCOPE = 'EXACT_FINITE_FIRST_DENOMINATOR_SHELL_COVERAGE_WITH_FACTORIZATION_CERTIFICATES_SCOPED'
PRATT_SCOPE = 'EXACT_RECURSIVE_LUCAS_AND_POCKLINGTON_PRIME_FACTORIZATION_CERTIFICATES_SCOPED'
VALUATION_SCOPE = 'EXACT_PRIME_ADIC_MULTIPLICATIVE_DIOPHANTINE_REFUTATION_V1_SCOPED'
from . import integer_exact_extensions as exact_extensions
EXACT_METHODS_SCOPE = exact_extensions.SCOPE
PRIME_CHANNEL_SCOPE = 'EXACT_PRIME_FIXED_FIRST_TYPE_I_TYPE_II_DIVISOR_X_SQUARED_CHARACTERIZATION_SCOPED'
TYPE_II_PAIR_SCOPE = 'EXACT_TYPE_II_TWO_PARAMETER_MODULATOR_DIVISOR_CONSTRUCTION_SCOPED'
PRIME_PREFIX_SCOPE = 'EXACT_PRIME_LEAST_FIRST_DENOMINATOR_WITH_COMPLETE_TWO_CHANNEL_PREFIX_SCOPED'
TYPE_II_INVERSE_SCOPE = 'EXACT_PRIME_TYPE_II_WITNESS_TO_COMPLETE_DIVISOR_PARAMETERS_SCOPED'
PLUS_ONE_FACTOR_SCOPE = 'EXACT_UNBOUNDED_N_PLUS_ONE_FACTOR_TYPE_I_CONSTRUCTION_AND_SCOPED_COMPLEMENT'
PLUS_FOUR_FACTOR_SCOPE = 'EXACT_UNBOUNDED_N_PLUS_FOUR_FACTOR_TYPE_II_CONSTRUCTION_AND_SCOPED_COMPLEMENT'
# The Nov-18 canonical archive retains valid historical certificates carrying
# the narrower Nov-18 initial-release scope. Their statements must still be
# rechecked under their *original* proof authority.
LEGACY_SCOPES = ('EXACT_INTEGER_CRT_POLYNOMIAL_FAMILY_FINITE_BOX_AND_DIVISOR_RATIO_GOALS',)
MAX_BITS = 256
MAX_BOX = 4096
MAX_POLY_TERMS = 512
MAX_DIVISOR_WORK = 100000

class IntegerResearchError(ValueError):
    pass

class IntegerResearchResource(Exception):
    pass

def req(ok, message):
    if not ok:
        raise IntegerResearchError(message)

def integer(x):
    req(type(x) is int and abs(x).bit_length() <= MAX_BITS, 'INTEGER_RESEARCH_INTEGER')
    return x

def exact(obj, keys):
    req(type(obj) is dict and set(obj) == set(keys), 'INTEGER_RESEARCH_FIELDS')

def poly(obj, allowed, allow_integer_valued=False):
    p = geo.polynomial(obj)
    req(len(p) <= MAX_POLY_TERMS, 'INTEGER_RESEARCH_POLY_SIZE')
    for mon, co in p.items():
        req((allow_integer_valued or co.denominator == 1) and
            all(v in allowed and 0 <= exp <= 16
                                       for v, exp in mon), 'INTEGER_RESEARCH_POLY_DOMAIN')
        integer(co.numerator)
        integer(co.denominator)
    return p

def add(a, b):
    result = geo.add(a,b)
    req(len(result) <= MAX_POLY_TERMS, 'INTEGER_RESEARCH_EXPANSION_SIZE')
    return result

def mul(a, b):
    result = geo.mul(a,b)
    req(len(result) <= MAX_POLY_TERMS, 'INTEGER_RESEARCH_EXPANSION_SIZE')
    return result

def powpoly(a, n):
    req(0 <= n <= 16, 'INTEGER_RESEARCH_EXPONENT')
    out = {(): Fraction(1)}
    for _ in range(n):
        out = mul(out, a)
    return out

def substitute(p, replacements):
    out = {}
    for mon, co in p.items():
        term = {(): co}
        for variable, exponent in mon:
            term = mul(term, powpoly(replacements[variable], exponent))
        out = add(out, term)
    return out

def evaluate(p, values):
    return sum(co * reduce(lambda a, q: a*q,
                           (values[k] ** exp for k, exp in mon), 1) for mon, co in p.items())


def shifted_halfline(p, lower):
    return substitute(p, {'k': add({(('k',1),):Fraction(1)},
                                   {():Fraction(lower)} if lower else {})})


def integral_on_integer_halfline(p, lower):
    """Newton finite differences: q(t)=sum Delta^j q(0) binom(t,j), t>=0."""
    q=shifted_halfline(p,lower)
    degree=max((mon[0][1] if mon else 0 for mon in q),default=0)
    req(degree <= 16,'INTEGER_COVER_WITNESS_DEGREE')
    values=[evaluate(q,{'k':i}) for i in range(degree+1)]
    for _ in range(degree+1):
        if values[0].denominator != 1:
            return False
        values=[b-a for a,b in zip(values,values[1:])]
    return True


def strictly_positive_on_integer_halfline(p,lower):
    """Sufficient real-interval proof using the independently checked sign kernel.

    This may leave positive-at-integers-only polynomials unresolved; it never
    assumes that checking finitely many integer samples proves positivity.
    """
    q=shifted_halfline(p,lower)
    degree=max((mon[0][1] if mon else 0 for mon in q),default=0)
    coefficients=[q.get((),Fraction(0))]+[q.get((('k',i),),Fraction(0))
                                           for i in range(1,degree+1)]
    goal={'relation':'polynomial_sign',
          'coefficients':[[x.numerator,x.denominator] for x in coefficients],
          'interval':[[0,1],None],'op':'>'}
    return polynomial_sign.check(goal,polynomial_sign.factor_witness(goal))['status']=='PROVED'

def normalized_rows(goal):
    exact(goal, ('relation','rows'))
    rows = goal['rows']
    req(type(rows) is list and len(rows) <= 64, 'INTEGER_CRT_ROWS')
    normalized = []
    for row in rows:
        exact(row, ('coefficient','rhs','modulus'))
        a, b, n = map(integer, (row['coefficient'], row['rhs'], row['modulus']))
        req(n > 0, 'INTEGER_CRT_POSITIVE_MODULUS')
        d = gcd(a,n)
        if b % d:
            normalized.append(None)
        else:
            m = n // d
            r = ((b//d)*pow((a//d) % m, -1, m)) % m if m > 1 else 0
            normalized.append((r,m))
    return normalized

def crt_solve(goal):
    rows = normalized_rows(goal)
    for i,row in enumerate(rows):
        if row is None:
            return {'kind':'conflict','indices':[i]}
    residue, period = 0, 1
    for i, (r,m) in enumerate(rows):
        d = gcd(period,m)
        if (r-residue) % d:
            # An original pair must witness the mismatch under generalized CRT.
            for j in range(i):
                if (r-rows[j][0]) % gcd(m,rows[j][1]):
                    return {'kind':'conflict','indices':[j,i]}
            raise IntegerResearchError('INTEGER_CRT_PAIR_CONFLICT_NOT_FOUND')
        step_mod = m//d
        t = (((r-residue)//d) * pow((period//d)%step_mod,-1,step_mod)) % step_mod if step_mod > 1 else 0
        residue += period*t
        period = lcm(period,m)
        residue %= period
    return {'kind':'solution','residue':residue,'period':period}

def crt_check(goal,witness):
    rows = normalized_rows(goal)
    req(type(witness) is dict, 'INTEGER_CRT_WITNESS')
    if witness.get('kind') == 'conflict':
        exact(witness,('kind','indices'))
        indices = witness['indices']
        req(type(indices) is list and len(indices) in (1,2) and
            all(type(i) is int and 0 <= i < len(rows) for i in indices) and
            len(set(indices)) == len(indices), 'INTEGER_CRT_CONFLICT_INDICES')
        if len(indices) == 1:
            req(rows[indices[0]] is None, 'INTEGER_CRT_FALSE_CONFLICT')
        else:
            a,b = (rows[i] for i in indices)
            req(a is not None and b is not None and
                (a[0]-b[0]) % gcd(a[1],b[1]) != 0, 'INTEGER_CRT_FALSE_PAIR_CONFLICT')
        return {'status':'REFUTED','claim':'THE_DECLARED_CONGRUENCE_SYSTEM_HAS_NO_INTEGER_SOLUTION',
                'conflicting_original_rows':indices}
    exact(witness,('kind','residue','period'))
    req(witness['kind']=='solution','INTEGER_CRT_WITNESS_KIND')
    r,m = map(integer,(witness['residue'],witness['period']))
    req(m > 0 and 0 <= r < m and all(row is not None for row in rows),
        'INTEGER_CRT_INVALID_RESIDUE')
    required = lcm(*(row[1] for row in rows))
    req(m == required, 'INTEGER_CRT_NONMINIMAL_PERIOD')
    # Directly replay original input, not solver's reduced residues.
    for row in goal['rows']:
        req((row['coefficient']*r-row['rhs']) % row['modulus'] == 0,
            'INTEGER_CRT_ORIGINAL_ROW_FAILED')
    return {'status':'PROVED','residue':r,'least_positive_period':m,
            'scope':'ALL_INTEGER_SOLUTIONS_TO_DECLARED_LINEAR_CONGRUENCES'}

def family_data(goal):
    required={'relation','parameters','definitions','equations','positive'}
    req(type(goal) is dict and set(goal) in (required,required|{'unbounded'}),
        'INTEGER_RESEARCH_FIELDS')
    params, definitions = goal['parameters'], goal['definitions']
    req(type(params) is dict and 1 <= len(params) <= 5 and
        all(type(k) is str and k.isidentifier() and type(v) is int and
            -10000 <= v <= 10000 for k,v in params.items()), 'INTEGER_FAMILY_PARAMETERS')
    req(type(definitions) is dict and 1 <= len(definitions) <= 12 and
        all(type(k) is str and k.isidentifier() for k in definitions) and
        not (set(definitions) & set(params)), 'INTEGER_FAMILY_DEFINITIONS')
    req(type(goal['equations']) is list and 1 <= len(goal['equations']) <= 12 and
        type(goal['positive']) is list and len(goal['positive']) <= len(definitions) and
        len(set(goal['positive'])) == len(goal['positive']) and
        all(v in definitions for v in goal['positive']), 'INTEGER_FAMILY_CLAIMS')
    req(type(goal.get('unbounded',[])) is list and
        len(set(goal.get('unbounded',[])))==len(goal.get('unbounded',[])) and
        all(v in definitions for v in goal.get('unbounded',[])),
        'INTEGER_FAMILY_UNBOUNDED_TARGETS')
    replace = {v: poly(p,set(params)) for v,p in definitions.items()}
    names = set(params) | set(definitions)
    equations = [poly(p,names) for p in goal['equations']]
    return params,replace,equations

def family_proof(goal):
    params, definitions, equations = family_data(goal)
    replacement = {name:{((name,1),):Fraction(1)} for name in params}
    replacement.update(definitions)
    for equation in equations:
        req(not substitute(equation,replacement), 'INTEGER_FAMILY_EQUATION_NOT_IDENTITY')
    # Replace each parameter k with t + lower(k). In this nonnegative orthant
    # all-positive coefficients plus positive constant certify strict positivity.
    shift = {name:add({((name,1),):Fraction(1)},
                       {():Fraction(lower)} if lower else {}) for name,lower in params.items()}
    for name in goal['positive']:
        shifted = substitute(definitions[name],shift)
        req(shifted.get((),0)>0 and all(co>=0 for co in shifted.values()),
            'INTEGER_FAMILY_POSITIVITY_UNPROVED')
    for name in goal.get('unbounded',[]):
        shifted = substitute(definitions[name],shift)
        req(all(co>=0 for co in shifted.values()) and
            any(mon and co>0 for mon,co in shifted.items()),
            'INTEGER_FAMILY_UNBOUNDED_UNPROVED')
    return {'status':'PROVED','equation_count':len(equations),
            'strictly_positive':list(goal['positive']),
            'unbounded':list(goal.get('unbounded',[])),
            'scope':'ALL_INTEGER_PARAMETERS_ABOVE_DECLARED_LOWER_BOUNDS'}


def witness_cover_data(goal,max_modulus=128):
    """A universally quantified integer existential, with residue-indexed witnesses.

    All cases range over *unbounded* integers k. The residue map is a bijection
    between n >= lower_bound and the disjoint intervals k >= ceil((lower-r)/m).
    No finite numerical sampling is used to infer a universal result.
    """
    exact(goal,('relation','index','lower_bound','modulus',
                'witness_variables','equations','positive','cases'))
    index=goal['index']
    lower=integer(goal['lower_bound'])
    modulus=integer(goal['modulus'])
    req(type(index) is str and index.isidentifier() and index!='k' and
        1 <= modulus <= max_modulus,'INTEGER_COVER_INDEX_AND_MODULUS')
    witnesses=goal['witness_variables']
    req(type(witnesses) is list and 1 <= len(witnesses) <= 8 and
        all(type(w) is str and w.isidentifier() and w not in (index,'k')
            for w in witnesses) and len(set(witnesses))==len(witnesses),
        'INTEGER_COVER_WITNESS_VARIABLES')
    positive=goal['positive']
    req(type(positive) is list and len(set(positive))==len(positive) and
        set(positive) <= set(witnesses),'INTEGER_COVER_POSITIVE_VARIABLES')
    equations=goal['equations']
    req(type(equations) is list and 1 <= len(equations) <= 12,
        'INTEGER_COVER_EQUATIONS')
    original=[poly(eq,set(witnesses)|{index}) for eq in equations]
    cases=goal['cases']
    req(type(cases) is list and len(cases) <= modulus,
        'INTEGER_COVER_CASE_COUNT')
    seen=set()
    parsed=[]
    for case in cases:
        exact(case,('residue','witness'))
        r=integer(case['residue'])
        req(0 <= r < modulus and r not in seen,'INTEGER_COVER_DUPLICATE_RESIDUE')
        seen.add(r)
        formulas=case['witness']
        req(type(formulas) is dict and set(formulas)==set(witnesses),
            'INTEGER_COVER_WITNESS_MAP')
        parsed.append((r,{name:poly(formula,{'k'},allow_integer_valued=True)
                          for name,formula in formulas.items()}))
    return index,lower,modulus,witnesses,positive,original,parsed


def cover_verify_cases(goal,max_modulus=128):
    """Verify even partial cases before reporting the first missing branch."""
    index,lower,m,variables,positive,equations,cases=witness_cover_data(
        goal,max_modulus=max_modulus)
    for residue,formula in cases:
        index_formula={():Fraction(residue), (('k',1),):Fraction(m)}
        substitution={index:index_formula,**formula}
        for equation in equations:
            req(not substitute(equation,substitution),
                'INTEGER_COVER_NONIDENTITY_RESIDUE_'+str(residue))
        k_min=-((residue-lower)//m)
        for name, expression in formula.items():
            req(integral_on_integer_halfline(expression,k_min),
                'INTEGER_COVER_NONINTEGER_WITNESS_RESIDUE_'+str(residue))
        for name in positive:
            req(strictly_positive_on_integer_halfline(formula[name],k_min),
                'INTEGER_COVER_POSITIVITY_UNPROVED_RESIDUE_'+str(residue))
    return index,lower,m,variables,positive,equations,cases


def cover_replay(goal,witness):
    """Check original equations under each complete residue branch symbolically."""
    exact(witness,('kind','residues'))
    req(witness['kind']=='symbolic_cover' and
        type(witness['residues']) is list and
        all(type(x) is int for x in witness['residues']),
        'INTEGER_COVER_CERTIFICATE_SHAPE')
    index,lower,m,variables,positive,equations,cases=cover_verify_cases(goal)
    provided=sorted(r for r,_ in cases)
    req(provided==list(range(m)) and witness['residues']==provided,
        'INTEGER_COVER_MISSING_RESIDUES')
    return {'status':'PROVED',
            'claim':'FOR_ALL_INTEGERS_AT_LEAST_LOWER_BOUND_EXISTS_INTEGER_WITNESSES',
            'index':index,'lower_bound':lower,'witness_variables':variables,
            'strictly_positive':positive,'equation_count':len(equations),
            'modulus':m,'residues':provided,
            'scope':'UNBOUNDED_INTEGER_UNIVERSAL_BY_EXACT_SYMBOLIC_RESIDUE_COVER'}


def cover_solve(goal):
    index,lower,m,variables,positive,equations,cases=cover_verify_cases(goal)
    if len(cases)!=m:
        missing=sorted(set(range(m))-{r for r,_ in cases})
        raise IntegerResearchError('INTEGER_COVER_MISSING_RESIDUES:'+','.join(map(str,missing)))
    witness={'kind':'symbolic_cover','residues':list(range(m))}
    cover_replay(goal,witness)
    return witness


def residue_branch_solve(goal):
    """Certify one conditional residue theorem without inventing full coverage."""
    index,lower,m,variables,positive,equations,cases=cover_verify_cases(goal,max_modulus=512)
    req(len(cases)==1,'INTEGER_BRANCH_REQUIRES_ONE_RESIDUE')
    return {'kind':'conditional_residue_branch','residue':cases[0][0]}


def residue_branch_check(goal,witness):
    exact(witness,('kind','residue'))
    index,lower,m,variables,positive,equations,cases=cover_verify_cases(goal,max_modulus=512)
    req(len(cases)==1 and witness['kind']=='conditional_residue_branch' and
        type(witness['residue']) is int and witness['residue']==cases[0][0],
        'INTEGER_BRANCH_CERTIFICATE_MISMATCH')
    return {'status':'PROVED','claim':'FOR_EVERY_INTEGER_IN_DECLARED_RESIDUE_CLASS',
            'index':index,'lower_bound':lower,'modulus':m,
            'residue':cases[0][0],'witness_variables':variables,
            'strictly_positive':positive,
            'scope':'CONDITIONAL_UNBOUNDED_RESIDUE_CLASS_ONLY'}


def residue_atlas_data(goal,max_common_modulus=128):
    """Different branch moduli compose only through exact common-modulus lifting."""
    exact(goal,('relation','index','lower_bound','witness_variables',
                'equations','positive','branches'))
    branches=goal['branches']
    req(type(branches) is list and 1<=len(branches)<=32,
        'INTEGER_ATLAS_BRANCH_COUNT')
    periods=[]
    base={k:v for k,v in goal.items() if k not in ('branches',)}
    base['relation']='integer_residue_cover'
    certified=[]
    for branch in branches:
        exact(branch,('modulus','residue','witness'))
        m=integer(branch['modulus'])
        req(1<=m<=max_common_modulus,'INTEGER_ATLAS_MODULUS')
        individual=dict(base,modulus=m,cases=[{'residue':branch['residue'],
                                                'witness':branch['witness']}])
        cover_verify_cases(individual,max_modulus=max_common_modulus)
        periods.append(m)
        certified.append(branch)
    M=lcm(*periods)
    if M>max_common_modulus:
        raise IntegerResearchResource('INTEGER_ATLAS_COMMON_MODULUS_RESOURCE')
    return base,M,certified


def residue_atlas_coverage(modulus,branches):
    return [[i for i,branch in enumerate(branches)
             if residue % branch['modulus']==branch['residue']]
            for residue in range(modulus)]


def atlas_lift_case(residue,choice,common_modulus,branches):
    """Translate a certified branch's parameter into one exact common class."""
    branch=branches[choice]
    m=branch['modulus']
    req(residue % m==branch['residue'], 'INTEGER_ATLAS_LIFT_MISMATCH')
    k_in_branch={(('k',1),):Fraction(common_modulus//m),
                 ():Fraction((residue-branch['residue'])//m)}
    formulas={name:geo.show(substitute(poly(raw,{'k'},allow_integer_valued=True),
                                     {'k':k_in_branch}))
              for name,raw in branch['witness'].items()}
    return {'residue':residue,'witness':formulas}


def residue_atlas_solve(goal):
    base,M,branches=residue_atlas_data(goal)
    coverage=residue_atlas_coverage(M,branches)
    missing=[r for r,choices in enumerate(coverage) if not choices]
    if missing:
        raise IntegerResearchError('INTEGER_ATLAS_MISSING_RESIDUES:'+','.join(map(str,missing)))
    return {'kind':'complete_residue_atlas','modulus':M,
            'choices':[choices[0] for choices in coverage]}


def residue_atlas_check(goal,witness):
    exact(witness,('kind','modulus','choices'))
    base,M,branches=residue_atlas_data(goal)
    req(witness['kind']=='complete_residue_atlas' and
        type(witness['modulus']) is int and witness['modulus']==M and
        type(witness['choices']) is list and len(witness['choices'])==M,
        'INTEGER_ATLAS_CERTIFICATE_SHAPE')
    coverage=residue_atlas_coverage(M,branches)
    assembled=[]
    for residue,choice in enumerate(witness['choices']):
        req(type(choice) is int and choice in coverage[residue],
            'INTEGER_ATLAS_UNLICENSED_COVER')
        assembled.append(atlas_lift_case(residue,choice,M,branches))
    complete=dict(base,modulus=M,cases=assembled)
    proven=cover_replay(complete,{'kind':'symbolic_cover','residues':list(range(M))})
    proven['discovery']='MIXED_MODULUS_RESIDUE_ATLAS_CERTIFIED_COMPOSITION'
    proven['source_branch_count']=len(branches)
    proven['common_modulus']=M
    return proven


def residue_partial_atlas_solve(goal):
    """Retain exact partial mathematical progress without universal promotion."""
    _,M,branches=residue_atlas_data(goal)
    coverage=residue_atlas_coverage(M,branches)
    choices=[matches[0] if matches else -1 for matches in coverage]
    req(any(choice>=0 for choice in choices), 'INTEGER_ATLAS_NO_COVERED_RESIDUES')
    return {'kind':'partial_residue_atlas','modulus':M,'choices':choices}


def residue_partial_atlas_check(goal,witness):
    exact(witness,('kind','modulus','choices'))
    base,M,branches=residue_atlas_data(goal)
    req(witness['kind']=='partial_residue_atlas' and
        type(witness['modulus']) is int and witness['modulus']==M and
        type(witness['choices']) is list and len(witness['choices'])==M,
        'INTEGER_ATLAS_PARTIAL_CERTIFICATE_SHAPE')
    coverage=residue_atlas_coverage(M,branches)
    covered=[];missing=[];cases=[]
    for residue,choice in enumerate(witness['choices']):
        req(type(choice) is int and
            ((choice==-1 and not coverage[residue]) or choice in coverage[residue]),
            'INTEGER_ATLAS_PARTIAL_INVALID_BRANCH')
        if choice==-1:
            missing.append(residue)
        else:
            cases.append(atlas_lift_case(residue,choice,M,branches))
            covered.append(residue)
    req(bool(covered),'INTEGER_ATLAS_NO_COVERED_RESIDUES')
    cover_verify_cases(dict(base,modulus=M,cases=cases))
    return {'status':'PROVED',
            'claim':'FOR_EVERY_INTEGER_IN_THE_DECLARED_COVERED_RESIDUE_CLASSES',
            'modulus':M,'covered_residues':covered,'missing_residues':missing,
            'source_branch_count':len(branches),
            'universal_claim_established':not missing,
            'scope':'EXACT_CONDITIONAL_INTEGER_RESIDUE_ATLAS_WITH_UNCOVERED_FRONTIER'}


def compact_atlas_solve(goal):
    """Compact residue transport; no repeated large-modulus witness expansion."""
    _,M,branches=residue_atlas_data(goal,max_common_modulus=131072)
    coverage=residue_atlas_coverage(M,branches)
    return {'kind':'compact_residue_atlas', 'modulus':M,
            'choices':[matches[0] if matches else -1 for matches in coverage]}


def compact_atlas_check(goal,witness):
    exact(witness,('kind','modulus','choices'))
    _,M,branches=residue_atlas_data(goal,max_common_modulus=131072)
    req(witness['kind']=='compact_residue_atlas' and
        type(witness['modulus']) is int and witness['modulus']==M and
        type(witness['choices']) is list and len(witness['choices'])==M,
        'INTEGER_COMPACT_ATLAS_CERTIFICATE_SHAPE')
    covered=[];missing=[]
    for r,choice in enumerate(witness['choices']):
        req(type(choice) is int,'INTEGER_COMPACT_ATLAS_CHOICE_TYPE')
        eligible=[i for i,b in enumerate(branches)
                  if r%b['modulus']==b['residue']]
        req((choice==-1 and not eligible) or choice in eligible,
            'INTEGER_COMPACT_ATLAS_UNLICENSED_CONGRUENCE')
        if choice==-1:
            missing.append(r)
        else:
            branch=branches[choice];m=branch['modulus']
            # For n=r+M*k, the source branch parameter is exactly
            # k'=(r-source_residue)/m+(M/m)*k. The n>=lower assumption is
            # inherited unchanged, so source integrality/positivity applies.
            req(M%m==0 and (r-branch['residue'])%m==0,
                'INTEGER_COMPACT_ATLAS_INVALID_LIFT')
            covered.append(r)
    req(bool(covered),'INTEGER_COMPACT_ATLAS_NO_COVER')
    return {'status':'PROVED',
            'claim':'FOR_EVERY_INTEGER_IN_CHECKED_COMMON_MODULUS_RESIDUE_CLASSES',
            'modulus':M,'covered_residues':covered,'missing_residues':missing,
            'universal_claim_established':not missing,
            'branch_count':len(branches),
            'scope':'EXACT_CONDITIONAL_RESIDUE_THEOREM_TRANSPORT_WITH_EXPLICIT_GAPS'}


def sparse_atlas_extension_data(goal):
    """Count exact CRT lifts without enumerating their potentially huge period.

    Each added branch has modulus g*q, g=gcd(M,m), with q coprime to
    the original M and to every other extension quotient. For each
    old uncovered residue there are exactly q lifts; exactly one is
    eliminated if and only if its residue agrees modulo g. Thus the
    remaining number of classes is an exact product, not sampling.
    """
    exact(goal,('relation','base','extensions'))
    base=goal['base']; extensions=goal['extensions']
    req(type(base) is dict and base.get('relation')=='integer_residue_atlas_compact',
        'INTEGER_SPARSE_ATLAS_BASE')
    req(type(extensions) is list and 1<=len(extensions)<=64,
        'INTEGER_SPARSE_ATLAS_EXTENSION_COUNT')
    _,M,branches=residue_atlas_data(base,max_common_modulus=131072)
    old_missing=[r for r in range(M)
                 if not any(r%b['modulus']==b['residue'] for b in branches)]
    req(bool(old_missing),'INTEGER_SPARSE_ATLAS_BASE_ALREADY_COMPLETE')
    groups=[]
    for extension in extensions:
        req(type(extension) is dict and extension.get('relation')=='integer_residue_branch',
            'INTEGER_SPARSE_ATLAS_EXTENSION_TYPE')
        req(all(extension.get(key)==base.get(key) for key in
                ('index','lower_bound','witness_variables','equations','positive')),
            'INTEGER_SPARSE_ATLAS_UNMATCHED_MATHEMATICAL_CLAIM')
        _,_,m,_,_,_,cases=cover_verify_cases(extension,max_modulus=8192)
        req(len(cases)==1,'INTEGER_SPARSE_ATLAS_ONE_CLASS_PER_EXTENSION')
        g=gcd(M,m);q=m//g
        req(q>1 and gcd(q,M)==1,'INTEGER_SPARSE_ATLAS_NONINDEPENDENT_PERIODS')
        existing=next((group for group in groups if group['q']==q),None)
        residue=cases[0][0]
        if existing is not None:
            req(existing['m']==m and existing['g']==g and
                residue not in existing['residues'],
                'INTEGER_SPARSE_ATLAS_DUPLICATE_OR_INCOMPATIBLE_BRANCH')
            existing['residues'].add(residue)
        else:
            req(all(gcd(q,group['q'])==1 for group in groups),
                'INTEGER_SPARSE_ATLAS_NONINDEPENDENT_PERIODS')
            groups.append({'q':q,'m':m,'g':g,'residues':{residue}})
        req(len(existing['residues'] if existing is not None
                else groups[-1]['residues'])<=q,
            'INTEGER_SPARSE_ATLAS_TOO_MANY_RESIDUES')
    growth=1
    for group in groups:growth*=group['q']
    req((M*growth).bit_length()<=256,'INTEGER_SPARSE_ATLAS_PERIOD_RESOURCE')
    remaining=0
    for r in old_missing:
        count=1
        for group in groups:
            hits=sum((r-residue)%group['g']==0
                     for residue in group['residues'])
            count*=group['q']-hits
        remaining+=count
    return M, len(old_missing), M*growth, remaining, len(extensions)


def sparse_atlas_extension_solve(goal):
    M,old_missing,L,remaining,count=sparse_atlas_extension_data(goal)
    return {'kind':'sparse_exact_crt_extension','base_modulus':M,
            'old_missing':old_missing,'new_modulus':L,
            'new_missing':remaining,'extension_count':count}


def sparse_atlas_extension_check(goal,witness):
    exact(witness,('kind','base_modulus','old_missing',
                   'new_modulus','new_missing','extension_count'))
    M,old_missing,L,remaining,count=sparse_atlas_extension_data(goal)
    req(witness=={'kind':'sparse_exact_crt_extension','base_modulus':M,
                  'old_missing':old_missing,'new_modulus':L,
                  'new_missing':remaining,'extension_count':count},
        'INTEGER_SPARSE_ATLAS_FORGED_COVERAGE')
    return {'status':'PROVED',
            'claim':'EXACT_CRT_COMPOSITION_OF_VERIFIED_CONDITIONAL_RESIDUE_THEOREMS',
            'base_modulus':M,'original_uncovered':old_missing,
            'common_modulus':L,'covered_classes':L-remaining,
            'missing_classes':remaining,'newly_covered_classes':
                old_missing*(L//M)-remaining,
            'universal_claim_established':remaining==0,
            'scope':'SPARSE_CRT_INDEPENDENT_PERIODS_WITH_EXACT_UNCOVERED_FRONTIER'}


def specialized_family_branch(goal):
    """Transport an independently proved polynomial family to an unbounded
    integer residue class by specializing parameters, without copied templates.
    Only affine index polynomials with a proven initial residue are admitted.
    """
    exact(goal,('relation','family','fixed','free','index','lower_bound'))
    family=goal['family']
    req(type(family) is dict and family.get('relation')=='integer_polynomial_family',
        'INTEGER_SPECIALIZATION_FAMILY_TYPE')
    family_proof(family)
    params,definitions,_=family_data(family)
    free,index=goal['free'],goal['index']
    fixed=goal['fixed']
    req(type(free) is str and free in params and
        type(index) is str and index in definitions and
        index in family['positive'] and
        type(fixed) is dict and set(fixed)==set(params)-{free},
        'INTEGER_SPECIALIZATION_BINDING')
    req(type(goal['lower_bound']) is int and goal['lower_bound']>=1,
        'INTEGER_SPECIALIZATION_LOWER_BOUND')
    for name,value in fixed.items():
        req(type(value) is int and params[name]<=value and
            abs(value).bit_length()<=MAX_BITS,'INTEGER_SPECIALIZATION_FIXED_PARAMETER')
    replacements={name:{():Fraction(value)} for name,value in fixed.items()}
    replacements[free]={((free,1),):Fraction(1)}
    indexed=substitute(definitions[index],replacements)
    m=indexed.get(((free,1),),Fraction(0))
    c=indexed.get((),Fraction(0))
    req(set(indexed)<= {(),((free,1),)} and
        m.denominator==1 and c.denominator==1 and m>0,
        'INTEGER_SPECIALIZATION_NONLINEAR_INDEX')
    m,c=int(m),int(c)
    r=m*params[free]+c
    req(2<=m<=8192 and 0<r<m and r>=goal['lower_bound'],
        'INTEGER_SPECIALIZATION_UNSUPPORTED_RESIDUE_RANGE')
    witnesses=[name for name in definitions if name!=index]
    req(1<=len(witnesses)<=8,'INTEGER_SPECIALIZATION_WITNESS_COUNT')
    k_shift={free:add({(('k',1),):Fraction(1)},
                      {():Fraction(params[free])})}
    formulas={name:geo.show(substitute(
                    substitute(definitions[name],replacements),k_shift))
              for name in witnesses}
    branch={'relation':'integer_residue_branch','index':index,
            'lower_bound':goal['lower_bound'],'modulus':m,
            'witness_variables':witnesses,
            'equations':family['equations'],
            'positive':[name for name in family['positive'] if name!=index],
            'cases':[{'residue':r,'witness':formulas}]}
    cover_verify_cases(branch,max_modulus=8192)
    return branch


def specialized_family_solve(goal):
    return {'kind':'checked_family_specialization',
            'branch':specialized_family_branch(goal)}


def specialized_family_check(goal,witness):
    exact(witness,('kind','branch'))
    branch=specialized_family_branch(goal)
    req(witness['kind']=='checked_family_specialization' and
        witness['branch']==branch,'INTEGER_SPECIALIZATION_FORGED_BRANCH')
    verified=residue_branch_check_extended(branch)
    return {'status':'PROVED','claim':'UNBOUNDED_INTEGER_RESIDUE_THEOREM_BY_CERTIFIED_FAMILY_INSTANTIATION',
            'branch':branch,'verification':verified,
            'scope':'CERTIFIED_POLYNOMIAL_FAMILY_PARAMETER_SPECIALIZATION'}


def residue_branch_check_extended(branch):
    _,_,modulus,_,_,_,cases=cover_verify_cases(branch,max_modulus=8192)
    req(len(cases)==1,'INTEGER_SPECIALIZATION_NOT_ONE_RESIDUE')
    return {'modulus':modulus,'residue':cases[0][0]}


def modular_obstruction_data(goal):
    """Exact necessary modular condition for an unbounded integer existential."""
    exact(goal,('relation','variables','positive','equations','modulus'))
    names=goal['variables']
    m=integer(goal['modulus'])
    req(type(names) is list and 1 <= len(names) <= 6 and
        all(type(name) is str and name.isidentifier() for name in names) and
        len(set(names))==len(names) and 2 <= m <= 128,
        'INTEGER_MODULAR_DOMAIN')
    positive=goal['positive']
    req(type(positive) is list and len(set(positive))==len(positive) and
        set(positive) <= set(names),'INTEGER_MODULAR_POSITIVE_DOMAIN')
    equations=goal['equations']
    req(type(equations) is list and 1 <= len(equations) <= 12,
        'INTEGER_MODULAR_EQUATIONS')
    work=m**len(names)
    if work>MAX_BOX:
        raise IntegerResearchResource('INTEGER_MODULAR_COMPLETE_RESIDUE_BUDGET')
    return names,positive,m,[poly(eq,set(names)) for eq in equations]


def modular_survivor(names,m,equations):
    for residues in product(range(m),repeat=len(names)):
        assignment=dict(zip(names,residues))
        if all(evaluate(eq,assignment)%m==0 for eq in equations):
            return assignment
    return None


def modular_obstruction_solve(goal):
    names,positive,m,equations=modular_obstruction_data(goal)
    survivor=modular_survivor(names,m,equations)
    if survivor is not None:
        raise IntegerResearchError('INTEGER_MODULAR_RESIDUE_SURVIVES:'+str(survivor))
    return {'kind':'modular_no_solution','modulus':m}


def modular_obstruction_check(goal,witness):
    exact(witness,('kind','modulus'))
    names,positive,m,equations=modular_obstruction_data(goal)
    req(witness['kind']=='modular_no_solution' and
        type(witness['modulus']) is int and witness['modulus']==m,
        'INTEGER_MODULAR_CERTIFICATE_KIND')
    req(modular_survivor(names,m,equations) is None,
        'INTEGER_MODULAR_FALSE_IMPOSSIBILITY')
    return {'status':'REFUTED',
            'claim':'NO_INTEGER_ASSIGNMENT_SOLVES_ALL_DECLARED_POLYNOMIAL_EQUATIONS',
            'variables':names,'positive':positive,'modulus':m,
            'scope':'ALL_INTEGERS_BY_EXHAUSTIVE_NECESSARY_MODULAR_CONDITION'}


def universal_modular_instance(goal):
    """Instantiate a single n in an infinite forall-n, exists-w goal.

    The instance is disproved only by exhaustive modular impossibility of
    *every* integer witness, never by unsuccessful finite witness search.
    """
    exact(goal,('relation','index','lower_bound','witness_variables',
                'positive','equations','counterexample','modulus'))
    index=goal['index'];names=goal['witness_variables']
    n=integer(goal['counterexample']);lower=integer(goal['lower_bound'])
    req(type(index) is str and index.isidentifier() and
        type(names) is list and index not in names and
        1<=len(names)<=6 and len(set(names))==len(names) and
        all(type(x) is str and x.isidentifier() for x in names) and
        n>=lower,'INTEGER_UNIVERSAL_INSTANCE_DOMAIN')
    equations=[poly(eq,set(names)|{index}) for eq in goal['equations']]
    instantiated=[geo.show(substitute(eq,{**{name:{((name,1),):Fraction(1)}
                                            for name in names},
                                          index:{():Fraction(n)}}))
                  for eq in equations]
    return {'relation':'integer_modular_obstruction',
            'variables':names,'positive':goal['positive'],
            'equations':instantiated,'modulus':goal['modulus']}


def universal_modular_counterexample_solve(goal):
    instance=universal_modular_instance(goal)
    modular_obstruction_solve(instance)
    return {'kind':'universal_modular_counterexample',
            'counterexample':goal['counterexample'],'modulus':goal['modulus']}


def universal_modular_counterexample_check(goal,witness):
    exact(witness,('kind','counterexample','modulus'))
    req(witness['kind']=='universal_modular_counterexample' and
        type(witness['counterexample']) is int and
        witness['counterexample']==goal['counterexample'] and
        type(witness['modulus']) is int and witness['modulus']==goal['modulus'],
        'INTEGER_UNIVERSAL_COUNTEREXAMPLE_WITNESS')
    modular_obstruction_check(universal_modular_instance(goal),
                              {'kind':'modular_no_solution','modulus':goal['modulus']})
    return {'status':'REFUTED',
            'claim':'UNIVERSAL_INTEGER_EXISTENCE_STATEMENT_IS_FALSE',
            'counterexample':goal['counterexample'],
            'reason':'NO_INTEGER_WITNESS_EXISTS_FOR_THE_DECLARED_INSTANCE',
            'scope':'UNBOUNDED_INTEGER_FORALL_REFUTED_BY_ONE_EXACT_MODULAR_IMPOSSIBILITY'}


def scaling_transfer_data(goal):
    """Verify the exact polynomial equivariance that licenses witness scaling.

    This checks a conditional implication, not an asserted existential base
    theorem and not an unconditional prime-to-composite proof.
    """
    exact(goal,('relation','index','witness_variables','positive','equations'))
    index=goal['index'];names=goal['witness_variables']
    req(type(index) is str and index.isidentifier() and
        type(names) is list and 1<=len(names)<=8 and
        index not in names and len(set(names))==len(names) and
        all(type(name) is str and name.isidentifier() for name in names) and
        type(goal['positive']) is list and
        set(goal['positive'])<=set(names) and
        len(set(goal['positive']))==len(goal['positive']) and
        type(goal['equations']) is list and 1<=len(goal['equations'])<=12,
        'INTEGER_SCALING_DOMAIN')
    equations=[poly(eq,set(names)|{index}) for eq in goal['equations']]
    degrees=[]
    for equation in equations:
        req(bool(equation),'INTEGER_SCALING_NONZERO_EQUATION')
        unique={sum(power for _,power in mon) for mon in equation}
        req(len(unique)==1,'INTEGER_SCALING_NOT_HOMOGENEOUS')
        degree=unique.pop()
        req(degree>0,'INTEGER_SCALING_CONSTANT_EQUATION')
        degrees.append(degree)
        # Independently check F(d*n, d*x...) = d^degree F(n,x...).
        image=substitute(equation,{name:{((name,1),('d',1)):Fraction(1)}
                                   for name in [index,*names]})
        expected=mul(equation,{(('d',degree),):Fraction(1)})
        req(image==expected,'INTEGER_SCALING_EQUIVARIANCE')
    return degrees


def scaling_transfer_solve(goal):
    return {'kind':'polynomial_scaling_equivariance',
            'degrees':scaling_transfer_data(goal)}


def scaling_transfer_check(goal,witness):
    exact(witness,('kind','degrees'))
    req(witness['kind']=='polynomial_scaling_equivariance' and
        type(witness['degrees']) is list and
        witness['degrees']==scaling_transfer_data(goal),
        'INTEGER_SCALING_CERTIFICATE_INVALID')
    return {'status':'PROVED',
            'claim':'IF_WITNESSES_SOLVE_AT_N_THEN_SCALED_WITNESSES_SOLVE_AT_D_TIMES_N',
            'assumptions':['n_positive_integer','d_positive_integer',
                           'original_witnesses_positive_integers_and_satisfy_equations'],
            'witness_map':'each_witness_x_is_mapped_to_d_times_x',
            'degrees':witness['degrees'],
            'scope':'CONDITIONAL_HOMOGENEOUS_INTEGER_EQUATION_SCALING_ONLY'}


def inductive_witness_proof(goal):
    """Check a proof-carrying constructive integer-induction certificate.

    For constraints C_j(n,w)=0, every successor C_i(n+1,T(n,w))
    must equal sum_j Q_ij(n,w) C_j(n,w) as an *exact polynomial identity*.
    Positivity is proved on the integer-positive cone by a sufficient
    coefficient criterion, not by finite samples of induction iterations.
    """
    exact(goal,('relation','index','lower_bound','witness_variables','positive',
                'equations','invariants','base','transition','step_multipliers'))
    index=goal['index'];lower=integer(goal['lower_bound'])
    names=goal['witness_variables'];positive=goal['positive']
    req(type(index) is str and index.isidentifier() and index!='t' and
        type(names) is list and 1<=len(names)<=6 and index not in names and
        't' not in names and all(type(v) is str and v.isidentifier() for v in names) and
        len(set(names))==len(names) and type(positive) is list and
        len(set(positive))==len(positive) and set(positive)<=set(names),
        'INTEGER_INDUCTION_DOMAIN')
    allowed=set(names)|{index}
    raw_eq=goal['equations'];raw_invariants=goal['invariants']
    req(type(raw_eq) is list and 1<=len(raw_eq)<=8 and
        type(raw_invariants) is list and len(raw_invariants)<=8,
        'INTEGER_INDUCTION_CONSTRAINT_COUNT')
    constraints=[poly(raw,allowed) for raw in raw_eq+raw_invariants]
    req(all(bool(p) for p in constraints),'INTEGER_INDUCTION_ZERO_CONSTRAINT')
    base=goal['base'];transition=goal['transition']
    req(type(base) is dict and type(transition) is dict and
        set(base)==set(names) and set(transition)==set(names),
        'INTEGER_INDUCTION_WITNESS_SHAPE')
    initial={index:lower,**{w:integer(base[w]) for w in names}}
    req(all(initial[w]>0 for w in positive),'INTEGER_INDUCTION_BASE_POSITIVITY')
    req(all(evaluate(p,initial)==0 for p in constraints),'INTEGER_INDUCTION_BASE_FALSE')
    T={w:poly(transition[w],allowed) for w in names}
    # t = n-lower >= 0 and every positive witness variable is at least 1.
    shift={index:{(('t',1),):Fraction(1),():Fraction(lower)},
           **{w:{((w,1),):Fraction(1)} for w in names}}
    for w in positive:
        q=substitute(T[w],shift)
        req(all(co>=0 and all(v=='t' or v in positive for v,_ in mon)
                for mon,co in q.items()) and
            any(co>0 and all(v in positive for v,_ in mon)
                for mon,co in q.items()),'INTEGER_INDUCTION_STEP_POSITIVITY_UNPROVED')
    quotients=goal['step_multipliers'];count=len(constraints)
    req(type(quotients) is list and len(quotients)==count and
        all(type(row) is list and len(row)==count for row in quotients),
        'INTEGER_INDUCTION_QUOTIENT_MATRIX')
    transitions={index:add({((index,1),):Fraction(1)},{():Fraction(1)}),**T}
    for i,condition in enumerate(constraints):
        image=substitute(condition,transitions)
        justified={}
        for j,multiplier in enumerate(quotients[i]):
            q=poly(multiplier,allowed)
            justified=add(justified,mul(q,constraints[j]))
        req(image==justified,'INTEGER_INDUCTION_STEP_NOT_DERIVED_'+str(i))
    return {'status':'PROVED',
            'claim':'FOR_ALL_INTEGERS_GE_LOWER_EXISTS_INTEGER_WITNESSES_BY_CONSTRUCTIVE_INDUCTION',
            'lower_bound':lower,'index':index,'witness_variables':names,
            'strictly_positive':positive,'equation_count':len(raw_eq),
            'invariant_count':len(raw_invariants),
            'scope':'UNBOUNDED_SUCCESSOR_INDUCTION_WITH_CHECKED_POLYNOMIAL_IDEAL_MEMBERSHIP'}


def inductive_witness_solve(goal):
    inductive_witness_proof(goal)
    return {'kind':'constructive_induction','invariant_count':len(goal['invariants'])}


def inductive_witness_check(goal,witness):
    exact(witness,('kind','invariant_count'))
    req(witness['kind']=='constructive_induction' and
        type(witness['invariant_count']) is int and
        witness['invariant_count']==len(goal['invariants']),
        'INTEGER_INDUCTION_CERTIFICATE_MISMATCH')
    return inductive_witness_proof(goal)


def fraction_shift_data(goal):
    """Generic A/n into three unit fractions via a finite partition search.

    If x=(n+c)/A and a+b=A*c, the other two denominators may be
    n(n+c)/a and n(n+c)/b. Integrality is a separate universal obligation.
    This works for different numerators A, not just Erdős–Straus A=4.
    """
    exact(goal,('relation','numerator','index','lower_bound','modulus',
                'residue','shift_limit'))
    A=integer(goal['numerator']);lower=integer(goal['lower_bound'])
    m=integer(goal['modulus']);r=integer(goal['residue'])
    limit=integer(goal['shift_limit']);index=goal['index']
    # A large residue period still admits a constant-degree symbolic check;
    # this is a bounded capacity increase, not a finite-domain proof.
    req(2<=A<=16 and lower>=1 and 1<=m<=65536 and 0<=r<m and
        1<=limit<=64 and type(index) is str and index.isidentifier() and
        index!='k','INTEGER_SHIFT_DOMAIN')
    return A,lower,m,r,limit,index


def fraction_shift_case(goal,c,a,b):
    A,lower,m,r,limit,index=fraction_shift_data(goal)
    req(type(c) is int and 1<=c<=limit and type(a) is int and type(b) is int and
        1<=a<=b and a+b==A*c,'INTEGER_SHIFT_PARTITION')
    n={():Fraction(r),(('k',1),):Fraction(m)}
    shifted=add(n,{():Fraction(c)})
    numerator=mul(n,shifted)
    formulas={'x':geo.scale(shifted,Fraction(1,A)),
              'y':geo.scale(numerator,Fraction(1,a)),
              'z':geo.scale(numerator,Fraction(1,b))}
    k_min=-((r-lower)//m)
    req(all(integral_on_integer_halfline(p,k_min) and
            strictly_positive_on_integer_halfline(p,k_min)
            for p in formulas.values()),'INTEGER_SHIFT_NONINTEGRAL_OR_NONPOSITIVE')
    x,y,z=(formulas[name] for name in ('x','y','z'))
    equation=add(geo.scale(mul(mul(x,y),z),Fraction(A)),
                 geo.scale(mul(n,add(add(mul(x,y),mul(x,z)),mul(y,z))),Fraction(-1)))
    req(not equation,'INTEGER_SHIFT_NONIDENTITY')
    return {'modulus':m,'residue':r,
            'witness':{name:geo.show(value) for name,value in formulas.items()}}


def fraction_shift_solve(goal):
    A,lower,m,r,limit,index=fraction_shift_data(goal)
    for c in range(1,limit+1):
        if (r+c)%A or m%A:
            continue
        for a in range(1,(A*c)//2+1):
            b=A*c-a
            try:
                fraction_shift_case(goal,c,a,b)
            except IntegerResearchError:
                continue
            return {'kind':'shift_partition','shift':c,'a':a,'b':b}
    raise IntegerResearchError('INTEGER_SHIFT_NO_TEMPLATE_WITNESS')


def fraction_shift_check(goal,witness):
    exact(witness,('kind','shift','a','b'))
    req(witness['kind']=='shift_partition','INTEGER_SHIFT_CERTIFICATE_KIND')
    case=fraction_shift_case(goal,witness['shift'],witness['a'],witness['b'])
    return {'status':'PROVED',
            'claim':'THREE_UNIT_FRACTION_IDENTITY_FOR_ENTIRE_DECLARED_RESIDUE_CLASS',
            'numerator':goal['numerator'],
            'branch':case,'shift':witness['shift'],
            'partition':[witness['a'],witness['b']],
            'scope':'CONDITIONAL_UNBOUNDED_INTEGER_RESIDUE_CLASS_EXACT_SHIFT_PARTITION'}


def fraction_divisor_bridge_data(goal):
    """General arithmetic implication; does not assert that a suitable divisor exists.

    Let x=(n+c)/A and T=n*x.  If d|T^2 and gcd(T,c)=1 and
    d == -T (mod c), then c divides T+d and T+T^2/d.  The
    constructed y,z are positive integers.  This is a sufficient
    conditional lemma, not a covering theorem for all n.
    """
    exact(goal,('relation','numerator','shift','index'))
    A,c=integer(goal['numerator']),integer(goal['shift'])
    index=goal['index']
    req(2<=A<=16 and 1<=c<=1024 and type(index) is str and
        index.isidentifier() and index not in ('q','x','y','z'),
        'INTEGER_DIVISOR_BRIDGE_DOMAIN')
    # Check the rational identity in Q[n,q] with the q denominator cleared.
    # No numerical samples or unverified cancellation are used.
    n={((index,1),):Fraction(1)}
    q={(('q',1),):Fraction(1)}
    x=geo.scale(add(n,{():Fraction(c)}),Fraction(1,A))
    T=mul(n,x)
    y=geo.scale(add(T,q),Fraction(1,c))
    qz=geo.scale(add(mul(q,T),mul(T,T)),Fraction(1,c))
    left=geo.scale(mul(mul(x,y),qz),Fraction(A))
    right=mul(n,add(add(mul(mul(q,x),y),mul(x,qz)),mul(y,qz)))
    req(not add(left,geo.scale(right,Fraction(-1))),
        'INTEGER_DIVISOR_BRIDGE_IDENTITY')
    return A,c


def fraction_divisor_bridge_solve(goal):
    fraction_divisor_bridge_data(goal)
    return {'kind':'conditional_divisor_congruence_bridge'}


def fraction_divisor_bridge_check(goal,witness):
    exact(witness,('kind',))
    req(witness['kind']=='conditional_divisor_congruence_bridge',
        'INTEGER_DIVISOR_BRIDGE_CERTIFICATE_KIND')
    A,c=fraction_divisor_bridge_data(goal)
    return {'status':'PROVED',
            'claim':'CONDITIONAL_THREE_UNIT_FRACTION_DIVISOR_CONSTRUCTION',
            'assumptions':['n_positive_integer','numerator_A_positive',
                           'A_divides_n_plus_c','d_positive_divisor_of_T_squared',
                           'gcd_T_c_equals_one','d_congruent_minus_T_mod_c'],
            'definitions':{'x':'(n+c)/A','T':'n*x',
                           'y':'(T+d)/c','z':'(T+T*T/d)/c'},
            'numerator':A,'shift':c,
            'unconditional_existence_proved':False,
            'scope':'ALL_POSITIVE_INTEGER_INPUTS_SATISFYING_THE_DECLARED_DIVISOR_PREMISES'}


def fraction_divisor_instance_data(goal):
    exact(goal,('relation','numerator','denominator','shift','divisor'))
    A,n,c,d=map(integer,(goal['numerator'],goal['denominator'],
                         goal['shift'],goal['divisor']))
    req(2<=A<=16 and n>=1 and 1<=c<=1024 and d>0,
        'INTEGER_DIVISOR_INSTANCE_DOMAIN')
    if (n+c)%A:
        raise IntegerResearchError('INTEGER_DIVISOR_INSTANCE_NONINTEGER_FIRST')
    x=(n+c)//A
    T=n*x
    if (T*T)%d or (T+d)%c or (T+(T*T)//d)%c:
        raise IntegerResearchError('INTEGER_DIVISOR_INSTANCE_FAILED_GATE')
    y=(T+d)//c
    z=(T+(T*T)//d)//c
    req(min(x,y,z)>0 and A*x*y*z==n*(x*y+x*z+y*z),
        'INTEGER_DIVISOR_INSTANCE_FALSE_IDENTITY')
    return x,y,z


def fraction_divisor_instance_solve(goal):
    x,y,z=fraction_divisor_instance_data(goal)
    return {'kind':'exact_divisor_witness','denominators':[x,y,z]}


def fraction_divisor_instance_check(goal,witness):
    exact(witness,('kind','denominators'))
    req(witness['kind']=='exact_divisor_witness' and
        type(witness['denominators']) is list and
        witness['denominators']==list(fraction_divisor_instance_data(goal)),
        'INTEGER_DIVISOR_INSTANCE_FALSE_CERTIFICATE')
    return {'status':'PROVED','claim':'POSITIVE_THREE_UNIT_FRACTIONS_FOR_THIS_FIXED_RATIONAL',
            'denominators':witness['denominators'],
            'scope':'FIXED_RATIONAL_AND_EXACT_DIVISOR_CONGRUENCE_ONLY'}


def fraction_divisor_equivalence_data(goal):
    """Prove exact necessity/sufficiency of the fixed-first-denominator shell.

    For A/n=1/x+1/y+1/z, put h=A*x-n>0, T=n*x>0.
    Then h*y*z=T*(y+z), and
    (h*y-T)*(h*z-T)-T^2=h*(h*y*z-T*(y+z)).
    Since y,z>0, both shifted factors are positive integers.
    Conversely a positive divisor d|T^2 meeting the two congruences
    reconstructs y,z.  This is a theorem about the EXACT finite shell
    for fixed n, not about the existence of suitable divisors at all n.
    """
    exact(goal,('relation','numerator'))
    A=integer(goal['numerator'])
    req(2<=A<=16,'INTEGER_DIVISOR_EQUIVALENCE_NUMERATOR')
    h={(('h',1),):Fraction(1)}
    T={(('T',1),):Fraction(1)}
    y={(('y',1),):Fraction(1)}
    z={(('z',1),):Fraction(1)}
    lhs=add(mul(add(mul(h,y),geo.scale(T,Fraction(-1))),
                add(mul(h,z),geo.scale(T,Fraction(-1)))),
            geo.scale(mul(T,T),Fraction(-1)))
    rhs=mul(h,add(mul(mul(h,y),z),
                  geo.scale(mul(T,add(y,z)),Fraction(-1))))
    req(lhs==rhs,'INTEGER_DIVISOR_EQUIVALENCE_FORWARD_IDENTITY')
    # Check the backwards direction in Q[A,n,x,d], with no division by a
    # symbolic expression; multiply the original equation by h^2*d.
    nv={(('n',1),):Fraction(1)}
    xv={(('x',1),):Fraction(1)}
    dv={(('d',1),):Fraction(1)}
    hv=add(geo.scale(xv,Fraction(A)),geo.scale(nv,Fraction(-1)))
    Tv=mul(nv,xv)
    Y=add(Tv,dv)
    Z=add(mul(dv,Tv),mul(Tv,Tv))
    left=geo.scale(mul(mul(xv,Y),Z),Fraction(A))
    right=mul(nv,add(add(mul(mul(mul(xv,Y),hv),dv),
                         mul(mul(xv,Z),hv)),mul(Y,Z)))
    req(not add(left,geo.scale(right,Fraction(-1))),
        'INTEGER_DIVISOR_EQUIVALENCE_REVERSE_IDENTITY')
    return A


def fraction_divisor_equivalence_solve(goal):
    fraction_divisor_equivalence_data(goal)
    return {'kind':'exact_divisor_shell_equivalence'}


def fraction_divisor_equivalence_check(goal,witness):
    exact(witness,('kind',))
    req(witness['kind']=='exact_divisor_shell_equivalence',
        'INTEGER_DIVISOR_EQUIVALENCE_CERTIFICATE_KIND')
    A=fraction_divisor_equivalence_data(goal)
    return {'status':'PROVED',
            'claim':'EXISTENCE_OF_TWO_REMAINING_POSITIVE_UNIT_DENOMINATORS_IFF_DIVISOR_SHELL',
            'assumptions':['n_positive_integer','x_positive_integer',
                           'h=A*x-n_positive','T=n*x_positive'],
            'divisor_obligation':'exists_positive_d_dividing_T_squared_with_h_dividing_T_plus_d_and_T_plus_T_squared_over_d',
            'reconstruction':{'y':'(T+d)/h','z':'(T+T*T/d)/h'},
            'sorted_first_denominator_necessary_bounds':'n/A < x <= 3*n/A',
            'numerator':A,
            'unconditional_fraction_existence_proved':False,
            'scope':'NECESSARY_AND_SUFFICIENT_EXACT_FIXED_FIRST_DENOMINATOR_DIVISOR_CRITERION'}


def fraction_shell_obstruction_data(goal):
    """Pin one candidate first denominator; obstruction is NOT to the fraction."""
    exact(goal,('relation','numerator','denominator','shift'))
    A,n,c=map(integer,(goal['numerator'],goal['denominator'],goal['shift']))
    req(2<=A<=16 and n>=1 and 1<=c<=1024,
        'INTEGER_SHELL_OBSTRUCTION_DOMAIN')
    if (n+c)%A:
        raise IntegerResearchError('INTEGER_SHELL_OBSTRUCTION_FIRST_NONINTEGER')
    x=(n+c)//A
    return A,n,c,x,n*x


def trial_factors_bounded(number):
    """One bounded, foreground factorization; incomplete is a resource state."""
    result=[];value=number;p=2
    while p*p<=value:
        if p>MAX_DIVISOR_WORK:
            raise IntegerResearchResource('INTEGER_SHELL_FACTORIZATION_BUDGET')
        if value%p==0:
            exp=0
            while value%p==0:
                exp+=1;value//=p
            result.append([p,exp])
        p=3 if p==2 else p+2
    if value>1:
        result.append([value,1])
    return result


def lucas_primality_certificate(p, proof, depth=0, work=None):
    """Independently check Lucas/Pratt or partial-factor Pocklington proof.

    If a^(p-1)=1 mod p and a^((p-1)/q)!=1 mod p for *every*
    distinct prime q dividing p-1, a has order p-1 in (Z/pZ)^*.
    Its order cannot exceed phi(p), hence p is prime. The complete
    p-1 factorization and each q's primality are checked recursively;
    no probabilistic-prime or large-number trial-division oracle is used.
    """
    if work is None:
        work=[0]
    work[0]+=1
    req(work[0]<=2048 and depth<=64,'INTEGER_PRATT_CERTIFICATE_RESOURCE_BOUND')
    p=integer(p)
    req(p>=2 and type(proof) is dict,'INTEGER_PRATT_PRIME_SHAPE')
    if p==2:
        exact(proof,('kind',))
        req(proof['kind']=='two','INTEGER_PRATT_BASE_CASE')
        return True
    req(proof.get('kind') in ('lucas','pocklington') and p%2==1,
        'INTEGER_PRATT_ODD_COMPOSITE')
    if proof['kind']=='lucas':
        exact(proof,('kind','base','factors'))
        a=integer(proof['base'])
        req(1<a<p,'INTEGER_PRATT_BASE_RANGE')
    else:
        exact(proof,('kind','bases','factors'))
        req(type(proof['bases']) is list,
            'INTEGER_POCKLINGTON_BASES_SHAPE')
    factors=proof['factors']
    req(type(factors) is list and 1<=len(factors)<=32,
        'INTEGER_PRATT_FACTOR_COUNT')
    product_value=1
    previous=1
    for row in factors:
        req(type(row) is list and len(row)==3,
            'INTEGER_PRATT_FACTORIZATION_ROW')
        q,e,nested=row
        q,e=integer(q),integer(e)
        req(previous<q<p and 1<=e<=256,
            'INTEGER_PRATT_FACTORIZATION_ORDER')
        previous=q
        lucas_primality_certificate(q,nested,depth+1,work)
        product_value*=q**e
        req(product_value<=p-1,'INTEGER_PRATT_FACTORIZATION_OVERSHOOT')
    if proof['kind']=='lucas':
        req(product_value==p-1,'INTEGER_PRATT_FACTORIZATION_INCOMPLETE')
        req(pow(a,p-1,p)==1,'INTEGER_PRATT_FERMAT_CONDITION')
        for q,e,nested in factors:
            req(pow(a,(p-1)//q,p)!=1,'INTEGER_PRATT_ORDER_CONDITION')
    else:
        # Pocklington: F=prod(q^e) divides p-1 and F>sqrt(p).
        # For each q|F, a_q^(p-1)=1 (mod p) and
        # gcd(a_q^((p-1)/q)-1,p)=1. Every prime r|p then has
        # r == 1 (mod F), so r>sqrt(p); hence p has one prime factor.
        req((p-1)%product_value==0 and product_value>isqrt(p),
            'INTEGER_POCKLINGTON_INSUFFICIENT_FACTORIZATION')
        req(len(proof['bases'])==len(factors),
            'INTEGER_POCKLINGTON_BASE_COUNT')
        for (q,e,nested),candidate in zip(factors,proof['bases']):
            base=integer(candidate)
            req(1<base<p and pow(base,p-1,p)==1,
                'INTEGER_POCKLINGTON_FERMAT_CONDITION')
            req(gcd(pow(base,(p-1)//q,p)-1,p)==1,
                'INTEGER_POCKLINGTON_GCD_CONDITION')
    return True


def prime_factor_certificate(factors,number):
    """Exact factor certificate: legacy trial division or recursive Pratt.

    Historical [p,e] rows retain their original verification semantics.
    New [p,e,proof] rows permit large primes with full Lucas certificates.
    Returns the canonical [p,e] factors used by divisor residue routines.
    """
    req(type(factors) is list and len(factors)<=32,
        'INTEGER_SHELL_PRIME_FACTOR_CERTIFICATE_SHAPE')
    product_value=1
    previous=1
    canonical=[]
    for row in factors:
        req(type(row) is list and len(row) in (2,3),
            'INTEGER_SHELL_PRIME_FACTOR_ROW')
        p,e=map(integer,row[:2])
        req(p>previous and e>=1 and e<=256,
            'INTEGER_SHELL_PRIME_FACTOR_ORDER')
        previous=p
        if len(row)==3:
            lucas_primality_certificate(p,row[2])
        else:
            if isqrt(p)>MAX_DIVISOR_WORK:
                raise IntegerResearchResource('INTEGER_SHELL_PRIMALITY_CHECK_BUDGET')
            req(all(p%candidate!=0 for candidate in range(2,isqrt(p)+1)),
                'INTEGER_SHELL_NONPRIME_FACTOR')
        product_value*=p**e
        req(product_value<=number,'INTEGER_SHELL_FACTOR_PRODUCT_OVERSHOOT')
        canonical.append([p,e])
    req(product_value==number,'INTEGER_SHELL_FACTOR_PRODUCT_INCOMPLETE')
    return canonical


def certified_prime_solve(goal):
    exact(goal,('relation','number','proof'))
    lucas_primality_certificate(goal['number'],goal['proof'])
    return {'kind':'prime_witness'}


def certified_prime_check(goal,witness):
    exact(witness,('kind',))
    req(witness['kind']=='prime_witness','INTEGER_PRATT_CERTIFICATE_KIND')
    certified_prime_solve(goal)
    return {'status':'PROVED','claim':'THE_DECLARED_INTEGER_IS_PRIME',
            'prime':goal['number'], 'scope':'ONE_EXACT_INTEGER'}


def certified_factorization_solve(goal):
    exact(goal,('relation','number','factors'))
    n=integer(goal['number'])
    req(n>=2,'INTEGER_FACTORIZATION_NUMBER')
    prime_factor_certificate(goal['factors'],n)
    return {'kind':'factored_integer'}


def certified_factorization_check(goal,witness):
    exact(witness,('kind',))
    req(witness['kind']=='factored_integer','INTEGER_FACTORIZATION_CERTIFICATE_KIND')
    certified_factorization_solve(goal)
    return {'status':'PROVED','claim':'EXACT_COMPLETE_PRIME_FACTORIZATION',
            'number':goal['number'],
            'prime_factors':prime_factor_certificate(goal['factors'],goal['number']),
            'scope':'ONE_EXACT_INTEGER'}


def dyadic_pocklington_domain(goal):
    """A bounded, general Proth-like prime-discovery search.

    A large power of two dividing n-1 can furnish Pocklington's
    F>sqrt(n) condition without factoring the remaining cofactor.
    This is a *sufficient* certificate search, never a primality decision
    procedure when the condition or searched bases do not succeed.
    """
    exact(goal,('relation','number','base_limit'))
    n=integer(goal['number']);limit=integer(goal['base_limit'])
    req(n>=3 and n%2==1 and 2<=limit<=64,
        'INTEGER_DYADIC_POCKLINGTON_DOMAIN')
    power=0; cofactor=n-1
    while cofactor%2==0:
        cofactor//=2
        power+=1
    req(2**power>isqrt(n),
        'INTEGER_DYADIC_POCKLINGTON_INSUFFICIENT_POWER')
    return n,limit,power


def dyadic_pocklington_solve(goal):
    n,limit,power=dyadic_pocklington_domain(goal)
    for a in range(2,min(limit,n-1)+1):
        if pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//2,n)-1,n)==1:
            return {'kind':'dyadic_pocklington','base':a,'power':power}
    raise IntegerResearchError('INTEGER_DYADIC_POCKLINGTON_NO_BASE_IN_BUDGET')


def dyadic_pocklington_check(goal,witness):
    exact(witness,('kind','base','power'))
    n,limit,power=dyadic_pocklington_domain(goal)
    a=integer(witness['base'])
    req(witness['kind']=='dyadic_pocklington' and
        2<=a<=min(n-1,limit) and witness['power']==power,
        'INTEGER_DYADIC_POCKLINGTON_CERTIFICATE_SHAPE')
    lucas_primality_certificate(n,{'kind':'pocklington',
        'factors':[[2,power,{'kind':'two'}]],'bases':[a]})
    return {'status':'PROVED','claim':'THE_DECLARED_INTEGER_IS_PRIME',
            'prime':n,'discovered_base':a,
            'known_factor_of_n_minus_1':2**power,
            'scope':'EXACT_DYADIC_POCKLINGTON_PRIME_CERTIFICATE'}


def certified_composite_solve(goal):
    exact(goal,('relation','number','divisor'))
    n,d=integer(goal['number']),integer(goal['divisor'])
    req(n>=4 and 1<d<n and n%d==0,
        'INTEGER_COMPOSITE_NONTRIVIAL_DIVISOR_REQUIRED')
    return {'kind':'composite_divisor'}


def certified_composite_check(goal,witness):
    exact(witness,('kind',))
    req(witness['kind']=='composite_divisor',
        'INTEGER_COMPOSITE_CERTIFICATE_KIND')
    certified_composite_solve(goal)
    return {'status':'REFUTED','claim':'THE_DECLARED_INTEGER_IS_PRIME',
            'composite':goal['number'],'nontrivial_divisor':goal['divisor'],
            'scope':'ONE_EXACT_INTEGER'}


def valuation_at(n, prime):
    """Exact valuation of a strictly positive integer; not a primality oracle."""
    order=0
    while n % prime == 0:
        n//=prime
        order+=1
    return order


def valuation_obstruction_data(goal):
    """Necessary linear valuation system of positive monomial equalities.

    For C_i * product(x_j**a_ij) = D_i * product(x_j**b_ij),
    every positive integer solution has integer p-adic valuations v_j with
    sum((a_ij-b_ij)*v_j) = v_p(D_i)-v_p(C_i).
    An integral linear combination with a gcd obstruction proves that no
    positive integer solution can exist. This is a *sufficient* refutation
    rule, not a decision procedure for arbitrary Diophantine systems.
    """
    req(type(goal) is dict and set(goal) in (
        {'relation','variables','equations','prime'},
        {'relation','variables','equations','prime','prime_proof'}),
        'INTEGER_VALUATION_FIELDS')
    names=goal['variables']
    req(type(names) is list and 1 <= len(names) <= 8 and
        all(type(name) is str and name.isidentifier() for name in names) and
        len(set(names))==len(names), 'INTEGER_VALUATION_VARIABLES')
    p=integer(goal['prime'])
    req(p>=2,'INTEGER_VALUATION_PRIME_DOMAIN')
    if 'prime_proof' in goal:
        lucas_primality_certificate(p,goal['prime_proof'])
    else:
        # Legacy exact trial certification is intentionally bounded.
        prime_factor_certificate([[p,1]],p)
    equations=goal['equations']
    req(type(equations) is list and 1<=len(equations)<=6,
        'INTEGER_VALUATION_EQUATIONS')
    coeffs=[];rhs=[]
    for row in equations:
        exact(row,('left_constant','left_powers','right_constant','right_powers'))
        C=integer(row['left_constant']);D=integer(row['right_constant'])
        req(C>0 and D>0,'INTEGER_VALUATION_POSITIVE_CONSTANTS')
        powers=[]
        for side in ('left_powers','right_powers'):
            values=row[side]
            req(type(values) is dict and set(values)<=set(names),
                'INTEGER_VALUATION_POWERS_DOMAIN')
            powers.append(values)
            for exponent in values.values():
                req(type(exponent) is int and 0<=exponent<=16,
                    'INTEGER_VALUATION_EXPONENT')
        left,right=powers
        coeffs.append([left.get(name,0)-right.get(name,0) for name in names])
        rhs.append(valuation_at(D,p)-valuation_at(C,p))
    return names,p,coeffs,rhs


def valuation_combination_obstruction(coeffs,rhs,multipliers):
    req(type(multipliers) is list and len(multipliers)==len(coeffs) and
        all(type(k) is int and -8<=k<=8 for k in multipliers) and
        any(multipliers),'INTEGER_VALUATION_COMBINATION')
    columns=[sum(k*row[j] for k,row in zip(multipliers,coeffs))
             for j in range(len(coeffs[0]))]
    required=sum(k*b for k,b in zip(multipliers,rhs))
    modulus=reduce(gcd,(abs(x) for x in columns),0)
    # gcd=0 means every coefficient vanishes, so required must equal 0.
    return modulus,required,(required != 0 if modulus==0
                             else required % modulus != 0)


def valuation_nonnegative_gap(coeffs,rhs,multipliers):
    """Certified gap in the nonnegative valuation semigroup.

    This is intentionally only a sufficient rule. If all combined weights
    have one sign, a positive sum is either zero or at least its smallest
    nonzero weight. The integer valuations themselves are nonnegative.
    """
    columns=[sum(k*row[j] for k,row in zip(multipliers,coeffs))
             for j in range(len(coeffs[0]))]
    required=sum(k*b for k,b in zip(multipliers,rhs))
    if all(a>=0 for a in columns):
        positive=[a for a in columns if a>0]
        least=min(positive) if positive else 0
        impossible=required<0 or (bool(positive) and 0<required<least)
        return 'NONNEGATIVE',least,required,impossible
    if all(a<=0 for a in columns):
        positive=[-a for a in columns if a<0]
        least=min(positive) if positive else 0
        impossible=required>0 or (bool(positive) and 0<-required<least)
        return 'NONPOSITIVE',least,required,impossible
    return 'MIXED',0,required,False


def valuation_finite_envelope(coeffs,rhs,multipliers,max_states=4096):
    """Exact finite infeasibility certificate for A*v=b, v>=0 integer.

    A positive integer combination of the original rows gives c*v=t,
    all c_j>0.  Every putative solution therefore satisfies
    0<=v_j<=floor(t/c_j).  Exhausting this *proved* bounded box is
    sound even when individual original rows have negative coefficients.
    This is not a finite approximation to an unbounded theorem.
    """
    valuation_combination_obstruction(coeffs,rhs,multipliers)
    weights=[sum(k*row[j] for k,row in zip(multipliers,coeffs))
             for j in range(len(coeffs[0]))]
    target=sum(k*b for k,b in zip(multipliers,rhs))
    if target<0 or not all(weight>0 for weight in weights):
        return None
    caps=[target//weight for weight in weights]
    states=1
    for cap in caps:
        states*=cap+1
        if states>max_states:
            return None
    for vector in product(*(range(cap+1) for cap in caps)):
        if all(sum(a*v for a,v in zip(row,vector))==b
               for row,b in zip(coeffs,rhs)):
            return None
    return {'kind':'prime_adic_finite_envelope',
            'row_multipliers':list(multipliers),
            'variable_caps':caps,'examined_states':states}


def valuation_obstruction_solve(goal):
    _,_,coeffs,rhs=valuation_obstruction_data(goal)
    # Small finite search for a *proof certificate*, never a finite-integers
    # search masquerading as a proof of a quantified statement.
    m=len(coeffs)
    for radius in (1,2):
        for values in product(range(-radius,radius+1),repeat=m):
            if max(map(abs,values))!=radius:
                continue
            modulus,target,contradiction=valuation_combination_obstruction(
                coeffs,rhs,list(values))
            if contradiction:
                return {'kind':'prime_adic_linear_contradiction',
                        'row_multipliers':list(values),
                        'gcd':modulus,'required_valuation':target}
    for radius in (1,2):
        for values in product(range(-radius,radius+1),repeat=m):
            if max(map(abs,values))!=radius:
                continue
            direction,least,target,contradiction=valuation_nonnegative_gap(
                coeffs,rhs,list(values))
            if contradiction:
                return {'kind':'prime_adic_nonnegative_gap',
                        'row_multipliers':list(values),
                        'direction':direction,'least_positive_weight':least,
                        'required_valuation':target}
    for radius in (1,2):
        for values in product(range(-radius,radius+1),repeat=m):
            if max(map(abs,values))!=radius:
                continue
            # Bound the discovery work independently of the checker's larger
            # certificate-verification envelope. No unrestricted enumeration.
            certificate=valuation_finite_envelope(coeffs,rhs,list(values),128)
            if certificate is not None:
                return certificate
    raise IntegerResearchError('INTEGER_VALUATION_NO_CERTIFICATE_IN_BOUND')


def valuation_obstruction_check(goal,witness):
    names,p,coeffs,rhs=valuation_obstruction_data(goal)
    req(type(witness) is dict,'INTEGER_VALUATION_CERTIFICATE_SHAPE')
    if witness.get('kind')=='prime_adic_linear_contradiction':
        exact(witness,('kind','row_multipliers','gcd','required_valuation'))
        modulus,target,contradiction=valuation_combination_obstruction(
            coeffs,rhs,witness['row_multipliers'])
        req(type(witness['gcd']) is int and type(witness['required_valuation']) is int
            and witness['gcd']==modulus and
            witness['required_valuation']==target and contradiction,
            'INTEGER_VALUATION_FALSE_OBSTRUCTION')
        reason={'obstruction_gcd':modulus}
    elif witness.get('kind')=='prime_adic_finite_envelope':
        exact(witness,('kind','row_multipliers','variable_caps',
                       'examined_states'))
        req(type(witness['variable_caps']) is list and
            len(witness['variable_caps'])==len(names) and
            all(type(cap) is int and cap>=0 for cap in witness['variable_caps']) and
            type(witness['examined_states']) is int and
            witness['examined_states']>=1,
            'INTEGER_VALUATION_ENVELOPE_TYPES')
        # Reconstruct the exact envelope and examine every licensed integer
        # valuation.  Do not accept supplied caps or an arbitrary assertion
        # that a finite search was complete.
        checked=valuation_finite_envelope(coeffs,rhs,witness['row_multipliers'])
        req(checked is not None and checked==witness,
            'INTEGER_VALUATION_FALSE_ENVELOPE')
        reason={'variable_caps':checked['variable_caps'],
                'examined_states':checked['examined_states'],
                'envelope_multipliers':checked['row_multipliers']}
        target=sum(k*b for k,b in zip(witness['row_multipliers'],rhs))
    else:
        exact(witness,('kind','row_multipliers','direction',
                       'least_positive_weight','required_valuation'))
        req(witness['kind']=='prime_adic_nonnegative_gap',
            'INTEGER_VALUATION_CERTIFICATE_KIND')
        # The multiplier domain is checked in the gcd routine even when the
        # nonnegative-cone route, not divisibility, supplies the contradiction.
        valuation_combination_obstruction(coeffs,rhs,witness['row_multipliers'])
        direction,least,target,contradiction=valuation_nonnegative_gap(
            coeffs,rhs,witness['row_multipliers'])
        req(type(witness['least_positive_weight']) is int and
            type(witness['required_valuation']) is int and
            witness['direction']==direction and
            witness['least_positive_weight']==least and
            witness['required_valuation']==target and contradiction,
            'INTEGER_VALUATION_FALSE_SEMIGROUP_GAP')
        reason={'cone_direction':direction,'least_positive_weight':least}
    return {'status':'REFUTED',
            'claim':'NO_POSITIVE_INTEGER_SOLUTION_TO_THE_DECLARED_MONOMIAL_SYSTEM',
            'prime':p,'variables':names,
            'row_multipliers':witness['row_multipliers'],
            **reason,'required_valuation':target,
            'scope':'EXACT_UNBOUNDED_POSITIVE_INTEGER_MONOMIAL_EQUALITIES_ONLY'}


def valuation_discovery_domain(goal):
    """Discover candidate obstructing primes from exact input constants.

    No unverified large cofactor is silently promoted to prime. A factoring
    budget failure remains a resource limitation, not evidence of existence.
    """
    exact(goal,('relation','variables','equations'))
    expanded={**goal,'relation':'integer_valuation_obstruction','prime':2}
    valuation_obstruction_data(expanded)
    primes=set()
    for row in goal['equations']:
        for constant in (row['left_constant'],row['right_constant']):
            for prime,_ in trial_factors_bounded(constant):
                primes.add(prime)
    return sorted(primes)


def valuation_discovery_solve(goal):
    for p in valuation_discovery_domain(goal):
        precise={**goal,'relation':'integer_valuation_obstruction','prime':p}
        try:
            proof=valuation_obstruction_solve(precise)
        except IntegerResearchError as error:
            if str(error)=='INTEGER_VALUATION_NO_CERTIFICATE_IN_BOUND':
                continue
            raise
        return {'kind':'discovered_prime_adic_obstruction',
                'prime':p,'valuation_proof':proof}
    raise IntegerResearchError('INTEGER_VALUATION_NO_CERTIFICATE_IN_BOUND')


def valuation_discovery_check(goal,witness):
    exact(witness,('kind','prime','valuation_proof'))
    req(witness['kind']=='discovered_prime_adic_obstruction',
        'INTEGER_VALUATION_DISCOVERY_KIND')
    p=integer(witness['prime'])
    req(p in valuation_discovery_domain(goal),
        'INTEGER_VALUATION_DISCOVERY_UNLICENSED_PRIME')
    precise={**goal,'relation':'integer_valuation_obstruction','prime':p}
    proven=valuation_obstruction_check(precise,witness['valuation_proof'])
    proven['discovery']='BOUNDED_EXACT_CONSTANT_FACTOR_PRIME_SELECTION'
    return proven


def reachable_divisor_residues(factors,modulus):
    residues={1%modulus}
    for p,e in factors:
        residues={r*pow(p,k,modulus)%modulus for r in residues
                  for k in range(2*e+1)}
    return sorted(residues)


def divisor_complement_residue_choices(factors,modulus):
    """Exact divisor/complement residues from a certified factorization.

    For T=prod p^e, every d|T^2 has unique exponents j in [0,2e]
    and complementary T^2/d has exponents 2e-j. This DP does not use
    modular inverses, so it works when gcd(T,modulus)>1 as well.
    """
    choices={(1%modulus,1%modulus):1}
    if sum(2*e+1 for _,e in factors)>2048:
        raise IntegerResearchResource('INTEGER_DIVISOR_PAIR_EXPONENT_BUDGET')
    for p,e in factors:
        upcoming={}
        for (r,s),d in choices.items():
            for j in range(2*e+1):
                key=(r*pow(p,j,modulus)%modulus,
                     s*pow(p,2*e-j,modulus)%modulus)
                upcoming.setdefault(key,d*p**j)
                if len(upcoming)>65536:
                    raise IntegerResearchResource('INTEGER_DIVISOR_PAIR_RESIDUE_STATES')
        choices=upcoming
    return choices


def fraction_shell_obstruction_solve(goal):
    A,n,c,x,T=fraction_shell_obstruction_data(goal)
    factors=trial_factors_bounded(T)
    if len(factors)>32:
        raise IntegerResearchResource('INTEGER_SHELL_TOO_MANY_FACTORS')
    pairs=divisor_complement_residue_choices(factors,c)
    if ((-T)%c,(-T)%c) in pairs:
        raise IntegerResearchError('INTEGER_SHELL_DIVISOR_RESIDUE_SURVIVES')
    return {'kind':'fixed_first_denominator_obstruction','prime_factors':factors}


def fraction_shell_obstruction_check(goal,witness):
    exact(witness,('kind','prime_factors'))
    req(witness['kind']=='fixed_first_denominator_obstruction',
        'INTEGER_SHELL_CERTIFICATE_KIND')
    A,n,c,x,T=fraction_shell_obstruction_data(goal)
    factors=prime_factor_certificate(witness['prime_factors'],T)
    pairs=divisor_complement_residue_choices(factors,c)
    target=(-T)%c
    req((target,target) not in pairs,'INTEGER_SHELL_OBSTRUCTION_NOT_PROVEN')
    return {'status':'REFUTED',
            'claim':'NO_POSITIVE_TWO_UNIT_FRACTION_COMPLETION_AT_THIS_FIRST_DENOMINATOR',
            'numerator':A,'denominator':n,'first_denominator':x,
            'shift':c,'factorization':factors,
            'possible_divisor_residue_pairs':sorted([list(pair) for pair in pairs]),
            'required_divisor_residue_pair':[target,target],
            'original_fraction_refuted':False,
            'scope':'ONE_FIXED_FIRST_DENOMINATOR_ONLY_OTHER_FIRST_DENOMINATORS_UNTESTED'}


def fraction_divisor_residue_discovery_solve(goal):
    """Find a divisor via exact two-sided finite residue-state DP."""
    A,n,c,x,T=fraction_shell_obstruction_data(goal)
    factors=trial_factors_bounded(T)
    if len(factors)>32:
        raise IntegerResearchResource('INTEGER_DIVISOR_SEARCH_FACTOR_STATE_LIMIT')
    choices=divisor_complement_residue_choices(factors,c)
    target=(-T)%c
    if (target,target) not in choices:
        return {'kind':'residue_divisor_obstruction','prime_factors':factors}
    d=choices[(target,target)]
    fraction_divisor_instance_data({'relation':'unit_fraction_divisor_instance',
                                    'numerator':A,'denominator':n,
                                    'shift':c,'divisor':d})
    return {'kind':'residue_divisor_witness','divisor':d}


def fraction_divisor_residue_discovery_check(goal,witness):
    req(type(witness) is dict and 'kind' in witness,
        'INTEGER_DIVISOR_SEARCH_CERTIFICATE_SHAPE')
    A,n,c,x,T=fraction_shell_obstruction_data(goal)
    if witness['kind']=='residue_divisor_obstruction':
        exact(witness,('kind','prime_factors'))
        checked=fraction_shell_obstruction_check(
            {**goal,'relation':'unit_fraction_shell_obstruction'},
            {'kind':'fixed_first_denominator_obstruction',
             'prime_factors':witness['prime_factors']})
        checked['discovery']='EXACT_DIVISOR_COMPLEMENT_RESIDUE_SEARCH_MISSING_PAIR'
        return checked
    exact(witness,('kind','divisor'))
    req(witness['kind']=='residue_divisor_witness',
        'INTEGER_DIVISOR_SEARCH_CERTIFICATE_KIND')
    g={'relation':'unit_fraction_divisor_instance','numerator':A,
       'denominator':n,'shift':c,'divisor':witness['divisor']}
    checked=fraction_divisor_instance_check(
        g,{'kind':'exact_divisor_witness',
           'denominators':list(fraction_divisor_instance_data(g))})
    checked['discovery']='EXACT_DIVISOR_COMPLEMENT_RESIDUE_RECONSTRUCTION'
    checked['selected_divisor']=witness['divisor']
    return checked


def fixed_rational_shell_domain(goal):
    """The complete interval for a *least* unit denominator, not a search guess.

    If A/n = 1/x+1/y+1/z and x=min(x,y,z), then
    n/A < x <= 3n/A.  The strict lower bound follows because two
    additional positive unit fractions remain. The upper bound follows
    from A/n <= 3/x. These bounds are exact over positive integers.
    """
    exact(goal,('relation','numerator','denominator','max_first_denominators'))
    A,n,cap=map(integer,(goal['numerator'],goal['denominator'],
                         goal['max_first_denominators']))
    req(2<=A<=16 and n>=1 and 1<=cap<=4096,
        'INTEGER_FIXED_SHELL_GOAL_DOMAIN')
    first=n//A+1
    last=(3*n)//A
    return A,n,cap,first,last


def checked_fixed_shell_obstructions(A,n,first,rows):
    """Independently check each negative slice; do not rerun discovery.

    Certified prime factors of T=n*x describe *all* divisors of T^2.
    The two-sided modular divisor DP therefore proves that this x
    cannot complete the fraction if the required residue pair is absent.
    No inverse of T modulo h is assumed.
    """
    req(type(rows) is list and len(rows)<=4096,
        'INTEGER_FIXED_SHELL_ROWS')
    previous=first-1
    for row in rows:
        exact(row,('first_denominator','prime_factors'))
        x=row['first_denominator']
        req(type(x) is int and previous<x and x>=first,
            'INTEGER_FIXED_SHELL_ROW_COVERAGE')
        previous=x
        T=n*x
        h=A*x-n
        req(h>0,'INTEGER_FIXED_SHELL_POSITIVE_RESIDUAL')
        factors=prime_factor_certificate(row['prime_factors'],T)
        targets=divisor_complement_residue_choices(factors,h)
        req(((-T)%h,(-T)%h) not in targets,
            'INTEGER_FIXED_SHELL_FALSE_OBSTRUCTION')


def fixed_rational_shell_check(goal,witness):
    A,n,cap,first,last=fixed_rational_shell_domain(goal)
    exact(witness,('kind','denominators') if witness.get('kind')=='solution'
          else ('kind','obstructions'))
    if witness['kind']=='solution':
        values=witness['denominators']
        req(type(values) is list and len(values)==3,
            'INTEGER_FIXED_SHELL_WITNESS_SHAPE')
        x,y,z=map(integer,values)
        req(min(x,y,z)>0 and first<=x<=min(last,first+cap-1) and
            A*x*y*z==n*(x*y+x*z+y*z),
            'INTEGER_FIXED_SHELL_FALSE_WITNESS')
        return {'status':'PROVED','claim':'THIS_FIXED_RATIONAL_HAS_THREE_POSITIVE_UNIT_FRACTIONS',
                'denominators':values,'scope':'ONE_FIXED_RATIONAL_ONLY'}
    req(witness['kind']=='complete_obstruction',
        'INTEGER_FIXED_SHELL_CERTIFICATE_KIND')
    req(max(0,last-first+1)<=cap and
        len(witness['obstructions'])==max(0,last-first+1),
        'INTEGER_FIXED_SHELL_INCOMPLETE_DOMAIN')
    checked_fixed_shell_obstructions(A,n,first,witness['obstructions'])
    req([r['first_denominator'] for r in witness['obstructions']]==
        list(range(first,last+1)),
        'INTEGER_FIXED_SHELL_UNCHECKED_CANDIDATES')
    return {'status':'REFUTED',
            'claim':'NO_THREE_POSITIVE_UNIT_FRACTIONS_FOR_THIS_EXACT_FIXED_RATIONAL',
            'numerator':A,'denominator':n,
            'first_denominator_interval':[first,last],
            'exhaustively_disproved_candidates':len(witness['obstructions']),
            'scope':'EXACT_FIXED_RATIONAL_ONLY_NOT_A_UNIVERSAL_CONJECTURE_REFUTATION'}


def fixed_rational_shell_search(goal,frontier,budget):
    """Resumable, bounded exact proof discovery over a *finite* theorem shell.

    Each saved row is already a mathematical certificate. On resumption
    every row is independently checked from the original goal, preventing
    fabricated cursors from skipping candidates. Template/resource limits
    are never interpreted as mathematical impossibility.
    """
    A,n,cap,first,last=fixed_rational_shell_domain(goal)
    req(type(budget) is int and budget>0,
        'INTEGER_FIXED_SHELL_SEARCH_BUDGET')
    if frontier is None:
        x,rows,deferred,hints=first,[],[],{}
    else:
        req(type(frontier) is dict and set(frontier) in (
            {'next_first_denominator','obstructions','deferred'},
            {'next_first_denominator','obstructions','deferred','factorization_hints'}),
            'INTEGER_FIXED_SHELL_FRONTIER_FIELDS')
        x,rows=frontier['next_first_denominator'],frontier['obstructions']
        deferred=frontier['deferred']
        hints=frontier.get('factorization_hints',{})
        req(type(x) is int and first<=x<=min(last+1,first+cap) and
            type(rows) is list and type(deferred) is list and
            all(type(i) is int for i in deferred) and
            sorted(deferred)==deferred and len(set(deferred))==len(deferred) and
            len(rows)+len(deferred)==x-first,
            'INTEGER_FIXED_SHELL_FRONTIER_SHAPE')
        checked_fixed_shell_obstructions(A,n,first,rows)
        req(sorted([r['first_denominator'] for r in rows]+deferred)==
            list(range(first,x)),
            'INTEGER_FIXED_SHELL_FRONTIER_MISSING_CANDIDATE')
        # Hints are *untrusted* factorization proposals, not assertions of
        # primality. Check the complete product and every prime certificate
        # independently before allowing any old deferred x to be discharged.
        req(type(hints) is dict and len(hints)<=32,
            'INTEGER_FIXED_SHELL_HINT_COUNT')
        for key,cert in hints.items():
            req(type(key) is str and key.isascii() and key.isdecimal() and
                key==str(int(key)) and first<=int(key)<=last and
                int(key)<first+cap,
                'INTEGER_FIXED_SHELL_HINT_KEY')
            prime_factor_certificate(cert,n*int(key))
        # A caller's saved frontier is immutable evidence. Never append into
        # the object supplied by the caller during a later search attempt.
        rows=list(rows)
        deferred=list(deferred)
        hints=dict(hints)
    work=0
    limit=min(last+1,first+cap)

    # Repair the lost deferred frontier: a supplied, independently checked
    # factorization can settle a previously resource-limited first denominator.
    # The previous candidate's unsolved status was never an obstruction.
    for prior in list(deferred):
        if work>=min(4096,budget):
            break
        raw=hints.get(str(prior))
        if raw is None:
            continue
        T=n*prior
        h=A*prior-n
        factors=prime_factor_certificate(raw,T)
        try:
            choices=divisor_complement_residue_choices(factors,h)
        except IntegerResearchResource:
            work+=1
            continue
        target=(-T)%h
        if (target,target) in choices:
            d=choices[(target,target)]
            witness={'kind':'solution','denominators':
                     [prior,(T+d)//h,(T+(T*T)//d)//h]}
            fixed_rational_shell_check(goal,witness)
            return witness,None,work+1,False
        rows.append({'first_denominator':prior,'prime_factors':raw})
        rows.sort(key=lambda row:row['first_denominator'])
        deferred.remove(prior)
        hints.pop(str(prior),None)
        work+=1

    while x<limit and work<min(4096,budget):
        T=n*x
        h=A*x-n
        req(h>0,'INTEGER_FIXED_SHELL_RESIDUAL_NONPOSITIVE')
        try:
            raw=hints.get(str(x))
            factors=(prime_factor_certificate(raw,T) if raw is not None
                     else trial_factors_bounded(T))
            req(len(factors)<=32,'INTEGER_FIXED_SHELL_TOO_MANY_PRIMES')
            choices=divisor_complement_residue_choices(factors,h)
        except IntegerResearchResource:
            # Defer this particular x and explore other x. A complete
            # refutation still requires *every* deferred x to be discharged;
            # an easy later witness can resolve the existence claim first.
            deferred.append(x)
            x+=1
            work+=1
            continue
        target=(-T)%h
        work+=1
        if (target,target) in choices:
            d=choices[(target,target)]
            y=(T+d)//h
            z=(T+(T*T)//d)//h
            witness={'kind':'solution','denominators':[x,y,z]}
            fixed_rational_shell_check(goal,witness)
            return witness,None,work,False
        if raw is not None:
            hints.pop(str(x),None)
        rows.append({'first_denominator':x,
                     'prime_factors':raw if raw is not None else factors})
        x+=1
    if x>last and not deferred:
        witness={'kind':'complete_obstruction','obstructions':rows}
        fixed_rational_shell_check(goal,witness)
        return witness,None,work,False
    state={'next_first_denominator':x,'obstructions':rows,'deferred':deferred}
    if hints:
        state['factorization_hints']=hints
    # A capped search with only proved obstructions is a saturated *method*.
    # An unresolved factorization remains a resource DUD even at the cap.
    return None,state,work,x>=limit and x<=last and not deferred


def prime_reduction_data(goal):
    """A prime-to-all conditional theorem, never an asserted prime premise.

    Every integer n>=2 has a prime divisor p: by strong induction, n
    is prime, or n=ab with 2<=a,b<n and a has a prime divisor.
    With n=d*p, homogeneous polynomial equations preserve their roots
    under (p,w)->(d*p,d*w).  Positivity and integrality survive d>=1.
    """
    exact(goal,('relation','index','witness_variables','positive','equations'))
    transfer={**goal,'relation':'integer_scaling_transfer'}
    return scaling_transfer_data(transfer)


def prime_reduction_solve(goal):
    return {'kind':'conditional_prime_descent','degrees':prime_reduction_data(goal)}


def prime_reduction_check(goal,witness):
    exact(witness,('kind','degrees'))
    req(witness['kind']=='conditional_prime_descent' and
        type(witness['degrees']) is list and
        witness['degrees']==prime_reduction_data(goal),
        'INTEGER_PRIME_REDUCTION_FALSE_CERTIFICATE')
    return {'status':'PROVED',
            'claim':'IF_EVERY_PRIME_HAS_POSITIVE_INTEGER_WITNESSES_THEN_EVERY_INTEGER_N_GE_2_DOES',
            'assumptions':['FOR_EVERY_PRIME_P_GE_2_EXIST_POSITIVE_INTEGER_WITNESSES',
                           'ELEMENTARY_PRIME_DIVISOR_WELL_FOUNDED_DESCENT'],
            'prime_premise_discharged':False,
            'unconditional_conjecture_proved':False,
            'degrees':witness['degrees'],
            'scope':'CONDITIONAL_PRIME_TO_COMPOSITE_TRANSPORT_ONLY'}


def affine_cover_data(goal):
    exact(goal,('relation','index','lower_bound','modulus','witness_variables',
                'equations','positive','coefficient_bound'))
    req(type(goal['modulus']) is int and 1 <= goal['modulus'] <= 16 and
        type(goal['coefficient_bound']) is int and 1 <= goal['coefficient_bound'] <= 6 and
        type(goal['witness_variables']) is list and
        len(goal['witness_variables']) <= 3,
        'INTEGER_AFFINE_SEARCH_DECLARED_SCOPE')
    cover={k:v for k,v in goal.items() if k not in ('coefficient_bound',)}
    cover['relation']='integer_residue_cover'
    cover['cases']=[]
    witness_cover_data(cover)
    return cover


def affine_terms(a,b):
    terms=[]
    if a:
        terms.append({'coefficient':[a,1],'powers':{'k':1}})
    if b:
        terms.append({'coefficient':[b,1],'powers':{}})
    return {'terms':terms}


def affine_coefficients(formula,bound):
    # Exact template membership; a forged saved frontier cannot bypass bounds.
    p=poly(formula,{'k'})
    req(set(p) <= {(),(('k',1),)} and
        all(abs(p.get(mon,0)) <= bound for mon in ((),(('k',1),))),
        'INTEGER_AFFINE_OUTSIDE_DECLARED_TEMPLATE')


def affine_cover_check(goal,witness):
    exact(witness,('kind','cases'))
    req(witness['kind']=='affine_symbolic_cover' and
        type(witness['cases']) is list, 'INTEGER_AFFINE_WITNESS')
    base=affine_cover_data(goal)
    base['cases']=witness['cases']
    for case in witness['cases']:
        for formula in case['witness'].values():
            affine_coefficients(formula,goal['coefficient_bound'])
    result=cover_replay(base,{'kind':'symbolic_cover',
                              'residues':list(range(goal['modulus']))})
    result['discovery']='FINITE_BUDGET_AFFINE_SYMBOLIC_WITNESS_SYNTHESIS'
    result['coefficient_bound']=goal['coefficient_bound']
    return result


def affine_cover_search(goal,frontier,budget):
    """Finite foreground slices; continuation carries candidate and case cursors.

    Search is over affine integer-polynomial witnesses, never over an artificial
    finite domain for n. A complete symbolic cover is independently rechecked.
    """
    req(type(budget) is int and budget>0,'INTEGER_AFFINE_SEARCH_BUDGET')
    base=affine_cover_data(goal)
    index,lower,m,variables,positive,equations,_=witness_cover_data(base)
    bound=goal['coefficient_bound']
    radix=2*bound+1
    total=radix**(2*len(variables))
    if frontier is None:
        r,cursor,cases=0,0,[]
    else:
        exact(frontier,('residue','cursor','cases'))
        r,cursor,cases=frontier['residue'],frontier['cursor'],frontier['cases']
        req(type(r) is int and 0 <= r <= m and
            type(cursor) is int and 0 <= cursor <= total and
            type(cases) is list and len(cases)==r and
            [case.get('residue') for case in cases]==list(range(r)),
            'INTEGER_AFFINE_FRONTIER_SHAPE')
        partial=dict(base,cases=cases)
        cover_verify_cases(partial)
        for case in cases:
            for formula in case['witness'].values():
                affine_coefficients(formula,bound)
    work=0
    while r<m and work<min(budget,4096):
        if cursor>=total:
            return None,{'residue':r,'cursor':cursor,'cases':cases},work,True
        candidate=cursor
        cursor+=1
        work+=1
        coeff=[]
        for _ in range(2*len(variables)):
            candidate,digit=divmod(candidate,radix)
            coeff.append(digit-bound)
        pairs=list(zip(coeff[0::2],coeff[1::2]))
        k_min=-((r-lower)//m)
        if any(a<0 or a*k_min+b<=0 for name,(a,b) in zip(variables,pairs)
               if name in positive):
            continue
        replacements={index:{():Fraction(r),(('k',1),):Fraction(m)}}
        replacements.update({name:{**({(('k',1),):Fraction(a)} if a else {}),
                                    **({():Fraction(b)} if b else {})}
                             for name,(a,b) in zip(variables,pairs)})
        if not all(not substitute(eq,replacements) for eq in equations):
            continue
        cases=cases+[{'residue':r,'witness':{
            name:affine_terms(a,b) for name,(a,b) in zip(variables,pairs)}}]
        r+=1
        cursor=0
    state={'residue':r,'cursor':cursor,'cases':cases}
    if r==m:
        witness={'kind':'affine_symbolic_cover','cases':cases}
        return witness,None,work,False
    return None,state,work,False


def polynomial_cover_data(goal):
    """A bounded discovery grammar, not a finite restriction on the integers."""
    exact(goal,('relation','index','lower_bound','modulus','witness_variables',
                'equations','positive','pivot_variable','degree_bound','coefficient_bound'))
    req(type(goal['modulus']) is int and 1 <= goal['modulus'] <= 16 and
        type(goal['degree_bound']) is int and 2 <= goal['degree_bound'] <= 4 and
        type(goal['coefficient_bound']) is int and 1 <= goal['coefficient_bound'] <= 4 and
        type(goal['witness_variables']) is list and
        1 <= len(goal['witness_variables']) <= 4 and
        goal['pivot_variable'] in goal['witness_variables'],
        'INTEGER_POLYNOMIAL_SEARCH_DECLARED_SCOPE')
    cover={k:v for k,v in goal.items()
           if k not in ('pivot_variable','degree_bound','coefficient_bound')}
    cover['relation']='integer_residue_cover'
    cover['cases']=[]
    witness_cover_data(cover)
    return cover


def polynomial_coefficients(p):
    """Convert one-variable rational polynomial to ascending exact coefficients."""
    if not p:
        return []
    degree=max((mon[0][1] if mon else 0 for mon in p),default=0)
    req(all(not mon or (len(mon)==1 and mon[0][0]=='k') for mon in p),
        'INTEGER_POLYNOMIAL_NOT_UNIVARIATE')
    return [p.get((),Fraction(0))]+[p.get((('k',i),),Fraction(0))
                                     for i in range(1,degree+1)]


def polynomial_from_coefficients(coefficients):
    return {(() if i==0 else (('k',i),)):co for i,co in
            enumerate(coefficients) if co}


def divide_polynomials_exact(numerator,denominator):
    """Q[k] exact division; a fractional but integer-valued quotient is allowed."""
    a=polynomial_coefficients(numerator)
    b=polynomial_coefficients(denominator)
    if not b or b[-1]==0:
        return None
    if not a:
        return {}
    q=[Fraction(0)]*max(0,(len(a)-len(b)+1))
    while len(a)>=len(b):
        step=len(a)-len(b)
        factor=a[-1]/b[-1]
        q[step]=factor
        for i,co in enumerate(b):
            a[i+step]-=factor*co
        while a and not a[-1]:
            a.pop()
    return polynomial_from_coefficients(q) if not a else None


def rational_square_root_exact(number):
    """Square roots in Q only; never use a floating-point approximation."""
    if number < 0:
        return None
    top,bottom=isqrt(number.numerator),isqrt(number.denominator)
    return (Fraction(top,bottom) if top*top==number.numerator and
            bottom*bottom==number.denominator else None)


def polynomial_square_root_exact(p):
    """Reconstruct a Q[k] square root from its leading coefficients.

    The final multiplication is compulsory: the recurrence alone cannot
    certify lower-degree coefficients of an alleged square.
    """
    coefficients=polynomial_coefficients(p)
    if not coefficients:
        return {}
    degree=len(coefficients)-1
    if degree%2:
        return None
    half=degree//2
    leading=rational_square_root_exact(coefficients[-1])
    if leading is None or not leading:
        return None
    root=[Fraction(0)]*(half+1)
    root[half]=leading
    for j in range(half-1,-1,-1):
        order=half+j
        known=sum(root[a]*root[b] for a in range(j+1,half+1)
                  for b in range(j+1,half+1) if a+b==order)
        root[j]=(coefficients[order]-known)/(2*leading)
    candidate=polynomial_from_coefficients(root)
    return candidate if mul(candidate,candidate)==p else None


def derive_quadratic_pivot(cover,pivot,residue,seeds):
    """Exact algebraic pivot discovery for equations of degree <= 2 in pivot.

    Candidate roots must be honest polynomials in the unbounded integer
    parameter; non-polynomial rational or algebraic functions are not promoted.
    """
    index=cover['index'];m=cover['modulus']
    equations=[poly(eq,set(cover['witness_variables'])|{index})
               for eq in cover['equations']]
    replacements={index:{():Fraction(residue),(('k',1),):Fraction(m)},
                  pivot:{((pivot,1),):Fraction(1)},**seeds}
    k_min=-((residue-cover['lower_bound'])//m)
    for equation in equations:
        after=substitute(equation,replacements)
        coefficients=[{}, {}, {}]
        valid=True
        for mon,co in after.items():
            powers=dict(mon);degree=powers.pop(pivot,0)
            if degree>2:
                valid=False
                break
            reduced=tuple(sorted(powers.items()))
            bucket=coefficients[degree]
            bucket[reduced]=bucket.get(reduced,Fraction(0))+co
        if not valid:
            continue
        c,b,a=coefficients
        if a:
            discriminant=add(mul(b,b),geo.scale(mul(a,c),Fraction(-4)))
            root=polynomial_square_root_exact(discriminant)
            if root is None:
                continue
            denomin=geo.scale(a,Fraction(2))
            options=(add(geo.scale(b,Fraction(-1)),root),
                     add(geo.scale(b,Fraction(-1)),geo.scale(root,Fraction(-1))))
            choices=[divide_polynomials_exact(value,denomin) for value in options]
        elif b:
            choices=[divide_polynomials_exact(geo.scale(c,Fraction(-1)),b)]
        else:
            continue
        for candidate in choices:
            if candidate is None or any(mon and mon[0][1]>16 for mon in candidate):
                continue
            if not integral_on_integer_halfline(candidate,k_min):
                continue
            if pivot in cover['positive'] and not strictly_positive_on_integer_halfline(candidate,k_min):
                continue
            attempt=dict(replacements,**{pivot:candidate})
            if all(not substitute(original,attempt) for original in equations):
                return candidate
    return None


def derive_linear_pivot(cover,pivot,residue,seeds):
    """Isolate a witness appearing to degree one after symbolic seed substitution.

    A(k)*pivot+B(k)=0 is solved only if B/A is an exact polynomial; the
    original equations, positivity and integrality are checked separately.
    """
    index=cover['index'];m=cover['modulus']
    replacements={index:{():Fraction(residue),(('k',1),):Fraction(m)},
                  pivot:{((pivot,1),):Fraction(1)},**seeds}
    equations=[poly(eq,set(cover['witness_variables'])|{index})
               for eq in cover['equations']]
    for eq in equations:
        after=substitute(eq,replacements)
        a,b={},{}
        linear=True
        for mon,co in after.items():
            exponents=dict(mon)
            power=exponents.pop(pivot,0)
            if power>1:
                linear=False
                break
            reduced=tuple(sorted(exponents.items()))
            target=a if power else b
            target[reduced]=target.get(reduced,Fraction(0))+co
        if not linear or not a:
            continue
        quotient=divide_polynomials_exact(geo.scale(b,Fraction(-1)),a)
        if quotient is None:
            return None
        if any(mon and mon[0][1]>16 for mon in quotient):
            return None
        replacements[pivot]=quotient
        if all(not substitute(original,replacements) for original in equations):
            return quotient
        return None
    return None


def polynomial_seed_check(formula,degree,bound):
    p=poly(formula,{'k'},allow_integer_valued=True)
    req(all(co.denominator==1 and abs(co.numerator)<=bound and
            (not mon or mon[0][1]<=degree) for mon,co in p.items()),
        'INTEGER_POLYNOMIAL_SEED_OUTSIDE_TEMPLATE')
    return p


def check_polynomial_discovered_case(goal,cover,case):
    pivot=goal['pivot_variable']; names=cover['witness_variables']
    req(type(case) is dict and set(case)=={'residue','witness'} and
        type(case['witness']) is dict and set(case['witness'])==set(names),
        'INTEGER_POLYNOMIAL_CASE_SHAPE')
    seeds={name:polynomial_seed_check(case['witness'][name],goal['degree_bound'],
                                    goal['coefficient_bound'])
           for name in names if name!=pivot}
    expected=derive_linear_pivot(cover,pivot,case['residue'],seeds)
    req(expected is not None and
        expected==poly(case['witness'][pivot],{'k'},allow_integer_valued=True),
        'INTEGER_POLYNOMIAL_PIVOT_NOT_DERIVED')


def polynomial_cover_check(goal,witness):
    exact(witness,('kind','cases'))
    req(witness['kind']=='polynomial_symbolic_cover' and type(witness['cases']) is list,
        'INTEGER_POLYNOMIAL_CERTIFICATE_KIND')
    base=polynomial_cover_data(goal)
    for case in witness['cases']:
        check_polynomial_discovered_case(goal,base,case)
    base['cases']=witness['cases']
    result=cover_replay(base,{'kind':'symbolic_cover',
                              'residues':list(range(goal['modulus']))})
    result['discovery']='FINITE_BUDGET_TRIANGULAR_POLYNOMIAL_WITNESS_SYNTHESIS'
    result['degree_bound']=goal['degree_bound']
    result['coefficient_bound']=goal['coefficient_bound']
    result['pivot_variable']=goal['pivot_variable']
    return result


def polynomial_cover_search(goal,frontier,budget,algebraic=False):
    """Bounded foreground polynomial-template search with exact pivot elimination."""
    req(type(budget) is int and budget>0,'INTEGER_POLYNOMIAL_SEARCH_BUDGET')
    cover=polynomial_cover_data(goal)
    index,lower,m,names,positive,equations,_=witness_cover_data(cover)
    pivot=goal['pivot_variable']
    seeds=[name for name in names if name!=pivot]
    degree,bound=goal['degree_bound'],goal['coefficient_bound']
    radix=2*bound+1
    total=radix**((degree+1)*len(seeds))
    check_case=check_algebraic_discovered_case if algebraic else check_polynomial_discovered_case
    derive=derive_quadratic_pivot if algebraic else derive_linear_pivot
    if frontier is None:
        r,cursor,cases=0,0,[]
    else:
        exact(frontier,('residue','cursor','cases'))
        r,cursor,cases=frontier['residue'],frontier['cursor'],frontier['cases']
        req(type(r) is int and 0<=r<=m and type(cursor) is int and
            0<=cursor<=total and type(cases) is list and len(cases)==r and
            [case.get('residue') for case in cases]==list(range(r)),
            'INTEGER_POLYNOMIAL_FRONTIER_SHAPE')
        for case in cases:
            check_case(goal,cover,case)
        cover_verify_cases(dict(cover,cases=cases))
    work=0
    while r<m and work<min(budget,4096):
        if cursor>=total:
            return None,{'residue':r,'cursor':cursor,'cases':cases},work,True
        number=cursor
        cursor+=1
        work+=1
        formulas={}
        for name in seeds:
            coefficients=[]
            for _ in range(degree+1):
                number,digit=divmod(number,radix)
                coefficients.append(Fraction(digit-bound))
            formulas[name]=polynomial_from_coefficients(coefficients)
        k_min=-((r-lower)//m)
        if any(not integral_on_integer_halfline(p,k_min) or
               (name in positive and not strictly_positive_on_integer_halfline(p,k_min))
               for name,p in formulas.items()):
            continue
        derived=derive(cover,pivot,r,formulas)
        if derived is None or not integral_on_integer_halfline(derived,k_min) or (
                pivot in positive and not strictly_positive_on_integer_halfline(derived,k_min)):
            continue
        case={'residue':r,'witness':{name:geo.show(derived if name==pivot else formulas[name])
                                    for name in names}}
        cover_verify_cases(dict(cover,cases=[case]))
        cases=cases+[case]
        r+=1
        cursor=0
    if r==m:
        witness={'kind':'algebraic_symbolic_cover' if algebraic else 'polynomial_symbolic_cover',
                 'cases':cases}
        return witness,None,work,False
    return None,{'residue':r,'cursor':cursor,'cases':cases},work,False


def check_algebraic_discovered_case(goal,cover,case):
    pivot=goal['pivot_variable'];names=cover['witness_variables']
    req(type(case) is dict and set(case)=={'residue','witness'} and
        type(case['witness']) is dict and set(case['witness'])==set(names),
        'INTEGER_ALGEBRAIC_CASE_SHAPE')
    seeds={name:polynomial_seed_check(case['witness'][name],goal['degree_bound'],
                                     goal['coefficient_bound'])
           for name in names if name!=pivot}
    expected=derive_quadratic_pivot(cover,pivot,case['residue'],seeds)
    req(expected is not None and
        expected==poly(case['witness'][pivot],{'k'},allow_integer_valued=True),
        'INTEGER_ALGEBRAIC_PIVOT_NOT_DERIVED')


def algebraic_cover_check(goal,witness):
    exact(witness,('kind','cases'))
    req(witness['kind']=='algebraic_symbolic_cover' and type(witness['cases']) is list,
        'INTEGER_ALGEBRAIC_CERTIFICATE_KIND')
    base=polynomial_cover_data(goal)
    for case in witness['cases']:
        check_algebraic_discovered_case(goal,base,case)
    base['cases']=witness['cases']
    result=cover_replay(base,{'kind':'symbolic_cover',
                              'residues':list(range(goal['modulus']))})
    result['discovery']='BOUNDED_EXACT_LINEAR_OR_QUADRATIC_ALGEBRAIC_PIVOT'
    result['degree_bound']=goal['degree_bound']
    result['coefficient_bound']=goal['coefficient_bound']
    result['pivot_variable']=goal['pivot_variable']
    return result


def algebraic_cover_search(goal,frontier,budget):
    return polynomial_cover_search(goal,frontier,budget,algebraic=True)

def divisors(n):
    integer(n)
    req(n>0,'INTEGER_DIVISOR_POSITIVE')
    if isqrt(n) > MAX_DIVISOR_WORK:
        raise IntegerResearchResource('INTEGER_DIVISOR_SEARCH_LIMIT')
    lows = [i for i in range(1,isqrt(n)+1) if n%i==0]
    return lows + [n//d for d in reversed(lows) if d*d!=n]

def ratio_data(goal):
    exact(goal,('relation','number','modulus','target'))
    n,modulus,target = map(integer,(goal['number'],goal['modulus'],goal['target']))
    req(n>0 and modulus>=2,'INTEGER_DIVISOR_RATIO_DOMAIN')
    return n,modulus,target

def ratio_search(goal):
    n,modulus,target=ratio_data(goal)
    ds=divisors(n)
    for u in ds:
        for v in ds:
            if gcd(u,v)==1 and n%(u*v)==0 and (v-target*u)%modulus==0:
                return {'kind':'solution','u':u,'v':v}
    return {'kind':'exhausted'}

def ratio_check(goal,witness):
    n,modulus,target=ratio_data(goal)
    req(type(witness) is dict,'INTEGER_DIVISOR_RATIO_WITNESS')
    if witness.get('kind')=='solution':
        exact(witness,('kind','u','v'))
        u,v=integer(witness['u']),integer(witness['v'])
        req(u>0 and v>0 and gcd(u,v)==1 and n%(u*v)==0 and
            (v-target*u)%modulus==0,'INTEGER_DIVISOR_RATIO_FALSE_WITNESS')
        return {'status':'PROVED','u':u,'v':v,'scope':'THIS_FIXED_NUMBER_AND_MODULUS'}
    exact(witness,('kind',))
    req(witness['kind']=='exhausted','INTEGER_DIVISOR_RATIO_WITNESS_KIND')
    ds=divisors(n)
    req(not any(gcd(u,v)==1 and n%(u*v)==0 and (v-target*u)%modulus==0
                for u in ds for v in ds),'INTEGER_DIVISOR_RATIO_FALSE_EXHAUSTION')
    return {'status':'REFUTED','claim':'NO_DECLARED_RATIO_FOR_THIS_FIXED_NUMBER_AND_MODULUS',
            'scope':'ONE_FINITE_MODULAR_RATIO_TEST_ONLY'}

def box_data(goal):
    exact(goal,('relation','bounds','equations'))
    bounds=goal['bounds']
    req(type(bounds) is dict and 1<=len(bounds)<=6 and
        all(type(k) is str and k.isidentifier() and
            type(v) is list and len(v)==2 for k,v in bounds.items()),'INTEGER_BOX_BOUNDS')
    size=1
    for lo,hi in bounds.values():
        integer(lo);integer(hi)
        req(lo<=hi,'INTEGER_BOX_ORDER')
        size *= hi-lo+1
    if size>MAX_BOX:
        raise IntegerResearchResource('INTEGER_BOX_FINITE_RESOURCE_BOUND')
    req(type(goal['equations']) is list and 1<=len(goal['equations'])<=8,
        'INTEGER_BOX_EQUATIONS')
    return bounds,[poly(p,set(bounds)) for p in goal['equations']]

def box_values(bounds):
    return (dict(zip(bounds, values)) for values in
            product(*(range(lo,hi+1) for lo,hi in bounds.values())))

def box_search(goal):
    bounds,equations=box_data(goal)
    for values in box_values(bounds):
        if all(evaluate(p,values)==0 for p in equations):
            return {'kind':'solution','assignment':values}
    return {'kind':'exhausted'}

def box_check(goal,witness):
    bounds,equations=box_data(goal)
    req(type(witness) is dict, 'INTEGER_BOX_WITNESS')
    if witness.get('kind')=='solution':
        exact(witness,('kind','assignment'))
        values=witness['assignment']
        req(type(values) is dict and set(values)==set(bounds),'INTEGER_BOX_ASSIGNMENT')
        req(all(type(values[k]) is int and lo<=values[k]<=hi
                for k,(lo,hi) in bounds.items()) and
            all(evaluate(p,values)==0 for p in equations), 'INTEGER_BOX_FALSE_WITNESS')
        return {'status':'PROVED','assignment':values,'scope':'EXISTENCE_IN_DECLARED_FINITE_BOX'}
    exact(witness,('kind',))
    req(witness['kind']=='exhausted','INTEGER_BOX_WITNESS_KIND')
    req(not any(all(evaluate(p,values)==0 for p in equations)
                for values in box_values(bounds)), 'INTEGER_BOX_FALSE_EXHAUSTION')
    return {'status':'REFUTED','claim':'NO_SOLUTION_IN_DECLARED_FINITE_BOX',
            'scope':'FINITE_BOX_ONLY_NOT_UNBOUNDED_NONEXISTENCE'}

def fraction_data(goal):
    exact(goal,('relation','numerator','denominator','max_first_denominators'))
    a,n,limit=map(integer,(goal['numerator'],goal['denominator'],goal['max_first_denominators']))
    req(a>0 and n>0 and 1<=limit<=4096,'INTEGER_FRACTION_DOMAIN')
    return a,n,limit

def square_divisors(n):
    """Exact divisors of n² by bounded trial factorization of n, not n²."""
    integer(n)
    factors=[]
    value=n
    d=2
    while d*d<=value:
        if d>MAX_DIVISOR_WORK:
            raise IntegerResearchResource('INTEGER_FACTOR_TRIAL_BUDGET')
        if value%d==0:
            count=0
            while value%d==0:
                value//=d
                count+=1
            factors.append((d,2*count))
        d=3 if d==2 else d+2
    if value>1:factors.append((value,2))
    result=[1]
    for prime,exponent in factors:
        result=[v*(prime**j) for v in result for j in range(exponent+1)]
        if len(result)>MAX_DIVISOR_WORK:
            raise IntegerResearchResource('INTEGER_DIVISOR_COUNT_BUDGET')
    return sorted(result)

def fraction_search(goal):
    a,n,limit=fraction_data(goal)
    start=n//a+1
    final=(3*n)//a
    stop=min(final,start+limit-1)
    for x in range(start,stop+1):
        A=a*x-n
        B=n*x
        for d in square_divisors(B):
            D=B*B//d
            if (B+d)%A or (B+D)%A:
                continue
            y,z=(B+d)//A,(B+D)//A
            if x>0 and y>0 and z>0 and a*x*y*z==n*(x*y+x*z+y*z):
                return {'kind':'solution','denominators':[x,y,z]}
    if stop>=final:
        return {'kind':'exhausted'}
    raise IntegerResearchResource('INTEGER_FRACTION_ONLY_PARTIAL_FIRST_DENOMINATORS')

def fraction_check(goal,witness):
    a,n,limit=fraction_data(goal)
    req(type(witness) is dict,'INTEGER_FRACTION_WITNESS')
    if witness.get('kind')=='solution':
        exact(witness,('kind','denominators'))
        vals=witness['denominators']
        req(type(vals) is list and len(vals)==3,'INTEGER_FRACTION_DENOMINATORS')
        x,y,z=map(integer,vals)
        req(min(x,y,z)>0 and a*x*y*z==n*(x*y+x*z+y*z),
            'INTEGER_FRACTION_FALSE_IDENTITY')
        return {'status':'PROVED','denominators':vals,
                'scope':'THIS_FIXED_POSITIVE_RATIONAL_ONLY'}
    exact(witness,('kind',))
    req(witness['kind']=='exhausted','INTEGER_FRACTION_WITNESS_KIND')
    start=n//a+1
    end=(3*n)//a
    req(start+limit-1>=end,'INTEGER_FRACTION_PARTIAL_EXHAUSTION')
    # Independent replay of the *complete* finite factorization criterion.
    # Crucially, a missed resource bound does not become an impossibility.
    req(fraction_search(goal)=={'kind':'exhausted'},'INTEGER_FRACTION_FALSE_EXHAUSTION')
    return {'status':'REFUTED','claim':'NO_THREE_UNIT_FRACTIONS_FOR_THIS_FIXED_RATIONAL',
            'scope':'ONE_EXACT_FIXED_RATIONAL_WITH_EXHAUSTIVE_FIRST_DENOMINATOR_SEARCH'}


def prime_channels_data(goal):
    """Complete fixed-first Type I/II criterion for a certified small prime.

    For h=4*x-p>0, gcd(x,h)=1. Type I has exactly one other
    p-divisible denominator and needs d|x^2, 4*d == -1 (mod h).
    Type II has both other denominators divisible by p and needs
    d|x^2, d == -x (mod h). A failure at one x says nothing about p.
    """
    exact(goal, ('relation','prime','first','channel'))
    p,x=integer(goal['prime']),integer(goal['first'])
    channel=goal['channel']
    req(p>=2 and x>0 and 4*x>p and 4*x<=3*p and
        channel in ('type_i','type_ii','both'), 'INTEGER_PRIME_CHANNEL_DOMAIN')
    # Never infer the premise 'prime' from a field name or a probable-prime test.
    # Larger primes require a separate certified-primality extension.
    factors=trial_factors_bounded(p)
    req(len(factors)==1 and factors[0]==[p,1],'INTEGER_PRIME_CHANNEL_NOT_PRIME')
    h=4*x-p
    req(gcd(x,h)==1, 'INTEGER_PRIME_CHANNEL_NOT_COPRIME')
    return p,x,h,channel


def prime_channel_completion(p,x,h,channel,d):
    req(d>0 and x*x%d==0,'INTEGER_PRIME_CHANNEL_NOT_DIVISOR')
    e=x*x//d
    if channel=='type_i':
        req((4*d+1)%h==0,'INTEGER_PRIME_CHANNEL_TYPE_I_RESIDUE')
        req((p*d+x)%h==0 and (p*x+e)%h==0,
            'INTEGER_PRIME_CHANNEL_TYPE_I_INTEGRAL')
        y=p*((p*d+x)//h)
        z=(p*x+e)//h
        req(z%p!=0,'INTEGER_PRIME_CHANNEL_TYPE_I_LABEL')
    else:
        req(channel=='type_ii' and (x+d)%h==0,
            'INTEGER_PRIME_CHANNEL_TYPE_II_RESIDUE')
        req((x+e)%h==0,'INTEGER_PRIME_CHANNEL_TYPE_II_INTEGRAL')
        y=p*((x+d)//h)
        z=p*((x+e)//h)
    req(min(x,y,z)>0 and 4*x*y*z==p*(x*y+x*z+y*z),
        'INTEGER_PRIME_CHANNEL_FALSE_IDENTITY')
    return [x,y,z]


def prime_channel_options(p,x,h,channel):
    ds=square_divisors(x)
    for c in ('type_i','type_ii'):
        if channel not in ('both',c):
            continue
        for d in ds:
            if ((4*d+1)%h==0 if c=='type_i' else (x+d)%h==0):
                yield c,d


def prime_channels_solve(goal):
    p,x,h,channel=prime_channels_data(goal)
    for c,d in prime_channel_options(p,x,h,channel):
        return {'kind':'type_witness','channel':c,'divisor':d,
                'denominators':prime_channel_completion(p,x,h,c,d)}
    return {'kind':'exhausted_at_fixed_first'}


def prime_channels_check(goal,witness):
    p,x,h,channel=prime_channels_data(goal)
    req(type(witness) is dict and type(witness.get('kind')) is str,
        'INTEGER_PRIME_CHANNEL_WITNESS')
    if witness['kind']=='type_witness':
        exact(witness,('kind','channel','divisor','denominators'))
        c=witness['channel'];d=integer(witness['divisor'])
        req(c in ('type_i','type_ii') and channel in ('both',c),
            'INTEGER_PRIME_CHANNEL_TYPE_MISMATCH')
        denominators=prime_channel_completion(p,x,h,c,d)
        req(witness['denominators']==denominators,
            'INTEGER_PRIME_CHANNEL_FORGED_WITNESS')
        return {'status':'PROVED','prime':p,'first':x,'channel':c,
                'denominators':denominators,
                'scope':'ONE_CERTIFIED_PRIME_AND_ONE_FIXED_FIRST_DENOMINATOR'}
    exact(witness,('kind',))
    req(witness['kind']=='exhausted_at_fixed_first',
        'INTEGER_PRIME_CHANNEL_WITNESS_KIND')
    req(next(prime_channel_options(p,x,h,channel),None) is None,
        'INTEGER_PRIME_CHANNEL_FALSE_EXHAUSTION')
    return {'status':'REFUTED','prime':p,'first':x,
            'claim':'NO_'+channel.upper()+'_SOLUTION_AT_THIS_FIRST_ONLY',
            'original_fraction_refuted':False,
            'scope':'CERTIFIED_PRIME_FIXED_FIRST_AND_SELECTED_TYPE_ONLY'}


def type_ii_pair_data(goal):
    """Known two-parameter divisor criterion for Type-II witnesses.

    With s|a*n+u and s==-1 mod 4*u*a, define
    alpha=(s+1)/(4*u*a), v=(a*n+u)/s, c=(u+v)/a.
    Then n=4*alpha*u*v-c, providing x=alpha*u*v and two
    n-multiple denominators. The special case u=1 includes the
    older parameterized shifts; allowing general u removes that gate.
    """
    exact(goal,('relation','denominator','offset','modulator','divisor'))
    n,u,a,s=map(integer,(goal['denominator'],goal['offset'],
                          goal['modulator'],goal['divisor']))
    req(n>=2 and u>=1 and a>=1 and s>=0 and
        (a*n+u).bit_length()<=MAX_BITS,
        'INTEGER_TYPE_II_PAIR_DOMAIN')
    return n,u,a,s


def type_ii_pair_completion(n,u,a,s):
    req(s>=3 and (a*n+u)%s==0 and (s+1)%(4*u*a)==0,
        'INTEGER_TYPE_II_PAIR_DIVISOR_GATE')
    alpha=(s+1)//(4*u*a)
    v=(a*n+u)//s
    req(v>=1 and (u+v)%a==0,'INTEGER_TYPE_II_PAIR_MODULATOR_GATE')
    c=(u+v)//a
    x=alpha*u*v
    y=a*n*alpha*u
    z=a*n*alpha*v
    req(min(x,y,z)>0 and 4*x-n==c and
        4*x*y*z==n*(x*y+x*z+y*z),
        'INTEGER_TYPE_II_PAIR_FALSE_IDENTITY')
    return {'offset':u,'modulator':a,'divisor':s,'cofactor':v,
            'alpha':alpha,'shift':c,'denominators':[x,y,z]}


def type_ii_pair_solve(goal):
    n,u,a,s=type_ii_pair_data(goal)
    if s:
        values=type_ii_pair_completion(n,u,a,s)
        return {'kind':'type_ii_pair_witness',**values}
    for d in divisors(a*n+u):
        if d>=3 and (d+1)%(4*u*a)==0:
            return {'kind':'type_ii_pair_witness',
                    **type_ii_pair_completion(n,u,a,d)}
    return {'kind':'pair_exhausted'}


def type_ii_pair_check(goal,witness):
    n,u,a,s=type_ii_pair_data(goal)
    req(type(witness) is dict and type(witness.get('kind')) is str,
        'INTEGER_TYPE_II_PAIR_WITNESS')
    if witness['kind']=='type_ii_pair_witness':
        exact(witness,('kind','offset','modulator','divisor','cofactor',
                       'alpha','shift','denominators'))
        d=integer(witness['divisor'])
        req((s==0 or s==d) and
            witness=={'kind':'type_ii_pair_witness',
                      **type_ii_pair_completion(n,u,a,d)},
            'INTEGER_TYPE_II_PAIR_FORGED_WITNESS')
        return {'status':'PROVED','denominator':n,
                'denominators':witness['denominators'],
                'type':'TYPE_II','offset':u,'modulator':a,
                'scope':'ONE_EXACT_POSITIVE_FRACTION_NONPERIODIC_DIVISOR_WITNESS'}
    exact(witness,('kind',))
    req(witness['kind']=='pair_exhausted' and s==0,
        'INTEGER_TYPE_II_PAIR_EXHAUSTION_KIND')
    req(not any(d>=3 and (d+1)%(4*u*a)==0 for d in divisors(a*n+u)),
        'INTEGER_TYPE_II_PAIR_FALSE_EXHAUSTION')
    return {'status':'REFUTED','claim':'NO_TYPE_II_WITNESS_FOR_THIS_U_A_PAIR',
            'denominator':n,'offset':u,'modulator':a,
            'original_fraction_refuted':False,
            'scope':'ONE_OFFSET_MODULATOR_PAIR_ONLY'}


def prime_prefix_data(goal):
    exact(goal,('relation','prime','maximum_first'))
    p,stop=map(integer,(goal['prime'],goal['maximum_first']))
    start=p//4+1
    req(p>=2 and start<=stop<=3*p//4 and stop-start+1<=64,
        'INTEGER_PRIME_PREFIX_DOMAIN')
    factors=trial_factors_bounded(p)
    req(factors==[[p,1]],'INTEGER_PRIME_PREFIX_NOT_PRIME')
    return p,start,stop


def prime_prefix_first_result(p,start,stop):
    for x in range(start,stop+1):
        h=4*x-p
        for channel,d in prime_channel_options(p,x,h,'both'):
            return {'kind':'least_first_witness','prime':p,'first':x,
                    'channel':channel,'divisor':d,
                    'denominators':prime_channel_completion(p,x,h,channel,d),
                    'all_smaller_first_denominators_exhausted':True}
    return {'kind':'bounded_prefix_exhausted','prime':p,
            'start':start,'stop':stop}


def prime_prefix_solve(goal):
    return prime_prefix_first_result(*prime_prefix_data(goal))


def prime_prefix_check(goal,witness):
    p,start,stop=prime_prefix_data(goal)
    req(type(witness) is dict and
        witness==prime_prefix_first_result(p,start,stop),
        'INTEGER_PRIME_PREFIX_FALSE_CLAIM')
    if witness['kind']=='least_first_witness':
        return {'status':'PROVED','prime':p,
                'least_first_denominator':witness['first'],
                'denominators':witness['denominators'],
                'first_denominators_checked':witness['first']-start+1,
                'scope':'CERTIFIED_MINIMAL_FIRST_DENOMINATOR_FOR_ONE_PRIME'}
    return {'status':'REFUTED','prime':p,'start':start,'stop':stop,
            'claim':'NO_SOLUTION_IN_THIS_COMPLETE_FIRST_DENOMINATOR_PREFIX',
            'original_fraction_refuted':stop==3*p//4,
            'scope':'CERTIFIED_PRIME_BOUNDED_FIRST_DENOMINATOR_PREFIX_ONLY'}


def type_ii_inverse_data(goal):
    exact(goal,('relation','prime','denominators'))
    p=integer(goal['prime'])
    ds=goal['denominators']
    req(type(ds) is list and len(ds)==3,
        'INTEGER_TYPE_II_INVERSE_DENOMINATORS')
    x,y,z=map(integer,ds)
    req(min(x,y,z)>0 and x<p and y%p==0 and z%p==0 and
        4*x*y*z==p*(x*y+x*z+y*z),
        'INTEGER_TYPE_II_INVERSE_NOT_A_TYPE_II_SOLUTION')
    req(trial_factors_bounded(p)==[[p,1]],
        'INTEGER_TYPE_II_INVERSE_PRIMALITY')
    return p,x,y,z


def type_ii_inverse_derive(p,x,y,z):
    # For y=p*A and z=p*B write A=g*u, B=g*v, gcd(u,v)=1.
    # The identity (4x-p)*A*B=x*(A+B), and gcd(uv,u+v)=1,
    # force uv|x. Since p is prime and x<p, gcd(4x-p,alpha)=1,
    # so alpha|g. This gives the *complete* Type-II parameters.
    A,B=y//p,z//p
    g=gcd(A,B)
    u,v=A//g,B//g
    req(gcd(u,v)==1 and x%(u*v)==0,
        'INTEGER_TYPE_II_INVERSE_COPRIME_DIVISIBILITY')
    alpha=x//(u*v)
    h=4*x-p
    req(g%alpha==0,'INTEGER_TYPE_II_INVERSE_MODULATOR_INTEGRAL')
    a=g//alpha
    req(a>0 and a*h==u+v,'INTEGER_TYPE_II_INVERSE_SHIFT')
    s=4*a*alpha*u-1
    reconstruction=type_ii_pair_completion(p,u,a,s)
    req(reconstruction['denominators']==[x,y,z],
        'INTEGER_TYPE_II_INVERSE_ROUNDTRIP')
    return {'kind':'type_ii_inverse','offset':u,'modulator':a,
            'divisor':s,'cofactor':v,'alpha':alpha,'shift':h}


def type_ii_inverse_solve(goal):
    return type_ii_inverse_derive(*type_ii_inverse_data(goal))


def type_ii_inverse_check(goal,witness):
    p,x,y,z=type_ii_inverse_data(goal)
    req(type(witness) is dict and
        witness==type_ii_inverse_derive(p,x,y,z),
        'INTEGER_TYPE_II_INVERSE_FORGED_PARAMETERS')
    return {'status':'PROVED','prime':p,
            'reconstruction':witness,'denominators':[x,y,z],
            'scope':'EXACT_TYPE_II_TRIPLE_TO_COPRIME_MODULATOR_PARAMETERS_FOR_ONE_PRIME'}


def plus_one_factor_data(goal):
    """For n=1 mod 4, an h=3 mod 4 divisor of n+1 gives Type I.

    This is valid for every n in the stated domain, not only primes.
    A negative result discharges this particular divisor family only.
    """
    exact(goal,('relation','denominator','divisor','factors'))
    n,h=integer(goal['denominator']),integer(goal['divisor'])
    req(n>=5 and n%4==1 and h>=0,'INTEGER_PLUS_ONE_DOMAIN')
    req(goal['factors'] is None or type(goal['factors']) is list,
        'INTEGER_PLUS_ONE_FACTOR_PROOF_SHAPE')
    req(not (h and goal['factors'] is not None),
        'INTEGER_PLUS_ONE_AMBIGUOUS_PROOF_INPUT')
    return n,h


def plus_one_factor_completion(n,h):
    req(h>=3 and h%4==3 and (n+1)%h==0,
        'INTEGER_PLUS_ONE_DIVISOR_CONDITION')
    x=(n+h)//4
    q=(n+1)//h
    z=x*q
    y=n*z
    req((n+h)%4==0 and n<4*x<=3*n and min(x,y,z)>0 and
        4*x*y*z==n*(x*y+x*z+y*z),
        'INTEGER_PLUS_ONE_FALSE_IDENTITY')
    return [x,y,z]


def plus_one_factor_complete_factors(goal,n):
    odd_part=(n+1)//2
    if goal['factors'] is None:
        factors=trial_factors_bounded(odd_part)
    else:
        factors=prime_factor_certificate(goal['factors'],odd_part)
    return factors


def plus_one_factor_solve(goal):
    n,h=plus_one_factor_data(goal)
    if h:
        return {'kind':'plus_one_divisor_witness','factor':h,
                'denominators':plus_one_factor_completion(n,h)}
    factors=plus_one_factor_complete_factors(goal,n)
    for prime,_exponent in factors:
        if prime%4==3:
            return {'kind':'plus_one_divisor_witness','factor':prime,
                    'denominators':plus_one_factor_completion(n,prime)}
    return {'kind':'plus_one_family_exhausted','factors':factors}


def plus_one_factor_check(goal,witness):
    n,h=plus_one_factor_data(goal)
    req(type(witness) is dict and type(witness.get('kind')) is str,
        'INTEGER_PLUS_ONE_WITNESS_SHAPE')
    if witness['kind']=='plus_one_divisor_witness':
        exact(witness,('kind','factor','denominators'))
        d=integer(witness['factor'])
        req((h==0 or d==h) and
            witness['denominators']==plus_one_factor_completion(n,d),
            'INTEGER_PLUS_ONE_FALSE_WITNESS')
        if h==0:
            # Discovery may use a supplied certified complete factorization.
            # The witness is valid independently of that completeness claim.
            if goal['factors'] is not None:
                plus_one_factor_complete_factors(goal,n)
        return {'status':'PROVED','denominator':n,
                'denominators':witness['denominators'],
                'odd_divisor':d,
                'scope':'ONE_EXACT_FRACTION_WITH_CERTIFIED_N_PLUS_ONE_DIVISOR'}
    exact(witness,('kind','factors'))
    req(witness['kind']=='plus_one_family_exhausted' and h==0,
        'INTEGER_PLUS_ONE_FALSE_EXHAUSTION_KIND')
    factors=plus_one_factor_complete_factors(goal,n)
    req(witness['factors']==factors and
        all(p%4==1 for p,e in factors),
        'INTEGER_PLUS_ONE_FALSE_EXHAUSTION')
    return {'status':'REFUTED','denominator':n,
            'claim':'NO_DIVISOR_3_MOD_4_OF_N_PLUS_ONE',
            'original_fraction_refuted':False,
            'scope':'ONLY_THIS_TYPE_I_N_PLUS_ONE_FACTOR_FAMILY'}


def plus_four_factor_completion(n,h):
    """Type II with the divisor 1 of x²; h|n+4 iff h|x+1."""
    req(h>=3 and h%4==3 and (n+4)%h==0,
        'INTEGER_PLUS_FOUR_DIVISOR_CONDITION')
    req((n+h)%4==0,'INTEGER_PLUS_FOUR_FIRST_NONINTEGER')
    x=(n+h)//4
    req((x+1)%h==0,'INTEGER_PLUS_FOUR_COFACTOR_NONINTEGER')
    a=(x+1)//h
    y=n*a
    z=n*x*a
    req(min(x,y,z)>0 and n<4*x<=3*n and
        4*x*y*z==n*(x*y+x*z+y*z),
        'INTEGER_PLUS_FOUR_FALSE_IDENTITY')
    return [x,y,z]


def plus_four_factor_complete_factors(goal,n):
    if goal['factors'] is None:
        return trial_factors_bounded(n+4)
    return prime_factor_certificate(goal['factors'],n+4)


def plus_four_factor_solve(goal):
    n,h=plus_one_factor_data(goal)
    if h:
        return {'kind':'plus_four_divisor_witness','factor':h,
                'denominators':plus_four_factor_completion(n,h)}
    factors=plus_four_factor_complete_factors(goal,n)
    for p,_e in factors:
        if p%4==3:
            return {'kind':'plus_four_divisor_witness','factor':p,
                    'denominators':plus_four_factor_completion(n,p)}
    return {'kind':'plus_four_family_exhausted','factors':factors}


def plus_four_factor_check(goal,witness):
    n,h=plus_one_factor_data(goal)
    req(type(witness) is dict and type(witness.get('kind')) is str,
        'INTEGER_PLUS_FOUR_WITNESS_SHAPE')
    if witness['kind']=='plus_four_divisor_witness':
        exact(witness,('kind','factor','denominators'))
        d=integer(witness['factor'])
        req((h==0 or d==h) and
            witness['denominators']==plus_four_factor_completion(n,d),
            'INTEGER_PLUS_FOUR_FALSE_WITNESS')
        if h==0 and goal['factors'] is not None:
            plus_four_factor_complete_factors(goal,n)
        return {'status':'PROVED','denominator':n,
                'denominators':witness['denominators'],'odd_divisor':d,
                'scope':'ONE_EXACT_FRACTION_WITH_CERTIFIED_N_PLUS_FOUR_DIVISOR'}
    exact(witness,('kind','factors'))
    req(witness['kind']=='plus_four_family_exhausted' and h==0,
        'INTEGER_PLUS_FOUR_FALSE_EXHAUSTION_KIND')
    factors=plus_four_factor_complete_factors(goal,n)
    req(witness['factors']==factors and all(p%4==1 for p,e in factors),
        'INTEGER_PLUS_FOUR_FALSE_EXHAUSTION')
    return {'status':'REFUTED','denominator':n,
            'claim':'NO_DIVISOR_3_MOD_4_OF_N_PLUS_FOUR',
            'original_fraction_refuted':False,
            'scope':'ONLY_THIS_TYPE_II_N_PLUS_FOUR_FACTOR_FAMILY'}

SOLVERS={'integer_congruences':crt_solve,'integer_polynomial_family':lambda goal: ({'kind':'symbolic_identity'} if family_proof(goal) else None),
         'integer_exact_methods':exact_extensions.solve,
         'integer_valuation_obstruction':valuation_obstruction_solve,
         'integer_valuation_discovery':valuation_discovery_solve,
         'integer_prime_certificate':certified_prime_solve,
         'integer_certified_factorization':certified_factorization_solve,
         'integer_dyadic_pocklington_discovery':dyadic_pocklington_solve,
         'integer_composite_certificate':certified_composite_solve,
         'integer_residue_cover':cover_solve,
         'integer_residue_branch':residue_branch_solve,
         'integer_residue_atlas':residue_atlas_solve,
         'integer_residue_atlas_partial':residue_partial_atlas_solve,
         'integer_residue_atlas_compact':compact_atlas_solve,
         'integer_residue_atlas_sparse_extend':sparse_atlas_extension_solve,
         'integer_polynomial_family_specialization':specialized_family_solve,
         'integer_modular_obstruction':modular_obstruction_solve,
         'integer_universal_modular_counterexample':universal_modular_counterexample_solve,
         'integer_scaling_transfer':scaling_transfer_solve,
         'integer_inductive_witness':inductive_witness_solve,
         'unit_fraction_shift_branch':fraction_shift_solve,
         'unit_fraction_divisor_bridge':fraction_divisor_bridge_solve,
         'unit_fraction_divisor_instance':fraction_divisor_instance_solve,
         'unit_fraction_divisor_equivalence':fraction_divisor_equivalence_solve,
         'unit_fraction_shell_obstruction':fraction_shell_obstruction_solve,
         'unit_fraction_divisor_residue_search':fraction_divisor_residue_discovery_solve,
         'unit_fraction_prime_channels':prime_channels_solve,
         'unit_fraction_type_ii_pair':type_ii_pair_solve,
         'unit_fraction_prime_minimal_first':prime_prefix_solve,
         'unit_fraction_type_ii_inverse':type_ii_inverse_solve,
         'unit_fraction_plus_one_factor':plus_one_factor_solve,
         'unit_fraction_plus_four_factor':plus_four_factor_solve,
         'integer_prime_scaling_reduction':prime_reduction_solve,
         'integer_divisor_ratio':ratio_search,'integer_box_exists':box_search,
         'unit_fraction_three':fraction_search}

def solve(goal):
    if goal['relation']=='integer_exact_methods':
        try:
            return exact_extensions.solve(goal)
        except exact_extensions.ResourceError as error:
            raise IntegerResearchResource(str(error)) from error
        except exact_extensions.DomainError as error:
            raise IntegerResearchError(str(error)) from error
    return SOLVERS[goal['relation']](goal)

def check(goal,witness):
    relation=goal['relation']
    if relation=='integer_exact_methods':
        try:
            return exact_extensions.check(goal,witness)
        except exact_extensions.ResourceError as error:
            raise IntegerResearchResource(str(error)) from error
        except exact_extensions.DomainError as error:
            raise IntegerResearchError(str(error)) from error
    if relation=='integer_valuation_obstruction':return valuation_obstruction_check(goal,witness)
    if relation=='integer_valuation_discovery':return valuation_discovery_check(goal,witness)
    if relation=='integer_prime_certificate':return certified_prime_check(goal,witness)
    if relation=='integer_certified_factorization':return certified_factorization_check(goal,witness)
    if relation=='integer_dyadic_pocklington_discovery':return dyadic_pocklington_check(goal,witness)
    if relation=='integer_composite_certificate':return certified_composite_check(goal,witness)
    if relation=='integer_universal_modular_counterexample':
        return universal_modular_counterexample_check(goal,witness)
    if relation=='integer_scaling_transfer':return scaling_transfer_check(goal,witness)
    if relation=='integer_inductive_witness':return inductive_witness_check(goal,witness)
    if relation=='unit_fraction_shift_branch':return fraction_shift_check(goal,witness)
    if relation=='unit_fraction_divisor_bridge':return fraction_divisor_bridge_check(goal,witness)
    if relation=='unit_fraction_divisor_instance':return fraction_divisor_instance_check(goal,witness)
    if relation=='unit_fraction_divisor_equivalence':return fraction_divisor_equivalence_check(goal,witness)
    if relation=='unit_fraction_shell_obstruction':return fraction_shell_obstruction_check(goal,witness)
    if relation=='unit_fraction_divisor_residue_search':return fraction_divisor_residue_discovery_check(goal,witness)
    if relation=='unit_fraction_prime_channels':return prime_channels_check(goal,witness)
    if relation=='unit_fraction_type_ii_pair':return type_ii_pair_check(goal,witness)
    if relation=='unit_fraction_prime_minimal_first':return prime_prefix_check(goal,witness)
    if relation=='unit_fraction_type_ii_inverse':return type_ii_inverse_check(goal,witness)
    if relation=='unit_fraction_plus_one_factor':return plus_one_factor_check(goal,witness)
    if relation=='unit_fraction_plus_four_factor':return plus_four_factor_check(goal,witness)
    if relation=='integer_prime_scaling_reduction':return prime_reduction_check(goal,witness)
    if relation=='integer_residue_branch':return residue_branch_check(goal,witness)
    if relation=='integer_residue_atlas':return residue_atlas_check(goal,witness)
    if relation=='integer_residue_atlas_partial':return residue_partial_atlas_check(goal,witness)
    if relation=='integer_residue_atlas_compact':return compact_atlas_check(goal,witness)
    if relation=='integer_residue_atlas_sparse_extend':return sparse_atlas_extension_check(goal,witness)
    if relation=='integer_polynomial_family_specialization':return specialized_family_check(goal,witness)
    if relation=='integer_residue_cover':return cover_replay(goal,witness)
    if relation=='integer_modular_obstruction':return modular_obstruction_check(goal,witness)
    if relation=='integer_congruences':return crt_check(goal,witness)
    if relation=='integer_polynomial_family':
        exact(witness,('kind',))
        req(witness['kind']=='symbolic_identity','INTEGER_FAMILY_WITNESS_KIND')
        return family_proof(goal)
    if relation=='integer_divisor_ratio':return ratio_check(goal,witness)
    if relation=='integer_box_exists':return box_check(goal,witness)
    if relation=='unit_fraction_three':return fraction_check(goal,witness)
    raise IntegerResearchError('INTEGER_RESEARCH_RELATION_UNKNOWN')
