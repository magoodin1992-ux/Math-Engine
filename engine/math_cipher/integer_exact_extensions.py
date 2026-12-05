"""Proof-replayed exact integer research extensions, November 2026.

The 22 methods below are individually scoped mathematical procedures.  A finite
modular or divisor enumeration is never promoted to an infinite-domain theorem
without a periodicity, factorization, or valuation argument.  No method asserts
completeness of the Erdős--Straus conjecture or arbitrary Diophantine problems.
"""
from __future__ import annotations
from fractions import Fraction
from itertools import product
from functools import reduce
from math import gcd, lcm, prod, isqrt

SCOPE = 'EXACT_INTEGER_TWENTY_TWO_CONSTRUCTIVE_NUMBER_THEORY_METHODS_V1_SCOPED'
MAX_STATES = 8192
MAX_MODULUS = 4096

class DomainError(ValueError):
    pass

class ResourceError(Exception):
    pass

def need(condition, why):
    if not condition:
        raise DomainError('INTEGER_EXACT_' + why)

def I(value, low=None, high=None):
    need(type(value) is int and abs(value).bit_length() <= 256, 'INTEGER')
    if low is not None: need(value >= low, 'INTEGER_MIN')
    if high is not None: need(value <= high, 'INTEGER_MAX')
    return value

def keys(goal, names):
    need(type(goal) is dict and set(goal) == {'relation','method'} | set(names), 'FIELDS')
    need(goal['relation'] == 'integer_exact_methods', 'RELATION')

def egcd(a,b):
    prev=(abs(a),1,0); now=(abs(b),0,1)
    while now[0]:
        q=prev[0]//now[0]
        prev,now=now,(prev[0]-q*now[0],prev[1]-q*now[1],prev[2]-q*now[2])
    return (prev[0],prev[1]*(1 if a>=0 else -1),prev[2]*(1 if b>=0 else -1))

def ceildiv(a,b):
    need(b>0,'CEIL_DENOMINATOR')
    return -((-a)//b)

def polynomial(coeff,x):
    return sum(c*x**i for i,c in enumerate(coeff))

def derivative(coeff,x):
    return sum(i*c*x**(i-1) for i,c in enumerate(coeff) if i)

def coeffs(goal, name='coefficients'):
    cs=goal[name]
    need(type(cs) is list and 1<=len(cs)<=17,'POLYNOMIAL_COEFFICIENTS')
    return [I(c) for c in cs]

def factors(goal,number_key='number'):
    # Delegate prime authority to the existing, independently replayable
    # Lucas/Pratt/Pocklington factor-certificate checker.
    from . import integer_research as ir
    n=I(goal[number_key],1)
    rows=goal['factors']
    need(type(rows) is list and len(rows)<=32,'FACTORS_SHAPE')
    if n==1:
        need(not rows,'UNIT_FACTORS')
        return []
    return ir.prime_factor_certificate(rows,n)

def all_divisors(rows):
    count=prod(e+1 for _,e in rows)
    if count>MAX_STATES: raise ResourceError('INTEGER_EXACT_DIVISOR_BUDGET')
    choices=[1]
    for p,e in rows:
        choices=[d*(p**j) for d in choices for j in range(e+1)]
    return sorted(choices)

def factor_data(g):
    keys(g,('number','factors'))
    rows=factors(g)
    return g['number'],rows

def linear_data(g):
    a,b,c=[I(g[k]) for k in ('a','b','c')]
    need(a or b,'DEGENERATE_LINEAR')
    d,u,v=egcd(a,b)
    if c%d: return {'exists':False,'gcd':d}
    scale=c//d
    return {'exists':True,'gcd':d,'base':[u*scale,v*scale],
            'step':[b//d,-a//d]}

def method_linear_bezout(g):
    keys(g,('a','b','c'))
    return linear_data(g)

def method_linear_positive(g):
    keys(g,('a','b','c'))
    a,b,c=(I(g[k],1) for k in ('a','b','c'))
    base=linear_data(g)
    x,y=base['base']; sx,sy=base['step']
    lo=ceildiv(1-x,sx); hi=(y-1)//(-sy)
    count=max(0,hi-lo+1)
    return {'exists':count>0,'count':count,
            'first':[x+sx*lo,y+sy*lo] if count else None,
            'parameter_interval':[lo,hi] if count else None,
            'gcd':base['gcd'],'step':[sx,sy]}

def method_linear_congruence_window(g):
    keys(g,('a','b','modulus','lower','upper'))
    a,b=I(g['a']),I(g['b']);m=I(g['modulus'],1,10**9)
    lower,upper=I(g['lower']),I(g['upper'])
    need(lower<=upper,'WINDOW_ORDER')
    d=gcd(a,m)
    if b%d: return {'exists':False,'count':0,'first':None,'period':m//d}
    period=m//d
    residue=(b//d*pow((a//d)%period,-1,period))%period if period>1 else 0
    first=lower+(residue-lower)%period
    count=max(0,((upper-first)//period)+1)
    return {'exists':bool(count),'count':count,'first':first if count else None,
            'period':period,'residue':residue}

def method_crt_residue_sets(g):
    keys(g,('rows',))
    rows=g['rows']
    need(type(rows) is list and 1<=len(rows)<=8,'CRT_ROWS')
    normalized=[];period=1
    for row in rows:
        need(type(row) is dict and set(row)=={'modulus','residues'},'CRT_ROW')
        m=I(row['modulus'],1,MAX_MODULUS)
        r=row['residues']
        need(type(r) is list and len(r)<=m and len(r)<=MAX_STATES and
             all(type(x) is int and 0<=x<m for x in r) and len(set(r))==len(r),'CRT_RESIDUES')
        normalized.append((m,set(r)));period=lcm(period,m)
    if period>MAX_STATES: raise ResourceError('INTEGER_EXACT_CRT_PERIOD_BUDGET')
    return {'period':period,'residues':[i for i in range(period)
             if all(i%m in allowed for m,allowed in normalized)]}

def method_polynomial_mod_roots(g):
    keys(g,('coefficients','modulus'))
    c=coeffs(g);m=I(g['modulus'],1,MAX_MODULUS)
    return {'modulus':m,'roots':[r for r in range(m) if polynomial(c,r)%m==0]}

def method_bivariate_mod_roots(g):
    keys(g,('terms','modulus'))
    terms=g['terms'];m=I(g['modulus'],1,64)
    need(type(terms) is list and 1<=len(terms)<=64,'BIVARIATE_TERMS')
    rows=[]
    for row in terms:
        need(type(row) is list and len(row)==3,'BIVARIATE_ROW')
        i,j,k=row;rows.append((I(i,0,8),I(j,0,8),I(k)))
    roots=[[a,b] for a in range(m) for b in range(m)
           if sum(k*a**i*b**j for i,j,k in rows)%m==0]
    return {'modulus':m,'roots':roots}

def method_hensel_simple_lift(g):
    keys(g,('coefficients','prime','power','root'))
    c=coeffs(g);p=I(g['prime'],2,4096);power=I(g['power'],1,6)
    r=I(g['root'],0)
    need(p**(power+1)<=1000000,'HENSEL_MODULUS')
    need(all(p%d for d in range(2,isqrt(p)+1)),'HENSEL_PRIME')
    period=p**power
    need(r<period and polynomial(c,r)%period==0,'HENSEL_BASE_ROOT')
    fp=derivative(c,r)%p
    need(gcd(fp,p)==1,'HENSEL_NOT_SIMPLE')
    t=(-(polynomial(c,r)//period)*pow(fp,-1,p))%p
    result=r+t*period
    need(polynomial(c,result)%(period*p)==0,'HENSEL_LIFT_IDENTITY')
    return {'lift':result,'modulus':period*p,'unique_over_root':True}

def method_polynomial_progression_divisibility(g):
    keys(g,('coefficients','base','step','modulus'))
    c=coeffs(g);base=I(g['base']);step=I(g['step']);m=I(g['modulus'],1)
    need(step%m==0,'PROGRESSION_PERIOD')
    residue=polynomial(c,base)%m
    return {'all_divisible':residue==0,'fixed_remainder':residue,
            'claim':'ALL_K_IN_Z' if residue==0 else 'NO_K_IN_Z'}

def method_divisor_enumeration(g):
    n,rows=factor_data(g)
    return {'divisors':all_divisors(rows),'count':prod(e+1 for _,e in rows)}

def method_divisor_residue(g):
    keys(g,('number','factors','modulus','residue'))
    rows=factors(g);m=I(g['modulus'],1);r=I(g['residue'],0)
    need(r<m,'DIVISOR_RESIDUE')
    divisors=all_divisors(rows)
    return {'divisors':[d for d in divisors if d%m==r],
            'complete_divisor_count':len(divisors)}

def method_divisor_complement_residue(g):
    keys(g,('number','factors','modulus','divisor_residue','cofactor_residue'))
    n=I(g['number'],1);rows=factors(g);m=I(g['modulus'],1)
    r=I(g['divisor_residue'],0);s=I(g['cofactor_residue'],0)
    need(max(r,s)<m,'DIVISOR_RESIDUES')
    div=all_divisors(rows)
    return {'pairs':[[d,n//d] for d in div if d%m==r and (n//d)%m==s],
            'complete_divisor_count':len(div)}

def method_divisor_statistics(g):
    n,rows=factor_data(g)
    tau=prod(e+1 for _,e in rows)
    sigma=prod((p**(e+1)-1)//(p-1) for p,e in rows)
    phi=prod((p-1)*p**(e-1) for p,e in rows)
    return {'tau':tau,'sigma':sigma,'phi':phi}

def method_perfect_power(g):
    keys(g,('number','factors','exponent'))
    rows=factors(g);k=I(g['exponent'],2,32)
    exists=all(e%k==0 for _,e in rows)
    return {'is_power':exists,'root':prod(p**(e//k) for p,e in rows) if exists else None}

def method_squarefree_split(g):
    n,rows=factor_data(g)
    s=prod(p**(e%2) for p,e in rows)
    t=prod(p**(e//2) for p,e in rows)
    need(s*t*t==n,'SQUAREFREE_IDENTITY')
    return {'squarefree_kernel':s,'square_factor_root':t}

def two_unit_pairs(a,n,rows,distinct):
    divisors=all_divisors([[p,2*e] for p,e in rows])
    pairs=[]
    for d in divisors:
        if d>n or (distinct and d==n): continue
        D=n*n//d
        if (n+d)%a or (n+D)%a: continue
        x,y=(n+d)//a,(n+D)//a
        if x>0 and y>0 and x<=y and (not distinct or x<y):
            need(a*x*y==n*(x+y),'TWO_UNIT_IDENTITY')
            pairs.append([x,y])
    return {'pairs':pairs,'complete':True}

def method_unit_fraction_two(g):
    keys(g,('numerator','denominator','factors'))
    a=I(g['numerator'],1);n=I(g['denominator'],1)
    rows=factors({'number':n,'factors':g['factors']})
    return two_unit_pairs(a,n,rows,False)

def method_unit_fraction_two_distinct(g):
    keys(g,('numerator','denominator','factors'))
    a=I(g['numerator'],1);n=I(g['denominator'],1)
    rows=factors({'number':n,'factors':g['factors']})
    return two_unit_pairs(a,n,rows,True)

def method_unit_fraction_three_fixed_first(g):
    keys(g,('numerator','denominator','first','factors'))
    a=I(g['numerator'],1);n=I(g['denominator'],1);x=I(g['first'],1)
    h=a*x-n
    need(h>0,'FRACTION_FIRST_BOUND')
    T=n*x;rows=factors({'number':T,'factors':g['factors']})
    div=all_divisors([[p,2*e] for p,e in rows])
    yz=[]
    for d in div:
        if d>T: continue
        D=T*T//d
        if (T+d)%h or (T+D)%h:continue
        y,z=(T+d)//h,(T+D)//h
        if x<=y<=z and a*x*y*z==n*(x*y+x*z+y*z):
            yz.append([y,z])
    return {'first':x,'completions':yz,'complete_for_this_first':True}

def method_unit_fraction_split(g):
    keys(g,('denominator','factors'))
    t=I(g['denominator'],1)
    rows=factors({'number':t,'factors':g['factors']})
    splits=[]
    for d in all_divisors([[p,2*e] for p,e in rows]):
        if d>t:continue
        x=t+d;y=t+(t*t)//d
        need(x*y==t*(x+y),'FRACTION_SPLIT_IDENTITY')
        splits.append([x,y])
    return {'splits':splits,'complete':True}

def method_unit_fraction_divisor_family(g):
    """Reusable sufficient family, valid for ANY positive numerator A.

    Put h=A*x-n>0, choose q|x with h|(q+1), k=x/q,
    m=(q+1)/h. Then 1/(n*k*m)+1/(n*x*m)=h/(n*x),
    hence A/n=1/x+1/(n*k*m)+1/(n*x*m).
    Empty constructions mean ONLY THIS METHOD failed, not the conjecture.
    """
    keys(g,('numerator','denominator','first','factors'))
    a=I(g['numerator'],1);n=I(g['denominator'],1);x=I(g['first'],1)
    h=a*x-n
    need(h>0,'DIVISOR_FAMILY_FIRST_BOUND')
    rows=factors({'number':x,'factors':g['factors']})
    constructions=[]
    for q in all_divisors(rows):
        if (q+1)%h:continue
        k=x//q;m=(q+1)//h
        y=n*k*m;z=n*x*m
        need(a*x*y*z==n*(x*y+x*z+y*z),'DIVISOR_FAMILY_IDENTITY')
        constructions.append({'divisor':q,'denominators':[x,y,z]})
    return {'constructions':constructions,
            'method_exhausted':True,
            'no_conjecture_refutation_from_empty':True}

def valuations_for(n,rows,p):
    return next((e for q,e in rows if q==p),0)

def valuation_options(exponents,exponent,limit=MAX_STATES):
    limits=[exponent//a for a in exponents]
    count=prod(v+1 for v in limits)
    if count>limit:raise ResourceError('INTEGER_EXACT_VALUATION_BOX_BUDGET')
    return [v for v in product(*(range(z+1) for z in limits))
            if sum(a*b for a,b in zip(exponents,v))==exponent]

def method_monomial_equation(g):
    keys(g,('exponents','number','factors'))
    exps=g['exponents']
    need(type(exps) is list and 1<=len(exps)<=6,'MONOMIAL_VARIABLES')
    exps=[I(a,1,32) for a in exps]
    rows=factors(g)
    choices=[]
    for p,e in rows:
        options=valuation_options(exps,e)
        if not options:return {'exists':False,'obstructing_prime':p,'target_valuation':e}
        choices.append((p,options[0]))
    witness=[prod(p**v[i] for p,v in choices) for i in range(len(exps))]
    need(prod(w**a for w,a in zip(witness,exps))==g['number'],'MONOMIAL_WITNESS')
    return {'exists':True,'witness':witness}

def method_monomial_system(g):
    keys(g,('matrix','numbers','factorizations'))
    mat=g['matrix'];nums=g['numbers'];fcts=g['factorizations']
    need(type(mat) is list and 1<=len(mat)<=6 and type(nums) is list and
         type(fcts) is list and len(mat)==len(nums)==len(fcts),'MONOMIAL_ROWS')
    need(type(mat[0]) is list and 1<=len(mat[0])<=5,'MONOMIAL_COLS')
    width=len(mat[0]);M=[]
    for row in mat:
        need(type(row) is list and len(row)==width,'MONOMIAL_WIDTH')
        M.append([I(a,0,16) for a in row])
    need(all(a>0 for a in M[0]),'MONOMIAL_POSITIVE_BOUND_ROW')
    certified=[]
    for n,f in zip(nums,fcts):
        certified.append(factors({'number':I(n,1),'factors':f}))
    primes=sorted({p for rows in certified for p,_ in rows});local=[]
    for p in primes:
        targets=[valuations_for(n,rows,p) for n,rows in zip(nums,certified)]
        bounds=[targets[0]//a for a in M[0]]
        size=prod(b+1 for b in bounds)
        if size>MAX_STATES:raise ResourceError('INTEGER_EXACT_MONOMIAL_BOX_BUDGET')
        options=[v for v in product(*(range(b+1) for b in bounds))
                 if all(sum(a*t for a,t in zip(row,v))==rhs
                        for row,rhs in zip(M,targets))]
        if not options:return {'exists':False,'obstructing_prime':p,
                               'target_valuations':targets,'box_bounds':bounds}
        local.append((p,options[0]))
    witness=[prod(p**v[i] for p,v in local) for i in range(width)]
    need(all(prod(x**a for x,a in zip(witness,row))==n
             for row,n in zip(M,nums)),'MONOMIAL_SYSTEM_WITNESS')
    return {'exists':True,'witness':witness}

def method_multivariate_integer_valued(g):
    keys(g,('variables','lower_bounds','terms'))
    names=g['variables'];lower=g['lower_bounds'];terms=g['terms']
    need(type(names) is list and 1<=len(names)<=3 and
         len(set(names))==len(names) and all(type(x) is str and x.isidentifier() for x in names),
         'INTEGER_VALUED_NAMES')
    need(type(lower) is list and len(lower)==len(names),'INTEGER_VALUED_LOWERS')
    lower=[I(x) for x in lower]
    need(type(terms) is list and len(terms)<=128,'INTEGER_VALUED_TERMS')
    powers=[]
    for term in terms:
        need(type(term) is dict and set(term)=={'powers','coefficient'},'INTEGER_VALUED_TERM')
        v=term['powers'];co=term['coefficient']
        need(type(v) is list and len(v)==len(names) and type(co) is list and
             len(co)==2,'INTEGER_VALUED_ROW')
        exponent=[I(x,0,4) for x in v]
        rational=Fraction(I(co[0]),I(co[1],1))
        powers.append((exponent,rational))
    degree=[max((exps[i] for exps,_ in powers),default=0) for i in range(len(names))]
    size=prod(d+1 for d in degree)
    if size>MAX_STATES:raise ResourceError('INTEGER_EXACT_NEWTON_GRID_BUDGET')
    for index in product(*(range(d+1) for d in degree)):
        v=[a+b for a,b in zip(lower,index)]
        value=sum(co*prod(x**e for x,e in zip(v,exps)) for exps,co in powers)
        if value.denominator!=1:
            return {'integer_valued':False,'counterexample':v,
                    'value':[value.numerator,value.denominator]}
    return {'integer_valued':True,'newton_grid':degree,
            'scope':'ALL_INTEGER_TUPLES_AT_OR_ABOVE_LOWER_BOUNDS'}

METHODS={
'linear_bezout':method_linear_bezout,
'linear_positive':method_linear_positive,
'linear_congruence_window':method_linear_congruence_window,
'crt_residue_sets':method_crt_residue_sets,
'polynomial_mod_roots':method_polynomial_mod_roots,
'bivariate_mod_roots':method_bivariate_mod_roots,
'hensel_simple_lift':method_hensel_simple_lift,
'polynomial_progression_divisibility':method_polynomial_progression_divisibility,
'divisor_enumeration':method_divisor_enumeration,
'divisor_residue':method_divisor_residue,
'divisor_complement_residue':method_divisor_complement_residue,
'divisor_statistics':method_divisor_statistics,
'perfect_power':method_perfect_power,
'squarefree_split':method_squarefree_split,
'unit_fraction_two':method_unit_fraction_two,
'unit_fraction_two_distinct':method_unit_fraction_two_distinct,
'unit_fraction_three_fixed_first':method_unit_fraction_three_fixed_first,
'unit_fraction_split':method_unit_fraction_split,
'unit_fraction_divisor_family':method_unit_fraction_divisor_family,
'monomial_equation':method_monomial_equation,
'monomial_system':method_monomial_system,
'multivariate_integer_valued':method_multivariate_integer_valued,
}

def direct_proof_obligations(g,data):
    """Additional exact mathematical checks, distinct from candidate discovery.

    Candidate enumeration is also reconstructed from the ORIGINAL task in
    check(). This layer checks identities and theorem side conditions without
    trusting the cached candidate list or the original solver's status label.
    """
    m=g['method']
    if m=='linear_bezout' and data['exists']:
        a,b,c=g['a'],g['b'],g['c'];x,y=data['base'];u,v=data['step']
        need(a*x+b*y==c and a*u+b*v==0 and
             gcd(a,b)==data['gcd'] and gcd(u,v)==1,'CHECK_BEZOUT')
    elif m=='linear_positive' and data['exists']:
        x,y=data['first']
        need(x>0 and y>0 and g['a']*x+g['b']*y==g['c'] and
             data['count']>=1,'CHECK_POSITIVE_LINEAR')
    elif m=='linear_congruence_window' and data['exists']:
        first=data['first'];step=data['period'];number=data['count']
        need(g['lower']<=first<=g['upper'] and
             (g['a']*first-g['b'])%g['modulus']==0 and
             first-step<g['lower'] and first+number*step>g['upper'],
             'CHECK_CONGRUENCE_WINDOW')
    elif m=='crt_residue_sets':
        period=data['period']
        need(all(0<=r<period and all(r%row['modulus'] in row['residues']
                                   for row in g['rows'])
                 for r in data['residues']),'CHECK_RESIDUE_CRT')
    elif m=='polynomial_mod_roots':
        need(all(polynomial(g['coefficients'],r)%g['modulus']==0
                 for r in data['roots']),'CHECK_POLYNOMIAL_ROOTS')
    elif m=='bivariate_mod_roots':
        need(all(sum(c*x**i*y**j for i,j,c in g['terms'])%g['modulus']==0
                 for x,y in data['roots']),'CHECK_BIVARIATE_ROOTS')
    elif m=='hensel_simple_lift':
        p=g['prime'];root=g['root'];power=p**g['power'];lift=data['lift']
        need((lift-root)%power==0 and 0<=lift<p*power and
             polynomial(g['coefficients'],lift)%(p*power)==0 and
             gcd(derivative(g['coefficients'],root),p)==1,'CHECK_HENSEL')
    elif m=='polynomial_progression_divisibility':
        need(g['step']%g['modulus']==0 and
             data['fixed_remainder']==polynomial(g['coefficients'],g['base'])%g['modulus'],
             'CHECK_PROGRESSIONS')
    elif m=='divisor_enumeration':
        need(len(data['divisors'])==data['count'] and
             all(g['number']%d==0 for d in data['divisors']),
             'CHECK_DIVISOR_COMPLETENESS')
    elif m=='divisor_residue':
        need(all(g['number']%d==0 and d%g['modulus']==g['residue']
                 for d in data['divisors']),'CHECK_DIVISOR_RESIDUES')
    elif m=='divisor_complement_residue':
        need(all(d*c==g['number'] and d%g['modulus']==g['divisor_residue']
                 and c%g['modulus']==g['cofactor_residue']
                 for d,c in data['pairs']),'CHECK_COMPLEMENT_RESIDUES')
    elif m=='divisor_statistics':
        need(data['tau']>=1 and data['sigma']>=g['number'] and
             data['phi']>=1,'CHECK_DIVISOR_STATS')
    elif m=='perfect_power' and data['is_power']:
        need(data['root']**g['exponent']==g['number'],'CHECK_PERFECT_POWER')
    elif m=='squarefree_split':
        need(data['squarefree_kernel']*data['square_factor_root']**2==g['number'],
             'CHECK_SQUAREFREE_SPLIT')
    elif m in ('unit_fraction_two','unit_fraction_two_distinct'):
        a,n=g['numerator'],g['denominator']
        need(all(0<x<=y and a*x*y==n*(x+y) and
                 (m!='unit_fraction_two_distinct' or x<y)
                 for x,y in data['pairs']),'CHECK_TWO_UNIT_FRACTIONS')
    elif m=='unit_fraction_three_fixed_first':
        a,n,x=g['numerator'],g['denominator'],g['first']
        need(all(x<=y<=z and a*x*y*z==n*(x*y+x*z+y*z)
                 for y,z in data['completions']),'CHECK_THREE_UNIT_FRACTIONS')
    elif m=='unit_fraction_split':
        t=g['denominator']
        need(all(x<=y and x*y==t*(x+y)
                 for x,y in data['splits']),'CHECK_UNIT_SPLITS')
    elif m=='unit_fraction_divisor_family':
        a,n,x=g['numerator'],g['denominator'],g['first']
        need(all(x*y*z*a==n*(x*y+x*z+y*z) and
                 x%row['divisor']==0
                 for row in data['constructions']
                 for x,y,z in [row['denominators']]),'CHECK_DIVISOR_FAMILY')
    elif m=='monomial_equation' and data['exists']:
        need(prod(w**a for w,a in zip(data['witness'],g['exponents']))==g['number'],
             'CHECK_MONOMIAL_WITNESS')
    elif m=='monomial_system' and data['exists']:
        need(all(prod(w**a for w,a in zip(data['witness'],row))==n
                 for row,n in zip(g['matrix'],g['numbers'])),
             'CHECK_MONOMIAL_SYSTEM')
    elif m=='multivariate_integer_valued' and not data['integer_valued']:
        need(data['value'][1]!=1,'CHECK_NONINTEGRAL_WITNESS')

def solve(goal):
    need(type(goal) is dict and goal.get('relation')=='integer_exact_methods' and
         goal.get('method') in METHODS,'METHOD')
    data=METHODS[goal['method']](goal)
    return {'kind':'exact_method_receipt','method':goal['method'],'data':data}

def check(goal,witness):
    need(type(witness) is dict and set(witness)=={'kind','method','data'} and
         witness['kind']=='exact_method_receipt' and witness['method']==goal['method'],
         'WITNESS_SHAPE')
    # Direct reconstruction from original hypotheses. Enumeration methods
    # enumerate the mathematically derived *complete* finite universe; the
    # other methods use exact integer identities, CRT, Hensel, or Newton's
    # finite-difference theorem. An incorrect data field cannot pass replay.
    expected=METHODS[goal['method']](goal)
    need(witness['data']==expected,'CERTIFICATE_REPLAY_MISMATCH')
    direct_proof_obligations(goal,expected)
    method=goal['method']
    negative=(expected.get('exists') is False or
              expected.get('integer_valued') is False or
              (method=='perfect_power' and not expected['is_power']) or
              (method in ('polynomial_mod_roots','bivariate_mod_roots','crt_residue_sets')
               and not expected['roots' if method!='crt_residue_sets' else 'residues']) or
              (method in ('divisor_residue','divisor_complement_residue',
                          'unit_fraction_two','unit_fraction_two_distinct')
               and not expected['divisors' if method=='divisor_residue' else
                                'pairs']) or
              (method=='unit_fraction_three_fixed_first' and not expected['completions']) or
              (method=='polynomial_progression_divisibility' and
               not expected['all_divisible']))
    # REFUTED is always relative to this exact method and declared domain:
    # no divisor in a class, no fixed-first completion, no modular root, etc.
    # In particular it never refutes a larger conjecture such as E-S.
    return {'status':'REFUTED' if negative else 'PROVED',
            'method':goal['method'],'result':expected,
            'scope':'EXACT_DECLARED_METHOD_ONLY'}
