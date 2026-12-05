"""Proof-carrying exact finite symbolic geometry/variational mathematics.

No dynamic code execution, external CAS, arbitrary physics axioms or autonomous
runner. Laurent-polynomial operations are formal on the declared nonzero domain.
The root replays via alternative differential, tensor and linear-algebra formulas.
"""
from __future__ import annotations
import json
from hashlib import sha256
from fractions import Fraction as Q

TASK='MATH_ENGINE_VARIATIONAL_GEOMETRY_TASK_V1'
CERT='MATH_ENGINE_VARIATIONAL_GEOMETRY_CERT_V1'
SCOPE='EXACT_FINITE_LAURENT_VARIATION_FLRW_TENSOR_AND_GUARDED_ALGEBRA'
KINDS=('variation_1d','flrw_curvature','quadratic_elimination','monomial_elimination','laurent_identity','polynomial_specialization','scalar_green','dimension_audit','variation_nd','oscillator_normal_form')
LIMIT=400
class GeometryError(ValueError):pass

def need(value,code):
    if not value:raise GeometryError(code)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(x):return sha256(canon(x).encode()).hexdigest()
def keys(x,k):need(type(x) is dict and set(x)==set(k),'VG_EXACT_FIELDS')
def name(x):need(type(x) is str and x.isidentifier() and len(x)<=45 and not x.startswith('_'),'VG_VARIABLE_NAME');return x
def rat(x):
    need(type(x) is list and len(x)==2 and all(type(n) is int and abs(n).bit_length()<=256 for n in x) and x[1]>0,'VG_RATIONAL')
    f=Q(x[0],x[1]);need([f.numerator,f.denominator]==x,'VG_CANONICAL_RATIONAL');return f
def enc(x):
    x=Q(x);need(abs(x.numerator).bit_length()<=1024 and x.denominator.bit_length()<=1024,'VG_COEFFICIENT_BUDGET')
    return [x.numerator,x.denominator]
def clean(p):return {k:v for k,v in p.items() if v}
def nm(d):return tuple(sorted((k,v) for k,v in d.items() if v))
def polynomial(obj):
    keys(obj,('terms',));need(type(obj['terms']) is list and len(obj['terms'])<=LIMIT,'VG_POLYNOMIAL_TERMS')
    p={}
    for item in obj['terms']:
        keys(item,('coefficient','powers'));co=rat(item['coefficient'])
        powers=item['powers'];need(type(powers) is dict and len(powers)<=24,'VG_POLYNOMIAL_POWERS')
        for k,v in powers.items():name(k);need(type(v) is int and -20<=v<=20 and v!=0,'VG_LAURENT_EXPONENT')
        mon=nm(powers);p[mon]=p.get(mon,Q(0))+co
    return clean(p)
def show(p):
    return {'terms':[{'coefficient':enc(co),'powers':dict(mon)} for mon,co in sorted(p.items()) if co]}
def add(p,q):
    r=p.copy()
    for m,c in q.items():r[m]=r.get(m,Q(0))+c
    need(len(r)<=LIMIT*5,'VG_POLYNOMIAL_SIZE');return clean(r)
def scale(p,c):return clean({m:co*c for m,co in p.items()})
def mul(p,q):
    out={}
    need(len(p)*len(q)<=LIMIT*LIMIT,'VG_PRODUCT_BUDGET')
    for a,c in p.items():
        for b,d in q.items():
            e=dict(a)
            for v,n in b:e[v]=e.get(v,0)+n
            need(all(-100<=z<=100 for z in e.values()),'VG_DEGREE_LIMIT')
            k=nm(e);out[k]=out.get(k,Q(0))+c*d
    need(len(out)<=LIMIT*5,'VG_PRODUCT_SIZE');return clean(out)
def diff(p,x):
    out={}
    for mon,c in p.items():
        d=dict(mon);power=d.get(x,0)
        if power:
            d[x]=power-1;k=nm(d);out[k]=out.get(k,Q(0))+c*power
    return clean(out)
def one(var):return {( (var,1), ):Q(1)}
def dtime(p,derivatives):
    out={}
    for x,y in derivatives.items():out=add(out,mul(diff(p,x),one(y)))
    return out
def validate_rates(x):
    need(type(x) is dict and len(x)<=35,'VG_RATE_MAP')
    for a,b in x.items():name(a);name(b);need(a!=b,'VG_SELF_RATE')
    return x
def validate_fields(x,rates):
    need(type(x) is list and len(x)<=12,'VG_FIELDS')
    fields=[];known=set()
    for f in x:
        keys(f,('coordinate','velocity'));a,b=name(f['coordinate']),name(f['velocity'])
        need(a not in known and b not in known and rates.get(a)==b,'VG_FIELD_RATE_MISMATCH')
        known.update((a,b));fields.append((a,b))
    return fields

def solve_variation(t):
    keys(t,('kind','lagrangian','derivatives','fields','multipliers'))
    L=polynomial(t['lagrangian']);rates=validate_rates(t['derivatives']);fields=validate_fields(t['fields'],rates)
    multipliers=t['multipliers'];need(type(multipliers) is list and len(set(multipliers))==len(multipliers),'VG_MULTIPLIERS')
    for m in multipliers:name(m);need(m not in [v for _,v in fields] and (m not in rates or not diff(L,rates[m])),'VG_MULTIPLIER_HAS_VELOCITY')
    E={q:show(add(diff(L,q),scale(dtime(diff(L,v),rates),Q(-1)))) for q,v in fields}
    C={m:show(diff(L,m)) for m in multipliers}
    lhs={}
    if len(multipliers)==1:
        m=multipliers[0]
        # Homogeneity in velocities and lapse is sufficient for 1D reparametrization invariance.
        weighted=add(scale(mul(one(m),diff(L,m)),Q(1)),{})
        for _,v in fields:weighted=add(weighted,mul(one(v),diff(L,v)))
        weight_ok=not add(weighted,scale(L,Q(-1)))
        if weight_ok:
            for q,v in fields:lhs=add(lhs,mul(polynomial(E[q]),one(v)))
            lhs=add(lhs,scale(mul(one(m),dtime(polynomial(C[m]),rates)),Q(-1)))
            need(not lhs,'VG_NOETHER_INTEGRABILITY_FAILURE')
        noether={'reparam_invariant_by_weight':weight_ok,'off_shell_noether_identity_zero':weight_ok}
    else:noether={'reparam_invariant_by_weight':False,'off_shell_noether_identity_zero':False}
    nonzero=sorted({v for mon in L for v,n in mon if n<0})
    return {'kind':t['kind'],'euler_lagrange':E,'multiplier_constraints':C,
            'time_reparametrization':noether,'laurent_denominators_require_nonzero':nonzero,
            'semantics':'FINITE_FORMAL_FIRST_ORDER_AUTONOMOUS_LAGRANGIAN_WITH_DECLARED_TOTAL_DERIVATIVE'}

def replay_variation(t,claim):
    keys(t,('kind','lagrangian','derivatives','fields','multipliers'))
    L=polynomial(t['lagrangian']);rates=validate_rates(t['derivatives']);fields=validate_fields(t['fields'],rates)
    need(set(claim['euler_lagrange'])==set(q for q,v in fields),'VG_EL_FIELD_SET')
    # Independent second-derivative route, never call solver's dtime on dL/dv.
    for q,v in fields:
        expected=diff(L,q)
        for x,xd in rates.items():
            expected=add(expected,scale(mul(diff(diff(L,v),x),one(xd)),Q(-1)))
        need(polynomial(claim['euler_lagrange'][q])==expected,'VG_VARIATION_REPLAY')
    need(set(claim['multiplier_constraints'])==set(t['multipliers']),'VG_CONSTRAINT_FIELD_SET')
    for m in t['multipliers']:
        need(polynomial(claim['multiplier_constraints'][m])==diff(L,m),'VG_CONSTRAINT_REPLAY')
    actual=solve_variation(t)
    need(claim==actual,'VG_VARIATION_EXTRA_OR_SCOPE')

def solve_variation_nd(t):
    keys(t,('kind','lagrangian','derivatives_by_axis','fields'))
    L=polynomial(t['lagrangian']);axes=t['derivatives_by_axis']
    need(type(axes) is dict and 1<=len(axes)<=5,'VG_ND_AXES')
    for axis,derivatives in axes.items():name(axis);validate_rates(derivatives)
    fields=t['fields'];need(type(fields) is list and 1<=len(fields)<=8,'VG_ND_FIELDS')
    out={};used=set()
    for f in fields:
        keys(f,('coordinate','first_derivatives'))
        q=name(f['coordinate']);need(q not in used,'VG_ND_DUP_FIELD');used.add(q)
        vel=f['first_derivatives'];need(type(vel) is dict and set(vel)==set(axes),'VG_ND_AXIS_MISMATCH')
        el=diff(L,q)
        for axis,v in vel.items():
            name(v);need(axes[axis].get(q)==v,'VG_ND_RATE_MISMATCH')
            el=add(el,scale(dtime(diff(L,v),axes[axis]),Q(-1)))
        out[q]=show(el)
    return {'kind':'variation_nd','euler_lagrange':out,'axes':sorted(axes),
        'scope':'EXACT_FORMAL_FLAT_COORDINATE_MULTI_AXIS_VARIATION_NO_AUTOMATIC_CURVED_BOUNDARY_LICENSE',
        'semantics':'COORDINATE_LAGRANGIAN_DENSITY_WITH_DECLARED_PARTIAL_DERIVATIVE_TABLE'}

def replay_variation_nd(t,claim):
    L=polynomial(t['lagrangian']);axes=t['derivatives_by_axis']
    need(set(claim['euler_lagrange'])==set(f['coordinate'] for f in t['fields']),'VG_ND_FIELD_SET')
    for f in t['fields']:
        q=f['coordinate'];el=diff(L,q)
        for axis,v in f['first_derivatives'].items():
            for x,dx in axes[axis].items():
                el=add(el,scale(mul(diff(diff(L,v),x),one(dx)),Q(-1)))
        need(polynomial(claim['euler_lagrange'][q])==el,'VG_ND_SECOND_DERIVATIVE_REPLAY')
    need(claim==solve_variation_nd(t),'VG_ND_EXTRA_CLAIM')

def invariant_coefficients(n):
    # Coefficients of [A^2, AB, B^2] in curvature quadratic invariants.
    ri=(4*n,0,2*n*(n-1))
    rc=(n*n+n,2*n*(n-1),n*(n-1)**2)
    scalar=(2*n,n*(n-1))
    rr=(scalar[0]**2,2*scalar[0]*scalar[1],scalar[1]**2)
    gb=tuple(ri[i]-4*rc[i]+rr[i] for i in range(3))
    return {'R':list(scalar),'Riemann_squared':list(ri),'Ricci_squared':list(rc),'R_squared':list(rr),'Gauss_Bonnet':list(gb)}

def replay_curvature(n,claim):
    need(type(n) is int and 2<=n<=6,'VG_SPATIAL_DIMENSION')
    d=n+1
    # Independent orthonormal-frame component contraction with eta=(-,+,...,+).
    def R(a,b,c,e):
        if a==0 and c==0 and b>0 and e>0:return (-int(b==e),0)
        if b==0 and e==0 and a>0 and c>0:return (-int(a==c),0)
        if a==0 and e==0 and b>0 and c>0:return (int(b==c),0)
        if b==0 and c==0 and a>0 and e>0:return (int(a==e),0)
        if a>0 and b>0 and c>0 and e>0:return (0,int(a==c and b==e)-int(a==e and b==c))
        return (0,0)
    eta=[-1]+[1]*n
    ric=[[tuple(sum(eta[a]*R(a,b,a,e)[z] for a in range(d)) for z in range(2)) for e in range(d)] for b in range(d)]
    scal=tuple(sum(eta[b]*ric[b][b][i] for b in range(d)) for i in range(2))
    def square2(v):return [v[0]*v[0],2*v[0]*v[1],v[1]*v[1]]
    rs=[0,0,0]
    for a in range(d):
        for b in range(d):
            for c in range(d):
                for e in range(d):
                    rr=R(a,b,c,e);v=square2(rr)
                    for i in range(3):rs[i]+=eta[a]*eta[b]*eta[c]*eta[e]*v[i]
    rc=[0,0,0]
    for b in range(d):
        for e in range(d):
            v=square2(ric[b][e])
            for i in range(3):rc[i]+=eta[b]*eta[e]*v[i]
    sr=square2(scal)
    gb=[rs[i]-4*rc[i]+sr[i] for i in range(3)]
    expected={'kind':'flrw_curvature','spatial_dimension':n,'orthonormal_frame':'signature_-+++_curvature_R0i0j=-A_ij_spatial=B',
              'definitions':{'A':'Hdot+H^2','B':'H^2+k/a^2'},
              'coefficient_order':['A^2','A*B','B^2'],
              'invariants':{'R':list(scal),'Riemann_squared':rs,'Ricci_squared':rc,'R_squared':sr,'Gauss_Bonnet':gb},
              'physical_baseline':'GENERAL_FLRW_GEOMETRY_NOT_A_TOR_BACKGROUND_MUTATION'}
    need(claim==expected,'VG_TENSOR_CONTRACTION_REPLAY')

def linear(t):
    keys(t,('kind','matrix','source','constant'))
    mat=t['matrix'];src=t['source']
    need(type(src) is list and 1<=len(src)<=12 and type(mat) is list and len(mat)==len(src),'VG_QUADRATIC_SHAPE')
    b=[rat(x) for x in src];n=len(src)
    M=[]
    for row in mat:
        need(type(row) is list and len(row)==n,'VG_QUADRATIC_ROW')
        M.append([rat(x) for x in row])
    need(all(M[i][j]==M[j][i] for i in range(n) for j in range(n)),'VG_QUADRATIC_NOT_SYMMETRIC')
    const=rat(t['constant'])
    aug=[row+[b[i]] for i,row in enumerate(M)]
    for i in range(n):
        pivot=next((j for j in range(i,n) if aug[j][i]),None)
        need(pivot is not None,'VG_QUADRATIC_INVERSE_NOT_ESTABLISHED')
        aug[i],aug[pivot]=aug[pivot],aug[i]
        q=aug[i][i];aug[i]=[x/q for x in aug[i]]
        for j in range(n):
            if j!=i:
                q=aug[j][i];aug[j]=[aug[j][k]-q*aug[i][k] for k in range(n+1)]
    z=[row[-1] for row in aug]
    value=const+sum((b[i]*z[i] for i in range(n)),Q(0))/2
    return {'kind':t['kind'],'stationary_solution':[enc(x) for x in z],
            'induced_on_shell_value':enc(value),'scope':'EXACT_FINITE_SYMMETRIC_INVERTIBLE_QUADRATIC_SYSTEM',
            'sign_convention':'L=-1/2*xT*Q*x+JTx+constant'}

def replay_linear(t,claim):
    src=[rat(x) for x in t['source']];mat=[[rat(x) for x in row] for row in t['matrix']]
    sol=[rat(x) for x in claim['stationary_solution']];n=len(src)
    need(len(sol)==n and all(sum((mat[i][j]*sol[j] for j in range(n)),Q(0))==src[i] for i in range(n)),'VG_STATIONARY_EQUATION')
    need(rat(claim['induced_on_shell_value'])==rat(t['constant'])+sum((src[i]*sol[i] for i in range(n)),Q(0))/2,
         'VG_INDUCED_ACTION_FACTOR_OR_SIGN')
    need(claim==linear(t),'VG_QUADRATIC_SCOPE_OR_EXTRA_CLAIM')

def monomial_elimination(t):
    keys(t,('kind','lhs','rhs','solve_for','declared_nonzero'))
    a,b=polynomial(t['lhs']),polynomial(t['rhs']);need(len(a)==len(b)==1,'VG_MONOMIAL_EQUATION_REQUIRED')
    (ma,ca),=a.items();(mb,cb),=b.items()
    x=name(t['solve_for']);pa=dict(ma).get(x,0);pb=dict(mb).get(x,0)
    exponent=pb-pa
    need(0<exponent<=12,'VG_TARGET_POSITIVE_POWER')
    need(type(t['declared_nonzero']) is list and len(set(t['declared_nonzero']))==len(t['declared_nonzero']),'VG_NONZERO_GUARDS')
    guards=set(t['declared_nonzero'])
    for g in guards:name(g)
    # x^e = (ca/cb)*product v^(lhs_exp-rhs_exp), with x removed.
    others=dict(ma)
    for k,v in mb:others[k]=others.get(k,0)-v
    others.pop(x,None)
    needed={k for k,v in others.items() if v<0}
    need(needed<=guards,'VG_DIVISOR_GUARD_MISSING')
    rhs=show({nm(others):ca/cb})
    return {'kind':'monomial_elimination','target':x,'target_power':exponent,'rhs':rhs,
            'required_nonzero':sorted(needed),'scope':'CONDITIONAL_MONOMIAL_IDENTITY_NOT_EMPIRICAL_INFERENCE',
            'equation_status':'ASSUMED_INPUT_RELATION_NOT_PROVED_BY_ELIMINATION'}

def replay_monomial(t,claim):
    need(claim==monomial_elimination(t),'VG_MONOMIAL_REPLAY')
    left,right=polynomial(t['lhs']),polynomial(t['rhs']);target=claim['target']
    expr=polynomial(claim['rhs']);power=claim['target_power']
    # Independent coefficient and exponent cross-multiplication.
    (ma,ca),=left.items();(mb,cb),=right.items();(mr,cr),=expr.items()
    need(cr*cb==ca and dict(mr)=={k:v for k,v in {
        k:dict(ma).get(k,0)-dict(mb).get(k,0) for k in set(dict(ma))|set(dict(mb)) if k!=target}.items() if v},
         'VG_MONOMIAL_CROSS_MULTIPLICATION')


def power_poly(p,n):
    need(type(n) is int and -20<=n<=20,'VG_POWER_EXPONENT')
    if n<0:
        need(len(p)==1,'VG_NONMONOMIAL_INVERSE')
        (m,c),=p.items();need(c!=0,'VG_ZERO_INVERSION')
        return {tuple((v,e*n) for v,e in m):c**n}
    result={():Q(1)}
    for _ in range(n):result=mul(result,p)
    return result

def substitute(p,replacements):
    need(type(replacements) is dict and len(replacements)<=30,'VG_REPLACEMENT_FIELDS')
    converted={}
    for k,v in replacements.items():name(k);converted[k]=polynomial(v)
    total={}
    for mon,coef in p.items():
        row={():coef}
        for variable,exponent in mon:
            replacement=converted.get(variable,one(variable))
            row=mul(row,power_poly(replacement,exponent))
        total=add(total,row)
    return total

def solve_specialization(t):
    keys(t,('kind','expression','replacements'))
    original=polynomial(t['expression'])
    return {'kind':t['kind'],'result':show(substitute(original,t['replacements'])),
            'scope':'EXACT_SIMULTANEOUS_FORMAL_POLYNOMIAL_SUBSTITUTION_WITH_DEFINED_INVERSES'}

def scalar_green(t):
    keys(t,('kind','operator_symbol','source_symbol','green_prescription'))
    L=polynomial(t['operator_symbol']);J=polynomial(t['source_symbol'])
    need(L,'VG_OPERATOR_ZERO')
    need(type(t['green_prescription']) is str and t['green_prescription'] in
        ('INVERTIBLE_EUCLIDEAN_SYMBOL','DECLARED_INVERTIBLE_FORMAL_SYMBOL'),
        'VG_GREEN_PRESCRIPTION_REQUIRED')
    # L chi=J, induced scalar quadratic: +J^2/(2L) on specified invertible symbol domain.
    return {'kind':t['kind'],'field_response':{'numerator':show(J),'denominator':show(L)},
            'induced_bilinear':{'numerator':show(mul(J,J)),'denominator':show(scale(L,Q(2)))},
            'requires':'NONZERO_INVERTIBLE_OPERATOR_SYMBOL_ON_DECLARED_DOMAIN',
            'scope':'CONDITIONAL_TREE_LEVEL_SCALAR_QUADRATIC_COMPLETING_SQUARE_NOT_PHYSICAL_RESONANCE',
            'green_prescription':t['green_prescription']}

def replay_green(t,claim):
    L=polynomial(t['operator_symbol']);J=polynomial(t['source_symbol'])
    a=claim['field_response'];b=claim['induced_bilinear']
    need(mul(L,polynomial(a['numerator']))==mul(J,polynomial(a['denominator'])),'VG_GREEN_FIELD_EQUATION')
    # Correct factor 1/2 checked independently from scalar stationarity.
    need(mul(scale(L,Q(2)),polynomial(b['numerator']))==mul(mul(J,J),polynomial(b['denominator'])),
         'VG_GREEN_ONSHELL_QUADRATIC_FACTOR')
    need(claim==scalar_green(t),'VG_GREEN_SCOPE_OR_FACTOR')

def dimension_audit(t):
    keys(t,('kind','expression','dimensions','expected'))
    p=polynomial(t['expression']);di=t['dimensions'];need(type(di) is dict and len(di)<=50,'VG_DIMENSION_MAP')
    for k,v in di.items():name(k);need(type(v) is int and -30<=v<=30,'VG_DIMENSION_POWER')
    need(type(t['expected']) is int and -100<=t['expected']<=100,'VG_EXPECTED_DIM')
    units=[]
    for mon in p:
        for symbol,_ in mon:need(symbol in di,'VG_DIMENSION_UNDECLARED:'+symbol)
        units.append(sum(e*di[v] for v,e in mon))
    need(all(v==t['expected'] for v in units),'VG_DIMENSION_MISMATCH')
    return {'kind':'dimension_audit','homogeneous':True,'mass_dimension':t['expected'],
            'scope':'CANONICAL_NATURAL_UNITS_MASS_DIMENSION_ONLY_NOT_A_DECAY_AMPLITUDE'}

def oscillator_normal(t):
    keys(t,('kind','friction','friction_derivative','mass_squared'))
    b=polynomial(t['friction']);bd=polynomial(t['friction_derivative']);m=polynomial(t['mass_squared'])
    omega=add(m,scale(add(scale(bd,Q(2)),mul(b,b)),Q(-1,4)))
    return {'kind':'oscillator_normal_form','effective_frequency_squared':show(omega),
            'change_of_field':'u=exp(half_integral_b_dt)*chi',
            'source_transformation':'S_new=exp(half_integral_b_dt)*S_original',
            'scope':'EXACT_FRICTION_REMOVAL_IF_b_IS_DIFFERENTIABLE_AND_ITS_PRIMITIVE_EXISTS;NO_WKB_ERROR_BOUND'}

def replay_oscillator(t,claim):
    b=polynomial(t['friction']);bd=polynomial(t['friction_derivative']);m=polynomial(t['mass_squared'])
    # Replay by the alternative differential relation chi=e^-B/2 u.
    # chi''+b chi'+m2 chi=e^-B/2 [u''+(m2-b'/2-b²/4)u].
    omega=polynomial(claim['effective_frequency_squared'])
    lhs=add(omega,add(scale(bd,Q(1,2)),scale(mul(b,b),Q(1,4))))
    need(lhs==m,'VG_OSCILLATOR_CHANGE_OF_VARIABLE')
    need(claim==oscillator_normal(t),'VG_OSCILLATOR_SCOPE')

def compute(t):
    need(type(t) is dict and t.get('kind') in KINDS,'VG_KIND')
    kind=t['kind']
    if kind=='variation_1d':return solve_variation(t)
    if kind=='variation_nd':return solve_variation_nd(t)
    if kind=='oscillator_normal_form':return oscillator_normal(t)
    if kind=='flrw_curvature':
        keys(t,('kind','spatial_dimension'))
        n=t['spatial_dimension'];need(type(n) is int and 2<=n<=6,'VG_DIMENSION')
        return {'kind':kind,'spatial_dimension':n,'orthonormal_frame':'signature_-+++_curvature_R0i0j=-A_ij_spatial=B',
                'definitions':{'A':'Hdot+H^2','B':'H^2+k/a^2'},
                'coefficient_order':['A^2','A*B','B^2'],
                'invariants':invariant_coefficients(n),
                'physical_baseline':'GENERAL_FLRW_GEOMETRY_NOT_A_TOR_BACKGROUND_MUTATION'}
    if kind=='quadratic_elimination':return linear(t)
    if kind=='monomial_elimination':return monomial_elimination(t)
    if kind=='polynomial_specialization':return solve_specialization(t)
    if kind=='scalar_green':return scalar_green(t)
    if kind=='dimension_audit':return dimension_audit(t)
    if kind=='laurent_identity':
        keys(t,('kind','left','right'))
        left,right=polynomial(t['left']),polynomial(t['right'])
        need(left==right,'VG_IDENTITY_NOT_TRUE')
        return {'kind':kind,'identity':True,'normal_form':show(left),'scope':'FORMAL_LAURENT_IDENTITY_ASSUMING_ALL_NEGATIVE_POWER_VARIABLES_NONZERO'}
    raise GeometryError('VG_UNSUPPORTED')

def independent_replay(t,claim):
    kind=t['kind']
    if kind=='variation_1d':replay_variation(t,claim)
    elif kind=='variation_nd':replay_variation_nd(t,claim)
    elif kind=='oscillator_normal_form':replay_oscillator(t,claim)
    elif kind=='flrw_curvature':replay_curvature(t['spatial_dimension'],claim)
    elif kind=='quadratic_elimination':replay_linear(t,claim)
    elif kind=='monomial_elimination':replay_monomial(t,claim)
    elif kind=='polynomial_specialization':
        need(polynomial(claim['result'])==substitute(polynomial(t['expression']),t['replacements']) and claim==solve_specialization(t),
             'VG_SUBSTITUTION_REPLAY')
    elif kind=='scalar_green':replay_green(t,claim)
    elif kind=='dimension_audit':
        need(claim==dimension_audit(t),'VG_DIMENSION_REPLAY')
    elif kind=='laurent_identity':
        need(polynomial(t['left'])==polynomial(t['right']),'VG_LAURENT_NOT_EQUAL')
        need(claim==compute(t),'VG_LAURENT_EXTRA')
    else:raise GeometryError('VG_REPLAY_KIND')

def replay(cert):
    try:
        keys(cert,('schema','task','claim','scope','sha256'))
        need(cert['schema']==CERT and cert['scope']==SCOPE,'VG_CERT_SCHEMA_SCOPE')
        need(len(canon(cert))<=250000,'VG_CERT_BUDGET')
        need(cert['sha256']==digest({k:v for k,v in cert.items() if k!='sha256'}),'VG_CERT_DIGEST')
        independent_replay(cert['task'],cert['claim'])
        return {'disposition':'CERTIFIED_VARIATIONAL_GEOMETRY_REPLAYED','kind':cert['claim']['kind'],'scope':SCOPE,'proof_sha256':cert['sha256']}
    except (GeometryError,KeyError,ValueError,TypeError,IndexError,OverflowError,RecursionError) as e:
        return {'disposition':'FAIL_CLOSED','reason':str(e)[:160],'no_mathematical_conclusion':True}

def operate(request):
    try:
        keys(request,('schema','action','task'));need(request['schema']==TASK and request['action']=='submit','VG_TASK_SCHEMA')
        need(len(canon(request))<=125000,'VG_TASK_BUDGET')
        claim=compute(request['task'])
        cert={'schema':CERT,'task':request['task'],'claim':claim,'scope':SCOPE}
        cert['sha256']=digest(cert)
        checked=replay(cert);need(checked['disposition']=='CERTIFIED_VARIATIONAL_GEOMETRY_REPLAYED','VG_INTERNAL_REPLAY_FAILED:'+checked.get('reason',''))
        return {'disposition':'CERTIFIED_VARIATIONAL_GEOMETRY','kind':claim['kind'],'claim':claim,'certificate':cert,'native_replay':checked}
    except (GeometryError,KeyError,ValueError,TypeError,IndexError,OverflowError,RecursionError) as e:
        return {'disposition':'UNRESOLVED_OR_UNSUPPORTED','reason':str(e)[:160],'no_mathematical_conclusion':True}
