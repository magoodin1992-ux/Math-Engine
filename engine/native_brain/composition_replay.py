"""Independent, fail-closed kernel for CE typed proof composition.

Does not import the proof author. Proof steps are recursively justified from the
raw premises and certified mathematical leaves, with independent term/unit
checking and independently computed derived formulas. No source authentication.
"""
from __future__ import annotations
import json,hashlib
from fractions import Fraction
from copy import deepcopy
from . import independent_stage03 as Base

SCHEMA='CE_TYPED_DERIVATION_V1'

def fail(ok,label):
    if not ok:raise ValueError(label)
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),allow_nan=False,ensure_ascii=False)
def sha(x):return hashlib.sha256(canon(x).encode()).hexdigest()
def q(x):
    fail(type(x) is str and len(x)<80,'REPLAY_EXACT_Q_REQUIRED')
    try:v=Fraction(x)
    except Exception as e:raise ValueError('REPLAY_BAD_Q') from e
    fail(str(v)==x,'REPLAY_NONCANONICAL_Q')
    return v

def free_variables(x,bound=frozenset()):
    if type(x) is not dict or len(x)!=1:return set()
    name,value=next(iter(x.items()))
    if name=='var':return {value}-set(bound)
    if name=='forall':return free_variables(value['body'],set(bound)|{value['var']})
    if name in ('add','mul','eq','le','and','imp'):
        return set().union(*(free_variables(v,bound) for v in value))
    if name in ('call','pred'):
        return set().union(*(free_variables(v,bound) for v in value['args']))
    if name=='neg':return free_variables(value,bound)
    return set()

def valid_unit(u):
    fail(type(u) is dict and all(type(k) is str and k and type(v) is int and v!=0 and abs(v)<=16 for k,v in u.items()),'REPLAY_UNIT_INVALID')
    return dict(sorted(u.items()))
def plus_units(a,b):
    out=dict(a)
    for k,v in b.items():
        out[k]=out.get(k,0)+v
        if out[k]==0:del out[k]
        fail(abs(out.get(k,0))<=16,'REPLAY_UNIT_EXPONENT_LIMIT')
    return dict(sorted(out.items()))

def check_context(ctx):
    fail(type(ctx) is dict and set(ctx)=={'source_epoch','source_version','variables','functions','predicates','hypotheses'},'REPLAY_CONTEXT_SHAPE')
    fail(all(type(ctx[k]) is dict for k in ('variables','functions','predicates','hypotheses')),'REPLAY_SIGNATURE_SHAPE')
    fail(type(ctx['source_epoch']) is str and bool(ctx['source_epoch']) and type(ctx['source_version']) is str and bool(ctx['source_version']),'REPLAY_EPOCH_REQUIRED')
    fail(len(ctx['variables'])<=64 and len(ctx['functions'])<=64 and len(ctx['predicates'])<=64 and len(ctx['hypotheses'])<=64,'REPLAY_SIGNATURE_RESOURCE')
    sorts={'Q'}
    for v,d in ctx['variables'].items():
        fail(type(v) is str and v and type(d) is dict and set(d)=={'sort','unit'},'REPLAY_VARIABLE_SIGNATURE')
        fail(type(d['sort']) is str and d['sort'] and d['sort'] not in ('Prop','Bool'),'REPLAY_VARIABLE_SORT')
        valid_unit(d['unit']);sorts.add(d['sort'])
        if d['sort']!='Q':fail(d['unit']=={},'REPLAY_UNINTERPRETED_UNIT')
    for name,s in ctx['functions'].items():
        fail(type(name) is str and name and type(s) is dict and set(s)=={'args','result'},'REPLAY_FUNCTION_SIGNATURE')
        fail(type(s['args']) is list and len(s['args'])<=8,'REPLAY_FUNCTION_ARGS')
        for t in s['args']+[s['result']]:
            fail(type(t) is dict and set(t)=={'sort','unit'} and t['sort'] in sorts,'REPLAY_FUNCTION_TYPE')
            valid_unit(t['unit'])
    for name,ps in ctx['predicates'].items():
        fail(type(name) is str and name and type(ps) is list and len(ps)<=8,'REPLAY_PREDICATE_SIGNATURE')
        for t in ps:
            fail(type(t) is dict and set(t)=={'sort','unit'} and t['sort'] in sorts,'REPLAY_PREDICATE_TYPE')
            valid_unit(t['unit'])
    for name,f in ctx['hypotheses'].items():
        fail(type(name) is str and name,'REPLAY_HYPOTHESIS_ID')
        formula_type(f,ctx)

def term_type(t,ctx,depth=0):
    fail(depth<=80 and type(t) is dict and len(t)==1,'REPLAY_TERM_SHAPE')
    name,arg=next(iter(t.items()))
    if name=='var':
        fail(type(arg) is str and arg in ctx['variables'],'REPLAY_UNKNOWN_VARIABLE')
        return ctx['variables'][arg]['sort'],valid_unit(ctx['variables'][arg]['unit'])
    if name=='rat':q(arg);return 'Q',{}
    if name=='neg':
        ty,un=term_type(arg,ctx,depth+1);fail(ty=='Q','REPLAY_NEG_NOT_Q');return ty,un
    if name in ('add','mul'):
        fail(type(arg) is list and len(arg)==2,'REPLAY_ARITH_ARITY')
        a,b=term_type(arg[0],ctx,depth+1),term_type(arg[1],ctx,depth+1)
        fail(a[0]==b[0]=='Q','REPLAY_ARITH_SORT')
        if name=='add':
            fail(a[1]==b[1],'REPLAY_ADDITION_UNIT_MISMATCH')
            return 'Q',a[1]
        return 'Q',plus_units(a[1],b[1])
    if name=='call':
        fail(type(arg) is dict and set(arg)=={'name','args'} and type(arg['args']) is list,'REPLAY_CALL_SHAPE')
        fail(arg['name'] in ctx['functions'],'REPLAY_UNKNOWN_FUNCTION')
        sig=ctx['functions'][arg['name']];fail(len(arg['args'])==len(sig['args']),'REPLAY_CALL_ARITY')
        for item,ty in zip(arg['args'],sig['args']):fail(term_type(item,ctx,depth+1)==(ty['sort'],valid_unit(ty['unit'])),'REPLAY_CALL_SORT')
        r=sig['result'];return r['sort'],valid_unit(r['unit'])
    raise ValueError('REPLAY_UNKNOWN_TERM_CONSTRUCTOR')

def formula_type(f,ctx,depth=0):
    fail(depth<=80 and type(f) is dict and len(f)==1,'REPLAY_FORMULA_SHAPE')
    op,v=next(iter(f.items()))
    if op in ('truth','false'):
        fail(v is True,'REPLAY_BOOLEAN_CONSTANT_SHAPE');return
    if op in ('eq','le'):
        fail(type(v) is list and len(v)==2,'REPLAY_ATOM_ARITY')
        a=term_type(v[0],ctx,depth+1);b=term_type(v[1],ctx,depth+1)
        fail(a==b,'REPLAY_ATOM_TYPE_MISMATCH')
        if op=='le':fail(a[0]=='Q','REPLAY_LE_NOT_Q')
        return
    if op=='pred':
        fail(type(v) is dict and set(v)=={'name','args'} and v['name'] in ctx['predicates'] and type(v['args']) is list,'REPLAY_PREDICATE_SHAPE')
        sig=ctx['predicates'][v['name']];fail(len(sig)==len(v['args']),'REPLAY_PREDICATE_ARITY')
        for t,ty in zip(v['args'],sig):fail(term_type(t,ctx,depth+1)==(ty['sort'],valid_unit(ty['unit'])),'REPLAY_PREDICATE_SORT')
        return
    if op in ('and','imp'):
        fail(type(v) is list and len(v)==2,'REPLAY_CONNECTIVE_ARITY')
        for child in v:formula_type(child,ctx,depth+1)
        return
    if op=='forall':
        fail(type(v) is dict and set(v)=={'var','body'} and v['var'] in ctx['variables'],'REPLAY_FORALL_BINDER')
        formula_type(v['body'],ctx,depth+1)
        return
    raise ValueError('REPLAY_UNKNOWN_FORMULA_CONSTRUCTOR')

def substituted(obj,name,term):
    if type(obj) is not dict or len(obj)!=1:return obj
    k,v=next(iter(obj.items()))
    if k=='var':return deepcopy(term) if v==name else obj
    if k=='forall':
        if v['var']==name:return obj
        fail(v['var'] not in free_variables(term) or name not in free_variables(v['body']),'REPLAY_CAPTURE')
        return {'forall':{'var':v['var'],'body':substituted(v['body'],name,term)}}
    if k in ('eq','le','add','mul','and','imp'):return {k:[substituted(x,name,term) for x in v]}
    if k=='neg':return {'neg':substituted(v,name,term)}
    if k in ('pred','call'):return {k:{'name':v['name'],'args':[substituted(t,name,term) for t in v['args']]}}
    return obj

def exact_value(t):
    if 'rat' in t:return q(t['rat'])
    if 'neg' in t:return -exact_value(t['neg'])
    if 'add' in t:return exact_value(t['add'][0])+exact_value(t['add'][1])
    if 'mul' in t:return exact_value(t['mul'][0])*exact_value(t['mul'][1])
    raise ValueError('REPLAY_ARITH_NOT_GROUND')

def poly_term(coeffs,x):
    z={'rat':'0'}
    for c in reversed(coeffs):z={'add':[{'mul':[z,{'var':x}]},{'rat':str(q(str(c)))}]}
    return z

def lp_bound(cert,names, *, is_farkas=False):
    d=cert['inputs'];c=d.get('c',[]);A=d['A'];b=d['b'];dimension=len(A[0]) if is_farkas else len(c)
    fail(len(names)==dimension and 0<len(names)<=8 and len(set(names))==len(names),'REPLAY_LP_NAMES')
    def lin(cs):
        z={'rat':'0'}
        for coef,var in zip(cs,names):z={'add':[z,{'mul':[{'rat':str(q(str(coef)))},{'var':var}]}]}
        return z
    g={'truth':True}
    for j,(row,rhs) in enumerate(zip(A,b)):
        atom={'le':[lin(row),{'rat':str(q(str(rhs)))}]}
        g=atom if j==0 else {'and':[g,atom]}
    f={'imp':[g,{'false':True}]} if is_farkas else {'imp':[g,{'le':[lin(c),{'rat':str(q(cert['proof']['primal_value']))}]}]}
    for var in names[::-1]:f={'forall':{'var':var,'body':f}}
    return f

def replacements(f,a,b):
    """Independent path-local rewrite verifier with no quantifier rewriting."""
    def paths(obj,as_formula):
        if not as_formula and obj==a:yield b
        if not (type(obj) is dict and len(obj)==1):return
        k,v=next(iter(obj.items()))
        if k in ('rat','var','truth','false','forall'):return
        if k in ('and','imp','eq','le','add','mul'):
            for i,child in enumerate(v):
                for replaced in paths(child,k in ('and','imp')):
                    changed=list(v);changed[i]=replaced;yield {k:changed}
        elif k=='neg':
            for replaced in paths(v,False):yield {'neg':replaced}
        elif k in ('call','pred'):
            for i,child in enumerate(v['args']):
                for replaced in paths(child,False):
                    changed=list(v['args']);changed[i]=replaced;yield {k:{'name':v['name'],'args':changed}}
    return list(paths(f,True))

# CE_STATE_MACHINE: CE.UCEC.COMPOSITION_REPLAY
# The verifier progresses through DISCOVERED -> CHECKED/REJECTED proof steps,
# never trusting author order, declared conclusions, source claims or digests.
def replay(cert, *, expected_epoch=None, expected_version=None):
    fail(type(cert) is dict and set(cert)=={'schema','context','evidence','steps','goal_step','goal','open_assumptions','source_and_rules_binding','source_truth_authenticated','physical_truth_certified','status'},'REPLAY_CERT_SHAPE')
    fail(cert['schema']==SCHEMA and cert['source_truth_authenticated'] is False and cert['physical_truth_certified'] is False,'REPLAY_UNLICENSED_AUTHORITY')
    ctx=cert['context'];check_context(ctx)
    if expected_epoch is not None:fail(ctx['source_epoch']==expected_epoch,'REPLAY_EXPECTED_EPOCH_MISMATCH')
    if expected_version is not None:fail(ctx['source_version']==expected_version,'REPLAY_EXPECTED_VERSION_MISMATCH')
    ev=cert['evidence'];trace=cert['steps']
    fail(type(ev) is dict and len(ev)<=16 and type(trace) is list and 0<len(trace)<=128,'REPLAY_RESOURCE')
    fail(sha({'context':ctx,'evidence':ev,'steps':trace,'goal_step':cert['goal_step']})==cert['source_and_rules_binding'],'REPLAY_BINDING')
    byid={s['id']:s for s in trace}
    fail(len(byid)==len(trace) and all(type(i) is str and i for i in byid),'REPLAY_IDS')
    checked={};visiting=set();count=[0]
    def prove(k):
        if k in checked:return checked[k]
        fail(k in byid and k not in visiting,'REPLAY_CYCLE_OR_MISSING')
        visiting.add(k);s=byid[k]
        fail(type(s) is dict and set(s)=={'id','rule','deps','formula','open_assumptions','parameters'},'REPLAY_STEP_SHAPE')
        fail(type(s['deps']) is list and len(s['deps'])==len(set(s['deps'])) and all(type(d) is str for d in s['deps']),'REPLAY_DEPS')
        ins=[prove(x) for x in s['deps']]
        f=s['formula'];formula_type(f,ctx)
        supports=set().union(*(x[1] for x in ins));p=s['parameters'];rule=s['rule'];m=len(ins)
        fail(type(p) is dict and type(rule) is str,'REPLAY_PARAMS')
        if rule=='ASSUME':
            fail(m==0 and set(p)=={'hypothesis'} and p['hypothesis'] in ctx['hypotheses'],'REPLAY_ASSUMPTION')
            supports.add(p['hypothesis']);want=ctx['hypotheses'][p['hypothesis']]
        elif rule=='TRUE':fail(m==0 and not p,'REPLAY_TRUE_ARITY');want={'truth':True}
        elif rule=='AND_INTRO':fail(m==2 and not p,'REPLAY_AND_INTRO');want={'and':[ins[0][0],ins[1][0]]}
        elif rule in ('AND_LEFT','AND_RIGHT'):
            fail(m==1 and not p and 'and' in ins[0][0],'REPLAY_AND_ELIM');want=ins[0][0]['and'][0 if rule=='AND_LEFT' else 1]
        elif rule=='IMP_INTRO':
            fail(m==1 and set(p)=={'hypothesis'} and p['hypothesis'] in ctx['hypotheses'],'REPLAY_IMP_INTRO')
            supports.discard(p['hypothesis']);want={'imp':[ctx['hypotheses'][p['hypothesis']],ins[0][0]]}
        elif rule=='IMP_ELIM':
            fail(m==2 and not p and 'imp' in ins[0][0] and ins[0][0]['imp'][0]==ins[1][0],'REPLAY_MODUS_PONENS')
            want=ins[0][0]['imp'][1]
        elif rule=='FALSE_ELIM':
            fail(m==1 and set(p)=={'formula'} and p['formula']==f and ins[0][0]=={'false':True},'REPLAY_FALSE_ELIM')
            want=f
        elif rule=='LE_REFL':
            fail(m==0 and set(p)=={'term'},'REPLAY_LE_REFL');want={'le':[p['term'],p['term']]}
        elif rule=='LE_TRANS':
            fail(m==2 and not p and 'le' in ins[0][0] and 'le' in ins[1][0],'REPLAY_LE_TRANS')
            a,b=ins[0][0]['le'];middle,d=ins[1][0]['le'];fail(b==middle,'REPLAY_LE_MIDDLE');want={'le':[a,d]}
        elif rule=='LE_ADD':
            fail(m==2 and not p and 'le' in ins[0][0] and 'le' in ins[1][0],'REPLAY_LE_ADD')
            a,b=ins[0][0]['le'];c,d=ins[1][0]['le']
            want={'le':[{'add':[a,c]},{'add':[b,d]}]}
        elif rule=='LE_SCALE_NONNEG':
            fail(m==2 and not p and 'le' in ins[0][0] and 'le' in ins[1][0],'REPLAY_LE_SCALE')
            a,b=ins[0][0]['le'];z,factor=ins[1][0]['le']
            fail(z=={'rat':'0'},'REPLAY_LE_NEGATIVE_SCALING_UNSAFE')
            want={'le':[{'mul':[a,factor]},{'mul':[b,factor]}]}
        elif rule=='EQ_TO_LE':
            fail(m==1 and set(p) in (set(),{'reverse'}) and 'eq' in ins[0][0],'REPLAY_EQ_TO_LE')
            direction=p.get('reverse',False);fail(type(direction) is bool,'REPLAY_EQ_TO_LE_DIRECTION')
            a,b=ins[0][0]['eq'];want={'le':[b,a] if direction else [a,b]}
        elif rule=='EQ_REFL':fail(m==0 and set(p)=={'term'},'REPLAY_EQ_REFL');want={'eq':[p['term'],p['term']]}
        elif rule=='EQ_SYM':
            fail(m==1 and not p and 'eq' in ins[0][0],'REPLAY_EQ_SYM');want={'eq':ins[0][0]['eq'][::-1]}
        elif rule=='EQ_TRANS':
            fail(m==2 and not p and 'eq' in ins[0][0] and 'eq' in ins[1][0],'REPLAY_EQ_TRANS')
            a,b=ins[0][0]['eq'];mid,d=ins[1][0]['eq'];fail(b==mid,'REPLAY_EQ_MIDDLE');want={'eq':[a,d]}
        elif rule=='EQ_CONG':
            fail(m>=1 and set(p)=={'function'} and all('eq' in x[0] for x in ins),'REPLAY_CONGRUENCE')
            want={'eq':[{'call':{'name':p['function'],'args':[z[0]['eq'][0] for z in ins]}},
                        {'call':{'name':p['function'],'args':[z[0]['eq'][1] for z in ins]}}]}
        elif rule=='FORALL_ELIM':
            fail(m==1 and set(p)=={'term'} and 'forall' in ins[0][0],'REPLAY_FORALL_ELIM')
            universal=ins[0][0]['forall'];var=universal['var']
            fail(term_type(p['term'],ctx)==term_type({'var':var},ctx),'REPLAY_FORALL_SORT')
            want=substituted(universal['body'],var,p['term'])
        elif rule=='FORALL_INTRO':
            fail(m==1 and set(p)=={'variable'} and p['variable'] in ctx['variables'],'REPLAY_FORALL_INTRO')
            fail(all(p['variable'] not in free_variables(ctx['hypotheses'][h]) for h in supports),'REPLAY_GENERALIZATION_ASSUMPTION')
            want={'forall':{'var':p['variable'],'body':ins[0][0]}}
        elif rule=='ARITH':
            fail(m==0 and set(p)=={'formula'} and p['formula']==f,'REPLAY_ARITH_FORMULA')
            fail(('eq' in f or 'le' in f) and len(f)==1,'REPLAY_ARITH_NOT_ATOM')
            op,items=next(iter(f.items()));a,b=exact_value(items[0]),exact_value(items[1]);fail(a==b if op=='eq' else a<=b,'REPLAY_ARITH_FALSE')
            want=f
        elif rule=='EQ_TRANSPORT':
            fail(m==2 and set(p) in ({'formula'},{'formula','reverse'}) and 'eq' in ins[0][0] and p['formula']==f,'REPLAY_TRANSPORT_SHAPE')
            a,b=ins[0][0]['eq'];rev=p.get('reverse',False)
            fail(type(rev) is bool,'REPLAY_TRANSPORT_DIRECTION')
            if rev:a,b=b,a
            fail(any(f==item for item in replacements(ins[1][0],a,b)),'REPLAY_TRANSPORT_INVALID')
            want=f
        elif rule in ('CERT_POLY','CERT_LP','CERT_FARKAS','CERT_PSD'):
            fail(m==0 and 'certificate' in p and p['certificate'] in ev,'REPLAY_CERT_SOURCE')
            item=ev[p['certificate']]
            fail(item['context']['source_epoch']==ctx['source_epoch'] and item['context']['source_version']==ctx['source_version'],'REPLAY_CERT_EPOCH_VERSION')
            Base.replay(item)
            if rule=='CERT_PSD':
                fail(set(p)=={'certificate','variable'} and item['dialect']=='PSD_GRAM_SOS','REPLAY_PSD_SOURCE')
                x=p['variable'];fail(x in ctx['variables'] and ctx['variables'][x]=={'sort':'Q','unit':{}},'REPLAY_PSD_VARIABLE')
                want={'forall':{'var':x,'body':{'le':[{'rat':'0'},poly_term(item['inputs']['polynomial'],x)]}}}
            elif rule=='CERT_POLY':
                fail(set(p)=={'certificate','variable'} and item['dialect']=='RATIONAL_IDENTITY' and item['inputs']['mode']=='IDENTITY','REPLAY_POLY_IDENTITY_SOURCE')
                x=p['variable'];fail(x in ctx['variables'] and ctx['variables'][x]=={'sort':'Q','unit':{}},'REPLAY_POLY_VARIABLE')
                want={'forall':{'var':x,'body':{'eq':[poly_term(item['inputs']['lhs'],x),poly_term(item['inputs']['rhs'],x)]}}}
            else:
                expected='LP_SHARP_MAX' if rule=='CERT_LP' else 'FARKAS_EMPTY'
                fail(set(p)=={'certificate','variables'} and item['dialect']==expected and type(p['variables']) is list,'REPLAY_LP_SOURCE')
                fail(all(v in ctx['variables'] and ctx['variables'][v]=={'sort':'Q','unit':{}} for v in p['variables']),'REPLAY_LP_VARIABLE')
                want=lp_bound(item,p['variables'],is_farkas=(rule=='CERT_FARKAS'))
        else:raise ValueError('REPLAY_RULE_UNKNOWN')
        fail(f==want,'REPLAY_CONCLUSION_INVALID')
        fail(s['open_assumptions']==sorted(supports),'REPLAY_UNDISCHARGED_ASSUMPTION_MISMATCH')
        visiting.remove(k);checked[k]=(f,supports);count[0]+=1
        return checked[k]
    goal=cert['goal_step'];g,support=prove(goal)
    # No certificate may conceal invalid disconnected proof steps.
    for k in byid:prove(k)
    fail(g==cert['goal'] and sorted(support)==cert['open_assumptions'],'REPLAY_GOAL_MISMATCH')
    fail(cert['status']==('DERIVED_CONDITIONAL' if support else 'DERIVED_FORMAL'),'REPLAY_STATUS_PROMOTION')
    return {'verified':True,'checked_steps':count[0], 'goal':g,
            'open_assumptions':sorted(support),'source_truth_authenticated':False,
            'scope':'TYPED_FORMAL_AND_CERTIFICATE_CONDITIONAL'}
