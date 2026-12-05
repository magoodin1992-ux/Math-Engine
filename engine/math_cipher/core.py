"""Math Engine G1: lossless, source-scoped, proof-neutral interoperation.

This is a mathematical typed N/R/H IR, not a theorem prover or an assertion that
translation proves an input claim. The adapters preserve unsupported constructs
in the single Cipher but never translate them by pretending equivalent semantics.
"""
from __future__ import annotations
from copy import deepcopy
from fractions import Fraction
import hashlib,json,re

VERSION='MATH_ENGINE_TYPED_CIPHER_G1_V1'
IDENT=re.compile(r'^[A-Za-z_][A-Za-z_0-9:.-]{0,127}$')
MAX_DEPTH=80
STATUS='STAGED_UNVERIFIED'
class CipherError(ValueError):pass

def need(test,code):
    if not test:raise CipherError(code)

def enc(o):return json.dumps(o,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def sha(o):return hashlib.sha256(enc(o).encode()).hexdigest()
def ident(x):need(type(x) is str and bool(IDENT.fullmatch(x)),'INVALID_IDENTIFIER');return x

def envelope(v, max_nodes=20000, max_depth=MAX_DEPTH):
    todo=[(v,0,False)];active=set();n=0
    while todo:
        x,d,closing=todo.pop()
        if closing:
            active.discard(id(x));continue
        n+=1
        need(n<=max_nodes,'RESOURCE_NODE_LIMIT');need(d<=max_depth,'RESOURCE_DEPTH_LIMIT')
        if type(x) in (dict,list):
            need(id(x) not in active,'CYCLIC_INPUT')
            active.add(id(x));todo.append((x,d,True))
            todo.extend((t,d+1,False) for t in (x.values() if type(x) is dict else x))
        else:need(x is None or type(x) in (str,int,bool),'UNSUPPORTED_PRIMITIVE')

def unit(u):
    need(type(u) is dict and len(u)<=16,'INVALID_UNIT')
    z={}
    for k,v in u.items():
        ident(k);need(type(v) is int and abs(v)<=16,'INVALID_UNIT_EXPONENT')
        if v:z[k]=v
    return dict(sorted(z.items()))

def add_units(a,b):
    r=dict(a)
    for k,v in b.items():
        r[k]=r.get(k,0)+v
        need(abs(r[k])<=16,'UNIT_OVERFLOW')
        if not r[k]:del r[k]
    return dict(sorted(r.items()))

def typed_type(value, sorts):
    need(type(value) is dict and set(value)=={'sort','unit'},'INVALID_TYPED_SIGNATURE')
    s=ident(value['sort']);need(s in sorts,'UNKNOWN_SORT');u=unit(value['unit'])
    need(s=='Q' or not u,'UNIT_ON_UNINTERPRETED_SORT')
    return {'sort':s,'unit':u}

def normalized_signature(sig):
    need(type(sig) is dict and set(sig)=={'sorts','variables','constants','functions','predicates'},'INVALID_SIGNATURE_SHAPE')
    ss=sig['sorts'];need(type(ss) is list and len(ss)<=64 and bool(ss),'INVALID_SORTS')
    sorts=set(ident(x) for x in ss);need(len(sorts)==len(ss),'DUPLICATE_SORT')
    need(all(type(sig[k]) is dict and len(sig[k])<=128 for k in ('variables','constants','functions','predicates')),'INVALID_SYMBOL_TABLE')
    tables={}
    for cat in ('variables','constants'):
        tables[cat]={ident(k):typed_type(v,sorts) for k,v in sig[cat].items()}
    for cat in ('functions','predicates'):
        parsed={}
        for k,v in sig[cat].items():
            ident(k)
            if cat=='functions':
                need(type(v) is dict and set(v)=={'args','result'},'INVALID_FUNCTION_SIGNATURE')
                need(type(v['args']) is list and len(v['args'])<=8,'INVALID_ARITY')
                parsed[k]={'args':[typed_type(a,sorts) for a in v['args']],'result':typed_type(v['result'],sorts)}
            else:
                need(type(v) is list and len(v)<=8,'INVALID_PREDICATE_SIGNATURE')
                parsed[k]=[typed_type(a,sorts) for a in v]
        tables[cat]=parsed
    # Variables may name the same symbol as functions in the native CE context;
    # avoid ambiguity of structural namespaces by making them distinct.
    names=[set(tables[x]) for x in ('constants','functions','predicates')]
    need(not names[0]&names[1] and not names[0]&names[2] and not names[1]&names[2],'SYMBOL_KIND_COLLISION')
    return {'sorts':sorted(sorts), **{k:dict(sorted(tables[k].items())) for k in tables}}

def typeterm(x,sig,depth=0):
    need(depth<=MAX_DEPTH,'RESOURCE_DEPTH_LIMIT')
    need(type(x) is list and bool(x) and type(x[0]) is str,'INVALID_TERM')
    op=x[0]
    if op in ('var','eigen'):
        need(len(x)==4,'BAD_VARIABLE_ARITY')
        ident(x[1]);s=ident(x[2]);need(s in sig['sorts'],'UNKNOWN_SORT');u=unit(x[3]);need(s=='Q' or not u,'UNIT_ON_UNINTERPRETED_SORT')
        if op=='var':
            need(x[1] in sig['variables'] and sig['variables'][x[1]]=={'sort':s,'unit':u},'VARIABLE_TYPE_MISMATCH')
        return [op,x[1],s,u],(s,u)
    if op=='const':
        need(len(x)==4 and x[1] in sig['constants'],'UNKNOWN_CONSTANT')
        t=sig['constants'][x[1]];need(x[2]==t['sort'] and x[3]==t['unit'],'CONSTANT_TYPE_MISMATCH')
        return x,(t['sort'],t['unit'])
    if op=='rat':
        need(len(x)==4 and x[2]=='Q' and x[3]=={},'RATIONAL_TYPE_MISMATCH')
        need(type(x[1]) is str and 0<len(x[1])<80,'BAD_RATIONAL')
        try:val=Fraction(x[1])
        except Exception as e:raise CipherError('BAD_RATIONAL') from e
        need(str(val)==x[1],'NONCANONICAL_RATIONAL');return x,('Q',{})
    if op=='fun':
        need(len(x)==5 and x[1] in sig['functions'] and type(x[2]) is list,'UNKNOWN_FUNCTION')
        t=sig['functions'][x[1]];need(len(x[2])==len(t['args']),'FUNCTION_ARITY')
        args=[typeterm(a,sig,depth+1) for a in x[2]]
        need([{'sort':at[1][0],'unit':at[1][1]} for at in args]==t['args'],'FUNCTION_ARGUMENT_MISMATCH')
        need(x[3]==t['result']['sort'] and x[4]==t['result']['unit'],'FUNCTION_RESULT_MISMATCH')
        return ['fun',x[1],[a[0] for a in args],x[3],x[4]],(x[3],x[4])
    if op=='neg':
        need(len(x)==2,'NEG_ARITY');term,ty=typeterm(x[1],sig,depth+1);need(ty[0]=='Q','NEG_NONNUMERIC')
        return ['neg',term],ty
    if op in ('add','mul'):
        need(len(x)==3,'ARITHMETIC_ARITY');a,ta=typeterm(x[1],sig,depth+1);b,tb=typeterm(x[2],sig,depth+1)
        need(ta[0]=='Q' and tb[0]=='Q','ARITHMETIC_NONNUMERIC')
        if op=='add':need(ta[1]==tb[1],'ADDITION_UNIT_MISMATCH');u=ta[1]
        else:u=add_units(ta[1],tb[1])
        return [op,a,b],('Q',u)
    raise CipherError('UNKNOWN_TERM_OPERATOR')

def typeformula(x,sig,depth=0,bound=frozenset()):
    need(depth<=MAX_DEPTH and type(x) is list and bool(x),'INVALID_FORMULA')
    op=x[0]
    if op in ('top','bot'):
        need(len(x)==1,'NULLARY_ARITY');return x
    if op=='pred':
        need(len(x)==3 and x[1] in sig['predicates'] and type(x[2]) is list,'UNKNOWN_PREDICATE')
        expected=sig['predicates'][x[1]];need(len(expected)==len(x[2]),'PREDICATE_ARITY')
        args=[typeterm(a,sig,depth+1) for a in x[2]]
        need([{'sort':t[1][0],'unit':t[1][1]} for t in args]==expected,'PREDICATE_TYPE_MISMATCH')
        return ['pred',x[1],[a[0] for a in args]]
    if op in ('eq','le'):
        need(len(x)==3,'COMPARISON_ARITY')
        a,ta=typeterm(x[1],sig,depth+1);b,tb=typeterm(x[2],sig,depth+1)
        need(ta==tb,'COMPARISON_TYPE_MISMATCH')
        if op=='le':need(ta[0]=='Q','ORDER_NOT_NUMERIC')
        return [op,a,b]
    if op=='not':
        need(len(x)==2,'NOT_ARITY');return ['not',typeformula(x[1],sig,depth+1,bound)]
    if op in ('and','or','imp'):
        need(len(x)==3,'CONNECTIVE_ARITY');return [op,typeformula(x[1],sig,depth+1,bound),typeformula(x[2],sig,depth+1,bound)]
    if op in ('forall','exists'):
        need(len(x)==3 and type(x[1]) is list and len(x[1])==4 and x[1][0]=='var','INVALID_BINDER')
        ident(x[1][1]);need(x[1][2] in sig['sorts'] and x[1][3]=={},'INVALID_BINDER_TYPE')
        # Native CE uses a single global symbol table: shadowed binder names cannot
        # be faithfully transported. Keep them in the IR for the Logic kernel.
        b=tuple(x[1][1:3]);return [op,x[1],typeformula(x[2],sig,depth+1,bound|{b})]
    raise CipherError('UNKNOWN_FORMULA_OPERATOR')

def _logic_signature(sig):
    need(type(sig) is dict and set(sig)=={'sorts','constants','functions','predicates'},'LOGIC_SIGNATURE_SHAPE')
    sorts=sig['sorts'];need(type(sorts) is list and bool(sorts),'LOGIC_SORTS')
    x={'sorts':deepcopy(sorts),'variables':{},'constants':{k:{'sort':v,'unit':{}} for k,v in sig['constants'].items()},
       'functions':{k:{'args':[{'sort':q,'unit':{}} for q in v['args']], 'result':{'sort':v['result'],'unit':{}}} for k,v in sig['functions'].items()},
       'predicates':{k:[{'sort':q,'unit':{}} for q in v] for k,v in sig['predicates'].items()}}
    return x

def _collect_logic_vars_term(t,out,sorts):
    if t[0] in ('var','eigen'):
        if t[0]=='var':
            need(t[2] in sorts,'UNKNOWN_SORT')
            val={'sort':t[2],'unit':{}}
            need(t[1] not in out or out[t[1]]==val,'INCONSISTENT_VARIABLE_SORT')
            out[t[1]]=val
    if t[0]=='fun':
        for a in t[2]:_collect_logic_vars_term(a,out,sorts)

def _collect_logic_vars(f,out,sorts):
    op=f[0]
    if op=='pred':
        for t in f[2]:_collect_logic_vars_term(t,out,sorts)
    elif op=='eq':
        for t in f[1:]:_collect_logic_vars_term(t,out,sorts)
    elif op=='not':_collect_logic_vars(f[1],out,sorts)
    elif op in ('and','or','imp'):
        for g in f[1:]:_collect_logic_vars(g,out,sorts)
    elif op in ('forall','exists'):
        name,sort=f[1][1:];need(sort in sorts,'UNKNOWN_SORT');val={'sort':sort,'unit':{}}
        need(name not in out or out[name]==val,'INCONSISTENT_VARIABLE_SORT');out[name]=val
        _collect_logic_vars(f[2],out,sorts)

def _logic_term(t,sig):
    op=t[0]
    if op in ('var','eigen'):return [op,t[1],t[2],{}]
    if op=='const':return ['const',t[1],sig['constants'][t[1]],{}]
    if op=='fun':return ['fun',t[1],[_logic_term(x,sig) for x in t[2]],sig['functions'][t[1]]['result'],{}]
    raise CipherError('LOGIC_TERM_NOT_REPRESENTABLE')

def _logic_formula(f,sig):
    op=f[0]
    if op in ('top','bot'):return [op]
    if op=='pred':return ['pred',f[1],[_logic_term(t,sig) for t in f[2]]]
    if op=='eq':return ['eq',_logic_term(f[1],sig),_logic_term(f[2],sig)]
    if op=='not':return ['not',_logic_formula(f[1],sig)]
    if op in ('and','or','imp'):return [op,*[_logic_formula(x,sig) for x in f[1:]]]
    if op in ('forall','exists'):return [op,_logic_term(f[1],sig),_logic_formula(f[2],sig)]
    raise CipherError('LOGIC_UNKNOWN_FORMULA')

def _calc_term(t,ctx):
    need(type(t) is dict and len(t)==1,'CALC_TERM_SHAPE')
    op,v=next(iter(t.items()))
    if op=='var':
        need(type(v) is str and v in ctx['variables'],'CALC_UNKNOWN_VARIABLE')
        d=ctx['variables'][v];return ['var',v,d['sort'],unit(d['unit'])]
    if op=='rat':return ['rat',v,'Q',{}]
    if op=='neg':return ['neg',_calc_term(v,ctx)]
    if op in ('add','mul'):
        need(type(v) is list and len(v)==2,'CALC_ARITH_ARITY');return [op,*[_calc_term(w,ctx) for w in v]]
    if op=='call':
        need(type(v) is dict and set(v)=={'name','args'} and v['name'] in ctx['functions'],'CALC_FUNCTION')
        t=ctx['functions'][v['name']]['result']
        return ['fun',v['name'],[_calc_term(x,ctx) for x in v['args']],t['sort'],unit(t['unit'])]
    raise CipherError('CALC_UNSUPPORTED_TERM')

def _calc_formula(f,ctx):
    need(type(f) is dict and len(f)==1,'CALC_FORMULA_SHAPE')
    op,v=next(iter(f.items()))
    if op in ('truth','false'):
        need(v is True,'CALC_TRUTH_SHAPE');return ['top' if op=='truth' else 'bot']
    if op in ('eq','le'):
        need(type(v) is list and len(v)==2,'CALC_COMPARE_ARITY');return [op,*[_calc_term(x,ctx) for x in v]]
    if op=='pred':
        need(type(v) is dict and set(v)=={'name','args'},'CALC_PRED_SHAPE')
        return ['pred',v['name'],[_calc_term(x,ctx) for x in v['args']]]
    if op in ('and','imp'):
        need(type(v) is list and len(v)==2,'CALC_CONNECTIVE_ARITY');return [op,*[_calc_formula(x,ctx) for x in v]]
    if op=='forall':
        need(type(v) is dict and set(v)=={'var','body'} and v['var'] in ctx['variables'],'CALC_BINDER')
        val=ctx['variables'][v['var']];need(val['unit']=={},'CALC_BINDER_UNITS_UNSUPPORTED')
        return ['forall',['var',v['var'],val['sort'],{}],_calc_formula(v['body'],ctx)]
    raise CipherError('CALC_UNSUPPORTED_FORMULA')

def _calc_signature(ctx):
    need(type(ctx) is dict and set(ctx)=={'source_epoch','source_version','variables','functions','predicates','hypotheses'},'CALC_CONTEXT_SHAPE')
    need(type(ctx['source_epoch']) is str and bool(ctx['source_epoch']) and type(ctx['source_version']) is str and bool(ctx['source_version']),'CALC_SOURCE_VERSION')
    need(type(ctx['hypotheses']) is dict and len(ctx['hypotheses'])<=64,'CALC_H_SHAPE')
    sorts={'Q'}
    for k in ('variables','functions','predicates'):
        need(type(ctx[k]) is dict and len(ctx[k])<=128,'CALC_TABLE')
    for t in ctx['variables'].values():
        need(type(t) is dict and 'sort' in t,'CALC_VARIABLE_TYPE');sorts.add(t['sort'])
    for t in ctx['functions'].values():
        need(type(t) is dict and set(t)=={'args','result'},'CALC_FUNCTION_TYPE')
        for x in t['args']+[t['result']]:sorts.add(x['sort'])
    for types in ctx['predicates'].values():
        need(type(types) is list,'CALC_PRED_TYPE')
        for x in types:sorts.add(x['sort'])
    return {'sorts':sorted(sorts),'variables':deepcopy(ctx['variables']), 'constants':{},'functions':deepcopy(ctx['functions']),'predicates':deepcopy(ctx['predicates'])}

def import_logic(formula,signature,*,source_id,logic_system='INTUITIONISTIC_FIRST_ORDER',h_definitions=None,source_sha256=None):
    """Untrusted native Logic FOL formula -> shared mathematical Cipher record."""
    envelope([formula,signature,h_definitions or {}]);need(logic_system in ('INTUITIONISTIC_FIRST_ORDER','CLASSICAL_FIRST_ORDER'),'UNSUPPORTED_LOGIC_SYSTEM')
    sigcopy=deepcopy(signature)
    sig= _logic_signature(sigcopy)
    # Type checking before expression translation, using the exact native logical language.
    native = _logic_formula(formula,sigcopy)
    variables={};_collect_logic_vars(formula,variables,set(sigcopy['sorts']));sig['variables']=variables
    sig=normalized_signature(sig);expression=typeformula(native,sig)
    hs={}
    for name,h in (h_definitions or {}).items():
        ident(name);v=typeformula(_logic_formula(h,sigcopy),sig)
        hs[name]={'asserted':False,'formula':v}
    record={'schema':VERSION,'origin':'logic','source_id':'logic:'+ident(source_id),'source_sha256':source_sha256,
      'logic_system':logic_system,'signature':sig,'formula':expression,'h_definitions':dict(sorted(hs.items())),
      'native_context':{'signature':sigcopy},'status':STATUS,'certified':False,'transport_license':'STRUCTURAL_ONLY'}
    return _finish(record)

def import_calculation(formula,context,*,source_id,logic_system='INTUITIONISTIC_FIRST_ORDER',source_sha256=None):
    """Untrusted CE typed expression -> shared IR. H always unasserted."""
    envelope([formula,context]);need(logic_system=='INTUITIONISTIC_FIRST_ORDER','CALC_LOGIC_SYSTEM_NOT_LICENSED')
    sig=normalized_signature(_calc_signature(context))
    expression=typeformula(_calc_formula(formula,context),sig)
    hs={}
    for name,f in context['hypotheses'].items():
        ident(name);hs[name]={'asserted':False,'formula':typeformula(_calc_formula(f,context),sig)}
    record={'schema':VERSION,'origin':'calculation','source_id':'calculation:'+ident(source_id),'source_sha256':source_sha256,
       'logic_system':logic_system,'signature':sig,'formula':expression,'h_definitions':dict(sorted(hs.items())),
       'native_context':{'context':deepcopy(context)},'status':STATUS,'certified':False,'transport_license':'STRUCTURAL_ONLY'}
    return _finish(record)

def _semantic_signature(sig):
    """Ignore unused ambient sorts for cross-parent *structural* graph identity.

    All declared symbols and their argument/result types are retained; they
    influence identity. An unused ambient sort does not change a proposition.
    """
    relevant={v['sort'] for v in sig['variables'].values()}
    relevant.update(v['sort'] for v in sig['constants'].values())
    for v in sig['functions'].values():
        relevant.add(v['result']['sort']);relevant.update(a['sort'] for a in v['args'])
    for v in sig['predicates'].values():relevant.update(a['sort'] for a in v)
    return {**sig,'sorts':sorted(relevant)}

def _finish(record):
    need(record['source_sha256'] is None or (type(record['source_sha256']) is str and bool(re.fullmatch('[0-9a-f]{64}',record['source_sha256']))),'INVALID_SOURCE_PIN')
    record['native_sha256']=sha(record['native_context'])
    record['semantic_id']='math:'+sha({'schema':VERSION,'logic_system':record['logic_system'],'signature':_semantic_signature(record['signature']),
                                           'formula':record['formula'],'h':record['h_definitions']})
    record['record_id']='math-source:'+sha({'semantic_id':record['semantic_id'],'origin':record['origin'],'source_id':record['source_id'],'pin':record['source_sha256'],'native_sha256':record['native_sha256']})
    return record

def _check(record):
    allowed={'schema','origin','source_id','source_sha256','logic_system','signature','formula','h_definitions','native_context','status','certified','transport_license','semantic_id','record_id','native_sha256'}
    need(type(record) is dict and set(record)==allowed and record.get('schema')==VERSION,'NOT_MATH_CIPHER')
    need(record.get('origin') in ('logic','calculation') and record.get('source_id','').startswith(record['origin']+':'),'NAMESPACE_MISMATCH')
    need(record.get('source_sha256') is None or bool(re.fullmatch('[0-9a-f]{64}',record['source_sha256'])),'INVALID_SOURCE_PIN')
    need(record.get('status')==STATUS and record.get('certified') is False and record.get('transport_license')=='STRUCTURAL_ONLY','UNAUTHORIZED_CERTIFICATE')
    need(record.get('logic_system') in ('INTUITIONISTIC_FIRST_ORDER','CLASSICAL_FIRST_ORDER'),'LOGIC_SYSTEM_MISMATCH')
    sig=normalized_signature(record['signature']);need(sig==record['signature'],'NONCANONICAL_SIGNATURE')
    need(typeformula(record['formula'],sig)==record['formula'],'INVALID_IR_FORMULA')
    need(type(record.get('h_definitions')) is dict,'INVALID_H_DEFINITIONS')
    for n,h in record['h_definitions'].items():
        ident(n);need(type(h) is dict and set(h)=={'asserted','formula'} and h['asserted'] is False,'ASSERTED_H_FORBIDDEN')
        need(typeformula(h['formula'],sig)==h['formula'],'INVALID_H_FORMULA')
    need(_finish({k:deepcopy(v) for k,v in record.items() if k not in ('semantic_id','record_id','native_sha256')})==record,'TAMPERED_IR_COMMITMENT')
    return sig

def _to_logic_term(t,allow_q=False):
    op=t[0]
    if op in ('var','eigen'):
        need(not t[3],'LOGIC_UNIT_NOT_SUPPORTED');need(allow_q or t[2]!='Q','Q_SORT_SEMANTICS_NOT_TRANSPORTED')
        return [op,t[1],t[2]]
    if op=='const':need(not t[3] and (allow_q or t[2]!='Q'),'LOGIC_CONSTANT_TYPE');return ['const',t[1]]
    if op=='fun':need(not t[4] and (allow_q or t[3]!='Q'),'LOGIC_FUNCTION_TYPE');return ['fun',t[1],[_to_logic_term(x,allow_q) for x in t[2]]]
    raise CipherError('NUMERIC_TERM_NOT_LOGIC_TRANSPORTABLE')

def _to_logic_formula(f,allow_q=False):
    op=f[0]
    if op in ('top','bot'):return [op]
    if op=='pred':return ['pred',f[1],[_to_logic_term(x,allow_q) for x in f[2]]]
    if op=='eq':return ['eq',_to_logic_term(f[1],allow_q),_to_logic_term(f[2],allow_q)]
    if op=='not':return ['not',_to_logic_formula(f[1],allow_q)]
    if op in ('and','or','imp'):return [op,_to_logic_formula(f[1],allow_q),_to_logic_formula(f[2])]
    if op in ('forall','exists'):
        need(allow_q or f[1][2]!='Q','Q_BINDER_NOT_LOGIC_TRANSPORTABLE')
        return [op,_to_logic_term(f[1],allow_q),_to_logic_formula(f[2],allow_q)]
    raise CipherError('NUMERIC_FORMULA_NOT_LOGIC_TRANSPORTABLE')

def to_logic(record,*,cross=True):
    sig=_check(record)
    if record['origin']=='logic':
        return {'formula':_to_logic_formula(record['formula'],allow_q=True),
                'signature':deepcopy(record['native_context']['signature']),'transport_license':'STRUCTURAL_ONLY'}
    need(record['logic_system']=='INTUITIONISTIC_FIRST_ORDER' or record['origin']=='logic','CLASSICAL_NOT_CALC_TRANSPORTABLE')
    # An uninterpreted sort that happens to be named Q is not interpreted rational arithmetic.
    need('Q' not in set(sig['sorts']) or _no_q_usage(record['formula']),'Q_INTERPRETATION_NOT_LICENSED')
    output={'formula':_to_logic_formula(record['formula']),
            'signature':{'sorts':[s for s in sig['sorts'] if s!='Q'] or ['U'],
                'constants':{},'functions':{},'predicates':{}} , 'transport_license':'STRUCTURAL_ONLY'}
    output['signature']={
          'sorts':[s for s in sig['sorts'] if s!='Q'] or ['U'],
          'constants':{},
          'functions':{k:{'args':[v['sort'] for v in x['args']],'result':x['result']['sort']} for k,x in sig['functions'].items() if x['result']['sort']!='Q' and all(a['sort']!='Q' and not a['unit'] for a in x['args'])},
          'predicates':{k:[x['sort'] for x in v] for k,v in sig['predicates'].items() if all(x['sort']!='Q' and not x['unit'] for x in v)}}
    return output

def _no_q_usage(formula):
    if type(formula) is not list:return True
    if formula and formula[0] in ('var','eigen','const','rat','fun'):
        return formula[0]!='rat' and 'Q' not in [formula[2] if formula[0] in ('var','eigen','const') else (formula[3] if formula[0]=='fun' else 'Q')]
    return all(_no_q_usage(v) for v in formula)

def _to_calc_term(t):
    op=t[0]
    if op=='var':return {'var':t[1]}
    if op=='rat':return {'rat':t[1]}
    if op in ('add','mul'):return {op:[_to_calc_term(t[1]),_to_calc_term(t[2])]}
    if op=='neg':return {'neg':_to_calc_term(t[1])}
    if op=='fun':return {'call':{'name':t[1],'args':[_to_calc_term(x) for x in t[2]]}}
    raise CipherError('LOGIC_TERM_NOT_CALC_TRANSPORTABLE')

def _to_calc_formula(f,bound=frozenset()):
    op=f[0]
    if op in ('top','bot'):return {'truth' if op=='top' else 'false':True}
    if op=='pred':return {'pred':{'name':f[1],'args':[_to_calc_term(x) for x in f[2]]}}
    if op in ('eq','le'):return {op:[_to_calc_term(f[1]),_to_calc_term(f[2])]}
    if op in ('and','imp'):return {op:[_to_calc_formula(f[1],bound),_to_calc_formula(f[2],bound)]}
    if op=='forall':
        name=f[1][1];need(name not in bound,'SHADOWED_BINDER_NOT_CALC_TRANSPORTABLE')
        return {'forall':{'var':name,'body':_to_calc_formula(f[2],bound|{name})}}
    raise CipherError('LOGIC_CONNECTIVE_NOT_CALC_TRANSPORTABLE')

def _no_eigen_or_const(formula):
    if type(formula) is list:
        if formula and formula[0] in ('eigen','const'):return False
        return all(_no_eigen_or_const(x) for x in formula)
    return True

def to_calculation(record,*,cross=True):
    sig=_check(record)
    need(record['logic_system']=='INTUITIONISTIC_FIRST_ORDER','CLASSICAL_NOT_CALC_TRANSPORTABLE')
    if record['origin']=='logic':need(not sig['constants'],'LOGIC_CONSTANT_NOT_CALC_TRANSPORTABLE')
    need(_no_eigen_or_const(record['formula']),'LOGIC_SYMBOL_NOT_CALC_TRANSPORTABLE')
    for h in record['h_definitions'].values():need(_no_eigen_or_const(h['formula']),'H_SYMBOL_NOT_CALC_TRANSPORTABLE')
    if record['origin']=='calculation':
        ctx=deepcopy(record['native_context']['context'])
    else:
        need(not sig['constants'],'LOGIC_CONSTANT_NOT_CALC_TRANSPORTABLE')
        # CE treats Q as the interpreted rational domain, not an arbitrary logic sort.
        need('Q' not in sig['sorts'],'LOGIC_Q_SORT_NOT_CALC_TRANSPORTABLE')
        ctx={'source_epoch':'MATH_ENGINE_G1_STRUCTURAL','source_version':'1',
           'variables':deepcopy(sig['variables']),'functions':deepcopy(sig['functions']),
           'predicates':deepcopy(sig['predicates']),
           'hypotheses':{k:_to_calc_formula(v['formula']) for k,v in record['h_definitions'].items()}}
        # Native CE signature requires user sorts to occur in variables; cannot
        # safely add phantom declarations without changing the source semantics.
        referenced=set(x['sort'] for x in sig['variables'].values())
        for args in list(sig['predicates'].values()) + [a['args']+[a['result']] for a in sig['functions'].values()]:
            if any(x['sort'] not in referenced for x in args):raise CipherError('CALC_SORT_NOT_DECLARED_BY_VARIABLE')
    expr=_to_calc_formula(record['formula'])
    return {'formula':expr,'context':ctx,'transport_license':'STRUCTURAL_ONLY'}

class Cipher:
    """Unified, deterministic G1 namespace/identity N-R-H registry; no admissions."""
    def __init__(self):self.nodes={};self.relationships={};self.higher={}
    def stage(self,record):
        _check(record);key=record['record_id'];need(key not in self.nodes or self.nodes[key]==record,'RECORD_ID_COLLISION')
        self.nodes[key]=deepcopy(record)
        r={'from':key,'to':record['source_id'],'relation':'SOURCE_PIN','source_sha256':record['source_sha256']}
        self.relationships[sha(r)]=r
        for name,h in record['h_definitions'].items():
            row={'owner':key,'name':name,'formula':h['formula'],'asserted':False}
            self.higher[sha(row)]=row
            rel={'from':key,'to':'higher:'+sha(row),'relation':'DEFINES_UNASSERTED_H'}
            self.relationships[sha(rel)]=rel
        return key
    def snapshot(self):
        return {'schema':VERSION,'nodes':[self.nodes[k] for k in sorted(self.nodes)],
                'relationships':[self.relationships[k] for k in sorted(self.relationships)],
                'higher':[self.higher[k] for k in sorted(self.higher)],'graduated':False}
