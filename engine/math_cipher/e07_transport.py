"""E07: typed equational theories, fair bounded rewrite discovery, certified morphism transport.

Each source law is a *hypothesis*, never an engine axiom. For exact-Q target
interpretations, every referenced law is independently discharged by E06
formal-polynomial certificates. Other target renamings remain CONDITIONAL.
"""
from __future__ import annotations
from collections import deque
from copy import deepcopy
import hashlib,json,re
from .e06_discovery import run as e06_run, TASK as E06_TASK

TASK='MATH_ENGINE_E07_REQUEST_V1'; CERT='MATH_ENGINE_E07_CERTIFICATE_V1'; RESULT='MATH_ENGINE_E07_RESULT_V1'
class E07Error(ValueError):pass
class E07Limit(E07Error):pass

def need(cond,reason):
    if not cond:raise E07Error(reason)
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False,ensure_ascii=False)
def digest(v):return hashlib.sha256(canon(v).encode()).hexdigest()
def ident(s):return type(s) is str and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]{0,23}',s) is not None

def signature(task):
    need(type(task) is dict and set(task)=={'kind','theory','goal','target','max_steps','max_states'},'E07_TASK_FIELDS')
    need(task['kind']=='transport_equation','E07_KIND')
    need(type(task['max_steps']) is int and 0<=task['max_steps']<=8 and type(task['max_states']) is int and 1<=task['max_states']<=1200,'E07_SEARCH_LIMITS')
    th=task['theory'];need(type(th) is dict and set(th)=={'sorts','variables','operations','laws'},'E07_THEORY_FIELDS')
    ss=th['sorts'];var=th['variables'];ops=th['operations'];laws=th['laws']
    need(type(ss) is list and 1<=len(ss)<=3 and all(ident(x) for x in ss) and len(ss)==len(set(ss)),'E07_SORTS')
    need(type(var) is dict and 1<=len(var)<=3 and all(ident(k) and v in ss for k,v in var.items()),'E07_VARS')
    need(type(ops) is list and 1<=len(ops)<=10 and type(laws) is list and len(laws)<=9,'E07_OPERATIONS_LAWS')
    opmap={}
    for x in ops:
        need(type(x) is dict and set(x)=={'symbol','inputs','output'} and ident(x['symbol']) and x['symbol'] not in opmap,'E07_OP_SCHEMA')
        need(type(x['inputs']) is list and len(x['inputs'])<=3 and all(s in ss for s in x['inputs']) and x['output'] in ss,'E07_OP_SORTS')
        opmap[x['symbol']]=x
    def typ(t,depth=0):
        need(depth<=9 and type(t) is list and len(t) in (2,3),'E07_TERM_TREE')
        if t[0]=='v':
            need(len(t)==2 and type(t[1]) is str and t[1] in var,'E07_UNKNOWN_VAR');return var[t[1]]
        need(t[0]=='f' and len(t)==3 and t[1] in opmap and type(t[2]) is list,'E07_UNKNOWN_FUNCTION')
        sig=opmap[t[1]];need(len(t[2])==len(sig['inputs']),'E07_ARITY')
        need(all(typ(x,depth+1)==sort for x,sort in zip(t[2],sig['inputs'])),'E07_SORT_MISMATCH')
        return sig['output']
    def nodes(t):return 1 if t[0]=='v' else 1+sum(nodes(x) for x in t[2])
    lawmap={}
    for law in laws:
        need(type(law) is dict and set(law)=={'name','left','right'} and ident(law['name']) and law['name'] not in lawmap,'E07_LAW_SCHEMA')
        need(typ(law['left'])==typ(law['right']) and max(nodes(law['left']),nodes(law['right']))<=20,'E07_LAW_ILL_TYPED')
        lawmap[law['name']]=law
    goal=task['goal'];need(type(goal) is dict and set(goal)=={'left','right'},'E07_GOAL_FIELDS')
    need(typ(goal['left'])==typ(goal['right']) and nodes(goal['left'])<=26 and nodes(goal['right'])<=26,'E07_GOAL_ILL_TYPED')
    target=task['target'];need(type(target) is dict and 'kind' in target,'E07_TARGET_FIELDS')
    if target['kind']=='Q_POLYNOMIAL':
        need(set(target)=={'kind','sort_map','operators'},'E07_Q_TARGET_FIELDS')
        need(type(target['sort_map']) is dict and target['sort_map']=={k:'Q' for k in ss},'E07_Q_SORT_TRANSPORT')
        need(type(target['operators']) is dict and set(target['operators'])==set(opmap),'E07_Q_OPERATION_MAPPING')
        def validate_poly(e,arity,depth=0):
            need(type(e) is list and len(e)>=2 and depth<=12,'E07_Q_EXPR_BUDGET')
            if e[0]=='var':need(len(e)==2 and type(e[1]) is str and e[1] in ['arg'+str(i) for i in range(arity)],'E07_Q_PLACEHOLDER')
            elif e[0]=='const':
                from .e06_discovery import rational
                need(len(e)==2,'E07_Q_CONST');rational(e[1])
            elif e[0] in ('add','sub','mul'):
                need(len(e)==3,'E07_Q_BINARY');validate_poly(e[1],arity,depth+1);validate_poly(e[2],arity,depth+1)
            elif e[0]=='pow':
                need(len(e)==3 and type(e[2]) is int and 0<=e[2]<=4,'E07_Q_POWER');validate_poly(e[1],arity,depth+1)
            else:raise E07Error('E07_Q_OPCODE')
        for n,sig in opmap.items():validate_poly(target['operators'][n],len(sig['inputs']))
    elif target['kind']=='SIGNATURE_RENAME':
        need(set(target)=={'kind','sort_map','operator_map'},'E07_RENAME_TARGET_FIELDS')
        need(type(target['sort_map']) is dict and set(target['sort_map'])==set(ss) and all(ident(v) for v in target['sort_map'].values()) and len(set(target['sort_map'].values()))==len(ss),'E07_RENAME_SORT_BIJECTION')
        need(type(target['operator_map']) is dict and set(target['operator_map'])==set(opmap) and all(ident(v) for v in target['operator_map'].values()) and len(set(target['operator_map'].values()))==len(opmap),'E07_RENAME_OP_BIJECTION')
    else:raise E07Error('E07_UNKNOWN_TARGET')
    return opmap,lawmap,typ,nodes

def at(t,path):
    v=t
    for i in path:
        need(v[0]=='f' and type(i) is int and 0<=i<len(v[2]),'E07_PATH');v=v[2][i]
    return v

def replace(t,path,val):
    if not path:return deepcopy(val)
    out=deepcopy(t);p=out
    for i in path[:-1]:p=p[2][i]
    p[2][path[-1]]=deepcopy(val);return out

def subterms(t,path=()):
    yield list(path),t
    if t[0]=='f':
        for i,x in enumerate(t[2]):yield from subterms(x,path+(i,))

def match(pattern,actual,vars,bind):
    if pattern[0]=='v':
        name=pattern[1]
        if name not in bind:bind[name]=deepcopy(actual);return True
        return bind[name]==actual
    if actual[0]!='f' or pattern[1]!=actual[1] or len(pattern[2])!=len(actual[2]):return False
    return all(match(p,a,vars,bind) for p,a in zip(pattern[2],actual[2]))

def instantiate(pattern,subst):
    if pattern[0]=='v':return deepcopy(subst[pattern[1]])
    return ['f',pattern[1],[instantiate(x,subst) for x in pattern[2]]]

def step_candidates(t,laws,typ,nodes):
    for path,sub in subterms(t):
        for name,law in laws.items():
            for direction,pattern,other in [('lr',law['left'],law['right']),('rl',law['right'],law['left'])]:
                bind={}
                if typ(pattern)!=typ(sub) or not match(pattern,sub,None,bind):continue
                # No unbound variables may appear on replacement side.
                if any(x[1] not in bind for _,x in subterms(other) if x[0]=='v'):continue
                next_term=replace(t,path,instantiate(other,bind))
                if nodes(next_term)>26:continue
                try:typ(next_term)
                except E07Error:continue
                if next_term==t:continue
                yield next_term,{'law':name,'direction':direction,'path':path,'substitution':bind,
                                 'before_sha256':digest(t),'after_sha256':digest(next_term)}

def search(task,laws,typ,nodes):
    left=task['goal']['left'];right=task['goal']['right']
    if left==right:return []
    frontier=deque([(left,[])]);seen={canon(left)}
    while frontier:
        term,trace=frontier.popleft()
        if len(trace)>=task['max_steps']:continue
        for nxt,step in step_candidates(term,laws,typ,nodes):
            key=canon(nxt)
            if key in seen:continue
            ntrace=trace+[step]
            if nxt==right:return ntrace
            if len(seen)>=task['max_states']:raise E07Limit('E07_BOUNDED_SEARCH_EXHAUSTED')
            seen.add(key);frontier.append((nxt,ntrace))
    raise E07Limit('E07_NO_PROOF_WITHIN_DECLARED_BOUNDS')

def target_expr(term,task,opmap):
    variables=list(task['theory']['variables'])
    def poly_sub(e,args):
        if e[0]=='var':return deepcopy(args[int(e[1][3:])])
        if e[0]=='const':return deepcopy(e)
        if e[0]=='pow':return ['pow',poly_sub(e[1],args),e[2]]
        return [e[0],poly_sub(e[1],args),poly_sub(e[2],args)]
    if term[0]=='v':return ['var','v'+str(variables.index(term[1]))]
    args=[target_expr(x,task,opmap) for x in term[2]]
    return poly_sub(task['target']['operators'][term[1]],args)

def prove_q_pair(left,right,task,ops):
    names=['v'+str(i) for i in range(len(task['theory']['variables']))]
    qtask={'kind':'discover_polynomial_normal_form','variables':names,
           'expression':['sub',target_expr(left,task,ops),target_expr(right,task,ops)],
           'degree_bound':4,'max_rounds':40}
    outcome=e06_run({'schema':E06_TASK,'action':'submit','task':qtask},learn=False)
    need(outcome['disposition']=='CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY' and outcome['result']['normal_form']==[],
         'E07_UNDISCHARGED_Q_LAW_OR_GOAL')
    return outcome['certificate']

def operate(req):
    need(type(req) is dict and req.get('schema')==TASK and req.get('action')=='submit' and set(req)=={'schema','action','task'},'E07_REQUEST_FIELDS')
    task=deepcopy(req['task']);ops,laws,typ,nodes=signature(task)
    try:trace=search(task,laws,typ,nodes)
    except E07Limit as e:
        return {'schema':RESULT,'disposition':'RESOURCE_INCOMPLETE','reason':str(e),'no_mathematical_conclusion':True}
    used=sorted(set(x['law'] for x in trace))
    proof={'source_rewrites':trace,'used_source_hypotheses':used}
    if task['target']['kind']=='Q_POLYNOMIAL':
        try:
            proof['discharged_laws']={n:prove_q_pair(laws[n]['left'],laws[n]['right'],task,ops) for n in used}
            proof['target_goal_certificate']=prove_q_pair(task['goal']['left'],task['goal']['right'],task,ops)
        except (E07Error,ValueError) as e:
            return {'schema':RESULT,'disposition':'UNRESOLVED_TARGET_INTERPRETATION','reason':str(e),'no_mathematical_conclusion':True}
        status='CERTIFIED_Q_TRANSPORT_THEOREM'
    else:
        def map_term(term):
            return ['v',term[1]] if term[0]=='v' else ['f',task['target']['operator_map'][term[1]],[map_term(x) for x in term[2]]]
        proof['transported_goal']={'left':map_term(task['goal']['left']),'right':map_term(task['goal']['right'])}
        status='CONDITIONAL_EQUATIONAL_TRANSPORT'
    cert={'schema':CERT,'task':task,'task_sha256':digest(task),'result':{'status':status},'proof':proof}
    from .e07_replay import replay
    checked=replay(cert)
    return {'schema':RESULT,'disposition':status,'certificate':cert,'replay':checked,'source_hypotheses':used,'axioms_added':0}
