"""E07 independent transport checker: replay sorted equational proof from scratch,
then replay E06 polynomial certificates for law discharge and target theorem.
Does not invoke the E07 searcher, producer, or symbolic polynomial expansion.
"""
from __future__ import annotations
from copy import deepcopy
import hashlib,json,re
from .e06_replay import replay as e06_replay

CERT='MATH_ENGINE_E07_CERTIFICATE_V1'
class E07ReplayError(ValueError):pass

def check(p,why):
    if not p:raise E07ReplayError(why)
def sha(o):return hashlib.sha256(json.dumps(o,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()).hexdigest()
def ident(x):return type(x) is str and re.fullmatch('[A-Za-z][A-Za-z0-9_]{0,23}',x) is not None

def replay(cert):
    check(type(cert) is dict and set(cert)=={'schema','task','task_sha256','result','proof'} and cert['schema']==CERT,'E07_CHECK_CERT_FIELDS')
    task=cert['task'];check(type(task) is dict and sha(task)==cert['task_sha256'],'E07_CHECK_TASK_PIN')
    check(set(task)=={'kind','theory','goal','target','max_steps','max_states'} and task['kind']=='transport_equation','E07_CHECK_TASK_SHAPE')
    check(type(task['max_steps']) is int and 0<=task['max_steps']<=8 and type(task['max_states']) is int and 1<=task['max_states']<=1200,'E07_CHECK_BUDGET')
    theory=task['theory'];check(type(theory) is dict and set(theory)=={'sorts','variables','operations','laws'},'E07_CHECK_THEORY_FIELDS')
    sorts=theory['sorts'];vars=theory['variables'];ops=theory['operations'];laws=theory['laws']
    check(type(sorts) is list and 1<=len(sorts)<=3 and len(set(sorts))==len(sorts) and all(ident(x) for x in sorts),'E07_CHECK_SORTS')
    check(type(vars) is dict and 1<=len(vars)<=3 and all(ident(k) and v in sorts for k,v in vars.items()),'E07_CHECK_VARIABLES')
    check(type(ops) is list and 1<=len(ops)<=10 and type(laws) is list and len(laws)<=9,'E07_CHECK_SIG_BUDGET')
    opmap={}
    for op in ops:
        check(type(op) is dict and set(op)=={'symbol','inputs','output'} and ident(op['symbol']) and op['symbol'] not in opmap,'E07_CHECK_OP')
        check(type(op['inputs']) is list and len(op['inputs'])<=3 and all(z in sorts for z in op['inputs']) and op['output'] in sorts,'E07_CHECK_OP_SORT');opmap[op['symbol']]=op
    def term_sort(t,depth=0):
        check(type(t) is list and len(t) in (2,3) and depth<=9,'E07_CHECK_TERM_SHAPE')
        if t[0]=='v':
            check(len(t)==2 and type(t[1]) is str and t[1] in vars,'E07_CHECK_VAR');return vars[t[1]]
        check(t[0]=='f' and len(t)==3 and type(t[2]) is list and t[1] in opmap,'E07_CHECK_SYMBOL')
        sig=opmap[t[1]]
        check(len(t[2])==len(sig['inputs']),'E07_CHECK_ARITY')
        for sub,s in zip(t[2],sig['inputs']):check(term_sort(sub,depth+1)==s,'E07_CHECK_SORT_MISMATCH')
        return sig['output']
    def nodes(t):return 1 if t[0]=='v' else 1+sum(nodes(z) for z in t[2])
    lawmap={}
    for law in laws:
        check(type(law) is dict and set(law)=={'name','left','right'} and ident(law['name']) and law['name'] not in lawmap,'E07_CHECK_LAW')
        check(term_sort(law['left'])==term_sort(law['right']) and max(nodes(law['left']),nodes(law['right']))<=20,'E07_CHECK_LAW_SORT');lawmap[law['name']]=law
    goal=task['goal'];check(type(goal) is dict and set(goal)=={'left','right'} and term_sort(goal['left'])==term_sort(goal['right']),'E07_CHECK_GOAL')
    check(nodes(goal['left'])<=26 and nodes(goal['right'])<=26,'E07_CHECK_GOAL_BUDGET')
    target=task['target'];check(type(target) is dict and 'kind' in target,'E07_CHECK_TARGET')
    if target['kind']=='SIGNATURE_RENAME':
        check(set(target)=={'kind','sort_map','operator_map'} and type(target['sort_map']) is dict and type(target['operator_map']) is dict,'E07_CHECK_RENAME_FIELDS')
        check(set(target['sort_map'])==set(sorts) and len(set(target['sort_map'].values()))==len(sorts) and all(ident(x) for x in target['sort_map'].values()),'E07_CHECK_RENAME_SORTS')
        check(set(target['operator_map'])==set(opmap) and len(set(target['operator_map'].values()))==len(opmap) and all(ident(x) for x in target['operator_map'].values()),'E07_CHECK_RENAME_SYMBOLS')
        expected='CONDITIONAL_EQUATIONAL_TRANSPORT'
    elif target['kind']=='Q_POLYNOMIAL':
        check(set(target)=={'kind','sort_map','operators'} and target['sort_map']=={s:'Q' for s in sorts},'E07_CHECK_Q_SORT_MAP')
        check(type(target['operators']) is dict and set(target['operators'])==set(opmap),'E07_CHECK_Q_OP_MAP')
        def validate_interp(x,arity,depth=0):
            check(type(x) is list and len(x)>=2 and depth<=12,'E07_CHECK_INTERP')
            if x[0]=='var':check(len(x)==2 and x[1] in ['arg'+str(i) for i in range(arity)],'E07_CHECK_INTERP_ARG')
            elif x[0]=='const':
                from .e06_replay import q
                check(len(x)==2,'E07_CHECK_INTERP_CONST');q(x[1])
            elif x[0] in ('add','sub','mul'):
                check(len(x)==3,'E07_CHECK_INTERP_BINARY');validate_interp(x[1],arity,depth+1);validate_interp(x[2],arity,depth+1)
            elif x[0]=='pow':
                check(len(x)==3 and type(x[2]) is int and 0<=x[2]<=4,'E07_CHECK_INTERP_POWER');validate_interp(x[1],arity,depth+1)
            else:raise E07ReplayError('E07_CHECK_INTERP_OPCODE')
        for op in opmap:validate_interp(target['operators'][op],len(opmap[op]['inputs']))
        expected='CERTIFIED_Q_TRANSPORT_THEOREM'
    else:raise E07ReplayError('E07_CHECK_UNKNOWN_TARGET')
    check(cert['result']=={'status':expected},'E07_CHECK_RESULT_STATUS')
    proof=cert['proof'];check(type(proof) is dict,'E07_CHECK_PROOF')
    required={'source_rewrites','used_source_hypotheses'}
    if expected=='CERTIFIED_Q_TRANSPORT_THEOREM':required|={'discharged_laws','target_goal_certificate'}
    else:required.add('transported_goal')
    check(set(proof)==required,'E07_CHECK_PROOF_FIELDS')
    steps=proof['source_rewrites'];check(type(steps) is list and len(steps)<=task['max_steps'],'E07_CHECK_PROOF_LENGTH')
    current=deepcopy(goal['left']);used=set()
    for step in steps:
        check(type(step) is dict and set(step)=={'law','direction','path','substitution','before_sha256','after_sha256'},'E07_CHECK_STEP_FIELDS')
        name=step['law'];check(type(name) is str and name in lawmap and step['direction'] in ('lr','rl'),'E07_CHECK_UNKNOWN_LAW')
        check(sha(current)==step['before_sha256'],'E07_CHECK_STEP_SOURCE_PIN')
        law=lawmap[name];pat=law['left'] if step['direction']=='lr' else law['right'];dst=law['right'] if step['direction']=='lr' else law['left']
        path=step['path'];check(type(path) is list and len(path)<=9 and all(type(i) is int and i>=0 for i in path),'E07_CHECK_PATH_SCHEMA')
        parent=deepcopy(current);loc=parent
        for index in path:
            check(loc[0]=='f' and index<len(loc[2]),'E07_CHECK_BAD_PATH');loc=loc[2][index]
        check(term_sort(pat)==term_sort(loc),'E07_CHECK_ILLEGAL_MATCH_SORT')
        substitution={}
        def infer(pattern,node):
            if pattern[0]=='v':
                label=pattern[1]
                check(term_sort(node)==vars[label],'E07_CHECK_METAVARIABLE_SORT')
                if label in substitution:check(substitution[label]==node,'E07_CHECK_REPEAT_VAR')
                else:substitution[label]=deepcopy(node)
            else:
                check(node[0]=='f' and node[1]==pattern[1] and len(node[2])==len(pattern[2]),'E07_CHECK_RULE_NOT_MATCHING')
                for a,b in zip(pattern[2],node[2]):infer(a,b)
        infer(pat,loc)
        check(step['substitution']==substitution,'E07_CHECK_SUBSTITUTION_FORGED')
        def instantiate(t):
            if t[0]=='v':check(t[1] in substitution,'E07_CHECK_UNBOUND_AXIOM_VARIABLE');return deepcopy(substitution[t[1]])
            return ['f',t[1],[instantiate(x) for x in t[2]]]
        repl=instantiate(dst)
        check(term_sort(repl)==term_sort(loc),'E07_CHECK_REPLACEMENT_SORT')
        if path:
            edit=parent
            for index in path[:-1]:edit=edit[2][index]
            edit[2][path[-1]]=repl
            current=parent
        else:current=repl
        check(nodes(current)<=26 and sha(current)==step['after_sha256'],'E07_CHECK_STEP_OUTCOME')
        used.add(name)
    check(current==goal['right'],'E07_CHECK_GOAL_NOT_DERIVED')
    check(proof['used_source_hypotheses']==sorted(used),'E07_CHECK_UNDISCLOSED_HYPOTHESIS')
    if expected=='CONDITIONAL_EQUATIONAL_TRANSPORT':
        def rename(t):return ['v',t[1]] if t[0]=='v' else ['f',target['operator_map'][t[1]],[rename(z) for z in t[2]]]
        check(proof['transported_goal']=={'left':rename(goal['left']),'right':rename(goal['right'])},'E07_CHECK_FORGED_TRANSPORT_GOAL')
    if expected=='CERTIFIED_Q_TRANSPORT_THEOREM':
        def compile_term(t):
            if t[0]=='v':return ['var','v'+str(list(vars).index(t[1]))]
            args=[compile_term(z) for z in t[2]]
            def instantiate(x):
                if x[0]=='var':return deepcopy(args[int(x[1][3:])])
                if x[0]=='const':return deepcopy(x)
                if x[0]=='pow':return ['pow',instantiate(x[1]),x[2]]
                return [x[0],instantiate(x[1]),instantiate(x[2])]
            return instantiate(target['operators'][t[1]])
        def certify_pair(c,left,right):
            check(type(c) is dict and c.get('schema')=='MATH_ENGINE_E06_CERTIFICATE_V1','E07_CHECK_MISSING_MATH_CERT')
            qt=c['task'];check(type(qt) is dict and qt.get('kind')=='discover_polynomial_normal_form','E07_CHECK_MATH_TASK')
            check(qt['variables']==['v'+str(i) for i in range(len(vars))],'E07_CHECK_MATH_VARIABLE_TRANSPORT')
            check(qt['expression']==['sub',compile_term(left),compile_term(right)],'E07_CHECK_MATH_MEANING_MISMATCH')
            check(qt['degree_bound']==4 and qt['max_rounds']==40,'E07_CHECK_MATH_PROOF_SCOPE')
            check(c.get('result',{}).get('status')=='CERTIFIED_FORMAL_POLYNOMIAL_IDENTITY' and c['result']['normal_form']==[],'E07_CHECK_NONZERO_POLYNOMIAL')
            receipt=e06_replay(c)
            check(receipt['disposition']=='EXACT_E06_CERTIFICATE_VERIFIED','E07_CHECK_MATH_REPLAY_FAILED')
        check(type(proof['discharged_laws']) is dict and set(proof['discharged_laws'])==used,'E07_CHECK_TARGET_ASSUMPTIONS_MISSING')
        for name in used:certify_pair(proof['discharged_laws'][name],lawmap[name]['left'],lawmap[name]['right'])
        certify_pair(proof['target_goal_certificate'],goal['left'],goal['right'])
    return {'schema':'MATH_ENGINE_E07_REPLAY_V1','disposition':'E07_TRANSPORT_REPLAY_VERIFIED',
        'status':expected,'source_hypotheses':sorted(used), 'target_axioms_discharged':len(used) if expected=='CERTIFIED_Q_TRANSPORT_THEOREM' else 0,
        'independent_e06_certificates':len(used)+1 if expected=='CERTIFIED_Q_TRANSPORT_THEOREM' else 0,'new_axioms':0}
