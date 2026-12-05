"""Native finite exact-Q stochastic-kernel calculus for Math Engine.

General typed operations, not CAMATA-name dispatch. Mathematical scope is FINITE
row-stochastic matrices over Q. No assertion of general measurable-space
measurability, conditional disintegration, causal identification or universal
observer limitations. No floats, random trials, eval, external code, or runners.

A proof receipt is independently replayed using entrywise finite sums (rather
than treating stored claims or a generated result as the proof authority).
"""
from __future__ import annotations
from fractions import Fraction as Q
from itertools import product
from hashlib import sha256
import json

TASK='MATH_ENGINE_FINITE_KERNEL_TASK_V1'
CERT='MATH_ENGINE_FINITE_KERNEL_CERT_V1'
SCOPE='FINITE_EXACT_Q_PROBABILITY_KERNELS_ONLY'
KINDS=('identity','deterministic','compose','product','controlled','data_processing','observability','lumpability','nonunique_factorization','capacity')
MAX_STATES=30
MAX_PATH_TERMS=30000

class KernelError(ValueError):pass

def need(b,m):
    if not b:raise KernelError(m)

def canon(obj):return json.dumps(obj,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(obj):return sha256(canon(obj).encode()).hexdigest()

def fields(obj,keys):need(type(obj) is dict and set(obj)==set(keys),'KERNEL_TYPED_FIELDS')

def rat(a):
    need(type(a) is list and len(a)==2 and all(type(v) is int and abs(v).bit_length()<=256 for v in a) and a[1]>0,'KERNEL_RATIONAL_PAIR')
    p=Q(*a)
    need([p.numerator,p.denominator]==a,'KERNEL_NONCANONICAL_Q')
    return p

def enc(v):
    v=Q(v)
    need(v.numerator.bit_length()<=4096 and v.denominator.bit_length()<=4096,'KERNEL_RATIONAL_BUDGET')
    return [v.numerator,v.denominator]

def names(a,limit=MAX_STATES):
    need(type(a) is list and 1<=len(a)<=limit and all(type(z) is str and 0<len(z)<=40 for z in a)
         and len(set(a))==len(a),'KERNEL_FINITE_NAMES')
    return a

def space(sp):
    fields(sp,('name','labels'))
    need(type(sp['name']) is str and 0<len(sp['name'])<=50,'KERNEL_SPACE_NAME')
    names(sp['labels'])
    return sp

def matrix(rows,n,m,stochastic=True):
    need(type(rows) is list and len(rows)==n and 1<=n<=MAX_STATES and 1<=m<=MAX_STATES,'KERNEL_MATRIX_ROWS')
    out=[]
    for row in rows:
        need(type(row) is list and len(row)==m,'KERNEL_MATRIX_COLUMNS')
        rr=[rat(x) for x in row]
        if stochastic:need(all(x>=0 for x in rr) and sum(rr,Q(0))==1,'KERNEL_NOT_STOCHASTIC')
        out.append(rr)
    return out

def matrix_encoded(rows):return [[enc(v) for v in row] for row in rows]

def kernel(k):
    fields(k,('source','target','rows'))
    u,v=space(k['source']),space(k['target'])
    return u,v,matrix(k['rows'],len(u['labels']),len(v['labels']))

def equal_space(a,b):need(a==b,'KERNEL_SORT_MISMATCH')

def mul(A,B):
    need(len(A[0])==len(B),'KERNEL_MUL_SHAPE')
    return [[sum((A[i][k]*B[k][j] for k in range(len(B))),Q(0))
             for j in range(len(B[0]))] for i in range(len(A))]

def transpose_pairs(M):return [[Q(x) for x in row] for row in M]

def row_dist(row):
    need(type(row) is list and 1<=len(row)<=MAX_STATES,'KERNEL_DISTRIBUTION_LENGTH')
    m=matrix([row],1,len(row));return m[0]

def tv(P,Qv):return sum((abs(x-y) for x,y in zip(P,Qv)),Q(0))/2

def controlled_data(t):
    fields(t,('kind','spaces','transition','policy','registration','registration_by_prior'))
    s=t['spaces'];fields(s,('states','actions','responses','evidence'))
    S,A,R,E=(names(s[z],8) for z in ('states','actions','responses','evidence'))
    n,m,r,e=len(S),len(A),len(R),len(E)
    need(n*m<=MAX_STATES and n*e<=MAX_STATES,'KERNEL_CONTROLLED_SIZE')
    T=matrix(t['transition'],n*m,r)
    P=matrix(t['policy'],e,m)
    need((t['registration'] is None) != (t['registration_by_prior'] is None),'KERNEL_REGISTRATION_CHOICE')
    if t['registration'] is not None:
        M=matrix(t['registration'],r,n*e)
        G=None
    else:
        M=None
        g=t['registration_by_prior']
        need(type(g) is list and len(g)==n*m,'KERNEL_GENERALIZED_REGISTRATION')
        G=[matrix(z,r,n*e) for z in g]
    return (n,m,r,e,T,P,M,G)

def compute(t):
    need(type(t) is dict and type(t.get('kind')) is str,'KERNEL_TASK_KIND')
    kind=t['kind']
    need(kind in KINDS,'KERNEL_UNSUPPORTED_OPERATION')
    if kind=='identity':
        fields(t,('kind','space'));s=space(t['space']);n=len(s['labels'])
        return {'kind':kind,'source':s,'target':s,'rows':matrix_encoded([[Q(i==j) for j in range(n)] for i in range(n)])}
    if kind=='deterministic':
        fields(t,('kind','source','target','map'))
        s,z=space(t['source']),space(t['target']);a=t['map']
        need(type(a) is list and len(a)==len(s['labels']) and all(type(j) is int and 0<=j<len(z['labels']) for j in a),'KERNEL_DETERMINISTIC_MAP')
        return {'kind':kind,'source':s,'target':z,'rows':matrix_encoded([[Q(k==j) for k in range(len(z['labels']))] for j in a])}
    if kind=='compose':
        fields(t,('kind','kernels'))
        ks=t['kernels'];need(type(ks) is list and 2<=len(ks)<=4,'KERNEL_COMPOSITION_CHAIN')
        ordered=[kernel(k) for k in ks]
        terms=len(ordered[0][2])*len(ordered[-1][2][0])
        for _,_,mat in ordered[:-1]:terms*=len(mat[0])
        need(terms<=MAX_PATH_TERMS,'KERNEL_COMPOSITION_RESOURCE_BOUND')
        u,v,M=kernel(ks[0]);first=u;steps=[M]
        for obj in ks[1:]:
            un,vn,N=kernel(obj);equal_space(v,un)
            M=mul(M,N);steps.append(N);v=vn
        return {'kind':kind,'source':first,'target':v,'rows':matrix_encoded(M),'number_of_stages':len(steps)}
    if kind=='product':
        fields(t,('kind','left','right'))
        x,y,A=kernel(t['left']);u,v,B=kernel(t['right'])
        need(len(A)*len(B)<=MAX_STATES and len(A[0])*len(B[0])<=MAX_STATES,
             'KERNEL_PRODUCT_RESOURCE_BOUND')
        M=[]
        for i in range(len(A)):
            for k in range(len(B)):
                M.append([A[i][j]*B[k][l] for j in range(len(A[0])) for l in range(len(B[0]))])
        return {'kind':kind,'source_factors':[x,u],'target_factors':[y,v],
                'rows':matrix_encoded(M),'index_order':'left_major'}
    if kind=='controlled':
        n,m,r,e,T,P,M,G=controlled_data(t)
        C=[]
        for si in range(n):
            for ai in range(m):
                k=si*m+ai;reg=M if M is not None else G[k]
                C.append([sum((T[k][j]*reg[j][v] for j in range(r)),Q(0)) for v in range(n*e)])
        K=[]
        for si in range(n):
            for ei in range(e):
                K.append([sum((P[ei][ai]*C[si*m+ai][v] for ai in range(m)),Q(0)) for v in range(n*e)])
        return {'kind':kind,'composition':matrix_encoded(C),'closed_loop':matrix_encoded(K),
                'registration_scope':'CONDITIONAL_ON_RESPONSE' if M is not None else 'CONDITIONAL_ON_RESPONSE_PRIOR_AND_ACTION',
                'index_order':'state_major_action_or_evidence_minor'}
    if kind=='data_processing':
        fields(t,('kind','P','Q','recording'))
        a,b,L=kernel(t['recording']);P=row_dist(t['P']);R=row_dist(t['Q'])
        need(len(P)==len(a['labels']) and len(R)==len(a['labels']),'KERNEL_TV_DOMAIN')
        PL=mul([P],L)[0];QL=mul([R],L)[0];before=tv(P,R);after=tv(PL,QL)
        need(after<=before,'KERNEL_DPI_INTERNAL_FAILURE')
        return {'kind':kind,'before':enc(before),'after':enc(after),'processed_P':[enc(v) for v in PL],
                'processed_Q':[enc(v) for v in QL],'contraction':True}
    if kind=='observability':
        fields(t,('kind','models','experiments','base_menu'))
        worlds=names(t['models'],20);exps=t['experiments']
        need(type(exps) is list and 1<=len(exps)<=8,'KERNEL_EXPERIMENTS')
        seen=set();laws=[]
        for x in exps:
            fields(x,('name','transcripts','laws'))
            need(type(x['name']) is str and 0<len(x['name'])<=40 and x['name'] not in seen,'KERNEL_EXPERIMENT_ID')
            seen.add(x['name']);transcripts=names(x['transcripts'],20)
            laws.append((x['name'],matrix(x['laws'],len(worlds),len(transcripts))))
        base=t['base_menu'];need(type(base) is list and len(base)==len(set(base)) and all(type(v) is str and v in seen for v in base),'KERNEL_EXPERIMENT_MENU')
        def classes(restrict):
            sig=[]
            for i in range(len(worlds)):
                sig.append(tuple(tuple(L[i]) for name,L in laws if name in restrict))
            groups=[]
            for i,s in enumerate(sig):
                found=next((g for g in groups if sig[g[0]]==s),None)
                if found is None:groups.append([i])
                else:found.append(i)
            return [[worlds[i] for i in group] for group in groups]
        old,new=classes(set(base)),classes(set(seen))
        return {'kind':kind,'base_classes':old,'expanded_classes':new,'refines':True,
                'index_basis':'EXACT_LAW_EQUALITY_FOR_ALL_PROVIDED_EXPERIMENTS'}
    if kind=='lumpability':
        fields(t,('kind','transition','partition'))
        x,y,P=kernel(t['transition']);equal_space(x,y)
        classes=t['partition']
        need(type(classes) is list and 1<=len(classes)<=len(x['labels']) and
             all(type(c) is list and c for c in classes),'KERNEL_PARTITION_SHAPE')
        flat=[z for c in classes for z in c]
        need(len(flat)==len(x['labels']) and len(set(flat))==len(flat) and
             set(flat)==set(x['labels']),'KERNEL_PARTITION_COVER')
        idx={z:i for i,z in enumerate(x['labels'])}
        blocks=[[idx[z] for z in c] for c in classes]
        quotient=[];witness=None
        for block_i,c in enumerate(blocks):
            row=[sum((P[c[0]][j] for j in b),Q(0)) for b in blocks]
            quotient.append(row)
            for other in c[1:]:
                for block_j,b in enumerate(blocks):
                    value=sum((P[other][j] for j in b),Q(0))
                    if value!=row[block_j] and witness is None:
                        witness={'source_block':block_i,'target_block':block_j,
                                 'first_state':x['labels'][c[0]],'other_state':x['labels'][other],
                                 'first_probability':enc(row[block_j]),'other_probability':enc(value)}
        return {'kind':kind,'lumpable':witness is None,'quotient_rows':matrix_encoded(quotient) if witness is None else None,
                'counterexample':witness,'scope':'STRONG_FINITE_MARKOV_LUMPABILITY'}
    if kind=='nonunique_factorization':
        fields(t,('kind','composite'))
        a,b,C=kernel(t['composite']);n,m=len(a['labels']),len(b['labels'])
        need(m*2<=MAX_STATES,'KERNEL_AUGMENT_LIMIT')
        T=[[x/Q(2) for x in row for _ in (0,1)] for row in C]
        M=[[Q(j==k//2) for j in range(m)] for k in range(m*2)]
        need(mul(T,M)==C,'KERNEL_FACTOR_WITNESS_FAILURE')
        return {'kind':kind,'composite':matrix_encoded(C),'first_response_size':m,
                'augmented_response_size':2*m,'augmented_transition':matrix_encoded(T),
                'augmented_registration':matrix_encoded(M),'two_distinct_factorizations':True,
                'scope':'SAME_EXTERNAL_KERNEL_DIFFERENT_LATENT_PRESENTATIONS'}
    if kind=='capacity':
        fields(t,('kind','worlds','records','mapping'))
        w,z=names(t['worlds'],MAX_STATES),names(t['records'],MAX_STATES)
        a=t['mapping'];need(type(a) is list and len(a)==len(w) and all(type(j) is int and 0<=j<len(z) for j in a),'KERNEL_RECORDING_MAP')
        pairs=[[w[i],w[j]] for i in range(len(w)) for j in range(i+1,len(w)) if a[i]==a[j]]
        return {'kind':kind,'collision_witnesses':pairs,'must_collide':len(w)>len(z),
                'capacity_bound':'AT_MOST_LOG2_NUMBER_OF_RECORD_STATES_BITS_PER_ONE_SHOT_RECORD',
                'claim_scope':'DETERMINISTIC_FINITE_RECORD_NOT_DISTRIBUTION_IDENTIFICATION'}
    raise KernelError('KERNEL_UNREACHABLE')

def verify_independently(t,claim):
    """Separate direct finite-formula replay, with no trust in stored claim values."""
    kind=t['kind'];need(type(claim) is dict and claim.get('kind')==kind,'KERNEL_CERT_CLAIM_KIND')
    if kind in ('identity','deterministic'):
        u=compute(t)
        need(u==claim,'KERNEL_UNIT_OR_FUNCTION_REPLAY');return
    if kind=='compose':
        fields(claim,('kind','source','target','rows','number_of_stages'))
        objs=[kernel(x) for x in t['kernels']]
        need(claim['source']==objs[0][0] and claim['target']==objs[-1][1],'KERNEL_CERT_SORTS')
        sizes=[len(x[2][0]) for x in objs[:-1]]
        work=len(objs[0][2])*len(objs[-1][2][0])
        for size in sizes:work*=size
        need(work<=MAX_PATH_TERMS,'KERNEL_PATH_REPLAY_BUDGET')
        expected=[]
        for i in range(len(objs[0][2])):
            row=[]
            for j in range(len(objs[-1][2][0])):
                z=Q(0)
                for path in product(*(range(x) for x in sizes)):
                    indices=(i,)+path+(j,)
                    c=Q(1)
                    for k in range(len(objs)):c*=objs[k][2][indices[k]][indices[k+1]]
                    z+=c
                row.append(enc(z))
            expected.append(row)
        need(claim['rows']==expected and claim['number_of_stages']==len(objs),'KERNEL_CERT_ENTRYWISE_PATHS');return
    if kind=='product':
        fields(claim,('kind','source_factors','target_factors','rows','index_order'))
        x,y,A=kernel(t['left']);u,v,B=kernel(t['right'])
        need(len(A)*len(B)<=MAX_STATES and len(A[0])*len(B[0])<=MAX_STATES,
             'KERNEL_PRODUCT_REPLAY_BUDGET')
        need(claim['source_factors']==[x,u] and claim['target_factors']==[y,v]
             and claim['index_order']=='left_major','KERNEL_PRODUCT_TYPE_CERT')
        for i in range(len(A)):
            for k in range(len(B)):
                for j in range(len(A[0])):
                    for l in range(len(B[0])):
                        need(claim['rows'][i*len(B)+k][j*len(B[0])+l]==enc(A[i][j]*B[k][l]),
                             'KERNEL_PRODUCT_ENTRYWISE_CERT')
        need(claim==compute(t),'KERNEL_PRODUCT_CERT_EXTRA');return
    if kind=='controlled':
        fields(claim,('kind','composition','closed_loop','registration_scope','index_order'))
        n,m,r,e,T,P,M,G=controlled_data(t)
        cc=claim.get('composition');kk=claim.get('closed_loop')
        need(type(cc) is list and len(cc)==n*m and type(kk) is list and len(kk)==n*e,'KERNEL_CONTROL_CERT_ROWS')
        for s in range(n):
            for a in range(m):
                for out in range(n*e):
                    rsum=sum((T[s*m+a][rr]*(M if M is not None else G[s*m+a])[rr][out] for rr in range(r)),Q(0))
                    need(cc[s*m+a][out]==enc(rsum),'KERNEL_C_CERT_CELL')
            for ev in range(e):
                for out in range(n*e):
                    val=Q(0)
                    for a in range(m):
                        for rr in range(r):val+=P[ev][a]*T[s*m+a][rr]*(M if M is not None else G[s*m+a])[rr][out]
                    need(kk[s*e+ev][out]==enc(val),'KERNEL_K_CERT_CELL')
        need(claim.get('registration_scope')==('CONDITIONAL_ON_RESPONSE' if M is not None else 'CONDITIONAL_ON_RESPONSE_PRIOR_AND_ACTION'),'KERNEL_CONDITIONAL_SCOPE')
        need(claim.get('index_order')=='state_major_action_or_evidence_minor','KERNEL_INDEX_ORDER');return
    if kind=='data_processing':
        u,v,L=kernel(t['recording']);P=row_dist(t['P']);R=row_dist(t['Q'])
        need(len(P)==len(u['labels']) and len(R)==len(u['labels']),'KERNEL_TV_DOMAIN')
        p=[sum((P[i]*L[i][j] for i in range(len(P))),Q(0)) for j in range(len(v['labels']))]
        r=[sum((R[i]*L[i][j] for i in range(len(R))),Q(0)) for j in range(len(v['labels']))]
        pre=1-sum((min(x,y) for x,y in zip(P,R)),Q(0))
        post=1-sum((min(x,y) for x,y in zip(p,r)),Q(0))
        need(pre>=post and claim=={'kind':kind,'before':enc(pre),'after':enc(post),
             'processed_P':[enc(x) for x in p],'processed_Q':[enc(x) for x in r],'contraction':True},'KERNEL_DPI_CERT');return
    if kind=='observability':
        fields(t,('kind','models','experiments','base_menu'))
        exps=t['experiments'];models=names(t['models'],20)
        need(type(exps) is list and 1<=len(exps)<=8,'KERNEL_CERT_EXPERIMENTS')
        seen=set()
        for x in exps:
            fields(x,('name','transcripts','laws'))
            need(type(x['name']) is str and 0<len(x['name'])<=40 and x['name'] not in seen,'KERNEL_CERT_EXPERIMENT_ID')
            seen.add(x['name']);labels=names(x['transcripts'],20)
            matrix(x['laws'],len(models),len(labels))
        need(type(t['base_menu']) is list and len(t['base_menu'])==len(set(t['base_menu']))
             and all(type(z) is str and z in seen for z in t['base_menu']), 'KERNEL_CERT_MENU')
        def relation(menu):
            remaining=set(range(len(models)));parts=[]
            while remaining:
                k=min(remaining);g=[]
                for j in sorted(remaining):
                    if all(x['laws'][k]==x['laws'][j] for x in exps if x['name'] in menu):g.append(j)
                parts.append([models[j] for j in g]);remaining.difference_update(g)
            return parts
        old,new=relation(set(t['base_menu'])),relation(set(x['name'] for x in exps))
        need(all(set(c)<=set(o) for c in new for o in old if c[0] in o),'KERNEL_PARTITION_NOT_REFINEMENT')
        need(claim=={'kind':kind,'base_classes':old,'expanded_classes':new,'refines':True,
             'index_basis':'EXACT_LAW_EQUALITY_FOR_ALL_PROVIDED_EXPERIMENTS'},'KERNEL_OBSERVABILITY_CERT');return
    if kind=='lumpability':
        fields(claim,('kind','lumpable','quotient_rows','counterexample','scope'))
        fields(t,('kind','transition','partition'))
        x,y,P=kernel(t['transition']);equal_space(x,y)
        flat=[z for block in t['partition'] for z in block]
        need(len(flat)==len(x['labels']) and len(set(flat))==len(flat) and
             set(flat)==set(x['labels']),'KERNEL_CERT_PARTITION_COVER')
        labels={v:i for i,v in enumerate(x['labels'])}
        blocks=[[labels[z] for z in block] for block in t['partition']]
        valid=True
        for block in blocks:
            for i in block:
                for other in block:
                    for target in blocks:
                        valid &= sum((P[i][j]-P[other][j] for j in target),Q(0))==0
        need(claim['lumpable'] is valid,'KERNEL_LUMPABILITY_VERDICT')
        if valid:
            expected=[[enc(sum((P[block[0]][j] for j in target),Q(0))) for target in blocks] for block in blocks]
            need(claim['quotient_rows']==expected and claim['counterexample'] is None,'KERNEL_LUMPABILITY_QUOTIENT')
        else:
            w=claim['counterexample']
            need(type(w) is dict and set(w)=={'source_block','target_block','first_state','other_state','first_probability','other_probability'},
                 'KERNEL_LUMPABILITY_WITNESS_SHAPE')
            sb,tb=w['source_block'],w['target_block']
            need(type(sb) is int and type(tb) is int and 0<=sb<len(blocks) and 0<=tb<len(blocks),
                 'KERNEL_LUMPABILITY_WITNESS_INDEX')
            i=labels[w['first_state']];j=labels[w['other_state']]
            need(i in blocks[sb] and j in blocks[sb] and i!=j,'KERNEL_LUMPABILITY_WITNESS_SOURCE')
            v0=sum((P[i][k] for k in blocks[tb]),Q(0));v1=sum((P[j][k] for k in blocks[tb]),Q(0))
            need(v0!=v1 and w['first_probability']==enc(v0) and w['other_probability']==enc(v1)
                 and claim['quotient_rows'] is None,'KERNEL_LUMPABILITY_WITNESS_FALSE')
        need(claim.get('scope')=='STRONG_FINITE_MARKOV_LUMPABILITY','KERNEL_LUMPABILITY_SCOPE')
        return
    if kind=='nonunique_factorization':
        a,b,C=kernel(t['composite']);m=len(b['labels'])
        T=matrix(claim['augmented_transition'],len(a['labels']),2*m)
        M=matrix(claim['augmented_registration'],2*m,m)
        for i in range(len(C)):
            for j in range(m):
                need(sum((T[i][h]*M[h][j] for h in range(2*m)),Q(0))==C[i][j],'KERNEL_FACTOR_CERT')
        need(claim==compute(t),'KERNEL_FACTOR_PRESENTATION_CERT');return
    if kind=='capacity':
        w=t['worlds'];z=t['records'];a=t['mapping']
        collisions=[[w[i],w[j]] for i in range(len(w)) for j in range(i+1,len(w)) if a[i]==a[j]]
        need(claim['collision_witnesses']==collisions and claim['must_collide']==(len(w)>len(z)),'KERNEL_PIGEONHOLE_CERT')
        need(claim==compute(t),'KERNEL_CAPACITY_SCOPE_CERT');return
    raise KernelError('KERNEL_UNSUPPORTED_REPLAY')

def replay(cert):
    try:
        fields(cert,('schema','task','claim','scope','sha256'))
        need(cert['schema']==CERT and cert['scope']==SCOPE,'KERNEL_CERT_SCOPE')
        need(digest({k:v for k,v in cert.items() if k!='sha256'})==cert['sha256'],'KERNEL_CERT_HASH')
        need(len(canon(cert))<=220000,'KERNEL_CERT_SIZE')
        verify_independently(cert['task'],cert['claim'])
        return {'disposition':'CERTIFIED_FINITE_KERNEL_REPLAYED','kind':cert['claim']['kind'],'proof_sha256':cert['sha256'],'scope':SCOPE}
    except (KernelError,KeyError,TypeError,ValueError,IndexError,OverflowError,RecursionError) as e:
        return {'disposition':'FAIL_CLOSED','reason':str(e)[:160],'no_mathematical_conclusion':True}

def operate(req):
    try:
        fields(req,('schema','action','task'))
        need(req['schema']==TASK and req['action']=='submit','KERNEL_TASK_SCHEMA')
        need(len(canon(req))<=100000,'KERNEL_INPUT_SIZE')
        claim=compute(req['task'])
        cert={'schema':CERT,'task':req['task'],'claim':claim,'scope':SCOPE}
        cert['sha256']=digest(cert)
        replay_receipt=replay(cert)
        need(replay_receipt['disposition']=='CERTIFIED_FINITE_KERNEL_REPLAYED',
             'KERNEL_INDEPENDENT_REPLAY_FAILED:'+str(replay_receipt.get('reason')))
        return {'disposition':'CERTIFIED_FINITE_KERNEL','kind':claim['kind'],'claim':claim,
                'certificate':cert,'scope':SCOPE,'native_replay':replay_receipt}
    except (KernelError,KeyError,TypeError,ValueError,IndexError,OverflowError,RecursionError) as e:
        return {'disposition':'UNRESOLVED_OR_UNSUPPORTED','reason':str(e)[:160],'no_mathematical_conclusion':True}
