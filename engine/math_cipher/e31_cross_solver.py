"""E31: exact theorem-to-two-family certificate composition, no external services.

An E07 discharged equational theorem is instantiated over Q; its two target
normal forms are fed into multiple unrelated registered native proof families.
A nontrivial perturbation witness is required for each consumer.
"""
from __future__ import annotations
import copy, json, hashlib
from fractions import Fraction
from pathlib import Path
from .e07_transport import TASK as E07_TASK, operate as e07_operate
from .e12_e14_solver import q as rational, enc
from .e23_e27_solver import TASK as E23_TASK, operate as e23_operate
from .e28_e30_solver import TASK as E28_TASK, operate as e28_operate
from .e15_e17_solver import TASK as E15_TASK, operate as e15_operate
from .e18_e22_solver import TASK as E18_TASK, operate as e18_operate
from .e12_e14_solver import TASK as E12_TASK, operate as e12_operate

TASK='MATH_ENGINE_E31_REQUEST_V1';CERT='MATH_ENGINE_E31_CERT_V1';RESULT='MATH_ENGINE_E31_RESULT_V1'
REGISTRY={E12_TASK:e12_operate,E15_TASK:e15_operate,E18_TASK:e18_operate,E23_TASK:e23_operate,E28_TASK:e28_operate}
class E31Invalid(ValueError): pass

def need(c,s):
 if not c: raise E31Invalid(s)
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False)
def digest(x):return hashlib.sha256(canonical(x).encode()).hexdigest()
def source_pin():return hashlib.sha256((Path(__file__).parent.parent/'SOURCE_PINS.json').read_bytes()).hexdigest()
def exact_scalar(x):
 need(type(x) is list and len(x)==2 and all(type(y) is int for y in x),'E31_SCALAR_FORMAT')
 need(x[1]>0 and abs(x[0])<=100000 and x[1]<=100000,'E31_SCALAR_BOUNDS')
 return rational(x)

def expr_eval(x,args,depth=0):
 need(type(x) is list and 2<=len(x)<=3 and depth<=20,'E31_Q_EXPR')
 if x[0]=='var':
  need(len(x)==2 and x[1] in args,'E31_VAR');return args[x[1]]
 if x[0]=='const':need(len(x)==2,'E31_CONST');return exact_scalar(x[1])
 if x[0]=='pow':
  need(len(x)==3 and type(x[2]) is int and 0<=x[2]<=4,'E31_POW');return expr_eval(x[1],args,depth+1)**x[2]
 need(len(x)==3 and x[0] in ('add','sub','mul'),'E31_BINARY')
 a,b=expr_eval(x[1],args,depth+1),expr_eval(x[2],args,depth+1)
 return a+b if x[0]=='add' else a-b if x[0]=='sub' else a*b

def term_eval(term,th,target,values):
 if term[0]=='v':return values[term[1]]
 args=[term_eval(z,th,target,values) for z in term[2]]
 return expr_eval(target['operators'][term[1]],{'arg'+str(i):v for i,v in enumerate(args)})

def validated(t):
 need(type(t) is dict and set(t)=={'theory_task','assignment','consumers','delta'},'E31_TASK_FIELDS')
 th=t['theory_task'];need(type(th) is dict and th.get('kind')=='transport_equation' and th.get('target',{}).get('kind')=='Q_POLYNOMIAL','E31_CERTIFIED_Q_ONLY')
 variables=th.get('theory',{}).get('variables');need(type(variables) is dict and type(t['assignment']) is dict and set(t['assignment'])==set(variables),'E31_VALUE_NAMES')
 values={name:exact_scalar(z) for name,z in t['assignment'].items()};delta=exact_scalar(t['delta']);need(delta>0,'E31_DELTA_POSITIVE')
 cs=t['consumers'];need(type(cs) is list and 2<=len(cs)<=4,'E31_TWO_TO_FOUR_FAMILIES')
 need(len(set(c['schema'] for c in cs if type(c) is dict and 'schema' in c))==len(cs),'E31_DISTINCT_FAMILIES')
 for c in cs:
  need(type(c) is dict and set(c)=={'schema','template','slot'},'E31_CONSUMER_FIELDS')
  need(c['schema'] in REGISTRY,'E31_UNSUPPORTED_FAMILY')
  need(type(c['template']) is dict and type(c['template'].get('kind')) is str,'E31_TYPED_CONSUMER')
  need(type(c['slot']) is list and 1<=len(c['slot'])<=6,'E31_SLOT')
  def null_count(x):
   if x is None:return 1
   if type(x) is dict:return sum(null_count(y) for y in x.values())
   if type(x) is list:return sum(null_count(y) for y in x)
   return 0
  need(null_count(c['template'])==1,'E31_SINGLE_TYPED_HOLE')
  need(len(canonical(c))<=12000,'E31_CONSUMER_RESOURCE_BUDGET')
  patch(c,None)
 return th,values,delta,cs

def patch(c,v):
 out=copy.deepcopy(c['template']);here=out
 for k in c['slot'][:-1]:
  need((type(here) is dict and type(k) is str and k in here) or (type(here) is list and type(k) is int and 0<=k<len(here)),'E31_SLOT_PATH')
  here=here[k]
 k=c['slot'][-1]
 need((type(here) is dict and type(k) is str and k in here) or (type(here) is list and type(k) is int and 0<=k<len(here)),'E31_SLOT_LEAF')
 need(here[k] is None,'E31_HOLE_REQUIRED')
 here[k]=enc(v) if v is not None else None
 return out

def claim_payload(c):
 return c.get('values',{k:v for k,v in c.items() if k not in ('status','scope','conditional_scope','model_hypotheses_external','external_model_assumptions')})

def operate(req):
 need(type(req) is dict and set(req)=={'schema','action','task'} and req['schema']==TASK and req['action']=='submit','E31_REQUEST')
 t=copy.deepcopy(req['task'])
 # E07 uses positional numeric Q-variable witnesses. Canonicalize the
 # declared variable order before constructing and exporting any proof;
 # JSON clients may reorder object keys without changing named semantics.
 if type(t) is dict and type(t.get('theory_task')) is dict:
  th0=t['theory_task'].get('theory')
  if type(th0) is dict and type(th0.get('variables')) is dict:
   th0['variables']=dict(sorted(th0['variables'].items()))
 try:
  th,values,delta,cs=validated(t)
  preliminary=e07_operate({'schema':E07_TASK,'action':'submit','task':th})
  need(preliminary['disposition']=='CERTIFIED_Q_TRANSPORT_THEOREM','E31_THEORY_UNPROVED')
  e07cert=preliminary['certificate']
  a=term_eval(th['goal']['left'],th['theory'],th['target'],values)
  b=term_eval(th['goal']['right'],th['theory'],th['target'],values)
  need(a==b and abs(a.numerator)<=100000 and a.denominator<=100000,'E31_THEOREM_INSTANTIATION')
  proof=[];links=[];conditional=False
  for c in cs:
   baseline=patch(c,a);changed=patch(c,a+delta);kernel=REGISTRY[c['schema']]
   bresult=kernel({'schema':c['schema'],'action':'submit','task':baseline})
   presult=kernel({'schema':c['schema'],'action':'submit','task':changed})
   need(bresult.get('disposition') in ('PROVEN','CONDITIONAL') and presult.get('disposition') in ('PROVEN','CONDITIONAL'),'E31_CHILD_NO_PROOF')
   bc,pc=bresult['certificate'],presult['certificate']
   need(claim_payload(bc['claim'])!=claim_payload(pc['claim']),'E31_COSMETIC_DEPENDENCY')
   conditional|=bresult['disposition']=='CONDITIONAL' or presult['disposition']=='CONDITIONAL'
   proof.append({'base':bc,'perturbed':pc})
   links.append({'schema':c['schema'],'kind':c['template']['kind'],'slot':c['slot'],
                 'base_task_sha256':digest(baseline),'perturbed_task_sha256':digest(changed),
                 'base_certificate_sha256':digest(bc),'perturbed_certificate_sha256':digest(pc),
                 'source_lhs':enc(a),'source_rhs':enc(b),'parameter_sensitivity':True,
                 'status':'CONDITIONAL' if bresult['disposition']=='CONDITIONAL' else 'PROVEN'})
  claim={'status':'CONDITIONAL' if conditional else 'PROVEN','scope':'BOUNDED_CERTIFIED_Q_EQUATION_TO_DISTINCT_NATIVE_FAMILIES',
         'lhs_value':enc(a),'rhs_value':enc(b),'delta':enc(delta),'links':links,
         'semantic_families':sorted(c['schema'] for c in cs),'axioms_added':0,
         'model_assumptions_external':conditional}
  cert={'schema':CERT,'task':t,'task_sha256':digest(t),'source_pins_sha256':source_pin(),
        'claim':claim,'proof':{'theory':e07cert,'consumers':proof}}
  from .e31_cross_replay import replay
  replay(cert)
  return {'schema':RESULT,'disposition':claim['status'],'certificate':cert,'result':claim,'axioms_added':0}
 except (ValueError,KeyError,IndexError,TypeError,OverflowError,ZeroDivisionError,RecursionError) as e:
  return {'schema':RESULT,'disposition':'UNRESOLVED_OR_UNSUPPORTED','reason':str(e)[:180],
          'no_mathematical_conclusion':True}
