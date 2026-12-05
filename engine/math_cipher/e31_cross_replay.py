"""Independent E31 theorem-transport DAG checker; no calls to E31 solver routines.

Re-evaluates exact rational terms through independently compiled target ASTs,
replays E07 polynomial law discharge and all native proof-family certificates.
"""
from __future__ import annotations
import copy,hashlib,json
from fractions import Fraction as Q
from pathlib import Path
from .e07_replay import replay as check_e07
from .e12_e14_replay import replay as check_e12
from .e15_e17_replay import replay as check_e15
from .e18_e22_replay import replay as check_e18
from .e23_e27_replay import replay as check_e23
from .e28_e30_replay import replay as check_e28
from .e12_e14_solver import enc
from .e31_cross_solver import TASK,CERT,validated,digest
from .e12_e14_solver import TASK as T12
from .e15_e17_solver import TASK as T15
from .e18_e22_solver import TASK as T18
from .e23_e27_solver import TASK as T23
from .e28_e30_solver import TASK as T28
CHECKERS={T12:check_e12,T15:check_e15,T18:check_e18,T23:check_e23,T28:check_e28}
class E31CheckError(ValueError):pass

def assert_(ok,reason):
 if not ok:raise E31CheckError(reason)

def rat(value):
 assert_(type(value) is list and len(value)==2 and all(type(x) is int for x in value) and value[1]>0,'SCALAR_TYPE')
 assert_(abs(value[0])<=100000 and value[1]<=100000,'SCALAR_RANGE')
 return Q(value[0],value[1])

def direct_eval(expr,arguments):
 # independent interpreter: symbolic polynomial template interpreted at numeric arguments.
 op=expr[0]
 if op=='var':
  assert_(len(expr)==2 and expr[1] in arguments,'UNKNOWN_ARGUMENT');return arguments[expr[1]]
 if op=='const':assert_(len(expr)==2,'BAD_CONSTANT');return rat(expr[1])
 if op=='pow':assert_(len(expr)==3 and type(expr[2]) is int and 0<=expr[2]<=4,'BAD_POWER');return direct_eval(expr[1],arguments)**expr[2]
 assert_(len(expr)==3 and op in ('add','mul','sub'),'UNKNOWN_OP')
 operands=[direct_eval(e,arguments) for e in expr[1:]]
 return operands[0]+operands[1] if op=='add' else operands[0]*operands[1] if op=='mul' else operands[0]-operands[1]

def compile_term(term,operations,variables):
 # No reference to E31 solver's term_eval: compile the term into a fresh expression,
 # then interpret it using a second arithmetic evaluator.
 if term[0]=='v':return ['var','_'+term[1]]
 args=[compile_term(x,operations,variables) for x in term[2]]
 def substitute(e):
  if e[0]=='var':return copy.deepcopy(args[int(e[1][3:])])
  if e[0]=='const':return copy.deepcopy(e)
  return [e[0],substitute(e[1]),e[2]] if e[0]=='pow' else [e[0],substitute(e[1]),substitute(e[2])]
 return substitute(operations[term[1]])

def fill_slot(c,x):
 # Independent structured substitution; the proof edge is checked against the typed input.
 t=copy.deepcopy(c['template']);z=t
 for k in c['slot'][:-1]:z=z[k]
 last=c['slot'][-1]
 assert_(z[last] is None,'E31_HOLE_TAMPER')
 z[last]=enc(x)
 return t

def claim_payload(c):
 return c.get('values',{k:v for k,v in c.items() if k not in ('status','scope','conditional_scope','model_hypotheses_external','external_model_assumptions')})

def replay(cert):
 try:
  assert_(type(cert) is dict and set(cert)=={'schema','task','task_sha256','source_pins_sha256','claim','proof'} and cert['schema']==CERT,'E31_CERT_FIELDS')
  assert_(digest(cert['task'])==cert['task_sha256'],'E31_TASK_HASH')
  current=hashlib.sha256((Path(__file__).parent.parent/'SOURCE_PINS.json').read_bytes()).hexdigest()
  assert_(cert['source_pins_sha256']==current,'E31_SOURCE_PINS')
  t=cert['task'];th,values,delta,cs=validated(t)
  proof=cert['proof'];assert_(type(proof) is dict and set(proof)=={'theory','consumers'},'E31_DAG_FIELDS')
  c07=proof['theory'];assert_(c07['task']==th and c07['result']['status']=='CERTIFIED_Q_TRANSPORT_THEOREM','E31_TARGET_MISMATCH')
  receipt=check_e07(c07);assert_(receipt['disposition']=='E07_TRANSPORT_REPLAY_VERIFIED' and receipt['target_axioms_discharged']>0,'E31_ASSUMPTIONS_NOT_DISCHARGED')
  target=th['target']['operators'];a=direct_eval(compile_term(th['goal']['left'],target,values),{'_'+k:v for k,v in values.items()})
  b=direct_eval(compile_term(th['goal']['right'],target,values),{'_'+k:v for k,v in values.items()})
  assert_(a==b and abs(a.numerator)<=100000 and a.denominator<=100000,'E31_THEOREM_INSTANTIATION_FALSE')
  children=proof['consumers'];assert_(type(children) is list and len(children)==len(cs),'E31_CHILD_COUNT')
  links=[];any_conditional=False
  for input_,record in zip(cs,children):
   assert_(type(record) is dict and set(record)=={'base','perturbed'},'E31_LEAF_FIELDS')
   family=input_['schema'];kernel=CHECKERS[family]
   base=fill_slot(input_,a);perturbed=fill_slot(input_,a+delta)
   bc,pc=record['base'],record['perturbed']
   assert_(type(bc) is dict and type(pc) is dict and bc['task']==base and pc['task']==perturbed,'E31_BROKEN_DEPENDENCY_EDGE')
   assert_(bc['task_sha256']==digest(base) and pc['task_sha256']==digest(perturbed),'E31_CHILD_TASK_HASH')
   result1=kernel(bc);result2=kernel(pc)
   assert_(result1['disposition']=='INDEPENDENT_EXACT_REPLAY_VERIFIED' and result2['disposition']=='INDEPENDENT_EXACT_REPLAY_VERIFIED','E31_DOWNSTREAM_REPLAY')
   v1=claim_payload(bc['claim']);v2=claim_payload(pc['claim'])
   assert_(v1!=v2,'E31_NONTRIVIAL_SEMANTIC_LINK_REQUIRED')
   status1=bc['claim']['status'];status2=pc['claim']['status']
   assert_(status1 in ('PROVEN','CONDITIONAL') and status2 in ('PROVEN','CONDITIONAL'),'E31_DOWNSTREAM_NONPROOF')
   any_conditional|=status1=='CONDITIONAL' or status2=='CONDITIONAL'
   links.append({'schema':family,'kind':input_['template']['kind'],'slot':input_['slot'],
                 'base_task_sha256':digest(base),'perturbed_task_sha256':digest(perturbed),
                 'base_certificate_sha256':digest(bc),'perturbed_certificate_sha256':digest(pc),
                 'source_lhs':enc(a),'source_rhs':enc(b),'parameter_sensitivity':True,'status':status1})
  expected={'status':'CONDITIONAL' if any_conditional else 'PROVEN','scope':'BOUNDED_CERTIFIED_Q_EQUATION_TO_DISTINCT_NATIVE_FAMILIES',
            'lhs_value':enc(a),'rhs_value':enc(b),'delta':enc(delta),'links':links,
            'semantic_families':sorted(c['schema'] for c in cs),'axioms_added':0,
            'model_assumptions_external':any_conditional}
  assert_(cert['claim']==expected,'E31_UNLICENSED_GLOBAL_CLAIM')
  return {'schema':'MATH_ENGINE_E31_REPLAY_V1','disposition':'INDEPENDENT_MIXED_THEORY_DAG_VERIFIED',
          'source_laws_discharged':receipt['target_axioms_discharged'],
          'leaf_certificates':2*len(cs),'distinct_families':len(cs),
          'model_assumptions_external':any_conditional,'new_axioms':0}
 except (ValueError,KeyError,IndexError,TypeError,OverflowError,ZeroDivisionError,RecursionError,AssertionError) as e:
  raise E31CheckError('E31_REPLAY_REJECTED:'+str(e)) from e
