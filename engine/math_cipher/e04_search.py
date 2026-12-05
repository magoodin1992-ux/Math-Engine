"""E04 bounded proof-producing Horn saturation on unfamiliar typed FOL theories.

All rule applications are elaborated into existing LC natural-deduction steps.
No Horn clause is treated as an axiom unless it appears as a caller premise or
has already been proved by a pinned source-checkable G4 method.  Search failure
has no refutation meaning.
"""
from __future__ import annotations
from copy import deepcopy
from .e03_generalization import E03Constructor, _ground_match, _term_has_variable
from .e01_reasoning import E01Limit, require

MAX_HORN_ROUNDS=8
MAX_HORN_MATCHES=1500
MAX_HORN_TERMS=14

def _conj_atoms(f):
    if f[0]=='and':
        l=_conj_atoms(f[1]);r=_conj_atoms(f[2]);return l+r if l is not None and r is not None else None
    return [f] if f[0] in ('pred','eq') else None

def _term_height(t):
    if t[0]=='fun':return 1+max((_term_height(a) for a in t[2]),default=0)
    return 0

def _atom_height(f):
    if f[0]=='pred':return max((_term_height(a) for a in f[2]),default=0)
    if f[0]=='eq':return max(_term_height(f[1]),_term_height(f[2]))
    return 0

class E04Constructor(E03Constructor):
    def __init__(self,*args,**kw):
        self._e04_closure_active=False
        self.horn_attempted=0
        self.horn_derivations=0
        super().__init__(*args,**kw)

    def _candidate_rules(self):
        result=[]
        for rid in tuple(self.facts.values()):
            form=self.dedup[rid];body=form;binders=[]
            while body[0]=='forall':
                binders.append(body[1]);body=body[2]
                if len(binders)>5:break
            if len(binders)>5 or body[0]!='imp':continue
            antecedent=_conj_atoms(body[1])
            if antecedent is None or len(antecedent)<2 or len(antecedent)>5 or body[2][0] not in ('pred','eq'):continue
            # Only safe range-restricted Horn clauses (all bound variables in
            # antecedent) are admitted to this search tactic.
            def used_vars(f):
                if type(f) is not tuple:return set()
                if f[0]=='var':return {f}
                return set().union(*(used_vars(a) for a in f[1:]))
            ant_vars=set().union(*(used_vars(a) for a in antecedent))
            if not set(binders).issubset(ant_vars):continue
            result.append((rid,form,binders,antecedent))
        return result

    def _horn_closure(self):
        for _ in range(MAX_HORN_ROUNDS):
            prior=len(self.facts)
            rules=self._candidate_rules()
            for ruleid,rule,binders,ants in rules:
                all_facts=[(self.dedup[sid],sid) for sid in tuple(self.facts.values()) if self.dedup[sid][0] in ('pred','eq') and not _term_has_variable_in_formula(self.dedup[sid])]
                selected=[]
                def visit(i,bindings):
                    if self.horn_attempted>=MAX_HORN_MATCHES:return
                    if i==len(ants):
                        if not all(v in bindings for v in binders):return
                        # Replay actual bound instantiations before constructing
                        # any new formula. The checker validates all substitutions.
                        instantiated=rule;derivation=ruleid
                        for v in binders:
                            witness=bindings[v]
                            instantiated=self.kernels.logic.subst(instantiated[2],instantiated[1],witness)
                            derivation=self.add('FORALL_E',instantiated,[derivation],term=self.external(witness))
                        if instantiated[0]!='imp':return
                        head=instantiated[2]
                        if _atom_height(head)>6:return
                        if self.key(head) in self.facts:return
                        atomproof=[sid for _,sid in selected]
                        if len(atomproof)!=len(ants):return
                        antid=atomproof[0]
                        for sid in atomproof[1:]:
                            # An antecedent is explicitly left-associated only
                            # when the original source had that shape. The
                            # recursive constructor below instead mirrors the
                            # quantified rule's tree exactly.
                            pass
                        def construct(node,iterator):
                            if node[0]=='and':
                                left=construct(node[1],iterator);right=construct(node[2],iterator)
                                return self.add('AND_I',node,[left,right])
                            return next(iterator)
                        antid=construct(instantiated[1],iter(atomproof))
                        self.add('IMP_E',head,[derivation,antid])
                        self.horn_derivations+=1
                        return
                    pattern=ants[i]
                    for fact,sid in all_facts:
                        self.horn_attempted+=1
                        if self.horn_attempted>=MAX_HORN_MATCHES:return
                        b=dict(bindings)
                        if _ground_match(pattern,fact,set(binders),b):
                            selected.append((fact,sid));visit(i+1,b);selected.pop()
                visit(0,{})
                if self.horn_attempted>=MAX_HORN_MATCHES:break
                if self.key(self.goal) in self.facts:return
            if len(self.facts)==prior or self.horn_attempted>=MAX_HORN_MATCHES:break

    def saturate(self):
        if self._e04_closure_active:return
        self._e04_closure_active=True
        try:
            super().saturate()
            self._horn_closure()
        finally:self._e04_closure_active=False

    def finish(self):
        out=super().finish()
        out['E04_search']={'horn_candidates_evaluated':self.horn_attempted,
                           'new_horn_consequences':self.horn_derivations,
                           'budget_limited_search':True,'complete_FOL_claimed':False}
        if out['disposition'].startswith('UNKNOWN') and self.horn_attempted>=MAX_HORN_MATCHES:
            out['disposition']='RESOURCE_INCOMPLETE';out['no_mathematical_conclusion']=True
        return out

def _term_has_variable_in_formula(f):
    if f[0] in ('pred','eq'):
        return any(_term_has_variable(a) for a in (f[2] if f[0]=='pred' else f[1:]))
    return True
