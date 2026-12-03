"""Independently translate positive-hint RUP steps to Lean propositional terms."""
from pathlib import Path
from itertools import combinations
root=Path(__file__).resolve().parent
initial={}
for i,line in enumerate((root/'data/eight.cnf').read_text().splitlines()[1:],1):
    ns=list(map(int,line.split()));assert ns[-1]==0
    initial[i]=ns[:-1]
steps={};last=None
for line in (root/'data/eight.lrat').read_text().splitlines():
    ns=line.split()
    if ns[1]=='d':continue
    ns=list(map(int,ns));idx=ns[0];z=ns.index(0,1)
    clause,hints=ns[1:z],ns[z+1:-1]
    assert ns[-1]==0 and all(0<h<idx for h in hints) and idx not in initial and idx not in steps
    steps[idx]=(clause,hints)
    if not clause:last=idx
assert last
needed=set();todo=[last]
while todo:
    idx=todo.pop()
    if idx not in steps or idx in needed:continue
    needed.add(idx);todo.extend(steps[idx][1])
clauses=initial|{i:v[0] for i,v in steps.items()}
def lit(x):return f'(p {x})' if x>0 else f'(¬p {-x})'
def disj(xs):
    if not xs:return 'False'
    return '('+' ∨ '.join(map(lit,xs))+')'
def inject(j,n,proof):
    if j==n-1:r=proof
    else:r=f'(Or.inl {proof})'
    for _ in range(j):r=f'(Or.inr {r})'
    return r

def false_lit(x,var,assignment):
    assert -x in assignment
    return f'({assignment[-x]} {var})' if x>0 else f'({var} {assignment[-x]})'
def eliminate_explicit(xs,proof,assignment,unit=None):
    def go(j,pr):
        x=xs[j];v=f'z{j}'
        if x==unit:r=v
        else:
            r=false_lit(x,v,assignment)
            if unit is not None:r=f'(False.elim {r})'
        branch=f'(fun {v} => {r})'
        if j==len(xs)-1:
            return r.replace(v,pr) if len(xs)==1 else f'({branch} {pr})'
        return f'(Or.elim {pr} {branch} (fun ztail{j} => {go(j+1,f"ztail{j}")}))'
    if not xs:return proof
    return go(0,proof)

rules_needed=set()
def eliminate_shared(xs,proof,assignment,unit=None):
    if not xs:return proof
    pos=xs.index(unit) if unit is not None else -1
    rules_needed.add((len(xs),pos))
    name=f'unit{len(xs)}_{pos}' if unit is not None else f'conflict{len(xs)}'
    args=[proof]
    for x in xs:
        if x==unit:continue
        known=assignment[-x]
        args.append(known if x>0 else f'(fun z => z {known})')
    return '('+' '.join([name,*args])+')'

def make_step(idx):
    clause,hints=steps[idx];assignment={};s=[]
    eliminate=eliminate_explicit if idx in explicit_ids else eliminate_shared
    for j,x in enumerate(clause):
        v=f'a{j}'
        inj=inject(j,len(clause),'z')
        if x>0:proof=f'(fun z => hn {inj})'
        else:proof=f'(Classical.byContradiction (fun z => hn {inj}))'
        s.append(f'  let {v} : {lit(-x)} := {proof}\n')
        assignment[-x]=v
    for step,hid in enumerate(hints):
        hc=clauses[hid]
        if any(x in assignment for x in hc):continue
        unfixed=[x for x in hc if -x not in assignment]
        pr=f'(c{hid} p h)'
        if not unfixed:
            s.append('  '+eliminate(hc,pr,assignment)+'\n')
            break
        assert len(unfixed)==1,(idx,hid,unfixed)
        x=unfixed[0];v=f'u{step}'
        s.append(f'  let {v} : {lit(x)} := {eliminate(hc,pr,assignment,x)}\n')
        assignment[x]=v
    else:raise ValueError(f'No conflict at {idx}')
    return f'theorem c{idx} (p : Nat → Prop) (h : EightCNF p) : {disj(clause)} :=\n  Classical.byContradiction fun hn =>\n'+''.join(s)+'\n'
header='''\nnamespace A403114.EightRup\nset_option linter.all false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n'''
paths={}
def tree(ids,path=''):
    if len(ids)==1:
        paths[ids[0]]=path
        return disj(initial[ids[0]])
    cut=len(ids)//2
    return '('+tree(ids[:cut],path+'.1')+' ∧ '+tree(ids[cut:],path+'.2')+')'
s='import Mathlib.Logic.Basic\n'+header+'def EightCNF (p : Nat → Prop) : Prop :=\n  '+tree(list(initial))+'\n'
s+='\nend A403114.EightRup\n'
(root/'A403114Lean/EightRupBase.lean').write_text(s)
s='import A403114Lean.EightRupBase\nnamespace A403114.EightRup\nset_option linter.all false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
for idx,c in initial.items():
    s+=f'theorem c{idx} (p : Nat → Prop) (h : EightCNF p) : {disj(c)} := h{paths[idx]}\n'
s+='end A403114.EightRup\n'
(root/'A403114Lean/EightRupFacts.lean').write_text(s)

ids=sorted(needed);explicit_ids=set(ids[:500]);chunks=[ids[i:i+250] for i in range(0,len(ids),250)]
for j,chunk in enumerate(chunks):
    prev='EightRupFacts' if j==0 else f'EightRup{j-1}'
    s=f'import A403114Lean.{prev}\n'+('import A403114Lean.EightRupRules\n' if j==2 else '')+header
    s+=''.join(make_step(i) for i in chunk)+'\nend A403114.EightRup\n'
    (root/f'A403114Lean/EightRup{j}.lean').write_text(s)
print('Generated',len(needed),'proofs in',len(chunks),'modules; final',last)

def rules_elim(n,pos):
    def go(j,pr):
        v=f'z{j}'
        r=v if j==pos else f'(n{j} {v})'
        if pos>=0 and j!=pos:r=f'(False.elim {r})'
        branch=f'(fun {v} => {r})'
        if j==n-1:return f'({branch} {pr})'
        return f'(Or.elim {pr} {branch} (fun t{j} => {go(j+1,f"t{j}")}))'
    return go(0,'h')
s='import A403114Lean.EightRupFacts\n'+header
for n,pos in sorted(rules_needed):
    params=' '.join(f'q{j}' for j in range(n))
    ors=' ∨ '.join(f'q{j}' for j in range(n))
    nts=' '.join(f'(n{j} : ¬q{j})' for j in range(n) if j!=pos)
    name=f'unit{n}_{pos}' if pos>=0 else f'conflict{n}'
    result=f'q{pos}' if pos>=0 else 'False'
    s+=f'theorem {name} {{{params} : Prop}} (h : {ors}) {nts} : {result} :=\n  '+rules_elim(n,pos)+'\n\n'
s+='end A403114.EightRup\n'
(root/'A403114Lean/EightRupRules.lean').write_text(s)
print('Generated',len(rules_needed),'shared propositional inference lemmas.')
