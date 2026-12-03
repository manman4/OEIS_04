"""Generate independently written, kernel-checked CNF encoding bridges."""
"""Connect the independently generated CNF to the reference Boolean cover search."""
from pathlib import Path
from itertools import combinations,product
root=Path(__file__).resolve().parent
def partitions(vertices, parts):
    if not vertices:
        yield []
        return
    if parts == 0:
        return
    first, *rest = vertices
    for choice in range(1 << len(rest)):
        block = [first] + [v for j, v in enumerate(rest) if choice >> j & 1]
        remaining = [v for j, v in enumerate(rest) if not (choice >> j & 1)]
        for suffix in partitions(remaining, parts - 1):
            yield [block, *suffix]



covers=[]
for partition in partitions(list(range(8)),3):
 if sorted(map(len,partition)) in ([2,2,4],[2,3,3]):covers.append(tuple(tuple(b) for b in partition))
pairs=list(combinations(range(8),2));edge={e:i+1 for i,e in enumerate(pairs)}
tri=list(combinations(range(8),3));flags={t:(29+2*i,30+2*i) for i,t in enumerate(tri)}
def conj(xs):return '('+' ∧ '.join(xs)+')'
def var(i):return f'(b{i-1}=true)'
def lit(x):return f'(p {x})' if x>0 else f'(¬p {-x})'
def inj(j,n,pr):
 r=pr if j==n-1 else f'(Or.inl {pr})'
 for _ in range(j):r=f'(Or.inr {r})'
 return r

def leaf_inject(idx,pr):
 j,k=divmod(idx,16);count=min(16,len(covers)-16*j)
 return inj(j,31,inj(k,count,pr))
def complement_assumptions(clause):
 s=''
 for j,x in enumerate(clause):
  injected=inj(j,len(clause),'z')
  proof=f'(fun z => hn {injected})' if x>0 else f'(Classical.byContradiction (fun z => hn {injected}))'
  s+=f'    let a{j} : {lit(-x)} := {proof}\n'
 return s
clauses=[];proofs=[]
for q in combinations(range(8),4):
 es=[edge[e] for e in combinations(q,2)]
 idx=next(i for i,c in enumerate(covers) if q in c)
 for sign in [-1,1]:
  clause=[sign*e for e in es];clauses.append(clause)
  pr=conj([f'a{j}' for j in range(6)]).replace(' ∧ ', ', ')
  pr='⟨'+', '.join(f'a{j}' for j in range(6))+'⟩'
  pr=f'(Or.inl {pr})' if sign==-1 else f'(Or.inr {pr})'
  proofs.append('(Classical.byContradiction fun hn =>\n'+complement_assumptions(clause)+f'    hf{idx} {pr})')
for t in tri:
 es=[edge[e] for e in combinations(t,2)];c,i=flags[t]
 clauses.extend([[-e for e in es]+[c],es+[i]])
 args=' '.join(var(e) for e in es)
 proofs.extend([f'(force_and3 {args})',f'(force_neg_and3 {args})'])
for a,b in combinations(tri,2):
 if set(a).isdisjoint(b):
  idx=next(i for i,c in enumerate(covers) if a in c and b in c)
  for x,y in product(flags[a],flags[b]):
   clause=[-x,-y];clauses.append(clause)
   polx='Or.inl' if x==flags[a][0] else 'Or.inr'
   poly='Or.inl' if y==flags[b][0] else 'Or.inr'
   left,right=f'({polx} a0)',f'({poly} a1)'
   if covers[idx].index(a)>covers[idx].index(b):left,right=right,left
   pr=f'⟨{left}, {right}⟩'
   proofs.append('(Classical.byContradiction fun hn =>\n'+complement_assumptions(clause)+f'    hf{idx} {pr})')
actual=[list(map(int,l.split()))[:-1] for l in (root/'data/eight.cnf').read_text().splitlines()[1:]]
assert actual==clauses and len(clauses)==1372

def tree(ps):
 if len(ps)==1:return ps[0]
 k=len(ps)//2
 return '⟨'+tree(ps[:k])+', '+tree(ps[k:])+'⟩'
header='''namespace A403114
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''
def cprop(parts):
 qs=[]
 for b in parts:
  if len(b)==2:continue
  es=[edge[e] for e in combinations(b,2)]
  qs.append('(('+' ∧ '.join(f'(e {i})' for i in es)+') ∨ ('+' ∧ '.join(f'(¬e {i})' for i in es)+'))')
 return qs[0] if len(qs)==1 else '('+' ∧ '.join(qs)+')'
used=set()
for q in combinations(range(8),4):used.add(next(i for i,c in enumerate(covers) if q in c))
for a,b in combinations(tri,2):
 if set(a).isdisjoint(b):used.add(next(i for i,c in enumerate(covers) if a in c and b in c))
s='import A403114Lean.EightProps\n'+header
for idx in sorted(used):
 s+=f'theorem eightReject{idx} (e : Nat → Prop) (hnot : ¬eightPropSearch e) :\n    ¬{cprop(covers[idx])} :=\n  fun hp => hnot {leaf_inject(idx,"hp")}\n\n'
s+='end A403114\n'
(root/'A403114Lean/EightPropReject.lean').write_text(s)
# Preserve original clause ordering and the balanced conjunction used by EightCNF.
parts=[]
def split(ids,depth):
 if depth==0:parts.append(ids);return
 k=len(ids)//2;split(ids[:k],depth-1);split(ids[k:],depth-1)
split(list(range(len(clauses))),5)
def literal(x):return f'(p {x})' if x>0 else f'(¬p {-x})'
def clause_prop(xs):return '('+' ∨ '.join(map(literal,xs))+')'
def conjunction(ids):
 if len(ids)==1:return clause_prop(clauses[ids[0]])
 k=len(ids)//2;return '('+conjunction(ids[:k])+' ∧ '+conjunction(ids[k:])+')'
s='import A403114Lean.EightPropReject\nimport A403114Lean.EightRupBase\n'+header
s+='''private theorem force_and3 (a b c : Prop) : ¬a ∨ ¬b ∨ ¬c ∨ (a ∧ b ∧ c) := by
  tauto

private theorem force_neg_and3 (a b c : Prop) : a ∨ b ∨ c ∨ (¬a ∧ ¬b ∧ ¬c) := by
  tauto

def eightCNFProps (e : Nat → Prop) (i : Nat) : Prop := match i with
'''
for i in range(1,29):s+=f'  | {i} => (e {i})\n'
for t in tri:
 es=[edge[e] for e in combinations(t,2)];c,i=flags[t]
 s+=f'  | {c} => ('+' ∧ '.join(f'(e {j})' for j in es)+')\n'
 s+=f'  | {i} => ('+' ∧ '.join(f'(¬e {j})' for j in es)+')\n'
s+='  | _ => False\n\n'
# Convert the earlier independently checked initial proofs to named cover failures.
import re
ps=[]
for pr in proofs:
 pr=re.sub(r'hf(\d+)',lambda m:f'(eightReject{m[1]} e hnot)',pr)
 pr=re.sub(r'\(b(\d+)=true\)',lambda m:f'(e {int(m[1])+1})',pr)
 ps.append(pr)
for j,ids in enumerate(parts):
 s+=f'def eightCNFPart{j} (p : Nat → Prop) : Prop :=\n  '+conjunction(ids)+'\n\n'
 s+=f'theorem eightCNFPart{j}_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :\n    eightCNFPart{j} (eightCNFProps e) := by\n  let p := eightCNFProps e\n  exact '+tree([ps[i] for i in ids])+'\n\n'
s+='theorem eightCNF_of_no_cover (e : Nat → Prop) (hnot : ¬eightPropSearch e) :\n    EightRup.EightCNF (eightCNFProps e) :=\n  '+tree([f'(eightCNFPart{j}_of_no_cover e hnot)' for j in range(len(parts))])+'\n\n'
s+='''theorem eightProp_true_of_cnf_unsat
    (hunsat : ∀ p : Nat → Prop, EightRup.EightCNF p → False)
    (e : Nat → Prop) : eightPropSearch e :=
  Classical.byContradiction fun hnot =>
    hunsat (eightCNFProps e) (eightCNF_of_no_cover e hnot)

end A403114
'''
(root/'A403114Lean/EightRupBridgeParts.lean').write_text(s)
print('Generated',len(used),'named rejected-cover implications and',len(parts),'CNF chunks.')
