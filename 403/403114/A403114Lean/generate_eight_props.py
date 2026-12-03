from pathlib import Path
from itertools import combinations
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
for parts in partitions(list(range(8)),3):
 if sorted(map(len,parts)) in ([2,2,4],[2,3,3]):covers.append(parts)
pairs=list(combinations(range(8),2));edge={e:i+1 for i,e in enumerate(pairs)}
def ors(xs):return '('+' ∨ '.join(xs)+')'
def ands(xs):return '('+' ∧ '.join(xs)+')'
def blockprop(b):
 if len(b)==2:return None
 es=[edge[e] for e in combinations(b,2)]
 return ors([ands([f'(e {i})' for i in es]),ands([f'(¬e {i})' for i in es])])
chunks=[covers[i:i+16] for i in range(0,len(covers),16)]
s='''import A403114Lean.EightExpression
namespace A403114
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem bool_false_iff (b : Bool) : b=false ↔ ¬(b=true) := by
  cases b <;> decide
'''
for i,ch in enumerate(chunks):
 xs=[]
 for parts in ch:
  ps=[blockprop(b) for b in parts if len(b)>2]
  xs.append(ands(ps) if len(ps)>1 else ps[0])
 s+=f'\ndef eightPropBlock{i} (e : Nat → Prop) : Prop :=\n  '+ors(xs)+'\n'
 s+=f'''\ntheorem eightPropBlock{i}_bridge (g : BitVec 28) :
    expandedEightBlock{i} g=true ↔ eightPropBlock{i} (fun i => g.getLsbD (i-1)=true) := by
  simp only [expandedEightBlock{i},eightPropBlock{i},
    Bool.and_true,{'Bool.true_and,' if any(len(parts[0])==2 for parts in ch) else ''}Bool.or_not_self,Bool.or_false,
    Bool.or_eq_true_iff,Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false,
    bool_false_iff,Nat.reduceSub]
'''
s+='\ndef eightPropSearch (e : Nat → Prop) : Prop :=\n  '+ors([f'eightPropBlock{i} e' for i in range(31)])+'\n'
s+='''\ntheorem eightPropSearch_bridge (g : BitVec 28) :
    expandedEightCoverSearch g=true ↔ eightPropSearch (fun i => g.getLsbD (i-1)=true) := by
  simp only [expandedEightCoverSearch,eightPropSearch,Bool.or_eq_true_iff,
    Bool.false_eq_true,or_false,\n    '''+',\n    '.join(f'eightPropBlock{i}_bridge' for i in range(31))+''']

end A403114
'''
(root/'A403114Lean/EightProps.lean').write_text(s)
print('Generated 31 small Boolean-to-proposition bridges.')
