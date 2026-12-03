"""Generate candidate covers and small, kernel-checked expression bridges."""
from itertools import combinations
from pathlib import Path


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


def fold_right(items, op, terminal):
    result = terminal
    for item in reversed(items):
        result = f'({item} {op} {result})'
    return result


covers = []
for partition in partitions(list(range(8)), 3):
    if sorted(map(len, partition)) in ([2, 2, 4], [2, 3, 3]):
        covers.append(tuple(sum(1 << v for v in block) for block in partition))
assert len(covers) == 490
chunks = [covers[i:i + 16] for i in range(0, len(covers), 16)]
root = Path(__file__).resolve().parent
header = '''
namespace A403114

-- Large generated syntax needs no style linting; kernel checking is unchanged.
set_option linter.all false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

'''
s = 'import A403114Lean.EightCoverChecks\n' + header
for i, chunk in enumerate(chunks):
    s += f'def eightCandidatesBlock{i} : List MaskTriple8 := [\n'
    s += ',\n'.join('  (%d,%d,%d)' % p for p in chunk) + ']\n\n'
s += '/-- Candidate list only; no success claim for all graphs is asserted here. -/\n'
s += 'def eightCandidateCovers : List MaskTriple8 :=\n  '
s += fold_right([f'eightCandidatesBlock{i}' for i in range(len(chunks))], '++', '[]')
s += '''

def eightCoverSearch (g : BitVec 28) : Bool :=
  eightCandidateCovers.any (testCover8 g)

theorem eightCoverSearch_sound (g : BitVec 28) (h : eightCoverSearch g=true) :
    Colorable (graph8 g) 3 := by
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp h
  exact testCover8_sound g p hp

end A403114
'''
(root / 'A403114Lean/EightCandidates.lean').write_text(s)
pairs = list(combinations(range(8), 2))
s = 'import A403114Lean.EightCandidates\n' + header
for i, chunk in enumerate(chunks):
    used = sorted({m for p in chunk for m in p})
    s += f'def expandedEightBlock{i} (g : BitVec 28) : Bool :=\n'
    for mask in used:
        active = [j for j, (u, v) in enumerate(pairs) if mask >> u & 1 and mask >> v & 1]
        yes = fold_right([f'g.getLsbD {j}' for j in active], '&&', 'true')
        no = fold_right([f'(!g.getLsbD {j})' for j in active], '&&', 'true')
        s += f'  let h{mask} : Bool := ({yes} || {no});\n'
    tests = [f'((h{a} && h{b}) && h{c})' for a, b, c in chunk]
    s += '  ' + fold_right(tests, '||', 'false') + '\n\n'
    s += f'''theorem eightBlock{i}_eq_expanded (g : BitVec 28) :
    eightCandidatesBlock{i}.any (testCover8 g)=expandedEightBlock{i} g := by
  rfl

'''
s += 'def expandedEightCoverSearch (g : BitVec 28) : Bool :=\n  '
s += fold_right([f'expandedEightBlock{i} g' for i in range(len(chunks))], '||', 'false')
s += '\n\ntheorem eightCoverSearch_eq_expanded (g : BitVec 28) :\n'
s += '    eightCoverSearch g=expandedEightCoverSearch g := by\n'
s += '  simp only [eightCoverSearch,eightCandidateCovers,List.any_append,List.any_nil,\n    '
s += ',\n    '.join(f'eightBlock{i}_eq_expanded' for i in range(len(chunks))) + ']\n'
s += '  rfl\n\nend A403114\n'
(root / 'A403114Lean/EightExpression.lean').write_text(s)
print('Generated',len(covers),'candidates in',len(chunks),'checked expression blocks.')
