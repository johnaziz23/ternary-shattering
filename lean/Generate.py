"""Emit Lean proof inputs; the Lean kernel rechecks the supplied witnesses."""
from pathlib import Path
from itertools import product
import sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from blocks import paths
groups=[list(map(int,s.split())) for s in (root/'pack9.txt').read_text().splitlines()]
def bits(u):return tuple(map(int,format(u,'09b')))
def witness(u,v):return sum(a*4**i for i,(a,b) in enumerate(paths(bits(u),bits(v))))
head=(root/'lean'/'Header.txt').read_text()
out=[head]
for n,G in enumerate(groups):
    W=[witness(u,v) for u,v in product(G,repeat=2)]
    out.append(f'def row{n} : List Nat := {G}\n')
    out.append(f'theorem ok{n} : Good row{n} := by\n  exact certify row{n} {W} (by decide +kernel)\n')
out.append('def rows : List (List Nat) := ['+', '.join(f'row{i}' for i in range(len(groups)))+']\n')
out.append('theorem allRows : Every Good rows := by\n  exact '+''.join(f'.cons ok{i} (' for i in range(len(groups)))+'.nil'+')'*len(groups)+'\n')
out.append((root/'lean'/'Footer.txt').read_text())
(root/'lean'/'Certificate.lean').write_text(''.join(out))
