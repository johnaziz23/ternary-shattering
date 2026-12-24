if not __debug__:raise RuntimeError("Run with assertions enabled")
from itertools import product
from pathlib import Path
def meet(u,v,start):
    reach={(start,start)}
    for x,y in zip(u,v):
        probes=[(1+2*x,1+2*y)] if x!=y else [(i,i) for i in [1,2,3]]
        reach={(6-a-c,6-b-d) for a,b in reach for c,d in probes if a!=c and b!=d}
    return reach
groups=[[tuple(map(int,format(int(i),'09b'))) for i in l.split()] for l in Path('pack9.txt').read_text().splitlines()]
assert len(groups)==77 and sorted(sum(groups,[]))==list(product((0,1),repeat=9))
assert all((2,2) in meet(u,v,2) for g in groups for u in g for v in g)
for p,q in product(range(2),repeat=2):
    inputs=[1]*(2-q)+[3]*(p!=q)+[2]*(2-p)
    good=[]
    for seed in (1,2,3):
        a=seed
        for c in inputs:
            if a==c:break
            a=6-a-c
        else:good.append((seed,a))
    assert good==[(3-p,3-2*q)]
for i in [1,2,3]:
    assert not meet([0,1],[1,0],i)
print('partition, pivot uniqueness, and two-level obstruction checked')
