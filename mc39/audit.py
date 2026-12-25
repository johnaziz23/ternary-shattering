"""MC39. Pure Python; 1,2,3. Exhaust all alternatives, not a preferred tie."""
from itertools import product
from functools import lru_cache
from random import Random

C=(1,2,3)
# 0,1 children; 2..7 controls a,b,d,p,q,r. Results 8..17.
mux=((0,2),(8,3),(1,5),(10,6),(11,7),(9,12),(13,4),(14,1),(0,13),(15,16))
# 0 input; 1..4 controls g,p,q,r. Results 5..9.
guard=((0,1),(5,2),(6,3),(7,4),(5,8))
def test(net,initial,stop=None):
    # Check every legal output tuple against graph edges on the whole prefix.
    m=len(initial)
    edges=[(m+i,x) for i,ab in enumerate(net[:stop]) for x in ab]
    out=set()
    for ext in product(C,repeat=len(edges)//2):
        row=initial+ext
        if any(row[a]==row[b] for a,b in edges):continue
        if stop is None:out.add(row[-1])
        else:
            a,b=net[stop];out.add(row[a]==row[b])
    assert out
    return frozenset(out)
def digits(w): return tuple(map(int,w))
sel=('111213','221111')
@lru_cache(None)
def route(x,y,side):
    return test(mux,(x,y)+digits(sel[side]))
@lru_cache(None)
def report(x,g):
    return test(guard,(x,g,1,1,1))
def local():
    pairs='111111 211111 231111 111111 111211 111111 111131 111111 111112 111111 211123 111113 211111 111113 211113 112111 211111 111113 223111 111113'.split()
    assert len(pairs)==2*len(mux)
    for i,w in enumerate(pairs):
        assert test(mux,(1,2)+digits(w),i//2)=={i%2==0}
    for i in range(len(guard)):
        assert all(any(test(guard,(3,)+v,i)=={want} for v in product(C,repeat=4)) for want in (True,False))
    for x in C:
        assert route(x,1,0)==route(1,x,1)=={x}
        if x!=3:assert test(guard,(3,x,3,3,x))=={x}
        assert report(x,1)=={1}
        a,b=report(x,2),report(x,3)
        print('input',x,'possible joint reports',sorted(product(a,b)))
        assert all(((i,j)==(1,1))==(x==1) for i,j in product(a,b))
    assert 1 in report(2,2) and 1 in report(3,3)
    print('20 selector and 10 guard witnesses; 6 routes; both single-rail deletions leak')
def layer(xs,j):
    # Off-path subtrees have all leaves forced to 1. Use the SAME
    # depth controls there as on the path to the selected index.
    def path(n,k):
        if n==1:return []
        m=n//2
        return [0]+path(m,k) if k<m else [1]+path(n-m,k-m)
    controls=path(len(xs),j)+[0]*(len(xs).bit_length())
    def tree(v,depth):
        if len(v)==1:return v[0]
        m=len(v)//2
        a=tree(v[:m],depth+1);b=tree(v[m:],depth+1)
        return frozenset().union(*(route(x,y,controls[depth]) for x in a for y in b))
    out=[]
    for g in (2,3):
        vs=[frozenset().union(*(report(x,g if i==j else 1) for x in dom)) for i,dom in enumerate(xs)]
        out.append(tree(vs,0))
    return out
def run(xs,address,b):
    doms=[[frozenset([x])] for x in xs]
    while len(doms)>1:
        address,j=divmod(address,b)
        doms=[sum((layer(col,j) for col in zip(*doms[i:i+b])),[]) for i in range(0,len(doms),b)]
    return doms[0]
def bounds(xs,address,b):
    # Each vector represents min/max numbers of non-1 outputs for
    # the three possible input colours to one shared branching point.
    costs=[(0,0),(1,1),(1,1)]
    digits=[]
    n=len(xs)
    while n>1:
        n//=b;address,j=divmod(address,b);digits.append(j)
    for j in reversed(digits):
        nxt=[]
        for x in C:
            inputs=[C]*b;inputs[j]=(x,)
            left,right=layer(inputs,j)
            prices=[(costs[l-1][0]+costs[r-1][0],costs[l-1][1]+costs[r-1][1])
                    for l,r in product(left,right)]
            nxt.append((min(a for a,_ in prices),max(a for _,a in prices)))
        costs=nxt
    # compute selected input index from actual path
    return costs[xs[sum(j*b**i for i,j in enumerate(digits))]-1]
def brute2(xs,j):
    # Independent cross-check on four inputs, two layers.
    pairs=[list(product(*layer([(x,) for x in xs[i:i+2]],j%2))) for i in (0,2)]
    counts=set()
    for a,b in product(*pairs):
        sides=[layer([(x,),(y,)],j//2) for x,y in zip(a,b)]
        for v in product(*sides[0],*sides[1]):
            counts.add(sum(c!=1 for c in v))
    return min(counts),max(counts)
def check(xs,j,b):
    lo,hi=bounds(xs,j,b)
    if b==2 and len(xs)==4:assert (lo,hi)==brute2(xs,j)
    if xs[j]==1:assert hi==0
    else:assert lo>=1
    d=run(xs,j,b)
    if xs[j]==1:assert all(s=={1} for s in d)
    return lo,hi
def grow():
    example=[2,1,1,1]
    assert all(1 in s for s in run(example,0,2))
    print("independent colours falsely admit all 1; exact min/max non-1:",check(example,0,2))
    n=0
    for b,d in [(2,2),(3,1),(4,1),(5,1)]:
        for xs in product(C,repeat=b**d):
            for j in range(len(xs)):
                check(xs,j,b);n+=1
    print(n,'small exhaustive ternary word/address tests')
    rng=Random(3901)
    for d in range(1,6):
        b=8;N=b**d
        xs=[rng.choice(C) for _ in range(N)]
        for x in C:
            j=rng.randrange(N);xs[j]=x;check(xs,j,b)
        print('depth',d,'pins',2+44*d,'data',N,'reports',2**d,'log2 n lower',4**d)
if __name__=='__main__':
    assert __debug__
    local();grow()
