from stack import *
from random import Random
from time import perf_counter

def check(U,V,p,m,l,T=None,q=None,broken=False):
    # Construct unrolled wiring, share only terminals and center through split.
    r=len(U);sizes=widths(l,r);N=layout(m,r,l);G=[set() for _ in range(N)]
    def join(u,v):
        w=len(G);G.append({u,v})
        G[u].add(w);G[v].add(w)
        return w
    def path(y,R):
        for v in R:y=join(y,v)
        return y
    s=max(i for i in range(r) if U[i]!=V[i])
    labels=certificate(m,l,U,V,p,T,q)
    def P(w,i,b):
        off=layer(m,sizes,i);l=sizes[i]
        raw=path(off,[j for j in range(m) if w&(1<<j)]+[off+1,off+2])
        mask=2*b+bin(b).count('1')%2
        flag=path(off+l+4,[off+3+j for j in range(l+1) if mask&(1<<j)])
        return join(raw,flag)
    def walk(u,H,R,lo,hi):
        for i in range(lo,hi):u=join(u,P(H[i],i,R[i]))
        return u
    center=walk(m,U,p,0,s+1)
    for H,R in [(V,p)]+([] if s==r-1 else [(T,q)]):
        root=center if not broken or R==p else walk(m,U,R,0,s+1)
        x=walk(root,U,R,s+1,r)
        y=walk(m,H,R,0,r)
        for v in G[y]:
            G[v].remove(y);G[v].add(x);G[x].add(v)
        G[y].clear()
    # Separate propagation implementation (no graph colours assumed globally).
    colors={u:c for u,c in enumerate(labels)}
    todo=list(colors);ban={}
    while todo:
        u=todo.pop()
        for v in G[u]:
            if v in colors:
                if colors[u]==colors[v]:return len(G)
            else:
                S=ban.setdefault(v,set());S.add(colors[u])
                if len(S)==2:
                    colors[v]=6-sum(S);todo.append(v)
    return 0
def exhaust():
    n=0
    for U,V in product(product((0,3),repeat=3),repeat=2):
        if U==V:continue
        s=max(i for i in range(3) if U[i]!=V[i])
        for p in product((0,1),repeat=3):
            q=tuple(x if i<=s else 1-x for i,x in enumerate(p))
            assert check(U,V,p,2,1,V,q)
            n+=1
    print('small collisions',n)
def make(r,m,l,s):
    def rand():return even(rng.getrandbits(m-1))
    U=[rand() for i in range(r)]
    V=[rand() for i in range(s)]+[U[s]]+U[s+1:]
    while V[s]==U[s]:V[s]=rand()
    T=V.copy()
    j=last(U[s],V[s])
    for i in range(s+1):
        # preserve even parity on each side, never change pivot
        if j>=2:T[i]^=even(rng.getrandbits(j-1))
        if i<s and m>j+2:T[i]^=even(rng.getrandbits(m-j-2))<<(j+1)
    p=[rng.getrandbits(d) for d in widths(l,r)]
    q=[v if i<=s else v^rng.randint(1,2**widths(l,r)[i]-1) for i,v in enumerate(p)]
    return U,V,p,m,l,T,q
def controls():
    for n in (20,80,256):
        for _ in range(30):
            G=[set() for i in range(n)]
            for i in range(1,n):
                for j in range(i):
                    if j==0 or rng.random()<.08:G[i].add(j);G[j].add(i)
            if n>=80:
                X=rng.sample(range(n),50)
                L=extract(G,X)
            else:
                X=rng.sample(range(n),20);L=extract_at(G,X,7,1,0)
            assert replay(G,X,L)
    print('hub controls',90)
rng=Random(2301)
def compressed(s):
    m=5;r=s+2;l=[0]*(s+1)+[2]
    p=[0]*r;q=p[:-1]+[3]
    def mask(P,Q):
        return (1 if Q else 3)+((P^Q)<<2)+(8 if P else 24)
    V=[];T=[]
    for i in range(s%9):
        x=mask(rng.randrange(2),rng.randrange(2));V.append(x);T.append(x)
    for _ in range(s//9):
        cls=rng.choice([c for c in classes if len(c)>1])
        a,b=rng.sample(cls,2)
        for x,y in zip(bits(a),bits(b)):
            h=rng.randrange(2);V.append(mask(h,x));T.append(mask(h,y))
    U=[0]*r;V.extend([6,0]);T.extend([6,0])
    return check(U,V,p,m,l,T,q)
def packing():
    assert len(classes)==77 and sorted(sum(classes,[]))==list(range(512))
    total=0
    for cls in classes:
        for a,b in product(cls,repeat=2):
            u,v=bits(a),bits(b)
            x=y=2
            for h,(p,q) in enumerate(paths(u,v)):
                if u[h]!=v[h]:assert p==1+2*u[h] and q==1+2*v[h]
                else:assert p==q
                assert x!=p and y!=q
                x,y=6-x-p,6-y-q
            assert x==y==2;total+=1
    print('verified ordered pairs',total)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    packing();exhaust();controls()
    # Same terminal labels. Only the shared centre through the split is changed.
    case=([6,3,0],[3,0,0],[1,0,1],3,1,[3,0,0],[1,0,0])
    assert check(*case)>0
    assert check(*case,broken=True)==0
    print("paired control: shared refuted; split not refuted by propagation")
    for n in [9,10,18,32,64,128,256,512]:
        sizes=[compressed(n) for _ in range(20)]
        assert min(sizes)>0
        print('earlier levels',n,'mixed tests 20, max vertices',max(sizes))
    for r in (8,16,32,64,128,256,512):
        m,_,l=params(r)
        assert 2*m*sum(records(i)*(1<<(l[-1]-l[i+1])) for i in range(r-1))<=1<<l[-1]
        print('r k exponent',r,layout(m,r,l),r*(m-1)-1)

    for _ in range(100):
        args=make(5,7,2,rng.randrange(4))
        assert check(*args)>0
    print("additional same-type collisions",100)
