"""Stacked forcing. Terminal colours 1,2,3. Mask bit zero is read first."""
from itertools import product
C={1,2,3}
def even(i):return 2*i+i.bit_count()%2
def last(x,y):return (x^y).bit_length()-1
def tag(x,j):
    return ((x%(2<<j)).bit_count()%2,(x>>j).bit_count()%2)
def pivot(x,j):
    a,b=tag(x,j)
    return (2 if a else 3,1 if b else 3)
def paint(m,j):
    return [1]*j+[3]+[2]*(m-1-j)
def two(x,y):
    mid=min(C-{x,y})
    return [x^mid,mid^y]
def selector(l,i,u,h=None,v=None):
    # l+1 input bits plus seed; index i is encoded by an even mask
    if h is None:
        return [next(iter(C-{u}))]*(l+1)+[u]
    j=last(even(i),even(h))
    seed,a=pivot(even(i),j)
    other,b=pivot(even(h),j)
    assert seed==other and a!=b and u!=v
    perm={a:u,b:v,a^b:u^v}
    return [perm[x] for x in paint(l+1,j)+[seed]]
def widths(l,r):
    return (l,)*r if isinstance(l,int) else tuple(l)
def layout(m,r,l):
    return m+1+5*r+sum(widths(l,r))
def layer(m,l,i):
    return m+1+5*i+(i*l if isinstance(l,int) else sum(l[:i]))
from pathlib import Path
from blocks import paths
classes=[list(map(int,line.split())) for line in Path(__file__).with_name('pack9.txt').read_text().splitlines()]
index={x:i for i,cls in enumerate(classes) for x in cls}
def bits(x):return tuple(map(int,format(x,'09b')))
def records(t):return (1<<(t+t%9))*77**(t//9)
def signature(W,s,j):
    tags=[tag(w,j) for w in W[:s]]
    P=tuple(t[0] for t in tags)
    Q=tuple(t[1] for t in tags)
    rem=s%9
    return P,Q[:rem],tuple(index[sum(Q[h+i]<<(8-i) for i in range(9))] for h in range(rem,s,9))
def program(V,T,s,j):
    n=s%9
    start,*colors=desired(n,2)
    for h in range(n,s,9):
        u,v=[tuple(tag(w,j)[1] for w in W[h:h+9]) for W in (V,T)]
        colors.extend(a for a,b in paths(u,v))
    return start,colors
def desired(s,goal):
    # Y0 and s probe colours forcing Y_s (after s joins) to goal
    y=goal;out=[]
    for _ in range(s):
        x=min(C-{y});out.append(x);y^=x
    return [y]+out[::-1]
def certificate(m,l,U,V,p,T=None,q=None):
    # collision U,V at p and (unless split last) U,T at q
    r=len(U);sizes=widths(l,r);s=max(i for i in range(r) if U[i]!=V[i])
    j=last(U[s],V[s])
    if s+1<r:
        assert p[:s+1]==q[:s+1] and all(x!=y for x,y in zip(p[s+1:],q[s+1:]))
        assert T[s+1:]==U[s+1:] and T[s]!=U[s] and last(U[s],T[s])==j
        assert signature(V,s,j)==signature(T,s,j)
    # center's split probe c; opponent's d. Opponent previous value 2.
    c=pivot(V[s],j)[1];d=pivot(U[s],j)[1]
    assert {c,d}=={1,3}
    if s==r-1:T=V
    y0,colors=program(V,T,s,j)
    L=paint(m,j)+[y0]
    for i in range(r):
        l=sizes[i]
        seed,x=pivot(V[i],j)
        if i<s and tag(V[i],j)!=tag(T[i],j):
            tail=[2,2];control=selector(l,p[i],2)
        elif i<s:
            a=min(C-{colors[i]})
            tail=two(x,a^colors[i]);control=selector(l,p[i],a)
        elif i==s:
            tail=[2,2];control=selector(l,p[i],2)
        else:
            # same pre-control c, alias d gives 2, alias 2 gives d
            tail=two(x,c);control=selector(l,p[i],d,q[i],2)
        L.extend([seed]+tail+control)
    return L
def replay(G,X,L):
    D=[set(C) for _ in G]
    stack=list(zip(X,L,strict=True))
    while stack:
        u,c=stack.pop()
        if c not in D[u]:return True
        D[u]={c}
        for v in G[u]:
            if c in D[v]:
                D[v].remove(c)
                if not D[v]:return True
                if len(D[v])==1:stack.append((v,next(iter(D[v]))))
    return False
def params(r):
    m=1+(records(r*r)-1).bit_length()
    l=[0];bound=1
    for t in range(r-1):
        bound=max(bound,records(t))
        l.append((2*m*(r-1)*bound-1).bit_length())
    return m,r,l
def extract(G,X):
    """Returns terminal prescription, or None if bound inapplicable."""
    n=len(G);r=2
    while True:
        m,r,l=params(r)
        if 2**(r*(m-1)-1)>n:break
        r+=1
    K=layout(m,r,l)
    if len(X)<K:return None
    return extract_at(G,X,m,r,l)
def extract_at(G,X,m,r,l):
    n=len(G);k=layout(m,r,l)
    sizes=widths(l,r)
    assert len(sizes)==r and min(sizes)>=0 and list(sizes)==sorted(sizes)
    assert 2*sum(m*records(i)*(1<<(sizes[-1]-sizes[i+1])) for i in range(r-1))<=1<<sizes[-1]
    assert len(X)>=k and (1<<(r*(m-1)))>2*n
    class Stop(Exception):pass
    def fail(L):
        assert replay(G,X[:k],L)
        raise Stop(L+[1]*(len(X)-k))
    def join(u,v,make):
        if u==v or v in G[u]:fail(make(u==v))
        return min(G[u]&G[v])
    def chain(seed,seq):
        u=X[seed]
        for h,b in enumerate(seq):
            def bad(same):
                L=[1]*k;L[seed]=2
                if not same:L[b]=2+(h&1)
                return L
            u=join(u,X[b],bad)
        return u
    def endpoint(i,w,z):
        a=layer(m,sizes,i);l=sizes[i]
        raw=chain(a,[h for h in range(m) if w>>h&1]+[a+1,a+2])
        flag=chain(a+4+l,[a+3+h for h in range(l+1) if even(z)>>h&1])
        def bad(same):
            L=[1]*k;L[a]=2
            L[a+3:a+5+l]=selector(l,z,1 if same else 2)
            return L
        return join(raw,flag,bad)
    def work():
        masks=list(map(even,range(1<<(m-1))))
        saved={}
        for p in product(*(range(1<<d) for d in sizes)):
            E=[{w:endpoint(i,w,p[i]) for w in masks} for i in range(r)]
            found={}
            for U in product(masks,repeat=r):
                y=X[m]
                for i,w in enumerate(U):
                    def bad(same):
                        L=[1]*k;L[m]=2
                        for t in range(i+1):
                            a=layer(m,sizes,t);ll=sizes[t]
                            col=(2+(i&1)) if t==i and not same else 1
                            h=min(C-{col})
                            L[a:a+5+ll]=[2]+two(2,h^col)+selector(ll,p[t],h)
                        return L
                    y=join(y,E[i][w],bad)
                if y not in found:
                    found[y]=U;continue
                V=found[y]
                s=max(i for i in range(r) if U[i]!=V[i])
                if s==r-1:fail(certificate(m,l,U,V,p))
                j=last(U[s],V[s])
                key=(U,s,j,signature(V,s,j),p[:s+1],tuple(x^p[s+1] for x in p[s+2:]))
                if key in saved:
                    T,q=saved[key];fail(certificate(m,l,U,V,p,T,q))
                saved[key]=V,p
        raise AssertionError('counting contradiction')
    try:work()
    except Stop as e:return e.args[0]
