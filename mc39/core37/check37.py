"""MC37: finite checks of proof steps. No solver or third-party libraries."""
from itertools import product
from random import Random
from mux import net,ev
C={1,2,3}
def br(x,y):
    assert x!=y,(x,y)
    return 6-x-y
def path(x,ps):
    for t in ps: x=br(x,t)
    return x
def steer(x,y):
    m=min(C-{x,y})
    return (br(x,m),br(m,y))
def poss(xs,ys):
    return {v for x in xs for y in ys for v in C-{x,y}}
def guard(y,g,p=1,q=1,r=1):
    out=set()
    for t in C-{y,g}:
        v={t}
        for z in (p,q,r):v=poss(v,{z})
        out |= poss({t},v)
    return out
def dig(s):return tuple(map(int,s))
LR=[dig('111213'),dig('221111')]
def finite():
    ws='111111 211111 231111 111111 111211 111111 111131 111111 111112 111111 211123 111113 211111 111113 211113 112111 211111 111113 223111 111113'.split()
    assert len(ws)==2*len(net(3))==20
    for i,(_,_,z) in enumerate(net(3)):
        for e in (0,1):assert ev(3,dig(ws[2*i+e]),1,2,z)=={not e}
    for x in C:
        assert ev(3,LR[0],x,1)==ev(3,LR[1],1,x)=={x}
        assert guard(x,1)=={1}
        for b in {2,3}:
            if x!=b:assert guard(x,b)==({1} if x==1 else {2,3})
    assert guard(3,1,3,3,1)=={1} and guard(3,2,3,3,2)=={2}
    for x,y in product(C,repeat=2):assert path(x,steer(x,y))==y
    print("20 mux witnesses, 6 routes, guard and calibration passed")
def even(x):return 2*x+(x.bit_count()&1)
def last(x,y):return (x^y).bit_length()-1
def code(x,j):return ((x % (2<<j)).bit_count()%2,(x>>j).bit_count()%2)
def paint(n,j,perm):
    return [perm[1]]*j+[perm[3]]+[perm[2]]*(n-j-1)
def read(w,j,A,perm):
    z=perm[2 if code(w,j)[0] else 3]
    x=path(z,(a for h,a in enumerate(A) if w>>h&1))
    assert x==perm[1 if code(w,j)[1] else 3]
    return z,x
def bank(u,v,n,first,second):
    j=last(u,v)
    a=1 if code(u,j)[1] else 3
    perm={a:first,4-a:second,2:br(first,second)}
    A=paint(n,j,perm)
    l,x=read(u,j,A,perm); r,y=read(v,j,A,perm)
    assert l==r and (x,y)==(first,second)
    return j,A,perm
def tree(a,b):
    if b-a==1:return a
    m=(a+b)//2
    return (tree(a,m),tree(m,b))
def switches(t,active):
    if isinstance(t,int):
        return [] if active==t else None
    for side,child in enumerate(t):
        rest=switches(child,active)
        if rest is not None:return [side]+rest
    return None
def route(t,settings,ls,depth=0):
    if isinstance(t,int):return ls[t]
    l,r=t
    sel=settings[depth] if depth<len(settings) else 0
    i=route(l,settings,ls,depth+1);j=route(r,settings,ls,depth+1)
    return set().union(*(ev(3,LR[sel],x,y) for x in i for y in j))
def checksum(p):
    x=0
    for a in p:x^=a
    return x
def trial(U,V,W,s,P,Q,m,L,a,negative=False):
    # U,V,W are the active block; idle histories unconstrained.
    t=len(U)-1; b=len(P)
    j=last(U[s],V[s])
    assert j==last(U[s],W[s]) and U[s+1:]==V[s+1:]==W[s+1:]
    data=bank(V[s],U[s],m,1,3)
    sched=bank(P[a][s],Q[a][s],L+1,3,2)
    tag=bank(checksum(P[a]),checksum(Q[a]),L+1,3,2)
    idle=[]
    for i in range(b):
        if i==a:idle.append(None);continue
        assert P[i]==Q[i]
        _,x=read(checksum(P[i]),*tag)
        g=br(x,5-x)
        idle.append(set().union(*(guard(y,g) for y in C)))
        assert idle[-1]=={1}
    allowed=[]
    for z,H,ps in [(0,V,P[a]),(1,W,Q[a])]:
        st=2; y=2 if s%2==0 else 1
        # Give the centre every colour except 1 at the split, even
        # those that might be impossible to reach via its prefix.
        rel={2:{2},3:{3}}
        for i,w in enumerate(H):
            seed,x=read(w,*data)
            assert (seed,x)==read(V[i],*data)
            tail=(2,2) if i==s else steer(x,1)
            probe=br(path(x,tail),st)
            if i==s:
                assert y==2 and br(path(read(U[s],*data)[1],tail),st)==1
            y=br(y,probe)
            if i==s:assert y==1
            if i>s:rel={v:poss(ds,{probe}) for v,ds in rel.items()}
            if i<t:
                seed,raw=read(ps[i],*sched)
                h,k=(3,1) if i==s else (1,5-raw)
                st=br(br(st,h),br(raw,k))
                assert st==(2 if i<s else 3-z)
        g=br(read(checksum(ps),*tag)[1],1)
        assert g==probe==2+z
        if negative and z:g=2
        def report(x):
            idle[a]=guard(x,g)
            root=tree(0,b)
            result=route(root,switches(root,a),idle)
            assert result==idle[a]
            return result
        opp=report(y)
        allowed.append({v for v in rel if any(report(x)&opp for x in rel[v])})
    if not negative:assert allowed==[{2},{3}],allowed
    return allowed[0]&allowed[1]
def small():
    H=list(product([0,3,5,6],repeat=2))
    count=leaks=0
    for u,v,w in product(H,repeat=3):
        if u==v or u==w:continue
        s=int(u[1]!=v[1]); j=last(u[s],v[s])
        if u[s+1:]!=w[s+1:] or last(u[s],w[s])!=j:continue
        if any(code(v[i],j)!=code(w[i],j) for i in range(s+1)):continue
        for p in product((0,3),repeat=2):
            q=list(p);q[s]^=3
            a=count%2;P=[(0,3)]*2;Q=P.copy();P[a]=p;Q[a]=tuple(q)
            args=(*[h+(0,) for h in (u,v,w)],s,P,Q,3,1,a)
            trial(*args)
            leaks+=bool(trial(*args,negative=True));count+=1
    print("small local collisions excluded",count,"fixed tag leaks",leaks)
def grow():
    rng=Random(37001)
    for t in (1,2,4,8,16,32,64,128,256):
        b=3*t+1;m=10*t+1
        L=(2*b*(m-1)*(4**t-1)//3-1).bit_length()
        k=m+2*L+6*(t+1)+1+3*b+2+6*(b-1).bit_length()
        for s in sorted({0,t//2,t-1,rng.randrange(t)}):
            a=rng.randrange(b)
            U=[even(rng.getrandbits(m-1)) for _ in range(t)]+[0]
            V=[even(rng.getrandbits(m-1)) for _ in range(s+1)]+U[s+1:]
            if U[s]==V[s]:V[s]^=3
            j=last(U[s],V[s]);W=V.copy()
            for i in range(s+1):
                if j>=2: W[i]^=even(rng.getrandbits(j-1))
                if i<s and j+2<m: W[i]^=even(rng.getrandbits(m-j-2))<<(j+1)
            P=[[even(rng.getrandbits(L)) for _ in range(t)] for _ in range(b)]
            Q=[p[:] for p in P];Q[a][s]^=even(rng.randrange(1,1<<L))
            trial(U,V,W,s,P,Q,m,L,a)
        print("levels",t,"blocks",b,"pins",k,"log2 lower",b*t*(m-1)-1)
if __name__=='__main__':
    assert __debug__
    finite();small();grow()
