from itertools import product
C=(1,2,3)
def net(n):
    return [('X','a','u'),('u','b','v')]+[('Y' if i==0 else str(i-1),chr(112+i),str(i)) for i in range(n)]+[('v',str(n-1),'U'),('U','d','w'),('w','Y','V'),('X','U','W'),('V','W','D')]
def ev(n,t,x,y,test=None):
    q=[dict(zip('abd'+'pqr'[:n],t),X=x,Y=y)]
    for a,b,c in net(n):
        if c==test:return {d[a]==d[b] for d in q}
        q=[d|{c:v} for d in q for v in C if v!=d[a] and v!=d[b]]
    return {d['D'] for d in q}
if __name__=='__main__':
 for n in range(1,4):
    ts=list(product(C,repeat=3+n))
    for x,y in [(1,1),(1,2)]:
        missing=[]
        for a,b,c in net(n):
            for tri in [True,False]:
                if not any(ev(n,t,x,y,c)=={tri} for t in ts):missing.append((c,tri))
        print(n,x,y,missing)
    for p in [0,1]:
        ok=[t for t in ts if all(ev(n,t,*((x,1) if not p else (1,x)))=={x} for x in C)]
        print(p,len(ok),ok[:3])
