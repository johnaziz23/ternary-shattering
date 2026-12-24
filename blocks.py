from itertools import product
C=(1,2,3)
def options(i,j):
    if i==j:return [(x,x) for x in C]
    return [((3 if i else 1),(3 if j else 1))]
def paths(u,v):
    R={(2,2):[]}
    for i,j in zip(u,v):
        T={}
        for (x,y),p in R.items():
            for a,b in options(i,j):
                if x!=a and y!=b:T[x^a,y^b]=p+[(a,b)]
        R=T
        if not R:break
    return R.get((2,2))
def graph(n):
    from networkx import Graph
    g=Graph()
    for u in product([0,1],repeat=n):
        g.add_node(u)
        for v in list(g):
            if v!=u and paths(u,v):g.add_edge(u,v)
    return g
if __name__=='__main__':
    import networkx as nx
    from math import log2
    for n in range(2,9):
        g=graph(n)
        f=nx.complement(g)
        p=nx.coloring.greedy_color(f,'DSATUR')
        print(n,len(g.edges),max(p.values())+1,log2(max(p.values())+1)/n,max(map(len,nx.find_cliques(g))),flush=True)
