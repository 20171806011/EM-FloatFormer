from itertools import product,combinations
from math import ceil,log2
import json
def valid(d):
    D=set(d)
    return 2 in D and 3 in D and bool(D&{1,4})
def diff(x,y):return tuple((a-b)%5 for a,b in zip(x,y))
def plus(x,y):return tuple((a+b)%5 for a,b in zip(x,y))
def minus(x,y):return diff(x,y)
def basis_map(z):
    B=((2,3,1),(2,1,3),(3,2,1))
    return tuple(sum(t*b[j] for t,b in zip(z,B))%5 for j in range(3))
def undirected_edges(path):
    return {frozenset((a,b)) for a,b in zip(path,path[1:]+path[:1])}
def read_cycle(edges):
    links={}
    for e in edges:
        a,b=tuple(e);links.setdefault(a,[]).append(b);links.setdefault(b,[]).append(a)
    assert all(len(L)==2 for L in links.values())
    start=min(links);prev=None;cur=start;P=[]
    while True:
        P.append(cur)
        c=min(x for x in links[cur] if x!=prev)
        prev,cur=cur,c
        if cur==start:break
    assert len(P)==len(links)
    return P
def torus_cycle(n):
    if n==1:return [(x,) for x in range(5)]
    p=torus_cycle(n-1);M=len(p)
    ce=undirected_edges(p)
    E=set()
    for a in range(5):
        E|={frozenset((a,)+u for u in e) for e in ce}
    for a in range(4):
        i=a%2
        u,v=p[i],p[i+1]
        E.remove(frozenset(((a,)+u,(a,)+v)))
        E.remove(frozenset(((a+1,)+u,(a+1,)+v)))
        E.add(frozenset(((a,)+u,(a+1,)+u)))
        E.add(frozenset(((a,)+v,(a+1,)+v)))
    return read_cycle(E)
def minimum_switch(C):
    states={0:[(a,b) for a,b in product((0,1),repeat=2)],
            1:[(0,0),(0,1),(1,0)],
            2:[(1,0),(1,1)],
            3:[(0,1),(1,1)]}
    paths={(a,b,0,0) for a,b in states[C[0]]}
    for c in C[1:]:
        paths={(u,v,x+(a!=u),y+(b!=v)) for a,b,x,y in paths for u,v in states[c]}
    return min(max(x,y) for _,_,x,y in paths)
def main():
    C=[basis_map(z) for z in torus_cycle(3)]
    assert len(C)==len(set(C))==125
    assert all(valid(diff(x,y)) for x,y in zip(C,C[1:]+C[:1]))
    vals=[z for z in C if valid(z)]
    assert not any(valid(diff(x,y)) for x,y in combinations(vals,2))
    B=[(i,)+z for i in range(5) for z in C]
    assert len(B)==len(set(B))==625
    assert all(valid(diff(x[1:],y[1:])) for x,y in zip(B,B[1:]+B[:1]))
    debt=[]
    for n in range(1,8):
        M=max(minimum_switch(w) for w in product(range(4),repeat=n))
        assert M<=ceil((n-1)/2)+1
        debt.append(M)
    p=1/4
    h=-p*log2(p)-(1-p)*log2(1-p)
    u=(log2(125)+h+0.5)/4
    assert u<log2(5)
    print(json.dumps(dict(suffix_cycle=len(C),blowup_cycle=len(B),hard_chi=313,wrong_chi=315,
          minimum_switch_worst_small=debt,explicit_rho_1over32_upper=u),indent=2))
if __name__=='__main__':main()
