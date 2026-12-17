from functools import lru_cache
from itertools import permutations
from heapq import heappop,heappush
from math import isqrt,inf
from collections import Counter

@lru_cache(None)
def priced(alpha,lambda2,m2):
    return isqrt(2*alpha*(lambda2+m2)*10**12)

def co_graph(chains):
    # chains are (live weights, output bitmask, addition/removal coefficients).
    out=shift=0;weights=[];cc=[];dep=[]
    for w,goal,aa in chains:
        out|=goal<<shift
        for j,x in enumerate(w):
            weights.append(x);cc.append(aa[j])
            dep.append(0 if j==0 else 1<<(shift+j-1))
        shift+=len(w)
    return weights,dep,cc,out

def shortest(chains,cap,lambda2,park=0):
    w,p,alpha,goal=co_graph(chains)
    @lru_cache(None)
    def live(x):return park+sum(a for i,a in enumerate(w) if x>>i&1)
    dist={0:0};q=[(0,0)]
    while q:
        d,x=heappop(q)
        if d!=dist[x]:continue
        if x==goal:return d
        for j,a in enumerate(w):
            if x&p[j]!=p[j]:continue
            y=x^(1<<j)
            if live(y)>cap:continue
            new=d+priced(alpha[j][int(bool(x>>j&1))],lambda2,live(x)+live(y))
            if new<dist.get(y,inf):dist[y]=new;heappush(q,(new,y))
    return inf

def serial(chains,cap,l2):
    def val(perm):
        d=0;b=0
        for j in perm:
            m=chains[j];d+=shortest((m,),cap,l2,b)
            b+=sum(w for i,w in enumerate(m[0]) if m[1]>>i&1)
        return d
    return min(val(order) for order in permutations(range(len(chains))))

def rep(chains,ops):
    w,p,alpha,goal=co_graph(chains)
    occ=0;pk=0;mask=0;mm=[]
    for i in ops:
        assert p[i]&mask==p[i]
        s=occ+(w[i] if not (mask>>i&1) else -w[i])
        mask^=1<<i;mm.append(s+occ);occ=s;pk=max(pk,s)
    assert mask==goal
    return sorted(mm),pk

if __name__=="__main__":
    k=0
    for lens in ((1,2),(2,3),(3,3),(2,4),(1,2,3),(2,2,3),(1,2,2,3)):
        for flavor in range(3):
            mods=[]
            for j,n in enumerate(lens):
                # all temporary sizes >= this module's singleton output size.
                o=1+(j+flavor)%2
                w=tuple(o+(i+j+flavor)%3 for i in range(n-1))+(o,)
                alpha=tuple((1+(i+2*j+flavor)%5,1+(3*i+j+flavor)%7) for i in range(n))
                mods.append((w,1<<(n-1),alpha))
            full=sum(sum(m[0]) for m in mods)
            for cap in sorted({max(1,full//3),max(1,full//2),max(1,full-1),full}):
                for l2 in (0,1,7,123):
                    assert shortest(tuple(mods),cap,l2)==serial(tuple(mods),cap,l2)
                    k+=1
    print("all-state price integer-oracle serialization cases:",k)
    mixed=[0,1,0,3,4,3,2,5]; straight=[0,1,0,2,3,4,3,5]
    for h in (1,2):
        a=((h,1,1),6,((1,1),(1,1),(1,1)));mods=(a,a)
        hm,pm=rep(mods,mixed);hs,ps=rep(mods,straight)
        assert pm==4 and ps==h+3
        assert shortest(mods,3,0)==inf
        if h==2:
            assert serial(mods,4,0)==inf and shortest(mods,4,0)<inf
        print("temporary weight",h,"mixed/serial minima peak",pm,ps,"witness midpoints doubled",hm,hs)
    tests=0
    a=((1,1,1),6,((1,1),(1,1),(1,1)));mods=(a,a)
    hm,pm=rep(mods,mixed);hs,ps=rep(mods,straight)
    for cap in (4,5,6):
        for l2 in (0,1,2,7,23,123,1421,194456):
            em=sum(priced(1,l2,m) for m in hm);es=sum(priced(1,l2,m) for m in hs)
            assert shortest(mods,cap,l2)==em < es==serial(mods,cap,l2)
            tests+=1
    print("six-site unit witness full state oracles / strict gap:",tests)
