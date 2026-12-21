"""Independent integer evaluation of the recorded panels."""
from itertools import product
import numpy as np
from functools import lru_cache
D=10**15
Q=452635694307433
R=283617917258345
P=D**3+452635694307431**2*D+2*452635694307431*283617917258344**2
@lru_cache(None)
def rows(m,allg):
    n=1<<(2*m)
    v=tuple(tuple((j>>i)&1 for j in range(n)) for i in range(2*m))
    lits=((0,)*n,(1,)*n)+v+tuple(tuple(1-x for x in a) for a in v)
    f=set()
    for t,a,b in product(v,lits,lits):
        g=tuple(b[i] if t[i] else a[i] for i in range(n))
        if allg or (not g[0] and sum(g)):f.add(g)
    return sorted(f)
@lru_cache(None)
def mat(m,allg,l):
    gates=rows(m,allg)
    n=1<<m
    def word(w):return [sum(gates[i][j]<<s for s,i in enumerate(w)) for j in range(n*n)]
    xh=word(l[:m]);yh=word(l[m:])
    a=np.empty((n*n,n*n),dtype=object)
    t=[[Q**i*R**j*D**(4*m-i-j) for j in range(2*m+1)] for i in range(2*m+1)]
    for b,x,y,z in product(range(n),repeat=4):
        i=x.bit_count()+y.bit_count()
        j=(x^xh[b+n*y]).bit_count()+(y^yh[x+n*z]).bit_count()
        a[b*n+x,y*n+z]=t[i][j]
    return a
def check(m,allg,l):
    t=mat(m,allg,tuple(l[0]))
    for row in l[1:]:t=t@mat(m,allg,tuple(row))
    p=int(np.trace(t))
    b=(P*D)**(m*len(l))
    return p*10**12//b+1

jobs=[[2,4,384,700,False,31703],[2,9,192,300,False,31704],[3,3,48,430,False,31705],[3,6,32,240,True,31706]]
wins=[[[[20,6,66,42],[20,6,66,42],[20,6,66,42],[20,6,66,42]],[[7,7,27,6],[20,42,66,5],[20,38,66,28],[20,32,66,0]],[[0,0,27,27],[13,5,54,40],[19,4,59,32],[0,0,27,27]],[[59,19,32,16],[42,0,1,1],[19,27,65,6],[5,40,13,54]]],[[[20,6,66,42],[20,6,66,42],[20,6,66,42],[20,6,66,42],[20,6,66,42],[20,6,66,42],[20,6,66,42],[20,6,66,42],[20,6,66,42]],[[20,27,66,1],[0,0,27,27],[0,0,27,27],[0,0,27,27],[0,0,27,27],[20,5,63,35],[27,3,0,42],[10,10,27,6],[0,42,2,2]],[[19,3,59,32],[13,5,54,42],[20,5,63,32],[19,3,59,32],[13,5,54,40],[19,4,63,32],[19,3,63,32],[19,3,59,32],[13,0,63,27]],[[19,4,57,42],[27,6,10,37],[16,5,63,37],[16,3,63,42],[19,3,54,37],[16,5,54,37],[16,5,54,40],[20,4,63,37],[16,3,66,40]]],[[[82,36,10,280,210,142],[82,36,10,280,210,142],[82,36,10,280,210,142]],[[208,80,10,235,1,142],[52,36,52,109,210,0],[82,2,2,280,80,102]],[[80,26,7,269,195,116],[67,23,8,254,195,142],[67,32,10,245,201,139]],[[32,269,80,116,245,29],[1,135,1,109,6,109],[14,18,210,36,102,188]]],[[[12,12,6,171,171,143],[0,1,1,0,103,103],[83,11,0,281,0,211],[2,0,2,110,0,110],[2,0,2,110,0,110],[83,1,1,276,103,103]],[[2,37,2,110,211,110],[0,1,1,83,103,103],[281,1,11,0,103,143],[12,12,11,171,171,143],[12,37,79,179,211,103],[12,12,33,171,179,0]],[[33,10,1,24,246,187],[33,270,2,6,246,3],[2,22,276,173,103,189],[58,18,276,110,55,30],[83,136,197,281,27,110],[33,202,79,117,246,110]],[[33,10,1,24,246,187],[33,270,2,6,246,3],[2,22,276,173,103,189],[58,18,276,110,55,30],[83,136,197,281,27,110],[33,202,79,117,246,110]]]]

def shape(m,L,allg,l):
    assert len(l)==L and all(len(a)==2*m for a in l)
    n=m*L
    links=[set() for _ in range(2*n)]
    unary=True
    exact=True
    for i,row in enumerate(l):
        for j,k in enumerate(row):
            assert 0<=k<len(rows(m,allg))
            v=rows(m,allg)[k]
            s=[u for u in range(2*m) if any(v[p]!=v[p^(1<<u)] for p in range(len(v)))]
            assert len(s)<=3
            if len(s)==3:unary=False
            aim=(m+j)%(2*m)
            if any(v[p]!=((p>>aim)&1) for p in range(len(v))):exact=False
            node=n*(j>=m)+i*m+j%m
            for t in s:
                a=n*(j<m)+((i-(j<m))*m+t)%n
                links[node].add(a); links[a].add(node)
    used={0}; stack=[0]
    while stack:
        new=links[stack.pop()]-used
        used|=new;stack.extend(new)
    return not unary,len(used)==2*n,exact
scores=0
for i,((m,L,B,nrep,g,seed),Ls) in enumerate(zip(jobs,wins)):
    scores+=B*nrep*14*2*m*L*len(rows(m,g))
    for j,l in enumerate(Ls):
        a,c,exact=shape(m,L,g,l)
        if j&1:assert a
        if j&2:assert c
        s=check(m,g,l)
        if s>=10**12:assert exact
        print(i,j,1 if exact else f'< {s}/10^12',a,c,flush=True)
print('scored',scores)
