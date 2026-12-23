#!/usr/bin/env python3
from itertools import product,combinations
from json import dumps

def dot(a,b,q):return sum(x*y for x,y in zip(a,b))%q
def solve(A,b,n,q):
    Z=[list(v)+[x] for v,x in zip(A,b)]
    for j in range(n):
        i=next((i for i in range(j,len(Z)) if Z[i][j]%q),None)
        if i is None:return None
        Z[j],Z[i]=Z[i],Z[j]
        d=pow(Z[j][j],-1,q);Z[j]=[d*x%q for x in Z[j]]
        for i in range(len(Z)):
            if i!=j:
                d=Z[i][j];Z[i]=[(a-d*b)%q for a,b in zip(Z[i],Z[j])]
    if any(z[-1]%q for z in Z[n:]):return None
    return [z[-1] for z in Z[:n]]
def T(cols):return list(map(list,zip(*cols)))

def compile_schedule(H,r,q):
    L=len(H)
    def w(t):return t%r
    last=[None]*r
    for t in range(L-r,L):last[w(t)]=H[t]
    h=[solve(T(last),z,r,q) for z in H]
    assert all(x is not None for x in h)
    scale=[1]*L
    al={}
    for t in reversed(range(L-r)):
        lam=solve(T(h[t+1:t+r+1]),h[t],r,q)
        assert lam is not None and all(lam)
        scale[t]=scale[t+r]*pow(lam[-1],-1,q)%q
        al[t]=lam
    b=[{} for _ in H]
    for t,lam in al.items():
        for u in range(t+1,t+r):
            s=w(t);assert s!=w(u) and s not in b[u]
            b[u][s]=scale[t]*lam[u-t-1]*pow(scale[u],-1,q)%q
            assert b[u][s]
    return b,[[a*g%q for a in row] for row,g in zip(h,scale)]
def enact(x,b,r,q):
    y=[0]*r;own=cross=0
    visited=set()
    for t,v in enumerate(x):
        j=t%r
        assert set(b[t])<=visited and j not in b[t]
        cross+=len(b[t]);own+=int(j in visited)
        new=((y[j] if j in visited else 0)+v+sum(y[o]*z for o,z in b[t].items()))%q
        y[j]=new
        visited.add(j)
    return y,own,cross
def fixture(L,r,q,projective=False):
    if projective:
        assert r==2 and L==q+1
        H=[[1,a] for a in range(q)]+[[0,1]]
    else:
        assert L<=q
        H=[[pow(a,k,q) for k in range(r)] for a in range(L)]
    sched,mat=compile_schedule(H,r,q)
    for i in range(L):
        val,own,cross=enact([int(i==j) for j in range(L)],sched,r,q)
        assert val==mat[i] and own==L-r and cross==(r-1)*(L-r)
    x=[(i+5)**2%q for i in range(L)]
    y,own,cross=enact(x,sched,r,q)
    n=0
    for k in range(r+1):
        for U in combinations(range(L),k):
            known=[i for i in range(L) if i not in U]
            side=[sum(mat[i][j]*x[i] for i in known)%q for j in range(r)]
            z=[(a-b)%q for a,b in zip(y,side)]
            cols=[[mat[i][j] for i in U] for j in range(r)]
            assert solve(cols,z,k,q)==[x[i] for i in U]
            n+=1
    return {"L":L,"r":r,"field":q,"own_reads":own,"cross_reads":cross,"mask_checks":n}

def exhaustive_two(L,q):
    # Normalize nonzero all input coefficients to 1; scaling single columns
    # cannot change independence or old-register read count. Globally relabel
    # physical slots so first writer is 0 and the second is 1.
    counts={}
    tail=list(product((0,1),range(1,q),range(q)))
    for b2 in range(q):
        for w in product(tail,repeat=L-2):
            sched=[(0,1,0),(1,1,b2)]+list(w)
            V=[[0]*L,[0]*L]
            for i,(s,a,b) in enumerate(sched):
                V[s]=[(a*x+b*y+int(k==i))%q for k,(x,y) in enumerate(zip(V[s],V[1-s]))]
            if all((V[0][i]*V[1][j]-V[0][j]*V[1][i])%q for i,j in combinations(range(L),2)):
                cost=L-2+sum(b!=0 for s,a,b in sched)
                counts[cost]=counts.get(cost,0)+1
    assert min(counts)==2*(L-2)
    return counts
if __name__=="__main__":
    cases=[fixture(3,2,2,True),fixture(4,2,3,True),fixture(6,3,7),
           fixture(8,4,11),fixture(9,6,11),fixture(5,5,7)]
    print(dumps({"exact_exhaustive_feasible_by_read_cost":{"GF2_L3":exhaustive_two(3,2),
        "GF3_L4":exhaustive_two(4,3),"GF5_L4":exhaustive_two(4,5)},
        "compiled_fixtures":cases,"total_actual_mask_recoveries":sum(x["mask_checks"] for x in cases)},indent=2))
