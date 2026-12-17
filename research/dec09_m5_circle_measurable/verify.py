"""Independent finite reflection graph and exact rational rotation-net checks."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd


def mirror(s,n,i):
    return (s-i)%n


def graph(n,a,b,keep=lambda i,j,k: True, allowed=None):
    allowed=set(range(n)) if allowed is None else allowed
    return {i:{j for k in (a,b)
               if (j:=mirror(k,n,i))!=i and j in allowed and keep(i,j,k)}
            for i in allowed}


def coloring(G):
    result={}
    diameter=0
    for u in sorted(G):
        if u in result: continue
        q=deque([u]); result[u]=0; D={u:0}
        while q:
            v=q.popleft()
            for w in sorted(G[v]):
                if w in result:
                    assert result[v]!=result[w]
                else:
                    result[w]=1-result[v]
                    D[w]=D[v]+1
                    q.append(w)
        diameter=max(diameter,max(D.values()))
    return result, diameter


def finite_rational():
    cases=0
    for n in range(1,43):
        for s,t in combinations(range(n),2):
            G=graph(n,s,t)
            col,_=coloring(G)
            assert len(col)==n
            pruned=graph(n,s,t,allowed={i for i in range(n) if i%3!=1})
            coloring(pruned)
            cases+=1
    orbit_max=[]
    for n,shift in [(41,17),(99,41),(239,99),(577,239)]:
        assert gcd(n,shift)==1
        # Remove a short independent marker arc (chosen away from both fixed axes).
        a,b=0,shift
        arc=set(range(n//8,n//8+max(1,n//30)))
        assert all(mirror(k,n,v) not in arc for v in arc for k in (a,b))
        Q=graph(n,a,b,allowed=set(range(n))-arc)
        mask,d= coloring(Q)
        assert all((mask|dict.fromkeys(arc,2))[u]!=(mask|dict.fromkeys(arc,2))[v]
                   for u,ns in graph(n,a,b).items() for v in ns)
        drop_near=lambda u,v,k: min((u-v)%n,(v-u)%n)>max(1,n//30)
        _,d2=coloring(graph(n,a,b,drop_near))
        orbit_max.append([n,d,d2])
    print(f"Rational mirrors: {cases:,} two-axis finite-cycle and induced-subgraph colorings")
    print("Illustrative coprime rotation grids [size, marker path, removed-near-edge path]:",orbit_max)


def finite_defect():
    n=10
    tested=0
    for bits in range(1,1<<n):
        f=[(bits>>i)&1 for i in range(n)]
        m=sum(f)
        shifts=[sum(f[i]!=f[(i+k)%n] for i in range(n)) for k in range(n)]
        L=shifts[1]
        assert sum(shifts)==2*m*(n-m)
        assert all(z<=L*min(k,n-k) for k,z in enumerate(shifts))
        for axis in range(n):
            M=[0]*4
            foldmask=[i for i in range(n) if min((i-mirror(axis,n,i))%n,
                                             (mirror(axis,n,i)-i)%n)<=2]
            for i in range(n):
                M[2*f[i]+f[mirror(axis,n,i)]]+=1
            assert M[0]==n-2*m+M[3]
            cap=len(foldmask)
            if n-cap<=2*m and all(f[i]!=f[mirror(axis,n,i)] or i in foldmask for i in range(n) if f[i]):
                assert M[3]<=cap and M[0]+M[3]<=3*cap
            tested+=1
    print(f"Exact defect/translation checks over finite binary circle partitions: {tested:,}")


def irrational_net_certificate():
    d=10**24
    lo=F(1414213562373095048801688,d)
    hi=lo+F(1,d)
    assert lo*lo<2<hi*hi
    # q0={0,pi/8}, q1={pi*(sqrt(2)-1)/2, pi*(sqrt(2)-1)/2+pi/8}
    sups=[]
    for L in (4,8,16,32):
        found=[]
        for off in (-F(1,8),F(0),F(1,8)):
            mid=((lo+hi)/2-1)/2+off
            for k in range(1,2048):
                points=sorted((j*mid)%1 for j in range(k+1))
                gap=max(b-a for a,b in zip(points,points[1:]+[points[0]+1]))
                true_dist_bound=gap/2+k*(hi-lo)/4
                if true_dist_bound<=F(1,8*L):
                    found.append(k)
                    break
            else:
                raise AssertionError("No certified net in preset range")
        sups.append([L,max(found),found])
    print("Certified irrational-net sizes [cut limit, max K, three cross separations]:",sups)


if __name__=="__main__":
    finite_rational()
    finite_defect()
    irrational_net_certificate()
