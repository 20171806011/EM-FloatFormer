"""Offline rational replay: independent finite state/experiment oracles."""
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
import json


def partitions(n,E,D):
    P=list(range(n))
    def find(x):
        while x!=P[x]:
            x=P[x]
        return x
    for e,(i,j) in enumerate(E):
        if not D>>e&1:
            P[find(i)]=find(j)
    return tuple(Counter(find(i) for i in range(n)).values())


def weighted_cut(n,E,b,rho):
    adj=[[] for _ in range(n)]
    for e,(i,j) in enumerate(E):
        adj[i].append((j,e))
        adj[j].append((i,e))
    def visit(i,par):
        R={1:(F(1),0)}
        for j,e in adj[i]:
            if j==par:
                continue
            C=visit(j,i)
            B={}
            def ins(s,z,d):
                B[s]=max(B.get(s,(F(-1),0)),(z,d))
            best=max(C.values())
            for s,(p,D) in R.items():
                ins(s,p*best[0]*rho[e],D|best[1]|1<<e)
                for t,(q,K) in C.items():
                    if s+t<=b:
                        ins(s+t,p*q,D|K)
            R=B
        return R
    v,D=max(visit(0,-1).values())
    assert max(partitions(n,E,D))<=b
    assert v==prod(r for e,r in enumerate(rho) if D>>e&1)
    return v,D


def small_trees(n):
    if n==2:
        yield ((0,1),)
        return
    for word in product(range(n),repeat=n-2):
        dg=Counter(word)
        E=[]
        used=set()
        for x in word:
            y=next(y for y in range(n) if dg[y]==0 and y not in used)
            E.append((x,y))
            dg[x]-=1
            used.add(y)
        E.append(tuple(set(range(n))-used))
        yield tuple(E)


def tree_tests():
    count=0
    for n in range(2,6):
        for E in small_trees(n):
            for b in range(1,n+1):
                for r in ((F(1,2),)*(n-1),
                          tuple(F(6+(e*13+i*29+j)%6,12) for e,(i,j) in enumerate(E))):
                    a,D=weighted_cut(n,E,b,r)
                    exact=max(prod(r[e] for e in range(n-1) if z>>e&1)
                              for z in range(1<<(n-1)) if max(partitions(n,E,z))<=b)
                    assert a==exact
                    count+=1
    return count


def arc(E,m):
    return [(i,j) if m>>e&1 else (j,i) for e,(i,j) in enumerate(E)]


def scc(n,edges):
    R=[{i} for i in range(n)]
    for i,j in edges:
        R[i].add(j)
    for k in range(n):
        for i in range(n):
            if k in R[i]:
                R[i]|=R[k]
    return {frozenset(j for j in R[i] if i in R[j]) for i in range(n)}


def grid_order(n,b,E,levels):
    grid=[x for x in product(levels,repeat=n) if all(x[i]<=x[j] for i,j in E)]
    start=(levels[0],)*n
    end=(levels[-1],)*n
    q=deque([(start,0)])
    seen={start}
    while q:
        x,t=q.popleft()
        if x==end:
            return t
        for y in grid:
            if y not in seen and sum(v!=w for v,w in zip(x,y))<=b:
                seen.add(y)
                q.append((y,t+1))
    return 999


def view_tests():
    count=0
    for n in (3,4):
        for E in small_trees(n):
            worlds=[arc(E,w) for w in range(1<<len(E))]
            # No enumeration of latent permutations: arbitrary plausible subsets
            # of orientations, not just the rectangular ones from honest erasures.
            choices=range(1,1<<len(worlds)) if n==3 else (1,2,6,11,21,129,255)
            for p in choices:
                union={edge for j,W in enumerate(worlds) if p>>j&1 for edge in W}
                components=scc(n,union)
                m=max(map(len,components))
                common=0
                for k,(i,j) in enumerate(E):
                    if ((i,j) in union)^((j,i) in union):
                        common|=1<<k
                assert sorted(map(len,components))==sorted(partitions(n,E,common))
                for b in range(1,n+1):
                    full=grid_order(n,b,union,(0,1,2))
                    binary=grid_order(n,b,union,(0,2))
                    assert full==binary and (full<999)==(m<=b)
                    count+=1
    return count


def schedules(n,E,b):
    out=set()
    for ts in product(range(n),repeat=n):
        if max(Counter(ts).values())<=b:
            p=mask=0
            for e,(i,j) in enumerate(E):
                if ts[i]!=ts[j]:
                    mask|=1<<e
                    if ts[i]>ts[j]:
                        p|=1<<e
            out.add((mask,p))
    return tuple(sorted(out))


def tails(H,d,lam):
    return sum(comb(H,k)*lam**k*(1-lam)**(H-k) for k in range(d,H+1))


def erasure(E,plans,H,lam,K):
    m=len(E)
    A=tuple(range(m))
    hull=None
    for menu in combinations(plans,min(K,len(plans))):
        @lru_cache(None)
        def opt(R,S,H):
            if any(R&T==T and S&T==P for T,P in menu):
                return F(1)
            if H==0:
                return F(0)
            return max(opt(R,S,H-1) if R>>e&1 else
                       (1-lam)*opt(R,S,H-1)+lam/2*(
                           opt(R|1<<e,S,H-1)+opt(R|1<<e,S|1<<e,H-1)) for e in A)
        v=opt(0,0,H)
        hull=v if hull is None else max(hull,v)
    return hull


def bsc(E,plans,H,a,K):
    m=len(E)
    A=tuple(range(m))
    hull=None
    for menu in combinations(plans,min(K,len(plans))):
        @lru_cache(None)
        def opt(R,S,H):
            now=max(prod(F(1,2) if not(R>>e&1) else
                         (a if P>>e&1==S>>e&1 else 1-a)
                         for e in A if T>>e&1) for T,P in menu)
            if H==0 or R.bit_count()==m:
                return now
            return max(now,max((opt(R|1<<e,S,H-1)+opt(R|1<<e,S|1<<e,H-1))/2
                               for e in A if not(R>>e&1)))
        v=opt(0,0,H)
        hull=v if hull is None else max(hull,v)
    return hull


def experiment_tests():
    ec=bc=0
    for n,E in ((3,((0,1),(1,2))),
                (4,((0,1),(1,2),(2,3))),
                (4,((0,1),(0,2),(0,3)))):
        for b in range(1,n):
            P=schedules(n,E,b)
            d=min(T.bit_count() for T,_ in P)
            for H in range(5):
                for K in (1,2,min(4,1<<d),1<<d):
                    g=erasure(E,P,H,F(2,3),K)
                    e=tails(H,d,F(2,3))*min(F(1),F(K,1<<d))
                    assert g==e
                    ec+=1
            for H in range(n):
                s=min(H,d)
                best=F(3,4)**s*F(1,2)**(d-s)
                assert bsc(E,P,H,F(3,4),1<<s)==best
                if s:
                    assert bsc(E,P,H,F(3,4),(1<<s)-1)<best
                bc+=1
    return dict(erasure_cases=ec,strict_bsc_label_cases=bc)


def equal_degrees():
    A=((0,2),(1,2),(0,3),(0,4),(1,5),(1,6))
    B=((0,1),(0,2),(2,3),(0,4),(1,5),(1,6))
    def dg(E):
        return sorted(Counter(v for e in E for v in e).values())
    assert dg(A)==dg(B)==[1,1,1,1,2,3,3]
    report=[]
    for E in (A,B):
        a,D=weighted_cut(7,E,2,(F(1,2),)*len(E))
        d=D.bit_count()
        report.append(dict(degree_sequence=dg(E),cuts=d,peak=2,
                           certified_success_4_reads_8_labels=str(tails(4,d,F(2,3))*min(F(1),F(8,1<<d))),
                           soft_bsc_two_reads=str(F(3,4)**2*F(1,2)**(d-2))))
    assert report[0]['cuts']==4 and report[1]['cuts']==3
    assert report[0]['certified_success_4_reads_8_labels']=='8/81'
    assert report[1]['certified_success_4_reads_8_labels']=='16/27'
    return report


def bayesian_endpoints():
    n=5
    E=((0,1),(1,2),(1,3),(3,4))
    k=F(1,16)
    levels=(F(1,4),F(3,4))
    def pair(a,b):
        return (1-b-k,b-a+k,k,a-k)
    def law(level):
        tbl=pair(level,level)
        def f(x):
            mass=(level if x&1 else 1-level)
            for i,j in E:
                v=(x>>i)&1
                mass*=tbl[2*v+((x>>j)&1)]/(level if v else 1-level)
            return mass
        p=tuple(f(x) for x in range(1<<n))
        assert sum(p)==1 and min(p)>0
        return p
    p,q=map(law,levels)
    c=min(a/b for a,b in zip(p,q))/2
    report=tuple(c*b/a for a,b in zip(p,q))
    assert all(0<l<1 for l in report)
    assert sum(a*l for a,l in zip(p,report))==c
    assert q==tuple(a*l/c for a,l in zip(p,report))
    count=0
    for w in range(1<<len(E)):
        modes=arc(E,w)
        for D,pr in zip(levels,(p,q)):
            for i,j in modes:
                assert sum(v for x,v in enumerate(pr) if x>>i&1 and not(x>>j&1))==k
            assert all(sum(v for x,v in enumerate(pr) if x>>i&1)==D for i in range(n))
        for xs in product(levels,repeat=n):
            ok=all(min(pair(xs[i],xs[j]))>=0 for i,j in modes)
            assert ok==all(xs[i]<=xs[j] for i,j in modes)
            count+=1
    return dict(joint_endpoint_vectors=2,supports=1<<len(E),intermediate_checks=count,
                report_probability=str(c),kappa=str(k))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('leave assertions enabled')
    print(json.dumps(dict(weighted_tree_dp=tree_tests(),scc_bfs=view_tests(),
                          reports=experiment_tests(),same_degrees=equal_degrees(),
                          positive_bayes=bayesian_endpoints()),indent=2))
