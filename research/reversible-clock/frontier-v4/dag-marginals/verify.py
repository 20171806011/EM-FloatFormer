"""Pure integer/rational certification of clean reversible DAG capacity returns."""
from heapq import heappop,heappush
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
import json

P=(0,1,3,4,8,24)
P_FAST_GAIN=(0,1,3,3,12,16,48,64,160,256)
Q=10**12
D=100

def edges(s,parents,cap):
    for i,p in enumerate(parents):
        if s&p == p:
            t=s^(1<<i)
            if t.bit_count()<=cap:
                yield t, min(s.bit_count(),t.bit_count()),i

def dij(parents,cap,w):
    n=len(parents); goal=1<<(n-1)
    dist={0:0}; prev={}; queue=[(0,0)]
    while queue:
        d,s=heappop(queue)
        if d!=dist[s]:continue
        for t,j,i in edges(s,parents,cap):
            z=d+w[j]
            if t not in dist or dist[t]>z:
                dist[t]=z; prev[t]=(s,i); heappush(queue,(z,t))
    # Lower distance proof: Bellman inequalities along every reachable allowed edge.
    assert dist[0]==0
    assert all(dist[t]<=d+w[j] for s,d in dist.items() for t,j,_ in edges(s,parents,cap))
    moves=[]; s=goal
    if s not in dist:return None,[],len(dist)
    while s:
        old,i=prev[s]; moves.append(i);s=old
    moves.reverse()
    s=0; cost=0; used={0}
    for i in moves:
        t,j,_=next(e for e in edges(s,parents,cap) if e[2]==i)
        assert t not in used
        used.add(t); s=t; cost+=w[j]
    assert s==goal and cost==dist[goal]
    return cost,moves,len(dist)

def box(parents,cap,deadline=D):
    n=len(parents)
    # All paths obey the free-clock lower bound independently of deadline.
    low=[isqrt(2*(2*j+1)*Q*Q) for j in range(n)]
    upper=[x+1 for x in low]
    assert all(a*a<=2*(2*j+1)*Q*Q<(a+1)*(a+1) for j,a in enumerate(low))
    l,_,s=dij(parents,cap,low)
    u,w,_=dij(parents,cap,upper)
    assert (l is None)==(u is None)
    if l is None:return None,[],s
    assert 0<=u-l<=(1<<n)-1
    # Each witness free clock is ≤sqrt(2) by m≥1/2.
    assert 2*len(w)**2<deadline**2
    return (l,u),w,s

def topological(n):
    candidates=[]
    for i in range(n):
        candidates.append([sum(1<<j for j in c) for k in range(3) for c in combinations(range(i),k)])
    for ps in product(*candidates):
        m=0
        for s in ps:m|=s
        if m==(1<<(n-1))-1:yield ps

def main():
    print("parents masks",list(P),"deadline",D,"denominator",Q)
    boxes=[]
    for m in range(1,7):
        z,w,s=box(P,m)
        boxes.append(z)
        print("M",m,"reachable",s,"energy numerator interval",z,"zero-based witness",w)
    a,b,c=boxes[3:6]
    low=2*b[0]-a[1]-c[1]; high=2*b[1]-a[0]-c[0]
    assert Q<low and high<2*Q
    print("later-gain minus earlier-gain numerator interval",(low,high))
    assert (b[0]-c[1])>Fraction(8,5)*(a[1]-b[0])
    print("later gain more than 8/5 of first gain")
    large=[]
    for m in (6,7,8):
        z,w,s=box(P_FAST_GAIN,m)
        large.append(z)
        print("10-node D=100 M",m,"energy numerator interval",z,"reachable",s,"moves",len(w))
    a,b,c=large
    assert b[0]-c[1]>6*(a[1]-b[0]) and a[0]>b[1]
    print("ten-node later gain more than six times first")
    for n in range(1,6):
        ng=0;triples=0; worst=None
        for p in topological(n):
            ng+=1
            e=[box(p,m)[0] for m in range(1,n+1)]
            for a,b,c in zip(e,e[1:],e[2:]):
                if a is None:continue
                triples+=1
                ub=2*b[1]-a[0]-c[0]
                assert ub<0
                worst=ub if worst is None else max(worst,ub)
        print("at n",n,"topological all-ancestor DAGs",ng,"feasible triples",triples,"largest upper endpoint",worst)
if __name__=="__main__":main()
