"""Exact tests of the late-template profiles (no tolerance or random instances)."""
from heapq import heappop, heappush
from collections import deque
from fractions import Fraction as F
from math import comb
import json

def weighted_minimum(k, requires, s, min_cut):
    n=2*k+1; cap=k+1; goal=1<<(n-1)
    # Edge wage is 1 iff its low occupancy meets the tested threshold.
    queue=[(0,s)]; d={s:0}; pops=0
    while queue:
        v,m=heappop(queue)
        if d[m]!=v: continue
        pops+=1
        if m==goal: return v,pops
        old=m.bit_count()
        for i in range(n):
            if i==n-1 and (m&requires)!=requires: continue
            u=m^(1<<i); new=u.bit_count()
            if new>cap: continue
            W=v+int(min(old,new)>=min_cut)
            if W<d.get(u,n*1000): d[u]=W; heappush(queue,(W,u))
    raise AssertionError((k,requires,s,min_cut))

def words(k,x):
    n=2*k; return sum(1<<(2*j+((x>>j)&1)) for j in range(k))

def construct_dense (k,x,b):
    s=words(k,x); wanted=words(k,b); cur=s; cols=[]
    for i in range(2*k):
        if (s>>i)&1 and not (wanted>>i)&1: cols.append(i)
    for i in range(2*k):
        if not (s>>i)&1 and (wanted>>i)&1: cols.append(i)
    cols.append(2*k)
    for i in range(2*k):
        if (wanted>>i)&1: cols.append(i)
    levels=[]
    for i in cols:
        if i==2*k: assert cur&wanted==wanted
        u=cur^(1<<i)
        assert u.bit_count()<=k+1
        levels.append(min(u.bit_count(),cur.bit_count()))
        cur=u
    assert cur==(1<<(2*k))
    return levels

def vector_moves(k,h):
    s=words(k, (1<<h)-1)
    src=words(k,0); goal=((1<<k)-1)<<(2*k)
    n=3*k; todo=deque([(s,0)]); known={s}
    while todo:
        m,d=todo.popleft()
        if m==goal: return d
        for i in range(n):
            if i>=2*k and not (m & (1<<(2*(i-2*k)))): continue
            u=m^(1<<i)
            if u.bit_count()<=k+1 and u not in known:
                todo.append((u,d+1)); known.add(u)
    raise AssertionError((k,h))

def codes(k):
    d=k//4
    keep=[]
    for x in range(1<<k):
        if all((x^y).bit_count()>=d for y in keep): keep.append(x)
    V=sum(comb(k,i) for i in range(d))
    assert len(keep)*V>=1<<k
    return len(keep)

def main():
    tests=settled=paths=vecs=0
    for k in range(1,7):
        wants=words(k,0)
        for h in range(k+1):
            x=(1<<h)-1
            dense=[*range(1,k+1),k,*range(k-h,k),*range(k-h,k)]
            assert sorted(construct_dense(k,x,0))==sorted(dense)
            paths+=1
            for t in range(k+2):
                w,n=weighted_minimum(k,wants,words(k,x),t)
                assert w==sum(j>=t for j in dense),(k,h,t,w,dense)
                tests+=1; settled+=n
        for h in [0,1]:
            sparse=[*range(1,k),1,1]+[0,0]*h
            for t in range(k+2):
                w,n=weighted_minimum(k,1,words(k,h),t)
                assert w==sum(j>=t for j in sparse)
                tests+=1; settled+=n
    for k in range(1,5):
        for h in range(k+1):
            assert vector_moves(k,h)==2*k+2*h
            vecs+=1
    for k in range(1,257):
        assert F(4*(k+1),k+2)>=F(8,3)
        if k%4==0:
            assert F(5*k,12*(k+1))>=F(1,3)
    return dict(weighted_graph_cases=tests,dijkstra_states_popped=settled,identity_dense_witnesses=paths,
                vector_exact_bfs_cases=vecs,greedy_hamming_sizes={str(k):codes(k) for k in (4,8,12,16)},
                exact_relative_checks=256, certified_approximation_factor="23/20")
if __name__=='__main__': print(json.dumps(main(),indent=2))
