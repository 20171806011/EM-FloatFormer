"""Exact small oracles: all truth allocations, full adaptive trees, and a separate flow bound."""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
import json

def sums(E,w,nv):
    x=[0]*nv
    for (u,v),y in zip(E,w): x[u]+=y; x[v]+=y
    return tuple(x)

def rank(E,nv):
    p=list(range(nv)); c=nv
    def root(x):
        while p[x]!=x: x=p[x]
        return x
    for i,j in E:
        i,j=root(i),root(j)
        if i!=j: p[j]=i;c-=1
    return len(E)-nv+c

def maxflow(C,u,v):
    C=Counter(C); ans=0
    while True:
        prev={u:None}; stack=deque([u])
        while stack and v not in prev:
            a=stack.popleft()
            for (b,c),cc in C.items():
                if b==a and cc>0 and c not in prev: prev[c]=b;stack.append(c)
        if v not in prev:return ans
        z=v;q=float('inf')
        while z!=u:
            a=prev[z];q=min(q,C[a,z]);z=a
        z=v
        while z!=u:
            a=prev[z];C[a,z]-=q;C[z,a]+=q;z=a
        ans+=q

def interval(E,x,lo,hi,k):
    C=Counter()
    for i,(u,v) in enumerate(E):
        if i==k: continue
        C[u,v]+=hi[i]-x[i];C[v,u]+=x[i]-lo[i]
    u,v=E[k]
    return (x[k]-min(x[k]-lo[k],maxflow(C,u,v)),x[k]+min(hi[k]-x[k],maxflow(C,v,u)))

E=tuple((u,v) for u in range(2) for v in range(2,5)); V=5
classes=defaultdict(list)
for w in product(range(3),repeat=6):classes[sums(E,w,V)].append(w)
flowchecks=0
# Include unilateral partial individual audits: lower or upper bound on one cell.
for ws in classes.values():
    for mark in range(-1,6):
        for sign in ('lo','hi') if mark>=0 else ('none',):
            lo=[0]*6;hi=[2]*6
            if mark>=0:(lo if sign=='lo' else hi)[mark]=1
            A=[x for x in ws if all(l<=k<=h for l,k,h in zip(lo,x,hi))]
            if not A:continue
            for k in range(6):
                l,h=interval(E,A[0],lo,hi,k)
                assert set(range(l,h+1)) == {w[k] for w in A}
                flowchecks+=1

def subsets(n):
    for m in range(1<<n):yield tuple(i for i in range(n) if (m>>i)&1)

budgetchecks=0;maxbudget=0
for support in subsets(len(E)):
    G=[E[i] for i in support];n=len(G);r=rank(G,V)
    margin=sums(G,[1]*n,V)
    worlds=tuple(w for w in product(range(3),repeat=n) if sums(G,w,V)==margin)
    Fsets=list(subsets(n))
    # truth-count 0/1/2 corresponds exactly to negative/tie/positive.
    for F in Fsets:
        curve=[min(r-rank([e for i,e in enumerate(G) if i not in T],V)
                    for T in Fsets if set(T)<=set(F) and len(F)-len(T)<=s) for s in range(len(F)+1)]
        @lru_cache(None)
        def tree(ws,s):
            var=[i for i in range(n) if len({w[i] for w in ws})>1]
            if len(set(F)&set(var))<=s:return 0
            return min(1+max(tree(tuple(w for w in ws if w[i]==k),s)
                          for k in {w[i] for w in ws}) for i in var)
        for s,val in enumerate(curve):
            assert tree(worlds,s)==val; budgetchecks+=1;maxbudget=max(maxbudget,val)

fixture=[]
for t in range(11):
    a,b,c,d=8-t,t,t,12-t
    if min(a,b,c,d)<0 or max(a,b,c,d)>10:continue
    old=120+20-a-b+c+d;new=120+20-a-c+b+d
    assert old==new==144 and (2*b-10)+(10-2*c)==0
    fixture.append({'upward_positives':b,'downward_positives':c,'up_net':2*b-10,'down_net':10-2*c})
assert [f['upward_positives'] for f in fixture]==list(range(2,9))
print(json.dumps(dict(fixed_margin_classes=len(classes),exact_residual_interval_checks=flowchecks,
  graph_supports=64,adaptive_budget_comparisons=budgetchecks,maximum_cost_on_2x3=maxbudget,
  fixture=fixture),indent=2))
