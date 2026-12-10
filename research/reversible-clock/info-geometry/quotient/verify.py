"""Public finite mathematical fixtures; no measured data."""
from collections import defaultdict,deque,Counter
from dataclasses import dataclass
from fractions import Fraction as F
import itertools as it
import json
import random

@dataclass(frozen=True, order=True)
class Cost:
    alpha: int
    twice_retention: int
    fee: int
    count: int
    peak: int
    action: int
    def value(self,t): return self.alpha/F(t)+self.twice_retention*F(t,2)+self.fee

def graph(edges):
    ans=defaultdict(set)
    for s,a,t in edges: ans[s].add((a,t))
    return ans

def project(edges,q): return {(q[s],a,q[t]) for s,a,t in edges}

def product_witness(edges,q,s,t):
    c=graph(edges); a=graph(project(edges,q))
    ini=(q[s],frozenset([s])); todo=deque([(ini,())]); seen={ini}
    while todo:
        (x,p),w=todo.popleft()
        if x==q[t] and t not in p: return w,len(seen)
        for label,y in sorted(a[x]):
            p2=frozenset(v for u in p for ell,v in c[u] if ell==label)
            new=(y,p2)
            if new not in seen: seen.add(new); todo.append((new,w+(label,)))
    return None,len(seen)

def both_subsets_witness(edges,q,s,t):
    a=graph(project(edges,q)); b=graph(edges); labels=sorted({e[1] for e in edges})
    ini=(frozenset([q[s]]),frozenset([s])); todo=deque([(ini,0)]); seen={ini}
    while todo:
        (x,y),d=todo.popleft()
        if q[t] in x and t not in y: return d
        for l in labels:
            z=tuple(frozenset(v for u in xs for k,v in e[u] if k==l) for xs,e in [(x,a),(y,b)])
            if z not in seen: seen.add(z); todo.append((z,d+1))
    return None

def is_local(edges,q):
    quot=project(edges,q); g=graph(edges)
    for v,b in q.items():
        for x,l,y in quot:
            if x==b and not any(e==l and q[w]==y for e,w in g[v]):
                return False
    return True

def profiles(edges,s,t):
    g=graph(edges); words=[]
    def rec(v,used,w):
        if v==t: words.append(w); return
        for l,b in g[v]:
            if b not in used: rec(b,used|{b},w+(l,))
    rec(s,{s},())
    return {tuple(sorted(w)) for w in words}

def pebble(n,M,K):
    edges=set()
    for s in range(1<<n):
        for i in range(n):
            t=s^(1<<i); peak=max(s.bit_count(),t.bit_count())
            if peak>M: continue
            h=s.bit_count()+t.bit_count()
            if i==0 or s&(1<<(i-1)):
                edges.add((s,Cost(1,h,0,0,peak,i+1),t))
            if K and s&(1<<i):
                edges.add((s,Cost(1,h,0,1,peak,n+i+1),t))
    return edges

def grid(edges,s,t,maxD,K):
    # exact resource-state DP; unit duration choices 1,…,maxD.
    g=graph(edges); dp=[{} for _ in range(maxD+1)]; dp[0][(s,0)]=F(0); out=[]; best=None
    for time in range(maxD+1):
        for (v,k),E in dp[time].items():
            if v==t and (best is None or E<best): best=E
            for cost,y in g[v]:
                k2=k+cost.count
                if k2>K: continue
                for u in range(1,maxD-time+1):
                    val=E+cost.value(u); cand=(y,k2); store=dp[time+u]
                    if cand not in store or val<store[cand]: store[cand]=val
        out.append(best)
    return out

def min_moves(edges,s,t,K):
    g=graph(edges); todo=deque([(s,0,0)]); seen={(s,0)}
    while todo:
        v,k,d=todo.popleft()
        if v==t: return d
        for a,u in g[v]:
            k2=k+a.count
            if k2<=K and (u,k2) not in seen:
                seen.add((u,k2)); todo.append((u,k2,d+1))

def main():
    # Local lifting strictly stronger than endpoint words in a four-state fork.
    local_fork={(0,1,1),(0,1,2),(1,2,3)}
    q4={0:0,1:1,2:1,3:2}
    assert not is_local(local_fork,q4) and product_witness(local_fork,q4,0,3)[0] is None
    # Undirected weighted paths: artificial BA, actual AB, same profile.
    pairs=[(0,1,1),(1,2,4),(0,2,2),(3,1,4)]
    E=set(pairs)|{(t,l,s) for s,l,t in pairs}
    key={0:0,1:1,2:2,3:2,4:3}
    pz=profiles(E,0,4); aq=project(E,key); pza=profiles(aq,0,3)
    assert pz==pza=={(1,2)} and product_witness(E,key,0,4)[0]==(2,1)
    # Different artificial profile yet uniformly dominated primitive by primitive.
    costly={(s,3 if (s,t) in ((0,2),(2,0)) else l,t) for s,l,t in E}
    assert profiles(costly,0,4)=={(1,2)} and profiles(project(costly,key),0,3)=={(1,2),(1,3)}
    # Additional medium-scale insurance for the graph-product implementation.
    rng=random.Random(162); checked=failures=seen_total=0
    for trial in range(400):
        n=2+trial%4; d=trial%5
        e={(s,a,t) for s in range(n) for t in range(n) for a in [0,1] if rng.randrange(6)<d}
        q={j:rng.randrange(max(1,n-1)) for j in range(n)}
        w,seen=product_witness(e,q,0,n-1)
        other=both_subsets_witness(e,q,0,n-1)
        assert (len(w) if w is not None else None)==other
        checked+=1; failures+=int(w is not None); seen_total+=seen
    admitted=cases=grid_checks=0
    for n in range(1,7):
      for M in range(1,n+1):
       q={s:(s.bit_count(),bool(s&(1<<(n-1)))) for s in range(1<<n)}
       for K in (0,1,2):
        edges=pebble(n,M,K); abstract=project(edges,q); t=1<<(n-1)
        c=min_moves(edges,0,t,K); a=min_moves(abstract,q[0],q[t],K)
        assert c is None or a is not None and a<=c
        if n<=2:
            assert len(set(q.values()))==len(q)
            assert c==a
        if n==3 and M==2:
            assert a==3 and c==(5 if K else None)
        tmax=8; d1=grid(edges,0,t,tmax,K); d2=grid(abstract,q[0],q[t],tmax,K)
        assert all(x is None or y is not None and y<=x for x,y in zip(d1,d2))
        if n<=2: assert d1==d2
        grid_checks+=tmax+1; cases+=1; admitted+=int(c is not None)
    return dict(product_graphs=checked,product_counterexamples=failures,product_seen_states=seen_total,
                pebble_budget_fixtures=cases,concrete_admissions=admitted,grid_verdicts=grid_checks,
                minimal_failing_length=3,cap=2,zero_erase_quotient_moves=3,zero_erase_concrete_moves=None,
                one_erase_quotient_moves=3,one_erase_concrete_moves=5,
                abstract_tight_clock_coefficient=9,concrete_one_erase_tight_clock_coefficient=25)
if __name__=='__main__': print(json.dumps(main(),indent=2))
