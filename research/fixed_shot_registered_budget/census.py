"""Independent exact integer grid replay. Python 3.10+; standard library only."""
from itertools import combinations, product
from math import inf
import json

def masks(n):
    return list(combinations(range(1<<n),2))

def shot_mask(pairs, controls, eta, B):
    # 1 = the shot does NOT separate this pair. Cost is separate.
    compatible=0
    for j,(x,y) in enumerate(pairs):
        lo,hi=-B,B
        for i,a in controls:
            d=(((x>>i)&1)-((y>>i)&1))*a
            lo=max(lo,d-eta)
            hi=min(hi,d+eta)
            if lo>hi:break
        else:compatible|=1<<j
    return compatible

def formula(w,k,M,eta,B):
    n=len(w)
    if k*M<n:return inf
    q=max(0,n-k*(M-1))
    T=eta+min(B,eta)
    A=min(max(B-eta,0),2*eta)
    return T*sum(w)+A*sum(sorted(w)[:q])

def upper(w,k,M,eta,B,eps=1):
    n=len(w)
    order=sorted(range(n),key=lambda i:w[i])
    q=max(0,n-k*(M-1))
    T=eta+min(eta,B)
    A=min(max(B-eta,0),2*eta)
    full=[[i] for i in order[:q]]
    rest=iter(order[q:])
    for a in full:a.extend(next(rest) for _ in range(M-1))
    remain=list(rest)
    small=[remain[j:j+M-1] for j in range(0,len(remain),M-1)]
    shots=[[(i,T+A+2*eps if j==0 else T+eps) for j,i in enumerate(g)] for g in full]
    for g in small:
        d=next(i for i in range(n) if i not in g)
        shots.append([(i,T+eps) for i in g]+[(d,0)])
    shots += [[] for _ in range(k-len(shots))]
    return shots

def replay(w, k, M, eta, B):
    n=len(w)
    E=formula(w,k,M,eta,B)
    assert E<inf
    p=masks(n); full=(1<<len(p))-1
    sigs={full:0}
    raw=0
    for m in range(1,M+1):
        for J in combinations(range(n),m):
            for a in product(*(range(-E//w[i],E//w[i]+1) for i in J)):
                cost=sum(abs(t)*w[i] for i,t in zip(J,a))
                if cost>E:continue
                raw+=1
                sig=shot_mask(p,tuple(zip(J,a)),eta,B)
                sigs[sig]=min(cost,sigs.get(sig,E+1))
    panel={full:0}
    visited=0
    for _ in range(k):
        nxt={}
        for sig,c in panel.items():
            for ss,cc in sigs.items():
                if c+cc>E:continue
                visited+=1
                new=sig&ss
                if new not in nxt or c+cc<nxt[new]:nxt[new]=c+cc
        panel=nxt
        assert 0 not in panel,(w,k,M,eta,B)
    shots=upper(w,k,M,eta,B)
    assert all(len(s)<=M and len(set(i for i,_ in s))==len(s) for s in shots)
    col=full
    for s in shots:col &= shot_mask(p,s,eta,B)
    assert not col
    above=sum(sum(abs(t)*w[i] for i,t in s) for s in shots)
    assert above>E
    return dict(weights=w,eta=eta,B='infinity' if B==inf else B,rounds=k,outputs=M,infimum=E,
        signed_single_shots_under_cap=raw,distinct_collision_masks=len(sigs),
        exact_dp_transitions_in_cap=visited,strict_constructive_tick_cost=above)

if __name__=='__main__':
    cases=[((1,3,5),2,2,1,B) for B in (0,1,2,3,inf)]
    cases += [((1,3,5),3,2,1,inf),((1,3,5),1,3,1,inf),((1,2,3,5),2,2,1,inf),
              ((1,2,3,5),3,2,1,inf),((1,3,5),2,2,0,inf),((1,2,3,5),2,3,1,inf)]
    h=3
    ex=[(k,formula((1,)*19,k,4,1,inf)) for k in range(5,9)]
    assert min(ex,key=lambda x:x[1]+h*x[0])==(6,40)
    print(json.dumps(dict(cases=[replay(*a) for a in cases],
        nineteen=[[k,c,c+k*h] for k,c in ex], zeros_count_as_registered=True,
        model='fixed signed grid; fresh per-shot bias; independent closed local errors'),
        indent=2,sort_keys=True))
