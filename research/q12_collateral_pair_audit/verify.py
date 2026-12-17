#!/usr/bin/env python3
"""Independent exact vertex enumeration and signed transition witnesses."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import random

def f(d): return d*(d-1)//2
def qlimits(m,p,s):
    if p==0: return Q(0),Q(0)
    k=(s/p).__floor__()
    return k*s-p*k*(k+1)/2,s*(m-1)/2

def fixed(m,p,s,q):
    if not s: return p,p
    k=min(m-1,(1+2*q/s).__floor__())
    low_g=(2*k*s-2*q)/(k*(k+1))
    high_g=s-2*q/m
    return p-min(p,high_g),p-low_g
def sharp(m,p,s,s0,r):
    l,u=qlimits(m,p,s); l0,u0=qlimits(m,1-p,s0)
    lo=max(l,r-u0); hi=min(u,r-l0)
    assert lo<=hi
    return fixed(m,p,s,lo)[0],fixed(m,p,s,hi)[1]

def solve(a,b):
    M=[list(map(Q,row))+[Q(v)] for row,v in zip(a,b)]
    n=len(b)
    for j in range(n):
        row=next((k for k in range(j,n) if M[k][j]),None)
        if row is None: return None
        M[j],M[row]=M[row],M[j]
        d=M[j][j]
        M[j]=[x/d for x in M[j]]
        for k in range(n):
            if k!=j and M[k][j]:
                v=M[k][j]
                M[k]=[x-v*y for x,y in zip(M[k],M[j])]
    return [r[-1] for r in M]

def lp(m,p,s,s0,r,q=None):
    # Independent exact LP vertex enumeration over all full-rank bases.
    states=list(product((0,1),range(m+1)))
    cols=[(a,1-a,a*d,(1-a)*d,f(d))+((a*f(d),) if q is not None else ())
          for a,d in states]
    b=[p,1-p,s,s0,r]+([q] if q is not None else [])
    scores=[]
    for I in combinations(range(len(states)),len(b)):
        B=list(zip(*(cols[i] for i in I)))
        x=solve(B,b)
        if x is None or min(x)<0: continue
        scores.append(sum(w for i,w in zip(I,x) if states[i]==(1,0)))
    assert scores
    return min(scores),max(scores),len(scores)

def two_flags(a,s):
    if a: return (0,1,0) if s else (0,0,0)
    # These are both complete, signed observable three-arm patterns.
    i=s[0]; bad=s[1]; truth=i%2
    return (truth,truth^bad,truth)
def expand(m,Dlaw):
    out={}
    for (a,d),w in Dlaw.items():
        for sub in combinations(range(m),d):
            flags=tuple(int(i in sub) for i in range(m))
            row=(two_flags(True,a),)+tuple(two_flags(False,(i,d)) for i,d in enumerate(flags))
            out[row]=w/comb(m,d)
    return out
def sig(out):
    tab=defaultdict(Q)
    for row,w in out.items():
      for i,j in combinations(range(len(row)),2):
        tab[i,j,row[i],row[j]]+=w
    return {a:p for a,p in tab.items() if p}
def weighted_blind(m,a,b,u,v):
    pairs=list(combinations(range(m),2))
    events=[(),*((i,) for i in range(m)),*pairs]
    law={(flag,e):Q(1,2*len(events)) for flag in range(2) for e in events}
    pert=defaultdict(Q)
    for (i,j),scale in [(a,v),(b,-u)]:
        for e,c in [((),1),((i,),-1),((j,),-1),((i,j),1)]:
            pert[1,e]+=scale*c;pert[0,e]-=scale*c
    eps=min((law[k]/(2*abs(t)) for k,t in pert.items() if t))
    altered={k:x+eps*pert[k] for k,x in law.items()}
    def signed_map(L):
        return {(two_flags(True,a),)+tuple(two_flags(False,(i,int(i in e)))
                 for i in range(m)):w for (a,e),w in L.items()}
    assert min(altered.values())>=0 and sum(altered.values())==1
    assert sig(signed_map(law))==sig(signed_map(altered))
    assert u*law[1,a]+v*law[1,b]==u*altered[1,a]+v*altered[1,b]
    assert law[1,()]!=altered[1,()]

def main():
    checked=vertices=0; rng=random.Random(26121)
    for m in range(2,6):
        laws=[]
        # Includes p=0, p=1, and one group with D identically zero.
        laws.append({(0,m):1})
        laws.append({(1,m):1})
        laws.append({(1,0):1,(0,m):1})
        for _ in range(4):
            candidate={(a,d):rng.randint(0,4) for a,d in product(range(2),range(m+1))}
            laws.append(candidate)
        for L in laws:
            L={k:Q(v,sum(L.values())) for k,v in L.items()}
            p=sum((w for (a,d),w in L.items() if a),Q(0))
            s=sum((d*w for (a,d),w in L.items() if a),Q(0))
            s0=sum((d*w for (a,d),w in L.items() if not a),Q(0))
            r=sum((f(d)*w for (a,d),w in L.items()),Q(0))
            q=sum((f(d)*w for (a,d),w in L.items() if a),Q(0))
            for val,want in [(None,sharp(m,p,s,s0,r)),(q,fixed(m,p,s,q))]:
                lo,hi,n=lp(m,p,s,s0,r,val)
                assert (lo,hi)==want
                checked+=1;vertices+=n
    print("Closed-form versus exact LP interval checks:",checked,
          "feasible bases:",vertices)

    A={(1,1):Q(1,2),(0,0):Q(1,4),(0,2):Q(1,4)}
    B={(0,1):Q(1,2),(1,0):Q(1,4),(1,2):Q(1,4)}
    assert sig(expand(3,A))==sig(expand(3,B))
    assert sharp(3,Q(1,2),Q(1,2),Q(1,2),Q(1,4))==(0,Q(1,4))
    for L in (A,B):
       p=Q(1,2); s=Q(1,2); q=sum((w*f(d) for (a,d),w in L.items() if a),Q(0))
       assert L.get((1,0),0)==p-s+q
    C={(0,0):Q(1,2),(1,1):Q(1,3),(1,4):Q(1,6)}
    D={(0,0):Q(1,2),(1,0):Q(1,6),(1,3):Q(1,3)}
    assert sig(expand(5,C))==sig(expand(5,D))
    for L in (C,D):
        assert sum((w*f(d) for (a,d),w in L.items() if a),Q(0))==1
    assert fixed(5,Q(1,2),Q(1),Q(1))==(0,Q(1,6))
    for m in (3,4):
        pp=list(combinations(range(m),2))
        for a,b in combinations(pp,2): weighted_blind(m,a,b,Q(1,3),Q(2,3))
    print("Full signed-pair embeddings: same tables, 0 vs 1/4 and 0 vs 1/6")
    print("Exact null directions for nonuniform pooled pair audits:",3+15)
if __name__=="__main__": main()
