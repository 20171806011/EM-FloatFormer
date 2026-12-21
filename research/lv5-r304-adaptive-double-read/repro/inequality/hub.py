#!/usr/bin/env python3
"""R304. Shared-coordinate forward maps; only G_0 needs two probes.

Requires accompanying ../search/star.py (or star.py in this directory).
All proof comparisons use integers. Python >= 3.10.
"""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
lib=here if (here/"star.py").is_file() else here.parent/"search"
assert (lib/"star.py").is_file(), "Include search/star.py or place it beside hub.py"
sys.path.insert(0,str(lib))
from star import D,q,r,p,unary,payoff,project,core,rewards,scan
from itertools import product
from math import comb
from functools import lru_cache


assert __debug__
W=payoff(2)
P=D**3*p
C=(D*D+q*r)**2
A=[sum(max(sum(W[x+v][(x^unary(a,v))+(v^g)] for v in (0,1))
           for g in (0,1)) for x in (0,1)) for a in range(4)]
assert A[0]==C and C<P and A[1]<C and A[3]<C
# P is a lower bound. Replace an exact normalized copy by 1 throughout.
U=[C,A[1],P,A[3]]

@lru_cache(None)
def rows(t,I,k,g,b):
    """(score, unary labels) for each choice at fixed branch b."""
    j=len(t).bit_length()-1
    ret=[]
    for a,row in zip(product(range(4),repeat=j),core(t)):
        for c,rew in zip(product(range(4),repeat=k),rewards(k,g,b)):
            y=sum(z*rew[project(x,I)] for x,z in enumerate(row))
            ret.append((y*(D if b==0 else q),a+c))
    return tuple(sorted(ret,reverse=True))

def cases():
    for j in range(4):
        for k in range(4):
            for z,den,f,I,g,scores in scan(j,k):
                if z<den:continue
                assert j<3 and k<3
                e0=rows(f[::2],I,k,g,0)
                e1=rows(f[1::2],I,k,g,1)
                assert (e0[0][0],e1[0][0])==(D*scores[0],q*scores[1])
                for r0,a0 in e0:
                    if r0+e1[0][0]<den: break
                    for r1,a1 in e1:
                        if r0+r1<den: break
                        # Unread exterior leaves (including those not in
                        # G0's support) not dependent on b may be discarded.
                        # Other than copy-vs-zero, all label pairs must lose
                        # enough in at least one phase.
                        for x,y in product(range(4),repeat=2):
                            if x==y or {x,y}=={0,2}:continue
                            assert r0*U[x]+r1*U[y]<den*P
                        # A total of 11 nontrivial leaves is impossible, by
                        # the convexity of the two geometric progressions.
                        assert max(r0,r1)*P**11+min(r0,r1)*C**11<den*P**11
                        for s in range(11):
                            for t in range(11-s):
                                if r0*C**t*P**s+r1*C**s*P**t<den*P**(s+t):continue
                                yield j,k,f,I,g,a0,a1,s,t

@lru_cache(None)
def matrix(j,k,f,I,g,a0,a1):
    # Core pairs occupy 0..j+k, including G0's k external queries.
    n=j+k+1
    V=range(1<<(j+k))
    X=range(1<<n)
    M=payoff(2*n)
    def forward(b,v):
        a=a1 if b else a0
        return f[b+2*(v% (1<<j))] + 2*sum(unary(label,(v>>i)&1)<<i for i,label in enumerate(a))
    F=[[forward(b,v) for v in V] for b in range(2)]
    rows=[]
    wt=int.bit_count
    for x in X:
        g0=g[project(x,I)+((x>>(j+1))<<len(I))]
        row=[]
        for h in V:
            row.append(tuple(sum(M[wt(x)+b+wt(v)][wt(x^F[b][v])+(g0^b)+wt(v^h)]
                                 for v in V) for b in range(2)))
        rows.append(tuple(row))
    return tuple(rows)

@lru_cache(None)
def extra(s,t):
    """Compress both outside leaf types by Hamming weight."""
    def L(b,c,x):
        return sum(W[x+v][(x^((1-b)*v))+(v^(c*x))] for v in (0,1))
    def R(b,c,x,n):
        return L(b,c,0)**(n-x)*L(b,c,1)**x
    ret=[]
    for x in range(s+1):
        for y in range(t+1):
            choices={tuple(R(b,c,x,s)*R(1-b,d,y,t) for b in range(2))
                     for c,d in product((0,1),repeat=2)}
            ret.append((comb(s,x)*comb(t,y),tuple(choices)))
    return tuple(ret)

def bound(j,k,f,I,g,a0,a1,s,t):
    z=sum(count*max(h0*e0+h1*e1 for h0,h1 in row for e0,e1 in choices)
          for row in matrix(j,k,f,I,g,a0,a1)
          for count,choices in extra(s,t))
    return z,P**(1+j+k+s+t)

def main():
    # These tuples are, respectively, a copy, the AND-pair, and two
    # crossed copies.  See hub.md for the orientation and exact equalities.
    possible_equalities={
        (0,0,(0,1),(0,),(0,1),(),(),0,0),
        (1,0,(0,0,0,1),(0,1),(0,0,0,1),(0,),(2,),0,0),
        (1,0,(0,0,1,1),(1,),(0,1),(0,),(3,),0,0)}
    L=list(cases())
    assert len(L)==351 and len(set(L))==351
    assert max(x[-1]+x[-2] for x in L)==10
    num,den=0,1
    eq=set()
    for x in L:
        z,d=bound(*x)
        if z>=d: eq.add(x)
        elif z*den>num*d: num,den=z,d
    assert eq==possible_equalities
    assert num*100000<99544*den
    print("PASS. 351 candidates, 348 below 0.99544 after removing independent leaves.")
    print("Remaining cores: copy, AND pair, crossed copies. See exact identities in hub.md.")

if __name__=='__main__':main()
