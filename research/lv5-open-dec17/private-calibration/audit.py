#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product,combinations
from math import comb
from json import dumps

def brute(n,num,den):
    N=1<<n;mask=N-1;D=den-2*num
    best=None
    for a0,a1,b1 in product(range(N),repeat=3):
        # By uniform independent x, normalize label 0 fallback by XOR.
        s=0
        for e in (0,1):
            m0=a0^(mask if e else 0);m1=a1^(mask if e else 0)
            for x in range(N):
                y=x^b1
                c0=num*x.bit_count()+D*(x&m0).bit_count()
                c1=num*y.bit_count()+D*(y&m1).bit_count()
                s+=min(c0,c1)
        if best is None or s<best:best=s
    return F(best,den*2*N*n)

def reduced(n,num,den):
    best=None;winner=None
    for k in range(n+1):
        for a in range(n-k+1):
            b=n-k-a;d=den-2*num;s=0
            for i,j,z in product(range(k+1),range(a+1),range(b+1)):
                x=k*d+den*(2*i-k);y=2*(2*j-a);w=2*(2*z-b)
                s+=comb(k,i)*comb(a,j)*comb(b,z)*(abs(x+num*y+(den-num)*w)+abs(x+(den-num)*y+num*w))
            ans=F(1,4)-F(s,2*n*4*den*(1<<n))
            if best is None or ans<best:best,winner=ans,(k,a,b)
    return best,winner

def cover():
    E=[sum(1<<i for i in s) for s in combinations(range(4),2)]
    assert len(E)==6
    sets=[]
    for a,b in product(E,repeat=2):
        for f in range(4):
            hit=0
            for i,G in enumerate(E):
                for x in range(4):
                    if ((a&G)==G or (x&1)==(f&1)) and ((b&G)==G or (x&2)==(f&2)):
                        hit|=1<<(4*i+x)
            sets.append(hit)
    U=(1<<24)-1
    assert all(a|b|c!=U for a,b,c in combinations(sets,3))
    raw=[sum(1<<(4*i+x) for i in range(6)) for x in range(4)]
    assert raw[0]|raw[1]|raw[2]|raw[3]==U
    return len(sets),comb(len(sets),3)

if __name__=="__main__":
    ncases=0; out={}
    for n in range(1,5):
        for p,d in [(0,1),(1,10),(1,5),(1,4),(1,3),(2,5),(1,2)]:
            R,w=reduced(n,p,d)
            assert brute(n,p,d)==R
            if n==2:assert R==F(p,4*d)
            ncases+=1;out[f"n{n}_p{p}_{d}"]=[str(R),w]
    n,nt=cover()
    print(dumps({"unrestricted_reduced_matches":ncases,"two_world_BSC_cases":out,
        "zero_error_cover_label_types":n,"cover_triples_rejected":nt},indent=2))
