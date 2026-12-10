#!/usr/bin/env python3
"""Read the signs of physical representatives, not an oracle giving rank."""
from fractions import Fraction as F
from itertools import product

def trial(groups, k, truth, c, q):
    # Normalization: all participating axes transition + to -; 0 never flips.
    # Oracle is the buried word of the selected rank, not its index.
    word=[-1 if 0<g<=truth else 1 for g in groups]
    m=k+1
    start=0; end=m
    for j in reversed(range(q)):
        cap=c**j
        assert start<end<=start+c*cap
        targets=list(range(start+cap,end,cap))
        reps=[groups.index(t) for t in targets]
        flags=[word[i]<0 for i in reps]
        assert flags==sorted(flags,reverse=True)
        start+=sum(flags)*cap
        end=min(end,start+cap)
        assert start<=truth<end
    assert end==start+1 and start==truth

def main():
    chains=cases=0
    for n in range(1,7):
        for k in range(n+1):
            for groups in product(range(k+1),repeat=n):
                if not set(range(1,k+1)).issubset(groups): continue
                chains+=1
                for c,q in ((2,3),(3,2),(4,1),(4,2)):
                    if k+1>c**q: continue
                    for truth in range(k+1):
                        trial(groups,k,truth,c,q); cases+=1
    print('normalized chains:',chains,'decoded hidden words/configurations:',cases)
    b=F(1,2); n=30; T=1+b
    E2=min(n+n*b/(k+1)+k*T for k in range(n))
    E3upper=n+n*b/4+2*T
    h=F(1,32); actual=E3upper+(n+2)*h
    assert (E2,E3upper,actual)==(38,F(147,4),F(151,4))
    print('n=30, b=1/2: two-shot infimum',E2,'three-shot infimum upper',E3upper,'explicit budget',actual)
    n=4095;q=12
    E2,k=min((n+n*b/(k+1)+k*T,k) for k in range(n))
    assert 2**q==n+1 and (k,E2)==(36,F(311121,74)) and E2>4204
    print('n=4095, b=1/2: two-shot infimum',E2,'minimizer',k,'adaptive infimum upper',n+q*T)
if __name__=='__main__':main()
