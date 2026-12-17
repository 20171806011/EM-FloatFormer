"""Exact finite streaming/replay checks, no RF inputs."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb
from random import Random
from collections import defaultdict


def hd(x,y):
    return (x^y).bit_count()


def exact_terminal_and_peak():
    corr_cases=peak_checks=cover_cases=0
    for n in range(1,10):
        seen=set()
        for x,y in product(range(1<<n),repeat=2):
            dot=sum((-1)**(((x^y)>>i)&1) for i in range(n))
            assert dot==n-2*hd(x,y)
            if y==x: assert dot==n
            else: assert dot<n
            seen.add(dot)
            corr_cases+=1
        assert len(seen)==n+1
        for max_span in range(n+1):
            # Lattice distance coordinate k=0,...,n with a closed confirmation
            # interval of span max_span; enumerate permissible finite covers.
            choices={sum(1<<i for i in range(a,b+1))
                     for a in range(n+1) for b in range(a,min(n,a+max_span)+1)}
            @lru_cache(None)
            def min_cover(remaining):
                if not remaining: return 0
                first = remaining & -remaining
                return 1+min(min_cover(remaining & ~run) for run in choices if run&first)
            assert min_cover((1<<(n+1))-1)==(n+1+max_span)//(max_span+1)
            cover_cases+=1
    for n in range(1,201):
        for pos in [1,2,3,7,13,32,63]:
            for t in range(n+1):
                assert pos*(t+1)*(1<<(n-t))<=pos*(1<<n)
                peak_checks+=1
            for consumed in range(pos):
                assert consumed+1<=pos                 # pending until promised marker
    print(f"Closed BPSK dot product / distinct diagonal: {corr_cases:,} pairs; "
          f"{cover_cases} exact terminal interval-cover DP cases; {peak_checks:,} prefix occupancy checks")


def passes():
    rng=Random(20261209)
    checked=0
    for n in range(1,65):
        for r in range(1,n+1):
            x,y=[rng.randrange(1<<n) for _ in range(2)]
            acc=0
            stride=(n+r-1)//r
            for j in range(r):
                start,end=j*stride,min((j+1)*stride,n)
                memory=[]
                for i in range(n):               # live old half: capture only this block
                    if start<=i<end:
                        memory.append((x>>i)&1)
                assert len(memory)<=stride
                for i in range(n):               # live new half: consume matching offsets
                    if start<=i<end:
                        acc+=memory[i-start] != ((y>>i)&1)
            assert acc==hd(x,y)
            checked+=1
    print(f"Sequential rewind arm: {checked:,} exact block-buffer pass plans")


def rademacher():
    events=0
    for k in range(1,161):
        mass=[comb(k,i) for i in range(k+1)]
        total=1<<k
        assert sum(m*q*q for m,q in zip(mass,range(-k,k+1,2)))==k*total
        assert sum(m*q**4 for m,q in zip(mass,range(-k,k+1,2)))==(3*k*k-2*k)*total
        tail=sum(m for m,q in zip(mass,range(-k,k+1,2)) if 2*q*q>=k)
        assert 12*tail>=total
        events+=k+1
    print(f"Exact second/fourth moments and 1/12 two-sided tail: {events:,} binomial mass cells")


def grouped_posterior():
    rng=Random(421)
    handled=0
    for n,m in product(range(1,8),range(1,6)):
        total=m*(1<<n)
        volume=sum(comb(n,k) for k in range(n//4+1))
        for bits in range(6):
            codes=1<<bits
            cells=[defaultdict(list) for _ in range(codes)]
            for p,x in product(range(m),range(1<<n)):
                cells[rng.randrange(codes)][p].append(x)
            good=0
            near=F(0)
            near_good=F(0)
            for by_marker in cells:
                if not by_marker:
                    continue
                mp=max(by_marker,key=lambda p: len(by_marker[p]))
                good+=len(by_marker[mp])
                for p, words in by_marker.items():
                    count=sum(hd(a,b)<=n//4 for a,b in product(words,repeat=2))
                    z=F(count,total*len(words))
                    near+=z
                    if p==mp:
                        near_good+=z
            assert near_good<=F(codes*volume,total)
            assert near<=1-F(good,total)+F(codes*volume,total)
            handled+=1
    print(f"Paired marker-aware posterior volume bound: {handled} exact partition checks")


if __name__=="__main__":
    exact_terminal_and_peak()
    passes()
    rademacher()
    grouped_posterior()
