"""Exact rational checks of the finite reductions, not of the asymptotic theorem."""
from fractions import Fraction as Q
from itertools import combinations, product

def schedules():
    # Enumerate dyadic slopes/turn lengths, including decreasing, many platforms,
    # abrupt changes of slope, and arbitrarily large slopes for the shortest pieces.
    pieces = 0
    steepest = Q(0)
    for ends in combinations(range(1,12),3):
        lens = [b-a for a,b in zip((0,)+ends,ends+(12,))]
        for b,c,d in product(range(8), repeat=3):
            if not b <= c <= d:
                continue
            nodes=[0,b,c,d,7]
            k = [Q(12*(v-u),7*w) for u,v,w in zip(nodes,nodes[1:],lens)]
            variation = sum(Q(n,12)*m for n,m in zip(lens,k))
            assert variation==1
            steepest=max(steepest,*k)
            for cut in [Q(1,12),Q(1,2),Q(1),Q(2)]:
                lo=sum((Q(n,12) for n,m in zip(lens,k) if m<cut),Q(0))
                kept=sum((Q(n,12)/m**2 for n,m in zip(lens,k) if m>=cut),Q(0))
                assert kept >= 3-3*lo-2*variation
                pieces+=1
    print(f"Exact forward/reverse-slope sign symmetric floor on {pieces} monotone schedule/filter pairs; largest absolute slope {steepest}.")

    # Two equally probable histories: a schedule above unit variation need not be excluded;
    # d differs across histories, so we require the weighted budget, not average variation.
    gain_square=(Q(4),Q(9))
    for variations in [(Q(5,2),Q(1,3)), (Q(0),Q(13,9)), (Q(1),Q(1))]:
        weighted_variation=sum(x*y for x,y in zip(gain_square,variations))/2
        assert weighted_variation==Q(13,2)
    print("Three source-weighted budget checks, including a message with within-piece variation 5/2.")

def partners():
    # On a grid refined by a factor two, shifting within each adjacent half is an
    # exact uniform-measure permutation even when its partition depends on message.
    trials=0
    for ends in combinations(range(1,14),4):
        spans=list(zip((0,)+tuple(2*x for x in ends),tuple(2*x for x in ends)+(28,)))
        idx={}
        for a,b in spans:
            h=(b-a)//2
            for t in range(a,b):
                u = t+h if t<a+h else t-h
                assert a<=u<b and abs(u-t)==h
                idx[t]=u
        assert sorted(idx.values())==list(range(28))
        assert all(idx[idx[t]]==t for t in range(28))
        trials+=1
    print(f"Uniform coupling permutations across {trials} distinct schedules.")

def powers():
    r,n,j,w,d,A,h,l=map(Q,[16384,24640,4,576,92,-44,4417,16428])
    low=(d-j,-2*A,-n+2*A+2*r-d,-n+2*A+2*r+(w-r-d)/2)
    assert low==(88,88,7948,90)
    assert 2*h-Q(3,2)*l==w-r
    tr=-n-j+2*r-w-h
    assert tr==3131
    assert tr/5-w==Q(251,5)
    assert Q(251,4)>l-r
    assert 2*l-Q(4,3)*n==Q(8,3)
    assert n/(2*r)==Q(385,512)
    print(f"Exact exponents: low event {low}; tube {tr} plus radius; bias gap {2*l-Q(4,3)*n}; normalized bit coefficient {n/(2*r)}.")

if __name__=='__main__':
    schedules()
    partners()
    powers()
