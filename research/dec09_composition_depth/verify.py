"""Exact lossless operator sequence audit; no signals measured or model used."""
from fractions import Fraction
from itertools import product
from collections import Counter

def wordset(d):
    return product((0,1),repeat=d)

def multiply(x,b):
    # Direct spectral operator, not the formula used for its terminal address.
    m=len(x)
    return tuple(x[(2*k+b)%m] for k in range(m))

def evaluate(x,word):
    for b in word:
        x=multiply(x,b)
    return x[0]

def addr(m,word):
    return sum(b*(1<<k) for k,b in enumerate(word))%m

def finite_example():
    m=9
    xs=list(product((-1,1),repeat=m))
    report=[]
    comparisons=0
    for d in range(7):
        words=list(wordset(d))
        S=sorted(set(addr(m,w) for w in words))
        sigs=set()
        for x in xs:
            y=tuple(evaluate(x,w) for w in words)
            z=tuple(x[addr(m,w)] for w in words)
            assert y==z
            sigs.add(y)
            for wanted in y:
                assert wanted in (-1,1) and abs(Fraction(0)-wanted)>Fraction(1,4)
            comparisons+=len(words)
        assert len(sigs)==2**min(2**d,m)
        report.append((d,len(S),len(sigs),(len(sigs)-1).bit_length()))
    # On a no-wrap horizon, simulate state update by deleting half the cached
    # coordinates after each step. No raw record is consulted by this path.
    for x in xs:
        for word in wordset(3):
            msg=x[:8]
            for b in word:
                msg=msg[b::2]
            assert msg==(evaluate(x,word),)
    x=(1,)*m
    x2=list(x); x2[2]=-1
    assert [evaluate(x,w) for w in wordset(1)]==[evaluate(x2,w) for w in wordset(1)]
    assert evaluate(x,(0,1)) != evaluate(x2,(0,1))
    print("M=9 (depth, distinct addressed modes, signatures, minimum bits):",report)
    print(f"{comparisons:,} spectral query comparisons across all 512 independent sign states; all 4,096 streamed parity-subselection decodes agree at depth 3.")

def time_equivalence():
    checks=0
    for m in range(3,52,2):
        a=(m+1)//2
        assert 2*a%m==1
        for b in (0,1):
            perm=[(2*k+b)%m for k in range(m)]
            assert sorted(perm)==list(range(m))
            # DFT equality is verified by integer phase exponents rather than
            # comparing noisy numerical complex FFTs. s'[n] = phase*s[a*n].
            for n in range(m):
                for k,j in enumerate(perm):
                    assert (k*n)%m==(a*n*j-a*b*n)%m
                    checks+=1
            # Direct energy check after applying both allowed lossless actions.
            u=tuple(k*k-k for k in range(m))
            assert sum(v*v for v in u)==sum(v*v for v in multiply(u,b))
    print(f"{checks:,} modular DFT coefficient identities, M odd 3..51; both spectral transforms are permutations.")

def reach():
    checks=0
    for m in range(3,102,2):
        for d in range(9):
            addrs=set()
            for w in wordset(d):
                # Independent reverse expansion compared with binary polynomial.
                k=0
                for b in reversed(w): k=(2*k+b)%m
                assert k==addr(m,w)
                addrs.add(k); checks+=1
            assert addrs==set(range(min(2**d,m)))
    print(f"{checks:,} address words across 50 odd mode counts and depths 0..8.")

if __name__=="__main__":
    finite_example()
    time_equivalence()
    reach()
