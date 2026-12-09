"""Exact integer bit-probe depth audit; no production performance measurements."""
from functools import lru_cache
from itertools import permutations
from math import comb


def parity(x):
    return x.bit_count()&1


def finite_depth(n, words, b, qs=None):
    """Exact Bellman depth on codeword support, allowing all adaptive bit choices."""
    X=range(1<<n)
    all_entries=(1<<(1<<n))-1
    columns=[sum(((words[x]>>i)&1)<<x for x in X) for i in range(b)]
    if qs is None:
        qs=X
    depths=[]
    for q in qs:
        goal=sum(parity(x&q)<<x for x in X)
        @lru_cache(None)
        def f(seen):
            y=seen&goal
            if y==0 or y==seen:
                return 0
            best=b
            for mask in columns:
                left=seen&mask
                if left and left!=seen:
                    best=min(best,1+max(f(left),f(seen^left)))
            return best
        depths.append(f(all_entries))
    return max(depths)


def systematic(n, g):
    return [x|(((g>>x)&1)<<n) for x in range(1<<n)]


def fn_support(n, g):
    return {i for i in range(n)
            if any(((g>>x)^(g>>(x^(1<<i))))&1 for x in range(1<<n))}


def check_counts():
    for n in range(1,101):
        t=(n+1)//2
        assert sum(comb(n+1,k) for k in range(t))<2**n
        assert sum(comb(n,k) for k in range(n))<2**n
        assert max(min(k,n-k+1) for k in range(n+1))==t
        for k in range(n+1):
            times=max(min(s,k-s+1) for s in range(k+1)) + n-k
            assert times== n-k//2
    print('PASS monomial bounds and exact complement schedules for n=1..100')


def check_noncanonical():
    tiny=0
    best=10
    for code in permutations(range(8),4):
        got=finite_depth(2,code,3)
        assert got>=1
        tiny+=1
        best=min(best,got)
    assert best==1
    tiny2=0
    for code in permutations(range(4)):
        assert finite_depth(2,code,2)==2
        tiny2+=1
    print(f'PASS optimal adaptive depth across all {tiny2} two-bit and {tiny} three-bit codes for two modes')


def check_spares():
    total=0
    for n in range(1,4):
        best={}
        for g in range(1<<(1<<n)):
            k=len(fn_support(n,g))
            cost=finite_depth(n,systematic(n,g),n+1)
            assert cost>=n-k//2
            best[k]=min(best.get(k,n+1),cost)
            total+=1
        assert best=={k:n-k//2 for k in range(n+1)}
    for n in range(4,8):
        for k in range(n+1):
            mask=(1<<k)-1
            g=sum(parity(x&mask)<<x for x in range(1<<n))
            # All query support sizes are represented with one selected subset
            # count from each homogeneous region (inside S and outside).
            reps=[((1<<i)-1)|(((1<<j)-1)<<k)
                  for i in range(k+1) for j in range(n-k+1)]
            assert finite_depth(n,systematic(n,g),n+1,reps)==n-k//2
            total+=1
    print(f'PASS {total} systematic-spare adaptive tables; locality formula holds, including nonlinear spares exhaustively at n≤3')


def check_single_defect():
    total=0
    for n in range(2,9):
        g=sum(parity(x)<<x for x in range(1<<n))
        bad=(g^1)
        assert len(fn_support(n,bad))==n
        ws=systematic(n,bad)
        assert all((ws[0]^ws[1<<j])==(1<<j) for j in range(n))
        assert finite_depth(n,ws,n+1,[((1<<n)-1)]) == n
        total+=1
    print(f'PASS {total} fully nonlocal spare bits with one defective codeword provide no worst-case gain')


if __name__=='__main__':
    check_counts()
    check_noncanonical()
    check_spares()
    check_single_defect()
