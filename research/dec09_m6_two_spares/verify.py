"""Exact synthetic covering-distance/count and adaptive decision tree audits."""
from itertools import product
from functools import lru_cache
from math import comb


def comp(n, pieces):
    if pieces==1:
        yield (n,)
    else:
        for k in range(n+1):
            for tail in comp(n-k,pieces-1):
                yield (k,*tail)


def theory(z,a,b,c):
    return z+a//2+b//2+c//2+int(a%2==b%2==c%2==1)


def direct_radius(z,a,b,c):
    worst=0
    for u,v,w in product(range(a+1),range(b+1),range(c+1)):
        # Independent distance calculation; maximize over zero-partition bits by
        # setting each such bit to 1 (its payoff is independent of codeword).
        d0=u+v+w
        d1=(a-u)+v+(c-w)
        d2=u+(b-v)+(c-w)
        d3=(a-u)+(b-v)+w
        worst=max(worst,z+min(d0,d1,d2,d3))
    return worst


def check_four_words():
    panels=counts=0
    for B in range(2,19):
        best=B
        for z,a,b,c in comp(B,4):
            if sum(t>0 for t in (a,b,c))<2:
                continue
            R=direct_radius(z,a,b,c)
            assert R==theory(z,a,b,c)
            best=min(best,R)
            panels+=1
            counts+=(a+1)*(b+1)*(c+1)
        assert best==(B-1)//2
    print(f'PASS {panels} relation-code type panels / {counts} direct coset count witnesses')


def direct_systematic(n,S,T):
    r0=S^(1<<n)
    r1=T^(1<<(n+1))
    def nearest(q):
        return min((q^sh).bit_count() for sh in (0,r0,r1,r0^r1))
    return max(nearest(q) for q in range(1<<n))


def check_overlap():
    cnt=0
    for n in range(1,7):
        for s,t in product(range(1<<n),repeat=2):
            x=(s&~t).bit_count()
            y=(t&~s).bit_count()
            z=(s&t).bit_count()
            expected=n-(x+y+z)//2+int(x%2==y%2==1 and z%2==0)
            assert direct_systematic(n,s,t)==expected
            cnt+=1
    # Same 12 physical cache cells: 5+5 exclusive, then a single shared
    # dependency routed across the old partition, then a 4+6 rebalance.
    s=(1<<5)-1
    t=((1<<5)-1)<<5
    assert direct_systematic(10,s,t)==6
    assert direct_systematic(10,s|(1<<5),t)==5
    assert direct_systematic(10,(1<<4)-1,((1<<6)-1)<<4)==5
    print(f'PASS {cnt} append-only cache mask pairs; 5+5 disjoint 6 beats, one additional shared dependency 5 beats')


def parity(x):
    return x.bit_count()&1


def minimax(n, A, B, a, b):
    highs=(1<<(1<<n))-1
    codes=[x|(((a>>(x&A))&1)<<n)|(((b>>((x&B)>>A.bit_count()))&1)<<(n+1))
           for x in range(1<<n)]
    masks=[sum(((w>>i)&1)<<x for x,w in enumerate(codes)) for i in range(n+2)]
    max_t=0
    for q in range(1<<n):
        labels=sum(parity(q&x)<<x for x in range(1<<n))
        @lru_cache(None)
        def rec(s):
            hit=s&labels
            if not hit or hit==s:
                return 0
            return min(1+max(rec(t),rec(s^t)) for m in masks if (t:=m&s) and t!=s)
        max_t=max(max_t,rec(highs))
    return max_t


def check_disjoint_nonlinear():
    cnt=0
    for x,y in product(range(3),repeat=2):
        n=x+y
        A=(1<<x)-1
        B=((1<<y)-1)<<x
        best=n
        for a,b in product(range(1<<(1<<x)), range(1<<(1<<y))):
            d=minimax(n,A,B,a,b)
            assert d>=n-x//2-y//2
            best=min(best,d)
            cnt+=1
        assert best==n-x//2-y//2
    print(f'PASS {cnt} disjoint nonlinear systematic-spare pairs with exact adaptive trees')


def check_dimension():
    gap=[]
    for n in range(1,101):
        b=n+2
        s=0
        for t in range(b+1):
            s+=comb(b,t)
            if s>=2**n:
                break
        assert t<=(n+1)//2
        if t<(n+1)//2:
            gap.append((n,t,(n+1)//2))
    assert gap[0]==(7,3,4)
    print('PASS dimension arithmetic n=1..100; first unrestricted gap n=7 (3 vs 4)')


if __name__=='__main__':
    check_four_words()
    check_overlap()
    check_disjoint_nonlinear()
    check_dimension()
