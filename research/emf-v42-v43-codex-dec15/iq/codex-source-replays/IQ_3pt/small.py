#!/usr/bin/env python3
"""Direct independent checks in small quaternary spaces. No input files."""
from collections import Counter
from itertools import combinations,product
from math import comb
from fractions import Fraction as F
import sys
if not __debug__:raise RuntimeError('Assertions required')

def word(z):
    return sum(t<<(2*i) for i,t in enumerate(z))

def shell(x,n):
    a=b=0
    for i in range(n):
        t=x>>(2*i)&3
        a+=t in (1,2)
        b+=t==3
    return a,b

def star():
    # The common root is 00000. Both words change slot 0 by 3.
    # The other four slots are the only free positions.
    ds=list(combinations(range(1,5),2))
    es=[(k,j,s)for k in range(1,5)for j in range(1,5)if j!=k for s in (1,2)]
    W=lambda q:3+sum(3<<(2*i)for i in q)
    V=lambda a:3+(a[2]<<(2*a[0]))+(3<<(2*a[1]))
    cnt=Counter()
    for k,j,s in es:
        v=V((k,j,s))
        for d in ds:
            w=W(d)
            i= (k in d,j in d)
            u=shell(v^w,5)
            assert u=={(0,0):(1,3),(0,1):(1,1),(1,0):(1,2),(1,1):(1,0)}[i]
            cnt[i,u]+=1
    assert sum(cnt.values())==144
    dd=Counter(shell(W(a)^W(b),5) for a in ds for b in ds if a!=b)
    assert dd==Counter({(0,4):6,(0,2):24})
    print('6 x 5 ordered distinct D,D pairs:',dict(sorted(dd.items())))
    # All three pairwise symbol distances are (3,3,4) in both examples.
    a=W((1,2))
    b=W((3,4))
    c=V((3,4,1))
    assert [shell(v,5) for v in (a,b,c)]==[(0,3),(0,3),(1,2)]
    assert [shell(a^v,5)for v in (b,c)]==[(0,4),(1,3)]
    print('same distance triangle (3,3,4) from packed (0,D,D) and (0,D,E):',(0,a,b),(0,a,c))
    ok=0
    for bits in range(1<<len(ds)):
        D=[d for i,d in enumerate(ds)if bits>>i&1]
        if any(sum(shell(W(a)^W(b),5))<3 for a,b in combinations(D,2)):continue
        assert all(not set(a)&set(b) for a,b in combinations(D,2))
        ok+=1
        for e in es:
            tags=[shell(V(e)^W(d),5)for d in D]
            if all(sum(t)>=3 and t!=(1,3) for t in tags):
                assert len(D)<=1
    assert ok==10
    print('fixed slot + four free slots: 24 E x 6 D = 144 ordered E,D pairs')
    for (key,typ),amount in sorted(cnt.items()):
        print('shared single-slot, double-slot:',*map(int,key),'difference',typ,'pairs',amount)
    print('compatible D subsets:',ok,'of 64; each checked with all 24 E')
    # Without excluding (1,3) the key conclusion can fail at distance >=3.
    bad=[0,V((1,2,1)),W((1,3)),W((4,5))]
    tags=[shell(x^y,6)for x,y in combinations(bad,2)]
    assert min(map(sum,tags))==3 and tags.count((1,3))==1
    assert sum(shell(x^3,6)==(1,1) for x in bad)==1
    assert sum(shell(x^3,6)==(0,2) for x in bad)==2
    print('Dropping A13=0 counterexample: words (packed ints)',bad,'V=1 W=2')

def sets3():
    # Every first coordinate is distinct. Each of the other two maps from
    # used first coordinates into the alphabet must be injective.
    from itertools import permutations
    for k in range(1,5):
        seq=list(permutations(range(4),k))
        for x in combinations(range(4),k):
            for y in seq:
                for z in seq:
                    yield tuple(word(a) for a in zip(x,y,z))

def sets4():
    a=[0,word([3,3,3,0]),word([3,0,1,3]),word([3,0,2,3])]
    for d in product(range(4),repeat=4):
        x=word(d)
        if x not in a and shell(x,4) in [(0,3),(1,2),(2,2),(3,1),(4,0)]:a.append(x)
        if len(a)==16:break
    print('fixed 16-word slice, n=4:',a)
    bad=[(1<<i)|(1<<j) for i,j in combinations(range(16),2)if sum(shell(a[i]^a[j],4))<3]
    for bits in range(1,65536):
        if any(bits&v==v for v in bad):continue
        yield tuple(x for i,x in enumerate(a)if bits>>i&1)

def verify(n,sets):
    N=4**n
    tab=[shell(x,n)for x in range(N)]
    count=Counter()
    accepted=Counter()
    overlaps=0
    eig=[]
    for i,j in tab:
        b=2*(n-i-2*j);c=n-2*i
        eig.append((3*((b*b-2*n-2*c)//2)+b*c-b-(c*c-n)//2,1+b+c))
    for S in sets:
        m=len(S)
        A=Counter(tab[x^y]for x in S for y in S)
        assert all(x==(0,0)or sum(x)>=3 for x in A)
        count[m]+=1
        if A[2,1] or A[1,3]:continue
        accepted[m]+=1
        sums=[0,0,0]
        lhs=[0,0,0]
        parameters=[(190,44),(0,1),(n,2)]
        for t in range(N):
            shells=Counter(tab[x^t]for x in S)
            f,B,C,U,V,W=[shells[z]for z in [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]]
            assert f+B+C<=1
            if C:
                assert U==0 and V*W<=V
                overlaps+=V*W
                for i,w in enumerate((C,V,W)):sums[i]+=w
            P=3*U+V-W
            R=1-f-B-C
            for i,(h,r) in enumerate(parameters):lhs[i]+=(P-h*R)**2
        assert sums==[n*m,2*A[1,2],3*A[0,3]]
        # Independent direct Walsh sum of the left side, unnormalized.
        direct=[0]*len(parameters)
        for k,(p,d) in enumerate(eig):
            coeff=sum((-1)**((x&k).bit_count())for x in S)
            for i,(h,r) in enumerate(parameters):
                direct[i]+=((p+h*d)*coeff-h*N*(k==0))**2
        for i,(h,r) in enumerate(parameters):
            assert lhs[i]*N==direct[i]
            assert lhs[i]>=(2*r-4)*2*A[1,2]+2*r*3*A[0,3]-n*m*r*r
    if n==3:assert count==Counter({1:64,2:864,3:2304,4:576})
    if n==4:assert overlaps>0
    print('n =',n,'nonempty min-dist-3 sets by size:',dict(sorted(count.items())))
    print('eligible by size:',dict(sorted(accepted.items())),'actual E,D overlaps:',overlaps)
if __name__=='__main__':
    star()
    verify(3,sets3())
    verify(4,sets4())
    print('PASS small checks')
