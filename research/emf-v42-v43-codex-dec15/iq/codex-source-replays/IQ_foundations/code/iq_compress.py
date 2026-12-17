#!/usr/bin/env python3
"""Converse for ALL subsequent compressors of each specified syndrome.
No restriction to linear codes after the syndrome. Does not test arbitrary
encoders of the original word. See PROOFS.zh.md 1.14. Integer arithmetic.
"""
from fractions import Fraction as F
from math import ceil
from collections import Counter
from itertools import product
import json
from iq_bound import S,exp100
from iq_frontier import Qlo
from iq_syndrome import codes

def down(x,k=10):
    assert x>=0
    y=x.numerator*10**k//x.denominator
    return str(y//10**k)+'.'+str(y%10**k).zfill(k)
def gaussian():
    # Thresholds for the clipped likelihood overlap with multiplicity w.
    # mu=2 sqrt(R), g=(log w)/(2 mu)
    # E min(1,w L)=Q(mu-g)+w Q(mu+g).
    out={}
    for R,w,L,U,qa,qb,n in (
        (4,1,0,0,400,400,63),
        (4,3,109,110,387,414,105),
        (5,7,194,195,426,470,19),
        (5,40,368,369,407,489,43)):
        if w>1:assert exp100(L)[1]<w*S<exp100(U)[0]
        a,b=(F(4),F(4))if R==4 else(F(44721,10000),F(44722,10000))
        assert a*a<=4*R<=b*b
        assert b-F(L,100)/(2*b)<=F(qa,100) and b+F(U,100)/(2*a)<=F(qb,100)
        lo=Qlo(qa)+w*Qlo(qb)
        assert lo>F(n,10**6)
        out[w]=dict(R=R,Q_arguments=[str(F(qa,100)),str(F(qb,100))],
                    lower=down(lo),floor_millionths=n)
    return out
def basis_rank(masks):
    bas={}
    for t in masks:
        while t:
            i=t.bit_length()-1
            if i in bas:t^=bas[i]
            else:bas[i]=t;break
    return len(bas)
def certificate(n,g):
    cols=codes(n)
    tri=[(x,y,x^y)for x,y in cols]
    N=1<<n
    flat=[a for t in tri for a in t]
    assert len(set(flat))==576 and 0 not in flat and max(flat)<N and basis_rank(flat)==n
    cnt=Counter(x^y for i,t in enumerate(tri)for r in tri[:i]for x in t for y in r)
    assert sum(cnt.values())==165024 and not cnt[0]
    # Independent transform of the ordered-pair count: subtract same-symbol
    # pairs, which consist of 576 zeros and two copies of every signature.
    setflat=set(flat)
    f=[int(i in setflat) for i in range(N)]
    def fwht(a):
        a=a[:];w=1
        while w<len(a):
            for k in range(0,len(a),2*w):
                for i in range(k,k+w):
                    x,y=a[i],a[i+w]
                    a[i]=x+y;a[i+w]=x-y
            w*=2
        return a
    check=fwht([t*t for t in fwht(f)])
    assert all(v==N*(2*cnt[j]+2*f[j]+576*(j==0))for j,v in enumerate(check))
    own=Counter(cnt[x] for x in flat)
    dist=Counter()
    for k in range(1,N):
        if cnt[k]:continue
        # Select the two least favorable of three at each position, so
        # a bit basis may even be changed separately at each position.
        if n==14:
            w=[a for t in tri for a in sorted(cnt[k^x] for x in t)[:2]]
            dist[sum(i>=1 for i in w),sum(i>=3 for i in w)]+=1
        else:
            w=[cnt[k^x]for x in flat]
            dist[min(w),max(w)]+=1
    def h(w):return F(g[w]['floor_millionths'],10**6)
    if n==14:
        assert own=={0:576}and sum(dist.values())==1719
        H0=F(0)
        H1=min(1-(1-h(1))**(a-b)*(1-h(3))**b for a,b in dist)
        assert H1==1-(1-h(1))**192*(1-h(3))**192
    else:
        assert own=={7:576}and sum(dist.values())==48 and min(dist)[0]>=40
        H0=1-(1-h(7))**384;H1=1-(1-h(40))**384
    f0=H0/(1+2*H0);f1=H1/(1+2*H1)
    fail=(f0+f1)/2
    n_req=ceil((f1-F(1,100))*N/(f1-f0))
    assert fail>F(1,100) and n_req>N//2
    return dict(original_bits=n,R=(4 if n==14 else 5),rank=n,total_nonzero_differences=N-1,
          difference_with_direct_edit=len(cnt),other_differences=sum(dist.values()),
          edit_counts_at_single_symbol_signatures=own,
          other_statistic='count>=1, count>=3 after worst bit choice' if n==14 else 'minimum,maximum over 576 single-symbol signatures',
          other_histogram={str(i)+','+str(j):c for (i,j),c in sorted(dist.items())},
          singleton_H_lower=down(H0),nonsingleton_H_lower=down(H1),
          singleton_failure_lower=down(f0),nonsingleton_failure_lower=down(f1),
          one_bit_saving_failure_lower=down(fail),labels_required_at_99_percent=n_req,
          all_pair_counts_confirmed_by_second_transform=True)
def small():
    # Identity syndrome on 3 bits. All edits of Hamming weight two.
    # Each of the 4 independent branches crosses a BSC(0.1) per bit.
    # For each of 256 groups, optimize the 256 deterministic response
    # tables. Then exhaust 4^8 deterministic maps from words to four labels.
    edits=(3,5,6)
    assert min(sum((k^(1<<i)) in edits for i in range(3)) for k in (1,2,4,7))==2
    H=1-F(4,5)**2
    bound=H/(2+4*H)
    best=[0]*256
    for table in range(256):
        p=[sum(9**(3-(x^y).bit_count())for y in range(8) if table>>y&1) for x in range(8)]
        px=[p[x]*(1000-p[x^3])*(1000-p[x^5])*(1000-p[x^6])for x in range(8)]
        sums=[0]
        for v in px:sums+=[q+v for q in sums]
        for mask,value in enumerate(sums):best[mask]=max(best[mask],value)
    opt=-1;count=0;ex=None
    for labels in product(range(4),repeat=8):
        groups=[0]*4
        for i,m in enumerate(labels):groups[m]|=1<<i
        val=sum(best[x] for x in groups)
        if val>opt:opt=val;ex=labels
        count+=1
    failure=1-F(opt,8*1000**4)
    assert count==65536 and failure>=bound
    return dict(scope='three bits, independent BSC(1/10), every weight-2 edit; bound includes randomization, exhaustive example only deterministic',
           lower=str(bound),encoders=count,response_tables_per_group=256,
           best_deterministic_failure=str(failure),achieving_labels=ex)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    g=gaussian()
    print(json.dumps(dict(scope='Given 14-bit or 12-bit syndrome only, arbitrary subsequent randomized compression and same readout on independent forks, ideal QPSK',
        overlaps=g,certificates=[certificate(n,g)for n in (12,14)],independent_toy=small()),indent=2,sort_keys=True))
