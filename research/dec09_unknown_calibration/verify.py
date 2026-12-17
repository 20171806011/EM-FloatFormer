"""Exact controlled-kernel quotient and finite Bayes factorization checks."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb,log,sqrt

PH=range(6)
W=list(product(range(2),PH))  # theta, effective v
BITS=range(2)

def close(x,c):
    return (x-c+1)%6<=2

def sig(v,a,g,h):
    b=v%2
    wg=15 if g==b else 1
    wh=2 if a!=b else (3 if bool(h)==(v<2) else 1)
    return wg*wh

S=tuple(tuple(tuple(sig(v,a,g,h) for v in PH)
              for g,h in product(BITS,repeat=2)) for a in BITS)
cal=tuple(tuple((3 if t==c else 1) for t,v in W) for c in BITS)
sigw=tuple(tuple(tuple(row[v] for t,v in W) for row in a) for a in S)
yw=tuple((v-3*t)%6 for t,v in W)

def check_worlds():
    before=defaultdict(list)
    after=defaultdict(list)
    for i,(t,v) in enumerate(W):
        s=tuple(row[v] for a in S for row in a)
        before[s].append(i)
        after[(s,*tuple(row[i] for row in cal))].append(i)
    def compatible(ids):
        return any(all(close(yw[i],c) for i in ids) for c in PH)
    assert len(before)==4 and len(after)==8
    assert all(not compatible(ids) for ids in before.values())
    assert all(compatible(ids) for ids in after.values())
    for v,c in product(PH,repeat=2):
        assert close(v,c) != close((v-3)%6,c)
    assert all(min(row)>0 for a in S for row in a)
    assert all(sum(row[v] for row in a)==64 for v in PH for a in S)
    print('No calibration: 4 equivalence classes, all unsafe. Calibration pilot: 8 equivalence classes, all safe.')

def mul(p,w):
    return tuple(a*b for a,b in zip(p,w))

def terminal(p,y):
    return min(sum(a for a,v in zip(p,y) if not close(v,c)) for c in PH)

@lru_cache(None)
def old_active(p,n):
    if n==0: return terminal(p,PH)
    return min(sum(old_active(mul(p,row),n-1) for row in a) for a in S)

@lru_cache(None)
def unknown_active(p,m,n):
    if m+n==0: return terminal(p,yw)
    opts=[]
    if m: opts.append(sum(unknown_active(mul(p,row),m-1,n) for row in cal))
    if n:
        opts.extend(sum(unknown_active(mul(p,row),m,n-1) for row in a)
                    for a in sigw)
    return min(opts)

def fix(p,y,channels):
    if not channels: return terminal(p,y)
    a,*rest=channels
    return sum(fix(mul(p,row),y,rest) for row in a)

def old_fixed(p,n):
    return min(fix(p,PH,s) for s in product(S,repeat=n))

def unknown_fixed(p,m,n):
    return min(fix(p,yw,(cal,)*m+s) for s in product(sigw,repeat=n))

def tau(m):
    return sum((1 if 2*j>m else F(1,2) if 2*j==m else 0)*
               comb(m,j)*F(1,4)**j*F(3,4)**(m-j)
               for j in range(m+1))

def verify():
    checks=0
    for w in ((1,)*6,(1,2,3,4,5,6),(9,1,1,10,1,3),(0,1,0,2,2,5)):
        for m,n in product(range(4),repeat=2):
            if m+n>4: continue
            for orig,new in ((old_active,unknown_active),(old_fixed,unknown_fixed)):
                a=F(orig(w,n),sum(w)*64**n)
                b=F(new(w*2,m,n),2*sum(w)*4**m*64**n)
                assert b==tau(m)+(1-2*tau(m))*a,(w,m,n,a,b)
                checks+=1
    print(f'{checks} exact Bayes comparisons; {unknown_active.cache_info().currsize:,} adaptively interleaved posterior states.')
    w=(1,)*6
    for m,n in ((0,2),(1,2),(2,2),(3,1),(1,3)):
        a=F(unknown_active(w*2,m,n),2*sum(w)*4**m*64**n)
        b=F(unknown_fixed(w*2,m,n),2*sum(w)*4**m*64**n)
        print(f'm={m}, n={n}: uniform-prior exact Bayes risk adaptive={a}, fixed={b}')
    print('Calibration error after 0, 1, 2, 3 reads:',[str(tau(i)) for i in range(4)])
    k=log(2/sqrt(3))
    print(f'Optimized fixed-allocation total-read exponents: adaptive {k/2:.12f}; fixed {k/3:.12f}.')
    assert 15**16 * 5**24 * 2**66 < 8**16 * 12**24 * 3**33
    assert 5**20 * 2**6 < 4**12 * 8**8 * 3**3
    def kl(v):
        return v*log(v/.75)+(1-v)*log((1-v)/.25)
    rs=[kl(.4)/3,2*k/3,11*k/20,kl(.6)/3+9*k/20]
    print('Early/late calibration four certified rates:',[round(r,12) for r in rs])

if __name__=='__main__':
    check_worlds()
    verify()
