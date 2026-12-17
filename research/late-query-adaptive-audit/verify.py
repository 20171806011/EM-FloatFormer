from fractions import Fraction as F
from itertools import product
from math import ceil, log

def sizes(k):
    while k>1:
        yield k
        k=(k+1)//2

for k in range(2,4097):
    ns=list(sizes(k))
    assert all(m*2**r>=k and (m-1)*2**r<k for r,m in enumerate(ns))
    assert sum(ns)<=3*k
    assert sum((r+1)*m for r,m in enumerate(ns))<=8*k

# Small exact smoke test of transcript branching and confirmation independence.
def result(pool,p):
    if len(pool)==1:
        return p[pool[0]],F(1)
    rate=mass=F(0)
    for y in product((0,1),repeat=len(pool)):
        w=F(1)
        for i,v in zip(pool,y):
            w*=p[i] if v else 1-p[i]
        nxt=tuple(i for _,i in sorted(zip(y,pool),key=lambda a:(-a[0],a[1]))[:(len(pool)+1)//2])
        out,submass=result(nxt,p)
        rate+=w*out
        mass+=w*submass
    return rate,mass

checks=0
for k in range(2,6):
    for bad in (-1,*range(k)):
        p=[F(3,4) if j==bad else F(1,2) for j in range(k)]
        out,mass=result(tuple(range(k)),p)
        assert mass==1
        assert out==F(1,2) if bad==-1 else F(1,2)<out<=F(3,4)
        checks+=1
print(f"4095 integer schedule checks; {checks} exact transcript smoke tests")
for k in (20,100,1000):
    d=alpha=beta=.1
    total=sum(m*ceil(2/d**2*log(3*2**(r+1)/beta)) for r,m in enumerate(sizes(k),1))
    total+=ceil(2/d**2*log(max(1/alpha,2/beta)))
    print(f"K={k}; explicit conservative hard cap={total}")
