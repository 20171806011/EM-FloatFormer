"""Exact rational sign/guard stress test; no sampling from the Gaussian model."""
from fractions import Fraction as F
from itertools import product


def sign(x):
    return 1 if x >= 0 else -1


def cache(c,s,h):
    if c >= 0:
        return 2 if s >= 0 else 0
    if s >= 0 or -s <= h:
        return 1
    return 0 if -c <= h else 2


def decode(m,q,y,h):
    # Independent table for the expected branches.
    return (
        (-1,-1) if m == 0 else
        (1,1) if m == 1 else
        (1,-1) if y >= -h/2 else (-1,1)
    )[q]


def arc(t):
    return ((1-t*t)/(1+t*t), 2*t/(1+t*t))


def sample(h):
    ts={F(i,32) for i in range(33)} | {i*h/16 for i in range(25) if i*h/16 <= 1}
    return { (u*a,v*b)
             for t in ts
             for x,y in [arc(t)]
             for a,b in ((x,y),(y,x))
             for u,v in product((-1,1),repeat=2) }


def main():
    n_sources = n_reports = 0
    n_deliberate = [0,0]
    for power in range(2,15):
        h=F(1,2**power)
        assert 2*h*h < 1
        phases = sample(h)
        # This grid hits y=mean±h/2; the exact phase-cut ties are tested below.
        table={}
        robust_sign_records=[[],[]]
        for c,s in sorted(phases):
            assert c*c+s*s == 1
            assert not (abs(c)<=h and abs(s)<=h)
            m=cache(c,s,h)
            table[c,s]=m
            n_sources+=1
            if m == 2:
                assert (c>=0 and s>=0) or (c < -h and s < -h)
            for q in range(2):
                mu,t = ((c,s),(s,-c))[q]
                want = sign(s) if q == 0 else -sign(c)
                if t:
                    assert want==sign(t)
                if m==2:
                    robust_sign_records[q].append((mu,want))
                miss_expected = c < 0 and s < 0 and ((-s <= h) if q == 0 else (-c <= h))
                for j in range(-8,9):
                    y=mu+j*h/16
                    fail=decode(m,q,y,h)!=want
                    assert fail==miss_expected
                    if fail:
                        assert abs(t)<=h
                        n_deliberate[q]+=1
                    n_reports+=1
        assert set(table.values()) == {0,1,2}
        for records in robust_sign_records:
            groups = {p:[mu for mu,d in records if d==p] for p in (-1,1)}
            high,low = sorted(groups.values(), key=lambda xs:max(xs),reverse=True)
            assert min(high)-max(low) > h
    # Exact C/S boundary at h, both target axes, and all four coordinate axes.
    h=F(7,25); c,s=-F(24,25),-h
    assert c*c+s*s==1 and h*h<=F(1,8)
    assert cache(c,s,h)==1 and cache(s,c,h)==0
    for cc,ss in ((c,s),(s,c)):
        for q, (mu,t) in enumerate(((cc,ss),(ss,-cc))):
            pred=decode(cache(cc,ss,h),q,mu,h)
            assert pred==sign(t) or abs(t)<=h
    for c,s in ((1,0),(-1,0),(0,1),(0,-1)):
        for q,(mu,t) in enumerate(((c,s),(s,-c))):
            assert decode(cache(c,s,F(1,4)),q,mu,F(1,4))*abs(t)==t
    print("Exact rational phase/threshold cases:",n_sources)
    print("Matched guarded report checks (two tasks, both threshold endpoints):",n_reports)
    print("Deliberate small-target errors only, by task:",*n_deliberate)
    print("Exactly three used labels per checked width; no Gaussian probabilities numerically inferred.")


if __name__=="__main__":
    main()
