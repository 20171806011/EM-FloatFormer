"""Small exact checks, not a proof of the continuous width."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import json


def record_table(limit):
    """minimize |sin(d theta)| = |b_d|/5^d, no angle evaluation."""
    a,b,c = 1,0,None
    out = []
    for d in range(1,limit+1):
        a,b = 3*a-4*b,4*a+3*b
        assert b % 5 == 4
        if c is not None:
            c *= 5
        if c is None or abs(b)<c:
            if d>1:
                # c is min over earlier |sin| expressed at denominator 5^d
                assert (2*d*c)**2 > 8*25**d
            out.append(d)
            c = abs(b)
    return out


def scale(t):
    s = isqrt(t-1)+1
    j = (s-1).bit_length()
    h = 5*j+12
    n = t//(4*h)
    u = (s+h-1)//h
    if n and t>=8*h and s>=h and n*n*t>=128**2 and n**4*t>=1024**2:
        assert 8*h*n >= t
        assert h*u*u <= 128*n and h*u>=s
        assert 3**(2*(j+3))>5*s*2**(2*(j+3))
        k = isqrt(n**4*t)//512
        assert (1024*k)**2>=n**4*t and (512*k)**2<=n**4*t
        return dict(T=t,S=s,J=j,h=h,n=n,U=u,grid_side=k)


def rot(d):
    a,b = 1,0
    for _ in range(abs(d)):
        a,b = 3*a-4*b,4*a+3*b
    return Q(a,5**abs(d)),Q(b if d>=0 else -b,5**abs(d))


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]


def norm2(x):
    return x[0]**2+x[1]**2


def sub(x,y):
    return x[0]-y[0],x[1]-y[1]


def first_edge(t):
    dates = [i for i in range((t+3)//4,3*t//8+1) if i%2==0]
    for d in range(2, t//8+1, 2):
        s2 = rot(d)[1]**2
        if 4 < t*t*s2 and 4*t*s2 <= 1 and dates[-1]-dates[0]>=d:
            return dates[0],dates[0]+d


def no_read(t):
    """Integer-grid physical loader, usable as a postselector ignoring its receipt."""
    s = isqrt(t-1)+1
    scale = t*t*s
    def step(m,u):
        def rnd(x):
            return int((x+Q(1,2))//1)
        return (rnd(Q(3*m[0]-4*m[1],5)+t*s*u),
                rnd(Q(4*m[0]+3*m[1],5)))
    i,j = first_edge(t)
    m = (0,0)
    for _ in range(j):
        m = step(m,0)
        assert m==(0,0)
    checked=0
    for w in product([Q(0),Q(1,2),Q(1)],repeat=6):
        m=(0,0)
        r=(Q(0),Q(0))
        for u in w:
            m=step(m,u)
            a,b=mul(r,rot(1))
            r=a+u/t,b
        assert t**3*norm2(sub((Q(m[0],scale),Q(m[1],scale)),r))<=1
        checked+=1
    return dict(T=t,edge=[i,j],shared=[0,0],six_tick_words=checked,
                note="Tests only; the proof for all real words uses orthogonality.")


def collisions(t):
    """Designed offset makes one collision non-vacuous at zero delay.
    These vectors test the geometric lemma, not claimed to be history classes."""
    s=isqrt(t-1)+1
    b=(Q(3,s),Q(0))
    assert t*norm2(b)>4
    exps=range(0,64,2)
    shifts=[mul(rot(-j),b) for j in exps]
    p=[(Q(0),Q(0)),(Q(3,s)+Q(1,t*s),Q(0))]
    for i in range(2,10):
        p.append((Q(2*(i%2),s),Q(4*(i-1),s)))
    assert max(norm2(sub(x,y)) for x,y in product(p,repeat=2))<=1
    assert min(t*norm2(sub(x,y)) for x,y in product(p,repeat=2) if x!=y)>4
    assert min(t**3*norm2(sub(x,y)) for x,y in product(shifts,repeat=2) if x!=y)>32
    counts=[0]*len(shifts)
    for x,y in product(p,repeat=2):
        near=[i for i,a in enumerate(shifts) if t**3*norm2(sub(sub(x,y),a))<=8]
        assert len(near)<=1
        for i in near:
            counts[i]+=1
    assert 0<sum(counts)<=len(p)**2
    assert 2*min(counts)<=len(p)
    return dict(T=t,p=len(p),lengths=len(shifts),ordered_tests=len(p)**2*len(shifts),
                hits=sum(counts),best_kept=2*len(p)-min(counts))


def finite_growth():
    # Z/NZ: A and A+d merge iff i-j=d, hence each ordered pair at most once.
    count=0
    for n in range(2,12):
        for m in range(1,2**n):
            a={i for i in range(n) if (m>>i)&1}
            if 2*len(a)>n:
                continue
            b=[{(i+d)%n for i in a} for d in range(n)]
            assert sum(len(a&x) for x in b)==len(a)**2
            assert 2*max(len(a|x) for x in b)>=3*len(a)
            count+=1
    return count


if __name__=="__main__":
    records=record_table(50000)
    horizons=[2*q for q in records if q>128]
    t=next(t for t in horizons if first_edge(t) is not None)
    print(json.dumps({"record_limit":50000,"strict_records":records,
            "admissible_constants":[v for t0 in horizons if (v:=scale(t0))],
            "edge_reuse":no_read(t),
            "geometric_collisions":[collisions(t0) for t0 in horizons if t0>2048],
            "cyclic_growth_checks":finite_growth()},
            indent=2,sort_keys=True))

