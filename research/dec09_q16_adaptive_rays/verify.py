"""Exact Gaussian-rational replay; no external data or instrument."""
from fractions import Fraction as F
from itertools import permutations,product,combinations
from collections import Counter

ZERO=(0,0)
ONE=(1,0)
I=(0,1)


def c(a,b=0):
    return F(a),F(b)


def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[0],-x[1]


def sub(x,y):
    return add(x,neg(y))


def mul(x,y):
    return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]


def bar(x):
    return x[0],-x[1]


def norm(x):
    return x[0]**2+x[1]**2


def div(x,y):
    a,b=mul(x,bar(y))
    n=norm(y)
    return F(a,n),F(b,n)


def det(a,b):
    return sub(mul(a[0],b[1]),mul(a[1],b[0]))


def coords(a,b,c):
    d=det(a,b)
    return div(det(c,b),d),div(det(a,c),d)


def conjvec(v):
    return tuple(bar(z) for z in v)


def vadd(x,y):
    return tuple(add(a,b) for a,b in zip(x,y))


def vs(k,x):
    return tuple(mul(k,a) for a in x)


def rv(t):
    return (ZERO,ONE) if t is None else (ONE,t)


def ray(v):
    return None if v[0]==ZERO else div(v[1],v[0])


def key(t):
    return (0,0,0) if t is None else (1,*t)


def orbit(t):
    return (t,) if t is None or t==bar(t) else tuple(sorted((t,bar(t)),key=key))


def orient_key(tps):
    return tuple(key(t) for t in tps)


def signature(triple):
    t=tuple(None if x is None else bar(x) for x in triple)
    return min(orient_key(triple),orient_key(t))


def fit(inputs,outputs):
    a,b,z=tuple(map(rv,inputs))
    d,e,h=tuple(map(rv,outputs))
    x=coords(a,b,z)
    y=coords(d,e,h)
    d,e=vs(div(y[0],x[0]),d),vs(div(y[1],x[1]),e)
    def launch(t):
        l,m=coords(a,b,rv(t))
        return vadd(vs(l,d),vs(m,e))
    return launch


def candidates(inputs,orbits):
    seen={}
    for xs in product(*orbits):
        if len(set(xs)) != 3:
            continue
        ss=signature(xs)
        if ss not in seen:
            f=fit(inputs,xs)
            assert tuple(ray(f(t)) for t in inputs)==xs
            seen[ss]=f
    return seen


def s12(z):
    x,y=z
    t=norm(x)+norm(y)
    assert t
    return F(norm(x)-norm(y),t),F(2*mul(bar(x),y)[0],t)


def orbit_sig(pair):
    return s12(rv(pair[0]))


def l2(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))


def check_candidate_counts():
    inputs=(c(0),None,c(1))
    extra=tuple(map(c,(-4,-3,-2,-1,2,3,4)))
    rays=(None,c(0),c(1),c(-1))+tuple(c(a,b) for a,b in product((0,1,-1,2),(1,-1)))
    counts=Counter()
    resolved=0
    adjacent=0
    for witnessed in permutations(rays,3):
        obs=tuple(map(orbit,witnessed))
        fs=candidates(inputs,obs)
        distinct_nonreal=len(set(x for x in obs if len(x)==2))
        assert len(fs)==2**max(distinct_nonreal-1,0)
        assert signature(witnessed) in fs
        cnt=len(fs)
        counts[cnt]+=1
        if cnt==1:
            continue
        forecasts=[tuple(s12(f(t)) for t in extra) for f in fs.values()]
        for a,b in combinations(forecasts,2):
            assert sum(x==y for x,y in zip(a,b))<=1
            adjacent+=1
        columns=list(zip(*forecasts))
        # All candidates are profiled before reading the fourth.
        gap,ti=max((min(l2(a,b) for a,b in combinations(col,2)),i)
                   for i,col in enumerate(columns))
        assert gap>0
        assert len(set(columns[ti]))==cnt
        resolved+=1
    print(f'PASS candidate orbit counts {sorted(counts.items())}; {resolved} adaptive-fourth panels, {adjacent} pairwise collision audits')


def check_fixed_four_fails():
    # Old pin inverse transformation with r=1,s=-1,k=1/4 has rational root.
    def J(t):
        x,y=rv(t)
        return add(mul(c(F(1,2)),x),y),mul(I,add(mul(c(F(-1,2)),x),y))
    def K(t):
        if t is None:
            return vs(c(F(1,4)),J(t))
        return J(mul(c(F(1,4)),t))
    for t in (c(0),None,c(1),c(-1)):
        assert s12(J(t))==s12(K(t))
    assert s12(J(c(2)))!=s12(K(c(2)))
    print('PASS an ordinary fourth ray can collide; alternate fourth separates exactly')


def check_adversarial_three():
    vals=(c(0), None)+tuple(map(c,[1,-1,2,-2,3,-3,4,-4,5,-5]))
    truths=(c(0,1),c(1,1),c(2,1))
    for start in range(len(vals)):
        for salt in range(1,9):
            used=[]
            observed=[]
            for i in range(3):
                remaining=[t for t in vals if t not in used]
                # The first is fixed; later the tester's input depends on the
                # actual preceding S1,S2, and not on a lifted sign.
                mixing=sum(w.numerator+w.denominator for z in observed for w in orbit_sig(z))
                chosen=remaining[(start+salt*mixing)%len(remaining)]
                used.append(chosen)
                observed.append(orbit(truths[i]))
            fs=candidates(tuple(used),tuple(observed))
            assert len(fs)==4
            for fit_j in fs.values():
                assert all(orbit(ray(fit_j(t)))==v for t,v in zip(used,observed))
    print(f'PASS {len(vals)*8} exact outcome-adaptive three-probe transcripts with four admissible classes')


def check_small_margin():
    # Stable well-conditioned J,K approach I while inducing identical first
    # three linear power reports. Not a claim about noisy first-round data.
    for j in range(3,15):
        e=F(1,2**j)
        def jones(t):
            x,y=rv(t)
            return add(x,mul(c(0,e),y)),add(mul(c(0,-e),x),y)
        d1=c(1+e*e,-2*e)
        d2=c(1+e*e,2*e)
        def wrong(t):
            return vs(d1,jones(mul(div(d2,d1),t))) if t is not None else vs(d2,jones(t))
        assert all(s12(jones(t))==s12(wrong(t)) for t in (c(0),None,c(1)))
        assert s12(jones(c(2)))!=s12(wrong(c(2)))
        for t in tuple(map(c,range(-8,9)))+(None,):
            assert l2(s12(jones(t)),s12(wrong(t)))<=64*e*e
    print('PASS nearby nonconjugate calibrations: identical base reports and shrinking fourth-report gap')


if __name__=='__main__':
    check_candidate_counts()
    check_fixed_four_fails()
    check_adversarial_three()
    check_small_margin()
