"""Exact field arithmetic for the synthetic calibration/identity gate."""
from fractions import Fraction as F
from itertools import permutations, product

Z=(0,0)
I=(1,0)
W=(0,1)
WW=(-1,-1)


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def mul(a,b):
    x,y=a
    c,d=b
    return (x*c-y*d,x*d+y*c-y*d)


def inv(a):
    c=bar(a)
    n=norm(a)
    return tuple(F(b,n) for b in c)


def bar(a):
    x,y=a
    return (x-y,-y)


def norm(a):
    x,y=a
    return x*x-x*y+y*y


def amp(a,n):
    return (a[0]*n,a[1]*n)


def summ(a):
    s=Z
    for x in a:
        s=add(s,x)
    return s


def apply(p,t):
    return tuple(t[j] for j in p)


def sc(s,t):
    return tuple(mul(s,a) for a in t)


def prodconj(a,b):
    return summ(mul(bar(x),y) for x,y in zip(a,b))


def dist(a,b):
    return sum(norm(add(x,amp(y,-1))) for x,y in zip(a,b))


def autocorr(t,p):
    return prodconj(t,apply(p,t))


def sym(t):
    out={}
    for p in permutations(range(len(t))):
        sample=apply(p,t)
        q=mul(sample[0],inv(t[0]))
        if sc(q,t)==sample:
            out[p]=q
    return out


tp=(I,W,WW)
tm=(I,WW,W)
cycles=[(0,1,2),(1,2,0),(2,0,1)]
qs=tuple({I,W,WW,amp(I,-1),amp(W,-1),amp(WW,-1)})


def check_orbits():
    a,b=sym(tp),sym(tm)
    assert set(a)==set(b)==set(cycles)
    assert {p for p in a if a[p]==b[p]}=={cycles[0]}
    whole=tp+tm
    ds={}
    for p in permutations(range(3)):
        ts=apply(p,tp)+apply(p,tm)
        c=prodconj(whole,ts)
        ds[p]=min(dist(whole,sc(q,ts)) for q in qs)
        assert ds[p]==2*(6-(0 if c==Z else abs(c[0])))
        if p!=cycles[0]:
            assert ds[p] == (6 if p in cycles else 12)
    assert min(v for p,v in ds.items() if p!=cycles[0])==6
    # Anchor through the same relative gauge: one slot's calibrated multiplex
    # ratio has three distinct phases, while its product remains gauge-ambiguous.
    ratios=tuple(mul(x,inv(y)) for x,y in zip(tp,tm))
    assert set(ratios)=={I,W,WW}
    assert mul(mul(*ratios[:2]),ratios[2])==I
    a4=sym(tuple((z,0) for z in (1,-1,2,-2)))
    b4=sym(tuple((z,0) for z in (1,2,-1,-2)))
    assert set(a4)=={(0,1,2,3),(1,0,3,2)}
    assert set(b4)=={(0,1,2,3),(2,3,0,1)}
    assert set(a4)&set(b4)=={(0,1,2,3)}
    # Target waveform during finite instants, each with arbitrary complex
    # anonymous branch values. At contact a common value gives a coherent null.
    assert summ(tp)==summ(tm)==Z
    fixtures=tuple(product(range(-1,2),repeat=2))
    tests=0
    for pulse in product(fixtures,repeat=3):
        for p in cycles:
            for tag,auto in [(tp,a),(tm,b)]:
                raw=summ(mul(t,x) for t,x in zip(tag,pulse))
                perm=summ(mul(t,x) for t,x in zip(apply(p,tag),pulse))
                assert raw==mul(inv(auto[p]),perm)
                tests+=1
    print(f'PASS calibrated chiral tags, 6 matchings, 48 four-tag checks, {tests} linear target-waveform identities')


def check_noise():
    # Allowed relative phase differences for δ=0, π/6, π/3 restricted to the
    # hexagonal unit grid. The analytic argument certifies the continuous
    # maxima at exactly these endpoints, so this grid does not stand alone.
    levels=[{I},{I,amp(W,-1),amp(WW,-1)},
            {I,amp(W,-1),amp(WW,-1),W,WW}]
    maxima=[]
    for phases in levels:
        scores=[]
        for p in permutations(range(3)):
            if p==cycles[0]:
                continue
            a,b=autocorr(tp,p),autocorr(tm,p)
            scores.extend(norm(add(a,mul(q,b))) for q in phases)
        maxima.append(max(scores))
    assert maxima==[9,27,36]
    # Equality witness for the exact common-reference deterministic error.
    x=tp+tm
    p=cycles[1]
    y=sc(amp(I,-1),apply(p,tp)+apply(p,tm))
    mid=tuple(amp(add(a,b),F(1,2)) for a,b in zip(x,y))
    assert dist(x,mid)==dist(y,mid)==F(3,2)
    # Nonzero relative-phase tolerance can alone produce complete alias:
    # admissible phases ±π/3 have a 120-degree discrepancy. Choose global
    # phase W^{-1} for the cycled target to match the positive-view samples.
    H=amp(W,-1) # -π/3
    L=amp(WW,-1) # +π/3
    yep0=tp+sc(L,tm)
    yep1=sc(WW,apply(p,tp))+sc(mul(WW,H),apply(p,tm))
    assert yep0==yep1
    # General separate two-view distance certificate, rational at these six
    # rotations and amplitude grid. Complete-square identity verifies choice.
    checks=0
    for p in permutations(range(3)):
        for tag in (tp,tm,tp+tm):
            q=(p if len(tag)==3 else tuple(p)+tuple(i+3 for i in p))
            t2=apply(q,tag)
            a=len(tag)
            min_gap=min(dist(tag, sc(w,t2)) for w in qs)
            for r,s in product([F(1),F(5,4),F(2)],repeat=2):
                for w in qs:
                    d=dist(sc((r,0),tag),sc(mul((s,0),w),t2))
                    c=prodconj(tag,sc(w,t2))[0] - prodconj(tag,sc(w,t2))[1]/F(2)
                    assert d==a*(r*r+s*s)-2*r*s*c
                    assert d>=min_gap
                    checks+=1
    print('PASS phase tolerances 0, π/6, π/3: max squared correlations 9, 27, 36')
    print(f'PASS {checks} gain/distance identities, sharp midpoint and unreferenced-cycle boundary')


if __name__=='__main__':
    check_orbits()
    check_noise()
