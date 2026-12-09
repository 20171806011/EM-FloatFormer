"""Exact replay for the calibrated civilian two-path scalar model."""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement

def sign(a,b):
    # sign(a+b sqrt(3)), exact over rationals
    if a==0: return (b>0)-(b<0)
    if b==0 or (a>0)==(b>0): return (a>0)-(a<0)
    z=a*a-3*b*b
    return ((z>0)-(z<0))*((a>0)-(a<0))

def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(x,y): return x[0]*y[1]-x[1]*y[0]
def norm(x): return dot(x,x)
def point(t): return ((1-t*t)/(1+t*t), 2*t/(1+t*t))
def axis(x): return (-x[1],x[0])
def spread(z): return max(z)-min(z)

def exact_equilateral(u,v,c):
    # Every pair of difference magnitudes in [2u,-u-sqrt3 v,-u+sqrt3 v].
    width_candidates=((3*u,v),(3*u,-v),(0,2*v))
    # For a point on radius c, check max abs of candidates >=3c.
    return any(sign(a-3*c,b)>=0 or sign(-a-3*c,-b)>=0
               for a,b in width_candidates)

def main():
    cs=[Q(i,2) for i in range(1,12)]
    points=sorted(set(point(Q(n,d)) for n in range(-12,13) for d in range(1,6))
                  |{(Q(-1),Q(0))})
    assert all(norm(p)==1 for p in points)
    rays=0; one=0; alias=0
    v0=(Q(1),Q(0))
    for v in points:
        v0v=sub(v,v0)
        a=axis(v0v) if v!=v0 else v0
        assert norm(a)>0 and dot(a,v0v)==0
        one+=1
    for v,w in combinations_with_replacement(points,2):
        es=(sub(v,v0),sub(w,v),sub(v0,w))
        e=max(es,key=norm)
        if e==(0,0): continue
        h=axis(e)
        z=[dot(h,j) for j in (v0,v,w)]
        span=spread(z)
        assert span==abs(cross(sub(v,v0),sub(w,v0)))
        assert 4*span*span<=9*norm(h)
        # At error 3C/4 (here C=1), exploit an exact legal scaled
        # witness. h/sqrt(norm(h)) is the physical direction; all values
        # below are scaled by sqrt(norm(h)), so stay rational.
        lh,uh=min(z),max(z)
        assert (uh-lh)**2 <= Q(9,4)*norm(h)
        live=[2*i for i in z] # centered brightness, scaled
        stale=lh+uh
        shared=[(i+stale)/2 for i in live]
        assert all(16*(p-q)**2<=9*norm(h)
                   for i,j in zip(live,shared) for p,q in ((i,j),(stale,j)))
        # Stale cross phase with same |c| and total P is feasible:
        # its real part scaled by ||h|| is (lh+uh)/2.
        assert 4*norm(h)>=(lh+uh)**2
        alias+=1
    for (u,v),C in product(points,cs):
        u,v=C*u,C*v
        assert exact_equilateral(u,v,C)
        rays+=1
    # Sharp equalities in raw calibrated 2*bright-port units.
    for p,C,e,true,prior,late in (
            (16,4,3,(24,12,12),18,(21,15,15)),
            (8,2,3,(12,6,6),9,(9,9,9))):
        assert p>=2*C
        assert true==(p+2*C,p-C,p-C)
        assert abs(prior-p)<=2*C # stale phase with |c'|=C
        assert all(abs(x-y)<=e for x,y in zip(true,late))
        if len(set(late))>1:
            assert spread(true)==4*e and spread(late)==2*e
            assert all(abs(y-prior)==e for y in late)
        else:
            assert spread(true)==2*e and set(late)=={prior}
    # Exhaust a finite population of true means to independently check
    # common re-emission versus literal copy, including the old report.
    joins=0
    for v in product(range(-3,4),repeat=3):
        for e in [Q(0),Q(1,2),Q(1),Q(3,2),Q(2)]:
            lows=[x-2*e for x in v]; highs=[x+2*e for x in v]
            reemit=max(lows)<=min(highs)
            exact=max(x-e for x in v)<=min(x+e for x in v)
            assert reemit==(spread(v)<=4*e)
            assert exact==(spread(v)<=2*e)
            if reemit:
                s=(max(lows)+min(highs))/2
                z=[Q(x+s,2) for x in v]
                assert all(abs(p-q)<=e for x,y in zip(v,z) for p,q in [(x,y),(s,y)])
            joins+=1
    print("exact controls; one-offset blind directions",one,"equilateral radii/directions",rays)
    print("two fixed-offset longest-side aliases",alias,"three-report interval checks",joins)
    print("re-emitted old center with matched power P=16: live 24,12,12; both report 21,15,15")
    print("literal old number with matched power P=8: live 12,6,6; both report 9,9,9")
    print("controlled none/multiple intervention cases are synthetic; no ancestry or measured detection claim")

if __name__=="__main__":
    main()
