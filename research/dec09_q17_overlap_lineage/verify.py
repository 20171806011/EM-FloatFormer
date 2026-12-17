from fractions import Fraction as F
from itertools import product


def ramp_integral(D,L,h,w):
    tau=D/L
    assert h>=tau and 0<=w<=1
    def shape(t):
        early=min(D,L*t)
        late=max(0,D-L*(h-t))
        return w*early+(1-w)*late
    knots=sorted({F(0),tau,h-tau,h})
    values=[shape(t) for t in knots]
    assert values[0]==0 and values[-1]==D
    assert all(0<=v-u<=L*(b-a) for u,v,a,b in zip(values,values[1:],knots,knots[1:]))
    return sum((b-a)*(u+v)/2 for a,b,u,v in zip(knots,knots[1:],values,values[1:]))


def halfwidth(D,L,h):
    return D*(h-D/L)/2


def epoch(D,L,h1,h2,g,contact,order,w2):
    gamma=contact*g
    W1=halfwidth(D,L,h1)
    assert 0<g<=2*W1
    # Old negative branch is the negative time reversal of this positive ramp.
    a=D*h1+2*(-ramp_integral(D,L,h1,F(1,2)-gamma/(4*W1)))
    assert a==gamma
    b=a+2*order*ramp_integral(D,L,h2,w2)
    old=(-D,D,D*h1/2,-D*h1/2)
    plateau=(F(0),F(0),*sorted((a/2,-a/2)))
    high_low=(D,-D,(order*b/2)%1,(-order*b/2)%1)
    return old,plateau,high_low


def mirrors():
    tests=0
    for D,L,h1extra,h2extra in product((F(1,8),F(1,4),F(1,2)),
                                         (F(1),F(2)),
                                         (F(1,4),F(1,2),F(3,4)),
                                         (F(0),F(1,16),F(1,4),F(1,2))):
        h1=D/L+h1extra
        h2=D/L+h2extra
        for g,contact,order,mix in product((2*halfwidth(D,L,h1),halfwidth(D,L,h1)),
                                           (-1,1),(-1,1),tuple(F(j,8) for j in range(9))):
            p=epoch(D,L,h1,h2,g,contact,order,mix)
            q=epoch(D,L,h1,h2,g,-contact,-order,mix)
            assert p==q
            tests+=1
    print("monotone-ramp mirrored full old/plateau/new phase observations:",tests)


def arc(center,r):
    center%=1
    if r>=F(1,2):
        return [(F(0),F(1))]
    lo,hi=center-r,center+r
    if lo<0: return [(lo+1,F(1)),(F(0),hi)]
    if hi>=1: return [(lo,F(1)),(F(0),hi-1)]
    return [(lo,hi)]


def cdist(x,y):
    d=(x-y)%1
    return min(d,1-d)


def late_thresholds():
    tests=0
    for g,q,W,e in product((F(1,32),F(1,8),F(7,16)),
                             tuple(F(j,8) for j in range(8)),
                             (F(0),F(1,32),F(1,8),F(1,4)),
                             tuple(F(j,64) for j in range(17))):
        pair=[q-g/2,q+g/2]
        r=W+e
        hit=any(max(lo,a)<=min(hi,b) for (lo,hi),(a,b)
                in product(arc(pair[0],r),arc(pair[1],r)))
        assert hit==(g<=2*(W+e))
        if hit:
            f=sum(pair)/2
            for p in pair:
                diff=f-p
                late=max(-W,min(W,diff))
                xi=diff-late
                assert abs(xi)<=e
                assert (p+late+xi)%1 == f%1
                assert (-p-late-xi)%1 == (-f)%1
        tests+=1
    print("bounded circular guard tests and both-slot midpoint reports:",tests)


def concrete():
    D,L,h1,h2,g=F(1,4),F(1),F(1),F(1,2),F(1,8)
    a,b=halfwidth(D,L,h1),halfwidth(D,L,h2)
    assert (a,b)==(F(3,32),F(1,32))
    assert g<=2*a
    # (sin π/8)^2=(2-√2)/4>1/16 iff 7>4√2.
    assert 49>32
    ca=epoch(D,L,h1,h2,g,1,-1,F(1))
    cb=epoch(D,L,h1,h2,g,1,+1,F(0))
    assert ca[:2]==cb[:2]
    p,q=ca[2][2],cb[2][2]
    assert (p,q)==(F(1,32),F(3,32))
    assert p+F(1,32)==q-F(1,32)==F(1,16)
    assert (ca[2][3]-F(1,32))%1==(cb[2][3]+F(1,32))%1
    print("numeric guard: contact g=1/8; W1=3/32,W2=1/32; exact full late pair aliases at 1/32-turn phase error")
    print("synthetic phase-locked chirps only; no captures, tracking or source-identity field claim")


if __name__=="__main__":
    mirrors()
    late_thresholds()
    concrete()
