"""Exact synthetic checks for a two-read continuous calibrated gain."""
from fractions import Fraction as F
from itertools import product


def target(t,s,z,y):
    return z+t*s*y


def payload(a,z,y):
    return z+a*y


def clip(s):
    return min(F(1),max(F(-1),s))


def ceil(s):
    return -(-s//1)


def count(d,eps):
    return max(1,ceil(d/(2*eps)))


def center(y,n):
    k=min(n-1,(n*(y-1))//1)
    return 1+(k+F(1,2))/n


def holes(A):
    # compact interval, finite nonempty knob settings
    A=sorted(set(A))
    probes=[F(-1),F(1)]+[(u+v)/2 for u,v in zip(A,A[1:])]
    d,s=max((min(abs(s-a) for a in A),s) for s in probes)
    return d,s


def nearest(A,w):
    return min(A,key=lambda a:abs(a-w))


def test_noise():
    visited=0
    for eps in [F(1,4),F(1,11),F(1,29)]:
        eta=eps/8
        # Raw noise 3eta/2 encloses any normalized noise of radius eta.
        for y,z,s,t,e,f in product([1+F(j,7) for j in range(8)],
            [F(-4),F(-2),F(0),F(1),F(4)],[F(j,7) for j in range(-7,8,2)],
            [F(-1),F(-2,5),F(0),F(4,7),F(1)],[-eta,F(0),eta],
            [-3*eta/2,F(0),3*eta/2]):
            sh=clip(s+e)
            a=t*sh
            obs=payload(a,z,y)+f
            assert abs(obs-target(t,s,z,y))<=eps
            n=count(F(2),eps)
            yh=center(y,n)
            # Fixed a=0. The tighter old bin gives up to epsilon/2 of grid error.
            assert abs((z+f)+t*sh*yh-target(t,s,z,y))<=eps
            visited+=1
    print(f"bounded two-read noise: {visited} exact full-frame active and fixed checks")


def test_menu():
    many=0; worst=0
    menus=[[F(0)],[F(-1),F(1)],[F(-1),F(1,4),F(1)]]
    menus.extend([[F(k,m) for k in range(-m,m+1)] for m in range(2,25)])
    for A,eps in product(menus,[F(1,5),F(1,29),F(1,109)]):
        d,ss=holes(A)
        n=count(d,eps)
        for y,s,t in product([1+F(j,53) for j in range(54)],
            [F(-1),ss,F(-1,3),F(0),F(17,23),F(1)],
            [F(-1),F(0),F(2,3),F(1)]):
            a=nearest(A,t*s); yhat=center(y,n); z=F(5,4)
            assert abs(payload(a,z,y)+(t*s-a)*yhat-target(t,s,z,y))<=eps
            many+=1
        # Every possible active second action at the worst s is challenged
        # with the same valid late report r=0 (not an actual acquisition).
        if n>1:
            y1,y2=F(1),1+F(1,n-1)
            for a in A:
                z1,z2=-a*y1,-a*y2
                assert -4<=z1<=4 and -4<=z2<=4
                assert payload(a,z1,y1)==payload(a,z2,y2)==0
                assert abs(target(1,ss,z1,y1)-target(1,ss,z2,y2))>2*eps
                worst+=1
        nfix=count(F(1),eps)
        for a in A:
            for j in range(max(0,nfix-1)):
                y,y2=1+F(j,nfix-1),1+F(j+1,nfix-1)
                s=F(-1) if a>0 else F(1)
                assert abs(target(1,s,-a*y,y)-target(1,s,-a*y2,y2))>2*eps
    print(f"finite menu optimum: {many} rounded upper instances; {worst} active worst-hole common-report guards")


def interval(a,b):
    return max(F(0),b-a)


def exact_tv_controls():
    checked=0
    B=F(4)
    for a,y in product([F(i,31) for i in range(-31,32)],[1+F(k,41) for k in range(42)]):
        assert interval(max(-1,a-F(1,2)),min(1,a+F(1,2)))<=1
        shift=a*(y-1)
        overlap=interval(max(-B,-B+shift),min(B,B+shift))
        assert 1-overlap/(2*B)==abs(shift)/(2*B)<=F(1,8)
        checked+=1
    print(f"fresh independent uniform reference: {checked} exact shifted-density/selector interval controls")


def static_fibers():
    tested=0
    for s,a,u,tol,out in product([F(i,10) for i in range(-10,11,2)],
        [F(i,10) for i in range(-10,11,2)],[F(-6),-1,F(0),1,F(6)],
        [F(1,20),F(1,8)],[F(-6),-1,F(0),1,F(6)]):
        d=s-a
        if not d:
            continue
        y1,y2=sorted([(out-tol-u)/d,(out+tol-u)/d])
        mass=interval(max(y1,1),min(y2,2))
        assert mass<=min(1,2*tol/abs(d))
        tested+=1
    print(f"static success fibers: {tested} exact rational interval controls")
    print("synthetic/model arithmetic only; no signal, receiver, hardware or performance run")


if __name__=="__main__":
    test_noise()
    test_menu()
    exact_tv_controls()
    static_fibers()
