"""Exact FIR power, phase collisions, strict transfer and worst-case guard checks."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod


def cxmul(a,b):
    x,y=a; p,q=b
    return x*p-y*q,x*q+y*p


def cxnorm2(a):
    return a[0]**2+a[1]**2


def cxdiff(a,b):
    return a[0]-b[0],a[1]-b[1]


def unit(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def convolve(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return tuple(c)


def evaluate(a,z):
    x,y=Q(0),Q(0)
    for c in a[::-1]:
        x,y=cxmul((x,y),z)
        x+=c
    return x,y


def ev_quadratic(a,t):
    # Evaluate modulo z^2-t*z+1, covering the irrational sine of the fixed pilot.
    x,y=Q(0),Q(0)
    for c in a[::-1]:
        x,y=c-y,x+t*y
    return x,y


def abs_sum(a):
    return sum(map(abs,a))


def autocorr(a):
    acc=[]
    for j in range(len(a)):
        acc.append(sum(a[k]*a[k+j] for k in range(len(a)-j)))
    while acc and not acc[-1]: acc.pop()
    return tuple(acc)


def loss_gap(a,z,tau,step):
    r,s=evaluate(a,z)
    return ((r-tau-step)**2+s*s)-((r-tau+step)**2+s*s)


def mirror_fixture(probes,k=Q(1,4),s=Q(1,4)):
    A=(Q(1),Q(-1))
    for z in probes: A=convolve(A,(Q(1),-2*z[0],Q(1)))
    peak=evaluate(A,(Q(-1),Q(0)))[0]
    S=(s/2,)+(Q(0),)*(len(A)-2)+(s/2,)
    plus=tuple(c+k*v/peak for c,v in zip(S,A))
    minus=tuple(c-k*v/peak for c,v in zip(S,A))
    return A,S,peak,plus,minus


def solve_lagrange(xs,ys,x):
    return sum(y*prod((x-v)/(u-v) for v in xs if v!=u) for u,y in zip(xs,ys))


def main():
    d=3
    k,step=Q(1,4),Q(1,16)
    tau=Q(-7,32)
    A,S,peak,hp,hm=mirror_fixture([(Q(1,2),None)])
    assert hp==tuple(Q(k,12) for k in (2,-1,1,1))
    assert hm==hp[::-1] and autocorr(hp)==autocorr(hm)
    assert autocorr(hp)==(Q(7,144),Q(-1,72),Q(1,144),Q(1,72))
    assert convolve((Q(2),Q(1)),(Q(1),Q(-1),Q(1)))==tuple(12*h for h in hp)
    assert convolve((Q(1),Q(2)),(Q(1),Q(-1),Q(1)))==tuple(12*h for h in hm)
    assert ev_quadratic(hp,Q(1))==ev_quadratic(hm,Q(1))==(0,0)
    assert ev_quadratic(hp,Q(0))==(Q(1,12),Q(-2,12))
    assert ev_quadratic(hm,Q(0))==(Q(2,12),Q(-1,12))
    assert cxnorm2(cxdiff(ev_quadratic(hp,Q(0)),ev_quadratic(hm,Q(0))))==Q(1,72)
    assert loss_gap(hp,(-1,0),tau,step)==Q(-15,128)
    assert loss_gap(hm,(-1,0),tau,step)==Q(1,128)
    assert (Q(0)-tau-step)**2-(Q(0)-tau+step)**2==Q(-7,128)

    rational_menu=[unit(Q(i,10)) for i in range(1,11)]
    test_circle=[(-1,0)]+[unit(Q(i,9)) for i in range(0,29)]
    blind_panels=point_checks=0
    for d in range(1,9):
        maxblind=(d-1)//2
        t=-k+k/(2*4**maxblind)
        for m in range(maxblind+1):
            for p in combinations(rational_menu,m):
                A,S,peak,hp,hm=mirror_fixture(p,k,k)
                assert peak==abs_sum(A)<=2*4**m and peak>0
                assert len(hp)==2*m+2<=d+1
                assert hm==hp[::-1] and autocorr(hp)==autocorr(hm)
                assert abs_sum(hp)<=Q(1,2) and abs_sum(hm)<=Q(1,2)
                # Independent coefficient lower bound for S + k*A/peak.
                assert -k+2*k/peak>t
                assert evaluate(hp,(-1,0))==(k,0) and evaluate(hm,(-1,0))==(-k,0)
                assert evaluate(hp,(1,0))==evaluate(hm,(1,0))==(k,0)
                for z in p:
                    assert evaluate(A,z)==(0,0)
                    assert evaluate(hp,z)==evaluate(hm,z)==evaluate(S,z)
                    assert loss_gap(hp,z,t,step)==loss_gap(hm,z,t,step)<0
                assert loss_gap(hm,(-1,0),t,step)>0
                for z in test_circle:
                    assert cxnorm2(evaluate(hp,z))==cxnorm2(evaluate(hm,z))<=Q(1,4)
                    assert loss_gap(hp,z,t,step)<0
                    point_checks+=1
                blind_panels+=1

    # Exact intensity as a polynomial in x=cos(w), reconstructed from d+1 readings.
    *_ ,hp,hm=mirror_fixture([(Q(1,2),None)])
    xs=[z[0] for z in test_circle[:4]]
    ys=[cxnorm2(evaluate(hp,z)) for z in test_circle[:4]]
    for z in test_circle:
        assert solve_lagrange(xs,ys,z[0])==cxnorm2(evaluate(hm,z))

    # Reversal, factor flips and pure delay shifts are available at identical exact power.
    factor_checks=0
    for n in range(0,5):
        base=(Q(1,4*prod(range(3,n+3))),)
        allH=set()
        for flips in product(range(2),repeat=n):
            h=base
            for j,b in enumerate(flips):
                pair=(Q(1),Q(j+2))
                h=convolve(h,pair[::-1] if b else pair)
            for delay in range(7-n):
                allH.add((Q(0),)*delay+h)
        assert len(allH)>1
        assert len({autocorr(h) for h in allH})==len({sum(h) for h in allH})==1
        assert all(abs_sum(h)==Q(1,4) for h in allH)
        assert any(len({evaluate(h,z) for h in allH})==len(allH) for z in rational_menu)
        factor_checks+=len(allH)

    # Near a signed safety boundary, exact power produces no uniform positive phase gap.
    weak_checks=0
    tau=-Q(7,32)
    b=-8*tau/9
    x=Q(-1,4)  # Cosine of the minimum; imaginary part is not needed.
    assert b*(2*x*x+x-1)==tau and 1-(4*x*x*x-3*x)==Q(5,16)
    for j in range(3,12):
        a=Q(1,2**j)
        hp,hm=(a,b,b,-a),(-a,b,b,a)
        assert autocorr(hp)==autocorr(hm) and abs_sum(hp)==2*b+2*a<1
        assert tau+a*Q(5,16)>tau>tau-a*Q(5,16)
        for z in test_circle:
            p,m=evaluate(hp,z),evaluate(hm,z)
            s=((p[0]+m[0])/2,(p[1]+m[1])/2)
            assert cxnorm2(cxdiff(p,s))==cxnorm2(cxdiff(m,s))<=(2*a)**2
            assert p[0]>=tau
            weak_checks+=1

    print("Degree-3 taps /12: (2,-1,1,1) and (1,1,-1,2).")
    print("Exact same full autocorrelation, coherent DC and 60-degree complex probe.")
    print("Patch loss delta: -7/128 for both at 60 degrees; at Nyquist -15/128 versus +1/128.")
    print("90-degree alternative reports differ by squared complex distance 1/72.")
    print(f"Fixed blind panels: {blind_panels}; exact full-response rational evaluations: {point_checks}.")
    print(f"Alternative spectral candidate replays: {factor_checks} factor/shift filters; "
          f"uniform-noise obstruction checks: {weak_checks}.")
    print("No RF acquisition, calibration attestation, host score, or hardware-energy measurement.")


if __name__=="__main__":
    main()
