"""Exact rational replay of the passive cascade and two leakage routes."""
from fractions import Fraction as Q
from itertools import product
from random import Random


def impulse(r,s,n):
    return [sum(r**k*s**(t-k) for k in range(t+1)) for t in range(n)]


def rollout(a,c,l0,l1,u,v):
    assert len(u)==len(v)
    x=y=prev=0
    ys=[]
    for ut,vt in zip(u,v):
        x=a*x+ut+l0*vt+l1*prev
        y=c*y+x+vt
        ys.append(y)
        prev=vt
    return ys


def pure_projection(h,g,delta,l0):
    d=[delta*x for x in g]
    ln=dot(h,h)
    lam=max(-2*l0,min(2*l0,dot(d,h)/ln))
    return [x-lam*y for x,y in zip(d,h)]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def gain(h,g,delta,l0,v):
    return delta*abs(dot(g,v))-2*l0*abs(dot(h,v))


def check_recursions():
    poles=[Q(0),Q(1,5),Q(1,3),Q(1,2),Q(2,3),Q(3,4)]
    rng=Random(619)
    equal=checked=0
    for r,s in product(poles,repeat=2):
        if r>=s:
            continue
        for rep in range(8):
            u=[Q(rng.randrange(-4,5),4) for _ in range(9)]
            v=[Q(rng.randrange(-4,5),4) for _ in range(9)]
            h=impulse(r,s,len(u))
            ell0=Q(rng.randrange(-8,9),8)
            for (a,c) in ((r,s),(s,r)):
                ell1=Q(rng.randrange(-8,9),8)
                y=rollout(a,c,ell0,ell1,u,v)
                aux=[p+(1+ell0)*q+(ell1-a)*(v[i-1] if i else 0)
                     for i,(p,q) in enumerate(zip(u,v))]
                direct=[sum(h[t-i]*aux[i] for i in range(t+1)) for t in range(len(y))]
                assert y==direct
                checked+=len(y)
            l=(s-r)/2
            assert rollout(r,s,ell0,-l,u,v)==rollout(s,r,ell0,l,u,v)
            assert rollout(r,s,0,0,u,[0]*len(v))==rollout(s,r,0,0,u,[0]*len(v))
            equal+=len(u)
    print(f'PASS {checked} eliminated-recurrence outputs and {equal} all-pole-swap alias checks')


def check_projection():
    axes=0
    for a,b in ((Q(0),Q(2,3)),(Q(1,5),Q(4,5)),(Q(1,4),Q(3,4))):
        for T in range(1,5):
            h=tuple(reversed(impulse(a,b,T+1)))
            g=h[1:]+(0,)
            for l0,l1 in product((Q(0),Q(1,32),Q(1,8),Q(1,3)),repeat=2):
                d=b-a-2*l1
                if d<=0:
                    continue
                match=pure_projection(h,g,d,l0)
                bound2=dot(match,match)
                assert gain(h,g,d,l0,match)==bound2
                for u in product((-1,0,1),repeat=T+1):
                    if (goal:=gain(h,g,d,l0,u))>0:
                        assert goal**2<=bound2*dot(u,u)
                    axes+=1
    print(f'PASS {axes} finite waveform checks of the exact nuisance projection bound')


def check_tap():
    n=0
    vals=[Q(a,8) for a in range(5)]
    for delta,l,x,e in product(vals,repeat=4):
        if delta==0:
            continue
        L=[Q(t,8) for t in range(-int(8*l),int(8*l)+1)]
        got=any(abs(a-b)<=2*x and abs(delta+a-b)<=2*e
                for a,b in product(L,repeat=2))
        assert got==(delta<=2*min(l,x)+2*e)
        n+=1
    print(f'PASS {n} delayed-route and independent leakage-tap interval panels')


def check_two_ticks():
    r,s=Q(1,4),Q(3,4)
    ell=Q(1,8)
    pulse=(Q(1),0)
    notch=(Q(1),Q(-1))
    u=(0,0)
    assert rollout(r,s,-ell,-ell,u,pulse)[-1]==rollout(s,r,ell,ell,u,pulse)[-1]==Q(1,2)
    ranges=[]
    for a,c in ((r,s),(s,r)):
        reports=[rollout(a,c,l0,l1,u,notch)[-1] for l0,l1 in product((-ell,ell),repeat=2)]
        ranges.append((min(reports),max(reports)))
    assert ranges==[(Q(-3,8),Q(-1,8)),(Q(-7,8),Q(-5,8))]
    assert ranges[0][0]-ranges[1][1]==Q(1,4)
    print('PASS one-pulse alias vs signed two-tick notch, exact terminal error threshold <1/8')


if __name__=='__main__':
    check_recursions()
    check_projection()
    check_tap()
    check_two_ticks()
