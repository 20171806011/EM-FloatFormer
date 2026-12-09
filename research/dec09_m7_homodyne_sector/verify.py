#!/usr/bin/env python3
"""Independent angle/box checks; exact rational reflections plus numeric secants."""
from fractions import Fraction as Q
from itertools import product
from math import asin, cos, floor, pi, sin, sqrt

def turn(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)

def circle_exact():
    count=0
    for x0,t in product((Q(i,13) for i in range(-20,21)),(Q(j,101) for j in range(1,100))):
        x,y=turn(x0)
        c,s=turn(t)
        assert x*x+y*y==1
        assert c*c+s*s==1 and c>0 and s>0
        # All coordinates and reports below are uniformly multiplied by sqrt(2).
        b=1 if abs(y-x)<=1 else -1
        assert abs(y-b*x)<=1
        states=[(c-b*h*s,b*c+h*s) for h in (-1,1)]
        assert all(u*u+v*v==2 and abs(u-c)==s for u,v in states)
        scores=[x*u+y*v for u,v in states]
        common=sum(scores)/2
        assert all(abs(z-common)<=s for z in scores)
        assert abs(scores[1]-scores[0])==2*s*abs(y-b*x)
        # Dot/determinant pin separation 2h without floating point angles.
        a,d=states
        assert sum(i*j for i,j in zip(a,d))==2*(c*c-s*s)
        assert a[0]*d[1]-a[1]*d[0]==4*c*s
        count+=1
    return count

def root(L,eps,reads):
    lo,hi=0.,L/2
    if eps>=sin(hi): return hi
    for _ in range(68):
        h=(lo+hi)/2
        q=sin(h)*cos((L-2*h)/(2*reads))
        if q<=eps: lo=h
        else: hi=h
    return (hi+lo)/2

def vrange(a,b,axis):
    vals=[cos(a-axis),cos(b-axis)]
    for n in range(floor((a-axis)/pi)-1,floor((b-axis)/pi)+2):
        if a<=axis+n*pi<=b:
            vals.append((-1)**n)
    return max(vals)-min(vals)

def second_projection(t,center):
    return sin(t-center)

def sector_tests():
    upper=lower=fixed=0
    for L,pct in product([pi*i/16 for i in range(1,17)],[.0001,.002,.01,.03,.1,.21,.37,.51,.69,.81,.91,.99]):
        e=pct*sin(L/2)
        H=root(L,e,1)
        A=root(2*H,e,1)
        F=root(L,e,2)
        assert asin(e)-1e-13<=A<F
        assert abs(sin(A)*cos(H-A)-e)<1e-14
        assert abs(sin(F)*cos((L-2*F)/4)-e)<1e-14
        # Check stationary and monotone competitors. For 2H swings
        # closest to a turning point in sector or one of the outer intervals,
        # use actual projection range including both maxima/minima.
        for a in (2*pi*j/55 for j in range(55)):
            w=2*H
            starts=[0.,L-w]
            for n in range(-3,4):
                p=a+n*pi
                if 0<=p<=L:
                    starts.append(max(0.,min(p-w/2,L-w)))
            assert min(vrange(s,s+w,a) for s in starts)<=2*e+4e-13
            lower+=1
        # The actual chosen first projection is monotone sin(t-L/2).
        # Its worst posterior diameter is the root scale, attained at
        # an edge; directly check first report ranges for several hand-tight intervals.
        c=L/2
        assert abs(second_projection(2*H,c)-second_projection(0.,c)-2*e)<5e-13
        for k in range(13):
            p0=L*(k/12)
            signal=second_projection(p0,c)
            for err in (-e,0.,e):
                y=signal+err
                xmin=max(-sin(c),y-e)
                xmax=min(sin(c),y+e)
                if xmax<xmin: continue
                u,v=c+asin(xmin),c+asin(xmax)
                assert v-u<=2*H+5e-12
                assert root(v-u,e,1)<=A+1e-12
                upper+=1
        # Fixed tangent centers at quartiles of the shrunk arc, tested
        # independently using the midpoint-overlap criterion.
        width=L-2*F
        refs=(F+width/4,F+3*width/4)
        for f in (F,L/2):
            for k in range(17):
                mid=f+(L-2*f)*k/16
                sl=max(abs(cos(mid-p)) for p in refs)
                assert sin(f)*sl>=e-2e-13
                fixed+=1
    return lower,upper,fixed

if __name__=='__main__':
    n=circle_exact()
    lo,hi,fx=sector_tests()
    print(f'PASS {n:,} exact two-reflection same-report cases with rational phasors')
    print(f'PASS {lo:,} first-axis contiguous-posterior comparisons, {hi:,} adaptive posteriors, {fx:,} fixed-placement checks (numerical)')
    for L in (pi/2,pi):
        for e in (.01,.10,.30):
            h=root(L,e,1)
            a=root(2*h,e,1)
            f=root(L,e,2)
            print(f'sector L/pi={L/pi:.1f}, bound={e:.2f}: adaptive radius={a:.8f}, fixed radius={f:.8f}')
