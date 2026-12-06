"""Exact Fraction regression for a manufactured transient flux cache test."""
from fractions import Fraction as F
from itertools import product
import json


def add(a,b):
    c=[F(0)]*max(len(a),len(b))
    for p in (a,b):
        for j,v in enumerate(p): c[j]+=v
    return c

def scale(a,s):
    return [x*s for x in a]

def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def diff(a):
    return [i*a[i] for i in range(1,len(a))] or [F(0)]

def val(a,x):
    y=0
    for v in reversed(a): y=y*x+v
    return y

def integral(a,m=0):
    return sum(v/F(j+m+1) for j,v in enumerate(a))

B=[F(2),F(1,4),-F(1,4)]
PHI=[F(0),-F(1),F(3),-F(2)]
A=[F(0),F(1,10),-F(1,10)]

def manufacture(a,da):
    T=add(B,scale(PHI,a))
    Tx=diff(T)
    fs=add(scale(PHI,da),scale(diff(mul(T,Tx)),-1))
    left=val(T,0)*val(Tx,0)
    right=-val(T,1)*val(Tx,1)
    return T,fs,left,right

def p1_moment(T,n):
    # Exact integral of x times the piecewise linear nodal interpolant.
    h=F(1,n); z=[val(T,j*h) for j in range(n+1)]
    return sum(h*((j*h)*z[j]+(j*h)*z[j+1])/2+
        h*h*(z[j]+2*z[j+1])/6 for j in range(n))

def discrete_check(n,steps,direction):
    q=0; prefix=0
    t=F(0)
    for tnext in steps:
        t0,f0,_,_=manufacture(direction*val(A,t),direction*val(diff(A),t))
        t1,f1,_,_=manufacture(direction*val(A,tnext),direction*val(diff(A),tnext))
        m0,m1=p1_moment(t0,n),p1_moment(t1,n)
        dt=tnext-t
        # Lift stiffness term is exactly endpoint potential difference (here zero).
        d=(val(t1,1)**2-val(t1,0)**2)/2
        S=integral(f1,1)
        # Exact P1 backward-Euler lifted residual for these nodal candidates.
        gBe=S-d-(m1-m0)/dt
        q+=dt*gBe
        prefix+=dt*(S-d)
        assert q==prefix-m1+p1_moment(B,n)
        t=tnext
    return q

def run():
    ncheck=0
    for n in (3,7,12,23,46,77):
        for i in range(n+1):
            t=F(i,n)
            for s in (-1,1):
                a,da=s*val(A,t),s*val(diff(A),t)
                T,fs,L,R=manufacture(a,da)
                assert val(T,0)==val(T,1)==2
                assert integral(T)==F(49,24)
                assert integral(T,1)==F(49,48)+a/60
                assert integral(fs)==1==L+R
                assert R==F(1,2)+2*a
                assert L==F(1,2)-2*a
                assert integral(fs,1)==R+da/60
                ncheck+=1
    pair=[F(1,2)+2*s*integral(A) for s in (1,-1)]
    assert pair==[F(8,15),F(7,15)]
    grids={}
    for n in (8,32,128):
        steps=[F(1,9),F(2,7),F(4,7),F(3,4),F(8,9),F(1)]
        grids[str(n)]=[str(discrete_check(n,steps,s)) for s in (1,-1)]
    assert len(set(map(tuple,grids.values())))==1
    packing={}
    for n in (1,2,4,8):
        h=F(1,n)
        # Signed bump is h*s^2(1-s)^2/10 on an interval of width h.
        bump_integral=h*h*integral([F(0),F(0),F(1,10),-F(1,5),F(1,10)])
        patterns={tuple(h/2+2*s*bump_integral for s in ss)
                  for ss in product((-1,1),repeat=n)}
        assert len(patterns)==2**n and 2*bump_integral==F(1,150*n*n)
        packing[str(n)]=dict(histories=len(patterns),epsilon_strictly_below=str(2*bump_integral))
    return dict(rational_time_sign_cases=ncheck,exact_integrated_outward_right=list(map(str,pair)),
        p1_variable_step_integrated_right=grids,fixed_horizon_binary_packing=packing)


if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
