"""Self-contained mathematical regression checks. Run: python3 test_p1_p4.py"""
from math import cos, sin, pi, exp, log, hypot
import cmath

def check():
    # Sensitivity of a contracting task with held scalar inputs, round-to-nearest every step
    a, x, p, bound, worst, step = .75, .1, .1, 0., 0., 1/128
    left = 0.
    for j in range(1, 65):
        u = sin(.47*j)
        x = a*x+(1-a)*u
        p = round((a*p+(1-a)*u)/step)*step
        bound=a*bound+step/2
        worst=max(worst,abs(p-x)); left=max(left,abs(p-x)-bound)
    assert left<1e-14
    # Reusable two-dimensional autonomous embedding vs sharp 1D scalar-flow obstruction
    a, K, h, R = .6, 2., 1., 1.
    lip = hypot(log(a),pi)/h
    rho=exp(-K*h); lower=R*(a+rho)
    got=max(abs(rho*x+a*x) for x in (-1+i/128 for i in range(257)))
    assert abs(lower-got)<1e-14
    z,x=1.+0j,1.; dr=0.
    for t in range(1,17):
        z*=cmath.exp(log(a)+1j*pi); x=-a*x
        dr=max(dr,abs(z-x))
    assert dr<1e-14
    # One-use dilation vs failing to refresh an ancilla.
    a=.6; s=(1-a*a)**.5
    U=lambda x,y:(a*x-s*y,s*x+a*y)
    px,py=U(1.,0.); yy=U(px,py)[0]
    assert abs(px-a)<1e-14 and abs(yy-a*a)>.5
    # Smooth positive-determinant time-dependent lift for diag(-1,-2)
    def phi(t): return (cos(pi*t),-2**t*sin(pi*t),sin(pi*t),2**t*cos(pi*t))
    res=max(abs(r-t) for r,t in zip(phi(1.),[-1,0,0,-2]))
    assert res<1e-14
    # Energy relaxation solves a fixed SPD abstraction; weak direction controls time
    vals=(1.,9.); T=log(1000)
    rem=max(exp(-v*T) for v in vals)
    assert abs(rem-.001)<1e-14
    print(f"quant_worst={worst:.9g} final_cert={bound:.9g}; scalar_sharp={lower:.9g} "
          f"lift_L={lip:.9g} lift16_err={dr:.3g}; reusable_dilation_err={abs(yy-a*a):.9g}; "
          f"timed_lift_err={res:.3g}; SPD_res={rem:.3g}")
def other_checks():
    from itertools import product
    # P1.1/4/5, P3.5/6: histories and feasible error for a two-bit delay
    hist=list(product([0,1],repeat=2))
    def outs(s,us):
        out=[]
        for u in us: out.append(s[0]); s=(s[1],u)
        return tuple(out)
    assert len({outs(s,(0,0)) for s in hist})==4
    assert max(abs(y) for y in (-1,1))==1      # optimal center 0 for phase-erased +1/-1
    q0=lambda x:x[0]; swap=lambda x:(x[1],x[0])
    x=(1,0); y=(1,9); assert q0(x)==q0(y) and q0(swap(x))!=q0(swap(y))
    # P1.2/3 and P3.4: midpoint violation, balanced U(1) phase, roots-of-unity averaging
    assert (1.**2 + (-1.)**2)/2 != 0.
    z=.7+.4j; c=.3-.1j; d=.2j; g=cmath.exp(.81j)
    assert abs((g*z)*abs(g*z)**2-g*(z*abs(z)**2))<1e-14
    T=lambda z: c*z+d*z.conjugate()
    Tavg=sum(r.conjugate()*T(r*z) for r in (1,1j,-1,-1j))/4
    assert abs(Tavg-c*z)<1e-14
    # P2.2/3: nongrounded constant kernel; pin raises energy. Two memories give same probe.
    q=lambda x,y,pin:(x-y)**2+pin*x*x
    assert q(1,1,0)==0 and min(q(x,y,1) for x,y in hist if (x,y)!=(0,0))>0
    mv=lambda a,b,v:(a*v[0],b*v[1])
    assert mv(1,2,(1,0))==mv(1,3,(1,0))
    # P2.4/5: energy derivative for a damped oscillator, equilibria/basins of bistability
    x,v,mass,k,c=1.2,-.3,2.,3.,.5
    dv=(-k*x-c*v)/mass
    assert abs((mass*v*dv+k*x*v)+c*v*v)<1e-14
    assert [z-z**3 for z in [-1,0,1]]==[0,0,0]
    assert [1-3*z*z for z in [-1,0,1]]==[-2,1,-2]
    # P3.1/2: exact conjugate coordinates in a label-preserving affine system
    E=lambda x:2*x+1; D=lambda p:(p-1)/2; F=lambda x,u:.5*x+u
    for u in [-1,0,1]:
        for x in [-2,0,2]:
            p=E(x); G=lambda p:E(F(D(p),u))
            assert D(p)==x and G(p)==E(F(x,u))
    # P4.5: same generator budget, not just independent cost illustrations
    a=.6; K=4.; assert hypot(log(a),pi)<K
    assert abs((a+exp(-K))-.6183156388887342)<1e-14
    print("secondary group: behavior, delay, symmetry, grounded form, memory alias, damping, bistability, conjugacy, matched budget passed")
if __name__ == "__main__": check(); other_checks()
