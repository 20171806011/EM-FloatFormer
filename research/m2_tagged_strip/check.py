"""No third-party packages. Exact rate LP certificates + two independent Gaussian-risk checks."""
from fractions import Fraction as F
from math import exp, log, log1p, expm1, pi, sqrt, sin, cos, ceil, floor
from random import Random
from itertools import product
D2=19/3; D=sqrt(D2); L=log(2); K=1/8; gamma=1/2

def powers():
    den=70
    pure=10; strip=10
    for ia,ib in product(range(141),repeat=2):
        a,b=F(ia,den),F(ib,den)
        if b>2*a: continue
        if 3-a<=2*b:
            pure=min(pure,a+b)
            assert 5*(a+b)>=9
        # best p exponent at this point, requiring p <= 1
        if 2*b>=2:
            c=2*b-2
            strip=min(strip,max(a+b,2-c))
            assert 7*max(a+b,2-c)>=12
    assert pure == F(9,5) and strip == F(12,7)
    print(f"Grid exact certificate (N versus r): no direct strip {pure}, strip-paid {strip}.")

def check_phase():
    # Direct Gaussian/phase quadrature versus the analytic risk change in a complete cell.
    # Curvature error b and gain are normalized by sigma. Residual is symmetric; its first moment vanishes.
    n=120; ng=400; worst=0.0
    for delta,b,d in [(-.25,.11,2.2),(0,.0,2.0),(.2,-.19,2.9)]:
        ans=0.
        for j in range(ng):
            g=-8+16*(j+.5)/ng
            w=exp(-g*g/2)/sqrt(2*pi)*16/ng
            for i in range(n):
                ph=2*pi*(i+.5)/n
                a=sin(ph+g+delta); m=gamma*cos(ph)
                ans+= w/n*((K*a)**2-2*K*(d*g+b)*m*a)
        expected=K*K/2-K*gamma*exp(-.5)*(d*cos(delta)+b*sin(delta))
        worst=max(worst,abs(ans-expected)); assert abs(ans-expected)<1e-11 and ans<-.03125
    print(f"Direct two-dimensional Gaussian/phase quadrature: max error {worst:.2e}; three gains exceed 1/32.")

def sinc(z):
    return sin(z)/z if abs(z)>1e-9 else 1-z*z/6

def samples(r,N,times):
    # Conditional integration over Gaussian, stored tag and shared phase/direction.
    # The remaining physical (s,v,z) integral is Monte Carlo/stratified, not a bound.
    h0=r**.6/16; h=L/ceil(L/h0); delta=r**1.2/16; sig=r/D
    rng=Random(425619); gap=[0. for _ in times]; gain=[0. for _ in times]
    for i in range(N):
        s=log1p((i+rng.random())/N); v=log1p(rng.random()); z=rng.random()
        si=floor(s/h)*h; di=1+exp(si); ds=s-si; rem=exp(si)*(expm1(ds)-ds)
        q=(floor((z-di*v)/delta)+.5)*delta; e=z-di*v-q; center=q+di*v
        full=delta/2<=center<=1-delta/2
        for j,t in enumerate(times):
            # Replacing E d(s)^2 by known D^2 avoids MC cancellation of the leading term.
            varbias=(delta*delta/12+(t*rem)**2) if full else (t*rem-e)**2
            gap[j]+=(di*di-(1+exp(s))**2)/D2+varbias/r**2
            if not full: continue
            l=max(0.,t-sig/(4*h))-t; u=min(1.,t+sig/(4*h))-t
            k=ds/sig; theta=(l+u)*k*.5; A=(u-l)*sinc((u-l)*k*.5)
            saved=(K*gamma*exp(-.5)*A*(di*cos(theta)+(t*rem/sig)*sin(theta))
                   -K*K*.5*(u-l))/D2
            gain[j]+=saved; gap[j]-=saved
    assert max(gap)<0
    scale=N*r**(.4)
    return (max(gap)/scale,min(gain)/scale,max(gain)/scale)

if __name__=="__main__":
    powers(); check_phase(); print("Exp-V physical prior (seed fixed; diagnostic, NOT a uniform proof).")
    print("r        max_t(risk/r^2-1)/r^.4  min_t(tag saving)/r^2.4  max_t(tag saving)/r^2.4")
    for r in (1e-4,1e-6,1e-8):
        f=samples(r,12000,[0.,.125,.5,.75,1.])
        print(f"{r:.0e}     {f[0]:.7f}                 {f[1]:.7f}                   {f[2]:.7f}")

def nonuniform_samples(r, N=15000):
    # Stratify the fine strip so its contribution is estimated even when mass shrinks.
    sf=r**(2/7); pf=expm1(sf); sig=r/D
    df=r/64; db=r**(8/7)/64
    nf=ceil(4*sf/sig); nb=ceil(64*(L-sf)/r**(4/7)); hf=sf/nf; hb=(L-sf)/nb
    rng=Random(183750); tq=(0., .25, .5, .75, 1.); gap=[0.]*len(tq); gain=[0.]*len(tq)
    for use in (True,False):
        offset, mass, slo, h, delta = (0.,pf,0.,hf,df) if use else (pf,1-pf,sf,hb,db)
        for i in range(N):
            s=log1p(offset+mass*(i+rng.random())/N); v=log1p(rng.random()); z=rng.random()
            si=slo+floor((s-slo)/h)*h; ds=s-si; di=1+exp(si)
            curv=exp(si)*(expm1(ds)-ds)
            q=(floor((z-di*v)/delta)+.5)*delta; e=z-di*v-q
            full=delta/2<=q+di*v<=1-delta/2
            for j,t in enumerate(tq):
                bias=(delta**2/12+(t*curv)**2) if full else (t*curv-e)**2
                saved=0.
                if use and full:
                    phase=-t*ds/sig
                    saved=(K*gamma*exp(-.5)*(di*cos(phase)+(t*curv/sig)*sin(phase))-K*K*.5)/D2
                g=(di*di-(1+exp(s))**2)/D2+bias/r**2-saved
                gap[j]+=mass*g/N; gain[j]+=mass*saved/N
    assert max(gap)<0 and min(gain)>0
    return max(gap)/sf, min(gain)/sf

if __name__=="__main__":
    print("No-direct nonuniform S strip (U=0): r, max risk excess and min active gain divided by r^(16/7).")
    for r in (1e-4,1e-6,1e-8):
        x,y=nonuniform_samples(r)
        print(f"{r:.0e}  {x:.7f}  {y:.7f}")
