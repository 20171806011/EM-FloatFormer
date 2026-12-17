#!/usr/bin/env python3
"""100-digit checks of feasible paired states, not a proof of a risk bound."""
from decimal import Decimal as D, localcontext, ROUND_FLOOR, ROUND_CEILING
import json,random,sys
rng=random.Random(2026112905)
def floor(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ceil(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def unif():return D(rng.getrandbits(53))/D(2**53)
with localcontext() as ctx:
    ctx.prec=100
    L=D(2).ln();u=D(2).sqrt()-1
    def F(s):return s+s.exp()
    rows=[]
    for power in (80,100,120):
        r=D(2)**(-power);sigma=r.sqrt();h=sigma.sqrt()/2
        U=(2*(128/r**2).ln()).sqrt();H=4*(sigma+r)+12*sigma*U
        N=ceil(H/sigma);K=ceil(8*H/r);step=H/K
        assert h<=L/2 and H*N<=h/4
        cells=floor(L/h)
        def cache(s,v,z):
            j=floor(s/h);s0=h*j;c=1+s0.exp()
            return j,floor((z-c*v+3*L)/sigma),floor((z/2)/step)%K,floor(((z-F(s))/2)/step)%K
        min_gap=D('Infinity');max_shift=D(0);pairs=0
        for _ in range(100):
            j=rng.randrange(cells);s=h*j+(h-2*H*N)*unif()
            v=L/4+(L/4)*unif();z=D(1)/4+unif()/4
            c=1+(h*j).exp();msg=cache(s,v,z)
            for a in (D(0),D(1)/10,u,D(1)/2,D(9)/10,D(1),unif()):
                found=None
                for q in range(1,N+1):
                    p=floor(a*q+D('.5'))
                    if abs(D(p)-a*q)<=1/D(N):found=(p,q);break
                assert found is not None
                p,q=found
                rhs=F(s)+2*H*q;sp=s+2*H*q/c
                for _ in range(12):sp-=(F(sp)-rhs)/(1+sp.exp())
                vp=v+2*H*p/c;zp=z+2*H*p
                assert 0<=sp<=L and 0<=vp<=L and 0<=zp<=1
                assert cache(sp,vp,zp)==msg
                gap=abs((zp-u*F(sp))-(z-u*F(s)))
                shift=abs((vp-a*sp)-(v-a*s))
                assert gap>=sigma/4 and shift<=2*sigma
                jac=(1+s.exp())/(1+sp.exp())
                assert D(2)/3<=jac<=D(3)/2
                min_gap=min(min_gap,gap/sigma);max_shift=max(max_shift,shift/sigma);pairs+=1
        rows.append(dict(r_power=power,N=N,pairs=pairs,HN_over_h=str(H*N/h),
          minimum_target_gap_over_sigma=str(min_gap),maximum_mean_shift_over_sigma=str(max_shift),
          source_mass_lower=str(L**2/64)))
print(json.dumps(dict(python=sys.version,precision=100,seed=2026112905,rows=rows,
 scope='feasible cache-preserving transformations; no empirical optimal-risk claim'),indent=2))
