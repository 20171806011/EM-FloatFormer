#!/usr/bin/env python3
"""100-digit explicit repair checks; not a proof of rates or optimality."""
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
import json,random,sys
rng=random.Random(2026112906)
def fl(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def unif():return D(rng.getrandbits(53))/D(2**53)
def nearest(x):return fl(x+D('.5'))
with localcontext() as ctx:
    ctx.prec=100
    L=D(2).ln();u=D(2).sqrt()-1
    def F(s):return s+s.exp()
    def clip(x,lo,hi):return min(hi,max(lo,x))
    rows=[]
    for power in (20,80,120):
        r=D(2)**(-power);sigma=r.sqrt();h=sigma.sqrt()/2
        U=(2*(128/r**2).ln()).sqrt();H=4*(sigma+r)+12*sigma*U
        K=ce(8*H/r);step=H/K;J=ce(12*h/H);d=h/J
        n1=n2=0;max1=max2=D(0)
        for _ in range(100):
            s=(1+unif()).ln();v=(1+unif()).ln();z=unif()
            s0=h*fl(s/h);c=1+s0.exp()
            wq=-3*L+(D(fl((z-c*v+3*L)/sigma))+D('.5'))*sigma
            ja=fl((z/2)/step);jb=fl(((z-F(s))/2)/step)
            A0=step*(ja%K);B0=step*(jb%K)
            Aq=step*ja;Bq=step*jb;trueD=Aq-Bq
            ell=fl((s-s0)/d);assert 0<=ell<J
            s1=s0+d*ell
            dq=A0-B0+H*nearest((F(s1)/2-(A0-B0))/H)
            assert abs(dq-trueD)<D('1e-85')
            ts=(D(0),D('.137'),u,D('.5'),D('.9'),D(1))
            for t in ts:
                target=z-t*F(s)
                for n in (-U,D(0),U,D(str(rng.gauss(0,1)))):
                    y=v-t*s+sigma*n
                    coarse=wq+c*y+t*(c*s0-F(s0))
                    origin=2*A0-2*t*dq
                    qt=origin+2*H*nearest((coarse-origin)/(2*H))
                    out=clip(qt,-F(L),D(1));err=abs(out-target)
                    if abs(n)<=U:assert err<=r/4+D('1e-85')
                    max1=max(max1,err/r);n1+=1
                noises=[(x,y) for x in (-U,D(0),U) for y in (-U,D(0),U)]
                noises.append((D(str(rng.gauss(0,1))),D(str(rng.gauss(0,1)))))
                for n0,n1noise in noises:
                    y0=v+sigma*n0;y1=v-s+sigma*n1noise
                    zh=wq+c*y0;sh=clip(y0-y1,D(0),L);fh=F(sh)
                    ah=zh/2;bh=(zh-fh)/2
                    ar=A0+H*nearest((ah-A0)/H);br=B0+H*nearest((bh-B0)/H)
                    if max(abs(n0),abs(n1noise))<=U:
                        assert abs(ar-Aq)<D('1e-85') and abs(br-Bq)<D('1e-85')
                    out=clip(2*(1-t)*ar+2*t*br,-F(L),D(1));err=abs(out-target)
                    if max(abs(n0),abs(n1noise))<=U:assert err<=r/4+D('1e-85')
                    max2=max(max2,err/r);n2+=1
        rows.append(dict(r_power=power,extra_label_choices=J,extra_fixed_bits=(J-1).bit_length(),
          one_read_checks=n1,two_read_checks=n2,largest_one_read_error_over_r=str(max1),
          largest_two_read_error_over_r=str(max2)))
print(json.dumps(dict(python=sys.version,precision=100,seed=2026112906,rows=rows,
 scope='finite explicit decoder checks including all guard corners; no optimality inference'),indent=2))
