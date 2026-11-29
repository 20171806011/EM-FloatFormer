#!/usr/bin/env python3
"""Actual full-index plus parity code; finite evidence, not a converse proof."""
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
import json,random,sys
rng=random.Random(2026112907)
def fl(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def unif():return D(rng.getrandbits(53))/D(2**53)
with localcontext() as ctx:
    ctx.prec=100
    L=D(2).ln();u=D(2).sqrt()-1
    def F(s):return s+s.exp()
    def invF(y):
        if y<=1:return D(0)
        if y>=F(L):return L
        s=L/2
        for _ in range(16):s-=(F(s)-y)/(1+s.exp())
        return s
    rows=[]
    for power in (20,80,120):
        r=D(2)**(-power);sigma=r.sqrt();h=sigma.sqrt()/2
        U=(2*(128/r**2).ln()).sqrt();H=4*(sigma+r)+12*sigma*U
        K=ce(8*H/r);delta=H/K
        assert r/9<=delta<=r/8 and 4*delta<=h
        cases=[((1+unif()).ln(),unif()) for _ in range(200)]
        cases += [(s,z) for s in (D(0),L) for z in (D(0),D('.5'),D(1))]
        for _ in range(20):
            j=rng.randrange(fl(L/h)+1)
            for offset in (-r/16,D(0),r/16):
                s=min(L,max(D(0),h*j+offset))
                for z in (D(0),D('.5'),D(1)):cases.append((s,z))
        largest=D(0);queries=0
        for s,z in cases:
            ja=fl((z/2)/delta);jb=fl(((z-F(s))/2)/delta)
            anchor=fl(s/h);parity=anchor%2
            lower=max(D(1),2*delta*(ja-jb)-2*delta)
            jlow=fl(invF(lower)/h)
            recovered=jlow if jlow%2==parity else jlow+1
            assert recovered==anchor
            assert ja%K==fl((z/2)/delta)%K and jb%K==fl(((z-F(s))/2)/delta)%K
            for t in (D(0),D('.137'),u,D('.5'),D('.9'),D(1)):
                out=2*(1-t)*delta*ja+2*t*delta*jb
                err=abs(out-(z-t*F(s)))
                assert err<=r/4+D('1e-85')
                largest=max(largest,err/r);queries+=1
        rows.append(dict(r_power=power,states=len(cases),query_outputs=queries,
          recovered_all_anchors=True,maximum_error_over_r=str(largest)))
print(json.dumps(dict(python=sys.version,precision=100,seed=2026112907,rows=rows,
 scope='explicit core-retaining upper code; no observation used and no numerical lower-bound inference'),indent=2))
