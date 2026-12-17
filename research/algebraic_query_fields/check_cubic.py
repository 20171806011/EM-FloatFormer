#!/usr/bin/env python3
"""One-read cubic-address codec, with an actual complex embedding pair."""
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
import random,json,sys
SEED=2026112913;rng=random.Random(SEED)
def fl(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def near(x):return fl(x+D('.5'))
def unif():return D(rng.getrandbits(53))/D(2**53)
with localcontext() as ctx:
 ctx.prec=200;alpha=(D(2).ln()/3).exp();alpha2=alpha*alpha;L=D(2).ln()
 F=lambda s:s+s.exp();ts=(D(0),D('.5'),D(1),alpha-1)
 def val(a,b,c):return D(a)+D(b)*alpha+D(c)*alpha2
 def internal2(a,b,c):
  re=D(a)-(D(b)*alpha+D(c)*alpha2)/2
  im_without_sqrt3=(D(b)*alpha-D(c)*alpha2)/2
  return re*re+3*im_without_sqrt3*im_without_sqrt3
 rows=[]
 for power in (48,80,120,256):
  r=D(2)**(-power);sigma=r.sqrt();U=(2*(128/r**2).ln()).sqrt();H=65536*sigma*U
  assert H<=D(1)/3
  h=sigma.sqrt()/2;step=r/8
  def address(x):
   a=near(x/(3*H));b=near(x/(3*alpha*H));c=near(x/(3*alpha2*H))
   A=H*val(a,b,c)
   assert abs(x-A)<=3*H and internal2(a,b,c)<=9
   return A
  def encode(s,v,z):
   anchor=fl(s/h);s0=h*anchor;gain=1+s0.exp()
   w=fl((z-gain*v+3*L)/sigma)
   az=address(z);af=address(F(s))
   return anchor,w,fl((z-az)/step),fl((F(s)-af)/step)
  def decode(message,t,y):
   anchor,w,jz,jf=message;s0=h*anchor;gain=1+s0.exp()
   coarse=-3*L+(D(w)+D('.5'))*sigma+gain*y+t*(gain*s0-F(s0))
   offset=step*(D(jz)-t*D(jf));center=2*(coarse-offset)/H
   ma=near(center/3);nb=near(center/(3*alpha));best=None;bestdist=None
   for a in range(ma-18,ma+19):
    for b in range(nb-18,nb+19):
     c=near((center-D(a)-D(b)*alpha)/alpha2)
     if internal2(a,b,c)>576:continue
     P=H*val(a,b,c)/2
     if abs(P)>8:continue
     dist=abs(coarse-offset-P)
     if bestdist is None or dist<bestdist:best,bestdist=P,dist
   out=offset+(best if best is not None else D(0))
   return min(D(1),max(-F(L),out))
  states=[((1+unif()).ln(),(1+unif()).ln(),unif()) for _ in range(24)]
  states += [(s,v,z) for s in (D(0),L) for v in (D(0),L) for z in (D(0),D(1))]
  for j in (fl(L/h)//3,fl(L/h)-1):
   for d in (-r,D(0),r):states.append((h*j+d,L/2,D('.5')))
  largest=D(0);outputs=0
  for s,v,z in states:
   M=encode(s,v,z)
   for t in ts:
    for noise in (-U,D(0),U,D(str(rng.gauss(0,1)))):
     out=decode(M,t,v-t*s+sigma*noise);err=abs(out-(z-t*F(s)))
     if abs(noise)<=U:assert err<=r/4+D('1e-140'),(power,t,err/r)
     largest=max(largest,err/r);outputs+=1
  nS=fl(L/h)+1;nW=fl((1+3*L)/sigma)+1;nR=2*ce(3*H/step)+3
  rows.append(dict(r_power=power,states=len(states),outputs=outputs,
   maximum_error_over_r=str(largest),fixed_bits_upper=(nS*nW*nR*nR-1).bit_length(),
   log2_inverse_epsilon=2*power,complex_pair_used=True,scan_pairs=37**2))
print(json.dumps(dict(python=sys.version,precision=200,seed=SEED,rows=rows,
 scope='actual encoder then late query, one original sensor read, cubic decoder with complex norm filter; guarded tests, not an empirical Gaussian tail estimate'),indent=2))
