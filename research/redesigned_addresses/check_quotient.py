#!/usr/bin/env python3
"""Exact integer quotient-label audit; rounding tests; NOT a full decoder test."""
from math import gcd,isqrt
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
import random,json,sys
rng=random.Random(2026112912)
def egcd(a,b):
 if b==0:return (1,0)
 u,v=egcd(b,a%b);return v,u-(a//b)*v
def fl(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
rows=[]
for n in range(1,41):
 m=isqrt(2*n*n)+2;det=m*m-2*n*n;g=gcd(m,n);M,N=m//g,n//g;u,v=egcd(M,N)
 assert u*M+v*N==1
 c=g*(2*u*N+v*M);h=det//g
 def label(a,b):
  x=u*a+v*b;y=-N*a+M*b
  ell,ry=divmod(y,h);return ((x-c*ell)%g,ry)
 labels=set()
 for rx in range(g):
  for ry in range(h):
   a=M*rx-v*ry;b=N*rx+u*ry
   assert label(a,b)==(rx,ry)
   labels.add(label(a,b))
 assert len(labels)==det
 for _ in range(100):
  a,b,k,l=[rng.randrange(-10*det,10*det) for _ in range(4)]
  assert label(a,b)==label(a+m*k+2*n*l,b+n*k+m*l)
  a2,b2=[rng.randrange(-10*det,10*det) for _ in range(2)]
  da,db=a-a2,b-b2
  same=(m*da-2*n*db)%det==0 and (-n*da+m*db)%det==0
  assert (label(a,b)==label(a2,b2))==same
 rows.append(dict(n=n,m=m,D=det,g=g,h=h,canonical_classes=len(labels)))
rounding=[]
with localcontext() as ctx:
 ctx.prec=120;S=D(2).sqrt()
 for power in (20,40,80):
  r=D(2)**(-power);sigma=r.sqrt();U=(2*(128/r**2).ln()).sqrt();H=256*(sigma+r+3*sigma*U)
  n=ce(16*H/r);m=isqrt(2*n*n)+2;beta=D(m)+D(n)*S;betap=D(m)-D(n)*S
  assert 1<betap<=2 and beta>=32*H/r
  maxphysical=maxinternal=D(0)
  for x in [D(0),D(1),D(3)]+[3*D(rng.getrandbits(53))/D(2**53) for _ in range(100)]:
   a=fl(beta*x/(2*H)+D('.5'));b=fl(beta*x/(2*S*H)+D('.5'))
   physical=H*(D(a)+D(b)*S)/beta;internal=H*(D(a)-D(b)*S)/betap
   assert abs(physical-x)<=r/8 and abs(internal)<=2*H
   maxphysical=max(maxphysical,abs(physical-x)/r);maxinternal=max(maxinternal,abs(internal)/H)
  rounding.append(dict(r_power=power,maximum_physical_error_over_r=str(maxphysical),maximum_internal_over_H=str(maxinternal)))
print(json.dumps(dict(python=sys.version,seed=2026112912,precision=120,quotients=rows,rounding=rounding,
 scope='exact finite integer labels, invariance, cardinalities and scalar rounding checks; no full quotient decoder or universal numerical theorem'),indent=2))
