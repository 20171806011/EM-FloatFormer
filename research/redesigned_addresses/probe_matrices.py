#!/usr/bin/env python3
"""Finite bounded-alias geometry probe only: no risk or all-lattice theorem."""
import math,json
u=math.sqrt(2)-1; L=math.log(2);F=lambda s:s+math.exp(s)
rows=[]
for power in (32,48,64):
 r=2.**(-power);sig=math.sqrt(r);h=math.sqrt(sig)/2
 U=math.sqrt(2*math.log(128/r**2));H=4*(sig+r)+12*sig*U
 s0=h*math.floor(.3/h);s=s0+h/2;c=1+math.exp(s0)
 families=[('u_scaled',((1-u,0),(0,u)),(H,H)),
 ('rotation',((math.cos(.37),-math.sin(.37)),(math.sin(.37),math.cos(.37))),(H,H)),
 ('varying_shear',((1,power**(-.5)),(u,1)),(H,1.31*H)),
 ('varying_rotation',((math.cos(power**(-.5)),-math.sin(power**(-.5))),(math.sin(power**(-.5)),math.cos(power**(-.5)))),(H,H*(1+power**(-.5))))]
 for name,G,periods in families:
  (a,b),(cG,d)=G;det=a*d-b*cG;mins=[float('inf')]*4;valid=0
  for n in range(-64,65):
   for m in range(-64,65):
    if n==0 and m==0:continue
    dx=(d*periods[0]*n-b*periods[1]*m)/det
    dy=(-cG*periods[0]*n+a*periods[1]*m)/det
    dF=dx-dy
    if not(F(s0)<F(s)+dF<F(min(L,s0+h))):continue
    if not(0<.5+dx<1 and 0<.35+dx/c<L):continue
    valid+=1
    for i,t in enumerate((0,.5,1,u)):
     shift=abs(dx-t*dF)
     if shift>r/10:mins[i]=min(mins[i],shift/(sig*U))
  rows.append(dict(r_power=power,matrix=name,G=G,period_ratio=periods[1]/periods[0],
    enumerated_alias_box=64,strictly_source_feasible_aliases=valid,
    minimum_nonzero_target_shift_over_sigmaU=[None if math.isinf(v) else v for v in mins]))
print(json.dumps(dict(rows=rows,scope='bounded exact-period translations evaluated numerically; strict source-interior filter; no complete action search, decoder risk, positive-mass lower bound or universal family exclusion'),indent=2))
