#!/usr/bin/env python3
"""Independent exact-rational raw-moment vs all-Hermite risk regression."""
from fractions import Fraction as F
from math import comb,factorial
from random import Random
import json
rng=Random(2026112917);cases=0
for degree in [0,1,2,3,5,8,12,16]:
 for repeat in range(20):
  mu=F(rng.randrange(-8,9),9);sig=F(1,2**(1+repeat%8))
  p=[F(rng.randrange(-9,10),rng.randrange(1,9)) for _ in range(degree+1)]
  M=[F(1),mu]
  for k in range(1,2*degree):M.append(mu*M[-1]+k*sig**2*M[-2])
  raw=sum((a*b*M[i+j] for i,a in enumerate(p) for j,b in enumerate(p)),F(0))
  h=[sum((p[k]*comb(k,j)*sig**j*M[k-j] for k in range(j,degree+1)),F(0)) for j in range(degree+1)]
  hermite=sum((factorial(j)*x*x for j,x in enumerate(h)),F(0))
  assert raw==hermite and raw>=0
  cases+=1
print(json.dumps({'status':'PASS','cases':cases,'arithmetic':'exact rational','risk_formulas':['complete raw Gaussian moments','complete finite Hermite energies'],'scope':'independent diagnostic of the finite polynomial risk formula, not the all-source theorem'},indent=2))
