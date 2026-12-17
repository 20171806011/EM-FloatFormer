#!/usr/bin/env python3
"""Actual late-query decoder for the varying-denominator rational quotient code.
This is diagnostic, not the arbitrary-reader converse proved in RATIONAL_BARRIER.md.
"""
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
from fractions import Fraction
import random,json,sys
seed=2026112902;rng=random.Random(seed)
def fl(x):return int(x.to_integral_value(rounding=ROUND_FLOOR))
def ce(x):return int(x.to_integral_value(rounding=ROUND_CEILING))
def near(x):return fl(x+D('.5'))
def unif():return D(rng.getrandbits(53))/D(2**53)
def approximant(bound):
 pm2,pm1,qm2,qm1=0,1,1,0;best=(0,1)
 for i in range(10000):
  a=2 if i==0 else (2*((i+1)//3) if i%3==2 else 1)
  p,q=a*pm1+pm2,a*qm1+qm2
  if q>bound:return best
  best=(p-2*q,q);pm2,pm1,qm2,qm1=pm1,p,qm1,q
 raise RuntimeError()
rows=[]
with localcontext() as ctx:
 ctx.prec=110;L=D(2).ln();tau=D(1).exp()-2;F=lambda s:s+s.exp()
 for power in (64,96,128):
  r=D(2)**(-power);sigma=r.sqrt();h=sigma.sqrt()/2;delta=r/8
  U=(2*(128/r**2).ln()).sqrt();K=ce(16*sigma*U/delta);H=D(K)*delta
  p,q=approximant(2**(power//16));den=2*q
  def encode(s,v,z):
   j=fl(s/h);c=1+(h*j).exp()
   return (j,fl((z-c*v+3*L)/sigma),fl(z/delta)%K,fl(F(s)/delta)%(den*K))
  def decode(M,t,y):
   j,jw,jz,jf=M;s0=h*j;c=1+s0.exp()
   B=-3*L+(D(jw)+D('.5'))*sigma+c*y+t*(c*s0-F(s0))
   z0=(D(jz)+D('.5'))*delta;f0=(D(jf)+D('.5'))*delta
   low=ce((F(s0)-delta-f0)/(den*H));high=fl((F(min(L,s0+h))+delta-f0)/(den*H))
   best=None;distance=None
   for m in range(low,high+1):
    fq=f0+den*H*m;n=near((B+t*fq-z0)/H);zq=z0+H*n
    if not -delta<=zq<=1+delta:continue
    target=zq-t*fq;d=abs(target-B)
    if distance is None or d<distance:best,distance=target,d
   out=best if best is not None else D(0)
   return min(D(1),max(-F(L),out)),high-low+1
  states=[((1+unif()).ln(),(1+unif()).ln(),unif()) for _ in range(6)]
  states += [(s,L/2,D('.5')) for s in (D(0),L)]
  stats={name:dict(outputs=0,failures=0,max_error_over_r=D(0),max_error_over_sigma=D(0),max_candidates=0) for name in ('zero','half','one','approximant','true_tau')}
  witness=None
  for s,v,z in states:
   M=encode(s,v,z)
   for name,t in [('zero',D(0)),('half',D('.5')),('one',D(1)),('approximant',D(p)/q),('true_tau',tau)]:
    for noise in (D(-1),D(0),D(1)):
     out,count=decode(M,t,v-t*s+sigma*noise);error=abs(out-(z-t*F(s)))
     st=stats[name];st['outputs']+=1;st['failures']+=int(error>r)
     st['max_error_over_r']=max(st['max_error_over_r'],error/r)
     st['max_error_over_sigma']=max(st['max_error_over_sigma'],error/sigma)
     st['max_candidates']=max(st['max_candidates'],count)
     if name!='true_tau':assert error<=r/4+D('1e-90'),(power,name,error/r)
     elif error>r and witness is None:
      witness=dict(state=[str(s),str(v),str(z)],message=list(M),noise=str(noise),output=str(out),target=str(z-t*F(s)),error_over_r=str(error/r))
  nS=fl(L/h)+1;nW=fl((1+3*L)/sigma)+1
  rows.append(dict(power=power,p=p,q=q,denominator=den,H_over_sigma=str(H/sigma),
   approximant_error=str(abs(tau-D(p)/q)),fixed_bits_upper=(nS*nW*K*K*den-1).bit_length(),
   log2_inverse_epsilon=2*power,stats={name:{key:str(value) if isinstance(value,D) else value for key,value in d.items()} for name,d in stats.items()},witness=witness))
print(json.dumps(dict(seed=seed,python=sys.version,decimal_precision=110,rows=rows,
 scope='finite actual one-read failures for this explicit nearest decoder; not an empirical universal-reader lower bound'),indent=2))
