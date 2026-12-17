from math import erfc,sqrt,log,log1p,exp
import json
q=lambda n:erfc(sqrt(n/2))/2
p=q(1);e=p+q(16)-2*p*q(16);g=1-2*e
r0=e+.04*g;r1=.5
P=lambda r:(.5,(1-r)/2,r/2)
a,b=P(r0),P(r1)
z=[log(v/u) for u,v in zip(a,b)];Z=list(map(exp,z))
I=sum(u*v for u,v in zip(b,z));R=max(z)-min(z);span=max(Z)-min(Z)
dots=lambda x,y:sum(u*v for u,v in zip(x,y))
def shifts(P,eps):
 yield P
 for i in range(3):
  for j in range(3):
   if i!=j:
    q=list(P);q[i]-=eps;q[j]+=eps;assert min(q)>=0
    yield q
rows=[]
for eps in [.01,.02,.03,.035,.04]:
 C=log1p(eps*span)
 assert abs(max(dots(c,Z)for c in shifts(a,eps))-(1+eps*span))<1e-12
 assert abs(min(dots(c,z)for c in shifts(b,eps))-(I-eps*R))<1e-12
 rows.append([eps,C,I-eps*R-C])
low_genie=.09607913649195419
nrows=[]
for n in (8,9,12,16):
 qn=q(n)
 E=(p+.04*(1-2*p))/2+1.5*qn
 nrows.append([n,E,low_genie-E])
assert nrows[0][2]<0<nrows[1][2] and nrows[-1][2]>.003
assert rows[3][-1]>0>rows[4][-1]
assert r0>.01
print(json.dumps(dict(n_low_early_achievable_gap=nrows,TV_overhead_net_information=rows,
       high_gap=.25-p-q(16),marginal_preserving_false_alarm_limit=r0),indent=2))

