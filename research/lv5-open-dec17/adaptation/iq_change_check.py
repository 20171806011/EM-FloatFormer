from math import log,erfc,sqrt
from itertools import product
import json
p=erfc(1/sqrt(2))/2;q=erfc(4/sqrt(2))/2
e=p+q-2*p*q;g=1-2*e;d0=.04;d1=.5
r0=e+g*d0;r1=e+g*d1
P=lambda r:(.5,(1-r)/2,r/2)
z=[log(b/a) for a,b in zip(P(r0),P(r1))]
I=sum(a*b for a,b in zip(P(r1),z));R=max(z)-min(z)
assert abs(sum(a*__import__('math').exp(b) for a,b in zip(P(r0),z))-1)<1e-12
kl=lambda a,b:a*log(a/b)+(1-a)*log((1-a)/(1-b))
assert abs(I-kl(r1,r0)/2)<1e-12
alpha=.01;beta=.05
rows=[]
for T in (1000,10000):
 h=log(T/alpha)
 upper=next(n for n in range(1,T+1) if n*I-R*sqrt(n*log(1/beta)/2)>=h)
 low=lambda div:next(n for n in range(1,T+1) if n*div>=kl(1-beta,alpha/(T//n)))
 rows.append(dict(T=T,evidence_lower=low(I),full_genie_lower=low(kl(d1,d0)),evidence_upper=upper))
checks=0
for word in product(z,repeat=8):
 v=float('-inf');history=[]
 for t,y in enumerate(word,1):
  v=max(v,-log(t*(t+1)/alpha))+y
  history.append(y)
  want=max(sum(history[s-1:])-log(s*(s+1)/alpha)for s in range(1,t+1))
  assert abs(v-want)<1e-10
  checks+=1
print(json.dumps(dict(drift=[d0,d1],receipt=[r0,r1],information=I,log_range=R,
               recursion_checks=checks,rows=rows),indent=2))

