from fractions import Fraction as F
from itertools import product
import math,json
w=list(product((-1,1),repeat=3))
def cs(mask):
    return [abs(F(sum(x[i]*(2*((mask>>j)&1)-1) for j,x in enumerate(w)),8))
            for i in range(3)]
best=max(sum(cs(mask)) for mask in range(256))
majority=sum(int(sum(x)>0)<<j for j,x in enumerate(w))
assert best==F(3,2) and cs(majority)==[F(1,2)]*3
p,s=F(1,4),F(1,2)
rho=math.log(4/3)/2
def kl(x): return x*math.log(x/p)+(1-x)*math.log((1-x)/(1-p))
assert abs(kl(s)-rho)<1e-12 and kl(F(501,1000))>rho and math.log(12)>rho
q=[]
for t in range(1,4):
    q=[(1-F(1,t))*v for v in q]+[F(1,t)]
assert q==[F(1,3)]*3
print(json.dumps({"s_star":str(s),"best_total_correlation":str(best),
                  "no_archive_risk":str(s/2),"offline_risk":str(s*(F(1,2)-best/6)),
                  "causal_overwrite_risk":str(s*(1-q[0])/2),
                  "audit_latent_index_law":list(map(str,q))},separators=(",",":")))
