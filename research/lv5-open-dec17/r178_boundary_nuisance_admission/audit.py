from fractions import Fraction as F
import json
eps=F(397,2000); D=F(1,2000); s=F(1,5)
def g(p):return 2*p*(1-p)
def r(s,p):return s-(s-p)**2/(1-2*p)
def theta(s,p):return (g(s)-g(p))/(1-2*p)**2
ps=[F(9,50),F(4,25)]
rs=[r(s,p) for p in ps]
assert rs==[F(319,1600),F(84,425)] and rs[0]>=eps+D and rs[1]<=eps-D
ss=[F(199,1000),F(201,1000)];p=F(17,100)
qq=[r(z,p) for z in ss]
assert qq[0]<=eps-D and qq[1]>=eps+D
assert all(0<=theta(s,p)<=F(1,2) for p in ps)
assert all(0<=theta(z,p)<=F(1,2) for z in ss)
bounds=[r(eps,eps-d) for d in [F(0),F(1,100),F(1,50)]]
assert max(bounds)==eps
print(json.dumps(dict(nuisance_axis_observed_pair=str(g(s)),truth_ps=list(map(str,ps)),
 risk_same_pair=list(map(str,rs)),production_axis_same_truth=str(p),
 production_disagreements=list(map(str,map(g,ss))),
 risk_fixed_truth=list(map(str,qq)),one_sided_max=str(max(bounds))),indent=2))
