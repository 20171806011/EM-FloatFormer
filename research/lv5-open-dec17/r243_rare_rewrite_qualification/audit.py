from fractions import Fraction as F
import json
pi,delta,noise=F(1,8),F(1,8),F(1,4)
a,b,c={},{},{}
for name,q in (("safe",F(1,4)-delta),("unsafe",F(1,4)+delta)):
    tab={(0,0):q,(1,1):q,(1,0):F(1,2)-q,(0,1):F(1,2)-q}
    d=sum(v for (x,y),v in tab.items() if x)
    f=sum(v for (x,y),v in tab.items() if y)
    assert d==f==F(1,2)
    a[name]=str(noise+(1-2*noise)*(tab[0,0]+tab[1,1]))
    b[name]=str(noise+(1-2*noise)*(d*f+(1-d)*(1-f)))
    c[name]=str(q/2)
def approve(coverage,yes,total): return coverage and 2*yes<total
print(json.dumps({"matched_means":a,"wrong_root_means":b,"rewrite_losses":c,
                  "recruited_to_natural_KL_ratio":str(1/pi),
                  "equal_information_per_cost_at_cR_over_cN":str(1/pi),
                  "no_coverage_approves":approve(False,0,4)},separators=(",",":")))
