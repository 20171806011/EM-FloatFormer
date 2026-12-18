from itertools import product
from fractions import Fraction as F
from collections import Counter
import json
pairs=list(product(range(2),repeat=2))
def table(p,theta):
    P={}
    for U,V in pairs:
        for a,b in pairs:
            P[(U,V),(a,b)]=F(1,2)*(theta if U!=V else 1-theta)*(p if U!=a else 1-p)*(p if V!=b else 1-p)
    assert sum(P.values())==1
    return P
def tests(p,theta):
    tbl=table(p,theta)
    obs={a:sum(tbl[u,a] for u in pairs) for a in pairs}
    pdis=sum(v for a,v in obs.items() if a[0]!=a[1])
    assert pdis==2*p*(1-p)+(1-2*p)**2*theta
    assert all(sum(v for a,v in obs.items() if a[j]==0)==F(1,2) for j in (0,1))
    Q={(z,a):sum((q*F(sum(x!=y for x,y in zip(u,z)),2) for (u,rv),q in tbl.items() if rv==a))
       for z in pairs for a in pairs}
    exact=[]
    for B in (0,1,2):
        best=1
        for dec in product(pairs,repeat=1<<B):
            for enc in product(range(1<<B),repeat=4):
                loss=sum(Q[dec[i],y] for i,y in zip(enc,pairs))
                best=min(best,loss)
        exact.append(best)
    assert exact==[F(1,2),p+(1-2*p)*theta/2,p]
    return obs,pdis,exact
l=tests(F(1,10),F(3,20));h=tests(F(1,10),F(1,4))
x=tests(F(1,20),F(1,5));y=tests(F(1,10),F(77,640))
assert x[0]==y[0] and x[1]==y[1]==F(257,1000)
assert x[2][1]<F(29,200)<y[2][1]
assert l[2][1]<F(9,50)<h[2][1]
print(json.dumps(dict(theta_minus=dict(disagreement=str(l[1]),risks=list(map(str,l[2]))),
    theta_plus=dict(disagreement=str(h[1]),risks=list(map(str,h[2]))),
    no_calibrated_truth=dict(disagreement=str(x[1]),one_bit_risks=[str(x[2][1]),str(y[2][1])])),indent=2))
