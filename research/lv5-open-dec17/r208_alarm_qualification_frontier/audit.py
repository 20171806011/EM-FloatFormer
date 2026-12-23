from fractions import Fraction as F
from math import comb
import json

S=F(1,32)
def cdf(n,k,p):
    m=(1-p)**n
    total=m
    for j in range(k):
        m*=F(n-j,j+1)*p/(1-p)
        total+=m
    return total
def matrix(eta):
    return [[1-eta*F(3,4),eta*F(3,4)],[F(1,4),F(0)]]
def hit(eta): return [F(4,3)+F(16,9)/eta,F(4,3)+F(4,9)/eta]
def finite(eta,high,W=256):
    P=matrix(high)
    e=F(0); a,b=F(1),F(0)
    for i in range(W):
        e+=a+b
        a,b=a*P[0][0]+b*P[1][0],a*P[0][1]+b*P[1][1]
    tail=hit(eta)
    return e+a*tail[0]+b*tail[1]
def gate(f,v):
    n=S/4;z=(1-n)/2
    return n+z*f,n+z*v
def static_risk(x):return (1+3*x)/(28+12*x)
def main():
    a=cdf(4096,160,S);b=1-cdf(128,47,F(1,2))
    f_boundary=cdf(4096,160,3*S/2)
    v_boundary=1-cdf(128,47,F(1,4))
    assert a*b>=F(19,20)
    assert max(f_boundary,v_boundary)<=F(1,20)
    gates=[gate(S,F(1,2)),gate(3*S/2,F(1,4))]
    latency=[]
    for low,high in gates:
        m=finite(low,high)
        assert low<=S and high>=F(1,8) and m<18
        latency.append(format(float(m),'.9f'))
    stable_bad=hit(F(1,16))[0]
    shift_bad=hit(F(3,32))[0]
    assert stable_bad>18 and shift_bad>18
    equal1=(S+F(1,2))/2
    equal2=(8*S+F(1,2)-7*S)/2
    assert equal1==equal2 and F(1,2)-7*S>8*S
    # A deterministic repeat string on one root: only all-zero/all-one carry mass.
    import itertools
    for p in (S,8*S):
        count={w:(p if all(w) else 1-p if not any(w) else F(0)) for w in itertools.product([0,1],repeat=5)}
        assert set(count.values())=={F(0),p,1-p}
    return dict(good_acceptance=float(a*b),max_f_boundary_admission=float(f_boundary),
         max_v_boundary_admission=float(v_boundary),finite_latency_good_boundary=latency,
         exact_gates=gates,counterfactual_persistent_latency_lower=[stable_bad,shift_bad],
         wrong_root_marginal=equal1,stable_risk_cap=static_risk(S),fallback=hit(S)[0])
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
