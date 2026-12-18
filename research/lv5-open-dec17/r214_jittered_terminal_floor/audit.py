from fractions import Fraction as F
from math import comb
import json
def stop(p,r,k):return (r/(r+p-r*p))**k
def tail(n,k,r):
    return sum(F(comb(j+k-1,k-1))*r**k*(1-r)**j for j in range(n+1))
def main():
    r=F(1,2)
    for k in (1,2,3):
        for p in (F(1,4),F(1,2)):
            a=stop(p,r,k)
            b=sum(F(comb(j+k-1,k-1))*r**k*((1-r)*(1-p))**j for j in range(41))
            assert b<=a<=b+1-tail(40,k,r)
    p=F(1,10000);q=F(1,100)
    fpr=1-(1-p)**600;fnr=(1-q)**300
    assert max(fpr,fnr)<F(3,50)<F(1,12)
    # Exact equal prior error and geometric reset bound on this example.
    g=(1-stop(p,F(1,300),1)+stop(q,F(1,300),1))/2
    assert g>F(1,12)
    # A wide window transfer is genuinely nonvacuous for k=1 on a suitable broad interval.
    inside=(1-r)**0-(1-r)**8
    assert (F(1,12)-(1-inside))/inside>0
    return dict(factor_two_window_worst_errors=[float(fpr),float(fnr)],
                geometric_bayes=float(g),phase_regressions=6,
                geometric_inside_0_7=str(inside))
if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
