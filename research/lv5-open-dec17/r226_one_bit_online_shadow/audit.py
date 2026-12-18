from fractions import Fraction as F
from itertools import product
from math import comb
import json
def main():
    tables=list(product((-1,1),repeat=4))
    state={F(1):F(0)};best=[]
    for j in range(1,11):
        new={}
        for mu,A in state.items():
            for g in tables:
                ap,am=F(g[0]+g[1],2),F(g[2]+g[3],2)
                rp,rm=F(g[0]-g[1],2),F(g[2]-g[3],2)
                b=(rp+rm)/2;out=(ap+am)/2+b*mu
                c=abs((ap-am+mu*(rp-rm))/2)
                assert c<=2*(1-abs(b))
                v=abs(b)*A+c
                new[out]=max(new.get(out,F(0)),v)
        state=new
        z=max(state.values())
        assert 1<=z<=2
        best.append(z)
    assert best[2]>=F(5,4)
    for n in range(1,15):
        x=sum(comb(n,j)*abs(2*j-n) for j in range(n+1))
        assert x==2*n*comb(n-1,(n-1)//2)
    print(json.dumps(dict(opt_deterministic_total_corr=best,uniform_offline_majority_n10_advantage=
          F(comb(9,4),2**10)),default=str,indent=2))
if __name__=='__main__':main()
