from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
import json
def score(a):
    X=(-3,-1,1,3);Y=(-4,-2,2,4)
    xr=Counter();xe=Counter();native=[0,0];both=0;wrong=0;n=0
    bayes=defaultdict(Counter)
    for x,y,z,phase,other in product(X,Y,Y,range(2),range(2)):
        n+=1;xr[x,y]+=1;xe[x,z]+=1
        both_ok=True
        for i,d in enumerate((-1,1)):
            wanted=int(a*x+d*y>=0)^phase
            native_guess=int(x>=0)^phase
            good_guess=int(a*x+d*y>=0)^phase
            assert wanted==good_guess
            native[i]+=(native_guess!=wanted)
            both_ok &= native_guess==wanted
            wrong+=(int(a*x+d*y>=0)^other)!=wanted
            bayes[x,z,phase,d][wanted]+=1
        both+=both_ok
    assert xr==xe
    exact_best=F(sum(min(counts[0],counts[1]) for counts in bayes.values()),2*n)
    ne=F(sum(native),2*n)
    assert exact_best==ne and F(wrong,2*n)==F(1,2)
    return dict(slope=a,identical_seal_marginal=True,
        native_error_both_arms=ne,erased_best_readout_error=exact_best,
        retained_readout_error=0,retained_native_paired_error=1-F(both,n),
        wrong_ref_sign_only_error=F(wrong,2*n),ineligible_truth='ABSTAIN',
        archive_symbol_count=len(xr))
def main():
    a,b=score(1),score(3)
    assert a['native_error_both_arms']==F(3,8) and b['native_error_both_arms']==F(1,8)
    return [a,b]
if __name__=='__main__':print(json.dumps(main(),default=str,indent=2,sort_keys=True))
