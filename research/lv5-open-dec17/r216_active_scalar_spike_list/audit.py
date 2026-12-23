from random import Random
from fractions import Fraction as F
import json
def main():
    d=64; B=4; true={3,49}; live=list(range(d)); calls=0; stages=[]
    odds=[256,320,384,448]
    rng=Random(216)
    for n in odds:
        scores={}
        for j in live:
            scores[j]=sum(abs(rng.gauss(0,2**.5 if j in true else 1))>1 for _ in range(n))
            calls+=n
        live=sorted(live,key=lambda j:(-scores[j],j))[:len(live)//2]
        stages.append([n,len(live),sorted(true&set(live))])
    assert set(live)>=true and len(live)==B and calls==36352
    for a2 in ([F(1)],[F(1,2)]*2,[F(1,4)]*4):
        assert sum(a2)==1 and sum(z*z for z in a2)<=1
    expected={0:F(62,64),1:F(2,64)}
    for S in (true,{1,2}):
        assert {c:F(sum((j in S)==c for j in range(d)),d) for c in (0,1)}==expected
    print(json.dumps(dict(stages=stages,adaptive_scalar_calls_and_roots=calls,
        illustrative_fixed_cost=d*odds[-1],final_list=live,
        scrambled_common_gaussian_mixture_weights=['31/32','1/32']),indent=2))
if __name__=='__main__':main()
