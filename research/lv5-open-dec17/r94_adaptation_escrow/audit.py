from itertools import product, combinations
from fractions import Fraction as F
import json
# Unrestricted static decoder portfolios, exact attainable score.
Q=4; world=F(4,5); pairs=list(product(range(Q),repeat=2))
opt={}
for B in (2,3):
    K=2**B
    best=F(0)
    for ed in combinations(pairs,K):
        exact=set(ed); aa={a for a,b in ed}; bb={b for a,b in ed}
        s=sum(1 if (a,b) in exact else max(world*(a in aa),(1-world)*(b in bb)) for a,b in pairs)/F(Q*Q)
        best=max(best,s)
    assert best==1-(1-world)*(1-F(K,Q*Q))
    opt[B]=str(best)
# Two cuts; directly execute encoder, recompression and lookup.
def choose(pair,D,w):
    a,b=pair
    if (b-a)%Q < 2**D//Q:return pair
    return (a,a) if w==0 else (b,b)
def score(C,B,eta,A):
    return sum((world if w==0 else 1-world)*(eta if revealed else 1-eta)*
               (choose(choose(x,C,0),B,w if revealed else 0)[w]!=x[w])
               for x in pairs for w in (0,1) for revealed in (False,True))/F(Q*Q)
mix=[]
for C in range(2,5):
    for B in range(2,C+1):
        for a in range(5):
            h=1-F(2,3)**a
            actual=score(C,B,h,a)
            assert actual==(1-world)*((1-h)*(1-F(2**B,Q*Q))+h*(1-F(2**C,Q*Q)))
            mix.append(str(actual))
def bayes_error(A):
    tot=0
    for tape in product((0,1),repeat=A):
        a=world*F(3,4)**tape.count(0)*F(1,4)**tape.count(1)
        b=(1-world)*F(1,4)**tape.count(0)*F(3,4)**tape.count(1)
        tot+=min(a,b)
    return tot
assert [bayes_error(t) for t in range(3)]==[F(1,5),F(1,5),F(11,80)]
print(json.dumps(dict(static_optima=opt,two_cut_cases=len(mix),noisy_mode_bayes_errors=[str(bayes_error(t)) for t in range(3)],partial_escrow_two_trials=str(score(3,2,F(5,9),2))),indent=2,sort_keys=True))
