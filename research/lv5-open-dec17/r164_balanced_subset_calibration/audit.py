import json
from itertools import product
from collections import Counter
r=k=m=2
def ev(A,x):
    out=0
    for i,a in enumerate(A):
        if x>>i&1: out^=a
    return out
As=list(product(range(1<<m),repeat=r))
Ps=list(product(range(2),repeat=r))
marg=Counter(); parity=Counter()
calls=0
for F,G,P in product(As,As,Ps):
    learned_f=[]; learned_g=[]
    for i in range(r):
        x=1<<i
        replies=[(ev(F,x)>>b)&1 for b in range(k)]
        ysum=sum(bit<<j for j,bit in enumerate(replies)); learned_f.append(ysum)
        tested=[int(ev(G,x)==y)^ev(P,x) for y in range(3)]
        base=int(sum(tested)>=2)
        exceptional=[i for i,v in enumerate(tested) if v!=base]
        assert len(exceptional)<=1
        learned_g.append(exceptional[0] if exceptional else 3)
        calls+=len(replies)+len(tested)
    assert tuple(learned_f)==F and tuple(learned_g)==G
    for x in range(1,4):
        for y in range(4):
            marg[x,y]+=int(ev(G,x)==y)^ev(P,x)
        for lam in range(1,4):
            parity[x,lam]+=(ev(F,x)&lam).bit_count()&1
assert set(marg.values())==set(parity.values())=={512}
equiv=0
for G,P in product(Ps,repeat=2):
    alt=tuple(x^y for x,y in zip(G,P))
    for x,y in product(range(4),range(2)):
        assert int(ev(G,x)==y)^ev(P,x)==int(ev(alt,x)==y)
        equiv+=1
print(json.dumps(dict(all_laws=len(As)**2*len(Ps),balanced_suffix_marginals=len(marg),
    balanced_parity_marginals=len(parity),ones_per_marginal=512,
    charged_receiver_calls=calls,hybrid_calls_per_law=calls//(len(As)**2*len(Ps)),
    exact_open_parity_calls=r*(k+m),masked_binary_suffix_equalities=equiv),indent=2))
