import itertools as it, json
from collections import Counter
from fractions import Fraction as F
from math import comb
k=m=2
vec=list(it.product((0,1),repeat=2))
mats=list(it.product(vec,repeat=m))
def pred(A,s):return tuple(sum(x*y for x,y in zip(row,s))%2 for row in A)
e1,e2=(1,0),(0,1)
out={}
for name,S,r in [('repeat',(e1,e1),1),('basis',(e1,e2),2),('basis_plus_repeat',(e1,e2,e1),2)]:
    cnt=Counter(tuple(pred(A,s) for s in S) for A in mats)
    assert set(cnt.values())=={2**(m*(k-r))}
    out[name]=dict(found_transcripts=len(cnt),likelihood_ratio=2**(m*(len(S)-r)),
                   reset_admission=str(F(len(cnt),2**(m*len(S)))))
known=tuple(A for A in mats if pred(A,e1)==(0,1))
assert len(known)==4
for s in ((0,1),(1,1)):
    assert len({pred(A,s) for A in known})==4
w=F(4,5)
results={}
for B in (0,1):
    successes={}
    for mode in ('structured','reset'):
        cases=[(s,pred(A,s)) for A in known for s in vec] if mode=='structured' else list(it.product(vec,vec))
        score=0
        for s,flips in cases:
            a=(0,1) if s==e1 else (0,0)
            e=tuple(ai^fi for ai,fi in zip(a,flips))
            for X in vec:
                visible=tuple(None if erase else v for erase,v in zip(e,X))
                check=sum(X)%2
                cand=[z for z in vec if (not B or sum(z)%2==check) and all(v is None or v==zz for v,zz in zip(visible,z))]
                score+=F(X==min(cand),len(cases)*len(vec))
        successes[mode]=score
    G=sum(F(comb(m,e),2**m)*min(1,F(2**B,2**e)) for e in range(m+1))
    assert successes['reset']==G and w*successes['structured']+(1-w)*G==w/2+(1-w/2)*G
    results[B]=str(w/2+(1-w/2)*G)
print(json.dumps(dict(calibration_profiles=out,posterior_production_success=results,
                      production_span_coverage='1/2'),indent=2,sort_keys=True))
