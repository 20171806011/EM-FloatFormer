#!/usr/bin/env python3
"""Independent check of B's noise-on-three-quotient-coordinate model (not A's five-edge noise)."""
from fractions import Fraction as Q
from itertools import product,combinations
import json
C=list(product((0,1),repeat=4));X=list(product((0,1),repeat=3))
out={}
for label,t in [('Q3',(1,1,0)),('Q4',(1,1,1))]:
    rows=((1,0,0),(0,1,0),(0,0,1),t)
    S=[tuple(sum(a*b for a,b in zip(x,r))%2 for r in rows) for x in X]
    for mode in ('iid','common'):
        lam=[Q(1,2)**sum(r) if mode=='iid' else (Q(1,2) if sum(r)%2 else Q(1)) for r in rows]
        f=sum((1-l)/2 for l in lam)/4
        d=lambda s,c:sum(l*(a!=b) for a,b,l in zip(s,c,lam))/4
        e=min(sum(min(d(s,c),d(s,g)) for s in S)/8 for c,g in combinations(C,2))
        out[label+'_'+mode]={'true_loss':str(f+e),'Bayes_floor':str(f),'pairs':120,'signatures':len(S)}
assert {k:v['true_loss'] for k,v in out.items()}=={'Q3_iid':'13/32','Q3_common':'23/64','Q4_iid':'51/128','Q4_common':'3/8'}
print(json.dumps(out,sort_keys=True,indent=2))

