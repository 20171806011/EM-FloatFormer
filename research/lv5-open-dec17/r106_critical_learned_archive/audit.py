import itertools as it, json
from fractions import Fraction as F
c=k=2
rows=list(it.product((0,1),repeat=k))
worlds=list(it.product(rows,repeat=c))
fixtures=list(it.product(range(c),rows))
char=[[(-1)**sum(x*y for x,y in zip(A[j],s)) for j,s in fixtures] for A in worlds]
full=list(map(sum,zip(*char)))
best=0
for mask in range(1<<(len(worlds)-1)): # exchange of label names fixes last world in label zero
    one=[0]*len(fixtures)
    for i,cs in enumerate(char):
        if mask>>i&1:
            for j,v in enumerate(cs):one[j]+=v
    best=max(best,sum(abs(x)+abs(t-x) for x,t in zip(one,full)))
best=F(best,len(worlds)*len(fixtures))
# Explicit controlled rollback: save row zero, consult for two nonzero query features of row one.
field=3
payload=list(it.product(range(field),repeat=3))
prob=F(0);consults=F(0)
for A,X,(j,s) in it.product(worlds,payload,fixtures):
    consult=(j==1 and s in ((0,1),(1,0)))
    truth=sum(x*y for x,y in zip(A[j],s))%2
    action=truth if consult or j==0 else 0
    erased=(0,) if consult else (1,2) if action!=truth else ()
    visible=tuple(None if i in erased else a for i,a in enumerate(X))
    parity=sum(X)%field
    candidates=[v for v in payload if sum(v)%field==parity and
                all(w is None or w==u for w,u in zip(visible,v))]
    w=F(1,len(worlds)*len(payload)*len(fixtures))
    consults+=w*consult
    prob+=w*(X==min(candidates))
assert consults==F(1,4) and 1-prob==F(1,24)
print(json.dumps(dict(one_bit_learned_maps=1<<(len(worlds)-1),
                      optimal_one_bit_bias=str(best),
                      controlled_scene_cases=len(worlds)*len(payload)*len(fixtures),
                      consult_probability=str(consults),whole_scene_error=str(1-prob)),indent=2,sort_keys=True))
