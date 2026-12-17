from math import comb,prod
from itertools import product,combinations
import json
def ev(A,x):
    y=0
    for i,u in enumerate(A):
        if (x>>i)&1: y^=u
    return y
maps=list(product(range(4),repeat=2))
nsets=0
for mask in range(1,1<<len(maps)):
    K=[A for i,A in enumerate(maps) if mask>>i&1]
    sizes=[len({ev(A,x) for A in K}) for x in (1,2,3)]
    M=1+sum(sizes)
    assert len({(x,ev(A,x)) for A in K for x in range(4)})==M
    assert all(len(K)<=a*b for a,b in combinations(sizes,2))
    assert len(K)*9<=(M-1)**2
    nsets+=1
def ask(j,z):
    # Response-dependent choices; sometimes deliberately probe an in-span input.
    return (1+(j+z)%3,(j*3+z)%4)
def run(A,counterfactual=None):
    known={0:0}; marks=[]; hist=[]; z=0
    for j in range(9):
        x,y=ask(j,z)
        if counterfactual is None:
            ans=ev(A,x)==y
        else:
            ans=known[x]==y if x in known else j in counterfactual
        if ans and x not in known:
            marks.append(j)
            known.update({x^v:y^w for v,w in tuple(known.items())})
        hist.append((x,y,ans))
        z=(2*z+int(ans))%11
    return marks,hist
schedules=set()
for A in maps:
    m,h=run(A)
    assert len(m)<=2 and run(None,m)[1]==h
    schedules.add(tuple(h))
assert len(schedules)<=sum(comb(9,i) for i in range(3))
scans=[]
for A in maps:
    scanned=0; recovered=[]
    for x in (1,2):
        for y in range(3):
            scanned+=1
            if ev(A,x)==y: break
        else: y=3
        recovered.append(y)
    assert tuple(recovered)==A and scanned<=6
    scans.append(scanned)
def D(T,r): return sum(comb(T,i) for i in range(min(T,r)+1))
maxmaps=(D(6,2)-1)**3//7**3
T=next(t for t in range(200) if D(t,3)*maxmaps>=2**18)
assert (maxmaps,T)==(27,39)
assert sum(ev(A,3)==1 for A in maps)==4
print(json.dumps(dict(subsets=nsets,adaptive_replays=len(maps),distinct_adaptive_traces=len(schedules),
    small_scanning_worst=max(scans),leaf_multiplicity=maxmaps,guaranteed_small_install_lower=T,
    membership_exact_constructed_upper=3*(2**6-1),trusted_vector_calls=3,
    heldout_reset_pass_at_c2_J2='1/16'),indent=2))
