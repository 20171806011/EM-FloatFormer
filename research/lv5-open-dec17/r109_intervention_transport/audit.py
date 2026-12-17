import itertools as it,json
from functools import cache
def pop(x):return x.bit_count()
def vector_masks(n,k):return [sum(1<<i for i in A) for A in it.combinations(range(n),k)]
def live_direct(groups,A,d,p):
    n=sum(x[0] for x in groups)
    masks=[0];start=0
    for size,k in groups:
        masks=[x|(v<<start) for x,v in it.product(masks,vector_masks(size,k))]
        start+=size
    @cache
    def rec(M, seen, left):
        terminal=d*min(max(pop((a^x)&~seen) for x in M) for a in range(1<<n))
        if left:
            for j in range(n):
                if seen>>j&1:continue
                sub=[[x for x in M if x>>j&1==b] for b in (0,1)]
                terminal=min(terminal,p+max(rec(tuple(s),seen|(1<<j),left-1) for s in sub if s))
        return terminal
    return rec(tuple(masks),0,A)
def formula(groups,A,d,p):
    return min(p*sum(cnt)+d*sum(min(k,n-k,(n-a)//2) for (n,k),a in zip(groups,cnt))
               for cnt in it.product(*(range(n+1) for n,k in groups)) if sum(cnt)<=A)
cases=0
for ns in [(4,),(5,),(2,2),(3,2)]:
    for ks in it.product(*(range(n+1) for n in ns)):
        G=tuple(zip(ns,ks))
        for a in range(sum(ns)+1):
            for d,p in ((1,0),(3,1),(2,2)):
                assert live_direct(G,a,d,p)==formula(G,a,d,p)
                cases+=1
# Direct full-action table: group all permutations by qualification answers,
# and count whether future masks are uniquely predicted in all groups.
n=4; permutations=list(it.permutations(range(n)))
def image(a,pi):return sum((a>>i&1)<<j for i,j in enumerate(pi))
def sufficient(past,future):
    R={}
    for pi in permutations:
        code=tuple(image(a,pi) for a in past)
        pred=tuple(image(a,pi) for a in future)
        if code in R and R[code]!=pred:return False
        R[code]=pred
    return True
def min_design(future):
    for k in range(3):
        if any(sufficient(P,future) for P in it.combinations(range(1,15),k)):return k
depths=[min_design(t) for t in [(0,15),(3,12),(1,3),(5,3)]]
assert depths==[0,1,2,2]
print(json.dumps(dict(adaptive_live_games=cases,
                      calibration_depths=depths,balanced_unlearned=[formula(((8,4),),A,3,1) for A in (0,2,4,8)]),
                 indent=2,sort_keys=True))
