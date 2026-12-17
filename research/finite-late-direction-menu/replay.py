"""No floating-point tests. Exact conflict graphs on a 15-degree phase grid,
plus integer orientation minimization with no phase/cell-shape assumption."""
from collections import deque
from itertools import combinations
from math import isqrt
import json

# All coordinates scaled by 4; tuples represent a + b√2 + c√3 + d√6.
ZERO=(0,0,0,0)
FOUR=(4,0,0,0)
def sub(a,b):return tuple(i-j for i,j in zip(a,b))
def add(a,b):return tuple(i+j for i,j in zip(a,b))
def neg(a):return tuple(-i for i in a)
def sign(v):
    if v==ZERO:return 0
    den=2**80
    lo=hi=0
    for k,d in zip(v,[1,2,3,6]):
        lower=isqrt(d*den*den)
        upper=lower if lower*lower==d*den*den else lower+1
        lo+=min(k*lower,k*upper)
        hi+=max(k*lower,k*upper)
    if lo>0:return 1
    if hi<0:return -1
    raise ValueError("insufficient precision")
qcos=[FOUR,(0,1,0,1),(0,0,2,0),(0,2,0,0),(2,0,0,0),(0,-1,0,1),ZERO]
def cos4(j):
    j%=24
    if j>12:j=24-j
    return qcos[j] if j<=6 else neg(qcos[12-j])
def keys(n):return [[i for i in range(n) if mask>>i&1] for mask in range(1,1<<n)]
def gaps(n,axes):
    return [b-a for a,b in zip(axes,axes[1:]+[n+axes[0]])]
def dist(n,a,b):
    d=abs(a-b)%n
    return min(d,n-d)
def signed_minimum(n,axes):
    best=n
    for mask in range(1<<(len(axes)-1)):
        chosen=[axes[0]]+[a+n*((mask>>i)&1) for i,a in enumerate(axes[1:])]
        trial=max(dist(2*n,a,b) for a in chosen for b in chosen)
        best=min(best,trial)
    return best
def twocolorable(adj):
    c=[None]*len(adj)
    for start in range(len(c)):
        if c[start] is not None:continue
        c[start]=0
        q=deque([start])
        while q:
            i=q.popleft()
            for j in adj[i]:
                if c[j]==c[i]:return False
                if c[j] is None:c[j]=1-c[i];q.append(j)
    return True
def real_cache_test(axes,gs):
    # A cell needn't have a phase representative. Two states may
    # share one cell at radius e iff all coordinate widths <= 2e;
    # pairwise compatible sets admit coordinate midpoint decoding.
    pred=add(FOUR,cos4(gs)) # 4*(1 + cos(g/2)) = 4*(2e)
    adj_lo=[[] for _ in range(24)]
    adj_eq=[[] for _ in range(24)]
    for x,y in combinations(range(24),2):
        sign_max=-1
        for i in axes:
            diff=sub(cos4(x-2*i),cos4(y-2*i))
            if sign(diff)<0:diff=neg(diff)
            sign_max=max(sign_max,sign(sub(diff,pred)))
        if sign_max>=0: adj_lo[x].append(y);adj_lo[y].append(x)
        if sign_max>0: adj_eq[x].append(y);adj_eq[y].append(x)
    assert not twocolorable(adj_lo) # forbidding equality: impossible just below e
    assert twocolorable(adj_eq)     # equality allowed: attained at e
    return {"threshold_times_eight_coeffs_1_sqrt2_sqrt3_sqrt6":pred,
            "edges_above":sum(map(len,adj_eq))//2,"edges_at_or_above":sum(map(len,adj_lo))//2}
def main():
    oriented={};count=0
    for n in range(1,11):
        menus=keys(n)
        for axes in menus:
            got=signed_minimum(n,axes)
            assert got==n-max(gaps(n,axes))
            count+=2**(len(axes)-1)
        oriented[str(n)]=len(menus)
    examples={};cases=0
    for axes in keys(6):
        res=real_cache_test(axes,max(gaps(6,axes)));cases+=1
        name=",".join(str(30*a) for a in axes)
        if name in ("0","0,30","0,60","0,90","0,60,120","0,30,60,90,120,150"):
            examples[name]=res
    assert all(cos4(i)==cos4(-i) and cos4(12+i)==neg(cos4(i)) for i in range(24))
    print(json.dumps({"integer_menus_per_projective_grid":oriented,
          "orientations_up_to_global_sign":count,"menus_total":sum(oriented.values()),
          "exact_regular_24_source_projector_grid_menus":cases,
          "bipartite_decisions_for_closed_and_strict_thresholds":2*cases,
          "examples_degrees":examples},indent=2,sort_keys=True))
if __name__=="__main__":main()
