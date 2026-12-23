#!/usr/bin/env python3
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations,product,combinations
from json import dumps
S=tuple(range(4))
def hw(a):return a.bit_count()
def write(a,j,v):return (a&~(1<<j))|(v<<j)
def optimal_tree(mapping,S0):
    @lru_cache(None)
    def f(U,used):
        if all(mapping[a]==a for a in U):return 0
        if any(all(mapping[a]==write(a,j,v) for a in U) for j,v in product(range(2),repeat=2)):return 0
        c=[]
        for j in range(2):
            if used>>j&1:continue
            yes=tuple(a for a in U if a>>j&1)
            no=tuple(a for a in U if not(a>>j&1))
            if yes and no:c.append(len(U)+f(no,used|(1<<j))+f(yes,used|(1<<j)))
        assert c
        return min(c)
    return f(tuple(sorted(S0)),0)
def exhaustive():
    count=0;best=F(99);dist={}
    for s0,s1 in permutations((0,1,2),2):
        start=(s0,s0,s1,s1)
        for y in permutations(S):
            if any(hw(a^b)>1 for a,b in zip(start,y)):continue
            c2=0
            for x2 in range(2):
                f=[None]*4
                for x1,s in enumerate((s0,s1)):f[s]=y[2*x1+x2]
                c2+=optimal_tree(f,[s0,s1])
            # Label complement pairs by their representative with last input 0.
            for z in permutations(S):
                fs=[[None]*4,[None]*4]
                for k in S:
                    fs[0][y[k]]=z[k];fs[1][y[k]]=z[3-k]
                if any(hw(a^i)>1 for f in fs for i,a in enumerate(f)):continue
                c3=sum(optimal_tree(f,S) for f in fs)
                cost=F(c2,4)+F(c3,8)
                best=min(best,cost);count+=1
                dist[str(cost)]=dist.get(str(cost),0)+1
    return count,best,dist
def flip():
    memo={u:((u[0]^(1-u[2])),(u[1]^u[2])) for u in product((0,1),repeat=3)}
    n=0
    for k in range(3):
        for U in combinations(range(3),k):
            visible=[i for i in range(3) if i not in U]
            z=set()
            for inp,out in memo.items():
                key=tuple(inp[i] for i in visible),out
                assert key not in z
                z.add(key)
                n+=1
    return n
def hamming_fixture():
    U={}
    for r in range(2,5):
        for q in range(2,5):
            ball=[(0,)*r]
            for i,v in product(range(r),range(1,q)):
                ball.append(tuple(v if j==i else 0 for j in range(r)))
            c=sum(all(sum(a!=b for a,b in zip(x,y))==r for x,y in combinations(s,2)) for s in combinations(ball,q))
            assert (c>0)==(r==2 and q==2)
            U[f"r{r}_q{q}"]=c
    return U
if __name__=="__main__":
    count,best,hist=exhaustive()
    assert count==192 and best==1
    print(dumps({"feasible_binary_transition_architectures":count,
        "optimal_uniform_mean_reads":str(best),"mean_read_histogram_for_optimized_logic":hist,
        "flip_full_mask_checks":flip(),"raw_prefix_predecessor_geometry_fixtures":hamming_fixture()},indent=2))
