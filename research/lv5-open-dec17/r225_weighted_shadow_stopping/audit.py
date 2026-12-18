from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
import json
def keep(w,b):return sum(sorted(w,reverse=True)[:b])
def gains(w,b):
    end=keep(w,b)
    return [sum(w[i:])+keep(w[:i],b)-end for i in range(len(w))]
def dp(g,price):
    @lru_cache(None)
    def val(t,l):
        if t==len(g):return F(0)
        return max(g[t]*l-price, cont(t,l))
    def cont(t,l):return F(1,4)*val(t+1,3*l)+F(3,4)*val(t+1,l/3)
    return val,cont
def run():
    w=[8,2,9,1,4]
    for k in range(3):
        for i in range(len(w)+1):
            assert keep(w[:i],k)==max(sum(w[j] for j in s) for s in combinations(range(i),min(k,i)))
    val,_=dp([2,1],5)
    assert F(1,4)*val(0,F(3))+F(3,4)*val(0,F(1,3))==F(1,4)
    g=gains(w,2);val,cont=dp(g,4)
    for t in range(len(g)):
        a=[g[t]*x-4-cont(t,x) for x in [F(u,16) for u in range(256)]]
        assert all(x<=y for x,y in zip(a,a[1:]))
    P=list(product((0,1),repeat=3))
    best=0
    for j in range(3):
        joint=[[0,0],[0,0]]
        for a,b,c in P:joint[(a&b)|c][(a,b,c)[j]]+=1
        best+=sum(min(r) for r in joint)
    assert F(best,24)==F(7,24)<F(1,3)
    return dict(weighted_five_step_gains=g,dual_intercept_R224="1/4",
      tested_monotonic_grid=256,nonlinear_online_error="7/24",literal_error="1/3")
if __name__=='__main__':print(json.dumps(run(),sort_keys=True,indent=2))
