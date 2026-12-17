from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json

def solve(a,A,p):
    n=1<<a; P,Q=p.numerator,p.denominator
    like=[tuple(P if ((i>>j)&1)!=b else Q-P for i in range(n))
          for j in range(a) for b in (0,1)]
    @lru_cache(None)
    def dp(w,t):
        if t==0 or not any(w): return 0
        s=Q**(t-1)
        best=max(x*s+Q*dp(w[:i]+(0,)+w[i+1:],t-1)
                 for i,x in enumerate(w) if x)
        for j in range(a):
            score=sum(dp(tuple(x*u for x,u in zip(w,like[2*j+b])),t-1)
                      for b in (0,1))
            best=max(score,best)
        return best
    v=F(dp((1,)*n,A),n*Q**(A-1))
    return v,dp.cache_info().currsize

def evaluate(a,A,p):
    n=1<<a
    H,h=max((((2*(1-p))**h)*(A-h)/n,h) for h in range(A))
    values=[]
    for theta in range(n):
        v=F(0)
        for k in range(n):
            for noise in product((0,1),repeat=h):
                bitmask=sum(z<<j for j,z in enumerate(noise))
                display=((theta^k)&((1<<h)-1))^bitmask
                # In translated coordinates, try primary hypotheses sharing
                # all displayed digits, in increasing numerical order.
                C=[u^k for u in range(n) if u&((1<<h)-1)==display][:A-h]
                if theta in C: v+=p**sum(noise)*(1-p)**(h-sum(noise))/n
        values.append(v)
    assert set(values)=={H}
    return H

P=[F(0),F(1,10),F(1,4),F(3,10),F(1,3),F(2,5),F(1,2)]
rows=0; states=0; translations=0; examples=[]
for a in range(1,5):
    n=1<<a
    for A in range(1,a+2):
        for p in P:
            H=evaluate(a,A,p); translations+=n
            v,s=solve(a,A,p)
            assert v==H,(a,A,p,v,H)
            if a==3 and A==4:
                assert v==max(F(1,2),F(3,4)*(1-p),(1-p)**2)
                examples.append([str(p),str(v)])
            rows+=1; states+=s
print(json.dumps(dict(bellman_cases=rows,memo_states=states,
    fixed_world_translation_checks=translations,a3_A4=examples),indent=2))
