import json
from functools import cache
from fractions import Fraction as F
from itertools import product
from math import comb

def audit(p):
    @cache
    def dp(t,b,s):
        if not t:
            return F(1)
        a=[(1-p)*dp(t-1,b,s)]
        if b:
            a.append(dp(t-1,b-1,s))
        if s:
            a.append((1-p)*dp(t-1,b,s-1)+(p*dp(t-1,b-1,s-1) if b else 0))
        return max(a)

    # Independent unnormalized weighted decision-tree optimizer. Successful
    # tapes always start next tick valid; dropped tapes can never be rescued.
    @cache
    def tree(tapes,b,s):
        if not tapes:
            return F(0)
        if not tapes[0][0]:
            return sum(w for _,w in tapes)
        safe=tuple((h[1:],w) for h,w in tapes if h[0]==0)
        dead=tuple((h[1:],w) for h,w in tapes if h[0]==1)
        any_tape=tuple((h[1:],w) for h,w in tapes)
        vals=[tree(safe,b,s)]
        if b:
            vals+= [tree(any_tape,b-1,s)]
        if s:
            vals+= [tree(safe,b,s-1)+(tree(dead,b-1,s-1) if b else 0)]
        return max(vals)

    def bin_cdf(n,b):
        return sum(comb(n,k)*p**k*(1-p)**(n-k) for k in range(min(n,b)+1))

    def service(h, restores, deadlines):
        live=True
        for t,fault in enumerate(h):
            if fault:
                live=False
            if t in restores:
                live=True
            if t in deadlines and not live:
                return False
        return True
    tested=0
    for t in range(6):
        tapes=tuple((h,p**sum(h)*(1-p)**(t-sum(h))) for h in product((0,1),repeat=t))
        for b,s in product(range(t+1),repeat=2):
            exact=dp(t,b,s)
            assert exact==tree(tapes,b,s)
            assert exact<=(1-p)**max(0,t-b-s)
            if s==0:
                assert exact==(1-p)**max(0,t-b)
            if s==t:
                assert exact==bin_cdf(t,b)
            tested+=1
        if t:
            assert all(service(h,{t-1},{t-1}) for h,_ in tapes)
            latched={(0,)*t:1-p,(1,)*t:p}
            for b in range(t+1):
                from itertools import combinations
                latched_opt=max(sum(w for h,w in latched.items()
                                    if service(h,R,range(t)))
                                for R in combinations(range(t),b))
                assert latched_opt==(1 if b==t else 1-p)
    sc=max((1-p)**(2-x-y)*bin_cdf(y,1-x) for x,y in product(range(2),repeat=2))
    assert sc==1-p
    assert dp(2,1,1)==1-p*p
    return {'p':str(p),'tested':tested,'two_tick_adaptive':str(dp(2,1,1)),
            'two_tick_fixed':str(sc),'five_tick_blind':str(dp(5,1,0)),
            'five_tick_full_monitoring':str(dp(5,1,5)),
            'five_tick_latched_one_refresh':str(1-p)}

print(json.dumps([audit(F(1,4)),audit(F(2,3))],indent=2))
