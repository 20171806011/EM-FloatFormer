"""Exact rational missed-tick reference scheduling, no hardware input."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb
from functools import lru_cache


def threshold(p,d):
    n=0
    while (1-p)**(n+1)>=1-d:
        n+=1
    return n


def evolve(P,p):
    return tuple((1-p)*x+p*P[i-1] for i,x in enumerate(P))


def binomial_panels():
    seen=0
    for p,d in product([F(1,64),F(1,16),F(1,5),F(1,3),F(1,2)],
                       [F(1,100),F(1,20),F(1,8),F(1,4),F(49,100)]):
        L=threshold(p,d)
        K=L+2
        P=(F(1),)+(F(0),)*(K-1)
        for m in range(2*K+7):
            q=[F(0)]*K
            for j in range(m+1):
                q[j%K]+=comb(m,j)*p**j*(1-p)**(m-j)
            assert list(P)==q
            assert (max(P)>=1-d)==(m<=L)
            new=evolve(P,p)
            assert max(new)<=max(P)
            P=new
            seen+=1
    print(f"circular binomial posterior and no-wrap threshold: {seen} exact time panels")


def greedy(Q,L):
    age=a=0
    for q in Q:
        if q:
            if age==L:
                age=0
                a+=1
            else:
                age+=1
    return a


def exact_schedule(Q,L):
    @lru_cache(None)
    def go(t,age):
        if t==len(Q):
            return 0
        advance=age+Q[t]
        forced=1+go(t+1,0)
        if advance>L:
            return forced
        return min(forced,go(t+1,advance))
    return go(0,0)


def expected_flags():
    cnt=0
    for n in range(10):
        for L in range(6):
            for Q in product([0,1],repeat=n):
                M=sum(Q)
                assert greedy(Q,L)==exact_schedule(Q,L)==M//(L+1)
                cnt+=1
    print(f"greedy signed-quality refresh versus integer optimum: {cnt} exact chronological traces")


def whole_path():
    cnt=0
    for p in [F(1,64),F(1,10),F(1,4),F(1,2)]:
        @lru_cache(None)
        def dp(r,a):
            if not r:
                return F(1)
            gain=(1-p)*dp(r-1,a)
            return max(gain,dp(r-1,a-1)) if a else gain
        for M in range(35):
            for A in range(M+2):
                assert dp(M,A)==(1-p)**max(0,M-A)
                cnt+=1
    print(f"sequential all-citations success: {cnt} exact Bellman panels")


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def retrospective():
    tested=0
    for m in range(1,11):
        for J in range(m+1):
            for a in range(m+1):
                poss=list(combinations(range(m),J))
                h={i:0 for i in range(m+1)}
                for s in poss:
                    h[sum(j<a for j in s)]+=1
                assert [h[i] for i in range(m+1)]==[choose(a,i)*choose(m-a,J-i) for i in range(m+1)]
                tested+=1
    wrap=0
    for K in range(2,17):
        for m,c in product(range(35),range(K)):
            assert ((c+m)%K==c)==(m%K==0)
            wrap+=1
    print(f"bi-anchored history: {tested} hypergeometric allocations; {wrap} exact persistent-bias modulo guards")
    print("simulated calibrated receipts only; no real observations, receiver or power test")


if __name__=="__main__":
    binomial_panels()
    expected_flags()
    whole_path()
    retrospective()
