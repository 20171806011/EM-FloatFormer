"""Deterministic CPU validation independent of formal limit proofs."""
from collections import Counter
from math import isqrt,sqrt
from heapq import heappush,heappop
from fractions import Fraction as Q
from functools import lru_cache

def bs(n):return 1+isqrt(n-1)
def parts(n,k):return [min(bs(n),n-k-j) for j in range(0,n-k,bs(n))]
def bridge(a,b):return list(range(a+1,b+1))+list(range(b-1,a,-1))
def sim(n,k):
    a=0; pre=[]
    for l in parts(n,k):pre+=bridge(a,a+l);a+=l
    mask=0; occ=0; peak=0; cnt=Counter()
    for i in pre+bridge(a,n)+list(reversed(pre)):
        b=1<<(i-1)
        assert i==1 or (mask&(b//2))
        new=occ+(-1 if mask&b else 1)
        cnt[occ+new]+=1;mask^=b;occ=new;peak=max(peak,occ)
    assert mask==1<<(n-1)
    return cnt,peak

def hist(n,k):
    ret=Counter();pre=parts(n,k);h=len(pre)
    for j,b in enumerate(pre):
        # direct b: the first edge is used once, remaining ones twice.
        for ell in range(b):
            for parked in (j,j+1):
                ret[2*(parked+ell)+1]+=1+(ell>0)
    for ell in range(k):ret[2*(h+ell)+1]+=1+(ell>0)
    return ret

def f(x,s):return 4*(sqrt(s+x)-sqrt(s))+4*(1-x)/sqrt(s)
def sv(c,u):
    lo=0.; hi=(4/c)**2
    for i in range(80):
        z=(lo+hi)/2
        if f(min(u,3*z),z)>c:lo=z
        else:hi=z
    return (lo+hi)/2
def value(c,u):
    s=sv(c,u);p=min(u,3*s)
    return (8/3)*((s+p)**1.5-s**1.5)+8*(1-p)*sqrt(s)-s*c,s,p
def dijkstra(n,M,s):
    # Test independent all-path *fixed-price* relaxation, not exact hard-clock E.
    dist={0:0.};q=[(0.,0)]
    while q:
        v,z=heappop(q)
        if dist.get(z)!=v:continue
        if z==1<<(n-1):return v
        K=z.bit_count()
        for i in range(n):
            b=1<<i
            if i and not z & (b//2):continue
            if K==M and not z & b:continue
            y=z^b;new=v+2*sqrt(s*n+(K+y.bit_count())/2)
            if new<dist.get(y,float("inf")):dist[y]=new;heappush(q,(new,y))
    return float("inf")
def low(n,c,M):
    F,s,p=value(c,M/n)
    # Midpoint quadrature of concave sqrt is at least the integral.
    return F-2*sqrt(s+1/(2*n))/n

def tail(n,M,p):return max(1,int(p*n)-bs(n))
def timed(n,c,M):
    F,s,p=value(c,M/n)
    cnt=hist(n,tail(n,M,p));peak=(max(cnt)+1)//2
    assert peak<=M
    G=sum(2*h*sqrt(s+m/(2*n))/n for m,h in cnt.items())
    T=sum(h/(n*sqrt(s+m/(2*n))) for m,h in cnt.items())
    return G*(T/c+c/T)/2-s*c, F,peak

def exact_half(n): # n is square; u=1/2,c=4 -> s=1/2. Rational sqrt enclosures.
    b=bs(n); assert b*b==n
    cnt=hist(n,n//2-b); Q0=10**12
    def bounds(z):
        k=isqrt((z*Q0**2).numerator//(z*Q0**2).denominator)
        return Q(k,Q0),Q(k+1,Q0)
    # Avoid exponential denominator growth in summing distinct sqrt reciprocals.
    def rd(x):return Q((x.numerator*Q0)//x.denominator,Q0)
    def ru(x):return -rd(-x)
    gl=gr=tl=tr=Q(0)
    for m,h in cnt.items():
        l,r=bounds(Q(n+m,2*n))
        gl+=2*h*l/n;gr+=2*h*r/n
        tl+=h*rd(1/r)/n;tr+=h*ru(1/l)/n
    U=gr*(tr/4+4/tl)/2-2
    low2,up2=bounds(Q(2))
    lower=(2+4*low2)/3-2*bounds(Q(n+1,2*n))[1]/n
    return lower,U
if __name__=="__main__":
    ncase=ngrid=ngraph=0
    for n in range(2,77):
        for k in range(1,n+1):
            a,pk=sim(n,k);assert a==hist(n,k) and sum(a.values())==4*n-2*k-2*len(parts(n,k))-1
            for M in (2*bs(n)+2,n//2,n):
                if 2*bs(n)+2<=M<=n:
                    t=tail(n,M,min(M/n,k/n))
                    assert (max(hist(n,t))+1)//2<=M
            ncase+=1
    for n in list(range(10,50))+[64,121,256,961,4096]:
        for M in sorted({2*bs(n)+2,n//4,n//2,3*n//4,n}):
            if M>n or M<2*bs(n)+2:continue
            for c in (.5,1,2,4,6,10,20):
                upper,F,pk=timed(n,c,M)
                assert upper+1e-10>=low(n,c,M)
                s=sv(c,M/n);p=min(M/n,3*s)
                assert abs(f(p,s)-c)<1e-9
                ngrid+=1
    for n in range(3,12):
        for M in range(2,n+1):
            for c in (1.,4.,10.):
                F,s,_=value(c,M/n)
                bound=dijkstra(n,M,s)/n**1.5-s*c
                assert bound+1e-10>=low(n,c,M)
                ngraph+=1
    print("explicit legal paths/analytic histograms",ncase)
    print("deadline/feasible-tail/scale grid",ngrid)
    print("all-path fixed-price shortest-path lower tests (including infeasible)",ngraph)
    for b in (16,32,64,128,256):
        l,r=exact_half(b*b)
        # Convert rational bounds outwards into millionths, not decimal nearest.
        print("N=%d M=%d c=4 certified normalized E* in [%d,%d]/1e6"%
              (b*b,b*b//2,(l*10**6).__floor__(),(r*10**6).__ceil__()))
    z=value(4,.5); assert max(abs(z[0]-(2+4*sqrt(2))/3),abs(z[1]-.5),abs(z[2]-.5))<1e-13
