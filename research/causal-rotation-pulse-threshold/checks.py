"""Exact certificates for the periodic two-pulse threshold. Standard Python."""
from fractions import Fraction as F
from math import gcd, isqrt
from itertools import product
from json import dumps


def log_interval(x, count=125):
    # Positive atanh series, remainder bounded by geometric majorant.
    z = (x-1)/(x+1)
    assert 0 < z < 1
    lo = 2*sum(z**(2*i+1)/(2*i+1) for i in range(count))
    return lo, lo + 2*z**(2*count+1)/((2*count+1)*(1-z*z))


def cutoff():
    l2,u2 = log_interval(F(2))
    l25,u25 = log_interval(F(25,16))
    e,f = log_interval(F(100,99))
    # log(100) = 6 log(2) + log(25/16).
    lo,hi = (6*l2+l25)/f, (6*u2+u25)/e
    assert F('458.2105765533889') < lo < hi < F('458.2105765533890')
    assert hi-lo < F(1,10**118) and e > F(1,100)
    # Every candidate with 458 < s/k < cutoff has k>=5.
    close = []
    for k in range(1,1001):
        s = lo*k//1
        assert s == hi*k//1
        if s > 458*k:
            gap = lo-F(s,k)
            n = (isqrt(458*k+2)-1)//3
            assert gap>F(1,20000) and n>=15
            close.append((gap,k,s))
    assert len(close)==996 and min(close)[1:] == (19,8706)
    assert F(3,5*4**15-2) < F(1,10**9)
    # A single integer determinant separates all larger denominators up to 10^30.
    a = 4421599434568113481409519338781161558
    b = 9649710549736570668819065709045155
    assert gcd(a,b)==1 and 10**30 < b < 10**34
    assert max(abs(lo-F(a,b)), abs(hi-F(a,b))) < F(1, 2*b*10**30)
    assert F(1, 2*b*10**30) > F(1, 10**65)
    n0 = (isqrt(458*1001+2)-1)//3
    assert n0>=225 and F(3,5*4**n0-2) < F(1,10**130)
    # Matveev/BMS: 2^4.5 < 23; D=1; heights and logs <5.
    assert 2**9<23**2 and F(14,10)*30**5*23*25 < 2*10**10
    assert (6*u2+u25) < 5 and 2*l2>1
    # At the tail splice X=10^30, use ln(10)<2.5, then monotonicity.
    assert 10**15//4 > 2*10**10*(1+75)+83
    assert 10**15//8 > 2*10**10+1
    return dict(cutoff_open_interval=['458.2105765533889','458.2105765533890'],
                log_enclosure_width_lt='1e-118',small_denominators=1000,
                candidates=len(close),smallest_gap_witness='8706/19',
                rational_numerator=str(a),rational_denominator=str(b),
                determinant_range=['1001','10^30'],min_n=n0,
                BMS_real_constant_lt=2*10**10)


def budgets():
    assert F(19,20)**48 > F(1,20)
    data=[]
    for N,t,n,margin in [(360,F(988,1000),2,F(6,10000)), (458,F(99,100),6,F(27,10**7))]:
        w=1/(N*t**(N-1))
        R=1-t+t/N
        delta=F(3,5*4**n-2)
        assert F(21,100) < w < F(22,100) and R < w/2
        assert (1-delta)*min(R,w/16) > (1+w)/100+margin
        data.append(dict(N=N,center=str(t),n=n,margin_gt=str(margin)))
    t = F(99,100)
    assert F(21,100) < 1/(459*t**457) < 1/(458*t**458) < F(22,100)
    assert F(1,100)+t/458 < F(13,1000) < F(21,1600)
    return data


def tags():
    # Direct distributions are represented as integer counts with common
    # denominator 2^(T+1); compare to the cut-level oracle on the same rows.
    checks = 0
    for T in [6,9,12,15,17]:
        for p in range(1,min(T,6)+1):
            for d in range(p,T,p):
                a,k = d//p,(T-1-d)//p
                for seed in range(13):
                    def row(j,bit):
                        return ((j*j+seed+bit)%3,(j+seed*seed+2*bit)%3)
                    start = F(seed%3,2)
                    def feed(q,pair):
                        lo,hi = pair
                        return ((1-q)*lo+q*hi)*F(1,2)
                    def H(z):
                        for i in range(2,p+1):
                            z = feed(z,row(i%p,0))
                        return z
                    def f(z):
                        return feed(z,row(1%p,0))
                    def g(z):
                        return feed(z,row(1%p,1))
                    def P(z):
                        return f(H(z))
                    def Q(z):
                        return H(f(z))
                    b = P(1)-P(0)
                    assert b==Q(1)-Q(0)
                    pi = Q(0)/(1-b) if b!=1 else F(0)
                    assert Q(pi)==pi and P(f(pi))==f(pi)
                    A = (1-b**(a+k))*f(pi)+b**(a+k)*g(start)
                    B = (1-b**k)*f(pi)+(b**k-b**(a+k))*g(pi)+b**(a+k)*g(start)
                    if a%2==0 and k:
                        if b < 0:
                            assert abs(A-B)<=F(1,2)
                        for w in (F(1,5),F(21,100),F(1,4),F(1)):
                            L = min(w*A,B)+min(w*(1-A),1-B)
                            assert L >= (min(w,1-b**k+w*b**(a+k)) if b >= 0 else w/2)
                    for j,z in [(0,A),(d,B)]:
                        for i in range((a+k)*p+2,T+1):
                            z=feed(z,row(i%p,0))
                        den,count=2,seed%3
                        for i in range(T):
                            lo,hi = row((i+1)%p,int(i==j))
                            count,den = (den-count)*lo+count*hi, 2*den
                        assert F(count,den)==z
                        checks += 1
    return checks


def grid():
    cases = 0
    for n in [2,6,15,31,225]:
        P = [F(3*4**(n-abs(i)),5*4**n-2) for i in range(-n,n+1)]
        assert sum(P)==1 and P[0]==P[-1]
        m = 1-P[0]
        assert all(a<=4*b and b<=4*a for a,b in zip(P,P[1:]))
        for a,b in product(range(0,17,2),repeat=2):
            w=F(21,100)
            pairs = [(w*F(a,16),F(b,16)),(w*(1-F(a,16)),1-F(b,16))]
            S=0
            for u,v in pairs:
                L=sum(min(u*x,v*y) for x,y in zip(P,P[1:]))
                assert L >= m*min(u,v)/4
                if 4*u<=v or 4*v<=u:
                    assert L >= m*min(u,v)
                S+=min(L,min(u,v))
            assert S>=m*min(sum(min(u,v) for u,v in pairs),w/16)
            cases+=1
    return cases


def power_rotation(n):
    # Complex integer exponentiation independent of direct trajectory code.
    a,b,x,y=1,0,3,4
    while n:
        if n%2:
            a,b=a*x-b*y,a*y+b*x
        x,y=x*x-y*y,2*x*y
        n//=2
    return a,b


def pulse(T,j):
    x=y=0
    scale=1
    for i in range(T):
        scale*=5
        x,y=3*x-4*y+(i==j)*scale,4*x+3*y
    u,v=power_rotation(T-1-j)
    assert (x,y)==(u*5**(j+1),v*5**(j+1))
    return [F(x,T*scale),F(y,T*scale)]


def records():
    cut=F(2)
    horizons=[]
    for i in range(1,394):
        _,y=power_rotation(i)
        curr=F(abs(y),5**i)
        if curr<cut:
            horizons.append(2*i)
            cut=curr
    assert horizons==[2,6,14,20,34,88,122,332,786]
    out=[]
    for T,d,p in [(460,458,1),(786,782,1),(786,784,1),(786,784,2),
                  (2292,2286,1),(2294,2288,1)]:
        # Last two are close-to-threshold synthetic horizons, not records.
        X,Y = pulse(T,0),pulse(T,d)
        delta = [x-y for x,y in zip(X,Y)]
        separated = max(t*t for t in delta)*T**3 >4
        assert all(t*t*T<=1 for t in X+Y) and d%p==0
        n=(isqrt(T)-1)//3
        h=delta[1]-delta[0]
        for i in [-n,-n+1,0,n-1,n]:
            e=i*h-delta[0]/2
            l=i*h+delta[0]/2
            assert e*e*T<=1 and l*l*T<=1
            assert X[0]+e == Y[0]+l
            assert X[1]+e == Y[1]+l+h
        a,k=d//p,(T-1-d)//p
        if not separated:
            cost=(1,1)
        elif a%2 or not k:
            cost=(2,2)
        else:
            cost=(3,2 if 99**(a+k)<=100**a else 3)
        out.append(dict(T=T,d=d,p=p,a=a,k=k,record=T in horizons,separated=separated,
                        widths_seed_fresh=list(cost)))
    assert [v['widths_seed_fresh'] for v in out[:4]]==[[3,2],[3,3],[3,2],[2,2]]
    return dict(records=horizons,fixtures=out)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print(dumps(dict(cutoff=cutoff(),budgets=budgets(),actual_rows=tags(),noise_grids=grid(),
                     physical=records()),indent=2,sort_keys=True))
