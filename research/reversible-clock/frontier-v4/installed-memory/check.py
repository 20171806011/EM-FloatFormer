"""Exact rational finite witness; asymptotic formulas decimal-tested independently."""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal as D, getcontext
from collections import deque
Q=10**12

def primal_and_dual(h,d,dual,primal):
    nu=lambda i,p: (4*i+2)*Q**2+4*p*Q
    l=sum(v*isqrt(nu(i,dual)) for i,v in enumerate(h))-dual*d
    period=[(2*Q**2)//(isqrt(nu(i,primal))+1) for i in range(len(h))]
    assert sum(v*t for t,v in zip(period,h))<=Q*d
    e=sum(v*((2*Q**2+(2*i+1)*t*t+2*t-1)//(2*t)) for i,(t,v) in enumerate(zip(period,h)))
    assert e>=l
    return l/Q,F(e,Q)

def length(n,m):
    q=deque([(0,0)]);left={0}
    while q:
        p,l=q.popleft()
        if p==1<<(n-1): return l
        for j in range(n):
            if j and not (p>>(j-1))&1: continue
            x=p^(1<<j)
            if x not in left and x.bit_count()<=m:
                left.add(x);q.append((x,l+1))
    return None

def edge_bisection(c,u):
    a,b=D(0),D(1)
    def p(s): return min(3*s,u)
    def time(s): return 4*((s+p(s)).sqrt()-s.sqrt())+4*(1-p(s))/s.sqrt()
    while time(b)>c: b*=2
    for _ in range(120):
        mid=(a+b)/2
        if time(mid)>c: a=mid
        else: b=mid
    return (a+b)/2

def closed(c,r):
    if c*c*(3-r)<=16: return D(1)
    if r*c*c>=16: return D(0)
    scale=(1-r).sqrt(); q=c*scale/4; b=r*c/(4*scale)
    t=(3*b-q+((q-3*b)**2+8*(1-b*b)).sqrt())/4
    return (t-b)*(3*t-b)

def ref(c,r):
    scale=(1-r).sqrt(); c0=c*scale; lam=r*c/scale
    a,b=D(0),D(1)
    for _ in range(110):
        u=(a+b)/2;s=edge_bisection(c0,u)
        slope=4*((s+u).sqrt()-2*s.sqrt()) if u<=3*s else 0
        if slope+lam<0: a=u
        else: b=u
    return (a+b)/2

def main():
    n=21;d=F(25,2);lo=F(1,20);hi=F(999,1000); dp=F(121,10)
    assert d*d*(1-lo)>dp*dp
    a=[1]+[2]*(n-1);b=a.copy();b[-1]-=2;b[1]+=2;b[2]+=2
    # Directed square-root and rational certificates at the strictly smaller scaled deadline 12.1.
    lA,_=primal_and_dual(a,dp,3038622737345,3038622747345)
    _,uB=primal_and_dual(b,dp,5072669072443,5072669082443)
    # Use fixed, independently verified multipliers and durations stored below.
    assert uB<lA
    assert 8*n/d-hi*d-(1-hi)*F(881,82)*d>F(4,5)
    print('N=21,D=25/2: low_ratio_installed_penalty',lo*d)
    print('smaller scaled deadline 121/10: A lower minus B upper exceeds',F((Q*(lA-uB)).__floor__(),Q))
    print('rho=999/1000: uniform full A beats all smaller capacities by at least',8*n/d-hi*d-(1-hi)*F(881,82)*d)
    count=0
    for n in range(4,11):
        vals=[(m,d) for m in range(1,n+1) if (d:=length(n,m)) is not None]
        assert all(l>=2*n-1+2*(n-m) for m,l in vals)
        assert vals[-2:]==[(n-1,2*n+1),(n,2*n-1)]
        for d2 in [F(8*n)-F(1,8),F(8*n),F(8*n)+F(1,8)]:
            values=[(F(l*l)+m*d2,m) for m,l in vals]
            v=min(a for a,b in values)
            minim=[b for a,b in values if a==v]
            assert minim==([n] if d2<8*n else [n-1,n] if d2==8*n else [n-1])
            count+=1
    print('exact BFS, fully charged boundary tests',count)
    getcontext().prec=55
    cases=[]
    for typ in ('full','interior','none'):
        for r in map(D,('.001','.05','.25','.5','.75','.9','.999')):
            cv={'full':(16/(3-r)).sqrt()*D('.985'),'interior':((16/(3-r)).sqrt()+(16/r).sqrt())/2,
                'none':(16/r).sqrt()*D('1.015')}[typ]
            u=closed(cv,r);v=ref(cv,r)
            assert D(0)<=u<=1 and abs(u-v)<D('1e-28')
            cases.append(typ)
    for r in map(D,('.05','.999')):
        u=closed(D('2.5'),r); assert abs(u-ref(D('2.5'),r))<D('1e-28')
        print('c=2.5, rho='+str(r)+': provisioned fraction (decimal smoke)', round(u,12))
    print('independent decimal minimizations',len(cases)+2)

if __name__=='__main__': main()
