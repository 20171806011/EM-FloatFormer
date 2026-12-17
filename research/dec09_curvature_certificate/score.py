"""Exact conditional interval for the three-pilot bounded-curvature model."""
from fractions import Fraction as F
from itertools import product

def tents(d,i): return min(i,2*d-i)
def green(d,k,i):
    return F(min(k,i)*(d-max(k,i)),d) if i<d else F(0)

def allocation(E,items,maximize):
    """(capacity, reward/cost) items; extremum by fractional knapsack."""
    total=0
    for cap,r in sorted(items,key=lambda row:row[1],reverse=maximize):
        take=min(E,cap)
        total+=take*r
        E-=take
    assert E==0
    return total

def conditional(d,k,K,eta,observed):
    assert 0<k<d and K>=0 and eta>=0
    K,eta=F(K),F(eta)
    y0,y1,y2=map(F,observed)
    u=F(k,d)
    q=(1-u)*y0+u*y1-K*k*(d-k)/2
    E0=K*d*d-(y0-2*y1+y2)
    items=[(2*K*tents(d,i),green(d,k,i)/tents(d,i)) for i in range(1,2*d)]
    BP={F(0)}
    for maximize in (True,False):
        a=0
        for cap,_ in sorted(items,key=lambda row:row[1],reverse=maximize):
            a+=cap
            BP.add(a)
    # The piecewise objective's extrema occur at an error-cube corner or
    # where a break plane (fixed E) meets an edge of that cube.
    abc=(-1,2,-1)
    points=set(product((-eta,eta),repeat=3))
    for eb in BP:
        for i in range(3):
            for a,b in product((-eta,eta),repeat=2):
                p=[a,b]; p.insert(i,F(0))
                p[i]=(eb-E0-sum(t*v for t,v in zip(abc,p)))/abc[i]
                if -eta<=p[i]<=eta: points.add(tuple(p))
    lows,highs=[],[]
    for p in points:
        E=E0+sum(t*v for t,v in zip(abc,p))
        if 0<=E<=max(BP):
            pos=q+(1-u)*p[0]+u*p[1]
            lows.append(pos+allocation(E,items,False))
            highs.append(pos+allocation(E,items,True))
    return (min(lows),max(highs)) if lows else None

def curvature(f,i): return f[i-1]-2*f[i]+f[i+1]
def validate_trace(f,K,eta,observed):
    d=(len(f)-1)//2
    assert all(abs(curvature(f,i))<=K for i in range(1,2*d))
    assert all(abs(f[i]-y)<=eta for i,y in zip((0,d,2*d),observed))

def run():
    eta=F(1,8)
    yes=conditional(4,2,1,eta,(0,0,16))
    no=conditional(4,2,1,eta,(0,0,0))
    assert yes==(F(-17,8),F(-7,4)) and no==(F(-17,8),F(17,8))
    good_lo=list(map(lambda z: F(z,16),[-2,-26,-34,-26,-2,38,94,166,254]))
    good_hi=list(map(lambda z: F(z,16),[2,-19,-28,-21,2,41,96,167,254]))
    for f,v in [(good_lo,yes[0]),(good_hi,yes[1])]:
        validate_trace(f,1,eta,(0,0,16)); assert f[2]==v
    bad=[0,F(-3,2),-2,F(-3,2),0,F(1,2),1,F(1,2),0]
    validate_trace(bad,1,eta,(0,0,0))
    validate_trace([0]*9,1,eta,(0,0,0))
    assert bad[2]<-1<0
    count=0
    for d in range(2,9):
        for k in range(1,d):
            for K in [F(1,2),F(1),F(3,2)]:
                for eta in [F(0),F(1,8),F(1,4)]:
                    for r in [F(0),F(1,3),F(1,2),F(1)]:
                        E0=(K*k*(k+1)-2*eta)*r
                        u=F(k,d); q=-K*k*(d-k)/2
                        want=(q-eta,q+(1-u)*E0+(3-2*u)*eta)
                        assert conditional(d,k,K,eta,(0,0,K*d*d-E0))==want
                        count+=1
    print('exact noisy conditional interval vs closed form checks:',count)
    print('identical local pilots, midpoint with saturated third:',*yes)
    print('identical local pilots, midpoint with flat third:',*no)

if __name__=='__main__': run()
