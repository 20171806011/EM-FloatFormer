"""Exact rational fixture plus independent Decimal diagnostics for integrals."""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal as D, getcontext
def logs(x,k=30):
    assert x>0
    z=(x-1)/(x+1)
    val=sum(2*z**(2*j+1)/(2*j+1) for j in range(k))
    err=2*abs(z)**(2*k+1)/((2*k+1)*(1-z*z))
    return val-err,val+err
def entropy(p):
    a,b=logs(p);c,d=logs(1-p)
    return -p*b-(1-p)*d,-p*a-(1-p)*c
def bounds(n=256):
    a,b,c=F(1,8),F(1,4),F(3,8)
    assert F(7,3)<1+1+F(1,2)  # reverse speed threshold ln(7/3)<1
    loA,hiA=entropy(a);loB,hiB=entropy(b);loC,hiC=entropy(c)
    loS,hiS=2*loB-hiA-hiC,2*hiB-loA-loC
    assert 0<loS<=hiS<F(87,1000)
    # f(p)=1/sqrt(p(1−p)) decreases on this interval. Directed sqrt at all endpoints.
    big=10**12
    hp=(b-a)/n
    lows=[]; highs=[]
    for i in range(n+1):
        p=a+i*hp; z=1/(p*(1-p))
        nd=isqrt((z.numerator*big*big)//z.denominator)
        lows.append(F(nd,big))
        highs.append(F(nd+1,big))
    Llo,Lhi=hp*sum(lows[1:]),hp*sum(highs[:-1])
    assert F(101,1000)<Llo**2<=Lhi**2
    # Print only positive outward-rounded integer enclosures.
    def outward(lo,hi):
        Q=10**6
        return (lo*Q).__floor__(), (hi*Q).__ceil__()
    print('state transfer 1/8 → 1/4, time 1, trial Sigma in millionths',outward(loS,hiS))
    print('same distance-squared Fisher approximation in millionths',outward(Llo**2,Lhi**2))

def integrate(f,a,b,n=512):
    h=(b-a)/n
    return (f(a)+f(b)+sum((4 if j%2 else 2)*f(a+h*j) for j in range(1,n)))*h/3
def vstar(p,k,u=D(1)):
    return min((k*(1-2*p)+(k*k+4*k*p*(1-p)).sqrt())/(2*(1+k)),u-p)
def logit(p):
    return (p/(1-p)).ln()
def accum(a,b,k,u=D(1)):
    t=integrate(lambda p:1/vstar(p,k,u),a,b)
    S=integrate(lambda p:logit(p+vstar(p,k,u))-logit(p),a,b)
    return t,S
def smoke():
    getcontext().prec=42
    a,b=D(1)/8,D(1)/4
    aa,bb=1-b,1-a
    for x,y in ((a,b),(aa,bb)):
        L=integrate(lambda p:1/(p*(1-p)).sqrt(),x,y)
        C=(y*(1-y)/(x*(1-x))).ln()*L*L/2
        Ts=[]
        for k in map(D,('0.000001','0.0000001','0.00000001')):
            T,S=accum(x,y,k)
            diff=(L*L/T-S)*T*T
            assert abs(diff-C)<D('.006')
            if Ts: assert T>Ts[-1]
            Ts.append(T)
        print('slow coefficient (decimal diagnostic)', 'forward' if x==a else 'reverse', round(C,10), round(diff,10))
    u=D('.4')
    kcut=(u-a)**2/(u*(1-u))
    W=512
    def clipped_count(k):
        return sum(vstar(a+(b-a)*i/W,k,u)==u-(a+(b-a)*i/W) for i in range(W+1))
    counts=[clipped_count(k) for k in [kcut/64,kcut/2,kcut*2]]
    assert counts[0]==0 and 0<counts[1]<W+1 and counts[2]==W+1
    T,S=accum(a,b,2*kcut,u)
    tmin=((u-a)/(u-b)).ln()
    assert abs(T-tmin)<D('1e-12') and S>0
    print('finite actuator clipped grid counts',counts)
    print('finite actuator minimum time and positive cost (decimal)',round(T,8),round(S,8))
if __name__=='__main__':
    bounds()
    smoke()
