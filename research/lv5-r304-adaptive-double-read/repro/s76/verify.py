"""R304 Supplement 76. Arithmetic checks for the functional digraph bound."""
from fractions import Fraction as Q
from math import comb
if not __debug__:
    raise RuntimeError("enable assertions")

S=10**11
ql,qh=Q(".452635694306432"),Q(".452635694308432")
rl,rh=Q(".283617917258245"),Q(".283617917258445")
cl,ch=Q("1.1303531785"),Q("1.1303531790")
C,R=Q(".998552"),Q("1.001432")
L=(1+qh*rh)/cl
T=110

def ceil(x):
    return -(-x.numerator//x.denominator)
def up(x):
    return ceil(x*S)
def box(lo,hi):
    assert 0<lo<=hi<1
    return (up(1-lo),up(hi))
q,r=up(qh),up(rh)
t0=ql*(ql+rl**2)/ch**2
t1=qh*(qh+rh**2)/cl**2
v0=ql*rl/(1+ql*rl)
v1=qh*rh/(1+qh*rh)
P,V=box(t0,t1),box(v0,v1)
delta=up((1-rl**2)*(t1-v0))

def check():
    assert cl**2<1+ql**2+2*ql*rl**2<1+qh**2+2*qh*rh**2<ch**2
    assert v1<t0 and L<1 and rh<ql and qh<1
    assert C*R<Q(".999982") and R>1
    assert (1+qh*L**(2*T))/cl<C*R**T
    assert T%2==0 and (1+qh)*L**(T//2)/cl<C*R**T
    print("upper masses P,V,det on scale",S,P,V,delta)
    print("tail",T,float((1+qh*L**(2*T))/cl),float((1+qh)*L**(T//2)/cl),
          float(C*R**T))
    print("product",float(C*R))

def binom(n,p):
    return [up(Q(comb(n,i)*p[1]**i*p[0]**(n-i),S**n)) for i in range(n+1)]

# x,y are integer upper bounds on the two weights, in units of S^(-1).
# Mass on a cycle grows at most like e+d^2/(2e^3).
# This function is increasing in e for d/e^2 <= delta/S < 0.07.
def local(x,y):
    assert x>0 and y>0
    e=max(x,y)+(min(x,y)*r+S-1)//S
    d=x*y*delta
    den=2*e**3*S**2
    cyc=e+(d*d+den-1)//den
    # Allow both orientations of the observed bit in a loop.
    # For equal distributions its contribution is at most e.
    a,b=P[0]*x,V[0]*y
    f,g=P[1]*x,V[1]*y
    pos=(max(a,b)+max(f,g))*S+(min(a,b)+min(f,g))*r
    a,b=V[0]*x,P[0]*y
    f,g=V[1]*x,P[1]*y
    neg=(max(a,b)+max(f,g))*S+(min(a,b)+min(f,g))*r
    return max(cyc,(max(pos,neg)+S*S-1)//(S*S))

def verify():
    check()
    assert 0<delta*100<7*S
    ps=[binom(n,P) for n in range(T)]
    vs=[binom(n,V) for n in range(T)]
    powers=[up(L**n) for n in range(2*T)]
    worst=(0,None)
    peak=(0,None)
    total=0
    jobs=0
    # a pins distributed as (P,V) and b pins distributed as (V,P).
    for n in range(T):
        budget=C*R**n*cl*S
        for a in range(n+1):
            b=n-a
            for j in sorted({0,abs(a-b)}):
                l=powers[b+j]
                m=powers[a+abs(a-b)-j]*q
                val=0
                for pi,vi in zip(ps[a],vs[a]):
                    f,g=l*pi,m*vi
                    for pj,vj in zip(ps[b],vs[b]):
                        x=(f*vj+S**2-1)//S**2
                        y=(g*pj+S**3-1)//S**3
                        val+=local(x,y)
                assert val<budget,(a,b,j,val,float(budget))
                jobs+=1
                total+=(a+1)*(b+1)
                where=(a,b,j)
                worst=max(worst,(val/budget,where))
                if n:
                    # Display value only. The comparison above uses exact integers.
                    peak=max(peak,(float(val/(cl*C*S))**(1/n)*float(C),where))
                else:
                    print("zero pins",float(val/(cl*S)))
    print("checks",jobs,"terms",total)
    print("max fraction of budget",float(worst[0]),worst[1])
    print("diagnostic per pin",peak)
    print("PASS all group sizes")

if __name__=="__main__":
    verify()
