"""Sections 10.7 and 10.9 through 10.11. Conditional BSC mixtures, score identities and scalar margins.
All checks use exact rational arithmetic or rigorous logarithm intervals.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from certify import a,b,c,theta,v as s,I,en,ln2

def margins():
    beta=c*theta*(1-theta)/s;t=F('.0045');p=F('.0135')
    gap=(en(a)-en(theta+t/c)-en(I(p)))*ln2
    lb=2*beta**2*p*(1-p)
    ub=(en(b+t)-en(b))*ln2
    print('entropy margin',gap,'beta',beta)
    print('lower and upper at .0045',lb,ub)
    assert gap.l>0 and lb.l>F('.01210') and ub.u<F('.01203')

def clean(x):
    scale=10**36
    return I(F((x.l*scale).__floor__(),scale),F((x.u*scale).__ceil__(),scale))

def logarithm(x):
    from certify import ln,box
    x=clean(box(x))
    return clean(I(ln(x.l).l,ln(x.u).u))

def exponential(x):
    from certify import box
    x=clean(box(x))
    def pos(t):
        assert 0<=t<=3
        y=term=F(1)
        for j in range(1,71):
            term=term*t/j;y+=term
        err=term*t/71/(1-t/72)
        return I(y,y+err)
    def point(t):return pos(t) if t>=0 else 1/pos(-t)
    return clean(I(point(x.l).l,point(x.u).u))

def contraction():
    from certify import w,d
    L=F('.02433400246');z=F('1.2');u=F('.305')
    rho2=1-w/s
    A=exponential(z)-1-z
    B=(A-z*z/2)/(1-a)
    M=1-a+a*exponential(z)
    assert (M-A*s-B*s*s).l>0
    test=2*B*(M-A*s-B*s*s)-(1/rho2-1)*(A+2*B*s)**2
    assert test.l>F('.09')
    J=(1+u)*logarithm(1+u)-u*logarithm(u)
    C=exponential(J-z/(2*rho2)-1)
    Mr=exponential(logarithm(M)/rho2)
    G0=clean(d-2*(rho2*(C*Mr+u*logarithm(u)-u*J)+z*u*(F(1,2)-a))/z)
    G1=clean(2*C*Mr*A/(z*M))
    assert G0.l>F('.00859') and G1.l>F('.63811')
    assert (G0+G1*L).l>F('.02412')
    print('concavity slack',test,'G0',G0,'G1',G1,'group gap',G0+G1*L)
    x=F('.0158');D=x*(1-x)
    assert (en(a)-en(theta)-en(I(x))).l>0
    Lam=logarithm((1-a)/a)+logarithm((1-b)/b)
    Delta=b*(1-2*a)
    for t,l,u in [('.001','.11054','.11400'),('.0045','.08845','.10399'),
                   ('.010','.05374','.08827'),('.015','.02321','.07397'),
                   ('.020','.01048','.05968'),('.024','.00030','.04824')]:
        t=F(t)
        limits=[I(1),t/G0,(t+G1*(w-L))/(G0+G1*w),t/(G0+G1*D)]
        r=I(min(k.l for k in limits),min(k.u for k in limits))
        low=(1-r)/(2*Lam);high=(1-t/Delta)/(2*Lam)
        assert low.l>F(l) and high.u<F(u)
        print('block constant, target',t,low,high)

def side_record():
    """A sparse symbol at the end point and both possible orientations of an active address."""
    from certify import w
    KL=(1-b)*logarithm((1-b)/a)+b*logarithm(b/(1-a))
    upper=(1-w/s)*logarithm(1/theta)
    assert KL.l>F('1.4265') and upper.u<F('1.2237')
    print('side-record test',KL,upper)
    for x in (F(1,5),F(1,6),F(7,16)):
        for y in (F(1,16),F(3,19)):
            for orientation in (0,1):
                P=lambda j:y+(1-2*y)*(orientation^j)
                Z=lambda j:P(j) if orientation else 1-P(j)
                val=(1-x)*Z(0)*(-y)+x*Z(1)*(1-y)
                assert val==-y*(1-y)*(1-2*x)<0

def replace_checks():
    """Formula (48o) for arbitrary, non-product four-bit priors.
    Test every observation and every ordered pair (known center subset, new site).
    Conditioning on the observation uses all bits including the ones being deleted.
    """
    a=F(1,5);b=F(1,16);theta=(a-b)/(1-2*b)
    n=4;bits=list(product((0,1),repeat=n))
    pis=lambda x:a if x else 1-a
    pt=lambda y:theta if y else 1-theta
    q=lambda x,y:b if x!=y else 1-b
    eta=lambda x,y:q(x,y)*pt(y)/pis(x)
    raw=[F(1+((j+3)*(j+8))%31) for j in range(16)]
    mu={y:v/sum(raw) for y,v in zip(bits,raw)}
    count=0
    for z in bits:
        r={};post={}
        for state in product((0,1,2),repeat=n):
            mask=[i for i,x in enumerate(state) if x!=2]
            unset=[i for i,x in enumerate(state) if x==2]
            active=[y for y in bits if all(y[i]==state[i] for i in mask)]
            base=prod(pt(state[i]) for i in mask)*prod(pis(z[i]) for i in unset)
            r[state]=sum(mu[y]*prod(q(z[i],y[i]) for i in unset) for y in active)/base
            post[state]=sum(mu[y]*prod(q(x,u) for x,u in zip(z,y)) for y in active)
        for state in r:
            for j,x in enumerate(state):
                if x!=2:continue
                for y in (0,1):
                    new=state[:j]+(y,)+state[j+1:]
                    assert r[new]/r[state]==post[new]/post[state]/eta(z[j],y)
                    count+=1
    print('replacement likelihood identities',count)

def checks():
    a=F(1,5);b=F(1,16);theta=(a-b)/(1-2*b)
    n=4;bits=list(product((0,1),repeat=n))
    def pis(x):return a if x else 1-a
    def q(x,y):return b if x!=y else 1-b
    def eta(x):return theta*q(x,1)/pis(x)
    def slope(x):return pis(x)*(1/q(x,0)-1/q(x,1))
    def flip(z,i):return z[:i]+(1-z[i],)+z[i+1:]
    pi={z:prod(pis(x) for x in z) for z in bits}
    p={y:F(1+((j+3)*(j+8))%31) for j,y in enumerate(bits)}
    kernels={(z,y):prod(q(x,w) for x,w in zip(z,y)) for y in bits for z in bits}
    count=0;cases=0
    # 2 means not revealed. All fixed values of any center subcollection.
    for known in product((0,1,2),repeat=n):
        Y=[y for y in bits if all(w==2 or w==v for w,v in zip(known,y))]
        den=sum(p[y] for y in Y);mu={y:p[y]/den for y in Y}
        qz={z:sum(mu[y]*kernels[z,y] for y in Y) for z in bits}
        R={z:qz[z]/pi[z] for z in bits}
        psi={z:min(F(2),max(F(1,3),R[z])) for z in bits}
        lhs=rhs=F(0)
        for z in bits:
            post={y:mu[y]*kernels[z,y]/qz[z] for y in Y}
            for i in range(n):
                zp=flip(z,i);pflip=pis(1-z[i])
                d=(R[z]-R[zp])*pflip
                yy=sum(post[y]*y[i] for y in Y)
                assert d/R[z]==slope(z[i])*(yy-eta(z[i]))
                assert d/R[z]==sum(post[y]*(1-pis(z[i])/q(z[i],y[i])) for y in Y)
                lhs+=pi[z]*psi[z]*d
                rhs+=pi[z]*(psi[z]-psi[zp])*d/2
                count+=1
        assert lhs==rhs and lhs>=0
        cases+=1
    print('conditioning patterns',cases,'score checks',count,'Dirichlet forms exact')

if __name__=='__main__':
    margins();checks();contraction();replace_checks();side_record()
    print('PASS')
