"""Checks of local constructions and the path-score identity, Python stdlib.

The tilted-curve samples use high-precision Decimal arithmetic only as an
illustration. Their optimality interval is not inferred from sample values.
All tests below the Decimal section use exact rational arithmetic.
"""
from decimal import Decimal as D,localcontext
from fractions import Fraction as F
from itertools import product
from certify import a,b,d,sqrti,ln,w,v

def tilt():
    # Interval bounds for the leading coefficient printed in the paper.
    L=ln((1-a.u)/a.u)+ln((1-b.u)/b.u)
    H=ln((1-a.l)/a.l)+ln((1-b.l)/b.l)
    assert (2*sqrti(2*v*w*L)).l>F('.5344713916022')
    assert (2*sqrti(2*v*w*H)).u<F('.5344713916024')
    with localcontext() as ctx:
        ctx.prec=65
        def h(x):return -x*x.ln()-(1-x)*(1-x).ln()
        def bisect(fun,low,high):
            assert fun(low)<=0<=fun(high)
            for _ in range(195):
                m=(low+high)/2
                if fun(m)<0:low=m
                else:high=m
            return (low+high)/2
        l2=D(2).ln()
        d0=bisect(lambda y:h(y)-l2/2,D('.08'),D('.15'))
        b0=bisect(lambda y:h(y)+h(y+d0)-l2,D('.03'),D('.08'))
        a0=d0+b0
        copy=2*b0*(1-a0)
        theta=d0/(1-2*b0)
        assert abs(2*theta*b0+(1-2*theta)*2*b0*(1-b0)-copy)<D('1e-54')
        print('eps     u     v     active     Dcopy     (Dcopy0-Dcopy)/sqrt(eps)')
        for power in (3,5,7,9,11):
            eps=D(10)**(-power)
            P,Q=a0+eps,b0+eps
            def error(t):return l2-h(P)-(1-P)*h(Q-P*t)-P*h(Q+(1-P)*t)
            t=bisect(error,D('0'),D('.15'))
            u=Q-P*t;vv=Q+(1-P)*t;r0=u/(1-vv+u);r1=u/(u+vv)
            lam=(P-r0)/(r1-r0)
            assert 0<u<vv<D('.5') and 0<r0<P<r1 and 0<lam<1
            assert abs(error(t))<D('1e-53')
            total=[D(0)]*3
            for r,z,pi in [(r0,vv,1-lam),(r1,1-vv,lam)]:
                law=[(1-r)*(1-u),(1-r)*u,r*(1-z),r*z]
                assert abs(law[1]-law[2])<D('1e-54')
                total[0]+=pi*(law[2]+law[3])
                total[1]+=pi*(min(law[:2])+min(law[2:]))
                total[2]+=pi*(law[1]+law[2])
            for x,y in zip(total,[P,Q,2*(1-P)*u]):assert abs(x-y)<D('1e-54')
            print(eps,*[f'{z:.14f}' for z in (u,vv,lam,total[-1],(copy-total[-1])/eps.sqrt())])

def exact():
    # Nearby rational model to check identities independent of root rounding.
    a=F(7,40);b=F(1,16);w=b*(1-b);s=a*(1-a);c=1-2*b;theta=(a-b)/c
    # In the activation copy model, the opposite center J is nonzero
    # precisely on an active pair with target value 1.
    x=[(a-theta)/(1-theta),F(1)]
    assert (1-theta)*x[0]+theta*x[1]==a
    p1=(1-theta)*x[0]*b+theta*x[1]*(1-b)
    p0=a-p1
    assert p0/(1-a)==b and b<=p1/a<=1-b
    assert 2*p1-a==a-2*b*(1-a)
    # Path score in a three-answer adaptive tree with cross-branch reuse.
    states=list(product((0,1),repeat=4))
    def mass(v,p):
        prod=F(1)
        for z,t in zip(v,p):prod*=t if z else 1-t
        return prod
    def path(v):
        return (0,1,2 if v[1] else 3) if v[0]==0 else (0,3,1 if v[3] else 2)
    def value(v):
        x,y,z=(v[i] for i in path(v))
        return (x^z) if y else x|z
    def diff(v,l):
        frame=path(v);j=frame[l]
        ans=0
        for h in states:
            if any(h[i]!=v[i] for i in frame[:l]):continue
            other=[h[i] for i in range(4) if i not in frame[:l+1]]
            ans+=(2*h[j]-1)*value(h)*mass(other,[a]*len(other))
        return ans
    mu={h:mass(h,[a]*4) for h in states}
    q=sum(mu[h]*value(h) for h in states)
    co={h:[diff(h,j) for j in range(3)] for h in states}
    assert all(value(h)-q==sum(x*(h[i]-a) for x,i in zip(co[h],path(h))) for h in states)
    for cutoff in (F(1,4),F(1),F(3)):
        def trim(v):
            used=0
            for r in co[v]:
                if used+r*r>cutoff:return
                used+=r*r
                yield r
        H={h:list(trim(h)) for h in states}
        norm=sum(mu[h]*sum(z*z for z in H[h]) for h in states)
        if cutoff==3:assert norm*s==q*(1-q)
        sf=ss=0
        for y in states:
            p=[b+c*j for j in y]
            sy=0
            for h in states:
                prob=mass(y,[theta]*4)*mass(h,p)
                score=sum(x*(h[i]-p[i]) for x,i in zip(H[h],path(h)))
                sy+=prob*score
                sf+=prob*value(h)*score
                ss+=prob*score**2
            assert sy==0
        assert sf==ss==w*norm
        print('truncation',cutoff,'path identity',sf)
    print('one-bit extremizer and predictable stopped score: PASS')

if __name__=='__main__':tilt();exact();print('PASS')
