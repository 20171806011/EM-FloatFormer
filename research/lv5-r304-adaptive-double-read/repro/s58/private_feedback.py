"""Feedback estimate for private two-read guards. Python 3.10+."""
from fractions import Fraction as F
from itertools import product
if not __debug__:raise RuntimeError('assertions required')
q0,q=map(F,('.452635694306432','.452635694308432'))
r0,r=map(F,('.283617917258245','.283617917258445'))
c,c1=map(F,('1.1303531785','1.1303531790'))
assert c*c<1+q0*q0+2*q0*r0*r0<1+q*q+2*q*r*r<c1*c1
L=(1+q*r)/c
M=(q+r)/c
assert 0<M<L<1
def W(x,y):return q**x*r**(x^y)/c
def w(x,y):return q0**x*r0**(x^y)/c1
z=F('.01121')
p=F('.010837')
assert p*(1+z)**3<z and 3*z<1
g=3*z*z/(2*(1-3*z))
assert 0<g<1
for mode in [0,1]:
    if mode==0:
        eta=F(0)
        m=[F('.809735'),F('.183645')]
        low=[F('.7812882'),F('.0366212')]
        high=[low[0],F('.0473838')]
        target=F('.99358')
    else:
        eta=F('.042408')
        m=[F('.775336'),F('.178838')]
        low=[F('.748098'),F('.032361')]
        high=[low[0],F('.043124')]
        target=F('.99710')
    small=1
    for b,x,k,u in product(range(2),range(2),range(mode+1),range(2)):
        if k*u:continue
        h=(1-x)*k+u
        lhs=W(b,x)*max(sum(W(x,b*(1-t))*W(t,a)for t in (0,1))
                       for a in range(h,2) if x==1 or a==h)
        mass=(high if u else low)[b]
        rhs=eta*w(x,0)*w(b,k)+(m[b]-mass if x else mass)
        assert rhs>lhs,(b,x,k,u,float(lhs),float(rhs))
        small=min(small,rhs-lhs)
    print(mode,"minimum gap x 10^12",small*10**12//1)
    for b in [0,1]:
        plus=1-low[b]/m[b]
        minus=1-high[b]/m[b]
        assert 0<minus<=plus<1
        val=max((1-minus)*L+plus*M,(1-minus)*M+plus*L)
        print("attachment upper",b,float(val))
        assert val<1
    Z=eta*F('1.0075')+sum(m)
    assert (sum(high)-sum(low))/Z < p
    print("factor",float(Z/(1-g)))
    assert Z/(1-g)<target
    z2=F('.01445')
    assert p*(1+z2)**20<z2 and 20*z2<1
    assert Z/(1-20*z2*z2/(2*(1-20*z2)))<F(".99984")
    assert Z/(1-33*p*p/(2*(1-33*p)))<F(".99992")
print("PASS")
