from fractions import Fraction as F
from random import Random
g=Random(20261210)
n=0
for L in range(1, 13):
    for _ in range(64):
        u=[F(g.randrange(1,81),g.randrange(1,18)) for i in range(L)]
        D=sum(u)
        t=D/L
        m=[F(g.randrange(1,45),2) for i in range(L)]
        avg=sum(m)/L
        a=F(g.randrange(1,25),g.randrange(1,25))
        ga=F(g.randrange(0,25),g.randrange(1,24))
        q=F(g.randrange(1,27),27)
        w=sum(a/z for z in u)
        r=sum(ga*b*z for b,z in zip(m,u))
        e=w+r
        c=F(g.randrange(0,30),17)
        eta=ga*D**2/a
        assert e == a/D*sum(1/(z/D)+eta*b*(z/D) for z,b in zip(u,m))
        assert w/q+q*r+c <= (e+c)/q
        assert w>=a*L**2/D
        uni=a*L**2/D+D*ga*avg
        assert e-uni == sum(a*(z-t)**2/(t*t*z)+ga*(b-avg)*(z-t) for z,b in zip(u,m))
        assert e>=uni-D**3*max(abs(ga*(b-avg)) for b in m)**2/(4*a*L**2)
        n+=1
print(f"{n} deterministic rational cases: normalization, reciprocal factor, uniform clock correction")
