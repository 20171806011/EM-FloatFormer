"""Exact synthetic replay: ordered Jones held panel and normalized-ray sharpness."""
from fractions import Fraction as F
from dataclasses import dataclass
from itertools import product
from math import isqrt


def cplus(a,b):
    return (a[0]+b[0],a[1]+b[1])


def cminus(a,b):
    return (a[0]-b[0],a[1]-b[1])


def cmul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def conj(a):
    return a[0],-a[1]


def norm(a):
    return a[0]*a[0]+a[1]*a[1]


def normvec(a):
    return norm(a[0])+norm(a[1])


def projdet(a,b):
    return cminus(cmul(a[0],b[1]),cmul(a[1],b[0]))


def realpower(u,x):
    a,b = u
    return norm(cplus(cmul((a,0),x[0]),cmul((b,0),x[1])))


def retard(x):
    return x[0],cmul((0,1),x[1])


def rotate(x):
    return cmul((-1,0),x[1]), x[0]


def cpow(x):
    # analyzer q=(1,i)/sqrt 2; q* y = (y1-i y2)/sqrt 2
    return norm(cplus(x[0],cmul((0,-1),x[1])))/(2*normvec(x))


def check_crossed():
    raw = list(product(range(-4,5),repeat=2))
    real = [u for u in raw if u!=(0,0)]
    reports=0
    for u in real:
        x=tuple((F(a),F(0)) for a in u)
        DR=retard(rotate(x))
        RD=rotate(retard(x))
        assert DR==tuple(cmul((0,1),conj(t)) for t in RD)
        assert normvec(DR)==normvec(RD)==normvec(x)
        for q in real:
            assert realpower(q,DR)==realpower(q,RD)
            reports+=1
        assert cpow(DR)+cpow(RD)==1
        assert abs(cpow(DR)-cpow(RD))==abs(F(2*u[0]*u[1],u[0]**2+u[1]**2))
    u=((F(1),0),(F(1),0))
    assert cpow(retard(rotate(u)))==0 and cpow(rotate(retard(u)))==1
    for z in product(raw,repeat=2):
        assert normvec(retard(rotate(z)))==normvec(rotate(retard(z)))==normvec(z)
    # Passive proof uses unitary D/R; three accessible crossed cells commute
    # because one module is I even on complex pilots.
    checks=0
    for dev, env in product((0,1),repeat=2):
        if dev and env:
            continue
        d=retard if dev else lambda x:x
        r=rotate if env else lambda x:x
        for z in product(raw,repeat=2):
            assert d(r(z))==r(d(z))
            checks+=1
    print(f'PASS {reports} matched absolute linear powers, {checks} complex accessible-cell controls')
    print('PASS quarter-wave/rotation holdout: typed circular power 0 versus 1 at equal total power')


@dataclass(frozen=True)
class Q:
    """Real field represented as a+b sqrt(d), reduced for rational sqrt."""
    a: F
    b: F
    d: F

    def __init__(self,a,b,d):
        a,b,d=F(a), F(b),F(d)
        m,n=isqrt(d.numerator),isqrt(d.denominator)
        if m*m==d.numerator and n*n==d.denominator:
            a,b=a+b*F(m,n),F(0)
        object.__setattr__(self,'a',a)
        object.__setattr__(self,'b',b)
        object.__setattr__(self,'d',d)

    def c(self,x):
        if isinstance(x,Q):
            assert x.d==self.d
            return x
        return Q(x,0,self.d)

    def __add__(self,x):
        x=self.c(x)
        return Q(self.a+x.a,self.b+x.b,self.d)

    __radd__=__add__

    def __sub__(self,x):
        x=self.c(x)
        return Q(self.a-x.a,self.b-x.b,self.d)

    def __rsub__(self,x):
        return self.c(x)-self

    def __mul__(self,x):
        x=self.c(x)
        return Q(self.a*x.a+self.b*x.b*self.d,
                 self.a*x.b+self.b*x.a,self.d)

    __rmul__=__mul__

    def __neg__(self):
        return Q(-self.a,-self.b,self.d)

    def nonzero(self):
        return bool(self.a or self.b)


def nonzero(u):
    return any(z.nonzero() for z in u)


def check_four_rays():
    samples=tuple(sorted({F(a,b) for a in range(-5,6) if a for b in range(1,5)}))
    analyzers=[(a,b) for a,b in product(range(-2,3),repeat=2) if a or b]
    n=obs=0
    for r,s in product(samples,repeat=2):
        if r==s:
            continue
        k=F(1,2) if r*s<0 else -F(2)
        a=-k*(r+s)/(1+k)
        c=-k*r*s
        delta=a*a+c
        assert delta>0 and k not in (0,1,-1)
        rr=Q(0,1,delta)
        z=Q(0,0,delta)

        def field(x,y):
            return (((a+rr)*x+y,z),(z,(a-rr)*x+y))

        assert nonzero(projdet(field(1,0),field(0,1)))
        tests=[(1,0),(0,1),(1,r),(1,s)]
        for i,(x,y) in enumerate(tests):
            v,w=field(x,y),field(x,k*y)
            vconj=tuple(conj(u) for u in v)
            assert not nonzero(projdet(v if i<=1 else vconj,w))
            for u in analyzers:
                assert realpower(u,v)*normvec(w)==realpower(u,w)*normvec(v)
                obs+=1
        # A fifth ray not in the selected four catches the mixed fit.
        f=next(p for p in samples if p not in (r,s))
        v,w=field(1,f),field(1,k*f)
        assert nonzero(projdet(v,w)) and nonzero(projdet(tuple(conj(u) for u in v),w))
        assert any(realpower(u,v)*normvec(w)!=realpower(u,w)*normvec(v)
                   for u in ((1,0),(1,1)))
        n+=1
    print(f'PASS {n} arbitrary canonical four-ray panels, {obs} normalized analyzer matches; a fifth detects the hidden fit')


if __name__=='__main__':
    check_crossed()
    check_four_rays()
