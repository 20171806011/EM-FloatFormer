"""Scalar comparisons of the all-depth proof and one-read slack interval. No enumeration
of Boolean functions, no numerical optimization or floating point decisions.
Run with 'python3 -B repro/exact.py' from the root of this bundle.
"""
from certify import a,b,c,theta as y,v as s,w,F,I,sqrti

def one_read_interval():
    from certify import en
    e=F(1,100000);s=F(62,10000)
    p=a+e; u_hi=b+e-s*a; v_hi=b+e+s*(1-a)
    # The map (p,u,v) -> h(p)+(1-p)h(u)+p h(v) is increasing on this box.
    assert p.u<F('.17242') and a.l>F('.1724')
    assert (en(p)+(1-p)*en(u_hi)+p*en(v_hi)).u<1
    u_lo=b-s*p
    r=(v_hi*(1-u_lo))/(u_lo*(1-v_hi))
    z=F('1.054')
    assert 0<u_lo.l and v_hi.u<F('0.5') and r.u<z*z
    umax=F('.06239')
    assert (b+e).u<umax
    assert umax/(1-v_hi.u+u_lo.l)<a.l
    assert u_lo.l/(umax+v_hi.u)>p.u
    P=F('.17242');R=F('.17240')
    T0=P*z**3+(1-P)*(1-umax+umax*z*z)**3
    T2=(1-R)**2+(2*R-R*R)/z**3
    assert T0*T2<F('.999')
    assert 2*P-P*P<F(1,2)
    print('one-read interval (0, 1/100000], T0*T2 upper',T0*T2)

def coefficients():
    from certify import ln,en
    def slope(p):return I(ln((1-p.u)/p.u).l,ln((1-p.l)/p.l).u)
    L=slope(a)+slope(b)
    C1=2*sqrti(2*s*w*L)
    C2=2*(1-a-b)-2*(1-2*a)*c*L/3
    assert F('.53447139160230')<C1.l<C1.u<F('.53447139160234')
    assert F('-.10533626418624')<C2.l<C2.u<F('-.10533626418618')
    print('one-read sqrt gain',C1,'linear term',C2)
    e=F(1,100000); P=a+e; Q=b+e
    def eq(t):return en(P)+(1-P)*en(Q-P*t)+P*en(Q+(1-P)*t)-1
    # Only a short interval is necessary. Each comparison is rigorous.
    lo,hi=F(0),F('0.0062')
    for _ in range(34):
        t=(lo+hi)/2
        y=eq(t)
        if y.l>0:lo=t
        elif y.u<0:hi=t
        else:break
    assert eq(lo).l>0 and eq(hi).u<0
    D=2*(1-P)*(Q-P*I(lo,hi))
    assert F('.101558223070')<D.l<D.u<F('.101558223072')
    print('one-read at eps=1e-5',D)
    R=1-w/s
    J=((1-b/a)**2-R**2)/(R-R**2)
    from certify import theta
    assert J.l>F('.244') and (2*theta-theta**2-a).l>F('.063')
    print('switch concentration',J)

def check():
    R=1-w/s;rho=sqrti(R);o=a/(1-a);v=y*(1-y)
    h=(1-b)/2;u=(1-b)*(y-a/2);l=h-y
    assert min(u.l,l.l,c.l)>0
    K=v*R
    q=F(14,100);t=q*(1-q)
    # The quadratic below is positive on [0,.14]: its derivative is
    # negative at both endpoints, and its value at .14 is positive.
    def diff(q):return (u+l*q)**2-K*q*(1-q-(1-R)*(a-q)/o)
    def slope(q):return 2*l*(u+l*q)-K*(1-2*q-(1-R)*(a-2*q)/o)
    assert max(slope(0).u,slope(q).u)<0 and diff(q).l>0
    print('small q: cost margin at right endpoint',diff(q))
    print('quadratic derivative at endpoints',slope(0),slope(q))
    # Monotonicity of T follows from (l+2u) q - u > 0.
    assert ((l+2*u)*q-u).l>0
    T=(u+l*q)/sqrti(K*t)
    L=(T*T-R)/(1-R)
    T0=F('.962');L0=F('.82');m=F('.78')
    assert T.l>T0 and L.l>L0
    print('at q=.14 normalized correlation threshold',T,'first-level fraction',L)
    # A positive large linear coefficient is required by moments of S.
    D=u*u/K;E=2*u*l/K-R;F2=l*l/K+2*R-1
    assert (4*D-E).l>0 and (F2+2*E).l>0
    assert (-3*D+(4*D-E)*q+(F2+2*E)*q*q).l>0
    left=(L*(1-q)-q)/sqrti(I(t))
    kappa=(1-2*a)/sqrti(s)
    assert (kappa**2).l>2
    assert ((kappa*m)**2-L0*(2+(kappa**2-2)*m*m)).u<0
    # q*a/sqrt(s*W) <= a^2/sqrt(s*L0*.14*.86) for q in [.14,a].
    assert (a*a/sqrti(s*L0*t)).u<m
    right=sqrti(I(L0))*kappa*m+sqrti(I((1-L0)*(2-2*m*m)))
    assert left.l>F('1.63') and right.u<F('1.61')
    print('moment contradiction lower',left,'upper',right)
    # A common influential coordinate.
    x=m*sqrti(I(L0))
    z=x*T0-sqrti((1-x*x)*(1-T0*T0))
    miss_v=1-q-x*sqrti(s*t)/a
    miss_y=(1-y)*(1-z)
    assert miss_v.u<F('.33') and miss_y.u<F('.46')
    print('miss fractions upper',miss_v,miss_y)
    p1=y*(1-b)/a;p0=y*b/(1-a)
    assert p1.l>h.u and p0.u<h.l
    z2=F('.33')*F('.46')
    C1=(1-b)*sqrti(y/a)*(rho+(1-rho)*sqrti(I(z2)))
    C0=(1-b)*sqrti((1-y)/(1-a))*(rho+(1-rho)*sqrti(z2*a*y/((1-a)*(1-y))))
    lhs=C1*C1/(p1-h)+C0*C0/(h-p0)
    assert lhs.u<F('3.45') and (4*c).l>F('3.50')
    print('cross constant',lhs,'strict upper threshold',4*c)
    assert (a-2*b*(1-a)-a*a).l>0
    print('all positive depths, gap',b*(1-2*a),'local error',2*b*(1-a))
    one_read_interval()
    coefficients()
    print('PASS')
if __name__=='__main__':check()
