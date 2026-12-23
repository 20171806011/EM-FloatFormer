"""R304 Supplement 75. Run with assertions. Only rational comparisons."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
if not __debug__:
    raise RuntimeError("enable assertions")

ql,qh=Q(".452635694306432"),Q(".452635694308432")
rl,rh=Q(".283617917258245"),Q(".283617917258445")
cl,ch=Q("1.1303531785"),Q("1.1303531790")
p,u=Q(5,3),Q(5,2)
S=Q("1.00139")
C=Q(".998422")
bound=Q(".99998")
grid=10**14

def rootlo(x,n):
    assert x>=0
    m=(x.numerator*grid**n)//x.denominator
    if n==2:
        ans=isqrt(m)
    else:
        a,b=0,1
        while b**n<=m:b*=2
        while b>a+1:
            mid=(a+b)//2
            if mid**n<=m:a=mid
            else:b=mid
        ans=a
    assert ans**n<=m<(ans+1)**n
    return Q(ans,grid)

def lo(x,e):
    a=Q(e)
    assert x>0
    return rootlo(x**a.numerator,a.denominator)
def up(x,e):
    return lo(x,e)+Q(1,grid)

# Signs of W(0,0)-W(0,1) and W(1,1)-W(1,0) are opposite.
def row(n,k,t,q,r,c):
    return q**k*(r**(k+t)+q*r**(n-k+1-t))/c**(n+1)
def rows():
    # t is the low-bit guess.
    for n,winners in [(1,[0,1]),(2,[0,0,1])]:
        for k,t in enumerate(winners):
            assert row(n,k,t,ql,rl,ch)>row(n,k,1-t,qh,rh,cl)
            if n==2:assert row(n,k,t,qh,rh,cl)<=K[k]
    assert (1+qh*rh)/cl<1 and (qh+rh)/cl<1
    b=qh*(qh+rh**2)/cl**2
    a=ql*(ql+rl**2)/ch**2
    assert pl[1]<=a<b<=ph[1] and pl[0]<=1-b<1-a<=ph[0]
    assert K[0]*K[2]>K[1]**2
    upper=up(1+up(rh,p),1/p)*up(1+up(qh,u),1/u)/cl
    assert upper<C
    print("control factor upper",float(upper),"declared",float(C))
    print("single mass",float(a),float(b),"two-copy upper",*(float(x) for x in K))

pl=list(map(Q,(".8111536277",".1888463718")))
ph=list(map(Q,(".8111536282",".1888463723")))
K=list(map(Q,(".699550758",".100298323",".067446540")))
d=[[Q(".98607"),Q("1.01155")],[Q("1.03905"),Q(".97752")]]
# Target probabilities. Equal pin values 00,11 use the extreme values.
ts=list(map(Q,(".16",".18",".206",".23",".243")))
def tests(t):
    for i in (0,1):
        prob=(1-t,t)[i]
        for k in (1,2):
            # k=2 majorizes every distance at least two.
            a=rh**k
            norm=lo(prob+(1-prob)*(lo(rl,p) if k==1 else 0),1/p)
            yield i,a,norm

def unary(w,t,cap,single=False):
    if not single:assert sum(w)<=cap
    # In the single case the exact mass is one for a constant vector.
    for i,a,norm in tests(t):
        assert w[i]+a*w[1-i]<=cap*norm,(w,t,cap,i,a,norm)
def leaves():
    for t in ts:unary(ph,t,1,True)
    for i in (0,1):
        w=[K[i+j]/pl[i] for j in (0,1)]
        unary(w,ts[1+2*i],1)
        for j in (0,1):unary(w,ts[2*(i+j)],d[i][j])
    assert K[0]+K[2]+2*K[1]<1
    for t in (ts[1],ts[3]):
        for i,a,norm in tests(t):
            assert K[2*i]+2*K[1]*a+K[2-2*i]*a*a<=norm**2
    print("unary, bridge, constant and diagonal two-leaf tests passed")

def det(M):return M[0]*M[3]-M[1]*M[2]
def certify(M,cap,r):
    assert min(M)>0
    t=sum(x*x for x in M)
    assert t<=2*cap*cap and cap**4-t*cap*cap+det(M)**2>=0
    assert abs(det(M))<=r*cap**2
    print("envelope",*(round(float(x),9) for x in M),"norm <=",float(cap),
          "det ratio",round(float(abs(det(M))/cap**2),9))

idx=list(product(range(2),repeat=2))
def env(f):
    return [up(ph[i]*ph[j],Q(1,2))*f(i,j) for i,j in idx]
def matrices(a,b,c):
    J=list(map(Q,(a,b,c)))
    def local(m,i,j):
        a=up(J[i+j],1-u)
        if m:a*=up(K[i+j]/(pl[i]*pl[j]),u)
        return a
    return [env(lambda i,j:J[i+j])]+[env(lambda i,j:local(m,i,j)) for m in (0,1)]
def tr3(A,B,D):
    return sum(A[2*i+j]*B[2*j+k]*D[2*k+i] for i,j,k in product(range(2),repeat=3))
def test():
    a,b,c=matrices("1.00995",".95923","1.20474")
    z=env(lambda i,j:up(d[i][j],u))
    certify(a,S,Q(".046"))
    certify(b,S,Q(".060"))
    certify(c,S,Q(".632"))
    certify(z,1,Q(".060"))
    # The neutral matrix uses the exact unit vector sqrt(pi).
    assert Q(".046")**2<Q(".038") and Q(".060")*Q(".632")<Q(".038")
    assert C*S<bound
    # k>=4. The two corrections in the trace bound decrease with k.
    big=(C*S)**4*up(1+Q(".046")**4,1/p)*up(1+Q(".038")**2,1/u)
    assert big<bound**4
    # Cycles with bridges, order two and three. There are no loops.
    # A two-cycle with a direct matched edge has a neutral bridge.
    for n,e in [(2,Q(".060")**2),(3,Q(".060")**2*Q(".632"))]:
        small=C**n*S**(n-1)*up(1+e,1/u)
        assert small<bound**n
        print("with bridge, length",n,"upper",float(small))
    a,b,c=matrices("1.0106",".9565","1.2161")
    Z=tr3(a,a,a)
    for x in [b,c]:
        val=C**3*up(Z,1/p)*up(tr3(b,b,x),1/u)
        assert val<bound**3
        print("direct triangle, hits",int(x is c),"upper",float(val))
    print("long cycles, length four majorant",float(big))
    print("per control",float(bound))

if __name__=="__main__":
    rows()
    leaves()
    test()
    print("PASS")
