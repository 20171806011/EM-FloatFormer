"""Exact entropy checks, Python >= 3.10. No external libraries."""
from fractions import Fraction as Q
from functools import lru_cache
from decimal import Decimal as Dec, getcontext
if not __debug__:raise RuntimeError("assertions required")
getcontext().prec=60
D=10**20
# Rigorous log enclosure by range reduction and an atanh series.
def core(a,b):
    assert 0<b<=a<=2*b
    u,v=a-b,a+b
    x=D*u//v
    l=0
    for i in range(1,48,2):
        l+=2*x//i
        x=x*(u*u)//(v*v)
    # loss in each x < 9/8, each summand < 4 units, tail < 1 unit
    assert 18*D < 8*49*3**49
    return l,l+97
L2,U2=core(2,1)
@lru_cache(None)
def lu(t):
    assert t>0
    a,b=t.numerator,t.denominator
    k=a.bit_length()-b.bit_length()
    if k>=0:b<<=k
    else:a<<=-k
    if a<b:a*=2;k-=1
    return Q(core(a,b)[1]+k*(U2 if k>=0 else L2),D)
def ld(t):return -lu(1/Q(t))


def h(x):
    assert 0<x<Q(1,2)
    return -x*ld(x)-(1-x)*ld(1-x)
def hlow(x):return -x*lu(x)-(1-x)*lu(1-x)
d=Q(".110027864439")
assert hlow(d)>lu(2)/2
ga=Q(".066654452598")
g1=Q(".066786978770")
w0=Q(1,2)
def certify(msg,gap):
    print(msg,"gap x 10^15",gap*10**15//1)
    assert gap>0

# Decimal is used only to select test probabilities; all checks are rational.
def choose(q,w):
    t=(Dec(q.numerator)/Dec(q.denominator))**(Dec(w.denominator)/Dec(w.numerator))
    return Q(int(10**15*t/(1+t)),10**15)
def term(q,w):
    v=choose(q,w)
    assert 0<v<1
    return max(-w*ld(1-v),lu(q)-w*ld(v))
def C(q,r,w):return term(q,1-w)+term(r,w)
def stat(hop,t,g,a,b):
    t,g,q,r=map(Q,(t,g,a,b))
    w=Q(".70826179") if hop==1 else Q(hop+2,2*(hop+1))
    assert Q(1,2)<=w<=Q(hop+2,2*(hop+1))
    B=C(q,r,w0);A=C(q,r,w)
    assert B>A
    val=ld(2)/2+(d+g)*ld(q)+g*ld(r)
    certify(("static",hop,float(t),float(g)),val-t*B-(1-t)*A)
def noreturn(hop,g):
    g=Q(g);w=Q(hop+2,2*(hop+1))
    certify(("no mutual",hop,float(g)),ld(2)/2-(1-w)*h(d+g)-w*h(g))
def dyn(hop,s,g):
    s,g=map(Q,(s,g));beta=Q(1,hop+1)
    R=h(g)+(1-beta)*h(d+g)+beta*(s*lu(2)+(1-s)*h(g/(1-s)))
    certify(("dynamic",hop,float(s),float(g)),ld(2)-R)

for hop,g in [(4,".07271461474"),(3,".07522760389"),(2,".07935680104"),(1,".08740428911")]:
    noreturn(hop,g)
stat(4,".4914146",g1,".50333002",".23352366")
stat(4,".5",".06669729125",".50252322",".23386917")
stat(4,".5041177",ga,".50213632",".23403566")
stat(3,".5646316",ga,".50709853",".23090833")
stat(2,".6126419",ga,".51769049",".22453463")
stat(1,".6249725",ga,".53224654",".21630958")
dyn(4,".2130110",ga)
dyn(4,".2082503",g1)
dyn(6,".1535480",ga)
dyn(6,".1470101",g1)

q=Q(".452635694308432");r=Q(".283617917258445")
c=Q("1.1303531785")
assert c*c<1+Q(".452635694306432")**2+2*Q(".452635694306432")*Q(".283617917258245")**2
U,V=C(q,r,w0)-ld(c),C(q,r,Q(3,5))-ld(c)
certify("mutual cost",ld(Q("1.00938704"))-U)
certify("free cost",ld(Q(".99842127"))-V)
t=Q(".1446437")
certify("partition static",-t*U-(1-t)*V)
assert q**5 < Q(".283617917258245")**3  # lower r endpoint, Supplement 57, section 7
assert U > V
s=Q(".0274193")
def bcrit(s):
    # choose the partner error average using bisection in the rationals
    l=Q(".01");u=Q(".2")
    for i in range(55):
        t=(l+u)/2
        if r**10*(1-t)**5*(1-s-t)>t**6:l=t
        else:u=t
    return l
t=bcrit(s);v=t/(1-s)
assert 0<v<Q(1,2) and 0<t<Q(1,2)
B=max(-Q(1,2)*ld(1-t)-Q(1,10)*ld(1-v),lu(r)-Q(1,2)*ld(t)-Q(1,10)*ld(v))
# The linearization subtracts the constant for v on blocked cases.
R=term(q,Q(2,5))+B+s*lu(2*(1-v))/10
certify("partition dynamic",ld(c)-R)
