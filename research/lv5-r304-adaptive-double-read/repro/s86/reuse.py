"""Verify the constants in Supplement 86 with outward integer intervals."""
from hashlib import sha256
from pathlib import Path
from types import ModuleType
import contextlib
import io
import sys

if not __debug__:
    raise RuntimeError('enable assertions')

def audited(name, digest):
    path = Path(__file__).resolve().parents[1] / 'audit' / (name+'.py')
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == digest
    obj = ModuleType(name)
    sys.modules[name] = obj
    exec(compile(raw, path.name, 'exec'), obj.__dict__)
    return obj

iv = audited('iv', '41e8c304a84ba9e12daa19cb0530fbe6c02385c74ff70931464b21fbe282ec26')
with contextlib.redirect_stdout(io.StringIO()):
    cross = audited('crossings', '1bd50236eb3772ae169b9b85cdda237ebc89dcaabaab8e3a748d4f5a54f00f9a')
I = iv.Interval
from fractions import Fraction as Q
_, q, w, gamma, _, _ = cross.root(2,cross.R)
r = cross.R
a,b = -q.log(),-r.log()
h0=I(2).log()/2
n = 1000
H = sum((I(1)/k for k in range(1,n+1)),I(0))
# Alternating Euler-Maclaurin bounds for the harmonic numbers
g0 = H-I(n).log()-I(Q(1,2*n))+I(Q(1,12*n*n))
eg = iv.span(g0-I(Q(1,120*n**4)),g0)

lc = (1+q*q+2*q*r*r).log()/2
delta = (q*q-q*r*r)/(1+q*q+2*q*r*r)
p0=1-1/(1+q*q+2*q*r*r)
S=a+b
eps=I("1e-13")
print("log c",lc.show(20),"contact",p0.show(18))
print("Euler gamma",eg.show(18))
assert 0<p0<I(".25")
def f(p):
    return 2*lc+2*a*p-iv.h(p)
slope=2*a+(q*q+2*q*r*r).log()
assert slope>0

def derivative(p):
    return 2*a+(p/(1-p)).log()
def test(p):
    return 2*f(p)-p*derivative(p)
tau = 2*lc-(1+q*q).log()
assert 0<tau<lc
half=I('.5')
assert 0<a<1 and slope<a
# The cost of one extra copy dominates the convex lower bound g.
assert f(p0)<lc+a*p0 and f(half)<lc+a*half
assert 8*f(half)>(2*a)**2
lo,hi=I('.29738067725956'),I('.29738067725957')
assert p0<lo<hi<half and test(lo)>0 and test(hi)<0
d=iv.span(lo,hi)
chi=d*d/f(d)
print('pair cost',tau.show(19),'contact',d.show(15),'chi',chi.show(15))
assert I('.81975')<chi<I('.81976')
for label,m,rho,coeff,limit in (
        ("all",0,1-w,"208.51","7.20479"),
        ("one bank",1,1-w,"293.60","5.11672"),
        ("both",2,1-w,"496.02","3.02865"),
        ("strong",2,1-3*w/2,"568.96","3.02865")):
    L=1-eg+2*eps-m*lc
    bound=L/tau
    factor=1/(chi*L*rho*delta*delta)
    print(label,'budget',L.show(15),'count',bound.show(12),'factor',factor.show(10))
    assert bound<I(limit) and factor>I(coeff)
    if m==0:
        y=rho*f(half)/L
        print("full-gain reuse floor",y.show(15))
        assert y>I(".6486")
print("PASS necessary reuse")
