"""Verify the constants in Supplement 85 with outward integer intervals."""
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
for m,lo,hi in ((1,".470976326030",".470976326032"),
                (2,".374745136355",".374745136358")):
    p=iv.span(lo,hi)
    rhs=1-eg+2*eps-m*lc
    assert f(I(lo))<rhs<f(I(hi))
    assert p0<I(lo)<I(hi)<I(".5")
    general=p*delta*(1-w)
    strong=p*delta*(1-3*w/2)
    cost=(f(I(".5"))-rhs)/(2*S)
    print('fixed',m,'p',p.show(15))
    print('general',general.show(15),'strong',strong.show(15))
    print('n-scaled excess',cost.show(16))
    assert cost>I(".01079663" if m==1 else ".04064134")
    assert general<I(".04942733" if m==1 else ".03932820")
    if m==2: assert strong<I(".03428650")
print("PASS selector costs")
