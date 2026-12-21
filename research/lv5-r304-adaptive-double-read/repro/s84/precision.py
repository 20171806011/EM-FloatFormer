"""Verify the constants in Supplement 84 with outward integer intervals."""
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
pairs=(cross.P,cross.A)
def mom(L,m):
    Z,L1,V1,L2,V2,LV = [I(0)]*6
    for (i,j),k in L.items():
        s = q**i*r**j*k
        l = a*i+b*j
        v = i-j
        Z += s
        L1 += s*l
        V1 += s*v
        L2 += s*l*l
        V2 += s*v*v
        LV += s*l*v
    l,v=L1/Z,V1/Z
    return ((Z.log()+l)/m,(L2/Z-l*l)/m,(V2/Z-v*v)/m,(LV/Z-l*v)/m)

p,A = [mom(L,m) for L,m in zip(pairs,(2,4))]
assert p[0]>h0>A[0] or A[0]>h0>p[0]
_,v,u,c = [(1-w)*x+w*y for x,y in zip(p,A)]
j = u-c*c/v
print('block entropies per bit',p[0].show(22),A[0].show(22))
print('LL VV LV J',v.show(22),u.show(22),c.show(22),j.show(22))
assert v>0 and j>0
x = (a+2*b)/(2*a)
print('P step ratio',x.show(29))

P1,Q1 = 349153033007640,167080481142311
P2,Q2 = 209207035130711,100112010446808
assert P2*Q1-P1*Q2==1
assert I(Q(P1,Q1))<x<I(Q(P2,Q2))
h = I("6e-15")
assert 2*a/(Q1+Q2)<h
assert h*h/12<I('4e-30')
print("Farey endpoints",P1,Q1,P2,Q2)
print("conditional span bound",(2*a/(Q1+Q2)).show(25))

def arctan(k):
    s = sum((Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(40)), Q(0))
    return iv.span(s,s+Q(1,81*k**81))
pi = 16*arctan(5)-4*arctan(239)
n = 1000
H = sum((I(1)/k for k in range(1,n+1)),I(0))
# Alternating Euler-Maclaurin bounds for the harmonic numbers
g0 = H-I(n).log()-I(Q(1,2*n))+I(Q(1,12*n*n))
eg = iv.span(g0-I(Q(1,120*n**4)),g0)
print("pi",pi.show(24),"Euler gamma",eg.show(18))
S = a+b
delta = I('1e-14')
err = I("1e-13")
assert (50*c*c/v).exp()<3
ratio = (-delta).exp()*(1+delta/2)-3*(3/delta)*(h*h/12)
assert ratio>(-err).exp()
print("uniform factor",ratio.show(18))
assert (2*pi*v).log()/2-eg+err-50*j < -I(2560).log()/2
lower = ((4*pi*v).log()/2-1-err)/(2*S)
upper = ((4*pi*v).log()/2-eg+err)/(2*S)
print("ln n normalized lower",lower.show(16))
print("ln n normalized upper",upper.show(16))
print("width",(upper-lower).show(16))
print("PASS local-limit constants")
