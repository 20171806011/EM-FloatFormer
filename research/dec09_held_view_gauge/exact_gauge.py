"""Exact Gaussian-rational examples; no dependencies."""
from fractions import Fraction as Q

class G(tuple):
    def __new__(cls,re=0,im=0):
        return tuple.__new__(cls,(Q(re),Q(im)))
    def __mul__(a,b):
        return G(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def conj(a): return G(a[0],-a[1])
    def pow2abs(a): return (a*a.conj())[0]
    def __truediv__(a,b):
        c=a*b.conj(); d=b.pow2abs()
        return G(c[0]/d,c[1]/d)
    def __pow__(a,n):
        assert n>=0
        b=G(1)
        for _ in range(n): b=b*a
        return b
    def s(a): return '('+','.join(str(t) for t in a)+')'

def gauge(h,g,z):
    return tuple(g*(z**k)*v for k,v in enumerate(h))
def quotient(h):
    assert len(h)>1 and all(v.pow2abs()>0 for v in h)
    p=[v.pow2abs() for v in h]
    return tuple(v/sum(p) for v in p),tuple(h[k-1]*h[k+1]/(h[k]**2) for k in range(1,len(h)-1))
def closure(h):
    # For these inputs closure is already unit; the theorem uses its direction.
    return quotient(h)[1]

one,i=G(1),G(0,1)
h=(one,one,i)
gauged=gauge(h,G(0,2),i)
p,q=quotient(h)
assert gauged==(G(0,2),G(-2),G(2)) and quotient(gauged)==(p,q)
assert q==(i,) and p==(Q(1,3),)*3
h_alt=(one,one,G(0,-1))
assert quotient(h_alt)[0]==p and closure(h_alt)==(G(0,-1),)
flat=(one,one,one)
flip=gauge(flat,one,G(-1))
assert flat[0]==flip[0] and flat[2]==flip[2] and flat[1]!=flip[1]
assert all(quotient(a)==quotient(b) for a,b in [(flat,flip),(h,gauged)])
# Exhaustive scaled-unit circle sanity check on four tones.
from itertools import product
unit=(one,i,G(-1),G(0,-1))
cases=0
for h4 in product(unit,repeat=4):
    want=quotient(h4)
    for g,z in product(unit+(G(2),G(0,2)),unit):
        assert quotient(gauge(h4,g,z))==want
        cases+=1
print('gauge-invariant exact Gaussian-rational transformations:',cases)
print('flat-power opposite closures:',closure(h)[0].s(),closure(h_alt)[0].s())
print('equal anchors (0,2); different midpoint:',flat[1].s(),flip[1].s())
