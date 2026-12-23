"""Verify the constants in Supplement 83 with outward integer intervals."""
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
lam = (1+q*r**3).log()
def gap(t):
    x = a+b*t
    if x<0: x = -x
    assert x>0
    return x

def costs(t):
    d = gap(t)
    z = (-d).exp()
    v = z/(1+z)**2
    C = (1+z)/(1-z)
    D = 2*d*z/(1-z)**2
    return (1+z).log(),(1+z).log()+d/2-I(2).log(),2*v/(C+D)**2

for k in range(4):
    # The value at k=2,t=3 is lambda by the definition of q and r.
    floor = lam+I('.008')*(2-k)
    for t in range(-1-k,2+k):
        x,y,_ = costs(t)
        if (k,t)!=(2,3): assert x>floor
        assert y>floor
    val=iv.lower_min(u for t in range(-k-1,k+2) for u in costs(t)[:2])
    print('sensitivity',k,'min KL',val.show(20),'line',floor.show(20))
assert lam<I('.016')
print('lambda/(2S)',(lam/(2*(a+b))).show(21))

A,B,C = 123280,24558,1054
scale = 10**8
assert A-6*B<=0
margins=[]
for m in range(6):
    h=iv.lower_min(costs(t)[2] for t in range(-m-1,m+2))
    for d in range(3+3*m+1):
        diff = h/(1+d)-I(Q(A-B*m-C*d,scale))
        margins.append((diff,m,d))
    print('users',m,'h',h.show(21))
diff,m,d=min(margins,key=lambda s:s[0].lo)
print('min slack',diff.show(21),'m,d',m,d)
assert diff>0
assert Q(A-3*B-10*C,scale)>=Q(1,2560)
print('per site',Q(A-3*B-10*C,scale))
print('PASS finite block constants')
