"""Verify the constants in Supplement 81 with outward integer intervals."""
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
from itertools import product
_, q, w, gamma, _, _ = cross.root(2,cross.R)
r = cross.R
p,p_err,_,_ = cross.moments(cross.P,1,q,r)
pa,e_a,_,_ = cross.moments(cross.A,2,q,r)
delta = p-p_err
theta = q*r*r/(1+q*r*r), q*q/(q*q+q*r*r)
assert delta>0 and p<I('.5') and theta[0]<I('.5')<theta[1]
assert sum(theta)<1 and p_err<e_a
print('P one probability and error',p.show(22),p_err.show(22))
print('A one probability and error',pa.show(22),e_a.show(22))
print('P posterior',*(u.show(22) for u in theta))
print('Delta',delta.show(22))

def power(x,n):
    val = I(1)
    for _ in range(n):
        val *= x
    return val

for m in (1,2):
    def joint(x,y):
        err = sum(u^int(all(y)) for u in x)+sum(u^int(all(x)) for u in y)
        return power(q,sum(x)+sum(y))*power(r,err)
    for y in product((0,1),repeat=m):
        s = [sum(joint((u,)+z,y) for z in product((0,1),repeat=m-1)) for u in (0,1)]
        assert s[int(all(y))] > s[1-int(all(y))]
        print('opposite',y,'posterior',(s[1]/sum(s)).show(18))

# Select one of two candidate partners with equal probability. Without
# the selector the two opposite bits have the same law in both cases.
total = I(0)
for x,y in product((0,1),repeat=2):
    h = (theta[x]+theta[y])/2
    g = int(x and y)
    assert (h>I('.5') if g else h<I('.5'))
    total += (p if x else 1-p)*(p if y else 1-p)*(1-h if g else h)
excess = total-p_err
assert excess>delta/2
print('two candidates, balanced excess',excess.show(22))

# Uniform lower bound for the probability of a target being in the
# selected half, with two specified external blocks in front of it.
# The three lower bounds use k>=6 and h=ceil(k/2).
assert Q(1,2)*Q(6-2,2*(6-1))*Q(6-4,2*(6-2))/3==Q(1,60)

for label,part,low,high in (
        ('general',1-w,'.05247325442579108','.05247325442579111'),
        ('strong',1-3*w/2,'.04574641671529965','.04574641671529969')):
    gap = part*delta/2
    print(label,'gap',gap.show(23),'preselected',(gap+gamma).show(23))
    assert I(low)<gap<I(high)
print('PASS selectivity and same-archive constants')
