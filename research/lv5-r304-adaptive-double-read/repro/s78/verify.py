"""Verify the constants in Supplement 78 with outward integer intervals."""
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
h0 = I(2).log()/2
g0 = I('.066584')  # Theorem of Supplement 77

def point(q,r,w):
    q,r,w = I(q),I(r),I(w)
    p0,p2,hp,_ = cross.moments(cross.P,1,q,r)
    a0,a2,ha,_ = cross.moments(cross.A,2,q,r)
    u = p0+w*(a0-p0)-cross.d
    v = p2+w*(a2-p2)
    s = h0*(hp+w*(ha-hp))
    print('u v s',u.show(17),v.show(17),s.show(17))
    return u,v,s

u,v,s = point('.45719','.283417',0)
w0 = I('.3829')
assert s>h0 and u>v and w0*u+(1-w0)*v<g0
u,v,s = point('.443385','.275744',1)
w1 = I('.3877')
assert s>h0 and u<v and w1*u+(1-w1)*v<g0
u,v,s = point('.4632','.292','.23269')
assert s>h0 and v>u and v>g0
lo = (s-h0)/(v-g0)
u,v,s = point('.442','.2753','.1733311')
assert s<h0 and u>v and u<g0
hi = (h0-s)/(g0-u)
print('lower and upper restrictions on S',lo.show(17),hi.show(17))
assert I('2.00115')<lo<hi<I('2.106423')
assert I(1)/(4*hi)>I('.1186846')
assert lo*w0>I('.449') and lo*(1-2*w1)>I('.449')
assert hi*(1-w0)<I('1.30')
assert 1+(I('2.107')+3*I('1.30')).exp()<408
assert 143**2*(1-I('-.449').exp())**2>I(13*408)/2

# Confirm that the P/A multiplier is in the same box.
_, q, wA, g, dual, _ = cross.root(2, cross.R)
S = -q.log()-cross.R.log()
w = -q.log()/S
coef = I(1)/(4*S)
assert lo<S<hi and w0<w<w1
assert I('.12178517627968990891084216') < coef < I('.12178517627968990891084217')
print('P/A S', S.show(24), 'w', w.show(23))
print('coefficient of ln(n)/n', coef.show(26))
print('PASS finite length constants')
