"""R304 supplement 68. Exact interval check for the reduced kernels.
Python >=3.10. Keep assertions enabled. No optimization libraries are used.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations_with_replacement, permutations
from pathlib import Path
import json, sys
if not __debug__:
    raise RuntimeError("enable assertions")

D = 10**18
S = 10**12
def up(n, d):
    return -(-n // d)

class I:
    """Enclosures in units of 1/D."""
    __slots__ = ("a", "b")
    def __init__(self, a, b):
        assert type(a) is int and type(b) is int and a <= b
        self.a, self.b = a, b

    def __add__(self, other):
        other = iv(other)
        return I(self.a + other.a, self.b + other.b)
    __radd__ = __add__

    def __neg__(self):
        return I(-self.b, -self.a)

    def __sub__(self, other):
        return self + (-iv(other))

    def __rsub__(self, other):
        return iv(other) + (-self)

    def __mul__(self, other):
        if type(other) is int:
            a, b = self.a*other, self.b*other
            return I(min(a,b), max(a,b))
        other = iv(other)
        v = (self.a*other.a, self.a*other.b, self.b*other.a, self.b*other.b)
        return I(min(v)//D, up(max(v),D))
    __rmul__ = __mul__

    def __truediv__(self, other):
        other = iv(other)
        assert other.a > 0
        return self * I(D*D//other.b, up(D*D,other.a))

    def __rtruediv__(self, other):
        return iv(other) / self

def iv(x):
    if isinstance(x, I):
        return x
    if type(x) is int:
        return I(x*D, x*D)
    assert type(x) is F
    return I(D*x.numerator//x.denominator, up(D*x.numerator,x.denominator))

def span(a,b):
    return I(iv(F(a)).a, iv(F(b)).b)

def core(n,d):
    # z in [0,1/3]. The remainder of 2 atanh(z) is at most
    # 2/(49*3**49*(1-1/9)), below 1/D. Directed rounding throughout.
    assert d <= n <= 2*d and 18*D < 8*49*3**49
    u,v = n-d,n+d
    a,b = (D*u)//v, up(D*u,v)
    lo,hi = 0,1
    for h in range(1,48,2):
        lo += 2*a//h
        hi += up(2*b,h)
        a,b = a*u*u//(v*v), up(b*u*u,v*v)
    return I(lo,hi)

LN2 = core(2,1)
@lru_cache(None)
def pointlog(n):
    assert n > 0
    d = D
    k = n.bit_length()-d.bit_length()
    if k >= 0:
        d <<= k
    else:
        n <<= -k
    if n < d:
        n *= 2
        k -= 1
    return LN2*k + core(n,d)

def log(x):
    t = iv(x)
    return I(pointlog(t.a).a,pointlog(t.b).b)

q = span(".452635694306432", ".452635694308432")
r = span(".283617917258245", ".283617917258445")
c = span("1.1303531785", "1.1303531790")
P = 1 + q*q + 2*q*r*r
assert c.a*c.a < P.a*D <= P.b*D < c.b*c.b
f0 = 1 + q*r
pi = ((1+q*r*r)/P, (q*q+q*r*r)/P)
R = (pi, (f0/P, q*r*f0/P), (r*f0/P, q*f0/P))
W = (pi, (1/c, q*r/c), (r/c, q/c))
assert f0.b < c.a and (q+r).b < f0.a
assert (q+r*r).a > (r*(1+q)).b
assert (1+q*r*r).a > (r*(1+q)).b
assert max(row[0].b for row in W) <= 885*D//1000
assert max(row[1].b for row in W) <= 401*D//1000
assert max([sum(R[i]).b for i in (1,2)]+[sum(W[i]).b for i in (1,2)]) < D
assert sum(pi).a <= D <= sum(pi).b

TYPES = "BPDHTU"
def degree(k):
    return 2 if k in "TU" else 1

def mode(k,a):
    s = a[0]
    if k=="B": return s
    if k=="H": return 2*s
    if k=="P": return 1+s
    if k=="D": return 2-s
    if k=="T": return s*(1+a[1])
    if k=="U": return s*(2-a[1])
    raise ValueError(k)

def kern(k,a,x):
    return (W if k in "PD" else R)[mode(k,a)][x]

def controls(a):
    # Constant kernels, unary and binary replacements. A pinned argument
    # is used as a constant. R is a lower bound for its direct W variant.
    yield from (0,1,2)
    for v in a:
        yield from (1+v,2-v,v,2*v)
    for v,w in permutations(a,2):
        yield v*(1+w)
        yield v*(2-w)

def proj(k,a,x,g):
    d = len(a)
    w = kern(k,a,x)
    for pin in product((-1,0,1),repeat=d):
        label = ''.join(str(i+1) for i in pin)
        u = iv(1)
        for j,h in enumerate(pin):
            if h>=0:
                u = (u*int(a[j]==h))/W[g[j]][a[j]]
        for l,h in enumerate(controls(a)):
            yield ("new",label,l), u*R[h][x]/w - 1
        for v in (0,1):
            yield ("erase",label,v), u*int(v==x)/w - 1
    for j,v in enumerate(a):
        for h in range(3):
            yield ("replace",j,h), R[h][v]/W[g[j]][v] - 1
        yield ("lo",j), F(115,1000)-v
        yield ("hi",j), v-F(401,1000)

# Ratios of a user's kernel at input one to input zero.
RAT = (iv(1),r,1/r,R[1][0]/pi[0],R[1][1]/pi[1],R[2][0]/pi[0],R[2][1]/pi[1])

def effect(k,a,x,j):
    z = list(a)
    z[j] = 0
    p = mode(k,z)
    z[j] = 1
    v = mode(k,z)
    if p==v:
        return 0
    if p==0:
        return 3+2*(v-1)+x
    assert {p,v}=={1,2}
    return 1+((p-1)^x)

def key(*fields):
    return "/".join(map(str,fields))

class Column:
    def __init__(self, name, value=0):
        self.name = name
        self.c = iv(value)
        self.rows = {}
        self.ent = []

    def put(self, name, value):
        self.rows[name] = self.rows.get(name,0) + iv(value)

    def cost(self, name, x, frac):
        self.ent.append((name,x,frac))

    def edge(self,f,x,d,w):
        self.put(key("u","left",f,x,d),-iv(w))
        self.put(key("u","many",f,x),-iv(w))

def stem_rows(k):
    # S vertices: all active modes are ordinary W, with mode 1 or 2.
    for m in (1,2,3):
        w = (F(0),F(1,5),F(1,12),F(0))[m]
        for x,f in product((0,1),(1,2)):
            h = Column(("free",m,x,f),log(W[f][x]))
            h.put(key("e","free",x,f),1)
            if m==3:
                h.put(key("u","many",f,x),3)
            else:
                h.put(key("e","mass",m,f,x),1)
            h.cost(key(k,m,"unseen"),x,F(2,5))
            h.cost(key(k,m,"seen",f),x,F(3,5)-w/2)
            yield h

@lru_cache(None)
def alltrees(d):
    # Truth masks in low-bit-first input order. One read per child.
    full = (1<<(1<<d))-1
    inputs = [sum(1<<i for i in range(1<<d) if (i>>j)&1) for j in range(d)]
    one = [0,full]+inputs+[full^v for v in inputs]
    return sorted({(a & ~s) | (b & s) for s in inputs for a in one for b in one})

def perm(d,bits,order):
    return sum(((bits>>i)&1)<<j for j,i in enumerate(order))

def permask(d,mask,order):
    return sum(((mask>>perm(d,i,order))&1)<<i for i in range(1<<d))

@lru_cache(None)
def forms(d):
    orbits = set()
    for mask in alltrees(d):
        if not all(any(((mask>>y)^(mask>>(y^(1<<j))))&1 for y in range(1<<d)) for j in range(d)):
            continue
        for low in range(1<<d):
            # Input relabeling must apply to the low mask as well.
            orbits.add(min((permask(d,mask,p),sum(((low>>i)&1)<<p[i] for i in range(d))) for p in permutations(range(d))))
    return sorted(orbits)

def bit(x,j):
    return (x>>j)&1

@lru_cache(None)
def free_ops(d,y,x):
    a = tuple(bit(y,j) for j in range(d))
    return tuple(R[v][x] for v in controls(a)) + tuple(W[1+bit(f,y)][x] for f in alltrees(d))

@lru_cache(None)
def free_rules(d,y,x,f,g):
    # Only the comparisons actually needed in the local certificate.
    a = tuple(bit(y,j) for j in range(d))
    old = W[f][x]
    terms = []
    for j,v in enumerate(free_ops(d,y,x)):
        terms.append((("freealt",j), v/old-1))
    for pin in product((-1,0,1),repeat=d):
        code = ''.join(str(v+1) for v in pin)
        w = iv(1)
        for j,b in enumerate(pin):
            if b>=0:
                w = w*int(a[j]==b)/W[g[j]][b]
        if max(pin)>=0:
            terms.append((("inpin",code),w-1))
        for h in (0,1):
            terms.append((("outpin",code,h),w*int(x==h)/old-1))
    for j,v in enumerate(a):
        for t in range(3):
            terms.append((("in",j,t),R[t][v]/W[g[j]][v]-1))
        terms.append((("min",j),iv(F(115,1000)-v)))
        terms.append((("max",j),iv(v-F(401,1000))))
    return terms

def full_forms(only=None):
    for d in (2,3):
        for mask,low in forms(d):
            prefix = key("u","form",d,mask,low)
            if only is not None and (d,mask,low) not in only:
                continue
            for g in product(range(3),repeat=d):
                for x in (0,1):
                    packs = {}
                    for y in range(1<<d):
                        f = 1+bit(mask,y)
                        w = W[f][x]
                        for j in range(d):
                            if bit(low,j):
                                w = w*R[g[j]][bit(y,j)]
                        packs.setdefault(y&~low,[]).append((w,y,f))
                    for rest,items in packs.items():
                        h = Column(("form",d,mask,low,g,x,rest))
                        total = sum(w for w,y,f in items)
                        charge = {}
                        for w,y,f in items:
                            wt = (w/total if low else iv(1))
                            h.put(key("e","free",x,f),-wt)
                            for j in range(d):
                                v = bit(y,j)
                                f0 = bit(mask,y&~(1<<j))
                                f1 = bit(mask,y|(1<<j))
                                step = 0 if f0==f1 else 1+(f0^x)
                                h.edge(g[j],v,step,wt)
                                if bit(low,j):
                                    h.put(key("e","only",g[j],v,step),wt)
                            for row,r0 in free_rules(d,y,x,f,g):
                                charge[row] = charge.get(row,0)+wt*r0
                        for row,val in charge.items():
                            h.put(key(prefix,*row),val)
                        yield h

def columns():
    for k in TYPES:
        d = degree(k)
        for g in product(range(3),repeat=d):
            for a in product((0,1),repeat=d):
                for x in (0,1):
                    f = mode(k,a)
                    z = (k,g,a,x)
                    aa = ''.join(map(str,a))
                    gg = ''.join(map(str,g))
                    joint = key("e","star",k,gg,aa,x)
                    bills = list(proj(k,a,x,g))
                    changes = [effect(k,a,x,j) for j in range(d)]
                    for m in (1,2,3):
                        h = Column(("root",m,z),log(kern(k,a,x)))
                        h.put(joint,1)
                        for row,val in bills:
                            h.put(key("u","law",k,m,*row),val)
                        for j,v in enumerate(a):
                            h.edge(g[j],v,changes[j],1)
                        if m==3:
                            h.put(key("u","many",f,x),3)
                        else:
                            h.put(key("e","mass",m,f,x),1)
                        # First bank, uniform rank. Inspect the first partner
                        # and then, if present, the other one.
                        h.cost(key(k,m,"start"),x,F(1,3))
                        h.cost(key(k,m,"first",g[0],a[0]),x,F(1,15) if d==2 else F(1,6))
                        if d==2:
                            h.cost(key(k,m,"both",gg,aa),x,F(1,10))
                        w = (F(0),F(1,5),F(1,12),F(0))[m]
                        h.cost(key(k,m,"given",aa),x,(1-w)/2)
                        yield h
                    for mask in range(1<<d):
                        h = Column(("flag",mask,z))
                        h.put(joint,-1)
                        for row,val in bills:
                            h.put(key("u","split",k,mask,*row),val)
                        for j,v in enumerate(a):
                            if (mask>>j)&1:
                                h.put(key("e","only",g[j],v,changes[j]),1)
                                other = ''.join(str(a[t]) for t in range(d) if t!=j)
                                scale = kern(k,a,x)*R[g[j]][v]
                                h.put(key("e","odds",k,mask,j,gg,x,other),(1-2*v)/scale)
                        yield h
    yield from stem_rows('S')
    yield from full_forms()
    for m in (1,2):
        rate = F(1,10 if m==1 else 24)
        for f in range(3):
            for ds in combinations_with_replacement(range(7),m):
                p = R[f][0]
                t = R[f][1]
                for d in ds:
                    t *= RAT[d]
                w = (p/(p+t),t/(p+t))
                H = -sum(a*log(a) for a in w)
                h = Column(("field",m,f,ds),H*rate)
                for x in (0,1):
                    h.put(key("e","mass",m,f,x),-w[x])
                    for d in ds:
                        h.edge(f,x,d,-w[x])
                        if m==1:
                            h.put(key("e","only",f,x,d),-w[x])
                yield h

def verify(proof,verbose=True):
    for m,goal in ((1,F(1,5)),(2,F(1,12))):
        assert min((F(1,1+u)+F(1,1+v))/(2+5*m-u-v)
                   for u,v in product(range(2*m+1),repeat=2))==goal
    assert len(RAT)==7
    assert set(proof)=={"rows","prob"}
    assert all(type(v) is int and (s.startswith("e/") or s.startswith("u/") and v>=0) for s,v in proof["rows"].items())
    assert all(type(v) is int and 0<v<S for v in proof["prob"].values())
    seen=set()
    labels=set()
    counts={}
    peaks={}
    for h in columns():
        z = h.c*S
        for name,t in h.rows.items():
            seen.add(name)
            z -= t*proof["rows"].get(name,0)
        for name,x,frac in h.ent:
            labels.add(name)
            p = proof["prob"][name]
            z -= log(F(p if x else S-p,S))*F(S)*frac
        assert z.b < 0,(h.name,z.b)
        k = h.name[0]
        peaks[k] = max(peaks.get(k,z.b),z.b)
        counts[k] = counts.get(k,0)+1
    assert set(proof["rows"])<=seen and labels==set(proof["prob"])
    if verbose:
        print("columns",counts)
        print("upper numerators",peaks,"denominator",D*S)
        print("prices",len(proof["rows"]),"binary codes",len(labels))
        print("PASS")
    return peaks

if __name__=="__main__":
    name = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("prices.json")
    verify(json.loads(name.read_bytes()))
