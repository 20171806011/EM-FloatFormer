"""R304 Supplement 88. Certified constants, plus finite address-table tests."""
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

from math import isqrt,ceil
def root(x):
    assert x.lo>=0
    return I.raw(isqrt(x.lo*iv.S),isqrt(x.hi*iv.S)+1)

P = 1+q*q+2*q*r*r
lc = P.log()/2
S = a+b
delta = (q*q-q*r*r)/P
def f(p):
    return 2*lc+2*a*p-iv.h(p)

def df(p):
    return 2*a+(p/(1-p)).log()

pcopy = q*q/(1+q*q)
lam = 2*lc-(1+q*q).log()
rfree = 1-w
rstrong = 1-3*w/2
pt = 1-1/root(P)
half = I('.5')
assert 0<pt<pcopy<half and 0<lam<lc
assert 8*f(half)>df(half)**2
assert df(pt)<0
assert I('.68')<rstrong<rfree<I('.80')
assert rfree/(1-rfree)<4 and 2*rstrong/(1-rstrong)<5
assert I('.115')<pt<I('.116')
print('ln c, lambda',lc.show(18),lam.show(18))
print('contact, minimizer',pt.show(18),pcopy.show(18))
def radical_contact(x):
    y = lc+rstrong*(f(x)-lc)
    return 2*y-2*root(lc*y)-rstrong*x*df(x)

def constants():
    # Tangency of the lower convex envelope after taking square roots.
    l,h=Q('0.1155'),Q('0.17')
    assert pt<I(l)<I(h)<pcopy
    assert radical_contact(I(l))>0 and radical_contact(I(h))<0
    for i in range(53):
        j=(l+h)/2
        if radical_contact(I(j))>0:
            l=j
        else:
            assert radical_contact(I(j))<0
            h=j
    u=iv.span(I(l),I(h))
    print('average contact',u.show(17))
    print('contact gains',*[ (rstrong*delta*z).show(17) for z in (pt,u)])
    for label,t,rho in (('switch',2,rfree),('strong',1,rstrong),
                       ('both',2,rstrong)):
        fixed=t*(1-rho)*lc
        val=(fixed+rho*lam)/(2*S)
        peak=(fixed+rho*f(half))/(2*S)
        zero=t*lc/(2*S)
        gain=rho*delta*pcopy
        assert 0<val<zero<peak
        print(label,'gain minimizing cost',gain.show(17),'maximum',(rho*delta/2).show(17))
        print(label,'cost at zero, minimum, cost at maximum',zero.show(17),val.show(17),peak.show(17))
    for z in map(I,('.003','.006','.010','.012','.015','.020','.040')):
        p=z/(rstrong*delta)
        assert 0<p<half
        u0=lc+rstrong*(f(p)-lc)
        if p<pt:
            strict=lc+rstrong*p*df(pt)
        else:
            assert p>pt
            strict=u0
        if p<u:
            contact=lc+rstrong*(f(u)-lc)
            avg=(root(lc)+p/u*(root(contact)-root(lc)))**2
            assert avg<strict
        else:
            assert p>u
            avg=u0
        print('strong gain, hard, average',z.show(4),(strict/(2*S)).show(15),(avg/(2*S)).show(15))
    print('PASS interval constants')


def rounded(t,how):
    def at(y):
        x=Q(y,iv.S)
        if how=='ceil':return ceil(x)
        if how=='near':return round(x)
        assert how=='floor'
        return x//1
    assert at(t.lo)==at(t.hi)
    return at(t.lo)

def address_table(n,B,strong,full,alpha):
    """Return all two-bank gates. Entries of lengths 1,2,3 are
    copy, positive AND, and T respectively. Slots are in the other bank.
    """
    assert strong or full
    t = 2 if full else 1
    rho = rstrong if strong else rfree
    top = alpha is None
    if top:
        alpha=rho
    else:
        assert strong and not full and alpha<rho
    k=rounded(alpha*n/(B-16),'ceil')
    l=rounded(t*(1-alpha)*n/(2*(B-16)),'ceil')
    m=n-k-l
    b=rounded(w*m/2,'near')
    count=m-(2+int(strong))*b if top else rounded(alpha*m,'floor')
    bridges=m-2*b-count
    assert l>=3 and (k==0 or k>=2) and b>=2*l
    assert bridges>=int(strong)*b and (not full or bridges==int(strong)*b)
    assert not k or count//k>=4
    assert k<=6*l
    A=k+l
    C=A+2*b
    ring=C+bridges
    assert ring+count==n
    # Per-bank labels are 0..l-1, l..l+k-1, A..C-1, C..ring-1, ring..n-1.
    G=[[None]*n for _ in range(2)]
    for s in (0,1):
        for i in range(l):
            alt=(i+2)%l
            if i==0 and s==0 and k: alt=l
            if i==0 and s==1 and strong: alt=C
            G[s][i]=(i,(i+1)%l,alt)
    # First put one request per distinct A-block for each low pin.
    # All remaining requests are assigned in cyclic order.
    req=[[],[]]
    for i in range(b):
        u=A+2*i
        for s in (0,1):
            for j in (u,u+1):
                if full or (j==u and s==i%2):
                    req[s].append((j,(u,None,u+1)))
                else:
                    G[s][j]=(u,u+1)
    for s in (0,1):
        for j in range(bridges):
            pos=C+j
            if j<b and s==0:
                alt=A+2*j
            elif j<b or s==(j-b)%2:
                alt=C+(j+1)%bridges
            else:
                G[s][pos]=(pos,)
                continue
            req[s].append((pos,(None,pos,alt)))
        diff=len(req[s])-t*(1-alpha)*m/2
        assert -4<diff<4
    for s in (0,1):
        reserved=[A+2*(2*i+s) for i in range(l)]
        plans=dict(req[s])
        chosen=set(reserved)
        tail=[j for j in plans if j not in chosen]
        for h,j in enumerate(reserved+tail):
            G[s][j]=tuple(h%l if x is None else x for x in plans[j])
    seen=0
    starts=[]
    for i in range(k):
        size=count//k+int(i<count%k)
        start=ring+seen
        starts.append(start)
        G[0][l+i]=(i%l,l+i,start)
        G[1][l+i]=(i%l,l+i,l+(i+1)%k)
        for j in range(size):
            for s in (0,1):
                u=start+j
                G[s][u]=(l+i,u,start+(j+1-2*s)%size)
        seen+=size
    assert count==seen
    return G,(k,l,b,bridges,starts,A,C,ring)

def eval_gate(args):
    if len(args)==1:return args[0]
    if len(args)==2:return args[0]*args[1]
    assert len(args)==3
    return args[1+args[0]]

def check(n,B,strong,full,alpha):
    from itertools import product
    from collections import Counter
    G,(k,l,b,bridges,starts,A,C,ring) = address_table(n,B,strong,full,alpha)
    indeg=[Counter(),Counter()]
    reverse=[[] for i in range(2*n)]
    def vertex(s,i):
        return s*n+i
    def adj(u):
        s,i=divmod(u,n)
        return [vertex(1-s,v) for v in G[s][i]]
    def visit(edges):
        seen={0}
        stack=[0]
        while stack:
            for v in edges(stack.pop()):
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return len(seen)==2*n
    for s in (0,1):
        for u,g in enumerate(G[s]):
            assert len(g) in (1,2,3) and all(0<=v<n for v in g)
            assert len(set(g))==len(g) and (not full or len(g)==3)
            indeg[1-s].update(g)
            for v in g:reverse[vertex(1-s,v)].append(vertex(s,u))
    if strong:
        assert visit(adj) and visit(reverse.__getitem__)
    largest=max(max(c.values()) for c in indeg)
    assert largest<=B
    # Disjoint triples of input addresses together with their targets.
    used=set()
    def pack(s,u,which):
        assert which in G[s][u] and which<A and len(G[s][u])==3
        block={vertex(s,u),*adj(vertex(s,u))}
        assert len(block)==4 and not used.intersection(block)
        used.update(block)
    for i in range(l):
        for s in (0,1):
            pack(s,A+2*(2*i+s),i)
    for i,r0 in enumerate(starts):
        pack(0,r0,l+i)
        pack(1,r0+3,l+i)
    assert len(used)==8*(k+l)

    # Under all-zero low pins, verify the formal functions of the
    # remaining data and of independent high pins, up to three inputs.
    for s in (0,1):
        for i in range(A):
            g=G[s][i]
            for vals in product(range(2),repeat=3):
                if any(v<l and x for v,x in zip(g,vals)):continue
                assert eval_gate(vals)==(0 if i<l else vals[g.index(i)])
    for s in (0,1):
        for i in range(A,C):
            g=G[s][i]
            u=A+2*((i-A)//2)
            assert sorted(v for v in g if v>=A)==[u,u+1]
            for p,q in product(range(2),repeat=2):
                assert eval_gate(tuple(0 if v<A else (p,q)[v-u] for v in g))==p*q
        for i in range(C,ring):
            g=G[s][i]
            assert g==(i,) or (g[0]<l and g[1]==i)
        for i,r0 in enumerate(starts):
            end=starts[i+1] if i+1<k else n
            for j in range(r0,end):
                g=G[s][j]
                assert g[0]==l+i and g[1]==j and r0<=g[2]<end
                for z in (0,1):
                    mate=g[1+z]
                    h=G[1-s][mate]
                    assert h[0]==g[0] and h[1+z]==j
    print('n B strong full high low A bridges max',n,B,int(strong),int(full),
          k,l,b,bridges,largest)

def tables():
    for n,B in ((4096,80),(16001,121),(20003,337)):
        for strong,full,alpha in ((False,True,None),(True,True,None),(True,False,None),
                                  (True,False,I(0)),(True,False,I('.35'))):
            check(n,B,strong,full,alpha)
    print('PASS address, connectivity, pin and gate checks')

if __name__=='__main__':
    constants()
    tables()
