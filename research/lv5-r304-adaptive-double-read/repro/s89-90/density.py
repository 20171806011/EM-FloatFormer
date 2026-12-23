"""R304 Supplements 89-90. Outward intervals and joint address constructions."""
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

from itertools import product


def close(x,y):
    gap=x-y
    assert gap.lo<=0<=gap.hi and gap.hi-gap.lo<iv.S//10**21, gap


def constants():
    n=1000
    harmonic=sum((I(1)/k for k in range(1,n+1)),I(0))
    top=harmonic-I(n).log()-I(Q(1,2*n))+I(Q(1,12*n*n))
    eg=iv.span(top-I(Q(1,120*n**4)),top)
    limit=(1-eg+I('2e-13'))/lc-1
    assert 2<limit<I('2.4504520')
    reuse=w/2*((3-limit)/2+(limit-2)/3)
    assert w/2*((3-I('2.4504520'))/2+(I('2.4504520')-2)/3)>I('.04335708')
    u0=(1-w/2)/2
    close(u0+w/4,half)
    close(u0+rstrong/2,rfree)
    close(rfree+w/4,(1+rstrong)/2)
    print('strong minimum u',u0.show(19))
    print('strong minimum s at maximum gain',(rfree+w/4).show(19))
    print('expected larger low address count upper bound at C*=0',limit.show(17))
    print('expected simultaneous reuse lower bound at C*=0',reuse.show(17))
    close(f(pcopy),lam)
    print('unconstrained class example u=s=(1-w)/2')
    print('gain, strict, average', (rfree/2*pcopy*delta).show(17),
          (rfree*lam/(4*S)).show(17),(rfree*lam/(8*S)).show(17))
    for strong in (False, True):
        lo=u0 if strong else I(0)
        d=w/4 if strong else I(0)
        maxr=rstrong if strong else rfree
        def r(u):
            return 2*u-1+w/2 if strong else u
        def cost(u,v,p):
            return 2*lc*(u+v+(v-w).pluspart()-r(u))+r(u)*f(p)
        close(r(lo),I(0))
        close(r(rfree),maxr)
        for p in (pt,pcopy,half):
            close(cost(rfree,w,p),2*lc*(1-maxr)+maxr*f(p))
            if strong:
                close(cost(rfree,d,p),lc*(1-maxr)+maxr*f(p))
            for i in range(1,5):
                t=I(Q(i,5))
                # Affine cost on either side of v=w at fixed p.
                for a0,a1 in (((lo,d),(rfree,w)),((rfree,d),(lo,w)),
                              ((lo,1-lo),(rfree,w)),((lo,1-lo),(lo,w))):
                    u,v=[x*t+y*(1-t) for x,y in zip(a0,a1)]
                    x=cost(*a0,p)
                    y=cost(*a1,p)
                    close(cost(u,v,p),t*x+(1-t)*y)
        print('class',int(strong),'u, v, r(u), gain and strict coefficient at p*')
        for u,v in ((lo,d),(rfree,d),(lo,w),(rfree,w),(lo,1-lo)):
            rr=I(0) if u is lo else r(u)
            close(rr,r(u))
            print(*(z.show(12) for z in (u,v,rr,delta*rr*pcopy,cost(u,v,pcopy)/(2*S))))
    print('PASS interval constants and cost identities')


def rounded(t,how):
    def at(y):
        x=Q(y,iv.S)
        if how=='ceil':return ceil(x)
        if how=='near':return round(x)
        assert how=='floor'
        return x//1
    assert at(t.lo)==at(t.hi)
    return at(t.lo)


def build(n,B,strong,t,mode):
    """B=None is the bounded-remainder construction.
    t is the fraction of maximum ring density. Modes 0..4 use the minimum
    A gates, half the optional A gates, all A gates, half the optional U
    gates after filling A, or all of both types.
    A negative index ~j denotes the complemented literal at j.
    """
    assert 0<=t<=1 and mode in range(5)
    d=w/4 if strong else I(0)
    alpha=(rstrong if strong else rfree)*t
    u=(1-w/2+alpha)/2 if strong else alpha
    v=(d,(d+w)/2,w,w+(rfree-u)/2,1-u)[mode]
    beta=u+v-alpha+(v-w).pluspart()
    full=mode==4 or (t==1 and mode>=2)
    if B is None:
        k,l=(2 if t else 0),3
    else:
        k=rounded(alpha*n/(B-16),'ceil') if t else 0
        if not strong and mode==0:
            close(beta,I(0))
            l=0
        else:
            assert beta>0
            l=rounded(beta*n/(B-16),'ceil')
    m=n-k-l
    b=rounded(w*m/2,'near')
    length=min(rounded(alpha*m,'floor'),m-(2+int(strong))*b)
    bridges=m-2*b-length
    assert b>=2 and bridges>=int(strong)*b
    assert not k or (k>=2 and length//k>=4)
    assert not l or l>=3
    A=k+l
    C=A+2*b
    R=C+bridges
    assert R+length==n
    special=(B is None or strong or full)
    if B is not None and special:
        assert l>=3 and k<=6*l
    G=[[None]*n for _ in range(2)]
    for side in (0,1):
        for i in range(l):
            alt=(i+2)%l
            if i==0 and side==0 and k: alt=l
            if i==0 and side==1 and strong: alt=C
            G[side][i]=(i,(i+1)%l,alt) if special else ()
    starts=[]
    start=R
    for i in range(k):
        size=length//k+int(i<length%k)
        starts.append(start)
        for side in (0,1):
            alt=start if side==0 else l+(i+1)%k
            G[side][l+i]=(i%l,l+i,alt) if special else (l+i,)
            for j in range(size):
                G[side][start+j]=(l+i,start+j,start+(j+1-2*side)%size)
        start+=size
    assert start==n
    needs=[]
    for side in (0,1):
        row=G[side]
        used=0
        def pin():
            nonlocal used
            assert l
            used+=1
            return (used-1)%l
        can_add=[]
        for i in range(b):
            x=A+2*i
            for j in (x,x+1):
                if strong and x==j and side==i%2:
                    row[j]=(x,pin(),x+1)
                else:
                    row[j]=(x,x+1)
                    can_add.append(j)
        extra=(0,len(can_add)//2,len(can_add))[min(mode,2)]
        for j in can_add[:extra]:
            x,y=row[j]
            row[j]=(x,pin(),y)
        copies=[]
        for h in range(bridges):
            j=C+h
            if strong and h<b and side==0:
                alt=A+2*h
            elif strong and (h<b or side==(h-b)%2):
                alt=C+(h+1)%bridges
            else:
                row[j]=(j,)
                copies.append(j)
                continue
            row[j]=(pin(),j,alt)
        extra=len(copies) if full else len(copies)//2 if mode==3 else 0
        for j in copies[:extra]:
            row[j]=(j,pin(),~pin())
        needs.append(used)
        assert -7<used-m*beta<7
    return G,(A,C,R,l,k,b,starts,needs,full,u,v,alpha)

def index(i):
    return i if i>=0 else ~i

def inputs(g):
    return tuple(map(index,g))

def gate(g,bits):
    x=tuple(bit^int(j<0) for bit,j in zip(bits,g))
    return (0 if not x else x[0] if len(x)==1 else
            x[0]*x[1] if len(x)==2 else x[1+x[0]])

def truth(g):
    # Check every input of the gate on the complete subcube. In the
    # archive construction these assignments have weight at most three.
    assert len(g)<=3 and len(set(inputs(g)))==len(g)
    bits=list(product(range(2),repeat=len(g)))
    y=[gate(g,x) for x in bits]
    for j in range(len(g)):
        h=1<<(len(g)-j-1)
        assert any(val!=y[i^h] for i,val in enumerate(y))
    if len(g)==3:
        # If the first query were at a branch address, both other
        # inputs would still be essential after fixing the answer.
        for j in (1,2):
            for b in range(2):
                sub=[val for x,val in zip(bits,y) if x[j]==b]
                assert all(any(val!=sub[i^h] for i,val in enumerate(sub))
                           for h in (1,2))

def check(n,B,strong,t,mode):
    G,(A,C,R,l,k,b,starts,needs,full,u,v,alpha)=build(n,B,strong,t,mode)
    m=n-A
    E=[list(map(inputs,row)) for row in G]
    reverse=[[] for i in range(2*n)]
    shapes=set()
    ucount=vcount=rawu=rawv=0
    low=0
    for side,row in enumerate(G):
        demand=0
        for j,g in enumerate(row):
            ix=E[side][j]
            assert len(ix)==len(set(ix)) and (not full or len(ix)==3)
            shape=tuple(x<0 for x in g)
            if shape not in shapes:
                truth(g)
                shapes.add(shape)
            for x in ix:
                assert 0<=x<n
                reverse[(1-side)*n+x].append(side*n+j)
            if len(g)==3:
                back=j in E[1-side][ix[0]]
                rawu+=int(not back)
                rawv+=int(back)
            if j<A:
                for vals in product(range(2),repeat=len(g)):
                    if any(x<l and bit for x,bit in zip(ix,vals)):
                        continue
                    pred=0 if j<l else vals[ix.index(j)]
                    assert gate(g,vals)==pred
                continue
            request=sum(x<l for x in ix)
            demand+=request
            if len(g)==3:
                if ix[0]<A:
                    ucount+=1
                else:
                    assert back
                    vcount+=1
            if A<=j<C:
                a=A+2*((j-A)//2)
                assert sorted(x for x in ix if x>=l)==[a,a+1]
                assert request==int(len(g)==3)
                for left,right in product(range(2),repeat=2):
                    vals=[0 if x<l else (left,right)[x-a] for x in ix]
                    assert gate(g,vals)==left*right
            elif C<=j<R:
                if len(g)==3:
                    assert request==1+int(ix[0]==j)
                    if request==2:
                        low+=1
                        assert g[2]<0
                else:
                    assert g==(j,)
                for x in (0,1):
                    for y in (0,1):
                        vals=[0 if i<l else x if i==j else y for i in ix]
                        assert gate(g,vals)==x
            else:
                assert request==0 and len(g)==3 and l<=g[0]<A
        assert demand==needs[side]
        for i,r0 in enumerate(starts):
            end=starts[i+1] if i+1<k else n
            for j in range(r0,end):
                g=row[j]
                assert g[0]==l+i and g[1]==j and r0<=g[2]<end
                for bit in (0,1):
                    mate=g[1+bit]
                    h=G[1-side][mate]
                    assert h[0]==g[0] and h[1+bit]==j
    def visit(out):
        reached={0}
        todo=[0]
        while todo:
            for j in out(todo.pop()):
                if j not in reached:
                    reached.add(j)
                    todo.append(j)
        return len(reached)==2*n
    def adj(v):
        i,j=divmod(v,n)
        return [(1-i)*n+x for x in E[i][j]]
    if strong:
        assert visit(adj) and visit(reverse.__getitem__)
    big=max(map(len,reverse))
    assert B is None or big<=B
    assert -5<ucount-2*m*u<5 and -9<vcount-2*m*v<9
    assert -6<low-2*m*(v-w).pluspart()<6
    assert sum(needs)==ucount-2*(n-R)+vcount+low
    # At most two banks of special queries and three return edges each.
    assert abs(rawu-ucount)<=8*A and abs(rawv-vcount)<=8*A
    if full:
        assert rawu+rawv==2*n
    return (big,rawu,rawv,low,k,l,b,*needs)

def tables():
    total=0
    print("n cap strong t mode max rawU rawV twoLow k l b lowX lowY")
    for n,B in ((511,None),(2048,73),(4001,126)):
        for strong in (False,True):
            for t in (Q(0),Q(1,3),Q(1)):
                for mode in range(5):
                    row=check(n,B,strong,t,mode)
                    total+=1
                    if n==2048 and ((t==Q(1,3)) or
                                   (t==0 and mode in (0,2,4)) or
                                   (t==1 and mode in (0,2))):
                        print(n,B,int(strong),t,mode,*row)
    print('PASS',total,'address tables, signed gates, matching and demand counts')


if __name__=='__main__':
    constants()
    tables()
