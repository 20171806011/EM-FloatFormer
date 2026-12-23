"""R304 oriented copy matching. Python 3.10+, no external dependencies."""
from fractions import Fraction as F
from itertools import permutations,product
from functools import lru_cache
from pathlib import Path
import sys,json
if not __debug__: raise RuntimeError('Assertions required')

def bit(x,i):
    return (x>>i)&1

@lru_cache(None)
def legal(n):
    full=(1<<(1<<n))-1
    a=[sum(bit(x,i)<<x for x in range(1<<n)) for i in range(n)]
    b=[0,full]+a+[t^full for t in a]
    return set(b)|{(u&~s)|(v&s) for s,u,v in product(a,b,b)}

def roots(d):
    z=range(1<<(1+d))
    keep=set()
    for h in legal(1+d):
        if all(bit(h,x)==x%2 for x in z):continue
        if any(all(bit(h,x)==bit(h,x^(1<<i)) for x in z) for i in range(1,d+1)):continue
        def renamed(p):
            def ix(x):
                return x%2+sum(bit(x,i)<<j for j,i in enumerate(p,1))
            return sum(bit(h,ix(x))<<x for x in z)
        keep.add(min(map(renamed,permutations(range(1,d+1)))))
    return keep

def verify(data,box):
    q0,q1,r0,r1=map(F,box)
    def table(q,r,u,v):
        P=1+u*u+2*u*v*v
        return [q**k*(r**h/(1+u*v*v)+q*r**(4-h)/(u+v*v))/P
                for k in range(3) for h in range(5)]
    lo=table(q0,r0,q1,r1)
    hi=table(q1,r1,q0,r0)
    J=[max(hi[6*k:6*k+3]) for k in range(3)]
    tot=[0,0]
    worst=(F(0),None)
    assert len(data)==4
    for d,part in enumerate(data):
        n=1+d
        z=range(1<<n)
        assert {a for a,b in part}==roots(d)
        assert len(part)==len(roots(d))
        for h,proof in part:
            def index(x,y,f,g):
                return 6*((x&1)+(y&1))+f+g
            gap=[[hi[index(x,y,bit(h,x),bit(h,y))] for y in z] for x in z]
            mass=F(0)
            for row in proof:
                w=F(row[0],10**11)
                assert w>0
                if len(row)==2:
                    tot[1]+=1
                    v=row[1]
                    assert len(v)==len(z)
                    for x,y in product(z,repeat=2):
                        gap[x][y]+=w*F(v[x]*v[y],10**18)
                    continue
                tot[0]+=1
                mass+=w
                _,mask,s,f=row
                assert 0<=mask<1<<n
                L=[i for i in range(n) if not bit(mask,i)]
                D=[i for i in range(n) if bit(mask,i)]
                assert len(s)==len(D) and all(0<=i<2+2*len(L) for i in s)
                assert (f==-1 if mask&1 else f in legal(len(L)))
                def use(x):
                    a=[bit(x,i) for i in L]
                    v=[0,1]+a+[1-t for t in a]
                    return all(bit(x,i)==v[t] for i,t in zip(D,s))
                def rep(x):
                    return bit(f,sum(bit(x,i)<<k for k,i in enumerate(L)))
                live=list(filter(use,z))
                assert len(live)==1<<len(L)
                for x,y in product(live,repeat=2):
                    val=w if mask&1 else w*lo[index(x,y,rep(x),rep(y))]
                    for i in D:
                        if i:val/=J[bit(x,i)+bit(y,i)]
                    gap[x][y]-=val
            cost=mass+sum(max(t,0) for v in gap for t in v)
            assert cost<F(".99994"),(d,h,float(cost))
            worst=max(worst,(cost,(d,h)))
    print([len(s) for s in data],tot,worst[1],float(worst[0]))


def stars(proof,box,label):
    q0,q1,r0,r1=map(F,box)
    P=1+q0*q0+2*q0*r0*r0
    P1=1+q1*q1+2*q1*r1*r1
    B=1+q1*r1
    C=q1+r1
    D,cap=[(F("1.020"),12),(F("1.019"),16)][label]
    assert (1+q1**2)*(1+r1**2)/P<D
    assert F(".96")*D**2<1
    for k in range(1,4):
        for a in range(1,k+1):
            assert (B**(k-a)*C**a+q1*B**a*C**(k-a))**2/P**(k+1)<F(".96")
    for k in range(4,cap+2):
        assert (B**k+q1*C**k)**2/P**(k+1)*D**(k-1)<1
    if label: assert B**2<P

    def W(k,p,a,b,f,g):
        def freq(x,z):
            return z if not x else k-z
        return sum(q1**(2*x+a+b)*r1**(freq(x,a)+freq(x,b)+(x^f)+(x^g))
                   /(p if x else 1-p) for x in range(2))/P**(k+1)
    w=sum(max(W(3,F(".105"),a.bit_count(),b.bit_count(),f,g)
              for f,g in product(range(2),repeat=2))
          for a,b in product(range(8),repeat=2))
    assert w<F(".96")
    def single(a,b,f,g):
        h=a+b+f+g
        return q0**(a+b)*(r0**h/(1+q1*r1*r1)+q0*r0**(4-h)/(q1+r1*r1))/P1
    z=range(8)
    gap=[[W(2,F(".10"),(x&3).bit_count(),(y&3).bit_count(),x>>2,y>>2)
          for y in z] for x in z]
    mass=F(0)
    for row in proof:
        v=F(row[0],10**11)
        assert v>0
        if len(row)==2:
            assert len(row[1])==8
            for x,y in product(z,repeat=2):
                gap[x][y]+=v*F(row[1][x]*row[1][y],10**18)
            continue
        _,root,s,f=row
        mass+=v
        if root==-1:
            assert len(s)==2 and max(s)<=1 and min(s)>=0
            for x,y in product(z,repeat=2):
                if x&3==y&3==s[0]+2*s[1]:gap[x][y]-=v
        else:
            assert root in (0,1) and len(s)==1 and s[0] in range(4) and f in range(6)
            def menu(x):
                a=bit(x,root)
                return (0,1,a,1-a,x>>2,1-(x>>2))
            live=[x for x in z if bit(x,1-root)==menu(x)[s[0]]]
            for x,y in product(live,repeat=2):
                gap[x][y]-=v*single(bit(x,root),bit(y,root),menu(x)[f],menu(y)[f])
    cost=mass+sum(max(t,0) for v in gap for t in v)
    assert cost<F(".96")
    print('stars',cap,len(proof),float(cost),float(w))

def run(proof):
    bounds=[
        (".448655379350731",".448655379350733",".289204199620687",".289204199620689"),
        (".452635694307431",".452635694307433",".283617917258344",".283617917258345")]
    assert len(proof)==len(bounds)
    for k,((part,star),box) in enumerate(zip(proof,bounds)):
        verify(part,box)
        stars(star,box,k)
if __name__=='__main__':run(json.loads(Path(sys.argv[1]).read_bytes()))
