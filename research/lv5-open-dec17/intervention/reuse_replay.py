"""Same-block joint success: rational scalar bounds, a concrete sealed code,
and finite hidden-mode dynamic programming. Standard-library Python 3.10+.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from collections import Counter
import json

@lru_cache(None)
def ln(x):
    x=Q(x);assert 1<=x<=2
    z=(x-1)/(x+1)
    v=2*sum(z**(2*i+1)/(2*i+1) for i in range(25))
    return v,v+2*z**51/(51*(1-z*z))

@lru_cache(None)
def lg(x):
    x=Q(x);assert x>0;k=0
    while x<1:x*=2;k-=1
    while x>2:x/=2;k+=1
    a,b=ln(x);c,d=ln(2)
    return k+a/d,k+b/c

def f(z):
    return tuple(1+z*a+(1-z)*b for a,b in zip(lg(z),lg(1-z)))

def scalar():
    R=Q(1,2); s=Q('3.1869086'); goal=Q('.08211794')
    p,a,b=map(Q,['.37587418','.04568161','.30358063'])
    actual=(1-p)*f(a)[1]+p*f(b)[1]
    up=(1-p*p)*a+p*p*b
    assert actual<R and up<Q('.08211795')
    assert f(Q('.110027864438'))[0]>R>f(Q('.110027864439'))[1]
    @lru_cache(None)
    def g(w):
        # The float is only a tangent location proposal. Validation uses
        # a supporting affine lower bound at the resulting rational t.
        t=Q(str(1/(1+2**float(s*w)))); assert 0<t<=Q(1,2)
        x=1+lg(1-t)[0]+min(0,(s*w-lg((1-t)/t)[1])/2)
        return Q((x*10**17).__floor__(),10**17)
    def chord(lo,hi,offset):
        slope=(g(hi+offset)-g(lo+offset))/(hi-lo)
        return g(lo+offset)-slope*lo,slope
    def cover(lo,hi,depth):
        u,v=chord(lo,hi,1);w,z=chord(lo,hi,0)
        # (1-p)(u+vp)+p(w+zp) is a lower bound on G_s(p).
        A=z-v;B=v+w-u;C=u
        points=[lo,hi]
        if A>0 and lo<-B/(2*A)<hi:points.append(-B/(2*A))
        low=min(A*x*x+B*x+C for x in points)
        if low>R+s*goal:return 1,depth,(low-R)/s
        assert depth<28
        m=(lo+hi)/2
        x=cover(lo,m,depth+1);y=cover(m,hi,depth+1)
        return x[0]+y[0],max(x[1],y[1]),min(x[2],y[2])
    seg,depth,lb=cover(Q(0),Q(1),0)
    return dict(pair_optimum_gap=[float(lb),float(up)],feasible_rate=float(actual),
                rational_intervals=seg,deepest_bisection=depth,
                homogeneous_gap=[.110027864438,.110027864439])

def finite_code():
    # True physical read at most once. c0,c1 below are class residues,
    # not compiler-visible unqueried data. Only label and credit persist.
    q=31;s=8;n=q*q;payload=n-s*(q-1);tag=(q**3-1).bit_length()
    def at(x,j):return (x>>j)&1
    x=sum(int((i*i+13*i+5)%23<11)<<i for i in range(n))
    # Low-position order within one row, precomputed public program data.
    keep={(u,v):tuple(i for i in range(q) if (u*i+v)%q>=s)
          for u,v in product(range(q),repeat=2)}
    def pack(a,b,c):
        data=0;offset=0
        for u in range(q):
            v=(a*u+c)%q;k=(u+b)%q;row=keep[k,v]
            data|=pattern[u,k,v]<<offset
            offset+=len(row)
        assert offset<=payload and data<(1<<payload)
        return (((a*q+b)*q+c)<<payload)|data,offset
    # This is a test-harness cache computed from x solely during packing;
    # it is not available to answer(), and is not a retained carrier.
    pattern={(u,k,v):sum(at(x,q*u+j)<<i for i,j in enumerate(keep[k,v]))
             for u,k,v in product(range(q),repeat=3)}
    def answer(label,j,credit,coin,source):
        ab,c=divmod(label>>payload,q);a,b=divmod(ab,q);u,v=divmod(j,q)
        k=(u+b)%q;w=(a*u+c)%q;cls=(k*v+w)%q
        if cls<s:
            if credit:return source(j),0,cls
            return coin,0,cls
        # Count high-class positions in rows preceding u. All nonexceptional
        # rows have exactly s. No access to any raw bit on this path.
        high=u*s+int((-b)%q<u)*(q*int((c-a*b)%q<s)-s)
        rank=u*q-high+keep[k,w].index(v)
        return (label>>rank)&1,credit,cls
    hist=Counter();lengths=Counter();calls=mistakes=0
    j0=157
    for a,b,c in product(range(q),repeat=3):
        label,width=pack(a,b,c);lengths[width]+=1
        assert label.bit_length()<=tag+payload
        reads=[]
        def sensor(j):
            reads.append(j);return at(x,j)
        y,credit,z=answer(label,j0,1,0,sensor)
        assert y==at(x,j0) and len(reads)==1-credit
        # Even exposing the WHOLE first residue does not bias the next one.
        j1=(j0+1+(z*z+17*z+13*y)%(n-1))%n
        assert j1!=j0
        for coin in (0,1):
            del reads[1-credit:]
            ans,unused,v=answer(label,j1,credit,coin,sensor)
            assert len(reads)==1-unused<=1
            mistakes+=int(ans!=at(x,j1));calls+=1
        hist[z,v]+=1
    assert len(hist)==q*q and set(hist.values())=={q}
    assert set(lengths)=={payload,payload-q}
    risk=Q(mistakes,calls)
    assert risk==Q(s*s,2*q*q) and f(risk)[0]>Q(tag+payload+1,n)
    return dict(n=n,payload=payload,seed_bits=tag,seal=payload+tag,credit_bits=1,
                lengths=dict(lengths),seeds=q**3,class_pairs=len(hist),
                multiplicity=q,paths=calls,errors=mistakes,risk=str(risk))

def hidden():
    # World h=0,1 selects the live port. Matrices are (h,h') rows.
    # Normalized observations: '-' blank, 0/1 true error or noisy sample.
    def kernel(b,a,y,e):
        def prob(h):
            if a=='pass':return int(y=='-')
            return int(y==(e if a==h else '-'))
        return tuple(tuple(Q(int(h==t)*prob(h)) for t in range(2)) for h in range(2))
    def apply(q,m):return tuple(sum(q[i]*m[i][j] for i in range(2)) for j in range(2))
    def game(pi):
        @lru_cache(None)
        def V(k,b,q):
            if not k:return sum(q)
            acts=['pass',0,1] if b else ['pass']
            return sum(prob*max(sum(max((d if e else 1-d)*
                        V(k-1,b-int(a!='pass'),apply(q,kernel(b,a,y,e)))
                        for e in [0,1]) for y in ['-',0,1]) for a in acts)
                       for d,prob in pi)
        q=(Q(1,2),Q(1,2));d=sum(d*p for d,p in pi)
        assert V(2,2,q)==1-d/2
        assert V(3,0,q)==(1-d)**3
        # Independent scalar recursion when port identity is known.
        @lru_cache(None)
        def known(k,b):
            if k==0:return Q(1)
            if b==0:return (1-d)**k
            return sum(p*max((1-z)*known(k-1,b),known(k-1,b-1)) for z,p in pi)
        @lru_cache(None)
        def unlearned(k,b):
            if k==0:return Q(1)
            if b==0:return (1-d)**k
            return sum(p*max((1-z)*unlearned(k-1,b),(1-z/2)*known(k-1,b-1))
                       for z,p in pi)
        for k in range(1,5):
            for b in range(k+1):
                assert V(k,b,q)==unlearned(k,b)
                assert V(k,b,(Q(1),Q(0)))==known(k,b)
        return dict(k3_b2=str(V(3,2,q)),checks=28)
    return [game(pi) for pi in [((Q(1,4),Q(1)),),
            ((Q(0),Q(23,31)),(Q(1,2),Q(8,31))),
            ((Q(1,16),Q(1,3)),(Q(1,2),Q(2,3)))]]

if __name__=='__main__':
    print(json.dumps(dict(scalar=scalar(),same_seal=finite_code(),
                          persistent_hidden_mode=hidden()),indent=2))
