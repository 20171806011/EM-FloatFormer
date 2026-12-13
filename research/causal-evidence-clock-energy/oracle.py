"""Independent exact checks. No Lean data, solvers, datasets or network required."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
import hashlib
import json

ZERO, ONE = Q(0), Q(1)
PSTAR, PU, L0, R = Q(196,729), Q(8,27), Q(6561,100), Q(1,3)
NOISE = Q(1,1000)

class Poly:
    """Ascending rational coefficients, ordinary polynomial operations."""
    def __init__(self,*c):
        c=list(map(Q,c))
        while len(c)>1 and not c[-1]:
            c.pop()
        self.c=tuple(c)
    def as_poly(x):
        return x if isinstance(x,Poly) else Poly(x)
    def __add__(self,q):
        d=Poly.as_poly(q).c
        c=[ZERO]*max(len(self.c),len(d))
        for v in (self.c,d):
            for i,k in enumerate(v):
                c[i]+=k
        return Poly(*c)
    __radd__=__add__
    def __neg__(self):
        return Poly(*(-k for k in self.c))
    def __sub__(self,q):
        return self+(-q)
    def __rsub__(self,q):
        return (-self)+q
    def __mul__(self,q):
        d=Poly.as_poly(q).c
        c=[ZERO]*(len(self.c)+len(d)-1)
        for i,a in enumerate(self.c):
            for j,b in enumerate(d):
                c[i+j]+=a*b
        return Poly(*c)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        z=Poly(1)
        for _ in range(n):
            z=z*self
        return z

def positive_cover(p,left,right):
    """Cover [l,h] by intervals with coefficientwise-positive transforms.
    q(u)=(1+u)^n p((l+h*u)/(1+u)); for 0<=u<infinity this
    tests [l,h), and an explicitly positive leading coefficient tests h.
    """
    leaves=[]
    n=len(p.c)-1
    def certify(l,h,depth):
        assert depth<=64
        b=Poly(1,1)
        a=Poly(l,h)
        q=sum((a**i)*(b**(n-i))*k for i,k in enumerate(p.c))
        if len(q.c)==n+1 and min(q.c)>0:
            leaves.append((l,h,depth))
        else:
            mid=(l+h)/2
            certify(l,mid,depth+1)
            certify(mid,h,depth+1)
    certify(Q(left),Q(right),0)
    assert leaves[0][0]==left and leaves[-1][1]==right
    assert all(i[1]==j[0] for i,j in zip(leaves,leaves[1:]))
    return dict(degree=n,interval=[left,right],leaves=len(leaves),
                deepest=max(d for _,_,d in leaves),
                split_depths=[d for _,_,d in leaves])

def clock(t):
    return 1/t+t

def direct(x,y,z,eps,feedback):
    """Actually expand both truths and every nonzero observation branch.
    No compressed-word formula. Keep the first non-erased sign, else abstain.
    """
    assert min(x,y,z)>0 and x+y+z==1
    totals=Counter()
    def walk(bit,mass,obs,elapsed,e):
        if len(obs)==3:
            assert elapsed==1
            a=next((r for r in obs if r is not None),None)
            loss=R if a is None else Q(a!=bit)
            totals['risk']+=mass*loss
            totals['failure']+=mass*(a is None)
            totals['mean']+=mass*e
            totals['peak']=max(totals['peak'],e)
            totals['weight']+=mass
            totals['leaves']+=1
            return
        t=(x,y,z)[len(obs)]
        if feedback and obs and obs[0] is not None:
            t=(y+z)/2
        for a,p in [(None,1-t),(bit,t*(1-eps)),(1-bit,t*eps)]:
            if p:
                walk(bit,mass*p,obs+(a,),elapsed+t,e+clock(t))
    for b in (0,1):
        walk(b,Q(1,2),(),ZERO,ZERO)
    assert totals.pop('weight')==1
    return dict(totals)

def continuous():
    # Static dual: check the two-equal reduction's factorization by coefficients.
    u=Poly(0,1)
    pair=2*(1-2*u)+u+u*(1-2*u)*(L0*(2*u*(1-u)**2-PU)-9)
    assert pair.c==(Q(1,50)*(3*u-1)**2*(9*u-2)**2*(25-18*u)).c
    # Independent adaptive dual: no center polynomial, tangent or root finder.
    k=Q(58599198932095,10**12)
    lb=Q(115069466150119,10**13)
    ub=lb+Q(1,10**13)
    assert 54<k<64
    # Multiply candidate lower slack by t(1-t)>0. In the first region the
    # equal-pair constraint binds. In the second put u=sqrt(k*t) and use AM-GM.
    t=u
    p_equal=t+4*(1-t)+t*(1-t)*(1-lb+k*(t*(1-t+Q(1,4)*t*t)-PSTAR))
    t=u**2*(1/k)
    p_free=t+4*(1-t)+t*(1-t)*(-3-lb+2*u*t+k*(t*(1-t)-PSTAR))
    eq=positive_cover(p_equal,0,1)
    free=positive_cover(p_free,6,8)
    # A feasible all-rational clock. Round the SMALL root down so failure
    # cannot overshoot. The check uses an explicit transcript expansion.
    v=Q(76025767420898,10**14)
    d=PSTAR/v-1+v
    y,hi=ZERO,v/2
    assert 0<d<hi**2
    for _ in range(70):
        j=(y+hi)/2
        if j*(v-j)<=d:
            y=j
        else:
            hi=j
    w=(1-v,y,v-y)
    bound=direct(*w,ZERO,True)
    assert bound['failure']<=PSTAR and lb<bound['mean']<ub
    test=(Q(2,9),Q(2,9),Q(5,9))
    fixed=direct(*test,ZERO,False)
    causal=direct(*test,ZERO,True)
    noisy=direct(*test,NOISE,True)
    assert fixed['risk']==causal['risk']==PSTAR*R
    pre=10+L0*(PU-PSTAR)
    assert fixed['peak']==fixed['mean']==causal['peak']==pre==Q(59,5)
    assert causal['mean']==noisy['mean']==Q(404,35)
    assert noisy['risk']==Q(197599,2187000)
    blind_min=10+L0*(PU-noisy['risk']/R)
    assert blind_min-noisy['mean']==Q(79263,700000)>0
    return dict(pre=pre,post_strict_interval=[lb,ub],
                gap_strict_interval=[pre-ub,pre-lb],price=k,
                equal_cover=eq,free_cover=free,rational_clock=w,
                actual_expansion=bound,simple_static=fixed,simple_adaptive=causal,
                noisy_adaptive=noisy,noisy_static_lower=blind_min,
                noisy_gap_lower=blind_min-noisy['mean'])

def reduce_points(points,peak):
    """Discard dominated points. Convexify only for two expected quantities."""
    h=[]
    for x,y in sorted(set(points)):
        if h and (x==h[-1][0] or y>=h[-1][1]):
            continue
        while not peak and len(h)>1:
            (a,b),(c,d)=h[-2:]
            if (d-b)*(x-c)<(y-d)*(c-a):
                break
            h.pop()
        h.append((x,y))
    return tuple(h)

def at_cap(front,cap):
    if cap<front[0][0]:
        return None
    for (x,a),(y,b) in zip(front,front[1:]):
        if x<=cap<=y:
            return a+(b-a)*(cap-x)/(y-x)
    return front[-1][1]

def schedules(n,N):
    if n==0:
        yield ()
    else:
        for i in range(1,N-n+2):
            for suffix in schedules(n-1,N-i):
                yield (i,)+suffix

def grid(n,N,eps=ZERO,mode='mean',kernel='linear'):
    """Solve both clock classes without assuming the compiler is optimal.

    z is the signed count of received bits. Each posterior update uses the
    actual symbol likelihood. A noiseless nonempty history determines truth;
    for positive noise, using the whole posterior relaxes a one-symbol memory.
    """
    peak=mode=='peak'
    stop=mode=='stop-on-hit'
    assert mode in ('mean','peak','stop-on-hit') and 0<n<=N
    assert not stop or eps==0
    assert kernel in ('linear','reciprocal')
    calls=Counter()
    c={i:clock(Q(i,N)) for i in range(1,N+1)}
    f={i:(1-Q(i,N) if kernel=='linear' else Q(N,N+i)) for i in c}
    @lru_cache(None)
    def posterior(z):
        if not z:
            return Q(1,2)
        if not eps:
            return Q(z>0)
        return 1/(1+(eps/(1-eps))**z)
    @lru_cache(None)
    def children(i,z):
        b=posterior(z)
        p1=b*(1-eps)+(1-b)*eps
        branches=((z,f[i]),(z+1,(1-f[i])*p1),(z-1,(1-f[i])*(1-p1)))
        assert sum(p for _,p in branches)==1
        return tuple((d,p) for d,p in branches if p)
    def leaf(z):
        b=posterior(z)
        return (min(R,b,1-b)/R,ZERO)
    def combine(i,branches,results):
        risk=sum(p*r for (_,p),(r,_) in zip(branches,results))
        if peak:
            e=max(e for _,e in results)
        else:
            e=sum(p*e for (_,p),(_,e) in zip(branches,results))
        return (risk,c[i]+e)
    @lru_cache(None)
    def fixed(word,z):
        if not word or (stop and z):
            return leaf(z)
        i=word[0]
        b=children(i,z)
        return combine(i,b,tuple(fixed(word[1:],d) for d,_ in b))
    @lru_cache(None)
    def active(k,r,z):
        calls['states']+=1
        if not k or (stop and z):
            return (leaf(z),)
        points=[]
        for i in range(1,r-k+2):
            b=children(i,z)
            for child in product(*(active(k-1,r-i,d) for d,_ in b)):
                calls['causal_combinations']+=1
                points.append(combine(i,b,child))
        return reduce_points(points,peak)
    def compiled(word):
        def flat(j,r):
            if not j:
                return ZERO
            a,b=divmod(r,j)
            return (j-b)*c[a]+(b*c[a+1] if b else 0)
        miss=ONE
        score=ZERO
        for j,i in enumerate(word):
            if not stop and not peak:
                # Minimal INTEGER tail: adjacent integer durations.
                score+=miss*(1-f[i])*flat(n-j-1,sum(word[j+1:]))
            score+=(ONE if peak else miss)*c[i]
            miss*=f[i]
        return (miss,score)

    static_points=[]
    compile_points=[]
    for w in schedules(n,N):
        r,e=fixed(w,0)
        static_points.append((r,e))
        if not eps and sum(w)==N:
            assert r==prod(f[i] for i in w)
            compile_points.append(compiled(w))
    assert len(static_points)==comb(N,n)
    pre=reduce_points(static_points,peak)
    post=active(n,N,0)
    if not eps:
        assert len(compile_points)==comb(N-1,n-1)
        assert reduce_points(compile_points,peak)==post
        assert (pre==post)==(n<=2 or peak or stop or kernel=='reciprocal')
        if kernel=='reciprocal':
            assert len(pre)==1 and N%n==0
    result=dict(slots=n,ticks=N,mode=mode,kernel=kernel,eps=eps,
                pre_words=len(static_points),compiled_words=len(compile_points),
                pre_vertices=len(pre),causal_vertices=len(post),equal=(pre==post),
                pre_hash=hashlib.sha256(json.dumps(pre,default=str).encode('ascii')).hexdigest(),
                causal_hash=hashlib.sha256(json.dumps(post,default=str).encode('ascii')).hexdigest(),**calls)
    if n==3 and kernel=='linear' and mode=='mean':
        cap=PSTAR+(1-PSTAR)*eps/R
        ps,pa=at_cap(pre,cap),at_cap(post,cap)
        result.update(risk_cap=cap*R,pre_at_cap=ps,causal_at_cap=pa)
        if N%18==0:
            if not eps:
                assert ps==Q(59,5)
            else:
                assert ps>=Q(1165609,100000)
            assert pa<=Q(404,35)<ps
        if N==18:
            result.update(pre_curve=pre,causal_curve=post)
    for fn in (fixed,active,posterior,children):
        fn.cache_clear()
    return result


def two_slots():
    """Exhaustive integer-scale oracle including slack and unequal continuations.
    Entries x,y,z are tick counts at start, after erasure and after a hit.
    The two signs have the same feasible continuation, so minimizing over each
    separately attains exactly the same minimum as a common z.
    """
    from math import lcm
    N=84
    H=Q(784,225)
    base=lcm(*range(1,N+1))*225*N
    c=[0]
    for j in range(1,N+1):
        t=Q(j,N)
        val=base*(1/t+H*t)
        assert val.denominator==1
        c.append(val.numerator)
    blind={}
    causal={}
    triples=0
    count=0
    for x in range(1,N):
        for y in range(1,N-x+1):
            r=(N-x)*(N-y)
            b=N*(c[x]+c[y])
            blind[r]=min(blind.get(r,b),b)
            count+=1
            v=N*c[x]+(N-x)*c[y]
            for z in range(1,N-x+1):
                e=v+x*c[z]
                causal[r]=min(causal.get(r,e),e)
                triples+=1
                if z==y:
                    assert e==b
    def points(d):
        return [(Q(r,N*N),Q(v,base*N)) for r,v in d.items()]
    static=points(blind)
    active=points(causal)
    fs=reduce_points(static,False)
    fa=reduce_points(active,False)
    q=Q(110,441)
    pre=at_cap(fs,q)
    post=at_cap(fa,q)
    deterministic=min(c for r,c in active if r<=q)
    assert deterministic==pre==Q(37093,4950)
    assert post==Q(743524,99225) and pre-post==Q(97,436590)
    J=Q(704,45)
    intercept=4+H+J/4
    assert min(c+J*r for r,c in active)==intercept
    assert sorted(r for r,c in active if c+J*r==intercept)==[Q(35,144),Q(1,4)]
    # Every on-grid branch of the claimed curves.
    for j in range(1,N//2+1):
        x=Q(j,N)
        p=x*(1-x)
        assert at_cap(fs,p)==1/p+H
        if x<=Q(5,12):
            L=(1/x**2-2*H*x-Q(56,225))/(1-2*x)
            w=1/x+H*x+(1-x)*(1/(1-x)+H*(1-x))+x*Q(56,15)
            assert at_cap(fa,p)==w and min(c+L*r for r,c in active)==w+L*p
        else:
            assert at_cap(fa,p)==intercept-J*p
    return dict(ticks=N,ordered_pre=count,feedback_triples=triples,
                signed_continuations_before_symmetry=sum(i**3 for i in range(1,N)),
                pre_vertices=len(fs),post_vertices=len(fa),
                on_grid_caps=N//2,slopes=N*5//12,miss_cap=q,
                pre=pre,deterministic=deterministic,causal_lottery=post,gap=pre-post)

def transition():
    """Direct support slack versus the analytical threshold, on rational probes."""
    checked=0
    beaten=0
    for j in range(20,40):
        tau=Q(j,40)
        cost=lambda t:1/t+t/tau**2
        for i in range(1,40-j):
            x=Q(i,40)
            threshold=tau*x*(1-x)/(tau-(1-tau)*x+x*x)
            e=cost(x)+(1-x)*cost(1-x)+x*cost(tau)
            for k in range(40-j,21):
                p=Q(k*(40-k),1600)
                assert p>=tau*(1-tau)
                d=e+x*(1-x)/p**2-(1/p+1/tau**2+p/p**2)
                assert (d>0)-(d<0)==(p>threshold)-(p<threshold)
                checked+=1
                beaten+=int(d<0)
    return dict(support_tests=checked,negative_slacks=beaten)

def main():
    assert __debug__, "Assertions must be enabled"
    rows=[grid(1,18),grid(2,18)]
    rows+=[grid(3,N) for N in (9,18,36,54)]
    rows+=[grid(4,16),grid(3,18,mode='peak'),grid(3,18,mode='stop-on-hit'),
           grid(3,18,kernel='reciprocal'),grid(3,18,eps=NOISE)]
    sums={k:sum(r[k] for r in rows) for k in
          ('pre_words','compiled_words','states','causal_combinations')}
    print(json.dumps(dict(continuous=continuous(),two=two_slots(),transition=transition(),counts=sums,checks=rows),
                     sort_keys=True,indent=2,default=str))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Do not disable exact assertion checks')
    main()

