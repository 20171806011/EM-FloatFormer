#!/usr/bin/env python3
"""Exact rational audit. No non-stdlib dependency, data file, or network."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Use Python without -O; arithmetic checks rely on assertions.")

P = F(1, 4)
R = F(3, 10)
TOL = F(39, 50000)
HALF = F(1, 2)
A = (P, P, R)
B = (P, R, P)
BITS = tuple(product((0, 1), repeat=3))
TYPES = ('2-', '2+', '3+', '3-')
NAMES = tuple(h for h in BITS if h != (0, 1, 1))
TARGET = (1, 1, 1)
MERGED = (0, 1, 1)


def fmt(x, n=16):
    """Truncate towards zero for display. Never used for acceptance."""
    a = int(abs(x)*10**n)
    return ('-' if x < 0 else '') + str(a//10**n)+'.'+str(a%10**n).zfill(n)


class Box:
    """Outward rounding to a grid much finer than the two-block signal."""
    Q = 1 << 256

    def __init__(self, a, b=None):
        b = a if b is None else b
        assert a <= b
        self.lo = F(a*self.Q//1, self.Q)
        self.hi = -F(-b*self.Q//1, self.Q)

    def __add__(self, b):
        b = box(b)
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, b):
        return box(b) + (-self)

    def __mul__(self, b):
        b = box(b)
        p = tuple(a*c for a in (self.lo, self.hi) for c in (b.lo, b.hi))
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, b):
        b = box(b)
        assert b.lo > 0
        return self * Box(1/b.hi, 1/b.lo)

    def __rtruediv__(self, b):
        return box(b)/self

    def close(self, other, tol=F(1, 1 << 160)):
        other = box(other)
        assert self.lo <= other.hi and other.lo <= self.hi, (self, other)
        assert self.hi-self.lo < tol and other.hi-other.lo < tol

    def __repr__(self):
        # Endpoints left exact for exceptions.
        return f"[{self.lo!s},{self.hi!s}]"


def box(x):
    return x if isinstance(x, Box) else Box(x)


def radius(s):
    return max(abs(s.lo), abs(s.hi))


def ln(x):
    """log x = 2 atanh((x-1)/(x+1)), absolutely bounded tail."""
    x = box(x)
    assert x.lo > 0
    s = (x-1)/(x+1)
    a = radius(s)
    assert a < F(1, 2)
    q = s*s
    t = s
    total = Box(0)
    for n in range(160):
        total = total + t/(2*n+1)
        t = t*q
        if radius(t) < F(1, 1 << 226):
            err = radius(t)*2/((2*n+3)*(1-a*a))
            return 2*total + Box(-err, err)
    raise ArithmeticError(x)


def exp(x):
    """Taylor polynomial and upper bound on the geometric tail."""
    x = box(x)
    a = radius(x)
    assert a < F(1, 2)
    t = total = Box(1)
    for n in range(1, 160):
        t = t*x/n
        if radius(t) < F(1, 1 << 226):
            err = radius(t)/(1-a/(n+1))
            return total + Box(-err, err)
        total = total + t
    raise ArithmeticError(x)


def fair(s):
    """KL(Bern((1+s)/2)||fair), positive even-power series with remainder."""
    assert abs(s) <= F(1, 2)
    q = Box(s*s)
    t = q
    total = Box(0)
    for n in range(1, 160):
        total = total + t/(2*n*(2*n-1))
        t = t*q
        if radius(t) < F(1, 1 << 226):
            return total + Box(0, radius(t)/((2*n+2)*(2*n+1)*(1-s*s)))
    raise ArithmeticError(s)


def D(x, y):
    return x+y-2*x*y


def J(x, y):
    s = (y-x)/D(x, y)
    j = fair(s)
    j.close(((1+s)*ln(1+s)+(1-s)*ln(1-s))/2)
    return j


def tilt(params):
    x, y, z = params
    d, e = D(x, y), D(x, z)
    j, h = J(x, y), J(x, z)
    # Monotonicity in the absolute normalized likelihood contrast.
    if abs((y-x)/d) <= abs((z-x)/e):
        face = 'A'
        u = j
        v = (h-j)*e*(1-y)/(1-y-d)
        w = -v*d
    else:
        face = 'B'
        k = (j-h)*(1-z)/(1-z-e)
        u, v, w = h+k, -k*e, Box(0)
    n0, n1 = exp(-u-v), exp(-v)
    norm = n0+n1+2
    a, b = n0/norm, (n0+n1)/norm
    cost = w-ln(norm/4)
    return face, a, b, cost, u, v, w


def weights(par, face, a, b):
    x, y, z = par
    d, e = D(x, y), D(x, z)
    if face == 'A':
        r = (b-d)/(1-y-d)
        u = (a-r*e*(1-y)-(1-r)*d*z)/(d*(1-2*z))
        v, s = 1-u-r, F(0)
    else:
        u = (a-e*b)/(d*(1-z-e))
        r = (b-u*d-(1-u)*y)/(1-2*y)
        v, s = F(0), 1-u-r
    assert min(u, v, r, s) == 0 and sum(x > 0 for x in (u, v, r, s)) == 3
    assert (u+v)*d+r*(1-y)+s*y == b
    assert u*d*(1-z)+v*d*z+r*e*(1-y)+s*e*y == a
    return dict(zip(TYPES, (v, u, r, s)))


def table(par, bits):
    """Pair oriented by the noiseless answer to tick one."""
    x, y, z = par
    a, b, c, f = bits
    l = (1-x)*(1-y if a else y)
    r = x*(1-y if b else y)
    m, n = (1-z if c else z), (1-z if f else z)
    return l*m, r*n, l+r, (1-x)*m+x*n


def lower(u, v):
    if 2*min(u, v) <= max(u, v):
        return (u+v)/36
    if 9*min(u, v) == 7*max(u, v):
        return (u+v)/128
    assert u == v
    return F(0)


def finite_profiles():
    j = J(P, R)
    assert F(1, 128) < j.lo < j.hi < F(7834, 10**6)
    for par in A, B:
        for pat in product((0, 1), repeat=4):
            x, y, b, q = table(par, pat)
            a = x+y
            lo = lower(x,y)
            # cost >= c * J by a nonnegative rational multiplier
            c = a*F(125,36) if lo == a/36 else a if lo else F(0)
            if par == A:
                assert c >= F(4,5)*(b-F(3,8))
                assert lo >= (b-F(3,8))/160
                assert lo >= (b-F(3,8))/160 + (F(8,3)*a - F(16,15)*(b-F(3,8)) - q)/1000
                assert lo >= (a/128 if pat[0] == pat[1] else (b-F(3,8))/120)
            else:
                assert c >= 2*(a-F(3,8)*b)
                assert lo >= (a-F(3,8)*b)/64
    print('16 fixed profiles x 2 orders, exact support and immediate-link planes OK')
    print('J =',fmt(j.lo), 'nats; allowed deficit =', fmt(TOL))
    print('fixed rational tilt (display truncated):', fmt((fair(F(1,320))+F(79,800)*j).hi))
    print('fully balanced lower:',fmt(F(1,1280)), 'B lower:',fmt(F(15,16384)))
    assert (fair(F(1,320))+F(79,800)*j).hi < TOL < F(1,1280) < F(15,16384)

def shapes():
    """Every pointwise deterministic response tree. This is not a policy search."""
    inputs = tuple(h for n in range(3) for h in product((0,1), repeat=n))
    pairs = tuple(combinations(BITS,2))
    rootpairs = tuple((h,k) for h,k in pairs if h[0]!=k[0])
    doubles = tuple((h,k) for h,k in combinations(rootpairs,2) if set(h).isdisjoint(k))
    counters = [0]*3
    for values in product((0,1), repeat=7):
        rule = dict(zip(inputs,values))
        agr = {h:tuple(h[t] == rule[h[:t]] for t in range(3)) for h in BITS}
        assert sorted(sum(v) for v in agr.values()) == [0,1,1,1,2,2,2,3]
        for par in (A,B):
            def path(h):
                z = F(1)
                for yes,p in zip(agr[h],par):
                    z *= 1-p if yes else p
                return z
            p = {h:path(h) for h in BITS}
            assert sum(p.values()) == 1
            for h,k in pairs:
                a = p[h]+p[k]
                lo = lower(p[h],p[k])
                if h[0]==k[0]:
                    if h[1]==k[1]:
                        assert lo >= a/36
                    else:
                        b = sum(p[g] for g in BITS if g[0]==h[0])
                        assert lo >= (a-F(2,5)*b)/36
                    counters[0]+=1
                else:
                    g,l = (h,k) if agr[h][0] else (k,h)
                    i,j,c,d = agr[g][1],agr[l][1],agr[g][2],agr[l][2]
                    u,v,b,z = table(par,(i,j,c,d))
                    assert (u,v)==(p[g],p[l])
                    assert b == sum(p[m] for m in BITS if m[:2] in (g[:2],l[:2]))
                    if par == A and rule[(1,)]==rule[(0,)]:
                        assert lo >= (a/128 if h[1]==k[1] else (b-F(3,8))/120)
                    if par == A and all(rule[(w,0)]==rule[(w,1)] for w in (0,1)):
                        assert z == sum(p[m] for m in BITS if m[2]==(h if m[0]==h[0] else k)[2])
                    counters[1]+=1
            if par == A:
                for (h,k),(g,l) in doubles:
                    a = p[h]+p[k]+p[g]+p[l]
                    assert lower(p[h],p[k])+lower(p[g],p[l]) >= (a-F(33,80))/36
                    counters[2]+=1
    # Two-read bottleneck, before the third outcome is known.
    for par in A,B:
        x,y,_ = par
        for i,j,k in product((0,1), repeat=3):
            digits=(k,j)
            gram2={(u,v):(1-x if i==u else x)*(1-y if digits[u]==v else y)
                   for u,v in product((0,1),repeat=2)}
            assert sum(gram2.values())==1
            for h,l in combinations(gram2,2):
                s,t=gram2[h],gram2[l]
                assert s+t<=F(2,5) or 2*min(s,t)<=max(s,t)
    assert (HALF-F(2,5))/36-F(1,72)**2 > F(183,100000)
    print('128 binary truth profiles: (late, early, disjoint early pairs A) =', counters)


def near_shapes():
    L, H = F(249,1000), F(251,1000)
    v = (L,P,H)
    hits = [0,0]
    for x,y,z in product(v,repeat=3):
        par=x,y,z
        face,alpha,beta,cost,u,w,k = tilt(par)
        weights(par,face,alpha.lo,beta.lo)
        j,h = J(x,y), J(x,z)
        d,e=D(x,y),D(x,z)
        for pat in product((0,1),repeat=4):
            l,r,b,_ = table(par,pat)
            a = l+r
            i,n,c,s = pat
            if 1+i+c==n+s:
                assert (a,b) in {(d*z,d),(d*(1-z),d),(e*y,y),(e*(1-y),1-y)}
                expected = j if b==d else h
                expected.close(fair((l-r)/(l+r)))
                hits[0] += 1
            else:
                assert 2*min(l,r) <= max(l,r) and a>F(3,100)
                assert (a*u+b*w+k).hi < F(1,1200)
                hits[1] += 1
    print('27 cube grid triples x 16 profile rows (matched, unmatched) =', hits)


# Piecewise constant densities. Each row is (lower endpoint, upper endpoint,
# joint density). Endpoints, path masses, and every Bayes update are Fractions.
PRIOR = ((F(0),F(1),F(1)),)


def mass(mu):
    return sum((b-a)*p for a,b,p in mu)


def quantile(mu,q):
    target = mass(mu)*q
    for a,b,p in mu:
        if target <= (b-a)*p:
            return a+target/p
        target -= (b-a)*p
    raise AssertionError


def member(x,windows):
    return any(a<=x<b for a,b in windows)


def merge_intervals(xs):
    win = []
    for a,b in xs:
        if a==b:
            continue
        if win and a==win[-1][1]:
            win[-1]=(win[-1][0],b)
        else:
            win.append((a,b))
    assert len(win) in (1,2)
    return tuple(win)


def ask(mu,windows,bit,noise):
    out = []
    edge = {t for w in windows for t in w}
    for a,b,p in mu:
        cuts = sorted({a,b}|{x for x in edge if a<x<b})
        for lo,hi in zip(cuts,cuts[1:]):
            q = p*(1-noise if member(lo,windows)==bit else noise)
            assert q>0
            out.append((lo,hi,q))
    return tuple(out)


def add_mu(left,right):
    bounds=sorted({x for a,b,p in left+right for x in (a,b)})
    def level(mu,x):
        return next(p for a,b,p in mu if a<=x<b)
    return tuple((a,b,level(left,a)+level(right,a)) for a,b in zip(bounds,bounds[1:]))


def gram(mu,w):
    bins = []
    t = F(0)
    for half in (1,0):
        for name in TYPES:
            q = t+w[name]/2
            bins.append((half,name,quantile(mu,t),quantile(mu,q)))
            t = q
    assert t==1
    def window(h):
        def choose(half,name):
            if not h:
                return half==1
            if len(h)==1:
                return name=='3+' if h[0]==half else name!='3-'
            return name=='2+' if h[0]==half else name!='2-'
        return merge_intervals((lo,hi) for half,name,lo,hi in bins if choose(half,name))
    return {h:window(h) for h in ((),(0,),(1,),(0,1),(1,1))}


def trial(mu,par,face,a,b):
    w=weights(par,face,a,b)
    commands = gram(mu,w)
    h0 = {():mu}
    for tick,noise in enumerate(par):
        out = {}
        for name,parent in h0.items():
            if name not in commands:
                assert len(name)==2 and name[1]==0
                commands[name] = ((F(0),quantile(parent,HALF)),)
            for coin in (0,1):
                out[name+(coin,)] = ask(parent,commands[name],coin,noise)
        h0=out
    assert len(h0)==8
    for h in h0:
        s = a/2 if h in (TARGET,MERGED) else (b-a)/2 if h[1] else (1-b)/4
        assert mass(h0[h])==s*mass(mu)
    l,r = h0[TARGET],h0[MERGED]
    aligned = sorted({p for m in (l,r) for u,v,x in m for p in (u,v)})
    loss = Box(0)
    for u,v in zip(aligned,aligned[1:]):
        p,q = (next(x for i,j,x in m if i<=u<j) for m in (l,r))
        loss = loss + (v-u)*(p+q)/mass(mu)*fair((p-q)/(p+q))
    # This independently uses the actual two path densities, not the plane.
    loss = loss + a*ln(4*a)+(b-a)*ln(4*(b-a))+(1-b)*ln(2*(1-b))
    h0[TARGET] = add_mu(l,r)
    del h0[MERGED]
    assert tuple(sorted(h0))==tuple(sorted(NAMES))
    assert sum(mass(t) for t in h0.values())==mass(mu)
    return h0, commands, loss


def verify_case(par):
    f,a,b,c,u,v,w=tilt(par)
    tabled,_,loss = trial(PRIOR,par,f,a.lo,b.lo)
    assert (loss-c).hi < F(1, 1<<180)
    assert loss.hi>=c.lo
    print('tilt',tuple(map(str,par)),f,'pair',fmt(a.lo),'both prefix',fmt(b.lo),
          'optimum',fmt(c.lo),'nats (gap < 2^-180 on rational replay)')
    assert c.hi < F(1,1000)
    return c


def fixed_trial():
    data,commands,risk=trial(PRIOR,A,'A',F(319,1280),F(319,640))
    assert commands[0,] != commands[1,]
    assert any(commands[j,0] != commands[j,1] for j in (0,1))
    assert risk.hi<F(778389, 10**9)<TOL
    risk.close(fair(F(1,320))+F(79,800)*J(P,R))
    print('fixed menu:', '; '.join((''.join(map(str,h)) or '*')+':'+
          '+'.join(f'[{a},{b})' for a,b in commands[h]) for h in sorted(commands,key=lambda g:(len(g),g))))
    print('seven actual state probabilities:', [str(mass(data[h])) for h in sorted(data)])
    # Fourth real measurement uses the compressed, inherited posterior only.
    med = {h:quantile(t,HALF) for h,t in data.items()}
    assert len(set(med.values()))>=2
    y = {h+(w,):ask(t,((F(0),med[h]),),w,P) for h,t in data.items() for w in (0,1)}
    assert all(mass(m)==mass(data[h[:3]])/2 for h,m in y.items())
    # Negative control: overwrite *only* the merger's median with another label's.
    wrong = next(m for h,m in sorted(med.items()) if m!=med[TARGET])
    branch=data[TARGET]
    z=mass(ask(branch,((F(0),wrong),),1,P))/mass(branch)
    assert med[TARGET]==HALF and wrong==F(7369,10080) and z==F(1037,1740)
    assert mass(branch)*(z-HALF)**2 > F(22957,10**7) > TOL
    print('fourth read: 14 states, 7/7 balanced; swapped merger median',
          str(med[TARGET]),'->',str(wrong),'reply',str(z),
          'excess at least',fmt(mass(branch)*(z-HALF)**2))
    for par in (A,B):
        words = tuple(tuple(map(int,format(i^(i>>1),'03b'))) for i in range(8))
        menus = [merge_intervals((F(i,8),F(i+1,8)) for i,h in enumerate(words) if h[t])
                 for t in range(3)]
        for h in BITS:
            mu=PRIOR
            for W,p,j in zip(menus,par,h):
                mu=ask(mu,W,j,p)
            assert mass(mu)==F(1,8)
    print('preset Gray control: two windows maximum; 8 equiprobable paths both orders')


def coupled():
    # Nominal odds 3 and 1537/512. No reset at the first boundary.
    m=2
    n=8**m
    t=3*m
    D0=(4*2049)**3
    eta=F(1,8192*n*t*D0*m*m)
    theta=F(1,(2048*n*D0*m)**2)
    assert gcd(3,1537)==1
    p=F(512,2049)
    delta=F(1,1<<68)
    assert 0<delta<eta and 8*m*eta**2<theta
    assert 2*t*eta<F(1,2*D0)
    assert F(1,2048*n*D0*m)+48*m*D0**2*theta+t*eta < F(1,1024*n)
    nominal={3**u*1537**v*512**(3-v) for u,v in product(range(4),repeat=2)}
    assert len(nominal)==16
    params=((P,P+delta,P),(p,p,p-delta))
    current={():PRIOR}
    total=Box(0)
    opt=Box(0)
    for ix,par in enumerate(params):
        face,a,b,cost,*_=tilt(par)
        opt=opt+cost
        previous=current
        current={}
        for old,mu in previous.items():
            states,_,risk=trial(mu,par,face,a.lo,b.lo)
            assert risk.lo>0
            total=total+mass(mu)*risk
            current.update({old+key:value for key,value in states.items()})
        assert len(current)==7**(ix+1)
        assert sum(map(mass,current.values())) == 1
    assert F(0)<opt.lo<=total.hi<theta
    assert (total-opt).hi<F(1,1<<180)
    # Alternate arbitrary-precision check: the global 49-label likelihood
    # integrates exactly to one pointwise, even after merging distinct paths.
    points=sorted({s for mu in current.values() for i,j,x in mu for s in (i,j)})
    assert len(points)-1==56
    for a in points[:-1]:
        assert sum(next(q for i,j,q in mu if i<=a<j) for mu in current.values())==1
    print('shared latent 1 -> 7 -> 49,',len(points)-1,'atoms; delta 2^-68, theta',theta)
    print('optimum nats times 2^136 =',fmt(opt.lo*(1<<136),10),
          '; replay total gap < 2^-180')


def log_ratio(x):
    """Range reduction before evaluating the likelihood logarithm."""
    assert x>0
    k=0
    while x>F(3,2):
        x/=2
        k+=1
    while x<F(3,4):
        x*=2
        k-=1
    return ln(x)+k*ln(2)


def frozen_score(design, observed, a, b, face):
    """Freeze everything including the decoder; change just the physical channel."""
    nom, menu, _ = trial(PRIOR,design,face,a,b)
    states={():PRIOR}
    for noise in observed:
        states={h+(y,):ask(mu,menu[h],y,noise) for h,mu in states.items() for y in (0,1)}
    states[TARGET]=add_mu(states[TARGET],states[MERGED])
    del states[MERGED]
    score=Box(0)
    for h,rows in states.items():
        assert len(rows)==len(nom[h])
        for (c,d,px),(l,u,nx) in zip(rows,nom[h]):
            assert (c,d)==(l,u)
            score=score+px*(d-c)*log_ratio(nx/mass(nom[h]))
    return sum(fair(1-2*p) for p in observed) - score


def gray(r,s):
    return r*ln(r/s)+(1-r)*ln((1-r)/(1-s))


def robust():
    narrow=(F(288,1000),F(30004,100000))
    v=[frozen_score(A,(P,P,r),F(319,1280),F(319,640),'A') for r in narrow]
    assert max(z.hi for z in v)<TOL
    assert v[0].hi<F(76334,10**8) and v[1].hi<F(77960,10**8)
    assert all(gray(r,R).hi<TOL for r in narrow)
    print('unrecalibrated narrow A endpoints',*(fmt(z.lo) for z in v))
    eps=F(183,100000)
    # Broad uncertainty. Single rational design, no random choice based on r.
    ca=F(27833,100000)
    g=[frozen_score((P,P,ca),(P,P,r),P,HALF,'A') for r in (P,R)]
    bgray = [gray(r,F(11,40)) for r in (P,R)]
    assert max(z.hi for z in g+bgray)<eps
    assert F(179322,10**8)<g[0].lo and g[0].hi<F(179323,10**8)
    assert F(179705,10**8)<g[1].lo and g[1].hi<F(179706,10**8)
    assert bgray[0].hi<F(1599,10**6) and bgray[1].hi<F(1540,10**6)
    m=F(7,25)
    chord=F(2,5)*fair(1-2*P)+F(3,5)*fair(1-2*R)-fair(1-2*m)
    k=F(1,338)
    assert (m-P)**2/(2*D(P,m)**2)==k
    assert J(P,m).lo>k
    low=chord+k/8-k*k
    assert chord.lo > F(116273141,78125000000)
    assert low.lo>eps
    print('unknown [1/4,3/10] A balanced design s=27833/100000, worst endpoints',
          *(fmt(z.lo) for z in g))
    print('B lower: chord at 7/25 + tilted plane',fmt(low.lo),'; Gray at 11/40',
          *(fmt(z.lo) for z in bgray))
    # Dual and primal brackets from rational designs, no floating optimizer in proof.
    for order,s in (('A',F(27833065,10**8)),('B',F(27937972,10**8)),
                    ('8',F(27476428,10**8))):
        w=(s-P)/(R-P)
        lower=(1-w)*fair(1-2*P)+w*fair(1-2*R)-fair(1-2*s)
        if order=='8':
            worst=max(gray(r,s).hi for r in (P,R))
        else:
            par=lambda z:(P,P,z) if order=='A' else (P,z,P)
            f,a,b,l,*_=tilt(par(s))
            assert f==order
            lower=lower+l
            worst=max(frozen_score(par(s),par(r),a.lo,b.lo,f).hi for r in (P,R))
        assert 0<=worst-lower.lo<F(1,10**8)
        bracket = (lower.lo*10**10//1,-(-worst*10**10//1))
        assert bracket == {'A':(17948635, 17948637),'B':(18694305,18694307),
                            '8':(15691934,15691939)}[order]
        print('minimax',order,'bracket scaled 1e10 (floor,ceil)',
              lower.lo*10**10//1,-(-worst*10**10//1))

def main():
    finite_profiles()
    shapes()
    near_shapes()
    fixed_trial()
    assert verify_case(A).hi<TOL<verify_case(B).lo
    a=verify_case((P,P,F(251,1000)))
    b=verify_case((P,F(251,1000),P))
    assert b.lo-a.hi > J(P,F(251,1000)).hi/40
    coupled()
    robust()
    print('PASS: exact rational path algebra and outward log/exp enclosures; no hardware.')


if __name__ == '__main__':
    main()
