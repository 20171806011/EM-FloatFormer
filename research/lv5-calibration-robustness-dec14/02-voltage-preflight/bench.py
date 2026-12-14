"""Exact synthetic preflight. Python 3.12 stdlib, no acquisition or input files."""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, exp, isqrt, lgamma, log, log1p, prod

Z = F(0)
O = F(1)
H = F(1,2)
A = F(9,28)
P,Q,R = F(2,9), F(8,39), F(2,7)
D = F(1,100)
S = 2*A
T = F(194,273)
N = 16384
U = F(1,105)
J = (1-2*(P+U))/56
Y = (False,True)
ACTIONS = {}
NORM = {}
CELLS = {}
WEIGHTS = ((1-P)/P, (1-Q)/Q, (1-R)/R)


def pieces(pts):
    p = sorted(set(pts))
    return zip(p,p[1:])


def fmt(x, places=9):
    # Reporting only; tight log intervals use directed integer rounding below.
    return f"{float(x):.{places}f}"


def down(x,k):
    return F(x*k//1,k)


def up(x,k):
    return -down(-x,k)


def ln_unit(x, n=30):
    assert 1 <= x <= 2
    r = (x-1)/(x+1)
    base = 2*sum(r**k/k for k in range(1,2*n,2))
    return base, base+2*r**(2*n+1)/((2*n+1)*(1-r*r))


LN2L,LN2U = ln_unit(F(2))


@cache
def logs(x):
    x = F(x)
    assert x>0
    k=0
    while x>=2:
        k+=1
        x/=2
    while x<1:
        k-=1
        x*=2
    lo,hi = ln_unit(x)
    return down(k+lo/LN2U,10**22), up(k+hi/LN2L,10**22)


def product_intvl(x,y):
    t=[u*v for u in x for v in y]
    return min(t),max(t)


def linear(coeff,ivals):
    s=t=Z
    for c,iv in zip(coeff,ivals,strict=True):
        u,v = sorted((c*iv[0],c*iv[1]))
        s+=u
        t+=v
    return s,t


def midpoint(I):
    return sum(I)/2


B,C,L,M,G = CONSTANTS = tuple(logs(x) for x in (2*(1-T),T/(1-T),*WEIGHTS))
SCALE = 10**12


def bracket(I):
    # Exact outward decimal conversion with twelve digits.
    assert I[0] <= I[1] and I[1]-I[0] < F(1,10**15)
    def dec(z):
        i = int(z*SCALE)
        return f"{'-' if i<0 else ''}{abs(i)//SCALE}.{abs(i)%SCALE:012d}"
    return "[" + dec(down(I[0],SCALE)) + "," + dec(up(I[1],SCALE)) + "]"


def init(arm,h=(),pdf=((Z,O,O),)):
    assert sum((b-a)*w for a,b,w in pdf)==1
    CELLS[arm,h]=pdf
    t=len(h)
    if t==3:
        return
    remain=H
    for a,b,w in pdf:
        if remain<=(b-a)*w:
            c=a+remain/w
            break
        remain-=(b-a)*w
    else:
        raise ValueError("no median")
    if arm=="W" and t==1:
        c=1-c
    if arm=="S":
        c=H
    ACTIONS[arm,h]=c
    for y in Y:
        p=(P,Q,R)[t]
        raw=[(i,j,w*(1-p if (i<c)==y else p))
             for a,b,w in pdf for i,j in pieces([a,b,max(a,min(b,c))])]
        norm=sum((b-a)*w for a,b,w in raw)
        NORM[arm,h+(y,)]=norm
        init(arm,h+(y,),tuple((a,b,w/norm) for a,b,w in raw))


for arm in "FWS":
    init(arm)
THRESH = sorted({Z,O,*ACTIONS.values()})
assert len(THRESH)==13
assert {ACTIONS["F",h] for h in product(Y,repeat=2)}.isdisjoint(
       {ACTIONS["W",h] for h in product(Y,repeat=2)})


def truths(arm,h,x):
    return tuple(x<ACTIONS[arm,h[:i]] for i in range(len(h)))


def errors(arm,h,x):
    return tuple(int(y!=t) for y,t in zip(h,truths(arm,h,x),strict=True))


def density(arm,h,x):
    return next(w for a,b,w in CELLS[arm,h] if a<=x<b)


def ratio(f,w,x):
    return density("F",f,x)/density("W",w,x)


def row_check():
    seen=[]
    assert [ACTIONS["F",(y,)] for y in Y]==[1-A,A]
    assert [ACTIONS["W",(y,)] for y in Y]==[A,1-A]
    for arm in "FWS":
        for i in range(3):
            for h in product(Y,repeat=i):
                y=NORM[arm,h+(True,)]
                if arm != "S":
                    assert y==(T if h[0] else 1-T) if arm=="W" and i==1 else y==H
                print(arm, "".join(str(int(q)) for q in h) or "-", "threshold",
                      ACTIONS[arm,h], "nominal P(+)",y)
    for l,r in pieces(THRESH):
        x=(l+r)/2
        for f in product(Y,repeat=3):
            for w in product(Y,repeat=3):
                ef=errors("F",f,x)
                ew=errors("W",w,x)
                assert ((x<ACTIONS["W",w[:1]])!=w[0]) == ((x<A or x>=1-A) and bool(ew[0]))
                direct=ratio(f,w,x)
                ledger=2*(T if w[0]==w[1] else 1-T)*prod(
                    c**(b-a) for a,b,c in zip(ef,ew,WEIGHTS,strict=True))
                assert direct==ledger
                seen.append(direct)
    R0=prod(WEIGHTS)
    assert min(seen)>=2*(1-T)/R0 and max(seen)<=2*T*R0
    print("density-ratio identity: exact checks",len(seen), "ratios",len(set(seen)),
          "extrema",min(seen),max(seen))
    print("common full-model range in bits",bracket(logs(T/(1-T)*R0**2)))


def rate(model,t,cut,x):
    if model=="nominal":
        return (P,Q,R)[t]
    outer=(x<A or x>=1-A)
    if t==0:
        return P+((D if outer else -D) if model=="corner" else U)
    if t==1:
        # These depend on the *issued command*, not the arm or any past bit.
        u = ((x<H)==(cut==1-A))
        if model=="corner":
            return Q+(-D if u else D)
        assert model=="defect"
        return Q+(-F(1,56) if u else (Z if outer else F(1,20)))
    # Each stage-three command occurs in only one of the two command trees.
    fcuts = {ACTIONS["F",h] for h in product(Y,repeat=2)}
    delta=D if model=="corner" else U
    return R+(delta if cut in fcuts else -delta)


def coupling(a,b,paired):
    if paired:  # equal uniforms per stage, independent across stages
        yield False,False,1-max(a,b)
        yield True,True,min(a,b)
        if a!=b:
            yield a>b,b>a,abs(a-b)
    else:
        for e,k in product(Y,repeat=2):
            yield e,k,(a if e else 1-a)*(b if k else 1-b)


@cache
def paths(x,model,paired):
    def visit(f,w,prob):
        t=len(f)
        if t==3:
            yield f,w,prob
            return
        cf=ACTIONS["F",f]
        cw=ACTIONS["W",w]
        for e,k,mass in coupling(rate(model,t,cf,x),rate(model,t,cw,x),paired):
            yield from visit(f+((x<cf)!=e,),w+((x<cw)!=k,),prob*mass)
    out=tuple(visit((),(),O))
    assert sum(v for _,_,v in out)==1
    return out


def law(model,paired):
    return {((l+r)/2,f,w):(r-l)*mass for l,r in pieces(THRESH)
            for f,w,mass in paths((l+r)/2,model,paired)}


def branch_checks(model,rows):
    replies=defaultdict(F)
    err=defaultdict(F)
    count=defaultdict(F)
    hist=defaultdict(F)
    for (x,f,w),wt in rows.items():
        hist[ratio(f,w,x)]+=wt
        for arm,h in (("F",f),("W",w)):
            for t,z in enumerate(errors(arm,h,x)):
                key=(arm,h[:t])
                replies[key]+=wt*h[t]
                err[key]+=wt*z
                count[key]+=wt
    assert len(count)==14 and sum(hist.values())==1
    maxdiff=max(abs(err[k]/n-(P,Q,R)[len(k[1])]) for k,n in count.items())
    q=[replies[a,(y,)]/count[a,(y,)] for a in "FW" for y in (True,False)]
    assert maxdiff<=D
    assert all(F(47,100)<=p<=F(53,100) for p in q[:2])
    assert F(67,100)<=q[2]<=F(75,100) and F(25,100)<=q[3]<=F(33,100)
    if model=="defect":
        assert q[0]==F(116029,229320) and q[2]==F(164329,229320)
        assert q[1]==1-q[0] and q[3]==1-q[2] and maxdiff==J
        for (a,h),n in count.items():
            expected=(P+U,Q+(J if a=="F" else -J),R+(U if a=="F" else -U))[len(h)]
            assert err[a,h]/n==expected
    if model=="nominal":
        assert q==[H,H,T,1-T] and maxdiff==0
    return hist,q,maxdiff


def moment(hist):
    assert sum(hist.values())==1
    mu=linear(hist.values(),map(logs,hist.keys()))
    sq=linear(hist.values(),(product_intvl(logs(t),logs(t)) for t in hist))
    var=linear([O,-O],[sq,product_intvl(mu,mu)])
    return mu,var


def envelope(model,reach):
    splits=[c+z for c in THRESH for z in (Z,reach,-reach) if 0<=c+z<=1]
    hist=defaultdict(F)
    for l,r in pieces(splits):
        x=(l+r)/2
        xs=[x]+[c for c in THRESH if abs(c-x)<=reach and c<1]
        xs.append(max(Z,x-reach))
        for f,w,v in paths(x,model,True):
            hist[min(ratio(f,w,z) for z in xs)]+=(r-l)*v
    return moment(hist)[0]


def eb(mu,var,n,width):
    # Return downward rational bound. For a finite fixture var is the population
    # variance of the empirical histogram, so divide by n-1 rather than n.
    ln40=logs(40)[1]*LN2U
    var_term=2*max(Z,var[1])*ln40/(n-1)
    root=F(1+isqrt(var_term*SCALE**2//1),SCALE)
    return mu[0]-root-7*width*ln40/(3*(n-1))


def left_numer(k,n,p):
    # Integer numerator of P_p(X<=k) when scaled by p.denominator**n.
    a,b=p.numerator,p.denominator-p.numerator
    assert 0<=k<=n and a>0 and b>0
    m=b**n
    s=m
    for i in range(1,k+1):
        m=m*(n-i+1)*a//(b*i)
        s+=m
    return s


def cp_test(k,n,lo,hi,tail=F(1,400)):
    # CP lower >= lo iff upper tail at lo <= alpha/2; symmetric upper endpoint.
    if k<=0 or k>=n:
        return False
    def ok(j,p):
        return tail.denominator*left_numer(j,n,p)<=tail.numerator*p.denominator**n
    return ok(n-k,1-lo) and ok(k,hi)


def cdf(k,n,p):
    # Display-only CP endpoints, never used for exact comparisons.
    if p<=0: return 1.
    if p>=1: return 0.
    if k>n*p:
        return 1-cdf(n-k-1,n,1-p)
    m=exp(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)+k*log(p)+(n-k)*log1p(-p))
    s=m
    while k and m>s*1e-18:
        m*=k*(1-p)/((n-k+1)*p)
        k-=1
        s+=m
    return s


def cp_interval(k,n):
    def root(j,target):
        lo,hi=0.,1.
        for _ in range(45):
            p=(lo+hi)/2
            if cdf(j,n,p)>target:
                lo=p
            else:
                hi=p
        return (lo+hi)/2
    return root(k-1,0.9975),root(k,0.0025)


def fixture(model,rows,n):
    # Deterministic integer weights by largest remainder; NOT iid or evidence.
    counts={k:n*v//1 for k,v in rows.items()}
    for k in sorted(rows,key=lambda k:(counts[k]-n*rows[k],k))[:n-sum(counts.values())]:
        counts[k]+=1
    assert sum(counts.values())==n
    hist=defaultdict(F)
    for (x,f,w),j in counts.items():
        hist[ratio(f,w,x)]+=F(j,n)
    result=[]
    for arm,y,lo,hi in ((1,True,47,53),(1,False,47,53),(2,True,67,75),(2,False,25,33)):
        m=sum(j for k,j in counts.items() if k[arm][0]==y)
        z=sum(j for k,j in counts.items() if k[arm][0]==y and k[arm][1])
        ok=cp_test(z,m,F(lo,100),F(hi,100))
        assert ok
        a,b=cp_interval(z,m)
        result.append(f"{z}/{m} [{a:.6f},{b:.6f}]")
    mu,var=moment(hist)
    lower=eb(mu,var,n,logs(T/(1-T)*prod(WEIGHTS)**2)[1])
    print("  deterministic fixture: CP inside windows", "; ".join(result))
    print("  score",bracket(mu),"one-sided EB numerical lower (rounded down)",fmt(down(lower,10**8),8))
    if model=="defect":
        assert mu[1]<F(8,100)
    if model=="corner":
        assert lower<F(8,100)
    return lower

def certificates():
    for s,I,k in zip("BCLMN",CONSTANTS,[-788977,1296132,1807354,1954196,1321928]):
        assert k/ F(10**6)<=I[0]<=I[1]<=(k+1)/F(10**6)
        print(s,bracket(I))
    # Verify 16 corner choices against the analytic minimizers at the frozen d.
    best=[]
    for t in (1,0):
        table={}
        for i,j,k in product((-1,1),repeat=3):
            p,u,v=P+i*D,Q+j*D,Q+k*D
            agreement=(1-p)*(1-u)+p*(v if t else 1-v)
            delta=(1-2*p)*(u-v)
            table[i,j,k]=linear([1,agreement,delta,-2*D],[B,C,M,G])
        h=(1 if t else -1,-1,1)
        assert all(table[h][1]<v[0] for k,v in table.items() if k!=h)
        best.append(table[h])
        print("pointwise worst", "outer" if t else "inner", h, bracket(table[h]))
    m=linear([S,1-S],best)
    assert m[0]>F(9,100)
    print("pointwise sharp weighted floor",bracket(m))
    # The change in s is a true prior shift in the within-bin coordinate.
    scrit=(midpoint(best[1])-F(8,100))/(midpoint(best[1])-midpoint(best[0]))
    for s,gtr in [(down(scrit,10**8),True),(up(scrit,10**8),False)]:
        iv=linear([s,1-s],best)
        assert (iv[0]>F(8,100) if gtr else iv[1]<F(8,100))
    print("mass critical for 0.08",fmt(down(scrit,10**8),8),fmt(up(scrit,10**8),8))
    d0=linear([1,T],[B,C])
    dhi=linear([1,T,-D,-D,-D],CONSTANTS)
    dshared=linear([1,T-D*(1-2*Q),-D,-D],[B,C,M,G])
    assert dhi[0]>F(8,100) and dshared[0]>F(9,100)
    print("nominal gap",bracket(d0),"dither-only broad lower",bracket(dhi),
          "same-first lower",bracket(dshared))
    print("uniform-prior derivative per unit outer mass",bracket(linear([-P*(1-2*Q)],[C])))
    return m


def static_and_xor():
    s=defaultdict(F)
    for h in product(Y,repeat=3):
        for a,b,v in CELLS["S",h]:
            s[v]+=(b-a)*v*prod(NORM["S",h[:i]] for i in range(1,4))
    print("static repeated half, fresh nominal bits over prior bin",bracket(moment(s)[0]))
    for p in [F(1,4),Z]:
        hist=defaultdict(F)
        for x,z in product(Y,repeat=2):
            for f,w,h in coupling(p,p,True):
                if not h:
                    continue
                y_rect=z!=f
                y_xor=x!=w
                lamp=x!=z
                rx=1
                rz=1-p if y_rect==z else p
                sx=1-p if y_xor==x else p
                sz=1-p if (y_xor!=lamp)==z else p
                hist[F(rx)*rz/(sx*sz)]+=h/4
        mu,var=moment(hist)
        print("rectangular-XOR, paired p",p,"gap",bracket(mu))
        if p:
            lb=eb(mu,var,4096,logs(27)[1])
            assert lb>H
            print("  4096-row balanced paired fixture EB lower",fmt(down(lb,10**8),8))
        else:
            assert mu==(Z,Z)


def calibration():
    # For any k, at least one one-sided CP requirement fails even at the nearest
    # split. Monotonicity of binomial tails extends this to all k=0,...,1024.
    for p in (P,Q,R):
        n=1024
        k=n*p//1
        assert 40*left_numer(k,n,p+D)>(p+D).denominator**n
        assert 40*left_numer(n-k-1,n,1-p+D)>(1-p+D).denominator**n
    print("calibration CP95 within nominal +/- 0.01: impossible at n=1024 for each p")
    for p in (F(47,100),F(1,2),F(67,100),F(73,100)):
        for n in (3,5,10):
            for k in range(n+1):
                assert F(left_numer(k,n,p),p.denominator**n)==sum(
                    comb(n,j)*p**j*(1-p)**(n-j) for j in range(k+1))
    print("CP threshold arithmetic cross-check: 84 integer tail comparisons")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    print("DESIGN ONLY. Branch order: F+, F-, W+, W-. Labels + and - indicate previous reply.")
    row_check()
    m=certificates()
    for model,paired in (("nominal",True),("nominal",False),("defect",True),("corner",True)):
        rows=law(model,paired)
        hist,q,maxdiff=branch_checks(model,rows)
        mu,var=moment(hist)
        if model=="nominal":
            alt=linear([1,T],[B,C])
        elif model=="defect":
            alt=linear([1,q[2],-2*J,-2*U],[B,C,M,G])
        else:
            alt=m
        assert mu[0]<=alt[1] and mu[1]>=alt[0]
        print(model,"shared_uniform" if paired else "independent",len(rows),"atoms")
        print("  max branch crossover drift",maxdiff,"P(+)",*[str(t) for t in q])
        print("  actual score expectation",bracket(mu),"variance",fmt(midpoint(var)))
        lb=fixture(model,rows,N)
        if model=="nominal" and paired:
            assert lb>F(8,100)
    for model in ("nominal","corner"):
        last=O
        for w in (Z,F(1,2000),F(1,1000),F(1,500),F(1,200),F(1,100)):
            mu=envelope(model,w)
            assert mu[1]<=last
            print("joint interval stress",model,"reach",w,"population lower-field mean",bracket(mu))
            last=mu[0]
    static_and_xor()
    calibration()
    print("PASS: deterministic stress checks only; no measurements or acceptance verdict.")


if __name__=="__main__":
    main()
