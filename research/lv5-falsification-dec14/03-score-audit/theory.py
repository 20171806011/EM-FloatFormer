"""Frozen likelihood and interval arithmetic. Standard library, no fitted parameters."""
from bisect import bisect_right
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from math import comb, isqrt, prod

R = 10**9
SCALE = 10**15
T = Q(194,273)
P = Q(2,9), Q(8,39), Q(2,7)
ODDS = tuple((1-p)/p for p in P)
HALF = Q(1,2)
A = Q(9,28)
RUNS = {"C":2048, "X":2048, "H":16384, "Y":4096, "N":4096}
PROTOCOL = "123e60a724f9aae6d211e1540f03efe02d0e6f6c568a6cdc1820cb21c266e53e"
SCHEMA = "voltage-paired-synthetic-v1"


def encode(ob):
    return (json.dumps(ob, separators=(",",":"), sort_keys=True, allow_nan=False)+"\n").encode("ascii")


def digest(blob):
    return sha256(blob).hexdigest()


def token(ob):
    return digest(encode(ob))


def need(ok, code):
    if not ok:
        raise ValueError(code)


def paths(n):
    return ["".join(r) for r in product("01", repeat=n)]


def likelihood(x, path, commands):
    return prod((1-p if (x<c)==(y=="1") else p) for p,c,y in zip(P,commands,path))


def cdf_half(path, commands):
    # Independent exact posterior median from all executed commands.
    cuts = sorted(set([Q(0),Q(1),*commands]))
    pieces = [(x,y,likelihood(x,path,commands)) for x,y in zip(cuts,cuts[1:])]
    remainder = sum((b-a)*r for a,b,r in pieces)/2
    for a,b,r in pieces:
        if remainder <= (b-a)*r:
            return a+remainder/r
        remainder -= (b-a)*r
    raise ValueError("median")


def action(arm, pre):
    if arm=="S" or not pre:
        return HALF
    if len(pre)==1:
        return A if (arm=="F") == (pre=="1") else 1-A
    return cdf_half(pre,[HALF,action(arm,pre[0])])


ACTION = {(a,h):action(a,h) for a in "FWS" for k in range(3) for h in paths(k)}
CUTS = sorted(set(ACTION.values()))
START = [Q(0),*CUTS]
LENGTH = [b-a for a,b in zip(START,CUTS+[Q(1)])]
# Local truth in billionths. Cut belongs to its right cell, with no float comparison.
BARRIER = [-(int((-c*R)//1)) for c in CUTS]


def cell(x):
    return bisect_right(BARRIER,x)


def testbit(j,c):
    return int(START[j]<c)


def outward_log(q):
    # Decimal ln is correctly rounded; enclose every integer log first.
    # The elementary bounds are formed as exact rationals after this step.
    with localcontext() as ctx:
        ctx.prec=65
        eps=Q(1,10**60)
        def ilog(n):
            need(0<n<10**80,"log input range")
            a=Q(Decimal(n).ln())
            return a-eps,a+eps
        a,b=ilog(q.numerator); c,d=ilog(q.denominator); l,h=ilog(2)
        vals=[u/v for u in (a-d,b-c) for v in (l,h)]
        return min(vals),max(vals)


@lru_cache(maxsize=None)
def log(q):
    if q==1:
        return 0,0
    l,h=outward_log(Q(q))
    return (l*SCALE)//1,-((-h*SCALE)//1)


def ideal_table():
    result={}
    for arm in "FWS":
        gain=Q(0)
        for seq in paths(3):
            e=ENTRY[arm,seq]
            for w,y in zip(LENGTH,e["likelihood"]):
                lo,hi=log(y/e["norm"])
                gain+=w*y*(lo+hi)/2
        result[arm]=round(float(gain/SCALE),11)
    return result


def ratio_entry(arm,seq):
    cmds=[ACTION[arm,seq[:i]] for i in range(3)]
    lik=[likelihood(x,seq,cmds) for x in START]
    norm=sum(x*y for x,y in zip(LENGTH,lik))
    if arm=="F":
        need(norm==Q(1,8),"F normalizer")
    if arm=="W":
        need(norm==(T if seq[0]==seq[1] else 1-T)/4,"W normalizer")
    density=[v/norm for v in lik]
    need(sum(x*y for x,y in zip(density,LENGTH))==1,"normalization")
    return {"commands":list(map(str,cmds)), "density":list(map(str,density)),
            "likelihood":lik,"logs":[log(v) for v in density],"norm":norm,
            "ratio":density}


ENTRY={(a,h):ratio_entry(a,h) for a in "FWS" for h in paths(3)}
IDEAL=ideal_table()
MODEL={}
for (a,h),e in ENTRY.items():
    for b in (0,1):
        MODEL[a,b,h,"V"] = {"arm":a,"cache":b,"label":h,"commands":e["commands"],
                             "cells":list(map(str,START)),"density":e["density"]}


def control(arm,cache,reply,err):
    # For either cached old name enumerate feasible pairs of old half bits.
    pair={}
    for x,z in product(range(2),repeat=2):
        if (x if arm=="R" else x^z) != cache:
            continue
        good = (z if arm=="R" else x)==0
        pair[x,z] = 1-err if good==(reply=="1") else err
    need(sum(pair.values())==1,"control norm")
    return [[str(sum(m for key,m in pair.items() if key[i]==b)) for b in range(2)] for i in range(2)]


for a,b,h,t in product("RX",range(2),"01","YN"):
    MODEL[a,b,h,t]={"arm":a,"cache":b,"label":h,"mode":t,"commands":["1/2"],
                    "marginals":control(a,b,h,Q(1,4) if t=="Y" else Q(0))}
CATALOG=token([MODEL[k] for k in sorted(MODEL)])
MODEL_ID={k:token(v) for k,v in MODEL.items()}
WIDTH=log(T/(1-T)*prod(ODDS)**2)[1]
W_RX=log(Q(27))[1]
CENTER=log(4*T*(1-T))   # 2(B+C/2)
ZTERM={i:log(2*(T if i else 1-T)) for i in [0,1]}


def joint_table(f,w):
    agree=w[0]==w[1]
    out=[]
    for j in range(len(START)):
        d=ENTRY["F",f]["ratio"][j]/ENTRY["W",w]["ratio"][j]
        k=Q(1)
        for i in range(3):
            ew=(testbit(j,ACTION["W",w[:i]])!=int(w[i]))
            ef=(testbit(j,ACTION["F",f[:i]])!=int(f[i]))
            k*=ODDS[i]**(ew-ef)
        need(d==k*2*(T if agree else 1-T),"paired density ledger")
        out.append((log(d),log(k)))
    return out


JOINT={(f,w):joint_table(f,w) for f in paths(3) for w in paths(3)}


def interval(values):
    return min(v[0] for v in values),max(v[1] for v in values)


def fm(q,up=False):
    k=Q(q)*10**10
    return int(-(-k//1) if up else k//1)/10**10


def enclosure(values):
    n=len(values)
    return [fm(Q(sum(x for x,_ in values),n*SCALE)),fm(Q(sum(y for _,y in values),n*SCALE),True)]


def eb(values,width,threshold,center):
    # outward rational in units of SCALE per bit.
    n=len(values)
    need(n>1,"EB denominator")
    m=sum(x for x,y in values)
    u=sum(y for x,y in values)
    def numerator(c,d):
        return Q(sum(max((x*d-c)**2,(y*d-c)**2) for x,y in values),d*d)
    v=min(numerator(m,n),max(numerator(a,2) for a in center))/(n-1)
    # ln(40) < 3.688879454113937; use correct upward integer arithmetic.
    with localcontext() as ctx:
        ctx.prec=65
        ln40=Q(Decimal(40).ln())+Q(1,10**60)
    rad=2*v*ln40/n
    root=isqrt(rad.numerator//rad.denominator)+1
    lb=(Q(m,n)-root-7*width*ln40/(3*(n-1)))/SCALE
    label="LOWER_CLEAR" if lb>threshold else ("MEAN_BELOW" if Q(u,n*SCALE)<=threshold else "INCONCLUSIVE")
    return {"n":n,"mean_bounds":enclosure(values),"variance_upper":fm(v/SCALE**2,True),
            "lower_floor":fm(lb),"threshold":float(threshold),"test":label}


def upper_tail_le(n,k,a,b):
    """Exactly Pr(Bin(n,a/b)>=k) <= 1/400 using an integer sum.
    Fast stop by bounding the rest by a geometric series with decreasing ratio.
    """
    if k<=0 or a==b:
        return False
    if k>n or a==0:
        return True
    d=b-a
    term=comb(n,k)*a**k*d**(n-k)
    numer=term; denom=b**n
    while True:
        if 400*numer>denom:
            return False
        if k==n:
            return True
        r=(n-k)*a; s=(k+1)*d
        if r<s and 400*(numer*(s-r)+term*r) <= denom*(s-r):
            return True
        term=term*r//s
        numer+=term; k+=1


@lru_cache(maxsize=128)
def cp_floor(n,k):
    # Decimal-grid floor bisection. Seed only by a double-precision CDF estimate,
    # then certify the exact neighboring integer ratios (including roots on-grid).
    if k==0:
        return 0
    from math import lgamma,log,log1p,exp
    D=1_000_000
    c=lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1)
    def approx(a):
        p=a/D
        if p>=k/n:
            return False
        term=exp(c+k*log(p)+(n-k)*log1p(-p))
        y=term
        for j in range(k,n):
            term*=((n-j)*p)/((j+1)*(1-p))
            y+=term
            if y>0.0025 or term<1e-18:
                break
        return y<=0.0025
    low=0; high=D
    while high-low>1:
        a=(high+low)//2
        if approx(a):
            low=a
        else:
            high=a
    # If double seed missed, bisect exactly. Floats never decide a gate.
    if upper_tail_le(n,k,low,D) and not upper_tail_le(n,k,high,D):
        return low
    low=0; high=D
    while high-low>1:
        a=(high+low)//2
        if upper_tail_le(n,k,a,D):
            low=a
        else:
            high=a
    return low


def cp(n,k,a,b):
    if not n:
        return {"n":n,"k":k,"interval":None,"inside":False}
    return {"n":n,"k":k,"interval":[cp_floor(n,k)/10**6,(10**6-cp_floor(n,n-k))/10**6],
            "inside":upper_tail_le(n,k,a,100) and upper_tail_le(n,n-k,100-b,100)}
