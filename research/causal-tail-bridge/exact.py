"""Independent exact checks. No user data, models, or third-party libraries."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from json import dumps

if not __debug__:
    raise SystemExit("run without -O")

BITS=(0,1)
Z=range(4)
K=512
S=(160,96,0,0)
L=(128,128,128,0)
H=(120,256,512,128)


def mass(i,truth,z,y,device):
    """Conditional P(pilot_i=y | T=truth,Z=z)."""
    u=(z & 1) ^ ((z>>1)*i if device=="F" else 0)
    confidence=Q(4+i,16)*(2*u-1)
    p=Q(1,2)+confidence if y else Q(1,4)-confidence/3
    prior=Q(5,16)
    return (Q(1 if y else 3,4) *
            (p/prior if truth else (1-p)/(1-prior)))


def source(device):
    prior=Q(5,16)
    law={}
    for t,z,y in product(BITS,Z,product(BITS,repeat=2)):
        law[t,z,y]=((prior if t else 1-prior)/4 *
                    mass(0,t,z,y[0],device)*mass(1,t,z,y[1],device))
    assert len(law)==32 and min(law.values())>0 and sum(law.values())==1
    return law


def integral(x):
    assert x.denominator==1
    return int(x)


def row(law,i,plans,decode):
    r=c=p=q=0
    for (truth,z,Y),prob in law.items():
        f=plans[Y[i]]
        buy=len(f)==4
        report=decode[f[z if buy else 0]]
        cost=12+16*i+16*buy
        r+=prob*(report!=truth)
        c+=prob*cost/64
        p+=prob*(cost>12)
        q+=prob*(cost>28)
    return tuple(integral(a*K) for a in (r,c,p,q))


def exhaustive(device):
    law=source(device)
    maps=tuple(product(BITS,repeat=2))
    # A STOP rewrites one constant terminal name. A BUY maps all
    # four possible measurements to arbitrary terminal names.
    slots=tuple(product(BITS,repeat=1))+tuple(product(BITS,repeat=4))
    bank_scores={}
    for dec,plan,i in product(maps,product(slots,repeat=2),BITS):
        bank_scores[i,plan,dec]=row(law,i,plan,dec)
    arrays=set()
    count=0
    for dec,table in product(maps,product(slots,repeat=2)):
        first={(i,w):bank_scores[i,tuple(table[t] for t in w),dec]
               for i,w in product(BITS,maps)}
        for action,rewrite in product(maps,product(maps,repeat=2)):
            profiles=[first[action[b],rewrite[b]] for b in BITS]
            for entrance in maps:
                arrays.add(tuple(profiles[b] for b in entrance))
                count+=1
    assert count==331776
    possibilities={x for pair in arrays for x in pair}
    for x in possibilities:
        assert any(all(a<=b for a,b in zip(y,x)) for y in (S,L,H))
    for x,y in product((S,L,H),repeat=2):
        assert ((x,y) in arrays)==(device=="G" or {x,y}!={L,H})
    return possibilities,arrays,count


def tiny():
    f,arr,n=exhaustive("F")
    g,arrg,m=exhaustive("G")
    assert f==g and n==m
    # Paid thresholds are strict: an equality at 28 does NOT overrun.
    witnesses=[]
    for (r,c,p,q),(h,_,_,_) in arr:
        assert r>=120 and h>=120
        assert r>=160 or p>=128
        if r<128 or (h<128 and r<160):
            assert p==512 and q>=128
        witnesses.append((r+4*h+20*q,4*r+11*h+20*p,4*r+c+12*h))
    assert tuple(min(v) for v in zip(*witnesses))==(80*8,245*8,272*8)
    hard=min(max(0,r-128,h-120) for (r,c,p,q),(h,_,_,_) in arr if q==0)
    assert hard==8
    pure=((L,L),(H,H),(S,H))
    assert set(pure)<=arr
    marks=[Q(0),Q(1,80),Q(1,40),Q(1,10),Q(1,5),Q(11,20),Q(1),Q(2)]
    table=[]
    for d in marks:
        one=min(Q(4,5),4*d)
        alllevels=min(one,(4*d+Q(1,5))/3)
        exact=min(one,Q(1,20))
        expected=[max(Q(0),Q(4,5)-4*d),max(Q(0),Q(4,5)-4*d,Q(11,15)-4*d/3),
                  max(Q(3,4),Q(4,5)-4*d)]
        for t,y in enumerate((one,alllevels,exact)):
            mix=(Q(4,5)-y,y,Q(1,5))
            assert min(mix)>=0 and sum(mix)==1
            errors=[tuple(sum(a*pair[i][r] for a,pair in zip(mix,pure))-target[r]
                          for r in range(4)) for i,target in enumerate((L,H))]
            assert max(e[0] for e in errors)==8*expected[t]
            assert errors[0][3]<=K*d
            if t>=1:
                assert max(max(e[2:]) for e in errors)<=K*d
            if t==2:
                assert max(e[1] for e in errors)<=0
        table.append(dict(delta=str(d),errors=[str(q/64) for q in expected]))
    return dict(worlds=32,each_machines=n,distinct_rows=len(f),arrays_F=len(arr),
                arrays_G=len(arrg),hard_det=str(Q(hard,K)),points=table)


def paired_receipts():
    # Complete suffix trajectories, including the physical names.
    # The machine never sees T or the unused Y or unbought Z.
    law=source("F")
    def profiles(swap):
        combined=defaultdict(Q)
        receipt=[]
        cap=[]
        for j in BITS:
            seen=defaultdict(Q)
            charges=defaultdict(Q)
            for mode,w in enumerate((Q(1,2),Q(9,20),Q(1,20))):
                for (t,z,pilot),prob in law.items():
                    i=int(mode!=0)
                    tag=j^swap
                    y=pilot[i]
                    order=int(y and tag==i)
                    out=((z&1)^((z>>1)*i)^(mode==2)) if order else 0
                    fee=12+16*i+16*order
                    # initial name=tag, post-pilot name=order, final name=out.
                    carried=(mode,tag,i,y,order,z if order else -1,out,t,fee)
                    combined[carried]+=w*prob/2
                    seen[t,out]+=w*prob
                    charges[fee]+=w*prob
            assert sum(seen.values())==1
            assert sum(v for (t,o),v in seen.items() if o!=t)==Q(18,64)
            assert sum(v*k for k,v in charges.items())==22
            receipt.append((seen,charges))
            cap.append(sum(p for c,p in charges.items() if c>(28,44)[j]))
        return combined,receipt,cap
    c,r,w=profiles(0)
    a,s,v=profiles(1)
    assert c==a and sum(c.values())==1
    assert r[0][0]==r[1][0]==s[0][0]==s[1][0]
    assert w==[0,0] and v==[Q(1,8),0]
    assert r[0][1]=={12:Q(3,8),28:Q(5,8)}
    assert r[1][1]=={12:Q(1,2),28:Q(3,8),44:Q(1,8)}
    return dict(equal_untyped_trajectory_atoms=len(c),
                equal_each_risk='18/64',equal_each_mean='22/64',
                first_cap_exceed=['0','1/8'])

def risk(t):
    return (32-3*t+t*t)/128


def price(t):
    return (3-2*t)/32


def cost(t):
    return (1+t)/4


def sign_check():
    tests=0
    for k in range(1,7):
        for W in range(k+1,9):
            n=min(2*k,W)
            g,e=divmod(W-1,k)
            ell=g+(e!=0)
            for i,j in product(range(n),repeat=2):
                t,u=Q(i,n-1),Q(j,n-1)
                for skip in range(ell+1):
                    for ill in range(ell+1-skip):
                        for nozero in BITS:
                            s,f=Q(skip,ell),Q(ill,ell)
                            d=Q(nozero,4)
                            m=1 if nozero else s+f
                            mi=m if i==j else 1
                            A=risk(u)+s/16+f/32+7*d/32
                            C=cost(u)-s/16
                            L=A-risk(t)+price(t)*(C-cost(t))
                            r=1-s if j>i else Q(0)
                            D=max(0,u-t)
                            assert L>=(u-t)**2/128+Q(m,32)
                            assert mi<=32*L + 2*k*(128*(A-risk(t))+4*r*D)
                            assert mi<=512*k*k*L
                            if not r:
                                assert mi<=256*k*(A-risk(t))
                            tests+=1
    return tests


def ceiling(x):
    return -(-x.numerator//x.denominator)


def grid(W,k,delta):
    rho=Q(W-k,W)
    x=rho/k
    z=min(delta/x,k)
    n=min(2*k,W)
    base=set(range(0,n,8))
    M=0
    if z>=64:
        M=ceiling(Q(14*k,z))
        base.update(range(n-M,n))
    h=len(base)
    assert h<=k and 2*h<=n
    omission=Q(n-k,n-h)
    assert omission<=2*rho
    # Each non-core address occurs in precisely k-h of these cyclic sets.
    pool=sorted(set(range(n))-base)
    counts=[0]*n
    for start in range(n-h):
        for j in range(k-h):
            counts[pool[(start+j)%(n-h)]]+=1
    assert all(counts[i]==(0 if i in base else k-h) for i in range(n))
    # Everything below concerns the replacement conditioned on omission.
    for i in pool:
        j=i-i%8
        t=Q(i,n-1)
        low=Q(j,n-1)
        assert j in base and j<i and i-j<=7
        high=t
        b=Q(0)
        if M:
            a=min(8*((i+M+7)//8),n-1)
            assert a in base and M<=a-i<=M+7
            high=Q(a,n-1)
            b=Q(i-j,a-j)
            assert 2*k*b<=z
        assert (1-b)*cost(low)+b*cost(high)<=cost(t)
        err=omission*((1-b)*risk(low)+b*risk(high)-risk(t))
        assert err>=0 and err*(1+z)<=22*x
        assert omission*b<=delta
        if M:
            assert err==omission*(t-low)*(high-t)/128
            assert err*32*z<=77*x
        else:
            assert err*64<=21*x
    return len(pool),int(M>0)


def constructive():
    pairs={(w,k) for w in range(2,10) for k in range(1,w)}
    for k in [16,63,64,65,129,256]:
        pairs.update((v,k) for v in [k+1,k+k//2,2*k,5*k])
    tests=branches=omissions=0
    for W,k in sorted(pairs):
        x=Q(W-k,W*k)
        tolerances={Q(0),Q(1),Q(2),x/2,x,63*x,64*x,65*x,x*k}
        for d in sorted(tolerances):
            rows,large=grid(W,k,d)
            tests+=1
            branches+=large
            omissions+=rows
    return dict(pairs=len(pairs),designs=tests,rare_branch_designs=branches,
                omitted_cases=omissions)


if __name__=="__main__":
    print(dumps(dict(binary=tiny(),swap=paired_receipts(),moments=sign_check(),
                     construction=constructive()),indent=2,sort_keys=True))
