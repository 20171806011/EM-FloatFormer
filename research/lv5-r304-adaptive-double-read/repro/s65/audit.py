"""Exact local checks for R304 supplement 65.
The trial Gibbs correction may use floats. Only the integer test can pass a star.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import groupby
from math import prod,log,isqrt
from pathlib import Path
import json
import sys

if not __debug__:raise RuntimeError('run without -O')
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'s64'))
import verify as ref
old=ref.old
q,Q,r,R,D=old.q,old.Q,old.r,old.R,old.D
ceil=old.ceil
LOWC=F('1.13035317857')
assert LOWC**2<=old.P
FAKE=(1,1,0)
# Gates and marginal bounds from 29, in thousandths.
GATES={(1,2):(188,203,133,190,56,113,476),
       (2,2):(126,201,23,169,0,113,469),
       (2,8):(115,150,2,64,53,113,326),
       (2,6):(223,272,196,283,45,113,668),
       (3,228):(128,236,26,227,0,113,566),
       (3,78):(184,280,115,310,0,113,690)}
UNIT=10**10
ROWS={}

def gate(d,m):
    if d==2:
        m%=16
        if m==4:m=2
    return d,m

def role(d,m,j):
    if d==2 and m%16==6:return 'X'
    return ref.role(d,m,j)

def allowed(case):
    d,m,nei=case
    if gate(d,m) not in GATES:return False
    for i,tag in enumerate(nei):
        if tag==FAKE:continue
        if gate(*tag[:2]) not in GATES:return False
        a,b=role(*tag),role(d,m,i)
        if (a,b) not in ref.PAIRS:return False
        if a=='A' and b in 'RUNI' or b=='A' and a in 'RUNI':return False
    return True

def matchings(items,via):
    if not items:
        yield ()
        return
    x,*rest=items
    yield from matchings(rest,via)
    for y in rest:
        if via[x]==via[y]:continue
        for tail in matchings([v for v in rest if v!=y],via):
            yield ((x,y),)+tail

def split_patterns(case):
    d,m,nei=case
    dd=tuple(u for u,h,t in nei)
    kinds=tuple(0 if u==3 else 1 if h<16 else 2 if h<32 else 4 if h==50 else 3 for u,h,t in nei)
    # Slot numbers are local to the middle vertex. Only synthetic leaves
    # can coincide again after an address has been split.
    via=[]
    can=[]
    weights=[]
    for j,(u,h,t) in enumerate(nei):
        for slot in range(u):
            if slot==t:continue
            via.append(j)
            can.append(u==3 or u==2 and
                       (h<16 and d!=2 or h in (20,22,24,50) and t==1))
            weights.append(8 if u==2 and 32<=h<48 else 6//(u-1))
    neg=0
    for ix,(pattern,mult,ids,stages) in enumerate(old.patterns(dd,kinds)):
        good=ref.interior(case,pattern)
        yield ix,pattern,mult,ids,stages,good
        a=[j for j,y in enumerate(pattern) if can[j] and pattern.count(y)==1]
        for matches in matchings(a,via):
            if not matches:continue
            neg-=1
            cols=list(pattern)
            inner=good
            for i,j in matches:
                cols[j]=cols[i]
                if dd[via[i]]==2 or dd[via[j]]==2:inner=False
            # Rebuild the real entropy weights and the local truth words.
            labs=list(dict.fromkeys(cols))
            w=[24-sum(weights)]+[sum(v for v,b in zip(weights,cols) if b==a) for a in labs]
            assert min(w)>0 and sum(w)==24
            order=sorted(range(len(w)),key=w.__getitem__)
            blocks=[(r,1<<len(list(g))) for r,g in groupby(w[i] for i in order)]
            perm=[order.index(0)]+[order.index(labs.index(a)+1) for a in cols]
            words=[sum(((v>>j)&1)<<i for i,j in enumerate(perm)) for v in range(1<<len(w))]
            # Retain the synthetic labels in the conserved transfers.
            yield neg,pattern,mult,words,blocks,inner

def plan(case):
    d,m,nei=case
    keep=[j for j,t in enumerate(nei) if t!=FAKE]
    drop=[j for j,t in enumerate(nei) if t==FAKE]
    wp=old.vertex_power(nei)
    queue=sorted(keep,key=lambda j:(nei[j][0],-wp[j]))
    blocks=[(4*w,1<<len(list(g))) for w,g in groupby(wp[j] for j in queue)]
    if drop:blocks.append((0,1<<len(drop)))
    order=[sum(((i>>j)&1)<<s for j,s in enumerate(queue+drop))for i in range(1<<d)]
    return keep,drop,order,blocks

@lru_cache(None)
def partial(d,m,mask,x,y):
    # Bound the fourth power of the local factor in exp(3U) before
    # multiplying the table entries. A root with a leaf is not type C.
    assert d in (2,3) and mask < (1<<d)-1
    s=F(mask.bit_count(),d)
    b=F(1,4)
    change=sum(F(y.bit_count()-d*(y>>j&1),d-1) for j in range(d) if mask>>j&1)
    a=24*(x+b*change)
    t=24*s*(x^(m>>y&1))
    h=12*(1-s)
    assert all(v.denominator==1 for v in (a,t,h))
    z=(Q if a>=0 else q)**int(a)*R**int(t)*(1+R**2)**int(h)/old.P**12
    v=isqrt(isqrt(z.numerator*D**4//z.denominator))+1
    assert v**4*z.denominator>=z.numerator*D**4
    return v


@lru_cache(None)
def lower(n,l,t):
    return LOWC**n*Q**(-l)*(R if t<0 else r)**t

def rowval(op,z,f,e,ext,types):
    # A lower bound for a test whose expectation is at most zero.
    h,*a=op
    if h=='m':
        i,j=a
        assert 0<=i<len(z) and f[i]!=None and 0<=j<7
        p,s,t=z[i],f[i],e[i]
        l,u,v,w,x,y,c=GATES[gate(*types[i])]
        return F((l-1000*p,1000*p-u,v-1000*s,1000*s-w,x-1000*t,
                  1000*t-y,1000*(p+s+t)-c)[j],1000)
    if h in ('mi','ma','mi2','ma2'):
        i,=a
        vec=ext if h[-1]=='2' else z
        assert 0<=i<len(vec)
        return F(115,1000)-vec[i] if h[1]=='i' else vec[i]-F(283,1000)
    if h=='del':
        mask,bits=a
        assert 0<mask<(1<<len(z)) and 0<=bits<(1<<mask.bit_count())
        n=l=t=0
        for i,v in enumerate(z):
            if not mask>>i&1:continue
            if (bits>>n)&1!=v:return -1
            n+=1
            l+=v
            if f[i]!=None:t-=e[i]
        return lower(n,l,t)-1
    if h=='mer':
        i,j,v=a
        assert 0<i<len(z) and 0<j<len(z) and i!=j and v in (0,1)
        assert f[i]!=None
        return lower(1,z[i],-e[i])-1 if z[i]==z[j]^v else -1
    if h=='sub':
        j,v=a
        assert 0<=j<len(ext) and v in (0,1)
        return lower(1,z[0],-e[0])-1 if z[0]==ext[j]^v else -1
    if h in ('P','p','r'):
        i,=a
        assert 0<i<len(z) and f[i]!=None
        b=z[0]^z[i]
        t=(b-e[i] if h!='p' else 0)+(b-e[0] if h!='r' else 0)
    elif h=='const':
        i,b=a
        assert 0<=i<len(z) and f[i]!=None and b in (0,1)
        t=(b^z[i])-e[i]
    else:
        assert h=='new'
        i,j,m=a
        assert 0<j<i<len(z) and 0<=m<16
        t=(z[0]^((m>>(z[i]+2*z[j]))&1))-e[0]
    return lower(0,0,t)-1

def penalty(case,rows,x,word,y):
    if not rows:return D
    d,m,nei=case
    types=[(d,m)]+[(u,h) for u,h,j in nei]
    z=[x]+[y>>i&1 for i in range(d)]
    ext=[word>>i&1 for i in range(1,1+sum(u-1 for u,h,t in nei))]
    f=[m>>y&1]
    off=0
    for u,h,j in nei:
        w=x<<j
        for a in range(u):
            if a!=j:
                w+=ext[off]<<a
                off+=1
        f.append(None if h==1 else h>>w&1)
    e=[None if b==None else a^b for a,b in zip(z,f)]
    val=sum(v*rowval(op,z,f,e,ext,types) for op,v in rows)
    return old.expbound(F(-3*val,UNIT))

def merge(st):
    out=[]
    for a,b in st:
        if out and out[-1][0]==a:out[-1]=(a,b*out[-1][1])
        else:out.append((a,b))
    return out

def eliminate(vals,st):
    last=8
    for w,n in st:
        if w:
            vals=[old.upper(x,last,w) for x in vals]
            vals=[sum(vals[i:i+n]) for i in range(0,len(vals),n)]
            last=w
        else:vals=[max(vals[i:i+n]) for i in range(0,len(vals),n)]
    assert len(vals)==1 and last==st[-1][0]
    return vals[0]

def corrected(case,vec,order,words,steps):
    d,m,nei=case
    dd=tuple(u for u,h,j in nei)
    powers=[]
    for z in words:
        x,t=old.chunks(dd)[z]
        bits=[a%(1<<(u-1)) for a,u in zip(t,dd)]
        powers.extend(old.power0(bits,y,d,m,nei) for y in order)
    fx=words.index(1)<<d
    assert fx>0 and fx&(fx-1)==0
    for i,p in enumerate(powers):
        assert words[i>>d]&1==int(bool(i&fx)) and p==powers[i^fx]
    u=[log(v/D)/3 for v in vec]
    h=old.propose259(u,steps,fx,powers)
    assert len(h)==len(vec) and all(type(v)==int and v==h[i^fx] for i,v in enumerate(h))
    a=[-(-v*old.expshift(s,p,int(bool(i&fx)))//D) for i,(v,s,p) in enumerate(zip(vec,h,powers))]
    return eliminate(a,steps)

def check(case):
    d,m,nei=case
    dd=tuple(u for u,h,j in nei)
    keep,drop,order,blocks=plan(case)
    mask=sum(1<<i for i in keep)
    root=old.root(d,m) if not drop else [[partial(d,m,mask,x,y) for y in range(1<<d)] for x in range(2)]
    cache={}
    peaks={}
    totals=[0]*4
    extra=used=fused=0
    scale=D**len(keep)
    for ix,pat,mult,words,stages,inner in split_patterns(case):
        if ix<0:fused+=1
        tables=[old.terms(d,m,j,nei[j],mult[j]) for j in keep]
        memo=cache.setdefault(tuple(mult[j] for j in keep),{})
        # The factor in this cache is an upper bound for exp(3U)
        # before adding the scalar and the centre-dependent corrections.
        for word in words:
            if word in memo:continue
            x,t=old.chunks(dd)[word]
            tabs=[tab[t[j]] for tab,j in zip(tables,keep)]
            memo[word]=[-(-root[x][y]*prod(a[y] for a in tabs)//scale) for y in order]
        w=stages[-1][0]
        steps=merge(blocks+stages)
        sc=ref.adjust(ref.charge(nei,pat),w)
        choices=[(2,3)] if drop else [(1,2),(0,int(not inner))]
        v0=None
        for kind,h in choices:
            totals[h]+=1
            cap=limit(h,len(drop),case,ix)
            rows=ROWS.get((kind,case,ix),[])
            used+=len(rows)
            if rows:
                vec=[-(-v*penalty(case,rows,word&1,word,y)//D)
                     for word in words for y,v in zip(order,memo[word])]
                v=eliminate(vec,steps)
            else:
                if v0 is None:v0=eliminate([v for word in words for v in memo[word]],steps)
                v=v0
            bound=-(-v*sc//D)
            if kind==0 and not ref.within(bound,w,cap):
                if not rows:vec=[v for word in words for v in memo[word]]
                v=corrected(case,vec,order,words,steps)
                extra+=1
                bound=-(-v*sc//D)
            assert ref.within(bound,w,cap),(case,ix,h,w,bound,cap,len(rows))
            # Keep the largest certified numerator for each final weight.
            key=h,len(drop),w
            peaks[key]=max(peaks.get(key,0),bound)
    return totals,fused,extra,used,peaks

B,A,U,V,D0=map(F,('0.998540','1.000881','1.01384','1.01287','1.00939'))
RHO=A/B
NSTAR=35

def limit(h,n,case,ix):
    if h==0:return B
    if h==1:return A
    d,m,nei=case
    if h==2:
        m0=d+(sum(t[0]==2 for t in nei) if d<=2 else 0)
        assert 1<=m0<=4
        return B*V/RHO**m0
    assert n in (1,2,3)
    return B*U**n/RHO**int(d==2)

def count_bound():
    assert B<1<A<D0 and U>1 and V>=RHO**5
    assert D0**2*old.P>=(1+Q*Q)*(1+R*R)
    assert D0<=B*U
    factor=B**NSTAR*(D0/B)*max(U*V*V,U*U*V)
    assert factor<1
    print('N <',NSTAR,'s, ratio x 10^12 <=',ceil(factor*10**12))


def initialise(data):
    ref.initialise(data)
    ROWS.clear()
    for t,d,m,nei,ix,rows in data['rows']:
        key=t,(d,m,tuple(map(tuple,nei))),ix
        assert key not in ROWS
        assert all(type(w)==int and w>0 for op,w in rows)
        ROWS[key]=rows

def verify(data,workers=1):
    jobs=list(filter(allowed,old.tasks()))
    if workers>1:
        import multiprocessing as mp
        with mp.Pool(workers,initializer=initialise,initargs=(data,)) as pool:
            ans=pool.map(check,jobs,chunksize=8)
    else:
        initialise(data)
        ans=map(check,jobs)
    total=[0]*4
    peak={}
    aliases=corrections=used=0
    for counts,n,ng,nw,peaks in ans:
        total=[a+b for a,b in zip(total,counts)]
        aliases+=n
        corrections+=ng
        used+=nw
        for key,v in peaks.items():peak[key]=max(v,peak.get(key,0))
    print('stars, classes, aliases, corrections, multipliers',len(jobs),*total,aliases,corrections,used)
    assert len(jobs)==1404 and sum(total)==91495 and aliases==28014
    assert used==sum(len(row[-1])for row in data['rows'])
    for h in range(4):
        print('class',h,sorted((n,w,v) for (k,n,w),v in peak.items() if k==h))
    print('PASS',len(data['edge']),len(data['cross']),len(data['rows']),used)
    count_bound()
if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('costs.json').read_text(encoding='utf-8'))
    verify(data,int(sys.argv[1]) if len(sys.argv)>1 else 1)
