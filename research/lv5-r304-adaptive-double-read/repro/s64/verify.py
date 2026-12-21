"""R304 supplement 64. Integer upper bounds for reciprocal stars with marked
exceptions. Import the original rational tables and elementary routines from 27.
Run with Python 3.10 or later and assertions enabled.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
import json

if not __debug__:
    raise RuntimeError('run without -O')

sys.path.insert(0,str(Path(__file__).resolve().parents[1] / 's27'))
import reciprocal as old

D=old.D
DEN=10**10
BULK=F(99861,100000)
BORDER=F(100131,100000)
CHI={}
# The following is the mutual table of supplement 31. Dots are candidates.
TABLE="""..------.---
..------...-
--..--.---..
--..--......
----------.-
----------.-
--..--.---..
---.----.-.-
..-.---....-
-.-.----...-
-...........
--..--.---..""".split()
ALPH='PBRAXOTUMNDI'
PAIRS={(ALPH[i],ALPH[j]) for i,row in enumerate(TABLE)
       for j,c in enumerate(row) if c=='.'}
assert all((b,a) in PAIRS for a,b in PAIRS)

def role(d,m,j):
    if d==1:
        return 'P' if m==2 else '-'
    if d==2:
        return {2:'BR',4:'RB',8:'AA'}.get(m%16,'--')[j]
    return {228:'TMD',78:'UNI'}[m][j]


def admitted(item):
    d,m,nei=item
    for u,l in [(d,m)]+[(v,h) for v,h,_ in nei]:
        if u==3 and l not in (78,228):return False
        if u==2 and l%16 not in (2,4,6,7,8):return False
    return True


def interior(item,pat):
    d,m,nei=item
    if m==50 or any(u==2 and h==50 for u,h,j in nei):
        return False
    rev=[role(*v) for v in nei]
    for j,a in enumerate(rev):
        b=role(d,m,j)
        if (a,b) not in PAIRS or (a,b)==('P','P'):
            return False
        for u,v in ((a,b),(b,a)):
            if u=='A' and v not in 'ATD':return False
            if u=='U' and v!='D':return False
            if u=='N' and v not in 'BMD':return False
            if u=='I' and v not in 'RTID':return False
    if m==78 and rev[1:]==['D','D']:return False
    if d!=2:return True
    if m==2 and rev[0]=='P' and rev[1] in 'TD':return False
    if 32<=m<48:
        if m==40 or len(set(pat))==1:return False
        if any(u==2 and 32<=h<48 for u,h,j in nei):return False
    if 16<=m<32 and 32<=nei[1][1]<48:
        if pat[-1] in pat[:-1]:return False
        if m==24 or m==18 and rev[0]!='M' or m==20 and rev[0]!='I':
            return False
    return True


def charge(nei,pat):
    # A 2-hop peer occurs once for every shared middle position.
    groups={}
    p=0
    for u,h,j in nei:
        for i in range(u):
            if i==j:continue
            a=b=0
            if not (u==2 and h in old.sym):
                a,b=j,i
            groups.setdefault(pat[p],[]).append((u,h,a,b))
            p+=1
    assert p==len(pat)
    return sum(CHI.get(tuple(sorted(tags)),0)
               for tags in groups.values() if len(tags)>1)


def reverse(seq):
    return tuple(sorted((u,h,b,a) for u,h,a,b in seq))


def initialise(data):
    assert data['unit']==DEN
    old.E=old.parse()
    old.terms.cache_clear()
    CHI.clear()
    labels=[(t,x,w) for t in old.ix for x in range(2) for w in range(1<<(t[0]-1))]
    n=len(labels)
    assert n==308
    used=set()
    for key,a in data['edge']:
        k,p=divmod(key,n*n)
        i,j=divmod(p,n)
        assert 0<=k<=2 and i<j and key not in used and type(a)==int
        used.add(key)
        for u,v,s in ((i,j,a),(j,i,-a)):
            edge=labels[u],labels[v]
            # Original table bounds T, not its cube root.
            old.E[k][edge]=-(-old.E[k][edge]*old.expbound(F(3*s,DEN))//D)
    for u,v,c in data['cross']:
        a=tuple(map(tuple,u))
        b=tuple(map(tuple,v))
        assert type(c)==int and a<b and b==reverse(a) and a==reverse(b)
        assert a not in CHI and b not in CHI
        CHI[a]=c
        CHI[b]=-c


@lru_cache(None)
def adjust(t,w):
    if not t:return D
    return old.expbound(F(48*t,w*DEN))


def within(val,w,cap):
    return val**w*cap.denominator**48 < cap.numerator**48*D**w

def check(inp):
    d,m,nei=inp
    dd=tuple(g[0]for g in nei)
    other=tuple(0 if u==3 else 1 if h<16 else 2 if h<32 else 4 if h==50 else 3 for u,h,j in nei)
    W=old.root(d,m)
    leaf=old.leafsteps(dd,tuple(old.vertex_power(nei))) if 1 in dd else None
    kw=old.ordering(dd)
    two=old.two_power(nei) if d==2 else None
    scale=D**d
    # Keep the third power of the post-A quantity in the uncorrected scan.
    div=3
    pool={}
    rows={}
    extra=0
    count=[0,0]
    for pat,mult,ids,stages in old.patterns(dd,other):
        p=tuple(old.terms(d,m,j,nei[j],mult[j])for j in range(d))
        if mult not in pool:pool[mult]={}
        memo=pool[mult]
        vals=[]
        for z in ids:
            if z not in memo:
                x,t=old.chunks(dd)[z]
                if d==1:
                    vec=[a*b for a,b in zip(W[x],p[0][t[0]])]
                elif d==2:
                    p0,p1=p[0][t[0]],p[1][t[1]]
                    vec=[a*b*c for a,b,c in zip(W[x],p0,p1)]
                else:
                    p0,p1,p2=p[0][t[0]],p[1][t[1]],p[2][t[2]]
                    vec=[a*b*c*e for a,b,c,e in zip(W[x],p0,p1,p2)]
                if 1 in dd:
                    v=old.first266(vec,leaf,scale)
                elif d==2 and 3 in other:
                    v=old.first254(vec,two,scale)
                elif len(kw)==len(vec):
                    v=-(-sum(vec)//scale)
                else:
                    v=sum(old.upper(sum(old.upper(-(-vec[j]//scale),2,3) for j in g),3,2) for g in kw)
                memo[z]=v
            vals.append(memo[z])
        a=1;b=div
        for w,n in stages:
            vals=[old.upper(v,a*24,b*w) for v in vals]
            vals=[sum(vals[j:j+n]) for j in range(0,len(vals),n)]
            a=w;b=24
        assert len(vals)==1
        v=vals[0]
        good=interior(inp,pat)
        count[int(good)]+=1
        cap=BULK if good else BORDER
        a=adjust(charge(nei,pat),w)
        bound=-(-v*a//D)
        if not within(bound,w,cap):
            v=old.corrected259(d,m,nei,p,W,ids,stages,two)
            extra+=1
            bound=-(-v*a//D)
        assert within(bound,w,cap),(inp,pat,w,bound,good)
        key=good,w
        if key not in rows or bound>rows[key]:rows[key]=bound
    return count,rows,extra


def verify(data,workers=1):
    old.checksets()
    old.isolate()
    old.cycle260()
    old.small()
    jobs=list(filter(admitted,old.tasks()))
    if workers>1:
        import multiprocessing as mp
        with mp.Pool(workers,initializer=initialise,initargs=(data,)) as pool:
            result=pool.map(check,jobs,chunksize=15)
    else:
        initialise(data)
        result=map(check,jobs)
    counts=[0,0]
    peak={}
    corrections=0
    for c,rows,n in result:
        for i in (0,1):counts[i]+=c[i]
        for k,v in rows.items():peak[k]=max(peak.get(k,0),v)
        corrections+=n
    assert len(jobs)==13113 and counts==[121534,10664]
    print('stars, bulk, border, corrections',len(jobs),*counts[::-1],corrections)
    for (good,w),a in sorted(peak.items()):
        print('bulk' if good else 'border',w,a)
    # B^N (A/B)^b with b <= 13s, including entire exceptional components.
    v=2/(1+old.r)*BORDER**13*BULK**(345-13)
    assert v<1
    print('PASS',len(data['edge']),len(data['cross']),old.ceil(v*10**12))


if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('charges.json').read_text(encoding='utf-8'))
    verify(data,int(sys.argv[1]) if len(sys.argv)>1 else 1)
