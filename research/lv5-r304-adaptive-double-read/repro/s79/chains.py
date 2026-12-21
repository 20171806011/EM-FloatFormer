"""R304 79. Reconstruct marginal prefixes and the three-pass reporting channel.

Use ordered ranks and actual times of first reports as the elementary
events. Audit the contexts, unconditional and early masses, and both
directions of the entropy transfers in verify.py. No optimization step.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path
import json
import verify as V

if not __debug__:
    raise RuntimeError('enable assertions')

S = 10**11
R = 10080*512*55
assert (V.S,V.R0,V.U,V.CS) == (S,R,2*R*S,10**6)
assert tuple(V.SURVIVAL) == (100,35,8,0)
ROLES = 'PBRAXTUMNDI'
FORMS = {(1,2):'P',(2,2):'BR',(2,6):'XX',(2,8):'AA',
         (3,228):'TMD',(3,78):'UNI'}


def bit(v,j):
    return v>>j & 1


def pack(bits):
    return sum(x<<j for j,x in enumerate(bits))


@lru_cache(None)
def order(n,j):
    # A specified subset of j ranks out of n precedes the target.
    # The target is early iff at least j+1 out of all n+1 ranks
    # lie below the median. The ordered permutation is independent
    # of this binomial variable.
    a=Q(R,(n+1)*comb(n,j))
    b=a*sum(comb(n+1,h) for h in range(j+1,n+2))/2**(n+1)
    assert 0<=b<=a and a.denominator==b.denominator==1
    return int(a),int(b)


def subtract(a,b):
    return (a[0]-b[0],a[1]-b[1])


def charge(weights,mass):
    p,e=mass
    assert 0<=e<=p
    return weights[0]*(p-e)+weights[1]*e


def arrivals(x):
    # 0,1,2 denote the first pass on which a zero is marked.
    # 3 is the never-marked symbol. Weights have denominator 100.
    return ((3,100),) if x else ((0,65),(1,27),(2,8))


def channel(x,main,late,exact):
    d=len(main)
    L=len(late)
    result=defaultdict(lambda:[0,0])
    def add(ctx,p,k):
        r,e=p
        assert 0<=e<=r
        if r*k:
            result[ctx][0]+=r*k
            result[ctx][1]+=e*k
    # Include the target's mark time and the independent mark time of
    # every initially observed bit. The mark of the target itself is
    # not a predictor. Extra observations are used only at the end.
    for marks in product(*(arrivals(y) for y in (x,*main))):
        times,weights=zip(*marks)
        wt=prod(weights)*100**(2-d)
        for h in range(min(3,times[0]+1)):
            for J in range(1<<d):
                p=order(d,J.bit_count())
                if h==2 and J+1==1<<d:
                    assert all((t>2)==bool(y) for t,y in zip(times[1:],main))
                    z=pack(main)
                    for i,y in enumerate(late):
                        n=d+i+1
                        q=order(n,n)
                        add((h,J,n+1,z),subtract(p,q),wt)
                        z=z*2+y
                        p=q
                    q=order(d+L+2,d+L+2) if exact else (0,0)
                    add((h,J,d+L+2,z),subtract(p,q),wt)
                else:
                    sig=pack(int(t<h or (t==h and bit(J,i)))
                             for i,t in enumerate(times[1:]))
                    add((h,J,0,sig),p,wt)
    return dict(result)


def reports():
    count=rows=0
    for d in range(3):
        for length in range(7-d):
            n=length+d
            for allbits in product((0,1),repeat=n+1):
                x=allbits[0]
                main=allbits[1:1+d]
                aux=allbits[1+d:]
                for exact in (False,True):
                    quota=order(n+2,n+2) if exact else (0,0)
                    ref=channel(x,main,aux,exact)
                    actual=V.templates(x,main,aux,quota[0])
                    trace={ctx:[p,e] for ctx,p,e in actual}
                    assert len(actual)==len(trace) and trace==ref
                    for stage in range(3):
                        weight=(100 if x else (100,35,8)[stage])*100**2
                        for i in (0,1):
                            total=sum(t[i] for k,t in ref.items() if k[0]==stage)
                            total+=quota[i]*weight*(stage==2)
                            assert total==order(0,0)[i]*weight
                    count+=1
                    rows+=len(actual)
    print('PASS first-report times, observation tuples, visible contexts',count,rows)


def response(t,x,u,v):
    if t=='P':return x
    if t=='B':return x*(1-u)
    if t=='R':return (1-x)*u
    if t=='A':return x*u
    if t=='X':return x^u
    if t in 'TU':return u if not x else v^int(t=='U')
    if t in 'MN':return x if not u else v^int(t=='N')
    if t in 'DI':return v if not u else x^int(t=='I')
    assert t=='-'
    return u


def observations():
    out={}
    for t in ROLES+'-':
        table={}
        for a,c in product((0,1),repeat=2):
            if a and t=='P':continue
            if c and t not in 'TUMNDI':continue
            pair=tuple(response(t,x,a,c) for x in (0,1))
            l,r=pair
            # Label of a partial observation, its cost to complete,
            # the first physical bit, possible selector supplement.
            if t=='-':
                fact=(None,2,None,())
            elif t in 'TU':
                assert l==a and r==c^int(t=='U')
                fact=(a,2,a,(c,))
            else:
                labels=set()
                for y in (0,1):
                    p,q=(response(t,x,a,y) for x in (0,1))
                    labels.add((p!=q)*(1+2*p))
                quick,=labels
                assert quick==(l^r)*(1+2*l)
                fact=(quick,1 if quick else 2,a,())
            assert table.setdefault(pair,fact)==fact
        out[t]=table
    return out


OBS=observations()

def group(s):
    if s in 'ARID':return 0
    if s in 'TU':return 1
    assert s in 'PBXMN'
    return 2


@lru_cache(None)
def share(s,label=-1,units=2):
    # Return the fraction sent with denominator S, separately for
    # late and early targets. A unilateral recipient may take half.
    assert units in (1,2)
    if label<0:
        if s=='-':
            a=Z[28]+(units==2)*Z[1600]
            early=Z[1889]+(units==2)*Z[1890]
        else:
            i=ROLES.index(s)
            a=Z[1+group(s)]+Z[1603+9*i]
            early=Z[1891+i]
        pair=(a,a+early)
    else:
        def full(start,j):
            for i in (0,1):
                for stage in range(3):
                    change=Z[1705+92*stage+j] if stage<2 else 0
                    yield start+change+i*Z[1902+92*stage+j]
        if s=='-':
            assert 0<=label<2
            a=full(Z[29+label],label)
            b=full(Z[1601+label],2+label)
            pair=tuple(x+(units==2)*y for x,y in zip(a,b))
        else:
            i=ROLES.index(s)
            base=Z[4+8*group(s)+label]+Z[1604+9*i+label]
            pair=tuple(full(base,4+8*i+label))
    assert min(pair)>=0
    # Keep a factor two in the numerator here. It is canceled by
    # the mean over the two directions in the prefix audit.
    return tuple(units*q for q in pair)


def keep(d,m,y,reciprocal,rc,sole):
    letters=FORMS[d,m]
    a=[2*S]*2
    c=[2*S]*6
    if rc:
        aa=share('-',units=1+sole)
        cc=share('-',bit(m,y),units=1+sole)
        a=[x-(2-sole)*t for x,t in zip(a,aa)]
        c=[x-(2-sole)*t for x,t in zip(c,cc)]
    for j in reciprocal:
        low=bit(m,y&~(1<<j))
        high=bit(m,y|(1<<j))
        h=bit(y,j)+2*low+4*high
        a=[x-t for x,t in zip(a,share(letters[j]))]
        c=[x-t for x,t in zip(c,share(letters[j],h))]
    assert min(a+c)>=0
    return tuple(a),tuple(c)


def prefix(sequence,ordinary,tables,variant,rates):
    # Each entry is a single column of a fixed-length array of events.
    # The observed bits, and only those bits, enter the context.
    result=[]
    def push(ctx,part):
        p=charge(rates,part)
        assert p%2==0
        result.append((ctx,p//2))
    prev=0
    h=0
    for k,j in enumerate(sequence+ordinary):
        (l,r),(quick,width,_,_)=tables[j]
        final=order(h+width,h+width)
        if j in ordinary:
            push((prev,None),subtract(order(h,h),final))
        else:
            mid=order(h+1,h+1)
            if k==0 and variant==1:
                # First rank too late, second rank too late or early.
                push((0,None),order(2,0))
                push((0,tables[sequence[1]][1][0]),order(2,1))
            else:
                push((prev,None),subtract(order(h,h),mid))
            one=quick if tables[j][1][3] else int(quick!=0)
            push((2*prev+one,None),subtract(mid,final))
        prev+=(2*l+r)<<(2*j)
        h+=width
    push((prev,None),order(h,h))
    return result


@lru_cache(2048)
def recipients(d,rev,tag,whole,host,x,y,b,e):
    ans=[]
    for j,s in enumerate(rev):
        if s=='-' and not bit(tag,j):
            continue
        a=share(s,units=1+bit(whole,j) if s=='-' else 2)
        label=x+2*bit(b,j)+4*bit(e,j)
        for J in range(1<<d):
            if bit(J,j):continue
            weight=charge(a,order(d-1,J.bit_count()))
            assert weight%2==0
            ans.append((bit(y,j),y&J,weight//2))
            if host and j==int(d==3):
                assert s!='-'
                # The postponed bit is charged without early adjustments.
                term=share(s,label)[2]*order(d-1,J.bit_count())[0]
                assert term%2==0
                ans.append((bit(y,j),(y&~(1<<j),x,b,e),term//2))
    return ans


def rate_audit(job,reciprocal):
    key,name,rc,tag,_,variant,stamp,whole,sole,rev,host,blocked=job
    d,m,u=key[:3]
    assert pack(int(t!='-') for t in rev)==u
    assert tag&u==0 and whole&~tag==0
    rows=V.scalars75(key,rc,sole,rev,whole,-1)
    retained=[]
    for y in range(1<<d):
        a,c=keep(d,m,y,reciprocal,rc,sole)
        assert c==rows[y]
        retained.append(a)
    assert len(set(retained))==1
    for j,s in enumerate(rev):
        if s=='-' and not bit(tag,j):
            continue
        rows=V.scalars75(key,rc,sole,rev,whole,j)
        if s=='-':
            assert rows==[share('-',h,1+bit(whole,j)) for h in range(2)]
        else:
            assert rows==[share(s,h) for h in range(8)]
    return retained[0]

def audit(cfg):
    global Z
    Z=cfg['master']
    assert len(Z)==2179 and V.FORMS==FORMS
    assert Z[0]==Z[1599]==0
    V.init_local([Q(i,S) for i in Z],*map(Q,V.PARAMS),cfg['pairs'],2,4,1)
    seen=set()
    columns=total=entries=physical=0
    for job in V.jobs(set(cfg['groups']),set(cfg['layout'])):
        key,name,rc,tag,_,variant,stamp,whole,sole,rev,host,blocked=job
        d,m,u=key[:3]
        priority=sorted(range(d),key=lambda j:(d==3 and j!=1,j))
        recip=[j for j in priority if rev[j]!='-']
        normal=[j for j in priority if rev[j]=='-']
        total+=1
        hold=rate_audit(job,recip)
        delayed=V.is_delayed(key,rc,stamp)
        extra=V.exact67(key,rc,stamp,variant,sole,blocked)
        n=len(recip)+sum(t in 'TU' for t in rev)-(variant==2)
        expected=R if delayed else order(n+2,n+2)[0] if sole and not blocked else 0
        assert extra==expected and 0<=n<=6
        # None of the omitted fields affect the marginal rows or
        # physical hints. Test the transfer rates and final reserved
        # mass above on every job, including repeated shapes.
        shape=(d,m,rc,tag,variant,whole,sole,rev,host)
        if shape in seen: continue
        seen.add(shape)
        for pairs in product(*(OBS[t] for t in rev)):
            b=pack(x for x,_ in pairs)
            e=pack(y for _,y in pairs)
            tables=[(p,OBS[t][p]) for p,t in zip(pairs,rev)]
            hints=[tables[j][1][2] for j in recip]
            tail=[h for j in recip for h in tables[j][1][3]]
            if variant==2 and hints[0]!=hints[1]:
                assert not V.feasible(key,(0,0,b,e),variant,rev)
                continue
            if variant==2:
                del hints[1]
            both=variant==1 or (not variant and len(hints)==1 and tail)
            split=2 if both else 1
            observations=hints+tail
            assert n==len(observations)
            assert V.physical(key,rev,b,e,variant)==(
                tuple(observations[:split]),tuple(observations[split:]))
            physical+=1
            ahead=prefix(recip,normal,tables,variant,hold)
            for x,y in product(range(2),range(1<<d)):
                z=x,y,b,e
                assert V.feasible(key,z,variant,rev)
                actual=list(V.ilayers(key,z,V.RATES,rc,tag,variant,stamp,
                                     whole,sole,rev,host,blocked,extra))
                ref=[(x,ctx,t) for ctx,t in ahead]
                ref.extend(recipients(d,rev,tag,whole,host,x,y,b,e))
                assert actual==ref,(name,z,ref,actual)
                entries+=len(actual)
                columns+=1
    assert total==17782
    print('PASS transfer rates and final reservations',total)
    print('PASS physical observations',physical)
    print('PASS marginal shapes, columns, prefix entries',len(seen),columns,entries)


if __name__=='__main__':
    reports()
    audit(json.loads((Path(__file__).parent/'master.json').read_bytes()))
