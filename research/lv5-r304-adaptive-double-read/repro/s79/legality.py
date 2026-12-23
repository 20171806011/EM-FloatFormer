"""R304 Supplement 79. Check the address and arity rules for all
nonzero row multipliers. Standard library only, keep assertions enabled.

This audit interprets the operation numbers in the published order.
It checks allowable literal substitutions, pin sets and the two-read
budget. The numerical costs are recomputed by the two arithmetic programs.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
import lzma
from pathlib import Path

import verify as V

if not __debug__:
    raise RuntimeError('enable assertions')

ROOT = Path(__file__).resolve().parent

def bit(t,j):
    return (t>>j)&1

def names(job):
    key,_,_,_,_,var,mask,_,_,rev,host,_ = job
    result = list(V.book(key))
    if var == 2:
        result.append(('common',))
    result.extend(V.extend(key,mask))
    result.extend(V.twin_table(key,var,mask))
    result.extend(V.margin_recipes(key,rev))
    if host:
        result.extend(V.helper_recipes(key,rev,var))
    return result


def selected():
    cfg = json.loads((ROOT/'master.json').read_bytes())
    jobs = list(V.jobs(set(cfg['groups']),set(cfg['layout'])))
    by_key = {job[1]:job for job in jobs}
    assert len(by_key)==len(jobs)==17782
    keys = sorted(by_key)
    counts = Counter()
    for i in range(8):
        raw = lzma.decompress((ROOT/('proof-%02d.json.xz'%i)).read_bytes())
        table = json.loads(raw)
        del raw
        assert sorted(table)==keys[i::8]
        for name in keys[i::8]:
            job = by_key[name]
            labels = names(job)
            for pos,w in table[name][1]:
                assert type(w)==type(pos)==int and w>0 and 0<=pos<len(labels)
                op = labels[pos]
                counts[op[0]] += 1
                validate(job,op)
        del table
    assert sum(counts.values())==2076284
    for t in sorted(counts):
        print(t, counts[t])
    print('checked keys, occurrences',len(jobs),sum(counts.values()))

# A root is x. Other inputs from the same bank are a,b. All three
# are distinct when present in one reverse gate. Across gates a,b
# may subsequently be identified. These tables use physical bits.
def gate(s,x,a,b):
    if s=='P':return x
    if s=='B':return x*(1-a)
    if s=='R':return (1-x)*a
    if s=='A':return x*a
    if s=='X':return x^a
    if s=='T':return (1-x)*a+x*b
    if s=='U':return (1-x)*a+x*(1-b)
    if s=='M':return (1-a)*x+a*b
    if s=='N':return (1-a)*x+a*(1-b)
    if s=='D':return (1-a)*b+a*x
    if s=='I':return (1-a)*b+a*(1-x)
    raise AssertionError(s)


def mask(values):
    return sum(z<<i for i,z in enumerate(values))


@lru_cache(None)
def reads(k,m):
    """Find a first address by checking both Shannon restrictions.
    A remaining function may depend essentially on at most one coordinate.
    """
    assert 0<=m<1<<(1<<k)
    if k<=2:
        return True
    def one(first,answer):
        deps = set()
        for t in range(1<<k):
            if bit(t,first)!=answer:
                continue
            for j in range(k):
                if j!=first and bit(m,t)!=bit(m,t^(1<<j)):
                    deps.add(j)
                    if len(deps)>1:
                        return False
        return True
    return any(one(i,0) and one(i,1) for i in range(k))


def primitives():
    # Unary symbols available to a substitution for x are functions of
    # a,b only. For a non-selector the only projected symbol is activity.
    for s in 'PBRAXTUMNDI':
        tables = {}
        t = int(s in 'TU')
        h = int(s in 'PBXMN')
        key = (1,2,1,t,h,2)
        for a,b in product(range(2),repeat=2):
            if (s=='P' and a) or (s not in 'TUMNDI' and b):
                continue
            l,r = (gate(s,x,a,b) for x in (0,1))
            active = l^r
            row = tuple(V.projected(key,0,l,r)[1:])
            if t:
                assert row==(a,b^int(s=='U'))
            else:
                assert row==(active,)
                if s in 'PX':
                    assert active
                else:
                    assert active==(a^int(s in 'BMN'))
                    if active:
                        assert l==int(s in 'RI')
            # The first pin is the physical a. P is virtual zero.
            assert V.priority_bit(key,l,r)==a
            assert V.physical(key,s,l,r,0)[0]==((a,b) if t else (a,))
            # Each double pin uses an injectively determined pair, or
            # an empty event. The count of old ones is a lower bound.
            if t:
                for p,q in product(range(2),repeat=2):
                    expected = p if (a,b)==(p,q^int(s=='U')) else -1
                    assert V.twin_observe((0,0,p,q),l,r,key)==expected
            if not t and not h:
                hit = (s in 'DI' and a==0 and b==1)
                assert V.twin_observe((1,0),l,r,key)==(1 if hit else -1)
                assert not hit or a+b==1
            if s in 'DI':
                assert (l&r)<=b<=(l|r)
            if s=='B':
                assert l==0
            tables[a,b]=l,r
        if s not in 'TUPX':
            # A quiet rewrite first reads a. Inactive: a literal of
            # x, a, b, or any other single address z. Active: old gate.
            for which,inv in product(range(5),range(2)):
                def val(t):
                    x,a,b,z = map(lambda j:bit(t,j),range(4))
                    orig = gate(s,x,a,b)
                    active = gate(s,0,a,b)^gate(s,1,a,b)
                    return orig if active else ((0,x,a,b,z)[which]^inv)
                assert reads(4,mask(val(t) for t in range(16)))
        assert tables
    print('PASS gate projections, quiet replacements and pin events')


@lru_cache(None)
def base(d,removed,j,h):
    # Values 0,1 are constant. Other labels name a surviving same-bank
    # input, possibly complemented. Deletion therefore has no circularity.
    live = set(range(d+1))
    for i,_ in removed:
        live.remove(i)
    for i,literal in removed:
        assert literal in (0,1) or (literal>=2 and i>0 and (literal>>1) in live)
    if j==-1:
        assert h is None
        return
    assert j in live
    if j==0:
        slots,m = h
        assert len(set(slots))==len(slots)
        assert set(slots)<=live-{0} and reads(len(slots),m)
    else:
        # Copying the root or its complement uses a live x. In all
        # other cases we use a constant or a cofactor of an old tree.
        assert h in (0,1,2,3) or (h in (4,5) and 0 in live)


@lru_cache(None)
def pinned(d,idx,vals):
    assert len(set(idx))==len(idx)==len(vals)
    assert all(0<=i<=d for i in idx)
    assert all(u in (0,1) for u in vals)


@lru_cache(None)
def first_pair(d,u):
    return tuple(sorted((i for i in range(d) if bit(u,i)),
                        key=lambda i:(d==3 and i!=1,i))[:2])


def validate(job,op):
    key,_,rc,tag,_,var,mark,inc,mode,rev,host,blocked = job
    d,m,u,t,h,split = key
    kind = op[0]
    if kind=='base':
        base(d,*op[1])
        return
    if kind in ('copy','gate','both','sub','quiet'):
        n = 1+u.bit_count()+t.bit_count()
        f,j = op[1:3]
        if kind!='sub':
            assert 1<=j<=d
        if kind=='gate':
            assert reads(n,f)
        elif kind=='quiet':
            assert 0<=f<2*n+2 and rev[j-1] in 'PBRAXMNDI'
        else:
            # Non-root projected arguments are single literals or
            # constants. None are among the deletable opposite-bank slots.
            assert 2<=f<2*n
            if kind=='both':
                assert 2<=op[3]<2*n
            elif kind=='sub':
                base(d,((0,0),)+j,-1,None)
        return
    if kind=='two_del':
        _,j,i,p = op
        assert 0<=i<d and p in (0,1) and rev[j]!='-'
        assert rev[j]!='P' or p==1
    elif kind=='star_del':
        _,j,p,idx,vals = op
        assert p in (0,1) and rev[j]!='-'
        assert rev[j]!='P' or p==1
        pinned(d,idx,vals)
    elif kind=='twin':
        _,test,idx,vals = op
        pinned(d,idx,vals)
        z,j,*rest = test
        if z==0:
            assert rev[j] in 'TU' and len(rest)==2 and set(rest)<={0,1}
        elif z==1:
            assert rev[j] in 'ARDI' and not rest
        else:
            k,p,q = rest
            assert z==2 and p in (0,1) and q in (0,1) and j!=k
            assert rev[j]!='-' and rev[k]!='-'
            assert rev[j]!='P' or p==1
            assert rev[k]!='P' or q==1
            if p==q:
                assert var==1 and (j,k)==first_pair(d,u)
            # When p != q a shared real address makes the event empty.
            # A required one on the virtual zero is also empty.
    elif kind=='helper':
        _,j,code,sign = op
        assert host and j==int(d==3) and sign in (-1,1)
        assert rev[j] in 'BM' and mark & (9<<j)
        assert 0<=code<1<<(1+3*d) and not bit(code,j+1)
    elif kind=='inhibit':
        j = op[1]
        assert mark & (9<<j) and rev[j] in 'BMN'
    elif kind=='constant':
        j = op[1]
        assert bit(mark,j) and rev[j]=='B'
    elif kind=='common':
        assert var==2 and len(first_pair(d,u))==2
    elif kind=='box':
        _,j,k,v = op
        s = rev[j] if j>=0 else V.FORMS[d,m][0]
        assert j>=-1 and s!='-' and v==V.BOUND[s][k]
    elif kind=='wire':
        _,j,s,side = op
        assert rev[j]==s and s in 'TUMNBDI' and side in (0,1)
    elif kind=='role':
        _,i,j = op
        assert rev[j] in ('TU','TU','PBXMN','ARDI','ARDI')[i]
    elif kind=='pr':
        assert split in (-1,0,1)
        assert op[1]==0 or (op[1]==1 and split>=0 and u)
    else:
        assert kind=='marg' and 0<=op[1]<4 and 0<=op[2]<=d

# Account for all edge transfers twice, first as directed payments,
# then by the arithmetic program. A unit below is 1/(2*10**11).
def payments(cfg):
    import secondary as S
    from itertools import combinations
    S.init(cfg)
    Z = cfg['master']
    coefs = {(i,j):Z[31+k] for k,(i,j) in enumerate(combinations(range(24),2))}
    total = 0

    def mark(s,j,mask):
        if bit(mask,j):
            assert s=='B'
            return 'S'
        if bit(mask,j+3):
            assert s in 'MN'
            return 'D'
        return '-'

    def directed(s,l,t,h,u,v,deferred):
        # Positive entries indexed by sorted pairs are assigned to the
        # smaller endpoint. Every directed payment is subtracted in reverse.
        z = 0
        a,b = l+8*V.rtype(s),h+8*V.rtype(t)
        if a<b:
            z += coefs[a,b]
        if (s,l)<(t,h):
            z += Z[V.PAIRIDX[(s,l),(t,h)]]
        if u=='S':
            z += Z[473+8*l+h]
            if v=='S':z += Z[537+8*l+h]
            if v=='D':z += Z[665+8*l+h]
        if u=='D':
            z += Z[601+8*l+h]
            if v=='D':z += Z[729+8*l+h]
        if deferred:
            z += Z[1523+8*l+h]
        return z

    @lru_cache(None)
    def net(s,l,t,h,u,v,out,inc):
        if u!='-' or v!='-':
            assert V.rtype(s)==V.rtype(t)==2
        if out or inc:
            assert not (out and inc) and '-' not in (u,v)
        return 2*(directed(s,l,t,h,u,v,out)-directed(t,h,s,l,v,u,inc))

    @lru_cache(None)
    def unilateral(f,y,x0,x1,units,blocked):
        # x0,x1 are the user's errors with the read bit forced to 0,1.
        # The potential of a chosen address is shared in two half-units.
        assert units in (0,1,2)
        delta = x1-x0
        index = 2*y+f
        z = units*Z[307+index]
        if units==2:
            k = 793+3*index+1+delta
            z += 2*Z[k]
            if blocked:z += 2*Z[k+794]
        if delta:
            a,b = Z[311+2*index:313+2*index]
            assert a>=0 and b>=0
            z += 2*(a*delta*(1-2*y)+b*(x1 if y else x0))
        return z

    for job in V.jobs(set(cfg['groups']),set(cfg['layout'])):
        key,name,rc,tag,_,var,stamp,whole,mode,rev,host,blocked = job
        d,m,u,t,h,_ = key
        roles = S.GATES[d,m]
        main = int(d==3)
        selector = int(d==2)
        delayed = V.is_delayed(key,rc,stamp)
        ports = []
        for j,(s,r) in enumerate(zip(roles,rev)):
            if r=='-':
                units = bit(tag,j)+bit(whole,j)
                assert not bit(whole,j) or units==2
                ports.append((units,bool(delayed or (host and j==selector))))
            else:
                own = '-'
                if s in 'BMN' and not bit(u,selector) and V.rtype(r)==2:
                    own = 'S' if s=='B' else 'D'
                ports.append((own,mark(r,j,stamp),bool(delayed),bool(host and j==main)))
        _,states = S.select(job)
        total += len(states)
        for col in states:
            x,y,vals,b,e = col
            w = -2*rc*Z[307+2*x+bit(m,y)]
            for j,info in enumerate(ports):
                p = bit(m,y&~(1<<j))
                q = bit(m,y|(1<<j))
                if len(info)==2:
                    assert b[j]==e[j]
                    w += unilateral(b[j],vals[j],p^x,q^x,*info)
                else:
                    w += net(roles[j],x+2*p+4*q,rev[j],vals[j]+2*b[j]+4*e[j],*info)
            assert S.raw_fee(job,col)==w*(S.F//2), (name,col)
    assert total==4082376
    print('PASS directed payment decomposition, columns',total)

if __name__=='__main__':
    primitives()
    selected()
    payments(json.loads((ROOT/'master.json').read_bytes()))
    print('PASS operation audit')
