"""Recheck the structural certificates used at the exact crossing.
Run from any directory, with Python 3.10+ and assertions enabled.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from pathlib import Path
from types import ModuleType
import contextlib
import io
import sys

if not __debug__:
    raise RuntimeError('enable assertions')
DIR = Path(__file__).resolve().parent
SOURCES = {
    'audit/iv.py': '41e8c304a84ba9e12daa19cb0530fbe6c02385c74ff70931464b21fbe282ec26',
    'audit/crossings.py': '1bd50236eb3772ae169b9b85cdda237ebc89dcaabaab8e3a748d4f5a54f00f9a',
    's31-36/edges.py': '0c2498432748a0e42d978f124e89b3396dcbbea351b2c087df9690c26481d6f5',
    's31-36/xor.py': 'fc6ad1161566f5b2bc1debeff6d0e44084adef045042bd4e81ff1b8b3e6ac14d',
    's31-36/ands.py': '60e7fe7ac17c6b3fbbdb14d97f5a390724af2a7f1270fb33daf1aa1a5f5889a7',
    's31-36/negative.py': '039d45c8a4113ad05615bffbb97d170ef8809034019ed92a558ece8974dd2609',
    's31-36/low_degree.py': '8eb1d9b987ab198520161cf258a80107df8cb52689d5b7f6b64a14a23ab4fcbe',
    's62/ports.py': '2c7d23bce3e73fee1ad9cf6feb06fc660a6e5683023b90efe7ccbc8e7ff1135f',
    's71/verify.py': 'c2fb62618afe793b15dbda476f1bd06079beb850074ebd3cedb461cb8df35b8b',
}


def load(path, name=None):
    f = DIR.parent / path
    raw = f.read_bytes()
    if path in SOURCES:
        assert sha256(raw).hexdigest() == SOURCES[path], path
    lib = ModuleType(name or 'checked_' + f.stem)
    lib.__file__ = str(f)
    sys.modules[lib.__name__] = lib
    exec(compile(raw, str(f), 'exec'), lib.__dict__)
    return lib


def crossing(v):
    load('audit/iv.py', 'iv')
    with contextlib.redirect_stdout(io.StringIO()):
        c = load('audit/crossings.py')
    I = c.I
    assert c.G[1] > I('.06665445259774145192403842')
    assert c.G[1] < I('.06665445259774145192403843')
    # Reevaluate the k=2 root on the whole IVT box. The final loop in
    # crossings.py also tests separate rounded feasible constructions.
    F, q, w, g, dual, P = c.root(2, c.R)
    assert I(v.QL) < q < I(v.QH)
    assert I(v.RL) < c.R < I(v.RH)
    assert I(v.CL)**2 < P < I(v.CH)**2
    assert 0 < w < 1
    print('P/A crossing', q.show(25), c.R.show(25), w.show(25), g.show(26))


def structural(v):
    e = load('s31-36/edges.py', 'edges')
    assert (v.QL, v.QH, v.RL, v.RH, v.CL, v.CH) == (
        e.ql, e.qh, e.rl, e.rh, e.cl, e.ch)
    e.projection(e.HULL)
    e.check_edges(e.ROWS, e.HULL)
    assert v.ALL == e.label
    excluded = {tuple(t) for t, _ in e.ROWS + e.EXTRA}
    for i, j in product(range(12), repeat=2):
        assert (v.RECIP[i][j] == '-') == ((min(i,j), max(i,j), 1) in excluded)
    for i, a in enumerate(e.label):
        if a == 'O':
            continue
        d, m = e.ms[e.kind[i]]
        row = [t for t, _ in e.HULL[str(d)+'.'+str(m)]]
        assert v.BOUND[a] == (-row[3], row[0], -row[4], row[1], -row[5], row[2], row[6])
        assert 115 <= -row[3] <= row[0] <= 283
    for (d, m), letters in v.FORMS.items():
        for j, a in enumerate(letters):
            # The distinguished slot is the first one in an edge table.
            from itertools import permutations
            assert any((e.mask(m,d,perm),d) == e.forms[e.label.index(a)]
                       for perm in permutations(range(d)) if perm[j] == 0)
    print('PASS reciprocal table, marginal boxes and role labels')
    x = load('s31-36/xor.py')
    x.combine(x.CASES)
    x.check_one_user(x.INC)
    x.linked(x.LINKS)
    a = load('s31-36/ands.py')
    a.run(a.DATA)
    u = load('s31-36/negative.py')
    u.summarize()
    u.check_one_user(u.INC)
    low = load('s31-36/low_degree.py')
    low.claims(low.check_pair(low.PAIRS), low.checked_star(low.DATA))
    print('PASS structural restrictions')


def counts(v):
    chain = load('s62/ports.py')
    assert (chain.Q, chain.R, chain.C) == (
        (v.QL,v.QH), (v.RL,v.RH), (v.CL,v.CH))
    chain.check(chain.CERT)  # HH, HL and LL are the needed cases.
    a = load('s71/verify.py')
    a.small()  # Includes the four-column AND comparison.
    assert a.q0 <= v.QL <= v.QH <= a.q1
    assert a.r0 <= v.RL <= v.RH <= a.r1
    assert a.c0 <= v.CL and a.c1**2 >= 1 + v.QH**2 + 2*v.QH*v.RH**2

    def bound(n, gate):
        result = Q(0)
        for z in product(range(2), repeat=n):
            out = gate(*z)
            assert len(out) == n
            err = sum(x ^ y for x, y in zip(z, out))
            result += v.QH**sum(z) * v.RH**err / v.CL**n
        return result

    b4 = bound(4, lambda x,y,u,w: (y*(1-u),x*(1-w),w*(1-x),u*(1-y)))
    a5 = bound(5, lambda x,w,y,j,k: (y*j,y*k,x*w,x*w,x*w))
    assert b4 < Q('.993021') and a5 < Q('.984406')
    print('closed B4 and A5 upper bounds, units of 1e-12',
          *[-(-t*10**12//1) for t in (b4,a5)])


def coverage(v):
    # Independent count of the local catalogue.  Start with literal reverse
    # roles, then choose a coordinate permutation for the canonical masks.
    import json
    from itertools import combinations, permutations
    master = json.loads((DIR / 'master.json').read_bytes())
    split_all = set(master['groups'])
    plain = set(master['layout'])
    jobs = list(v.jobs(split_all, plain))
    actual = {job[:4]+job[5:] for job in jobs}
    assert len(actual) == len(jobs)
    assert len({j[1] for j in jobs}) == len(jobs)
    families = set(v.families())
    raw = {s:set() for s in v.LETTERS}
    for (d,m),labels in v.FORMS.items():
        for i,s in enumerate(labels):
            for x,y in product((0,1),range(1<<d)):
                pair = [v.bits(m,(y&~(1<<i))+(b<<i)) for b in (0,1)]
                raw[s].add(x+2*pair[0]+4*pair[1])
    assert raw == v.TOKENS
    def candidate(s,t):
        if t == '-':
            return True
        i,j = map(v.ALL.index,(s,t))
        if v.RECIP[i][j] == '-':
            return False
        return ''.join(sorted((s,t))) not in ('PP','AR','AN','AI','AU')

    def reverse_forms(d,m,labels):
        all_roles = [[t for t in '-'+v.LETTERS if candidate(s,t)] for s in labels]
        for a in product(*all_roles):
            u = sum(1<<j for j,t in enumerate(a) if t != '-')
            p = sum(1<<j for j,t in enumerate(a) if t in 'TU')
            h = sum(1<<j for j,t in enumerate(a) if t in 'PBXMN')
            if (d,m,u,p,h) not in families:
                assert d == 2 and m in (8,6)
                swap = lambda b: (b>>1)+2*(b%2)
                assert (d,m,swap(u),swap(p),swap(h)) in families
                continue
            yield ''.join(a),(d,m,u,p,h)

    def subsets(ii):
        for n in range(len(ii)+1):
            for sub in combinations(ii,n):
                yield sum(1<<j for j in sub)

    def degrees(s,rev):
        k = len(rev)-rev.count('-')
        for m in (0,1,2):  # 2 denotes at least two one-way users.
            if m+k == 0 or s == 'P' and k == 0:
                continue
            if s == 'X' and m < (1 if k == 2 else 2):
                continue
            if s == 'B' and m == 0:
                if rev[0]=='-' or k == 1 and rev[0] not in 'BM':
                    continue
            if s == 'A' and m == 0:
                if 'M' in rev or not set(rev) & set('ATD'):
                    continue
            if s == 'U':
                if m+k < 2:
                    continue
                if m == 0:
                    a,b,c = rev
                    if a == 'D':
                        if b not in 'BM' and not (b == 'D' and c in 'RTI'):
                            continue
                    elif a != '-' or b not in 'BM' or c != 'I':
                        continue
            yield m

    expected = set()
    for (d,m),labels in v.FORMS.items():
        s = labels[0]
        for rev,key in reverse_forms(d,m,labels):
            mutual = [j for j,t in enumerate(rev) if t != '-']
            mutual.sort(key=lambda j: (d==3 and j!=1,j))
            first = sorted(mutual,key=lambda j:(d==3 and j!=1,rev[j] not in 'PBXMN',j))
            free = [j for j,t in enumerate(rev) if t == '-']
            if '.'.join(map(str,key+(2,))) in split_all:
                split = (2,)
            elif s == 'X':
                split = (-1,)
            else:
                split = ([] if s in 'AB' else [-1])+[0]
                if first and (rev[first[0]] != 'P' or s not in 'BTU'):
                    split.append(1)
            for deg,typ in product(degrees(s,rev),split):
                recv,mode = int(deg>0),int(deg==1)
                group = key+(typ,)
                j = int(d==3)
                main = (s == 'B' and rev[1]=='-') or (s in 'TU' and rev[0]=='-')
                marks = [0]
                for i in mutual:
                    if labels[i] in 'PBXMN' and rev[i] in 'BMN':
                        bit = 1<<(i+3*(rev[i]!='B'))
                        marks += [z+bit for z in marks]
                for tag in subsets(free):
                    stem = '.'.join(map(str,group)) + '/' + str(recv) + '/' + str(tag)
                    if stem+'#0@0' in plain:
                        variants = (0,)
                    else:
                        assert len(mutual) >= 2
                        variants = (1,) if any(rev[i]=='P' for i in mutual[:2]) else (1,2)
                    incoming = [i for i in free if tag>>i & 1]
                    for mask,inc in product(marks,subsets(incoming)):
                        src = bool(main and mask & (9<<j))
                        host = src and deg+len(mutual)>=2 and rev[j]!='N'
                        if host and rev[j]=='B' and s=='U':
                            host = False
                        delay = src and deg+len(mutual)==1
                        assert delay == v.is_delayed(group,recv,mask)
                        for var,carry,block in product(variants,range(1+int(host)),range(1+mode)):
                            suffix = (':'+str(var) if var else '')+'#'+str(mask)+'@'+str(inc+8*mode)
                            nm = stem+suffix+'~'+rev+'|'*carry+'!'*block
                            expected.add((group,nm,recv,tag,var,mask,inc,mode,rev,carry,block))
    assert expected == actual, (len(expected),len(actual),next(iter(expected ^ actual)))
    print('PASS independent case reconstruction',len(actual))


def ranks(v):
    from math import comb
    from itertools import permutations
    for k in range(9):
        assert Q(v.pr(k+1),v.R0) == Q(1,k+1)
        assert Q(v.pre76(k+1),v.R0) == Q(1,(k+1)*2**(k+1))
    for n in range(3):
        for j in range(n+1):
            # Enumerate how many of the observations lie below one half.
            p = Q(0)
            for h in range(j,n+1):
                p += Q(comb(n-j,h-j), 2**(n+1)*(h+1)*comb(h,j))
            assert Q(v.set76(n,j),v.R0) == p
    for n in range(9):
        for b in range(3):
            p = Q(v.joint_rate(n,b),v.R0)
            assert p > 0
            assert all(p*(2+2*n+b-i-j)*(1+i)*(1+j) <= 2+i+j
                       for i,j in product(range(n+1),repeat=2))
            if n:
                assert v.joint_rate(n-1,b) >= v.joint_rate(n,b)
            if b:
                assert v.joint_rate(n,b-1) >= v.joint_rate(n,b)
    assert v.joint_rate(0,0) == v.R0
    assert 3*v.joint_rate(0,1) == 2*v.R0
    # The extra X hint is available on a disjoint event of size 1/6.
    for same in (False,True):
        total = good = 0
        for ranks in permutations(range(4-int(same))):
            root, a, d = ranks[:3]
            h = a if same else ranks[-1]
            selected = a < root < d if same else h < root < a
            total += 1
            if selected:
                assert h < root < max(a,d)
                good += 1
        assert 6*good == total
    print('PASS rank probabilities, monotonicity, disjoint extra event')


def hints(v):
    # Reverse table of y as a function of x. Check the first and second
    # physical addresses in the marginal and the conditional chain.
    total = 0
    for (d,m),roles in v.FORMS.items():
        for j,role in enumerate(roles):
            kind = v.rtype(role)
            k = 1,2,1,int(kind==1),int(kind==2),2
            for z in range(1<<d):
                a = v.bits(m,z&~(1<<j))
                b = v.bits(m,z|(1<<j))
                other = [v.bits(z,i) for i in range(d) if i != j]
                first = 0 if role == 'P' else other[0]
                assert v.priority_bit(k,a,b) == first
                head,tail = v.physical(k,role,a,b,0)
                assert head+tail == (tuple(other) if role in 'TU' else (first,))
                if role in 'TU':
                    assert a == first and b == other[1]^int(role=='U')
                if role in 'MN':
                    assert a^b == 1-first
                    assert a == (other[1]^int(role=='N'))*first
                if role in 'DI':
                    assert a^b == first
                    if not first:
                        assert a == other[1]
                if role not in 'TU':
                    # The sign of an active gate must use only the first bit.
                    assert v.quick_hint(k,0,a,b) == (a^b)*(1+2*a)
                    for zz in range(1<<d):
                        if [v.bits(zz,i) for i in range(d) if i!=j][:1] != other[:1]:
                            continue
                        aa = v.bits(m,zz&~(1<<j))
                        bb = v.bits(m,zz|(1<<j))
                        assert v.quick_hint(k,0,a,b) == v.quick_hint(k,0,aa,bb)
                total += 1
    print('PASS physical hints',total)


def transfer_checks(v):
    # Recompute outgoing masses at the sender.  The same functions, applied
    # separately at the other end, price its share of the chain term.
    import json
    from math import comb
    cfg = json.loads((DIR/'master.json').read_bytes())
    q,r,c = map(Q,v.PARAMS)
    z = [Q(a,v.S) for a in cfg['master']]
    v.init_local(z,q,r,c,cfg['pairs'],2,4,1)
    tables = v.STAGES75 + v.EARLY_C
    assert v.RATES[0] == v.RATES[31] == 0
    # Check the normalization for the delayed single bit and the joint stages.
    alpha,beta = z[2178],z[1702]
    assert 0 <= alpha <= beta
    pairs = set()
    weights = set()
    roots = 0
    for tup in v.jobs(set(cfg['groups']),set(cfg['layout'])):
        key,name,rc,tag,_,var,mask,inc,mode,rev,host,blocked = tup
        d,m,u,t,h,split = key
        roles = v.FORMS[d,m]
        delayed = v.is_delayed(key,rc,mask)
        assert not (host and delayed)
        if delayed:
            assert rc == 0 and u.bit_count()==1
            assert m in (2,228) and rev[int(d==3)] in 'BMN'
        if host:
            assert rc or u.bit_count()>1
            assert m in (2,78,228)
            j = int(d==3)
            assert rev[j] in 'BM' and mask & (9<<j)
            assert rev[int(d==2)] == '-'
        if mode:
            assert rc
        elif rc:
            assert not v.exact67(key,rc,mask,var,mode,blocked)
        n = u.bit_count()+t.bit_count()
        for full in (0,1):
            exact = v.posterior83(key,rev,host,delayed,blocked,mode,full)
            keep = mode and (full or not (blocked or delayed or host))
            assert exact == (v.joint_rate(n+2,1+(d==3)) if keep else 0)
        a = v.exact67(key,rc,mask,var,mode,blocked)
        den = 3+n-int(var==2)
        assert a == (v.R0 if delayed else v.pr(den) if mode and not blocked else 0)
        for j,s in enumerate(rev):
            if s != '-':
                assert v.rtype(s) == v.bits(t,j)+2*v.bits(h,j)
                pairs.add((roles[j],s))
        # Degenerate case counts are immaterial. Only check each distinct
        # sender parameter tuple once, irrespective of the reverse gates.
        idx = (d,m,u,rc,mode)
        if idx in weights:
            continue
        roots += 1
        weights.add(idx)
        for y in range(1<<d):
            for w in tables+[v.EARLY_A]:
                a,cw = v.fractions67(key,w,rc,mode,y)
                ma = rc*w[28] + mode*w[32]
                fc = v.bits(m,y)
                mc = rc*w[29+fc] + mode*w[33+fc]
                if w is v.EARLY_A:
                    assert ma >= 0
                else:
                    assert mc >= 0
                for j,s in enumerate(roles):
                    if not v.bits(u,j):
                        continue
                    f0 = v.bits(m,y & ~(1<<j))
                    f1 = v.bits(m,y | (1<<j))
                    label = v.bits(y,j)+2*f0+4*f1
                    ma += v.rate67(w,s)
                    mc += v.rate67(w,s,1+label)
                assert (a,cw) == (ma,mc)
                if w is v.EARLY_A or w is v.RATES:
                    assert 0<=ma<=v.U
                if w is not v.EARLY_A:
                    assert 0<=mc<=v.U
    # Ensure signed directed-edge charges cancel including labels of the
    # two sorts of marked gates.
    for p,r in pairs:
        for x,y in product(v.TOKENS[p],v.TOKENS[r]):
            assert v.signed(z,(p,x),(r,y)) == -v.signed(z,(r,y),(p,x))
    print('PASS transfer totals and posterior masses',roots,len(pairs))


def run():
    v = load('s79/verify.py')
    crossing(v)
    coverage(v)
    transfer_checks(v)
    ranks(v)
    hints(v)
    structural(v)
    counts(v)
    print('PASS support')


if __name__ == '__main__':
    run()
