"""Integer comparison for R304 Supplement 73. Python 3.10+, standard library."""
import json
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import importlib.util

if not __debug__:
    raise RuntimeError("enable assertions")

HERE = Path(__file__).resolve().parent

def module(name, path):
    spec = importlib.util.spec_from_file_location(name, HERE.parent / path)
    lib = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lib)
    return lib

a = module("s39", "s39/unilateral.py")
b = module("s40", "s40/unilateral_triples.py")
assert (a.S,a.ql,a.qh,a.rl,a.rh,a.cl,a.ch) == (b.S,b.ql,b.qh,b.rl,b.rh,b.cl,b.ch)

def tasks():
    singles = [((((m,*range(d)),),d,0,0),u) for t in a.d412 if t for (m,d),u in [t]]
    return [(*j,(),(uv,)) for j,uv in singles + list(a.d411)] + list(
        b.d429+b.d430+b.d443+b.d444+b.d442)

def project(job, i, h):
    F,w,k,mode,js,tables = job
    if h[0] == "star":
        assert not i
        ix = (h[1],)
        return ix,(),tuple(F[h[1]][1:]),h[2]
    if i:
        ix = js[i-1]
        used = {v for j in ix for v in F[j][1:]}
        inner = tuple(v for v in range(k) if v in used and
                      all(v not in f[1:] for n,f in enumerate(F) if n not in ix))
        return ix,inner,tuple(sorted(used-set(inner))),h
    return tuple(range(len(F))),tuple(range(k)),tuple(range(k,w+k)),h

def essential_part(m, addresses, fix, flip):
    live = [v for v in addresses if v not in fix]
    def truth(z):
        y = 0
        for i,v in enumerate(addresses):
            y |= (fix[v] if v in fix else b.bit(z,live.index(v)) ^ (v in flip)) << i
        return b.bit(m,y)
    take = [v for j,v in enumerate(live)
            if any(truth(u)!=truth(u^(1<<j)) for u in b.word(len(live)))]
    mask = sum(truth(sum(b.bit(z,j)<<live.index(v) for j,v in enumerate(take)))<<z
               for z in b.word(len(take)))
    return (mask,*take)

def reduced(job, i, code):
    F,w,k,*_ = job
    ix,inner,src,h = project(job,i,code)
    e,L,mask,sign,_ = h
    assert b.valid(h,len(src),len(inner),len(ix))
    fix = {v:b.bit(sign,j) for j,v in enumerate(src) if not b.bit(mask,j)}
    flip = {v for j,v in enumerate(src) if v not in fix and b.bit(sign,j)}
    G = [essential_part(m,addr,fix,flip)
         for j,(m,*addr) in enumerate(F) if j not in ix]
    remaining = inner[:e] + tuple(v for v in src if v not in fix)
    for m,*addr in L:
        G.append(essential_part(m,[remaining[j] for j in addr],{},set()))
    assert all(sum(v in g[1:] for g in G)<=1+(v<k) for v in range(w+k))
    return G,set(fix),flip

def charge(g):
    return 2 if len(g)==2 and g[0]==2 else 5

def budget(job, i, code):
    F,w,k,*_ = job
    G,fix,flip = reduced(job,i,code)
    def occ(v):
        return sum(v in g[1:] for g in G)
    debit = sum(map(charge,F))-sum(map(charge,G))
    for g in G:
        if charge(g)==2 and occ(g[1])==1:
            debit += 2
        if len(g)==3 and g[0]==8:
            if sum(s[0]==8 and set(s[1:])==set(g[1:]) for s in G)==2:
                debit += 5
            elif all(v>=k and occ(v)==1 for v in g[1:]):
                debit += 10
    for v in range(k,k+w):
        if v in fix:
            debit += 10
        elif v in flip:
            debit += 5
        elif not occ(v):
            debit += 2
    return max(0,debit)

def extra_row(F,w,k,x,g,z,mode,code):
    if code[0] != "same":
        assert code[0] in ("odds","prod","obs")
        if code[0]=="prod":
            assert code[1]==-1 and mode==1
        return b.field(F,w,k,x,g,z,b.zero,code,mode)
    _,u,v,guess = code
    assert u in b.word(len(F)) and v in b.word(len(F)) and u!=v
    assert len(guess)==1<<(w+k) and all(t in b.word(w+k) for t in guess)
    if x==u:
        return b.wt(F,w,k,v,guess[g],z,1,b.zero)
    if x==v:
        return b.wt(F,w,k,x,g,z,-1,b.zero)
    return 0

def check(j, job, records):
    F,w,k,mode,js,tables = job
    orig = [(i,t,h,v) for i,group in enumerate(tables)
            for t,terms in enumerate(group) for h,v in terms]
    rows = [[] for _ in tables]
    extra = []
    records = records if records is not None else [(i,h[-1]) for i,h in enumerate(orig)]
    debt = 0
    for key,v in records:
        assert type(v)==int and v>0
        if type(key)==int:
            assert 0<=key<len(orig)
            i,t,h,_ = orig[key]
            rows[i].append((t,h,v))
            if t==0:
                d = 1240 if j<7 else budget(job,i,h)
                assert 0<=d<=(1240 if j<7 else 60)
                debt += d*v
        else:
            extra.append((b.freeze(key),v))
    assert debt>=0
    slack = 10**20
    count = 0
    for x,g,z in product(b.word(len(F)),b.word(w+k),b.word(w)):
        count += 1
        base = F,w,k,x,g,z
        total = sum(v*extra_row(*base,mode,code) for code,v in extra)
        for i,terms in enumerate(rows):
            if not terms:
                continue
            parts = b.sub(F,w,k,js[i-1],x,g,z) if i else [(*base,b.zero)]
            for args in parts:
                total += sum(v*(b.field(*args,h,mode) if t else b.rewrite(*args,h))
                             for t,h,v in terms)
        assert total>0,(j,x,g,z,total)
        if debt:
            slack = min(slack,10**12*total//(-b.wt(*base,-1,b.zero)*debt))
    assert slack>7050000,(j,slack)
    return slack,len(records),count

def main(records):
    rho = Q("1.000007")
    assert all(rho**d-1 < Q(705,10**8)*d for d in [*range(1,61),1240])
    assert rho**10 < 1+Q(76,10**6)
    assert rho**40 * Q(999,1000)<1
    assert (1+b.qh*b.rh)*rho**240 < b.cl
    jobs = tasks()
    assert len(jobs)==83 and set(map(int,records))=={25,77,78,80,81}
    assert all(len(t[0])==1 and t[0][0][0]&1 for t in jobs[:7])
    assert {t[:4] for t in jobs[:7]}=={u[:4] for u in jobs if len(u[0])==1 and u[2]==0}
    results = [check(j,job,records.get(str(j))) for j,job in enumerate(jobs)]
    print("cases rows columns",len(jobs),sum(r[1] for r in results),sum(r[2] for r in results))
    print("replacement tables",[(j,results[j][0]) for j in sorted(map(int,records))])
    print("minimum per unit in 1e-12",min(r[0] for r in results))
    print("PASS")

if __name__ == "__main__":
    main(json.loads((HERE / "weights.json").read_bytes()))
