"""Exhaustive small cells and exact fixed-length simplex replay."""
import json

def dot(x,q):
    return (x&q).bit_count()&1

def dim_span(ds):
    w={0}
    for d in ds:
        if d not in w:
            w |= {t^d for t in w}
    return len(w)

def small(n):
    states=range(1<<n)
    mask=(1<<len(states))-1
    chars=[sum(dot(x,q)<<x for x in states) for q in states]
    coords=[chars[1<<i] for i in range(n)]
    L=1<<((n+1).bit_length()-1)
    counts={}
    for cell in range(1,mask+1):
        first=(cell&-cell).bit_length()-1
        def norm(table):
            return (table ^ (mask if (table>>first)&1 else 0)) & cell
        coords_here={0,*map(norm,coords)}
        cuts={norm(c) for c in chars}
        span=dim_span(x^first for x in states if cell>>x&1)
        assert len(cuts)==span
        valid=cuts<=coords_here
        if valid:
            cnt=cell.bit_count()
            assert cnt<=L and (cnt<L or span==cnt)
            counts[cnt]=counts.get(cnt,0)+1
    assert max(counts)==L
    return counts

def replay(n):
    k=(n+1).bit_length()-1
    col=[*range(1,1<<k),*[0]*(n-((1<<k)-1))]
    ix={c:i for i,c in enumerate(col) if c}
    def image(t):
        return sum(dot(c,t)<<i for i,c in enumerate(col))
    def pull(q):
        r=0
        for i,c in enumerate(col):
            if q>>i&1:
                r^=c
        return r
    states=range(1<<n)
    all_r=[pull(q) for q in states]
    used=set()
    for x in states:
        t=sum(((x>>ix[1<<j])&1)<<j for j in range(k))
        a=x^image(t)
        used.add(a)
        for q,r in enumerate(all_r):
            y=dot(a,q)
            if r:
                y^=((x^a)>>ix[r])&1
            assert y==dot(x,q)
    assert len(used)==1<<(n-k)
    return dict(bits=n-k,messages=len(used),checks=len(states)**2)

print(json.dumps(dict(small={n:small(n) for n in range(5)},simplex={n:replay(n) for n in range(11)}),sort_keys=True,indent=2))
