"""Independent exact partition, context-assignment, and decoder-row menu oracle."""
from collections import Counter
from functools import lru_cache
from itertools import product

M=6
U=range(M)
K=((0,),(2,4),(1,),(3,5))
INF=99
ok=tuple(tuple(sum(1<<i for i,ys in enumerate(K)
                    if all((x+y-c+1)%6<=2 for y in ys)) for c in U) for x in U)

def partitions(n):
    groups=[]
    def rec(k):
        if k==n:
            yield tuple(tuple(g) for g in groups)
            return
        for g in groups:
            g.append(k)
            yield from rec(k+1)
            g.pop()
        groups.append([k])
        yield from rec(k+1)
        groups.pop()
    yield from rec(0)

def maximal(masks):
    out=[]
    for m in sorted(set(masks),key=int.bit_count,reverse=True):
        if m and not any(m&o==m for o in out):
            out.append(m)
    return out

@lru_cache(None)
def row(cell,ctx):
    rs=[]
    for c in U:
        mask=255
        for x,b in zip(cell,ctx):
            good=ok[x][c]
            mask&=(good << (4*b)) | (15 << (4*(1-b)))
        rs.append(mask)
    return tuple(maximal(rs))

def minlabels(p,ctx):
    wanted=15 if sum(ctx)==0 else 240 if sum(ctx)==6 else 255
    avail=[wanted]
    for cell in p:
        shapes=row(cell,tuple(ctx[x] for x in cell))
        avail=maximal(a&b for a in avail for b in shapes)
        if not avail: return INF
    @lru_cache(None)
    def cover(m):
        if not m: return 0
        need=m&-m
        return min((1+cover(m&~s) for s in avail if s&need),default=INF)
    return min(INF,cover(wanted))

def refine(p,ctx):
    return tuple(v for cell in p for b in (0,1)
                   if (v:=tuple(x for x in cell if ctx[x]==b)))

def main():
    ps=list(partitions(6))
    contexts=list(product(range(2),repeat=6))
    bmin=[INF]*7; rmin=[INF]*7; hmin=[INF]*7; vmin=[INF]*7
    shape3=Counter(); nred=0
    for p in ps:
        c=len(p)
        blind=minlabels(p,(0,)*6)
        bmin[c]=min(bmin[c],blind)
        for b in contexts:
            hid=minlabels(p,b)
            hmin[c]=min(hmin[c],hid)
            if c==3: shape3[hid]+=1
            if all(all(b[x]==b[cell[0]] for x in cell) for cell in p):
                nred+=1
                rmin[c]=min(rmin[c],hid)
            visible=minlabels(refine(p,b),(0,)*6)
            vmin[c]=min(vmin[c],visible)
    assert bmin==rmin==[INF,INF,INF,INF,INF,INF,3]
    assert hmin==[INF,INF,INF,4,4,4,3]
    assert vmin==[INF,INF,INF,3,3,3,3]
    def fmt(v): return ['impossible' if z>=INF else z for z in v[1:]]
    print(f'{len(ps)} old partitions; {len(ps)*len(contexts):,} independently evaluated old partition × bit assignments; {nred:,} bits are functions of retained label.')
    print('Minimum D for each exact old label count C=1,...,6:')
    print('Blind:',fmt(bmin))
    print('Redundant feedback:',fmt(rmin))
    print('Fresh sensor-only bit:',fmt(hmin))
    print('Fresh bit visible to both:',fmt(vmin))
    print('At C=3, sensor-only bit: assignment count by minimal D:',
          [('impossible' if d>=INF else d,c) for d,c in sorted(shape3.items())])

if __name__=='__main__':
    main()
