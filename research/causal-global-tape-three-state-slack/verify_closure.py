"""Independent inductive checker. Reads a text certificate; no graph search, no generator imports."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import permutations,product
from json import dumps
from sys import stdin

N=1000
cut=11
triples=range(3)
band_limits=[(0,11),(11,33),(33,99),(99,297),(297,500)]
boxes={}

# Choose two distinct trusted names; choose all admissible ranges of the leftover name.
for i,j,k in permutations(triples):
    for sign in (1,-1):
        for idx in range(6):
            tag=[0]*3
            tag[i],tag[j],tag[k]=1,-1,sign*idx
            lo=[[0]*3 for _ in range(2)]
            hi=[[N]*3 for _ in range(2)]
            lo[1][i]=lo[0][j]=N-cut
            hi[0][i]=hi[1][j]=cut
            if idx:
                a,b=band_limits[idx-1]
                r=int(sign<0)
                lo[r][k]=a
                hi[r][k]=b
                lo[1-r][k]=N-b
            else:
                lo[0][k]=lo[1][k]=500
            shape=tuple(tag)
            result=(tuple(map(tuple,lo)),tuple(map(tuple,hi)))
            if shape in boxes: assert boxes[shape]==result
            boxes[shape]=result
assert len(boxes)==60
names=list(boxes)
index={v:i for i,v in enumerate(names)}
ALL=(1<<len(names))-1


@lru_cache(None)
def allow(r,i,threshold):
    return sum(1<<k for k,v in enumerate(names) if boxes[v][1][r][i]>=threshold)


@lru_cache(None)
def options(first,second):
    result=ALL
    for i,c in enumerate(first):
        result&=allow(0,i,c)
    for i,c in enumerate(second):
        result&=allow(1,i,c)
    return result


@lru_cache(None)
def best(values,mode):
    # Minimize over the extreme rows that are uniform on a subset containing mode.
    return min(sum(values[i] for i in triples if (mask>>i)&1)//mask.bit_count()
               for mask in range(1,8) if (mask>>mode)&1)


CLAUSES=('terminal','back','branch','ignoreBit','finish')


def verify(d,active,idle,only=None):
    assert only is None or only in CLAUSES
    def checking(x):
        return only is None or only==x
    a={}; count=Counter()
    assert len(active)==len(set(active)) and len(idle)==len(set(idle))
    for entry in active:
        mask=entry[3:]
        assert len(entry)==5 and all(0<=i<8 for i in mask)
        assert not mask[0]&mask[1]
        a[mask]=a.get(mask,0)|(1<<index[entry[:3]])
    idle=set(idle)

    def active_required(x,y,u,v):
        expected=options(x,y)
        assert not expected & ~a.get((u,v),0),(d,x,y,u,v)
        count['mandatory_active_records']+=expected.bit_count()

    def idle_required(e,m):
        if any(t<=cut for t in e):
            assert e+(m,) in idle,(d,e,m)
            count['mandatory_idle_records']+=1

    def row(e,mask,x):
        elements=[d[2*z+x] for z in triples]
        return tuple(best(e,y) for y in elements),sum(((mask>>y)&1)<<i for i,y in enumerate(elements))

    def extend(p,q):
        u,a=row(*p,0)
        v,b=row(*q,1)
        return tuple(max(c,d) for c,d in zip(u,v)),a&b

    # Cert.terminal: the two orientations of the labels are equivalent to
    # normalizing the output map so that its values are the label indices.
    if checking('terminal'):
        for values in product((0,1),repeat=3):
            if not (0 in values and 1 in values):continue
            z=sum(1<<j for j,val in enumerate(values) if val==0)
            active_required(tuple(N*v for v in values),tuple(N-N*v for v in values),z,z^7)
            count['terminal_choices']+=1

    if checking('back') or checking('branch'):
        for entry in active:
            low=boxes[entry[:3]][0]
            rows=[(low[r],entry[3+r]) for r in (0,1)]
            update=[extend(u,v) for u,v in product(rows,repeat=2)]
            # Cert.back: permutations uses distinct POSITIONS, even if values coincide.
            if checking('back'):
                for (x,u),(y,v) in permutations(update,2):
                    active_required(x,y,u,v)
                    count['active_comparisons']+=1
            # Cert.branch: the two nonconstant ordered choices.
            if checking('branch'):
                idle_required(*update[1])
                idle_required(*update[2])
                count['split_comparisons']+=2

    for entry in idle:
        assert len(entry)==4 and 0<=entry[3]<8 and all(0<=x<=N for x in entry[:3])
        assert min(entry[:3])<=cut
        if checking('finish'):
            assert entry[3]!=0,(d,entry)
            count['nonempty_masks']+=1
        if checking('ignoreBit'):
            arow=entry[:3],entry[3]
            idle_required(*extend(arow,arow))
            count['ignored_comparisons']+=1
    count.update(tables=1,active=len(active),idle=len(idle))
    return count


def main(lines,only=None):
    total=Counter()
    done=set()
    h=sha256()
    d=None
    for line in lines:
        h.update(line.encode('ascii'))
        if line.startswith('D'):
            if d is not None: total+=verify(d,a,b,only)
            d=tuple(map(int,line[1:].strip()))
            assert d not in done and len(d)==6 and all(z in triples for z in d)
            done.add(d)
            a=[];b=[]
        else:
            key,*nums=line.split()
            assert key in ('A','I') and d is not None
            entry=tuple(map(int,nums))
            (a if key=='A' else b).append(entry)
    total+=verify(d,a,b,only)
    assert len(done)==3**6
    return dict(total,sha256=h.hexdigest())


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Require Python assertions.')
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--only',choices=CLAUSES)
    print(dumps(main(stdin,parser.parse_args().only),sort_keys=True,indent=2))
