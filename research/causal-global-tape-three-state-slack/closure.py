"""Conservative closure, with no symmetry quotients and no horizon bound."""
from collections import deque
from functools import lru_cache
from itertools import product
from hashlib import sha256
from json import dumps

S=range(3)
WIDTH=1000
EPS=11
# Signed codes represent the label with error at most the upper endpoint.
# +k for residual 0, -k for residual 1, 0 if both errors are >= 1/2.
EDGES=(0,11,33,99,297,500)
MODES=tuple(product(S,repeat=6))
PAIRS=tuple(t for t in product((0,1),repeat=4) if t[:2]!=t[2:])
BANDS=tuple(v for v in product(range(-5,6),repeat=3) if 1 in v and -1 in v)
assert len(BANDS)==60 and len(PAIRS)==12


def cell(c,r):
    if c==0:
        return 500,1000
    j=abs(c)
    if bool(c<0)==bool(r):
        return EDGES[j-1],EDGES[j]
    return 1000-EDGES[j],1000


def box(v,k):
    return tuple(tuple(cell(c,r)[k] for c in v) for r in range(2))

LOW=tuple(box(v,0) for v in BANDS)
UP=tuple(box(v,1) for v in BANDS)


@lru_cache(None)
def possible(a,b):
    if min(a)>EPS or min(b)>EPS:
        return ()
    return tuple(i for i,(p,q) in enumerate(UP)
                 if all(x<=y for x,y in zip(a+b,p+q)))


def modalfloor(e,d):
    return min((e[d]+min(e))//2,sum(e)//3)


def previous(e,f,d):
    return tuple(max(modalfloor(e,d[2*z]),modalfloor(f,d[2*z+1])) for z in S)


def exact(d,x,y):
    # The bit mask of names from which this residual is computed exactly by d.
    return sum(1<<z for z in S if (x>>d[2*z])&1 and (y>>d[2*z+1])&1)


def terminal():
    # All six nonconstant decoders. Name masks represent the true final bit.
    for mask in range(1,7):
        u=tuple(WIDTH*int(not(mask>>z&1)) for z in S)
        v=tuple(WIDTH-a for a in u)
        for k in possible(u,v):
            yield k,mask,7-mask


def active(d):
    seen=set(terminal())
    q=deque(seen)
    while q:
        k,i,j=q.popleft()
        w=LOW[k]
        lab=(i,j)
        vals={(a,b):previous(w[a],w[b],d) for a,b in product((0,1),repeat=2)}
        masks={(a,b):exact(d,lab[a],lab[b]) for a,b in vals}
        for t in PAIRS:
            a,b=t[:2],t[2:]
            for r in possible(vals[a],vals[b]):
                y=(r,masks[a],masks[b])
                if y not in seen:
                    seen.add(y)
                    q.append(y)
    return seen


def idle(d,states):
    # The write of the first influential bit, in both possible orientations.
    seeds=set()
    for k,i,j in states:
        for low,first,second in ((LOW[k],i,j),(LOW[k][::-1],j,i)):
            e=previous(*low,d)
            if min(e)<=EPS:
                seeds.add((e,exact(d,first,second)))
    reached=set()
    for e,b in seeds:
        while min(e)<=EPS and (e,b) not in reached:
            if not b:
                raise AssertionError(('candidate survived probability filter',d,e))
            reached.add((e,b))
            e,b=previous(e,e,d),exact(d,b,b)
    return reached


def generate():
    return [(a,idle(d,a)) for d in MODES for a in (active(d),)]


def encode(cert):
    for d,(a,b) in zip(MODES,cert):
        yield 'D'+''.join(map(str,d))+'\n'
        for k,i,j in sorted(a):
            yield 'A '+' '.join(map(str,BANDS[k]+(i,j)))+'\n'
        for e,i in sorted(b):
            yield 'I '+' '.join(map(str,e+(i,)))+'\n'


def digest(cert):
    h=sha256()
    for line in encode(cert):h.update(line.encode('ascii'))
    return h.hexdigest()


def stats(cert):
    return dict(modal_tables=len(MODES),active_bands=len(BANDS),pair_transitions=len(PAIRS),
                active_states=sum(len(a) for a,b in cert),idle_states=sum(len(b) for a,b in cert),
                max_active=max(len(a) for a,b in cert),max_idle=max(len(b) for a,b in cert),
                sha256=digest(cert))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Require Python assertions.')
    import sys
    rows=generate()
    if '--emit' in sys.argv:
        sys.stdout.writelines(encode(rows))
    else:
        print(dumps(stats(rows),sort_keys=True,indent=2))
