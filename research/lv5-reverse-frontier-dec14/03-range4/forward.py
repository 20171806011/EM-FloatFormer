"""RANGE-4 forward solver: all literal prefix tables; exact last step by Bayes minimization."""
from functools import lru_cache
from itertools import product, combinations
from fractions import Fraction
import json

X = tuple(range(4))
A = (1, 2, 3)
START = ((1, 1, 1, 1),)
LOSS = tuple(tuple((x ^ d).bit_count() for x in X) for d in X)

def profile(R):
    return list(product(*(range(1, 2**t+1) for t in range(1,R)),range(1,5)))

def actions(n, active):
    if active:
        yield from product(A, repeat=n)
    else:
        yield from ((a,)*n for a in A)

@lru_cache(None)
def receipt(row, cut, y, bad):
    return tuple(w*((8-bad) if (x>=cut)==y else bad) for x,w in enumerate(row))

def prefixes(cap, active, bad=1, start=START):
    if not cap:
        yield start, ()
        return
    n,m = len(start),cap[0]
    for ac in actions(n,active):
        weights = tuple(receipt(row,a,b,bad) for row,a in zip(start,ac) for b in (0,1))
        for upd in product(range(m), repeat=2*n):
            tmp = [[0]*4 for _ in range(m)]
            for target, row in zip(upd,weights):
                for i,v in enumerate(row):
                    tmp[target][i] += v
            dest = tuple(map(tuple,tmp))
            for end,ts in prefixes(cap[1:],active,bad,dest):
                yield end, ((ac,upd),)+ts

@lru_cache(None)
def local(row, a, alphabet, bad):
    pairs = []
    for b in (0,1):
        post = receipt(row,a,b,bad)
        pairs.append(min((sum(t*v for t,v in zip(post,LOSS[d])),j)
                         for j,d in enumerate(alphabet)))
    return sum(p[0] for p in pairs), tuple(p[1] for p in pairs)

@lru_cache(None)
def finish(rows, m, active, bad):
    best = None
    for D in combinations(X,m):
        for opts in ((A,) if active else ((1,),(2,),(3,))):
            states = [min((local(row,a,D,bad),a) for a in opts) for row in rows]
            val = sum(pair[0][0] for pair in states)
            ac = tuple(pair[1] for pair in states)
            upd = tuple(j for pair in states for j in pair[0][1])
            candidate = (val,(ac,upd),D)
            if best is None or candidate<best:
                best = candidate
    return best

def grid(R, active, bad=1):
    # The four terminal widths share their prefix enumeration.
    for pc in product(*(range(1,2**t+1) for t in range(1,R))):
        best = [None]*4
        count = 0
        for rows,ts in prefixes(pc,active,bad):
            count += 1
            for m in range(1,5):
                v,last,D=finish(rows,m,active,bad)
                cand=(v,ts+(last,),D)
                if best[m-1] is None or cand<best[m-1]:
                    best[m-1]=cand
        for m,(v,ts,D) in enumerate(best,1):
            yield {'widths':pc+(m,), 'active':active, 'numerator':v,
                   'loss':str(Fraction(v,8**(R+1))),
                   'prefix_tables':count, 'tables':ts, 'decode':D}

def solve():
    records=[x for R in (1,2,3) for active in (False,True) for x in grid(R,active)]
    base = {len(x['widths']): x['numerator'] for x in records
            if x['active'] and x['widths']==tuple(2**t for t in range(1,len(x['widths'])))+(4,)}
    for x in records:
        R=len(x['widths'])
        excess=Fraction(x['numerator']-base[R],8**(R+1))
        assert excess>=0
        x.update({'excess':str(excess),'pass':excess<=Fraction(1,64)})
    return {'risk_zero_reads':'1/2','grid':records}

if __name__=='__main__':
    print(json.dumps(solve(),indent=2,sort_keys=True))

