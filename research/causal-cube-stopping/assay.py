"""Exact causal evaluation from a controller, not an assumed optimal audit.

A plan exposes an integer partition of the currently possible seed atoms and
a public-state transition. Values are 5-vectors: the four signed losses, then
the unsigned conditional-bias envelope. Averages over launch labels never
maximize over the fixed world first. The same convention applies to fixed cuts.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product

SIGNS = (-1,1)
WORLDS = tuple(product(SIGNS,repeat=2))
ZERO = (0,)*5


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def worse(x, y):
    return tuple(map(max,x,y))


def combine(now, later):
    # row zero: terminal sum; row one: compulsory predictable audit;
    # remaining rows: one row for each ex ante fixed evaluation cut.
    t = len(later)-2
    return (add(now,later[0]), worse(now,later[1]) if t else now, now)+later[2:]


def score(T, weights, move, shift, start):
    assert T>0 and min(weights)>0
    @cache
    def visit(t, ids, state):
        if t==T:
            return (ZERO,ZERO)
        rows=[]
        for q in (0,1):
            groups={a:[] for a in SIGNS}
            for i in ids:
                groups[move(t,state,q,i)].append(i)
            future=(ZERO,)*(T-t+1)
            x=0
            for a,group in groups.items():
                if not group:
                    continue
                x += a*sum(weights[i] for i in group)
                for z in SIGNS:
                    child=visit(t+1,tuple(group),shift(t,state,q,a,z))
                    future=tuple(map(add,future,child))
            # At the terminal stage there is no sign to average. Each preceding
            # stage carries one more power of two for the raw sign branches.
            x <<= T-t-1
            rows.append(combine(tuple(-h[q]*x for h in WORLDS)+(abs(x),),future))
        return tuple(map(worse,*rows))
    result=visit(0,tuple(range(len(weights))),start)
    calls=visit.cache_info().currsize
    visit.cache_clear()
    return result, sum(weights) << (T-1), calls


def summarize(batch):
    assert batch and len({den for _,den,_ in batch})==1
    total,stopped,*cuts=(tuple(sum(row) for row in zip(*block))
                         for block in zip(*(x for x,_,_ in batch)))
    den=len(batch)*batch[0][1]
    D=F(max(total[:4]),2*den)
    A=F(max(stopped[:4]),2*den)
    J=tuple(F(max(c[:4]),2*den) for c in cuts)
    B=F(stopped[4],den)
    H=tuple(F(c[4],den) for c in cuts)
    assert B/4<=A<=B/2 and all(b/4<=d<=b/2 for b,d in zip(H,J))
    assert max(J)<=A and D<=sum(J) and 0<=D
    return (D,A,max(J)),(B,max(H)),J,sum(x[2] for x in batch)


def weighted_word(words, weights, O, alternate):
    T=len(words[0])
    def move(t,parity,q,i):
        return O[q]*words[i][t]*(-1 if parity>>q&1 else 1)
    def shift(t,parity,q,a,z):
        return parity^(1<<q) if alternate else parity
    return score(T,weights,move,shift,0)

