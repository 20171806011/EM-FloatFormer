#!/usr/bin/env python3
"""Exact finite audits of the anchored small-block result (no recordings downloaded)."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import defaultdict
import json

ZERO=(F(0),F(0))
ONE=(F(1),F(0))
TWO=(F(2),F(0))


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def neg(x):
    return -x[0],-x[1]


def conj(x):
    return x[0],-x[1]


def mul(x,y):
    return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]


def sqmod(x):
    return x[0]*x[0]+x[1]*x[1]


def plus(x):
    return tuple(map(sum,zip(*x,strict=True)))


def scale(x,r):
    return x[0]*r,x[1]*r


def dot_real(x,y):
    return sum(a*c+b*d for (a,b),(c,d) in zip(x,y,strict=True))


def signature(x):
    return (x[0],plus(x),tuple(plus([mul(x[i+j],conj(x[j])) for j in range(len(x)-i)]) for i in range(len(x))))


def boxed(a,b):
    c=mul(a,conj(b))
    return scale(c,1/sqmod(b))


def mirror(x):
    return tuple(mul(boxed(x[0],conj(x[-1])),conj(v)) for v in reversed(x))


def filt(p,q):
    return (q[0],)+tuple(add(q[i],mul(p,q[i-1])) for i in range(1,len(q)))+(mul(p,q[-1]),)


def check_small(n):
    # Both positive and negative imaginary components, including zero endings.
    alphabet=tuple(product(map(F,(-1,0,1)),repeat=2))
    deck=defaultdict(list)
    for v in product(alphabet,repeat=n):
        if v[0]!=ZERO:
            deck[signature(v)].append(v)
    sub_pairs=0
    ambiguous=0
    for states in deck.values():
        if len(states)>1:
            ambiguous+=1
            for x,y in combinations(states,2):
                assert n==4
                assert y[-1]==x[-1]
                assert sqmod(x[0])==sqmod(x[-1])!=0
                assert mirror(x)==y
                sub_pairs+=1
    return {'blocks':sum(map(len,deck.values())), 'classes':len(deck),
            'ambiguous_classes':ambiguous, 'collision_pairs':sub_pairs}


def exact_eval(w,z):
    s=ZERO
    for x in reversed(w):
        s=add(x,mul(z,s))
    return s


def quant_pair_tolerances():
    X,Y,Z=[tuple((F(a),F(0)) for a in v) for v in
           [(1,2,1,3,2),(1,3,2,1,2),(1,1,4,1,2)]]
    assert signature(X)==signature(Y)!=signature(Z)
    assert X[0]==Y[0]==Z[0]==ONE and X[-1]==Y[-1]==Z[-1]==TWO
    assert plus(X)==plus(Y)==plus(Z)==(F(9),F(0))
    assert mirror(X)!=Y
    signed=[exact_eval(v,neg(ONE)) for v in (X,Y,Z)]
    assert signed==[neg(ONE),ONE,(F(5),F(0))]
    return {'minus_one_raw_signed':[int(k[0]) for k in signed],
            'minus_one_raw_power':[int(sqmod(k)) for k in signed],
            'all_power_required_bits':1,'all_signed_required_bits':2}


def verify_family():
    certified=0
    for j in range(-40,41):
        t=F(j,7)
        u=((1-t*t)/(1+t*t),2*t/(1+t*t))
        u2=mul(u,u)
        rec=conj(u)
        p=scale(conj(u2),2)
        k=scale(add(ONE,u2),-F(1,2))
        x=filt(p,(ONE,add(k,u),add(k,neg(u)),u2))
        y=filt(p,(ONE,add(k,neg(u)),add(k,u),u2))
        assert signature(x)==signature(y) and x[-1]==y[-1]==TWO
        assert x[0]==y[0]==ONE and plus(x)==plus(y)==ZERO
        d=tuple(add(a,neg(b)) for a,b in zip(x[1:4],y[1:4],strict=True))
        assert d==(scale(u,2),scale(add(scale(rec,2),neg(u)),2),scale(rec,-4))
        # Choose many honest fixed linear real functionals in this direction's orthogonal hyperplane
        # with pairwise distinct support on the earlier/middle/later taps.
        flat=[p for c in d for p in c]
        pivot=next(i for i,p in enumerate(flat) if p)
        for m in range(1,8):
            A=[F((-1)**(m*i)*(i+1)*(m+1)) for i in range(6)]
            A[pivot]= -sum(q*w for i,(q,w) in enumerate(zip(A,flat,strict=True)) if i!=pivot)/flat[pivot]
            A=list(zip(A[::2],A[1::2],strict=True))
            assert dot_real(A,x[1:4])==dot_real(A,y[1:4]) and sqmod(d[0])==4
            certified+=1
    return {'rational_unit_orientations':81,'orthogonal_fixed_real_probe_checks':certified}


def five_positive_collisions():
    old=defaultdict(list)
    for nums in product(range(1,5),repeat=5):
        x=tuple((F(i),F(0)) for i in nums)
        old[signature(x)].append(x)
    ambiguous=nontrivial=0
    for xs in old.values():
        for x,y in combinations(xs,2):
            if x[0]!=x[-1]:
                nontrivial+=1
            elif mirror(x)!=y:
                nontrivial+=1
            ambiguous+=1
    return {'five_positive_grid_population':4**5,'exact_anchor_power_collision_pairs':ambiguous,
            'nontrivial_anchored_pairs':nontrivial}


def main():
    print(json.dumps({'length3':check_small(3),'length4':check_small(4),
                     'finite_fixture':quant_pair_tolerances(),'fixed_real_family':verify_family(),
                     'positive_grid':five_positive_collisions()},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
