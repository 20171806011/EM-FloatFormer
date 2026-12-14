"""Small exact witnesses and nonlinear encoders. Entropies are exponentiated."""
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from math import prod
from fractions import Fraction as F
import json


def geom(outcomes):
    """exp2(N H), represented exactly, outcomes uniformly indexed."""
    c=Counter(outcomes)
    n=sum(c.values())
    return F(n**n,prod(k**k for k in c.values()))


def conditional(group, values):
    return geom(zip(group,values))/geom(group)


world=tuple(product((0,1),repeat=3))
masks=range(8)
order=tuple(permutations(range(3)))
projections=tuple(tuple(tuple(y[j] for j in range(3) if mask>>j&1)
                         for y in world) for mask in masks)


@lru_cache(None)
def stats(labels):
    # All subset entropies, plus both joint targets under three variable roles.
    H=[conditional(labels,col) for col in projections]
    forced=[]
    random=[]
    for a,b,c in order[::2]:
        x=[(y[a],y[b] if y[a]==0 else y[c]) for y in world]
        forced.append(conditional(labels,x))
        # excess of H(A,J,Y_J | label) above full-history J entropy,
        # on twice the normal exponent scale 16, J independent.
        random.append(H[(1<<a)|(1<<b)]*H[(1<<a)|(1<<c)])
    return H,forced,random


def two_slots():
    # Enumerate all 4^8 arbitrary 2-bit labels, modulo relabeling.
    best_t=best_u=None
    win_t=win_u=0
    best_t_and_u=0
    classes=0
    for labels in product(range(4),repeat=8):
        if tuple(dict.fromkeys(labels))!=tuple(range(max(labels)+1)):
            continue
        classes+=1
        mult=prod(4-i for i in range(max(labels)+1))
        H,T,U=stats(labels)
        t,u=T[0],U[0]
        if best_t is None or best_t>t: best_t,win_t=t,0
        if best_u is None or best_u>u: best_u,win_u=u,0
        win_t+=mult*int(t==best_t)
        win_u+=mult*int(u==best_u)
        best_t_and_u+=mult*int(t==1 and u==256)
    assert classes==2795 and best_t==1 and best_u==2**8
    raw=[]
    for m,col in enumerate(projections):
        H,T,U=stats(col)
        half=(2 if not (m&1) else 0)+int(not m&2)+int(not m&4)
        assert T[0]**2==U[0]==2**(8*half)
        raw.append(half)
    return dict(functions=4**8,unlabeled=classes,
                raw_excess_half_bits_both=raw,
                selected=dict(optimal_bits='0',achieving_encoders=win_t),
                independent=dict(optimal_bits='1/2',achieving_encoders=win_u),
                common_optima=best_t_and_u)


def atom(indices,j):
    n=len(indices)
    k=sum(world[y][j] for y in indices)
    return F(n**n,(n-k)**(n-k)*k**k)


def reveal(labels,first=None):
    # A complete shadow transcript. The mode of the initial adaptive probe
    # can depend on the label; reveal every bit again, including repeats.
    groups=[[j for j,v in enumerate(labels) if v==b] for b in range(2)]
    charges=[F(1),F(1),F(1)]
    for layer in ((-1,0,1,2) if first else (0,1,2)):
        refined=[]
        for g in groups:
            if not g:
                continue
            j=first[labels[g[0]]] if layer==-1 else layer
            charges[j]*=atom(g,j)
            refined.extend([z for z in g if world[z][j]==x] for x in (0,1))
        groups=refined
    assert all(len(g)<=1 for g in groups)
    H,T,U=stats(labels)
    for m in masks:
        v=prod(charges[j] for j in range(3) if m>>j&1)
        assert v<=H[m]
        if m==7:
            assert v==H[m]
    for k,(a,b,c) in enumerate(order[::2]):
        assert charges[a]**2*charges[b]*charges[c]<=U[k]
    return charges


def adaptive():
    base={g:reveal(g) for g in product(range(2),repeat=8)}
    tested=0
    for g in base:
        for choose in product(range(3),repeat=2):
            ct=Counter(choose[v] for v in g)
            avail=[(v<<1)|y[choose[v]] for v,y in zip(g,world)]
            A=reveal(g,choose)
            for update in product(range(2),repeat=4):
                after=tuple(update[v] for v in avail)
                B=base[after]
                for i in range(3):
                    assert A[i]<=B[i]*(1<<ct[i])
                tested+=1
    return dict(controllers=tested,all_subset_tests_per_tape=8,
                weighted_joint_tests_per_tape=3,address_bounds_per_controller=3)


def deadlines():
    W=tuple(product((0,1),repeat=2))
    A=tuple(a for a,b in W)
    B=tuple(b for a,b in W)
    X=tuple((a,a*b) for a,b in W)
    values=[]
    for m in product((0,1),repeat=4):
        # Each entry is 2 raised to 8 times the indicated risk.
        t=conditional(m,X)**2
        b=conditional(tuple(zip(A,m)),B)**2
        u=conditional(m,A)**2*conditional(tuple(zip(A,m)),B)
        assert min(t,u)>=2**4                  # one-shot minimum 1/2
        assert u*u*b>=2**16                  # U + b/2 >= 1
        values.append((m,t,b,u))
    # Raw masks, including the constant and the two-bit identity.
    masks_checked=0
    for m in ((0,)*4,A,B,W):
        t=conditional(m,X)**2
        u=conditional(m,A)**2*conditional(tuple(zip(A,m)),B)
        assert u==t
        masks_checked+=1
    key=tuple(a*b for a,b in W)
    gt=next(t for m,t,b,u in values if m==key and b==2**4)
    assert gt<2**6                            # 3/2-h2(1/4) < 3/4
    assert gt==2**12/geom(key)**2
    assert all(t*t*b>=gt*gt*2**4 for m,t,b,u in values)
    # Exact tight mixture for U, one selector bit external to the state.
    ua=next((u,b) for m,t,b,u in values if m==A)
    ub=next((u,b) for m,t,b,u in values if m==B)
    assert ua[0]*ub[0]==2**12 and ua[1]*ub[1]==2**8
    return dict(complete_binary_maps=len(values),coincident_raw_masks=masks_checked,
                one_seal_both='1/2',later_B_limit='1/2',constrained_T='3/2-h2(1/4)',
                constrained_T_exp2_8=str(gt),constrained_U='3/4')


def pinning():
    # First test is log loss for a binary pair whose B is visible only if
    # A=1. Gains: A -> 1, B -> 1/2. Two copies, 3-bit initial seal.
    # Store A1,A2. If exactly one or both are 1, keep first active B.
    # This hand implementation only improves *strictly* by coding across
    # more than one copy, compared to a raw one-copy one-bit program.
    W=tuple(product((0,1),repeat=4))
    def key(x):
        a,b,c,d=x
        return a,c,b if a else d if c else 0
    def active(a,b):
        return a,b if a else 0
    keys=tuple(map(key,W))
    assert len(set(keys))==7
    risks=[conditional(keys,[active(y[j],y[j+1]) for y in W]) for j in (0,2)]
    assert risks==[1,2**4]
    # Total score in bits is 1/4; raw best with 3 stored bits is 1/2.
    return dict(active_symbols=2,initial_slots=3,used_labels=7,
                aggregate_coded='1/4',aggregate_raw='1/2')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('leave assertions enabled')
    print(json.dumps(dict(deadlines=deadlines(),joint=two_slots(),tape=adaptive(),block=pinning()),indent=2))
