"""Independent base-four plant and exact visible/hidden timing checks."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import deque
import json

import mode_controller as mc

PROFILES = ("hidden","late","early")
MODES = tuple(product((1,2),(-1,1)))
REFERENCES = (Q(319,320),Q(159,160),Q(507,512))


def digit_word(n,j):
    return sum(3*4**(n-b-1) for b in range(n) if j&(1<<b))


def projected(n,profile,m):
    return tuple(digit_word(n,i) for i in mc.unpack(n,profile,m))


def trunc(profile,a,i,K):
    x,r,s,w,u,v = a
    d,y,h,(kind,b),_ = i
    load = lambda val,bit:(val+3*bit*K)//4
    if profile=="hidden":
        return (load(x,d),0,0,0,0,0)
    if y is None:
        r,s = s//4,0
    else:
        r,s = load(r,y[0]),load(s,y[1])
    w = load(w,h)
    if profile=="early":
        if kind=="U":
            u,v = load(u,b),v//4
        else:
            u,v = 0,load(v,b)
    return (0,r,s,w,u,v)


def transfer(n,profile):
    width,late = mc.names(n,profile)
    reps = [projected(n,profile,i) for i in range(width)]
    assert len(set(reps))==width and not any(reps[0])
    alpha = list(mc.all_inputs())
    assert len(alpha)==160
    seen = {0}
    queue = deque([0])
    answers = set()
    while queue:
        m = queue.popleft()
        for x in alpha:
            j = mc.step(n,profile,m,x)
            assert reps[j]==trunc(profile,reps[m],x,4**n)
            if j not in seen:
                seen.add(j)
                queue.append(j)
        for mode in (MODES if profile=="early" else [None]):
            a = mc.command(n,profile,m,mode)
            assert len(a)==9 and sum(v*v for v in a)==1
            for z in (-1,1):
                answers.add(mc.rewrite(n,profile,m,z,mode))
    assert seen==set(range(width))
    assert answers==set(range(late))
    return [n,profile,width,late,width*len(alpha)]


def scalar(x):
    # S(x) with denominators cleared first.
    return (16-x*x)/(16+x*x),8*x/(16+x*x)


def actual(x,i):
    u,a,b,w,v,p,z = x
    d,y,h,(kind,r),l = i
    shift = lambda t,bit:(t+3*bit)/4
    a,b = (b/4,Q(0)) if y is None else (shift(a,y[0]),shift(b,y[1]))
    v,p = (shift(v,r),p/4) if kind=="U" else (Q(0),shift(p,r))
    return shift(u,d),a,b,shift(w,h),v,p,shift(z,l)


def law(x,a,mode):
    j,s = mode
    m,y,_,w,u,v,z = x
    qx,qy = scalar(w)
    dot = lambda left,right:sum(h*k for h,k in zip(left,right,strict=True))
    axis = ((16-u*u-v*v)/(16+u*u+v*v),8*u/(16+u*u+v*v),8*v/(16+u*u+v*v))
    c1 = 4*s*dot(a[2:4],scalar(y)) if j==1 else Q(0)
    c2 = 3*s*dot(a[4:7],axis) if j==2 else Q(0)
    return [q/16 for q in [2*dot(a[:2],scalar(m)),c1*qx,c1*qy,c2,dot(a[7:],scalar(z))]]


def integrate(x,n,profile,m):
    total = Q(0)
    for mode in MODES:
        early = mode if profile=="early" else None
        late = mode if profile=="late" else None
        a = mc.command(n,profile,m,early)
        b = law(x,a,mode)
        assert sum(map(abs,b))<1
        for z in (-1,1):
            ell = mc.rewrite(n,profile,m,z,early)
            r = [mc.answer(n,profile,ell,j,late) for j in range(5)]
            for truth in product((-1,1),repeat=5):
                mass = (1+z*sum(u*v for u,v in zip(b,truth)))/2
                total += mass*sum((u-v)**2 for u,v in zip(r,truth))/(4*32*5)
    err = total-REFERENCES[PROFILES.index(profile)]
    assert 0<=err<=Q(2,16**n)
    return err


def check():
    pair_total=0
    for n in range(13):
        for j in range(mc.size(n)):
            u,v = mc.pair(n,j)
            assert not v or u<v&-v
            assert mc.rank_pair(n,u,v)==j
            pair_total += 1
    trans = [transfer(n,p) for n in range(3) for p in PROFILES]
    rng = Random(20261212)
    alpha = tuple(mc.all_inputs())
    words = [[rng.choice(alpha) for _ in range(t)] for t in (0,1,4,17,37)]
    words += [[alpha[-1]]*20, [(1,(1,1),1,("U",1),1)]*24]
    positive = 0
    count = 0
    for n,word in product((0,2,4,8),words):
        x=(Q(),)*7
        states=[0,0,0]
        for i in word:
            x=actual(x,i)
            states=[mc.step(n,p,m,i) for p,m in zip(PROFILES,states)]
        for p,m in zip(PROFILES,states):
            reps = projected(n,p,m)
            expected = (x[0],0,0,0,0,0) if p=="hidden" else (
                (0,*x[1:4],0,0) if p=="late" else (0,*x[1:6]))
            assert list(reps)==[int(t*4**n) for t in expected]
            err = integrate(x,n,p,m)
            positive += int(err>0)
            count += 1
    assert positive>0
    return {"integer_pair_roundtrips":pair_total,"n_timing_M_L_edges":trans,
            "raw_measurement_risks":count,"positive_excess":positive,
            "full_edges":sum(t[-1] for t in trans),"seed":20261212}


if __name__=="__main__":
    print(json.dumps(check(),indent=2,sort_keys=True))
