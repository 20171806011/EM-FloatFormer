"""Exact arithmetic checks for the annular and fan reductions.
This is not a continuum width computation.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import json


def rot(d):
    x,y=1,0
    for _ in range(abs(d)):
        x,y=3*x-4*y,4*x+3*y
    return Q(x,5**abs(d)),Q(y if d>=0 else -y,5**abs(d))


def times(x,y):
    return x[0]*y[0]-x[1]*y[1], x[1]*y[0]+x[0]*y[1]


def add(x,y):
    return x[0]+y[0],x[1]+y[1]


def sub(x,y):
    return x[0]-y[0],x[1]-y[1]


def sq(x):
    return x[0]**2+x[1]**2


def scale(x,c):
    return x[0]*c,x[1]*c


def det(x,y):
    return x[0]*y[1]-x[1]*y[0]


def near_annulus(r2,b2,t):
    # |sqrt(r2)-sqrt(b2)| <= 6 t^(-3/2)
    h=r2+b2-Q(36,t**3)
    return h<=0 or h*h<=4*r2*b2


def pair_words(t):
    # Locked sample from the integer record scan. Use an even number of
    # middle letters; construct two real words with gap (1/16,0).
    m=(t+3)//4
    w=(Q(1,16),Q(0))
    part=scale(w,Q(t,m))
    u=rot(-1)
    v=rot(-2)
    step=rot(-2)
    total=(0,0)
    D=det(u,v)
    assert abs(D)==Q(4,5)
    for _ in range(m):
        a=det(part,v)/D
        b=det(u,part)/D
        assert -1<=a<=1 and -1<=b<=1
        # Positive and negative deviations about 1/2 give legal words.
        assert add(scale(u,a),scale(v,b))==part
        total=add(total,part)
        u,v=times(u,step),times(v,step)
    assert scale(total,Q(1,t))==w
    # The difference, not either absolute endpoint, is used below.
    return 2*m,w


def annular(t,branch):
    # A, C are zero spacers, a+c fixed. The exact branch differences
    # are rotated by -a. Choose a subset admitting separated endpoints
    # about the origin; this endpoint-shift test concerns geometry only.
    # The two branch words themselves are checked independently above.
    reps=[]
    ids=[]
    for j in range(0,128,2):
        v=times(rot(-j),branch)
        a,b=scale(v,Q(-1,2)),scale(v,Q(1,2))
        if all(sq(sub(x,y))*t>4 for x in (a,b) for y in reps) and (
                sq(sub(a,b))*t>4):
            reps.extend([a,b])
            ids.append(j)
    pairs=[sub(reps[2*j+1],reps[2*j]) for j in range(len(ids))]
    assert all(t**3*sq(sub(x,y))>32 for x,y in product(pairs,repeat=2) if x!=y)
    assert len(set(pairs))==len(ids)
    assert max(sq(sub(x,y)) for x,y in product(reps,repeat=2))<=1
    b2=sq(branch)
    # Perturb endpoints in the permitted squared distance budget.
    delta=Q(1,t*(isqrt(t-1)+1))
    jitter=[add(x,(delta if i%2==0 else -delta,0)) for i,x in enumerate(reps)]
    assert all(t**3*sq(sub(x,y))<=8 for x,y in zip(reps,jitter))
    assert min(sq(sub(x,y))*t for x,y in product(jitter,repeat=2) if x!=y)>4
    assert all(near_annulus(sq(sub(jitter[2*j+1],jitter[2*j])),b2,t)
               for j in range(len(ids)))
    edge={(i,j) for i,x in enumerate(jitter) for j,y in enumerate(jitter)
          if near_annulus(sq(sub(x,y)),b2,t)}
    h=len(jitter)
    codeg=max(sum((i,k) in edge and (j,k) in edge for k in range(h))
              for i,j in product(range(h),repeat=2) if i!=j)
    assert codeg<=14
    assert len(edge)**2<=15*h**3
    return dict(T=t,spacers=ids,representatives=h,ordered_edges=len(edge),
                max_codegree=codeg)


def lattice():
    # Independent case with nonzero common-neighbor counts.
    pts=[(Q(i,20),Q(j,20)) for i in range(13) for j in range(13)]
    t=2690
    assert Q(1,400)*t>4 and 2*Q(12,20)**2<=1
    adj=[{k for k,y in enumerate(pts) if near_annulus(sq(sub(x,y)),Q(1,16),t)}
         for x in pts]
    codeg=max(len(a&b) for i,a in enumerate(adj) for b in adj[i+1:])
    edges=sum(map(len,adj))
    assert 0<codeg<=14 and edges**2<=15*len(pts)**3
    return dict(T=t,representatives=len(pts),ordered_edges=edges,max_codegree=codeg)


def fan():
    # F_d(i,j) = i+d*j over a finite prime field. This abstract fan can
    # have collisions, but every off-diagonal pair hits at ≤1 parameter.
    cases=checks=0
    max_hits=0
    for q in (5,7,11,13,17,19,23):
        for a in range(1,9):
            for b in range(2,7):
                if max(a,b)>q:
                    continue
                n=a*b
                collisions=0
                sizes=[]
                for d in range(q):
                    vals=[(i+d*j)%q for i in range(a) for j in range(b)]
                    size=len(set(vals))
                    by=sum(vals.count(x)**2 for x in set(vals))
                    assert n*n<=size*by
                    off=by-n
                    max_hits=max(max_hits,off)
                    collisions+=off
                    checks+=n*(n-1)
                    sizes.append(size)
                assert collisions<=n*(n-1)
                if 2*max(sizes)<=q:
                    assert n<=2*max(sizes)
                    cases+=1
    assert cases>0 and max_hits>0
    return dict(ordered_checks=checks,small_image_instances=cases,
                max_collisions_on_a_row=max_hits)


def ceiling5(s):
    # Exact upward rounding by integer comparisons, no floating roots.
    a,b=0,1
    while b**5<s:
        b*=2
    while b-a>1:
        k=(a+b)//2
        if k**5>=s:
            b=k
        else:
            a=k
    return b


def constants():
    count=0
    for m in range(100,2401):
        for shift in (-2,0,2):
            t=2**m+shift
            n=t//1024
            s=isqrt(t-1)+1
            p=ceiling5(s)
            assert 512<=p and p**4<=s<=p**5 and s*s<=4*t
            assert t<=2048*n and 4*(24*n)+t//4<=t
            assert n**5*t*2**77>=t**6*2**22
            assert p**6>2**6*5*s
            assert (1024*t)**4>15*(5*s)**3*t*t*p**4
            count+=1
    return count


if __name__=="__main__":
    l,v=pair_words(2690)
    print(json.dumps(dict(exact_pair_length=l,exact_gap="1/16",
        annuli=[annular(t,v) for t in (2690,27686,30376,58062)],
        lattice=lattice(),fan=fan(),constant_checks=constants()),indent=2,sort_keys=True))

