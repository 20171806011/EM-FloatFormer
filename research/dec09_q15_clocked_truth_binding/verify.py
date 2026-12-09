#!/usr/bin/env python3
"""Independent exact grid world checks, anchor design, and a finite blind gate fixture."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import floor
from random import Random
from binding import model, qualify

def row(a,b,l,u):
    return {'record':(a,b),'truth':(l,u)}

def worlds():
    rng=Random(150412)
    all_clocks=[]
    for base,ds in product(range(-14,12),product((1,2),repeat=4)):
        f=[base]
        for d in ds: f.append(f[-1]+d)
        all_clocks.append(f)
    accepted=rejected=checked=0
    for a,b in combinations(range(5),2):
        for l in range(-6,8):
            for u in range(l,min(l+2,8)+1):
                aa=[row(a,b,l,u)]
                exact=model((1,2),aa)
                assert exact is not None
                fit=[f for f in all_clocks if f[a]<=u and l<=f[b]]
                for x in range(5):
                    L,U=exact
                    assert (L(x),U(x))==(min(f[x] for f in fit),max(f[x] for f in fit))
                    checked+=1
    ints=[(a,b) for a in range(5) for b in range(a,5)]
    yy=[(l,u) for l in range(-3,9) for u in range(l,l+4)]
    for _ in range(2200):
        aa=[row(*rng.choice(ints),*rng.choice(yy)) for j in range(rng.choice((1,2,3,4)))]
        fit=[]
        for f in all_clocks:
            # Independently check nonempty marker-image/window intersection.
            if all(max(f[a],l)<=min(f[b],u)
                   for a,b,l,u in ((*z['record'],*z['truth']) for z in aa)):
                fit.append(f)
        bounds=model((1,2),aa)
        assert bool(fit)==(bounds is not None)
        if not fit:
            rejected+=1
            continue
        accepted+=1
        L,U=bounds
        for i in range(5):
            assert (L(i),U(i))==(min(f[i] for f in fit),max(f[i] for f in fit))
            checked+=1
        # Construct the same clock and recorder time realizing a candidate
        # true event point, not merely unrelated extremal endpoints.
        a,b=rng.choice(ints)
        t=Q(rng.randrange(int(2*L(a)),int(2*U(b)+1)),2)
        if t<=L(b):
            # L is piecewise linear; enumerate every intersection among
            # its finitely many constituent affine lines on this record.
            lin=[(k,l-k*q) for z in aa for q,l in ((z['record'][1],z['truth'][0]),)
                 for k in (1,2)]
            cuts={Q(a),Q(b)}
            for (k,c),(kp,cp) in combinations(lin,2):
                if k!=kp:
                    v=Q(cp-c,k-kp)
                    if a<=v<=b: cuts.add(v)
            cuts=sorted(cuts)
            if a==b:
                x=Q(a)
            else:
                lo,hi=next((lo,hi) for lo,hi in zip(cuts,cuts[1:]) if L(lo)<=t<=L(hi))
                x=lo+(hi-lo)*(t-L(lo))/(L(hi)-L(lo))
            f=L
        else:
            lam=Q(t-L(b),U(b)-L(b))
            f=lambda x:(1-lam)*L(x)+lam*U(x)
            x=Q(b)
        assert a<=x<=b and f(x)==t
        assert all(f(z['record'][0])<=z['truth'][1] and f(z['record'][1])>=z['truth'][0] for z in aa)
    print(f'PASS sharp two-ended anchors at {checked:,} ticks ({accepted:,} random feasible, {rejected:,} inconsistent panels), with single-clock event witnesses')

def example(anchors,presence=False,events=None):
    return {'clock_and_receipts_eligible':True,'catalog_complete_for_scope':True,
            'one_catalog_event_present':presence,'relative_rate':(Q(9999,10000),Q(10001,10000)),
            'anchors':anchors,'candidate_window':(Q(59999,1000),Q(60001,1000)),
            'events':events or [{'event_id':str(t),'truth_interval':(t,t)}
                                for t in (Q(59996,1000),Q(60004,1000))]}

def example_gate():
    D=Q(1,15000)
    minus=lambda x:x-D*min(x,120-x)
    plus=lambda x:x+D*min(x,120-x)
    a=[row(0,0,0,0),row(120,120,120,120)]
    doc=example(a,True)
    assert all(f(0)==0 and f(120)==120 for f in (minus,plus))
    t0,t1=(e['truth_interval'][0] for e in doc['events'])
    c,d=doc['candidate_window']
    assert minus(c)<=t0<=minus(d)<t1 and t0<plus(c)<=t1<=plus(d)
    assert qualify(doc)['status']=='ambiguous_time_binding'
    for f,t in ((minus,t0),(plus,t1)):
        # New independently paired anchor, one millisecond allowed.
        new=a+[row(60,60,f(60)-Q(1,1000),f(60)+Q(1,1000))]
        assert qualify(example(new,True))['compatible_ids']==[str(t)]
    sparse=example([row(30,30,30,30),row(90,90,90,90)],False,
                   [{'event_id':'unique','truth_interval':(60,60)}])
    assert qualify(sparse)['status']=='unique_possible_presence_unproved'
    sparse['one_catalog_event_present']=True
    assert qualify(sparse)['status']=='time_binding_given_external_presence'
    sparse['clock_and_receipts_eligible']=False
    assert qualify(sparse)['status']=='blocked_unverified_clock_or_receipt'
    print('PASS 120-second identical-end-anchor two-event alias, center pulse repair, and blocked presence controls')

def placement():
    checked=0
    for T in range(1,13):
        for count in range(1,min(T+1,5)+1):
            k=count
            interior=[Q((2*i+1)*T,2*k) for i in range(k)]
            def radius(A):
                knots=[Q(0),Q(T)]+[(x+y)/2 for x,y in zip(A,A[1:])]
                return max(min(abs(t-a) for a in A) for t in knots)
            assert radius(interior)==Q(T,2*k)
            for pos in combinations(map(Q,range(T+1)),k):
                assert radius(pos)>=Q(T,2*k)
                # All equal-zero reports admit opposite extreme drifts for
                # any finite choice of marker positions.
                rho,eta=Q(1,10000),Q(1,1000)
                g=lambda t:eta+rho*min(abs(t-a) for a in pos)
                assert all(g(a)==eta for a in pos)
                where=[Q(0),Q(T)]+[(x+y)/2 for x,y in zip(pos,pos[1:])]
                assert max(g(t) for t in where)==eta+rho*radius(pos)
                checked+=1
    for eta,rho,T,g in ((Q(0),Q(1,10000),120,Q(8,1000)),
                        (Q(1,1000),Q(1,10000),120,Q(8,1000))):
        k=floor(rho*T/(g-2*eta))+1
        assert 2*eta+rho*T/k<g
        if k>1: assert 2*eta+rho*T/(k-1)>=g
    print(f'PASS {checked:,} anchor layouts, tight adaptive-zero-tape radius and strict equality cases')

if __name__=='__main__':
    worlds()
    example_gate()
    placement()
