#!/usr/bin/env python3
"""Independent, bounded checks for P4. No dependencies, optimization or files."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from json import dumps

if not __debug__:
    raise SystemExit("Run without -O; assertions are required.")

S = 'ABLH'
z, half, one = Q(0), Q(1,2), Q(1)
# Joint kernels: rows X_t; columns X_(t+1); all entries scaled by 8.
K = {'A': ((1,0),(3,0)), 'B': ((0,3),(0,1)),
     'L': ((2,0),(1,1)), 'H': ((1,1),(0,2))}


def p(x):
    return (1+2*x)/8


def see(x, a):
    return (p(x), p(1-x), Q(1,4), Q(1,4))[S.index(a)]


def post(x, a):
    return (z, one, x/2, (1+x)/2)[S.index(a)]


def step(v, a):
    return tuple(sum(v[i]*K[a][i][j] for i in range(2))/8 for j in range(2))


def f2(s, a):
    return int(a in 'BH')


def c3(s, a):
    return {'A':0, 'B':2, 'L':int(s==2), 'H':1+int(s>0)}[a]


def c2(s, a, t):
    if a in 'AB': return int(a=='B')
    if t % 2: return 1 if a=='H' else s
    return 0 if a=='L' else s


def exact_words():
    for i in (0,1):
        for j in (0,1):
            assert all(K[a][i][j] >= 0 for a in S)
            assert sum(K[a][i][j] for a in S)==4
    maxlr = one
    maxima=[z,z,z,z]
    n = [0]*8
    totals = [[z,z,z] for _ in range(8)]

    def visit(t, columns, state):
        nonlocal maxlr
        n[t]+=1
        ll = [sum(v) for v,_,_ in columns]
        assert min(ll)>0
        maxlr = max(maxlr, ll[1]/ll[0],ll[0]/ll[1])
        assert maxlr <= 3
        for i,(v,q,x) in enumerate(columns):
            assert sum(v)==q and v[1]==q*x and z<=x<=one
            assert sum(step(v,'A'))==q*p(x)
            totals[t][i]+=q
        x=columns[-1][2]
        f,g,h=state
        assert h==int(x >= Q(1+(t%2),3))
        assert g==int(x>=Q(1,3))+int(x>=Q(2,3))
        reps=[(Q(1,4),Q(3,4))[f],(Q(1,6),half,Q(5,6))[g],
              ((Q(1,6),Q(2,3)),(Q(1,3),Q(5,6)))[t%2][h],half]
        for i,(y,cap) in enumerate(zip(reps,[Q(1,16),Q(1,24),Q(1,12),Q(1,8)])):
            err=abs(p(y)-p(x))
            maxima[i]=max(maxima[i],err)
            assert err<=cap
        if t < 7:
            for a in S:
                visit(t+1,[(step(v,a),q*see(x,a),post(x,a)) for v,q,x in columns],
                      (f2(f,a),c3(g,a),c2(h,a,t)))
    visit(0,[((1-x,x),one,x) for x in (z,one,half)],(0,1,1))
    assert n==[4**t for t in range(8)] and maxlr==3
    assert totals==[[one]*3 for _ in n]
    return dict(word_count=sum(n),word_start_pairs=3*sum(n),depth_counts=n,
                max_likelihood_ratio=str(maxlr),max_observed_errors=list(map(str,maxima)))


def radius(labels, ys):
    bins=[set(), set()]
    for s,y in zip(labels,ys):
        bins[s].add(y)
    r=max((max(b)-min(b))/2 for b in bins if b)
    tied=bool(bins[0]&bins[1])
    rc=(max(ys)-min(ys))/2 if tied else r
    return r,rc,tied


def two_steps():
    y1=[post(half,a) for a in S]
    y2=[post(x,a) for x in y1 for a in S]
    assert len(set(y1))==4
    y1,y2=[p(v) for v in y1],[p(v) for v in y2]
    assert y2[6]==y2[3]==Q(1,4)  # BL / AH
    bins=[Counter(),Counter()]
    failures=0
    examples=[None,None]
    for first in product(range(2), repeat=4):
        r1,s1,_=radius(first,y1)
        for nxt in product(range(2), repeat=8):
            second=[nxt[4*i+j] for i in first for j in range(4)]
            r2,s2,_=radius(second,y2)
            r,s=max(r1,r2),max(s1,s2)
            for i,v in enumerate((r,s)):
                if not bins[i] or v<min(bins[i]):
                    examples[i]=[list(first),list(nxt)]
                bins[i][v]+=1
            if r<Q(5,64):
                # Endpoints at t=2 are AA and AB.
                if second[6]!=second[0] or second[3]!=second[1] or second[0]==second[1]:
                    failures+=1
                if r==Q(1,16):
                    intervals=[]
                    for k in (6,3):
                        values=[v for j,v in enumerate(y2) if second[j]==second[k]]
                        intervals.append((max(values)-r,min(values)+r))
                    assert intervals==[(Q(3,16),)*2,(Q(5,16),)*2]
    assert not failures and min(bins[0])==Q(1,16) and min(bins[1])==Q(5,64)
    assert all(sum(b.values())==4096 for b in bins)
    return dict(schedules=4096, first_collision_obstruction_violations=failures,
                optima=list(map(lambda b:str(min(b)),bins)),
                radius_counts=[{str(k):b[k] for k in sorted(b)} for b in bins],
                attaining_schedules=examples)


def dyadic_witnesses():
    # q_t is realizable from the stationary start. For q<1/2 the two forced
    # parent distances are 1-q and the two forced child distances (1+q)/2.
    bounds=[]
    qs=[]
    for t in range(1,97):
        k=(2**t)//3
        q=half
        for j in range(t):
            q=post(q,'H' if k>>j&1 else 'L')
        assert q==Q(2*k+1,2**(t+1)) and abs(q-Q(1,3))==Q(1,3*2**(t+1))
        assert z<q<half
        b=min(1-q,(1+q)/2)/8
        assert b<Q(1,12) and Q(1,12)-b<=Q(1,24*2**(t+1))
        bounds.append(b)
        qs.append(q)
    ix=(0,1,2,7,31,63,95)
    return dict(checked=96,attained_limit=sum(b==Q(1,12) for b in bounds),
                samples=[[i+1,str(qs[i]),str(bounds[i])] for i in ix])


if __name__=="__main__":
    print(dumps(dict(model="P4-passive",words=exact_words(),
                     two_steps=two_steps(),lower_witnesses=dyadic_witnesses()),
                sort_keys=True,indent=2))
