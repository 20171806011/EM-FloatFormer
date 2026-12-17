"""Exact finite checks for the proposed hard-limited streaming model. No signal captures."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product


def approx_prefix(y, stride):
    total=0
    qs=[0]
    for i,v in enumerate(y,1):
        total+=v
        if i%stride==0:
            qs.append(stride*round(F(total,stride)))
    assert all(abs(x-y)<=2*stride for x,y in zip(qs,qs[1:]))
    return [qs[i//stride] for i in range(len(y)+1)]


def check_sketch():
    checks=0
    for n in range(3,11):
        for y in product((-1,1),repeat=n):
            exact=[0]
            for s in y:
                exact.append(s+exact[-1])
            for a in range(1,n+1):
                qs=approx_prefix(y,a)
                for i in range(n):
                    for j in range(i+1,n+1):
                        assert abs(qs[j]-qs[i]-exact[j]+exact[i])<=3*a
                        checks+=1
    print(f'PASS {checks} old-prefix interval reconstructions')


def check_packing():
    checks=0
    for L in range(8,23,2):
        for h in range(1,L//4+1):
            groups=min(3,9//(L//(2*h)))
            if groups==0:
                continue
            per=L//(2*h)
            N=2*L*groups
            for vals in product((-1,1),repeat=groups*per):
                y=[]
                for g in range(groups):
                    for v in vals[g*per:(g+1)*per]:
                        y.extend([v]*h+[-v]*h)
                    remains=L-2*h*per
                    y.extend([v for _ in range(remains//2) for v in (1,-1)])
                    y.extend([1]*L)
                assert len(y)==N
                for k,bit in enumerate(vals):
                    g,j=divmod(k,per)
                    t=(2*g*L)+2*j*h+h
                    assert sum(y[t:t+L])==t-2*g*L-h*bit
                    checks+=1
    print(f'PASS {checks} genuinely shifted burst windows isolate the pre-burst hidden bit')


def check_timing():
    checks=0
    for L in range(16,81):
        N=3*L+1
        for h in range(1,L//8+1):
            m=h*(L//(4*h))
            assert 0<h<=m and 4*m<=L
            for tau in range(N-L+1):
                B=[i for i in range(0,N-m+1,m) if tau<=i and i+m<=tau+L]
                assert B and B[0]+m-tau<=2*m
                # Any intervening coarse alarm, once in the true event, sees
                # both adjacent fine grid cuts through the last 2m window.
                for t in range(m,B[0]+m+1,m):
                    if t<=tau:
                        continue
                    cuts=range(max(0,t-2*m),t+1,h)
                    left=(tau//h)*h
                    right=((tau+h-1)//h)*h
                    assert left in cuts and right in cuts
                    checks+=1
    print(f'PASS {checks} causal deadline/ring-cut checks')


def check_votes():
    det=0
    for n in range(2,9):
        for t in range(1,n-1):
            for signs in product((-1,1),repeat=n):
                # The t-th fine block is allowed to straddle the onset.
                quiet=all(sum(signs[k:t])<0 for k in range(t))
                live=all(sum(signs[t+1:k])>0 for k in range(t+2,n+1))
                if quiet and live:
                    scores=[sum(signs[k:]) for k in range(n+1)]
                    assert all(k in (t,t+1) for k,v in enumerate(scores) if v==max(scores))
                    det+=1
    stoch=0
    # Direct finite-walk crossing probability from a rational transition table.
    # Leaving after crossing preserves probability and does not assume Markov
    # for any other part of the physical detection pipeline.
    for p in (F(1,100),F(1,20),F(1,8),F(1,4),F(1,3)):
        live={0:F(1)}
        hit=F(0)
        for n in range(1,31):
            counts=defaultdict(F)
            for state,p0 in live.items():
                for step,pr in [(-1,1-p),(1,p)]:
                    if state+step>=0:
                        hit+=p0*pr
                    else:
                        counts[state+step]+=p0*pr
            live=counts
            assert sum(live.values())+hit==1
            assert hit*hit<=4*p*(1-p)
            stoch+=1
    print(f'PASS {det} pre/post pure-vote score winners and {stoch} exact walk-risk checks')


def check_polarity_foil():
    n,L,tau=8,4,2
    p=F(2,3)
    hist=[defaultdict(F),defaultdict(F)]
    for y in product([-1,1],repeat=n):
        v=tuple(abs(sum(y[i:i+2])) for i in range(n-1))
        for k,sign in enumerate((-1,1)):
            w=F(1)
            for i,b in enumerate(y):
                w*=((p if b==sign else 1-p) if tau<=i<tau+L else F(1,2))
            hist[k][v]+=w
    assert hist[0]==hist[1] and sum(hist[0].values())==1
    print('PASS two opposite bursts induce the identical full magnitude-scan law, not the signed relation')


if __name__=='__main__':
    check_sketch()
    check_packing()
    check_timing()
    check_votes()
    check_polarity_foil()
