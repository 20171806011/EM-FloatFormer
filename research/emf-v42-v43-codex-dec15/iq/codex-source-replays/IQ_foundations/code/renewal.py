#!/usr/bin/env python3
"""Controlled binary refresh. Standalone exact tests of the proof in PROOFS.zh.md.

State initially hidden and fair. Read reveals X perfectly but causes a flip
with probability d before the next turn. Skip leaves X intact. Afterwards
an independent public reset with probability rho replaces X with a fresh
unobserved fair bit. Only a label passes to the next turn; time is public.
No correctness feedback. Price lambda times reads is added to error.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import json, argparse
HALF=F(1,2)
BIT=(0,1)

def period(rho,d,L):
    """One scheduled opportunity every L ticks. The opportunity is used
    unless the label already encodes confidence in zero."""
    z=1-rho; c=HALF-d; t=z**L
    k=t*(HALF-c*t)/(1-(1-d)*t)
    reads=(1-k)/L
    err=((L-1)*HALF-c*(z-t)/rho+d*k)/L
    return err,reads

def support(rho,d,price):
    assert 0<rho<1 and 0<d<HALF and price>=0
    cap=d+(HALF-d)/rho
    if price<d:return price,['always'],0
    if price>=cap:return HALF,['never'],0
    best=HALF;choices=[];L=0
    # For every larger length the cost is at least 1/2-cap/(L+1).
    # Strict inequality keeps all tying periodic minima in this case.
    while HALF-cap/(L+1)<=best:
        L+=1
        e,b=period(rho,d,L); val=e+price*b
        if val<best:best=val;choices=[]
        if val==best:choices.append(L)
    if price==d:choices.append('always')
    return best,choices,L

def undominated(keys):
    """Exact table dominance. A row p may replace q iff both endpoint
    costs of p are <= those of q. A table dominates a reference table
    iff it offers a replacement for every reference row. Sweep x costs,
    store a bitset of candidate tables at each y in a Fenwick union tree.
    Distinct keys are canonical antichains, so mutual dominance is impossible.
    """
    tables=list(keys)
    rowmap={}
    for i,table in enumerate(tables):
        for point in table:
            rowmap[point]=rowmap.get(point,0)|(1<<i)
    ranks={y:i+1 for i,y in enumerate(sorted({y for x,y in rowmap}))}
    tree=[0]*(len(ranks)+1)
    for point in sorted(rowmap):
        r=ranks[point[1]];z=r
        while z<len(tree):
            tree[z]|=rowmap[point]
            z+=z&(-z)
        cover=0
        while r:
            cover|=tree[r]
            r-=r&(-r)
        rowmap[point]=cover
    answer=set()
    for i,t in enumerate(tables):
        cover=rowmap[t[0]]
        for p in t[1:]:cover &= rowmap[p]
        if cover==1<<i:answer.add(t)
    # A literal all-pairs check on small instances is independent
    # of the bitsets, inclusion ordering, and compressed y ranks.
    if len(tables)<=150:
        def dom(t,u):
            return all(any(x<=a and y<=b for x,y in t)for a,b in u)
        slow={k for k in tables if not any(t!=k and dom(t,k)for t in tables)}
        assert answer==slow
    return answer

def full_dp(rho,d,price,T):
    """Independent finite-horizon search over ALL two-label rules.
    Each row is a pair of integer costs, conditional on true X=0,1.
    A continuation is one common table across every predecessor.
    A read row can answer the measured bit and use the best legal
    next label for each outcome. A skip row tries both guesses and
    either successor. Reset loses all correlation with the past so
    a common best reset label weakly dominates every other mapping.
    Prune only provably dominated rows/tables. A row dominating
    another at both posterior endpoints dominates it on the interval.
    At the previous transition any use of a discarded label can be
    reassigned to its dominating label. No monotonic policy assumed.
    """
    a,R=rho.numerator,rho.denominator; z=R-a
    j,Q=d.numerator,d.denominator
    step=2*Q*R; keep=2*Q*z; reset=a*Q
    actual={((0,0),)}; den=price.denominator
    def le(x,y):return x[0]<=y[0] and x[1]<=y[1]
    def pareto(rows):
        s=set(rows)
        return tuple(sorted(x for x in s if not any(x!=y and le(y,x)for y in s)))
    seq=[]
    for t in range(1,T+1):
        raw=set();den*=step
        for v in actual:
            c=reset*min(x+y for x,y in v)
            rows={(keep*x+den*g+c,keep*y+den*(1-g)+c)
                  for x,y in v for g in BIT}
            fee=price.numerator*(den//price.denominator)
            rows.add(tuple(c+fee+2*z*min((Q-j)*y[b]+j*y[1-b]for y in v)for b in BIT))
            raw.update(pareto(s)for s in combinations_with_replacement(pareto(rows),2))
        keys={}
        for v in raw:
            key=pareto(((Q-j)*x+j*y,(Q-j)*y+j*x)for x,y in v)
            # If equal on the two posterior endpoints, rows agree at
            # every feasible belief, including the initial uniform one.
            keys[key]=v
        candidates=undominated(keys)
        actual={keys[k]for k in candidates}
        seq.append((F(min(sum(row) for w in actual for row in w),2*den),
                    len(raw),len(candidates)))
    return seq

def pulse_search(rho,d,price,T):
    """All 2**T opportunity schedules, forward on actual X and label.
    No closed-form value formula is used. Denominators are scaled integers.
    """
    a,R=rho.numerator,rho.denominator;z=R-a
    j,Q=d.numerator,d.denominator;step=2*Q*R
    best=[None]*T
    def visit(w,t,loss,den):
        if t>=T:return
        assert sum(w)==den
        for pulse in BIT:
            v=[0]*4;num=0
            for i,weight in enumerate(w):
                x,m=divmod(i,2)
                read=(pulse and m)
                # After an observed reset set the uncertain label.
                v[1]+=weight*a*Q;v[3]+=weight*a*Q
                if read:
                    v[3*x]+=weight*2*z*(Q-j);v[2-x]+=weight*2*z*j
                    num+=weight*price.numerator
                else:
                    v[i]+=weight*2*z*Q
                    num+=weight*(x!=m)*price.denominator
            val=loss+num
            if best[t]is None or val<best[t]:best[t]=val
            visit(v,t+1,step*val,step*den)
    visit((0,1,0,1),0,0,2)
    return [F(x,2*price.denominator*step**i)for i,x in enumerate(best)]

def arbitrary_periodic(rho,d,upto=10):
    """Check every cyclic binary schedule up to length 'upto'.
    Directly solve the periodic affine recursion at read opportunities.
    The comparison has to hold for all prices >= d simultaneously."""
    z=1-rho;c=HALF-d
    counts={'words':0,'nonconstant_gap':0,'strict':0};worst=F(0)
    for n in range(1,upto+1):
        for word in product(BIT,repeat=n):
            counts['words']+=1
            where=[i for i,x in enumerate(word)if x]
            if not where:continue
            gaps=[(i-where[j-1])%n or n for j,i in enumerate(where)]
            A=F(1);C=F(0)
            for L in gaps:
                A,C=z**L*(1-d)*A,z**L*((1-d)*C+d/2)
            bias=C/(1-A);first=bias;K=F(0)
            for L in gaps:
                K+=z**L*(HALF+bias)
                bias=z**L*((1-d)*bias+d/2)
            assert bias==first
            upper=sum(1-L*period(rho,d,L)[1]for L in gaps)
            assert K<=upper
            if len(set(gaps))>1:counts['nonconstant_gap']+=1
            if K<upper:counts['strict']+=1
            worst=max(worst,(upper-K)/n)
    assert counts['nonconstant_gap']==counts['strict']>0
    counts.update(max_gain_deficit_per_tick=worst,upto=upto)
    return counts

def sweep(deep=False):
    cases=[]; checks=0
    for rho,d in [(F(1,4),F(1,8)),(F(2,5),F(1,3)),(F(3,4),F(1,9))]:
        prices={d,F(1,2),F(4,5),1-d,(1-d+HALF)/2,d+(HALF-d)/rho,
                d+(HALF-d)/rho+F(1,8),F(12763,33464)}
        for price in sorted(prices):
            T=9 if price==F(12763,33464) and rho==F(1,4) else (6 if deep else 4)
            lower=full_dp(rho,d,price,T)
            trial=pulse_search(rho,d,price,T)
            assert [v[0]for v in lower]==trial,(rho,d,price,trial,lower)
            g,choices,cutoff=support(rho,d,price)
            # Uniform prior initially. A periodic policy may hit any
            # unknown label; the public reset couples by time t with
            # probability >= 1-(1-rho)**t. All listed costs <= max(1,price).
            for t,value in enumerate(trial,1):
                assert abs(t*g-value)<=max(1,price)*(1-(1-rho)**t)/rho
            checks+=T
            cases.append(dict(rho=rho,d=d,price=price,T=T,exact_total_by_horizon=trial,
                         last_raw=lower[-1][1],last_retained=lower[-1][2],
                         support=g,gaps=choices,cutoff=cutoff))
    return checks,cases

def stationary_raw(rho,d,s):
    """No external clock. On label 1, read with probability s. Solve
    the 4-state stationary equation independently by a rational linear
    system. Posterior sufficient-statistic formulas are not used."""
    matrix=[[F(0)]*4 for _ in range(4)]
    error=[F(0)]*4;reads=[F(0)]*4
    for i in range(4):
        x,m=divmod(i,2)
        for action in BIT:
            a=s*m if action else 1-s*m
            error[i]+=a*(not action and x!=m);reads[i]+=a*action
            for b in BIT:
                matrix[i][2*b+1]+=a*rho/2
            if action:
                matrix[i][3*x]+=a*(1-rho)*(1-d)
                matrix[i][2-x]+=a*(1-rho)*d
            else:matrix[i][i]+=a*(1-rho)
        assert sum(matrix[i])==1
    A=[[matrix[i][j]-(i==j)for i in range(4)]+[F(0)]for j in range(3)]
    A.append([F(1)]*5)
    for j in range(4):
        p=next(i for i in range(j,4) if A[i][j])
        A[j],A[p]=A[p],A[j]
        A[j]=[v/A[j][j]for v in A[j]]
        for i in range(4):
            if i!=j:A[i]=[v-A[i][j]*y for v,y in zip(A[i],A[j])]
    mu=[r[-1]for r in A]
    avg=lambda f:sum(v*w for v,w in zip(mu,f))
    assert all(avg(col)==m for col,m in zip(zip(*matrix),mu))
    assert min(mu)>=0 and sum(mu)==1
    return dict(prob=s,stationary_law=mu,error=avg(error),reads=avg(reads))

def instance():
    q,d=F(1,4),F(1,8)
    e1,b1=period(q,d,1);e2,b2=period(q,d,2)
    price=(e2-e1)/(b1-b2)
    optimum,choices,cutoff=support(q,d,price)
    assert choices==[1,2] and cutoff==6
    assert optimum==F(2167,8366) and price==F(12763,33464)
    epsilon=d*(1-q)
    w=(e2-epsilon)/(e2-e1)
    mixture=w*b1+(1-w)*b2
    assert epsilon+price*mixture==optimum and mixture==F(22123,51052)
    lows={1:1-2*epsilon,2:mixture,3:q}
    s1=stationary_raw(q,d,F(1));sf=stationary_raw(q,d,F(25,32));s2=stationary_raw(q,d,F(401,512))
    assert (s1['error'],s1['reads'])==(e1,b1)
    assert sf['error']>epsilon and s2['error']<epsilon
    assert support(q,d,F(1,4))[:2]==(F(67,352),[1])
    return dict(rho=q,d=d,epsilon=epsilon,minimum_mean_reads_by_labels=lows,
        supporting_price=price,support_value=optimum,weight_period_1=w,
        price_quarter_values=[F(1,4),F(67,352),F(5,32)],
        period_certificate=[dict(L=L,error=e,reads=b,priced=e+price*b)
            for L in range(1,cutoff+1) for e,b in (period(q,d,L),)],
        tail_lower=HALF-(d+(HALF-d)/q)/(cutoff+1),
        clock_free_audit=dict(period1=s1,misses_target=sf,feasible=s2))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--deep',action='store_true',help='extend auxiliary policy searches to six rounds')
    n,cases=sweep(parser.parse_args().deep)
    cyclic=[dict(rho=r,d=d,**arbitrary_periodic(r,d)) for r,d in
            [(F(1,4),F(1,8)),(F(2,5),F(1,3)),(F(3,4),F(1,9))]]
    print(json.dumps(dict(scope='binary read-disturb example; expected long-run cost; public time',
                          instance=instance(),cyclic=cyclic,comparisons=n,cases=cases),
                     default=str,sort_keys=True,indent=2))
