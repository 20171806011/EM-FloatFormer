#!/usr/bin/env python3
"""Independent rational enumerator for the pooled depleted-measure invariant.
No agent, forecasts, code solver or floating-point implementation is imported.
The two binary flags (true switch, first miss) are intentionally unconstrained.
"""
from fractions import Fraction as Q
from collections import Counter
import json

a=Q(1,18)
b=Q(1,9)
gamma=Q(1,2)
rates=(Q(4,9),Q(1,4),b)
losses=(Q(1,45),Q(1,20),Q(4,45))
cut1,cut2=Q(1,12),Q(17,60)
zero=(Q(0),)*3
stats=Counter()

def dot(r,s):
    return sum(x*y for x,y in zip(r,s))

def supply(n,x):
    lo=min(x,cut1)
    mid=min(x,cut2)
    return n*lo,n*(mid-lo),n*(x-mid)

def recurse(T,t,K,M,N,p,U,P,peak,R,mu,nu):
    if t==T: return
    cap=sum(mu)
    left=cap-U
    r=tuple(v-w for v,w in zip(mu,nu))
    assert P==dot(nu,rates) and sum(nu)==U and min(r)>=0
    if left>=1:
        h=(dot(mu,rates)-P)/left
        allocation=tuple(v/left for v in r)
        assert h==dot(allocation,rates)
        assert b<=h<=rates[0]
        # Exact Jensen test F(h)=(1-sqrt(h))^2/5 <= dot(allocation, losses)
        q=1+h-5*dot(allocation,losses)
        assert q<=0 or q*q<=4*h
    for switch in (0,1):
        k=K+switch
        p1=min(gamma,max(p,Q(k,t+1)))
        x=Q(t+1) if p1==gamma else min(Q(t+1),p1/(1-2*p1))
        for miss in (0,1):
            stats['prefixes']+=1
            m=M+miss
            u,c,dist=U,P,nu
            if miss:
                if left>=1:
                    u+=1
                    c+=h
                    dist=tuple(l+v for l,v in zip(nu,allocation))
                    stats['withdrawals']+=1
                    if sum(v>0 for v in allocation)>1:
                        stats['mixed_withdrawals']+=1
                else: stats['overflow_events']+=1
            n=max(N,t+1-2*m)
            fresh=supply(n,x)
            assert all(d<=e<=f for d,e,f in zip(dist,mu,fresh))
            if n>N and x>0 and sum(mu)<N*x:
                stats['simultaneous_pool_expansions']+=1
            lf=dot(dist,losses)
            assert sum(dist)==u and dot(dist,rates)==c
            assert c-b*u<=dot(fresh,rates)-b*n*x<=a*n
            assert lf*sum(fresh)<=u*dot(fresh,losses)
            pk=max(peak,m-int(cap))
            assert m-u==pk
            R1=max(R,m-k)
            if p1<gamma:
                assert pk*(1-2*p1)<=2+p1+R1
                if p1>0:
                    true_x=p1/(1-2*p1)
                    avg=dot(supply(1,true_x),losses)/true_x
                    assert lf<=avg*u and losses[-1]-avg<=1-2*p1
                    assert lf+pk*losses[-1]<=avg*m+2+p1+R1
            recurse(T,t+1,k,m,n,p1,u,c,pk,R1,fresh,dist)

if __name__=='__main__':
    T=8
    recurse(T,0,0,0,0,Q(0),0,Q(0),0,0,zero,zero)
    assert stats['prefixes']==(4**(T+1)-4)//3
    assert stats['mixed_withdrawals']>0 and stats['simultaneous_pool_expansions']>0
    # Negative control: scripted supply, not a reconstructed sensor trajectory.
    # Spend one early unit, then add lower-rate opportunities. Reusing the
    # whole supply mean instead of the residual mean overdraws the bonus.
    n=12
    early=supply(n,cut1)
    late=supply(n,cut2)
    assert sum(early)==1 and 3<=sum(late)<4
    wrong=dot(early,rates)+2*dot(late,rates)/sum(late)
    correct=dot(early,rates)+2*(dot(late,rates)-dot(early,rates))/(sum(late)-1)
    assert wrong-3*b-n*a==Q(1,17)
    assert correct-3*b<=n*a
    print(json.dumps(dict(stats,depth=T,input_words=4**T,
          wrong_aggregate_mean_excess=str(wrong-3*b-n*a),
          correct_residual_mean_slack=str(n*a-correct+3*b)),sort_keys=True,indent=2))
