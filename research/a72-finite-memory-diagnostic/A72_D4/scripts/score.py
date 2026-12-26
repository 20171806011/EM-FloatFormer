"""仅用固定标签、问题和位置的评分器。整数/分数通过 Fraction 处理。"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
import math

def costs(law,prior,queries,refusal):
    P=list(map(F,prior))
    assert len(P)==len(law)==4 and min(P)>0 and sum(P)==1
    C=[list(map(F,line)) for line in law]
    assert all(len(row)==len(C[0]) and sum(row)==1 and min(row)>=0 for row in C)
    assert F(0)<=refusal<=F(1)
    out=[]
    for j,col in enumerate(zip(*C)):
        m=[a*b for a,b in zip(col,P)]
        w=sum(m);assert w>0
        post=[z/w for z in m]
        c=[];r=[]
        for vec in queries:
            assert len(vec)==4 and set(vec)<={0,1}
            t=[sum(p for p,b in zip(post,vec) if a!=b) for a in (0,1)]+[refusal]
            c.append(t);r.append([x-min(t) for x in t])
        out.append(dict(x=j,mass=w,posterior=post,c=c,r=r))
    assert sum(a['mass'] for a in out)==1
    assert all(sum(a['mass']*a['posterior'][i] for a in out)==P[i] for i in range(4))
    return out

def degenerate(bit):
    return tuple(F(int(i==bit)) for i in range(3))

def score(rows,rule,code,decoder):
    """枚举全支撑。code 一词一标，decoder[label][position][q][action]。"""
    n=1 if rule=='single' else 2
    assert rule in ('single','pos2','avg2')
    m=len(rows); q=len(rows[0]['r'])
    assert len(code)==m**n and set(code)==set(range(len(decoder)))
    assert all(len(y)==n and all(len(slot)==q for slot in y) for y in decoder)
    for y in decoder:
        for slot in y:
            for a in slot:assert len(a)==3 and min(a)>=0 and sum(a)==1
    numerator=F(); refused=F(); raw=F(); norm=F(); total_checks=0
    pos_max=F(-1);avg_max=F(-1); hist=Counter();arg=None;peak=F(-1)
    # Precompute dot products independently of the assignment, no decoder lookup by x.
    lookup={}
    for l,policy in enumerate(decoder):
        for i,slot in enumerate(policy):
            for b,act in enumerate(slot):
                for row in rows:
                    lookup[l,i,b,row['x']]=sum(a*r for a,r in zip(act,row['r'][b]))
    for w,z in zip(product(range(m),repeat=n),code):
        wt=math.prod(rows[x]['mass'] for x in w)/q**n
        for qs in product(range(q),repeat=n):
            v=[lookup[z,i,b,x] for i,(b,x) in enumerate(zip(qs,w))]
            pmax=max(v); mean=sum(v)/n
            item=mean if rule=='avg2' else pmax
            for e in ([mean] if rule=='avg2' else v):
                hist[str(e)]+=1;total_checks+=1
            if item>peak:
                peak=item;arg=dict(word=w,z=z,queries=qs,excess=v)
            pos_max=max(pos_max,pmax);avg_max=max(avg_max,mean)
            norm+=wt;numerator+=wt*mean
            refused+=wt*sum(decoder[z][i][b][2] for i,b in enumerate(qs))/n
            raw+=wt*(mean+sum(min(rows[x]['c'][b]) for x,b in zip(w,qs))/n)
    assert norm==1 and total_checks==m**n*q**n*(1 if rule=='avg2' else n)
    return dict(worst=peak,attainment=arg,worst_position=pos_max,worst_mean=avg_max,
                prior_mean_excess=numerator,prior_mean_raw=raw,prior_refuse_rate=refused,
                scalar_denominator=total_checks,histogram=dict(hist))
