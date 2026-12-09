#!/usr/bin/env python3
"""Independent exact exhaustive assignment oracle and blind-time fixture regressions."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from joint import solve, support, run, normalize

def valid_fixed(m,M,A,W,E,match):
    # For the independent fixed-assignment oracle, check all pairwise
    # propagated lower/upper inequalities directly, not the DP state.
    pairs=list(A)
    for i,j in enumerate(match):
        if j is not None:
            pairs.append((*W[i][:2],*E[j]))
    return all(l+(m if a>=b else M)*(a-b)<=u
               for a,_,_,u in pairs for _,b,l,_ in pairs)

def brute(m,M,A,W,E):
    allowed=[list(range(len(E)))+([] if req else [None]) for _,_,req in W]
    solutions=[]
    for match in product(*allowed):
        ids=[j for j in match if j is not None]
        if ids==sorted(set(ids)) and valid_fixed(m,M,A,W,E,match):
            solutions.append(match)
    return solutions

def marginal(m,M,A,W,E):
    return [[j for j in range(len(E)) if valid_fixed(m,M,A,[w],E,(j,))]
            for w in W]

def fixture():
    A=[(Q(5),Q(5),Q(3),Q(7))]
    W=[(Q(0),Q(1),True),(Q(10),Q(11),True)]
    E=[(Q(5,2),Q(5,2)),(Q(17,2),Q(17,2))]
    m,M=Q(9,10),Q(11,10)
    assert marginal(m,M,A,W,E)==[[0],[1]]
    assert solve(m,M,A,W,E) is None and brute(m,M,A,W,E)==[]
    assert m*(W[1][0]-W[0][1])>E[1][1]-E[0][0]
    # Exact affine shift case. Marginally both rows have two candidates.
    W=[(Q(0),Q(1,4),True),(Q(10),Q(41,4),True)]
    E=[(Q(v),Q(v)) for v in (-Q(3,2),1,9,11)]
    m=M=Q(1)
    assert marginal(m,M,A,W,E)==[[0,1],[2,3]]
    out=solve(m,M,A,W,E)
    assert out['assignment']==[1,3] and support(m,M,A,W,E)==[[1],[3]]
    assert len(out['hit_times'])==2 and len(out['clock_knots'])>=3
    # Removing the requirement on the first window admits explicit skip.
    W[0]=(*W[0][:2],False)
    assert support(m,M,A,W,E)==[[1,None],[2,3]]
    assert support(m,M,A,W,E,only_maximum=True)==[[1],[3]]
    # Convexifying disjoint predecessor states would manufacture an event.
    W[0]=(*W[0][:2],True)
    E=[(Q(v),Q(v)) for v in (-1,1,Q(81,8))]
    assert marginal(m,M,A,W,E)==[[0,1],[2]]
    assert solve(m,M,A,W,E) is None
    # Prior shifts after the first window are two disjoint intervals.
    before=[(E[j][0]-W[0][1],E[j][1]-W[0][0]) for j in (0,1)]
    after=(E[2][0]-W[1][1],E[2][1]-W[1][0])
    assert before==[(-Q(5,4),-Q(1)),(Q(3,4),Q(1))]
    assert after==(-Q(1,8),Q(1,8))
    assert before[0][1]<after[0]<after[1]<before[1][0]

def randomcheck():
    r=Random(150412512)
    num=0
    max_sets=0
    support_count=0
    for index in range(1600):
        m,M=r.choice(((Q(1),Q(1)),(Q(2,3),Q(4,3)),(Q(1,2),Q(5,2)),(Q(1),Q(3))))
        n=r.randrange(1,5); p=r.randrange(0,7)
        W=[]
        k=Q(r.randrange(-2,2))
        for _ in range(n):
            e=k+Q(r.randrange(0,5),3)
            W.append((k,e,r.choice((False,True))))
            k=e+Q(r.randrange(1,6),2)
        E=[]
        k=Q(r.randrange(-5,5),2)
        for _ in range(p):
            e=k+Q(r.randrange(0,5),4)
            E.append((k,e))
            k=e+Q(r.randrange(1,7),3)
        A=[]
        for _ in range(r.randrange(1,5)):
            a=r.choice([W[0][0],W[-1][1],Q(r.randrange(-4,10),2)])
            b=a+r.choice((Q(0),Q(0),Q(1,2),Q(2,3)))
            l=a*m+Q(r.randrange(-6,8),2)
            u=l+r.choice((Q(0),Q(1,3),Q(1),Q(2)))
            A.append((a,b,l,u))
        result=brute(m,M,A,W,E)
        assert bool(result)==(solve(m,M,A,W,E,witness=False) is not None)
        if not result: continue
        num+=1
        best=max(sum(j is not None for j in a) for a in result)
        out=solve(m,M,A,W,E)
        max_sets=max(max_sets,out['peak_components_per_state'])
        assert out['count']==best and tuple(out['assignment']) in result
        if index%3==0:
            for maximum in (False,True):
                filtered=[a for a in result if not maximum or sum(j is not None for j in a)==best]
                exact=[{a[i] for a in filtered} for i in range(n)]
                got=[set(a) for a in support(m,M,A,W,E,only_maximum=maximum)]
                assert got==exact
                support_count+=1
    print(f'PASS 1,600 independent exhaustive assignment panels ({num:,} realizable) with certificates, {support_count:,} joint-support checks; max interval fragments {max_sets}')

if __name__=='__main__':
    fixture()
    print('PASS distinct singleton marginals with no common clock, joint singleton repair, optional skip, and nonconvex state necessity')
    randomcheck()
