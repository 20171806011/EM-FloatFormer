"""Exact finite census for double representation in the affine 6D face.
A repeated stored mask is still a distinct physical slot.
"""
from itertools import combinations, combinations_with_replacement
from collections import Counter

N, M, D = 6, 10, 3
ALL = (1 << (1 << N)) - 1
EXTRAS = [s for k in range(4) for s in combinations(range(4),k)]
def balls():
    return [[sum(1<<q for q in range(64) if (p^q).bit_count()<=r)
             for p in range(64)] for r in range(4)]
BALL = balls()

def one_profile(a):
    direct = Counter([0,*a] +
        [i^j for i,j in combinations(a,2)] +
        [i^j^k for i,j,k in combinations(a,3)])
    once = twice = 0
    for slots in EXTRAS:
        mask=0
        for i in slots:
            mask^=a[6+i]
        match=BALL[3-len(slots)][mask]
        twice |= once & match
        once |= match
    assert once == sum(1<<q for q in range(64) if direct[q])
    assert twice == sum(1<<q for q in range(64) if direct[q]>=2)
    assert twice != ALL
    return once==ALL,tuple(q for q in range(64) if direct[q]==1)

if __name__ == '__main__':
    totals=Counter()
    for rows in combinations_with_replacement(range(16),6):
        a=[1<<i for i in range(6)]+[sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(4)]
        covered,singles=one_profile(a)
        totals[covered]+=1
        if covered:
            assert singles
    print('sorted six-dimensional systematic profiles:',sum(totals.values()))
    print('at least one query missing:',totals[False])
    print('covers all but at least one query has a unique mask:',totals[True])
    print('double coverage of all queries:',0)
    covered,singles=one_profile([1,2,4,8,16,32,63,48,16,32])
    print('example: 1,2,4,8,16,32,63,48,16,32; covers all?',covered,'first unique mask target:',singles[0])
