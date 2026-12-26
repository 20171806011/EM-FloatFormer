"""人工主表上，同样标签数但不同编码表，以及确定解码的附加复核。只读。"""
from fractions import Fraction as F
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import time, json,sys
if not __debug__:raise SystemExit('retain assertions')
root=Path(__file__).resolve().parents[1]
tab=json.loads((root/'results/main.json').read_bytes())
Q=tab['queries']
cost=[[list(map(F,r)) for r in row['r']] for row in tab['rows']]
def mixed(x,y,b,a):
    return (cost[x][b][a]+cost[y][b][a])/2
def separate(i,j):
    return max(min(mixed(i,j,b,a) for a in range(3)) for b in range(3))
H=range(4)
assert all(separate(x,y)==F(5,16) for x,y in combinations(H,2))
# A same per-position function cannot merge any two H, because the two diagonal words collide.
cnt=Counter()
for f in product(H,repeat=4):
    conflicts=[(i,j) for i,j in combinations(H,2) if f[i]==f[j]]
    if conflicts:
        assert all(separate(i,j)>F(7,24) for i,j in conflicts)
        cnt['failure_on_H_diagonal']+=1
    else:
        assert len(set(product(f,repeat=2)))==16
        cnt['injective_on_H']+=1
assert cnt=={'failure_on_H_diagonal':232,'injective_on_H':24}
# A fixed pair of first bits has 4 output tuples but cannot satisfy the tasks.
f=lambda w:tuple(x%4//2 for x in w)
assert len({f(w) for w in product(range(8),repeat=2)})==4
assert f((0,0))==f((1,1))
assert min(mixed(0,1,1,a) for a in range(3))==F(5,16)
# Assuming the forced rows/columns proved in the report, exhaust all deterministic action pairs.
# Each site has 3 actions. A shared label sees exactly the same question vector for every word.
checks=0
for transpose in (False,True):
    for j in H:
        line=[(u,k) for u in (j,j+4) for k in H]
        if transpose:line=[w[::-1] for w in line]
        for b,c in product(range(3),repeat=2):
            val={}
            for a,d in product(range(3),repeat=2):
                val[a,d]=max((cost[x][b][a]+cost[y][c][d])/2 for x,y in line)
                checks+=1
            optimum=min(val.values())
            assert optimum==F(11,64)
            best=(2,Q[c][j]) if transpose else (Q[b][j],2)
            assert {pair for pair,v in val.items() if v==optimum}=={best}
assert F(47,256)>F(11,64)>F(15,88)
assert F(11,64)-F(15,88)==F(1,704)
assert F(tab['checks'][2]['audit']['worst'])==F(11,64)
assert all(F(u) in (0,1) for policy in tab['checks'][2]['decoder'] for site in policy for acts in site for u in acts)
print('H-only restrictions of all 4-label stationary maps',dict(cnt))
print('restricted two-first-bits scheme: 4 outputs, optimal worst average 5/16 by collision + constant refuse')
print('deterministic 4-label unrestricted minimum 11/64, randomized 15/88, gap 1/704; action-pair checks',checks)
print('CPU',time.process_time())
