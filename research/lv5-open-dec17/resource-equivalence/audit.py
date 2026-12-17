import itertools, json
from fractions import Fraction
C=itertools
# A one-call decoder must classify the three targets by indicator or constant.
sets=set()
for chosen in range(3):
    for labels in C.product(range(3),repeat=2):
        sets.add(frozenset(x for x in range(3) if labels[int(chosen==x)]==x))
covers={str(k):sum(set.union(set(),*cells)==set(range(3)) for cells in C.combinations(sets,k)) for k in (1,2)}
assert covers=={'1':0,'2':6}
# Every deterministic time-inhomogeneous width-2 transducer, hard three reads.
best=ties=0
for a,b,c,o in C.product(range(16),range(16),range(16),range(4)):
    score=0
    for x in range(2):
        for tape in range(8):
            s=0
            mass=1
            for i,t in enumerate((a,b,c)):
                y=(tape>>i)&1
                s=(t>>(2*s+y))&1
                mass*=3 if y==x else 1
            score+=mass*((o>>s)&1==x)
    if score>best:
        best,ties=score,0
    ties+=score==best
assert (best,ties)==(102,64)
# width 3 computes majority; latch collapses to a single observation.
print(json.dumps({'cover_counts':covers,'fresh_width_2_average_success':str(Fraction(best,128)), 'width_2_maximizers':ties, 'fresh_width_3_minimax_success':'27/32','latched_minimax_success':'3/4','controller_tables':16384},sort_keys=True,indent=2))
