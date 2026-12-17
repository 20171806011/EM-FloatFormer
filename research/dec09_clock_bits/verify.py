"""Check the cyclic-arc inequality for all subset pairs up to M=8."""
from itertools import product
from math import ceil

def arc(residues,m):
    s=sorted(residues)
    dist=[b-a for a,b in zip(s,s[1:])]+[s[0]+m-s[-1]]
    return m-max(dist)+1

pairs=gaps=0
for m in range(2,9):
    sets=[[i for i in range(m) if s>>i&1] for s in range(1,1<<m)]
    for A,B in product(sets, repeat=2):
        S={(a+b)%m for a in A for b in B}
        width=arc(S,m)
        if width<m:
            assert len(A)+len(B)-1<=width
            gaps+=1
        pairs+=1
    # For all alphabet sizes and all tolerances, build balanced blocks and
    # verify their full target ranges when the exact condition holds.
    for C,D,r in product(range(1,m+1),range(1,m+1),range(m//2+1)):
        ca,cb=ceil(m/C),ceil(m/D)
        if ca+cb>2*r+2 and 2*r+1<m: continue
        for a in range(0,m,ca):
            for b in range(0,m,cb):
                pts={(x+y)%m for x in range(a,min(a+ca,m)) for y in range(b,min(b+cb,m))}
                assert arc(pts,m)<=2*r+1
M=256; r=4
ok=[(a,b) for a,b in product(range(9),repeat=2) if ceil(M/(1<<a))+ceil(M/(1<<b))<=2*r+2]
assert min(a+b for a,b in ok)==12
assert [(a,b) for a,b in ok if a+b==12]==[(5,7),(6,6),(7,5)]
print('Subset pairs:',pairs,'proper sum arcs:',gaps)
print('M=256 r=4: minimum total 12 bits; (5,7), (6,6), (7,5)')
