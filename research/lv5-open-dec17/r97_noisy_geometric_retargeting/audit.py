import itertools as it, json
from fractions import Fraction as F
from collections import Counter
pts=[x for x in it.product((0,1),repeat=3) if any(x)]
def hit(p,H):return sum(a*b for a,b in zip(p,H))%2==0
weights=F(3,4),F(1,4)
books=list(it.product(pts,repeat=2))
hist=list(it.product(pts,repeat=2))
thresholds=(F(1,4),F(3,4),F(1))
counts=Counter()
for H in hist:
    d=Counter(sum(w*hit(a,b) for w,a,b in zip(weights,point,H)) for point in books)
    if not counts: counts=d
    assert counts==d
tails={u:sum(n for score,n in counts.items() if score>=u) for u in thresholds}
assert counts=={0:16,F(1,4):12,F(3,4):12,1:9}
S={u:0 for u in thresholds}
best=F(0)
for i,j in it.product(books,repeat=2):
    avg=0
    for H in hist:
        vals=[sum(w*hit(a,b) for w,a,b in zip(weights,point,H)) for point in (i,j)]
        mx=max(vals)
        avg+=mx
        for u in thresholds: S[u]+=mx>=u
    best=max(best,avg/F(len(hist)))
for u in thresholds:
    assert F(S[u],len(books)**2*len(hist))==1-(1-F(tails[u],len(books)))**2
# Tail threshold exponents checked by integer binomial arithmetic near the limit.
from math import comb,log2
rates=[]
for n in (24,48,96,192):
    k=(3*n+3)//4
    tail=F(sum(comb(n,j) for j in range(k,n+1)),2**n)
    rates.append(round(-log2(float(tail))/n,6))
print(json.dumps(dict(single_random_label_counts={str(k):v for k,v in sorted(counts.items())},
                      best_two_label_mean=str(best), enumerated_books=len(books)**2,
                      two_label_exceedance={str(u):str(F(S[u],len(books)**2*len(hist))) for u in thresholds},
                      binomial_exponents=rates),indent=2,sort_keys=True))
