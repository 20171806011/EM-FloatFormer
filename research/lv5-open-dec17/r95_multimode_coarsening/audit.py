import itertools as it
from fractions import Fraction as F
import json
xs=list(it.product((0,1),repeat=3))
zaps=list(it.product((0,1),repeat=2))
books=list(it.combinations_with_replacement(xs,2))
ws=list(it.combinations(range(3),2))
pairs=0
for book in it.combinations(xs,4):
    good=all(len({(u[i],u[j]) for u in book})==4 for i,j in ws)
    if good:
        pairs+=1
        assert not any(sum(a!=b for a,b in zip(u,v))==3 for u,v in it.combinations(book,2))
assert pairs==2
# Relax C decoder to any four predictions on a fixed W; remapping each label to a B word is independent.
# A labelled choice is equivalent to a size-at-most-four multiset of (projected pair, remapped label).
weights=[F(0),F(1,3),F(2,5),F(1,2),F(1)]
results=[]
for w in ws:
    maxima=[F(0)]*len(weights)
    for book in books:
        candidates=list(it.product(zaps,range(2)))
        # score in units matching C: /16, B: /24
        pair_scores=[[(sum(a==x[i] for a,i in zip(z,w)),
                       sum(a==b for a,b in zip(book[idx],x)))
                      for z,idx in candidates] for x in xs]
        for zbook in it.combinations_with_replacement(range(8),4):
            for j,h in enumerate(weights):
                mulc=3*h.numerator; mulb=2*(h.denominator-h.numerator)
                total=sum(max(mulc*s[t][0]+mulb*s[t][1] for t in zbook) for s in pair_scores)
                maxima[j]=max(maxima[j],F(total,48*h.denominator))
    assert maxima==[max(h+(1-h)*F(2,3), h*F(7,8)+(1-h)*F(3,4)) for h in weights]
    results.append(list(map(str,maxima)))
def endpoint(modify):
    c=b=0
    for w in ws:
        for x in xs:
            input_z=[x[i] for i in w]
            if modify: input_z[0]=int(sum(x)>=2)
            lab=next(v for v in xs if sum(v)%2==0 and [v[i] for i in w]==input_z)
            c+=sum(lab[i]==x[i] for i in w)
            b+=sum(x[i]==lab[w[0]] for i in range(3))
    return [str(F(c,48)),str(F(b,72))]
print(json.dumps(dict(static_pair_perfect_books=pairs,weighted_scores_by_W=results,
                      endpoints=[endpoint(False),endpoint(True)],
                      relaxed_policies=len(ws)*len(books)*330),sort_keys=True,indent=2))
