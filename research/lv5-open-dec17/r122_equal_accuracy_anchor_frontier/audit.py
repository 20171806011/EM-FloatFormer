import itertools as it, json
from fractions import Fraction as F
N=4
rows=list(range(N))
def score(probs):
    # probs[v] gives P(Z=1|a=+), P(Z=1|a=-).
    s=sum(abs(a-b) for a,b in probs)
    p1=sum(a+b for a,b in probs)/(2*N)
    bia=[]
    for p in (p1,1-p1):
        if p:
            bia.extend((p/N,abs(a-b)/(2*N*p)) for a,b in probs)
    return s,sum(w*b for w,b in bia),sum(w*b*b for w,b in bia),max(b for w,b in bia)
bests={}
for seq in it.product((F(0),F(1)),repeat=2*N):
    z=list(zip(seq[::2],seq[1::2]))
    s,b,k,m=score(z)
    assert b==s/N**2 and k<=1/F(N**2)
    if s:assert m<=1/s
    bests[s]=max(k,bests.get(s,F(0)))
assert bests[F(N)]==F(1,N**2)
fractional=[]
for s in (F(1,2),F(1),F(3,2),F(4)):
    z=[(max(F(0),min(F(1),s-j)),F(0)) for j in rows]
    v,b,k,m=score(z)
    assert v==s and b==s/N**2
    full=max(1,int(s))
    event=sum(a+b for a,b in z)/(2*N) * F(full,N)
    assert m==(1 if s<1 else 1/s)
    fractional.append([str(x) for x in (s,F(1,2)+b/2,k,event,m)])
print(json.dumps(dict(binary_encoder_count=2**(2*N),
                      max_squared_bias_by_s={str(s):str(v) for s,v in sorted(bests.items())},
                      stochastic_fixture=fractional,
                      common_best_accuracy=str(F(1,2)+F(1,2*N))),indent=2,sort_keys=True))
