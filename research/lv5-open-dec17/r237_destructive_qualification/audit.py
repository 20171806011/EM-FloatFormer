from fractions import Fraction as F
from itertools import product
import json
n,k=4,2
ps=F(1,3)
words=list(product((0,1),repeat=n))
def score(mask):
    counts=[[[0,0] for i in range(n)] for s in range(2)]
    for j,x in enumerate(words):
        for i,b in enumerate(x):
            counts[(mask>>j)&1][i][b]+=1
    err=[list(map(min,c)) for c in counts]
    d=[F(sum(r[:k]),n*len(words)) for r in err]
    u=[ps*F(sum(r),n*len(words)) for r in err]
    return sum(d),sum(u),sum(min(a,b) for a,b in zip(d,u))
base=score(0)
best=[F(1)]*3
for mask in range(1<<len(words)):
    best=list(map(min,zip(best,score(mask))))
f_d=max(sum(x[:k]==a for x in words) for a in product((0,1),repeat=k))
f_n=max(sum(x==a for x in words) for a in words)
assert base[:2]==(F(1,4),F(1,6)) and best[:2]==[F(1,8),F(5,48)]
assert (f_d,f_n)==(4,1)
assert best[2] <= min(best[:2])
print(json.dumps({"D":{"zero_bit":str(base[0]),"one_bit":str(best[0]),"max_zero_error_fiber":f_d,"zero_error_bits":k},
                  "N":{"zero_bit":str(base[1]),"one_bit":str(best[1]),"max_zero_error_fiber":f_n,"zero_error_bits":n},
                  "one_bit_message_conditioned_best":str(best[2]),
                  "D_no_damage_control":"0"},separators=(",",":")))
