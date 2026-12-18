from collections import Counter
from fractions import Fraction as F
import json
n=6; N=1<<n
def dense(x):return x^((N-1) if x.bit_count()%2 else 0)
out={"updates":{},"resets":{}}
for name,enc in (("identity",lambda x:x),("dense",dense)):
    dst=Counter(enc(x^1) for x in range(N))
    w={(enc(x)^enc(x^1)).bit_count() for x in range(N)}
    assert len(dst)==N and set(dst.values())=={1} and len(w)==1
    out["updates"][name]={"writes":next(iter(w)),"erased_bits":0}
for c in (0,2,6):
    f=Counter(x&((1<<c)-1) for x in range(N))
    assert set(f.values())=={1<<(n-c)}
    out["resets"][str(c)]={"fiber_size":next(iter(f.values())),"erased_bits":n-c,
                          "mean_transitions":str(F(sum(x.bit_count() for x in range(N)),N))}
print(json.dumps(out,separators=(",",":")))
