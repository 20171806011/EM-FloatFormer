from math import log2
import json
def h(x):return 0. if x in (0,1) else -x*log2(x)-(1-x)*log2(1-x)
def d(u):
    if u==0:return 0.
    if u==1:return .5
    l,r=0.,.5
    for _ in range(60):
        m=(l+r)/2
        if h(m)<u:l=m
        else:r=m
    return (l+r)/2
e=lambda u:.25*d(u)+.75*d(1-u)
assert e(.55)<e(.5)<.125 and abs(e(0)-.375)<1e-12
print(json.dumps({"minimum_reset":.25,"late_error_at_minimum_reset":round(e(0),6),
                  "balanced_error":round(e(.5),6),
                  "biased_beats_balanced":e(.55)<e(.5)},separators=(",",":")))
