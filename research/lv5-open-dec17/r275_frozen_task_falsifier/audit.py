from itertools import product
import json
def seal(t,x):
    s=0
    for i,a in enumerate(t):
        s=a>>(2*s+(x>>i&1))&1
    return s
def l1(t):
    return sum(abs(sum((2*seal(t,x)-1)*(2*(x>>i&1)-1) for x in range(8))) for i in range(3))
upper=max(l1(t) for t in product(range(16),repeat=3))
assert upper==10
def target(raw,qualified):return raw^qualified
cnt={}
for name in ("raw","bounded","offline","bypass","wrong"):
    hits=0
    for x,i,r,b in product(range(8),range(3),range(2),range(2)):
        raw=x>>i&1
        z=raw if name=="raw" else int(x.bit_count()>=2) if name=="offline" else seal((1,1,1),x)^int(i!=1)
        ref=0 if name=="bypass" else b if name=="wrong" else r
        hits+=(z^ref)==target(raw,r)
    cnt[name]=hits
assert list(cnt.values())==[96,68,72,48,48]
print(json.dumps({"upper_integer_mass":upper,"complete_panel_atoms":96,"counts":cnt},separators=(",",":")))
