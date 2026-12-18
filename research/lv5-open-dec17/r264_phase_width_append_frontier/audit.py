from itertools import product
from fractions import Fraction as F
import json
words=list(product((0,1),repeat=8))
def machine(bits,outer):
    good,live,fail=0,1,2
    s=live
    for i,x in enumerate(bits,1):
        if s==3:continue
        if s==live and not x:s=fail
        if i%2==0 and s!=good:s=good if s==live else live
        if outer and i%4==0:
            if s!=good:s=3
            elif i<8:s=live
    return s==good
def target(x,outer):
    a=[x[i] and x[i+1] for i in range(0,8,2)]
    return (any(a[:2]) and any(a[2:])) if outer else any(a)
out={}
for w,o in ((3,False),(4,True)):
    assert all(machine(x,o)==target(x,o) for x in words)
    mass=sum(abs(sum((2*target(x,o)-1)*(2*x[i]-1) for x in words)) for i in range(8))
    out[str(w)]=str(F(mass,len(words)))
print(json.dumps({"state_machine_inputs":len(words),"signed_first_level_mass":out},separators=(",",":")))
