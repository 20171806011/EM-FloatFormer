import json
from math import log2
size=8; pivot=1<<(size-1)
ev=[x for x in range(1<<size) if x.bit_count()%2==0]
ok=[x for x in ev if x.bit_count() in (0,size//2,size)]
still=[x for x in ok if (x^pivot).bit_count() in (0,size//2,size)]
def h(p):return -p*log2(p)-(1-p)*log2(1-p)
assert (len(ev),len(ok),len(still))==(128,72,0)
print(json.dumps({"virtual_degree_at_most_two_tables":len(ev),
                  "constant_or_balanced":len(ok),
                  "surviving_single_point_flip":len(still),
                  "corrected_k3_affine_charge":round(h(1/8)+3*h(3/8),6)},separators=(",",":")))
