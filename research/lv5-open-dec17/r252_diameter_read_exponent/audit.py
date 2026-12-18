from itertools import combinations
import json
family=[0]+[1|(1<<j) for j in range(1,8)]
w=max((x^y).bit_count() for x in family for y in family)
r=w//2; centers={0}
for k in range(r+1,w+1):
    a=next((x for x in family if x.bit_count()==k),None)
    if a is None:continue
    centers.update(sum(1<<j for j in s) for s in combinations([i for i in range(8) if a>>i&1],k-r))
assert all(any((x^c).bit_count()<=r for c in centers) for x in family)
assert all((x^1).bit_count()<=1 for x in family)
balanced=[1]+family[:7]
force=[(x^1).bit_length()-1 for x in balanced[4:]]
assert len(set(force))==4
print(json.dumps({"diameter":w,"covered_words":len(family),
                  "constructed_centers":sorted(centers),
                  "balanced_control_forced_addresses":sorted(force)},separators=(",",":")))
