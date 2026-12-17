from itertools import product
from math import log2

def H(p):
    return 0 if not 0 < p < 1 else -p*log2(p)-(1-p)*log2(1-p)

def losses(rows):
    per_cell = []
    for m in (rows, tuple(1-x for x in rows)):
        n = sum(m)
        per_cell.append([n/3*H(m[j]/n) if n else 0 for j in (0,1)])
    return (tuple(map(sum,zip(*per_cell))),sum(map(max,per_cell)))

d = [losses(p) for p in product((0,1),repeat=3)]
assert abs(min(max(f) for f,_ in d)-2/3)<1e-12
assert min(sum(f) for f,_ in d) >= 2/3-1e-12
a,b = [losses(p)[0] for p in ((1,0,0),(0,1,0))]
assert all(abs((u+v)/2-1/3)<1e-12 for u,v in zip(a,b))
fixed, visible = 1.0, 1.0
for p in product((i/40 for i in range(41)),repeat=3):
    f,v = losses(p)
    fixed,visible = min(fixed,max(f)),min(visible,v)
assert abs(fixed-H(2/3)/2)<1e-12
assert abs(visible-2/3)<1e-12
print(f"8 deterministic maps; 68921 private channels on the 1/40 grid")
print(f"deterministic={2/3:.12f}; private_blind={fixed:.12f}; hidden_seed={1/3:.12f}; private_visible={visible:.12f}")
