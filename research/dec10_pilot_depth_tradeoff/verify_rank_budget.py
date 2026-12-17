"""Independent exact replay for multi-threshold ranks, not a real-protocol proof."""
from fractions import Fraction as Q
from itertools import product


def upper_groups(width, arity):
    count = min(width, arity)
    return [i * width // count for i in range(count + 1)]


def replay(branches, width):
    profiles, largest_reads = 0, 0
    active = [(0, width, 0)]
    for arity in branches:
        nxt = []
        for lo, hi, spent in active:
            cuts = upper_groups(hi-lo, arity)
            assert cuts[0] == 0 and cuts[-1] == hi-lo
            ns = spent + len(cuts)-2
            sizes = [b-a for a,b in zip(cuts, cuts[1:])]
            assert all(0 < s <= (hi-lo + arity-1)//arity for s in sizes)
            nxt.extend((lo+a,lo+b,ns) for a,b in zip(cuts,cuts[1:]))
        profiles += len(active)
        assert sum(hi-lo for lo,hi,_ in nxt) == width
        active = nxt
    assert all(hi-lo == 1 for lo,hi,_ in active)
    largest_reads = max(spent for _,_,spent in active)
    assert largest_reads <= sum(j-1 for j in branches)
    return profiles, largest_reads


cases = prefixes = 0
for d in range(1,6):
    for arities in product(range(1,5),repeat=d):
        capacity = 1
        for j in arities:
            capacity *= j
        for width in sorted({1, (capacity+1)//2, max(1,capacity-1), capacity}):
            visited, _ = replay(arities, width)
            cases += 1
            prefixes += visited

n,b = 4095,Q(1,2)
t=1+b
e2,j=min((n+n*b/j+(j-1)*t,j) for j in range(1,n+1))
upper=n+t*n.bit_length()
assert e2 > 4204 and upper==4113
print("regressions\tinternal_rank_intervals")
print(f"{cases}\t{prefixes}")
print(f"n={n}, b={b}: two-shot {e2} at j={j}; binary upper {upper}")
