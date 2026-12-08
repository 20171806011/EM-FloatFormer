"""Exact fixed probe indices and independent exhaustive oracle, integer M9."""
import heapq
import itertools
from collections import Counter


def fixed(h, a, b, threshold, anchors=None):
    """h >= 1, nonnegative integer amplitudes, indices 0 through h."""
    anchors = {} if anchors is None else anchors
    if h < 1 or a < 0 or b < 0 or any(not 0 <= i <= h for i in anchors):
        raise ValueError("invalid length, amplitude or anchor index")
    if abs(b-a) > h:
        return []

    def ok(i, z):
        v = a+z
        return abs(z) <= h and v >= 0 and anchors.get(i, v) == v

    def cost(z):
        return (2*a+z)*z

    def build(start, stop, z0, step):
        all_states = {start: {z0: [cost(z0)]} if ok(start, z0) else {}}
        for i in range(start+step, stop+step, step):
            prev = all_states[i-step]
            now = {}
            for z in range(-h, h+1):
                if not ok(i, z):
                    continue
                c = cost(z)
                merged = heapq.merge(*(prev.get(u, ()) for u in (z-1,z,z+1)))
                values = [e+c for e, _ in itertools.groupby(merged)]
                if values:
                    now[z] = values
            all_states[i] = now
        return all_states

    # Generator source iterables are unshifted: the shift c is the same for
    # all three predecessor lists, and can be applied after the merge.
    left, right = build(0,h,0,1), build(h,0,b-a,-1)
    goal = threshold-(h+1)*a*a

    def hits(xs, ys, lo, hi):
        i,j = 0,len(ys)-1
        while i<len(xs) and j>=0:
            value = xs[i]+ys[j]
            if value<lo:
                i+=1
            elif value>hi:
                j-=1
            else:
                return True
        return False

    out = []
    for i in range(1,h):
        for z in range(-h,h):
            if not (ok(i,z) and ok(i,z+1)):
                continue
            lo,hi = goal-cost(z+1), goal-cost(z)-1
            if any(hits(left[i-1].get(u,()), right[i+1].get(v,()), lo,hi)
                   for u,v in itertools.product((z,z+1), repeat=2)):
                out.append(i)
                break
    return out


def paths(h,a,b,anchors=None):
    anchors = {} if anchors is None else anchors

    def walk(prefix):
        i = len(prefix)
        if i==h+1:
            yield tuple(prefix)
            return
        for d in (-1,0,1):
            v = prefix[-1]+d
            if v>=0 and anchors.get(i,v)==v and (i<h or v==b):
                yield from walk(prefix+[v])
    if anchors.get(0,a)==a:
        yield from walk([a])


def exhaustive(h,a,b,t,anchors=None):
    labels = {p: sum(v*v for v in p)<t for p in paths(h,a,b,anchors)}
    # Directly compare pairs of full paths with the coordinate erased.
    out = []
    for i in range(1,h):
        projected = {}
        for p,label in labels.items():
            key = p[:i]+p[i+1:]
            if key in projected and projected[key]!=label:
                out.append(i)
                break
            projected[key] = label
    return out


def run():
    total = 0
    for h,a,b,t in itertools.product(range(2,7), range(3), range(4),range(1,37)):
        for anchors in ({},{1:(t+a)%4}):
            assert fixed(h,a,b,t,anchors)==exhaustive(h,a,b,t,anchors),(h,a,b,t,anchors)
            total+=1
    a=10**80
    for bump in range(-10,11):
        t=5*a*a+bump*a+5
        assert fixed(4,a,a+1,t)==exhaustive(4,a,a+1,t),(a,t)
        total+=1
    assert fixed(4,0,1,5)==[2,3]
    assert fixed(4,0,1,7)==[1,2,3]
    assert fixed(5,2,4,40)==[1,2,3]
    print(f"{total} exact comparisons; includes 2160 extra-anchor and 21 huge-baseline cases")
    print("H=4, endpoints (0,1): T=5 -> [2,3], T=7 -> [1,2,3]")
    print("H=5, endpoints (2,4), T=40 -> [1,2,3]")
    p=set()
    for x in paths(4,0,1):
        if x[2] in (0,1) and x[1]==0:
            p.add(sum(v*v for i,v in enumerate(x) if i!=1))
    assert p=={1,2,3,6}
    print("First probe at T=5: outside energies [1,2,3,6] miss the needed 4")
    counts = Counter({0:1})
    for _ in range(24):
        nxt = Counter()
        for v,c in counts.items():
            for y in range(max(0,v-1),v+2):
                nxt[y] += c
        counts = nxt
    assert counts[0] == 3192727797
    result = fixed(24,0,0,100)
    assert result == list(range(1,24))
    print(f"H=24, T=100, endpoints (0,0): {counts[0]} paths by counting DP; "
          f"fixed set size {len(result)} without path enumeration")


if __name__ == "__main__":
    run()
