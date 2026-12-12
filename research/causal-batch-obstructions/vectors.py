"""Check the row-wise distance-vector recurrence against physical boards.
This uses neither a packed center nor the radius engine of checks.py.
"""
import itertools
import json

if not __debug__:
    raise RuntimeError("assertions disabled")


def distances(m, words):
    F = [sum(1 << (2*j+((w >> j) & 1)) for j in range(m)) for w in words]
    dp = {(0,)*len(words)}
    peak = len(dp)
    for j in range(m):
        # 0 neither; 1 low; 2 high; 3 both. Duplicate increments are collapsed.
        inc = {tuple((p ^ ((f >> (2*j)) & 3)).bit_count() for f in F)
               for p in (0,1,2,3)}
        dp = {tuple(x+y for x,y in zip(v,u)) for v in dp for u in inc}
        assert len(dp) <= (2*(j+1)+1)**len(words)
        peak = max(peak,len(dp))
    exact = {tuple((board^f).bit_count() for f in F) for board in range(1 << (2*m))}
    assert dp == exact
    return dict(peak_vectors=peak, radius=min(map(max,dp)), physical_boards=1<<(2*m))


def main():
    grids = []
    for m in range(5):
        tests, peak = 0, 0
        for k in range(1,min(4,1<<m)+1):
            for words in itertools.combinations(range(1<<m),k):
                out = distances(m, words)
                tests += 1
                peak = max(peak, out['peak_vectors'])
        grids.append(dict(m=m, max_words=min(4,1<<m), families=tests, peak_vectors=peak))
    large = []
    for b in range(2,5):
        m = 2*b+1
        words = [1<<i for i in range(b+2)]
        for j in range(b+2,m):
            for i in range(2):
                words[i] |= 1<<j
        out = distances(m, words)
        assert out['radius'] == b+1
        large.append(dict(m=m, b=b, words=words, **out))
    print(json.dumps(dict(grids=grids, split=large),sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
