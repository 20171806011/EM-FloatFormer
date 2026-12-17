from itertools import combinations, combinations_with_replacement
from functools import cache
import json
def min_cover(cells, n):
    full = (1<<n)-1
    dist = {0:0}
    for s in cells:
        for x,d in list(dist.items()):
            y=x|s
            dist[y]=min(d+1,dist.get(y,n+1))
    return dist.get(full)
def legal_status(menu, n, A):
    # Enumerate all decision-tree success sets on the 2n complete cases.
    full=(1<<(2*n))-1
    answer_one=full^((1<<n)-1)
    @cache
    def possibilities(depth):
        out={answer_one, full^answer_one}
        if depth:
            child=possibilities(depth-1)
            for m in menu:
                y1=m<<n
                y0=full^y1
                out|={(a&y0)|(b&y1) for a in child for b in child}
        return out
    return {(s & (s>>n)) & ((1<<n)-1) for s in possibilities(A)}
def greedy(intervals,n):
    points=[]
    covered=0
    while covered<n:
        points.append(covered)
        rights=[r for l,r in intervals if l<=covered<=r]
        if not rights: return None
        covered=max(rights)+1
    assert all(sum(l<=p<=r for p in points)<=1 for l,r in intervals)
    return len(points)
tree_tests=interval_tests=padded_tests=0
for menu in combinations_with_replacement(range(8),3):
    tau=min_cover(menu,3)
    for cap in range(1,4):
        got=min_cover(legal_status(menu,3,cap),3)
        assert got==(None if tau is None else (tau+cap-1)//cap)
        tree_tests+=1
        for k in range(1,4):
            M=1<<(k-1).bit_length()
            p=cap*M-k
            padded=list(menu)+[1<<(i+3) for i in range(p)]
            t=min_cover(padded,3+p)
            assert (t is not None and t<=cap*M)==(tau is not None and tau<=k)
            padded_tests+=1
n=4
intervals=[(l,r) for l in range(n) for r in range(l,n)]
for mask in range(1<<len(intervals)):
    selected=[(l,r) for i,(l,r) in enumerate(intervals) if mask>>i&1]
    cells=[(1<<(r+1))-(1<<l) for l,r in selected]
    assert greedy(selected,n)==min_cover(cells,n)
    interval_tests+=1
print(json.dumps(dict(adaptive_tree_cases=tree_tests,whole_bit_padding_cases=padded_tests,interval_dual_cases=interval_tests),indent=2,sort_keys=True))
