"""Independent finite replay of Yokoyama 2609.15062v1 equation (3)."""
from heapq import heapify, heappop, heappush
from math import comb

old = []
for M in range(1,20):
    if M > 1:
        heap = [1] + old.copy()
        heapify(heap)
        row = []
        while heap:
            a = heappop(heap)
            j = len(row)
            row.append(a)
            if j < len(old):
                heappush(heap,a+old[j])
        old = row
    assert len(old)==2**(M-1)-1
    assert sum(x==1 for x in old)==M-1
    assert sum(x<=2 for x in old)==comb(M,2)
    assert sum(x==3 for x in old)==max(0,M-3)
    assert sum(x<=4 for x in old)==(M-1)+comb(M,3)
print("Yokoyama (3): sorted increment counts through M=19")
