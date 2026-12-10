"""Common-report witness for the alternate shot on exact integer scales."""
from itertools import combinations_with_replacement

cases = candidates = report_coordinates = 0
for e in (4, 6):
    for C in range(1, e//2+1):
        for n in range(2, 8):
            for a in combinations_with_replacement(range(e+C+3), n):
                strong = [i for i,v in enumerate(a) if v>e]
                if not strong:
                    continue
                weak = [i for i,v in enumerate(a) if v<=e]
                light = [i for i in weak if a[i]<=e-C]
                heavy = [i for i in weak if a[i]>e-C]
                # Smallest reference surplus consistent with the disjoint charges.
                over = sum(a[i]-e for i in strong)
                R = over + sum(a[i] for i in weak)
                q = len(strong)
                k = min(q, q*C//R)
                flips = strong[:k]
                assert sum(a[i]-e for i in flips) <= C
                assert len(heavy)*e <= 2*R
                assert R*(k+1)>q*C or k==q
                z=-C
                word=[1]*n
                rows=[]
                for t in range(k+1):
                    rows.append([a[i]*word[i]+z for i in range(n)])
                    assert -C<=z<=C and all(a[i]+abs(z)<=e for i in light)
                    if t<k:
                        i=flips[t]
                        z+=2*(a[i]-e)
                        word[i]=-1
                y=[0 if i in light else (max(row[i] for row in rows)-e if i in flips else a[i]) for i in range(n)]
                for row in rows:
                    assert all(abs(row[i]-y[i])<=e for i in range(n))
                cases+=1
                candidates+=len(rows)
                report_coordinates+=len(rows)*n
print("profiles\tchain_vertices\tcoordinate_constraints")
print(f"{cases}\t{candidates}\t{report_coordinates}")
