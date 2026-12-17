"""Independent exhaustive numerator-grid decoder oracle, standard library only."""
from itertools import product

checks = decoders = 0
for n in range(1, 6):
    for d in sorted({1, 2, 3, 4, 5, 2*n - 1, 2*n}):
        lowest = [n*d + 1] * (n+1)
        for x in product(range(d+1), repeat=n):
            e_pos = n*d - sum(x)
            e_neg = 0
            for k in range(n+1):
                if k:
                    e_neg = max(e_neg, n*x[k-1])
                lowest[k] = min(lowest[k], max(e_neg, e_pos))
            decoders += 1
        for k, best in enumerate(lowest):
            for b in range(d+1):
                assert (best <= n*b) == (k*d <= (n+k)*b), (n,d,k,b,best)
                checks += 1
print(f"PASS: {checks} threshold comparisons; {decoders} decoder vectors")
