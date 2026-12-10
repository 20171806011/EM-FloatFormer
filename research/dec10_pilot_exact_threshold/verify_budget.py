"""Exact finite regression for the closed-form two-shot energy minimizer."""
from fractions import Fraction as Q
from math import isqrt

count = wins = ties = 0
for q in range(1, 20):
    for p in range(q + 1):
        b = Q(p, q)
        T = 1 + b
        for n in range(2, 128):
            A = n * b
            costs = [n - T + A/j + j*T for j in range(1, n+1)]
            optimum = min(costs)
            x = A / T
            # floor((sqrt(1+4*x)-1)/2), entirely in integer arithmetic.
            m = (isqrt((x.denominator + 4*x.numerator)//x.denominator)-1)//2
            j = min(n, m+1)
            assert costs[j-1] == optimum
            assert (optimum < n*T) == (b > 0 and (n-2)*b > 2)
            count += 1
            wins += optimum < n*T
            ties += costs.count(optimum) > 1
assert min(30 + Q(15, k+1) + Q(3, 2)*k for k in range(30)) == 38
print(f"profiles\tstrict_savings\tminimizer_ties\n{count}\t{wins}\t{ties}")
