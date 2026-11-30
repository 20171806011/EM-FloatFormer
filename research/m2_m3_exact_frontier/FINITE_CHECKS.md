# Finite Bayes risk and action crowding

`python research/m2_m3_exact_frontier/finite_falsifier.py` regenerates
`finite_results.json` with NumPy and SciPy. The recorded run used Python
3.12.7, NumPy 1.26.4 and SciPy 1.13.1 on CPU.

## Optimization domain

There are eight equal-probability atoms, the product of two midpoint
quantiles per coordinate. With unit quantiles 1/4 and 3/4, the script uses
`s = log(1+x)` and `z = x`. It runs both `v = L*x` (uniform v in
the request) and `v = log(1+x)` (the density in the pinned frontier,
§1.1). There are two cache messages, 33 legal actions from 0 to 1,
512 equal-width observation intervals between
`-L-8σ` and `L+8σ`, and two unbounded output tail bins. The Gaussian
mass of every bin is evaluated by normal CDF differences. The observation
is binned after adding Gaussian noise. The small source and finite query,
action and output alphabets define this computation's scope.

For an encoder cell A, action a, bin y and query t, write
`p_i = Pr(y | i,a)` and `T_i = z_i - t F(s_i)`. The optimal squared-error
decoder is the posterior mean. The cell and bin contribute

```
sum_{i<j in A} p_i p_j (T_i - T_j)^2 / (8 sum_{i in A} p_i).
```

An empty cell or zero-probability observation contributes zero. The
script sums over bins and minimizes over actions separately for each
cell and query. It covers all 128 one-bit encoders up to message-label
exchange, including a constant encoder. If e indexes these encoders and
`R[e,t]` is their optimized risk, the shared-randomness optimum of the
finite problem is the finite zero-sum game

```
min_{π in simplex(encoders)} max_t sum_e π_e R[e,t]
 = max_{λ in simplex(queries)} min_e sum_t λ_t R[e,t].
```

Separate primal and dual linear programs verify the value to available
floating-point precision. Across 61 optimization runs the largest
difference between the primal worst-query risk and the dual least-encoder
risk was below 7.0e-18 in absolute MSE. This gap measures the finite LP
calculation. Source discretization can materially change the risk.

## Measured finite risks

At r=1/16, with 17 equally spaced queries and uniform v, the optimized
one-bit MSE divided by r² was

| Fixed κ in σ=κr | δ=0 | δ=1 |
|---:|---:|---:|
| 1/3 | 0.000528 | 0.003260 |
| 1/2 | 0.087747 | 0.535865 |
| 1 | 2.417802 | 8.192601 |
| 2 | 4.332168 | 12.669333 |
| 8 | 6.578040 | 16.000000 |

At κ=1, δ=1 the MSE at 16, 32 and 64 action intervals was
0.03200657, 0.03200235 and 0.03200129 respectively, with 16 times as
many sensor intervals at each resolution. With σ=√r, replacing two
endpoint queries by nested meshes of 3, 5, 9 or 17 queries retained MSE
0.02158586 for δ=0 and 0.06250000 for δ=1 on these atoms. The finite
model exhibits saturation and does not distinguish the proposed M3
exponent curves. A crossing of the finite one-bit MSE budget also cannot
identify the continuous-source M2 slope transition.

## Dyadic audit

At every tree level, the last interval includes action 1. The script
checks the light-ancestor rejection bound and the bad-mass ancestor bound
using integer counts. It exhausts 41,184 sorted action tuples with all
bad-query masks on a five-query, nine-action grid. The largest ratio of
the rejected dirty count to bad count was 3, below the bound 4. This
small grid does not exercise a nonempty light rejection. A second,
seeded test uses 1,000 deliberately nonuniform 1,024-query action tables,
two bad masks per table, exact endpoint actions and σ=1/16. Its largest
light-rejection fraction was 0.0625 against the bound 1/8.
Across 4,000 retained anchor/distance choices, the common-good query
count was at least max(2, Ph/16) and its query diameter at least h/32.
These tests independently exercise the counting and separation steps in
the pinned Theorem M2.1(2).
