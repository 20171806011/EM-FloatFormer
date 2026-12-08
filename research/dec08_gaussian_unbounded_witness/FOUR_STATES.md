# Four consecutive Gaussian means suffice to break a triple test
 
Use means 0, 57/40, 2·57/40, 3·57/40, unit Gaussian variance and alternating labels 0,1,0,1. A decoder may randomize separately at each observed real number. The target is maximum misclassification probability over the states, not error under a given state prior.

Every triple has maximum error strictly below 1/3. If its labels are monotone in sorted mean, threshold at the midpoint between the closest opposite labels; the margin is at least (57/40)/2. If it has the alternate pattern, output the middle label precisely within radius 1 of its mean. Its center false-negative risk is 1 minus the Gaussian mass of [−1,1]; each outside false-positive risk is at most the probability of that radius-1 interval under a mean displaced exactly 57/40. The probability decreases with displacement since the centered Gaussian density decreases in absolute position. All one- or two-state subsets inherit a rule from a containing triple.

On all four states, assign the uniform prior. Let g_j be the corresponding densities. The Bayes average error (a lower bound on maximum error even for randomized decisions) is the integral of min(g_0+g_2,g_1+g_3)/4. The rational interval run gives these conservative estimates:

| Quantity | Bound |
|---|---:|
| Alternating triple: center error, at most | 0.320493276293 |
| Alternating triple: outside error, at most | 0.330357577096 |
| Monotone triple: error, at most | 0.239142169884 |
| Four-state Bayes error, at least | 0.336905382409 |

The displayed decimal bounds are rounded outward. The executable certificate uses the unrounded rational inequalities. It uses 398/1000 < 1/√(2π) < 400/1000 (from 333/106 < π < 22/7), and for 0 ≤ u ≤ N,
`(1−u/N)^N ≤ exp(−u) ≤ (1+u/N)^(-N)` by `1+x ≤ exp(x)`. For N=2^16, round these rational base bounds outward to denominator 10^12, then square sixteen times with the same directed rounding. Use cell length 1/100, truncating the final cell. The Gaussian lower bound on a cell uses the endpoint furthest from its mean; the upper uses its closest point. For the four-state integral we use only [−7,3·57/40+7], so omitted tails are nonnegative. There is no CDF library or floating point value in the certificate decisions.

Run `python -B certify.py` and `lean --trust=0 -DwarningAsError=true GaussianFour.lean`. The continuous decoder/risk justification and exponential inequalities are written mathematics; Lean checks the exact integer interval sums and comparison to 1/3, not a Gaussian integration library. This is a counterexample for an observer that has no additional state message distinguishing these four candidate states.
