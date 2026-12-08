# What calibrated marginals can certify about an update

EM-FloatFormer Q9: a late observation proposes changing some answers of a binary panel. The final decision is scored by *all* answers being right. Even if every coordinate confidence is perfectly calibrated for this posterior, the sign of the joint improvement can be undetermined. Here is an exact interval, computable without reconstructing a joint posterior, for when it **can** be determined.

## Exact result

Fix the observation, old panel and proposed panel. There are `m` flipped coordinates. Let `q[i]` be the posterior probability that the new answer is wrong in a flipped coordinate, and `u[j]` the posterior probability that the common answer is right in an unchanged coordinate. Set `D = P(old all right) - P(new all right)`: positive means updating harms joint accuracy. The following holds without assuming independence, and without requiring either panel to be formed from marginal modes.

If no coordinate changes, `D=0`. Otherwise define:

```
L = max(0, 1 - sum_j(1-u[j]))
H = min_j u[j]             # H=1 if there are no unchanged coordinates
e = min(H, max(L, max_i q[i]))
f[i] = min(e, q[i])
S = sum_i f[i]

U(q,u) = 2*f[0]-e                           if m=1
         S-e                               if m>=2 and S<=e
         min(min_i f[i], (S-e)/(m-1))       otherwise

D in [-U(1-q,u), U(q,u)].
```

Every value of this closed interval occurs for a joint distribution with exactly the advertised marginals. In particular, `U(q,u)<=0` is a safe non-degradation gate for true conditional marginals. If its inputs are estimates, this is **not** a statistical guarantee unless an additional valid joint confidence region for the marginals is provided. The two extrema need only linear work in the panel size.

### What changes the decision

Three answers all flip, each with 70% confidence in the new answer. If those are the whole panel, the worst-case drop is −10 points, so updating helps for every compatible law. Add **one unchanged** answer with 80% confidence. The sharp interval now runs from a 65-point improvement to a 5-point loss. The same calibrated marginals permit either sign. The old panel can have a previously higher posterior under the prior: set a second equally probable observation in which the old panel is certainly correct. Then the prior favors the old answer on all three flipped coordinates, observing the first branch reverses all three, and the overall marginal gain in each flipped coordinate is 20 points in either coupling. Nevertheless the two couplings give opposite signs for overall panel accuracy.

Concrete posterior examples with units of 1/20, where bits 1–3 are wrong relative to the proposed panel, and the final bit is correct on the unchanged answer:

| Outcome | Harmful coupling | Helpful coupling |
|---|---:|---:|
| 1111 | 1 | 6 |
| 1001, 0101, 0011 | 5 each | 0 each |
| 0001 | 0 | 10 |
| 0000 | 4 | 4 |

Both give fault mass 6/20 per flipped coordinate and unchanged success mass 16/20. Old joint accuracy minus new joint accuracy is +1/20 or −4/20. Neither assumes that independently accurate answers imply accurate joint probabilities. This extends the [known decision-loss distinction](https://epub.ub.uni-muenchen.de/91754/1/FAIA242-0294.pdf) by producing a computable exact interval for the specified old/proposed pair and including unchanged coordinates; no priority claim.

## Proof and construction

1. Let E be the event that every unchanged answer is right; its mass x ranges over [L,H]. The usual union bound on unchanged failures gives L, and containment gives H. Each x in this interval is achievable: put all failures in a region of size 1−x, and place intervals of the prescribed failure masses consecutively around a circle in that region. Each interval fits, and their total length is at least the circumference, so they cover the region. If the region is empty no placement is needed.
2. Inside E, making any flipped coordinate faulty relative to the new panel can never decrease the old-minus-new all-correct score: the score jumps from −1 to 0 to +1 across no faults, some faults, all faults (for one flip it jumps directly). To maximize the score at fixed x, one may therefore take all within-E fault masses equal to min(q[i],x). One can increase any smaller fault mass by splitting probability atoms as needed and moving the added mass from outside E. Residual outside-E fault marginals can be realized on a product with the unchanged failures, and outside E neither panel can be all correct.
3. For at least two flips, write U0 for the mass of the union of within-E faults and C for their common mass. Then D=U0+C−x. Pointwise fault incidence gives U0+(m−1)C≤S, while U0≤x and C≤min f[i]. Thus D≤S−x, D≤(S−x)/(m−1), and D≤min f[i]. The second inequality follows by multiplying D by m−1 and using (m−2)(U0−x)≤0. If S≤x, disjoint faults attain S−x. If S>x, put a common block of mass C=min(min f[i],(S−x)/(m−1)). On the remaining region of size x−C, place residual fault intervals consecutively around the circle. Their total covers the circle, and the residual common intersection has zero mass: either the total is exactly the circumference, or some residual fault interval has length zero. An empty residual region is immediate. This attains D=C. For one flip D=2f[0]−x directly.
4. It remains to choose x. For at least two flips the maximum at each x is the minimum of S−x, (S−x)/(m−1), and min f[i]. Below max q, one clipped term equals x, so S−x is nondecreasing, and min f[i] is nondecreasing. Above max q, S and min f[i] are constant, and S−x decreases. One flip gives the same pattern for 2min(q[0],x)−x. Therefore the maximizing x is max q clamped to [L,H]. Swapping the old and proposed labels replaces q with 1−q and negates D. Mixtures of the two extremizers retain all the marginals and fill the interval.

With all labels flipped, the gate specializes to the fact that no harm is possible when the sum of the new fault probabilities is at most one. The partial-flip example shows why ignoring unchanged coordinates is not conservative.

## Verification

```sh
set -o pipefail
lean --trust=0 -DwarningAsError=true Sharp.lean | tee axioms.txt
python sharp.py
```

Lean 4.19.0 kernel checks the finite pointwise and weighted incidence bound, integer/rational-cleared inequalities underlying both upper branches, one-flip arithmetic, clipped-sum monotonicity on the left, and the exact integer counterexample. The axiom output is attached. The general circle construction, conversion from arbitrary real laws to these probability inequalities, and assembly of the full interval theorem above are written proofs, not whole-theorem Lean claims. The associated Python constructor checks exact rational attainability over a finite grid and compares with independent full-distribution linear programs. Rational replication handles all finite numeric examples; the code illustrates sharpness but does not replace the written arbitrary-real proof. There is no experiment on trained calibration, or claim that the bound alone estimates RF read utility.

Verification counts: 24,180 rational couplings, 1,024 independent LP solves; worst absolute LP discrepancy 9.44e-16. The result JSON and kernel output were regenerated and matched.
