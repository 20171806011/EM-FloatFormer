# Two groups must sometimes share one sealed packet

Continue [the fixed-bundle model](./COMPLEMENTARY_BUNDLES.md): two disjoint groups of \(m\ge2\) binary positions, arbitrary target word, a common unknown mask **within** each group and acquisition window, masks unrelated across groups. The controller buys its entire bundle before any of its current values or the query are known. Each measured point costs one. Both groups share a \(B\)-bit payload seal; pre-packet probe identities, phase and code choices are separately charged metadata and cannot carry current measured values. Afterwards an arbitrary independently fixed query names one pair in one group. The answer must be exact or explicit abstention. We maximize the same coverage lower bound on every fixed word and legal pair in either group, over private operating coins. This is not a result for asymmetric coverage targets, a query chosen after seeing the seal, or value-adaptive selection of probe widths.

## 1. Joint one-packet optimum

Fix purchase widths \(k_1,k_2\), and put \(u\ge v\) equal to the sorted capacities \((k_i-1)_+\). Define
\[
H(r)=\binom{1+\min(r,u)}2+
\binom{1+\min((r-u)_+,v)}2 .
\]
The maximum mean number of certified edges across both groups, under uniform words, is exactly \(H(B)\), **even with nonlinear joint sealing and label-dependent decisions to answer**. A deterministic construction spends up to \(u\) payload bits on anchor-relative values in the larger purchased group, then any remaining payload on the second. Zero bits in a group certify no edges. Symmetrize by a uniform group swap and within-group permutations. Then every fixed word/pair has coverage \(H(B)/(2\binom m2)\) under those symmetrized widths, with robust cancellation even on arbitrary legal masks.

**Converse.** Fix all pre-packet coins. Test uniform independent raw bits and take masks zero. For a seal cell of mass \(p>0\), each group's constant parities form complete components. If the two edge ranks are \(r_1,r_2\), their equations involve disjoint coordinates and together cost exactly \(r_1+r_2\) dimensions, so \(p\le2^{-(r_1+r_2)}\). This is a shared rank bound, not two separately available \(B\)-bit budgets. Group \(i\) has at most \(\binom{r_i+1}2\) constant parities. At total rank at most \(r\), the maximum sum with capacities \(u,v\) is \(H(r)\): the convex quadratic sum is maximized by making the ranks as unequal as possible, filling the larger capacity first. More explicitly the feasible interval for the first rank has endpoints \(\max(0,r-v)\) and \(\min(u,r)\) for \(r\le u+v\); the latter gives an unordered pair with a largest element at least as large as either element at the other endpoint.

The incremental values of \(H\) are \(1,\ldots,u,1,\ldots,v,0,\ldots\). Consecutive increments satisfy \(\Delta_{r+1}\le 2\Delta_r\). Hence the linear interpolation of dyadic points \((2^{-r},2^{-r}H(r))\), completed with \((0,0)\), is concave: the segment slope \(2H(r)-H(r+1)\) is nondecreasing in \(r\), i.e. decreasing as the horizontal argument increases. At intermediate \(p\), the interpolation dominates \(pH(\lfloor\log_2(1/p)\rfloor)\): the latter is linear with slope \(H(r)\) and equal at the right endpoint of each segment. There are at most \(2^B\) cells; Jensen, padding with zero masses, bounds the certified-edge mean by \(H(B)\). This handles rare cells that individually certify more edges than either fixed bitmap, without assuming uniform certifiability across cells. The two-stage encoding construction attains the bound, including when it must simultaneously retain two local maps.

## 2. Exact hard-price frontier

The upper concave envelope of the points \((k_1+k_2,H(B))\), for \(0\le k_i\le m\), gives the optimal total-edge coverage at an average ticket limit \(a\). First delete widths forbidden by an instantaneous hardware cap, if any; include \((0,0)\), and extend the frontier horizontally above its largest useful price. Divide by \(2\binom m2\) for pointwise pair coverage. Necessity follows from the uniform-word test and linear averaging, even with pre-packet policy histories and a pathwise prefix cap, by sending the number of operating packets to infinity. Achievability with rational probabilities uses a finite schedule of the chosen bundle types randomly rotated by a pre-packet private phase. Its per-event marginal equals the designed mixture and every prefix costs at most its designed average plus the maximum whole schedule cost. Save this constant in an upfront quiet phase, and reserve each full bundle before reading. Uniform group and point permutations provide the pointwise guarantee (not a conditional promise after observing the phase). Irrational points are suprema by approximation. No stochastic credit assumption is needed.

Without an added width cap, for \(B\ge1\) the upper envelope has vertices
\[
(0,0),\ (L,\tbinom L2),\
(L+J,\tbinom L2+\tbinom J2),\qquad
L=\min(m,B+1),\quad J=\min(m,B-L+2).
\]
Drop the third vertex if \(J<2\). For \(B=0\) the answer is zero. Indeed, for total width \(k\le m\) one group can receive all probes, maximizing rank and concentrating its reward; at \(k>m\) the total available rank is \(k-2\), and putting \(m\) probes in the first group and the rest in the second gives the largest feasible first capacity. The value grows as truncated triangular numbers within each segment; the intervening integer graph is below the chord, and the second chord slope \((J-1)/2\) is at most the first \((L-1)/2\). Purchased points past useful width add no edges.

For \(m=3,B=3\), exclusive purchases can never exceed \(1/2\) common coverage. With price \(4\), a balanced mixture of price \(3\) (a complete group) and price \(5\) (a complete group plus two points in the other) yields \(7/12\); at price \(5\), coverage is \(2/3\). Thus the earlier exclusive condition is a real boundary, not an artifact of a loose lower bound. **The improvement comes from concurrent joint purchases and splitting the seal, not from mixing the groups nonlinearly.** Randomly permuting which group gets the full relative bitmap is necessary for the symmetric objective when widths differ.

## 3. Scope and replay

The algebra relies on cancellation within the calibrated acquisition window. Same marginal accuracy does not certify that property; the equal-marginal shared-versus-exclusive flip counterexample in the preceding chapter applies unchanged. Zero incorrect answers, biological/physical safety, and an energy budget are not interchangeable with statistical confidence; this toy result counts deterministic unit probe costs and assumes a legally verified reference structure.

See [locked checks](JOINT_PLAN.md), [independent Python](joint_check.py), and [results](joint_check.json). The enumeration checks genuine joint seal partitions, all integer purchase widths on the stated small grids, and the whole masked-pair calculation and funded schedule in the counterexample. No external sensor, old blind data, stage execution, or GPU is involved.
