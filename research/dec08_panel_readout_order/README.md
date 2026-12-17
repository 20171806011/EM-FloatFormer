# How much joint evidence settles a proposed answer revision?

EM-FloatFormer Q9. The [marginal-only result](https://github.com/20171806011/EM-FloatFormer/blob/cf7da0735dd0f33dd7728782543319d955aa00b9/research/dec08_sharp_panel_margins/README.md) gives an exact interval when only individual answer confidences are known. Next ask whether knowing *all small groups* of answers jointly can determine which of two full panels is safer. The answer depends on whether an odd or even number of answers changed.

## Exact boundary in the subset-marginal observation model

Let the answer vector be binary with n coordinates, and compare distinct old and proposed panels a,b that differ at m coordinates. Define D=P(Y=a)−P(Y=b). A k-order observation gives exact distributions for **every** subset of k or fewer coordinates. No dependence or factorization restrictions are assumed.

- When m is odd, the lowest k that always identifies D, or even its sign, is **n**.
- When m is even, the lowest k is **n−1**.
- More precisely, if the summaries supplied are individual parity moments, the necessary and sufficient set contains exactly those for which the probed index set overlaps the changed answers in an odd number of places. There are 2^(n−1) such moments. This is a restriction on this probe family, **not** a bit lower bound for arbitrary summaries: if the old and new panels were known before storing the summary, storing D itself would answer this question.

If m is odd and only the top moment is missing, the ambiguous interval has width at most **2^(2−n)** in probability units. This bound is attained by exact indistinguishable lower-order summaries. Even when the sign is ambiguous, the interval can certify that the possible harm is small.

## Proof

For each subset S write the Walsh sign χ_S(y)=(-1) to the power sum of y_i over S, and M_S=E χ_S(Y). The expectation on the empty subset equals one. The known [Walsh expansion](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf) gives

```
D = 2^(-n) sum_S (χ_S(a) - χ_S(b)) M_S .
```

This follows directly by expanding the product of the n single-coordinate equality indicators for a and for b. The coefficient is nonzero exactly when the overlap condition is odd. With m odd the full set has nonzero coefficient. With m even remove any flipped coordinate from the full set to get an active (n−1)-subset; the full set is inactive. Subset marginals and moments through the same order are equivalent by the same expansion on each subcube.

If a needed S is absent, let two laws put masses [1+χ_S(y)]/2^n and [1−χ_S(y)]/2^n on y. Since S is nonempty each is a probability law. Every other moment agrees, because any nonempty Walsh sign sums to zero by pairing points that differ in one of its coordinates; distinct signs multiply to a nonempty Walsh sign. The two D values have strict opposite signs. This also explains why pairing only the changed coordinates does not capture every relevant joint effect: an unchanged coordinate can occur in an active subset.

### Exact interval for all proper marginal distributions

Set A_y=sum over proper S of χ_S(y) M_S, and t=M_full, so that 2^n P(Y=y)=A_y+tχ_full(y). Write

```
lo = -min A_y over even answers y
hi =  min A_y over odd answers y
```

Then the compatible values of t are exactly [lo,hi]. Nonnegativity of every cell is necessary and sufficient. The mass stays one and no other moment changes. D is an affine function of t; substitute both endpoints, or use any t in the interval when m is even. By averaging each parity class, min_even A + min_odd A ≤ 2, since the two classes are equal-sized and the total of A is 2^n. If m is odd the coefficient of t in D has absolute value 2/2^n, hence the interval width is at most 4/2^n. All proper nonempty moments zero makes A_y=1 for every y, attaining the bound. This table-based interval method assumes exact compatible summaries and costs exponential space to represent all the proper moments; it is not a shortcut around that data requirement.

## A strict calibrated counterexample, not just tied single answers

For n=3, old=111 and new=000, take each of the two parity laws with weight 1/2 and mix with weight 1/2 a uniform draw from the three one-fault words (001, 010, 100). In lexicographic order the resulting masses in units of 1/24 are:

```
World A:   3  4  4  3  4  3  3  0
World B:   0  7  7  0  7  0  0  3
```

Every pair distribution and each single confidence is the same in both worlds. Each new answer is individually correct with probability 14/24, a strict mode, yet D=−1/8 in A and +1/8 in B. To realize an actual update from an old marginal mode, make these the first branch of a two-outcome observation, and in the second branch (equal weight) set Y=111 with certainty. All three pre-observation modes are then old, both worlds switch precisely on the first branch, and unconditional joint accuracy changes by opposite amounts. Knowing just one more number, the full triple parity moment, distinguishes these worlds. This is a limit on what the reported evidence identifies, not on the model's ability to compute with it.

## Verification

```sh
set -o pipefail
lean --trust=0 -DwarningAsError=true Walsh.lean | tee axioms.txt
python audit.py
```

Lean 4.19.0 checks full dimension-parametric integer Walsh involution, add/subtract linearity, exact positivity interval for a single parity coefficient, affine contrast identities, and the explicit strict three-answer witness. All 10 audited declarations compiled with the attached axiom log. The probability-level pairing argument for arbitrary missing moments, equivalence to subset marginals, and normalized width bound are assembled in the written proof; they are not presented as fully formalized. The Python audit independently checks 576 direct-transform/involution and reconstruction instances, 576 missing-active-coefficient witnesses, 1,152 exact endpoints, and direct proper marginals in the strict example. No claim about calibrated finite-sample estimates or actual radio performance.
