# M5: three states are a sharp witness for a single Gaussian sandwich

**Result.** In one cache cell, suppose the observation is one scalar Gaussian
with a common known positive variance, and the binary labels have at most
two changes in ordered means. The full minimax risk is already attained
on a subset of at most **three** states, even with arbitrary randomized
terminal decoding. For two changes, take the two nearest flanking negatives
and **one** of the two middle endpoints: the one farthest from their midpoint.
Both middle endpoints can be binding, but no fourth state is needed.
This is sharp and rules out growth of the minimal witness in this family.

## Model and testcase

The receiver sees \(Y\sim N(\mu,\sigma^2)\), \(\sigma>0\) fixed across all
states, once. For a known binary query its decoder is any measurable
\(d(y)\in[0,1]\), the conditional probability of reporting label 1.
Its risk is the worst of the per-world probabilities of a wrong binary
answer, not an average under a chosen prior. A cell is bad at a declared
error cap \(\varepsilon\) if its optimal worst error is \(>\varepsilon\).
The question is the size of a subset that is already bad at that same cap.

If opposite labels occur at exactly the same mean, that pair has minimax
error \(1/2\), attained by a fair coin, and also certifies the full cell
risk. Otherwise merge repeated means with the same label. A constant label
has zero risk. A sole label change has exactly the two-state witness of
closest means on the two sides: the midpoint threshold attains error
\(\Phi(-{\rm gap}/(2\sigma))\) on that pair and no more elsewhere. The
two-point equal-prior likelihood-ratio lower bound proves optimality.
It remains to handle two changes.

## Exact formula and the selected middle state

Complement both labels if necessary so the pattern is \(0,1,0\).
Let \(\ell\) be the largest mean in the left outer block, \(r\) the smallest
mean in the right outer block, and \(m_-\le m_+\) the two endpoints of the
middle block. Thus \(\ell<m_-\le m_+<r\). Put
\[
c=(\ell+r)/2,\qquad d_o=(r-\ell)/2,\qquad
d_i=\max\{|m_- -c|,\ |m_+-c|\}<d_o.
\]
Choose either farthest endpoint \(m_*\) if tied. For half-width \(w\) and
mean at distance \(d\) from \(c\), write the symmetric-interval acceptance
probability as
\[
S(w,d)=\Phi((w-d)/\sigma)+\Phi((w+d)/\sigma)-1 .
\]
It increases strictly with \(w\ge0\), from 0 to 1, and for \(w>0\)
decreases strictly as \(d\ge0\) grows. For example the \(d\)-derivative is
\([\phi((w+d)/\sigma)-\phi((w-d)/\sigma)]/\sigma<0\) for \(d>0\), since
\(\phi\) is the even standard normal density decreasing with magnitude.

There is a unique \(w_*>0\) such that
\[
S(w_*,d_i)+S(w_*,d_o)=1,\qquad
\boxed{R_*=S(w_*,d_o)<1/2.}
\tag{1}
\]
The interval decoder declaring label 1 for \(|Y-c|\le w_*\) has error \(R_*\)
at \(\ell,r,m_*\). Its error is no greater at any other state: all other
outer points are farther from \(c\), and every middle point is no farther
than \(m_*\). In particular the optimal reader is centered at the midpoint
of the two **outer** means, not of the middle means.

For a fixed cap \(0<\varepsilon<1/2\), one can instead choose the unique
width \(w_\varepsilon\) such that \(S(w_\varepsilon,d_o)=\varepsilon\).
By (1), the cell passes exactly if
\(S(w_\varepsilon,d_i)\ge1-\varepsilon\). This is a single one-dimensional
quantile/root check with three selected source states, including equality
on the admissible side of the cap. The geometry can equivalently be
specified by the outer half-span \(d_o\) and the smallest cross-label gap:
\(d_o-d_i=\min(m_- -\ell,r-m_+)\). At fixed \(\ell,r,\sigma\), sandwich risk
strictly increases with the middle mean's distance to \(c\): increasing
\(d_i\) shrinks the sum in (1) at the previous radius, so increases the radius
and hence \(R_*\). Thus the risk is the larger of the two triple risks for
\(\{\ell,m_-,r\}\) and \(\{\ell,m_+,r\}\), without evaluating both triples.

## Matching lower bound against every randomized decoder

Write \(p_\mu(y)\) for the Gaussian density with that mean. Let \(y_-<y_+\)
be the two boundaries of the constructed interval. On the three selected
states, the likelihood ratios \(p_\ell/p_{m_*}\) and \(p_r/p_{m_*}\)
are nonconstant positive exponentials with slopes
\((\ell-m_*)/\sigma^2<0\) and \((r-m_*)/\sigma^2>0\) respectively. If their
boundary values are \(A_-,A_+\) and \(B_-,B_+\), then
\(A_->A_+>0\) and \(B_+>B_->0\). Consequently the equations
\[
\alpha A_-+\beta B_-=1,\qquad
\alpha A_++\beta B_+=1
\]
have strictly positive solution
\(\alpha=(B_+-B_-)/(A_-B_+-A_+B_-)\) and
\(\beta=(A_--A_+)/(A_-B_+-A_+B_-)\).

The sum \(Q(y)=\alpha p_\ell(y)/p_{m_*}(y)+\beta p_r(y)/p_{m_*}(y)\)
is strictly convex. It equals 1 at the two boundaries, is strictly
below 1 between them, and strictly above outside. The last assertion also
follows by using the closer boundary as a strict convex combination of an
outside point and the farther boundary. Under weights
\((\alpha,1,\beta)\), normalized to a probability vector, a Bayes rule
therefore reports the middle label precisely on that same interval.
This uses the [Neyman–Pearson pointwise likelihood
comparison](https://doi.org/10.1098/rsta.1933.0009), and allows arbitrary
randomization: mixing either answer at any \(y\) cannot lower its conditional
weighted error. The boundaries have probability zero. Because the three
selected risks of this very rule are equal, its Bayes error is \(R_*\);
no reader can have maximum error below its own positive-weighted average.
Together with the upper bound, this proves the exact full risk and the
three-state witness. Every optimal reader agrees with this interval up to
Lebesgue-null changes, since its weighted minimum for this triple must also
be attained pointwise almost everywhere and the comparison is strict off
the two boundaries.

## Sharpness, open endpoints, and limits

For any proper three-state sandwich with strictly distinct means the
three-state risk is strictly larger than its worst opposing-pair risk.
For the closest opposing pair, the equal-prior optimal threshold is
one-sided and uniquely Bayes-optimal almost everywhere. The bounded
minimax interval above differs on a tail of strictly positive pair
probability and has strictly larger average error on that pair, which
cannot exceed its three-state worst error. In particular the established
symmetric example \((-1,0,1)\), \(\sigma=1\), has pair error about 0.309 and
full error in \([0.402353,0.402354]\); cap \(1/3\) certifies sharpness.
The rational asymmetric examples here include
\(\ell=-5/4,r=7/4,m_-=-3/4,m_+=5/8\); the left endpoint alone with the
flanks certifies risk in \([0.405725,0.405726]\). Reflection gives a case
where the right endpoint is essential. In the symmetric four-endpoint
case either middle endpoint suffices, even though both may be binding.

The same bound on witness size holds at *strictly failed* caps if the three
ordered blocks are infinite and their limiting endpoints need not be
attained. With positive gaps, use the outer supremum/infimum and middle
infimum/supremum in the formula; the displayed reader gives the upper
bound and finite triples approaching the selected endpoints give the
matching supremum. Continuity follows by bracketing the strictly monotone
root in (1) immediately below and above its value. If a gap vanishes,
opposite-label means can approach one another, making the supremum risk
\(1/2\); a constant fair coin attains it, and any \(\varepsilon<1/2\)
already fails on some close pair. At limiting equality the optimal risk
need not be attained by an actual finite subset.

This closes only one scalar common-variance experiment, one binary query,
and at most two sign changes in the ordered means. It is not a result for
choosing several experiments per cell, unequal variances, multivariate
sensors, more alternating blocks, or arbitrary observation laws.
[2afdf918](https://github.com/20171806011/EM-FloatFormer/commit/2afdf918)
established the symmetric three-state obstruction and global cache gap but
did not give this uniform rank-three upper bound. The
[7865b4bf](https://github.com/20171806011/EM-FloatFormer/commit/7865b4bf)
unbounded witnesses use general laws (the positive density is a mixture of
negative densities), not a single Gaussian common-variance location family.
No real receiver, model or waveform was used.

## Verification boundary

```text
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true ThreeGaussian.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

The 12 Lean 4.19.0 declarations cover scaled-integer center/endpoint geometry,
the positive two-crossing weight solution, pointwise randomized risk
comparison and the weighted lower-bound algebra. The continuous Gaussian
calculus, convex exponential shape, integration and limiting-risk statement
are the written proof, **not** Lean end-to-end. The exact rational replay
independently evaluates raw Gaussian interval probabilities in eight panels
using integrated Taylor bounds with opposite-sign remainders, Machin
arctangent brackets for the density normalizer, and certified root bisection.
It also compares alternative endpoints, outer rows, opposing pairs, and
seven points around each exact-by-construction likelihood comparison at a
rational interior bisection radius. There is no floating-point CDF or fitted
point estimate in the archived output.
