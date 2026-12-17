# M5: three shared labels are enough to recover the fold-limited rate

**Decision.** The calibrated two-probe model of
[the Gaussian shared-fold result](https://github.com/20171806011/EM-FloatFormer/commit/e5e8834b034eecc30774f78517e7f2b2ce2bb23e)
does not need the full four-symbol record of both quadrant signs.
The minimum number of shared labels to achieve mean-squared error
\(O(\sigma^{3/2})\) for both questions is **three**. The earlier
lower bound rules out two, whereas one quadrant can be split into three
strips to avoid a fourth symbol. This is an alphabet result: three still
require two *fixed-length binary slots*. No rate of a variable-length code
is asserted.

## Same model, different cache

The source phase is uniform on the unit circle, and \(C=\cos\theta\),
\(S=\sin\theta\) are stable between the old exact observation and the
new read. The encoder sees \((C,S)\) before knowing the question.
Question 0 only receives \(Y_0=C+\sigma G_0\) and estimates \(S\);
question 1 only receives \(Y_1=S+\sigma G_1\) and estimates \(-C\).
The selected noise draw is fresh standard Gaussian and independent
of phase and code. One answer and one physical read per episode;
the other sensor, past raw phase, and hidden sign bits are not given
to the reader. We take the larger of the two MSEs averaged over
the whole source and Gaussian law. If the probe menu is unrestricted
and either question can directly measure its target, this model and
cache claim do not apply.

Use the known noise scale \(0<\sigma\le1/8\) to set \(h=\sqrt\sigma\).
Mark coordinate equality as positive; the labels are:

| Old signs \((C,S)\) | Label |
|---|---|
| \(+,+\) | 2 |
| \(-,+\) | 1 |
| \(+,-\) | 0 |
| \(-,-\), \(|S|\le h\) | 1 |
| \(-,-\), \(|C|\le h\) | 0 |
| \(-,-\), \(|S|>h,\ |C|>h\) | 2 |

The two narrow strips in the last quadrant are disjoint because
\(C^2+S^2=1\) and \(2h^2\le1/4<1\). Exactly three symbols have
positive mass due to the three fixed quadrants. As in the baseline,
a noise-scale-specific bank is allowed; no claim about using the very
same partitions at all unknown noise scales is made.

The reader estimates magnitude by
\(\widehat M=\sqrt{1-\operatorname{clip}_{[-1,1]}(Y_q)^2}\).
For either question, use estimated sign \(-1\) on label 0 and \(+1\)
on label 1. On label 2, use the following threshold:

| Label 2 readout | Sign for \(S\) (question 0) | Sign for \(-C\) (question 1) |
|---|---|---|
| \(Y_q\ge-h/2\) | + | − |
| \(Y_q<-h/2\) | − | + |

Return the estimated sign times \(\widehat M\). Values at the axes
follow the declared positive tie; when the target equals zero
its nominal sign convention is immaterial to the bound.

## Why no other collisions matter

On label 2, the true mean for **either** registered sensor is
nonnegative in the first quadrant and strictly below \(-h\) in
the last quadrant. Thus the displayed threshold gives the correct
sign unless \(|\sigma G_q|>h/2\), and there are no other possible
sign errors on label 2 regardless of how close the angles are to
the ordinary fold. For label 1, question 1's target \(-C\) is always
nonnegative; question 0 only gets the wrong sign in the last quadrant
where \(|S|\le h\). For label 0, question 0's target \(S\) is always
negative; question 1 only gets the wrong sign in the last quadrant
where \(|C|\le h\). The encoder therefore permits a folded pair to
share a label only on a band where that question's signed target is
tiny, while the *other* question's possibly large target retains its
sign. The angle or width of the permitted strip is not separately
communicated.

Let \(T\) be the registered target, \(\widehat d\) its estimated sign
and \(d\) its true sign (any convention when \(T=0\)). Then
\[
(\widehat d\,\widehat M-T)^2
\le 2(\widehat M-|T|)^2+8T^2\mathbf 1_{\{\widehat d\ne d\}}.
\]
The first term integrates to \(O(\sigma^{3/2})\) by the known
magnitude argument: with \(D=|\sigma G_q|\),
\((\widehat M-|T|)^2\le\min(2D,4D^2/T^2)\);
split the uniform phase integral at angular distance \(\sqrt D\)
from the corresponding fold and use \(E D^{3/2}=O(\sigma^{3/2})\).
Apply the second bound only where \(T\ne0\).

Each intentional bad band lies in one quadrant and has angular
length \(\arcsin h\le \pi h/2\), so its contribution to
\(E[T^2\mathbf 1_{\{\widehat d\ne d\}}]\) is at most \(h^3/4\).
Since \(|T|\le1\), the accidental label-2 contribution is at most
\(P(|G|>1/(2\sqrt\sigma))\le48\sigma^2\), using \(E G^4=3\).
Thus each unconditional risk is \(O(\sigma^{3/2})\), with positive
uniform coefficients independent of the scale. A Gaussian tail
bound also makes the accidental term exponentially small; no bounded
noise assumption or truncation was used.

For optimality, the [pinned prior result](https://github.com/20171806011/EM-FloatFormer/blob/e5e8834b034eecc30774f78517e7f2b2ce2bb23e/research/dec09_m5_shared_fold_noise/README.md)
proves that *any* two-label measurable bank for this source with
these fixed probes incurs \(\Omega(\sigma)\) on at least one of
the two average risks, even when its shape depends on \(\sigma\).
It also proves \(\Omega_K(\sigma^{3/2})\) for each fixed \(K\)-label
bank even on one query: use \(K+1\) close-mean and separated-target
near-fold intervals to force reuse of a majority label. Taking
\(K=3\) gives the matching lower risk order, and the two-label
result gives the minimal count. Those lower bounds are reused as
written from the same Gaussian model, not rederived from the finite
replay below. We do not claim an exact leading constant.

## Verification

~~~sh
python verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true ThreeLabels.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The exact replay uses rational unit-circle points, including both
axes, phase cutoff ties and reports at both guarded endpoints. It
checks that the robust label-2 mean sets have a gap greater than
\(h\), that every width uses all three labels, and that every wrong
sign in the guarded regime occurs only on its intended tiny-target
strip. It is a finite arithmetic test, not a Gaussian probability
estimate. Lean 4.19 checked seven statements: both threshold
orientations, label-2 geometry, each row's correct-or-small
predicate, strip disjointness, and the squared-error inequality
on scaled integers. The circle integrals and rate arguments above
are written proofs; this branch doesn't formalize them end to end.
No new RF, host experiments, or hardware treatment.
