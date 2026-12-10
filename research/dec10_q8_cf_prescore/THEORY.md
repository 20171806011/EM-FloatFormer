# What the paired gain needs from its position reference

## Exact finite sensitivity (not a new instrument-accuracy claim)

Fix two policies, their committed routes, both decoded x answers on the
scored rows, and a common eligibility set. Let $a_i$ be the tested
policy's answer and $b_i$ the comparator's, both in meters. The positive
paired **squared loss decrease** on measured reference $\tilde y_i$ is
$$
  \tilde G_i=(b_i-\tilde y_i)^2-(a_i-\tilde y_i)^2.
$$
With a possibly different physical value $y_i$,
$$
  G_i-\tilde G_i=2(a_i-b_i)(y_i-\tilde y_i).
$$
Thus, if independently established reference uncertainty is
$|y_i-\tilde y_i|\le \rho_i$ meters, the exact min and max of mean
gain over the rectangular reference-error set are
$$
 \overline{\tilde G}
  \pm \frac{2}{n}\sum_{i=1}^n |a_i-b_i|\rho_i.
$$
The bound holds without assumptions on statistical independence of rows;
sharpness assumes the feasible reference set is the full error box, not
that physical calibration errors on different times are independent. The
min uses $y_i-\tilde y_i=-\rho_i\operatorname{sign}(a_i-b_i)$; the
max uses the opposite sign (take either endpoint for a zero coefficient).
Zero disagreement costs no uncertainty at
all. If geometry or a shared bias shrinks the feasible box, the same
inequality holds but its endpoints need not be attainable. This is an
absolute paired difference certificate: it does not certify a relative
5% threshold after the comparator denominator changes, nor does it
apply when eligibility or predictions are themselves chosen by the
perturbed label.

For these fixed CF14 rows, the improvement against the originally
locked A comparator is 8.261 m² and the mean absolute difference of
predictions is 1.179 m. The strict positive sign therefore survives
any common error-radius assumption below **3.503863 m**. This
is algebraic sensitivity, **not** a measurement or estimate of
actual reference quality. For CF15 the two policies always output
the same x, so no reference correction on these rows can turn their
exact tie into a gain. The published tachymeter interpolation age
is measured in seconds and is not sufficient to instantiate
$\rho_i$ in meters without physical trajectory information (e.g.,
a verified positional error envelope). No such bound was assumed
for the reported empirical gate.

## Learning support versus choosing a window

If the reference book's x labels were in $[L,U]$ and each arm's x
prediction averages three labels, every answer from **either** arm
lies in $[L,U]$, regardless of how its fingerprint is computed,
which window is chosen, or whether the planner knows both payoffs.
Consequently its squared error at $y_i$ is at least
$$
   \max(0,L-y_i,y_i-U)^2.
$$
The pointwise minimizer over *all* in-range answers is the projection
of $y_i$ onto $[L,U]$; this isn't a deployable oracle and doesn't
say the actual decoder can attain that minimizer. Averaging those
lower bounds gives the reported MSE floors without omitting
out-of-range positions. The diagnostic can separate a route failure
from a failure of the allowed answers; it cannot uniquely explain
an error on an individual radio episode.

## Explicit coverage

[PairedRisk.lean](PairedRisk.lean) checks 12 declarations covering the
single-row gain identity and bounds, both sharp truth endpoints,
the finite-sum bound and simultaneous finite-box attainability,
invariance when both answers coincide, three-reference closure, the
projection bound and its attainment, and the finite support floor.
Normalization by positive $n$ is immediate from the finite-sum
theorems and written here. The kernel does not verify the publisher's
sensor estimates, temporal acquisition, CRC decoder, numerical
rounding, effective independence, or reference radius. Those are
either independently recomputed numeric receipts, explicit assumptions,
or unverified empirical limits. [LEAN_CHECK.txt](LEAN_CHECK.txt) records
the pinned versions, axioms and passing kernel replay.
