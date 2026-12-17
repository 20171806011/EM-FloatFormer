# R134｜先封存一位证据，再决定买哪条校准
## Exact finite Gaussian-mixture model, nuisance-only pilots
Draw a calibration regime J uniformly on {1,…,d}. Independently draw the
signed target X~N(0,a), reference offsets Z_i~N(0,b), and pilot noise W~N(0,w),
with a,b,w>0. The **early sensor interface** exposes the digital header J and
one comparator E=sgn(X+Z_J), not the original analog sum or X. There is no
late free header or source replay. Encode those 2d possible early inputs in
a finite alphabet of at most K labels. Then a fixed signed target X is asked,
and one paid pilot choice i returns U=Z_i+W at its true matched root. Controller
may select i based only on the label/control coins; decoder receives the same
label and the paid real response. Every pilot marginal is the same N(0,b+w);
pilots measure only offset and are marginally independent of X, even though
one resolves bias in the nonlinear signed archive. Goal: Bayesian expected
squared error, not a realized error cap. Symmetry at the exact frontier gives
equal conditional risk for each precommitted J. Header and signed comparator
are deliberately stipulated finite input, not a model of arbitrary I/Q capture.

Let D_base=a−(2/π)a²/(a+b) be the risk with E and no pilot.
Let D_good be the best risk with E and the matched pilot, Δ=D_base−D_good.
The optimal expected MSE at K≥2d is
    adaptive one choice:        D_base−Δ,
    fixed or independent mix:  D_base−Δ/d.
It is exact **over all lawful encoders of that size**, not merely a comparison
of two chosen encoders. Both have the same task, one pilot ticket, and archive
budget ceil(log₂(2d)) bits; public agreed labels/order are preinstalled.
Adaptive controller can simply route on the first ceil(log₂ d) header bits and
use the remaining sign bit, with an explicit address program selected before
the pilot arrives. There is no free path log or side channel; physically
forwarding that selected address costs its representation separately. Output
can evaluate one scalar clipped lookup from a quantized pilot (below).
Compared with independent mixtures of fixed designs, gain above the same
no-pilot baseline is d times as large, with Δ bounded away from zero at fixed
a,b,w regardless of d.

**Proof.** Reveal (J,E) to the decoder and grant the observer the true early
law to get a genie bound. If i≠J, then U is independent of (X,E) conditional
on J and gives no estimation benefit. If i=J, the same scalar conditional
prediction works in all regimes. The risk reduction Δ is the same for
each sign by Gaussian reflection. A fixed or raw-independent randomized
index hits J with probability 1/d even when such randomization changes the
archive code; the genie risk is attained by keeping (J,E); adaptive chooses J
and attains the full genie risk. Randomized early encoders have independent
coins conditional on (J,E), so they cannot evade the genie bound. In particular
“average variance in the pilot” cannot expose whether it matched the corrupted
sign. The likelihood difference is in the relationship to E, not its marginal.

**Strict positive gain and evaluation.** Let b'=(b^−1+w^−1)^−1, V=a+b',
μ=E[Z_J|U], t=μ/sqrt(V). Then E[X|E=e,U]=e (a/sqrt(V)) φ(t)/Φ(e t).
Unconditionally the explained variance is
    (a²/V) E[φ(t)^2 /(Φ(t)Φ(−t))].
This follows by truncating X+Z_J given U and averaging the two possible signs.
For strict positivity one need not rely on floating point: condition on E.
Gaussian regression on Y=X+Z_J gives Cov(X,Z_J|Y)=−ab/(a+b);
the unobserved variance of Y conditional on either sign is
(a+b)(1−2/π). Therefore
    Cov(X,U|E)=−(2/π)ab/(a+b)≠0
when matched, since pilot noise is independent. Conditional linear regression
already improves on using E alone, hence Δ>0. For s fresh noisy calls to the
selected index, replace w with w/s; repeated readouts from the same
root that share a perfectly latched W give exactly one ticket's information,
even though every one-ticket marginal agrees. This statement concerns repeats
at the *same selected index*, not arbitrary sequential exploration across
indices. Fixed multiple-index designs could cover more indices under a
different total cap; not claimed equivalent.

## Exact memory threshold for full value; scoped smaller archives
If K<2d no encoder can achieve exactly the full adaptive genie value.
Zero missing gain first requires a hit on **every** (J,E) of positive
probability, because a miss pays the strictly positive sign-conditional Δ.
Hence a used label must point to one J only. If a label for that J merges E=+
and E=− with positive probability, both retain positive posterior probability
for every finite U (the Gaussian truncated likelihoods are strictly positive).
Their conditional means differ, so exact squared-risk optimality cannot be
the same as a sign-revealed decoder. Thus each J needs two distinct labels;
independent shared/early coins cannot achieve equality unless this holds
for each relevant fixed seed. More formally giving decoder all independent
coins before analysis cannot increase the optimal loss and leaves K labels
per fixed seed. Fixed-law deterministic maps are finite in number, so a
strict optimum gap below 2d is not an issue of a nonattained infimum.

For B≥1 bits and K=2^B, adaptive hit probability cannot exceed
min(1,K/d): under fixed coins at most K index values can ever be selected and
J is uniform. Revealing true (J,E) to the decoder, and conditioning on those
known decisions, therefore bounds explained gain beyond the no-pilot
baseline by Δ min(1,K/d). An attainable safe design stores sign plus a
per-regime index for up to min(d,2^(B−1)−1) covered regimes, with the remaining
header used as an explicit reject/mismatch bucket (use full d when there are
enough headers without a reject bucket). This gains Δ times covered fraction
and otherwise ignores the calibration. One must not claim the full Δ on a
bucket hiding both matched and unmatched regimes. Small-cap partition audit
gives numerical optima for the declared finite digital early interface without
declaring a general closed form. For each archive symbol, expected explained
variance is an integral of squared first-moment sum divided by probability
sum; maximizing over independent fixed choices vs per-symbol choices is exact
apart from quadrature error. The objective is additive over cells because the
scorer uses the conditional mean independently per label and returned scalar.

Quantized implementation: a finite pilot quantizer with clipping and
dyadic bins and a bounded posterior lookup converges in mean-square by
density of conditional expectations and Gaussian tails. The exact laws use
an ideal real pilot scalar; each positive risk slack admits a fixed finite
precision and bounded scratch (one pilot grid index plus label/control bits
and bounded output lookup). Installed lookup entries and rounding must
be counted rather than mistaken for B; the deterministic replay computes
integrals, not proof of performance on a physical front end.

## A genuinely Gaussian latent foil, different paid read semantics
Let X1,X2 iid N(0,1), target T=(X1+X2)/sqrt(2). Early sensor exposes only the
two envelopes |X1|,|X2|, and no signed analog original; archive may be any
function of them. A paid late read returns the chosen signed coordinate
plus independent N(0,σ²) (this is a signed return, NOT the nuisance-only
interface above). For any raw-independent fixed choice and any lawful
envelope encoder, the unobserved coordinate's independent sign has zero
conditional mean, forcing MSE at least 1/2. Exact signed reads attain 1/2.
With a single archive bit indicating the higher envelope, read that index.
With exact return risk is (1−2/π)/2, provably optimal even if all envelopes
were given: the unseen sign is unpredictable and selecting the larger
magnitude leaves the smaller squared loss. The identity
E[min(X1²,X2²)]=1−2/π follows from |X1²−X2²|=|(X1+X2)(X1−X2)| and
independence of the rotated Gaussian factors. With nonzero pilot noise let
v=1+2/π. A linear estimate based on the selected noisy word has MSE
1−v²/[2(v+σ²)] (conditional on the selection symmetry), strictly below 1/2
for σ²<v(v−1), so it beats every fixed policy despite the finite bit and noise.
This supplies a second mechanism with Gaussian latent payload, though the
archived envelope is nonlinear and pilot semantics are different.

## Why the full-raw Gaussian boundary does not apply
R133 proves a covariance-mixture result when full **linear jointly Gaussian**
raw observation is available, and pilot history changes only a conditional
covariance determined by chosen rows. In the main construction the hidden
regime changes which offset contaminated the early comparator; after the
quantized sign, the conditional X–Z dependence depends on the header even
though pilot marginals are equal. In the envelope foil the retained nonlinear
envelope determines which still-hidden sign has more squared value. This is
not a refutation of the full-raw theorem, and still does not settle its
finite-rate version when every original observation and controlled nuisance
are jointly linear Gaussian and encoder is unrestricted. No native model,
hardware, real waveform phase, or physical measurement was involved.
