# Stage 14: a synthetic local amplitude swap with provably locked page RMS

**Decision.** One can reverse the two local amplitude truths while
holding the complete outside waveform and page energy fixed, without
giving either arm a different white-noise marginal. But an unmodified
native twin does not generally have this property. Exact locking is
possible for white Gaussian noise iff the proposed clean signals have
equal energy (and agree outside the editable windows). It is impossible
for nonidentical clean signals if the two trials are also required to
reuse the **identical per-sample Gaussian noise realization**. A separate
dyadic block-permutation fixture can lock the binary32 page sum *and*
swap the realized local RMS values, not just the clean amplitude label.

This is a source generator/control result, not a host run. It addresses
the missing question left by the [archived CPU routed comparator](https://github.com/20171806011/EM-FloatFormer/commit/5cf2e3d9f02c168fa2fa9560059516bb89f3a0af):
whether a frozen comparator responds to the distribution of amplitude
between registered intervals when the explicit global RMS cue cannot
move. [Gain-confounded window edits](https://github.com/20171806011/EM-FloatFormer/commit/982092945404b31be69fa5c6e19afab42c4671e1)
motivated guarding that common nuisance. The
[old phase anchoring experiment](https://github.com/20171806011/EM-FloatFormer/commit/aab37f1373d15274bcc0ba578312725c2debb0c7)
and [four-shot handoff](https://github.com/20171806011/EM-FloatFormer/commit/9bccc502a8d52e4a62cb0fc404989326049f6668)
change coherent phase. Neither supplies amplitude twins jointly
conditioned as below or a new RF qualification.

## Exact Gaussian construction and boundaries

Let \(W=A\cup B\) be the union of two disjoint registered sample
intervals. Write the two full clean pages as \(m_0,m_1\in\mathbb R^{2N}\)
after stacking real/imaginary parts. All declared nonwaveform metadata,
valid length, timing, and ordered interval definitions are common.
Use centered noise of covariance \(\sigma^2I\) with \(\sigma>0\)
in **each** arm (circular independent white noise on complex IQ).
Require equality of the received samples outside \(W\) and equality
of their full page squared norms almost surely. If exact outside
equality holds the outside clean means agree, by taking expectations.
And
\[
 E\|X_i\|^2=\|m_i\|^2+2N\sigma^2
\]
forces equality of the clean energies. This necessity holds for *any*
coupling with the stated marginals.

Conversely, with those two equalities, write \(d=m_0-m_1\) and choose the
orthogonal [Householder reflector](https://www.cs.cornell.edu/courses/cs6210/2025fa/lec/2025-09-29.html)
\(H=I-2dd^T/\|d\|^2\), or \(H=I\) if \(d=0\). Then \(Hm_0=m_1\)
since \(2d^T m_0=\|d\|^2\). It acts as identity outside \(W\).
Take \(\eta_0\) white and set \(\eta_1=H\eta_0\); orthogonality
preserves its centered isotropic Gaussian distribution, including
independence across coordinates **within each arm**. The two arms
are dependent, \(X_1=HX_0\), so the outside samples and energy
are exactly equal. The construction is real-linear on I/Q; complex
linearity is neither used nor presumed. It is a synthetic paired
coupling and does not assert isotropy for an unqualified real receiver
or its correlated hardware noise.

If instead the same \(\eta\) must be used at each physical
index in both arms, the difference of total energies is
\[
 \|m_0\|^2-\|m_1\|^2 + 2d^T\eta .
\]
For \(d\ne0\) it is a continuous, nondegenerate normal, so
exact equality has probability zero. Choosing only noise from the
cancellation hyperplane changes its marginal law. Changing extra
samples **outside \(W\)** to make the energies match would also
violate the control. The [native amplitude generator](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/phase1_option_a_probe.py#L362-L411)
uses literally shared noise and can have unequal interval widths
or held-out tapers. It has not been recertified by the construction.

For disjoint clean templates \(p,q\) of squared norms \(E_A,E_B\),
the literal high/low coefficient exchange \(ap+bq\mapsto bp+aq\)
has an energy difference \((a^2-b^2)(E_A-E_B)\).
Distinct coefficients require **equal template energies**, not
merely equal sample counts. If only the inverted **coefficient ratio**
is essential, multiply the swapped *clean* signal by
\[
 s=\sqrt{\frac{a^2E_A+b^2E_B}{b^2E_A+a^2E_B}}
\]
before drawing the coupled noise. Do not multiply the realized noisy
signal or change samples outside \(W\). This keeps the clean energy,
retains the reciprocal coefficient ratio, and generally changes the
absolute high/low levels. For desired clean **interval RMS ratios**,
first scale both template shapes to interval RMS one
(\(E_A=|A|, E_B=|B|\) in this convention), then apply the same formula.
Without that normalization, actual clean RMS ordering requires the
two coefficient levels to dominate any template RMS imbalance.
With continuous Gaussian noise, this prescription concerns nominal
order (and exact matched-template projections when their units
have equal norm), not an unconditional guarantee of the whole
noisy local RMS order.

An even stronger requirement, exact exchange of distinct **realized**
RMS levels between unequal-length intervals, is impossible while
keeping everything else outside \(W\) and the full energy fixed:
for mean squares \(H^2>L^2\) its energy gap is
\((|A|-|B|)(H^2-L^2)\). This obstruction is independent of
how the noise is coupled or whether there is noise at all.

## Exact finite alternative

Use equal-length A and B with identically phased copies of the same
pulse shape after aligning interval starts. Exchange the entire two
raw complex sample blocks \(X[A]\) and \(X[B]\), including
their noises, without touching any other indices. This permutation
also maps the clean signal to its amplitude-swapped mate. It preserves
an i.i.d. noise marginal (Gaussian in real arithmetic or any
identically distributed discrete noise on a digitized grid). Both
observed interval RMS values are exactly exchanged, and the complete
page energy and all outside samples agree. Do not use unrelated
carriers/pulse shapes if the intended control is amplitude-only;
raw block exchange would then also move those features. The
per-index within-window noise is deliberately **not** kept the same.

The executable example has 8192 valid samples, windows
[1024,1536) and [4608,5120), matched \(i^n\) clean unit carriers,
amplitudes 12 and 4 ticks and i.i.d. symmetric bounded noise of
at most 2 ticks per I/Q component. The local RMS triangle bound
makes the high-minus-low gap at least
\((12-4)-2\sqrt2\cdot2>0\) ticks for **every** allowed noise sample.
The signal-plus-noise components are dyadic, with tick \(2^{-8}\)
and absolute integer values at most 14. All nonnegative squared
terms and their partial sums are therefore exact in IEEE binary32
for any sum order, because the integer total is bounded by
\(2\cdot8192\cdot14^2<2^{24}\) and the exponent remains safely
normal for every nonzero term. This uses correctly rounded binary32
squares/adds (or a higher precision exact sum), no approximate
integer square, and no narrower accumulator. Dividing by the
fixed \(8192=2^{13}\) is exact here. The same input to any common
deterministic square root and downstream formatting has the same
bits. For general nondyadic Gaussian samples, exact physical energy
under a permutation need not imply a floating reduction is
bit-identical, which is why the dyadic variant is distinct. See
[IEEE arithmetic and reassociation on NVIDIA GPUs](https://docs.nvidia.com/cuda/archive/12.3.0/floating-point/index.html).
The replay emulates FP32 square/add with Python struct conversion;
it neither imports torch nor certifies a native GPU kernel.

This locks the **page RMS scalar** and any deterministic derived
inputs computed from it alone, not every possible global waveform
statistic. In particular, both [metadata tokens](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/iq_frontend.py#L555-L573)
and [spectral features](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/iq_frontend.py#L467-L479)
can contain the RMS code; verify the actual exposed fields in any
future deployed implementation. BF16 casting of equal fields
is not a proof of equality of whole tokens mixed with local waveform
features. An unaffected raw block must have no index in \(W\).
For a center-free STFT frame of length \(L\) starting at \(s\),
its sample range can be affected by an edited \([a,b)\) iff
\(a-(L-1)\le s\le b-1\).
Any used time-lag pair touches **both** constituent frames
([frontend slices](https://github.com/20171806011/EM-FloatFormer/blob/ea02fff70b1fe4009ba41ff39dd7fbd5619601ca/research/stage14_open_signal/iq_frontend.py#L360-L405)).
For the finite fixture and declared frame/lag routing, bins
0,1,4,5 are potentially touched at each of the three scales.
Thus raw protection outside the intervals is exact, but cannot
be read as a blanket token-locality or no-spectral-spill claim.

## Reproduction

~~~sh
python verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true LocalEnergy.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The exact replay checks rational reflector geometry, the unequal-energy
obstruction/correction, protected outside samples, 24 full dyadic
sample pages under six accumulation orders, actual local mean-square
exchange, and explicit frame dependency. Lean 4.19 verifies nine
statements on arbitrary finite scaled integer reflector sums, energy
obstructions, block permutation, frame intersection, and fixture
budget. Gaussian measure, physical protocol and binary32 behavior are
written arguments plus exact executable replay, not end-to-end Lean.
No sealed samples, actual capture, native modifications, new model
scores or device qualification.
