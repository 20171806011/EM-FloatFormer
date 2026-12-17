# M5: a noiseless shared fold bit can lose half a noise exponent

**Decision.** One bit chosen before the question can unfold both ideal
coherent quadratures without noise. This does **not** make it a robust
shared cache. In the exact two-probe model below, the best one-bit
*shared* mean-squared error is \(\Theta(\sigma)\), while a one-bit
*question-specific* cache and a two-bit shared cache both obtain
\(\Theta(\sigma^{3/2})\). At a risk goal such as \(\sigma^{5/4}\), for
sufficiently small noise, each question admits one bit individually,
but using the same one bit for both is impossible. The separation is
in the **risk scaling**, not in noiseless sufficiency or pointwise
adversarial risk.

## Model and relevant fair comparison

A calibrated, coherent, unit-amplitude narrowband source has uniform
phase \(\theta\) on the full circle. The phase is stable between the
initial observation and the one follow-up. The initial recorder can
know the full phase exactly, but the reader receives only its retained
label. The two allowed late operations have fixed, different
physically qualified probe paths:
\[
\begin{array}{c|c|c}
q&\hbox{one genuinely new sensor read}&\hbox{continuous target}\\\hline
0 &Y_0=\cos\theta+\sigma G_0& T_0=\sin\theta\\
1 &Y_1=\sin\theta+\sigma G_1& T_1=-\cos\theta .
\end{array}
\]
Here \(G_0,G_1\) denote fresh, standard Gaussian errors independent of
the phase and encoder; each episode uses **only its registered one
probe**, so the alternative draw is not observed. These are two
ordered local-oscillator settings, with a quadrature estimate paired
to the physically available projection. The result requires the
row's matching available path; the decoder cannot choose the other
row's probe. If the same qualified axis can instead be used for both
queries, its separate sign bit plus a single reading suffices to
reach the separate risk scales for both. With both axes freely
available per task, one can even read its target directly
(up to known sign) at mean-squared error at most \(\sigma^2\) without a
bit. The availability restriction is therefore part of the scientific
claim, not imposed as a hidden decoder penalty.

For a deterministic encoder the label is any Borel/measurable
function of \(\theta\), with no number or geometry of intervals
assumed. It can depend on \(\sigma\). A randomized label channel is
also allowed with measurable probabilities, independent private
randomization, and no unpriced additional report. All proofs allow an
arbitrary measurable reader, including a randomized terminal answer.
Risk for a task is averaged over the **entire shared uniform circle**
and its Gaussian draw (and any randomness); the shared objective takes
the maximum of those two risks. The bad task in the lower bound is
allowed to depend on the committed encoder, not on \(\theta\) on each
episode. The separate objective may choose one label map per task
before encoding, knows the same initial phase, and pays the same one
physical read. Bounds hold for \(0<\sigma\le1/8\) with absolute
constants for the stated one- and two-bit cases. \(\sigma\) denotes
the noise **standard deviation**.

## Upper bounds and noiseless check

Write \(a=0,\pi/2\), \(U=\cos(\theta-a)\), \(S=|\sin(\theta-a)|\)
for the registered row. Define
\[
\widehat S=\sqrt{1-\operatorname{clip}_{[-1,1]}(Y)^2},\qquad
D=|\sigma G|.
\]
Clipping is nonexpansive, so
\(|\widehat S^2-S^2|\le2D\). The square-root inequalities give
\[
(\widehat S-S)^2\le \min(2D,4D^2/S^2),
\]
where the second bound need not be applied at \(S=0\).
For fixed \(D\le1\), use distance \(t\) to a fold axis (density \(2/\pi\)
on \([0,\pi/2]\)), with \(S=\sin t\ge 2t/\pi\). Integrate \(2D\)
over \(t\le\sqrt D\), and the latter bound over \(t>\sqrt D\);
the result is at most a constant times \(D^{3/2}\). If \(D>1\),
use the trivial bound 1. Thus one bit giving the true sign of the
target achieves \(O(\sigma^{3/2})\), using
\(E|G|^{3/2}<\infty\). The two signs together give the same upper bound
for each row with two shared bits.

The shared **one**-bit code is
\(B=\operatorname{sgn}(\sin\theta)\operatorname{sgn}(\cos\theta)\)
with \(\operatorname{sgn}(0)=1\). Use
\(B\,\operatorname{sgn}(Y_0)\widehat S\) for row 0 and
\(-B\,\operatorname{sgn}(Y_1)\widehat S\) for row 1. At \(\sigma=0\)
it is exactly correct, including on both axes. With noise, its extra
squared loss is bounded by \(8S^2\) times the occurrence of a measured
sign flip, plus twice the magnitude squared loss. At fixed \(D\),
a flip implies \(|U|\le D\), a uniform phase event of probability
at most \(\min(D,1)\). Hence the expected error is
\(O(\sigma^{3/2}+\sigma)=O(\sigma)\). The same Gaussian fresh-read
law is used in both comparisons, not an adversarially clipped draw.

## Lower bounds for unrestricted retained labels

Use one common observation argument. Let two disjoint sets of phases
have the same label \(m\) with unnormalized angular masses at least
\(V\) in each, where for a stochastic encoder each mass is the integral
of the label probability over its set. Suppose all their targets
lie in two real intervals separated by at least \(d>0\). If on
an interval \(J\) of readouts of length \(\sigma\) every phase in
both sets has conditional readout density at least
\(\varphi(1)/\sigma\), then the task risk is at least
\[
\frac{\varphi(1)}{2\pi}\,V\,d^2/4 .
\tag{1}
\]
For each fixed report and label, any proposed estimate is at
distance at least \(d/2\) from every target in at least one set
(use the midpoint of the separating target gap). Integrate over
that set with the lower density, over all \(J\), and over any
decoder randomization. The normal factor and uniform prior both
remain in the unconditional risk; no favorable report event is
conditioned away.

**Single task and any fixed finite label count \(K\).** Even if
the reader additionally knows the quadrant, a near-fold resolution
floor survives. Set \(r=\sqrt{\sigma}\), \(w=r/[4(K+1)]\),
and use the \(K+1\) intervals in the positive side of that fold
\([(2j+1)w,(2j+2)w]\), \(0\le j\le K\), in the relative angle.
All are in the same quadrant. Each has length \(w\), neighboring
intervals are separated by \(w\), and all angles are at most \(r/2\).
The cosine means lie in \([1-\sigma/8,1]\); since the sine derivative
is at least \(1/2\), target intervals have gaps at least \(w/2\).
Every interval has some label of angular mass at least \(w/K\); two
such intervals share a winning label by pigeonhole. With
\(J=[1-\sigma/2,1+\sigma/2]\), the Gaussian density condition in (1)
holds throughout. Thus the risk is at least
\(\varphi(1)w^3/(32\pi K)=\Omega_K(\sigma^{3/2})\).
This applies to \(K=2\) and \(K=4\) even if the corresponding code
tries to quantize otherwise unreported amplitude near the fold.
Constants for this statement depend on the **fixed** \(K\);
nothing here bounds a bank whose number of labels grows with SNR.

**Shared two-label bank.** Consider all rolling arcs
\(I_x=[x-\sigma/2,x+\sigma/2]\) modulo \(2\pi\).
Write \(b_1(\theta)\in[0,1]\) for the probability of label 1.
The average \(F(x)=\sigma^{-1}\int_{I_x}b_1(\theta)d\theta\)
is continuous, since the change is at most the length of the
symmetric difference of two sliding arcs divided by \(\sigma\).
This holds even for arbitrary measurable disconnected label sets.
For every center \(x\) at least one of the two registered rows
has \(|\sin(x-a)|\ge1/\sqrt2\), since sine and cosine squares sum
to one. On all of \(I_x\) this row's target has constant sign
and magnitude at least \(1/2\): the sine function is 1-Lipschitz
and \(\sigma/2\le1/16\).

For this row, reflect \(I_x\) through its axis \(a\) to \(I'\).
It preserves the readout means and reverses the target signs.
In \(I_x\cup I'\), all means lie within \(\sigma/2\) of
\(\cos(x-a)\), since cosine is 1-Lipschitz. The length-\(\sigma\)
interval centered at that mean therefore meets the density condition
of (1). The two target intervals have distance at least 1.

* If \(F(x)\in[1/4,3/4]\) for some \(x\), each label has angular
  mass at least \(\sigma/4\) on \(I_x\). One of the two labels
  has mass at least \(\sigma/2\) on the reflected \(I'\), so it
  has mass at least \(\sigma/4\) on both.
* If there is no such \(x\), continuity and connectedness of the
  circle put **every** rolling mass below \(1/4\), or **every** such
  mass above \(3/4\). Thus the same dominant label has mass at least
  \(3\sigma/4\) on both arcs for any legally chosen center and row.
  The reflected arc is also one of the rolling arcs.

In either case (1) gives a task with risk at least
\(\varphi(1)\sigma/(32\pi)\). This proves the uniform lower bound
on the worst of two integrated risks, not a geometric claim about
individual arbitrarily rare states. If there is free public
randomness independent of the source, condition on its seed first.
The argument bounds the sum of the two conditional risks for
each seed, hence bounds the (unconditional) worst task below by
half the same constant times \(\sigma\). No special choice of reader
or finite partition is used.

## Scope, prior work, verification

This is not the [rank-four shared obstruction](https://github.com/20171806011/EM-FloatFormer/commit/c0d9a12a3f8218d7dc2fee3ea43ff8144d9be4b3)
or its [finite positive-width arc realization](https://github.com/20171806011/EM-FloatFormer/commit/c30b3f28e22da9e68257a8749e83b5574cbc0440):
the same bit here suffices noiselessly, yet loses a *matched averaged
Gaussian exponent* on the full circle. The [noiseless measurable
circle](https://github.com/20171806011/EM-FloatFormer/commit/4ddba4bc270a868caff0e12622f072b187817a07)
and [adversarial positive-noise orthogonal menus](https://github.com/20171806011/EM-FloatFormer/commit/749673a521b2330ca33a8d8ecc9760252425b794)
use complete-phasor pointwise goals; the latter admits a selectable
axis per cache and has a worst-case nonvanishing floor, not a
mean-squared decay law. Noisy [prior centered folding](https://github.com/20171806011/EM-FloatFormer/commit/c9440b04dfcd4764eaab95341e3e971eb6df3ba4)
contrasts linear/cubic channels and center labels. The
[fixed scalar Gaussian ordered-run theorem](https://github.com/20171806011/EM-FloatFormer/commit/bbc31f0b078ebf03023eb36ec2b5911b1985e7d1)
and [heteroscedastic variant](https://github.com/20171806011/EM-FloatFormer/commit/a73e909bc18ef5ced09e57914f144be8914694b6)
concern finite state cells and binary label decisions, not this
continuous MSE with equal noise. We compared physical binary slot
budgets one and two; the exact optimal three-message case and leading
multiplicative constants are not claimed. Independence/readiness and
phase stability are physical qualification requirements. No real
measurement, new host results, or receiver power claims.

~~~sh
python verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true SharedFold.lean | diff - lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

The standard-library exact surrogate independently enumerates every
1-bit coloring of a 12-point rational unit circle, checks the legal
reflection-pair target/mean geometry and parity including the ties,
and checks rational magnitude and near-fold separation bounds.
This finite surrogate is **not** a numerical Gaussian-risk proof
or a source of the asymptotic coefficients. Lean 4.19 checks ten
named statements (cleared-scale sign identities, magnitude
inequalities, opposite-target gap, integer-mass overlap, three-object, two-label
pigeonhole, and report triangle). The printed axioms contain no
sorryAx. Measure, continuity, integration, Gaussian density, and
continuous asymptotic-optimality arguments are the written proof
above, not Lean claims.
