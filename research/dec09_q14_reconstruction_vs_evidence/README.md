# Q14: buy a paired decision-change target, not more waveform MSE by itself

**Decision.** With one coherent phase latent and one frozen bit, perfectly
optimized masked waveform MSE leaves **zero** ability to tell whether a
genuinely new signed comparison has high or low probability of flipping
the old comparison. Even MSE on the **same genuinely new waveform**
retains exactly the same wrong statistic for this purpose. Labeling the
actual paired decision change makes the high/low risk class perfectly
recoverable, with scalar Brier loss $11/64$ instead of $3/16$, at the
same old-memory and physical acquisition counts. It sacrifices coherent
waveform prediction. This is one exact stationary population model,
not training performance on an RF capture or evidence that flips help.

## 1. Pairing, latent, and the held decision

One old stable coherent pilot has unit normalized complex amplitude
$Z=e^{\mathrm i\Theta}$, with $\Theta=(j+1/2)\pi/4$, $j=0,\ldots,7$, each
equally likely. An independently anchored old I/Q coordinate resolves
this phase in the exact source model. There are no independent old
classification labels, session/time/file IDs, or deployment shift.
A coherent repeated carrier within the old reference epoch supplies
a masked portion with conditional mean $Z$ (for instance
$Z$ plus zero-mean square-integrable report noise independent of the
encoder). Only the visible old portion can be read when producing the
one frozen bit $C$. All heads are unrestricted conditional-mean or
conditional-probability heads; a frozen-model computation claim is
not being made.

One matched acquisition **after freeze** measures the same unchanged
source under a genuinely new phase perturbation
$\Phi\sim\mathrm{Unif}[-\pi/2,\pi/2]$, independent of the old record
and hidden from the predictor. A calibrated, independently randomized
relative phase on the later coherent receive path is one possible
controlled implementation. The allowed raw later read is
$Z'=e^{i(\Theta+\Phi)}$ and its signed comparison is the sign of
$\Re Z'$. The old fixed nominal comparison, independently logged
by the referee before freeze, is the sign of $\Re Z$.
The paired supervised target $Y$ is a bit recording whether these
two actual decisions disagree. Neither old comparator bit, phase
draw, nor actual later measurement is available as a separate feature
of $C$ or as a shortcut fed to the forecasting head. If the dither
is visible before prediction, or if the baseline is instead a new
policy depending on the learned representation, re-evaluate the
conditional law; it is not the same comparison.

If $d(\Theta)$ is angular distance to the nearest sign boundary
$\pi/2$ or $3\pi/2$, a flip occurs on one side of the dither
interval with length $\pi/2-d(\Theta)$. The probabilities are therefore
$$
 p_i=P(Y=1\mid i)
  = (1,3,3,1,1,3,3,1)/8 .
$$
All phase states have positive probability of both outcomes. The
scoreable physical behavior is a **prospective estimate of whether the
real read will change a fixed decision under this declared jitter**.
It is not the utility of reading, a guarantee about physical change,
or a claim that any realized flip is better. In particular a 0–1
classifier of the **realized** flip can always choose “no flip”
and be optimal here, since both conditional rates are below $1/2$.
Proper calibration and separately scoring discrimination between the
two true risk levels detect the gap that that accuracy misses.

## 2. Exact one-bit objectives

Write the two recoverable components
$$
 W=E|\mathbb E[Z\mid C]|^2,\qquad
 D=E[(\mathbb E[p_i\mid C]-1/4)^2].
$$
Masked MSE is a code-independent total second moment minus $W$.
If instead regressing the new complex waveform $Z'$, its conditional
mean given old phase is $(2/\pi)Z$ because the dither is centered and
has mean cosine $2/\pi$. Hence its loss is another constant minus
$(2/\pi)^2W$: **fully paired original waveform regression**, with
a physically new example, still has exactly the masked optimizer.
The scalar Brier risk for the actual pair outcome is
$R_{\rm flip}=3/16-D$. Its full-record optimum is
$E[p_i(1-p_i)]=11/64$ and the one-bit code attains it by storing
the high/low risk class, not the realized flip.

**Deterministic optimum.** For the subset $S$ assigned 1 let $k=|S|$,
$h=\sum_{i\in S}(8p_i-2)\in\mathbb Z$, and let
$M=A+B\sqrt2$ be the squared norm of $\sum_{j\in S}2e^{\mathrm i j\pi/4}$.
The common old rotation by $\pi/8$ cancels out of this norm. The two
recaptures, for $0<k<8$, are
$$
 W=\frac{M}{4k(8-k)},\qquad
 D=\frac{h^2}{64k(8-k)}.
$$
At constant codes both vanish. Put $W_*=(2+\sqrt2)/8$ and $d=k(8-k)$.
On all 256 binary encoders the exact bound is
$$
       W/W_*+64D\le 1 .
$$
For reproduction this is the single affine real inequality
$2(d-h^2-A)+(d-h^2-2B)\sqrt2\ge0$. Each of its two rational endpoint
substitutions $\sqrt2\mapsto1,2$ is nonnegative on all 256 masks.
A strict interior of that interval is used for the actual number.
Both optimizers and the constraint are verified by exact integer
enumeration rather than floating trigonometry or fitted residuals.
The independent Python calculation uses Gaussian coordinates over
$\mathbb Q(\sqrt2)$ and directly evaluates conditional probabilities
and means. The physical dither probabilities are separately integrated
by splitting its interval at sign transitions in rational turn units.

- Only the eight masks of **four consecutive phases** attain $W_*$.
  Each contains one point from each antipodal pair; the risk level is
  the same within a pair. Hence the bit is independent of the entire
  future flip distribution. Its best Brier risk is $3/16$ and it is
  at chance (1/2) for the held high/low risk distinction.
- Only the risk split and its label complement attain $D=1/64$.
  Both cells are unions of complete antipodal pairs, so their
  conditional coherent means are zero. The risk class is exact
  and the scalar Brier risk is $11/64$; the new read is still
  random even given the complete old record.
- At equal **normalized** objective weights a nontrivial
  two-versus-six split of an adjacent equal-risk pair attains
  $(W/W_*,64D)=(2/3,1/3)$, with high/low risk accuracy $3/4$.
  Away from equal normalized weights one endpoint gives the
  strict maximum for the positively preferred statistic. Weighting
  cannot achieve both individual optima on one bit.

**Private encoder randomization cannot make waveform optima useful
for this held task.** Any stochastic binary encoder is a mixture of
deterministic maps using an input-independent seed $R$. Revealing $R$
to a hypothetical head cannot *reduce* either recapture, by conditional
mean squared-distance orthogonality. With $R$ visible, the recaptures
are the mixture of deterministic recaptures. In particular an optimum
with $R$ hidden reaches $W_*$ only if every positive-mass deterministic
map is itself waveform-optimal. All such maps have identical held
risk law conditional on both bit and seed, so forgetting the seed
cannot introduce a distinction. The normalized joint bound likewise
extends by the two convexity inequalities. For an effect-optimal
hidden encoder, exact full-record Brier equality requires
$p_i=\mathbb E[p_i\mid C]$ almost surely, forcing the two risk
levels into separate labels. A public seed correlated with the
physical phase or extra past state is outside the one-bit claim.

## 3. Which target to fund

Use the **same** matched training acquisition to form both the raw
waveform target and a prospective paired decision-change target; in
this fixture the latter needs no second *later* measurement, just the
qualified old comparator, known signed convention and same-source
match. Estimate the score for the pairing task separately from raw
waveform MSE; if only a reconstruction head is retained, adding more
raw pairs in this ideal model cannot fix the attribution. A trivial
sham replay of the unchanged old comparison never flips. A software
simulator drawing fresh phase jitter reproduces this stipulated law,
not the actual physical acquisition or its realized target. Do not
pool either with live held outcomes. Real deployment would need to
verify old source binding and the later independent reference law,
and report phase/risk calibration and cost separately. No expensively
learned model or receiver energy was measured.

[6ed1c4e](https://github.com/20171806011/EM-FloatFormer/commit/6ed1c4e9)
studies same-Brier optima under oriented signed-view allocation and two
physical signs. [28ff6e5](https://github.com/20171806011/EM-FloatFormer/commit/28ff6e5f7dd446b9dfba4460d8b5eebc801a502d)
compares two waveform mean losses on independent signs, with a separate
coherent relation audit. [29307fa](https://github.com/20171806011/EM-FloatFormer/commit/29307fa7d2587597a5f5ddfee646ee0d7b9229a9)
bounds transfer from an abstract known view kernel. Here the objectives
come from a **single phase**, and one and the **same physically paired
new acquisition** is useful when labeled by its revision effect but
still chooses the masked-optimal code when scored as raw waveform MSE.
The common-budget exact tradeoff is between predicting that real
paired decision event and preserving the coherent first harmonic.

~~~sh
set -euo pipefail
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true RevisionObjective.lean | cmp - lean-axioms.txt
! grep -E 'error:|warning:|sorryAx' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean 4.19.0 checks eight statements: the integer mixture cap at both
endpoints for all 256 masks, exact maximizing mask sets, each optimizer's
erasure, the adjacent-pair compromise, and scalar-loss arithmetic.
Continuous dither integration, squared-error reductions, the physical
model and seed mixture reasoning are written proof, with independent
exact replay. No real signal, model/inference run, sealed data,
native modification or measured statistic is reported.
