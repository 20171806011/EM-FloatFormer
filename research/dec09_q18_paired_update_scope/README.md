# Q18: seeing the average correction is not evidence that it transfers

Two real, synchronized receivers can agree with every **opposite-side**
calibration check, even when the same proposed correction would help one and
harm the other. Under the narrow two-tone interface here, three different
tone assignments are necessary and sufficient to identify the average
slope, the difference of slopes and the relative device offset. A fourth
assignment halves worst-case slope uncertainty under a bounded-error
model and makes the model class falsifiable. The result is a prospective
audit of a frozen update, not a model run or a claim about untested receivers.

## 1. Contract: two physical chains, one tone per chain per fresh epoch

Receiver chains A and B independently select upper/lower offsets
$f_0+s_{d,e}\Delta f$, $s_{d,e}\in\{-1,+1\}$, on a common source at
acquisition epoch $e$. Within each epoch both choices are committed
before either report. An epoch is a new physical acquisition, not
another inference on an archived capture. A wideband sampler that
already saved both independently calibrated sides is a different
interface; it does not meet the one-tone constraint here.

All reported scalars are **signed** phase residuals (fixed output minus
independent reference truth) in the same trusted unwrapped branch, in
radians. The target model, conditional on receipt provenance, is
$$
 y_{d,e}=a_e+b_d+s_{d,e}\theta_d+\xi_{d,e}.
$$
The offset $a_e$ may vary arbitrarily and is common to the two chains
at that epoch; $b_d$ is a stable chain-dependent constant, and
$\theta_d$ is its stable signed phase change per positive tone step.
Differential electrical delay gives this odd-in-frequency term, while
an epoch-common reference-plane phase offset gives a common intercept.
We do not assume $b_B=0$, common slopes, a zero-mean episode population,
independent electronics errors, or that the physical source has zero
curvature. The model concerns residuals in the locked calibrated band,
not a general two-frequency description of all hardware. The linear
phase-versus-frequency and fixed phase-offset distinction is also
documented in [Keysight phase accuracy](https://helpfiles.keysight.com/csg/NA520xA/S2_Opt/Phase_Accy.htm).

The claim $a_e$ is *shared and has no arbitrary tone-dependent
component* at the chosen offsets is a preregistered **model condition**,
not a consequence of simultaneous timestamps. Require a common-path
split or verified shared reference contribution, independently check
phase convention and bounds on differential reference/interface drift,
and allow for different fixed cable/receiver delays. If
$a_{A,e}-a_{B,e}$ is unrestricted, the problem is unidentifiable even
with all assignments: its value can absorb any change in any reduced
report. If its magnitude is certified at most $\kappa$, add
$\kappa$ to the per-contrast error radius. No same-file replay can
certify the shared-offset condition on a new epoch.

Let $b=b_A-b_B$, $\mu=(\theta_A+\theta_B)/2$,
$\delta=(\theta_A-\theta_B)/2$. Given both signed scalars their
difference $D_e=y_{A,e}-y_{B,e}$ has the following noiseless form:

| $s_A,s_B$ | Reduced truth |
|:--:|:--|
| $+,+$ | $b+2\delta$ |
| $-,-$ | $b-2\delta$ |
| $+,-$ | $b+2\mu$ |
| $-,+$ | $b-2\mu$ |

Keeping the original reports gives no more information about
$b,\mu,\delta$ than these contrasts: after choosing those parameters
to fit the differences, choose the unrestricted $a_e$ to match
the full report mean that epoch. A lone known feedback scalar on the
training capture likewise carries no additional slope constraint under
this model: its separate epoch offset can match it. If one really has
both trustworthy same-epoch scalars in training, that is already one
design row, not a held-out data point.

## 2. What gets confused; exactly how many controls identify it

**An exhaustive opposite-side log can pass with the wrong transfer sign.**
For any small $t>0$, compare $(b_A,b_B,\theta_A,\theta_B)=(0,0,t,t)$
with $(0,0,3t,-t)$. Put $a_e=0$ in the first world and
$a_e=-2ts_{A,e}$ in the second. For every opposite-side epoch, the
entire independently scored pair is **identical**:
$(ts_{A,e},-ts_{A,e})$. Not merely the average accuracy or unlabelled
pilot magnitude. The free epoch offsets are chosen for the prescribed
schedule, not claimed to be independent of randomized assignment in
a stochastic population. Both worlds can also fit the same original feedback
scalar. Yet applying the same signed correction $s_Bt$ on an
otherwise centered B has absolute residual 0 in the first world
and $2t$ rather than $t$ in the second. The shared mean is not a
certificate of a shared rule. Conversely, same-side assignment alone can
identify slope equality while remaining blind to their common value.

**Six newly witnessed scalars suffice and are necessary in this interface.**
Any three distinct assignments contain an opposite vertex pair in the
table. Its midpoint gives $b$ and its difference divided by 4 gives
the corresponding slope coordinate. The remaining vertex gives the
other coordinate after subtracting $b$, then dividing by signed 2.
If both opposite-side assignments are already witnessed, one same-side
pair is the missing noiseless control; repeating an opposite side adds
nothing to exact identification in this model.
Reconstruct $\theta_A=\mu+\delta,\theta_B=\mu-\delta$.
After slope removal, any one chain observed at two epochs identifies
$a_e-a_{e'}$; when both chains were present, both estimates coincide.
Only relative epoch offsets and the relative device offset are
identified: $a_e\mapsto a_e+c,\ b_d\mapsto b_d-c$ is a gauge.
A trusted absolute anchor is extra. When considering extra
single-receiver epochs, their relative $a_e$ to an audited paired
epoch is also available via that same chain.

For necessity, run *any* at-most-two-pair deterministic adaptive
audit on a world with $b=0,\mu=t\ne0,\delta=0$.
For the actual assignment sequence:

- If only same-side choices occurred, $\mu'=0,\delta'=0,b'=0$
  makes exactly the same differences.
- If only opposite-side choices occurred, keep $\mu=t,b=0$
  and take $\delta'=t\ne0$.
- With one same-side row of sign $r$ and one opposite-side row
  of sign $s$, choose $\delta'=t, b'=-2rt, \mu'=(1+rs)t$.

In each alternative choose the epoch intercept to match the full
reports, not just the differences. Intervening single-receiver visits
can be matched by their own unused offsets and give no additional
constraint. Thus the alternate world induces the very same subsequent
choices by induction, yet lacks a nonzero shared slope. Worlds can be
fixed before execution by building them from the reference
transcript. This also defeats a zero-error randomized policy: at the
reference world choose a positive-probability finite sequence of
arms/singletons, and the matching fixed alternative induces that
same sequence and outputs for the same seeds. This last statement
assumes a finite number/menu of checks; it is not a lower bound on
average-risk randomized experiments with nonzero testing errors.

The three distinct cells identify relative episode shifts, stable
device offsets and device-specific slopes in a single panel, without
assuming that exactly one cause is present. Do not claim that common
and device-specific slopes are separately physically caused by
different circuits: equality of two observed slopes could be coincident
matched electronics. Transfer here means the *same calibrated
signed rule works across these two independent chains, tasks/offsets,
and declared epochs*, not that an arbitrary third chain or a language
model's internal weights behave that way.

## 3. Bounded uncertainty: exactly what the fourth cell buys

Errors may vary arbitrarily and separately in the deterministic
product box $|\xi_{d,e}|\le\eta$. This is **not statistical
independence**. Each reduced error lies in $[-2\eta,2\eta]$; every
point in that interval is attainable, and the nuisance $a_e$ lets
any feasible reduced fit match the full reports. With unrestricted
parameters, the sharp deterministic minimax radii are:

| Distinct assignments | Paired slope coordinate | Unpaired slope coordinate | Joint $\ell_\infty$ error for $(\mu,\delta)$ |
|:--|:--:|:--:|:--:|
| Any three, 6 scalars | $\eta$ | $2\eta$ | $2\eta$ |
| All four, 8 scalars | $\eta$ on both | — | $\eta$ |

The radius for $b$ is $2\eta$ even with four assignments; it is
**not** included in the joint slope column. In a small unwrapped
physical neighborhood the bounds still apply and the equalities
hold when the constructed perturbations are admitted. No noisy
episode-offset radius is claimed here.

Upper bounds: use the formulas above; the midpoint error in $b$
is at most $2\eta$, and a paired difference divided by 4 has error
at most $\eta\$. An unpaired coordinate costs another report-error
contribution, hence $\big(2\eta+2\eta\big)/2$. With four cells compute
each coordinate from its own pair rather than inferring it from a
one-sided tone.

Lower bounds: take a zero-report transcript. With three arms let the
unpaired axis be $v=\mu$ or $\delta$, and let its only observed
sign be $s$. Set $v=2\eta,b=-2s\eta$ and the other axis to zero.
Every observed true difference has magnitude $2\eta$; choose
$b_A=b/2,b_B=-b/2$ and the free epoch offsets to center the raw
pair on zero. Raw magnitude is at most $\eta$ on each chain and
can be canceled by allowed errors. The negated world is also
invisible and forces at least $2\eta$ in that coordinate.
For the paired coordinate (or either coordinate with four cells),
use its opposite worlds at radius $\eta$ with $b=0$ and other
coordinate zero. Likewise $b=\pm2\eta$ alone is a feasible
zero-report pair, giving its lower bound. These witnesses also
prove the joint bounds against deterministic adaptive schedules
with the corresponding total read budgets: first follow the
all-zero path, then choose the worlds that are simultaneously
feasible along that path. If there are fewer than three distinct
assignments, complete the observed menu to three before
choosing the witness. No claim about expected-risk randomized
designs is made.

**Exact consistency veto.** For four reports define
$K=D_{++}+D_{--}-D_{+-}-D_{-+}$. Without noise $K=0$.
Under the stated box the whole observed panel admits a model fit
**iff** $|K|\le 8\eta$. Necessity follows by summing the worst-case
errors. For sufficiency, subtract $K/4$ from each of the two
same-side differences and add $K/4$ to each of the two opposite-side
differences; each moves by at most $2\eta$, and the corrected
contrasts satisfy the exact relation and define real coefficients.
Use opposite half-errors on the two receivers to keep each reported
mean fixed. A violation vetoes the assumed model/receipt/error budget.
Passage merely leaves compatibility, not evidence that all drift is
shared or all devices have the same slope. A three-cell panel with
unrestricted coefficients has no test of this model restriction.

## 4. Lock before feedback is applied

1. Designate actual distinct receive chains and reference hardware.
   Bind matched pairs to source, clock/branch, physical $f_0\pm\Delta f$,
   calibration and independently traceable phase truth. Record new raw
   acquisition IDs; do not call same-source reprocessing a new receiver.
   The separate truth/reference acquisition has real cost outside the
   six/eight candidate readouts and must be budgeted explicitly.
2. Freeze one training correction. Hold out the fresh acquisition
   epochs and physical settings, and commit the order of assignments
   (randomly permuted in a run, with seeds logged). Nobody sees held
   truth or alters the patch before outputs are frozen. Save baseline
   and patched outputs on the *same* typed inputs. Report both signed
   residual fields, the actual applied change, and their separate
   squared/absolute errors. The theorem concerns an audited model
   for whichever signed field is analyzed; a signed response generated
   by the patch is not ground truth, and aggregate risk drops cannot
   replace the signed panel.
3. Predeclare transfer tolerance, null case, and rejection/widening
   rules. Use feasible intervals from the linear inequalities above;
   a tolerance claim requires its **entire** compatible interval,
   not a point estimate or a non-significant difference. An interval
   for $\mu$ with unknown $\delta$ does not license a signed
   write across both chains. A known invariant task and an unchanged
   old cohort should be scored as separate held controls; neither
   is covered by the six/eight scalar minimum. Nonzero drift outside
   the model, missing reference provenance, wrap or model-mismatch
   veto means do not certify the proposed transfer on this panel.

**Separation from existing work.** The published
[one-feedback scope probe](https://github.com/20171806011/EM-FloatFormer/commit/1a5f918c3dd621eddd576343cb698cf63a56fa65)
already separates three *pure* causes, and its mixed version presumes
a B observation that reports the common slope directly. This design
allows B its own unknown offset and slope and each new epoch its
unconstrained intercept. The existing
[2×2 risk-drop and gauge audit](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/deconfounded_ssl_and_safe_transfer/THEORY.md#2-theorem-2--exact-three-way-experimental-decomposition-packet-memorization-vs-device-calibration-vs-operator-learning-question-18)
uses orthogonal blocks and conditional zero-mean nuisances; here
bench truth is the signed outcome and no such population mean is
assumed. The
[Antigravity verification record](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/p4/antigravity/README.md),
[feedback-operator rank work](https://github.com/20171806011/EM-FloatFormer/blob/67d3ff766277cc1e664b1a362955fb010e974b7b/research/stage8_math_optimal/theory/M9_M5_FEEDBACK_IDENT.md)
and [finite-precision mechanism probes](https://github.com/20171806011/EM-FloatFormer/blob/468a5379bf9cf2fbaa841360d5e42398ec82e0d2/research/finite_precision_probes/README.md)
establish other structural, loss and probe results. The new finding
is the exact role/side support condition and the sharp three-versus-four
audit tradeoff for this paired receiver interface, not a general claim
that linear contrasts or crossover design are new.

## Reproduce and scope

```sh
python3 -B verify.py | cmp - exact-check.txt
lean --trust=0 -DwarningAsError=true UpdateScope.lean | cmp - lean-axioms.txt
sha256sum -c SHA256SUMS
```

Lean 4.19.0 checked 14 integer/scaled-integer declarations: contrast
and gauge, identification with any three assignments, every ordered
two-assignment common-slope alias, lifting difference equality to
full reports, sharp error witnesses, and the four-cell consistency
veto and fit (scaled by four). Standard axioms only. Adaptive
transcript equivalence, real-valued minimax conclusions, physical
and evaluation assumptions are proved or explained in writing, not
formalized end to end. The independently implemented exact oracle
checks 12,500 signed report/gauge records, the 16 possible design
subsets, 16 ordered aliases, 1,536 error corners, 28,210 central
fiber lattice points and 7,203 consistency cases. No RF acquisition,
model invocation, hardware testing, payment, or GitHub push.
