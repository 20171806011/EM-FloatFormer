# Scope, verification and reproducibility

## What is proved where

The challenge is a constructed three-read prediction problem. The terminal
target is a pair of independent signs. The setting is chosen without
seeing the old write and revealed at read 2. One common first-write map
has to work in either setting, with performance scored separately, not
on average over settings. The full-history benchmark sees measurements,
not latent truth, and cannot look ahead. The only resource varied is
**the first write's alphabet**. We count worst-case capacity, not entropy,
average variable-length bits, transient arithmetic, precision, update
cost or program complexity. There is no side information at the handoff
besides the permitted receipts and setting.

**Lean, six local modules and 119 named theorems.** Local proofs in
namespace Cst are checked over real numbers, not only a grid.

| Module | What to inspect |
|---|---|
| Transfer | Normalized real integrals; interval-integrable soft cells, partition on each sign; sector tangent, harmonic projection; minority penalty, H and joint upper bounds, no exact finite H. |
| Gates | E and H threshold bounds and common-suffix signed inequalities at the 0.01 contrast gate. |
| Construct | Deterministic sector and sign-folding witnesses including coverage and projections; sharp_H, shared_exact_H, polarity_is_blind_H, sharp_248. |
| Price | Price certificate, exact-E doubling at every n ≥ 1, and both quadratic defect constants. |
| Channel | Normalization, positivity and first moments of the angular noise; two convolutions, likelihood integral, gain formulas, matched oracle arithmetic and raw bridge identities. |
| Diagonal | Small-, medium- and large-angle inequalities, three-label obstruction and delayed_equal_price at all equal targets f(n), n ≥ 2. |

In particular the quantifiers in sharp_248 and delayed_equal_price range
over all Code m, not only hard partitions, symmetric cells or the given
realizations. The candidate distributions can be changed on angular null
sets to have their probabilities sum to one pointwise.

**Written reductions.** The passage from a probability experiment to
those normalized integral scores, Bayesian optimality, equality of the
controlled proper projections, the claim that arbitrary measurable
encoders induce such cells, the finite-dimensional support criterion
and its synthesis, the higher-harmonic extension, and the interpretation
as costs for real late questions are not all end-to-end formalized.
Channel integrals and the variational step are checked separately. A
physical realization would need to verify its assumptions rather than
inherit the mathematical result unconditionally. No claim is made for
a public seed remembered outside the old label, adversarially correlated
setting selection, arbitrary stopping, or an unlimited family of
adaptive post-questions. No claim of priority over the literature.

**Independent arithmetic and implementation checks.** The Python
standard-library script uses exact fractions, outward rational intervals,
Laurent coefficients, integer square roots, and an alternating Machin
formula bound for π. Sine and cosine use a Taylor polynomial through
degree 47 with a uniform 48th-order remainder. It checks two distinct
tangent choices at the seven-name bound. The printed decimals bracket
the expressions; a bound on a ceiling is not an estimate of its optimum.
The code also checks 128 raw packet recodings, 2,048 *conditional*
action tables (not 2,048 observations), both mirror strata and both
query orders. It integrates over truth and channel noise rather than
reporting seeded Monte Carlo confidence.

The frozen mirror grid was chosen to hit the prescribed diagnostic
cells. It happens to give the quadrant rule a **perfect** H score
relative to the grid oracle. That is not a uniform-phase prediction.
The separate post-freeze stress grid deliberately goes beyond these
cells: 1,792 of 14,400 H pairs route differently from the oracle. Neither
grid replaces the continuum proof. The all-n equal-target result likewise
came after the initial 90% forecast. The recorded pre-analysis hash is
a local integrity check, not third-party evidence of publication date.

## Kernel replay contract

Use the exact x86_64 Linux binaries and prebuilt Mathlib revision in
toolchain-lock.json. The scripts do not install tools, download data or
contact services. Run from the package directory:

~~~sh
sha256sum -c SHA256SUMS
python3 -B audit.py | cmp - evidence/rational.txt
export MATHLIB_ROOT=/path/to/prebuilt/mathlib4
python3 -B verify.py
~~~

The script verifies tool hashes and dependency metadata, then builds
in a new temporary directory, not the source tree. The single upstream
source Mathlib/Analysis/Real/Pi/Bounds.lean is checked against its pinned
digest and built as CstPi; it is not counted as a local theorem module.
Its usual dependencies must already be built in the given checkout.
No source build products are shipped. The dependency manifest is not a
byte-level attestation of the entire prebuilt Mathlib tree.

The recorded proof commands use Lean 4.36.0 with --trust=0 and warnings
as errors, replay each local module with leanchecker, print and check
all 119 named theorem axiom reports and replay the aggregate import
module with --fresh. Only propext, Classical.choice and Quot.sound
are allowed in those reports. This checks kernel acceptance of the
formal statements with the indicated environment, not a second
independent proof assistant, not a certificate of the written-to-math
translation, and not evidence from real receiver data.
