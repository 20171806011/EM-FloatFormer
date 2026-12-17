# Q8/Q9: a crossed receiver can reverse which coherent contrast a new read helps

**Result.** Complete paired calibration on the three seen device/path combinations,
the **whole unlabeled paired-report law on the held combination**, and correct
marginal calibration of the held coordinates can all agree while a full read
replacement helps one signed contrast by **5/4** and harms the other by **3/4**
(in squared referred-amplitude units), or vice versa. One independently qualified
**crossed population moment** identifies the correct pre-reveal forecast. The
same fixture admits a common partial update: replace at most **4/7** of the old
estimate to guarantee neither contrast worsens in average squared error.

## 1. Locked target and paid reports

The physically defined, coherent, signed amplitude coordinates X and Y do not
change within an episode. The old recorder has frozen one estimate of each:
A = X + e₀ and B = Y + f. One paid fresh measurement T = X + e₁, from the
same X at the registered later tick, may replace A; B is kept. Test the exact
same two late tasks X + Y and X − Y before and after the replacement. Their
estimators are A ± B and T ± B, respectively. All operands use independently
registered gains, polarity and units. No active control changes X or Y;
independent refers to error draws where explicitly declared below, not to
all measured errors. The primary forecast is for the fixed full update on the
held population, not a Bayes decoder trained after seeing T or the guarantee
of improvement on every individual episode. The formulas also apply to a
predeclared old-cache stratum, with moments calibrated in that stratum.

The test asks before revealing T whether its proposed update improves or
worsens the fixed contrast. For a strong impossibility test we grant the
forecaster exact, separately acquired **unlabeled** calibration of the joint
distribution of (A,B,T), and complete own-axis calibrations (X,A), (X,T), and
(Y,B) on the held combination in separate population panels. These are not
paired target truths joined to all the reports. Actual scoring truth remains
sealed, and a live deployed update still pays one new read.

## 2. Exact aliased recombination

Let X, Y, F, U₀, U₁ be independent symmetric unit signs. X and Y stand for
aligned narrowband real quadratures (e.g. two signed pilot amplitudes);
F is an independent persistent signed fluctuation of a receiver reference
within that parent episode. Set

~~~
A = X + U₀            B = Y + F
T = X + s (Y − F)/2 + U₁/2,     s ∈ {−1,+1}.
~~~

The Y and F channels pass through the normalized coherent sum/difference
hybrid H± = (Y ± F)/√2. B is the calibrated sum-port report. The held receiver
also sees leakage from the difference port in the new X read, with relative
phase 0 or π (sign s), not a change in Y. The normalized row
√(2/3) (X + s H−/√2) and the H+ row are orthonormal; both are compatible with a
passive mixing stage and declared post-measurement gain correction. U₀ and U₁/2
are separate bounded fresh input-referred fluctuations of their respective reads;
U₁ is independent of the older state and of U₀. The actual read of T is fresh
even though the F contribution is correlated with the old B error. This is an
exact algebraic bench model, not a claim about any existing archived receiver.

A crossed calibration layout can use a known positive residual bypass when
either the reference branch or the receiving coupler is in its control setting.
Only when both are switched to the held device/path pair is the coherent
difference route activated with its unqualified sign s. Each of the other
three 2×2 cells can have complete matched truth and report logs; the model
is identical there in the two worlds. An already-qualified common complex
reference at the *active difference port* would resolve s; complete individual
axis gain calibration, including on the held assembly, is not that receipt.

Swapping the latent Y and F is a measure-preserving involution that fixes
A and B and takes T at s into T at −s. It also preserves X. Consequently
even the **complete** held raw law, and that law conditional on any
positive-mass old prefix, are identical. The full own-axis laws match
individually, not just their RMSE; the physical prior of (X,Y) is the same.
Joining Y truth to the whole triple would break the alias and is **not**
among the stated old information. In particular the separately calibrated
variance improvement d = E[e₀²] − E[e₁²] is exactly 1/4: X's marginal
MSE changes from 1 to 3/4; Y's stays 1. Calibrating the target X ± Y
**itself** would be a different, stronger audit than calibrating each axis.

The old MSE is 2 for either contrast. The fully updated plus/minus MSEs
are (3/4, 11/4) at s = +1 and (11/4, 3/4) at s = −1. Thus the two
contrast forecasts genuinely reverse although every allowed audit observation
is the same. This is not an inference about individual episodes or about the
utility of a different estimator. For example, the old prefix A=B=0 also
aliases the opposite contrast-gain signs (7/4 versus −9/4), but one must
recalibrate the own-axis noise for that stratum; it is not the global d.

## 3. What extra independent evidence actually suffices?

Let D=T−A, d=E[e₀²]−E[e₁²], K=E[DB], M=E[DY], and C=E[Df].
With finite second moments, purely by expansion,

~~~
C = K − M,
gain± = old MSE − new MSE = d ∓ 2C.
~~~

These are raw second moments, not centered covariance identities when
errors have nonzero means. In the alias K=0 and M=s/2, so there is no way
to certify a nonzero signed full-update gain from the old audit. Conversely:

- If the **cross-state orthogonality** E[DY]=0 can be independently qualified
  on this assembly (e.g. both X residuals are zero-mean conditional on Y),
  the existing paired held report law suffices. Mean-zero conditional on
  **X** alone, even with independent X and Y, does not suffice here.
- Otherwise add a matched reference R=Y+W with E[DW]=0, observing the
  exact same physical Y and held assembly/epoch as the trial of D.
  E[DR]=M now certifies both signed gains. It is **one population moment**,
  requiring repeated qualified episodes to estimate, not a single measurement
  that certifies a population. This calibration instrument need not be a
  noise-free Y oracle, nor is any independent X truth required for this
  extra contrast. It is an additional calibration read, not a hidden second
  live measurement. In the fixture let W be a separate independent unit sign.
- A copy of B or a sensor that shares its F term has the exact same own-axis
  joint distribution (Y,R) as this new witness, yet can give E[DR]=K=0.
  Marginal RMSE alone does not qualify the reference. When only
  |E[DW]|≤ζ is confirmed, each gain computed using E[DR] has a potential
  error of 2ζ, in addition to finite-sample uncertainty. A sign is certified
  only when the resulting interval excludes zero (equality can certify
  non-worsening, not strict improvement). No sampling-rate claim is made.

For the full replacement both contrasts are non-worsening exactly when
d ≥ 2|C|. If using the same fresh read but predeclaring the fixed blend
Aλ=A+λD, 0≤λ≤1, its gain is

~~~
gain±(λ) = λ [d + (1−λ) E[D²] ∓ 2C].
~~~

This follows from d = −2E[e₀D]−E[D²]; there is no independence assumption
in the blend identity. In the fixture E[D²]=7/4. The worst gain over
both worlds and both contrasts is λ(4−7λ)/4, so both improve strictly for
0<λ<4/7, one just ties at 4/7, and a guarantee fails beyond it. The
maximum 4/7 is for this class of constant blends under population MSE
and the *same* one-read budget. It is not a bound on nonlinear adapters,
data-dependent gains, a pointwise protection promise, or a measured
computation/energy result.

## Relation to prior work and verification

- [Q8/Q9 b293898d](https://github.com/20171806011/EM-FloatFormer/commit/b293898d2e69ab0eba0be1384af1310a47ce6b3a)
  and [Q8 677647b1](https://github.com/20171806011/EM-FloatFormer/commit/677647b1c2623e36870a8c36e0594bc638ca949c)
  use higher-order truth moments of a disputed binary prefix to route between
  two candidate reads and price audit labels. Here there is only one pending
  read, a frozen linear update, a coherent assembly alias despite complete
  unlabeled held reports, and an opposite *signed joint MSE* effect.
- [Q16 6642cf42](https://github.com/20171806011/EM-FloatFormer/commit/6642cf425c116d1e813c1c046d05ac2d0943b87e)
  requires a relative timing/phase pilot to recover a deterministic coherent
  held power. Here separate coordinate calibrations are already exact and
  the issue is an unbound cross-state error moment. [Q7 8f455e39](https://github.com/20171806011/EM-FloatFormer/commit/8f455e39c61f8f66f43d7286b9580978230f4d64)
  concerns subtracting an unknown per-panel true change to identify innovation
  variance under crossed reads. [M8 3ef5400b](https://github.com/20171806011/EM-FloatFormer/commit/3ef5400b12d721094364edd146a003c9f1619509)
  distinguishes hidden acquisition lineage; here the two later reports'
  provenance can be fully fresh and known. No lineage or event-selection
  mixture was used.

Run (Lean 4.19.0, Python standard library):

~~~sh
set -euo pipefail
python3 verify.py | diff - exact-check.txt
lean --trust=0 -DwarningAsError=true CrossReceiver.lean | diff - lean-axioms.txt
! grep -E 'sorryAx|error:|warning:' lean-axioms.txt
sha256sum -c SHA256SUMS
~~~

Lean checks nine statements: integer-scaled signed loss and blend identities,
moment/error-margin algebra, exact latent exchange and involution, finite
expected-loss/moment numerators, and the sign of the rational blend boundary.
The finite law pushforward, real-valued expectation argument, physical
calibration assumptions, and statistical interpretation are written, not a
formalization of stochastic convergence or hardware. Python independently
counts complete and marginal pushforward tables and computes squared risks from
raw states with exact rationals. No old raw recording, device, trained host,
or measured calibration included.
