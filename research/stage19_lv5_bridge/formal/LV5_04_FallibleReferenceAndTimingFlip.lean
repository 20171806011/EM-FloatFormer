import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# EM-FloatFormer Stage 19 LV5 Bridge: Fallible Reference, Timing Reversal & Priced Blind Audit

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of the three mathematical
pillars powering EM-FloatFormer Stage 19's audit and timing-defense modules:

1. **Part A — Fallible Correlated Reference Identifiability & 0%-vs-20% Blind Spot**
   (`adaptation/FALLIBLE_REFERENCE.md`):
   - `JointModel` over `(y, yhat, r) : Bool × Bool × Bool`, observable log law `Pr(yhat, r)`,
     marginal reference calibration `Pr(r = 1 | y)`, and true primary error `Pr(yhat ≠ y)`.
   - `correlated_ref_blindspot_family`, `correlated_ref_blindspot_0_vs_20`,
     `correlated_ref_auditor_impossibility`: explicit proof that identical observed `(yhat, r)`
     logs and identical `80%` marginal reference accuracy per true class still admit a continuous
     non-identifiability family spanning `0%` to `40%` true primary error — in particular an
     exact `0%` (`mHealthy`) vs `20%` (`mBroken`) blind spot.
   - `locked_context_inversion_exact`, `binary_tv_amplification_bound`,
     `binary_tv_amplification_tight`, `binary_tv_amplification_est_kernel`,
     `stratified_locked_error_bound`: exact locked-`(yhat, context)` row-space linear inversion
     and sharp `1 / (q1 - q0)` TV-plus-statistical amplification law.

2. **Part B — Continuous Drift Early-vs-Late Timing Reversal & Private Randomized Minimax**
   (Round 1/7 continuous I/Q shared-drift & 2-world timing game):
   - `timing_flip_threshold_exact`, `timing_flip_threshold_pos`: exact regime crossover at
     `d* = (p_late - p_read) / c_drift`.
   - `private_timing_beats_both_fixed`, `private_timing_minimax_optimal`: exact 2-world
     von Neumann minimax solution showing the defender's optimal private coin
     `alpha* = (l0 - l1) / ((e1 - l1) + (l0 - e0))` equalizes both worlds at
     `R_mix = (e1 * l0 - e0 * l1) / ((e1 - l1) + (l0 - e0))` and strictly beats both fixed
     timing strategies (`R_mix < max e0 e1` and `R_mix < max l0 l1`), certified globally optimal
     by the dual adversary distribution `p* = (e1 - l1) / ((e1 - l1) + (l0 - e0))`.
   - `exposed_timing_loses_advantage`: converse proving that exposing the realized timing coin
     collapses worst-case risk to at least `min (max e0 e1) (max l0 l1) > R_mix`.

3. **Part C — Priced Sequential Blind Audit Conservative Envelope**
   (`adaptation/PRICED_AUDIT.md`):
   - `priced_audit_unbiased_covered_split`: exact decomposition of prefix cumulative error into
     positive-probability covered error (matched in expectation by Horvitz–Thompson) and
     zero-probability uncovered error bounded in `[0, U_0]`.
   - `priced_audit_adaptive_ht_unbiased`: exact finite-filtration Horvitz–Thompson unbiasedness
     under budget-dependent, predictable sequential sampling probabilities `pi_t(F_{t-1})`.
   - `priced_audit_fail_closed_envelope`, `priced_audit_envelope_monotone_in_exhaustion`,
     `priced_audit_zero_budget_fail_closed`: guaranteed fail-closed upper envelope accounting
     for zero-coverage exhaustion, monotonicity as coverage shrinks, and safe `N`-error
     collapse under complete budget depletion.
-/

namespace Stage19LV5.AuditAndTiming

open scoped BigOperators

/-! ## Part A: Fallible Correlated Reference Identifiability & 0%-vs-20% Blind Spot -/

/-- Sum over the two Boolean values `false` and `true`. -/
def boolSum (f : Bool → ℝ) : ℝ :=
  f false + f true

/-- Total variation distance between two Bernoulli distributions with parameters `q` and `q'`. -/
noncomputable def binaryTV (q q' : ℝ) : ℝ :=
  (|q' - q| + |(1 - q') - (1 - q)|) / 2

theorem binaryTV_eq_abs (q q' : ℝ) : binaryTV q q' = |q' - q| := by
  unfold binaryTV
  have h : (1 - q') - (1 - q) = -(q' - q) := by ring
  rw [h, abs_neg]
  ring

/-- Joint probability law over `(y, yhat, r) : Bool × Bool × Bool`, where `y` is ground truth,
`yhat` is the primary model prediction, and `r` is the fallible reference output. -/
structure JointModel where
  prob : Bool → Bool → Bool → ℝ
  nonneg : ∀ y yhat r, 0 ≤ prob y yhat r
  sum_eq_one :
    boolSum (fun y => boolSum (fun yhat => boolSum (fun r => prob y yhat r))) = 1

/-- Marginal true-label probability `Pr(y)`. -/
def truthMarginal (m : JointModel) (y : Bool) : ℝ :=
  boolSum (fun yhat => boolSum (fun r => m.prob y yhat r))

/-- Observed joint log distribution `Pr(yhat, r)` visible to any auditor lacking truth `y`. -/
def observedLogLaw (m : JointModel) (yhat r : Bool) : ℝ :=
  boolSum (fun y => m.prob y yhat r)

/-- Marginal distribution of primary predictions `Pr(yhat)`. -/
def primaryMarginal (m : JointModel) (yhat : Bool) : ℝ :=
  boolSum (fun r => observedLogLaw m yhat r)

/-- Observed primary-reference agreement rate `Pr(yhat = r)`. -/
def refAgreementRate (m : JointModel) : ℝ :=
  observedLogLaw m false false + observedLogLaw m true true

/-- True primary error rate `Pr(yhat ≠ y)`. -/
def primaryError (m : JointModel) : ℝ :=
  boolSum (fun r => m.prob false true r) + boolSum (fun r => m.prob true false r)

/-- Joint probability `Pr(y, r = true)`. -/
def refPosJoint (m : JointModel) (y : Bool) : ℝ :=
  boolSum (fun yhat => m.prob y yhat true)

/-- Marginal reference calibration `Pr(r = 1 | y)`. -/
noncomputable def refMarginalCalib (m : JointModel) (y : Bool) : ℝ :=
  refPosJoint m y / truthMarginal m y

/-- Joint probability `Pr(y, r = y)`. -/
def refCorrectJoint (m : JointModel) (y : Bool) : ℝ :=
  boolSum (fun yhat => m.prob y yhat y)

/-- Marginal per-class reference accuracy `Pr(r = y | y)`. -/
noncomputable def refMarginalAcc (m : JointModel) (y : Bool) : ℝ :=
  refCorrectJoint m y / truthMarginal m y

/-- Raw probability table for the label-symmetric non-identifiability family parameterized by
`δ ∈ [0, 1/10]`. All models in the family share identical observed `(yhat, r)` logs and
identical `80%` marginal reference accuracy on each true label, while primary error equals `4δ`. -/
noncomputable def blindspotProb (δ : ℝ) : Bool → Bool → Bool → ℝ
  | false, false, false => (2 : ℝ) / 5 - δ
  | false, false, true  => (1 : ℝ) / 10 - δ
  | false, true,  false => δ
  | false, true,  true  => δ
  | true,  true,  true  => (2 : ℝ) / 5 - δ
  | true,  true,  false => (1 : ℝ) / 10 - δ
  | true,  false, true  => δ
  | true,  false, false => δ

/-- Construct a valid `JointModel` in the correlated-reference blind-spot family for `δ ∈ [0, 1/10]`. -/
noncomputable def blindspotModel (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ (1 : ℝ) / 10) : JointModel where
  prob := blindspotProb δ
  nonneg := by
    intro y yhat r
    cases y <;> cases yhat <;> cases r <;> dsimp [blindspotProb] <;> linarith
  sum_eq_one := by
    unfold boolSum blindspotProb
    ring

/-- Healthy model (`δ = 0`): `0%` true primary error, `80%` marginally accurate reference. -/
noncomputable def mHealthy : JointModel :=
  blindspotModel 0 (by norm_num) (by norm_num)

/-- Broken correlated-error model (`δ = 1/20`): `20%` true primary error, identical observed log
law and identical `80%` marginal reference calibration as `mHealthy`. -/
noncomputable def mBroken : JointModel :=
  blindspotModel ((1 : ℝ) / 20) (by norm_num) (by norm_num)

/-- Maximal blind-spot model (`δ = 1/10`): `40%` true primary error, still observationally
indistinguishable from `mHealthy` given `(observedLogLaw, refMarginalCalib)`. -/
noncomputable def mMaxBroken : JointModel :=
  blindspotModel ((1 : ℝ) / 10) (by norm_num) (by norm_num)

/-- The entire `[0, 1/10]` correlated-reference blind-spot family has invariant observed `(yhat, r)`
law, invariant primary marginal, invariant agreement rate (`4/5`), invariant truth marginal (`1/2`),
invariant marginal reference calibration (`1/5` and `4/5`) and accuracy (`4/5`), while true primary
error sweeps `4 * δ ∈ [0, 2/5]`. -/
theorem correlated_ref_blindspot_family (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ (1 : ℝ) / 10) :
    let m := blindspotModel δ h0 h1
    (observedLogLaw m false false = (2 : ℝ) / 5 ∧
     observedLogLaw m false true = (1 : ℝ) / 10 ∧
     observedLogLaw m true false = (1 : ℝ) / 10 ∧
     observedLogLaw m true true = (2 : ℝ) / 5) ∧
    (∀ yhat, primaryMarginal m yhat = (1 : ℝ) / 2) ∧
    refAgreementRate m = (4 : ℝ) / 5 ∧
    (∀ y, truthMarginal m y = (1 : ℝ) / 2) ∧
    (refMarginalCalib m false = (1 : ℝ) / 5 ∧ refMarginalCalib m true = (4 : ℝ) / 5) ∧
    (refMarginalAcc m false = (4 : ℝ) / 5 ∧ refMarginalAcc m true = (4 : ℝ) / 5) ∧
    primaryError m = 4 * δ := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold observedLogLaw boolSum blindspotModel blindspotProb; ring
  · unfold observedLogLaw boolSum blindspotModel blindspotProb; ring
  · unfold observedLogLaw boolSum blindspotModel blindspotProb; ring
  · unfold observedLogLaw boolSum blindspotModel blindspotProb; ring
  · intro yhat
    cases yhat <;> unfold primaryMarginal observedLogLaw boolSum blindspotModel blindspotProb <;> ring
  · unfold refAgreementRate observedLogLaw boolSum blindspotModel blindspotProb; ring
  · intro y
    cases y <;> unfold truthMarginal boolSum blindspotModel blindspotProb <;> ring
  · unfold refMarginalCalib refPosJoint truthMarginal boolSum blindspotModel blindspotProb
    have hnum : ((1 : ℝ) / 10 - δ) + δ = (1 : ℝ) / 10 := by ring
    have hden : (((2 : ℝ) / 5 - δ + ((1 : ℝ) / 10 - δ)) + (δ + δ)) = (1 : ℝ) / 2 := by ring
    rw [hnum, hden]
    norm_num
  · unfold refMarginalCalib refPosJoint truthMarginal boolSum blindspotModel blindspotProb
    have hnum : δ + ((2 : ℝ) / 5 - δ) = (2 : ℝ) / 5 := by ring
    have hden : ((δ + δ) + (((1 : ℝ) / 10 - δ) + ((2 : ℝ) / 5 - δ))) = (1 : ℝ) / 2 := by ring
    rw [hnum, hden]
    norm_num
  · unfold refMarginalAcc refCorrectJoint truthMarginal boolSum blindspotModel blindspotProb
    have hnum : ((2 : ℝ) / 5 - δ) + δ = (2 : ℝ) / 5 := by ring
    have hden : (((2 : ℝ) / 5 - δ + ((1 : ℝ) / 10 - δ)) + (δ + δ)) = (1 : ℝ) / 2 := by ring
    rw [hnum, hden]
    norm_num
  · unfold refMarginalAcc refCorrectJoint truthMarginal boolSum blindspotModel blindspotProb
    have hnum : δ + ((2 : ℝ) / 5 - δ) = (2 : ℝ) / 5 := by ring
    have hden : ((δ + δ) + (((1 : ℝ) / 10 - δ) + ((2 : ℝ) / 5 - δ))) = (1 : ℝ) / 2 := by ring
    rw [hnum, hden]
    norm_num
  · unfold primaryError boolSum blindspotModel blindspotProb; ring

/-- **0%-vs-20% Fallible Reference Blind Spot**: `mHealthy` and `mBroken` have identical observed
`(yhat, r)` joint distributions and identical `80%` marginal per-class reference accuracy and
calibration, yet `primaryError mHealthy = 0` (`0%`) whereas `primaryError mBroken = 1/5` (`20%`). -/
theorem correlated_ref_blindspot_0_vs_20 :
    (∀ yhat r, observedLogLaw mHealthy yhat r = observedLogLaw mBroken yhat r) ∧
    (∀ y, refMarginalCalib mHealthy y = refMarginalCalib mBroken y) ∧
    (refMarginalAcc mHealthy false = (4 : ℝ) / 5 ∧
     refMarginalAcc mHealthy true = (4 : ℝ) / 5 ∧
     refMarginalAcc mBroken false = (4 : ℝ) / 5 ∧
     refMarginalAcc mBroken true = (4 : ℝ) / 5) ∧
    primaryError mHealthy = 0 ∧
    primaryError mBroken = (1 : ℝ) / 5 := by
  have hH := correlated_ref_blindspot_family 0 (by norm_num) (by norm_num)
  have hB := correlated_ref_blindspot_family ((1 : ℝ) / 20) (by norm_num) (by norm_num)
  change _ at hH hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro yhat r
    cases yhat <;> cases r
    · exact hH.1.1.trans hB.1.1.symm
    · exact hH.1.2.1.trans hB.1.2.1.symm
    · exact hH.1.2.2.1.trans hB.1.2.2.1.symm
    · exact hH.1.2.2.2.trans hB.1.2.2.2.symm
  · intro y
    cases y
    · exact hH.2.2.2.2.1.1.trans hB.2.2.2.2.1.1.symm
    · exact hH.2.2.2.2.1.2.trans hB.2.2.2.2.1.2.symm
  · exact ⟨hH.2.2.2.2.2.1.1, hH.2.2.2.2.2.1.2, hB.2.2.2.2.2.1.1, hB.2.2.2.2.2.1.2⟩
  · rw [show mHealthy = blindspotModel 0 (by norm_num) (by norm_num) from rfl]
    linarith [hH.2.2.2.2.2.2]
  · rw [show mBroken = blindspotModel ((1 : ℝ) / 20) (by norm_num) (by norm_num) from rfl]
    linarith [hB.2.2.2.2.2.2]

/-- **Auditor Non-Identifiability Lower Bound**: No estimator using only `(observedLogLaw m,
refMarginalCalib m)` can distinguish `mHealthy` (`0%`) from `mBroken` (`20%`) or `mMaxBroken`
(`40%`); its worst-case error is at least `1/10` on `{mHealthy, mBroken}` and at least `1/5`
on `{mHealthy, mMaxBroken}`. -/
theorem correlated_ref_auditor_impossibility
    (est : (Bool → Bool → ℝ) → (Bool → ℝ) → ℝ) :
    (1 : ℝ) / 10 ≤
      max |est (observedLogLaw mHealthy) (refMarginalCalib mHealthy) - primaryError mHealthy|
          |est (observedLogLaw mBroken) (refMarginalCalib mBroken) - primaryError mBroken| ∧
    (1 : ℝ) / 5 ≤
      max |est (observedLogLaw mHealthy) (refMarginalCalib mHealthy) - primaryError mHealthy|
          |est (observedLogLaw mMaxBroken) (refMarginalCalib mMaxBroken) - primaryError mMaxBroken| := by
  have h020 := correlated_ref_blindspot_0_vs_20
  have hH := correlated_ref_blindspot_family 0 (by norm_num) (by norm_num)
  have hM := correlated_ref_blindspot_family ((1 : ℝ) / 10) (by norm_num) (by norm_num)
  have hobsHB : observedLogLaw mHealthy = observedLogLaw mBroken := by
    funext yhat r
    exact h020.1 yhat r
  have hcalHB : refMarginalCalib mHealthy = refMarginalCalib mBroken := by
    funext y
    exact h020.2.1 y
  have hobsHM : observedLogLaw mHealthy = observedLogLaw mMaxBroken := by
    funext yhat r
    cases yhat <;> cases r
    · exact hH.1.1.trans hM.1.1.symm
    · exact hH.1.2.1.trans hM.1.2.1.symm
    · exact hH.1.2.2.1.trans hM.1.2.2.1.symm
    · exact hH.1.2.2.2.trans hM.1.2.2.2.symm
  have hcalHM : refMarginalCalib mHealthy = refMarginalCalib mMaxBroken := by
    funext y
    cases y
    · exact hH.2.2.2.2.1.1.trans hM.2.2.2.2.1.1.symm
    · exact hH.2.2.2.2.1.2.trans hM.2.2.2.2.1.2.symm
  set v : ℝ := est (observedLogLaw mHealthy) (refMarginalCalib mHealthy)
  have herrH : primaryError mHealthy = 0 := h020.2.2.2.1
  have herrB : primaryError mBroken = (1 : ℝ) / 5 := h020.2.2.2.2
  have herrM : primaryError mMaxBroken = (2 : ℝ) / 5 := by
    change primaryError (blindspotModel ((1 : ℝ) / 10) _ _) = (2 : ℝ) / 5
    linarith [hM.2.2.2.2.2.2]
  constructor
  · rw [← hobsHB, ← hcalHB, herrH, herrB]
    have htri : |(v - 0) - (v - (1 : ℝ) / 5)| ≤ |v - 0| + |v - (1 : ℝ) / 5| := abs_sub _ _
    have hsub : (v - 0) - (v - (1 : ℝ) / 5) = (1 : ℝ) / 5 := by ring
    rw [hsub, show |(1 : ℝ) / 5| = (1 : ℝ) / 5 by norm_num] at htri
    have h1 := le_max_left |v - 0| |v - (1 : ℝ) / 5|
    have h2 := le_max_right |v - 0| |v - (1 : ℝ) / 5|
    linarith
  · rw [← hobsHM, ← hcalHM, herrH, herrM]
    have htri : |(v - 0) - (v - (2 : ℝ) / 5)| ≤ |v - 0| + |v - (2 : ℝ) / 5| := abs_sub _ _
    have hsub : (v - 0) - (v - (2 : ℝ) / 5) = (2 : ℝ) / 5 := by ring
    rw [hsub, show |(2 : ℝ) / 5| = (2 : ℝ) / 5 by norm_num] at htri
    have h1 := le_max_left |v - 0| |v - (2 : ℝ) / 5|
    have h2 := le_max_right |v - 0| |v - (2 : ℝ) / 5|
    linarith

/-- Observed reference positive rate `Pr(r = 1 | yhat, ctx)` generated by a locked-primary-output
conditional reference kernel `(q0, q1)` and true positive rate `pi = Pr(y = 1 | yhat, ctx)`. -/
def obsRefRate (q0 q1 pi : ℝ) : ℝ :=
  (1 - pi) * q0 + pi * q1

/-- Linear row-space inversion operator recovering `pi = Pr(y = 1 | yhat, ctx)` from `p_obs` and
locked conditional kernel rows `(q0, q1)`. -/
noncomputable def invertPosRate (q0 q1 p_obs : ℝ) : ℝ :=
  (p_obs - q0) / (q1 - q0)

/-- **Locked-Primary-Output × Context Row-Space Exact Identifiability**:
whenever the conditional reference rows are separated (`q0 ≠ q1`), linear inversion recovers
`pi` exactly and the forward map `pi ↦ obsRefRate q0 q1 pi` is injective. -/
theorem locked_context_inversion_exact {q0 q1 : ℝ} (hsep : q1 ≠ q0) :
    (∀ pi : ℝ, invertPosRate q0 q1 (obsRefRate q0 q1 pi) = pi) ∧
    (∀ pi₁ pi₂ : ℝ, obsRefRate q0 q1 pi₁ = obsRefRate q0 q1 pi₂ → pi₁ = pi₂) := by
  have hne : q1 - q0 ≠ 0 := sub_ne_zero.mpr hsep
  have hinv : ∀ pi : ℝ, invertPosRate q0 q1 (obsRefRate q0 q1 pi) = pi := by
    intro pi
    unfold invertPosRate obsRefRate
    have hnum : (1 - pi) * q0 + pi * q1 - q0 = pi * (q1 - q0) := by ring
    rw [hnum, mul_div_cancel_right₀ pi hne]
  refine ⟨hinv, ?_⟩
  intro pi₁ pi₂ heq
  calc pi₁ = invertPosRate q0 q1 (obsRefRate q0 q1 pi₁) := (hinv pi₁).symm
    _ = invertPosRate q0 q1 (obsRefRate q0 q1 pi₂) := by rw [heq]
    _ = pi₂ := hinv pi₂

/-- **Binary TV + Statistical Amplification Bound (Calibrated-Kernel Inversion)**:
when an auditor inverts empirical `p_obs'` using calibrated locked-context kernel `(q0, q1)`
(`q0 < q1`), while the true deployment kernel `(q0', q1')` satisfies `binaryTV q0 q0' ≤ tv`
and `binaryTV q1 q1' ≤ tv` and the empirical observation satisfies
`|p_obs' - obsRefRate q0' q1' pi| ≤ eps_stat`, the estimation error on `pi ∈ [0, 1]` satisfies
`|pi_hat - pi| ≤ (eps_stat + tv) / (q1 - q0)`. -/
theorem binary_tv_amplification_bound
    {q0 q1 q0' q1' pi p_obs' tv eps_stat : ℝ}
    (hsep : q0 < q1)
    (hpi0 : 0 ≤ pi) (hpi1 : pi ≤ 1)
    (htv0 : binaryTV q0 q0' ≤ tv)
    (htv1 : binaryTV q1 q1' ≤ tv)
    (hstat : |p_obs' - obsRefRate q0' q1' pi| ≤ eps_stat) :
    |invertPosRate q0 q1 p_obs' - pi| ≤ (eps_stat + tv) / (q1 - q0) := by
  rw [binaryTV_eq_abs] at htv0 htv1
  have hden : 0 < q1 - q0 := sub_pos.mpr hsep
  have hdecomp :
      invertPosRate q0 q1 p_obs' - pi =
        ((p_obs' - obsRefRate q0' q1' pi) +
         ((1 - pi) * (q0' - q0) + pi * (q1' - q1))) / (q1 - q0) := by
    rw [eq_div_iff (ne_of_gt hden)]
    unfold invertPosRate obsRefRate
    rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hden)]
    ring
  rw [hdecomp, abs_div, abs_of_pos hden]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden)
  have hmix :
      |(1 - pi) * (q0' - q0) + pi * (q1' - q1)| ≤ tv := by
    calc |(1 - pi) * (q0' - q0) + pi * (q1' - q1)|
        ≤ |(1 - pi) * (q0' - q0)| + |pi * (q1' - q1)| := abs_add_le _ _
      _ = |1 - pi| * |q0' - q0| + |pi| * |q1' - q1| := by rw [abs_mul, abs_mul]
      _ = (1 - pi) * |q0' - q0| + pi * |q1' - q1| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hpi1), abs_of_nonneg hpi0]
      _ ≤ (1 - pi) * tv + pi * tv := by
            have h1 : (1 - pi) * |q0' - q0| ≤ (1 - pi) * tv :=
              mul_le_mul_of_nonneg_left htv0 (sub_nonneg.mpr hpi1)
            have h2 : pi * |q1' - q1| ≤ pi * tv :=
              mul_le_mul_of_nonneg_left htv1 hpi0
            linarith
      _ = tv := by ring
  calc |(p_obs' - obsRefRate q0' q1' pi) + ((1 - pi) * (q0' - q0) + pi * (q1' - q1))|
      ≤ |p_obs' - obsRefRate q0' q1' pi| + |(1 - pi) * (q0' - q0) + pi * (q1' - q1)| :=
        abs_add_le _ _
    _ ≤ eps_stat + tv := add_le_add hstat hmix

/-- **Sharpness of the `1 / (q1 - q0)` Amplification Bound**:
the bound `(eps_stat + tv) / (q1 - q0)` is attained with exact equality by a uniform positive
shift `q0' = q0 + tv`, `q1' = q1 + tv`, `p_obs' = obsRefRate q0' q1' pi + eps_stat`. -/
theorem binary_tv_amplification_tight
    {q0 q1 pi tv eps_stat : ℝ}
    (hsep : q0 < q1) (htv : 0 ≤ tv) (heps : 0 ≤ eps_stat) :
    let q0' := q0 + tv
    let q1' := q1 + tv
    let p_obs' := obsRefRate q0' q1' pi + eps_stat
    binaryTV q0 q0' = tv ∧
    binaryTV q1 q1' = tv ∧
    |p_obs' - obsRefRate q0' q1' pi| = eps_stat ∧
    |invertPosRate q0 q1 p_obs' - pi| = (eps_stat + tv) / (q1 - q0) := by
  dsimp only
  have hden : 0 < q1 - q0 := sub_pos.mpr hsep
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [binaryTV_eq_abs, show q0 + tv - q0 = tv by ring, abs_of_nonneg htv]
  · rw [binaryTV_eq_abs, show q1 + tv - q1 = tv by ring, abs_of_nonneg htv]
  · rw [show obsRefRate (q0 + tv) (q1 + tv) pi + eps_stat -
        obsRefRate (q0 + tv) (q1 + tv) pi = eps_stat by ring, abs_of_nonneg heps]
  · have hdiff :
        invertPosRate q0 q1 (obsRefRate (q0 + tv) (q1 + tv) pi + eps_stat) - pi =
          (eps_stat + tv) / (q1 - q0) := by
      rw [eq_div_iff (ne_of_gt hden)]
      unfold invertPosRate obsRefRate
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hden)]
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg (add_nonneg heps htv) (le_of_lt hden))]

/-- **Dual TV Amplification Bound (Estimated-Kernel Inversion)**:
when `(q0, q1)` is the true kernel generating `obsRefRate q0 q1 pi` and the auditor inverts using
a perturbed kernel `(q0', q1')` with `|q0' - q0| ≤ tv`, `|q1' - q1| ≤ tv`, and safety margin
`2 * tv < q1 - q0`, the perturbed kernel remains separated (`q0' < q1'`) and satisfies both the
exact-denominator bound `(eps_stat + tv) / (q1' - q0')` and the worst-case safe bound
`(eps_stat + tv) / ((q1 - q0) - 2 * tv)`. -/
theorem binary_tv_amplification_est_kernel
    {q0 q1 q0' q1' pi p_obs' tv eps_stat : ℝ}
    (hmargin : 2 * tv < q1 - q0)
    (hpi0 : 0 ≤ pi) (hpi1 : pi ≤ 1)
    (htv0 : |q0' - q0| ≤ tv)
    (htv1 : |q1' - q1| ≤ tv)
    (hstat : |p_obs' - obsRefRate q0 q1 pi| ≤ eps_stat) :
    q0' < q1' ∧
    |invertPosRate q0' q1' p_obs' - pi| ≤ (eps_stat + tv) / (q1' - q0') ∧
    |invertPosRate q0' q1' p_obs' - pi| ≤ (eps_stat + tv) / ((q1 - q0) - 2 * tv) := by
  have h0b := abs_le.mp htv0
  have h1b := abs_le.mp htv1
  have hden_ge : (q1 - q0) - 2 * tv ≤ q1' - q0' := by linarith
  have hsafe_pos : 0 < (q1 - q0) - 2 * tv := by linarith
  have hsep' : q0' < q1' := by linarith
  have htv0_sym : binaryTV q0' q0 ≤ tv := by
    rw [binaryTV_eq_abs, abs_sub_comm]; exact htv0
  have htv1_sym : binaryTV q1' q1 ≤ tv := by
    rw [binaryTV_eq_abs, abs_sub_comm]; exact htv1
  have hbd : |invertPosRate q0' q1' p_obs' - pi| ≤ (eps_stat + tv) / (q1' - q0') :=
    binary_tv_amplification_bound hsep' hpi0 hpi1 htv0_sym htv1_sym hstat
  have hnum_nonneg : 0 ≤ eps_stat + tv := by
    have he : 0 ≤ eps_stat := le_trans (abs_nonneg _) hstat
    have ht : 0 ≤ tv := le_trans (abs_nonneg _) htv0
    linarith
  have hbd2 : (eps_stat + tv) / (q1' - q0') ≤ (eps_stat + tv) / ((q1 - q0) - 2 * tv) :=
    div_le_div_of_nonneg_left hnum_nonneg hsafe_pos hden_ge
  exact ⟨hsep', hbd, le_trans hbd hbd2⟩

/-- Error contribution of a locked `(yhat, ctx)` cell with positive rate `pi`: if `yhat = false`,
error on that cell is `pi = Pr(y = 1 | yhat = 0, ctx)`; if `yhat = true`, error is
`1 - pi = Pr(y = 0 | yhat = 1, ctx)`. -/
def cellErrorFromPosRate (yhat : Bool) (pi : ℝ) : ℝ :=
  if yhat then 1 - pi else pi

/-- **Stratified Locked `(yhat × context)` Global Error Reconstruction Bound**:
aggregating locked-cell linear inversions across `K` strata with nonnegative stratum weights `w`
yields a weighted sum of per-stratum `(eps_c + tv_c) / (q1_c - q0_c)` bounds. -/
theorem stratified_locked_error_bound {K : ℕ}
    (yhat : Fin K → Bool)
    (w q0 q1 q0' q1' pi p_obs' tv eps_stat : Fin K → ℝ)
    (hw : ∀ c, 0 ≤ w c)
    (hsep : ∀ c, q0 c < q1 c)
    (hpi0 : ∀ c, 0 ≤ pi c) (hpi1 : ∀ c, pi c ≤ 1)
    (htv0 : ∀ c, binaryTV (q0 c) (q0' c) ≤ tv c)
    (htv1 : ∀ c, binaryTV (q1 c) (q1' c) ≤ tv c)
    (hstat : ∀ c, |p_obs' c - obsRefRate (q0' c) (q1' c) (pi c)| ≤ eps_stat c) :
    |(∑ c : Fin K, w c * cellErrorFromPosRate (yhat c) (invertPosRate (q0 c) (q1 c) (p_obs' c))) -
     (∑ c : Fin K, w c * cellErrorFromPosRate (yhat c) (pi c))| ≤
      ∑ c : Fin K, w c * ((eps_stat c + tv c) / (q1 c - q0 c)) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ c : Fin K,
          (w c * cellErrorFromPosRate (yhat c) (invertPosRate (q0 c) (q1 c) (p_obs' c)) -
           w c * cellErrorFromPosRate (yhat c) (pi c))|
      ≤ ∑ c : Fin K,
          |w c * cellErrorFromPosRate (yhat c) (invertPosRate (q0 c) (q1 c) (p_obs' c)) -
           w c * cellErrorFromPosRate (yhat c) (pi c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin K, w c * ((eps_stat c + tv c) / (q1 c - q0 c)) := by
        apply Finset.sum_le_sum
        intro c _
        have hcell :
            |cellErrorFromPosRate (yhat c) (invertPosRate (q0 c) (q1 c) (p_obs' c)) -
             cellErrorFromPosRate (yhat c) (pi c)| =
              |invertPosRate (q0 c) (q1 c) (p_obs' c) - pi c| := by
          cases yhat c <;> simp only [cellErrorFromPosRate, Bool.false_eq_true, ↓reduceIte]
          rw [show (1 - invertPosRate (q0 c) (q1 c) (p_obs' c)) - (1 - pi c) =
              -(invertPosRate (q0 c) (q1 c) (p_obs' c) - pi c) by ring, abs_neg]
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw c), hcell]
        exact mul_le_mul_of_nonneg_left
          (binary_tv_amplification_bound (hsep c) (hpi0 c) (hpi1 c) (htv0 c) (htv1 c) (hstat c))
          (hw c)

/-! ## Part B: Continuous Drift Early-vs-Late Timing Reversal & Private Randomized Minimax -/

/-- Risk of early calibration under drift `d`: readout baseline `p_read` plus drift penalty
`c_drift * d`. -/
def earlyRisk (p_read c_drift d : ℝ) : ℝ :=
  p_read + c_drift * d

/-- Risk of late (fresh post-seal) calibration: drift-invariant fixed overhead `p_late`. -/
def lateRisk (p_late : ℝ) : ℝ :=
  p_late

/-- Exact drift crossover threshold `d* = (p_late - p_read) / c_drift`. -/
noncomputable def flipThreshold (p_read p_late c_drift : ℝ) : ℝ :=
  (p_late - p_read) / c_drift

/-- **Exact Early-vs-Late Timing Reversal Threshold**:
for positive drift slope `c_drift > 0`, early calibration strictly wins below `d*`, ties at `d*`,
and strictly loses to late calibration above `d*`. -/
theorem timing_flip_threshold_exact {p_read p_late c_drift d : ℝ} (hc : 0 < c_drift) :
    (d < flipThreshold p_read p_late c_drift →
      earlyRisk p_read c_drift d < lateRisk p_late) ∧
    (d = flipThreshold p_read p_late c_drift →
      earlyRisk p_read c_drift d = lateRisk p_late) ∧
    (flipThreshold p_read p_late c_drift < d →
      lateRisk p_late < earlyRisk p_read c_drift d) := by
  unfold earlyRisk lateRisk flipThreshold
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hmul : c_drift * d < p_late - p_read := by
      have h1 := (lt_div_iff₀ hc).mp hlt
      linarith
    linarith
  · intro heq
    rw [heq, mul_div_cancel₀ _ (ne_of_gt hc)]
    ring
  · intro hgt
    have hmul : p_late - p_read < c_drift * d := by
      have h1 := (div_lt_iff₀ hc).mp hgt
      linarith
    linarith

/-- When late overhead exceeds readout baseline (`p_read < p_late`), the crossover drift `d*` is
strictly positive and early calibration strictly wins at zero drift. -/
theorem timing_flip_threshold_pos {p_read p_late c_drift : ℝ}
    (hc : 0 < c_drift) (hgap : p_read < p_late) :
    0 < flipThreshold p_read p_late c_drift ∧
    earlyRisk p_read c_drift 0 < lateRisk p_late := by
  unfold flipThreshold earlyRisk lateRisk
  refine ⟨div_pos (sub_pos.mpr hgap) hc, ?_⟩
  linarith

/-- Expected risk in World 0 when privately choosing Early with probability `α` and Late with
probability `1 - α`. -/
def mixWorld0 (e0 l0 α : ℝ) : ℝ :=
  α * e0 + (1 - α) * l0

/-- Expected risk in World 1 when privately choosing Early with probability `α` and Late with
probability `1 - α`. -/
def mixWorld1 (e1 l1 α : ℝ) : ℝ :=
  α * e1 + (1 - α) * l1

/-- Worst-case risk over the two worlds under a private timing coin `α`. -/
noncomputable def privateMinimaxRisk (e0 e1 l0 l1 α : ℝ) : ℝ :=
  max (mixWorld0 e0 l0 α) (mixWorld1 e1 l1 α)

/-- Expected worst-case risk when the realized timing choice (`Early` w.p. `α`, `Late` w.p. `1 - α`)
is exposed before the world is chosen. -/
noncomputable def exposedRisk (e0 e1 l0 l1 α : ℝ) : ℝ :=
  α * max e0 e1 + (1 - α) * max l0 l1

/-- Defender's minimax-optimal private coin probability of selecting Early:
`α* = (l0 - l1) / ((e1 - l1) + (l0 - e0))`. Equalizes `mixWorld0` and `mixWorld1` at `R_mix`. -/
noncomputable def optPrivateAlpha (e0 e1 l0 l1 : ℝ) : ℝ :=
  (l0 - l1) / ((e1 - l1) + (l0 - e0))

/-- Dual adversary's maximin-optimal World-0 probability:
`p* = (e1 - l1) / ((e1 - l1) + (l0 - e0))`. Equalizes Early and Late expected risks at `R_mix`. -/
noncomputable def optAdversaryWorld0 (e0 e1 l0 l1 : ℝ) : ℝ :=
  (e1 - l1) / ((e1 - l1) + (l0 - e0))

/-- Exact 2×2 minimax value `R_mix = (e1 * l0 - e0 * l1) / ((e1 - l1) + (l0 - e0))`. -/
noncomputable def privateMinimaxValue (e0 e1 l0 l1 : ℝ) : ℝ :=
  (e1 * l0 - e0 * l1) / ((e1 - l1) + (l0 - e0))

/-- **Private Randomized Timing Minimax Breakthrough**:
in a 2-world game with strict regime reversal (`e0 < l0`, `l1 < e1`) where World 1 is Early's
worst case (`e0 < e1`) and World 0 is Late's worst case (`l1 < l0`), privately randomizing Early
with weight `α* = optPrivateAlpha e0 e1 l0 l1 ∈ (0, 1)` equalizes both world risks at
`R_mix = privateMinimaxValue e0 e1 l0 l1` and strictly beats BOTH fixed deterministic policies! -/
theorem private_timing_beats_both_fixed
    {e0 e1 l0 l1 : ℝ}
    (h0 : e0 < l0) (h1 : l1 < e1)
    (he : e0 < e1) (hl : l1 < l0) :
    let α := optPrivateAlpha e0 e1 l0 l1
    let R := privateMinimaxValue e0 e1 l0 l1
    0 < α ∧ α < 1 ∧
    mixWorld0 e0 l0 α = R ∧
    mixWorld1 e1 l1 α = R ∧
    privateMinimaxRisk e0 e1 l0 l1 α = R ∧
    R < max e0 e1 ∧
    R < max l0 l1 := by
  dsimp only
  have hden : 0 < (e1 - l1) + (l0 - e0) := by linarith
  have hden_ne : (e1 - l1) + (l0 - e0) ≠ 0 := ne_of_gt hden
  have hα0 : 0 < optPrivateAlpha e0 e1 l0 l1 :=
    div_pos (sub_pos.mpr hl) hden
  have hα1 : optPrivateAlpha e0 e1 l0 l1 < 1 := by
    unfold optPrivateAlpha
    rw [div_lt_one hden]
    linarith
  have hm0 : mixWorld0 e0 l0 (optPrivateAlpha e0 e1 l0 l1) =
      privateMinimaxValue e0 e1 l0 l1 := by
    unfold mixWorld0 optPrivateAlpha privateMinimaxValue
    set d := (e1 - l1) + (l0 - e0)
    rw [eq_div_iff hden_ne]
    calc ((l0 - l1) / d * e0 + (1 - (l0 - l1) / d) * l0) * d
        = ((l0 - l1) / d * d) * e0 + (d - (l0 - l1) / d * d) * l0 := by ring
      _ = (l0 - l1) * e0 + (d - (l0 - l1)) * l0 := by rw [div_mul_cancel₀ _ hden_ne]
      _ = e1 * l0 - e0 * l1 := by dsimp [d]; ring
  have hm1 : mixWorld1 e1 l1 (optPrivateAlpha e0 e1 l0 l1) =
      privateMinimaxValue e0 e1 l0 l1 := by
    unfold mixWorld1 optPrivateAlpha privateMinimaxValue
    set d := (e1 - l1) + (l0 - e0)
    rw [eq_div_iff hden_ne]
    calc ((l0 - l1) / d * e1 + (1 - (l0 - l1) / d) * l1) * d
        = ((l0 - l1) / d * d) * e1 + (d - (l0 - l1) / d * d) * l1 := by ring
      _ = (l0 - l1) * e1 + (d - (l0 - l1)) * l1 := by rw [div_mul_cancel₀ _ hden_ne]
      _ = e1 * l0 - e0 * l1 := by dsimp [d]; ring
  have hpriv : privateMinimaxRisk e0 e1 l0 l1 (optPrivateAlpha e0 e1 l0 l1) =
      privateMinimaxValue e0 e1 l0 l1 := by
    unfold privateMinimaxRisk
    rw [hm0, hm1, max_self]
  have hlt_e : privateMinimaxValue e0 e1 l0 l1 < max e0 e1 := by
    rw [max_eq_right (le_of_lt he), ← hm1]
    unfold mixWorld1
    have h1m : 0 < 1 - optPrivateAlpha e0 e1 l0 l1 := sub_pos.mpr hα1
    nlinarith
  have hlt_l : privateMinimaxValue e0 e1 l0 l1 < max l0 l1 := by
    rw [max_eq_left (le_of_lt hl), ← hm0]
    unfold mixWorld0
    nlinarith
  exact ⟨hα0, hα1, hm0, hm1, hpriv, hlt_e, hlt_l⟩

/-- **Global Minimax Optimality (von Neumann Saddle-Point Certificate)**:
under the dual adversary distribution `p* = (e1 - l1) / ((e1 - l1) + (l0 - e0)) ∈ (0, 1)`,
both Early and Late incur expected risk `R_mix`, so EVERY private coin probability `α : ℝ` has
worst-case risk at least `R_mix`. -/
theorem private_timing_minimax_optimal
    {e0 e1 l0 l1 : ℝ}
    (h0 : e0 < l0) (h1 : l1 < e1) :
    let p := optAdversaryWorld0 e0 e1 l0 l1
    let R := privateMinimaxValue e0 e1 l0 l1
    0 < p ∧ p < 1 ∧
    p * e0 + (1 - p) * e1 = R ∧
    p * l0 + (1 - p) * l1 = R ∧
    ∀ α : ℝ, R ≤ privateMinimaxRisk e0 e1 l0 l1 α := by
  dsimp only
  have hden : 0 < (e1 - l1) + (l0 - e0) := by linarith
  have hden_ne : (e1 - l1) + (l0 - e0) ≠ 0 := ne_of_gt hden
  have hp0 : 0 < optAdversaryWorld0 e0 e1 l0 l1 :=
    div_pos (sub_pos.mpr h1) hden
  have hp1 : optAdversaryWorld0 e0 e1 l0 l1 < 1 := by
    unfold optAdversaryWorld0
    rw [div_lt_one hden]
    linarith
  have hE : optAdversaryWorld0 e0 e1 l0 l1 * e0 +
      (1 - optAdversaryWorld0 e0 e1 l0 l1) * e1 = privateMinimaxValue e0 e1 l0 l1 := by
    unfold optAdversaryWorld0 privateMinimaxValue
    set d := (e1 - l1) + (l0 - e0)
    rw [eq_div_iff hden_ne]
    calc ((e1 - l1) / d * e0 + (1 - (e1 - l1) / d) * e1) * d
        = ((e1 - l1) / d * d) * e0 + (d - (e1 - l1) / d * d) * e1 := by ring
      _ = (e1 - l1) * e0 + (d - (e1 - l1)) * e1 := by rw [div_mul_cancel₀ _ hden_ne]
      _ = e1 * l0 - e0 * l1 := by dsimp [d]; ring
  have hL : optAdversaryWorld0 e0 e1 l0 l1 * l0 +
      (1 - optAdversaryWorld0 e0 e1 l0 l1) * l1 = privateMinimaxValue e0 e1 l0 l1 := by
    unfold optAdversaryWorld0 privateMinimaxValue
    set d := (e1 - l1) + (l0 - e0)
    rw [eq_div_iff hden_ne]
    calc ((e1 - l1) / d * l0 + (1 - (e1 - l1) / d) * l1) * d
        = ((e1 - l1) / d * d) * l0 + (d - (e1 - l1) / d * d) * l1 := by ring
      _ = (e1 - l1) * l0 + (d - (e1 - l1)) * l1 := by rw [div_mul_cancel₀ _ hden_ne]
      _ = e1 * l0 - e0 * l1 := by dsimp [d]; ring
  refine ⟨hp0, hp1, hE, hL, ?_⟩
  intro α
  set p := optAdversaryWorld0 e0 e1 l0 l1
  have hlin :
      p * mixWorld0 e0 l0 α + (1 - p) * mixWorld1 e1 l1 α =
        privateMinimaxValue e0 e1 l0 l1 := by
    unfold mixWorld0 mixWorld1
    have hrearr :
        p * (α * e0 + (1 - α) * l0) + (1 - p) * (α * e1 + (1 - α) * l1) =
          α * (p * e0 + (1 - p) * e1) + (1 - α) * (p * l0 + (1 - p) * l1) := by ring
    rw [hrearr, hE, hL]
    ring
  have hle0 : mixWorld0 e0 l0 α ≤ privateMinimaxRisk e0 e1 l0 l1 α :=
    le_max_left _ _
  have hle1 : mixWorld1 e1 l1 α ≤ privateMinimaxRisk e0 e1 l0 l1 α :=
    le_max_right _ _
  have h1mp : 0 ≤ 1 - p := le_of_lt (sub_pos.mpr hp1)
  have hmul0 : p * mixWorld0 e0 l0 α ≤ p * privateMinimaxRisk e0 e1 l0 l1 α :=
    mul_le_mul_of_nonneg_left hle0 (le_of_lt hp0)
  have hmul1 : (1 - p) * mixWorld1 e1 l1 α ≤ (1 - p) * privateMinimaxRisk e0 e1 l0 l1 α :=
    mul_le_mul_of_nonneg_left hle1 h1mp
  linarith

/-- **Exposed-Timing Collapse Converse**:
if the realized timing coin is observed before the world is chosen, expected worst-case risk for
every `α ∈ [0, 1]` is at least `min (max e0 e1) (max l0 l1)` — completely eliminating the
private-randomization minimax breakthrough (`R_mix < exposedRisk`). -/
theorem exposed_timing_loses_advantage
    {e0 e1 l0 l1 α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min (max e0 e1) (max l0 l1) ≤ exposedRisk e0 e1 l0 l1 α ∧
    (e0 < l0 → l1 < e1 → e0 < e1 → l1 < l0 →
      privateMinimaxValue e0 e1 l0 l1 < exposedRisk e0 e1 l0 l1 α) := by
  have hge : min (max e0 e1) (max l0 l1) ≤ exposedRisk e0 e1 l0 l1 α := by
    unfold exposedRisk
    have h1 : α * min (max e0 e1) (max l0 l1) ≤ α * max e0 e1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hα0
    have h2 : (1 - α) * min (max e0 e1) (max l0 l1) ≤ (1 - α) * max l0 l1 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hα1)
    linarith
  refine ⟨hge, ?_⟩
  intro h0 h1 he hl
  have hbrk := private_timing_beats_both_fixed h0 h1 he hl
  have hlt_min : privateMinimaxValue e0 e1 l0 l1 < min (max e0 e1) (max l0 l1) :=
    lt_min hbrk.2.2.2.2.2.1 hbrk.2.2.2.2.2.2
  exact lt_of_lt_of_le hlt_min hge

/-! ## Part C: Priced Sequential Blind Audit Conservative Envelope -/

/-- Indices in a length-`N` prefix with strictly positive audit inclusion probability `pi t > 0`. -/
noncomputable def coveredSet {N : ℕ} (pi : Fin N → ℝ) : Finset (Fin N) :=
  letI := Classical.decPred (fun t : Fin N => 0 < pi t)
  Finset.univ.filter (fun t => 0 < pi t)

/-- Indices in a length-`N` prefix with zero audit probability `pi t = 0` (budget exhausted /
uncovered). -/
noncomputable def uncoveredSet {N : ℕ} (pi : Fin N → ℝ) : Finset (Fin N) :=
  letI := Classical.decPred (fun t : Fin N => pi t = 0)
  Finset.univ.filter (fun t => pi t = 0)

/-- Number of uncovered (zero-probability) prefix steps `U_0 = |{t | pi t = 0}|`. -/
noncomputable def uncoveredCount {N : ℕ} (pi : Fin N → ℝ) : ℕ :=
  (uncoveredSet pi).card

/-- Cumulative true error across all `N` locked predictions. -/
def totalError {N : ℕ} (e : Fin N → ℝ) : ℝ :=
  ∑ t : Fin N, e t

/-- Cumulative true error restricted to positively covered steps `pi t > 0`. -/
noncomputable def coveredError {N : ℕ} (pi e : Fin N → ℝ) : ℝ :=
  ∑ t ∈ coveredSet pi, e t

/-- Cumulative true error restricted to zero-probability uncovered steps `pi t = 0`. -/
noncomputable def uncoveredError {N : ℕ} (pi e : Fin N → ℝ) : ℝ :=
  ∑ t ∈ uncoveredSet pi, e t

/-- Single-step Horvitz–Thompson inverse-probability-weighted audit summand (zero when `p ≤ 0`). -/
noncomputable def htTerm (p a_val e_val : ℝ) : ℝ :=
  letI := Classical.propDecidable (0 < p)
  if 0 < p then (a_val / p) * e_val else 0

/-- Prefix Horvitz–Thompson audit estimator `∑_{t : pi_t > 0} (a_t / pi_t) * e_t`. -/
noncomputable def htEstimator {N : ℕ} (pi a e : Fin N → ℝ) : ℝ :=
  ∑ t : Fin N, htTerm (pi t) (a t) (e t)

/-- Exact single-step Bernoulli(`p`) expectation of `htTerm p a_t e_t`. -/
noncomputable def stepExpectedHT (p e_val : ℝ) : ℝ :=
  p * htTerm p 1 e_val + (1 - p) * htTerm p 0 e_val

/-- Population fail-closed conservative upper envelope `coveredError + U_0`. -/
noncomputable def conservativeEnvelope {N : ℕ} (pi e : Fin N → ℝ) : ℝ :=
  coveredError pi e + (uncoveredCount pi : ℝ)

/-- Empirical fail-closed upper bound lifting any covered-region upper bound `U_cov` by the exact
uncovered count `U_0`. -/
noncomputable def failClosedUpper {N : ℕ} (U_cov : ℝ) (pi : Fin N → ℝ) : ℝ :=
  U_cov + (uncoveredCount pi : ℝ)

private lemma mem_coveredSet_iff {N : ℕ} (pi : Fin N → ℝ) (t : Fin N) :
    t ∈ coveredSet pi ↔ 0 < pi t := by
  classical
  unfold coveredSet
  simp

private lemma mem_uncoveredSet_iff {N : ℕ} (pi : Fin N → ℝ) (t : Fin N) :
    t ∈ uncoveredSet pi ↔ pi t = 0 := by
  classical
  unfold uncoveredSet
  simp

private lemma covered_uncovered_disjoint {N : ℕ} (pi : Fin N → ℝ) :
    Disjoint (coveredSet pi) (uncoveredSet pi) := by
  rw [Finset.disjoint_left]
  intro t ht_cov ht_unc
  rw [mem_coveredSet_iff] at ht_cov
  rw [mem_uncoveredSet_iff] at ht_unc
  linarith

private lemma covered_union_uncovered_eq_univ {N : ℕ} {pi : Fin N → ℝ}
    (hpi : ∀ t, 0 ≤ pi t) :
    coveredSet pi ∪ uncoveredSet pi = Finset.univ := by
  ext t
  simp only [Finset.mem_union, Finset.mem_univ, iff_true,
    mem_coveredSet_iff, mem_uncoveredSet_iff]
  rcases eq_or_lt_of_le (hpi t) with hzero | hpos
  · exact Or.inr hzero.symm
  · exact Or.inl hpos

private lemma htEstimator_eq_covered_sum {N : ℕ} (pi a e : Fin N → ℝ) :
    htEstimator pi a e = ∑ t ∈ coveredSet pi, (a t / pi t) * e t := by
  classical
  unfold htEstimator coveredSet htTerm
  rw [Finset.sum_filter]

private lemma stepExpectedHT_eq_indicator {p e_val : ℝ} :
    stepExpectedHT p e_val = if 0 < p then e_val else 0 := by
  classical
  unfold stepExpectedHT htTerm
  by_cases hpos : 0 < p
  · simp only [hpos, ↓reduceIte]
    have hne : p ≠ 0 := ne_of_gt hpos
    rw [zero_div, zero_mul, mul_zero, add_zero, ← mul_assoc, mul_one_div_cancel hne, one_mul]
  · simp only [hpos, ↓reduceIte]
    ring

/-- **Priced Audit Covered/Uncovered Split & Horvitz–Thompson Expectation**:
for any prefix of `N` locked predictions with `0 ≤ pi t` and `e t ∈ [0, 1]`:
1. `totalError e = coveredError pi e + uncoveredError pi e`,
2. the Horvitz–Thompson estimator satisfies `htEstimator pi a e = ∑_{t : pi t > 0} (a t / pi t) * e t`
   and has exact Bernoulli expectation equal to `coveredError pi e`,
3. the zero-probability uncovered error satisfies `0 ≤ uncoveredError pi e ≤ U_0`. -/
theorem priced_audit_unbiased_covered_split {N : ℕ}
    (pi a e : Fin N → ℝ)
    (hpi : ∀ t, 0 ≤ pi t)
    (he0 : ∀ t, 0 ≤ e t)
    (he1 : ∀ t, e t ≤ 1) :
    totalError e = coveredError pi e + uncoveredError pi e ∧
    htEstimator pi a e = ∑ t ∈ coveredSet pi, (a t / pi t) * e t ∧
    (∑ t : Fin N, stepExpectedHT (pi t) (e t)) = coveredError pi e ∧
    0 ≤ uncoveredError pi e ∧
    uncoveredError pi e ≤ (uncoveredCount pi : ℝ) := by
  have hsplit : totalError e = coveredError pi e + uncoveredError pi e := by
    unfold totalError coveredError uncoveredError
    rw [← Finset.sum_union (covered_uncovered_disjoint pi),
        covered_union_uncovered_eq_univ hpi]
  have hht_eq := htEstimator_eq_covered_sum pi a e
  have hexp : (∑ t : Fin N, stepExpectedHT (pi t) (e t)) = coveredError pi e := by
    classical
    unfold coveredError coveredSet
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    exact stepExpectedHT_eq_indicator
  have hunc0 : 0 ≤ uncoveredError pi e := by
    unfold uncoveredError
    exact Finset.sum_nonneg (fun t _ => he0 t)
  have hunc1 : uncoveredError pi e ≤ (uncoveredCount pi : ℝ) := by
    unfold uncoveredError uncoveredCount
    calc ∑ t ∈ uncoveredSet pi, e t
        ≤ ∑ _t ∈ uncoveredSet pi, (1 : ℝ) := Finset.sum_le_sum (fun t _ => he1 t)
      _ = (uncoveredSet pi).card := by simp
  exact ⟨hsplit, hht_eq, hexp, hunc0, hunc1⟩

/-- **Adaptive Sequential Filtration Horvitz–Thompson Unbiasedness**:
even when sampling probabilities `pi(ω, t)` depend adaptively on the random remaining audit budget
and history `hist t ω` (predictable w.r.t. `F_{t-1}`), the trajectory-averaged Horvitz–Thompson
estimator equals the exact trajectory-averaged covered error on every finite sequential probability
space `(Fin M, w)`. -/
theorem priced_audit_adaptive_ht_unbiased {N M : ℕ}
    (H : Fin N → ℕ)
    (w : Fin M → ℝ)
    (hist : (t : Fin N) → Fin M → Fin (H t))
    (pi_pred e_pred : (t : Fin N) → Fin (H t) → ℝ)
    (a : Fin M → Fin N → ℝ)
    (hcal : ∀ (t : Fin N) (h : Fin (H t)),
      (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h), w ω * a ω t) =
        pi_pred t h * (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h), w ω)) :
    let pi : Fin M → Fin N → ℝ := fun ω t => pi_pred t (hist t ω)
    let e  : Fin M → Fin N → ℝ := fun ω t => e_pred t (hist t ω)
    (∑ ω : Fin M, w ω * htEstimator (pi ω) (a ω) (e ω)) =
      (∑ ω : Fin M, w ω * coveredError (pi ω) (e ω)) := by
  classical
  intro pi e
  have hlhs :
      (∑ ω : Fin M, w ω * htEstimator (pi ω) (a ω) (e ω)) =
        ∑ t : Fin N, ∑ ω : Fin M, w ω * htTerm (pi ω t) (a ω t) (e ω t) := by
    simp only [htEstimator, Finset.mul_sum]
    exact Finset.sum_comm
  have hrhs :
      (∑ ω : Fin M, w ω * coveredError (pi ω) (e ω)) =
        ∑ t : Fin N, ∑ ω : Fin M, w ω * (if 0 < pi ω t then e ω t else 0) := by
    have hcov : ∀ ω : Fin M,
        coveredError (pi ω) (e ω) = ∑ t : Fin N, if 0 < pi ω t then e ω t else 0 := by
      intro ω
      unfold coveredError coveredSet
      rw [Finset.sum_filter]
    simp only [hcov, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlhs, hrhs]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.sum_fiberwise_of_maps_to (g := hist t) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      ← Finset.sum_fiberwise_of_maps_to (g := hist t) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro h _
  have hfib_lhs :
      (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h),
          w ω * htTerm (pi ω t) (a ω t) (e ω t)) =
        (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h),
          w ω * htTerm (pi_pred t h) (a ω t) (e_pred t h)) := by
    apply Finset.sum_congr rfl
    intro ω hω
    have hEq : hist t ω = h := (Finset.mem_filter.mp hω).2
    simp only [pi, e, hEq]
  have hfib_rhs :
      (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h),
          w ω * (if 0 < pi ω t then e ω t else 0)) =
        (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h),
          w ω * (if 0 < pi_pred t h then e_pred t h else 0)) := by
    apply Finset.sum_congr rfl
    intro ω hω
    have hEq : hist t ω = h := (Finset.mem_filter.mp hω).2
    simp only [pi, e, hEq]
  rw [hfib_lhs, hfib_rhs]
  by_cases hpos : 0 < pi_pred t h
  · simp only [htTerm, hpos, ↓reduceIte]
    have hne : pi_pred t h ≠ 0 := ne_of_gt hpos
    have hpull :
        (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h),
            w ω * (a ω t / pi_pred t h * e_pred t h)) =
          (e_pred t h / pi_pred t h) *
            (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h), w ω * a ω t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    rw [hpull, hcal t h]
    have hpull_rhs :
        (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h), w ω * e_pred t h) =
          e_pred t h * (∑ ω ∈ Finset.univ.filter (fun ω => hist t ω = h), w ω) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      ring
    rw [hpull_rhs, ← mul_assoc, div_mul_cancel₀ _ hne]
  · simp only [htTerm, hpos, ↓reduceIte, mul_zero]

/-- **Fail-Closed Priced Audit Conservative Envelope**:
adding the exact uncovered count `U_0 = |{t | pi t = 0}|` yields a guaranteed upper envelope on
cumulative true error that never underestimates due to budget exhaustion, has slack at most `U_0`,
lifts any valid covered-region confidence upper bound `U_cov` to a valid total upper bound, and
is exact whenever full positive coverage holds (`∀ t, 0 < pi t`). -/
theorem priced_audit_fail_closed_envelope {N : ℕ}
    (pi e : Fin N → ℝ)
    (hpi : ∀ t, 0 ≤ pi t)
    (he0 : ∀ t, 0 ≤ e t)
    (he1 : ∀ t, e t ≤ 1) :
    totalError e ≤ conservativeEnvelope pi e ∧
    conservativeEnvelope pi e - totalError e ≤ (uncoveredCount pi : ℝ) ∧
    (∀ U_cov : ℝ, coveredError pi e ≤ U_cov →
      totalError e ≤ failClosedUpper U_cov pi) ∧
    ((∀ t, 0 < pi t) →
      uncoveredCount pi = 0 ∧ conservativeEnvelope pi e = totalError e) := by
  have hbase := priced_audit_unbiased_covered_split pi (fun _ => 0) e hpi he0 he1
  have hsplit := hbase.1
  have hunc0 := hbase.2.2.2.1
  have hunc1 := hbase.2.2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold conservativeEnvelope
    linarith
  · unfold conservativeEnvelope
    linarith
  · intro U_cov hU
    unfold failClosedUpper
    linarith
  · intro hfull
    have hempty : uncoveredSet pi = ∅ := by
      ext t
      simp only [mem_uncoveredSet_iff, Finset.notMem_empty, iff_false]
      exact ne_of_gt (hfull t)
    have hcard : uncoveredCount pi = 0 := by
      unfold uncoveredCount
      rw [hempty, Finset.card_empty]
    have hunc_zero : uncoveredError pi e = 0 := by
      unfold uncoveredError
      rw [hempty, Finset.sum_empty]
    refine ⟨hcard, ?_⟩
    unfold conservativeEnvelope
    rw [hcard, hsplit, hunc_zero]
    simp

/-- **Monotone Safety Under Budget Exhaustion**:
if budget depletion removes positive coverage on additional prefix steps (`∀ t, pi t = 0 → pi' t = 0`),
the fail-closed conservative envelope can only stay equal or increase — losing audit coverage can
never falsely reduce the upper bound. -/
theorem priced_audit_envelope_monotone_in_exhaustion {N : ℕ}
    (pi pi' e : Fin N → ℝ)
    (hpi : ∀ t, 0 ≤ pi t) (hpi' : ∀ t, 0 ≤ pi' t)
    (he1 : ∀ t, e t ≤ 1)
    (hexh : ∀ t, pi t = 0 → pi' t = 0) :
    conservativeEnvelope pi e ≤ conservativeEnvelope pi' e := by
  have hsub_cov : coveredSet pi' ⊆ coveredSet pi := by
    intro t ht
    rw [mem_coveredSet_iff] at ht ⊢
    rcases eq_or_lt_of_le (hpi t) with hz | hpos
    · exfalso
      have hz' := hexh t hz.symm
      linarith
    · exact hpos
  have hsub_unc : uncoveredSet pi ⊆ uncoveredSet pi' := by
    intro t ht
    rw [mem_uncoveredSet_iff] at ht ⊢
    exact hexh t ht
  have hsdiff_eq : coveredSet pi \ coveredSet pi' = uncoveredSet pi' \ uncoveredSet pi := by
    ext t
    simp only [Finset.mem_sdiff, mem_coveredSet_iff, mem_uncoveredSet_iff]
    constructor
    · rintro ⟨hpos, hnotpos'⟩
      refine ⟨?_, ne_of_gt hpos⟩
      rcases eq_or_lt_of_le (hpi' t) with hz' | hpos'
      · exact hz'.symm
      · exact absurd hpos' hnotpos'
    · rintro ⟨hz', hne⟩
      refine ⟨?_, by linarith⟩
      rcases eq_or_lt_of_le (hpi t) with hz | hpos
      · exact absurd hz.symm hne
      · exact hpos
  have hcov_diff :
      coveredError pi e - coveredError pi' e =
        ∑ t ∈ coveredSet pi \ coveredSet pi', e t := by
    unfold coveredError
    rw [← Finset.sum_sdiff hsub_cov]
    ring
  have hcard_diff :
      (uncoveredCount pi' : ℝ) - (uncoveredCount pi : ℝ) =
        ((uncoveredSet pi' \ uncoveredSet pi).card : ℝ) := by
    unfold uncoveredCount
    have hnat : (uncoveredSet pi' \ uncoveredSet pi).card + (uncoveredSet pi).card =
        (uncoveredSet pi').card := Finset.card_sdiff_add_card_eq_card hsub_unc
    have hcast : ((uncoveredSet pi' \ uncoveredSet pi).card : ℝ) + ((uncoveredSet pi).card : ℝ) =
        ((uncoveredSet pi').card : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hle :
      ∑ t ∈ coveredSet pi \ coveredSet pi', e t ≤
        ((uncoveredSet pi' \ uncoveredSet pi).card : ℝ) := by
    rw [hsdiff_eq]
    calc ∑ t ∈ uncoveredSet pi' \ uncoveredSet pi, e t
        ≤ ∑ _t ∈ uncoveredSet pi' \ uncoveredSet pi, (1 : ℝ) :=
          Finset.sum_le_sum (fun t _ => he1 t)
      _ = ((uncoveredSet pi' \ uncoveredSet pi).card : ℝ) := by simp
  unfold conservativeEnvelope
  linarith

/-- **Complete Budget Exhaustion Fail-Closed Behavior**:
if zero budget remains across the entire prefix (`∀ t, pi t = 0`), the Horvitz–Thompson estimator
and covered error are `0`, `uncoveredCount pi = N`, and the fail-closed conservative envelope equals
`N` (reporting a conservative 100% error bound rather than a spurious 0% error). -/
theorem priced_audit_zero_budget_fail_closed {N : ℕ}
    (pi a e : Fin N → ℝ)
    (hzero : ∀ t, pi t = 0) :
    htEstimator pi a e = 0 ∧
    coveredError pi e = 0 ∧
    uncoveredCount pi = N ∧
    conservativeEnvelope pi e = (N : ℝ) := by
  have hcov_empty : coveredSet pi = ∅ := by
    ext t
    simp only [mem_coveredSet_iff, Finset.notMem_empty, iff_false]
    rw [hzero t]
    exact lt_irrefl 0
  have hunc_univ : uncoveredSet pi = Finset.univ := by
    ext t
    simp only [mem_uncoveredSet_iff, Finset.mem_univ, iff_true]
    exact hzero t
  have hht : htEstimator pi a e = 0 := by
    rw [htEstimator_eq_covered_sum, hcov_empty, Finset.sum_empty]
  have hcov : coveredError pi e = 0 := by
    unfold coveredError
    rw [hcov_empty, Finset.sum_empty]
  have hcard : uncoveredCount pi = N := by
    unfold uncoveredCount
    rw [hunc_univ, Finset.card_univ, Fintype.card_fin]
  have henv : conservativeEnvelope pi e = (N : ℝ) := by
    unfold conservativeEnvelope
    rw [hcov, hcard, zero_add]
  exact ⟨hht, hcov, hcard, henv⟩

/-! ## Transitive Kernel Axiom Audit (1:1 Coverage of All Public Theorems) -/

#print axioms binaryTV_eq_abs
#print axioms correlated_ref_blindspot_family
#print axioms correlated_ref_blindspot_0_vs_20
#print axioms correlated_ref_auditor_impossibility
#print axioms locked_context_inversion_exact
#print axioms binary_tv_amplification_bound
#print axioms binary_tv_amplification_tight
#print axioms binary_tv_amplification_est_kernel
#print axioms stratified_locked_error_bound
#print axioms timing_flip_threshold_exact
#print axioms timing_flip_threshold_pos
#print axioms private_timing_beats_both_fixed
#print axioms private_timing_minimax_optimal
#print axioms exposed_timing_loses_advantage
#print axioms priced_audit_unbiased_covered_split
#print axioms priced_audit_adaptive_ht_unbiased
#print axioms priced_audit_fail_closed_envelope
#print axioms priced_audit_envelope_monotone_in_exhaustion
#print axioms priced_audit_zero_budget_fail_closed

end Stage19LV5.AuditAndTiming
