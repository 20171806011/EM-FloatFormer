import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite symmetry and probability kernels for post-conflict re-locking and lifetime gating.
Set `G = Fin L → ZMod 4` and take a constant shift for the blind QPSK word likelihood.
Integrals in the gate theorems are over the calibration experiment at a fixed correlation. -/

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace PostConflictLifetime

/-- Summing the conditional likelihood over equiprobable latent words erases the gauge. -/
theorem blind_shift_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (shift : G) (kernel shifted : G → ℝ) (h : ∀ s, shifted s = kernel (s + shift)) :
    (∑ s, shifted s) = ∑ s, kernel s := by
  let e : G ≃ G := { toFun := (· + shift), invFun := (· - shift),
                      left_inv := by intro s; simp, right_inv := by intro s; simp }
  exact Fintype.sum_equiv e shifted kernel h

/-- A weight-preserving permutation which flips a bit gives exactly half the total mass. -/
theorem flipped_posterior_half {A : Type*} [Fintype A] (e : Equiv.Perm A)
    (w : A → ℝ) (b : A → Bool) (hw : ∀ x, w (e x) = w x)
    (hb : ∀ x, b (e x) = !(b x)) :
    (∑ x, if b x then w x else 0) = (∑ x, w x) / 2 := by
  have heq : (∑ x, if b x then 0 else w x) = ∑ x, if b x then w x else 0 := by
    apply Fintype.sum_equiv e
    intro x
    rw [hw, hb]
    cases b x <;> rfl
  have hadd : (∑ x, if b x then w x else 0) + (∑ x, if b x then 0 else w x) =
      ∑ x, w x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    cases b x <;> simp
  linarith

/-- If posterior mass on each bit value is one half, any randomized prediction errs half the time. -/
theorem blind_bit_error (total chooseOne : ℝ) (ht : 0 < total) :
    ((total / 2) * chooseOne + (total / 2) * (1 - chooseOne)) / total = 1 / 2 := by
  field_simp
  ring

/-- Per-bit log loss of a balanced posterior, for interior forecasts. Endpoint losses are
infinite in the extended-real log-score convention used in the paper. -/
theorem blind_bit_log_floor (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    Real.log 2 ≤ -(Real.log p + Real.log (1 - p)) / 2 := by
  have ha := Real.log_le_sub_one_of_pos (x := 2 * p) (by positivity)
  have hb := Real.log_le_sub_one_of_pos (x := 2 * (1 - p)) (by positivity)
  rw [Real.log_mul (by norm_num) hp.ne'] at ha
  rw [Real.log_mul (by norm_num) (by linarith)] at hb
  linarith

/-- Relative transitions keep their values under every common unit phase. -/
theorem differential_invariant (u s t : ℂ) (hu : u * conj u = 1) :
    (u * s) * conj (u * t) = s * conj t := by
  rw [map_mul]
  calc u * s * (conj u * conj t) = (u * conj u) * (s * conj t) := by ring
       _ = _ := by rw [hu, one_mul]

/-- All four roots of a nonzero fourth power, with the degenerate zero case included. -/
theorem fourth_power_orbit (z w : ℂ) (h : w ^ 4 = z ^ 4) :
    w = z ∨ w = -z ∨ w = Complex.I * z ∨ w = -(Complex.I * z) := by
  have hsq : (w ^ 2) ^ 2 = (z ^ 2) ^ 2 := by simpa [← pow_mul] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hplus | hminus
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hplus with hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
  · have hi : w ^ 2 = (Complex.I * z) ^ 2 := by
      rw [mul_pow, Complex.I_sq, neg_one_mul]
      exact hminus
    exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp hi))

/-- The open sector of half-angle π/4 contains at most one fourth root. -/
theorem pilot_sector_unique (z w pilot : ℂ) (hpow : w ^ 4 = z ^ 4)
    (hz : |(z * conj pilot).im| < (z * conj pilot).re)
    (hw : |(w * conj pilot).im| < (w * conj pilot).re) : w = z := by
  rcases fourth_power_orbit z w hpow with h | h | h | h
  · exact h
  all_goals subst w
  all_goals
    simp only [neg_mul, mul_assoc, Complex.neg_im, Complex.neg_re, Complex.I_mul_re,
      Complex.I_mul_im, abs_neg, neg_neg] at hw
    obtain ⟨hz₁, hz₂⟩ := abs_lt.mp hz
    obtain ⟨hw₁, hw₂⟩ := abs_lt.mp hw
    linarith

/-- A positive real inner product labels a half-plane and can accept two distinct roots. -/
theorem halfplane_ambiguous :
    (1 : ℂ) ^ 4 = Complex.I ^ 4 ∧ (1 : ℂ) ≠ Complex.I ∧
    0 < ((1 : ℂ) * conj (1 + Complex.I)).re ∧
    0 < (Complex.I * conj (1 + Complex.I)).re := by
  norm_num [Complex.ext_iff, Complex.mul_re, Complex.I_pow_four]

/-- Unit-phase changes preserve the full energy law in circular additive noise. -/
theorem energy_bin_rotation (P : Measure ℂ) (u z : ℂ) (hu : ‖u‖ = 1)
    (hinv : P.map (fun n : ℂ => u * n) = P) (bin : Set ℝ) (hb : MeasurableSet bin) :
    P {n : ℂ | ‖u * z + n‖ ^ 2 ∈ bin} = P {n : ℂ | ‖z + n‖ ^ 2 ∈ bin} := by
  let A := {n : ℂ | ‖u * z + n‖ ^ 2 ∈ bin}
  have hm : MeasurableSet A :=
    hb.preimage (by fun_prop : Measurable (fun n : ℂ => ‖u * z + n‖ ^ 2))
  have hc := Measure.measure_preimage_of_map_eq_self hinv (by fun_prop) hm.nullMeasurableSet
  have heq : (fun n : ℂ => u * n) ⁻¹' A = {n : ℂ | ‖z + n‖ ^ 2 ∈ bin} := by
    ext n
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq, ← mul_add, norm_mul, hu, one_mul]
  rw [heq] at hc
  exact hc.symm

/-- If each conditional radial channel is state-independent and noises are conditionally
independent, even the paired energy-bin distribution is independent of the hidden coupling. -/
theorem constant_radial_mixture {A : Type*} [Fintype A] (w left right : A → ℝ)
    (u v : ℝ) (hw : ∑ x, w x = 1) (hl : ∀ x, left x = u) (hr : ∀ x, right x = v) :
    (∑ x, w x * (left x * right x)) = u * v := by
  simp_rw [hl, hr]
  rw [← Finset.sum_mul, hw, one_mul]

/-- One draw of the tie-adjusted Mann–Whitney score. -/
noncomputable def rankCredit (u v : ℝ) : ℝ :=
  if v < u then 1 else if u < v then 0 else 1 / 2

/-- Tie-aware AUC of iid draws from any finite score distribution. -/
theorem exchangeable_auc {A : Type*} [Fintype A] (w score : A → ℝ) (hw : ∑ a, w a = 1) :
    (∑ a, ∑ b, w a * w b * rankCredit (score a) (score b)) = 1 / 2 := by
  have hswap (u v : ℝ) : rankCredit u v + rankCredit v u = 1 := by
    rcases lt_trichotomy u v with h | h | h
    · simp [rankCredit, h, not_lt.mpr h.le]
    · simp [rankCredit, h]
      norm_num
    · simp [rankCredit, h, not_lt.mpr h.le]
  have heq : (∑ a, ∑ b, w a * w b * rankCredit (score a) (score b)) =
      ∑ a, ∑ b, w a * w b * rankCredit (score b) (score a) := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm (w _) (w _)]
  have hadd : (∑ a, ∑ b, w a * w b * rankCredit (score a) (score b)) +
      (∑ a, ∑ b, w a * w b * rankCredit (score b) (score a)) = 1 := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hswap, mul_one]
    simp_rw [← Finset.mul_sum, hw, mul_one]
    exact hw
  linarith

section Gate
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Strict activation and an inclusive error-tail event handle atoms at the threshold. -/
theorem expired_activation_bound (score : Ω → ℝ) (ρ r ε η : ℝ)
    (hstale : ρ ≤ r) (htail : P.real {x | ε ≤ |score x - ρ|} ≤ η) :
    P.real {x | r + ε < score x} ≤ η := by
  refine (measureReal_mono ?_).trans htail
  intro x hx
  change r + ε < score x at hx
  change ε ≤ |score x - ρ|
  exact le_trans (by linarith : ε ≤ score x - ρ) (le_abs_self _)

/-- The inclusive capture margin yields a high activation probability under the same tail. -/
theorem active_activation_bound (score : Ω → ℝ) (hs : Measurable score) (ρ r ε η : ℝ)
    (hfresh : r + 2 * ε ≤ ρ) (htail : P.real {x | ε ≤ |score x - ρ|} ≤ η) :
    1 - η ≤ P.real {x | r + ε < score x} := by
  have hm : MeasurableSet {x | r + ε < score x} := measurableSet_lt measurable_const hs
  have hsub : {x | r + ε < score x}ᶜ ⊆ {x | ε ≤ |score x - ρ|} := by
    intro x hx
    change ¬r + ε < score x at hx
    change ε ≤ |score x - ρ|
    exact le_trans (by linarith : ε ≤ -(score x - ρ)) (neg_le_abs _)
  have hc := (measureReal_mono (μ := P) hsub).trans htail
  rw [probReal_compl_eq_one_sub hm] at hc
  linarith

/-- Uniform stale-regime expected shortfall, accounting for the most negative correlation −1. -/
theorem expired_gain_integral (score : Ω → ℝ) (hs : Measurable score) (ρ r ε η α δ : ℝ)
    (hmin : -1 ≤ ρ) (hstale : ρ ≤ r) (ha : 0 ≤ α) (he : 0 ≤ η)
    (htail : P.real {x | ε ≤ |score x - ρ|} ≤ η)
    (hcap : η * (α * (1 + r)) ≤ δ) :
    -δ ≤ ∫ x, {x | r + ε < score x}.indicator (fun _ => α * (ρ - r)) x ∂P := by
  rw [integral_indicator_const _ (measurableSet_lt measurable_const hs), smul_eq_mul]
  have hp := expired_activation_bound P score ρ r ε η hstale htail
  have hg : α * (ρ - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (by linarith)
  have hlimit : -(α * (1 + r)) ≤ α * (ρ - r) := by nlinarith [mul_nonneg ha (by linarith : 0 ≤ ρ + 1)]
  calc -δ ≤ η * (-(α * (1 + r))) := by linarith
       _ ≤ η * (α * (ρ - r)) := mul_le_mul_of_nonneg_left hlimit he
       _ ≤ _ := mul_le_mul_of_nonpos_right hp hg

/-- A positive gain is captured with the same multiplicative guarantee as activation. -/
theorem active_gain_integral (score : Ω → ℝ) (hs : Measurable score) (ρ r ε η α : ℝ)
    (hfresh : r + 2 * ε ≤ ρ) (he : 0 ≤ ε) (ha : 0 ≤ α)
    (htail : P.real {x | ε ≤ |score x - ρ|} ≤ η) :
    (1 - η) * (α * (ρ - r)) ≤
      ∫ x, {x | r + ε < score x}.indicator (fun _ => α * (ρ - r)) x ∂P := by
  rw [integral_indicator_const _ (measurableSet_lt measurable_const hs), smul_eq_mul]
  apply mul_le_mul_of_nonneg_right (active_activation_bound P score hs ρ r ε η hfresh htail)
  exact mul_nonneg ha (by linarith)

end Gate

#print axioms blind_shift_sum
#print axioms flipped_posterior_half
#print axioms blind_bit_error
#print axioms blind_bit_log_floor
#print axioms differential_invariant
#print axioms fourth_power_orbit
#print axioms pilot_sector_unique
#print axioms halfplane_ambiguous
#print axioms energy_bin_rotation
#print axioms constant_radial_mixture
#print axioms exchangeable_auc
#print axioms expired_activation_bound
#print axioms active_activation_bound
#print axioms expired_gain_integral
#print axioms active_gain_integral

end PostConflictLifetime
