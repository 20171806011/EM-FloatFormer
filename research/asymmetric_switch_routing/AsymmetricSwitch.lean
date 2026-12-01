import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Posterior switching and exact acquisition-level sign flips

The real function q is the posterior expected difference given the encoder's
information. Its integral over a code cell is its probability times its
conditional mean, with zero contribution from null cells. The cluster statistic
is the absolute value of a signed sum with fixed weights.
-/

open MeasureTheory Finset
open scoped ProbabilityTheory

namespace EMFloatFormer.AsymmetricSwitch

section Posterior

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : X → ℝ}

/-- The optimal decoder on a two-cell code, in unnormalized cell integrals. -/
noncomputable def cellGain (μ : Measure X) (q : X → ℝ) (s : Set X) : ℝ :=
  max (∫ x in s, q x ∂μ) 0 + max (∫ x in sᶜ, q x ∂μ) 0

/-- Each cell is dominated by the integral of the pointwise positive part. -/
theorem cell_gain_bound (hq : Integrable q μ) {s : Set X} (hs : MeasurableSet s) :
    cellGain μ q s ≤ ∫ x, max (q x) 0 ∂μ := by
  have hcell (t : Set X) :
      max (∫ x in t, q x ∂μ) 0 ≤ ∫ x in t, max (q x) 0 ∂μ :=
    max_le (integral_mono hq.restrict hq.pos_part.restrict (fun x ↦ le_max_left _ _))
      (integral_nonneg (fun x ↦ le_max_right (q x) 0))
  exact (add_le_add (hcell s) (hcell sᶜ)).trans_eq (integral_add_compl hs hq.pos_part)

/-- The switch bit selecting the strictly positive posterior difference attains the bound. -/
theorem sign_bit_attains (hm : Measurable q) :
    cellGain μ q {x | 0 < q x} = ∫ x, max (q x) 0 ∂μ := by
  let s := {x | 0 < q x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hm
  have hp : 0 ≤ ∫ x in s, q x ∂μ := setIntegral_nonneg hs (fun _ hx ↦ le_of_lt hx)
  have hn : ∫ x in sᶜ, q x ∂μ ≤ 0 :=
    setIntegral_nonpos hs.compl (fun _ hx ↦ le_of_not_gt hx)
  change max (∫ x in s, q x ∂μ) 0 + max (∫ x in sᶜ, q x ∂μ) 0 = _
  rw [max_eq_left hp, max_eq_right hn, add_zero, ← integral_indicator hs]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, max_eq_left (le_of_lt hx)]
  · rw [Set.indicator_of_notMem hx, max_eq_right (le_of_not_gt hx)]

/-- A calibrated decoder stays in both cells if neither signed integral is positive. -/
theorem two_cell_plateau {s : Set X}
    (hs : ∫ x in s, q x ∂μ ≤ 0) (hc : ∫ x in sᶜ, q x ∂μ ≤ 0) :
    cellGain μ q s = 0 := by
  simp [cellGain, max_eq_right hs, max_eq_right hc]

/-- A positive-measure posterior tail is exactly what makes the aligned bit valuable. -/
theorem positive_gain_iff_tail (hq : Integrable q μ) (hm : Measurable q) :
    0 < cellGain μ q {x | 0 < q x} ↔ 0 < μ {x | 0 < q x} := by
  rw [sign_bit_attains hm, integral_pos_iff_support_of_nonneg (fun x ↦ le_max_right (q x) 0)
    hq.pos_part]
  have hsupport : Function.support (fun x ↦ max (q x) 0) = {x | 0 < q x} := by
    ext x
    change (max (q x) 0 ≠ 0) ↔ 0 < q x
    by_cases h : 0 < q x
    · simp [max_eq_left h.le, h.ne', h]
    · simp [max_eq_right (le_of_not_gt h), h]
  rw [hsupport]

/-- Switching on the given set adds exactly its (strictly negative) cell integral. -/
theorem mismatched_switch_loss {s : Set X} (hs : MeasurableSet s)
    (base mass avg : ℝ) (hm : 0 < mass) (ha : avg < 0)
    (hcell : (∫ x in s, q x ∂μ) = mass * avg) :
    base + (∫ x, s.indicator q x ∂μ) < base := by
  rw [integral_indicator hs, hcell]
  linarith [mul_neg_of_pos_of_neg hm ha]

/-- The half-normal cell shift can be substituted for h, without dividing by cell mass. -/
theorem median_plateau (δ h p : ℝ) (hh : 0 ≤ h) (hm : h ≤ δ) (hp : 0 ≤ p) :
    max (p * (-δ + h)) 0 + max (p * (-δ - h)) 0 = 0 := by
  have hu : p * (-δ + h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
  have hl : p * (-δ - h) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
  simp [max_eq_right hu, max_eq_right hl]

/-- Variance of the actual random-variable difference, with equal marginal variances. -/
theorem correlated_difference_variance [IsProbabilityMeasure μ] {u v : X → ℝ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (ρ σ : ℝ)
    (h₁ : Var[u; μ] = σ ^ 2) (h₂ : Var[v; μ] = σ ^ 2)
    (hc : cov[v, u; μ] = ρ * σ ^ 2) :
    Var[v - u; μ] = 2 * (1 - ρ) * σ ^ 2 := by
  rw [ProbabilityTheory.variance_sub hv hu, h₁, h₂, hc]
  ring

end Posterior

section Flips

variable {ι : Type*}

/-- Enumerate the negative index set. With nonnegative magnitudes a, a subset r
gives signed sum M - 2 * sum(r); inclusion of threshold ties is deliberate. -/
noncomputable def flipTail (s : Finset ι) (a : ι → ℝ) (t : ℝ) : Finset (Finset ι) :=
  s.powerset.filter fun r ↦ t ≤ |(∑ i ∈ s, a i) - 2 * (∑ i ∈ r, a i)|

/-- All observations with threshold at most the maximum retain both extreme assignments. -/
theorem two_extreme_assignments (s : Finset ι) (a : ι → ℝ) (t : ℝ)
    (ht : t ≤ ∑ i ∈ s, a i) :
    ∅ ∈ flipTail s a t ∧ s ∈ flipTail s a t := by
  have hu := ht.trans (le_abs_self (∑ i ∈ s, a i))
  have hn : (∑ i ∈ s, a i) - 2 * (∑ i ∈ s, a i) = -(∑ i ∈ s, a i) := by ring
  simp [flipTail, hn, hu]

/-- Before division by 2^G the two-sided numerator is at least two, for G positive. -/
theorem flip_count_floor (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (t : ℝ)
    (ht : t ≤ ∑ i ∈ s, a i) : 2 ≤ (flipTail s a t).card := by
  obtain ⟨h₀, h₁⟩ := two_extreme_assignments s a t ht
  exact Finset.one_lt_card.mpr ⟨∅, h₀, s, h₁, Ne.symm hs.ne_empty⟩

/-- At the maximum, strict positive magnitudes permit exactly the two constant signs. -/
theorem flip_max_assignments [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) :
    flipTail s a (∑ i ∈ s, a i) = {∅, s} := by
  obtain ⟨h₀, h₁⟩ := two_extreme_assignments s a _ (le_refl _)
  ext r
  constructor
  · intro hr
    by_contra hn
    have hn' : r ≠ ∅ ∧ r ≠ s := by simpa using hn
    obtain ⟨hsub, htail⟩ := Finset.mem_filter.mp hr
    have hrs := Finset.mem_powerset.mp hsub
    have hp : 0 < ∑ i ∈ r, a i :=
      Finset.sum_pos (fun i hi ↦ ha i (hrs hi)) (Finset.nonempty_iff_ne_empty.mpr hn'.1)
    have hd : (s \ r).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun h ↦ hn'.2 (Finset.Subset.antisymm hrs h))
    have hdpos : 0 < ∑ i ∈ s \ r, a i :=
      Finset.sum_pos (fun i hi ↦ ha i (Finset.mem_sdiff.mp hi).1) hd
    have he := Finset.sum_sdiff hrs (f := a)
    have hl : |(∑ i ∈ s, a i) - 2 * (∑ i ∈ r, a i)| < ∑ i ∈ s, a i :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge htail) hl
  · simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (fun h : r = ∅ ∨ r = s ↦ h.elim (fun e ↦ e ▸ h₀) (fun e ↦ e ▸ h₁))

/-- If the resolution is coarser than the first Holm gate, every arm fails it.
Here G = n+1. The raw p-value is the cardinality divided by all 2^G flips. -/
theorem holm_resolution_impossible (s : Finset ι) (hs : s.Nonempty) (n : ℕ)
    (hg : s.card = n + 1) (a : ι → ℝ) (t : ℝ) (ht : t ≤ ∑ i ∈ s, a i)
    (K α : ℝ) (hK : 0 < K) (hα : 0 < α) (hres : (2:ℝ)^n < K / α) :
    α / K < ((flipTail s a t).card : ℝ) / (2:ℝ)^s.card := by
  have hc : (2 : ℝ) ≤ (flipTail s a t).card := by exact_mod_cast flip_count_floor s hs a t ht
  have h := (lt_div_iff₀ hα).mp hres
  rw [hg, pow_succ]
  apply (div_lt_div_iff₀ hK (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hc hK.le]

/-- An integer implementation of the two-sided numerator for concrete witnesses.
Each node branches on the next independent sign; repeated totals retain multiplicity. -/
def countIntegerFlips : List ℤ → ℤ → ℤ → ℕ
  | [], t, u => if t ≤ |u| then 1 else 0
  | x :: xs, t, u => countIntegerFlips xs t (u+x) + countIntegerFlips xs t (u-x)

set_option maxRecDepth 4096 in
theorem nine_cluster_counts :
    countIntegerFlips (List.replicate 9 1) 9 0 = 2 ∧
    countIntegerFlips (0 :: List.replicate 8 1) 8 0 = 4 ∧
    countIntegerFlips (1 :: List.replicate 8 2) 15 0 = 4 ∧
    countIntegerFlips (List.replicate 9 1) 7 0 = 20 ∧
    countIntegerFlips [11,12,13,14,15,16,17,18,19] 105 0 = 12 := by decide

theorem nine_cluster_first_gate :
    6 * (2 / 512 : ℚ) < 1/20 ∧ 6 * (4 / 512 : ℚ) < 1/20 ∧
    1/20 < 6 * (12 / 512 : ℚ) ∧ 1/20 < 6 * (20 / 512 : ℚ) := by norm_num

end Flips

section Weighting

variable {ι : Type*}

/-- Independent-cluster SNR (squared signal divided by variance) in cross-multiplied form. -/
theorem weighted_signal_bound (s : Finset ι) (w m v : ι → ℝ) (hv : ∀ i ∈ s, 0 < v i) :
    (∑ i ∈ s, w i * m i)^2 ≤ (∑ i ∈ s, (w i)^2 * v i) * ∑ i ∈ s, (m i)^2 / v i := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i hi ↦ mul_nonneg (sq_nonneg _) (hv i hi).le
  · exact fun i hi ↦ div_nonneg (sq_nonneg _) (hv i hi).le
  · intro i hi
    apply le_of_eq
    field_simp [(hv i hi).ne']

/-- The oracle weights m_i/v_i simultaneously attain the same squared-SNR bound. -/
theorem inverse_variance_attains (s : Finset ι) (m v : ι → ℝ) (hv : ∀ i ∈ s, 0 < v i) :
    (∑ i ∈ s, m i / v i * m i)^2 =
      (∑ i ∈ s, (m i / v i)^2 * v i) * ∑ i ∈ s, (m i)^2 / v i := by
  have h₁ : (∑ i ∈ s, m i / v i * m i) = ∑ i ∈ s, (m i)^2 / v i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₂ : (∑ i ∈ s, (m i / v i)^2 * v i) = ∑ i ∈ s, (m i)^2 / v i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [(hv i hi).ne']
  rw [h₁, h₂, pow_two]

end Weighting

#print axioms cell_gain_bound
#print axioms sign_bit_attains
#print axioms two_cell_plateau
#print axioms positive_gain_iff_tail
#print axioms mismatched_switch_loss
#print axioms median_plateau
#print axioms correlated_difference_variance
#print axioms two_extreme_assignments
#print axioms flip_count_floor
#print axioms flip_max_assignments
#print axioms holm_resolution_impossible
#print axioms nine_cluster_counts
#print axioms nine_cluster_first_gate
#print axioms weighted_signal_bound
#print axioms inverse_variance_attains

end EMFloatFormer.AsymmetricSwitch
