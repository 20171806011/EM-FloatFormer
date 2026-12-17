import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace M2PieceBudget
open scoped BigOperators
open MeasureTheory

/-- This tangent underestimator is global: positive slopes exceeding 1 are allowed. -/
theorem global_tangent {k : ℝ} (hk : 0 < k) : 3-2*k ≤ k⁻¹^2 := by
  calc
    3-2*k ≤ 1/(k^2) := by
      apply (le_div_iff₀ (sq_pos_of_pos hk)).mpr
      have hh := mul_nonneg (sq_nonneg (k-1)) (show 0 ≤ 2*k+1 by positivity)
      linarith only [hh, show (k-1)^2*(2*k+1) = 1-(3-2*k)*k^2 by ring]
    _ = k⁻¹^2 := by rw [one_div, inv_pow]

/-- The variance floor on the kept intervals is governed by the total variation,
not by any individual upper bound on the slopes. -/
theorem surviving_sum {ι : Type*} (s H : Finset ι) (hs : H ⊆ s) (len k : ι → ℝ)
    (hlen : ∀ j ∈ s, 0 ≤ len j) (hk : ∀ j ∈ s, 0 ≤ k j)
    (hh : ∀ j ∈ H, 0 < k j) :
    3-(3*(1-∑ j ∈ H, len j))-2*(∑ j ∈ s, len j*k j) ≤
      ∑ j ∈ H, len j*(k j)⁻¹^2 := by
  have ht : (∑ j ∈ H, len j) * 3 - 2*(∑ j ∈ H, len j*k j) ≤
      ∑ j ∈ H, len j*(k j)⁻¹^2 := by
    calc
      _ = ∑ j ∈ H, len j*(3-2*k j) := by
        simp_rw [mul_sub, ← mul_assoc, mul_comm (len _) 2, mul_assoc, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (global_tangent (hh j hj)) (hlen j (hs hj))
  have hvar : (∑ j ∈ H, len j*k j) ≤ ∑ j ∈ s, len j*k j :=
    Finset.sum_le_sum_of_subset_of_nonneg hs fun j hj _ => mul_nonneg (hlen j hj) (hk j hj)
  linarith

/-- Above lemma packaged with named total time and missing mass, and no sign
condition on the expression after filtering. -/
theorem conditional_floor {L D V R X : ℝ} (hD : 0 ≤ D)
    (h : 3-3*L-2*V ≤ R) (hnoise : X = D*R) :
    D*(3-3*L-2*V) ≤ X := by rw [hnoise]; exact mul_le_mul_of_nonneg_left h hD

/-- The weighted expected variation condition suffices even when some messages
exceed unit total variation. E_i is the average square gain of the anchor,
P_i its loss on discarded low pieces, V_i its weighted variation cost. -/
theorem average_floor {D E_i P_i V_i X h p ν : ℝ}
    (hanchor : D-h ≤ E_i) (hdiscard : P_i ≤ 9*p)
    (hvar : V_i ≤ D+ν) (hbound : 3*E_i-3*P_i-2*V_i ≤ X) :
    D-3*h-27*p-2*ν ≤ X := by linarith

theorem anchor_weighted_variation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (d₀ d V : α → ℝ) (hh : ∀ᵐ a ∂μ, 0 ≤ d₀ a ∧ d₀ a ≤ d a ∧ 0 ≤ V a)
    (hi : Integrable (fun a => (d₀ a)^2*V a) μ)
    (hi' : Integrable (fun a => (d a)^2*V a) μ) :
    (∫ a, (d₀ a)^2*V a ∂μ) ≤ ∫ a, (d a)^2*V a ∂μ := by
  apply integral_mono_ae hi hi'
  filter_upwards [hh] with a ha
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.1 ha.2.1 2) ha.2.2

/-- Analytic bootstrap after replacing P by a fifth root b and x by a fifth root y.
This is the whole scalar inequality rather than the individual exponents alone. -/
theorem radius_bootstrap {b U V : ℝ} (hb : 0 ≤ b) (hU : 0 ≤ U)
    (budget : b^10 ≤ U + V*b^6) : b^10 ≤ 2*U ∨ b^4 ≤ 2*V := by
  by_cases h : b^10 ≤ 2*U
  · exact Or.inl h
  · right
    have hb' : 0 < b := by
      by_contra! h0
      have hzero : b = 0 := le_antisymm h0 hb
      subst b
      exact h (by simpa using (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hU))
    apply le_of_mul_le_mul_right _ (show 0 < b^6 by positivity)
    rw [show b^4 * b^6 = b^10 by rw [← pow_add]]
    linarith only [budget, not_le.mp h, mul_assoc (2:ℝ) V (b^6)]

/-- For an increasing physical direction the signed variation telescopes;
decreasing directions are handled by negating the direction. -/
theorem monotone_variation (f : ℕ → ℝ) (hf : Monotone f) (n : ℕ) (h₀ : 0 ≤ f 0)
    (hn : f n ≤ 1) : (∑ i ∈ Finset.range n, |f (i+1)-f i|) ≤ 1 := by
  have eq : ∀ j : ℕ, (∑ i ∈ Finset.range j, |f (i+1)-f i|) = f j-f 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, abs_of_nonneg (sub_nonneg.mpr (hf (by omega)))]
      ring
  rw [eq]
  linarith

theorem exponents :
    ((-24640 : ℚ)-2*44+32768-92 : ℚ)=7948 ∧
    (-24640 : ℚ)-2*44+32768+(576-16384-92)/2=90 ∧
    (2*4417 : ℚ)-((3:ℚ)/2)*16428=576-16384 ∧
    (-24640 : ℚ)-4+32768-576-4417=3131 ∧
    (3131 : ℚ)/5-576=251/5 ∧
    (251 : ℚ)/4>44 ∧
    (32856 : ℚ)-24640*((4:ℚ)/3)=8/3 ∧
    ((4:ℚ)/3)*24640-32768=16384/192 ∧
    ((3:ℚ)/2+1/256)/2=385/512 := by norm_num

end M2PieceBudget
#print axioms M2PieceBudget.global_tangent
#print axioms M2PieceBudget.surviving_sum
#print axioms M2PieceBudget.conditional_floor
#print axioms M2PieceBudget.average_floor
#print axioms M2PieceBudget.anchor_weighted_variation
#print axioms M2PieceBudget.radius_bootstrap
#print axioms M2PieceBudget.monotone_variation
#print axioms M2PieceBudget.exponents
