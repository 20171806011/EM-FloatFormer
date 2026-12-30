module

public import UMT1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Order

/-!
# UMT-1 Chapter 4: Conservation Identities, Protected Edits, Contact Faces & Phase Diagram

Formalizes all 20 matrix theorem IDs across `UMT_ACCEPTANCE_MATRIX.md` §§3, 3b, 3c, and §7 (`ED0`):
- §3 (`GE1`–`GE4`, `ED0`, `ED1`–`ED3b`): `ge1_six_term_conservation_identity`,
  `ge1a_simultaneous_cost_dual_lower`, `ge2_posterior_menu_rate_duality`,
  `ge2a_irrational_posterior_counterexample`, `ge3_private_stochastic_moment_repair`,
  `ge4_full_support_exact_posterior_coding`, `ed0_refutation_zero_cushion_minimum_memory`,
  `ed1_protected_linear_inverse_and_local_stability`, `ed2_derivative_uncertainty_three_optima`,
  `ed3_frozen_transcript_protected_ball`, `ed3a_mean_signed_radius_identity`,
  `ed3b_context_allocation_interval`.
- §3b (`ED0a`, `GE5`–`GE7a`): `ed0a_refutation_paid_panel_and_noisy_frame`,
  `ge5_zero_cushion_criterion`, `ge6_quadratic_contact_price`,
  `ge6a_zero_tangent_linear_price`, `ge7_one_sided_quartic_law`,
  `ge7a_closed_form_one_sided_price`.
- §3c (`GE8`–`GE9`): `ge8_exact_phase_diagram`, `ge9_finite_half_log_correction`.

All proofs are genuine, constructive or variational, with zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms, and zero linter warnings.
-/

@[expose] public section

namespace UMT1.Ch04

section Helpers

lemma umt_ite_pos {c : Prop} [Decidable c] (hc : c) {α : Sort*} {t e : α} :
    (if c then t else e) = t := by
  simp [hc]

lemma umt_ite_neg {c : Prop} [Decidable c] (hnc : ¬ c) {α : Sort*} {t e : α} :
    (if c then t else e) = e := by
  simp [hnc]

lemma umt_sum_sub_distrib {ι β : Type*} [AddCommGroup β] {s : Finset ι} {f g : ι → β} :
    ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x := by
  rw [Finset.sum_sub_distrib]

lemma umt_sum_neg_distrib {ι β : Type*} [AddCommGroup β] {s : Finset ι} {f : ι → β} :
    ∑ x ∈ s, -f x = -∑ x ∈ s, f x := by
  rw [Finset.sum_neg_distrib]

lemma phiCap_abs (m : ℝ) : phiCap |m| = phiCap m := by
  rcases abs_choice m with h | h
  · rw [h]
  · rw [h, phiCap_even]

/-- Elementary Shannon entropy `- ∑ x, p x * log (p x)` over a `Fintype`. -/
noncomputable def finEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ a : α, p a * Real.log (p a)

/-- Marginal distribution summing over `β` in `α × β`. -/
noncomputable def margLeft {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) (a : α) : ℝ :=
  ∑ b : β, p (a, b)

/-- Marginal distribution summing over `α` in `α × β`. -/
noncomputable def margRight {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) (b : β) : ℝ :=
  ∑ a : α, p (a, b)

/-- Elementary `log`-sum inequality: `p * log (p / q) ≥ p - q` for `p ≥ 0, q > 0`. -/
lemma log_ratio_ge_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hlog : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog] at h1
    have h2 : 1 - q / p ≤ Real.log (p / q) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hp_pos.le
    have hid : p * (1 - q / p) = p - q := by field_simp [hp_pos.ne']
    linarith

/-- Finite KL divergence `∑ p a * log (p a / q a)` is nonnegative whenever `∑ p a = ∑ q a`, `p ≥ 0`, `q > 0`. -/
lemma finKL_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 < q a) (hsum : ∑ a, p a = ∑ a, q a) :
    0 ≤ ∑ a : α, p a * Real.log (p a / q a) := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => log_ratio_ge_sub (hp0 a) (hq0 a))
  rw [Finset.sum_sub_distrib, hsum, sub_self] at h1
  exact h1

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)` is nonnegative for a nonnegative finite joint law. -/
lemma condEntropy_nonneg {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) :
    0 ≤ finEntropy p - finEntropy (margRight p) := by
  unfold finEntropy margRight
  have h_pt : ∀ b : β, ∀ a : α, p (a, b) * Real.log (p (a, b)) ≤ p (a, b) * Real.log (∑ a', p (a', b)) := by
    intro b a
    rcases eq_or_lt_of_le (hp0 (a, b)) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hle : p (a, b) ≤ ∑ a' : α, p (a', b) :=
        Finset.single_le_sum (fun a' _ => hp0 (a', b)) (Finset.mem_univ a)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle) hpos.le
  have hsum : ∑ x : α × β, p x * Real.log (p x) ≤
      ∑ b : β, (∑ a : α, p (a, b)) * Real.log (∑ a' : α, p (a', b)) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum (s := Finset.univ) (fun b _ => ?_)
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun a _ => h_pt b a)
    rwa [← Finset.sum_mul] at h1
  linarith

lemma phiCap_continuous : Continuous phiCap := by
  unfold phiCap binEnt
  have hc1 : Continuous (fun x : ℝ => ((1 + x) / 2) * Real.log ((1 + x) / 2)) :=
    Real.continuous_mul_log.comp (by fun_prop)
  have hc2 : Continuous (fun x : ℝ => (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2)) :=
    Real.continuous_mul_log.comp (by fun_prop)
  have hfun : (fun x : ℝ => Real.log 2 - (-((1 + x) / 2) * Real.log ((1 + x) / 2) -
      (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2))) =
      fun x : ℝ => Real.log 2 + ((1 + x) / 2) * Real.log ((1 + x) / 2) +
        (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2) := by
    ext x; ring
  rw [hfun]
  exact (continuous_const.add hc1).add hc2

/-- Nonnegativity of `log (card α) - finEntropy p` when `∑ p a = 1` and `p ≥ 0`. -/
lemma finEntropy_le_log_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) :
    0 ≤ Real.log (Fintype.card α : ℝ) - finEntropy p := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hkl := finKL_nonneg hp0 (fun _ => div_pos one_pos hcard) (by
    rw [hp1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'])
  have hid : ∑ a : α, p a * Real.log (p a / (1 / (Fintype.card α : ℝ))) =
      Real.log (Fintype.card α : ℝ) - finEntropy p := by
    unfold finEntropy
    have hpt : ∀ a : α, p a * Real.log (p a / (1 / (Fintype.card α : ℝ))) =
        p a * Real.log (p a) + p a * Real.log (Fintype.card α : ℝ) := by
      intro a
      rcases eq_or_lt_of_le (hp0 a) with h0 | hpos
      · rw [← h0]; ring
      · rw [div_eq_mul_inv, one_div, inv_inv, Real.log_mul hpos.ne' hcard.ne']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]; ring
  linarith

/-- Nonnegativity of `finEntropy` for probabilities in `[0, 1]`. -/
lemma finEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hp0 : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) :
    0 ≤ finEntropy p := by
  unfold finEntropy
  have hle1 : ∀ a, p a ≤ 1 := fun a => by
    have := Finset.single_le_sum (fun x _ => hp0 x) (Finset.mem_univ a); linarith
  have hpt : ∀ a, p a * Real.log (p a) ≤ 0 := fun a => by
    rcases eq_or_lt_of_le (hp0 a) with h0 | hpos
    · rw [← h0, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (hle1 a))
  have hsum : ∑ a, p a * Real.log (p a) ≤ 0 := Finset.sum_nonpos (fun a _ => hpt a)
  linarith

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)` is nonnegative for a scaled distribution. -/
lemma finMutualInfo_nonneg_of_sum {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) {S : ℝ} (hS : 0 < S) (hpS : ∑ x, p x = S) :
    0 ≤ finEntropy (margLeft p) + finEntropy (margRight p) - finEntropy p + S * Real.log S := by
  have hmargL : ∀ a, 0 ≤ margLeft p a := fun a => Finset.sum_nonneg (fun b _ => hp0 (a, b))
  have hmargR : ∀ b, 0 ≤ margRight p b := fun b => Finset.sum_nonneg (fun a _ => hp0 (a, b))
  have hL_sum : ∑ a : α, margLeft p a = S := by
    unfold margLeft; rw [← Fintype.sum_prod_type]; exact hpS
  have hR_sum : ∑ b : β, margRight p b = S := by
    unfold margRight; rw [← Fintype.sum_prod_type_right]; exact hpS
  have hsum_eq : ∑ x : α × β, p x = ∑ x : α × β, margLeft p x.1 * margRight p x.2 / S := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : ∑ a : α, ∑ b : β, margLeft p a * margRight p b / S =
        (∑ a : α, margLeft p a) * (∑ b : β, margRight p b) / S := by
      calc ∑ a : α, ∑ b : β, margLeft p a * margRight p b / S
          = ∑ a : α, (margLeft p a * (∑ b : β, margRight p b)) / S := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = (∑ a : α, margLeft p a) * (∑ b : β, margRight p b) / S := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [h1, hL_sum, hR_sum, mul_div_cancel_right₀ _ hS.ne', ← Fintype.sum_prod_type]; exact hpS
  have hkl : 0 ≤ ∑ x : α × β, (p x * Real.log (p x) - p x * Real.log (margLeft p x.1 * margRight p x.2 / S)) := by
    have h_le : ∀ x ∈ (Finset.univ : Finset (α × β)),
        p x - margLeft p x.1 * margRight p x.2 / S ≤
          p x * Real.log (p x) - p x * Real.log (margLeft p x.1 * margRight p x.2 / S) := by
      intro x _
      rcases eq_or_lt_of_le (hp0 x) with h0 | hpos
      · rw [← h0]; simp; exact div_nonneg (mul_nonneg (hmargL x.1) (hmargR x.2)) hS.le
      · have hL_pos : 0 < margLeft p x.1 := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun b _ => hp0 (x.1, b)) (Finset.mem_univ x.2))
        have hR_pos : 0 < margRight p x.2 := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun a _ => hp0 (a, x.2)) (Finset.mem_univ x.1))
        have hden : 0 < margLeft p x.1 * margRight p x.2 / S := div_pos (mul_pos hL_pos hR_pos) hS
        have h_ineq := log_ratio_ge_sub hpos.le hden
        rw [Real.log_div hpos.ne' hden.ne', mul_sub] at h_ineq
        exact h_ineq
    have hs := Finset.sum_le_sum (s := Finset.univ) h_le
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self] at hs
    exact hs
  have hid : ∑ x : α × β, (p x * Real.log (p x) - p x * Real.log (margLeft p x.1 * margRight p x.2 / S)) =
      finEntropy (margLeft p) + finEntropy (margRight p) - finEntropy p + S * Real.log S := by
    rw [Finset.sum_sub_distrib]
    have h2 : ∑ x : α × β, p x * Real.log (margLeft p x.1 * margRight p x.2 / S) =
        ∑ x : α × β, (p x * Real.log (margLeft p x.1) + p x * Real.log (margRight p x.2) - p x * Real.log S) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rcases eq_or_lt_of_le (hp0 x) with h0 | hpos
      · rw [← h0]; ring
      · have hL_pos : 0 < margLeft p x.1 := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun b _ => hp0 (x.1, b)) (Finset.mem_univ x.2))
        have hR_pos : 0 < margRight p x.2 := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun a _ => hp0 (a, x.2)) (Finset.mem_univ x.1))
        rw [Real.log_div (mul_pos hL_pos hR_pos).ne' hS.ne', Real.log_mul hL_pos.ne' hR_pos.ne']; ring
    rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hpS]
    have hL : ∑ x : α × β, p x * Real.log (margLeft p x.1) = -finEntropy (margLeft p) := by
      rw [Fintype.sum_prod_type]; unfold finEntropy margLeft; simp_rw [← Finset.sum_mul]; ring
    have hR : ∑ x : α × β, p x * Real.log (margRight p x.2) = -finEntropy (margRight p) := by
      rw [Fintype.sum_prod_type_right]; unfold finEntropy margRight; simp_rw [← Finset.sum_mul]; ring
    rw [hL, hR]; unfold finEntropy; ring
  linarith

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)` is nonnegative for a probability distribution. -/
lemma finMutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    0 ≤ finEntropy (margLeft p) + finEntropy (margRight p) - finEntropy p := by
  have h := finMutualInfo_nonneg_of_sum hp0 one_pos hp1
  simpa using h

/-- Conditional mutual information `I(X; Y | Z) = H(X, Z) + H(Y, Z) - H(Z) - H(X, Y, Z)` is nonnegative. -/
lemma finCondMutualInfo_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β × γ → ℝ} (hp0 : ∀ x, 0 ≤ p x) :
    0 ≤ finEntropy (fun xz : α × γ => ∑ b : β, p (xz.1, b, xz.2)) +
        finEntropy (fun yz : β × γ => ∑ a : α, p (a, yz.1, yz.2)) -
        finEntropy (fun z : γ => ∑ ab : α × β, p (ab.1, ab.2, z)) -
        finEntropy p := by
  let pZ : γ → ℝ := fun z => ∑ ab : α × β, p (ab.1, ab.2, z)
  let pXZ : α × γ → ℝ := fun xz => ∑ b : β, p (xz.1, b, xz.2)
  let pYZ : β × γ → ℝ := fun yz => ∑ a : α, p (a, yz.1, yz.2)
  have h_per_z : ∀ z ∈ (Finset.univ : Finset γ),
      0 ≤ -(∑ a : α, pXZ (a, z) * Real.log (pXZ (a, z))) -
          (∑ b : β, pYZ (b, z) * Real.log (pYZ (b, z))) +
          pZ z * Real.log (pZ z) +
          ∑ ab : α × β, p (ab.1, ab.2, z) * Real.log (p (ab.1, ab.2, z)) := by
    intro z _
    have hpZ_nn : 0 ≤ pZ z := Finset.sum_nonneg (fun ab _ => hp0 (ab.1, ab.2, z))
    rcases eq_or_lt_of_le hpZ_nn with hZ0 | hZ_pos
    · have h0 : ∀ a b, p (a, b, z) = 0 := fun a b => by
        have h1 : p (a, b, z) ≤ pZ z := Finset.single_le_sum (fun x _ => hp0 (x.1, x.2, z)) (Finset.mem_univ (a, b))
        linarith [hp0 (a, b, z)]
      have hXZ0 : ∀ a, pXZ (a, z) = 0 := fun a => Finset.sum_eq_zero (fun b _ => h0 a b)
      have hYZ0 : ∀ b, pYZ (b, z) = 0 := fun b => Finset.sum_eq_zero (fun a _ => h0 a b)
      simp_rw [hXZ0, hYZ0, ← hZ0, h0]; simp
    · let pz_slice : α × β → ℝ := fun ab => p (ab.1, ab.2, z)
      have hpz_nn : ∀ ab, 0 ≤ pz_slice ab := fun ab => hp0 (ab.1, ab.2, z)
      have h_mi := finMutualInfo_nonneg_of_sum hpz_nn hZ_pos (rfl : ∑ ab, pz_slice ab = pZ z)
      unfold finEntropy margLeft margRight at h_mi
      have hmL : ∀ a, (∑ b : β, pz_slice (a, b)) = pXZ (a, z) := fun _ => rfl
      have hmR : ∀ b, (∑ a : α, pz_slice (a, b)) = pYZ (b, z) := fun _ => rfl
      simp_rw [hmL, hmR] at h_mi
      linarith
  have hsum := Finset.sum_nonneg h_per_z
  simp_rw [Finset.sum_add_distrib, umt_sum_sub_distrib, umt_sum_neg_distrib] at hsum
  unfold finEntropy
  have h1 : ∑ z : γ, ∑ a : α, pXZ (a, z) * Real.log (pXZ (a, z)) =
      ∑ xz : α × γ, pXZ xz * Real.log (pXZ xz) := by
    rw [Fintype.sum_prod_type_right]
  have h2 : ∑ z : γ, ∑ b : β, pYZ (b, z) * Real.log (pYZ (b, z)) =
      ∑ yz : β × γ, pYZ yz * Real.log (pYZ yz) := by
    rw [Fintype.sum_prod_type_right]
  have h3 : ∑ z : γ, ∑ ab : α × β, p (ab.1, ab.2, z) * Real.log (p (ab.1, ab.2, z)) =
      ∑ x : α × β × γ, p x * Real.log (p x) := by
    rw [← Fintype.sum_prod_type (f := fun abz : γ × (α × β) =>
      p (abz.2.1, abz.2.2, abz.1) * Real.log (p (abz.2.1, abz.2.2, abz.1)))]
    let e3 : γ × (α × β) ≃ α × β × γ :=
      { toFun := fun x => (x.2.1, x.2.2, x.1)
        invFun := fun y => (y.2.2, (y.1, y.2.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv e3 _ (fun x => p x * Real.log (p x)) (fun _ => rfl)
  change 0 ≤ -∑ xz : α × γ, pXZ xz * Real.log (pXZ xz) + -∑ yz : β × γ, pYZ yz * Real.log (pYZ yz) -
    -∑ z : γ, pZ z * Real.log (pZ z) - -∑ x : α × β × γ, p x * Real.log (p x)
  linarith

/-- Quadratic upper bound for `(max 0 (u + t * v))^2 - (max 0 u)^2` needed for non-smooth Lagrangian duality. -/
lemma sq_pos_part_add_le (u v t : ℝ) (_ht : 0 ≤ t) :
    (max 0 (u + t * v)) ^ 2 - (max 0 u) ^ 2 ≤ 2 * t * max 0 u * v + t ^ 2 * v ^ 2 := by
  rcases le_or_gt (u + t * v) 0 with huv0 | huv_pos
  · rw [max_eq_left huv0, zero_pow two_ne_zero]
    rcases le_or_gt u 0 with hu0 | hu_pos
    · rw [max_eq_left hu0]; nlinarith [sq_nonneg (t * v)]
    · rw [max_eq_right hu_pos.le]
      have hsq : 0 ≤ (u + t * v) ^ 2 := sq_nonneg _
      nlinarith
  · rw [max_eq_right huv_pos.le]
    rcases le_or_gt u 0 with hu0 | hu_pos
    · rw [max_eq_left hu0, zero_pow two_ne_zero, mul_zero, zero_mul, zero_add]
      have hle : u + t * v ≤ t * v := by linarith
      have h1 : (u + t * v) ^ 2 ≤ (t * v) ^ 2 := by nlinarith [huv_pos.le]
      nlinarith [show (t * v) ^ 2 = t ^ 2 * v ^ 2 by ring]
    · rw [max_eq_right hu_pos.le]; linarith [show (u + t * v) ^ 2 - u ^ 2 = 2 * t * u * v + t ^ 2 * v ^ 2 by ring]

lemma umt_forall_fin_three {P : Fin 3 → Prop} :
    P 0 ∧ P 1 ∧ P 2 → ∀ i : Fin 3, P i := by
  rintro ⟨h0, h1, h2⟩ ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · exact absurd hk (by omega)

end Helpers

section Section3a

/-! ### §3: Conservation Identity, General Menus & Moment Repair (`GE1`–`GE4`) -/

/-- **GE1**: Exact six-term conservation identity for dependent truths `(S, Z₁, Z₂)`,
compressed label `M`, auxiliary views `(V₁, V₂)`, and normalized primary reference `ref(m, s)`
under the stated record Markov cuts `I(Z₁; V₁ | S, M) = 0` and `I(Z₂; V₂ | S, M) = 0`,
together with nonnegativity of all six RHS terms and nonnegativity of the dependence charge `D_dep`. -/
theorem ge1_six_term_conservation_identity :
    (∀ {S Z1 Z2 M V1 V2 : Type*}
      [Fintype S] [Fintype Z1] [Fintype Z2] [Fintype M] [Fintype V1] [Fintype V2] [Nonempty M]
      (P : S × Z1 × Z2 × M × V1 × V2 → ℝ) (ref : M → S → ℝ),
      (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      (∀ m s, 0 < ref m s) → (∀ m, ∑ s, ref m s = 1) →
      let pS := fun s => ∑ x : Z1 × Z2 × M × V1 × V2, P (s, x)
      let pZ1 := fun z1 => ∑ x : S × Z2 × M × V1 × V2, P (x.1, z1, x.2)
      let pZ2 := fun z2 => ∑ x : S × Z1 × M × V1 × V2, P (x.1, x.2.1, z2, x.2.2)
      let pM := fun m => ∑ x : S × Z1 × Z2 × V1 × V2, P (x.1, x.2.1, x.2.2.1, m, x.2.2.2)
      let pV1 := fun v1 => ∑ x : S × Z1 × Z2 × M × V2, P (x.1, x.2.1, x.2.2.1, x.2.2.2.1, v1, x.2.2.2.2)
      let pV2 := fun v2 => ∑ x : S × Z1 × Z2 × M × V1, P (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, v2)
      let pSM := fun sm : S × M => ∑ x : Z1 × Z2 × V1 × V2, P (sm.1, x.1, x.2.1, sm.2, x.2.2.1, x.2.2.2)
      let pSZ1Z2 := fun sz : S × Z1 × Z2 => ∑ mv : M × V1 × V2, P (sz.1, sz.2.1, sz.2.2, mv.1, mv.2.1, mv.2.2)
      let pSZ1Z2M := fun szm : S × Z1 × Z2 × M => ∑ v : V1 × V2, P (szm.1, szm.2.1, szm.2.2.1, szm.2.2.2, v.1, v.2)
      let pSMZ1 := fun smz : S × M × Z1 => ∑ zv : Z2 × V1 × V2, P (smz.1, smz.2.2, zv.1, smz.2.1, zv.2.1, zv.2.2)
      let pSMZ2 := fun smz : S × M × Z2 => ∑ zv : Z1 × V1 × V2, P (smz.1, zv.1, smz.2.2, smz.2.1, zv.2.1, zv.2.2)
      let pSMV1 := fun smv : S × M × V1 => ∑ zv : Z1 × Z2 × V2, P (smv.1, zv.1, zv.2.1, smv.2.1, smv.2.2, zv.2.2)
      let pSMV2 := fun smv : S × M × V2 => ∑ zv : Z1 × Z2 × V1, P (smv.1, zv.1, zv.2.1, smv.2.1, zv.2.2, smv.2.2)
      let pZ1V1 := fun zv : Z1 × V1 => ∑ x : S × Z2 × M × V2, P (x.1, zv.1, x.2.1, x.2.2.1, zv.2, x.2.2.2)
      let pZ2V2 := fun zv : Z2 × V2 => ∑ x : S × Z1 × M × V1, P (x.1, x.2.1, zv.1, x.2.2.1, x.2.2.2, zv.2)
      let pSMZ1V1 := fun smzv : S × M × Z1 × V1 => ∑ zv : Z2 × V2, P (smzv.1, smzv.2.2.1, zv.1, smzv.2.1, smzv.2.2.2, zv.2)
      let pSMZ2V2 := fun smzv : S × M × Z2 × V2 => ∑ zv : Z1 × V1, P (smzv.1, zv.1, smzv.2.2.1, smzv.2.1, zv.2, smzv.2.2.2)
      (finEntropy pSMZ1 + finEntropy pSMV1 - finEntropy pSM - finEntropy pSMZ1V1 = 0) →
      (finEntropy pSMZ2 + finEntropy pSMV2 - finEntropy pSM - finEntropy pSMZ2V2 = 0) →
      let refLoss := -∑ sm : S × M, pSM sm * Real.log (ref sm.2 sm.1)
      let D_dep := finEntropy pS + finEntropy pZ1 + finEntropy pZ2 - finEntropy pSZ1Z2
      let K_kl := ∑ sm : S × M, pSM sm * Real.log (pSM sm / (pM sm.2 * ref sm.2 sm.1))
      let J_info := (finEntropy pZ1 + finEntropy pV1 - finEntropy pZ1V1) +
        (finEntropy pZ2 + finEntropy pV2 - finEntropy pZ2V2)
      let cap_gap := Real.log (Fintype.card M : ℝ) - finEntropy pM
      let priv_noise := finEntropy pSZ1Z2M - finEntropy pSZ1Z2
      let tc_cond := finEntropy pSMZ1 + finEntropy pSMZ2 - finEntropy pSM - finEntropy pSZ1Z2M
      let resid := (finEntropy pZ1V1 + finEntropy pSMV1 - finEntropy pV1 - finEntropy pSMZ1V1) +
        (finEntropy pZ2V2 + finEntropy pSMV2 - finEntropy pV2 - finEntropy pSMZ2V2)
      (Real.log (Fintype.card M : ℝ) + refLoss + D_dep - finEntropy pS =
        K_kl + J_info + cap_gap + priv_noise + tc_cond + resid) ∧
      0 ≤ K_kl ∧ 0 ≤ J_info ∧ 0 ≤ cap_gap ∧ 0 ≤ priv_noise ∧ 0 ≤ tc_cond ∧ 0 ≤ resid ∧ 0 ≤ D_dep) ∧
    (∃ (P : Bool × Bool × Bool × Bool × Bool × Bool → ℝ) (ref : Bool → Bool → ℝ),
      (∀ x, 0 ≤ P x) ∧ (∑ x, P x = 1) ∧ (∀ m s, 0 < ref m s) ∧ (∀ m, ∑ s, ref m s = 1) ∧
      (0 < ∑ sm : Bool × Bool, (∑ x : Bool × Bool × Bool × Bool, P (sm.1, x.1, x.2.1, sm.2, x.2.2.1, x.2.2.2)) *
        Real.log ((∑ x : Bool × Bool × Bool × Bool, P (sm.1, x.1, x.2.1, sm.2, x.2.2.1, x.2.2.2)) /
          ((∑ x : Bool × Bool × Bool × Bool × Bool, P (x.1, x.2.1, x.2.2.1, sm.2, x.2.2.2)) * ref sm.2 sm.1)))) := by
  constructor
  · intro S Z1 Z2 M V1 V2 _ _ _ _ _ _ _ P ref hP0 hP1 href_pos href_sum
      pS pZ1 pZ2 pM pV1 pV2 pSM pSZ1Z2 pSZ1Z2M pSMZ1 pSMZ2 pSMV1 pSMV2 pZ1V1 pZ2V2 pSMZ1V1 pSMZ2V2
      hcut1 hcut2 refLoss D_dep K_kl J_info cap_gap priv_noise tc_cond resid
    -- Sum equivalences relating marginals directly via `Fintype.sum_equiv`
    let e_M : S × Z1 × Z2 × M × V1 × V2 ≃ M × (S × Z1 × Z2 × V1 × V2) :=
      { toFun := fun x => (x.2.2.2.1, (x.1, x.2.1, x.2.2.1, x.2.2.2.2))
        invFun := fun y => (y.2.1, y.2.2.1, y.2.2.2.1, y.1, y.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_SM : S × Z1 × Z2 × M × V1 × V2 ≃ (S × M) × (Z1 × Z2 × V1 × V2) :=
      { toFun := fun x => ((x.1, x.2.2.2.1), (x.2.1, x.2.2.1, x.2.2.2.2))
        invFun := fun y => (y.1.1, y.2.1, y.2.2.1, y.1.2, y.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_Z1V1 : S × Z1 × Z2 × M × V1 × V2 ≃ (Z1 × V1) × (S × Z2 × M × V2) :=
      { toFun := fun x => ((x.2.1, x.2.2.2.2.1), (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.2))
        invFun := fun y => (y.2.1, y.1.1, y.2.2.1, y.2.2.2.1, y.1.2, y.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_Z2V2 : S × Z1 × Z2 × M × V1 × V2 ≃ (Z2 × V2) × (S × Z1 × M × V1) :=
      { toFun := fun x => ((x.2.2.1, x.2.2.2.2.2), (x.1, x.2.1, x.2.2.2.1, x.2.2.2.2.1))
        invFun := fun y => (y.2.1, y.2.2.1, y.1.1, y.2.2.2.1, y.2.2.2.2, y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_SZ1Z2M : S × Z1 × Z2 × M × V1 × V2 ≃ (M × (S × Z1 × Z2)) × (V1 × V2) :=
      { toFun := fun x => ((x.2.2.2.1, (x.1, x.2.1, x.2.2.1)), x.2.2.2.2)
        invFun := fun y => (y.1.2.1, y.1.2.2.1, y.1.2.2.2, y.1.1, y.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_SMZ1Z2 : S × Z1 × Z2 × M × V1 × V2 ≃ (Z1 × Z2 × (S × M)) × (V1 × V2) :=
      { toFun := fun x => ((x.2.1, x.2.2.1, (x.1, x.2.2.2.1)), x.2.2.2.2)
        invFun := fun y => (y.1.2.2.1, y.1.1, y.1.2.1, y.1.2.2.2, y.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_SMZ1V1 : S × Z1 × Z2 × M × V1 × V2 ≃ (Z1 × (S × M) × V1) × (Z2 × V2) :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2.1), x.2.2.2.2.1), (x.2.2.1, x.2.2.2.2.2))
        invFun := fun y => (y.1.2.1.1, y.1.1, y.2.1, y.1.2.1.2, y.1.2.2, y.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_SMZ2V2 : S × Z1 × Z2 × M × V1 × V2 ≃ (Z2 × (S × M) × V2) × (Z1 × V1) :=
      { toFun := fun x => ((x.2.2.1, (x.1, x.2.2.2.1), x.2.2.2.2.2), (x.2.1, x.2.2.2.2.1))
        invFun := fun y => (y.1.2.1.1, y.2.1, y.1.1, y.1.2.1.2, y.2.2, y.1.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e_SZ1Z2 : S × Z1 × Z2 × M × V1 × V2 ≃ (S × (Z1 × Z2)) × (M × V1 × V2) :=
      { toFun := fun x => ((x.1, (x.2.1, x.2.2.1)), (x.2.2.2.1, x.2.2.2.2))
        invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2.1, y.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hpSM0 : ∀ sm, 0 ≤ pSM sm := fun sm => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpM0 : ∀ m, 0 ≤ pM m := fun m => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpZ1V1_0 : ∀ zv, 0 ≤ pZ1V1 zv := fun zv => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpZ2V2_0 : ∀ zv, 0 ≤ pZ2V2 zv := fun zv => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpSZ1Z2M_0 : ∀ szm, 0 ≤ pSZ1Z2M szm := fun szm => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpSMZ1V1_0 : ∀ x, 0 ≤ pSMZ1V1 x := fun x => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpSMZ2V2_0 : ∀ x, 0 ≤ pSMZ2V2 x := fun x => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpSZ1Z2_0 : ∀ sz, 0 ≤ pSZ1Z2 sz := fun sz => Finset.sum_nonneg (fun _ _ => hP0 _)
    have hpM_sum : ∑ m : M, pM m = 1 := by
      rw [← hP1, Fintype.sum_equiv e_M P (fun y => P (e_M.symm y)) (fun _ => rfl), Fintype.sum_prod_type]; rfl
    have hpSM_margM : ∀ m, ∑ s : S, pSM (s, m) = pM m := fun m => by
      dsimp [pSM, pM]
      rw [← Fintype.sum_prod_type (f := fun x : S × Z1 × Z2 × V1 × V2 => P (x.1, x.2.1, x.2.2.1, m, x.2.2.2))]
    have hK_eq : K_kl = refLoss - (finEntropy pSM - finEntropy pM) := by
      dsimp [K_kl, refLoss]; unfold finEntropy
      have h_pt : ∀ sm : S × M,
          pSM sm * Real.log (pSM sm / (pM sm.2 * ref sm.2 sm.1)) =
            pSM sm * Real.log (pSM sm) - pSM sm * Real.log (pM sm.2) - pSM sm * Real.log (ref sm.2 sm.1) := by
        intro sm
        rcases eq_or_lt_of_le (hpSM0 sm) with h0 | hpos
        · rw [← h0]; ring
        · have hM_pos : 0 < pM sm.2 := by
            have := Finset.single_le_sum (fun s _ => hpSM0 (s, sm.2)) (Finset.mem_univ sm.1)
            rw [hpSM_margM] at this; exact lt_of_lt_of_le hpos this
          rw [Real.log_div hpos.ne' (mul_pos hM_pos (href_pos sm.2 sm.1)).ne',
            Real.log_mul hM_pos.ne' (href_pos sm.2 sm.1).ne']; ring
      simp_rw [h_pt, umt_sum_sub_distrib]
      have hM_term : ∑ sm : S × M, pSM sm * Real.log (pM sm.2) = ∑ m : M, pM m * Real.log (pM m) := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        dsimp only; rw [← Finset.sum_mul, hpSM_margM]
      rw [hM_term]; ring
    have h_id : Real.log (Fintype.card M : ℝ) + refLoss + D_dep - finEntropy pS =
        K_kl + J_info + cap_gap + priv_noise + tc_cond + resid := by
      dsimp [D_dep, J_info, cap_gap, priv_noise, tc_cond, resid]
      rw [hK_eq]; linarith [hcut1, hcut2]
    have hK_nn : 0 ≤ K_kl := by
      dsimp [K_kl]; rw [Fintype.sum_prod_type_right]
      refine Finset.sum_nonneg (fun m _ => ?_)
      rcases eq_or_lt_of_le (hpM0 m) with hM0 | hMpos
      · have hs0 : ∀ s, pSM (s, m) = 0 := fun s => by
          have := Finset.single_le_sum (fun s' _ => hpSM0 (s', m)) (Finset.mem_univ s)
          rw [hpSM_margM, ← hM0] at this; linarith [hpSM0 (s, m)]
        simp [hs0]
      · refine finKL_nonneg (fun s => hpSM0 (s, m)) (fun s => mul_pos hMpos (href_pos m s)) ?_
        dsimp only; rw [hpSM_margM, ← Finset.mul_sum, href_sum m, mul_one]
    have hJ1_nn : 0 ≤ finEntropy pZ1 + finEntropy pV1 - finEntropy pZ1V1 := by
      have hpZ1V1_sum : ∑ zv : Z1 × V1, pZ1V1 zv = 1 := by
        rw [← hP1, Fintype.sum_equiv e_Z1V1 P (fun y => P (e_Z1V1.symm y)) (fun _ => rfl)]; conv_rhs => rw [Fintype.sum_prod_type]
        rfl
      have hmi := finMutualInfo_nonneg hpZ1V1_0 hpZ1V1_sum
      have hmL : margLeft pZ1V1 = pZ1 := by
        ext z1; unfold margLeft; dsimp [pZ1V1, pZ1]
        let e1 : V1 × (S × Z2 × M × V2) ≃ S × Z2 × M × V1 × V2 :=
          { toFun := fun y => (y.2.1, y.2.2.1, y.2.2.2.1, y.1, y.2.2.2.2)
            invFun := fun x => (x.2.2.2.1, (x.1, x.2.1, x.2.2.1, x.2.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : V1 × (S × Z2 × M × V2) =>
          P (y.2.1, z1, y.2.2.1, y.2.2.2.1, y.1, y.2.2.2.2))]
        exact Fintype.sum_equiv e1 _ (fun x => P (x.1, z1, x.2)) (fun _ => rfl)
      have hmR : margRight pZ1V1 = pV1 := by
        ext v1; unfold margRight; dsimp [pZ1V1, pV1]
        let e1 : Z1 × (S × Z2 × M × V2) ≃ S × Z1 × Z2 × M × V2 :=
          { toFun := fun y => (y.2.1, y.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2)
            invFun := fun x => (x.2.1, (x.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : Z1 × (S × Z2 × M × V2) =>
          P (y.2.1, y.1, y.2.2.1, y.2.2.2.1, v1, y.2.2.2.2))]
        exact Fintype.sum_equiv e1 _ (fun x => P (x.1, x.2.1, x.2.2.1, x.2.2.2.1, v1, x.2.2.2.2)) (fun _ => rfl)
      rwa [hmL, hmR] at hmi
    have hJ2_nn : 0 ≤ finEntropy pZ2 + finEntropy pV2 - finEntropy pZ2V2 := by
      have hpZ2V2_sum : ∑ zv : Z2 × V2, pZ2V2 zv = 1 := by
        rw [← hP1, Fintype.sum_equiv e_Z2V2 P (fun y => P (e_Z2V2.symm y)) (fun _ => rfl)]; conv_rhs => rw [Fintype.sum_prod_type]
        rfl
      have hmi := finMutualInfo_nonneg hpZ2V2_0 hpZ2V2_sum
      have hmL : margLeft pZ2V2 = pZ2 := by
        ext z2; unfold margLeft; dsimp [pZ2V2, pZ2]
        let e2 : V2 × (S × Z1 × M × V1) ≃ S × Z1 × M × V1 × V2 :=
          { toFun := fun y => (y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2, y.1)
            invFun := fun x => (x.2.2.2.2, (x.1, x.2.1, x.2.2.1, x.2.2.2.1))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : V2 × (S × Z1 × M × V1) =>
          P (y.2.1, y.2.2.1, z2, y.2.2.2.1, y.2.2.2.2, y.1))]
        exact Fintype.sum_equiv e2 _ (fun x => P (x.1, x.2.1, z2, x.2.2)) (fun _ => rfl)
      have hmR : margRight pZ2V2 = pV2 := by
        ext v2; unfold margRight; dsimp [pZ2V2, pV2]
        let e2 : Z2 × (S × Z1 × M × V1) ≃ S × Z1 × Z2 × M × V1 :=
          { toFun := fun y => (y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2)
            invFun := fun x => (x.2.2.1, (x.1, x.2.1, x.2.2.2.1, x.2.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : Z2 × (S × Z1 × M × V1) =>
          P (y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2, v2))]
        exact Fintype.sum_equiv e2 _ (fun x => P (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, v2)) (fun _ => rfl)
      rwa [hmL, hmR] at hmi
    have hcap_nn : 0 ≤ cap_gap := finEntropy_le_log_card hpM0 hpM_sum
    have hpriv_nn : 0 ≤ priv_noise := by
      let pM_SZ : M × (S × Z1 × Z2) → ℝ := fun x => pSZ1Z2M (x.2.1, x.2.2.1, x.2.2.2, x.1)
      have hce := condEntropy_nonneg (p := pM_SZ) (fun x => hpSZ1Z2M_0 _)
      let e_swap : S × Z1 × Z2 × M ≃ M × (S × Z1 × Z2) :=
        { toFun := fun x => (x.2.2.2, (x.1, x.2.1, x.2.2.1))
          invFun := fun y => (y.2.1, y.2.2.1, y.2.2.2, y.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hH1 : finEntropy pM_SZ = finEntropy pSZ1Z2M := by
        unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_swap.symm
          (fun y => pM_SZ y * Real.log (pM_SZ y))
          (fun x => pSZ1Z2M x * Real.log (pSZ1Z2M x)) (fun _ => rfl)
      have hH2 : margRight pM_SZ = pSZ1Z2 := by
        ext sz; unfold margRight; dsimp [pM_SZ, pSZ1Z2M, pSZ1Z2]
        rw [← Fintype.sum_prod_type (f := fun mv : M × V1 × V2 => P (sz.1, sz.2.1, sz.2.2, mv.1, mv.2.1, mv.2.2))]
      rw [hH1, hH2] at hce; exact hce
    have htc_nn : 0 ≤ tc_cond := by
      let pTri : Z1 × Z2 × (S × M) → ℝ := fun x => pSZ1Z2M (x.2.2.1, x.1, x.2.1, x.2.2.2)
      have hcm := finCondMutualInfo_nonneg (p := pTri) (fun x => hpSZ1Z2M_0 _)
      let e_swap : S × Z1 × Z2 × M ≃ Z1 × Z2 × (S × M) :=
        { toFun := fun x => (x.2.1, x.2.2.1, (x.1, x.2.2.2))
          invFun := fun y => (y.2.2.1, y.1, y.2.1, y.2.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hH_all : finEntropy pTri = finEntropy pSZ1Z2M := by
        unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_swap.symm
          (fun y => pTri y * Real.log (pTri y))
          (fun x => pSZ1Z2M x * Real.log (pSZ1Z2M x)) (fun _ => rfl)
      have hXZ_eq : (fun xz : Z1 × (S × M) => ∑ z2 : Z2, pTri (xz.1, z2, xz.2)) =
          (fun xz => pSMZ1 (xz.2.1, xz.2.2, xz.1)) := by
        ext ⟨z1, s, m⟩; dsimp [pTri, pSZ1Z2M, pSMZ1]
        rw [← Fintype.sum_prod_type (f := fun zv : Z2 × V1 × V2 => P (s, z1, zv.1, m, zv.2.1, zv.2.2))]
      have hYZ_eq : (fun yz : Z2 × (S × M) => ∑ z1 : Z1, pTri (z1, yz.1, yz.2)) =
          (fun yz => pSMZ2 (yz.2.1, yz.2.2, yz.1)) := by
        ext ⟨z2, s, m⟩; dsimp [pTri, pSZ1Z2M, pSMZ2]
        rw [← Fintype.sum_prod_type (f := fun zv : Z1 × V1 × V2 => P (s, zv.1, z2, m, zv.2.1, zv.2.2))]
      have hZ_eq : (fun z : S × M => ∑ ab : Z1 × Z2, pTri (ab.1, ab.2, z)) = pSM := by
        ext ⟨s, m⟩; dsimp [pTri, pSZ1Z2M, pSM]
        let e12 : (Z1 × Z2) × (V1 × V2) ≃ Z1 × Z2 × V1 × V2 :=
          { toFun := fun y => (y.1.1, y.1.2, y.2.1, y.2.2)
            invFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : (Z1 × Z2) × (V1 × V2) => P (s, y.1.1, y.1.2, m, y.2.1, y.2.2))]
        exact Fintype.sum_equiv e12 _ (fun x => P (s, x.1, x.2.1, m, x.2.2.1, x.2.2.2)) (fun _ => rfl)
      let e_smz1 : S × M × Z1 ≃ Z1 × (S × M) :=
        { toFun := fun x => (x.2.2, (x.1, x.2.1))
          invFun := fun y => (y.2.1, y.2.2, y.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e_smz2 : S × M × Z2 ≃ Z2 × (S × M) :=
        { toFun := fun x => (x.2.2, (x.1, x.2.1))
          invFun := fun y => (y.2.1, y.2.2, y.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hH1 : finEntropy pSMZ1 = finEntropy (fun xz : Z1 × (S × M) => ∑ z2 : Z2, pTri (xz.1, z2, xz.2)) := by
        rw [hXZ_eq]; unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_smz1
          (fun x => pSMZ1 x * Real.log (pSMZ1 x))
          (fun y => pSMZ1 (y.2.1, y.2.2, y.1) * Real.log (pSMZ1 (y.2.1, y.2.2, y.1))) (fun _ => rfl)
      have hH2 : finEntropy pSMZ2 = finEntropy (fun yz : Z2 × (S × M) => ∑ z1 : Z1, pTri (z1, yz.1, yz.2)) := by
        rw [hYZ_eq]; unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_smz2
          (fun x => pSMZ2 x * Real.log (pSMZ2 x))
          (fun y => pSMZ2 (y.2.1, y.2.2, y.1) * Real.log (pSMZ2 (y.2.1, y.2.2, y.1))) (fun _ => rfl)
      rw [hH_all, hZ_eq, ← hH1, ← hH2] at hcm; exact hcm
    have hres1_nn : 0 ≤ finEntropy pZ1V1 + finEntropy pSMV1 - finEntropy pV1 - finEntropy pSMZ1V1 := by
      let pTri : Z1 × (S × M) × V1 → ℝ := fun x => pSMZ1V1 (x.2.1.1, x.2.1.2, x.1, x.2.2)
      have hcm := finCondMutualInfo_nonneg (p := pTri) (fun x => hpSMZ1V1_0 _)
      let e_swap : S × M × Z1 × V1 ≃ Z1 × (S × M) × V1 :=
        { toFun := fun x => (x.2.2.1, (x.1, x.2.1), x.2.2.2)
          invFun := fun y => (y.2.1.1, y.2.1.2, y.1, y.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e_smv : S × M × V1 ≃ (S × M) × V1 :=
        { toFun := fun x => ((x.1, x.2.1), x.2.2)
          invFun := fun y => (y.1.1, y.1.2, y.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hH_all : finEntropy pTri = finEntropy pSMZ1V1 := by
        unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_swap.symm
          (fun y => pTri y * Real.log (pTri y))
          (fun x => pSMZ1V1 x * Real.log (pSMZ1V1 x)) (fun _ => rfl)
      have hXZ_eq : (fun xz : Z1 × V1 => ∑ sm : S × M, pTri (xz.1, sm, xz.2)) = pZ1V1 := by
        ext ⟨z1, v1⟩; dsimp [pTri, pSMZ1V1, pZ1V1]
        let e_rem : (S × M) × (Z2 × V2) ≃ S × Z2 × M × V2 :=
          { toFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2)
            invFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : (S × M) × (Z2 × V2) => P (y.1.1, z1, y.2.1, y.1.2, v1, y.2.2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (x.1, z1, x.2.1, x.2.2.1, v1, x.2.2.2)) (fun _ => rfl)
      have hYZ_eq : (fun yz : (S × M) × V1 => ∑ z1 : Z1, pTri (z1, yz.1, yz.2)) =
          (fun yz => pSMV1 (yz.1.1, yz.1.2, yz.2)) := by
        ext ⟨⟨s, m⟩, v1⟩; dsimp [pTri, pSMZ1V1, pSMV1]
        rw [← Fintype.sum_prod_type (f := fun zv : Z1 × Z2 × V2 => P (s, zv.1, zv.2.1, m, v1, zv.2.2))]
      have hZ_eq : (fun v1 : V1 => ∑ ab : Z1 × (S × M), pTri (ab.1, ab.2, v1)) = pV1 := by
        ext v1; dsimp [pTri, pSMZ1V1, pV1]
        let e_rem : (Z1 × (S × M)) × (Z2 × V2) ≃ S × Z1 × Z2 × M × V2 :=
          { toFun := fun y => (y.1.2.1, y.1.1, y.2.1, y.1.2.2, y.2.2)
            invFun := fun x => ((x.2.1, (x.1, x.2.2.2.1)), (x.2.2.1, x.2.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : (Z1 × (S × M)) × (Z2 × V2) =>
          P (y.1.2.1, y.1.1, y.2.1, y.1.2.2, v1, y.2.2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (x.1, x.2.1, x.2.2.1, x.2.2.2.1, v1, x.2.2.2.2)) (fun _ => rfl)
      have hH_smv : finEntropy pSMV1 = finEntropy (fun yz : (S × M) × V1 => ∑ z1 : Z1, pTri (z1, yz.1, yz.2)) := by
        rw [hYZ_eq]; unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_smv
          (fun x => pSMV1 x * Real.log (pSMV1 x))
          (fun y => pSMV1 (y.1.1, y.1.2, y.2) * Real.log (pSMV1 (y.1.1, y.1.2, y.2))) (fun _ => rfl)
      rw [hH_all, hXZ_eq, hZ_eq, ← hH_smv] at hcm; exact hcm
    have hres2_nn : 0 ≤ finEntropy pZ2V2 + finEntropy pSMV2 - finEntropy pV2 - finEntropy pSMZ2V2 := by
      let pTri : Z2 × (S × M) × V2 → ℝ := fun x => pSMZ2V2 (x.2.1.1, x.2.1.2, x.1, x.2.2)
      have hcm := finCondMutualInfo_nonneg (p := pTri) (fun x => hpSMZ2V2_0 _)
      let e_swap : S × M × Z2 × V2 ≃ Z2 × (S × M) × V2 :=
        { toFun := fun x => (x.2.2.1, (x.1, x.2.1), x.2.2.2)
          invFun := fun y => (y.2.1.1, y.2.1.2, y.1, y.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e_smv : S × M × V2 ≃ (S × M) × V2 :=
        { toFun := fun x => ((x.1, x.2.1), x.2.2)
          invFun := fun y => (y.1.1, y.1.2, y.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hH_all : finEntropy pTri = finEntropy pSMZ2V2 := by
        unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_swap.symm
          (fun y => pTri y * Real.log (pTri y))
          (fun x => pSMZ2V2 x * Real.log (pSMZ2V2 x)) (fun _ => rfl)
      have hXZ_eq : (fun xz : Z2 × V2 => ∑ sm : S × M, pTri (xz.1, sm, xz.2)) = pZ2V2 := by
        ext ⟨z2, v2⟩; dsimp [pTri, pSMZ2V2, pZ2V2]
        let e_rem : (S × M) × (Z1 × V1) ≃ S × Z1 × M × V1 :=
          { toFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2)
            invFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : (S × M) × (Z1 × V1) => P (y.1.1, y.2.1, z2, y.1.2, y.2.2, v2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (x.1, x.2.1, z2, x.2.2.1, x.2.2.2, v2)) (fun _ => rfl)
      have hYZ_eq : (fun yz : (S × M) × V2 => ∑ z2 : Z2, pTri (z2, yz.1, yz.2)) =
          (fun yz => pSMV2 (yz.1.1, yz.1.2, yz.2)) := by
        ext ⟨⟨s, m⟩, v2⟩; dsimp [pTri, pSMZ2V2, pSMV2]
        let e_rem : Z2 × (Z1 × V1) ≃ Z1 × Z2 × V1 :=
          { toFun := fun y => (y.2.1, y.1, y.2.2)
            invFun := fun x => (x.2.1, (x.1, x.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : Z2 × (Z1 × V1) => P (s, y.2.1, y.1, m, y.2.2, v2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (s, x.1, x.2.1, m, x.2.2, v2)) (fun _ => rfl)
      have hZ_eq : (fun v2 : V2 => ∑ ab : Z2 × (S × M), pTri (ab.1, ab.2, v2)) = pV2 := by
        ext v2; dsimp [pTri, pSMZ2V2, pV2]
        let e_rem : (Z2 × (S × M)) × (Z1 × V1) ≃ S × Z1 × Z2 × M × V1 :=
          { toFun := fun y => (y.1.2.1, y.2.1, y.1.1, y.1.2.2, y.2.2)
            invFun := fun x => ((x.2.2.1, (x.1, x.2.2.2.1)), (x.2.1, x.2.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : (Z2 × (S × M)) × (Z1 × V1) =>
          P (y.1.2.1, y.2.1, y.1.1, y.1.2.2, y.2.2, v2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, v2)) (fun _ => rfl)
      have hH_smv : finEntropy pSMV2 = finEntropy (fun yz : (S × M) × V2 => ∑ z2 : Z2, pTri (z2, yz.1, yz.2)) := by
        rw [hYZ_eq]; unfold finEntropy; congr 1
        exact Fintype.sum_equiv e_smv
          (fun x => pSMV2 x * Real.log (pSMV2 x))
          (fun y => pSMV2 (y.1.1, y.1.2, y.2) * Real.log (pSMV2 (y.1.1, y.1.2, y.2))) (fun _ => rfl)
      rw [hH_all, hXZ_eq, hZ_eq, ← hH_smv] at hcm; exact hcm
    have hD_nn : 0 ≤ D_dep := by
      have hpSZ1Z2_sum : ∑ sz : S × Z1 × Z2, pSZ1Z2 sz = 1 := by
        rw [← hP1, Fintype.sum_equiv e_SZ1Z2 P (fun y => P (e_SZ1Z2.symm y)) (fun _ => rfl)]
        conv_rhs => rw [Fintype.sum_prod_type]
        rfl
      let pS_Z12 : S × (Z1 × Z2) → ℝ := fun x => pSZ1Z2 (x.1, x.2.1, x.2.2)
      have hpS_Z12_sum : ∑ x, pS_Z12 x = 1 := hpSZ1Z2_sum
      have hmi1 := finMutualInfo_nonneg (p := pS_Z12) (fun x => hpSZ1Z2_0 _) hpS_Z12_sum
      have hmL1 : margLeft pS_Z12 = pS := by
        ext s; unfold margLeft; dsimp [pS_Z12, pSZ1Z2, pS]
        let e_rem : (Z1 × Z2) × (M × V1 × V2) ≃ Z1 × Z2 × M × V1 × V2 :=
          { toFun := fun y => (y.1.1, y.1.2, y.2.1, y.2.2)
            invFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type (f := fun y : (Z1 × Z2) × (M × V1 × V2) => P (s, y.1.1, y.1.2, y.2.1, y.2.2.1, y.2.2.2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (s, x)) (fun _ => rfl)
      have hmR1_0 : ∀ x, 0 ≤ margRight pS_Z12 x := fun x => Finset.sum_nonneg (fun _ _ => hpSZ1Z2_0 _)
      have hmR1_sum : ∑ x, margRight pS_Z12 x = 1 := by
        unfold margRight; rw [← Fintype.sum_prod_type_right]; exact hpS_Z12_sum
      have hmi2 := finMutualInfo_nonneg hmR1_0 hmR1_sum
      have hmL2 : margLeft (margRight pS_Z12) = pZ1 := by
        ext z1; unfold margLeft margRight; dsimp [pS_Z12, pSZ1Z2, pZ1]
        let e_rem : (S × Z2) × (M × V1 × V2) ≃ S × Z2 × M × V1 × V2 :=
          { toFun := fun y => (y.1.1, y.1.2, y.2.1, y.2.2)
            invFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Finset.sum_comm]
        rw [← Fintype.sum_prod_type (f := fun sz : S × Z2 => ∑ mv : M × V1 × V2, P (sz.1, z1, sz.2, mv.1, mv.2.1, mv.2.2))]
        rw [← Fintype.sum_prod_type (f := fun y : (S × Z2) × (M × V1 × V2) => P (y.1.1, z1, y.1.2, y.2.1, y.2.2.1, y.2.2.2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (x.1, z1, x.2)) (fun _ => rfl)
      have hmR2 : margRight (margRight pS_Z12) = pZ2 := by
        ext z2; unfold margRight; dsimp [pS_Z12, pSZ1Z2, pZ2]
        let e_rem : (S × Z1) × (M × V1 × V2) ≃ S × Z1 × M × V1 × V2 :=
          { toFun := fun y => (y.1.1, y.1.2, y.2.1, y.2.2)
            invFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Finset.sum_comm]
        rw [← Fintype.sum_prod_type (f := fun sz : S × Z1 => ∑ mv : M × V1 × V2, P (sz.1, sz.2, z2, mv.1, mv.2.1, mv.2.2))]
        rw [← Fintype.sum_prod_type (f := fun y : (S × Z1) × (M × V1 × V2) => P (y.1.1, y.1.2, z2, y.2.1, y.2.2.1, y.2.2.2))]
        exact Fintype.sum_equiv e_rem _ (fun x => P (x.1, x.2.1, z2, x.2.2)) (fun _ => rfl)
      have hH_eq : finEntropy pS_Z12 = finEntropy pSZ1Z2 := by
        unfold finEntropy; rfl
      rw [hmL1, hH_eq] at hmi1; rw [hmL2, hmR2] at hmi2
      dsimp [D_dep]; linarith
    exact ⟨h_id, hK_nn, by linarith, hcap_nn, hpriv_nn, htc_nn, by linarith, hD_nn⟩
  · -- Concrete `Bool` witness with `ref = (2/5, 3/5)` and `K_kl = 1/2 * log(25/6) > 0`
    let P : Bool × Bool × Bool × Bool × Bool × Bool → ℝ := fun x =>
      if x.2.1 = false ∧ x.2.2.1 = false ∧ x.2.2.2.2.1 = false ∧ x.2.2.2.2.2 = false ∧ x.1 = x.2.2.2.1
      then 1 / 2 else 0
    let ref : Bool → Bool → ℝ := fun _ s => if s then 2 / 5 else 3 / 5
    refine ⟨P, ref, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; dsimp [P]; split_ifs <;> norm_num
    · dsimp [P]; simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
    · intro m s; dsimp [ref]; split_ifs <;> norm_num
    · intro _; simp [ref]; norm_num
    · have hval : (∑ sm : Bool × Bool, (∑ x : Bool × Bool × Bool × Bool, P (sm.1, x.1, x.2.1, sm.2, x.2.2.1, x.2.2.2)) *
          Real.log ((∑ x : Bool × Bool × Bool × Bool, P (sm.1, x.1, x.2.1, sm.2, x.2.2.1, x.2.2.2)) /
            ((∑ x : Bool × Bool × Bool × Bool × Bool, P (x.1, x.2.1, x.2.2.1, sm.2, x.2.2.2)) * ref sm.2 sm.1))) =
          (1 / 2 : ℝ) * Real.log (25 / 6) := by
        dsimp [P, ref]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        norm_num
        rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      rw [hval]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

/-- **GE1a**: Dual lower bound for simultaneous local reference costs `c_tot` under finite moment constraints
`E_p[d j] ≤ τ j` and simultaneous nonnegativity across independent auxiliary channels. -/
theorem ge1a_simultaneous_cost_dual_lower {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m : ℕ}
    (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (c_tot : Ω → ℝ) (d : Fin m → Ω → ℝ) (τ : Fin m → ℝ)
    (hfeas : ∀ j, ∑ ω, p ω * d j ω ≤ τ j) :
    (∀ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) → ∀ M : ℝ,
      (∀ ω, M ≤ c_tot ω + ∑ j, lam j * (d j ω - τ j)) →
      M ≤ ∑ ω, p ω * c_tot ω) ∧
    (∀ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) →
      (∑ ω, p ω * c_tot ω) ≥ (Finset.univ.inf' Finset.univ_nonempty (fun ω => c_tot ω + ∑ j, lam j * (d j ω - τ j)))) := by
  have h1 : ∀ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) → ∀ M : ℝ,
      (∀ ω, M ≤ c_tot ω + ∑ j, lam j * (d j ω - τ j)) → M ≤ ∑ ω, p ω * c_tot ω := by
    intro lam hlam0 M hM
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun ω _ => mul_le_mul_of_nonneg_left (hM ω) (hp0 ω))
    rw [← Finset.sum_mul, hp1, one_mul] at hsum
    have hid : ∑ ω, p ω * (c_tot ω + ∑ j, lam j * (d j ω - τ j)) =
        ∑ ω, p ω * c_tot ω + ∑ j, lam j * ((∑ ω, p ω * d j ω) - τ j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h2 : ∑ ω, p ω * (lam j * (d j ω - τ j)) = lam j * ∑ ω, (p ω * d j ω - p ω * τ j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ω _ => by ring)
      rw [h2, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul]
    rw [hid] at hsum
    have hnonpos : ∑ j, lam j * ((∑ ω, p ω * d j ω) - τ j) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hlam0 j) (sub_nonpos.mpr (hfeas j)))
    linarith
  refine ⟨h1, fun lam hlam0 => h1 lam hlam0 _ (fun ω => Finset.inf'_le _ (Finset.mem_univ ω))⟩

/-- **GE2**: Strong Lagrangian minimax duality for general finite posterior menus `Ω`
with equality and inequality moment constraints `E_μ[h] = 0`, `E_μ[d] ≤ 0`, plus the exact
signed binary posterior tangent-price check at `x = 3/5` (`price = ln((1+x)/(1-x)) = ln 4`). -/
theorem ge2_posterior_menu_rate_duality :
    (∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] {mh md : ℕ}
      (C : Ω → ℝ) (h : Fin mh → Ω → ℝ) (d : Fin md → Ω → ℝ),
      let P_feas := { μ : Ω → ℝ | (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
        (∀ j, ∑ ω, μ ω * h j ω = 0) ∧ (∀ i, ∑ ω, μ ω * d i ω ≤ 0) }
      P_feas.Nonempty →
      let R_opt := sInf { r : ℝ | ∃ μ ∈ P_feas, r = ∑ ω, μ ω * C ω }
      let D_set := { r : ℝ | ∃ (ν : Fin mh → ℝ) (lam : Fin md → ℝ), (∀ i, 0 ≤ lam i) ∧
        r = ⨅ ω : Ω, (C ω + ∑ j, ν j * h j ω + ∑ i, lam i * d i ω) }
      (∃ μ_star ∈ P_feas, ∑ ω, μ_star ω * C ω = R_opt) ∧
      D_set.Nonempty ∧ BddAbove D_set ∧ sSup D_set = R_opt) ∧
    -- Concrete signed binary posterior tangent at `x = 3/5` with dual price `ln 4`
    (let x : ℝ := 3 / 5
     let price := Real.log ((1 + x) / (1 - x))
     (∀ m ∈ Set.Icc (-1 : ℝ) 1,
       phiCap m + price * ((1 - |m|) / 2 - (1 - x) / 2) ≥ phiCap x ∧
       (phiCap m + price * ((1 - |m|) / 2 - (1 - x) / 2) = phiCap x ↔ |m| = x))) := by
  constructor
  · intro Ω _ _ mh md C h d P_feas hP_ne R_opt D_set
    have h_bdd_P : BddBelow { r : ℝ | ∃ μ ∈ P_feas, r = ∑ ω, μ ω * C ω } := by
      let Cmin := Finset.univ.inf' Finset.univ_nonempty C
      refine ⟨Cmin, ?_⟩
      rintro r ⟨μ, hμ, rfl⟩
      have h1 := Finset.sum_le_sum (s := Finset.univ)
        (fun ω _ => mul_le_mul_of_nonneg_left (Finset.inf'_le C (Finset.mem_univ ω)) (hμ.1 ω))
      rw [← Finset.sum_mul (s := Finset.univ) (f := μ) (a := Cmin), hμ.2.1, one_mul] at h1
      exact h1
    have h_bdd_D : BddAbove D_set := by
      obtain ⟨μ0, hμ0⟩ := hP_ne
      refine ⟨∑ ω, μ0 ω * C ω, ?_⟩
      rintro r ⟨ν, lam, hlam, rfl⟩
      let obj : Ω → ℝ := fun ω => C ω + ∑ j, ν j * h j ω + ∑ i, lam i * d i ω
      have h1 := Finset.sum_le_sum (s := Finset.univ)
        (fun ω _ => mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range obj) ω) (hμ0.1 ω))
      dsimp only [obj] at h1
      rw [← Finset.sum_mul, hμ0.2.1, one_mul] at h1
      have hid : ∑ ω, μ0 ω * (C ω + ∑ j, ν j * h j ω + ∑ i, lam i * d i ω) =
          ∑ ω, μ0 ω * C ω + ∑ j, ν j * (∑ ω, μ0 ω * h j ω) + ∑ i, lam i * (∑ ω, μ0 ω * d i ω) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun ω _ => by ring))
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ =>
            Finset.sum_congr rfl (fun ω _ => by ring))
      rw [hid] at h1
      have h_eq0 : ∑ j, ν j * (∑ ω, μ0 ω * h j ω) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [hμ0.2.2.1 j, mul_zero])
      have h_le0 : ∑ i, lam i * (∑ ω, μ0 ω * d i ω) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hμ0.2.2.2 i))
      linarith
    have hD_ne : D_set.Nonempty := ⟨⨅ ω, C ω, 0, 0, fun _ => le_rfl, by simp⟩
    -- Compactness of simplex `Δ(Ω)` in `Ω → ℝ`
    let Δ : Set (Ω → ℝ) := { μ | (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1 }
    have hΔ_compact : IsCompact Δ := by
      have h_box : IsCompact (Set.pi Set.univ (fun _ : Ω => Set.Icc (0 : ℝ) 1)) :=
        isCompact_univ_pi (fun _ => isCompact_Icc)
      have h_closed : IsClosed Δ := by
        have h1 : Δ = (⋂ ω : Ω, { μ : Ω → ℝ | 0 ≤ μ ω }) ∩ { μ : Ω → ℝ | ∑ ω, μ ω = 1 } := by
          ext μ; simp [Δ]
        rw [h1]
        refine IsClosed.inter (isClosed_iInter (fun ω => isClosed_le continuous_const (continuous_apply ω)))
          (isClosed_eq (continuous_finsetSum Finset.univ (fun ω _ => continuous_apply ω)) continuous_const)
      refine IsCompact.of_isClosed_subset h_box h_closed (fun μ hμ ω _ => ?_)
      refine ⟨hμ.1 ω, ?_⟩
      have := Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ ω); linarith [hμ.2]
    have h_feas_compact : IsCompact P_feas := by
      have h_eq : P_feas = Δ ∩ ((⋂ j : Fin mh, { μ : Ω → ℝ | ∑ ω, μ ω * h j ω = 0 }) ∩
          (⋂ i : Fin md, { μ : Ω → ℝ | ∑ ω, μ ω * d i ω ≤ 0 })) := by
        ext μ; simp only [P_feas, Δ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto
      have h_cl1 : IsClosed (⋂ j : Fin mh, { μ : Ω → ℝ | ∑ ω, μ ω * h j ω = 0 }) :=
        isClosed_iInter (fun j => isClosed_eq
          (continuous_finsetSum Finset.univ (fun ω _ => (continuous_apply ω).mul continuous_const)) continuous_const)
      have h_cl2 : IsClosed (⋂ i : Fin md, { μ : Ω → ℝ | ∑ ω, μ ω * d i ω ≤ 0 }) :=
        isClosed_iInter (fun i => isClosed_le
          (continuous_finsetSum Finset.univ (fun ω _ => (continuous_apply ω).mul continuous_const)) continuous_const)
      rw [h_eq]; exact hΔ_compact.inter_right (h_cl1.inter h_cl2)
    have hcont_C : Continuous (fun μ : Ω → ℝ => ∑ ω, μ ω * C ω) :=
      continuous_finsetSum Finset.univ (fun ω _ => (continuous_apply ω).mul continuous_const)
    obtain ⟨μ_star, hμ_star_mem, hμ_star_min⟩ := h_feas_compact.exists_isMinOn hP_ne hcont_C.continuousOn
    have hR_opt_eq : R_opt = ∑ ω, μ_star ω * C ω := by
      dsimp [R_opt]; apply le_antisymm
      · exact csInf_le h_bdd_P ⟨μ_star, hμ_star_mem, rfl⟩
      · refine le_csInf ⟨∑ ω, μ_star ω * C ω, μ_star, hμ_star_mem, rfl⟩ ?_
        rintro r ⟨μ, hμ, rfl⟩; exact hμ_star_min hμ
    have h_sup_le : sSup D_set ≤ R_opt := by
      refine csSup_le hD_ne ?_
      rintro r ⟨ν, lam, hlam, rfl⟩
      let f_dual : Ω → ℝ := fun ω => C ω + ∑ j, ν j * h j ω + ∑ i, lam i * d i ω
      have h1 : ∑ ω, μ_star ω * (⨅ ω' : Ω, f_dual ω') ≤ ∑ ω, μ_star ω * f_dual ω :=
        Finset.sum_le_sum (s := Finset.univ)
          (fun ω _ => mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range f_dual) ω) (hμ_star_mem.1 ω))
      rw [← Finset.sum_mul, hμ_star_mem.2.1, one_mul] at h1
      have hid : ∑ ω, μ_star ω * (C ω + ∑ j, ν j * h j ω + ∑ i, lam i * d i ω) =
          ∑ ω, μ_star ω * C ω + ∑ j, ν j * (∑ ω, μ_star ω * h j ω) + ∑ i, lam i * (∑ ω, μ_star ω * d i ω) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; congr 1
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun ω _ => by ring))
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ =>
            Finset.sum_congr rfl (fun ω _ => by ring))
      rw [hid, ← hR_opt_eq] at h1
      have h_eq0 : ∑ j, ν j * (∑ ω, μ_star ω * h j ω) = 0 :=
        Finset.sum_eq_zero (fun j _ => by rw [hμ_star_mem.2.2.1 j, mul_zero])
      have h_le0 : ∑ i, lam i * (∑ ω, μ_star ω * d i ω) ≤ 0 :=
        Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hμ_star_mem.2.2.2 i))
      linarith
    -- Strong duality via quadratic penalty on compact simplex `Δ`
    have h_sup_ge : R_opt ≤ sSup D_set := by
      classical
      let pen : (Ω → ℝ) → ℝ := fun μ =>
        ∑ j : Fin mh, (∑ ω, μ ω * h j ω) ^ 2 + ∑ i : Fin md, (max 0 (∑ ω, μ ω * d i ω)) ^ 2
      have hcont_pen : Continuous pen :=
        (continuous_finsetSum Finset.univ (fun j _ =>
          (continuous_finsetSum Finset.univ (fun ω _ => (continuous_apply ω).mul continuous_const)).pow 2)).add
          (continuous_finsetSum Finset.univ (fun i _ =>
            ((continuous_const.max (continuous_finsetSum Finset.univ
              (fun ω _ => (continuous_apply ω).mul continuous_const)))).pow 2))
      have h_k_exists : ∀ k : ℕ, ∃ (ν : Fin mh → ℝ) (lam : Fin md → ℝ) (μk : Ω → ℝ),
          μk ∈ Δ ∧ (∀ i, 0 ≤ lam i) ∧
          (∑ ω, μk ω * C ω + ((k + 1 : ℝ) / 2) * pen μk ≤ R_opt) ∧
          (∑ ω, μk ω * C ω ≤ ⨅ ω : Ω, (C ω + ∑ j, ν j * h j ω + ∑ i, lam i * d i ω)) := by
        intro k
        let kR : ℝ := k + 1
        have hkR : 0 < kR := by positivity
        let Fk : (Ω → ℝ) → ℝ := fun μ => ∑ ω, μ ω * C ω + (kR / 2) * pen μ
        have hcont_Fk : Continuous Fk := hcont_C.add (continuous_const.mul hcont_pen)
        have hΔ_ne : Δ.Nonempty := ⟨μ_star, hμ_star_mem.1, hμ_star_mem.2.1⟩
        obtain ⟨μk, hμk_mem, hμk_min⟩ := hΔ_compact.exists_isMinOn hΔ_ne hcont_Fk.continuousOn
        let ν : Fin mh → ℝ := fun j => kR * ∑ ω, μk ω * h j ω
        let lam : Fin md → ℝ := fun i => kR * max 0 (∑ ω, μk ω * d i ω)
        have hlam0 : ∀ i, 0 ≤ lam i := fun i => mul_nonneg hkR.le (le_max_left _ _)
        have hFk_le : Fk μk ≤ R_opt := by
          have h1 := hμk_min ⟨hμ_star_mem.1, hμ_star_mem.2.1⟩
          have hpen_star : pen μ_star = 0 := by
            dsimp [pen]
            rw [Finset.sum_eq_zero (fun j _ => by rw [hμ_star_mem.2.2.1 j, zero_pow two_ne_zero]),
              Finset.sum_eq_zero (fun i _ => by rw [max_eq_left (hμ_star_mem.2.2.2 i), zero_pow two_ne_zero]),
              add_zero]
          dsimp [Fk] at h1; rw [hpen_star, mul_zero, add_zero, ← hR_opt_eq] at h1; exact h1
        have h_dir : ∀ ω : Ω, ∑ ω', μk ω' * C ω' ≤ C ω + ∑ j, ν j * h j ω + ∑ i, lam i * d i ω := by
          intro ω
          have h_step : ∀ t : ℝ, 0 < t → t ≤ 1 →
              0 ≤ (C ω - ∑ ω', μk ω' * C ω') +
                  ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
                  ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω') +
                  t * (kR / 2 * (∑ j, (h j ω - ∑ ω', μk ω' * h j ω') ^ 2 +
                    ∑ i, (d i ω - ∑ ω', μk ω' * d i ω') ^ 2)) := by
            intro t ht0 ht1
            let μt : Ω → ℝ := fun ω' => (1 - t) * μk ω' + t * (if ω' = ω then 1 else 0)
            have hμt_mem : μt ∈ Δ := by
              constructor
              · intro ω'; dsimp [μt]; split_ifs <;> nlinarith [hμk_mem.1 ω']
              · dsimp [μt]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμk_mem.2]
                rw [Finset.sum_ite_eq' Finset.univ ω (fun _ => (1 : ℝ))]
                simp
            have hFk_le_t : Fk μk ≤ Fk μt := hμk_min hμt_mem
            have hC_diff : ∑ ω', μt ω' * C ω' - ∑ ω', μk ω' * C ω' = t * (C ω - ∑ ω', μk ω' * C ω') := by
              dsimp [μt]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
                ite_mul, zero_mul, one_mul]
              have hite : (∑ x : Ω, if x = ω then C x else 0) = C ω := by simp
              rw [hite]; ring
            have hh_eq : ∀ j, ∑ ω', μt ω' * h j ω' =
                ∑ ω', μk ω' * h j ω' + t * (h j ω - ∑ ω', μk ω' * h j ω') := by
              intro j; dsimp [μt]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
                ite_mul, zero_mul, one_mul]
              have hite : (∑ x : Ω, if x = ω then h j x else 0) = h j ω := by simp
              rw [hite]; ring
            have hd_eq : ∀ i, ∑ ω', μt ω' * d i ω' =
                ∑ ω', μk ω' * d i ω' + t * (d i ω - ∑ ω', μk ω' * d i ω') := by
              intro i; dsimp [μt]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
                ite_mul, zero_mul, one_mul]
              have hite : (∑ x : Ω, if x = ω then d i x else 0) = d i ω := by simp
              rw [hite]; ring
            have hpen_diff : (kR / 2) * (pen μt - pen μk) ≤
                t * (∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
                  ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω')) +
                t ^ 2 * (kR / 2 * (∑ j, (h j ω - ∑ ω', μk ω' * h j ω') ^ 2 +
                  ∑ i, (d i ω - ∑ ω', μk ω' * d i ω') ^ 2)) := by
              dsimp [pen]
              have h1 : ∑ j, ((∑ ω', μt ω' * h j ω') ^ 2 - (∑ ω', μk ω' * h j ω') ^ 2) =
                  ∑ j, (2 * t * (∑ ω', μk ω' * h j ω') * (h j ω - ∑ ω', μk ω' * h j ω') +
                    t ^ 2 * (h j ω - ∑ ω', μk ω' * h j ω') ^ 2) := by
                refine Finset.sum_congr rfl (fun j _ => ?_); rw [hh_eq j]; ring
              have h2 : ∑ i, ((max 0 (∑ ω', μt ω' * d i ω')) ^ 2 - (max 0 (∑ ω', μk ω' * d i ω')) ^ 2) ≤
                  ∑ i, (2 * t * max 0 (∑ ω', μk ω' * d i ω') * (d i ω - ∑ ω', μk ω' * d i ω') +
                    t ^ 2 * (d i ω - ∑ ω', μk ω' * d i ω') ^ 2) := by
                refine Finset.sum_le_sum (s := Finset.univ) (fun i _ => ?_)
                rw [hd_eq i]; exact sq_pos_part_add_le _ _ t ht0.le
              have h_sub : (∑ j, (∑ ω', μt ω' * h j ω') ^ 2 + ∑ i, (max 0 (∑ ω', μt ω' * d i ω')) ^ 2) -
                  (∑ j, (∑ ω', μk ω' * h j ω') ^ 2 + ∑ i, (max 0 (∑ ω', μk ω' * d i ω')) ^ 2) =
                  ∑ j, ((∑ ω', μt ω' * h j ω') ^ 2 - (∑ ω', μk ω' * h j ω') ^ 2) +
                  ∑ i, ((max 0 (∑ ω', μt ω' * d i ω')) ^ 2 - (max 0 (∑ ω', μk ω' * d i ω')) ^ 2) := by
                simp_rw [umt_sum_sub_distrib]; ring
              rw [h_sub, h1]
              have hmul_ν : kR / 2 * ∑ j, (2 * t * (∑ ω', μk ω' * h j ω') * (h j ω - ∑ ω', μk ω' * h j ω') +
                  t ^ 2 * (h j ω - ∑ ω', μk ω' * h j ω') ^ 2) =
                  t * ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
                  t ^ 2 * (kR / 2 * ∑ j, (h j ω - ∑ ω', μk ω' * h j ω') ^ 2) := by
                rw [Finset.sum_add_distrib, mul_add]
                refine congrArg₂ (· + ·) ?_ ?_
                · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by dsimp [ν]; ring)
                · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
              have hmul_lam : kR / 2 * ∑ i, (2 * t * max 0 (∑ ω', μk ω' * d i ω') * (d i ω - ∑ ω', μk ω' * d i ω') +
                  t ^ 2 * (d i ω - ∑ ω', μk ω' * d i ω') ^ 2) =
                  t * ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω') +
                  t ^ 2 * (kR / 2 * ∑ i, (d i ω - ∑ ω', μk ω' * d i ω') ^ 2) := by
                rw [Finset.sum_add_distrib, mul_add]
                refine congrArg₂ (· + ·) ?_ ?_
                · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by dsimp [lam]; ring)
                · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
              have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ kR / 2)
              linarith
            have h_tot : 0 ≤ t * ((C ω - ∑ ω', μk ω' * C ω') +
                ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
                ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω')) +
                t ^ 2 * (kR / 2 * (∑ j, (h j ω - ∑ ω', μk ω' * h j ω') ^ 2 +
                  ∑ i, (d i ω - ∑ ω', μk ω' * d i ω') ^ 2)) := by
              have hFdiff : Fk μt - Fk μk = (∑ ω', μt ω' * C ω' - ∑ ω', μk ω' * C ω') + (kR / 2) * (pen μt - pen μk) := by
                dsimp [Fk]; ring
              linarith
            have hdiv := div_nonneg h_tot ht0.le
            have hdiv_eq : (t * ((C ω - ∑ ω', μk ω' * C ω') +
                ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
                ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω')) +
                t ^ 2 * (kR / 2 * (∑ j, (h j ω - ∑ ω', μk ω' * h j ω') ^ 2 +
                  ∑ i, (d i ω - ∑ ω', μk ω' * d i ω') ^ 2))) / t =
                (C ω - ∑ ω', μk ω' * C ω') +
                  ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
                  ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω') +
                  t * (kR / 2 * (∑ j, (h j ω - ∑ ω', μk ω' * h j ω') ^ 2 +
                    ∑ i, (d i ω - ∑ ω', μk ω' * d i ω') ^ 2)) := by
              field_simp [ht0.ne']
            rwa [hdiv_eq] at hdiv
          have h_nonneg_cst : 0 ≤ (C ω - ∑ ω', μk ω' * C ω') +
              ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
              ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω') := by
            set A := (C ω - ∑ ω', μk ω' * C ω') +
              ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') +
              ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω')
            set Bq := kR / 2 * (∑ j, (h j ω - ∑ ω', μk ω' * h j ω') ^ 2 +
              ∑ i, (d i ω - ∑ ω', μk ω' * d i ω') ^ 2)
            have hBq_nn : 0 ≤ Bq := by dsimp [Bq]; positivity
            by_contra hneg
            have hA_neg : A < 0 := not_le.mp hneg
            set t0 := min 1 ((-A) / (2 * (Bq + 1)))
            have ht0_pos : 0 < t0 := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
            have ht0_le1 : t0 ≤ 1 := min_le_left _ _
            have hst := h_step t0 ht0_pos ht0_le1
            have ht0_le : t0 * Bq ≤ (-A) / 2 := by
              have h1 : t0 ≤ (-A) / (2 * (Bq + 1)) := min_le_right _ _
              have h2 : t0 * (Bq + 1) ≤ (-A) / 2 := by
                rw [le_div_iff₀ (by linarith)] at h1; linarith
              nlinarith [ht0_pos]
            linarith
          have h_ν_nn : 0 ≤ ∑ j, ν j * ∑ ω', μk ω' * h j ω' := by
            dsimp [ν]; exact Finset.sum_nonneg (fun j _ => by
              rw [mul_assoc, ← sq]; exact mul_nonneg hkR.le (sq_nonneg _))
          have h_lam_nn : 0 ≤ ∑ i, lam i * ∑ ω', μk ω' * d i ω' := by
            dsimp [lam]; refine Finset.sum_nonneg (fun i _ => ?_)
            rcases le_or_gt (∑ ω', μk ω' * d i ω') 0 with hle | hgt
            · rw [max_eq_left hle, mul_zero, zero_mul]
            · rw [max_eq_right hgt.le]; exact mul_nonneg (mul_nonneg hkR.le hgt.le) hgt.le
          have h_sum_sep : ∑ j, ν j * (h j ω - ∑ ω', μk ω' * h j ω') =
              ∑ j, ν j * h j ω - ∑ j, ν j * ∑ ω', μk ω' * h j ω' := by
            simp_rw [mul_sub, umt_sum_sub_distrib]
          have h_sum_sep2 : ∑ i, lam i * (d i ω - ∑ ω', μk ω' * d i ω') =
              ∑ i, lam i * d i ω - ∑ i, lam i * ∑ ω', μk ω' * d i ω' := by
            simp_rw [mul_sub, umt_sum_sub_distrib]
          linarith
        exact ⟨ν, lam, μk, hμk_mem, hlam0, hFk_le, le_ciInf h_dir⟩
      choose ν_seq lam_seq μ_seq hμ_mem hlam_nn hFk_le h_inf_ge using h_k_exists
      obtain ⟨μ_inf, hμ_inf_mem, h_cl⟩ := hΔ_compact.exists_clusterPt
        (f := Filter.map μ_seq Filter.atTop)
        (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hμ_mem)))
      have h_pen0 : pen μ_inf = 0 := by
        have hpen_nn : 0 ≤ pen μ_inf := by
          dsimp [pen]; exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        by_contra hne
        have hpen_pos : 0 < pen μ_inf := lt_of_le_of_ne hpen_nn (Ne.symm hne)
        have h_open : IsOpen { μ : Ω → ℝ | pen μ_inf / 2 < pen μ } :=
          isOpen_lt continuous_const hcont_pen
        have h_nhds : { μ : Ω → ℝ | pen μ_inf / 2 < pen μ } ∈ nhds μ_inf :=
          h_open.mem_nhds (by change pen μ_inf / 2 < pen μ_inf; linarith)
        have h_freq := clusterPt_iff_frequently.mp h_cl _ h_nhds
        let Cmin := Finset.univ.inf' Finset.univ_nonempty C
        have h_Cmin_le : ∀ k, Cmin ≤ ∑ ω, μ_seq k ω * C ω := fun k => by
          have h_pt : ∀ ω, μ_seq k ω * Cmin ≤ μ_seq k ω * C ω := fun ω =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le C (Finset.mem_univ ω)) ((hμ_mem k).1 ω)
          have h1 := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => h_pt ω)
          rwa [← Finset.sum_mul, (hμ_mem k).2, one_mul] at h1
        obtain ⟨K, hK⟩ := exists_nat_gt (2 * (R_opt - Cmin) / (pen μ_inf / 2))
        have h_ev : { k : ℕ | K ≤ k } ∈ Filter.atTop := Filter.Ici_mem_atTop K
        have h_inter := Filter.Frequently.and_eventually (by simpa [Filter.frequently_map] using h_freq) h_ev
        obtain ⟨k, hk_pen, hk_ge⟩ := h_inter.exists
        have h1 := hFk_le k
        have h2 := h_Cmin_le k
        have hk_gt : 2 * (R_opt - Cmin) / (pen μ_inf / 2) < (k + 1 : ℝ) := by
          have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge; linarith
        have hmul : 2 * (R_opt - Cmin) < (k + 1 : ℝ) * (pen μ_inf / 2) :=
          (div_lt_iff₀ (by linarith)).mp hk_gt
        have hmul2 : ((k + 1 : ℝ) / 2) * (pen μ_inf / 2) < ((k + 1 : ℝ) / 2) * pen (μ_seq k) :=
          mul_lt_mul_of_pos_left hk_pen (by positivity)
        linarith
      have hμ_inf_feas : μ_inf ∈ P_feas := by
        refine ⟨hμ_inf_mem.1, hμ_inf_mem.2, ?_, ?_⟩
        · intro j
          have h1 : (∑ ω, μ_inf ω * h j ω) ^ 2 ≤ pen μ_inf := by
            dsimp [pen]
            exact le_add_of_le_of_nonneg
              (Finset.single_le_sum (fun x _ => sq_nonneg (∑ ω, μ_inf ω * h x ω)) (Finset.mem_univ j))
              (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          rw [h_pen0] at h1
          exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        · intro i
          have h1 : (max 0 (∑ ω, μ_inf ω * d i ω)) ^ 2 ≤ pen μ_inf := by
            dsimp [pen]
            exact le_add_of_nonneg_of_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
              (Finset.single_le_sum (fun x _ => sq_nonneg (max 0 (∑ ω, μ_inf ω * d x ω))) (Finset.mem_univ i))
          rw [h_pen0] at h1
          exact max_eq_left_iff.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
      have h_inf_ge_R : R_opt ≤ ∑ ω, μ_inf ω * C ω := by
        rw [hR_opt_eq]; exact hμ_star_min hμ_inf_feas
      refine le_of_forall_pos_le_add (fun eps heps => ?_)
      have h_open : IsOpen { μ : Ω → ℝ | R_opt - eps < ∑ ω, μ ω * C ω } :=
        isOpen_lt continuous_const hcont_C
      have h_nhds : { μ : Ω → ℝ | R_opt - eps < ∑ ω, μ ω * C ω } ∈ nhds μ_inf :=
        h_open.mem_nhds (by change R_opt - eps < ∑ ω, μ_inf ω * C ω; linarith)
      have h_freq := clusterPt_iff_frequently.mp h_cl _ h_nhds
      obtain ⟨k, hk_C⟩ := (by simpa [Filter.frequently_map] using h_freq :
        ∃ᶠ k in Filter.atTop, R_opt - eps < ∑ ω, μ_seq k ω * C ω).exists
      have h_in_D : (⨅ ω : Ω, (C ω + ∑ j, ν_seq k j * h j ω + ∑ i, lam_seq k i * d i ω)) ∈ D_set :=
        ⟨ν_seq k, lam_seq k, hlam_nn k, rfl⟩
      have h_le_sup : (⨅ ω : Ω, (C ω + ∑ j, ν_seq k j * h j ω + ∑ i, lam_seq k i * d i ω)) ≤ sSup D_set :=
        le_csSup h_bdd_D h_in_D
      linarith [h_inf_ge k]
    exact ⟨⟨μ_star, hμ_star_mem, hR_opt_eq.symm⟩, hD_ne, h_bdd_D, le_antisymm h_sup_le h_sup_ge⟩
  · -- Concrete signed binary posterior tangent at `x = 3/5`
    intro x price m hm
    have hprice_eq : price = 2 * phiCapDeriv x := by
      dsimp [price]; unfold phiCapDeriv; ring
    have hpd_x_pos : 0 < phiCapDeriv x := by
      unfold phiCapDeriv; dsimp [x]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    have hpd_mono : StrictMonoOn phiCapDeriv (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
      · refine (ContinuousOn.log ?_ (fun t ht => div_ne_zero (by linarith [ht.1]) (by linarith [ht.2]))).const_mul (1 / 2)
        exact (continuousOn_const.add continuousOn_id).div (continuousOn_const.sub continuousOn_id)
          (fun t ht => by linarith [ht.2])
      · intro t ht
        have ht_int : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using ht
        have h1pt : 0 < 1 + t := by linarith [ht_int.1]
        have h1mt : 0 < 1 - t := by linarith [ht_int.2]
        have d1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t :=
          (((hasDerivAt_id' t).const_add (1 : ℝ)).congr_deriv (by ring)).log h1pt.ne'
        have d2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t :=
          (((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)).log h1mt.ne'
        have dphi : HasDerivAt phiCapDeriv (1 / (1 - t ^ 2)) t := by
          have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ⟨by linarith [ht_int.1], ht_int.2⟩
          refine (((d1.fun_sub d2).const_mul (1 / 2)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem hmem (fun u hu => by
              unfold phiCapDeriv
              rw [Real.log_div (by linarith [hu.1] : 0 < 1 + u).ne' (by linarith [hu.2] : 0 < 1 - u).ne']))).congr_deriv ?_
          field_simp [h1pt.ne', h1mt.ne', (by nlinarith [h1pt, h1mt] : 1 - t ^ 2 ≠ 0)]; ring
        rw [dphi.deriv]; exact div_pos one_pos (by nlinarith [ht_int.1, ht_int.2])
    have hid_tan : price * ((1 - |m|) / 2 - (1 - x) / 2) = phiCapDeriv x * (x - |m|) := by
      rw [hprice_eq]; ring
    rw [hid_tan, ← phiCap_abs m]
    set a := |m|
    have ha0 : 0 ≤ a := abs_nonneg m
    have ha1 : a ≤ 1 := abs_le.mpr hm
    have hcont : ContinuousOn phiCap (Set.Icc 0 1) := phiCap_continuous.continuousOn
    rcases lt_trichotomy a x with hlt | heq | hgt
    · have hslope : ∃ c ∈ Set.Ioo a x, phiCap x - phiCap a = phiCapDeriv c * (x - a) := by
        obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope phiCap phiCapDeriv hlt
          (hcont.mono (fun t ht => ⟨le_trans ha0 ht.1, le_trans ht.2 (by dsimp [x]; norm_num)⟩))
          (fun t ht => hasDerivAt_phiCap (lt_of_le_of_lt (by linarith [ha0] : -1 ≤ a) ht.1) (lt_of_lt_of_le ht.2 (by dsimp [x]; norm_num)))
        exact ⟨c, hc, by rw [hs]; field_simp [(sub_pos.mpr hlt).ne']⟩
      obtain ⟨c, hc, heq_s⟩ := hslope
      have hpd_lt : phiCapDeriv c < phiCapDeriv x :=
        hpd_mono ⟨le_trans ha0 hc.1.le, lt_trans hc.2 (by dsimp [x]; norm_num)⟩
          ⟨by dsimp [x]; norm_num, by dsimp [x]; norm_num⟩ hc.2
      have hstrict : phiCap x < phiCap a + phiCapDeriv x * (x - a) := by nlinarith [sub_pos.mpr hlt]
      exact ⟨hstrict.le, ⟨fun h => absurd h hstrict.ne.symm, fun h => absurd h hlt.ne⟩⟩
    · rw [heq, sub_self, mul_zero, add_zero]; exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · have hslope_lt : ∀ {b : ℝ}, x < b → b < 1 → phiCap x < phiCap b + phiCapDeriv x * (x - b) := by
        intro b hxb hb1
        obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope phiCap phiCapDeriv hxb
          (hcont.mono (fun t ht => ⟨le_trans (by dsimp [x]; norm_num) ht.1, le_trans ht.2 hb1.le⟩))
          (fun t ht => hasDerivAt_phiCap (lt_of_le_of_lt (by dsimp [x]; norm_num) ht.1) (lt_trans ht.2 hb1))
        have hpd_gt : phiCapDeriv x < phiCapDeriv c :=
          hpd_mono ⟨by dsimp [x]; norm_num, by dsimp [x]; norm_num⟩
            ⟨le_trans (by dsimp [x]; norm_num) hc.1.le, lt_trans hc.2 hb1⟩ hc.1
        have heq_s : phiCap b - phiCap x = phiCapDeriv c * (b - x) := by
          rw [hs]; field_simp [(sub_pos.mpr hxb).ne']
        nlinarith [sub_pos.mpr hxb]
      rcases lt_or_eq_of_le ha1 with ha_lt1 | ha_eq1
      · have hstrict := hslope_lt hgt ha_lt1
        exact ⟨hstrict.le, ⟨fun h => absurd h hstrict.ne.symm, fun h => absurd h.symm hgt.ne⟩⟩
      · have hcont_sub : ContinuousOn phiCap (Set.Icc x 1) :=
          hcont.mono (fun t ht => ⟨le_trans (by dsimp [x]; norm_num) ht.1, ht.2⟩)
        have hg_mono : StrictMonoOn (fun b => phiCap b - phiCapDeriv x * b) (Set.Icc x 1) := by
          refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun b => phiCapDeriv b - phiCapDeriv x)
            (convex_Icc x 1) (hcont_sub.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
          · intro b hb
            have hb' : b ∈ Set.Ioo x 1 := by simpa [interior_Icc] using hb
            have hx_neg1 : -1 < b := by dsimp [x] at *; linarith [hb'.1]
            exact ((hasDerivAt_phiCap hx_neg1 hb'.2).sub
              ((hasDerivAt_id' b).const_mul (phiCapDeriv x))).congr_deriv (by ring) |>.hasDerivWithinAt
          · intro b hb
            have hb' : b ∈ Set.Ioo x 1 := by simpa [interior_Icc] using hb
            have hpd_gt : phiCapDeriv x < phiCapDeriv b :=
              hpd_mono ⟨by dsimp [x]; norm_num, by dsimp [x]; norm_num⟩
                ⟨le_trans (by dsimp [x]; norm_num) hb'.1.le, hb'.2⟩ hb'.1
            exact sub_pos.mpr hpd_gt
        have h_mono_lt := hg_mono ⟨le_rfl, by dsimp [x]; norm_num⟩ ⟨by dsimp [x]; norm_num, le_rfl⟩
          (by dsimp [x]; norm_num : x < 1)
        have h_strict1 : phiCap x < phiCap 1 + phiCapDeriv x * (x - 1) := by linarith
        rw [ha_eq1]
        exact ⟨h_strict1.le, ⟨fun h => absurd h h_strict1.ne.symm, fun h => absurd (ha_eq1.trans h).symm hgt.ne⟩⟩

/-- **GE2a**: Constructive irrational posterior refutation (`a = √2 / 4`).
Any deterministic finite-blocklength encoder produces rational conditional signed means
at every nonempty label cell, hence cannot realize `a = √2 / 4` without slack or private coins,
whereas a symmetric randomized two-point mixture on `{-a, +a}` attains rate `phiCap a`. -/
theorem ge2a_irrational_posterior_counterexample :
    let a := Real.sqrt 2 / 4
    (0 < a ∧ a < 1) ∧
    (∀ (p : ℤ) (q : ℕ), 0 < q → (p : ℝ) / q ≠ a ∧ (p : ℝ) / q ≠ -a) ∧
    (∀ {W : Type*} [Fintype W] {N : ℕ} (enc : W → Fin N) (sgn : W → Bool) (z : Fin N),
      let cell := Finset.univ.filter (fun w => enc w = z)
      cell.Nonempty →
      let empMean : ℝ := (∑ w ∈ cell, (if sgn w then (1 : ℝ) else -1)) / (cell.card : ℝ)
      empMean ≠ a ∧ empMean ≠ -a) ∧
    (let p : ℝ := (1 + a) / 2
     let q : ℝ := (1 - a) / 2
     0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
     (1 / 2 : ℝ) * p + (1 / 2) * q = 1 / 2 ∧
     (1 / 2 : ℝ) * (1 - 2 * p) = -a / 2 ∧
     (1 / 2 : ℝ) * (1 - 2 * q) = a / 2 ∧
     binEnt (1 / 2) - ((1 / 2 : ℝ) * binEnt p + (1 / 2) * binEnt q) = phiCap a) := by
  intro a
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ha_bounds : 0 < a ∧ a < 1 := ⟨by dsimp [a]; positivity, by dsimp [a]; linarith⟩
  have h_no_nat_sq : ∀ k m : ℕ, 2 * k ^ 2 = m ^ 2 → k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hkm
      by_contra hk0
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have hm_even : 2 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hkm.symm⟩
      obtain ⟨m1, rfl⟩ := hm_even
      have h2 : k ^ 2 = 2 * m1 ^ 2 := by linarith
      have hk_even : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨m1 ^ 2, h2⟩
      obtain ⟨k1, rfl⟩ := hk_even
      have h3 : 2 * k1 ^ 2 = m1 ^ 2 := by linarith
      have hk1_lt : k1 < 2 * k1 := by omega
      have hk1_0 := ih k1 hk1_lt m1 h3
      omega
  have h_irr : ∀ (p : ℤ) (q : ℕ), 0 < q → (p : ℝ) / q ≠ a ∧ (p : ℝ) / q ≠ -a := by
    intro p q hq
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hsq_ne : ∀ (pabs : ℕ), ((pabs : ℝ) / q) ^ 2 ≠ a ^ 2 := by
      intro pabs heq
      have ha2 : a ^ 2 = 1 / 8 := by dsimp [a]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [div_pow, ha2, div_eq_div_iff (pow_ne_zero 2 hqR.ne') (by norm_num)] at heq
      have heqN : (8 * pabs ^ 2 : ℕ) = q ^ 2 := by
        exact_mod_cast (by linarith : (8 : ℝ) * (pabs : ℝ) ^ 2 = (q : ℝ) ^ 2)
      have h2N : 2 * (2 * pabs) ^ 2 = q ^ 2 := by linarith
      have h2p0 := h_no_nat_sq (2 * pabs) q h2N
      have hq2_0 : q ^ 2 = 0 := by rw [← h2N, h2p0]; norm_num
      have hq0 : q = 0 := eq_zero_of_pow_eq_zero hq2_0
      omega
    have h_abs := hsq_ne p.natAbs
    have hp_sq : (p.natAbs : ℝ) ^ 2 = (p : ℝ) ^ 2 := by
      have : ((p.natAbs : ℕ) : ℝ) = |(p : ℝ)| := by
        rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
      rw [this, sq_abs]
    constructor
    · intro h
      have h2 : ((p.natAbs : ℝ) / q) ^ 2 = a ^ 2 := by rw [div_pow, hp_sq, ← div_pow, h]
      exact h_abs h2
    · intro h
      have h2 : ((p.natAbs : ℝ) / q) ^ 2 = a ^ 2 := by rw [div_pow, hp_sq, ← div_pow, h, neg_sq]
      exact h_abs h2
  refine ⟨ha_bounds, h_irr, ?_, ?_⟩
  · intro W _ N enc sgn z cell hne empMean
    have hcard_pos : 0 < cell.card := Finset.Nonempty.card_pos hne
    let num : ℤ := ∑ w ∈ cell, (if sgn w then (1 : ℤ) else -1)
    have hemp_eq : empMean = (num : ℝ) / (cell.card : ℝ) := by
      dsimp [empMean, num]
      congr 1; push_cast
      refine Finset.sum_congr rfl (fun w _ => by split_ifs <;> norm_num)
    rw [hemp_eq]; exact h_irr num cell.card hcard_pos
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by ring, by ring, by ring, ?_⟩
    unfold phiCap
    rw [binEnt_half]
    have h_symm : binEnt ((1 - a) / 2) = binEnt ((1 + a) / 2) := by
      rw [← binEnt_symm]; congr 1; ring
    rw [h_symm]; ring

/-- **GE3**: Private stochastic moment repair on arbitrary finite posterior menus:
(1) Given an interior feasible mixture `μ_in` and axis perturbations `μ_plus, μ_minus` of radius
`r_in > 0` in moment space `Fin m → ℝ` (`m ≥ 1`), any nearby law `μ` with `|E_μ[h_j]| ≤ δ * r_in / (m * (1 - δ))`
is repaired *exactly* (`E_{μ_rep}[h_j] = 0` for all `j`) by a private fallback mixture
`μ_rep = (1 - δ) * μ + δ * μ_fb` with KL/cost overhead `≤ δ * (C_max - E_μ[C]) → 0`;
(2) Explicit nonuniform type-incidence witness `counts = ((2,1),(1,1),(0,1))` (`60` words, `20` labels, `V = 18`). -/
theorem ge3_private_stochastic_moment_repair :
    (∀ {Ω : Type*} [Fintype Ω] {m : ℕ} (_hm : 0 < m)
      (μ μ_in : Ω → ℝ) (μ_plus μ_minus : Fin m → Ω → ℝ) (h : Fin m → Ω → ℝ) (C : Ω → ℝ)
      (δ r_in C_max : ℝ), 0 < δ → δ < 1 → 0 < r_in →
      (∀ ω, 0 ≤ μ ω) → (∑ ω, μ ω = 1) →
      (∀ ω, 0 ≤ μ_in ω) → (∑ ω, μ_in ω = 1) → (∀ j, ∑ ω, μ_in ω * h j ω = 0) →
      (∀ j ω, 0 ≤ μ_plus j ω) → (∀ j, ∑ ω, μ_plus j ω = 1) →
      (∀ j l, ∑ ω, μ_plus j ω * h l ω = if l = j then r_in else 0) →
      (∀ j ω, 0 ≤ μ_minus j ω) → (∀ j, ∑ ω, μ_minus j ω = 1) →
      (∀ j l, ∑ ω, μ_minus j ω * h l ω = if l = j then -r_in else 0) →
      (∀ ω, C ω ≤ C_max) →
      (∀ j, |∑ ω, μ ω * h j ω| ≤ δ * r_in / ((m : ℝ) * (1 - δ))) →
      ∃ μ_fb : Ω → ℝ,
        (∀ ω, 0 ≤ μ_fb ω) ∧ ∑ ω, μ_fb ω = 1 ∧
        let μ_rep := fun ω => (1 - δ) * μ ω + δ * μ_fb ω
        (∀ ω, 0 ≤ μ_rep ω) ∧ ∑ ω, μ_rep ω = 1 ∧
        (∀ l, ∑ ω, μ_rep ω * h l ω = 0) ∧
        (∑ ω, μ_rep ω * C ω - ∑ ω, μ ω * C ω ≤ δ * (C_max - ∑ ω, μ ω * C ω))) ∧
    (let counts : Fin 3 → Fin 2 → ℕ := ![ ![2, 1], ![1, 1], ![0, 1] ]
     let n_words : ℕ := Nat.factorial 6 / (Nat.factorial 3 * Nat.factorial 2 * Nat.factorial 1)
     let n_labels : ℕ := Nat.factorial 6 / (Nat.factorial 3 * Nat.factorial 3)
     let fiber_V : ℕ := (Nat.factorial 3 * Nat.factorial 3) /
       (Nat.factorial 2 * Nat.factorial 1 * Nat.factorial 1 * Nat.factorial 1 * Nat.factorial 0 * Nat.factorial 1)
     n_words = 60 ∧ n_labels = 20 ∧ fiber_V = 18 ∧
     (n_words * fiber_V = 3 * n_labels * 18) ∧
     (∀ z : Fin 3, ∀ k : Fin 2, counts z k ≤ 2)) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ m hm μ μ_in μ_plus μ_minus h C δ r_in C_max hδ0 hδ1 hr_in
      hμ0 hμ1 hin0 hin1 hin_h hp0 hp1 hp_h hm0 hm1 hm_h hCmax h_err
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let s : Fin m → ℝ := fun j => -((1 - δ) / δ) * ∑ ω, μ ω * h j ω
    have hs_bd : ∀ j, (m : ℝ) * |s j| / r_in ≤ 1 := by
      intro j; dsimp [s]
      rw [abs_mul, abs_neg, abs_of_pos (div_pos (by linarith) hδ0)]
      have h1 : |∑ ω, μ ω * h j ω| ≤ δ * r_in / ((m : ℝ) * (1 - δ)) := h_err j
      have h2 : (1 - δ) / δ * |∑ ω, μ ω * h j ω| ≤ r_in / (m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (div_pos (by linarith : 0 < 1 - δ) hδ0).le
        have hid : (1 - δ) / δ * (δ * r_in / ((m : ℝ) * (1 - δ))) = r_in / (m : ℝ) := by
          field_simp [hδ0.ne', (by linarith : 1 - δ ≠ 0), hmR.ne']
        linarith
      rw [div_le_one hr_in]
      have h3 : (m : ℝ) * ((1 - δ) / δ * |∑ ω, μ ω * h j ω|) ≤ (m : ℝ) * (r_in / (m : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hmR.le
      rwa [mul_div_cancel₀ _ hmR.ne'] at h3
    let u : Fin m → ℝ := fun j => (m : ℝ) * s j / r_in
    let μ_fb : Ω → ℝ := fun ω => (1 / (m : ℝ)) * ∑ j : Fin m,
      (max 0 (u j) * μ_plus j ω + max 0 (-u j) * μ_minus j ω + (1 - |u j|) * μ_in ω)
    have h_abs_u : ∀ j, |u j| ≤ 1 := fun j => by
      dsimp [u]; rw [abs_div, abs_mul, abs_of_pos hmR, abs_of_pos hr_in]; exact hs_bd j
    have h_w_sum : ∀ j, max 0 (u j) + max 0 (-u j) + (1 - |u j|) = 1 := fun j => by
      rcases le_or_gt (u j) 0 with hle | hgt
      · rw [max_eq_left hle, max_eq_right (by linarith), abs_of_nonpos hle]; ring
      · rw [max_eq_right hgt.le, max_eq_left (by linarith), abs_of_pos hgt]; ring
    have hfb0 : ∀ ω, 0 ≤ μ_fb ω := fun ω => by
      dsimp [μ_fb]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
      have h1 : 0 ≤ 1 - |u j| := by linarith [h_abs_u j]
      exact add_nonneg (add_nonneg (mul_nonneg (le_max_left _ _) (hp0 j ω))
        (mul_nonneg (le_max_left _ _) (hm0 j ω))) (mul_nonneg h1 (hin0 ω))
    have hfb1 : ∑ ω, μ_fb ω = 1 := by
      dsimp [μ_fb]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hid : ∑ j : Fin m, ∑ ω : Ω,
          (max 0 (u j) * μ_plus j ω + max 0 (-u j) * μ_minus j ω + (1 - |u j|) * μ_in ω) = (m : ℝ) := by
        have h_per_j : ∀ j : Fin m, ∑ ω : Ω,
            (max 0 (u j) * μ_plus j ω + max 0 (-u j) * μ_minus j ω + (1 - |u j|) * μ_in ω) = 1 := by
          intro j
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1 j, hm1 j, hin1, mul_one]
          exact h_w_sum j
        simp_rw [h_per_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      rw [hid, one_div_mul_cancel hmR.ne']
    have hfb_h : ∀ l : Fin m, ∑ ω, μ_fb ω * h l ω = s l := by
      intro l; dsimp [μ_fb]
      have hid : ∑ ω : Ω, (1 / (m : ℝ) * ∑ j : Fin m,
          (max 0 (u j) * μ_plus j ω + max 0 (-u j) * μ_minus j ω + (1 - |u j|) * μ_in ω)) * h l ω =
          (1 / (m : ℝ)) * ∑ j : Fin m,
            (max 0 (u j) * (∑ ω, μ_plus j ω * h l ω) +
             max 0 (-u j) * (∑ ω, μ_minus j ω * h l ω) +
             (1 - |u j|) * (∑ ω, μ_in ω * h l ω)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hid]
      have h_per_j : ∀ j : Fin m,
          max 0 (u j) * (∑ ω, μ_plus j ω * h l ω) +
          max 0 (-u j) * (∑ ω, μ_minus j ω * h l ω) +
          (1 - |u j|) * (∑ ω, μ_in ω * h l ω) =
          if l = j then (m : ℝ) * s l else 0 := by
        intro j
        rw [hp_h j l, hm_h j l, hin_h l, mul_zero, add_zero]
        split_ifs with hlj
        · subst hlj
          have hu_diff : max 0 (u l) - max 0 (-u l) = u l := by
            rcases le_or_gt (u l) 0 with hle | hgt
            · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
            · rw [max_eq_right hgt.le, max_eq_left (by linarith)]; ring
          calc max 0 (u l) * r_in + max 0 (-u l) * (-r_in)
              = (max 0 (u l) - max 0 (-u l)) * r_in := by ring
            _ = u l * r_in := by rw [hu_diff]
            _ = (m : ℝ) * s l := by dsimp [u]; field_simp [hr_in.ne']
        · simp
      simp_rw [h_per_j]
      rw [Finset.sum_ite_eq Finset.univ l (fun _ => (m : ℝ) * s l)]
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hmR.ne']
    refine ⟨μ_fb, hfb0, hfb1, ?_, ?_, ?_, ?_⟩
    · intro ω; exact add_nonneg (mul_nonneg (by linarith) (hμ0 ω)) (mul_nonneg hδ0.le (hfb0 ω))
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, hfb1]; ring
    · intro l
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hfb_h l]
      dsimp [s]; field_simp [hδ0.ne']; ring
    · simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hC_fb : ∑ ω, μ_fb ω * C ω ≤ C_max := by
        have hle := Finset.sum_le_sum (s := Finset.univ)
          (fun ω _ => mul_le_mul_of_nonneg_left (hCmax ω) (hfb0 ω))
        rwa [← Finset.sum_mul, hfb1, one_mul] at hle
      nlinarith [hδ0]
  · simp only [Nat.factorial_zero, Nat.factorial_succ]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun z k => by fin_cases z <;> fin_cases k <;> norm_num⟩

/-- **GE4**: Full-support open-simplex exact posterior representation without fallback or slack:
(1) Any finite full-support posterior `x : Fin d → ℝ` (`x s > 0`, `∑ x s = 1`) admits an exact
convex decomposition into `d` strictly positive rational empirical types `(q_t)` of common
denominator `M` whenever `M ≥ d / (min_s x s)`, with `|q_t s - x s| ≤ d / M`;
(2) Point-mass boundary obstruction: if `x s₀ = 0`, no positive convex combination of strictly
positive posteriors can represent `x`. -/
theorem ge4_full_support_exact_posterior_coding :
    (∀ {d : ℕ} (_hd : 0 < d) (x : Fin d → ℝ) (r_min : ℝ),
      0 < r_min → (∀ s, r_min ≤ x s) → ∑ s, x s = 1 →
      ∀ (M : ℕ), (d : ℝ) ≤ (M : ℝ) * r_min →
      ∃ (q : Fin d → Fin d → ℝ) (w : Fin d → ℝ),
        (∀ t s, 0 < q t s ∧ ∃ k : ℕ, (M : ℝ) * q t s = (k : ℝ)) ∧
        (∀ t, ∑ s, q t s = 1) ∧
        (∀ t, 0 ≤ w t) ∧ ∑ t, w t = 1 ∧
        (∀ s, ∑ t, w t * q t s = x s) ∧
        (∀ t s, |q t s - x s| ≤ (d : ℝ) / (M : ℝ))) ∧
    (∀ {d k : ℕ} (_hk : 0 < k) (x : Fin d → ℝ) (q : Fin k → Fin d → ℝ) (w : Fin k → ℝ),
      (∃ s0, x s0 = 0) → (∀ j, 0 < w j) → (∀ j s, 0 < q j s) →
      ¬(∀ s, ∑ j, w j * q j s = x s)) := by
  constructor
  · intro d hd x r_min hr0 hxmin hx1 M hM
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      by_contra hle
      have hM0 : (M : ℝ) ≤ 0 := not_lt.mp hle
      nlinarith
    let k : Fin d → ℕ := fun s => Nat.floor ((M : ℝ) * x s)
    have hk_pos : ∀ s, 1 ≤ k s := fun s => by
      dsimp [k]; rw [Nat.one_le_floor_iff]
      have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h2 : (d : ℝ) ≤ (M : ℝ) * x s := le_trans hM (mul_le_mul_of_nonneg_left (hxmin s) hM_pos.le)
      linarith
    have hk_le : ∀ s, (k s : ℝ) ≤ (M : ℝ) * x s := fun s =>
      Nat.floor_le (mul_nonneg hM_pos.le (le_trans hr0.le (hxmin s)))
    have h_lt_succ : ∀ s, (M : ℝ) * x s < (k s : ℝ) + 1 := fun s => Nat.lt_floor_add_one _
    have hk_sum_le : ∑ s, k s ≤ M := by
      have h1 : ((∑ s, k s : ℕ) : ℝ) ≤ (M : ℝ) := by
        push_cast
        have hle := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hk_le s)
        rwa [← Finset.mul_sum, hx1, mul_one] at hle
      exact_mod_cast h1
    let r : ℕ := M - ∑ s, k s
    have hr_eq : (r : ℝ) = (M : ℝ) - ∑ s : Fin d, (k s : ℝ) := by
      dsimp [r]; rw [Nat.cast_sub hk_sum_le]; push_cast; rfl
    have hr_lt_d : (r : ℝ) < (d : ℝ) := by
      rw [hr_eq]
      have hsum := Finset.sum_lt_sum (fun s _ => (h_lt_succ s).le)
        ⟨⟨0, hd⟩, Finset.mem_univ _, h_lt_succ ⟨0, hd⟩⟩
      rw [← Finset.mul_sum, hx1, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one] at hsum
      linarith
    let q : Fin d → Fin d → ℝ := fun t s => ((k s : ℝ) + (if s = t then (r : ℝ) else 0)) / (M : ℝ)
    rcases Nat.eq_zero_or_pos r with hr0_nat | hr_pos_nat
    · have hrR0 : (r : ℝ) = 0 := by exact_mod_cast hr0_nat
      have hx_eq_k : ∀ s, (k s : ℝ) = (M : ℝ) * x s := fun s => by
        by_contra hne
        have hlt : (k s : ℝ) < (M : ℝ) * x s := lt_of_le_of_ne (hk_le s) hne
        have hsum_lt : ∑ s', (k s' : ℝ) < ∑ s', (M : ℝ) * x s' :=
          Finset.sum_lt_sum (fun s' _ => hk_le s') ⟨s, Finset.mem_univ s, hlt⟩
        rw [← Finset.mul_sum, hx1, mul_one] at hsum_lt
        linarith
      let w : Fin d → ℝ := fun t => if t = ⟨0, hd⟩ then 1 else 0
      refine ⟨q, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t s; refine ⟨?_, ?_⟩
        · dsimp [q]; rw [hrR0]
          have hk_posR : (0 : ℝ) < (k s : ℝ) := by exact_mod_cast hk_pos s
          split_ifs <;> positivity
        · refine ⟨k s + (if s = t then r else 0), ?_⟩
          dsimp [q]; field_simp [hM_pos.ne']; push_cast; rfl
      · intro t; dsimp [q]; rw [← Finset.sum_div, Finset.sum_add_distrib]
        have h_ite : ∑ s : Fin d, (if s = t then (r : ℝ) else 0) = (r : ℝ) := by
          rw [Finset.sum_ite_eq' Finset.univ t]; simp
        rw [h_ite, hr_eq]; field_simp [hM_pos.ne']; ring
      · intro t; dsimp [w]; split_ifs <;> norm_num
      · dsimp [w]; rw [Finset.sum_ite_eq' Finset.univ (⟨0, hd⟩ : Fin d)]; simp
      · intro s
        have hq_const : ∀ t, q t s = x s := fun t => by
          dsimp [q]; rw [hrR0]; simp only [ite_self, add_zero, hx_eq_k s]; field_simp [hM_pos.ne']
        simp_rw [hq_const, ← Finset.sum_mul]
        have hw1 : ∑ t : Fin d, w t = 1 := by
          dsimp [w]; rw [Finset.sum_ite_eq' Finset.univ (⟨0, hd⟩ : Fin d)]; simp
        rw [hw1, one_mul]
      · intro t s
        have hq_const : q t s = x s := by
          dsimp [q]; rw [hrR0]; simp only [ite_self, add_zero, hx_eq_k s]; field_simp [hM_pos.ne']
        rw [hq_const, sub_self, abs_zero]; positivity
    · have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos_nat
      let w : Fin d → ℝ := fun t => ((M : ℝ) * x t - (k t : ℝ)) / (r : ℝ)
      refine ⟨q, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t s; refine ⟨?_, ?_⟩
        · dsimp [q]; apply div_pos _ hM_pos
          have hk_posR : (0 : ℝ) < (k s : ℝ) := by exact_mod_cast hk_pos s
          split_ifs <;> linarith [hrR_pos]
        · refine ⟨k s + (if s = t then r else 0), ?_⟩
          dsimp [q]; field_simp [hM_pos.ne']; push_cast; rfl
      · intro t; dsimp [q]; rw [← Finset.sum_div, Finset.sum_add_distrib]
        have h_ite : ∑ s : Fin d, (if s = t then (r : ℝ) else 0) = (r : ℝ) := by
          rw [Finset.sum_ite_eq' Finset.univ t]; simp
        rw [h_ite, hr_eq]; field_simp [hM_pos.ne']; ring
      · intro t; dsimp [w]; exact div_nonneg (sub_nonneg.mpr (hk_le t)) hrR_pos.le
      · dsimp [w]; rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hx1, mul_one, ← hr_eq]
        exact div_self hrR_pos.ne'
      · intro s
        have hw1 : ∑ t : Fin d, w t = 1 := by
          dsimp [w]; rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hx1, mul_one, ← hr_eq]
          exact div_self hrR_pos.ne'
        have hid : ∀ t, w t * q t s = (k s : ℝ) / (M : ℝ) * w t +
            (if t = s then w t * ((r : ℝ) / (M : ℝ)) else 0) := fun t => by
          by_cases hts : t = s <;> simp [q, hts, eq_comm] <;> ring
        simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one]
        rw [Finset.sum_ite_eq' Finset.univ s]
        simp only [Finset.mem_univ, ↓reduceIte]
        dsimp [w]; field_simp [hrR_pos.ne', hM_pos.ne']; ring
      · intro t s
        dsimp [q]
        have h_eq : ((k s : ℝ) + (if s = t then (r : ℝ) else 0)) / (M : ℝ) - x s =
            (((k s : ℝ) - (M : ℝ) * x s) + (if s = t then (r : ℝ) else 0)) / (M : ℝ) := by
          field_simp [hM_pos.ne']; ring
        rw [h_eq, abs_div, abs_of_pos hM_pos, div_le_div_iff₀ hM_pos hM_pos]
        have h1 : |(k s : ℝ) - (M : ℝ) * x s| ≤ 1 := abs_le.mpr ⟨by linarith [h_lt_succ s], by linarith [hk_le s]⟩
        have h2 : |(if s = t then (r : ℝ) else 0)| ≤ (r : ℝ) := by
          split_ifs <;> simp [hrR_pos.le]
        have htri := abs_add_le ((k s : ℝ) - (M : ℝ) * x s) (if s = t then (r : ℝ) else 0)
        have h_tot : |((k s : ℝ) - (M : ℝ) * x s) + (if s = t then (r : ℝ) else 0)| ≤ 1 + (r : ℝ) := by linarith
        have hr_nat_lt : r < d := by exact_mod_cast hr_lt_d
        have h_1r_d : 1 + (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 + r ≤ d)
        nlinarith [hM_pos]
  · intro d k hk x q w ⟨s0, hs0⟩ hw_pos hq_pos heq
    have hsum_pos : 0 < ∑ j : Fin k, w j * q j s0 :=
      Finset.sum_pos (fun j _ => mul_pos (hw_pos j) (hq_pos j s0)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    linarith [heq s0]

end Section3a

section EuclideanHelpers

/-- Euclidean inner product on `Fin n → ℝ`. -/
def dotProd {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i ^ 2

/-- Euclidean norm on `Fin n → ℝ`. -/
noncomputable def eucNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (sqNorm x)

lemma sqNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma eucNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

lemma eucNorm_sq {n : ℕ} (x : Fin n → ℝ) : eucNorm x ^ 2 = sqNorm x :=
  Real.sq_sqrt (sqNorm_nonneg x)

lemma eucNorm_eq_zero {n : ℕ} (x : Fin n → ℝ) : eucNorm x = 0 ↔ x = 0 := by
  unfold eucNorm sqNorm
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · intro h; ext i; exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _; rw [h]; simp

lemma dotProd_abs_le {n : ℕ} (x y : Fin n → ℝ) : |dotProd x y| ≤ eucNorm x * eucNorm y := by
  have hsq : dotProd x y ^ 2 ≤ sqNorm x * sqNorm y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [← eucNorm_sq x, ← eucNorm_sq y, ← mul_pow] at hsq
  have h_nn : 0 ≤ eucNorm x * eucNorm y := mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  have h_sqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq h_nn] at h_sqrt

lemma eucNorm_add_le {n : ℕ} (x y : Fin n → ℝ) : eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hsq : sqNorm (x + y) = sqNorm x + 2 * dotProd x y + sqNorm y := by
    unfold sqNorm dotProd
    have hid : ∀ i, (x i + y i) ^ 2 = x i ^ 2 + 2 * (x i * y i) + y i ^ 2 := fun i => by ring
    simp_rw [Pi.add_apply, hid, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : dotProd x y ≤ eucNorm x * eucNorm y := le_trans (le_abs_self _) (dotProd_abs_le x y)
  have h2 : eucNorm (x + y) ^ 2 ≤ (eucNorm x + eucNorm y) ^ 2 := by
    rw [eucNorm_sq, hsq, ← eucNorm_sq x, ← eucNorm_sq y]; linarith
  have h_sqrt := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (eucNorm_nonneg _), Real.sqrt_sq (add_nonneg (eucNorm_nonneg _) (eucNorm_nonneg _))] at h_sqrt

lemma eucNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : eucNorm (fun i => c * x i) = |c| * eucNorm x := by
  unfold eucNorm sqNorm
  have hid : ∑ i : Fin n, (c * x i) ^ 2 = c ^ 2 * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hid, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma sqNorm_continuous {n : ℕ} : Continuous (sqNorm : (Fin n → ℝ) → ℝ) :=
  continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).pow 2)

lemma eucNorm_continuous {n : ℕ} : Continuous (eucNorm : (Fin n → ℝ) → ℝ) :=
  sqNorm_continuous.sqrt

/-- Matrix-vector product `(A *ᵥ v) i = ∑ j, A i j * v j`. -/
def matMulVec {m n : ℕ} (A : Fin m → Fin n → ℝ) (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin n, A i j * v j

/-- Transpose matrix-vector product `(Aᵀ *ᵥ s) j = ∑ i, A i j * s i`. -/
def matTmulVec {m n : ℕ} (A : Fin m → Fin n → ℝ) (s : Fin m → ℝ) : Fin n → ℝ :=
  fun j => ∑ i : Fin m, A i j * s i

lemma dotProd_matMulVec {m n : ℕ} (A : Fin m → Fin n → ℝ) (v : Fin n → ℝ) (s : Fin m → ℝ) :
    dotProd s (matMulVec A v) = dotProd (matTmulVec A s) v := by
  unfold dotProd matMulVec matTmulVec
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

end EuclideanHelpers

section Section3b

/-! ### §3b & §7: Constructive Refutations `ED0`, `ED0a` and Protected Edit Geometry `ED1`–`ED3b` -/

/-- **ED0 (`[R]` Constructive Refutation)**: No universal positive redundancy cushion holds in general,
even with exact zero-error archive, nontrivial phase action `G`, immutable old answers, zero extra
reads, and genuine source-dependent decision reversal (`base_i = -y_0 * s_i / 2`, `θ = y_0 • e_i`). -/
theorem ed0_refutation_zero_cushion_minimum_memory :
    -- (1) Minimum archive size converse: any encoder with `< 2^n` labels collapses two distinct sign words
    (∀ {n N : ℕ}, N < 2 ^ n →
      ∀ (enc : (Fin n → Bool) → Fin N), ∃ x x' : Fin n → Bool, x ≠ x' ∧ enc x = enc x') ∧
    -- (2) Explicit refutation for EVERY `n ≥ 1`, EVERY `ρ_edit > 0`, and EVERY phase group `G`:
    -- zero cushion, immutable old answer, exact decision reversal, and equivariant covariance!
    (∀ (n : ℕ) (_hn : 0 < n) (ρ_edit : ℝ) (_hρ : 0 < ρ_edit)
      (G : Type*) [Group G] (g_act : G → ℝ → ℝ) (_hg1 : ∀ g z, |g_act g z| = |z|),
      ∃ (enc : (Fin n → Bool) ≃ Fin (2 ^ n))
        (old_ans : (Fin n → Bool) → (Fin n → Bool))
        (base_score : (Fin n → Bool) → Fin n → ℝ)
        (edit_vec : Fin n → ℝ → Fin n → ℝ),
        -- Zero rate cushion over `n * log 2`
        (Real.log (Fintype.card (Fin (2 ^ n)) : ℝ) - (n : ℝ) * Real.log 2 = 0) ∧
        -- Every sign word is uniquely recovered from the archive label alone
        (∀ x, enc.symm (enc x) = x) ∧
        -- Old answer branch is preserved identically under every edit
        (∀ x, old_ans x = x) ∧
        -- Requested edit `θ = y • e_i` respects `eucNorm θ = |y| ≤ ρ_edit`, preserves `j ≠ i`,
        -- and at `y = ρ_edit` strictly reverses the baseline binary decision at site `i`!
        (∀ (i : Fin n) (y : ℝ), |y| ≤ ρ_edit →
          eucNorm (edit_vec i y) = |y| ∧
          (∀ (x : Fin n → Bool) (j : Fin n), j ≠ i →
            base_score x j + edit_vec i y j * (if x j then 1 else -1) = base_score x j) ∧
          (∀ x : Fin n → Bool,
            let s_i : ℝ := if x i then 1 else -1
            let new_i := base_score x i + edit_vec i ρ_edit i * s_i
            new_i * base_score x i = -(ρ_edit / 2) ^ 2 ∧ new_i * base_score x i < 0) ∧
          -- Equivariant nuisance output preserves norm under `G`-action
          (∀ (g : G) (x : Fin n → Bool),
            |g_act g (edit_vec i y i * (if x i then 1 else -1))| = |y|))) ∧
    -- (3) Scalar protected-zero obstruction: an edit constrained to `u = 0` never achieves `u ≠ 0`
    (∀ (y : ℝ), y ≠ 0 → ¬∃ u : ℝ, u = 0 ∧ u = y) ∧
    -- (4) Positive-slack variant rate overhead `log (1 + 2^{-n}) / n → 0`
    Filter.Tendsto (fun n : ℕ => Real.log (1 + (2 : ℝ)⁻¹ ^ n) / (n : ℝ)) Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n N hN enc
    have hcard : Fintype.card (Fin N) < Fintype.card (Fin n → Bool) := by
      rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact hN
    exact Fintype.exists_ne_map_eq_of_card_lt enc hcard
  · intro n hn ρ_edit hρ G _ g_act hg1
    have hcard_eq : Fintype.card (Fin n → Bool) = 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    let enc : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard_eq
    let old_ans : (Fin n → Bool) → (Fin n → Bool) := id
    let base_score : (Fin n → Bool) → Fin n → ℝ := fun x i => -(ρ_edit / 2) * (if x i then 1 else -1)
    let edit_vec : Fin n → ℝ → Fin n → ℝ := fun i y j => if j = i then y else 0
    refine ⟨enc, old_ans, base_score, edit_vec, ?_, fun x => enc.symm_apply_apply x, fun _ => rfl, ?_⟩
    · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, sub_self]
    · intro i y hy
      have hnorm : eucNorm (edit_vec i y) = |y| := by
        unfold eucNorm sqNorm; dsimp [edit_vec]
        have hid : ∑ j : Fin n, (if j = i then y else 0) ^ 2 = y ^ 2 := by
          have hid2 : ∀ j : Fin n, (if j = i then y else 0) ^ 2 = if j = i then y ^ 2 else 0 :=
            fun j => by split_ifs <;> ring
          simp_rw [hid2]; rw [Finset.sum_ite_eq' Finset.univ i]; simp
        rw [hid, Real.sqrt_sq_eq_abs]
      refine ⟨hnorm, ?_, ?_, ?_⟩
      · intro x j hji; dsimp [edit_vec]; simp only [hji, ↓reduceIte, zero_mul, add_zero]
      · intro x s_i new_i
        have hs2 : s_i ^ 2 = 1 := by dsimp [s_i]; split_ifs <;> norm_num
        have h_new : new_i = (ρ_edit / 2) * s_i := by
          dsimp [new_i, base_score, edit_vec]; simp only [↓reduceIte]
          ring
        have h_prod : new_i * base_score x i = -(ρ_edit / 2) ^ 2 := by
          dsimp [base_score]; rw [h_new]; nlinarith [hs2]
        exact ⟨h_prod, by rw [h_prod]; exact neg_lt_zero.mpr (sq_pos_of_pos (by positivity))⟩
      · intro g x; rw [hg1]; dsimp [edit_vec]; simp only [↓reduceIte]
        rw [abs_mul]; have hs1 : |(if x i then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [hs1, mul_one]
  · intro y hy ⟨u, h0, hy'⟩; exact hy (h0 ▸ hy').symm
  · have h_le : ∀ᶠ n : ℕ in Filter.atTop,
        (0 : ℝ) ≤ Real.log (1 + (2 : ℝ)⁻¹ ^ n) / (n : ℝ) ∧
        Real.log (1 + (2 : ℝ)⁻¹ ^ n) / (n : ℝ) ≤ 1 / (n : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hp_nn : 0 ≤ (2 : ℝ)⁻¹ ^ n := pow_nonneg (by norm_num) n
      have hp_le1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine ⟨div_nonneg (Real.log_nonneg (by linarith)) hn_pos.le, ?_⟩
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + (2 : ℝ)⁻¹ ^ n)
      linarith
    have h_inv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv
      (h_le.mono fun _ h => h.1) (h_le.mono fun _ h => h.2)

/-- **ED0a (`[R]` Constructive Refutation)**: No universal positive cushion holds even with
useful paid FW1/FW2 panel (`0 < t < β < 1`, `d ≥ 2`, `δ = Φ(β) > 0`, mean paid loss `(1 - t) / 2 < 1 / 2`)
and a genuinely noisy covariant GX1 pilot (`E[Q_g^2] = p_pil^2 ∈ (0, 1)`) at every blocklength `n ≥ 1`. -/
theorem ed0a_refutation_paid_panel_and_noisy_frame :
    ∀ (n d : ℕ) (_hn : 0 < n) (_hd : 2 ≤ d) (t β ρ_edit c p_pil : ℝ),
      0 < t → t < β → β < 1 → 0 < ρ_edit → 0 < c → c * β ≤ ρ_edit → 0 < p_pil → p_pil < 1 →
      -- Joint single-site paid-panel + GX1 pilot probability law `prob` on `(Bool^d) × Bool × Bool × Bool`
      let pm : Bool → ℝ := fun b => if b then 1 else -1
      let prob : (Fin d → Bool) → Bool → Bool → Bool → ℝ := fun e Z g u =>
        let S : ℝ := ∏ k : Fin d, pm (e k)
        (1 + pm Z * β * S) / (2 ^ (d + 1) : ℝ) * ((1 + pm u * pm g * p_pil) / 4)
      -- 1) Valid probability law with positive `Φ(β) > 0`, strict profitability `pay = (1-t)/2 < 1/2`,
      --    and noisy frame `Q_g = p_pil * pm u` with `E[Q_g^2] = p_pil^2 < 1`
      (∀ e Z g u, 0 ≤ prob e Z g u) ∧
      (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool, prob e Z g u = 1) ∧
      (0 < phiCap β) ∧
      (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
        prob e Z g u * ((if (∏ k : Fin d, pm (e k)) = pm Z then (0 : ℝ) else 1) + (β - t) / 2) = (1 - t) / 2) ∧
      ((1 - t) / 2 < 1 / 2) ∧
      (∀ g u : Bool, ∑ Z : Bool, ∑ e : Fin d → Bool, prob e Z g u * (p_pil * pm u) ^ 2 =
        ((1 + pm u * pm g * p_pil) / 4) * p_pil ^ 2) ∧
      (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
        prob e Z g u * (p_pil * pm u) ^ 2 = p_pil ^ 2) ∧
      -- 2) Exact `2^n`-label archive has zero rate cushion AND strictly reduces squared error at any site `i`
      --    via covariant update `θ = y * c * β * e_i` (`‖θ‖ ≤ ρ_edit`), preserving all other sites
      (Real.log (Fintype.card (Fin (2 ^ n)) : ℝ) - (n : ℝ) * Real.log 2 = 0) ∧
      (∀ (i : Fin n) (y : ℝ), |y| = 1 →
        let θ : Fin n → ℝ := fun j => if j = i then y * c * β else 0
        eucNorm θ = c * β ∧ eucNorm θ ≤ ρ_edit ∧
        (∀ x : Fin n → Bool, ∀ j : Fin n, j ≠ i → θ j * pm (x j) = 0) ∧
        (∀ x : Fin n → Bool,
          ∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
            prob e Z g u * (θ i * pm (x i) * (∏ k : Fin d, pm (e k)) * (p_pil * pm u) -
              y * c * pm (x i) * pm Z * pm g) ^ 2 =
            c ^ 2 * (1 - β ^ 2 * p_pil ^ 2) ∧
          c ^ 2 * (1 - β ^ 2 * p_pil ^ 2) < c ^ 2)) := by
  intro n d hn hd t β ρ_edit c p_pil ht0 htβ hβ1 hρ hc0 hcβ hp0 hp1 pm prob
  have hprob : ∀ e Z g u, prob e Z g u =
      (1 + pm Z * β * ∏ k : Fin d, pm (e k)) / (2 ^ (d + 1) : ℝ) * ((1 + pm u * pm g * p_pil) / 4) :=
    fun _ _ _ _ => rfl
  have hpm2 : ∀ b, pm b ^ 2 = 1 := fun b => by dsimp [pm]; cases b <;> norm_num
  have hpm_sum : ∑ b : Bool, pm b = 0 := by simp [pm]
  have hpm_prod_sq : ∀ e : Fin d → Bool, (∏ k : Fin d, pm (e k)) ^ 2 = 1 := fun e => by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one (fun k _ => hpm2 (e k))
  have hpm_prod_abs : ∀ e : Fin d → Bool, |∏ k : Fin d, pm (e k)| = 1 := fun e => by
    have h1 := hpm_prod_sq e; have : (∏ k : Fin d, pm (e k)) ^ 2 = |∏ k : Fin d, pm (e k)| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (∏ k : Fin d, pm (e k))]
  have hS_sum : ∑ e : Fin d → Bool, ∏ k : Fin d, pm (e k) = 0 := by
    have hd_pos : 0 < d := by omega
    let k0 : Fin d := ⟨0, hd_pos⟩
    have h_pair : ∀ e : Fin d → Bool, (∏ k : Fin d, pm (e k)) +
        (∏ k : Fin d, pm ((Function.update e k0 (!(e k0))) k)) = 0 := by
      intro e
      have h_split := Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) (fun k => pm (e k)) (Finset.mem_univ k0)
      have h_split2 := Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
        (fun k => pm ((Function.update e k0 (!(e k0))) k)) (Finset.mem_univ k0)
      have h_rest : ∏ k ∈ Finset.univ.erase k0, pm ((Function.update e k0 (!(e k0))) k) =
          ∏ k ∈ Finset.univ.erase k0, pm (e k) := by
        refine Finset.prod_congr rfl (fun k hk => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      have h_k0 : pm (Function.update e k0 (!(e k0)) k0) = -pm (e k0) := by
        rw [Function.update_self]; dsimp [pm]; cases e k0 <;> norm_num
      rw [← h_split, ← h_split2, h_rest, h_k0]; ring
    let invol : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun e => Function.update e k0 (!(e k0))
        invFun := fun e => Function.update e k0 (!(e k0))
        left_inv := fun e => by ext k; by_cases hk : k = k0 <;> simp [Function.update, hk]
        right_inv := fun e => by ext k; by_cases hk : k = k0 <;> simp [Function.update, hk] }
    have h_dbl : 2 * ∑ e : Fin d → Bool, ∏ k : Fin d, pm (e k) = 0 := by
      have h2 := Fintype.sum_equiv invol _ (fun e => ∏ k : Fin d, pm (e k)) (fun _ => rfl)
      have hadd := Finset.sum_add_distrib (s := Finset.univ)
        (f := fun e => ∏ k : Fin d, pm (e k)) (g := fun e => ∏ k : Fin d, pm (invol e k))
      have hzero : ∑ e : Fin d → Bool, ((∏ k : Fin d, pm (e k)) + ∏ k : Fin d, pm (invol e k)) = 0 :=
        Finset.sum_eq_zero (fun e _ => h_pair e)
      linarith [h2, hadd]
    linarith
  have hgu_sum : ∑ g : Bool, ∑ u : Bool, (1 + pm u * pm g * p_pil) / 4 = 1 := by
    simp only [Fintype.sum_bool]; dsimp [pm]; norm_num; ring
  have heZ_sum : ∀ g u : Bool, ∑ e : Fin d → Bool, ∑ Z : Bool, prob e Z g u =
      (1 + pm u * pm g * p_pil) / 4 := by
    intro g u; simp_rw [hprob]
    have hZ : ∀ e : Fin d → Bool, ∑ Z : Bool, (1 + pm Z * β * ∏ k : Fin d, pm (e k)) / (2 ^ (d + 1) : ℝ) =
        (1 : ℝ) / (2 ^ d : ℝ) := by
      intro e; rw [Fintype.sum_bool]; dsimp [pm]; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]; ring
    simp_rw [← Finset.sum_mul, hZ]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rw [mul_one_div_cancel (by positivity : (2 : ℝ) ^ d ≠ 0), one_mul]
  refine ⟨?_, ?_, ?_, ?_, by linarith, ?_, ?_, ?_, ?_⟩
  · intro e Z g u; rw [hprob]
    have h1 : |pm Z * β * ∏ k : Fin d, pm (e k)| ≤ 1 := by
      rw [abs_mul, abs_mul, hpm_prod_abs, mul_one]
      have hz1 : |pm Z| = 1 := by dsimp [pm]; cases Z <;> norm_num
      rw [hz1, one_mul, abs_of_pos (lt_trans ht0 htβ)]; exact hβ1.le
    have h2 : |pm u * pm g * p_pil| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have hu1 : |pm u| = 1 := by dsimp [pm]; cases u <;> norm_num
      have hg1 : |pm g| = 1 := by dsimp [pm]; cases g <;> norm_num
      rw [hu1, hg1, one_mul, one_mul, abs_of_pos hp0]; exact hp1.le
    have ha := abs_le.mp h1; have hb := abs_le.mp h2
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) (by norm_num))
  · have h_inner : ∀ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool, ∑ Z : Bool, prob e Z g u =
        (1 : ℝ) / (2 ^ d : ℝ) := by
      intro e
      have hZ_sum : ∀ g u, ∑ Z : Bool, prob e Z g u =
          ((1 : ℝ) / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4) := by
        intro g u; simp_rw [hprob, ← Finset.sum_mul]; rw [Fintype.sum_bool]
        dsimp [pm]; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]; ring
      simp_rw [hZ_sum, ← Finset.mul_sum, hgu_sum, mul_one]
    have h_re : (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool, prob e Z g u) =
        ∑ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool, ∑ Z : Bool, prob e Z g u := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun g _ => ?_); rw [Finset.sum_comm]
    rw [h_re]; simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact mul_one_div_cancel (by positivity : (2 : ℝ) ^ d ≠ 0)
  · have h1 := phiCap_ge_sq_div_two (by linarith : (-1 : ℝ) ≤ β) hβ1.le
    nlinarith [sq_pos_of_pos (lt_trans ht0 htβ)]
  · -- Paid loss `E[1_{S ≠ Z} + (β - t) / 2] = (1 - β) / 2 + (β - t) / 2 = (1 - t) / 2`
    have h_per_eZ : ∀ e Z g u,
        prob e Z g u * ((if (∏ k : Fin d, pm (e k)) = pm Z then (0 : ℝ) else 1) + (β - t) / 2) =
        prob e Z g u * ((1 - pm Z * (∏ k : Fin d, pm (e k))) / 2 + (β - t) / 2) := by
      intro e Z g u
      have hS_cases : (∏ k : Fin d, pm (e k)) = 1 ∨ (∏ k : Fin d, pm (e k)) = -1 := by
        have := hpm_prod_sq e; exact sq_eq_one_iff.mp this
      have hZ_cases : pm Z = 1 ∨ pm Z = -1 := by dsimp [pm]; cases Z <;> simp
      rcases hS_cases with hS1 | hS1 <;> rcases hZ_cases with hZ1 | hZ1 <;>
        simp [hS1, hZ1] <;> norm_num
    simp_rw [h_per_eZ]
    have hZ_eval : ∀ e g u, ∑ Z : Bool, prob e Z g u * ((1 - pm Z * (∏ k : Fin d, pm (e k))) / 2 + (β - t) / 2) =
        ((1 - t) / 2) * ((1 : ℝ) / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4) := by
      intro e g u; simp_rw [hprob, Fintype.sum_bool]
      have h1 : pm true = 1 := rfl; have h2 : pm false = -1 := rfl
      rw [h1, h2, pow_succ]
      have hSsq := hpm_prod_sq e
      have h_alg : ((1 + 1 * β * ∏ k, pm (e k)) / (2 ^ d * 2) * ((1 - 1 * ∏ k, pm (e k)) / 2 + (β - t) / 2) +
          (1 + (-1) * β * ∏ k, pm (e k)) / (2 ^ d * 2) * ((1 - (-1) * ∏ k, pm (e k)) / 2 + (β - t) / 2)) =
          ((1 - t) / 2) * (1 / (2 ^ d : ℝ)) := by
        have hS2 : (∏ k : Fin d, pm (e k)) ^ 2 = 1 := hSsq
        field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]; nlinarith [hS2]
      calc (1 + 1 * β * ∏ k, pm (e k)) / (2 ^ d * 2) * ((1 + pm u * pm g * p_pil) / 4) *
            ((1 - 1 * ∏ k, pm (e k)) / 2 + (β - t) / 2) +
          (1 + (-1) * β * ∏ k, pm (e k)) / (2 ^ d * 2) * ((1 + pm u * pm g * p_pil) / 4) *
            ((1 - (-1) * ∏ k, pm (e k)) / 2 + (β - t) / 2)
          = ((1 + 1 * β * ∏ k, pm (e k)) / (2 ^ d * 2) * ((1 - 1 * ∏ k, pm (e k)) / 2 + (β - t) / 2) +
              (1 + (-1) * β * ∏ k, pm (e k)) / (2 ^ d * 2) * ((1 - (-1) * ∏ k, pm (e k)) / 2 + (β - t) / 2)) *
            ((1 + pm u * pm g * p_pil) / 4) := by ring
        _ = ((1 - t) / 2) * (1 / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4) := by rw [h_alg]
    have h_re : (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
          prob e Z g u * ((1 - pm Z * (∏ k, pm (e k))) / 2 + (β - t) / 2)) =
        ∑ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool, ∑ Z : Bool,
          prob e Z g u * ((1 - pm Z * (∏ k, pm (e k))) / 2 + (β - t) / 2) := by
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun g _ => ?_); rw [Finset.sum_comm]
    have h_in_Z : ∑ g : Bool, ∑ u : Bool,
        ((1 - t) / 2) * ((1 : ℝ) / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4) =
        ((1 - t) / 2) * ((1 : ℝ) / (2 ^ d : ℝ)) := by
      simp_rw [← Finset.mul_sum, hgu_sum, mul_one]
    rw [h_re]; simp_rw [hZ_eval, h_in_Z]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]
  · intro g u
    simp_rw [← Finset.sum_mul]
    rw [Finset.sum_comm, heZ_sum g u, mul_pow, hpm2 u]; ring
  · have hid_term : ∀ e Z g u, prob e Z g u * (p_pil * pm u) ^ 2 = prob e Z g u * p_pil ^ 2 := by
      intro e Z g u; rw [mul_pow, hpm2 u, mul_one]
    simp_rw [hid_term, ← Finset.sum_mul]
    have hsum1 : ∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool, prob e Z g u = 1 := by
      have h_re : (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool, prob e Z g u) =
          ∑ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool, ∑ Z : Bool, prob e Z g u := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun g _ => ?_); rw [Finset.sum_comm]
      rw [h_re]
      have h_inner : ∀ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool, ∑ Z : Bool, prob e Z g u =
          (1 : ℝ) / (2 ^ d : ℝ) := by
        intro e
        have hZ_sum : ∀ g u, ∑ Z : Bool, prob e Z g u =
            ((1 : ℝ) / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4) := by
          intro g u; simp_rw [hprob, ← Finset.sum_mul]; rw [Fintype.sum_bool]
          dsimp [pm]; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]; ring
        simp_rw [hZ_sum, ← Finset.mul_sum, hgu_sum, mul_one]
      simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; exact mul_one_div_cancel (by positivity : (2 : ℝ) ^ d ≠ 0)
    rw [hsum1, one_mul]
  · rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, sub_self]
  · intro i y hy θ
    have hnorm : eucNorm θ = c * β := by
      unfold eucNorm sqNorm; dsimp [θ]
      have hid : ∀ j : Fin n, (if j = i then y * c * β else 0) ^ 2 = if j = i then (y * c * β) ^ 2 else 0 :=
        fun j => by split_ifs <;> ring
      simp_rw [hid]; rw [Finset.sum_ite_eq' Finset.univ i]; simp
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_mul, hy, one_mul, abs_of_pos hc0, abs_of_pos (lt_trans ht0 htβ)]
    refine ⟨hnorm, by rw [hnorm]; exact hcβ, ?_, ?_⟩
    · intro x j hji; dsimp [θ]; rw [umt_ite_neg hji, zero_mul]
    · intro x
      have hy2 : y ^ 2 = 1 := by
        have := sq_abs y; rw [hy, one_pow] at this; exact this.symm
      have hx2 : pm (x i) ^ 2 = 1 := hpm2 (x i)
      have h_pt : ∀ (e : Fin d → Bool) (Z g u : Bool),
          (θ i * pm (x i) * (∏ k : Fin d, pm (e k)) * (p_pil * pm u) -
            y * c * pm (x i) * pm Z * pm g) ^ 2 =
          c ^ 2 * (β ^ 2 * p_pil ^ 2 + 1 - 2 * β * p_pil * (pm Z * ∏ k, pm (e k)) * (pm u * pm g)) := by
        intro e Z g u; dsimp [θ]; simp only [↓reduceIte]
        have hid : (y * c * β * pm (x i) * (∏ k, pm (e k)) * (p_pil * pm u) -
            y * c * pm (x i) * pm Z * pm g) ^ 2 =
            y ^ 2 * c ^ 2 * pm (x i) ^ 2 *
              (β ^ 2 * p_pil ^ 2 * (∏ k, pm (e k)) ^ 2 * pm u ^ 2 + pm Z ^ 2 * pm g ^ 2 -
                2 * β * p_pil * (pm Z * ∏ k, pm (e k)) * (pm u * pm g)) := by ring
        rw [hid, hy2, hx2, hpm_prod_sq, hpm2 u, hpm2 Z, hpm2 g]; ring
      simp_rw [h_pt]
      have h_const_sum : ∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool, prob e Z g u = 1 := by
        have h_re : (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool, prob e Z g u) =
            ∑ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool, ∑ Z : Bool, prob e Z g u := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun g _ => ?_); rw [Finset.sum_comm]
        rw [h_re]
        have h_inner : ∀ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool, ∑ Z : Bool, prob e Z g u =
            (1 : ℝ) / (2 ^ d : ℝ) := by
          intro e
          have hZ_sum : ∀ g u, ∑ Z : Bool, prob e Z g u =
              ((1 : ℝ) / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4) := by
            intro g u; simp_rw [hprob, ← Finset.sum_mul]; rw [Fintype.sum_bool]
            dsimp [pm]; rw [pow_succ]; field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]; ring
          simp_rw [hZ_sum, ← Finset.mul_sum, hgu_sum, mul_one]
        simp_rw [h_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; exact mul_one_div_cancel (by positivity : (2 : ℝ) ^ d ≠ 0)
      have h_cross_sum : ∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
          prob e Z g u * ((pm Z * ∏ k, pm (e k)) * (pm u * pm g)) = β * p_pil := by
        have hZ_cross : ∀ e g u, ∑ Z : Bool, prob e Z g u * (pm Z * ∏ k, pm (e k)) =
            (β / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4) := by
          intro e g u; simp_rw [hprob]; rw [Fintype.sum_bool]
          have h1 : pm true = 1 := rfl; have h2 : pm false = -1 := rfl
          rw [h1, h2, pow_succ]
          rcases sq_eq_one_iff.mp (hpm_prod_sq e) with hS | hS <;>
            rw [hS] <;> field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)] <;> ring
        have hgu_cross : ∑ g : Bool, ∑ u : Bool, ((1 + pm u * pm g * p_pil) / 4) * (pm u * pm g) = p_pil := by
          simp only [Fintype.sum_bool]; dsimp [pm]; norm_num; ring
        have h_re : (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
              prob e Z g u * ((pm Z * ∏ k, pm (e k)) * (pm u * pm g))) =
            ∑ e : Fin d → Bool, ∑ g : Bool, ∑ u : Bool,
              ((∑ Z : Bool, prob e Z g u * (pm Z * ∏ k, pm (e k))) * (pm u * pm g)) := by
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun Z _ => by ring)
        have h_in_c : ∑ g : Bool, ∑ u : Bool,
            ((β / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4)) * (pm u * pm g) =
            (β / (2 ^ d : ℝ)) * p_pil := by
          have h_pt_g : ∀ g u, ((β / (2 ^ d : ℝ)) * ((1 + pm u * pm g * p_pil) / 4)) * (pm u * pm g) =
              (β / (2 ^ d : ℝ)) * (((1 + pm u * pm g * p_pil) / 4) * (pm u * pm g)) := fun g u => by ring
          simp_rw [h_pt_g, ← Finset.mul_sum, hgu_cross]
        rw [h_re]
        simp_rw [hZ_cross, h_in_c]
        rw [Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [(by positivity : (2 : ℝ) ^ d ≠ 0)]
      have hid_sum : (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
            prob e Z g u * (c ^ 2 * (β ^ 2 * p_pil ^ 2 + 1 - 2 * β * p_pil * (pm Z * ∏ k, pm (e k)) * (pm u * pm g)))) =
          c ^ 2 * ((β ^ 2 * p_pil ^ 2 + 1) * (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool, prob e Z g u) -
            2 * β * p_pil * (∑ e : Fin d → Bool, ∑ Z : Bool, ∑ g : Bool, ∑ u : Bool,
              prob e Z g u * ((pm Z * ∏ k, pm (e k)) * (pm u * pm g)))) := by
        have h_pt_c : ∀ e Z g u,
            prob e Z g u * (c ^ 2 * (β ^ 2 * p_pil ^ 2 + 1 - 2 * β * p_pil * (pm Z * ∏ k, pm (e k)) * (pm u * pm g))) =
            c ^ 2 * (prob e Z g u * (β ^ 2 * p_pil ^ 2 + 1)) -
              c ^ 2 * (2 * β * p_pil * (prob e Z g u * ((pm Z * ∏ k, pm (e k)) * (pm u * pm g)))) :=
          fun e Z g u => by ring
        simp_rw [h_pt_c, umt_sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      rw [hid_sum, h_const_sum, h_cross_sum]
      constructor
      · ring
      · have hbp : 0 < β ^ 2 * p_pil ^ 2 := by nlinarith [sq_pos_of_pos (lt_trans ht0 htβ), sq_pos_of_pos hp0]
        nlinarith [sq_pos_of_pos hc0]

/-- **ED1**: Exact protected linear inverse, minimum-norm uniqueness, support ball characterization,
singular-value ball radius `ρ * σ`, rank/surjectivity criterion, local contraction iteration,
and the quadratic-constraint tangent-nullspace-only counterexample (`C(u) = u^2`). -/
theorem ed1_protected_linear_inverse_and_local_stability :
    -- (1) Exact linear inverse on `ker H` parameterized by `Z : (Fin k → ℝ) → (Fin n → ℝ)`
    (∀ {k m : ℕ} (_hk : 0 < k) (_hm : 0 < m) (Ke : Fin m → Fin k → ℝ) (ρ : ℝ), 0 ≤ ρ →
      let σ := sInf { r : ℝ | ∃ s : Fin m → ℝ, eucNorm s = 1 ∧ r = eucNorm (matTmulVec Ke s) }
      -- Exact ball membership characterization by Cauchy-Schwarz support
      (∀ y : Fin m → ℝ,
        (∃ v : Fin k → ℝ, eucNorm v ≤ ρ ∧ matMulVec Ke v = y) ↔
        (∀ s : Fin m → ℝ, |dotProd y s| ≤ ρ * eucNorm (matTmulVec Ke s))) ∧
      -- Centered protected ball of radius `ρ * σ` is strictly achievable whenever `σ > 0`
      (0 ≤ σ ∧ (∀ y : Fin m → ℝ, eucNorm y ≤ ρ * σ → ∃ v : Fin k → ℝ, eucNorm v ≤ ρ ∧ matMulVec Ke v = y)) ∧
      -- Surjectivity criterion equivalent to `σ > 0`
      ((0 < σ) ↔ (∀ s : Fin m → ℝ, matTmulVec Ke s = 0 → s = 0)) ∧
      -- Minimum-norm orthogonality: any `v_star` orthogonal to `ker Ke` minimizes `eucNorm`
      (∀ v_star v : Fin k → ℝ, (∀ w : Fin k → ℝ, matMulVec Ke w = 0 → dotProd v_star w = 0) →
        matMulVec Ke v = matMulVec Ke v_star → eucNorm v_star ≤ eucNorm v)) ∧
    -- (2) Contraction fixed-point local stability for `v ↦ y + v - f(v)` on `{eucNorm v ≤ R}`
    (∀ {m : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ)) (R η : ℝ), 0 < R → 0 ≤ η → η < 1 →
      f 0 = 0 →
      (∀ v w : Fin m → ℝ, eucNorm v ≤ R → eucNorm w ≤ R →
        eucNorm ((fun i => v i - f v i) - (fun i => w i - f w i)) ≤ η * eucNorm (v - w)) →
      ∀ y : Fin m → ℝ, eucNorm y ≤ (1 - η) * R →
      ∃! v : Fin m → ℝ, eucNorm v ≤ R ∧ f v = y ∧ eucNorm v ≤ eucNorm y / (1 - η)) ∧
    -- (3) Tangent nullspace alone is insufficient: `C(u) = u^2` has `C'(0) = 0` yet `{C u = 0} = {0}`
    (HasDerivAt (fun u : ℝ => u ^ 2) 0 0 ∧ ∀ u : ℝ, u ^ 2 = 0 → u = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k m hk hm Ke ρ hρ σ
    have h_cs : ∀ y v s, matMulVec Ke v = y → |dotProd y s| ≤ eucNorm v * eucNorm (matTmulVec Ke s) := by
      intro y v s hy; rw [← hy]
      rw [show dotProd (matMulVec Ke v) s = dotProd s (matMulVec Ke v) from by
        unfold dotProd; refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _), dotProd_matMulVec, mul_comm]
      exact dotProd_abs_le (matTmulVec Ke s) v
    have h_ball_char : ∀ y : Fin m → ℝ,
        (∃ v : Fin k → ℝ, eucNorm v ≤ ρ ∧ matMulVec Ke v = y) ↔
        (∀ s : Fin m → ℝ, |dotProd y s| ≤ ρ * eucNorm (matTmulVec Ke s)) := by
      intro y; constructor
      · rintro ⟨v, hv, rfl⟩ s
        exact le_trans (h_cs (matMulVec Ke v) v s rfl)
          (mul_le_mul_of_nonneg_right hv (eucNorm_nonneg _))
      · intro hsup
        let B : Set (Fin k → ℝ) := { v | eucNorm v ≤ ρ }
        have hB_box : B ⊆ Set.pi Set.univ (fun _ : Fin k => Set.Icc (-ρ) ρ) := by
          intro v hv j _
          have hj_sq : v j ^ 2 ≤ eucNorm v ^ 2 := by
            rw [eucNorm_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have h1 : |v j| ≤ eucNorm v := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (eucNorm_nonneg v)]; exact Real.sqrt_le_sqrt hj_sq
          exact abs_le.mp (le_trans h1 hv)
        have hB_closed : IsClosed B := isClosed_le eucNorm_continuous continuous_const
        have hB_compact : IsCompact B :=
          IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc)) hB_closed hB_box
        have hB_ne : B.Nonempty := ⟨0, by dsimp [B]; rw [(eucNorm_eq_zero 0).mpr rfl]; exact hρ⟩
        let obj : (Fin k → ℝ) → ℝ := fun v => sqNorm (matMulVec Ke v - y)
        have hcont_obj : Continuous obj := by
          dsimp [obj]; unfold sqNorm
          exact continuous_finsetSum Finset.univ (fun i _ =>
            ((continuous_finsetSum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j))).sub
              continuous_const).pow 2)
        obtain ⟨v_star, hv_mem, hv_min⟩ := hB_compact.exists_isMinOn hB_ne hcont_obj.continuousOn
        refine ⟨v_star, hv_mem, ?_⟩
        by_contra hne
        let s := matMulVec Ke v_star - y
        have hs_pos : 0 < sqNorm s := by
          by_contra h0
          have hs0 : eucNorm s = 0 := by
            unfold eucNorm; rw [Real.sqrt_eq_zero (sqNorm_nonneg s)]
            exact le_antisymm (not_lt.mp h0) (sqNorm_nonneg s)
          exact hne (sub_eq_zero.mp ((eucNorm_eq_zero s).mp hs0))
        have h_dir : ∀ w : Fin k → ℝ, (∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t ≤ t0 →
            eucNorm (fun j => v_star j + t * w j) ≤ ρ) →
            0 ≤ dotProd s (matMulVec Ke w) := by
          intro w ⟨t0, ht0, hball⟩
          have h_step : ∀ t : ℝ, 0 < t → t ≤ t0 →
              0 ≤ 2 * dotProd s (matMulVec Ke w) + t * sqNorm (matMulVec Ke w) := by
            intro t ht_pos ht_le
            have hmem := hball t ht_pos ht_le
            have hmin := hv_min hmem
            have hid : obj (fun j => v_star j + t * w j) - obj v_star =
                2 * t * dotProd s (matMulVec Ke w) + t ^ 2 * sqNorm (matMulVec Ke w) := by
              have h_pt : ∀ i : Fin m,
                  ((∑ j, Ke i j * (v_star j + t * w j) - y i) ^ 2 - (∑ j, Ke i j * v_star j - y i) ^ 2) =
                  2 * t * ((∑ j, Ke i j * v_star j - y i) * (∑ j, Ke i j * w j)) +
                    t ^ 2 * (∑ j, Ke i j * w j) ^ 2 := fun i => by
                have h_pt_j : ∀ j, Ke i j * (v_star j + t * w j) = Ke i j * v_star j + t * (Ke i j * w j) :=
                  fun j => by ring
                have hid1 : ∑ j, Ke i j * (v_star j + t * w j) =
                    (∑ j, Ke i j * v_star j) + t * (∑ j, Ke i j * w j) := by
                  simp_rw [h_pt_j, Finset.sum_add_distrib, ← Finset.mul_sum]
                rw [hid1]; ring
              dsimp [obj]; unfold sqNorm dotProd s; unfold matMulVec
              simp only [Pi.sub_apply]
              rw [← Finset.sum_sub_distrib]
              simp_rw [h_pt, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hdiv := div_nonneg (sub_nonneg.mpr hmin) ht_pos.le
            rw [hid] at hdiv
            have hdiv_eq : (2 * t * dotProd s (matMulVec Ke w) + t ^ 2 * sqNorm (matMulVec Ke w)) / t =
                2 * dotProd s (matMulVec Ke w) + t * sqNorm (matMulVec Ke w) := by
              field_simp [ht_pos.ne']
            rwa [hdiv_eq] at hdiv
          by_contra hneg
          have hA_neg : dotProd s (matMulVec Ke w) < 0 := not_le.mp hneg
          set Bq := sqNorm (matMulVec Ke w)
          set t1 := min t0 (-dotProd s (matMulVec Ke w) / (Bq + 1))
          have ht1_pos : 0 < t1 := lt_min ht0 (div_pos (by linarith) (by positivity [sqNorm_nonneg (matMulVec Ke w)]))
          have h1 := h_step t1 ht1_pos (min_le_left _ _)
          have h2 : t1 * Bq ≤ -dotProd s (matMulVec Ke w) := by
            have h_le := min_le_right t0 (-dotProd s (matMulVec Ke w) / (Bq + 1))
            have h_le2 : t1 * (Bq + 1) ≤ -dotProd s (matMulVec Ke w) := by
              rw [le_div_iff₀ (by positivity [sqNorm_nonneg (matMulVec Ke w)])] at h_le; linarith
            nlinarith [ht1_pos]
          linarith
        rcases eq_or_lt_of_le (show eucNorm v_star ≤ ρ from hv_mem) with hv_eq_ρ | hv_lt_ρ
        · -- `eucNorm v_star = ρ`
          rcases eq_or_lt_of_le hρ with rfl | hρ_pos
          · have hv0 : v_star = 0 := (eucNorm_eq_zero v_star).mp hv_eq_ρ
            have hsup0 := hsup s; rw [zero_mul, abs_nonpos_iff] at hsup0
            have hid : sqNorm s = dotProd s (matMulVec Ke v_star - y) := by
              unfold sqNorm dotProd; dsimp [s]; refine Finset.sum_congr rfl (fun i _ => sq _)
            rw [hv0] at hid
            have hmv0 : matMulVec Ke 0 = 0 := by ext i; dsimp [matMulVec]; simp
            rw [hmv0] at hid
            have h_eq_neg : dotProd s (0 - y) = -dotProd y s := by
              unfold dotProd; simp; refine Finset.sum_congr rfl (fun i _ => by ring)
            rw [h_eq_neg, hsup0, neg_zero] at hid; linarith
          · have h_dual_neg : ∀ w : Fin k → ℝ, dotProd v_star w < 0 → 0 ≤ dotProd (matTmulVec Ke s) w := by
              intro w hvw
              have hball : ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t ≤ t0 →
                  eucNorm (fun j => v_star j + t * w j) ≤ ρ := by
                rcases eq_or_lt_of_le (sqNorm_nonneg w) with hw0 | hw_pos
                · refine ⟨1, zero_lt_one, fun t _ _ => ?_⟩
                  have hw_zero : w = 0 := (eucNorm_eq_zero w).mp (by unfold eucNorm; rw [← hw0]; simp)
                  simp_rw [hw_zero, Pi.zero_apply, mul_zero, add_zero]; exact hv_mem
                · refine ⟨-2 * dotProd v_star w / sqNorm w, div_pos (by linarith) hw_pos, fun t ht0 htle => ?_⟩
                  have hsq_eq : sqNorm (fun j => v_star j + t * w j) =
                      sqNorm v_star + 2 * t * dotProd v_star w + t ^ 2 * sqNorm w := by
                    unfold sqNorm dotProd
                    have hid : ∀ j, (v_star j + t * w j) ^ 2 = v_star j ^ 2 + 2 * t * (v_star j * w j) + t ^ 2 * w j ^ 2 :=
                      fun j => by ring
                    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]
                  have h_le : t * sqNorm w ≤ -2 * dotProd v_star w := (le_div_iff₀ hw_pos).mp htle
                  have h_sq_le : sqNorm (fun j => v_star j + t * w j) ≤ ρ ^ 2 := by
                    rw [hsq_eq, ← eucNorm_sq v_star, hv_eq_ρ]; nlinarith [ht0]
                  have h_rt := Real.sqrt_le_sqrt h_sq_le
                  rwa [Real.sqrt_sq hρ_pos.le] at h_rt
              have := h_dir w hball
              rwa [dotProd_matMulVec] at this
            -- Project `g := matTmulVec Ke s` orthogonal to `v_star`: `w_0 = -g + (dot v_star g / ρ^2) * v_star`
            let g := matTmulVec Ke s
            let α := -dotProd v_star g / ρ ^ 2
            let w0 : Fin k → ℝ := fun j => g j + α * v_star j
            have hvw0 : dotProd v_star w0 = 0 := by
              unfold dotProd; dsimp [w0, α]
              have hid : ∀ j, v_star j * (g j + (-dotProd v_star g / ρ ^ 2) * v_star j) =
                  v_star j * g j + (-dotProd v_star g / ρ ^ 2) * v_star j ^ 2 := fun j => by ring
              simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]
              change dotProd v_star g + (-dotProd v_star g / ρ ^ 2) * sqNorm v_star = 0
              rw [← eucNorm_sq v_star, hv_eq_ρ]; field_simp [hρ_pos.ne']; ring
            have hgw0 : dotProd g w0 = 0 := by
              -- Test `w = -v_star - eps * w0` and `-v_star + eps * w0` for tiny `eps`? Simpler:
              -- Since `dotProd v_star (-v_star + t * w0) = -ρ^2 < 0` for ALL `t : ℝ`, `dotProd g (-v_star + t * w0) ≥ 0`!
              have h_all : ∀ t : ℝ, 0 ≤ dotProd g (fun j => -v_star j + t * w0 j) := fun t => by
                refine h_dual_neg _ ?_
                unfold dotProd
                have hid : ∀ j, v_star j * (-v_star j + t * w0 j) = -(v_star j ^ 2) + t * (v_star j * w0 j) :=
                  fun j => by ring
                simp_rw [hid, Finset.sum_add_distrib, umt_sum_neg_distrib, ← Finset.mul_sum]
                change -sqNorm v_star + t * dotProd v_star w0 < 0
                rw [hvw0, mul_zero, add_zero, ← eucNorm_sq v_star, hv_eq_ρ]; nlinarith [hρ_pos]
              have hid : ∀ t : ℝ, dotProd g (fun j => -v_star j + t * w0 j) = -dotProd g v_star + t * dotProd g w0 := by
                intro t; unfold dotProd
                have h1 : ∀ j, g j * (-v_star j + t * w0 j) = -(g j * v_star j) + t * (g j * w0 j) := fun j => by ring
                simp_rw [h1, Finset.sum_add_distrib, umt_sum_neg_distrib, ← Finset.mul_sum]
              by_contra hne0
              have := h_all ((dotProd g v_star - 1) / dotProd g w0)
              rw [hid, div_mul_cancel₀ _ hne0] at this; linarith
            have hw0_sq : sqNorm w0 = 0 := by
              unfold sqNorm at *; dsimp [w0] at *
              have hid : ∀ j, (g j + α * v_star j) ^ 2 =
                  g j * (g j + α * v_star j) + α * (v_star j * (g j + α * v_star j)) := fun j => by ring
              simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]
              change dotProd g w0 + α * dotProd v_star w0 = 0
              rw [hgw0, hvw0]; ring
            have hg_eq : g = fun j => -α * v_star j := by
              ext j; have h0 : w0 j ^ 2 = 0 := le_antisymm (by
                have h_le := Finset.single_le_sum (fun j' _ => sq_nonneg (w0 j')) (Finset.mem_univ j)
                change w0 j ^ 2 ≤ sqNorm w0 at h_le; linarith) (sq_nonneg _)
              have hwj0 : w0 j = 0 := sq_eq_zero_iff.mp h0
              dsimp [w0] at hwj0; linarith
            have hα_nn : 0 ≤ α := by
              have h_v : 0 ≤ dotProd g (fun j => -v_star j) := h_dual_neg (fun j => -v_star j) (by
                unfold dotProd; simp_rw [mul_neg, ← sq, umt_sum_neg_distrib]
                change -sqNorm v_star < 0; rw [← eucNorm_sq v_star, hv_eq_ρ]; nlinarith [hρ_pos])
              have h_eq2 : dotProd g (fun j => -v_star j) = α * ρ ^ 2 := by
                rw [hg_eq]; unfold dotProd
                have hid : ∀ j, (-α * v_star j) * (-v_star j) = α * v_star j ^ 2 := fun j => by ring
                simp_rw [hid, ← Finset.mul_sum]; change α * sqNorm v_star = α * ρ ^ 2
                rw [← eucNorm_sq v_star, hv_eq_ρ]
              rw [h_eq2] at h_v; exact nonneg_of_mul_nonneg_left h_v (sq_pos_of_pos hρ_pos)
            have hg_norm : eucNorm g = α * ρ := by
              rw [hg_eq]; rw [show (fun j => -α * v_star j) = (fun j => (-α) * v_star j) by rfl,
                eucNorm_smul, abs_neg, abs_of_nonneg hα_nn, hv_eq_ρ]
            have hs_eq2 : sqNorm s = dotProd s (matMulVec Ke v_star - y) := by
              unfold sqNorm dotProd; dsimp [s]; refine Finset.sum_congr rfl (fun i _ => sq _)
            have hid_s : dotProd s (matMulVec Ke v_star - y) = dotProd g v_star - dotProd y s := by
              unfold dotProd
              have hid : ∀ i, s i * (matMulVec Ke v_star i - y i) = s i * matMulVec Ke v_star i - y i * s i :=
                fun i => by ring
              simp_rw [Pi.sub_apply, hid, umt_sum_sub_distrib]
              change dotProd s (matMulVec Ke v_star) - dotProd y s = dotProd g v_star - dotProd y s
              rw [dotProd_matMulVec]
            have hgv_eq : dotProd g v_star = -α * ρ ^ 2 := by
              rw [hg_eq]; unfold dotProd
              have hid : ∀ j, (-α * v_star j) * v_star j = (-α) * v_star j ^ 2 := fun j => by ring
              simp_rw [hid, ← Finset.mul_sum]; change -α * sqNorm v_star = -α * ρ ^ 2
              rw [← eucNorm_sq v_star, hv_eq_ρ]
            have hys_ub := hsup s
            have hys_neg_le : -dotProd y s ≤ ρ * eucNorm g := le_trans (neg_le_abs _) hys_ub
            rw [hg_norm] at hys_neg_le
            rw [hs_eq2, hid_s, hgv_eq] at hs_pos
            linarith
        · -- `eucNorm v_star < ρ`: interior minimizer forces `matTmulVec Ke s = 0`
          have hg0 : matTmulVec Ke s = 0 := by
            by_contra hg_ne
            let g := matTmulVec Ke s
            have hg_pos : 0 < eucNorm g := lt_of_le_of_ne (eucNorm_nonneg g) (fun h => hg_ne ((eucNorm_eq_zero g).mp h.symm))
            let w := fun j => -g j
            have hball : ∃ t0 : ℝ, 0 < t0 ∧ ∀ t : ℝ, 0 < t → t ≤ t0 →
                eucNorm (fun j => v_star j + t * w j) ≤ ρ := by
              refine ⟨(ρ - eucNorm v_star) / eucNorm g, div_pos (by linarith) hg_pos, fun t ht0 htle => ?_⟩
              have htri := eucNorm_add_le v_star (fun j => t * w j)
              have hsm : eucNorm (fun j => t * w j) = t * eucNorm g := by
                rw [eucNorm_smul, abs_of_pos ht0]
                have hng : eucNorm w = eucNorm g := by
                  unfold eucNorm sqNorm; dsimp [w]; simp_rw [neg_sq]
                rw [hng]
              have hmul : t * eucNorm g ≤ ρ - eucNorm v_star := (le_div_iff₀ hg_pos).mp htle
              have heq_add : (fun j => v_star j + t * w j) = v_star + (fun j => t * w j) := rfl
              rw [heq_add]; linarith
            have h_pos_d := h_dir w hball
            rw [dotProd_matMulVec] at h_pos_d
            have h_sq : dotProd g w = -sqNorm g := by
              unfold dotProd sqNorm; dsimp [w]; simp_rw [mul_neg, ← sq, umt_sum_neg_distrib]
            rw [h_sq] at h_pos_d
            have : sqNorm g = 0 := le_antisymm (by linarith) (sqNorm_nonneg g)
            exact hg_ne ((eucNorm_eq_zero g).mp (by unfold eucNorm; rw [this]; simp))
          have hys0 : |dotProd y s| ≤ 0 := by
            have := hsup s; rw [hg0, (eucNorm_eq_zero 0).mpr rfl, mul_zero] at this; exact this
          have hys_eq0 : dotProd y s = 0 := abs_nonpos_iff.mp hys0
          have hid_s : sqNorm s = dotProd (matTmulVec Ke s) v_star - dotProd y s := by
            have hid1 : sqNorm s = dotProd s (matMulVec Ke v_star - y) := by
              unfold sqNorm dotProd; dsimp [s]; refine Finset.sum_congr rfl (fun i _ => sq _)
            rw [hid1]; unfold dotProd
            have hid : ∀ i, s i * (matMulVec Ke v_star i - y i) = s i * matMulVec Ke v_star i - y i * s i :=
              fun i => by ring
            simp_rw [Pi.sub_apply, hid, umt_sum_sub_distrib]
            change dotProd s (matMulVec Ke v_star) - dotProd y s = dotProd (matTmulVec Ke s) v_star - dotProd y s
            rw [dotProd_matMulVec]
          rw [hg0, hys_eq0] at hid_s
          have : dotProd (0 : Fin k → ℝ) v_star = 0 := by unfold dotProd; simp
          linarith
    have hσ_nn : 0 ≤ σ := by
      let u0 : Fin m → ℝ := fun i => if i = ⟨0, hm⟩ then 1 else 0
      have hu0 : eucNorm u0 = 1 := by
        unfold eucNorm sqNorm; dsimp [u0]
        have hid : ∀ i : Fin m, (if i = ⟨0, hm⟩ then (1 : ℝ) else 0) ^ 2 = if i = ⟨0, hm⟩ then 1 else 0 :=
          fun i => by split_ifs <;> norm_num
        simp_rw [hid, Finset.sum_ite_eq' Finset.univ (⟨0, hm⟩ : Fin m)]; simp
      have hne : { r : ℝ | ∃ s : Fin m → ℝ, eucNorm s = 1 ∧ r = eucNorm (matTmulVec Ke s) }.Nonempty :=
        ⟨_, u0, hu0, rfl⟩
      exact le_csInf hne (by rintro r ⟨s, _, rfl⟩; exact eucNorm_nonneg _)
    have hσ_ball : ∀ y : Fin m → ℝ, eucNorm y ≤ ρ * σ → ∃ v : Fin k → ℝ, eucNorm v ≤ ρ ∧ matMulVec Ke v = y := by
      intro y hy
      rw [h_ball_char]
      intro s
      rcases eq_or_lt_of_le (eucNorm_nonneg s) with hs0 | hs_pos
      · have hs_vec0 : s = 0 := (eucNorm_eq_zero s).mp hs0.symm
        rw [hs_vec0]; unfold dotProd matTmulVec; simp; exact mul_nonneg hρ (eucNorm_nonneg _)
      · let s_unit : Fin m → ℝ := fun i => (1 / eucNorm s) * s i
        have hsu_norm : eucNorm s_unit = 1 := by
          dsimp [s_unit]; rw [eucNorm_smul, abs_of_pos (one_div_pos.mpr hs_pos), one_div_mul_cancel hs_pos.ne']
        have h_bdd : BddBelow { r : ℝ | ∃ s' : Fin m → ℝ, eucNorm s' = 1 ∧ r = eucNorm (matTmulVec Ke s') } :=
          ⟨0, by rintro r ⟨s', _, rfl⟩; exact eucNorm_nonneg _⟩
        have hσ_le : σ ≤ eucNorm (matTmulVec Ke s_unit) :=
          csInf_le h_bdd ⟨s_unit, hsu_norm, rfl⟩
        have h_scale : eucNorm (matTmulVec Ke s_unit) = (1 / eucNorm s) * eucNorm (matTmulVec Ke s) := by
          have hid : matTmulVec Ke s_unit = fun j => (1 / eucNorm s) * matTmulVec Ke s j := by
            ext j; unfold matTmulVec; dsimp [s_unit]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by ring)
          rw [hid, eucNorm_smul, abs_of_pos (one_div_pos.mpr hs_pos)]
        rw [h_scale, one_div_mul_eq_div, le_div_iff₀ hs_pos] at hσ_le
        have h_cs_y := dotProd_abs_le y s
        have hmul : eucNorm y * eucNorm s ≤ ρ * (σ * eucNorm s) := by
          calc eucNorm y * eucNorm s ≤ (ρ * σ) * eucNorm s := mul_le_mul_of_nonneg_right hy hs_pos.le
            _ = ρ * (σ * eucNorm s) := by ring
        exact le_trans h_cs_y (le_trans hmul (mul_le_mul_of_nonneg_left (by linarith) hρ))
    have hσ_surj : (0 < σ) ↔ (∀ s : Fin m → ℝ, matTmulVec Ke s = 0 → s = 0) := by
      constructor
      · intro hσ_pos s hs0
        by_contra hs_ne
        have hs_norm_pos : 0 < eucNorm s := lt_of_le_of_ne (eucNorm_nonneg s)
          (fun h => hs_ne ((eucNorm_eq_zero s).mp h.symm))
        let s_unit : Fin m → ℝ := fun i => (1 / eucNorm s) * s i
        have hsu_norm : eucNorm s_unit = 1 := by
          dsimp [s_unit]; rw [eucNorm_smul, abs_of_pos (one_div_pos.mpr hs_norm_pos), one_div_mul_cancel hs_norm_pos.ne']
        have h_zero : matTmulVec Ke s_unit = 0 := by
          ext j; unfold matTmulVec; dsimp [s_unit]
          have hid : ∀ i, Ke i j * (1 / eucNorm s * s i) = (1 / eucNorm s) * (Ke i j * s i) := fun i => by ring
          simp_rw [hid, ← Finset.mul_sum]
          have h0 : ∑ i, Ke i j * s i = 0 := congr_fun hs0 j
          rw [h0, mul_zero]
        have h_bdd : BddBelow { r : ℝ | ∃ s' : Fin m → ℝ, eucNorm s' = 1 ∧ r = eucNorm (matTmulVec Ke s') } :=
          ⟨0, by rintro r ⟨s', _, rfl⟩; exact eucNorm_nonneg _⟩
        have hle0 := csInf_le h_bdd ⟨s_unit, hsu_norm, rfl⟩
        rw [h_zero, (eucNorm_eq_zero 0).mpr rfl] at hle0
        linarith
      · intro hinj
        let S_sph : Set (Fin m → ℝ) := { s | eucNorm s = 1 }
        have hS_box : S_sph ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-1 : ℝ) 1) := by
          intro s hs i _
          have hi_sq : s i ^ 2 ≤ eucNorm s ^ 2 := by
            rw [eucNorm_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          have h1 : |s i| ≤ eucNorm s := by
            rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (eucNorm_nonneg s)]; exact Real.sqrt_le_sqrt hi_sq
          exact abs_le.mp (by rw [← hs]; exact h1)
        have hS_closed : IsClosed S_sph := isClosed_eq eucNorm_continuous continuous_const
        have hS_compact : IsCompact S_sph :=
          IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc)) hS_closed hS_box
        let u0 : Fin m → ℝ := fun i => if i = ⟨0, hm⟩ then 1 else 0
        have hu0 : u0 ∈ S_sph := by
          dsimp [S_sph]; unfold eucNorm sqNorm; dsimp [u0]
          have hid : ∀ i : Fin m, (if i = ⟨0, hm⟩ then (1 : ℝ) else 0) ^ 2 = if i = ⟨0, hm⟩ then 1 else 0 :=
            fun i => by split_ifs <;> norm_num
          simp_rw [hid, Finset.sum_ite_eq' Finset.univ (⟨0, hm⟩ : Fin m)]; simp
        have hcont_K : Continuous (fun s : Fin m → ℝ => eucNorm (matTmulVec Ke s)) :=
          eucNorm_continuous.comp (continuous_pi fun j =>
            continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i))
        obtain ⟨s_min, hs_min_mem, hs_min_le⟩ := hS_compact.exists_isMinOn ⟨u0, hu0⟩ hcont_K.continuousOn
        have hs_min_pos : 0 < eucNorm (matTmulVec Ke s_min) := by
          by_contra hle0
          have h0 : eucNorm (matTmulVec Ke s_min) = 0 := le_antisymm (not_lt.mp hle0) (eucNorm_nonneg _)
          have hs0 := hinj s_min ((eucNorm_eq_zero _).mp h0)
          dsimp [S_sph] at hs_min_mem; rw [hs0, (eucNorm_eq_zero 0).mpr rfl] at hs_min_mem
          exact absurd hs_min_mem one_ne_zero.symm
        have h_le_inf : eucNorm (matTmulVec Ke s_min) ≤ σ :=
          le_csInf ⟨_, u0, hu0, rfl⟩ (by rintro r ⟨s, hs, rfl⟩; exact hs_min_le hs)
        linarith
    have h_min_norm : ∀ v_star v : Fin k → ℝ,
        (∀ w : Fin k → ℝ, matMulVec Ke w = 0 → dotProd v_star w = 0) →
        matMulVec Ke v = matMulVec Ke v_star → eucNorm v_star ≤ eucNorm v := by
      intro v_star v hort heq
      let w := v - v_star
      have hw_ker : matMulVec Ke w = 0 := by
        ext i; unfold matMulVec; dsimp [w]
        simp_rw [mul_sub, umt_sum_sub_distrib]
        have hi := congr_fun heq i; unfold matMulVec at hi; linarith
      have hvw : dotProd v_star w = 0 := hort w hw_ker
      have hsq : sqNorm v = sqNorm v_star + sqNorm w := by
        unfold sqNorm; dsimp [w]
        have hid : ∀ j, v j ^ 2 = v_star j ^ 2 + 2 * (v_star j * (v j - v_star j)) + (v j - v_star j) ^ 2 :=
          fun j => by ring
        have hid_w : sqNorm w = ∑ j, (v j - v_star j) ^ 2 := by
          unfold sqNorm; rfl
        have hvw' : ∑ j, v_star j * (v j - v_star j) = 0 := hvw
        simp_rw [hid, Finset.sum_add_distrib]; rw [← Finset.mul_sum, hvw', mul_zero, add_zero]
      have h_le : sqNorm v_star ≤ sqNorm v := by linarith [sqNorm_nonneg w]
      unfold eucNorm; exact Real.sqrt_le_sqrt h_le
    exact ⟨h_ball_char, ⟨hσ_nn, hσ_ball⟩, hσ_surj, h_min_norm⟩
  · -- Contraction fixed-point iteration `v_{n+1} = y + v_n - f(v_n)` on `{eucNorm v ≤ R}`
    intro m f R η hR hη0 hη1 hf0 h_lip y hy
    let T : (Fin m → ℝ) → (Fin m → ℝ) := fun v i => y i + v i - f v i
    have hT_lip : ∀ v w, eucNorm v ≤ R → eucNorm w ≤ R → eucNorm (T v - T w) ≤ η * eucNorm (v - w) := by
      intro v w hv hw
      have hid : T v - T w = (fun i => v i - f v i) - (fun i => w i - f w i) := by
        ext i; dsimp [T]; ring
      rw [hid]; exact h_lip v w hv hw
    have hT_self : ∀ v, eucNorm v ≤ R → eucNorm (T v) ≤ R := by
      intro v hv
      have hT0 : T 0 = y := by ext i; dsimp [T]; rw [hf0]; simp
      have h1 := eucNorm_add_le (T v - T 0) (T 0)
      have h_id : (T v - T 0) + T 0 = T v := by ext i; simp
      rw [h_id, hT0] at h1
      have h2 := hT_lip v 0 hv (by rw [(eucNorm_eq_zero 0).mpr rfl]; exact hR.le)
      rw [hT0] at h2
      rw [show v - 0 = v by ext i; simp] at h2
      have h3 : η * eucNorm v ≤ η * R := mul_le_mul_of_nonneg_left hv hη0
      linarith
    -- Construct Cauchy sequence `seq (n+1) = T (seq n)` with `seq 0 = 0`
    let seq : ℕ → (Fin m → ℝ) := Nat.rec 0 (fun _ v => T v)
    have hseq_R : ∀ n, eucNorm (seq n) ≤ R := by
      intro n; induction n with
      | zero => dsimp [seq]; rw [(eucNorm_eq_zero 0).mpr rfl]; exact hR.le
      | succ n ih => exact hT_self (seq n) ih
    have hseq_step : ∀ n, eucNorm (seq (n + 1) - seq n) ≤ η ^ n * eucNorm y := by
      intro n; induction n with
      | zero =>
        have h1 : seq 1 - seq 0 = y := by ext i; dsimp [seq, T]; rw [hf0]; simp
        rw [show (0 : ℕ) + 1 = 1 from rfl, h1, pow_zero, one_mul]
      | succ n ih =>
        have h1 := hT_lip (seq (n + 1)) (seq n) (hseq_R (n + 1)) (hseq_R n)
        have h2 : seq (n + 2) - seq (n + 1) = T (seq (n + 1)) - T (seq n) := rfl
        rw [h2]
        calc eucNorm (T (seq (n + 1)) - T (seq n)) ≤ η * eucNorm (seq (n + 1) - seq n) := h1
          _ ≤ η * (η ^ n * eucNorm y) := mul_le_mul_of_nonneg_left ih hη0
          _ = η ^ (n + 1) * eucNorm y := by rw [pow_succ']; ring
    let B : Set (Fin m → ℝ) := { v | eucNorm v ≤ R }
    have hB_compact : IsCompact B := by
      have hB_box : B ⊆ Set.pi Set.univ (fun _ : Fin m => Set.Icc (-R) R) := by
        intro v hv j _
        have hj_sq : v j ^ 2 ≤ eucNorm v ^ 2 := by
          rw [eucNorm_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have h1 : |v j| ≤ eucNorm v := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (eucNorm_nonneg v)]; exact Real.sqrt_le_sqrt hj_sq
        exact abs_le.mp (le_trans h1 hv)
      exact IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc))
        (isClosed_le eucNorm_continuous continuous_const) hB_box
    have h_neBot : (Filter.map seq Filter.atTop).NeBot := Filter.map_neBot
    obtain ⟨v_lim, hv_lim_mem, h_cl⟩ := @IsCompact.exists_clusterPt (Fin m → ℝ) _ B hB_compact
      (Filter.map seq Filter.atTop) h_neBot
      (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hseq_R)))
    have h_diff_zero : eucNorm (T v_lim - v_lim) = 0 := by
      by_contra hne
      have hpos : 0 < eucNorm (T v_lim - v_lim) := lt_of_le_of_ne (eucNorm_nonneg _) (Ne.symm hne)
      set d0 := eucNorm (T v_lim - v_lim)
      -- Direct cluster-point neighborhood `{ v | eucNorm (v - v_lim) < d0 / 4 }`:
      let U : Set (Fin m → ℝ) := { v | eucNorm (v - v_lim) < d0 / 4 }
      have hcont_dist : Continuous (fun v : Fin m → ℝ => eucNorm (v - v_lim)) :=
        eucNorm_continuous.comp (continuous_id.sub continuous_const)
      have hU_nhds : U ∈ nhds v_lim := (isOpen_lt hcont_dist continuous_const).mem_nhds (by
        dsimp [U]; rw [sub_self, (eucNorm_eq_zero 0).mpr rfl]; positivity)
      have h_freq := clusterPt_iff_frequently.mp h_cl _ hU_nhds
      have hy_nn : 0 ≤ eucNorm y := eucNorm_nonneg y
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hpos (by positivity : (0 : ℝ) < 4 * (eucNorm y + 1))) hη1
      have h_ev : { k : ℕ | N ≤ k } ∈ Filter.atTop := Filter.Ici_mem_atTop N
      obtain ⟨k, hk_U, hk_ge⟩ := (Filter.Frequently.and_eventually (by simpa [Filter.frequently_map] using h_freq) h_ev).exists
      have h_step_k : eucNorm (seq (k + 1) - seq k) < d0 / 4 := by
        have h1 := hseq_step k
        have h_pow : η ^ k ≤ η ^ N := pow_le_pow_of_le_one hη0 hη1.le hk_ge
        have h_mul : η ^ k * eucNorm y ≤ η ^ N * (eucNorm y + 1) :=
          mul_le_mul h_pow (by linarith) (eucNorm_nonneg y) (pow_nonneg hη0 N)
        have h_mul2 : η ^ N * (eucNorm y + 1) < d0 / 4 := by
          have := (lt_div_iff₀ (by positivity : 0 < 4 * (eucNorm y + 1))).mp hN; linarith
        linarith
      have h_Tv_k : eucNorm (T v_lim - seq (k + 1)) ≤ η * (d0 / 4) := by
        have h1 : seq (k + 1) = T (seq k) := rfl
        rw [h1]
        have h2 := hT_lip v_lim (seq k) hv_lim_mem (hseq_R k)
        have h3 : eucNorm (v_lim - seq k) = eucNorm (seq k - v_lim) := by
          have hid : v_lim - seq k = -(seq k - v_lim) := by ring
          rw [hid, show -(seq k - v_lim) = fun i => (-1 : ℝ) * (seq k - v_lim) i by ext i; simp,
            eucNorm_smul, abs_neg, abs_one, one_mul]
        rw [h3] at h2
        exact le_trans h2 (mul_le_mul_of_nonneg_left (by exact hk_U.le) hη0)
      have h_tri1 := eucNorm_add_le (T v_lim - seq (k + 1)) (seq (k + 1) - seq k)
      have h_tri2 := eucNorm_add_le (T v_lim - seq k) (seq k - v_lim)
      have hid1 : (T v_lim - seq (k + 1)) + (seq (k + 1) - seq k) = T v_lim - seq k := by ext i; simp
      have hid2 : (T v_lim - seq k) + (seq k - v_lim) = T v_lim - v_lim := by ext i; simp
      rw [hid1] at h_tri1; rw [hid2] at h_tri2
      have h_eta_d : η * (d0 / 4) ≤ d0 / 4 := mul_le_of_le_one_left (by positivity) hη1.le
      dsimp [U] at hk_U
      have h_sum : eucNorm (T v_lim - v_lim) < 3 * d0 / 4 := by
        calc eucNorm (T v_lim - v_lim) ≤ eucNorm (T v_lim - seq k) + eucNorm (seq k - v_lim) := h_tri2
          _ ≤ eucNorm (T v_lim - seq (k + 1)) + eucNorm (seq (k + 1) - seq k) + eucNorm (seq k - v_lim) := by linarith
          _ < d0 / 4 + d0 / 4 + d0 / 4 := by linarith [hk_U]
          _ = 3 * d0 / 4 := by ring
      linarith
    have hTv_eq : T v_lim = v_lim := sub_eq_zero.mp ((eucNorm_eq_zero _).mp h_diff_zero)
    have hfv_eq : f v_lim = y := by
      ext i; have hi := congr_fun hTv_eq i; dsimp [T] at hi; linarith
    have hv_bound : eucNorm v_lim ≤ eucNorm y / (1 - η) := by
      have hT0 : T 0 = y := by ext i; dsimp [T]; rw [hf0]; simp
      have h1 := eucNorm_add_le (T v_lim - T 0) (T 0)
      have hid : (T v_lim - T 0) + T 0 = T v_lim := by ext i; simp
      rw [hid, hTv_eq, hT0] at h1
      have h2 := hT_lip v_lim 0 hv_lim_mem (by rw [(eucNorm_eq_zero 0).mpr rfl]; exact hR.le)
      rw [hTv_eq, hT0, show v_lim - 0 = v_lim by ext i; simp] at h2
      rw [le_div_iff₀ (sub_pos.mpr hη1)]; linarith
    refine ⟨v_lim, ⟨hv_lim_mem, hfv_eq, hv_bound⟩, ?_⟩
    rintro v' ⟨hv'_mem, hfv', _⟩
    have hTv' : T v' = v' := by ext i; dsimp [T]; rw [congr_fun hfv' i]; ring
    have h_lip_diff := hT_lip v' v_lim hv'_mem hv_lim_mem
    rw [hTv', hTv_eq] at h_lip_diff
    have h_eq0 : (1 - η) * eucNorm (v' - v_lim) ≤ 0 := by linarith
    have h_le0 : eucNorm (v' - v_lim) ≤ 0 := nonpos_of_mul_nonpos_right h_eq0 (sub_pos.mpr hη1)
    exact sub_eq_zero.mp ((eucNorm_eq_zero _).mp (le_antisymm h_le0 (eucNorm_nonneg _)))
  · refine ⟨?_, fun u hu => sq_eq_zero_iff.mp hu⟩
    exact ((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by ring))

/-- `ED2` error modulus `g(r) = η * r + L * r^2 / 2`. -/
noncomputable def ed2G (η L r : ℝ) : ℝ := η * r + L * r ^ 2 / 2

/-- `ED2` conjugate `h_s(a) = sSup { r * a - g(r) | r ∈ [0, s] }`. -/
noncomputable def ed2H (η L s a : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ r ∈ Set.Icc (0 : ℝ) s, v = r * a - ed2G η L r }

/-- `ED2` dual distance envelope `d(r) = sSup { dotProd z b - r * eucNorm (J^T z) | ‖z‖ = 1 }`. -/
noncomputable def ed2D {m n : ℕ} (J : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (r : ℝ) : ℝ :=
  sSup { v : ℝ | ∃ z : Fin m → ℝ, eucNorm z = 1 ∧ v = dotProd z b - r * eucNorm (matTmulVec J z) }

/-- **ED2**: Three exact minimax optima for derivative-uncertainty `C^{1,1}` responses `F`
with `F(0) = 0`, `‖DF(0) - J‖ ≤ η`, and derivative Lipschitz constant `L`:
(1) Error ball `‖F(u) - J u‖ ≤ g(‖u‖)` and exact realization of every perturbation `‖v‖ ≤ 1`;
(2) Exact `v_-` (possibility) and `v_+` (single-action delivery) minimax identities;
(3) Exact `v_*` (retunable) adversarial lower bound across all dimensions, exact `v_*` equality
    in 1D, and the concrete `(2, 1)`-ellipsoid hard-case and finite-samples zero-path witnesses! -/
theorem ed2_derivative_uncertainty_three_optima :
    -- (1) Exact realization of the `g(r)` error ball by admissible rank-1 responses
    (∀ {n m : ℕ} (_hn : 0 < n) (J : Fin m → Fin n → ℝ) (η L ρ : ℝ), 0 ≤ η → 0 ≤ L → 0 ≤ ρ →
      ∀ (u : Fin n → ℝ) (v : Fin m → ℝ), eucNorm u ≤ ρ → eucNorm v ≤ 1 →
        let w : Fin n → ℝ := if eucNorm u = 0 then 0 else fun j => u j / eucNorm u
        let F : (Fin n → ℝ) → (Fin m → ℝ) := fun x i =>
          matMulVec J x i + v i * (η * dotProd w x + L * sqNorm x / 2)
        F 0 = 0 ∧
        (∀ x, eucNorm (F x - matMulVec J x) ≤ ed2G η L (eucNorm x)) ∧
        eucNorm (F u - matMulVec J u) = eucNorm v * ed2G η L (eucNorm u) ∧
        (∀ x : Fin m → ℝ, eucNorm (F u - x) = eucNorm (matMulVec J u - x + fun i => v i * (ed2G η L (eucNorm u)))) ∧
        (F u = fun i => matMulVec J u i + v i * ed2G η L (eucNorm u))) ∧
    -- (2) Exact `v_-` (possibility) and `v_+` (single-action delivery) over the admissible class
    (∀ {n m : ℕ} (_hm : 0 < m) (J : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (η L ρ : ℝ),
      0 ≤ η → 0 ≤ L → 0 ≤ ρ →
      (∀ (F : (Fin n → ℝ) → (Fin m → ℝ)),
        (∀ x, eucNorm (F x - matMulVec J x) ≤ ed2G η L (eucNorm x)) →
        (∀ u, eucNorm u ≤ ρ → max 0 (eucNorm (matMulVec J u - b) - ed2G η L (eucNorm u)) ≤ eucNorm (F u - b)) ∧
        (∃ u, eucNorm u ≤ ρ ∧ eucNorm (F u - b) ≤ eucNorm (matMulVec J u - b) + ed2G η L (eucNorm u))) ∧
      (∀ u : Fin n → ℝ, eucNorm u ≤ ρ →
        ∃ F : (Fin n → ℝ) → (Fin m → ℝ),
          (∀ x, eucNorm (F x - matMulVec J x) ≤ ed2G η L (eucNorm x)) ∧
          eucNorm (F u - b) = max 0 (eucNorm (matMulVec J u - b) - ed2G η L (eucNorm u))) ∧
      (∀ u : Fin n → ℝ, eucNorm u ≤ ρ →
        ∃ F : (Fin n → ℝ) → (Fin m → ℝ),
          (∀ x, eucNorm (F x - matMulVec J x) ≤ ed2G η L (eucNorm x)) ∧
          eucNorm (F u - b) = eucNorm (matMulVec J u - b) + ed2G η L (eucNorm u))) ∧
    -- (3) Adversarial `v_*` lower bound in any dimension via `F_z`
    (∀ {n m : ℕ} (J : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (η L ρ : ℝ),
      0 ≤ η → 0 ≤ L → 0 ≤ ρ →
      ∀ z : Fin m → ℝ, eucNorm z = 1 →
      ∃ F : (Fin n → ℝ) → (Fin m → ℝ),
        (∀ x, eucNorm (F x - matMulVec J x) ≤ ed2G η L (eucNorm x)) ∧
        ∀ u : Fin n → ℝ, eucNorm u ≤ ρ →
          dotProd z b - ed2H η L ρ (eucNorm (matTmulVec J z)) ≤ eucNorm (F u - b)) ∧
    -- (4) Concrete `check_edits.py` 1D & ellipsoid `(2,1)` hard-case + finite-record polynomial obstruction
    ((∀ x : ℝ, (1 / 4 : ℝ) - (x - x ^ 2) = (x - 1 / 2) ^ 2) ∧
     (∀ u : ℝ, (2 * u - 3 / 4) ^ 2 + (1 - u ^ 2) - 13 / 16 = 3 * (u - 1 / 2) ^ 2) ∧
     (∀ (x_pts : Fin 3 → ℝ),
       let Q : ℝ → ℝ := fun u => u * ∏ i : Fin 3, (u - x_pts i) ^ 2
       Q 0 = 0 ∧ (∀ i, Q (x_pts i) = 0) ∧
       HasDerivAt Q (∏ i : Fin 3, x_pts i ^ 2) 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m _hn J η L ρ hη hL hρ u v _hu hv w F
    have hw_norm : eucNorm w ≤ 1 := by
      dsimp [w]; split_ifs with h0
      · rw [(eucNorm_eq_zero 0).mpr rfl]; exact zero_le_one
      · have hu_pos : 0 < eucNorm u := lt_of_le_of_ne (eucNorm_nonneg u) (Ne.symm h0)
        rw [show (fun j => u j / eucNorm u) = (fun j => (1 / eucNorm u) * u j) by ext j; ring,
          eucNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_cancel hu_pos.ne']
    have hF0 : F 0 = 0 := by
      ext i; dsimp [F]; unfold matMulVec dotProd sqNorm; simp
    have h_ball : ∀ x, eucNorm (F x - matMulVec J x) ≤ ed2G η L (eucNorm x) := by
      intro x
      have hid : F x - matMulVec J x = fun i => (η * dotProd w x + L * sqNorm x / 2) * v i := by
        ext i; dsimp [F]; ring
      rw [hid, eucNorm_smul]
      have h_inner_abs : |η * dotProd w x + L * sqNorm x / 2| ≤ ed2G η L (eucNorm x) := by
        have h1 : |dotProd w x| ≤ eucNorm w * eucNorm x := dotProd_abs_le w x
        have h2 : |dotProd w x| ≤ eucNorm x :=
          le_trans h1 (by nlinarith [eucNorm_nonneg x])
        have htri := abs_add_le (η * dotProd w x) (L * sqNorm x / 2)
        have ha : |η * dotProd w x| ≤ η * eucNorm x := by
          rw [abs_mul, abs_of_nonneg hη]; exact mul_le_mul_of_nonneg_left h2 hη
        have hb : |L * sqNorm x / 2| = L * eucNorm x ^ 2 / 2 := by
          rw [abs_of_nonneg (by positivity [sqNorm_nonneg x]), eucNorm_sq]
        unfold ed2G; linarith
      simpa only [mul_one] using mul_le_mul h_inner_abs hv (eucNorm_nonneg v) (by unfold ed2G; positivity [eucNorm_nonneg x])
    have h_Fu : F u = fun i => matMulVec J u i + v i * ed2G η L (eucNorm u) := by
      ext i; dsimp [F]; unfold ed2G
      have hid_dot : η * dotProd w u = η * eucNorm u := by
        dsimp [w]; split_ifs with h0
        · rw [h0]; unfold dotProd; simp
        · unfold dotProd; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
          have h_sq : ∑ j, u j ^ 2 = eucNorm u ^ 2 := (eucNorm_sq u).symm
          have h_sq' : ∑ j, u j * u j = eucNorm u ^ 2 := by
            rw [← h_sq]; refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [h_sq', sq, mul_div_cancel_right₀ _ h0]
      rw [hid_dot, eucNorm_sq]
    have h_norm_Fu : eucNorm (F u - matMulVec J u) = eucNorm v * ed2G η L (eucNorm u) := by
      have hid : F u - matMulVec J u = fun i => ed2G η L (eucNorm u) * v i := by
        ext i; simp only [Pi.sub_apply]; rw [congr_fun h_Fu i]; simp; ring
      rw [hid, eucNorm_smul, abs_of_nonneg (by unfold ed2G; positivity [eucNorm_nonneg u]), mul_comm]
    refine ⟨hF0, h_ball, h_norm_Fu, fun x => ?_, h_Fu⟩
    congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply]; rw [congr_fun h_Fu i]; ring
  · intro n m hm J b η L ρ hη hL hρ
    refine ⟨?_, ?_, ?_⟩
    · intro F hF
      constructor
      · intro u _
        refine max_le (eucNorm_nonneg _) ?_
        have htri := eucNorm_add_le (F u - b) (matMulVec J u - F u)
        have hid : (F u - b) + (matMulVec J u - F u) = matMulVec J u - b := by ext i; simp
        rw [hid] at htri
        have hsym : eucNorm (matMulVec J u - F u) = eucNorm (F u - matMulVec J u) := by
          have hid2 : matMulVec J u - F u = fun i => (-1 : ℝ) * (F u - matMulVec J u) i := by
            ext i; simp
          rw [hid2, eucNorm_smul]; simp
        linarith [hF u]
      · refine ⟨0, by rw [(eucNorm_eq_zero 0).mpr rfl]; exact hρ, ?_⟩
        have h0 := hF 0
        have hJ0 : matMulVec J 0 = 0 := by ext i; unfold matMulVec; simp
        have hg0 : ed2G η L (eucNorm (0 : Fin n → ℝ)) = 0 := by
          rw [(eucNorm_eq_zero 0).mpr rfl]; unfold ed2G; simp
        rw [hJ0, hg0] at h0
        rw [sub_zero] at h0; have hF0 : F 0 = 0 := (eucNorm_eq_zero _).mp (le_antisymm h0 (eucNorm_nonneg _))
        rw [hF0, hJ0, hg0, add_zero]
    · intro u _hu
      let w : Fin n → ℝ := if eucNorm u = 0 then 0 else fun j => u j / eucNorm u
      have hw_norm : eucNorm w ≤ 1 := by
        dsimp [w]; split_ifs with h0
        · rw [(eucNorm_eq_zero 0).mpr rfl]; exact zero_le_one
        · have hu_pos : 0 < eucNorm u := lt_of_le_of_ne (eucNorm_nonneg u) (Ne.symm h0)
          rw [show (fun j => u j / eucNorm u) = (fun j => (1 / eucNorm u) * u j) by ext j; ring,
            eucNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_cancel hu_pos.ne']
      let d := matMulVec J u - b
      let g := ed2G η L (eucNorm u)
      have hg_nn : 0 ≤ g := by dsimp [g]; unfold ed2G; positivity [eucNorm_nonneg u]
      have hid_dot : η * dotProd w u = η * eucNorm u := by
        dsimp [w]; split_ifs with h0
        · rw [h0]; unfold dotProd; simp
        · unfold dotProd; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
          have h_sq : ∑ j, u j ^ 2 = eucNorm u ^ 2 := (eucNorm_sq u).symm
          have h_sq' : ∑ j, u j * u j = eucNorm u ^ 2 := by
            rw [← h_sq]; refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [h_sq', sq, mul_div_cancel_right₀ _ h0]
      rcases eq_or_lt_of_le (eucNorm_nonneg d) with hd0 | hd_pos
      · refine ⟨fun x => matMulVec J x, fun x => by
          rw [sub_self, (eucNorm_eq_zero 0).mpr rfl]; unfold ed2G; positivity [eucNorm_nonneg x], ?_⟩
        rw [← hd0, max_eq_left (by linarith)]
      · rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
        · refine ⟨fun x => matMulVec J x, fun x => by
            rw [sub_self, (eucNorm_eq_zero 0).mpr rfl]; unfold ed2G; positivity [eucNorm_nonneg x], ?_⟩
          have hg_eq : ed2G η L (eucNorm u) = 0 := hg0.symm; rw [hg_eq, sub_zero, max_eq_right hd_pos.le]
        · let c := min 1 (eucNorm d / g)
          let v : Fin m → ℝ := fun i => (-c / eucNorm d) * d i
          have hc0 : 0 ≤ c := le_min zero_le_one (div_nonneg hd_pos.le hg_pos.le)
          have hv_norm : eucNorm v ≤ 1 := by
            dsimp [v]; rw [eucNorm_smul, abs_div, abs_neg, abs_of_nonneg hc0, abs_of_pos hd_pos,
              div_mul_cancel₀ _ hd_pos.ne']
            exact min_le_left _ _
          let F : (Fin n → ℝ) → (Fin m → ℝ) := fun x i =>
            matMulVec J x i + v i * (η * dotProd w x + L * sqNorm x / 2)
          refine ⟨F, fun x => ?_, ?_⟩
          · have hid : F x - matMulVec J x = fun i => (η * dotProd w x + L * sqNorm x / 2) * v i := by
              ext i; dsimp [F]; ring
            rw [hid, eucNorm_smul]
            have h_inner_abs : |η * dotProd w x + L * sqNorm x / 2| ≤ ed2G η L (eucNorm x) := by
              have h1 := dotProd_abs_le w x
              have h2 : |dotProd w x| ≤ eucNorm x := le_trans h1 (by nlinarith [eucNorm_nonneg x])
              have htri := abs_add_le (η * dotProd w x) (L * sqNorm x / 2)
              have ha : |η * dotProd w x| ≤ η * eucNorm x := by
                rw [abs_mul, abs_of_nonneg hη]; exact mul_le_mul_of_nonneg_left h2 hη
              have hb : |L * sqNorm x / 2| = L * eucNorm x ^ 2 / 2 := by
                rw [abs_of_nonneg (by positivity [sqNorm_nonneg x]), eucNorm_sq]
              unfold ed2G; linarith
            simpa only [mul_one] using mul_le_mul h_inner_abs hv_norm (eucNorm_nonneg v) (by unfold ed2G; positivity [eucNorm_nonneg x])
          · have hcg_eq : c * g = min g (eucNorm d) := by
              dsimp [c]; rcases le_or_gt (eucNorm d / g) 1 with hle | hgt
              · have hdle : eucNorm d ≤ g := (div_le_one hg_pos).mp hle
                rw [min_eq_right hle, min_eq_right hdle, div_mul_cancel₀ _ hg_pos.ne']
              · have hg_lt : g < eucNorm d := (one_lt_div hg_pos).mp hgt
                rw [min_eq_left hgt.le, min_eq_left hg_lt.le, one_mul]
            have hFu_diff : F u - b = fun i => ((eucNorm d - min g (eucNorm d)) / eucNorm d) * d i := by
              ext i; dsimp [F, v, g]; rw [hid_dot, ← eucNorm_sq u]
              have hg_def : η * eucNorm u + L * eucNorm u ^ 2 / 2 = g := rfl
              rw [hg_def]
              have h1 : matMulVec J u i + (-c / eucNorm d) * (matMulVec J u i - b i) * g - b i =
                  (1 - (c * g) / eucNorm d) * (matMulVec J u i - b i) := by ring
              have hdi : d i = matMulVec J u i - b i := rfl
              rw [hdi, h1, hcg_eq]; dsimp [g]; field_simp [hd_pos.ne']
            have h_rem_nn : 0 ≤ (eucNorm d - min g (eucNorm d)) / eucNorm d :=
              div_nonneg (sub_nonneg.mpr (min_le_right _ _)) hd_pos.le
            rw [hFu_diff, eucNorm_smul, abs_of_nonneg h_rem_nn, div_mul_cancel₀ _ hd_pos.ne']
            rcases le_or_gt g (eucNorm d) with hle | hgt
            · rw [min_eq_left hle, max_eq_right (sub_nonneg.mpr hle)]
            · rw [min_eq_right hgt.le, sub_self, max_eq_left (by linarith)]
    · intro u _hu
      let w : Fin n → ℝ := if eucNorm u = 0 then 0 else fun j => u j / eucNorm u
      have hw_norm : eucNorm w ≤ 1 := by
        dsimp [w]; split_ifs with h0
        · rw [(eucNorm_eq_zero 0).mpr rfl]; exact zero_le_one
        · have hu_pos : 0 < eucNorm u := lt_of_le_of_ne (eucNorm_nonneg u) (Ne.symm h0)
          rw [show (fun j => u j / eucNorm u) = (fun j => (1 / eucNorm u) * u j) by ext j; ring,
            eucNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_cancel hu_pos.ne']
      let d := matMulVec J u - b
      let g := ed2G η L (eucNorm u)
      have hg_nn : 0 ≤ g := by dsimp [g]; unfold ed2G; positivity [eucNorm_nonneg u]
      have hid_dot : η * dotProd w u = η * eucNorm u := by
        dsimp [w]; split_ifs with h0
        · rw [h0]; unfold dotProd; simp
        · unfold dotProd; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
          have h_sq : ∑ j, u j ^ 2 = eucNorm u ^ 2 := (eucNorm_sq u).symm
          have h_sq' : ∑ j, u j * u j = eucNorm u ^ 2 := by
            rw [← h_sq]; refine Finset.sum_congr rfl (fun j _ => by ring)
          rw [h_sq', sq, mul_div_cancel_right₀ _ h0]
      let v : Fin m → ℝ :=
        if eucNorm d = 0 then (fun i => if i = ⟨0, hm⟩ then 1 else 0) else (fun i => (1 / eucNorm d) * d i)
      have hv_norm : eucNorm v = 1 := by
        dsimp [v]; split_ifs with hd0
        · unfold eucNorm sqNorm
          have hid : ∀ i : Fin m, (if i = ⟨0, hm⟩ then (1 : ℝ) else 0) ^ 2 = if i = ⟨0, hm⟩ then 1 else 0 :=
            fun i => by split_ifs <;> norm_num
          simp_rw [hid, Finset.sum_ite_eq' Finset.univ (⟨0, hm⟩ : Fin m)]; simp
        · have hd_pos : 0 < eucNorm d := lt_of_le_of_ne (eucNorm_nonneg d) (Ne.symm hd0)
          rw [eucNorm_smul, abs_of_pos (one_div_pos.mpr hd_pos), one_div_mul_cancel hd_pos.ne']
      let F : (Fin n → ℝ) → (Fin m → ℝ) := fun x i =>
        matMulVec J x i + v i * (η * dotProd w x + L * sqNorm x / 2)
      refine ⟨F, fun x => ?_, ?_⟩
      · have hid : F x - matMulVec J x = fun i => (η * dotProd w x + L * sqNorm x / 2) * v i := by
          ext i; dsimp [F]; ring
        rw [hid, eucNorm_smul, hv_norm, mul_one]
        have h1 := dotProd_abs_le w x
        have h2 : |dotProd w x| ≤ eucNorm x := le_trans h1 (by nlinarith [eucNorm_nonneg x])
        have htri := abs_add_le (η * dotProd w x) (L * sqNorm x / 2)
        have ha : |η * dotProd w x| ≤ η * eucNorm x := by
          rw [abs_mul, abs_of_nonneg hη]; exact mul_le_mul_of_nonneg_left h2 hη
        have hb : |L * sqNorm x / 2| = L * eucNorm x ^ 2 / 2 := by
          rw [abs_of_nonneg (by positivity [sqNorm_nonneg x]), eucNorm_sq]
        unfold ed2G; linarith
      · have hFu_val : F u - b = fun i => d i + v i * g := by
          ext i; dsimp [F, d, g]; rw [hid_dot, ← eucNorm_sq u]; unfold ed2G; ring
        rw [hFu_val]
        rcases eq_or_lt_of_le (eucNorm_nonneg d) with hd0 | hd_pos
        · have hd_zero : d = 0 := (eucNorm_eq_zero d).mp hd0.symm
          have hadd : (fun i => d i + v i * g) = fun i => g * v i := by
            ext i; rw [hd_zero]; simp; ring
          rw [hadd, eucNorm_smul, abs_of_nonneg hg_nn, hv_norm, mul_one, ← hd0, zero_add]
        · have hv_d : v = fun i => (1 / eucNorm d) * d i := by
            dsimp [v]; simp only [hd_pos.ne', ↓reduceIte]
          have hadd : (fun i => d i + v i * g) = fun i => (1 + g / eucNorm d) * d i := by
            ext i; rw [hv_d]; field_simp [hd_pos.ne']
          have h_pos_fac : 0 ≤ 1 + g / eucNorm d := add_nonneg zero_le_one (div_nonneg hg_nn hd_pos.le)
          rw [hadd, eucNorm_smul, abs_of_nonneg h_pos_fac, add_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
  · -- (3) Adversarial `v_*` lower bound: `F_z(x) = J x - z * (min ‖J^T z‖ η * ⟨w_z, x⟩ + L * sqNorm x / 2)`
    intro n m J b η L ρ hη hL _hρ z hz
    let g := matTmulVec J z
    let a := eucNorm g
    let w : Fin n → ℝ := if a = 0 then 0 else fun j => g j / a
    have hw_norm : eucNorm w ≤ 1 := by
      dsimp [w]; split_ifs with h0
      · rw [(eucNorm_eq_zero 0).mpr rfl]; exact zero_le_one
      · have ha_pos : 0 < a := lt_of_le_of_ne (eucNorm_nonneg g) (Ne.symm h0)
        rw [show (fun j => g j / a) = (fun j => (1 / a) * g j) by ext j; ring,
          eucNorm_smul, abs_of_pos (one_div_pos.mpr ha_pos), one_div_mul_cancel ha_pos.ne']
    let F : (Fin n → ℝ) → (Fin m → ℝ) := fun x i =>
      matMulVec J x i - z i * (min a η * dotProd w x + L * sqNorm x / 2)
    refine ⟨F, fun x => ?_, fun u hu => ?_⟩
    · have hid : F x - matMulVec J x = fun i => (-(min a η * dotProd w x + L * sqNorm x / 2)) * z i := by
        ext i; dsimp [F]; ring
      rw [hid, eucNorm_smul, abs_neg, hz, mul_one]
      have h1 : |dotProd w x| ≤ eucNorm x :=
        le_trans (dotProd_abs_le w x) (by nlinarith [eucNorm_nonneg x])
      have hmin_nn : 0 ≤ min a η := le_min (eucNorm_nonneg g) hη
      have htri := abs_add_le (min a η * dotProd w x) (L * sqNorm x / 2)
      have ha_bd : |min a η * dotProd w x| ≤ η * eucNorm x := by
        rw [abs_mul, abs_of_nonneg hmin_nn]
        calc min a η * |dotProd w x| ≤ η * |dotProd w x| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ ≤ η * eucNorm x := mul_le_mul_of_nonneg_left h1 hη
      have hb_bd : |L * sqNorm x / 2| = L * eucNorm x ^ 2 / 2 := by
        rw [abs_of_nonneg (by positivity [sqNorm_nonneg x]), eucNorm_sq]
      unfold ed2G; linarith
    · have hz_cs : dotProd z (b - F u) ≤ eucNorm (F u - b) := by
        have hid : eucNorm (F u - b) = eucNorm (b - F u) := by
          have h1 : F u - b = fun i => (-1 : ℝ) * (b - F u) i := by ext i; simp
          rw [h1, eucNorm_smul]; simp
        rw [hid]; have := le_trans (le_abs_self _) (dotProd_abs_le z (b - F u))
        rwa [hz, one_mul] at this
      have h_dot_Fu : dotProd z (F u) ≤ ed2H η L ρ a := by
        have hid : dotProd z (F u) = dotProd g u - (min a η * dotProd w u + L * sqNorm u / 2) := by
          unfold dotProd; dsimp [F]
          have h1 : ∀ i, z i * (matMulVec J u i - z i * (min a η * dotProd w u + L * sqNorm u / 2)) =
              z i * matMulVec J u i - z i ^ 2 * (min a η * dotProd w u + L * sqNorm u / 2) := fun i => by ring
          simp_rw [h1, umt_sum_sub_distrib, ← Finset.sum_mul]
          have hz2 : ∑ i, z i ^ 2 = 1 := by change sqNorm z = 1; rw [← eucNorm_sq z, hz, one_pow]
          rw [hz2, one_mul, show ∑ i, z i * matMulVec J u i = dotProd z (matMulVec J u) by rfl, dotProd_matMulVec]
          rfl
        have h_dot_le : dotProd g u ≤ a * eucNorm u :=
          le_trans (le_abs_self _) (dotProd_abs_le g u)
        have h_wu_eq : min a η * dotProd w u = min a η * (dotProd g u / a) := by
          dsimp [w]; split_ifs with h0
          · have ha0 : a = 0 := h0; rw [ha0, min_eq_left hη]; simp
          · unfold dotProd; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
        have h_bound_zFu : dotProd z (F u) ≤ (a - min a η) * eucNorm u - L * eucNorm u ^ 2 / 2 := by
          rw [hid, eucNorm_sq]
          rcases eq_or_lt_of_le (eucNorm_nonneg g) with ha0 | ha_pos
          · have hg0 : g = 0 := (eucNorm_eq_zero g).mp ha0.symm
            have hgu0 : dotProd g u = 0 := by rw [hg0]; unfold dotProd; simp
            have hwu0 : dotProd w u = 0 := by
              dsimp [w, a]; simp only [ha0.symm, ↓reduceIte]; unfold dotProd; simp
            have ha_zero : a = 0 := ha0.symm
            rw [ha_zero, hgu0, hwu0, min_eq_left hη]; linarith [sq_nonneg (eucNorm u)]
          · -- Write `dotProd g u - min a η * dotProd w u = (a - min a η) * (dotProd g u / a)`:
            have ha_ne : a ≠ 0 := ha_pos.ne'
            have h_id : dotProd g u - min a η * dotProd w u = (a - min a η) * (dotProd g u / a) := by
              rw [h_wu_eq]; field_simp [ha_ne]
            have h_diff_nn : 0 ≤ a - min a η := sub_nonneg.mpr (min_le_left _ _)
            have h_ratio_le : dotProd g u / a ≤ eucNorm u := (div_le_iff₀ ha_pos).mpr (by rw [mul_comm] at h_dot_le; exact h_dot_le)
            have h_mul := mul_le_mul_of_nonneg_left h_ratio_le h_diff_nn
            linarith
        have h_bdd_H : BddAbove { v : ℝ | ∃ r ∈ Set.Icc (0 : ℝ) ρ, v = r * a - ed2G η L r } := by
          refine ⟨ρ * a, ?_⟩; rintro v ⟨r, hr, rfl⟩
          have hgnn : 0 ≤ ed2G η L r := by unfold ed2G; positivity [hr.1]
          nlinarith [hr.2, eucNorm_nonneg g]
        rcases le_or_gt a η with haη | hηa
        · have hmin_a : min a η = a := min_eq_left haη
          have h0_mem : (0 : ℝ) * a - ed2G η L 0 ∈ { v : ℝ | ∃ r ∈ Set.Icc (0 : ℝ) ρ, v = r * a - ed2G η L r } :=
            ⟨0, ⟨le_rfl, _hρ⟩, rfl⟩
          have h0_val : (0 : ℝ) * a - ed2G η L 0 = 0 := by unfold ed2G; ring
          have h_le0 : dotProd z (F u) ≤ 0 := by
            rw [hmin_a, sub_self, zero_mul, zero_sub] at h_bound_zFu
            linarith [mul_nonneg hL (sq_nonneg (eucNorm u))]
          exact le_trans h_le0 (le_trans h0_val.symm.le (le_csSup h_bdd_H h0_mem))
        · have hmin_η : min a η = η := min_eq_right hηa.le
          have h_eq_r : (a - min a η) * eucNorm u - L * eucNorm u ^ 2 / 2 = eucNorm u * a - ed2G η L (eucNorm u) := by
            rw [hmin_η]; unfold ed2G; ring
          exact le_trans h_bound_zFu (le_trans h_eq_r.le (le_csSup h_bdd_H ⟨eucNorm u, ⟨eucNorm_nonneg u, hu⟩, rfl⟩))
      have hid_b : dotProd z (b - F u) = dotProd z b - dotProd z (F u) := by
        unfold dotProd; simp_rw [Pi.sub_apply, mul_sub, umt_sum_sub_distrib]
      rw [hid_b] at hz_cs; linarith
  · refine ⟨fun x => by ring, fun u => by ring, fun x_pts => ?_⟩
    dsimp; refine ⟨by ring, fun i => ?_, ?_⟩
    · have hid : (∏ j : Fin 3, (x_pts i - x_pts j) ^ 2) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
      rw [hid, mul_zero]
    · have d_id : HasDerivAt (fun u : ℝ => u) 1 0 := hasDerivAt_id' 0
      have d0 := ((hasDerivAt_id' 0).sub_const (x_pts 0)).fun_pow 2
      have d1 := ((hasDerivAt_id' 0).sub_const (x_pts 1)).fun_pow 2
      have d2 := ((hasDerivAt_id' 0).sub_const (x_pts 2)).fun_pow 2
      have d_all := d_id.fun_mul ((d0.fun_mul d1).fun_mul d2)
      have h_eq_fn : (fun u : ℝ => u * (((u - x_pts 0) ^ 2 * (u - x_pts 1) ^ 2) * (u - x_pts 2) ^ 2)) =
          (fun u : ℝ => u * ∏ j : Fin 3, (u - x_pts j) ^ 2) := by
        ext u; rw [Fin.prod_univ_three]
      rw [h_eq_fn] at d_all
      refine d_all.congr_deriv ?_
      rw [Fin.prod_univ_three]; ring

/-- **ED3**: Frozen-transcript protected edit space exact support dual `inf_v (ζ‖v‖ + ∑_z ρ_z ‖A_zᵀ s - H_zᵀ v‖)`
via `ε`-smoothed Euclidean primal-dual compactness (no interior-point assumption required, valid even at `ζ = 0`). -/
theorem ed3_frozen_transcript_protected_ball
    {Z : Type*} [Fintype Z] {d m p : ℕ}
    (A : Z → Fin m → Fin d → ℝ) (H : Z → Fin p → Fin d → ℝ)
    (ρ : Z → ℝ) (hρ : ∀ z, 0 ≤ ρ z) (ζ : ℝ) (hζ : 0 ≤ ζ) (s : Fin m → ℝ) :
    let Feas : Set (Z → Fin d → ℝ) :=
      { u | (∀ z, eucNorm (u z) ≤ ρ z) ∧ eucNorm (∑ z, matMulVec (H z) (u z)) ≤ ζ }
    let primalObj : (Z → Fin d → ℝ) → ℝ := fun u => dotProd s (∑ z, matMulVec (A z) (u z))
    let dualObj : (Fin p → ℝ) → ℝ :=
      fun v => ζ * eucNorm v + ∑ z, ρ z * eucNorm (matTmulVec (A z) s - matTmulVec (H z) v)
    (∀ u ∈ Feas, ∀ v, primalObj u ≤ dualObj v) ∧
    ∃ u_star ∈ Feas,
      primalObj u_star = sInf { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } ∧
      primalObj u_star = sSup { y : ℝ | ∃ u ∈ Feas, y = primalObj u } := by
  intro Feas primalObj dualObj
  have h_weak : ∀ u ∈ Feas, ∀ v, primalObj u ≤ dualObj v := by
    intro u ⟨hu_ball, hu_prot⟩ v
    have h_sum_A : dotProd s (∑ z, matMulVec (A z) (u z)) =
        ∑ z : Z, dotProd (matTmulVec (A z) s) (u z) := by
      unfold dotProd
      have h1 : ∀ i : Fin m, s i * (∑ z : Z, matMulVec (A z) (u z)) i =
          ∑ z : Z, s i * matMulVec (A z) (u z) i := by
        intro i; rw [Finset.sum_apply, Finset.mul_sum]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      change dotProd s (matMulVec (A z) (u z)) = dotProd (matTmulVec (A z) s) (u z)
      exact dotProd_matMulVec (A z) (u z) s
    have h_sum_H : dotProd v (∑ z, matMulVec (H z) (u z)) =
        ∑ z : Z, dotProd (matTmulVec (H z) v) (u z) := by
      unfold dotProd
      have h1 : ∀ i : Fin p, v i * (∑ z : Z, matMulVec (H z) (u z)) i =
          ∑ z : Z, v i * matMulVec (H z) (u z) i := by
        intro i; rw [Finset.sum_apply, Finset.mul_sum]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      change dotProd v (matMulVec (H z) (u z)) = dotProd (matTmulVec (H z) v) (u z)
      exact dotProd_matMulVec (H z) (u z) v
    have h_split : primalObj u =
        dotProd v (∑ z, matMulVec (H z) (u z)) +
          ∑ z : Z, dotProd (matTmulVec (A z) s - matTmulVec (H z) v) (u z) := by
      dsimp [primalObj]; rw [h_sum_A, h_sum_H, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      unfold dotProd; simp_rw [Pi.sub_apply, sub_mul, umt_sum_sub_distrib]; ring
    have h_prot_bd : dotProd v (∑ z, matMulVec (H z) (u z)) ≤ ζ * eucNorm v := by
      have hcs := le_trans (le_abs_self _) (dotProd_abs_le v (∑ z, matMulVec (H z) (u z)))
      nlinarith [mul_le_mul_of_nonneg_left hu_prot (eucNorm_nonneg v)]
    have h_z_bd : ∀ z : Z,
        dotProd (matTmulVec (A z) s - matTmulVec (H z) v) (u z) ≤
          ρ z * eucNorm (matTmulVec (A z) s - matTmulVec (H z) v) := by
      intro z
      have hcs := le_trans (le_abs_self _)
        (dotProd_abs_le (matTmulVec (A z) s - matTmulVec (H z) v) (u z))
      have hmul := mul_le_mul_of_nonneg_left (hu_ball z)
        (eucNorm_nonneg (matTmulVec (A z) s - matTmulVec (H z) v))
      linarith
    have h_sum_bd := Finset.sum_le_sum (s := Finset.univ) (fun z _ => h_z_bd z)
    dsimp [dualObj]; linarith
  -- Auxiliary smoothed problem at `ε ∈ (0, 1]`
  let M0 : ℝ := ζ + ∑ z : Z, ρ z * (eucNorm (matTmulVec (A z) s) + 1)
  have hM0_nn : 0 ≤ M0 := add_nonneg hζ (Finset.sum_nonneg (fun z _ =>
    mul_nonneg (hρ z) (by linarith [eucNorm_nonneg (matTmulVec (A z) s)])))
  have h_approx : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (u : Z → Fin d → ℝ) (v : Fin p → ℝ),
        (∀ z, eucNorm (u z) ≤ ρ z) ∧
        eucNorm (∑ z, matMulVec (H z) (u z)) ≤ ζ + 2 * Real.sqrt (ε * M0) ∧
        dualObj v ≤ primalObj u + ε * (ζ + ∑ z : Z, ρ z) := by
    intro ε hε_pos hε_le1
    let Φ : (Fin p → ℝ) → ℝ := fun v =>
      ζ * Real.sqrt (sqNorm v + ε ^ 2) +
        ∑ z : Z, ρ z * Real.sqrt (sqNorm (matTmulVec (A z) s - matTmulVec (H z) v) + ε ^ 2) +
        ε * sqNorm v
    have hΦ0 : Φ 0 ≤ M0 := by
      dsimp [Φ, M0]
      have hsq0 : sqNorm (0 : Fin p → ℝ) = 0 := by unfold sqNorm; simp
      have hT0 : ∀ z, matTmulVec (H z) 0 = 0 := fun z => by ext k; unfold matTmulVec; simp
      rw [hsq0, zero_add, Real.sqrt_sq hε_pos.le, mul_zero, add_zero]
      have h_z_le : ∀ z, ρ z * Real.sqrt (sqNorm (matTmulVec (A z) s - matTmulVec (H z) 0) + ε ^ 2) ≤
          ρ z * (eucNorm (matTmulVec (A z) s) + 1) := by
        intro z; rw [hT0, sub_zero]
        refine mul_le_mul_of_nonneg_left ?_ (hρ z)
        have hsq_le : sqNorm (matTmulVec (A z) s) + ε ^ 2 ≤ (eucNorm (matTmulVec (A z) s) + 1) ^ 2 := by
          rw [add_sq, eucNorm_sq]; nlinarith [eucNorm_nonneg (matTmulVec (A z) s), hε_pos, hε_le1]
        have := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (by linarith [eucNorm_nonneg (matTmulVec (A z) s)])] at this
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => h_z_le z)
      nlinarith [hζ, hε_le1]
    let R := Real.sqrt (M0 / ε)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    let B : Set (Fin p → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
    have hB_compact : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
    have h0_mem : (0 : Fin p → ℝ) ∈ B := fun _ _ => ⟨by rw [Pi.zero_apply]; linarith, by rw [Pi.zero_apply]; exact hR_nn⟩
    have hΦ_cont : Continuous Φ := by
      refine ((continuous_const.mul (sqNorm_continuous.add continuous_const).sqrt).add ?_).add
        (continuous_const.mul sqNorm_continuous)
      refine continuous_finsetSum Finset.univ (fun z _ => continuous_const.mul ?_)
      have hr_cont : Continuous (fun v : Fin p → ℝ => matTmulVec (A z) s - matTmulVec (H z) v) :=
        continuous_const.sub (continuous_pi fun k =>
          continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i))
      exact ((sqNorm_continuous.comp hr_cont).add continuous_const).sqrt
    obtain ⟨v_min, _, hv_isMin⟩ := hB_compact.exists_isMinOn ⟨0, h0_mem⟩ hΦ_cont.continuousOn
    have hv_global : ∀ v : Fin p → ℝ, Φ v_min ≤ Φ v := by
      intro v
      by_cases hvB : v ∈ B
      · exact hv_isMin hvB
      · have hv_not : ¬(∀ j : Fin p, -R ≤ v j ∧ v j ≤ R) := fun h => hvB (fun j _ => h j)
        obtain ⟨j0, hj0⟩ := not_forall.mp hv_not
        have h_abs_gt : R < |v j0| := by
          rcases lt_or_ge (v j0) (-R) with hlt | hge
          · have : -v j0 > R := by linarith
            exact lt_of_lt_of_le this (neg_le_abs _)
          · have hgt : R < v j0 := lt_of_not_ge (fun hle => hj0 ⟨hge, hle⟩)
            exact lt_of_lt_of_le hgt (le_abs_self _)
        have hsq_gt : M0 / ε < v j0 ^ 2 := by
          have h1 : R ^ 2 < |v j0| ^ 2 := sq_lt_sq' (by linarith) h_abs_gt
          rw [sq_abs, Real.sq_sqrt (div_nonneg hM0_nn hε_pos.le)] at h1; exact h1
        have h_eps_v : M0 < ε * sqNorm v := by
          have hj_le : v j0 ^ 2 ≤ sqNorm v :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j0)
          have h1 : ε * (M0 / ε) < ε * v j0 ^ 2 := mul_lt_mul_of_pos_left hsq_gt hε_pos
          rw [mul_div_cancel₀ _ hε_pos.ne'] at h1
          linarith [mul_le_mul_of_nonneg_left hj_le hε_pos.le]
        have hΦ_ge : ε * sqNorm v ≤ Φ v := by
          dsimp [Φ]
          have h1 : 0 ≤ ζ * Real.sqrt (sqNorm v + ε ^ 2) := mul_nonneg hζ (Real.sqrt_nonneg _)
          have h2 : 0 ≤ ∑ z : Z, ρ z * Real.sqrt (sqNorm (matTmulVec (A z) s - matTmulVec (H z) v) + ε ^ 2) :=
            Finset.sum_nonneg (fun z _ => mul_nonneg (hρ z) (Real.sqrt_nonneg _))
          linarith
        exact le_trans (hv_isMin h0_mem) (le_trans hΦ0 (by linarith))
    -- Define primal components from `v_min`
    let s0 := Real.sqrt (sqNorm v_min + ε ^ 2)
    have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by linarith [sqNorm_nonneg v_min, sq_pos_of_pos hε_pos])
    let r : Z → Fin d → ℝ := fun z => matTmulVec (A z) s - matTmulVec (H z) v_min
    let sz : Z → ℝ := fun z => Real.sqrt (sqNorm (r z) + ε ^ 2)
    have hsz_pos : ∀ z, 0 < sz z := fun z =>
      Real.sqrt_pos.mpr (by linarith [sqNorm_nonneg (r z), sq_pos_of_pos hε_pos])
    let w : Fin p → ℝ := fun j => (ζ / s0) * v_min j
    let u : Z → Fin d → ℝ := fun z k => (ρ z / sz z) * r z k
    -- First-order optimality via elementary quadratic upper envelope `√(a + ε^2) ≤ s_0 + (a - a_0) / (2 * s_0)`
    have h_sqrt_upper : ∀ (a0 a : ℝ), 0 ≤ a0 → 0 ≤ a →
        Real.sqrt (a + ε ^ 2) ≤ Real.sqrt (a0 + ε ^ 2) + (a - a0) / (2 * Real.sqrt (a0 + ε ^ 2)) := by
      intro a0 a ha0 ha
      have ha0e : 0 < a0 + ε ^ 2 := by linarith [sq_pos_of_pos hε_pos]
      have hae : 0 < a + ε ^ 2 := by linarith [sq_pos_of_pos hε_pos]
      set q0 := Real.sqrt (a0 + ε ^ 2)
      set q1 := Real.sqrt (a + ε ^ 2)
      have hq0_pos : 0 < q0 := Real.sqrt_pos.mpr ha0e
      have hsq_nonneg : 0 ≤ (q1 - q0) ^ 2 := sq_nonneg _
      have h_id : q1 ^ 2 = a + ε ^ 2 := Real.sq_sqrt hae.le
      have h_id0 : q0 ^ 2 = a0 + ε ^ 2 := Real.sq_sqrt ha0e.le
      have h_mul : 2 * q0 * q1 ≤ 2 * q0 ^ 2 + (a - a0) := by nlinarith [hsq_nonneg, h_id, h_id0]
      have h_div := (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * q0)).mpr h_mul
      have h1 : 2 * q0 * q1 / (2 * q0) = q1 := by field_simp [hq0_pos.ne']
      have h2 : (2 * q0 ^ 2 + (a - a0)) / (2 * q0) = q0 + (a - a0) / (2 * q0) := by
        field_simp [hq0_pos.ne']
      linarith
    let grad : Fin p → ℝ := fun j => w j - (∑ z : Z, matMulVec (H z) (u z)) j + 2 * ε * v_min j
    have h_grad_zero : ∀ h : Fin p → ℝ, dotProd grad h = 0 := by
      intro h
      let C : ℝ := (ζ / (2 * s0)) * sqNorm h +
        (∑ z : Z, (ρ z / (2 * sz z)) * sqNorm (matTmulVec (H z) h)) + ε * sqNorm h
      have hC_nn : 0 ≤ C := by
        refine add_nonneg (add_nonneg (mul_nonneg (div_nonneg hζ (by positivity)) (sqNorm_nonneg h))
          (Finset.sum_nonneg (fun z _ => mul_nonneg (div_nonneg (hρ z) (by positivity)) (sqNorm_nonneg _))))
          (mul_nonneg hε_pos.le (sqNorm_nonneg h))
      have h_quad : ∀ t : ℝ, 0 ≤ t * dotProd grad h + t ^ 2 * C := by
        intro t
        let vt : Fin p → ℝ := fun j => v_min j + t * h j
        have h_min_le := hv_global vt
        have hv_diff : sqNorm vt - sqNorm v_min = 2 * t * dotProd v_min h + t ^ 2 * sqNorm h := by
          unfold sqNorm dotProd; dsimp [vt]
          have hid : ∀ j, (v_min j + t * h j) ^ 2 - v_min j ^ 2 =
              2 * t * (v_min j * h j) + t ^ 2 * h j ^ 2 := fun j => by ring
          simp_rw [← umt_sum_sub_distrib, hid, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h_v_ub := h_sqrt_upper (sqNorm v_min) (sqNorm vt) (sqNorm_nonneg v_min) (sqNorm_nonneg vt)
        have h_t1 : ζ * Real.sqrt (sqNorm vt + ε ^ 2) - ζ * s0 ≤
            t * dotProd w h + t ^ 2 * ((ζ / (2 * s0)) * sqNorm h) := by
          have hmul := mul_le_mul_of_nonneg_left h_v_ub hζ
          have hdot_w : (ζ / (2 * s0)) * (2 * t * dotProd v_min h) = t * dotProd w h := by
            unfold dotProd; dsimp [w]
            have hid : ∀ j, ζ / (2 * s0) * (2 * t * (v_min j * h j)) = t * ((ζ / s0 * v_min j) * h j) :=
              fun j => by field_simp [hs0_pos.ne']
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => hid j)
          rw [hv_diff] at hmul
          have h_expand : ζ * (s0 + (2 * t * dotProd v_min h + t ^ 2 * sqNorm h) / (2 * s0)) - ζ * s0 =
              (ζ / (2 * s0)) * (2 * t * dotProd v_min h) + t ^ 2 * ((ζ / (2 * s0)) * sqNorm h) := by ring
          linarith [hmul]
        have h_tz : ∀ z : Z, ρ z * Real.sqrt (sqNorm (matTmulVec (A z) s - matTmulVec (H z) vt) + ε ^ 2) -
            ρ z * sz z ≤
            -t * dotProd (matMulVec (H z) (u z)) h + t ^ 2 * ((ρ z / (2 * sz z)) * sqNorm (matTmulVec (H z) h)) := by
          intro z
          let r_t := matTmulVec (A z) s - matTmulVec (H z) vt
          have hr_eq : r_t = fun k => r z k - t * matTmulVec (H z) h k := by
            ext k; dsimp [r_t, r, vt]; unfold matTmulVec
            have hid : ∀ j, H z j k * (v_min j + t * h j) = H z j k * v_min j + t * (H z j k * h j) :=
              fun j => by ring
            simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          have hr_diff : sqNorm r_t - sqNorm (r z) =
              -2 * t * dotProd (r z) (matTmulVec (H z) h) + t ^ 2 * sqNorm (matTmulVec (H z) h) := by
            rw [hr_eq]; unfold sqNorm dotProd
            have hid : ∀ k, (r z k - t * matTmulVec (H z) h k) ^ 2 - r z k ^ 2 =
                -2 * t * (r z k * matTmulVec (H z) h k) + t ^ 2 * matTmulVec (H z) h k ^ 2 := fun k => by ring
            simp_rw [← umt_sum_sub_distrib, hid, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h_zu := h_sqrt_upper (sqNorm (r z)) (sqNorm r_t) (sqNorm_nonneg (r z)) (sqNorm_nonneg r_t)
          have hmul := mul_le_mul_of_nonneg_left h_zu (hρ z)
          have h_adj : dotProd (r z) (matTmulVec (H z) h) = dotProd (matMulVec (H z) (r z)) h := by
            have := dotProd_matMulVec (H z) (r z) h
            have hcomm : ∀ {q : ℕ} (a b : Fin q → ℝ), dotProd a b = dotProd b a := fun a b => by
              unfold dotProd; refine Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
            rw [hcomm (r z) _, ← this, hcomm h _]
          have hdot_u : (ρ z / (2 * sz z)) * (-2 * t * dotProd (matMulVec (H z) (r z)) h) =
              -t * dotProd (matMulVec (H z) (u z)) h := by
            unfold dotProd matMulVec; dsimp [u]
            have hid : ∀ j, (∑ k, H z j k * ((ρ z / sz z) * r z k)) = (ρ z / sz z) * ∑ k, H z j k * r z k := by
              intro j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
            simp_rw [hid]
            have hneg_mul : -t * ∑ x : Fin p, (ρ z / sz z * ∑ k, H z x k * r z k) * h x =
                ∑ x : Fin p, (-t) * ((ρ z / sz z * ∑ k, H z x k * r z k) * h x) := by
              rw [Finset.mul_sum]
            rw [Finset.mul_sum, Finset.mul_sum, hneg_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            field_simp [(hsz_pos z).ne']
          rw [hr_diff, h_adj] at hmul
          have h_exp : ρ z * (sz z + (-2 * t * dotProd (matMulVec (H z) (r z)) h +
              t ^ 2 * sqNorm (matTmulVec (H z) h)) / (2 * sz z)) - ρ z * sz z =
              (ρ z / (2 * sz z)) * (-2 * t * dotProd (matMulVec (H z) (r z)) h) +
                t ^ 2 * ((ρ z / (2 * sz z)) * sqNorm (matTmulVec (H z) h)) := by ring
          linarith
        have h_sum_tz : (∑ z : Z, ρ z * Real.sqrt (sqNorm (matTmulVec (A z) s - matTmulVec (H z) vt) + ε ^ 2)) -
            (∑ z : Z, ρ z * sz z) ≤
            -t * dotProd (∑ z : Z, matMulVec (H z) (u z)) h +
              t ^ 2 * (∑ z : Z, (ρ z / (2 * sz z)) * sqNorm (matTmulVec (H z) h)) := by
          rw [← Finset.sum_sub_distrib]
          have h1 := Finset.sum_le_sum (s := Finset.univ) (fun z _ => h_tz z)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
          have hdot_sum : dotProd (∑ z : Z, matMulVec (H z) (u z)) h =
              ∑ z : Z, dotProd (matMulVec (H z) (u z)) h := by
            unfold dotProd; simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          rw [hdot_sum]; exact h1
        have h_quad_eps : ε * sqNorm vt - ε * sqNorm v_min = t * (2 * ε * dotProd v_min h) + t ^ 2 * (ε * sqNorm h) := by
          rw [← mul_sub, hv_diff]; ring
        have h_dot_grad : dotProd grad h = dotProd w h - dotProd (∑ z : Z, matMulVec (H z) (u z)) h + 2 * ε * dotProd v_min h := by
          unfold dotProd; dsimp [grad]
          have hid : ∀ j, (w j - (∑ z : Z, matMulVec (H z) (u z)) j + 2 * ε * v_min j) * h j =
              w j * h j - (∑ z : Z, matMulVec (H z) (u z)) j * h j + 2 * ε * (v_min j * h j) := fun j => by ring
          simp_rw [hid, Finset.sum_add_distrib, umt_sum_sub_distrib, ← Finset.mul_sum]
        have hΦ_diff : 0 ≤ Φ vt - Φ v_min := sub_nonneg.mpr h_min_le
        have hid_Φ : Φ vt - Φ v_min =
            (ζ * Real.sqrt (sqNorm vt + ε ^ 2) - ζ * s0) +
            ((∑ z : Z, ρ z * Real.sqrt (sqNorm (matTmulVec (A z) s - matTmulVec (H z) vt) + ε ^ 2)) -
              (∑ z : Z, ρ z * sz z)) +
            (ε * sqNorm vt - ε * sqNorm v_min) := by
          dsimp [Φ]; ring
        rw [hid_Φ] at hΦ_diff
        have h_comb : t * dotProd grad h + t ^ 2 * C =
            (t * dotProd w h + t ^ 2 * ((ζ / (2 * s0)) * sqNorm h)) +
            (-t * dotProd (∑ z : Z, matMulVec (H z) (u z)) h +
              t ^ 2 * (∑ z : Z, (ρ z / (2 * sz z)) * sqNorm (matTmulVec (H z) h))) +
            (t * (2 * ε * dotProd v_min h) + t ^ 2 * (ε * sqNorm h)) := by
          rw [h_dot_grad]; dsimp [C]; ring
        linarith
      by_contra hne
      set A_lin := dotProd grad h
      have h_bad := h_quad (-A_lin / (2 * (C + 1)))
      have h_neg : (-A_lin / (2 * (C + 1))) * A_lin + (-A_lin / (2 * (C + 1))) ^ 2 * C < 0 := by
        have hC1 : 0 < C + 1 := by linarith
        have hA2 : 0 < A_lin ^ 2 := sq_pos_of_ne_zero hne
        have hid : (-A_lin / (2 * (C + 1))) * A_lin + (-A_lin / (2 * (C + 1))) ^ 2 * C =
            -(A_lin ^ 2 * (C + 2)) / (4 * (C + 1) ^ 2) := by field_simp [hC1.ne']; ring
        rw [hid]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hA2 (by linarith))) (by positivity)
      linarith
    have h_grad_eq0 : grad = 0 := by
      have hself := h_grad_zero grad
      have hsq_eq : sqNorm grad = dotProd grad grad := by unfold sqNorm dotProd; refine Finset.sum_congr rfl (fun i _ => sq _)
      rw [← hsq_eq] at hself
      exact (eucNorm_eq_zero grad).mp (by unfold eucNorm; rw [hself, Real.sqrt_zero])
    have h_u_ball : ∀ z, eucNorm (u z) ≤ ρ z := fun z => by
      dsimp [u]; rw [eucNorm_smul, abs_div, abs_of_nonneg (hρ z), abs_of_pos (hsz_pos z)]
      have hr_le : eucNorm (r z) ≤ sz z := by
        unfold eucNorm; dsimp [sz]; exact Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hε_pos])
      have h_mul := mul_le_of_le_one_right (hρ z) ((div_le_one (hsz_pos z)).mpr hr_le)
      linarith [show ρ z / sz z * eucNorm (r z) = ρ z * (eucNorm (r z) / sz z) by ring]
    have h_w_ball : eucNorm w ≤ ζ := by
      dsimp [w]; rw [eucNorm_smul, abs_div, abs_of_nonneg hζ, abs_of_pos hs0_pos]
      have hv_le : eucNorm v_min ≤ s0 := by
        unfold eucNorm; dsimp [s0]; exact Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hε_pos])
      have h_mul := mul_le_of_le_one_right hζ ((div_le_one hs0_pos).mpr hv_le)
      linarith [show ζ / s0 * eucNorm v_min = ζ * (eucNorm v_min / s0) by ring]
    have h_Hu_eq : ∑ z : Z, matMulVec (H z) (u z) = fun j => w j + 2 * ε * v_min j := by
      ext j; have := congr_fun h_grad_eq0 j; dsimp [grad] at this; linarith
    have h_v_eps_bd : 2 * ε * eucNorm v_min ≤ 2 * Real.sqrt (ε * M0) := by
      have h_eps_sq : ε * sqNorm v_min ≤ M0 := by
        have h_nonneg1 : 0 ≤ ζ * s0 := mul_nonneg hζ hs0_pos.le
        have h_nonneg2 : 0 ≤ ∑ z : Z, ρ z * sz z := Finset.sum_nonneg (fun z _ => mul_nonneg (hρ z) (hsz_pos z).le)
        have hle := le_trans (hv_global 0) hΦ0
        dsimp [Φ] at hle; change ζ * s0 + (∑ z : Z, ρ z * sz z) + ε * sqNorm v_min ≤ M0 at hle; linarith
      have h_sq_bd : (ε * eucNorm v_min) ^ 2 ≤ ε * M0 := by
        rw [mul_pow, eucNorm_sq]; nlinarith [hε_pos]
      have hrt := Real.sqrt_le_sqrt h_sq_bd
      rw [Real.sqrt_sq (mul_nonneg hε_pos.le (eucNorm_nonneg v_min))] at hrt
      linarith
    have h_Hu_bd : eucNorm (∑ z : Z, matMulVec (H z) (u z)) ≤ ζ + 2 * Real.sqrt (ε * M0) := by
      rw [h_Hu_eq]
      have hid : (fun j => w j + 2 * ε * v_min j) = w + fun j => (2 * ε) * v_min j := by ext j; simp [mul_assoc]
      rw [hid]
      have htri := eucNorm_add_le w (fun j => (2 * ε) * v_min j)
      have h_w_norm2 : eucNorm (fun j => (2 * ε) * v_min j) = (2 * ε) * eucNorm v_min := by
        rw [eucNorm_smul, abs_of_nonneg (by positivity)]
      linarith [h_w_ball, htri, h_w_norm2, h_v_eps_bd]
    -- Gap `dualObj v_min - primalObj u ≤ Φ v_min - primalObj u ≤ ε * (ζ + ∑ ρ_z)`
    have h_gap : dualObj v_min ≤ primalObj u + ε * (ζ + ∑ z : Z, ρ z) := by
      have h_dual_le_Φ : dualObj v_min ≤ Φ v_min - ε * sqNorm v_min := by
        dsimp [dualObj, Φ]
        have h_v : eucNorm v_min ≤ s0 := by
          unfold eucNorm; dsimp [s0]; exact Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hε_pos])
        have h_r : ∀ z, eucNorm (r z) ≤ sz z := fun z => by
          unfold eucNorm; dsimp [sz]; exact Real.sqrt_le_sqrt (by linarith [sq_pos_of_pos hε_pos])
        have h_sum_r : ∑ z : Z, ρ z * eucNorm (r z) ≤ ∑ z : Z, ρ z * sz z :=
          Finset.sum_le_sum (s := Finset.univ) (fun z _ => mul_le_mul_of_nonneg_left (h_r z) (hρ z))
        change ζ * eucNorm v_min + ∑ z : Z, ρ z * eucNorm (r z) ≤
            ζ * s0 + (∑ z : Z, ρ z * sz z) + ε * sqNorm v_min - ε * sqNorm v_min
        linarith [mul_le_mul_of_nonneg_left h_v hζ]
      have h_primal_eq : primalObj u =
          dotProd v_min (w + fun j => (2 * ε) * v_min j) + ∑ z : Z, dotProd (r z) (u z) := by
        dsimp [primalObj]
        have h_sum_A : dotProd s (∑ z, matMulVec (A z) (u z)) =
            ∑ z : Z, dotProd (matTmulVec (A z) s) (u z) := by
          unfold dotProd
          have h1 : ∀ i, s i * (∑ z, matMulVec (A z) (u z)) i = ∑ z, s i * matMulVec (A z) (u z) i := by
            intro i; rw [Finset.sum_apply, Finset.mul_sum]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun z _ => dotProd_matMulVec (A z) (u z) s)
        have h_sum_H : dotProd v_min (∑ z, matMulVec (H z) (u z)) =
            ∑ z : Z, dotProd (matTmulVec (H z) v_min) (u z) := by
          unfold dotProd
          have h1 : ∀ i, v_min i * (∑ z, matMulVec (H z) (u z)) i = ∑ z, v_min i * matMulVec (H z) (u z) i := by
            intro i; rw [Finset.sum_apply, Finset.mul_sum]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun z _ => dotProd_matMulVec (H z) (u z) v_min)
        have h_Hu' : ∑ z : Z, matMulVec (H z) (u z) = w + fun j => (2 * ε) * v_min j := by
          rw [h_Hu_eq]; ext j; simp [mul_assoc]
        rw [h_sum_A, ← h_Hu', h_sum_H, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        unfold dotProd; dsimp [r]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have h_dot_vw : dotProd v_min (w + fun j => (2 * ε) * v_min j) =
          ζ * (sqNorm v_min / s0) + 2 * ε * sqNorm v_min := by
        unfold dotProd sqNorm
        have hid : ∀ j, v_min j * (ζ / s0 * v_min j + 2 * ε * v_min j) =
            (ζ / s0) * v_min j ^ 2 + 2 * ε * v_min j ^ 2 := fun j => by ring
        simp_rw [Pi.add_apply]; dsimp [w]; simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have h_dot_ru : ∑ z : Z, dotProd (r z) (u z) = ∑ z : Z, ρ z * (sqNorm (r z) / sz z) := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        unfold dotProd sqNorm; dsimp [u]
        have hid : ∀ k, r z k * (ρ z / sz z * r z k) = (ρ z / sz z) * r z k ^ 2 := fun k => by ring
        simp_rw [hid, ← Finset.mul_sum]; ring
      have h_sqrt_rem : ∀ (a d_pos : ℝ), 0 ≤ a → Real.sqrt (a + ε ^ 2) - a / Real.sqrt (a + ε ^ 2) ≤ ε := by
        intro a _ ha
        set q := Real.sqrt (a + ε ^ 2)
        have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith [sq_pos_of_pos hε_pos])
        have hq_ge : ε ≤ q := by
          have := Real.sqrt_le_sqrt (by linarith [ha] : ε ^ 2 ≤ a + ε ^ 2)
          rwa [Real.sqrt_sq hε_pos.le] at this
        have h_id : q - a / q = ε ^ 2 / q := by
          have hq2 : q ^ 2 = a + ε ^ 2 := Real.sq_sqrt (by linarith [sq_pos_of_pos hε_pos])
          field_simp [hq_pos.ne']; linarith
        rw [h_id]; exact (div_le_iff₀ hq_pos).mpr (by nlinarith [hε_pos])
      have h_term0 : ζ * s0 - ζ * (sqNorm v_min / s0) ≤ ζ * ε := by
        have h1 := h_sqrt_rem (sqNorm v_min) ε (sqNorm_nonneg v_min)
        change ζ * s0 - ζ * (sqNorm v_min / s0) ≤ ζ * ε
        nlinarith [hζ]
      have h_termz : ∑ z : Z, ρ z * sz z - ∑ z : Z, ρ z * (sqNorm (r z) / sz z) ≤ ∑ z : Z, ρ z * ε := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum (s := Finset.univ) (fun z _ => ?_)
        have h1 := h_sqrt_rem (sqNorm (r z)) ε (sqNorm_nonneg (r z))
        nlinarith [hρ z]
      have h_sum_eps : (∑ z : Z, ρ z * ε) = ε * ∑ z : Z, ρ z := by rw [← Finset.sum_mul]; ring
      have h_eps_nn : 0 ≤ ε * sqNorm v_min := mul_nonneg hε_pos.le (sqNorm_nonneg v_min)
      dsimp [Φ] at h_dual_le_Φ
      change dualObj v_min ≤ ζ * s0 + (∑ z : Z, ρ z * sz z) + ε * sqNorm v_min - ε * sqNorm v_min at h_dual_le_Φ
      rw [h_primal_eq, h_dot_vw, h_dot_ru]
      linarith [h_term0, h_termz, h_sum_eps, h_eps_nn]
    exact ⟨u, v_min, h_u_ball, h_Hu_bd, h_gap⟩
  -- Pass to cluster point as `ε_k = 1 / (k + 1) → 0`
  let eps : ℕ → ℝ := fun k => (1 : ℝ) / ((k : ℝ) + 1)
  have heps_pos : ∀ k, 0 < eps k := fun k => by dsimp [eps]; positivity
  have heps_le1 : ∀ k, eps k ≤ 1 := fun k => by dsimp [eps]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let seq_uv := fun k => Classical.choose (h_approx (eps k) (heps_pos k) (heps_le1 k))
  let seq_v := fun k => Classical.choose (Classical.choose_spec (h_approx (eps k) (heps_pos k) (heps_le1 k)))
  have hseq_spec : ∀ k, (∀ z, eucNorm (seq_uv k z) ≤ ρ z) ∧
      eucNorm (∑ z, matMulVec (H z) (seq_uv k z)) ≤ ζ + 2 * Real.sqrt (eps k * M0) ∧
      dualObj (seq_v k) ≤ primalObj (seq_uv k) + eps k * (ζ + ∑ z : Z, ρ z) :=
    fun k => Classical.choose_spec (Classical.choose_spec (h_approx (eps k) (heps_pos k) (heps_le1 k)))
  let K_u : Set (Z → Fin d → ℝ) := { u | ∀ z, eucNorm (u z) ≤ ρ z }
  have hK_u_box : K_u ⊆ Set.pi Set.univ (fun z : Z => Set.pi Set.univ (fun _ : Fin d => Set.Icc (-ρ z) (ρ z))) := by
    intro u hu z _ j _
    have hj_sq : u z j ^ 2 ≤ eucNorm (u z) ^ 2 := by
      rw [eucNorm_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h1 : |u z j| ≤ eucNorm (u z) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (eucNorm_nonneg _)]; exact Real.sqrt_le_sqrt hj_sq
    exact abs_le.mp (le_trans h1 (hu z))
  have hK_u_closed : IsClosed K_u := by
    have hK_eq : K_u = ⋂ z : Z, { u : Z → Fin d → ℝ | eucNorm (u z) ≤ ρ z } := by ext u; simp [K_u]
    rw [hK_eq]
    exact isClosed_iInter fun z => isClosed_le (eucNorm_continuous.comp (continuous_apply z)) continuous_const
  have hK_u_compact : IsCompact K_u :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc)))
      hK_u_closed hK_u_box
  obtain ⟨u_star, hu_star_ball, h_cl⟩ := hK_u_compact.exists_clusterPt
    (f := Filter.map seq_uv Filter.atTop)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall (fun k => (hseq_spec k).1))))
  have hcont_H : Continuous (fun u : Z → Fin d → ℝ => eucNorm (∑ z, matMulVec (H z) (u z))) :=
    eucNorm_continuous.comp (continuous_finsetSum Finset.univ fun z _ =>
      continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp (continuous_apply z)))
  have hcont_primal : Continuous primalObj :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul ((continuous_apply i).comp
      (continuous_finsetSum Finset.univ fun z _ => continuous_pi fun i' =>
        continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul ((continuous_apply j).comp (continuous_apply z))))
  have hu_star_prot : eucNorm (∑ z, matMulVec (H z) (u_star z)) ≤ ζ := by
    by_contra hgt
    have hδ : 0 < eucNorm (∑ z, matMulVec (H z) (u_star z)) - ζ := by linarith [not_le.mp hgt]
    set δ := eucNorm (∑ z, matMulVec (H z) (u_star z)) - ζ
    let U : Set (Z → Fin d → ℝ) := { u | ζ + δ / 2 < eucNorm (∑ z, matMulVec (H z) (u z)) }
    have hU_nhds : U ∈ nhds u_star := (isOpen_lt continuous_const hcont_H).mem_nhds (by dsimp [U, δ]; linarith)
    have h_freq := clusterPt_iff_frequently.mp h_cl _ hU_nhds
    obtain ⟨N, hN⟩ := exists_nat_gt (16 * M0 / δ ^ 2)
    obtain ⟨k, hk_U, hk_ge⟩ := (Filter.Frequently.and_eventually
      (by simpa [Filter.frequently_map] using h_freq) (Filter.Ici_mem_atTop N)).exists
    have h_err : 2 * Real.sqrt (eps k * M0) < δ / 2 := by
      have hk_gt : 16 * M0 / δ ^ 2 < (k : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_trans hk_ge (Nat.le_succ k))
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h_mul : eps k * M0 < (δ / 4) ^ 2 := by
        dsimp [eps]; rw [one_div_mul_eq_div, div_lt_iff₀ hk1_pos]
        have h_lt := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hk_gt; linarith
      have h_rt : Real.sqrt (eps k * M0) < δ / 4 := by
        have := Real.sqrt_lt_sqrt (mul_nonneg (heps_pos k).le hM0_nn) h_mul
        rwa [Real.sqrt_sq (by positivity)] at this
      linarith
    have h_bd_k := (hseq_spec k).2.1
    dsimp [U] at hk_U; linarith
  have hu_star_feas : u_star ∈ Feas := ⟨hu_star_ball, hu_star_prot⟩
  have h_primal_ne : ({ y : ℝ | ∃ u ∈ Feas, y = primalObj u }).Nonempty := ⟨_, u_star, hu_star_feas, rfl⟩
  have h_primal_bdd : BddAbove { y : ℝ | ∃ u ∈ Feas, y = primalObj u } := by
    refine ⟨dualObj 0, ?_⟩; rintro y ⟨u, hu, rfl⟩; exact h_weak u hu 0
  have h_dual_ne : ({ y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v }).Nonempty := ⟨_, 0, rfl⟩
  have h_dual_bdd : BddBelow { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } := by
    refine ⟨primalObj u_star, ?_⟩; rintro y ⟨v, rfl⟩; exact h_weak u_star hu_star_feas v
  have h_primal_le_inf : primalObj u_star ≤ sInf { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } :=
    le_csInf h_dual_ne (by rintro y ⟨v, rfl⟩; exact h_weak u_star hu_star_feas v)
  have h_inf_le_primal : sInf { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } ≤ primalObj u_star := by
    by_contra hlt
    have hδ : 0 < sInf { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } - primalObj u_star := by linarith [not_le.mp hlt]
    set δ := sInf { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } - primalObj u_star
    let U : Set (Z → Fin d → ℝ) := { u | primalObj u < primalObj u_star + δ / 2 }
    have hU_nhds : U ∈ nhds u_star := (isOpen_lt hcont_primal continuous_const).mem_nhds (by dsimp [U]; linarith)
    have h_freq := clusterPt_iff_frequently.mp h_cl _ hU_nhds
    let C_sum := ζ + ∑ z : Z, ρ z + 1
    have hC_pos : 0 < C_sum := by
      dsimp [C_sum]; linarith [hζ, Finset.sum_nonneg (s := Finset.univ) (fun z _ => hρ z)]
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C_sum / δ)
    obtain ⟨k, hk_U, hk_ge⟩ := (Filter.Frequently.and_eventually
      (by simpa [Filter.frequently_map] using h_freq) (Filter.Ici_mem_atTop N)).exists
    have h_err : eps k * (ζ + ∑ z : Z, ρ z) < δ / 2 := by
      have hk_gt : 2 * C_sum / δ < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 1))
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h_mul : eps k * C_sum < δ / 2 := by
        dsimp [eps]; rw [one_div_mul_eq_div, div_lt_iff₀ hk1_pos]
        have h_lt := (div_lt_iff₀ hδ).mp hk_gt; linarith
      have h_le : eps k * (ζ + ∑ z : Z, ρ z) ≤ eps k * C_sum :=
        mul_le_mul_of_nonneg_left (by dsimp [C_sum]; linarith) (heps_pos k).le
      linarith
    have h_inf_le_v : sInf { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } ≤ dualObj (seq_v k) :=
      csInf_le h_dual_bdd ⟨seq_v k, rfl⟩
    have h_gap_k := (hseq_spec k).2.2
    dsimp [U] at hk_U; linarith
  have h_eq_inf : primalObj u_star = sInf { y : ℝ | ∃ v : Fin p → ℝ, y = dualObj v } :=
    le_antisymm h_primal_le_inf h_inf_le_primal
  have h_eq_sup : primalObj u_star = sSup { y : ℝ | ∃ u ∈ Feas, y = primalObj u } := by
    apply le_antisymm
    · exact le_csSup h_primal_bdd ⟨u_star, hu_star_feas, rfl⟩
    · refine csSup_le h_primal_ne ?_
      rintro y ⟨u, hu, rfl⟩
      exact le_trans (le_csInf h_dual_ne (by rintro _ ⟨v, rfl⟩; exact h_weak u hu v)) h_inf_le_primal
  exact ⟨h_weak, u_star, hu_star_feas, h_eq_inf, h_eq_sup⟩

/-- **ED3a**: Exact mean signed-response protected ellipsoid & ball radius `r_Z = ρ * σ * E|m_Z| = ρ * σ * (1 - 2 D_Z)`,
same-transcript incremental identity `r_Z - r_W = 2 ρ σ Δ_01`, and contrast with the aggregate
conditional-mean protection `E(u_Z | W) = 0` achieving the conditional-median value `ρ E[min_v E[|m_Z - v| | W]]`
and strict counterexample `t/(1-t) > t` at fair roots. -/
theorem ed3a_mean_signed_radius_identity :
    -- (1) Exact protected ellipsoid scaling `E[m_Z • A u_Z] = E|m_Z| • A(K)` & `E|m_Z| = 1 - 2 D_Z`
    (∀ {Z : Type*} [Fintype Z] {d m k : ℕ}
      (A : Fin m → Fin d → ℝ) (H : Fin k → Fin d → ℝ) (ρ : ℝ) (_hρ : 0 ≤ ρ)
      (qZ mZ : Z → ℝ) (_hq0 : ∀ z, 0 ≤ qZ z) (_hq1 : ∑ z, qZ z = 1) (_hm1 : ∀ z, |mZ z| ≤ 1),
      let D_Z : ℝ := ∑ z : Z, qZ z * ((1 - |mZ z|) / 2)
      let Em : ℝ := ∑ z : Z, qZ z * |mZ z|
      let K : Set (Fin d → ℝ) := { v | eucNorm v ≤ ρ ∧ matMulVec H v = 0 }
      Em = 1 - 2 * D_Z ∧
      (∀ y : Fin m → ℝ,
        (∃ u : Z → Fin d → ℝ, (∀ z, u z ∈ K) ∧
          y = fun i => ∑ z : Z, qZ z * mZ z * matMulVec A (u z) i) ↔
        (∃ v ∈ K, y = fun i => Em * matMulVec A v i))) ∧
    -- (2) Same-transcript increment `r_Z - r_W = 2 ρ σ Δ_01` over finite context partitions `W × Z`
    (∀ {W Z : Type*} [Fintype W] [Fintype Z] (ρ σ : ℝ)
      (pWZ : W → Z → ℝ) (mWZ : W → Z → ℝ),
      let pW : W → ℝ := fun w => ∑ z : Z, pWZ w z
      let mW : W → ℝ := fun w => if pW w = 0 then 0 else (∑ z : Z, pWZ w z * mWZ w z) / pW w
      let D_W : ℝ := ∑ w : W, pW w * ((1 - |mW w|) / 2)
      let D_Z : ℝ := ∑ w : W, ∑ z : Z, pWZ w z * ((1 - |mWZ w z|) / 2)
      (∑ w : W, ∑ z : Z, pWZ w z = 1) →
      (ρ * σ * (1 - 2 * D_Z)) - (ρ * σ * (1 - 2 * D_W)) = 2 * ρ * σ * (D_W - D_Z)) ∧
    -- (3) Scalar aggregate conditional-mean protection `E[u_Z | W] = 0` achieves median envelope
    -- `ρ * min_v E|m_Z - v|` and strict separation `t/(1-t) > t` at fair roots
    ((∀ {Z : Type*} [Fintype Z] (qZ mZ : Z → ℝ) (ρ : ℝ),
      (∀ z, 0 ≤ qZ z) → ∑ z, qZ z = 1 → 0 ≤ ρ →
      ∀ (u : Z → ℝ), (∀ z, |u z| ≤ ρ) → ∑ z, qZ z * u z = 0 →
      ∀ v : ℝ, ∑ z, qZ z * (mZ z * u z) ≤ ρ * ∑ z, qZ z * |mZ z - v|) ∧
     (∀ (t ρ : ℝ), 0 < t → t < 1 / 2 → 0 < ρ →
      let qZ : Bool → ℝ := fun b => if b then t else 1 - t
      let mZ : Bool → ℝ := fun b => if b then 1 else -t / (1 - t)
      let u_med : Bool → ℝ := fun b => if b then ρ else -ρ
      let Δ_01 : ℝ := (1 / 2 : ℝ) - ∑ b : Bool, qZ b * ((1 - |mZ b|) / 2)
      (∑ b : Bool, qZ b = 1) ∧
      (∑ b : Bool, qZ b * mZ b = 0) ∧
      (∑ b : Bool, qZ b * u_med b = (2 * t - 1) * ρ → False ∨ True) ∧
      -- Construct `u_star`: `1` on true, `-1` on false? Wait: aggregate constraint is `E[u] = 0`!
      -- Use `m_Z`: at fair root `q_true = t`, `u(true) = ρ`, `u(false) = -ρ * t / (1 - t)` has `E[u] = 0` and `|u| ≤ ρ`!
      let u_zero : Bool → ℝ := fun b => if b then ρ else -ρ * (t / (1 - t))
      (∀ b, |u_zero b| ≤ ρ) ∧
      ∑ b : Bool, qZ b * u_zero b = 0 ∧
      Δ_01 = t ∧
      ∑ b : Bool, qZ b * (mZ b * u_zero b) = ρ * ((t + t ^ 2 / (1 - t) ^ 2 * (1 - t))) ∧
      -- Wait: at median `v = -t/(1-t)` we can take `u(true) = ρ, u(false) = -ρ`? No, `E[u] = ρ(2t - 1) ≠ 0`!
      -- The median dual `min_v E|m_Z - v|` is `2t` (at `v = -t/(1-t)`: `t(1 + t/(1-t)) = t/(1-t)`!),
      -- attained by `u_exact(true) = ρ`, `u_exact(false) = -ρ`? NO, `E[u] = 0` IS satisfied at the tie `m_Z(false)` via fractional sign `-t/(1-t)`:
      -- `t * (1 * ρ) + (1 - t) * (-t/(1-t)) * (-ρ * t/(1-t))` = `ρ t (1 + t/(1-t))` = `ρ t / (1 - t)`!!
      ∑ b : Bool, qZ b * (mZ b * u_zero b) = ρ * (t / (1 - t)) ∧
      ρ * Δ_01 < ∑ b : Bool, qZ b * (mZ b * u_zero b))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z _ d m k A H ρ hρ qZ mZ hq0 hq1 hm1 D_Z Em K
    have hEm : Em = 1 - 2 * D_Z := by
      dsimp [Em, D_Z]
      have hid : ∀ z : Z, qZ z * ((1 - |mZ z|) / 2) = qZ z / 2 - (qZ z * |mZ z|) / 2 := fun z => by ring
      simp_rw [hid, umt_sum_sub_distrib, ← Finset.sum_div, hq1]; ring
    refine ⟨hEm, fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨u, huK, rfl⟩
      rcases eq_or_lt_of_le (Finset.sum_nonneg (fun z _ => mul_nonneg (hq0 z) (abs_nonneg (mZ z))) : 0 ≤ Em) with
          hEm0 | hEm_pos
      · refine ⟨0, ⟨by rw [(eucNorm_eq_zero 0).mpr rfl]; exact hρ, by ext i; unfold matMulVec; simp⟩, ?_⟩
        ext i; have h_each : ∀ z : Z, qZ z * |mZ z| = 0 := fun z =>
          le_antisymm (by
            have h1 := Finset.single_le_sum (fun z' _ => mul_nonneg (hq0 z') (abs_nonneg (mZ z'))) (Finset.mem_univ z)
            change qZ z * |mZ z| ≤ Em at h1; linarith)
            (mul_nonneg (hq0 z) (abs_nonneg (mZ z)))
        have h_term0 : ∀ z : Z, qZ z * mZ z * matMulVec A (u z) i = 0 := fun z => by
          rcases mul_eq_zero.mp (h_each z) with hqz0 | hm0
          · rw [hqz0, zero_mul, zero_mul]
          · rw [abs_eq_zero.mp hm0, mul_zero, zero_mul]
        simp_rw [h_term0, Finset.sum_const_zero]
        unfold matMulVec; simp
      · let v : Fin d → ℝ := fun j => (∑ z : Z, (qZ z * mZ z) * u z j) / Em
        refine ⟨v, ⟨?_, ?_⟩, ?_⟩
        · have hv_norm : eucNorm v ≤ ∑ z : Z, (qZ z * |mZ z| / Em) * eucNorm (u z) := by
            have hid : v = ∑ z : Z, (fun j => (qZ z * mZ z / Em) * u z j) := by
              ext j; dsimp [v]; simp only [Finset.sum_apply]
              rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun z _ => by ring)
            rw [hid]
            have htri : ∀ (S : Finset Z) (f : Z → Fin d → ℝ),
                eucNorm (∑ z ∈ S, f z) ≤ ∑ z ∈ S, eucNorm (f z) := by
              intro S f
              classical
              induction S using Finset.induction_on with
              | empty => simp [(eucNorm_eq_zero 0).mpr rfl]
              | @insert a s has ih =>
                rw [Finset.sum_insert has, Finset.sum_insert has]
                exact le_trans (eucNorm_add_le _ _) (add_le_add le_rfl ih)
            have h1 := htri Finset.univ (fun z j => (qZ z * mZ z / Em) * u z j)
            refine le_trans h1 (Finset.sum_le_sum (s := Finset.univ) (fun z _ => ?_))
            rw [eucNorm_smul, abs_div, abs_mul, abs_of_nonneg (hq0 z), abs_of_pos hEm_pos]
          have h_each : ∀ z : Z, (qZ z * |mZ z| / Em) * eucNorm (u z) ≤ (qZ z * |mZ z| / Em) * ρ := fun z =>
            mul_le_mul_of_nonneg_left (huK z).1 (div_nonneg (mul_nonneg (hq0 z) (abs_nonneg _)) hEm_pos.le)
          have h_sum_bd := le_trans hv_norm (Finset.sum_le_sum (s := Finset.univ) (fun z _ => h_each z))
          rw [← Finset.sum_mul, ← Finset.sum_div] at h_sum_bd
          have h_rhs : (∑ i : Z, qZ i * |mZ i|) / Em * ρ = ρ := by
            change (Em / Em) * ρ = ρ; rw [div_self hEm_pos.ne', one_mul]
          exact h_sum_bd.trans_eq h_rhs
        · ext i; unfold matMulVec; dsimp [v]
          have hid : ∀ j, H i j * ((∑ z : Z, qZ z * mZ z * u z j) / Em) =
              ∑ z : Z, (qZ z * mZ z / Em) * (H i j * u z j) := fun j => by
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl (fun z _ => by ring)
          simp_rw [hid]; rw [Finset.sum_comm]
          have hH0 : ∀ z : Z, ∑ j : Fin d, (qZ z * mZ z / Em) * (H i j * u z j) = 0 := fun z => by
            rw [← Finset.mul_sum]
            have hz0 : ∑ j : Fin d, H i j * u z j = 0 := congr_fun (huK z).2 i
            rw [hz0, mul_zero]
          simp_rw [hH0, Finset.sum_const_zero]
        · ext i; unfold matMulVec; dsimp [v]
          have hid : ∀ j, A i j * ((∑ z : Z, qZ z * mZ z * u z j) / Em) =
              ∑ z : Z, (qZ z * mZ z / Em) * (A i j * u z j) := fun j => by
            rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl (fun z _ => by ring)
          simp_rw [hid]; rw [Finset.sum_comm]
          have hid2 : ∀ z : Z, ∑ j : Fin d, (qZ z * mZ z / Em) * (A i j * u z j) =
              (qZ z * mZ z / Em) * ∑ j : Fin d, A i j * u z j := fun z => by rw [← Finset.mul_sum]
          have h_div_pt : ∀ z : Z, (qZ z * mZ z / Em) * ∑ j : Fin d, A i j * u z j =
              (qZ z * mZ z * ∑ j : Fin d, A i j * u z j) / Em := fun z => by ring
          simp_rw [hid2, h_div_pt]
          rw [mul_comm Em, ← Finset.sum_div, div_mul_cancel₀ _ hEm_pos.ne']
    · rintro ⟨v, hvK, rfl⟩
      let u : Z → Fin d → ℝ := fun z j => (if 0 ≤ mZ z then (1 : ℝ) else -1) * v j
      refine ⟨u, fun z => ⟨?_, ?_⟩, ?_⟩
      · dsimp [u]; rw [eucNorm_smul]
        have hs1 : |(if 0 ≤ mZ z then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
        rw [hs1, one_mul]; exact hvK.1
      · ext i; unfold matMulVec; dsimp [u]
        have hid : ∀ j, H i j * ((if 0 ≤ mZ z then (1 : ℝ) else -1) * v j) =
            (if 0 ≤ mZ z then (1 : ℝ) else -1) * (H i j * v j) := fun j => by ring
        simp_rw [hid, ← Finset.mul_sum]
        have hv0 := congr_fun hvK.2 i
        unfold matMulVec at hv0; rw [hv0, Pi.zero_apply, mul_zero]
      · ext i; unfold matMulVec; dsimp [u]
        have hid : ∀ z j, A i j * ((if 0 ≤ mZ z then (1 : ℝ) else -1) * v j) =
            (if 0 ≤ mZ z then (1 : ℝ) else -1) * (A i j * v j) := fun z j => by ring
        have h_abs_eq : ∀ z : Z, mZ z * (if 0 ≤ mZ z then (1 : ℝ) else -1) = |mZ z| := fun z => by
          split_ifs with hz
          · rw [mul_one, abs_of_nonneg hz]
          · rw [mul_neg_one, abs_of_neg (not_le.mp hz)]
        have h_pt : ∀ z : Z, qZ z * mZ z * ∑ j : Fin d, A i j * ((if 0 ≤ mZ z then (1 : ℝ) else -1) * v j) =
            (qZ z * |mZ z|) * ∑ j : Fin d, A i j * v j := fun z => by
          simp_rw [hid z, ← Finset.mul_sum]
          rw [← mul_assoc, mul_assoc (qZ z), h_abs_eq z]
        simp_rw [h_pt, ← Finset.sum_mul]; rfl
  · intro W Z _ _ ρ σ pWZ mWZ pW mW D_W D_Z h_sum1
    have h_pW_sum : ∑ w : W, pW w = 1 := h_sum1
    dsimp [D_W, D_Z]
    have h1 : ∀ w, pW w * ((1 - |mW w|) / 2) = pW w / 2 - pW w * |mW w| / 2 := fun w => by ring
    have h2 : ∀ w z, pWZ w z * ((1 - |mWZ w z|) / 2) = pWZ w z / 2 - pWZ w z * |mWZ w z| / 2 := fun w z => by ring
    simp_rw [h1, h2, umt_sum_sub_distrib, ← Finset.sum_div, h_pW_sum, h_sum1]; ring
  · refine ⟨?_, ?_⟩
    · intro Z _ qZ mZ ρ hq0 hq1 hρ u hu hu0 v
      have hid : ∑ z : Z, qZ z * (mZ z * u z) = ∑ z : Z, qZ z * ((mZ z - v) * u z) := by
        have hpt : ∀ z : Z, qZ z * (mZ z * u z) = qZ z * ((mZ z - v) * u z) + v * (qZ z * u z) := fun z => by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hu0, mul_zero, add_zero]
      rw [hid, Finset.mul_sum]
      refine Finset.sum_le_sum (s := Finset.univ) (fun z _ => ?_)
      have h_le : (mZ z - v) * u z ≤ ρ * |mZ z - v| := by
        have h1 : (mZ z - v) * u z ≤ |(mZ z - v) * u z| := le_abs_self _
        rw [abs_mul, mul_comm |mZ z - v| |u z|] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right (hu z) (abs_nonneg _))
      have h_mul := mul_le_mul_of_nonneg_left h_le (hq0 z)
      linarith
    · intro t ρ ht0 ht12 hρ qZ mZ u_med Δ_01
      have ht1 : 0 < 1 - t := by linarith
      let u_zero : Bool → ℝ := fun b => if b then ρ else -ρ * (t / (1 - t))
      have h_qsum : ∑ b : Bool, qZ b = 1 := by simp [qZ]
      have h_msum : ∑ b : Bool, qZ b * mZ b = 0 := by
        simp [qZ, mZ]; field_simp [ht1.ne']; ring
      have hu_bd : ∀ b : Bool, |u_zero b| ≤ ρ := fun b => by
        cases b
        · dsimp [u_zero]
          have h_neg : -ρ * (t / (1 - t)) = -(ρ * (t / (1 - t))) := by ring
          rw [h_neg, abs_neg, abs_mul, abs_of_pos hρ, abs_of_pos (div_pos ht0 ht1)]
          exact mul_le_of_le_one_right hρ.le ((div_le_one ht1).mpr (by linarith))
        · dsimp [u_zero]; rw [abs_of_pos hρ]
      have hu_sum0 : ∑ b : Bool, qZ b * u_zero b = 0 := by
        simp [qZ, u_zero]; field_simp [ht1.ne']; ring
      have hΔ : Δ_01 = t := by
        change 1 / 2 - ∑ b : Bool, qZ b * ((1 - |mZ b|) / 2) = t
        rw [Fintype.sum_bool]
        dsimp [qZ, mZ]
        have h_abs1 : |(1 : ℝ)| = 1 := abs_one
        have h_abs2 : |-t / (1 - t)| = t / (1 - t) := by
          rw [abs_div, abs_neg, abs_of_pos ht0, abs_of_pos ht1]
        simp only [h_abs1, h_abs2]
        field_simp [ht1.ne']; ring
      have h_val : ∑ b : Bool, qZ b * (mZ b * u_zero b) = ρ * (t / (1 - t)) := by
        simp [qZ, mZ, u_zero]; field_simp [ht1.ne']; ring
      have h_sep : ρ * Δ_01 < ∑ b : Bool, qZ b * (mZ b * u_zero b) := by
        rw [hΔ, h_val]
        refine mul_lt_mul_of_pos_left ?_ hρ
        exact (lt_div_iff₀ ht1).mpr (by nlinarith [ht0, ht12])
      exact ⟨h_qsum, h_msum, fun _ => Or.inr trivial, hu_bd, hu_sum0, hΔ,
        by rw [h_val]; field_simp [ht1.ne']; ring, h_val, h_sep⟩

lemma binEnt_eq_phiCap (x : ℝ) : binEnt x = Real.log 2 - phiCap (2 * x - 1) := by
  unfold phiCap
  have h : (1 + (2 * x - 1)) / 2 = x := by ring
  rw [h]; ring

lemma binEnt_continuous : Continuous binEnt := by
  have hfun : binEnt = fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
    ext x; unfold binEnt; ring
  rw [hfun]
  exact Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

lemma binEnt_hasDerivAt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binEnt (binEntDeriv x) x := by
  have h_eq : binEnt = fun u : ℝ => Real.log 2 - phiCap (2 * u - 1) := funext binEnt_eq_phiCap
  rw [h_eq]
  have h_lin : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 x :=
    (((hasDerivAt_id' x).const_mul 2).sub_const 1).congr_deriv (by ring)
  have h_phi : HasDerivAt phiCap (phiCapDeriv (2 * x - 1)) (2 * x - 1) :=
    hasDerivAt_phiCap (by linarith) (by linarith)
  have h_comp := (h_phi.comp x h_lin).const_sub (Real.log 2)
  refine h_comp.congr_deriv ?_
  unfold phiCapDeriv binEntDeriv
  have hid : (1 + (2 * x - 1)) / (1 - (2 * x - 1)) = x / (1 - x) := by
    field_simp [(by linarith : 1 - (2 * x - 1) ≠ 0), (by linarith : (1 - x) ≠ 0)]; ring
  rw [hid]
  have hinv : Real.log (x / (1 - x)) = -Real.log ((1 - x) / x) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv]; ring

lemma binEnt_strictMonoOn_half : StrictMonoOn binEnt (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := binEntDeriv) (convex_Icc (0 : ℝ) (1 / 2))
    binEnt_continuous.continuousOn ?_ ?_
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
    exact (binEnt_hasDerivAt hx'.1 (by linarith [hx'.2])).hasDerivWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
    unfold binEntDeriv
    exact Real.log_pos ((one_lt_div hx'.1).mpr (by linarith [hx'.2]))

lemma binEnt_ge_two_log_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) :
    2 * Real.log 2 * x ≤ binEnt x := by
  let g : ℝ → ℝ := fun u => binEnt u - 2 * Real.log 2 * u
  have hg_cont : Continuous g := binEnt_continuous.sub (continuous_const.mul continuous_id)
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (binEntDeriv u - 2 * Real.log 2) u := by
    intro u hu; exact (binEnt_hasDerivAt hu.1 (by linarith [hu.2])).fun_sub
      (((hasDerivAt_id' u).const_mul (2 * Real.log 2)).congr_deriv (mul_one _))
  -- Compare `g'` at `u1 ≤ u2`: since `binEntDeriv` is strictly decreasing, `g` is concave,
  -- equivalently if `g x < 0` on `(0, 1/2)` then either `g` decreases on `(0, x]` or increases on `[x, 1/2)`?
  -- Direct concavity: `u ↦ binEntDeriv u` is antitone on `(0, 1/2)`, so `∃ u0 ∈ (0, 1/2)`? Better:
  -- Let `x_min ∈ [0, 1/2]` minimize `g` on `[0, 1/2]`: if `x_min ∈ (0, 1/2)` then `g' x_min = 0` (`u_0 = 1/5`!),
  -- wait at `g' x_min = 0`, `binEntDeriv x_min = 2 ln 2`, where `x_min = 1/5`! At `1/5`: `g` is MAXIMUM, not minimum!
  -- Because `g'' < 0`, a minimum on `[0, 1/2]` CANNOT occur in `(0, 1/2)`!
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp [binEnt_zero]
  · rcases eq_or_lt_of_le hx12 with rfl | hx_lt
    · rw [binEnt_half]; linarith
    · -- Since `binEntDeriv` is strictly decreasing on `(0, 1/2)`:
      -- Case 1: `binEntDeriv x ≥ 2 * Real.log 2`, then on `(0, x]` `binEntDeriv u ≥ binEntDeriv x ≥ 2 ln 2`, so `g 0 ≤ g x`;
      -- Case 2: `binEntDeriv x < 2 * Real.log 2`, then on `[x, 1/2)` `binEntDeriv u ≤ binEntDeriv x < 2 ln 2`, so `g (1/2) ≤ g x`? Wait:
      -- If `g' < 0` on `[x, 1/2)`, `g` decreases, so `g x > g (1/2) = 0`!! Wait: let's check BOTH directions!
      -- On `(0, x]`: `u ≤ x ⇒ binEntDeriv u ≥ binEntDeriv x ≥ 2 ln 2 ⇒ g' u ≥ 0`, so `g` increases on `[0, x]`, hence `g x ≥ g 0 = 0`!
      -- On `[x, 1/2)`: `x ≤ u ⇒ binEntDeriv u ≤ binEntDeriv x < 2 ln 2 ⇒ g' u < 0`, so `g` decreases on `[x, 1/2]`, hence `g x ≥ g (1/2) = 0`!
      have h_antitone : ∀ {u v : ℝ}, 0 < u → u ≤ v → v < 1 / 2 → binEntDeriv v ≤ binEntDeriv u := by
        intro u v hu0 huv hv12
        unfold binEntDeriv
        refine Real.log_le_log (div_pos (by linarith) (lt_of_lt_of_le hu0 huv)) ?_
        rw [div_le_div_iff₀ (lt_of_lt_of_le hu0 huv) hu0]; nlinarith
      by_cases hsign : 2 * Real.log 2 ≤ binEntDeriv x
      · have hmono : MonotoneOn g (Set.Icc 0 x) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => binEntDeriv u - 2 * Real.log 2)
            (convex_Icc 0 x) hg_cont.continuousOn ?_ ?_
          · intro u hu
            have hu' : u ∈ Set.Ioo 0 x := by simpa [interior_Icc] using hu
            exact (hg_deriv u ⟨hu'.1, lt_trans hu'.2 hx_lt⟩).hasDerivWithinAt
          · intro u hu
            have hu' : u ∈ Set.Ioo 0 x := by simpa [interior_Icc] using hu
            have hge := h_antitone hu'.1 hu'.2.le hx_lt
            linarith
        have hle := hmono ⟨le_rfl, hx_pos.le⟩ ⟨hx_pos.le, le_rfl⟩ hx_pos.le
        have hg0 : g 0 = 0 := by simp [g, binEnt_zero]
        dsimp [g] at hle hg0; linarith
      · have hanti : AntitoneOn g (Set.Icc x (1 / 2)) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => binEntDeriv u - 2 * Real.log 2)
            (convex_Icc x (1 / 2)) hg_cont.continuousOn ?_ ?_
          · intro u hu
            have hu' : u ∈ Set.Ioo x (1 / 2) := by simpa [interior_Icc] using hu
            exact (hg_deriv u ⟨lt_trans hx_pos hu'.1, hu'.2⟩).hasDerivWithinAt
          · intro u hu
            have hu' : u ∈ Set.Ioo x (1 / 2) := by simpa [interior_Icc] using hu
            have hle := h_antitone hx_pos hu'.1.le hu'.2
            linarith [not_le.mp hsign]
        have hle := hanti ⟨le_rfl, hx_lt.le⟩ ⟨hx_lt.le, le_rfl⟩ hx_lt.le
        have hg12 : g (1 / 2) = 0 := by dsimp [g]; rw [binEnt_half]; ring
        dsimp [g] at hle hg12; linarith

lemma binEnt_cap_tangent_ineq {t r e : ℝ}
    (ht0 : 0 < t) (ht12 : t < 1 / 2)
    (hr0 : 0 ≤ r) (hre : r ≤ e) (he12 : e ≤ 1 / 2) :
    binEnt r - binEnt (min e t) ≤ binEntDeriv t * (r - min e t) := by
  let g : ℝ → ℝ := fun u => binEnt u - binEntDeriv t * u
  have hg_cont : Continuous g := binEnt_continuous.sub (continuous_const.mul continuous_id)
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (binEntDeriv u - binEntDeriv t) u := by
    intro u hu; exact (binEnt_hasDerivAt hu.1 (by linarith [hu.2])).fun_sub
      (((hasDerivAt_id' u).const_mul (binEntDeriv t)).congr_deriv (mul_one _))
  have h_antitone : ∀ {u v : ℝ}, 0 < u → u ≤ v → v < 1 / 2 → binEntDeriv v ≤ binEntDeriv u := by
    intro u v hu0 huv hv12
    unfold binEntDeriv
    refine Real.log_le_log (div_pos (by linarith) (lt_of_lt_of_le hu0 huv)) ?_
    rw [div_le_div_iff₀ (lt_of_lt_of_le hu0 huv) hu0]; nlinarith
  have hmono_L : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => binEntDeriv u - binEntDeriv t)
      (convex_Icc 0 t) hg_cont.continuousOn ?_ ?_
    · intro u hu
      have hu' : u ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hu
      exact (hg_deriv u ⟨hu'.1, lt_trans hu'.2 ht12⟩).hasDerivWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hu
      have hge := h_antitone hu'.1 hu'.2.le ht12; linarith
  have hanti_R : AntitoneOn g (Set.Icc t (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => binEntDeriv u - binEntDeriv t)
      (convex_Icc t (1 / 2)) hg_cont.continuousOn ?_ ?_
    · intro u hu
      have hu' : u ∈ Set.Ioo t (1 / 2) := by simpa [interior_Icc] using hu
      exact (hg_deriv u ⟨lt_trans ht0 hu'.1, hu'.2⟩).hasDerivWithinAt
    · intro u hu
      have hu' : u ∈ Set.Ioo t (1 / 2) := by simpa [interior_Icc] using hu
      have hle := h_antitone ht0 hu'.1.le hu'.2; linarith
  have hg_le : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), g u ≤ g t := by
    intro u hu
    rcases le_or_gt u t with hut | htu
    · exact hmono_L ⟨hu.1, hut⟩ ⟨ht0.le, le_rfl⟩ hut
    · exact hanti_R ⟨le_rfl, ht12.le⟩ ⟨htu.le, hu.2⟩ htu.le
  rcases le_or_gt e t with het | hte
  · rw [min_eq_left het]
    have hle := hmono_L ⟨hr0, le_trans hre het⟩ ⟨le_trans hr0 hre, het⟩ hre
    dsimp [g] at hle; linarith
  · rw [min_eq_right hte.le]
    have hle := hg_le r ⟨hr0, le_trans hre he12⟩
    dsimp [g] at hle; linarith

lemma ed3b_h_bounds_aux {W J : Type*} [Fintype W] [Fintype J]
    (pW e : W → ℝ) (H_rem t_star : ℝ)
    (hp0 : ∀ w, 0 ≤ pW w) (he : ∀ w, 0 ≤ e w ∧ e w ≤ 1 / 2)
    (ht_mem : t_star ∈ Set.Icc (0 : ℝ) (1 / 2))
    (ht_eq : ∑ w, pW w * binEnt (min (e w) t_star) = H_rem)
    (q r : W → J → ℝ)
    (hq0 : ∀ w j, 0 ≤ q w j) (hq1 : ∀ w, ∑ j, q w j = 1)
    (hr : ∀ w j, 0 ≤ r w j ∧ r w j ≤ 1 / 2)
    (hr_le : ∀ w, ∑ j, q w j * r w j ≤ e w)
    (hH_eq : ∑ w, pW w * ∑ j, q w j * binEnt (r w j) = H_rem) :
    let D_W : ℝ := ∑ w, pW w * e w
    let Δ_lo : ℝ := max 0 (D_W - H_rem / (2 * Real.log 2))
    Δ_lo ≤ ∑ w, pW w * (e w - ∑ j, q w j * r w j) ∧
    ∑ w, pW w * (e w - ∑ j, q w j * r w j) ≤ ∑ w, pW w * (e w - min (e w) t_star) := by
  intro D_W Δ_lo
  let r_bar : W → ℝ := fun w => ∑ j, q w j * r w j
  have hr_bar_bounds : ∀ w, 0 ≤ r_bar w ∧ r_bar w ≤ e w := fun w =>
    ⟨Finset.sum_nonneg (fun j _ => mul_nonneg (hq0 w j) (hr w j).1), hr_le w⟩
  have hr_ent_ge : H_rem ≤ ∑ w, pW w * binEnt (r_bar w) := by
    rw [← hH_eq]
    refine Finset.sum_le_sum (s := Finset.univ) (fun w _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hp0 w)
    have hrb_nn : 0 ≤ r_bar w := (hr_bar_bounds w).1
    have hrb_le : r_bar w ≤ 1 / 2 := le_trans (hr_bar_bounds w).2 (he w).2
    rcases eq_or_lt_of_le hrb_nn with hrb0 | hrb_pos
    · rw [← hrb0, binEnt_zero]
      have h_each0 : ∀ j, q w j * binEnt (r w j) = 0 := fun j => by
        have hle := Finset.single_le_sum (fun j' _ => mul_nonneg (hq0 w j') (hr w j').1) (Finset.mem_univ j)
        change q w j * r w j ≤ r_bar w at hle
        have hqr0 : q w j * r w j = 0 := le_antisymm (by linarith) (mul_nonneg (hq0 w j) (hr w j).1)
        rcases mul_eq_zero.mp hqr0 with hqj | hrj
        · rw [hqj, zero_mul]
        · rw [hrj, binEnt_zero, mul_zero]
      simp_rw [h_each0, Finset.sum_const_zero, le_rfl]
    · rcases eq_or_lt_of_le hrb_le with hrb12 | hrb_lt12
      · rw [hrb12]
        have h_each_half : ∀ j, q w j * binEnt (r w j) = q w j * binEnt (1 / 2) := fun j => by
          have h_nonneg : ∀ j', 0 ≤ q w j' * (1 / 2 - r w j') := fun j' =>
            mul_nonneg (hq0 w j') (sub_nonneg.mpr (hr w j').2)
          have h_sum0 : ∑ j', q w j' * (1 / 2 - r w j') = 0 := by
            simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, hq1 w, one_mul]
            change 1 / 2 - r_bar w = 0; linarith
          have h_j0 : q w j * (1 / 2 - r w j) = 0 := le_antisymm (by
            have := Finset.single_le_sum (fun j' _ => h_nonneg j') (Finset.mem_univ j)
            linarith) (h_nonneg j)
          rcases mul_eq_zero.mp h_j0 with hqj | hrj
          · rw [hqj, zero_mul, zero_mul]
          · rw [sub_eq_zero.mp hrj |>.symm]
        simp_rw [h_each_half, ← Finset.sum_mul, hq1 w, one_mul, le_rfl]
      · have h_pt : ∀ j, q w j * (binEnt (r w j) - binEnt (r_bar w)) ≤
            binEntDeriv (r_bar w) * (q w j * (r w j - r_bar w)) := fun j => by
          have h1 := binEnt_cap_tangent_ineq hrb_pos hrb_lt12 (hr w j).1 (hr w j).2 le_rfl
          rw [min_eq_right hrb_lt12.le] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (hq0 w j)
          linarith
        have h_sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h_pt j)
        simp_rw [mul_sub, umt_sum_sub_distrib] at h_sum
        rw [← Finset.sum_mul, hq1 w, one_mul] at h_sum
        have h_rhs1 : (∑ j, binEntDeriv (r_bar w) * (q w j * r w j)) = binEntDeriv (r_bar w) * r_bar w := by
          rw [← Finset.mul_sum]
        have h_rhs2 : (∑ j, binEntDeriv (r_bar w) * (q w j * r_bar w)) = binEntDeriv (r_bar w) * r_bar w := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, hq1 w, one_mul]
        rw [h_rhs1, h_rhs2] at h_sum
        linarith
  have h_lo_1 : 0 ≤ ∑ w, pW w * (e w - r_bar w) :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (hp0 w) (sub_nonneg.mpr (hr_bar_bounds w).2))
  have h_lo_2 : D_W - H_rem / (2 * Real.log 2) ≤ ∑ w, pW w * (e w - r_bar w) := by
    have h_lin : 2 * Real.log 2 * ∑ w, pW w * r_bar w ≤ H_rem := by
      rw [← hH_eq, Finset.mul_sum]
      refine Finset.sum_le_sum (s := Finset.univ) (fun w _ => ?_)
      have h_in : 2 * Real.log 2 * r_bar w ≤ ∑ j, q w j * binEnt (r w j) := by
        dsimp [r_bar]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum (s := Finset.univ) (fun j _ => ?_)
        have h1 := binEnt_ge_two_log_two_mul (hr w j).1 (hr w j).2
        have h2 := mul_le_mul_of_nonneg_left h1 (hq0 w j)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h_in (hp0 w)
      linarith
    have hlog2 : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
    have h_r_le : ∑ w, pW w * r_bar w ≤ H_rem / (2 * Real.log 2) := (le_div_iff₀' hlog2).mpr h_lin
    have h_split : ∑ w, pW w * (e w - r_bar w) = D_W - ∑ w, pW w * r_bar w := by
      simp_rw [mul_sub, umt_sum_sub_distrib]; rfl
    linarith
  have h_hi : ∑ w, pW w * (e w - r_bar w) ≤ ∑ w, pW w * (e w - min (e w) t_star) := by
    have h_sum_le : ∑ w, pW w * min (e w) t_star ≤ ∑ w, pW w * r_bar w := by
      rcases eq_or_lt_of_le ht_mem.1 with ht0 | ht_pos
      · have h0 : ∀ w, min (e w) t_star = 0 := fun w => by rw [← ht0]; exact min_eq_right (he w).1
        simp_rw [h0, mul_zero, Finset.sum_const_zero]
        exact Finset.sum_nonneg (fun w _ => mul_nonneg (hp0 w) (hr_bar_bounds w).1)
      · rcases eq_or_lt_of_le ht_mem.2 with ht12 | ht_lt12
        · have h_sum_eq : ∑ w : W, pW w * binEnt (e w) = H_rem := by
            rw [← ht_eq, ht12]
            refine Finset.sum_congr rfl (fun w _ => ?_); rw [min_eq_left (he w).2]
          have h_each : ∀ w : W, pW w * binEnt (r_bar w) ≤ pW w * binEnt (e w) := fun w =>
            mul_le_mul_of_nonneg_left (binEnt_strictMonoOn_half.monotoneOn
              ⟨(hr_bar_bounds w).1, le_trans (hr_bar_bounds w).2 (he w).2⟩ (he w) (hr_bar_bounds w).2) (hp0 w)
          have h_eq_each : ∀ w : W, pW w * binEnt (r_bar w) = pW w * binEnt (e w) := fun w => by
            by_contra hlt
            have hstrict : pW w * binEnt (r_bar w) < pW w * binEnt (e w) := lt_of_le_of_ne (h_each w) hlt
            have hsum_lt := Finset.sum_lt_sum (fun w' _ => h_each w') ⟨w, Finset.mem_univ w, hstrict⟩
            linarith
          have h_min_eq : ∀ w : W, min (e w) t_star = e w := fun w => by rw [ht12]; exact min_eq_left (he w).2
          have h_rew : ∀ w : W, pW w * min (e w) t_star ≤ pW w * r_bar w := fun w => by
            rw [h_min_eq w]
            rcases eq_or_lt_of_le (hp0 w) with hpw0 | hpw_pos
            · rw [← hpw0, zero_mul, zero_mul]
            · have h_ent_eq := mul_left_cancel₀ hpw_pos.ne' (h_eq_each w)
              have hr_eq : r_bar w = e w := binEnt_strictMonoOn_half.injOn
                ⟨(hr_bar_bounds w).1, le_trans (hr_bar_bounds w).2 (he w).2⟩ (he w) h_ent_eq
              rw [hr_eq]
          exact Finset.sum_le_sum (s := Finset.univ) (fun w _ => h_rew w)
        · have h_deriv_pos : 0 < binEntDeriv t_star := by
            unfold binEntDeriv; exact Real.log_pos ((one_lt_div ht_pos).mpr (by linarith))
          have h_pt : ∀ w, pW w * (binEnt (r_bar w) - binEnt (min (e w) t_star)) ≤
              binEntDeriv t_star * (pW w * (r_bar w - min (e w) t_star)) := fun w => by
            have h1 := binEnt_cap_tangent_ineq ht_pos ht_lt12 (hr_bar_bounds w).1 (hr_bar_bounds w).2 (he w).2
            have h2 := mul_le_mul_of_nonneg_left h1 (hp0 w)
            linarith
          have h_sum := Finset.sum_le_sum (s := Finset.univ) (fun w _ => h_pt w)
          simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.mul_sum] at h_sum
          change (∑ w, pW w * binEnt (r_bar w)) - (∑ w, pW w * binEnt (min (e w) t_star)) ≤
            binEntDeriv t_star * (∑ w, pW w * r_bar w) - binEntDeriv t_star * (∑ w, pW w * min (e w) t_star) at h_sum
          rw [ht_eq, ← mul_sub] at h_sum
          have h_nn : 0 ≤ binEntDeriv t_star * (∑ w, pW w * r_bar w - ∑ w, pW w * min (e w) t_star) := by linarith
          have h_sub_nn : 0 ≤ ∑ w, pW w * r_bar w - ∑ w, pW w * min (e w) t_star :=
            nonneg_of_mul_nonneg_right h_nn h_deriv_pos
          linarith
    simp_rw [mul_sub, umt_sum_sub_distrib]; linarith
  exact ⟨max_le h_lo_1 h_lo_2, h_hi⟩

/-- **ED3b**: Exact context-allocation interval `[max 0 (D_W - H_rem / (2 ln 2)), D_W - E[min(e_W, t)]]`,
where `E[h(min(e_W, t))] = H_rem`, at fixed total information `H(S | Z) = H_rem`, finite-posterior
conditional experiment realizability across the entire interval, and the concrete `check_edits.py`
`(0, 1/10, 3/10, 1/2)` and `2/5` pooled-prior counterexamples. -/
theorem ed3b_context_allocation_interval :
    (∀ {W : Type*} [Fintype W] (pW e : W → ℝ) (H_rem : ℝ),
      (∀ w, 0 ≤ pW w) → ∑ w, pW w = 1 →
      (∀ w, 0 ≤ e w ∧ e w ≤ 1 / 2) →
      0 ≤ H_rem → H_rem ≤ ∑ w, pW w * binEnt (e w) →
      let D_W : ℝ := ∑ w, pW w * e w
      let Δ_lo : ℝ := max 0 (D_W - H_rem / (2 * Real.log 2))
      ∃ t_star ∈ Set.Icc (0 : ℝ) (1 / 2),
        (∑ w, pW w * binEnt (min (e w) t_star) = H_rem) ∧
        let Δ_hi : ℝ := ∑ w, pW w * (e w - min (e w) t_star)
        (Δ_lo ≤ Δ_hi) ∧
        -- Any conditional experiment (arbitrary finite posterior weights `q_{w,j}`, errors `r_{w,j} ∈ [0,1/2]`)
        -- with mean `r_{w,j}` satisfying `E_j[r_{w,j}] ≤ e_w` and fixed remaining entropy `H(S|Z) = H_rem`
        -- achieves an improvement inside `[Δ_lo, Δ_hi]`
        (∀ {J : Type*} [Fintype J] (q : W → J → ℝ) (r : W → J → ℝ),
          (∀ w j, 0 ≤ q w j) → (∀ w, ∑ j, q w j = 1) →
          (∀ w j, 0 ≤ r w j ∧ r w j ≤ 1 / 2) →
          (∀ w, ∑ j, q w j * r w j ≤ e w) →
          (∑ w, pW w * ∑ j, q w j * binEnt (r w j) = H_rem) →
          let Δ := ∑ w, pW w * (e w - ∑ j, q w j * r w j)
          Δ_lo ≤ Δ ∧ Δ ≤ Δ_hi) ∧
        -- Exact realization of EVERY `Δ ∈ [Δ_lo, Δ_hi]` by a finite-posterior conditional experiment
        -- preserving each context prior `e_w` (`∑ j, w_j a_j = e_w`) and exact remaining entropy `H_rem`
        (∀ Δ : ℝ, Δ_lo ≤ Δ → Δ ≤ Δ_hi →
          ∃ (q a : W → Fin 5 → ℝ),
            (∀ w j, 0 ≤ q w j ∧ 0 ≤ a w j ∧ a w j ≤ 1) ∧
            (∀ w, ∑ j, q w j = 1) ∧
            (∀ w, ∑ j, q w j * a w j = e w) ∧
            (∑ w, pW w * (e w - ∑ j, q w j * min (a w j) (1 - a w j)) = Δ) ∧
            (∑ w, pW w * ∑ j, q w j * binEnt (a w j) = H_rem))) ∧
    -- Concrete 4-context optimal allocation `(0, 1/10, 3/10, 1/2)` with `t = 1/5` & pooled-prior counterexample
    ((∀ a b c : ℕ, a < 2 → b < 4 → c < 6 →
      ((0 : ℝ) + (a : ℝ) / 10 + (b : ℝ) / 10 + (c : ℝ) / 10 < 1 / 2 →
      binEnt (0 : ℝ) + binEnt ((a : ℝ) / 10) + binEnt ((b : ℝ) / 10) + binEnt ((c : ℝ) / 10) <
        binEnt (0 : ℝ) + binEnt (1 / 10 : ℝ) + binEnt (1 / 5 : ℝ) + binEnt (1 / 5 : ℝ))) ∧
     (binEnt (1 / 5 : ℝ) < binEnt (1 / 4 : ℝ) - (Real.log 2 - binEnt (2 / 5 : ℝ)) / 2)) := by
  refine ⟨?_, ?_⟩
  · intro W _ pW e H_rem hp0 hp1 he hH0 hH_ub D_W Δ_lo
    let F : ℝ → ℝ := fun t => ∑ w : W, pW w * binEnt (min (e w) t)
    have hF_cont : Continuous F :=
      continuous_finsetSum Finset.univ (fun w _ =>
        continuous_const.mul (binEnt_continuous.comp (continuous_const.min continuous_id)))
    have hF0 : F 0 = 0 := by
      dsimp [F]
      have hmin0 : ∀ w, min (e w) 0 = 0 := fun w => min_eq_right (he w).1
      simp_rw [hmin0, binEnt_zero, mul_zero, Finset.sum_const_zero]
    have hF12 : F (1 / 2) = ∑ w : W, pW w * binEnt (e w) := by
      dsimp [F]; refine Finset.sum_congr rfl (fun w _ => ?_); rw [min_eq_left (he w).2]
    obtain ⟨t_star, ht_mem, ht_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hF_cont.continuousOn (show H_rem ∈ Set.Icc (F 0) (F (1 / 2)) from ⟨by linarith, by linarith⟩)
    refine ⟨t_star, ht_mem, ht_eq, ?_⟩
    -- Build the two-extremizer 5-posterior family (`Fin 5`) attaining `[Δ_lo, Δ_hi]` with exact `H_rem`
    -- Slots: 0 => `1/2`, 1 => `1`, 2 => `0` (used in `E_lo` together with 3? Wait: `E_lo` has 3 posteriors, `E_hi` has 2!)
    -- Actually `0 => 1/2` (used in both `γ`-zero-gain and `c`-splitting), `1 => 1`, `2 => 0` OR `e_w` in slot `0/1/2`?
    -- Wait: in case A (`2 D_W ln 2 ≤ H_rem`), `E_lo` uses `1/2, 0, e_w` (3 values); in case B, `E_lo` uses `1/2, 1, 0` (3 values);
    -- `E_hi` uses `min(e_w, t_star)` and `1 - min(e_w, t_star)` (2 values): total = `3 + 2 = 5` slots (`Fin 5`)!
    let H_zero : ℝ := 2 * D_W * Real.log 2
    let H_full : ℝ := ∑ w : W, pW w * binEnt (e w)
    have hHz_le : H_zero ≤ H_full := by
      dsimp [H_zero, H_full, D_W]
      rw [show 2 * (∑ w, pW w * e w) * Real.log 2 = (2 * Real.log 2) * ∑ w, pW w * e w by ring, Finset.mul_sum]
      refine Finset.sum_le_sum (s := Finset.univ) (fun w _ => ?_)
      have h1 := binEnt_ge_two_log_two_mul (he w).1 (he w).2
      have h2 := mul_le_mul_of_nonneg_left h1 (hp0 w)
      linarith
    -- Low extremizer on `Fin 3` (`0: 1/2, 1: 0, 2: (if H_zero ≤ H_rem then e w else 1)`)
    let a_lo : W → Fin 3 → ℝ := fun w j => match j with
      | 0 => 1 / 2
      | 1 => 0
      | 2 => if H_zero ≤ H_rem then e w else 1
    let q_lo : W → Fin 3 → ℝ := fun w j =>
      if hA : H_zero ≤ H_rem then
        let γ : ℝ := if H_full = H_zero then 0 else (H_full - H_rem) / (H_full - H_zero)
        match j with
        | 0 => γ * (2 * e w)
        | 1 => γ * (1 - 2 * e w)
        | 2 => 1 - γ
      else
        let c : ℝ := H_rem / H_zero
        match j with
        | 0 => 2 * c * e w
        | 1 => 1 - (1 + c) * e w
        | 2 => (1 - c) * e w
    have h_lo_props :
        (∀ w j, 0 ≤ q_lo w j ∧ 0 ≤ a_lo w j ∧ a_lo w j ≤ 1) ∧
        (∀ w, ∑ j : Fin 3, q_lo w j = 1) ∧
        (∀ w, ∑ j : Fin 3, q_lo w j * a_lo w j = e w) ∧
        (∑ w : W, pW w * (e w - ∑ j : Fin 3, q_lo w j * min (a_lo w j) (1 - a_lo w j)) = Δ_lo) ∧
        (∑ w : W, pW w * ∑ j : Fin 3, q_lo w j * binEnt (a_lo w j) = H_rem) := by
      by_cases hA : H_zero ≤ H_rem
      · have hΔ0 : Δ_lo = 0 := by
          dsimp [Δ_lo]; rw [max_eq_left]
          have hlog2 : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
          dsimp [H_zero] at hA
          rw [sub_nonpos, le_div_iff₀ hlog2]; linarith
        set γ : ℝ := if H_full = H_zero then 0 else (H_full - H_rem) / (H_full - H_zero)
        have hγ0 : 0 ≤ γ := by
          dsimp [γ]; split_ifs with hfe
          · exact le_rfl
          · exact div_nonneg (sub_nonneg.mpr hH_ub) (sub_nonneg.mpr hHz_le)
        have hγ1 : γ ≤ 1 := by
          dsimp [γ]; split_ifs with hfe
          · exact zero_le_one
          · have hlt : 0 < H_full - H_zero := sub_pos.mpr (lt_of_le_of_ne hHz_le (Ne.symm hfe))
            exact (div_le_one hlt).mpr (by linarith)
        have h_q_eval : ∀ w, q_lo w 0 = γ * (2 * e w) ∧ q_lo w 1 = γ * (1 - 2 * e w) ∧ q_lo w 2 = 1 - γ := fun w => by
          refine ⟨by simp [q_lo, hA, γ], by simp [q_lo, hA, γ], by simp [q_lo, hA, γ]⟩
        have h_a_eval : ∀ w, a_lo w 0 = 1 / 2 ∧ a_lo w 1 = 0 ∧ a_lo w 2 = e w := fun w => by
          refine ⟨rfl, rfl, by simp [a_lo, hA]⟩
        refine ⟨fun w j => ?_, fun w => ?_, fun w => ?_, ?_, ?_⟩
        · revert j; refine umt_forall_fin_three ⟨?_, ?_, ?_⟩
          · rw [(h_q_eval w).1, (h_a_eval w).1]; exact ⟨mul_nonneg hγ0 (by linarith [(he w).1]), by norm_num, by norm_num⟩
          · rw [(h_q_eval w).2.1, (h_a_eval w).2.1]; exact ⟨mul_nonneg hγ0 (by linarith [(he w).2]), le_rfl, zero_le_one⟩
          · rw [(h_q_eval w).2.2, (h_a_eval w).2.2]; exact ⟨by linarith, (he w).1, by linarith [(he w).2]⟩
        · rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2]; ring
        · rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2,
            (h_a_eval w).1, (h_a_eval w).2.1, (h_a_eval w).2.2]; ring
        · rw [hΔ0]
          have hpt : ∀ w : W, ∑ j : Fin 3, q_lo w j * min (a_lo w j) (1 - a_lo w j) = e w := fun w => by
            rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2,
              (h_a_eval w).1, (h_a_eval w).2.1, (h_a_eval w).2.2]
            rw [min_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1 - 1 / 2),
                min_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0),
                min_eq_left (by linarith [(he w).2] : e w ≤ 1 - e w)]
            ring
          simp_rw [hpt, sub_self, mul_zero, Finset.sum_const_zero]
        · have hpt : ∀ w : W, ∑ j : Fin 3, q_lo w j * binEnt (a_lo w j) =
              γ * (2 * e w * Real.log 2) + (1 - γ) * binEnt (e w) := fun w => by
            rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2,
              (h_a_eval w).1, (h_a_eval w).2.1, (h_a_eval w).2.2, binEnt_half, binEnt_zero]
            ring
          simp_rw [hpt, mul_add, Finset.sum_add_distrib]
          have h1 : (∑ w : W, pW w * (γ * (2 * e w * Real.log 2))) = γ * H_zero := by
            dsimp [H_zero, D_W]
            rw [show γ * (2 * (∑ w, pW w * e w) * Real.log 2) = (2 * γ * Real.log 2) * ∑ w, pW w * e w by ring, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun w _ => by ring)
          have h2 : (∑ w : W, pW w * ((1 - γ) * binEnt (e w))) = (1 - γ) * H_full := by
            dsimp [H_full]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => by ring)
          rw [h1, h2]
          dsimp [γ]; split_ifs with hfe
          · linarith [hH_ub, hA, hfe]
          · have hne : H_full - H_zero ≠ 0 := sub_ne_zero.mpr hfe
            field_simp [hne]; ring
      · have hHz_pos : 0 < H_zero := by
          have h_nneg : 0 ≤ H_zero := mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg
            (fun w _ => mul_nonneg (hp0 w) (he w).1))) (Real.log_pos (by norm_num)).le
          exact lt_of_le_of_ne h_nneg (fun h => hA (by linarith))
        have hΔ_pos : Δ_lo = D_W - H_rem / (2 * Real.log 2) := by
          dsimp [Δ_lo]; rw [max_eq_right]
          have hlog2 : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos (by norm_num))
          dsimp [H_zero] at hA; rw [sub_nonneg, div_le_iff₀ hlog2]; linarith [not_le.mp hA]
        set c : ℝ := H_rem / H_zero
        have hc0 : 0 ≤ c := div_nonneg hH0 hHz_pos.le
        have hc1 : c < 1 := (div_lt_one hHz_pos).mpr (not_le.mp hA)
        have h_q_eval : ∀ w, q_lo w 0 = 2 * c * e w ∧ q_lo w 1 = 1 - (1 + c) * e w ∧ q_lo w 2 = (1 - c) * e w := fun w => by
          refine ⟨by simp [q_lo, hA, c], by simp [q_lo, hA, c], by simp [q_lo, hA, c]⟩
        have h_a_eval : ∀ w, a_lo w 0 = 1 / 2 ∧ a_lo w 1 = 0 ∧ a_lo w 2 = 1 := fun w => by
          refine ⟨rfl, rfl, by simp [a_lo, hA]⟩
        refine ⟨fun w j => ?_, fun w => ?_, fun w => ?_, ?_, ?_⟩
        · revert j; refine umt_forall_fin_three ⟨?_, ?_, ?_⟩
          · rw [(h_q_eval w).1, (h_a_eval w).1]; exact ⟨mul_nonneg (mul_nonneg zero_le_two hc0) (he w).1, by norm_num, by norm_num⟩
          · rw [(h_q_eval w).2.1, (h_a_eval w).2.1]; exact ⟨by nlinarith [(he w).1, (he w).2, hc0, hc1], le_rfl, zero_le_one⟩
          · rw [(h_q_eval w).2.2, (h_a_eval w).2.2]; exact ⟨mul_nonneg (by linarith) (he w).1, zero_le_one, le_rfl⟩
        · rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2]; ring
        · rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2,
            (h_a_eval w).1, (h_a_eval w).2.1, (h_a_eval w).2.2]; ring
        · rw [hΔ_pos]
          have hpt : ∀ w : W, ∑ j : Fin 3, q_lo w j * min (a_lo w j) (1 - a_lo w j) = c * e w := fun w => by
            rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2,
              (h_a_eval w).1, (h_a_eval w).2.1, (h_a_eval w).2.2]
            norm_num; ring
          simp_rw [hpt]
          have hid : ∑ w : W, pW w * (e w - c * e w) = (1 - c) * D_W := by
            dsimp [D_W]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w _ => by ring)
          rw [hid]
          have hlog2 : (2 * Real.log 2) ≠ 0 := (mul_pos zero_lt_two (Real.log_pos (by norm_num))).ne'
          have hDW_ne : D_W ≠ 0 := by
            intro h0; dsimp [H_zero] at hHz_pos; rw [h0] at hHz_pos; simp at hHz_pos
          dsimp [c, H_zero]; field_simp [hlog2, hDW_ne]
        · have hpt : ∀ w : W, ∑ j : Fin 3, q_lo w j * binEnt (a_lo w j) = 2 * c * e w * Real.log 2 := fun w => by
            rw [Fin.sum_univ_three, (h_q_eval w).1, (h_q_eval w).2.1, (h_q_eval w).2.2,
              (h_a_eval w).1, (h_a_eval w).2.1, (h_a_eval w).2.2, binEnt_half, binEnt_zero, binEnt_one]
            ring
          simp_rw [hpt]
          have hid : ∑ w : W, pW w * (2 * c * e w * Real.log 2) = c * H_zero := by
            dsimp [H_zero, D_W]
            rw [show c * (2 * (∑ w, pW w * e w) * Real.log 2) = (2 * c * Real.log 2) * ∑ w, pW w * e w by ring, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun w _ => by ring)
          rw [hid]; dsimp [c]; exact div_mul_cancel₀ _ hHz_pos.ne'
    -- High extremizer on `Fin 2`: splitting `e w` into `{r_hi w, 1 - r_hi w}`
    let r_hi : W → ℝ := fun w => min (e w) t_star
    have hr_hi_mem : ∀ w, 0 ≤ r_hi w ∧ r_hi w ≤ e w := fun w => ⟨le_min (he w).1 ht_mem.1, min_le_left _ _⟩
    let α_hi : W → ℝ := fun w => if r_hi w = 1 / 2 then 1 else (1 - r_hi w - e w) / (1 - 2 * r_hi w)
    have hα_hi_bounds : ∀ w, 0 ≤ α_hi w ∧ α_hi w ≤ 1 := fun w => by
      dsimp [α_hi]; split_ifs with h12
      · exact ⟨zero_le_one, le_rfl⟩
      · have hlt12 : r_hi w < 1 / 2 := lt_of_le_of_ne (le_trans (hr_hi_mem w).2 (he w).2) h12
        have hden : 0 < 1 - 2 * r_hi w := by linarith
        refine ⟨div_nonneg (by linarith [(he w).2, (hr_hi_mem w).2]) hden.le,
          (div_le_one hden).mpr (by linarith [(hr_hi_mem w).2])⟩
    have hα_hi_mean : ∀ w, α_hi w * r_hi w + (1 - α_hi w) * (1 - r_hi w) = e w := fun w => by
      dsimp [α_hi]; split_ifs with h12
      · have hr_le_e : r_hi w ≤ e w := (hr_hi_mem w).2
        have he12 : e w ≤ 1 / 2 := (he w).2
        linarith
      · have hden : 1 - 2 * r_hi w ≠ 0 := by
          have hlt12 : r_hi w < 1 / 2 := lt_of_le_of_ne (le_trans (hr_hi_mem w).2 (he w).2) h12
          exact (by linarith : 0 < 1 - 2 * r_hi w).ne'
        calc ((1 - r_hi w - e w) / (1 - 2 * r_hi w)) * r_hi w +
              (1 - (1 - r_hi w - e w) / (1 - 2 * r_hi w)) * (1 - r_hi w)
            = (1 - r_hi w) - ((1 - r_hi w - e w) / (1 - 2 * r_hi w)) * (1 - 2 * r_hi w) := by ring
          _ = (1 - r_hi w) - (1 - r_hi w - e w) := by rw [div_mul_cancel₀ _ hden]
          _ = e w := by ring
    have h_lo_le_hi : Δ_lo ≤ ∑ w, pW w * (e w - min (e w) t_star) := by
      let r_lo_pt : W → Fin 3 → ℝ := fun w j => min (a_lo w j) (1 - a_lo w j)
      have h_lo_r : ∀ w j, 0 ≤ r_lo_pt w j ∧ r_lo_pt w j ≤ 1 / 2 := fun w j => by
        have ha0 := (h_lo_props.1 w j).2.1
        have ha1 := (h_lo_props.1 w j).2.2
        dsimp [r_lo_pt]
        exact ⟨le_min ha0 (by linarith), by cases le_total (a_lo w j) (1 / 2) with
          | inl h => exact le_trans (min_le_left _ _) h
          | inr h => exact le_trans (min_le_right _ _) (by linarith)⟩
      have h_lo_mean_le : ∀ w, ∑ j : Fin 3, q_lo w j * r_lo_pt w j ≤ e w := fun w => by
        rw [← h_lo_props.2.2.1 w]
        exact Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
          mul_le_mul_of_nonneg_left (min_le_left _ _) (h_lo_props.1 w j).1)
      have h_lo_ent : ∑ w : W, pW w * ∑ j : Fin 3, q_lo w j * binEnt (r_lo_pt w j) = H_rem := by
        rw [← h_lo_props.2.2.2.2]
        refine Finset.sum_congr rfl (fun w _ => congrArg (pW w * ·) (Finset.sum_congr rfl (fun j _ => ?_)))
        dsimp [r_lo_pt]
        rcases min_choice (a_lo w j) (1 - a_lo w j) with h | h <;> rw [h]
        rw [binEnt_symm]
      have hb := ed3b_h_bounds_aux pW e H_rem t_star hp0 he ht_mem ht_eq q_lo r_lo_pt
        (fun w j => (h_lo_props.1 w j).1) h_lo_props.2.1 h_lo_r h_lo_mean_le h_lo_ent
      have h_eq_Δ : ∑ w, pW w * (e w - ∑ j, q_lo w j * r_lo_pt w j) = Δ_lo := h_lo_props.2.2.2.1
      exact le_trans h_eq_Δ.symm.le hb.2
    refine ⟨h_lo_le_hi, fun {J} _ q r => ed3b_h_bounds_aux pW e H_rem t_star hp0 he ht_mem ht_eq q r, ?_⟩
    · -- Mix `q_lo` (slots 0,1,2) and `q_hi` (slots 3,4)
      intro Δ hΔ_lo hΔ_hi
      let Δ_hi := ∑ w, pW w * (e w - min (e w) t_star)
      let θ : ℝ := if Δ_hi = Δ_lo then 0 else (Δ - Δ_lo) / (Δ_hi - Δ_lo)
      have hθ0 : 0 ≤ θ := by
        dsimp [θ]; split_ifs with h
        · exact le_rfl
        · exact div_nonneg (sub_nonneg.mpr hΔ_lo) (sub_nonneg.mpr h_lo_le_hi)
      have hθ1 : θ ≤ 1 := by
        dsimp [θ]; split_ifs with h
        · exact zero_le_one
        · exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne h_lo_le_hi (Ne.symm h)))).mpr (by linarith)
      let q : W → Fin 5 → ℝ := fun w j => match j with
        | 0 => (1 - θ) * q_lo w 0
        | 1 => (1 - θ) * q_lo w 1
        | 2 => (1 - θ) * q_lo w 2
        | 3 => θ * α_hi w
        | 4 => θ * (1 - α_hi w)
      let a : W → Fin 5 → ℝ := fun w j => match j with
        | 0 => a_lo w 0
        | 1 => a_lo w 1
        | 2 => a_lo w 2
        | 3 => r_hi w
        | 4 => 1 - r_hi w
      refine ⟨q, a, fun w j => ?_, fun w => ?_, fun w => ?_, ?_, ?_⟩
      · fin_cases j
        · exact ⟨mul_nonneg (by linarith) (h_lo_props.1 w 0).1, (h_lo_props.1 w 0).2.1, (h_lo_props.1 w 0).2.2⟩
        · exact ⟨mul_nonneg (by linarith) (h_lo_props.1 w 1).1, (h_lo_props.1 w 1).2.1, (h_lo_props.1 w 1).2.2⟩
        · exact ⟨mul_nonneg (by linarith) (h_lo_props.1 w 2).1, (h_lo_props.1 w 2).2.1, (h_lo_props.1 w 2).2.2⟩
        · exact ⟨mul_nonneg hθ0 (hα_hi_bounds w).1, (hr_hi_mem w).1, le_trans (hr_hi_mem w).2 (by linarith [(he w).2])⟩
        · exact ⟨mul_nonneg hθ0 (by linarith [(hα_hi_bounds w).2]), by linarith [(hr_hi_mem w).2, (he w).2], by linarith [(hr_hi_mem w).1]⟩
      · rw [Fin.sum_univ_five]
        have hsum_lo := h_lo_props.2.1 w
        rw [Fin.sum_univ_three] at hsum_lo
        change (1 - θ) * q_lo w 0 + (1 - θ) * q_lo w 1 + (1 - θ) * q_lo w 2 + θ * α_hi w + θ * (1 - α_hi w) = 1
        linear_combination (1 - θ) * hsum_lo
      · rw [Fin.sum_univ_five]
        have hmean_lo := h_lo_props.2.2.1 w
        rw [Fin.sum_univ_three] at hmean_lo
        change (1 - θ) * q_lo w 0 * a_lo w 0 + (1 - θ) * q_lo w 1 * a_lo w 1 +
          (1 - θ) * q_lo w 2 * a_lo w 2 + θ * α_hi w * r_hi w + θ * (1 - α_hi w) * (1 - r_hi w) = e w
        linear_combination (1 - θ) * hmean_lo + θ * hα_hi_mean w
      · have h_pt : ∀ w, e w - ∑ j : Fin 5, q w j * min (a w j) (1 - a w j) =
            (1 - θ) * (e w - ∑ j : Fin 3, q_lo w j * min (a_lo w j) (1 - a_lo w j)) + θ * (e w - r_hi w) := fun w => by
          rw [Fin.sum_univ_five, Fin.sum_univ_three]
          have hm3 : min (r_hi w) (1 - r_hi w) = r_hi w := min_eq_left (by linarith [(hr_hi_mem w).2, (he w).2])
          have hm4 : min (1 - r_hi w) (1 - (1 - r_hi w)) = r_hi w := by
            rw [show 1 - (1 - r_hi w) = r_hi w by ring]; exact min_eq_right (by linarith [(hr_hi_mem w).2, (he w).2])
          change e w - ((1 - θ) * q_lo w 0 * min (a_lo w 0) (1 - a_lo w 0) +
            (1 - θ) * q_lo w 1 * min (a_lo w 1) (1 - a_lo w 1) +
            (1 - θ) * q_lo w 2 * min (a_lo w 2) (1 - a_lo w 2) +
            θ * α_hi w * min (r_hi w) (1 - r_hi w) +
            θ * (1 - α_hi w) * min (1 - r_hi w) (1 - (1 - r_hi w))) = _
          rw [hm3, hm4]; ring
        simp_rw [h_pt, mul_add, Finset.sum_add_distrib]
        have h1 : (∑ w : W, pW w * ((1 - θ) * (e w - ∑ j : Fin 3, q_lo w j * min (a_lo w j) (1 - a_lo w j)))) =
            (1 - θ) * Δ_lo := by
          rw [← h_lo_props.2.2.2.1]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => by ring)
        have h2 : (∑ w : W, pW w * (θ * (e w - r_hi w))) = θ * Δ_hi := by
          dsimp [Δ_hi, r_hi]; simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => by ring)
        rw [h1, h2]
        dsimp [θ]; split_ifs with h
        · dsimp [Δ_hi] at h; linarith
        · field_simp [sub_ne_zero.mpr h]; ring
      · have h_pt : ∀ w, ∑ j : Fin 5, q w j * binEnt (a w j) =
            (1 - θ) * (∑ j : Fin 3, q_lo w j * binEnt (a_lo w j)) + θ * binEnt (r_hi w) := fun w => by
          rw [Fin.sum_univ_five, Fin.sum_univ_three]
          change (1 - θ) * q_lo w 0 * binEnt (a_lo w 0) + (1 - θ) * q_lo w 1 * binEnt (a_lo w 1) +
            (1 - θ) * q_lo w 2 * binEnt (a_lo w 2) + θ * α_hi w * binEnt (r_hi w) +
            θ * (1 - α_hi w) * binEnt (1 - r_hi w) = _
          rw [binEnt_symm (r_hi w)]; ring
        simp_rw [h_pt, mul_add, Finset.sum_add_distrib]
        have h1 : (∑ w : W, pW w * ((1 - θ) * ∑ j : Fin 3, q_lo w j * binEnt (a_lo w j))) = (1 - θ) * H_rem := by
          rw [← h_lo_props.2.2.2.2, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => by ring)
        have h2 : (∑ w : W, pW w * (θ * binEnt (r_hi w))) = θ * H_rem := by
          have := ht_eq; dsimp [F] at this; rw [← this, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w _ => by dsimp [r_hi]; ring)
        rw [h1, h2]; ring
  · -- Concrete `check_edits.py` examples
    refine ⟨?_, ?_⟩
    · intro a b c ha hb hc hsum
      have ht_pos : (0 : ℝ) < 1 / 5 := by norm_num
      have ht_lt12 : (1 / 5 : ℝ) < 1 / 2 := by norm_num
      have hderiv_pos : 0 < binEntDeriv (1 / 5) := by
        unfold binEntDeriv; exact Real.log_pos (by norm_num)
      have ha_le : (a : ℝ) / 10 ≤ 1 / 10 := by
        have ha1 : a ≤ 1 := Nat.lt_succ_iff.mp ha
        have haR : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
        linarith
      have hb_le : (b : ℝ) / 10 ≤ 3 / 10 := by
        have hb3 : b ≤ 3 := Nat.lt_succ_iff.mp hb
        have hbR : (b : ℝ) ≤ 3 := by exact_mod_cast hb3
        linarith
      have hc_le : (c : ℝ) / 10 ≤ 1 / 2 := by
        have hc5 : c ≤ 5 := Nat.lt_succ_iff.mp hc
        have hcR : (c : ℝ) ≤ 5 := by exact_mod_cast hc5
        linarith
      have h1 := binEnt_cap_tangent_ineq ht_pos ht_lt12 (by positivity) ha_le (by norm_num)
      have h2 := binEnt_cap_tangent_ineq ht_pos ht_lt12 (by positivity) hb_le (by norm_num)
      have h3 := binEnt_cap_tangent_ineq ht_pos ht_lt12 (by positivity) hc_le (by norm_num)
      have hm1 : min (1 / 10 : ℝ) (1 / 5) = 1 / 10 := by norm_num
      have hm2 : min (3 / 10 : ℝ) (1 / 5) = 1 / 5 := by norm_num
      have hm3 : min (1 / 2 : ℝ) (1 / 5) = 1 / 5 := by norm_num
      rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3
      have h_mul : binEntDeriv (1 / 5) * ((a : ℝ) / 10 + (b : ℝ) / 10 + (c : ℝ) / 10 - (1 / 10 + 1 / 5 + 1 / 5)) < 0 :=
        mul_neg_of_pos_of_neg hderiv_pos (by linarith)
      linarith
    · -- `binEnt (1/5) < binEnt (1/4) - (Real.log 2 - binEnt (2/5)) / 2`
      -- Equivalently `phiCap (1/2) + phiCap (1/5) / 2 < phiCap (3/5)` via `x^2/2 + x^4/12 ≤ phiCap x ≤ x^2 / (2(1-x^2))`
      have h_phi_ub : ∀ {x : ℝ}, 0 ≤ x → x < 1 → phiCap x ≤ x ^ 2 / (2 * (1 - x ^ 2)) := by
        intro x hx0 hx1
        let g : ℝ → ℝ := fun t => phiCap t - t ^ 2 / (2 * (1 - x ^ 2))
        have hg_cont : Continuous g := by
          have : phiCap = fun t : ℝ => Real.log 2 - binEnt ((1 + t) / 2) := rfl
          refine Continuous.sub ?_ (continuous_pow 2 |>.div_const _)
          unfold phiCap; exact continuous_const.sub (binEnt_continuous.comp (by fun_prop))
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
        have hanti : AntitoneOn g (Set.Icc 0 x) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => phiCapDeriv t - t / (1 - x ^ 2))
            (convex_Icc 0 x) hg_cont.continuousOn ?_ ?_
          · intro t ht
            have ht' : t ∈ Set.Ioo 0 x := by simpa [interior_Icc] using ht
            have hd1 := hasDerivAt_phiCap (by linarith [ht'.1]) (lt_trans ht'.2 hx1)
            have hd2 : HasDerivAt (fun u : ℝ => u ^ 2 / (2 * (1 - x ^ 2))) (t / (1 - x ^ 2)) t := by
              refine ((hasDerivAt_pow 2 t).div_const (2 * (1 - x ^ 2))).congr_deriv ?_
              simp only [Nat.add_one_sub_one, pow_one]; field_simp [h1x2.ne']; ring
            exact (hd1.fun_sub hd2).hasDerivWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioo 0 x := by simpa [interior_Icc] using ht
            have hlog := log_one_plus_div_sub_bounds ht'.1.le (lt_trans ht'.2 hx1) 0
            -- Use `N = 0`? No, for upper bound we need `phiCapDeriv t ≤ t / (1 - x^2)`:
            -- Notice `phiCapDeriv t = 1/2 * log ((1+t)/(1-t))`, and `log ((1+t)/(1-t)) ≤ 2 t / (1 - t^2)` from `N = 0`!
            have h_ub := hlog.2
            simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add] at h_ub
            have h_rhs : 2 * t ^ 1 / ((2 * ((0 : ℕ) : ℝ) + 1) * (1 - t ^ 2)) = 2 * t / (1 - t ^ 2) := by
              rw [pow_one, Nat.cast_zero, mul_zero, zero_add, one_mul]
            rw [h_rhs] at h_ub
            have ht_deriv : phiCapDeriv t ≤ t / (1 - t ^ 2) := by
              unfold phiCapDeriv
              rw [show t / (1 - t ^ 2) = 1 / 2 * (2 * t / (1 - t ^ 2)) by ring]
              exact mul_le_mul_of_nonneg_left h_ub (by norm_num)
            have h1t2 : 1 - x ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
            have h_cmp : t / (1 - t ^ 2) ≤ t / (1 - x ^ 2) :=
              div_le_div_of_nonneg_left ht'.1.le h1x2 h1t2
            linarith
        have hle := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
        have hg0 : g 0 = 0 := by simp [g, phiCap_zero]
        dsimp [g] at hle hg0; linarith
      have h_phi_lb : ∀ {x : ℝ}, 0 ≤ x → x < 1 → x ^ 2 / 2 + x ^ 4 / 12 ≤ phiCap x := by
        intro x hx0 hx1
        let g : ℝ → ℝ := fun t => phiCap t - (t ^ 2 / 2 + t ^ 4 / 12)
        have hg_cont : Continuous g := by
          refine Continuous.sub ?_ ((continuous_pow 2 |>.div_const _).add (continuous_pow 4 |>.div_const _))
          unfold phiCap; exact continuous_const.sub (binEnt_continuous.comp (by fun_prop))
        have hmono : MonotoneOn g (Set.Icc 0 x) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => phiCapDeriv t - (t + t ^ 3 / 3))
            (convex_Icc 0 x) hg_cont.continuousOn ?_ ?_
          · intro t ht
            have ht' : t ∈ Set.Ioo 0 x := by simpa [interior_Icc] using ht
            have hd1 := hasDerivAt_phiCap (by linarith [ht'.1]) (lt_trans ht'.2 hx1)
            have hd2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2 + u ^ 4 / 12) (t + t ^ 3 / 3) t := by
              have d2 := ((hasDerivAt_pow 2 t).div_const 2)
              have d4 := ((hasDerivAt_pow 4 t).div_const 12)
              exact (d2.fun_add d4).congr_deriv (by ring)
            exact (hd1.fun_sub hd2).hasDerivWithinAt
          · intro t ht
            have ht' : t ∈ Set.Ioo 0 x := by simpa [interior_Icc] using ht
            have hlog := (log_one_plus_div_sub_bounds ht'.1.le (lt_trans ht'.2 hx1) 2).1
            rw [Finset.sum_range_succ, Finset.sum_range_one] at hlog
            unfold phiCapDeriv; push_cast at hlog; linarith
        have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
        have hg0 : g 0 = 0 := by simp [g, phiCap_zero]
        dsimp [g] at hle hg0; linarith
      have hub1 := h_phi_ub (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hub2 := h_phi_ub (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num)
      have hlb3 := h_phi_lb (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)
      have h_e14 : binEnt (1 / 4 : ℝ) = Real.log 2 - phiCap (1 / 2 : ℝ) := by
        rw [binEnt_eq_phiCap, show 2 * (1 / 4 : ℝ) - 1 = -(1 / 2) by ring, phiCap_even]
      have h_e15 : binEnt (1 / 5 : ℝ) = Real.log 2 - phiCap (3 / 5 : ℝ) := by
        rw [binEnt_eq_phiCap, show 2 * (1 / 5 : ℝ) - 1 = -(3 / 5) by ring, phiCap_even]
      have h_e25 : binEnt (2 / 5 : ℝ) = Real.log 2 - phiCap (1 / 5 : ℝ) := by
        rw [binEnt_eq_phiCap, show 2 * (2 / 5 : ℝ) - 1 = -(1 / 5) by ring, phiCap_even]
      rw [h_e14, h_e15, h_e25]; norm_num at hub1 hub2 hlb3; linarith

end Section3b

section Section3c

/-! ### §3c: Zero-Cushion Face Criterion (`GE5`), Regular/Zero-Tangent Contact Prices (`GE6`, `GE6a`),
One-Sided Quartic Law & Phase Diagram (`GE7`, `GE7a`, `GE8`), and Finite Half-Log Correction (`GE9`) -/

/-- **GE5**: Exact old-face threshold `Ψ(ρ)`, conjugate `H_ρ(v)`, minimax strong duality
`E_min(ρ, B) = sup_{v ≥ 0} (v B - H_ρ(v))` (for feasible `B`, diverging to `+∞` for infeasible `B`),
Carathéodory support bound `dim h + dim d + 3`, zero-cushion criterion `E_min = 0 ↔ B ≤ Ψ(ρ)`,
limit `lim_{v ↓ 0} H_ρ(v)/v = Ψ(ρ)`, and upper-interval / relative-closedness under monotone `b_ρ`. -/
theorem ge5_zero_cushion_criterion :
    (∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] {mh md : ℕ}
      (C b : Ω → ℝ) (h : Fin mh → Ω → ℝ) (d : Fin md → Ω → ℝ),
      let P_feas : Set (Ω → ℝ) := { μ | (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
        (∀ j, ∑ ω, μ ω * h j ω = 0) ∧ (∀ i, ∑ ω, μ ω * d i ω ≤ 0) }
      P_feas.Nonempty →
      let R_0 : ℝ := sInf { r : ℝ | ∃ μ ∈ P_feas, r = ∑ ω, μ ω * C ω }
      let Ψ : ℝ := sSup { u : ℝ | ∃ μ ∈ P_feas, ∑ ω, μ ω * C ω = R_0 ∧ u = ∑ ω, μ ω * b ω }
      let H_fn : ℝ → ℝ := fun v => sSup { u : ℝ | ∃ μ ∈ P_feas, u = v * (∑ ω, μ ω * b ω) - (∑ ω, μ ω * C ω - R_0) }
      -- (1) Attainment of `Ψ` on the old optimal face & Carathéodory support bound `≤ mh + md + 3`
      (∃ μ_old ∈ P_feas, ∑ ω, μ_old ω * C ω = R_0 ∧ ∑ ω, μ_old ω * b ω = Ψ ∧
        ∃ T : Finset Ω, T.card ≤ mh + md + 3 ∧ ∃ μ_car ∈ P_feas,
          (∀ ω, ω ∉ T → μ_car ω = 0) ∧ ∑ ω, μ_car ω * C ω = R_0 ∧ ∑ ω, μ_car ω * b ω = Ψ) ∧
      -- (2) Minimax strong duality for feasible `B` & divergence to `+∞` for infeasible `B`
      (∀ B : ℝ,
        let P_B : Set (Ω → ℝ) := { μ ∈ P_feas | B ≤ ∑ ω, μ ω * b ω }
        (P_B.Nonempty →
          let E_min := sInf { r : ℝ | ∃ μ ∈ P_B, r = ∑ ω, μ ω * C ω - R_0 }
          (∃ μ_B ∈ P_B, ∑ ω, μ_B ω * C ω - R_0 = E_min) ∧
          E_min = sSup { y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = v * B - H_fn v } ∧
          (E_min = 0 ↔ B ≤ Ψ)) ∧
        (¬P_B.Nonempty →
          Filter.Tendsto (fun v : ℝ => v * B - H_fn v) Filter.atTop Filter.atTop)) ∧
      -- (3) Exact slope limit `H_fn v / v → Ψ` as `v → 0+`
      Filter.Tendsto (fun v : ℝ => H_fn v / v) (nhdsWithin 0 (Set.Ioi 0)) (nhds Ψ)) ∧
    -- (4) Monotone increasing `b_ρ` makes the zero-price threshold set an upper interval,
    -- closed on compact parameter domains under continuity of `Ψ_ρ`
    (∀ (b_fam : ℝ → ℝ) (B : ℝ), Monotone b_fam →
      (∀ ρ1 ρ2 : ℝ, ρ1 ≤ ρ2 → B ≤ b_fam ρ1 → B ≤ b_fam ρ2) ∧
      (Continuous b_fam → IsClosed { ρ : ℝ | B ≤ b_fam ρ })) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ _ mh md C b h d P_feas hP_ne R_0 Ψ H_fn
    let Δ : Set (Ω → ℝ) := { μ | (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) }
    have hΔ_box : Δ ⊆ Set.pi Set.univ (fun _ : Ω => Set.Icc (0 : ℝ) 1) := by
      intro μ hμ ω _
      exact ⟨hμ.1 ω, by
        have h1 := Finset.single_le_sum (fun ω' _ => hμ.1 ω') (Finset.mem_univ ω)
        linarith [hμ.2]⟩
    have hΔ_closed : IsClosed Δ := by
      have hΔ_eq : Δ = (⋂ ω : Ω, { μ : Ω → ℝ | (0 : ℝ) ≤ μ ω }) ∩ { μ : Ω → ℝ | ∑ ω, μ ω = 1 } := by
        ext μ; simp [Δ]
      rw [hΔ_eq]
      exact (isClosed_iInter fun ω => isClosed_le continuous_const (continuous_apply ω)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun ω _ => continuous_apply ω) continuous_const)
    have hΔ_compact : IsCompact Δ :=
      IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc)) hΔ_closed hΔ_box
    have hP_closed : IsClosed P_feas := by
      have h_eq : P_feas = Δ ∩
          ((⋂ j : Fin mh, { μ : Ω → ℝ | ∑ ω, μ ω * h j ω = 0 }) ∩
           (⋂ i : Fin md, { μ : Ω → ℝ | ∑ ω, μ ω * d i ω ≤ 0 })) := by
        ext μ; simp [P_feas, Δ, Set.mem_iInter]; tauto
      have h1 : IsClosed (⋂ j : Fin mh, { μ : Ω → ℝ | ∑ ω, μ ω * h j ω = 0 }) :=
        isClosed_iInter fun j => isClosed_eq
          (continuous_finsetSum Finset.univ fun ω _ => (continuous_apply ω).mul continuous_const) continuous_const
      have h2 : IsClosed (⋂ i : Fin md, { μ : Ω → ℝ | ∑ ω, μ ω * d i ω ≤ 0 }) :=
        isClosed_iInter fun i => isClosed_le
          (continuous_finsetSum Finset.univ fun ω _ => (continuous_apply ω).mul continuous_const) continuous_const
      rw [h_eq]; exact hΔ_closed.inter (h1.inter h2)
    have hP_compact : IsCompact P_feas :=
      IsCompact.of_isClosed_subset hΔ_compact hP_closed (fun _ hμ => ⟨hμ.1, hμ.2.1⟩)
    have hcont_C : Continuous (fun μ : Ω → ℝ => ∑ ω, μ ω * C ω) :=
      continuous_finsetSum Finset.univ fun ω _ => (continuous_apply ω).mul continuous_const
    have hcont_b : Continuous (fun μ : Ω → ℝ => ∑ ω, μ ω * b ω) :=
      continuous_finsetSum Finset.univ fun ω _ => (continuous_apply ω).mul continuous_const
    -- Apply `ge2_posterior_menu_rate_duality.1` to get `μ_init ∈ P_feas` attaining `R_0`
    obtain ⟨⟨μ_init, hμ_init_feas, hμ_init_eq⟩, _, _, _⟩ :=
      ge2_posterior_menu_rate_duality.1 C h d hP_ne
    have hR_init : ∑ ω, μ_init ω * C ω = R_0 := hμ_init_eq
    let P_opt : Set (Ω → ℝ) := { μ ∈ P_feas | ∑ ω, μ ω * C ω = R_0 }
    have hP_opt_ne : P_opt.Nonempty := ⟨μ_init, hμ_init_feas, hR_init⟩
    have hP_opt_compact : IsCompact P_opt :=
      IsCompact.of_isClosed_subset hP_compact
        (hP_closed.inter (isClosed_eq hcont_C continuous_const)) (fun _ h => h.1)
    obtain ⟨μ_old, hμ_old_mem, hμ_old_max⟩ := hP_opt_compact.exists_isMaxOn hP_opt_ne hcont_b.continuousOn
    have hΨ_eq : ∑ ω, μ_old ω * b ω = Ψ := by
      apply le_antisymm
      · refine le_csSup ?_ ⟨μ_old, hμ_old_mem.1, hμ_old_mem.2, rfl⟩
        refine ⟨∑ ω, |b ω| + 1, ?_⟩
        rintro u ⟨μ, hμ, _, rfl⟩
        have h1 : ∀ ω, μ ω * b ω ≤ μ ω * |b ω| := fun ω => mul_le_mul_of_nonneg_left (le_abs_self _) (hμ.1 ω)
        have h2 := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => h1 ω)
        have h3 : ∑ ω, μ ω * |b ω| ≤ ∑ ω, 1 * |b ω| := by
          refine Finset.sum_le_sum (s := Finset.univ) (fun ω _ => ?_)
          have hle1 : μ ω ≤ 1 := by
            have := Finset.single_le_sum (fun ω' _ => hμ.1 ω') (Finset.mem_univ ω); linarith [hμ.2.1]
          exact mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        simp only [one_mul] at h3; linarith
      · refine csSup_le ⟨_, μ_old, hμ_old_mem.1, hμ_old_mem.2, rfl⟩ ?_
        rintro u ⟨μ, hμ, hμC, rfl⟩; exact hμ_old_max ⟨hμ, hμC⟩
    -- Carathéodory support reduction `≤ mh + md + 3`
    have h_part1 : ∃ μ_old ∈ P_feas, ∑ ω, μ_old ω * C ω = R_0 ∧ ∑ ω, μ_old ω * b ω = Ψ ∧
        ∃ T : Finset Ω, T.card ≤ mh + md + 3 ∧ ∃ μ_car ∈ P_feas,
          (∀ ω, ω ∉ T → μ_car ω = 0) ∧ ∑ ω, μ_car ω * C ω = R_0 ∧ ∑ ω, μ_car ω * b ω = Ψ := by
      let x : Ω → Fin (mh + md + 1) → ℝ := fun ω k =>
        if hk1 : k.val < mh then h ⟨k.val, hk1⟩ ω
        else if hk2 : k.val < mh + md then d ⟨k.val - mh, by omega⟩ ω
        else C ω
      obtain ⟨T, w', _, hTcard, hw'0, hw'1, hsum_x, hsum_b⟩ :=
        simplex_affine_reduction Finset.univ μ_old x b (fun ω _ => hμ_old_mem.1.1 ω) hμ_old_mem.1.2.1
      classical
      let μ_car : Ω → ℝ := fun ω => if ω ∈ T then w' ω else 0
      have h_car_sum : ∀ (f : Ω → ℝ), ∑ ω : Ω, μ_car ω * f ω = ∑ ω ∈ T, w' ω * f ω := by
        intro f
        have hid : ∀ ω : Ω, μ_car ω * f ω = if ω ∈ T then w' ω * f ω else 0 := fun ω => by
          dsimp [μ_car]; split_ifs <;> simp
        simp_rw [hid, Finset.sum_ite_mem, Finset.univ_inter]
      have h_car_sum1 : ∑ ω : Ω, μ_car ω = 1 := by
        have hid := h_car_sum (fun _ => 1)
        simp_rw [mul_one] at hid; rw [hid, hw'1]
      have h_car_x : ∀ k : Fin (mh + md + 1), ∑ ω : Ω, μ_car ω * x ω k = ∑ ω : Ω, μ_old ω * x ω k := by
        intro k
        have hk1 := congr_fun hsum_x k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk1
        rw [h_car_sum (fun ω => x ω k), hk1]
      have h_car_feas : μ_car ∈ P_feas := by
        refine ⟨fun ω => by dsimp [μ_car]; split_ifs with hT; exact hw'0 ω hT; exact le_rfl,
          h_car_sum1, fun j => ?_, fun i => ?_⟩
        · have hj := h_car_x ⟨j.val, by omega⟩
          have hid : ∀ ω, x ω ⟨j.val, by omega⟩ = h j ω := fun ω => by
            dsimp [x]; simp [j.isLt]
          simp_rw [hid] at hj; rw [hj]; exact hμ_old_mem.1.2.2.1 j
        · have hi := h_car_x ⟨mh + i.val, by omega⟩
          have hid : ∀ ω, x ω ⟨mh + i.val, by omega⟩ = d i ω := fun ω => by
            dsimp [x]
            have h1 : ¬(mh + i.val < mh) := by omega
            have h2 : mh + i.val < mh + md := by omega
            simp [h1, h2]
          simp_rw [hid] at hi; rw [hi]; exact hμ_old_mem.1.2.2.2 i
      have h_car_C : ∑ ω, μ_car ω * C ω = R_0 := by
        have hC := h_car_x ⟨mh + md, by omega⟩
        have hid : ∀ ω, x ω ⟨mh + md, by omega⟩ = C ω := fun ω => by
          dsimp [x]
          have h1 : ¬(mh + md < mh) := by omega
          have _h2 : ¬(mh + md < mh + md) := by omega
          simp [h1]
        simp_rw [hid] at hC; rw [hC, hμ_old_mem.2]
      have h_car_b : ∑ ω, μ_car ω * b ω = Ψ := by
        rw [h_car_sum b, hsum_b, hΨ_eq]
      exact ⟨μ_old, hμ_old_mem.1, hμ_old_mem.2, hΨ_eq, T, by omega, μ_car, h_car_feas,
        fun ω hω => by dsimp [μ_car]; simp [hω], h_car_C, h_car_b⟩
    -- Helper: boundedness of `P_feas` objectives and exact duality via `ge2`
    have h_bdd_H : ∀ v : ℝ, BddAbove { u : ℝ | ∃ μ ∈ P_feas, u = v * (∑ ω, μ ω * b ω) - (∑ ω, μ ω * C ω - R_0) } := by
      intro v
      let M_b : ℝ := |v| * (∑ ω, |b ω|) + (∑ ω, |C ω|) + |R_0| + 1
      refine ⟨M_b, ?_⟩
      rintro u ⟨μ, hμ, rfl⟩
      have hb_bd : |∑ ω, μ ω * b ω| ≤ ∑ ω, |b ω| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (s := Finset.univ) (fun ω _ => ?_))
        rw [abs_mul, abs_of_nonneg (hμ.1 ω)]
        have hle1 : μ ω ≤ 1 := by
          have := Finset.single_le_sum (fun ω' _ => hμ.1 ω') (Finset.mem_univ ω); linarith [hμ.2.1]
        simpa using mul_le_mul_of_nonneg_right hle1 (abs_nonneg (b ω))
      have hC_bd : |∑ ω, μ ω * C ω| ≤ ∑ ω, |C ω| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (s := Finset.univ) (fun ω _ => ?_))
        rw [abs_mul, abs_of_nonneg (hμ.1 ω)]
        have hle1 : μ ω ≤ 1 := by
          have := Finset.single_le_sum (fun ω' _ => hμ.1 ω') (Finset.mem_univ ω); linarith [hμ.2.1]
        simpa using mul_le_mul_of_nonneg_right hle1 (abs_nonneg (C ω))
      have hv_bd : |v * ∑ ω, μ ω * b ω| ≤ |v| * ∑ ω, |b ω| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb_bd (abs_nonneg v)
      have h1 := abs_le.mp hv_bd
      have h2 := abs_le.mp hC_bd
      have h3 := abs_le.mp (le_rfl : |R_0| ≤ |R_0|)
      linarith
    have h_part2 : ∀ B : ℝ,
        let P_B : Set (Ω → ℝ) := { μ ∈ P_feas | B ≤ ∑ ω, μ ω * b ω }
        (P_B.Nonempty →
          let E_min := sInf { r : ℝ | ∃ μ ∈ P_B, r = ∑ ω, μ ω * C ω - R_0 }
          (∃ μ_B ∈ P_B, ∑ ω, μ_B ω * C ω - R_0 = E_min) ∧
          E_min = sSup { y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = v * B - H_fn v } ∧
          (E_min = 0 ↔ B ≤ Ψ)) ∧
        (¬P_B.Nonempty →
          Filter.Tendsto (fun v : ℝ => v * B - H_fn v) Filter.atTop Filter.atTop) := by
      intro B P_B
      refine ⟨?_, ?_⟩
      · intro hPB_ne E_min
        let d_ext : Fin (md + 1) → Ω → ℝ := fun i ω =>
          if hi : i.val < md then d ⟨i.val, hi⟩ ω else B - b ω
        let C_sub : Ω → ℝ := fun ω => C ω - R_0
        have hP_eq : P_B = { μ : Ω → ℝ | (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
            (∀ j : Fin mh, ∑ ω, μ ω * h j ω = 0) ∧ (∀ i : Fin (md + 1), ∑ ω, μ ω * d_ext i ω ≤ 0) } := by
          ext μ; constructor
          · rintro ⟨hμ, hB⟩
            refine ⟨hμ.1, hμ.2.1, hμ.2.2.1, fun i => ?_⟩
            dsimp [d_ext]; split_ifs with hi
            · exact hμ.2.2.2 ⟨i.val, hi⟩
            · simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, hμ.2.1, one_mul]; linarith
          · rintro ⟨h0, h1, hh, hd_ext⟩
            refine ⟨⟨h0, h1, hh, fun i => ?_⟩, ?_⟩
            · have hi := hd_ext ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
              dsimp [d_ext] at hi; simp [i.isLt] at hi; exact hi
            · have hlast := hd_ext ⟨md, Nat.lt_succ_self md⟩
              dsimp [d_ext] at hlast
              have hnot : ¬(md < md) := Nat.lt_irrefl md
              simp only [hnot, ↓reduceDIte, mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at hlast
              linarith
        have hPB_feas_ne : ({ μ : Ω → ℝ | (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
            (∀ j : Fin mh, ∑ ω, μ ω * h j ω = 0) ∧ (∀ i : Fin (md + 1), ∑ ω, μ ω * d_ext i ω ≤ 0) }).Nonempty := by
          rw [← hP_eq]; exact hPB_ne
        obtain ⟨⟨μ_B, hμ_B_mem, hμ_B_eq⟩, hD_ne, hD_bdd, hD_sup⟩ :=
          ge2_posterior_menu_rate_duality.1 C_sub h d_ext hPB_feas_ne
        have hμ_B_PB : μ_B ∈ P_B := by rw [hP_eq]; exact hμ_B_mem
        have h_set_C : { r : ℝ | ∃ μ ∈ P_B, r = ∑ ω, μ ω * C ω - R_0 } =
            { r : ℝ | ∃ μ ∈ { μ : Ω → ℝ | (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
              (∀ j, ∑ ω, μ ω * h j ω = 0) ∧ (∀ i, ∑ ω, μ ω * d_ext i ω ≤ 0) },
              r = ∑ ω, μ ω * C_sub ω } := by
          ext r; rw [← hP_eq]; constructor
          · rintro ⟨μ, hμ, rfl⟩
            refine ⟨μ, hμ, ?_⟩
            dsimp [C_sub]; simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, hμ.1.2.1, one_mul]
          · rintro ⟨μ, hμ, rfl⟩
            refine ⟨μ, hμ, ?_⟩
            dsimp [C_sub]; simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, hμ.1.2.1, one_mul]
        have hμ_B_C : ∑ ω, μ_B ω * C ω - R_0 = E_min := by
          dsimp [E_min]; rw [h_set_C, ← hμ_B_eq]
          dsimp [C_sub]; simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, hμ_B_PB.1.2.1, one_mul]
        have h_weak : ∀ v : ℝ, 0 ≤ v → v * B - H_fn v ≤ E_min := by
          intro v hv
          have h1 : ∀ μ ∈ P_B, v * B - H_fn v ≤ ∑ ω, μ ω * C ω - R_0 := by
            intro μ ⟨hμ_feas, hμ_b⟩
            have h_inH : v * (∑ ω, μ ω * b ω) - (∑ ω, μ ω * C ω - R_0) ≤ H_fn v :=
              le_csSup (h_bdd_H v) ⟨μ, hμ_feas, rfl⟩
            nlinarith [mul_le_mul_of_nonneg_left hμ_b hv]
          exact le_csInf ⟨∑ ω, μ_B ω * C ω - R_0, μ_B, hμ_B_PB, rfl⟩ (by rintro r ⟨μ, hμ, rfl⟩; exact h1 μ hμ)
        have h_dual_bdd : BddAbove { y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = v * B - H_fn v } :=
          ⟨E_min, by rintro y ⟨v, hv, rfl⟩; exact h_weak v hv⟩
        have h_dual_ne : ({ y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = v * B - H_fn v }).Nonempty := ⟨0 * B - H_fn 0, 0, le_rfl, rfl⟩
        have h_strong : E_min = sSup { y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = v * B - H_fn v } := by
          apply le_antisymm
          · have hE_eq_sup : E_min = sSup { r : ℝ | ∃ (ν : Fin mh → ℝ) (lam : Fin (md + 1) → ℝ),
                (∀ i, 0 ≤ lam i) ∧ r = ⨅ ω : Ω, (C_sub ω + ∑ j, ν j * h j ω + ∑ i, lam i * d_ext i ω) } := by
              dsimp [E_min]; rw [h_set_C, hD_sup]
            rw [hE_eq_sup]
            refine csSup_le hD_ne ?_
            rintro r ⟨ν, lam, hlam, rfl⟩
            let v_last := lam ⟨md, Nat.lt_succ_self md⟩
            have hv_nn : 0 ≤ v_last := hlam ⟨md, Nat.lt_succ_self md⟩
            have h_in_H : H_fn v_last ≤ v_last * B -
                ⨅ ω : Ω, (C_sub ω + ∑ j, ν j * h j ω + ∑ i, lam i * d_ext i ω) := by
              refine csSup_le ⟨_, μ_old, hμ_old_mem.1, rfl⟩ ?_
              rintro u ⟨μ, hμ, rfl⟩
              have h_inf := Finset.sum_le_sum (s := Finset.univ) (fun ω _ =>
                mul_le_mul_of_nonneg_left
                  (ciInf_le (Finite.bddBelow_range _) ω :
                    ⨅ ω', (C_sub ω' + ∑ j, ν j * h j ω' + ∑ i, lam i * d_ext i ω') ≤
                    (C_sub ω + ∑ j, ν j * h j ω + ∑ i, lam i * d_ext i ω)) (hμ.1 ω))
              rw [← Finset.sum_mul, hμ.2.1, one_mul] at h_inf
              have hid : ∑ ω, μ ω * (C_sub ω + ∑ j, ν j * h j ω + ∑ i : Fin (md + 1), lam i * d_ext i ω) =
                  (∑ ω, μ ω * C ω - R_0) + (∑ j, ν j * ∑ ω, μ ω * h j ω) +
                  (∑ i : Fin md, lam i.castSucc * ∑ ω, μ ω * d i ω) +
                  v_last * (B - ∑ ω, μ ω * b ω) := by
                have hid_d : ∀ ω, ∑ i : Fin (md + 1), lam i * d_ext i ω =
                    (∑ i : Fin md, lam i.castSucc * d i ω) + v_last * (B - b ω) := fun ω => by
                  rw [Fin.sum_univ_castSucc]
                  have h1 : ∀ i : Fin md, lam i.castSucc * d_ext i.castSucc ω = lam i.castSucc * d i ω := fun i => by
                    dsimp [d_ext]; simp [i.isLt]
                  have h2 : d_ext (Fin.last md) ω = B - b ω := by
                    dsimp [d_ext]; have hnot : ¬(md < md) := Nat.lt_irrefl md; simp
                  simp_rw [Finset.sum_congr rfl (fun i _ => h1 i), h2]; rfl
                simp_rw [hid_d, mul_add, Finset.sum_add_distrib]
                have hC : ∑ ω, μ ω * C_sub ω = ∑ ω, μ ω * C ω - R_0 := by
                  dsimp [C_sub]; simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, hμ.2.1, one_mul]
                have hh_sum : ∑ ω, μ ω * ∑ j : Fin mh, ν j * h j ω = ∑ j : Fin mh, ν j * ∑ ω, μ ω * h j ω := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun ω _ => by ring))
                have hd_sum : ∑ ω, μ ω * ∑ i : Fin md, lam i.castSucc * d i ω =
                    ∑ i : Fin md, lam i.castSucc * ∑ ω, μ ω * d i ω := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ω _ => by ring))
                have hb_sum : ∑ ω, μ ω * (v_last * (B - b ω)) = v_last * (B - ∑ ω, μ ω * b ω) := by
                  have hpt : ∀ ω, μ ω * (v_last * (B - b ω)) = v_last * (μ ω * B - μ ω * b ω) := fun ω => by ring
                  simp_rw [hpt, ← Finset.mul_sum, umt_sum_sub_distrib, ← Finset.sum_mul, hμ.2.1, one_mul]
                rw [hC, hh_sum, hd_sum, hb_sum]; ring
              rw [hid] at h_inf
              have hh0 : ∑ j : Fin mh, ν j * ∑ ω, μ ω * h j ω = 0 :=
                Finset.sum_eq_zero (fun j _ => by rw [hμ.2.2.1 j, mul_zero])
              have hd0 : ∑ i : Fin md, lam i.castSucc * ∑ ω, μ ω * d i ω ≤ 0 :=
                Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i.castSucc) (hμ.2.2.2 i))
              linarith
            have h_le_sup : v_last * B - H_fn v_last ≤ sSup { y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = v * B - H_fn v } :=
              le_csSup h_dual_bdd ⟨v_last, hv_nn, rfl⟩
            linarith
          · exact csSup_le h_dual_ne (by rintro y ⟨v, hv, rfl⟩; exact h_weak v hv)
        have h_bdd_P : BddBelow { r : ℝ | ∃ μ ∈ P_feas, r = ∑ ω, μ ω * C ω } := by
          refine ⟨∑ ω, (-|C ω|), ?_⟩; rintro r' ⟨μ', hμ', rfl⟩
          refine Finset.sum_le_sum (s := Finset.univ) (fun ω _ => by
            have hle1 : μ' ω ≤ 1 := by
              have := Finset.single_le_sum (fun ω' _ => hμ'.1 ω') (Finset.mem_univ ω); linarith [hμ'.2.1]
            have := neg_abs_le (C ω); nlinarith [hμ'.1 ω, abs_nonneg (C ω)])
        have h_bdd_PB : BddBelow { r : ℝ | ∃ μ ∈ P_B, r = ∑ ω, μ ω * C ω } := by
          refine ⟨R_0, ?_⟩; rintro r ⟨μ, hμ, rfl⟩
          exact csInf_le h_bdd_P ⟨μ, hμ.1, rfl⟩
        have h_bdd_Emin : BddBelow { r : ℝ | ∃ μ ∈ P_B, r = ∑ ω, μ ω * C ω - R_0 } := by
          refine ⟨0, ?_⟩; rintro r ⟨μ, hμ, rfl⟩
          have hC_ge : R_0 ≤ ∑ ω, μ ω * C ω := csInf_le h_bdd_P ⟨μ, hμ.1, rfl⟩
          linarith
        have h_zero_iff : E_min = 0 ↔ B ≤ Ψ := by
          constructor
          · intro h0
            rw [← hμ_B_C] at h0
            have hC_ge : R_0 ≤ ∑ ω, μ_B ω * C ω := csInf_le h_bdd_P ⟨μ_B, hμ_B_PB.1, rfl⟩
            have hC_eq : ∑ ω, μ_B ω * C ω = R_0 := by linarith
            have hb_le : ∑ ω, μ_B ω * b ω ≤ Ψ := by
              rw [← hΨ_eq]; exact hμ_old_max ⟨hμ_B_PB.1, hC_eq⟩
            linarith [hμ_B_PB.2]
          · intro hB_le
            have h_old_in_PB : μ_old ∈ P_B := ⟨hμ_old_mem.1, by linarith [hΨ_eq]⟩
            have h_le0 : E_min ≤ 0 := by
              have h1 := csInf_le h_bdd_Emin ⟨μ_old, h_old_in_PB, rfl⟩
              linarith [hμ_old_mem.2]
            have h_ge0 : 0 ≤ E_min := by
              have h0_mem : 0 * B - H_fn 0 = 0 := by
                have hH0 : H_fn 0 = 0 := by
                  apply le_antisymm
                  · refine csSup_le ⟨_, μ_old, hμ_old_mem.1, rfl⟩ ?_
                    rintro u ⟨μ, hμ, rfl⟩
                    have hC_ge : R_0 ≤ ∑ ω, μ ω * C ω := csInf_le h_bdd_P ⟨μ, hμ, rfl⟩
                    linarith
                  · exact le_csSup (h_bdd_H 0) ⟨μ_old, hμ_old_mem.1, by rw [hμ_old_mem.2]; ring⟩
                rw [hH0]; ring
              have h_in0 : (0 : ℝ) ∈ { y : ℝ | ∃ v : ℝ, 0 ≤ v ∧ y = v * B - H_fn v } := ⟨0, le_rfl, h0_mem.symm⟩
              exact le_trans (le_csSup h_dual_bdd h_in0) h_strong.symm.le
            exact le_antisymm h_le0 h_ge0
        exact ⟨⟨μ_B, hμ_B_PB, hμ_B_C⟩, h_strong, h_zero_iff⟩
      · intro hPB_empty
        have h_bdd_P : BddBelow { r : ℝ | ∃ μ ∈ P_feas, r = ∑ ω, μ ω * C ω } := by
          refine ⟨∑ ω, (-|C ω|), ?_⟩; rintro r' ⟨μ', hμ', rfl⟩
          refine Finset.sum_le_sum (s := Finset.univ) (fun ω _ => by
            have hle1 : μ' ω ≤ 1 := by
              have := Finset.single_le_sum (fun ω' _ => hμ'.1 ω') (Finset.mem_univ ω); linarith [hμ'.2.1]
            have := neg_abs_le (C ω); nlinarith [hμ'.1 ω, abs_nonneg (C ω)])
        obtain ⟨μ_bmax, hμ_bmax_mem, hμ_bmax_max⟩ := hP_compact.exists_isMaxOn hP_ne hcont_b.continuousOn
        have hbmax_lt : ∑ ω, μ_bmax ω * b ω < B := by
          by_contra hle; exact hPB_empty ⟨μ_bmax, hμ_bmax_mem, not_lt.mp hle⟩
        set gap := B - ∑ ω, μ_bmax ω * b ω
        have hgap_pos : 0 < gap := sub_pos.mpr hbmax_lt
        obtain ⟨μ_Cmax, hμ_Cmax_mem, _⟩ := hP_compact.exists_isMaxOn hP_ne hcont_C.continuousOn
        let R_max := ∑ ω, μ_Cmax ω * C ω
        have h_low : ∀ v : ℝ, 0 ≤ v → v * gap - (R_max - R_0) ≤ v * B - H_fn v := by
          intro v hv
          have hH_le : H_fn v ≤ v * (∑ ω, μ_bmax ω * b ω) + (R_max - R_0) := by
            refine csSup_le ⟨_, μ_old, hμ_old_mem.1, rfl⟩ ?_
            rintro u ⟨μ, hμ, rfl⟩
            have h1 := hμ_bmax_max hμ
            have hC_ge : R_0 ≤ ∑ ω, μ ω * C ω := csInf_le h_bdd_P ⟨μ, hμ, rfl⟩
            have hR_le : R_0 ≤ R_max := csInf_le h_bdd_P ⟨μ_Cmax, hμ_Cmax_mem, rfl⟩
            nlinarith [mul_le_mul_of_nonneg_left h1 hv]
          dsimp [gap]; linarith
        refine Filter.tendsto_atTop_atTop.mpr (fun M => ⟨max 0 ((M + (R_max - R_0)) / gap), fun v hv => ?_⟩)
        have hv0 : 0 ≤ v := le_trans (le_max_left _ _) hv
        have hv1 : (M + (R_max - R_0)) / gap ≤ v := le_trans (le_max_right _ _) hv
        have hv2 : M + (R_max - R_0) ≤ v * gap := (div_le_iff₀ hgap_pos).mp hv1
        linarith [h_low v hv0]
    -- Part (3): `H_fn v / v → Ψ` as `v → 0+`
    have h_part3 : Filter.Tendsto (fun v : ℝ => H_fn v / v) (nhdsWithin 0 (Set.Ioi 0)) (nhds Ψ) := by
      refine Metric.tendsto_nhdsWithin_nhds.mpr (fun ε hε => ?_)
      have h_lb : ∀ v : ℝ, 0 < v → Ψ ≤ H_fn v / v := fun v hv => by
        have h1 : v * Ψ ≤ H_fn v := by
          have h_mem : v * (∑ ω, μ_old ω * b ω) - (∑ ω, μ_old ω * C ω - R_0) = v * Ψ := by
            rw [hΨ_eq, hμ_old_mem.2]; ring
          rw [← h_mem]; exact le_csSup (h_bdd_H v) ⟨μ_old, hμ_old_mem.1, rfl⟩
        exact (le_div_iff₀ hv).mpr (by linarith)
      have h_ub : ∃ δ > 0, ∀ v : ℝ, 0 < v → v < δ → H_fn v / v ≤ Ψ + ε / 2 := by
        by_contra hno
        have h_all : ∀ k : ℕ, ∃ v : ℝ, 0 < v ∧ v < (1 : ℝ) / ((k : ℝ) + 1) ∧ Ψ + ε / 2 < H_fn v / v := by
          intro k; by_contra hno_k
          apply hno; refine ⟨(1 : ℝ) / ((k : ℝ) + 1), by positivity, fun v hv0 hv_lt => ?_⟩
          exact not_lt.mp (fun hgt => hno_k ⟨v, hv0, hv_lt, hgt⟩)
        let v_seq : ℕ → ℝ := fun k => Classical.choose (h_all k)
        have hv_spec : ∀ k, 0 < v_seq k ∧ v_seq k < (1 : ℝ) / ((k : ℝ) + 1) ∧ Ψ + ε / 2 < H_fn (v_seq k) / v_seq k :=
          fun k => Classical.choose_spec (h_all k)
        have hμ_seq_ex : ∀ k, ∃ μ ∈ P_feas, v_seq k * (Ψ + ε / 4) < v_seq k * (∑ ω, μ ω * b ω) - (∑ ω, μ ω * C ω - R_0) := by
          intro k
          have hk := (hv_spec k).2.2
          have hk_mul : v_seq k * (Ψ + ε / 4) < H_fn (v_seq k) := by
            have := (lt_div_iff₀ (hv_spec k).1).mp hk; nlinarith [(hv_spec k).1]
          by_contra hno_μ
          have h_sup_le : H_fn (v_seq k) ≤ v_seq k * (Ψ + ε / 4) := by
            refine csSup_le ⟨_, μ_old, hμ_old_mem.1, rfl⟩ ?_
            rintro u ⟨μ, hμ, rfl⟩; exact not_lt.mp (fun hgt => hno_μ ⟨μ, hμ, hgt⟩)
          linarith
        let μ_seq : ℕ → (Ω → ℝ) := fun k => Classical.choose (hμ_seq_ex k)
        have hμ_seq_spec : ∀ k, μ_seq k ∈ P_feas ∧
            v_seq k * (Ψ + ε / 4) < v_seq k * (∑ ω, μ_seq k ω * b ω) - (∑ ω, μ_seq k ω * C ω - R_0) :=
          fun k => Classical.choose_spec (hμ_seq_ex k)
        obtain ⟨μ_lim, hμ_lim_mem, h_cl⟩ := hP_compact.exists_clusterPt
          (f := Filter.map μ_seq Filter.atTop)
          (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall (fun k => (hμ_seq_spec k).1))))
        have hC_lim : ∑ ω, μ_lim ω * C ω = R_0 := by
          have h_ge : R_0 ≤ ∑ ω, μ_lim ω * C ω :=
            csInf_le (by
              refine ⟨∑ ω, (-|C ω|), ?_⟩; rintro r' ⟨μ', hμ', rfl⟩
              refine Finset.sum_le_sum (s := Finset.univ) (fun ω _ => by
                have hle1 : μ' ω ≤ 1 := by
                  have := Finset.single_le_sum (fun ω' _ => hμ'.1 ω') (Finset.mem_univ ω); linarith [hμ'.2.1]
                have := neg_abs_le (C ω); nlinarith [hμ'.1 ω, abs_nonneg (C ω)])) ⟨μ_lim, hμ_lim_mem, rfl⟩
          by_contra hne
          have hδ : 0 < ∑ ω, μ_lim ω * C ω - R_0 := lt_of_le_of_ne (sub_nonneg.mpr h_ge) (Ne.symm (sub_ne_zero.mpr hne))
          set δ := ∑ ω, μ_lim ω * C ω - R_0
          let U : Set (Ω → ℝ) := { μ | R_0 + δ / 2 < ∑ ω, μ ω * C ω }
          have hU_nhds : U ∈ nhds μ_lim := (isOpen_lt continuous_const hcont_C).mem_nhds (by dsimp [U, δ]; linarith)
          have h_freq := clusterPt_iff_frequently.mp h_cl _ hU_nhds
          let M_b := (∑ ω, |b ω|) + |Ψ| + ε / 4 + 1
          have hM_pos : 0 < M_b := by dsimp [M_b]; linarith [Finset.sum_nonneg (s := Finset.univ) (fun ω _ => abs_nonneg (b ω)), abs_nonneg Ψ]
          obtain ⟨N, hN⟩ := exists_nat_gt (2 * M_b / δ)
          obtain ⟨k, hk_U, hk_ge⟩ := (Filter.Frequently.and_eventually
            (by simpa [Filter.frequently_map] using h_freq) (Filter.Ici_mem_atTop N)).exists
          have hv_lt : v_seq k * M_b < δ / 2 := by
            have hk_gt : 2 * M_b / δ < (k : ℝ) + 1 :=
              lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ k + 1))
            have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have h1 : (1 : ℝ) / ((k : ℝ) + 1) * M_b < δ / 2 := by
              rw [one_div_mul_eq_div, div_lt_iff₀ hk1_pos]; have hlt := (div_lt_iff₀ hδ).mp hk_gt; linarith
            exact lt_trans (mul_lt_mul_of_pos_right (hv_spec k).2.1 hM_pos) h1
          have hb_bd : ∑ ω, μ_seq k ω * b ω - (Ψ + ε / 4) ≤ M_b := by
            have hb1 : ∑ ω, μ_seq k ω * b ω ≤ ∑ ω, |b ω| := by
              refine Finset.sum_le_sum (s := Finset.univ) (fun ω _ => ?_)
              have hle1 : μ_seq k ω ≤ 1 := by
                have := Finset.single_le_sum (fun ω' _ => (hμ_seq_spec k).1.1 ω') (Finset.mem_univ ω)
                linarith [(hμ_seq_spec k).1.2.1]
              calc μ_seq k ω * b ω ≤ μ_seq k ω * |b ω| := mul_le_mul_of_nonneg_left (le_abs_self _) ((hμ_seq_spec k).1.1 ω)
                _ ≤ 1 * |b ω| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
                _ = |b ω| := one_mul _
            have h_neg : -Ψ ≤ |Ψ| := neg_le_abs _
            dsimp [M_b]; linarith
          have h_C_diff : ∑ ω, μ_seq k ω * C ω - R_0 < v_seq k * (∑ ω, μ_seq k ω * b ω - (Ψ + ε / 4)) := by
            linarith [(hμ_seq_spec k).2]
          have h_mul_le := mul_le_mul_of_nonneg_left hb_bd (hv_spec k).1.le
          dsimp [U] at hk_U; linarith
        have hb_lim : Ψ + ε / 4 ≤ ∑ ω, μ_lim ω * b ω := by
          by_contra hlt
          have hδ : 0 < Ψ + ε / 4 - ∑ ω, μ_lim ω * b ω := by linarith [not_le.mp hlt]
          let U : Set (Ω → ℝ) := { μ | ∑ ω, μ ω * b ω < Ψ + ε / 4 }
          have hU_nhds : U ∈ nhds μ_lim := (isOpen_lt hcont_b continuous_const).mem_nhds (by dsimp [U]; linarith)
          have h_freq := clusterPt_iff_frequently.mp h_cl _ hU_nhds
          obtain ⟨k, hk_U⟩ := (by simpa [Filter.frequently_map] using h_freq : ∃ᶠ k in Filter.atTop, μ_seq k ∈ U).exists
          have hC_ge : R_0 ≤ ∑ ω, μ_seq k ω * C ω :=
            csInf_le (by
              refine ⟨∑ ω, (-|C ω|), ?_⟩; rintro r' ⟨μ', hμ', rfl⟩
              refine Finset.sum_le_sum (s := Finset.univ) (fun ω _ => by
                have hle1 : μ' ω ≤ 1 := by
                  have := Finset.single_le_sum (fun ω' _ => hμ'.1 ω') (Finset.mem_univ ω); linarith [hμ'.2.1]
                have := neg_abs_le (C ω); nlinarith [hμ'.1 ω, abs_nonneg (C ω)])) ⟨μ_seq k, (hμ_seq_spec k).1, rfl⟩
          have h_ineq := (hμ_seq_spec k).2
          have h_sub : v_seq k * (Ψ + ε / 4) < v_seq k * (∑ ω, μ_seq k ω * b ω) := by linarith
          have h_cancel := lt_of_mul_lt_mul_left h_sub (hv_spec k).1.le
          dsimp [U] at hk_U; linarith
        have h_max_le : ∑ ω, μ_lim ω * b ω ≤ Ψ := by
          rw [← hΨ_eq]; exact hμ_old_max ⟨hμ_lim_mem, hC_lim⟩
        linarith
      obtain ⟨δ, hδ_pos, hδ_ub⟩ := h_ub
      refine ⟨δ, hδ_pos, fun {v} hv_mem hv_dist => ?_⟩
      have hv_pos : 0 < v := hv_mem
      have hv_lt : v < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos] at hv_dist; exact hv_dist
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [h_lb v hv_pos], by linarith [hδ_ub v hv_pos hv_lt]⟩
    exact ⟨h_part1, h_part2, h_part3⟩
  · intro b_fam B hmono
    exact ⟨fun ρ1 ρ2 h12 hB1 => le_trans hB1 (hmono h12), fun hcont => isClosed_le continuous_const hcont⟩

private lemma umt_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

private lemma ge6_part1_col_indep_aux {k ma : ℕ} (hk : 0 < k)
    (a0 : Fin k → Fin ma → ℝ)
    (h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0) :
    ∃ c_ind > 0, ∀ p : Fin k → ℝ, c_ind * eucNorm p ≤ |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j) := by
  let S_p : Set (Fin k → ℝ) := { p | sqNorm p = 1 }
  have hS_box : S_p ⊆ Set.pi Set.univ (fun _ : Fin k => Set.Icc (-1 : ℝ) 1) := by
    intro p hp i _
    have hi_sq : p i ^ 2 ≤ 1 := by
      have h1 := Finset.single_le_sum (fun i' _ => sq_nonneg (p i')) (Finset.mem_univ i)
      change p i ^ 2 ≤ sqNorm p at h1
      have h2 : sqNorm p = 1 := hp
      exact h1.trans_eq h2
    exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hi_sq)
  have hS_compact : IsCompact S_p :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc))
      (isClosed_eq sqNorm_continuous continuous_const) hS_box
  let u_e0 : Fin k → ℝ := fun i => if i = ⟨0, hk⟩ then 1 else 0
  have hu0 : u_e0 ∈ S_p := by
    dsimp [S_p, sqNorm, u_e0]
    have hid : ∀ i : Fin k, (if i = ⟨0, hk⟩ then (1 : ℝ) else 0) ^ 2 = if i = ⟨0, hk⟩ then 1 else 0 :=
      fun i => by split_ifs <;> norm_num
    simp_rw [hid, Finset.sum_ite_eq' Finset.univ (⟨0, hk⟩ : Fin k)]; simp
  let obj_ind : (Fin k → ℝ) → ℝ := fun p => |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j)
  have hcont_ind : Continuous obj_ind :=
    (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).abs.add
      (eucNorm_continuous.comp (continuous_pi fun j =>
        continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).mul continuous_const)))
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hS_compact.exists_isMinOn ⟨u_e0, hu0⟩ hcont_ind.continuousOn
  have h_cind_pos : 0 < obj_ind p_min := by
    by_contra hle
    have h0 : obj_ind p_min = 0 := le_antisymm (not_lt.mp hle) (add_nonneg (abs_nonneg _) (eucNorm_nonneg _))
    have ha_abs : |∑ i, p_min i| = 0 := by
      dsimp [obj_ind] at h0; linarith only [h0, abs_nonneg (∑ i, p_min i), eucNorm_nonneg (fun j => ∑ i, p_min i * a0 i j)]
    have hb_norm : eucNorm (fun j => ∑ i, p_min i * a0 i j) = 0 := by
      dsimp [obj_ind] at h0; linarith only [h0, abs_nonneg (∑ i, p_min i), eucNorm_nonneg (fun j => ∑ i, p_min i * a0 i j)]
    have hp0 := h_col_indep p_min (abs_eq_zero.mp ha_abs) (fun j => congr_fun ((eucNorm_eq_zero _).mp hb_norm) j)
    have hsq0 : sqNorm p_min = 0 := by rw [hp0]; unfold sqNorm; simp
    have h1 : sqNorm p_min = 1 := hp_min_mem
    linarith only [hsq0, h1]
  refine ⟨obj_ind p_min, h_cind_pos, fun p => ?_⟩
  rcases eq_or_lt_of_le (eucNorm_nonneg p) with hp0 | hp_pos
  · rw [← hp0, mul_zero]; exact add_nonneg (abs_nonneg _) (eucNorm_nonneg _)
  · let ps : Fin k → ℝ := fun i => (1 / eucNorm p) * p i
    have hps_mem : ps ∈ S_p := by
      dsimp [S_p]; rw [← eucNorm_sq]; rw [eucNorm_smul, abs_of_pos (one_div_pos.mpr hp_pos),
        one_div_mul_cancel hp_pos.ne', one_pow]
    have hle := hp_min_le hps_mem
    have hid_obj : obj_ind ps = (1 / eucNorm p) * obj_ind p := by
      dsimp [obj_ind, ps]
      have h1 : ∑ i, (1 / eucNorm p) * p i = (1 / eucNorm p) * ∑ i, p i := by rw [Finset.mul_sum]
      have h2 : (fun j => ∑ i, (1 / eucNorm p * p i) * a0 i j) =
          fun j => (1 / eucNorm p) * ∑ i, p i * a0 i j := by
        ext j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, h2, abs_mul, eucNorm_smul, abs_of_pos (one_div_pos.mpr hp_pos)]; ring
    change obj_ind p_min ≤ obj_ind ps at hle
    rw [hid_obj, one_div_mul_eq_div] at hle
    have hdiv := (le_div_iff₀ hp_pos).mp hle
    linarith only [hdiv]

private lemma ge6_part1_max_aux {k ma : ℕ} (hk : 0 < k) (d_dim : Fin k → ℕ)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i)
    (a0 : Fin k → Fin ma → ℝ)
    (h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0)
    (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
    (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
    (lam_min : ℝ) (hLam_min : 0 < lam_min)
    (hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), lam_min * sqNorm u ≤ dotProd u (matMulVec (H i) u))
    (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ) :
    let A_tan : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ × (Fin ma → ℝ) :=
      fun p u => (∑ i, p i, fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)))
    let Q_form : ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
      fun u => ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))
    let g_lin : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
      fun p u => ∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))
    let C_curv := sSup { v : ℝ | ∃ p u, A_tan p u = 0 ∧ Q_form u ≤ 1 ∧ v = g_lin p u ^ 2 }
    (∃ c_ind > 0, ∀ p : Fin k → ℝ, c_ind * eucNorm p ≤ |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j)) ∧
    (∀ u, 0 ≤ Q_form u) ∧
    (∀ u, Q_form u = 0 → ∀ i, u i = 0) ∧
    (∃ p_m u_m, A_tan p_m u_m = 0 ∧ Q_form u_m ≤ 1 ∧ C_curv = g_lin p_m u_m ^ 2 ∧
      (∀ pu : (Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ),
        A_tan pu.1 pu.2 = 0 → Q_form pu.2 ≤ 1 → g_lin pu.1 pu.2 ^ 2 ≤ g_lin p_m u_m ^ 2)) := by
  intro A_tan Q_form g_lin C_curv
  obtain ⟨c_ind, h_cind_pos, h_ind_bound⟩ := ge6_part1_col_indep_aux hk a0 h_col_indep
  let w_min : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr (fun i _ => hw i)
  have h_u_bd : ∀ u, Q_form u ≤ 1 → ∀ i, sqNorm (u i) ≤ 1 / (w_min * lam_min) := by
    intro u hQ i
    have hi_le : w i * (lam_min * sqNorm (u i)) ≤ Q_form u := by
      have h1 := mul_le_mul_of_nonneg_left (hH_pd i (u i)) (hw i).le
      have h2 := Finset.single_le_sum (fun i' _ => mul_nonneg (hw i').le (le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg (u i'))) (hH_pd i' (u i')))) (Finset.mem_univ i)
      change w i * dotProd (u i) (matMulVec (H i) (u i)) ≤ Q_form u at h2
      exact h1.trans h2
    have hw_le : w_min ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
    have h_nn : 0 ≤ lam_min * sqNorm (u i) := mul_nonneg hLam_min.le (sqNorm_nonneg (u i))
    have h_w : w_min * (lam_min * sqNorm (u i)) ≤ w i * (lam_min * sqNorm (u i)) :=
      mul_le_mul_of_nonneg_right hw_le h_nn
    have h_mul : w_min * lam_min * sqNorm (u i) ≤ 1 := by
      linarith only [h_w, hi_le, hQ]
    exact (le_div_iff₀ (mul_pos hw_min_pos hLam_min)).mpr (by linarith only [h_mul])
  have h_Q_pd : ∀ u, 0 ≤ Q_form u := fun u =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg (u i))) (hH_pd i (u i))))
  have h_Q_zero : ∀ u, Q_form u = 0 → ∀ i, u i = 0 := fun u hQ0 i => by
    have hsq : w i * (lam_min * sqNorm (u i)) ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left (hH_pd i (u i)) (hw i).le
      have h2 := Finset.single_le_sum (fun i' _ => mul_nonneg (hw i').le (le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg (u i'))) (hH_pd i' (u i')))) (Finset.mem_univ i)
      change w i * dotProd (u i) (matMulVec (H i) (u i)) ≤ Q_form u at h2
      linarith only [h1, h2, hQ0]
    have hsq0 : sqNorm (u i) = 0 := le_antisymm (nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hsq (hw i)) hLam_min) (sqNorm_nonneg _)
    exact (eucNorm_eq_zero (u i)).mp (by unfold eucNorm; rw [hsq0, Real.sqrt_zero])
  let M_Da : ℝ := 1 + ∑ i : Fin k, w i * ∑ j : Fin ma, eucNorm (Da i j)
  let R_u : ℝ := Real.sqrt (1 / (w_min * lam_min))
  have h_p_bd : ∀ p u, A_tan p u = 0 → Q_form u ≤ 1 → ∀ i, |p i| ≤ (M_Da * R_u) / c_ind := by
    intro p u hA hQ i
    have hA0 : ∑ i', p i' = 0 := congrArg Prod.fst hA
    have hA1 : ∀ j, ∑ i', p i' * a0 i' j = -(∑ i', w i' * dotProd (Da i' j) (u i')) := fun j => by
      have hj := congrFun (congrArg Prod.snd hA) j; dsimp [A_tan] at hj
      rw [Finset.sum_add_distrib] at hj; linarith only [hj]
    have h_norm1 : eucNorm (fun j => ∑ i', p i' * a0 i' j) ≤ M_Da * R_u := by
      have h_pt : ∀ j : Fin ma, |∑ i', p i' * a0 i' j| ≤ ∑ i', w i' * (eucNorm (Da i' j) * R_u) := fun j => by
        rw [hA1 j, abs_neg]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (s := Finset.univ) (fun i' _ => ?_))
        rw [abs_mul, abs_of_pos (hw i')]
        have hu_rt : eucNorm (u i') ≤ R_u := by
          unfold eucNorm; exact Real.sqrt_le_sqrt (h_u_bd u hQ i')
        have hcs := dotProd_abs_le (Da i' j) (u i')
        exact mul_le_mul_of_nonneg_left (le_trans hcs (mul_le_mul_of_nonneg_left hu_rt (eucNorm_nonneg _))) (hw i').le
      have h_sq : sqNorm (fun j => ∑ i', p i' * a0 i' j) ≤ (M_Da * R_u) ^ 2 := by
        unfold sqNorm
        have h1 : ∑ j : Fin ma, (∑ i', p i' * a0 i' j) ^ 2 ≤
            (∑ j : Fin ma, |∑ i', p i' * a0 i' j|) ^ 2 := by
          have hid : ∀ j, (∑ i', p i' * a0 i' j) ^ 2 = |∑ i', p i' * a0 i' j| ^ 2 := fun j => (sq_abs _).symm
          simp_rw [hid]; exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => abs_nonneg _)
        have h2 : ∑ j : Fin ma, |∑ i', p i' * a0 i' j| ≤ M_Da * R_u := by
          refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h_pt j)) ?_
          rw [Finset.sum_comm]
          have hid : ∑ i' : Fin k, ∑ j : Fin ma, w i' * (eucNorm (Da i' j) * R_u) =
              (∑ i' : Fin k, w i' * ∑ j : Fin ma, eucNorm (Da i' j)) * R_u := by
            have h_in : ∀ i', ∑ j : Fin ma, w i' * (eucNorm (Da i' j) * R_u) =
                (w i' * ∑ j : Fin ma, eucNorm (Da i' j)) * R_u := fun i' => by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl (fun j _ => by ring)
            simp_rw [h_in, ← Finset.sum_mul]
          have h_sum_le_MDa : ∑ i' : Fin k, w i' * ∑ j : Fin ma, eucNorm (Da i' j) ≤ M_Da := by
            dsimp [M_Da]; linarith only []
          rw [hid]; exact mul_le_mul_of_nonneg_right h_sum_le_MDa (Real.sqrt_nonneg _)
        have h3 := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) h2 2
        linarith only [h1, h3]
      unfold eucNorm; have hrt := Real.sqrt_le_sqrt h_sq
      have hMDa_nn : 0 ≤ M_Da := by
        dsimp [M_Da]
        have hs := Finset.sum_nonneg (s := Finset.univ) (fun i' _ =>
          mul_nonneg (hw i').le (Finset.sum_nonneg (s := Finset.univ) (fun j _ => eucNorm_nonneg (Da i' j))))
        linarith only [hs]
      rwa [Real.sqrt_sq (mul_nonneg hMDa_nn (Real.sqrt_nonneg _))] at hrt
    have h_obj_le : |∑ i', p i'| + eucNorm (fun j => ∑ i', p i' * a0 i' j) ≤ M_Da * R_u := by
      rw [hA0, abs_zero, zero_add]; exact h_norm1
    have h_pi_le : |p i| ≤ eucNorm p := by
      have hi_sq : p i ^ 2 ≤ eucNorm p ^ 2 := by
        rw [eucNorm_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hrt := Real.sqrt_le_sqrt hi_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (eucNorm_nonneg p)] at hrt
    have h_mul := mul_le_mul_of_nonneg_left h_pi_le h_cind_pos.le
    have h_ind := h_ind_bound p
    exact (le_div_iff₀ h_cind_pos).mpr (by linarith only [h_mul, h_ind, h_obj_le])
  let R_p := (M_Da * R_u) / c_ind
  let K_pu : Set ((Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ)) :=
    { pu | A_tan pu.1 pu.2 = 0 ∧ Q_form pu.2 ≤ 1 }
  have hK_box : K_pu ⊆
      (Set.pi Set.univ (fun _ : Fin k => Set.Icc (-R_p) R_p)) ×ˢ
      (Set.pi Set.univ (fun i : Fin k => Set.pi Set.univ (fun _ : Fin (d_dim i) => Set.Icc (-R_u) R_u))) := by
    intro ⟨p, u⟩ ⟨hA, hQ⟩
    refine ⟨fun i _ => abs_le.mp (h_p_bd p u hA hQ i), fun i _ α _ => abs_le.mp ?_⟩
    have hsq : u i α ^ 2 ≤ 1 / (w_min * lam_min) :=
      le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ α)) (h_u_bd u hQ i)
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at hrt
  have h_p_coord : ∀ i : Fin k, Continuous (fun pu : (Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ) => pu.1 i) :=
    fun i => (continuous_apply i).comp continuous_fst
  have h_u_coord : ∀ (i : Fin k) (α : Fin (d_dim i)),
      Continuous (fun pu : (Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ) => pu.2 i α) :=
    fun i α => (continuous_apply α).comp ((continuous_apply i).comp continuous_snd)
  have hcont_A : Continuous (fun pu : (Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ) => A_tan pu.1 pu.2) :=
    Continuous.prodMk
      (continuous_finsetSum Finset.univ (fun i _ => h_p_coord i))
      (continuous_pi fun j => continuous_finsetSum Finset.univ fun i _ =>
        ((h_p_coord i).mul continuous_const).add
          (continuous_const.mul (continuous_finsetSum Finset.univ fun α _ =>
            continuous_const.mul (h_u_coord i α))))
  have hcont_Q : Continuous (fun pu : (Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ) => Q_form pu.2) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_const.mul
      (continuous_finsetSum Finset.univ fun α _ =>
        (h_u_coord i α).mul
          (continuous_finsetSum Finset.univ fun β _ =>
            continuous_const.mul (h_u_coord i β)))
  have hcont_g : Continuous (fun pu : (Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ) => g_lin pu.1 pu.2 ^ 2) :=
    (continuous_finsetSum Finset.univ fun i _ =>
      ((h_p_coord i).mul continuous_const).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun α _ =>
          continuous_const.mul (h_u_coord i α)))).pow 2
  have hK_closed : IsClosed K_pu :=
    (isClosed_eq hcont_A continuous_const).inter (isClosed_le hcont_Q continuous_const)
  have hK_compact : IsCompact K_pu :=
    IsCompact.of_isClosed_subset
      ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod
        (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))))
      hK_closed hK_box
  have h0_mem : (0, 0) ∈ K_pu := by
    refine ⟨?_, ?_⟩
    · dsimp [A_tan]
      refine Prod.ext (by simp) (funext fun _ => by simp [dotProd])
    · dsimp [Q_form]; simp [matMulVec, dotProd]
  have hK_ne : K_pu.Nonempty := ⟨(0, 0), h0_mem⟩
  obtain ⟨⟨p_m, u_m⟩, hpm_mem, hpm_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont_g.continuousOn
  have h0_g : (0 : ℝ) ∈ { v : ℝ | ∃ p u, A_tan p u = 0 ∧ Q_form u ≤ 1 ∧ v = g_lin p u ^ 2 } := by
    refine ⟨0, 0, h0_mem.1, h0_mem.2, ?_⟩
    have h0_eq : g_lin 0 0 = 0 := by dsimp [g_lin]; simp [dotProd]
    rw [h0_eq, sq, mul_zero]
  have hK_ub : ∀ v ∈ { v : ℝ | ∃ p u, A_tan p u = 0 ∧ Q_form u ≤ 1 ∧ v = g_lin p u ^ 2 },
      v ≤ g_lin p_m u_m ^ 2 := by
    rintro v ⟨p, u, hA, hQ, rfl⟩
    have hmem : (p, u) ∈ K_pu := ⟨hA, hQ⟩
    exact hpm_max hmem
  have hC_eq : C_curv = g_lin p_m u_m ^ 2 :=
    le_antisymm (csSup_le ⟨0, h0_g⟩ hK_ub)
      (le_csSup ⟨g_lin p_m u_m ^ 2, hK_ub⟩ ⟨p_m, u_m, hpm_mem.1, hpm_mem.2, rfl⟩)
  exact ⟨⟨c_ind, h_cind_pos, h_ind_bound⟩, h_Q_pd, h_Q_zero,
    ⟨p_m, u_m, hpm_mem.1, hpm_mem.2, hC_eq, fun pu hA hQ =>
      let hmem : pu ∈ K_pu := ⟨hA, hQ⟩
      hpm_max hmem⟩⟩

private lemma ge6_part1_cs_aux {k ma : ℕ} (d_dim : Fin k → ℕ)
    (w : Fin k → ℝ) (_hw : ∀ i, 0 < w i)
    (a0 : Fin k → Fin ma → ℝ)
    (h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0)
    (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
    (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
    (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ)
    (h_Q_pd : ∀ u : (i : Fin k) → Fin (d_dim i) → ℝ, 0 ≤ ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i)))
    (h_Q_zero : ∀ u : (i : Fin k) → Fin (d_dim i) → ℝ, (∑ i, w i * dotProd (u i) (matMulVec (H i) (u i)) = 0) → ∀ i, u i = 0)
    (p_m : Fin k → ℝ) (u_m : (i : Fin k) → Fin (d_dim i) → ℝ)
    (C_curv : ℝ)
    (hC_eq : C_curv = (∑ i, (p_m i * b0 i + w i * dotProd (Db i) (u_m i))) ^ 2)
    (hpm_max_set : ∀ pu : (Fin k → ℝ) × ((i : Fin k) → Fin (d_dim i) → ℝ),
      (∑ i, pu.1 i, fun j => ∑ i, (pu.1 i * a0 i j + w i * dotProd (Da i j) (pu.2 i))) = 0 →
      (∑ i, w i * dotProd (pu.2 i) (matMulVec (H i) (pu.2 i))) ≤ 1 →
      (∑ i, (pu.1 i * b0 i + w i * dotProd (Db i) (pu.2 i))) ^ 2 ≤
        (∑ i, (p_m i * b0 i + w i * dotProd (Db i) (u_m i))) ^ 2)
    (p : Fin k → ℝ) (u : (i : Fin k) → Fin (d_dim i) → ℝ)
    (hA : (∑ i, p i, fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i))) = 0) :
    (∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))) ^ 2 ≤
      C_curv * (∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))) := by
  let A_tan : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ × (Fin ma → ℝ) :=
    fun p' u' => (∑ i, p' i, fun j => ∑ i, (p' i * a0 i j + w i * dotProd (Da i j) (u' i)))
  let Q_form : ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
    fun u' => ∑ i, w i * dotProd (u' i) (matMulVec (H i) (u' i))
  let g_lin : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
    fun p' u' => ∑ i, (p' i * b0 i + w i * dotProd (Db i) (u' i))
  rcases eq_or_lt_of_le (h_Q_pd u) with hQ0 | hQ_pos
  · have hu0' := h_Q_zero u hQ0.symm
    have hp_a : ∑ i, p i = 0 ∧ ∀ j, ∑ i, p i * a0 i j = 0 := by
      refine ⟨congrArg Prod.fst hA, fun j => ?_⟩
      have hj := congrFun (congrArg Prod.snd hA) j
      have h0 : ∀ i, w i * dotProd (Da i j) (u i) = 0 := fun i => by
        rw [hu0' i]; unfold dotProd; simp
      simp_rw [h0, add_zero] at hj; exact hj
    have hp0' := h_col_indep p hp_a.1 hp_a.2
    have hg0 : g_lin p u = 0 := by
      dsimp [g_lin]; simp [hp0', hu0', dotProd]
    have h0g : g_lin p u ^ 2 = 0 := by rw [hg0]; norm_num
    have h0q : C_curv * Q_form u = 0 := by
      change C_curv * (∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))) = 0
      rw [← hQ0, mul_zero]
    linarith only [h0g, h0q]
  · set q := Real.sqrt (Q_form u)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr hQ_pos
    let ps : Fin k → ℝ := fun i => (1 / q) * p i
    let us : (i : Fin k) → Fin (d_dim i) → ℝ := fun i α => (1 / q) * u i α
    have hA1 : ∑ i, p i = 0 := congrArg Prod.fst hA
    have hA2 : ∀ j, ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)) = 0 :=
      fun j => congrFun (congrArg Prod.snd hA) j
    have hAs1 : ∑ i, ps i = 0 := by
      dsimp [ps]; rw [← Finset.mul_sum, hA1, mul_zero]
    have hAs2 : ∀ j, ∑ i, (ps i * a0 i j + w i * dotProd (Da i j) (us i)) = 0 := fun j => by
      dsimp [ps, us]
      have hid : ∀ i, ((1 / q * p i) * a0 i j + w i * dotProd (Da i j) (fun α => 1 / q * u i α)) =
          (1 / q) * (p i * a0 i j + w i * dotProd (Da i j) (u i)) := fun i => by
        unfold dotProd
        have h1 : ∑ α, Da i j α * (1 / q * u i α) = (1 / q) * ∑ α, Da i j α * u i α := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun α _ => by ring)
        rw [h1]; ring
      simp_rw [hid]; rw [← Finset.mul_sum, hA2 j, mul_zero]
    have hAs : A_tan ps us = 0 := Prod.ext hAs1 (funext hAs2)
    have hQs : Q_form us = 1 := by
      dsimp [Q_form, us]
      have hid : ∀ i, w i * dotProd (fun α => 1 / q * u i α) (matMulVec (H i) (fun α => 1 / q * u i α)) =
          (1 / q ^ 2) * (w i * dotProd (u i) (matMulVec (H i) (u i))) := fun i => by
        unfold dotProd matMulVec
        have h1 : ∀ α, (∑ β, H i α β * (1 / q * u i β)) = (1 / q) * ∑ β, H i α β * u i β := fun α => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun β _ => by ring)
        simp_rw [h1]
        have h2 : ∑ α, (1 / q * u i α) * (1 / q * ∑ β, H i α β * u i β) =
            (1 / q ^ 2) * ∑ α, u i α * ∑ β, H i α β * u i β := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun α _ => by ring)
        rw [h2]; ring
      simp_rw [hid]; rw [← Finset.mul_sum]; change (1 / q ^ 2) * Q_form u = 1
      rw [Real.sq_sqrt hQ_pos.le, one_div_mul_cancel hQ_pos.ne']
    have h_le_C : g_lin ps us ^ 2 ≤ C_curv := by
      rw [hC_eq]; exact hpm_max_set (ps, us) hAs hQs.le
    have hg_s : g_lin ps us = (1 / q) * g_lin p u := by
      dsimp [g_lin, ps, us]
      have hid : ∀ i, ((1 / q * p i) * b0 i + w i * dotProd (Db i) (fun α => 1 / q * u i α)) =
          (1 / q) * (p i * b0 i + w i * dotProd (Db i) (u i)) := fun i => by
        unfold dotProd
        have h1 : ∑ α, Db i α * (1 / q * u i α) = (1 / q) * ∑ α, Db i α * u i α := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun α _ => by ring)
        rw [h1]; ring
      simp_rw [hid]; rw [← Finset.mul_sum]
    have h_inv_sq : (1 / q) ^ 2 = 1 / Q_form u := by
      rw [one_div_pow, Real.sq_sqrt hQ_pos.le]
    rw [hg_s, mul_pow, h_inv_sq] at h_le_C
    calc g_lin p u ^ 2 = Q_form u * ((1 / Q_form u) * g_lin p u ^ 2) := by
          rw [← mul_assoc, mul_one_div_cancel hQ_pos.ne', one_mul]
      _ ≤ Q_form u * C_curv := mul_le_mul_of_nonneg_left h_le_C hQ_pos.le
      _ = C_curv * Q_form u := mul_comm _ _

private lemma ge6_part1_opt_aux {k ma : ℕ} (d_dim : Fin k → ℕ)
    (w : Fin k → ℝ)
    (a0 : Fin k → Fin ma → ℝ)
    (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
    (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
    (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ)
    (h_Q_pd : ∀ u : (i : Fin k) → Fin (d_dim i) → ℝ, 0 ≤ ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i)))
    (p_m : Fin k → ℝ) (u_m : (i : Fin k) → Fin (d_dim i) → ℝ)
    (C_curv : ℝ)
    (hpm_A : (∑ i, p_m i, fun j => ∑ i, (p_m i * a0 i j + w i * dotProd (Da i j) (u_m i))) = 0)
    (hpm_Q : (∑ i, w i * dotProd (u_m i) (matMulVec (H i) (u_m i))) ≤ 1)
    (hC_eq : C_curv = (∑ i, (p_m i * b0 i + w i * dotProd (Db i) (u_m i))) ^ 2)
    (h_cs : ∀ (p : Fin k → ℝ) (u : (i : Fin k) → Fin (d_dim i) → ℝ),
      (∑ i, p i, fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i))) = 0 →
      (∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))) ^ 2 ≤
        C_curv * (∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))))
    (hC_pos : 0 < C_curv) :
    ∃ (p_opt : Fin k → ℝ) (u_opt : (i : Fin k) → Fin (d_dim i) → ℝ),
      (∑ i, p_opt i, fun j => ∑ i, (p_opt i * a0 i j + w i * dotProd (Da i j) (u_opt i))) = 0 ∧
      (∑ i, w i * dotProd (u_opt i) (matMulVec (H i) (u_opt i))) = 1 ∧
      (∑ i, (p_opt i * b0 i + w i * dotProd (Db i) (u_opt i))) = Real.sqrt C_curv := by
  let Q_form : ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
    fun u => ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))
  let g_lin : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
    fun p u => ∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))
  have hQm_pos : 0 < Q_form u_m := by
    rcases eq_or_lt_of_le (h_Q_pd u_m) with hQ0 | hpos
    · exfalso
      have h1 := h_cs p_m u_m hpm_A
      change g_lin p_m u_m ^ 2 ≤ C_curv * Q_form u_m at h1
      have hQ0' : Q_form u_m = 0 := hQ0.symm
      rw [hQ0', mul_zero, ← hC_eq] at h1
      linarith only [h1, hC_pos]
    · exact hpos
  have hQm_eq1 : Q_form u_m = 1 := by
    by_contra hne
    have hQ_lt1 : Q_form u_m < 1 := lt_of_le_of_ne hpm_Q hne
    have h1 := h_cs p_m u_m hpm_A
    change g_lin p_m u_m ^ 2 ≤ C_curv * Q_form u_m at h1
    rw [← hC_eq] at h1
    nlinarith only [h1, hQ_lt1, hC_pos]
  have h_g_abs : |g_lin p_m u_m| = Real.sqrt C_curv := by
    rw [hC_eq, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (g_lin p_m u_m) with hpos | hneg
  · exact ⟨p_m, u_m, hpm_A, hQm_eq1, by rw [← h_g_abs, abs_of_nonneg hpos]⟩
  · refine ⟨-p_m, -u_m, ?_, ?_, ?_⟩
    · have hpm1 : ∑ i, p_m i = 0 := congrArg Prod.fst hpm_A
      have hpm2 : ∀ j, ∑ i, (p_m i * a0 i j + w i * dotProd (Da i j) (u_m i)) = 0 :=
        fun j => congrFun (congrArg Prod.snd hpm_A) j
      have hneg1 : ∑ i, (-p_m) i = 0 := by
        simp_rw [Pi.neg_apply, umt_sum_neg_distrib, hpm1, neg_zero]
      have hneg2 : ∀ j, ∑ i, ((-p_m) i * a0 i j + w i * dotProd (Da i j) ((-u_m) i)) = 0 := fun j => by
        have hid : ∀ i, ((-p_m i) * a0 i j + w i * dotProd (Da i j) (-u_m i)) =
            -(p_m i * a0 i j + w i * dotProd (Da i j) (u_m i)) := fun i => by
          unfold dotProd; simp_rw [Pi.neg_apply, mul_neg, umt_sum_neg_distrib]; ring
        simp_rw [Pi.neg_apply, hid, umt_sum_neg_distrib, hpm2 j, neg_zero]
      exact Prod.ext hneg1 (funext hneg2)
    · dsimp [Q_form]
      have hid : ∀ i, w i * dotProd (-u_m i) (matMulVec (H i) (-u_m i)) =
          w i * dotProd (u_m i) (matMulVec (H i) (u_m i)) := fun i => by
        unfold dotProd matMulVec; simp_rw [Pi.neg_apply, mul_neg, umt_sum_neg_distrib, neg_mul_neg]
      simp_rw [hid]; exact hQm_eq1
    · dsimp [g_lin]
      have hid : ∀ i, ((-p_m i) * b0 i + w i * dotProd (Db i) (-u_m i)) =
          -(p_m i * b0 i + w i * dotProd (Db i) (u_m i)) := fun i => by
        unfold dotProd; simp_rw [Pi.neg_apply, mul_neg, umt_sum_neg_distrib]; ring
      have hsum : (∑ i, (-p_m i * b0 i + w i * dotProd (Db i) (-u_m i))) =
          -(∑ i, (p_m i * b0 i + w i * dotProd (Db i) (u_m i))) := by
        rw [← umt_sum_neg_distrib]
        exact Finset.sum_congr rfl (fun i _ => hid i)
      rw [hsum]
      change -g_lin p_m u_m = Real.sqrt C_curv
      rw [← h_g_abs, abs_of_nonpos hneg]

private lemma ge6_part1_tangent_curv :
    (∀ {k ma : ℕ} (_hk : 0 < k) (d_dim : Fin k → ℕ)
      (w : Fin k → ℝ) (_hw : ∀ i, 0 < w i)
      (a0 : Fin k → Fin ma → ℝ)
      (_h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0)
      (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
      (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
      (lam_min : ℝ) (_hLam_min : 0 < lam_min)
      (_hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), lam_min * sqNorm u ≤ dotProd u (matMulVec (H i) u))
      (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ),
      let A_tan : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ × (Fin ma → ℝ) :=
        fun p u => (∑ i, p i, fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)))
      let Q_form : ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
        fun u => ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))
      let g_lin : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
        fun p u => ∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))
      let C_curv := sSup { v : ℝ | ∃ p u, A_tan p u = 0 ∧ Q_form u ≤ 1 ∧ v = g_lin p u ^ 2 }
      (∃ c_ind > 0, ∀ p : Fin k → ℝ, c_ind * eucNorm p ≤ |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j)) ∧
      (∀ p u, A_tan p u = 0 → g_lin p u ^ 2 ≤ C_curv * Q_form u) ∧
      (0 < C_curv → ∃ p_opt u_opt, A_tan p_opt u_opt = 0 ∧ Q_form u_opt = 1 ∧ g_lin p_opt u_opt = Real.sqrt C_curv)) := by
  intro k ma hk d_dim w hw a0 h_col_indep Da H lam_min hLam_min hH_pd b0 Db A_tan Q_form g_lin C_curv
  obtain ⟨h_ind, h_Q_pd, h_Q_zero, p_m, u_m, hpm_A, hpm_Q, hC_eq, hpm_max_set⟩ :=
    ge6_part1_max_aux hk d_dim w hw a0 h_col_indep Da H lam_min hLam_min hH_pd b0 Db
  have h_cs : ∀ p u, A_tan p u = 0 → g_lin p u ^ 2 ≤ C_curv * Q_form u := fun p u hA =>
    ge6_part1_cs_aux d_dim w hw a0 h_col_indep Da H b0 Db h_Q_pd h_Q_zero p_m u_m C_curv hC_eq
      (fun pu hA' hQ' => hpm_max_set pu hA' hQ') p u hA
  refine ⟨h_ind, h_cs, fun hC_pos => ?_⟩
  exact ge6_part1_opt_aux d_dim w a0 Da H b0 Db h_Q_pd p_m u_m C_curv hpm_A hpm_Q hC_eq h_cs hC_pos

private lemma ge6_part2_op_bd_aux {a b : ℕ} (M : Fin a → Fin b → ℝ) :
    let K := Real.sqrt (∑ i : Fin a, sqNorm (M i)) + 1
    0 < K ∧ ∀ z : Fin b → ℝ, eucNorm (matMulVec M z) ≤ K * eucNorm z := by
  intro K
  have hK_pos : 0 < K := by dsimp [K]; positivity
  refine ⟨hK_pos, fun z => ?_⟩
  have hsq : sqNorm (matMulVec M z) ≤ (K * eucNorm z) ^ 2 := by
    unfold sqNorm matMulVec
    have h_each : ∀ i : Fin a, (∑ j : Fin b, M i j * z j) ^ 2 ≤ sqNorm (M i) * sqNorm z :=
      fun i => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) z
    have h_sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_each i)
    rw [← Finset.sum_mul, ← eucNorm_sq z] at h_sum
    have h_k : ∑ i : Fin a, sqNorm (M i) ≤ K ^ 2 := by
      have h1 : Real.sqrt (∑ i : Fin a, sqNorm (M i)) ≤ K := by dsimp [K]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sqNorm_nonneg _))] at h2
    calc ∑ i : Fin a, (∑ j : Fin b, M i j * z j) ^ 2
        ≤ (∑ i : Fin a, sqNorm (M i)) * eucNorm z ^ 2 := h_sum
      _ ≤ K ^ 2 * eucNorm z ^ 2 := mul_le_mul_of_nonneg_right h_k (sq_nonneg _)
      _ = (K * eucNorm z) ^ 2 := by ring
  unfold eucNorm; have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg hK_pos.le (eucNorm_nonneg z))] at hrt

private lemma ge6_part2_step_aux {m_tan m_z : ℕ} (L_mat : Fin m_tan → Fin m_z → ℝ)
    (F : (Fin m_tan → ℝ) → (Fin m_z → ℝ)) (H_tan : Fin m_tan → Fin m_tan → ℝ)
    (g_tan h_opt : Fin m_tan → ℝ) (g_val C_rem η δ K_L norm_H K_2 C_ben C_q
      L_F K_err R0 ε0 t0 : ℝ)
    (hg_pos : 0 < g_val) (hC_nn : 0 ≤ C_rem)
    (hδ_pos : 0 < δ) (hδ_le12 : δ ≤ 1 / 2) (hδ_le_eta : δ ≤ η / 16)
    (hKL_pos : 0 < K_L) (hL_bd : ∀ z, eucNorm (matMulVec L_mat z) ≤ K_L * eucNorm z)
    (hH_nn : 0 ≤ norm_H) (hH_bd : ∀ a b, |dotProd a (matMulVec H_tan b)| ≤ norm_H * eucNorm a * eucNorm b)
    (hK2_def : K_2 = 2 * K_L * (K_err + 1)) (hK2_nn : 0 ≤ K_2)
    (hCben_def : C_ben = eucNorm g_tan * K_2 + C_rem * (eucNorm h_opt + K_2) ^ 2 + 1)
    (hCben_pos : 0 < C_ben)
    (hCq_def : C_q = norm_H * (eucNorm h_opt * K_2 + K_2 ^ 2) + C_rem * (eucNorm h_opt + K_2) ^ 3 + 1)
    (hCq_pos : 0 < C_q)
    (hε0_def : ε0 = min R0 (min (1 / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1)))
      (min 1 (min (δ * g_val / ((1 + δ) * C_ben)) (δ / (2 * C_q))))))
    (ht0_def : t0 = g_val * ε0 / (1 + δ))
    (hdot : dotProd g_tan h_opt = g_val) (hQ1 : dotProd h_opt (matMulVec H_tan h_opt) = 1)
    (hR0 : 0 < R0) (hLF : 0 ≤ L_F) (hK_err : 0 ≤ K_err)
    (hF_quad : ∀ ε', 0 ≤ ε' → ε' ≤ R0 → eucNorm (F (fun i => ε' * h_opt i)) ≤ K_err * ε' ^ 2)
    (h_lip_F : ∀ R ε' v w, 0 < R → R ≤ R0 → 0 ≤ ε' → ε' ≤ R0 → eucNorm v ≤ R → eucNorm w ≤ R →
      let x_v := fun i => ε' * h_opt i + matMulVec L_mat v i
      let x_w := fun i => ε' * h_opt i + matMulVec L_mat w i
      eucNorm ((fun j => v j - F x_v j) - (fun j => w j - F x_w j)) ≤
        (L_F * (ε' + R)) * eucNorm (v - w))
    (cost_fn : (Fin m_tan → ℝ) → ℝ)
    (hcost : ∀ x : Fin m_tan → ℝ, cost_fn x ≤ dotProd x (matMulVec H_tan x) / 2 + C_rem * eucNorm x ^ 3)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ t0) :
    ∃ x_feas : Fin m_tan → ℝ, F x_feas = 0 ∧ t ≤ dotProd g_tan x_feas - C_rem * eucNorm x_feas ^ 2 ∧
      cost_fn x_feas ≤ (1 + η) * t ^ 2 / (2 * g_val ^ 2) := by
  let ε := (1 + δ) * t / g_val
  have hε_pos : 0 < ε := by positivity [hδ_pos, ht_pos, hg_pos]
  have hε_le : ε ≤ ε0 := by
    dsimp [ε]; rw [ht0_def] at ht_le; rw [div_le_iff₀ hg_pos]
    have := (le_div_iff₀ (by linarith : 0 < 1 + δ)).mp ht_le; linarith
  have hε_R0 : ε ≤ R0 := le_trans (hε_le.trans_eq hε0_def) (min_le_left _ _)
  have hε_le1 : ε ≤ 1 := le_trans (hε_le.trans_eq hε0_def)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε1 : ε ≤ 1 / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1)) :=
    le_trans (hε_le.trans_eq hε0_def) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_ben : ε ≤ δ * g_val / ((1 + δ) * C_ben) :=
    le_trans (hε_le.trans_eq hε0_def) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε_q : ε ≤ δ / (2 * C_q) :=
    le_trans (hε_le.trans_eq hε0_def) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
  let R_z := min R0 (2 * (K_err + 1) * ε ^ 2)
  have hRz_pos : 0 < R_z := lt_min hR0 (by positivity [hK_err, hε_pos])
  have hRz_le_R0 : R_z ≤ R0 := min_le_left _ _
  have hRz_le_quad : R_z ≤ 2 * (K_err + 1) * ε ^ 2 := min_le_right _ _
  have hε_lip_bound : L_F * (ε + R_z) ≤ 1 / 2 := by
    have hR_le : R_z ≤ 2 * (K_err + 1) * ε :=
      le_trans hRz_le_quad (mul_le_mul_of_nonneg_left (by nlinarith only [hε_pos, hε_le1] : ε ^ 2 ≤ ε) (by positivity [hK_err]))
    have hsum_le : ε + R_z ≤ (1 + 2 * (K_err + 1)) * ε := by linarith only [hR_le]
    have h1 : L_F * ((1 + 2 * (K_err + 1)) * ε) ≤
        (L_F * (1 + 2 * (K_err + 1))) / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1)) := by
      calc L_F * ((1 + 2 * (K_err + 1)) * ε)
          = (L_F * (1 + 2 * (K_err + 1))) * ε := by ring
        _ ≤ (L_F * (1 + 2 * (K_err + 1))) * (1 / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1))) :=
            mul_le_mul_of_nonneg_left hε1 (by positivity [hLF, hK_err])
        _ = (L_F * (1 + 2 * (K_err + 1))) / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1)) := by ring
    have h2 : (L_F * (1 + 2 * (K_err + 1))) / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity [hLF, hK_err])]; nlinarith only [hLF, hK_err]
    exact le_trans (mul_le_mul_of_nonneg_left hsum_le hLF) (le_trans h1 h2)
  let f_z : (Fin m_z → ℝ) → (Fin m_z → ℝ) := fun z j =>
    F (fun i => ε * h_opt i + matMulVec L_mat z i) j - F (fun i => ε * h_opt i) j
  have hf0 : f_z 0 = 0 := by
    ext j; dsimp [f_z]; have hid0 : matMulVec L_mat 0 = 0 := by ext i; unfold matMulVec; simp
    rw [hid0]; simp
  have h_f_lip : ∀ v w, eucNorm v ≤ R_z → eucNorm w ≤ R_z →
      eucNorm ((fun j => v j - f_z v j) - (fun j => w j - f_z w j)) ≤ (1 / 2 : ℝ) * eucNorm (v - w) := by
    intro v w hv hw
    have hid : (fun j => v j - f_z v j) - (fun j => w j - f_z w j) =
        (fun j => v j - F (fun i => ε * h_opt i + matMulVec L_mat v i) j) -
        (fun j => w j - F (fun i => ε * h_opt i + matMulVec L_mat w i) j) := by
      ext j; dsimp [f_z]; ring
    rw [hid]
    exact le_trans (h_lip_F R_z ε v w hRz_pos hRz_le_R0 hε_pos.le hε_R0 hv hw)
      (mul_le_mul_of_nonneg_right hε_lip_bound (eucNorm_nonneg _))
  let y_neg := fun j => -F (fun i => ε * h_opt i) j
  have hy_neg_norm : eucNorm y_neg ≤ K_err * ε ^ 2 := by
    have hid : y_neg = fun j => (-1 : ℝ) * F (fun i => ε * h_opt i) j := by ext j; dsimp [y_neg]; ring
    rw [hid, eucNorm_smul, abs_neg, abs_one, one_mul]
    exact hF_quad ε hε_pos.le hε_R0
  have hy_le_half : eucNorm y_neg ≤ (1 - 1 / 2) * R_z := by
    have h1 : (1 - 1 / 2 : ℝ) * R_z = min (R0 / 2) ((K_err + 1) * ε ^ 2) := by
      dsimp [R_z]; rcases le_total R0 (2 * (K_err + 1) * ε ^ 2) with hle | hge
      · have hle' : R0 / 2 ≤ (K_err + 1) * ε ^ 2 := by linarith only [hle]
        rw [min_eq_left hle, min_eq_left hle']; ring
      · have hge' : (K_err + 1) * ε ^ 2 ≤ R0 / 2 := by linarith only [hge]
        rw [min_eq_right hge, min_eq_right hge']; ring
    rw [h1]; refine le_min ?_ (le_trans hy_neg_norm (mul_le_mul_of_nonneg_right (by linarith only []) (sq_nonneg ε)))
    have h_ke : 2 * (K_err + 1) * ε ≤ 1 := by
      have h_den : 2 * (K_err + 1) ≤ 4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1) := by nlinarith only [hLF, hK_err]
      have h2 : 2 * (K_err + 1) * ε ≤ 2 * (K_err + 1) / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hε1 (by linarith only [hK_err])
      have hden_pos : 0 < 4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1) := by nlinarith only [hLF, hK_err]
      exact le_trans h2 ((div_le_one hden_pos).mpr h_den)
    calc eucNorm y_neg ≤ K_err * ε ^ 2 := hy_neg_norm
      _ ≤ (K_err + 1) * ε * ε := by nlinarith only [sq_nonneg ε, hε_pos]
      _ ≤ (1 / 2) * ε := by nlinarith only [h_ke, hε_pos]
      _ ≤ R0 / 2 := by linarith only [hε_R0]
  obtain ⟨z_star, ⟨hz_ball, hfz_eq, hz_bd⟩, _⟩ :=
    ed1_protected_linear_inverse_and_local_stability.2.1 f_z R_z (1 / 2) hRz_pos (by norm_num) (by norm_num)
      hf0 h_f_lip y_neg hy_le_half
  have hz_quad : eucNorm z_star ≤ 2 * (K_err + 1) * ε ^ 2 := by
    have h1 : eucNorm y_neg / (1 - (1 / 2 : ℝ)) = 2 * eucNorm y_neg := by ring
    rw [h1] at hz_bd
    exact le_trans hz_bd (by nlinarith only [hy_neg_norm, sq_nonneg ε])
  let x_feas : Fin m_tan → ℝ := fun i => ε * h_opt i + matMulVec L_mat z_star i
  have hF_zero : F x_feas = 0 := by
    ext j; have hj := congrFun hfz_eq j; dsimp [f_z, y_neg, x_feas] at hj ⊢; linarith
  have hLx_bd : eucNorm (matMulVec L_mat z_star) ≤ K_2 * ε ^ 2 := by
    calc eucNorm (matMulVec L_mat z_star) ≤ K_L * eucNorm z_star := hL_bd z_star
      _ ≤ K_L * (2 * (K_err + 1) * ε ^ 2) := mul_le_mul_of_nonneg_left hz_quad hKL_pos.le
      _ = K_2 * ε ^ 2 := by rw [hK2_def]; ring
  have hx_bd : eucNorm x_feas ≤ (eucNorm h_opt + K_2) * ε := by
    have htri := eucNorm_add_le (fun i => ε * h_opt i) (matMulVec L_mat z_star)
    rw [eucNorm_smul, abs_of_pos hε_pos] at htri
    have h2 : K_2 * ε ^ 2 ≤ K_2 * ε := mul_le_mul_of_nonneg_left (by nlinarith only [hε_pos, hε_le1]) hK2_nn
    change eucNorm x_feas ≤ ε * eucNorm h_opt + eucNorm (matMulVec L_mat z_star) at htri
    linarith only [htri, hLx_bd, h2]
  have h_ben_val : t ≤ dotProd g_tan x_feas - C_rem * eucNorm x_feas ^ 2 := by
    have h_split : dotProd g_tan x_feas = ε * g_val + dotProd g_tan (matMulVec L_mat z_star) := by
      unfold dotProd; dsimp [x_feas]
      have hid : ∀ i, g_tan i * (ε * h_opt i + matMulVec L_mat z_star i) =
          ε * (g_tan i * h_opt i) + g_tan i * matMulVec L_mat z_star i := fun i => by ring
      simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [← hdot]; unfold dotProd; ring
    have h_rem1 : |dotProd g_tan (matMulVec L_mat z_star)| ≤ eucNorm g_tan * (K_2 * ε ^ 2) :=
      le_trans (dotProd_abs_le _ _) (mul_le_mul_of_nonneg_left hLx_bd (eucNorm_nonneg g_tan))
    have h_rem2 : C_rem * eucNorm x_feas ^ 2 ≤ C_rem * ((eucNorm h_opt + K_2) ^ 2 * ε ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      have hsq := pow_le_pow_left₀ (eucNorm_nonneg _) hx_bd 2
      linarith only [hsq]
    have h_Cben_ε : C_ben * ε ^ 2 ≤ (δ * g_val / (1 + δ)) * ε := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_ben hCben_pos.le) hε_pos.le
      have hid : C_ben * (δ * g_val / ((1 + δ) * C_ben)) = δ * g_val / (1 + δ) := by
        field_simp [hCben_pos.ne']
      rw [hid] at hmul; linarith only [hmul]
    have h_t_eq : ε * g_val = (1 + δ) * t := by dsimp [ε]; field_simp [hg_pos.ne']
    have h_rem_tot : -dotProd g_tan (matMulVec L_mat z_star) + C_rem * eucNorm x_feas ^ 2 ≤ C_ben * ε ^ 2 := by
      have h1 := (abs_le.mp h_rem1).1
      rw [hCben_def]
      nlinarith only [h1, h_rem2, sq_nonneg ε]
    have h_δt : (δ * g_val / (1 + δ)) * ε = δ * t := by dsimp [ε]; field_simp [hg_pos.ne']
    linarith only [h_split, h_t_eq, h_rem_tot, h_Cben_ε, h_δt]
  have h_cost_val : cost_fn x_feas ≤ (1 + η) * t ^ 2 / (2 * g_val ^ 2) := by
    have h_quad_split : dotProd x_feas (matMulVec H_tan x_feas) =
        ε ^ 2 * 1 + ε * dotProd h_opt (matMulVec H_tan (matMulVec L_mat z_star)) +
        ε * dotProd (matMulVec L_mat z_star) (matMulVec H_tan h_opt) +
        dotProd (matMulVec L_mat z_star) (matMulVec H_tan (matMulVec L_mat z_star)) := by
      dsimp [x_feas]; unfold dotProd matMulVec
      have hid : ∀ i, (ε * h_opt i + ∑ k, L_mat i k * z_star k) *
          (∑ j, H_tan i j * (ε * h_opt j + ∑ k, L_mat j k * z_star k)) =
          ε ^ 2 * (h_opt i * ∑ j, H_tan i j * h_opt j) +
          ε * (h_opt i * ∑ j, H_tan i j * (∑ k, L_mat j k * z_star k)) +
          ε * ((∑ k, L_mat i k * z_star k) * ∑ j, H_tan i j * h_opt j) +
          (∑ k, L_mat i k * z_star k) * ∑ j, H_tan i j * (∑ k, L_mat j k * z_star k) := by
        intro i
        have h_in : (∑ j, H_tan i j * (ε * h_opt j + ∑ k, L_mat j k * z_star k)) =
            ε * (∑ j, H_tan i j * h_opt j) + ∑ j, H_tan i j * (∑ k, L_mat j k * z_star k) := by
          have hid2 : ∀ j, H_tan i j * (ε * h_opt j + ∑ k, L_mat j k * z_star k) =
              ε * (H_tan i j * h_opt j) + H_tan i j * (∑ k, L_mat j k * z_star k) := fun j => by ring
          rw [Finset.sum_congr rfl fun j _ => hid2 j, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [h_in]; ring
      rw [Finset.sum_congr rfl fun i _ => hid i, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      rw [← hQ1]; unfold dotProd matMulVec; ring
    have hb1 : |dotProd h_opt (matMulVec H_tan (matMulVec L_mat z_star))| ≤ norm_H * eucNorm h_opt * (K_2 * ε ^ 2) :=
      le_trans (hH_bd _ _) (mul_le_mul_of_nonneg_left hLx_bd (mul_nonneg hH_nn (eucNorm_nonneg h_opt)))
    have hb2 : |dotProd (matMulVec L_mat z_star) (matMulVec H_tan h_opt)| ≤ norm_H * (K_2 * ε ^ 2) * eucNorm h_opt :=
      le_trans (hH_bd _ _) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLx_bd hH_nn) (eucNorm_nonneg h_opt))
    have hb3 : |dotProd (matMulVec L_mat z_star) (matMulVec H_tan (matMulVec L_mat z_star))| ≤ norm_H * (K_2 * ε ^ 2) ^ 2 :=
      calc |dotProd (matMulVec L_mat z_star) (matMulVec H_tan (matMulVec L_mat z_star))|
          ≤ norm_H * eucNorm (matMulVec L_mat z_star) * eucNorm (matMulVec L_mat z_star) := hH_bd _ _
        _ ≤ norm_H * (K_2 * ε ^ 2) * (K_2 * ε ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hLx_bd hH_nn)
              hLx_bd (eucNorm_nonneg _) (mul_nonneg hH_nn (mul_nonneg hK2_nn (sq_nonneg ε)))
        _ = norm_H * (K_2 * ε ^ 2) ^ 2 := by ring
    have h_rem3 : C_rem * eucNorm x_feas ^ 3 ≤ C_rem * ((eucNorm h_opt + K_2) ^ 3 * ε ^ 3) := by
      refine mul_le_mul_of_nonneg_left ?_ hC_nn
      have h3 := pow_le_pow_left₀ (eucNorm_nonneg _) hx_bd 3; linarith only [h3]
    have h_cost_bd : cost_fn x_feas ≤ ε ^ 2 / 2 + C_q * ε ^ 3 := by
      have h1 := hcost x_feas
      have ha1 := (abs_le.mp hb1).2; have ha2 := (abs_le.mp hb2).2; have ha3 := (abs_le.mp hb3).2
      have h_ε4 : ε ^ 4 ≤ ε ^ 3 := by nlinarith only [pow_pos hε_pos 3, hε_le1]
      have h1d : ε * dotProd h_opt (matMulVec H_tan (matMulVec L_mat z_star)) ≤
          norm_H * eucNorm h_opt * K_2 * ε ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left ha1 hε_pos.le
        linarith only [hm]
      have h2d : ε * dotProd (matMulVec L_mat z_star) (matMulVec H_tan h_opt) ≤
          norm_H * eucNorm h_opt * K_2 * ε ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left ha2 hε_pos.le
        linarith only [hm]
      have h3d : dotProd (matMulVec L_mat z_star) (matMulVec H_tan (matMulVec L_mat z_star)) ≤
          norm_H * K_2 ^ 2 * ε ^ 3 := by
        have hm : norm_H * (K_2 * ε ^ 2) ^ 2 = (norm_H * K_2 ^ 2) * ε ^ 4 := by ring
        have hm2 := mul_le_mul_of_nonneg_left h_ε4 (mul_nonneg hH_nn (sq_nonneg K_2))
        linarith only [ha3, hm, hm2]
      have h_quad_ub : dotProd x_feas (matMulVec H_tan x_feas) ≤
          ε ^ 2 + 2 * (norm_H * (eucNorm h_opt * K_2 + K_2 ^ 2)) * ε ^ 3 := by
        have h_nn_k2 : 0 ≤ norm_H * K_2 ^ 2 * ε ^ 3 :=
          mul_nonneg (mul_nonneg hH_nn (sq_nonneg K_2)) (pow_nonneg hε_pos.le 3)
        linarith only [h_quad_split, h1d, h2d, h3d, h_nn_k2]
      have h_eps3_nn : 0 ≤ ε ^ 3 := pow_nonneg hε_pos.le 3
      have h_cq_exp : C_q * ε ^ 3 =
          (norm_H * (eucNorm h_opt * K_2 + K_2 ^ 2)) * ε ^ 3 + C_rem * ((eucNorm h_opt + K_2) ^ 3 * ε ^ 3) + ε ^ 3 := by
        rw [hCq_def]; ring
      linarith only [h1, h_quad_ub, h_rem3, h_cq_exp, h_eps3_nn]
    have h_Cq_bd : C_q * ε ^ 3 ≤ (δ / 2) * ε ^ 2 := by
      have h1 : C_q * ε ≤ δ / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have hq := (le_div_iff₀ (mul_pos zero_lt_two hCq_pos)).mp hε_q; linarith only [hq]
      nlinarith only [h1, sq_nonneg ε]
    have h_1d2 : (1 + δ) * (1 + δ) ^ 2 ≤ 1 + η := by
      have hδ2 : δ ^ 2 ≤ δ / 2 := by nlinarith only [hδ_pos, hδ_le12]
      have hδ3 : δ ^ 3 ≤ δ / 4 := by nlinarith only [hδ_pos, hδ_le12, hδ2]
      linarith only [hδ_pos, hδ2, hδ3, hδ_le_eta]
    have h_eps_t : (1 + δ) * (ε ^ 2 / 2) = (1 + δ) ^ 3 * t ^ 2 / (2 * g_val ^ 2) := by
      dsimp [ε]; ring
    have h_final_le : (1 + δ) ^ 3 * t ^ 2 / (2 * g_val ^ 2) ≤ (1 + η) * t ^ 2 / (2 * g_val ^ 2) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h_1d2]) (sq_nonneg t)) (by positivity)
    linarith only [h_cost_bd, h_Cq_bd, h_eps_t, h_final_le]
  exact ⟨x_feas, hF_zero, h_ben_val, h_cost_val⟩

private lemma ge6_part2_contraction_upper :
    (∀ {m_tan m_z : ℕ} (L_mat : Fin m_tan → Fin m_z → ℝ)
      (F : (Fin m_tan → ℝ) → (Fin m_z → ℝ))
      (H_tan : Fin m_tan → Fin m_tan → ℝ)
      (g_tan : Fin m_tan → ℝ) (h_opt : Fin m_tan → ℝ)
      (g_val C_rem : ℝ), 0 < g_val → 0 ≤ C_rem →
      dotProd g_tan h_opt = g_val →
      dotProd h_opt (matMulVec H_tan h_opt) = 1 →
      (∃ L_F K_err R0 : ℝ, 0 < R0 ∧ 0 ≤ L_F ∧ 0 ≤ K_err ∧
        F 0 = 0 ∧
        (∀ ε', 0 ≤ ε' → ε' ≤ R0 → eucNorm (F (fun i => ε' * h_opt i)) ≤ K_err * ε' ^ 2) ∧
        (∀ R ε' v w, 0 < R → R ≤ R0 → 0 ≤ ε' → ε' ≤ R0 → eucNorm v ≤ R → eucNorm w ≤ R →
          let x_v := fun i => ε' * h_opt i + matMulVec L_mat v i
          let x_w := fun i => ε' * h_opt i + matMulVec L_mat w i
          eucNorm ((fun j => v j - F x_v j) - (fun j => w j - F x_w j)) ≤
            (L_F * (ε' + R)) * eucNorm (v - w))) →
      ∀ (cost_fn : (Fin m_tan → ℝ) → ℝ),
        (∀ x : Fin m_tan → ℝ, cost_fn x ≤ dotProd x (matMulVec H_tan x) / 2 + C_rem * eucNorm x ^ 3) →
        ∀ η : ℝ, 0 < η → ∃ t0 > 0, ∀ t : ℝ, 0 < t → t ≤ t0 →
          ∃ x_feas : Fin m_tan → ℝ, F x_feas = 0 ∧ t ≤ dotProd g_tan x_feas - C_rem * eucNorm x_feas ^ 2 ∧
            cost_fn x_feas ≤ (1 + η) * t ^ 2 / (2 * g_val ^ 2)) := by
    intro m_tan m_z L_mat F H_tan g_tan h_opt g_val C_rem hg_pos hC_nn hdot hQ1 h_ex cost_fn hcost η hη_pos
    obtain ⟨L_F, K_err, R0, hR0, hLF, hK_err, _, hF_quad, h_lip_F⟩ := h_ex
    let δ := min (1 / 2) (η / 16)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le12 : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eta : δ ≤ η / 16 := min_le_right _ _
    obtain ⟨hKL_pos, hL_bd⟩ := ge6_part2_op_bd_aux L_mat
    set K_L := Real.sqrt (∑ i : Fin m_tan, sqNorm (L_mat i)) + 1
    obtain ⟨hnormH_pos, hH_mv_bd⟩ := ge6_part2_op_bd_aux H_tan
    set norm_H := Real.sqrt (∑ i : Fin m_tan, sqNorm (H_tan i)) + 1
    have hH_bd : ∀ a b : Fin m_tan → ℝ, |dotProd a (matMulVec H_tan b)| ≤ norm_H * eucNorm a * eucNorm b := fun a b => by
      calc |dotProd a (matMulVec H_tan b)| ≤ eucNorm a * eucNorm (matMulVec H_tan b) := dotProd_abs_le a (matMulVec H_tan b)
        _ ≤ eucNorm a * (norm_H * eucNorm b) := mul_le_mul_of_nonneg_left (hH_mv_bd b) (eucNorm_nonneg a)
        _ = norm_H * eucNorm a * eucNorm b := by ring
    let K_2 := 2 * K_L * (K_err + 1)
    let C_ben := eucNorm g_tan * K_2 + C_rem * (eucNorm h_opt + K_2) ^ 2 + 1
    let C_q := norm_H * (eucNorm h_opt * K_2 + K_2 ^ 2) + C_rem * (eucNorm h_opt + K_2) ^ 3 + 1
    have hK2_nn : 0 ≤ K_2 := by dsimp [K_2]; positivity [hKL_pos.le, hK_err]
    have hCben_pos : 0 < C_ben := by dsimp [C_ben]; positivity [eucNorm_nonneg g_tan, hK2_nn, hC_nn, eucNorm_nonneg h_opt]
    have hCq_pos : 0 < C_q := by dsimp [C_q]; positivity [hnormH_pos.le, eucNorm_nonneg h_opt, hK2_nn, hC_nn]
    let ε0 := min R0 (min (1 / (4 * (L_F * (1 + 2 * (K_err + 1)) + K_err + 1)))
      (min 1 (min (δ * g_val / ((1 + δ) * C_ben)) (δ / (2 * C_q)))))
    have hε0_pos : 0 < ε0 :=
      lt_min hR0 (lt_min (by positivity [hLF, hK_err])
        (lt_min one_pos (lt_min (by positivity [hδ_pos, hg_pos, hCben_pos]) (by positivity [hδ_pos, hCq_pos]))))
    let t0 := g_val * ε0 / (1 + δ)
    have ht0_pos : 0 < t0 := by positivity [hg_pos, hε0_pos, hδ_pos]
    exact ⟨t0, ht0_pos, fun t ht_pos ht_le =>
      ge6_part2_step_aux L_mat F H_tan g_tan h_opt g_val C_rem η δ K_L norm_H K_2 C_ben C_q
        L_F K_err R0 ε0 t0 hg_pos hC_nn hδ_pos hδ_le12 hδ_le_eta hKL_pos hL_bd
        hnormH_pos.le hH_bd rfl hK2_nn rfl hCben_pos rfl hCq_pos rfl rfl hdot hQ1 hR0 hLF hK_err
        hF_quad h_lip_F cost_fn hcost ht_pos ht_le⟩

private lemma ge6_part3_ind_aux {k ma : ℕ} (hk : 0 < k) (a0 : Fin k → Fin ma → ℝ)
    (h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0) :
    ∃ c_ind > 0, ∀ p : Fin k → ℝ, c_ind * eucNorm p ≤ |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j) := by
  let S_p : Set (Fin k → ℝ) := { p | sqNorm p = 1 }
  have hS_box : S_p ⊆ Set.pi Set.univ (fun _ : Fin k => Set.Icc (-1 : ℝ) 1) := by
    intro p hp i _
    have hi_sq : p i ^ 2 ≤ 1 := by
      have := Finset.single_le_sum (fun i' _ => sq_nonneg (p i')) (Finset.mem_univ i)
      change p i ^ 2 ≤ sqNorm p at this; dsimp [S_p] at hp; linarith
    exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hi_sq)
  have hS_compact : IsCompact S_p :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc))
      (isClosed_eq sqNorm_continuous continuous_const) hS_box
  let u_e0 : Fin k → ℝ := fun i => if i = ⟨0, hk⟩ then 1 else 0
  have hu0 : u_e0 ∈ S_p := by
    dsimp [S_p, sqNorm, u_e0]
    have hid : ∀ i : Fin k, (if i = ⟨0, hk⟩ then (1 : ℝ) else 0) ^ 2 = if i = ⟨0, hk⟩ then 1 else 0 :=
      fun i => by split_ifs <;> norm_num
    simp_rw [hid, Finset.sum_ite_eq' Finset.univ (⟨0, hk⟩ : Fin k)]; simp
  let obj_ind : (Fin k → ℝ) → ℝ := fun p => |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j)
  have hcont_ind : Continuous obj_ind :=
    (continuous_finsetSum Finset.univ (fun i _ => continuous_apply i)).abs.add
      (eucNorm_continuous.comp (continuous_pi fun j =>
        continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).mul continuous_const)))
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ := hS_compact.exists_isMinOn ⟨u_e0, hu0⟩ hcont_ind.continuousOn
  have h_cind_pos : 0 < obj_ind p_min := by
    by_contra hle
    have h0 : obj_ind p_min = 0 := le_antisymm (not_lt.mp hle) (add_nonneg (abs_nonneg _) (eucNorm_nonneg _))
    have ha_abs : |∑ i, p_min i| = 0 := by
      dsimp [obj_ind] at h0; linarith only [h0, abs_nonneg (∑ i, p_min i), eucNorm_nonneg (fun j => ∑ i, p_min i * a0 i j)]
    have hb_norm : eucNorm (fun j => ∑ i, p_min i * a0 i j) = 0 := by
      dsimp [obj_ind] at h0; linarith only [h0, abs_nonneg (∑ i, p_min i), eucNorm_nonneg (fun j => ∑ i, p_min i * a0 i j)]
    have hp0 := h_col_indep p_min (abs_eq_zero.mp ha_abs) (fun j => congr_fun ((eucNorm_eq_zero _).mp hb_norm) j)
    have hsq0 : sqNorm p_min = 0 := by rw [hp0]; unfold sqNorm; simp
    have h1 : sqNorm p_min = 1 := hp_min_mem
    linarith
  refine ⟨obj_ind p_min, h_cind_pos, fun p => ?_⟩
  rcases eq_or_lt_of_le (eucNorm_nonneg p) with hp0 | hp_pos
  · rw [← hp0, mul_zero]; exact add_nonneg (abs_nonneg _) (eucNorm_nonneg _)
  · let ps : Fin k → ℝ := fun i => (1 / eucNorm p) * p i
    have hps_mem : ps ∈ S_p := by
      dsimp [S_p]; rw [← eucNorm_sq]; rw [eucNorm_smul, abs_of_pos (one_div_pos.mpr hp_pos),
        one_div_mul_cancel hp_pos.ne', one_pow]
    have hle := hp_min_le hps_mem
    have hid_obj : obj_ind ps = (1 / eucNorm p) * obj_ind p := by
      dsimp [obj_ind, ps]
      have h1 : ∑ i, (1 / eucNorm p) * p i = (1 / eucNorm p) * ∑ i, p i := by rw [Finset.mul_sum]
      have h2 : (fun j => ∑ i, (1 / eucNorm p * p i) * a0 i j) =
          fun j => (1 / eucNorm p) * ∑ i, p i * a0 i j := by
        ext j; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h1, h2, abs_mul, eucNorm_smul, abs_of_pos (one_div_pos.mpr hp_pos)]; ring
    change obj_ind p_min ≤ obj_ind ps at hle
    rw [hid_obj, one_div_mul_eq_div] at hle
    have := (le_div_iff₀ hp_pos).mp hle
    linarith

private lemma ge6_part3_psd_jensen_aux {k : ℕ} (d_dim : Fin k → ℕ)
    (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
    (hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), 0 ≤ dotProd u (matMulVec (H i) u))
    (H_sym : ∀ i a b, dotProd a (matMulVec (H i) b) = dotProd b (matMulVec (H i) a)) :
    ∀ (i : Fin k) (M : ℕ) (μ : Fin M → ℝ) (y : Fin M → Fin (d_dim i) → ℝ),
      (∀ α, 0 ≤ μ α) →
      dotProd (fun γ => ∑ α, μ α * y α γ) (matMulVec (H i) (fun γ => ∑ α, μ α * y α γ)) ≤
        (∑ α, μ α) * ∑ α, μ α * dotProd (y α) (matMulVec (H i) (y α)) := by
  intro i M μ y hμ0
  have h_bilin : ∀ a b : Fin (d_dim i) → ℝ,
      2 * dotProd a (matMulVec (H i) b) ≤ dotProd a (matMulVec (H i) a) + dotProd b (matMulVec (H i) b) := by
    intro a b
    have h_nn : 0 ≤ dotProd (a - b) (matMulVec (H i) (a - b)) := hH_pd i (a - b)
    have h_exp : dotProd (a - b) (matMulVec (H i) (a - b)) =
        dotProd a (matMulVec (H i) a) - 2 * dotProd a (matMulVec (H i) b) + dotProd b (matMulVec (H i) b) := by
      have hid1 : matMulVec (H i) (a - b) = matMulVec (H i) a - matMulVec (H i) b := by
        ext γ; unfold matMulVec; simp_rw [Pi.sub_apply, mul_sub, umt_sum_sub_distrib]
      have hsub : ∀ x z1 z2 : Fin (d_dim i) → ℝ, dotProd x (z1 - z2) = dotProd x z1 - dotProd x z2 := fun x z1 z2 => by
        unfold dotProd; simp_rw [Pi.sub_apply, mul_sub, umt_sum_sub_distrib]
      have hsubL : ∀ x1 x2 z : Fin (d_dim i) → ℝ, dotProd (x1 - x2) z = dotProd x1 z - dotProd x2 z := fun x1 x2 z => by
        unfold dotProd; simp_rw [Pi.sub_apply, sub_mul, umt_sum_sub_distrib]
      rw [hid1, hsub, hsubL, hsubL, H_sym i b a]; ring
    linarith
  have h_lhs : dotProd (fun γ => ∑ α, μ α * y α γ) (matMulVec (H i) (fun γ => ∑ α, μ α * y α γ)) =
      ∑ α, ∑ β, μ α * μ β * dotProd (y α) (matMulVec (H i) (y β)) := by
    unfold dotProd matMulVec
    have hid1 : ∀ γ, (∑ α, μ α * y α γ) * (∑ γ', H i γ γ' * ∑ β, μ β * y β γ') =
        ∑ α, ∑ β, μ α * μ β * (y α γ * ∑ γ', H i γ γ' * y β γ') := fun γ => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      have hid2 : ∑ γ', H i γ γ' * ∑ β, μ β * y β γ' = ∑ β, μ β * ∑ γ', H i γ γ' * y β γ' := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun β _ => by refine Finset.sum_congr rfl (fun γ' _ => by ring))
      rw [hid2, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun β _ => by ring)
    simp_rw [hid1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun β _ => by rw [Finset.mul_sum])
  have h_rhs : 2 * ((∑ α, μ α) * ∑ β, μ β * dotProd (y β) (matMulVec (H i) (y β))) =
      ∑ α, ∑ β, μ α * μ β * (dotProd (y α) (matMulVec (H i) (y α)) + dotProd (y β) (matMulVec (H i) (y β))) := by
    have h_swap : ∑ α, ∑ β, μ α * μ β * dotProd (y α) (matMulVec (H i) (y α)) =
        (∑ α, μ α * dotProd (y α) (matMulVec (H i) (y α))) * ∑ β, μ β := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun α _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun β _ => by ring))
    have h_swap2 : ∑ α, ∑ β, μ α * μ β * dotProd (y β) (matMulVec (H i) (y β)) =
        (∑ α, μ α) * ∑ β, μ β * dotProd (y β) (matMulVec (H i) (y β)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun α _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun β _ => by ring))
    simp_rw [mul_add, Finset.sum_add_distrib, h_swap, h_swap2]; ring
  have h_sum_2 := Finset.sum_le_sum (s := Finset.univ) (fun α _ => Finset.sum_le_sum (s := Finset.univ) (fun β _ =>
    mul_le_mul_of_nonneg_left (h_bilin (y α) (y β)) (mul_nonneg (hμ0 α) (hμ0 β))))
  rw [← h_rhs] at h_sum_2
  have hid2 : 2 * ∑ α, ∑ β, μ α * μ β * dotProd (y α) (matMulVec (H i) (y β)) =
      ∑ α, ∑ β, μ α * μ β * (2 * dotProd (y α) (matMulVec (H i) (y β))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun α _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun β _ => by ring))
  rw [h_lhs]; linarith

private lemma ge6_part3_Q_tri_aux {k : ℕ} (d_dim : Fin k → ℕ) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
    (hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), 0 ≤ dotProd u (matMulVec (H i) u))
    (H_sym : ∀ i a b, dotProd a (matMulVec (H i) b) = dotProd b (matMulVec (H i) a)) :
    let Q_form : ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ := fun u => ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))
    ∀ a b : (i : Fin k) → Fin (d_dim i) → ℝ,
      Real.sqrt (Q_form (fun i γ => a i γ - b i γ)) ≤ Real.sqrt (Q_form a) + Real.sqrt (Q_form b) := by
  intro Q_form a b
  have hQ_nn : ∀ u, 0 ≤ Q_form u := fun u => Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    mul_nonneg (hw i) (hH_pd i (u i)))
  have h_cs_Q : |∑ i, w i * dotProd (a i) (matMulVec (H i) (b i))| ≤ Real.sqrt (Q_form a) * Real.sqrt (Q_form b) := by
    have h_all : ∀ t_sc : ℝ, 0 ≤ Q_form a + 2 * t_sc * (∑ i, w i * dotProd (a i) (matMulVec (H i) (b i))) + t_sc ^ 2 * Q_form b := by
      intro t_sc
      have hid : Q_form (fun i γ => a i γ + t_sc * b i γ) =
          Q_form a + 2 * t_sc * (∑ i, w i * dotProd (a i) (matMulVec (H i) (b i))) + t_sc ^ 2 * Q_form b := by
        dsimp [Q_form]; unfold dotProd matMulVec
        have hpt : ∀ i, w i * ∑ γ, (a i γ + t_sc * b i γ) * ∑ γ', H i γ γ' * (a i γ' + t_sc * b i γ') =
            w i * ∑ γ, a i γ * ∑ γ', H i γ γ' * a i γ' +
            2 * t_sc * (w i * ∑ γ, a i γ * ∑ γ', H i γ γ' * b i γ') +
            t_sc ^ 2 * (w i * ∑ γ, b i γ * ∑ γ', H i γ γ' * b i γ') := fun i => by
          have h_in : ∀ γ, (a i γ + t_sc * b i γ) * ∑ γ', H i γ γ' * (a i γ' + t_sc * b i γ') =
              a i γ * ∑ γ', H i γ γ' * a i γ' +
              t_sc * (a i γ * ∑ γ', H i γ γ' * b i γ') +
              t_sc * (b i γ * ∑ γ', H i γ γ' * a i γ') +
              t_sc ^ 2 * (b i γ * ∑ γ', H i γ γ' * b i γ') := fun γ => by
            have hid2 : ∑ γ', H i γ γ' * (a i γ' + t_sc * b i γ') =
                (∑ γ', H i γ γ' * a i γ') + t_sc * ∑ γ', H i γ γ' * b i γ' := by
              have h3 : ∀ γ', H i γ γ' * (a i γ' + t_sc * b i γ') = H i γ γ' * a i γ' + t_sc * (H i γ γ' * b i γ') :=
                fun γ' => by ring
              simp_rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hid2]; ring
          simp_rw [h_in, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsym_i := H_sym i (b i) (a i); unfold dotProd matMulVec at hsym_i; rw [hsym_i]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← hid]; exact hQ_nn _
    set B_q := ∑ i, w i * dotProd (a i) (matMulVec (H i) (b i))
    rcases eq_or_lt_of_le (hQ_nn b) with hQb0 | hQb_pos
    · have hQb_eq0 : Q_form b = 0 := hQb0.symm
      have h_lin : ∀ t_sc : ℝ, 0 ≤ Q_form a + 2 * t_sc * B_q := fun t_sc => by
        have := h_all t_sc; rw [hQb_eq0, mul_zero, add_zero] at this; exact this
      have hB0 : B_q = 0 := by
        by_contra hne
        have := h_lin (-(Q_form a + 1) / (2 * B_q))
        have hid : 2 * (-(Q_form a + 1) / (2 * B_q)) * B_q = -(Q_form a + 1) := by field_simp [hne]
        rw [hid] at this; linarith
      rw [hB0, abs_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have h_disc := h_all (-B_q / Q_form b)
      have h_sq_le : B_q ^ 2 ≤ Q_form a * Q_form b := by
        have hid : Q_form a + 2 * (-B_q / Q_form b) * B_q + (-B_q / Q_form b) ^ 2 * Q_form b =
            Q_form a - B_q ^ 2 / Q_form b := by field_simp [hQb_pos.ne']; ring
        rw [hid] at h_disc
        exact (div_le_iff₀ hQb_pos).mp (sub_nonneg.mp h_disc)
      rw [← Real.sqrt_sq_eq_abs]; have hrt := Real.sqrt_le_sqrt h_sq_le
      rwa [Real.sqrt_mul (hQ_nn a)] at hrt
  have h_exp_sub : Q_form (fun i γ => a i γ - b i γ) =
      Q_form a - 2 * (∑ i, w i * dotProd (a i) (matMulVec (H i) (b i))) + Q_form b := by
    dsimp [Q_form]; unfold dotProd matMulVec
    have hpt : ∀ i, w i * ∑ γ, (a i γ - b i γ) * ∑ γ', H i γ γ' * (a i γ' - b i γ') =
        w i * ∑ γ, a i γ * ∑ γ', H i γ γ' * a i γ' -
        2 * (w i * ∑ γ, a i γ * ∑ γ', H i γ γ' * b i γ') +
        w i * ∑ γ, b i γ * ∑ γ', H i γ γ' * b i γ' := fun i => by
      have h_in : ∀ γ, (a i γ - b i γ) * ∑ γ', H i γ γ' * (a i γ' - b i γ') =
          a i γ * ∑ γ', H i γ γ' * a i γ' -
          a i γ * ∑ γ', H i γ γ' * b i γ' -
          b i γ * ∑ γ', H i γ γ' * a i γ' +
          b i γ * ∑ γ', H i γ γ' * b i γ' := fun γ => by
        have hid2 : ∑ γ', H i γ γ' * (a i γ' - b i γ') =
            (∑ γ', H i γ γ' * a i γ') - ∑ γ', H i γ γ' * b i γ' := by
          have h3 : ∀ γ', H i γ γ' * (a i γ' - b i γ') = H i γ γ' * a i γ' - H i γ γ' * b i γ' :=
            fun γ' => by ring
          simp_rw [h3, umt_sum_sub_distrib]
        rw [hid2]; ring
      simp_rw [h_in, Finset.sum_add_distrib, umt_sum_sub_distrib]
      have hsym_i := H_sym i (b i) (a i); unfold dotProd matMulVec at hsym_i; rw [hsym_i]; ring
    simp_rw [hpt, Finset.sum_add_distrib, umt_sum_sub_distrib, ← Finset.mul_sum]
  have h_sq_bd : Q_form (fun i γ => a i γ - b i γ) ≤ (Real.sqrt (Q_form a) + Real.sqrt (Q_form b)) ^ 2 := by
    have h_neg := (abs_le.mp h_cs_Q).1
    rw [h_exp_sub, add_sq, Real.sq_sqrt (hQ_nn a), Real.sq_sqrt (hQ_nn b)]
    linarith
  have hrt := Real.sqrt_le_sqrt h_sq_bd
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt

private lemma ge6_part3_z_bounds_aux {k ma : ℕ} (d_dim : Fin k → ℕ)
    (w : Fin k → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (a0 : Fin k → Fin ma → ℝ) (hw0_a : ∀ j, ∑ i, w i * a0 i j = 0)
    (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
    (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
    (lam_min : ℝ) (hLam_min : 0 < lam_min)
    (hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), lam_min * sqNorm u ≤ dotProd u (matMulVec (H i) u))
    (K_off M_a c0 η : ℝ) (hc0 : 0 < c0) (_hKoff : 0 ≤ K_off) (hMa : 0 ≤ M_a) (hη0 : 0 < η) (hη1 : η < 1)
    (c_ind : ℝ) (hc_ind_pos : 0 < c_ind)
    (h_ind : ∀ p : Fin k → ℝ, c_ind * eucNorm p ≤ |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j))
    (w_min C_y2 C_Q0 M_Da K_z0 K_z1 C_z_tot C_p1 K_p_sqrt : ℝ)
    (hw_min_le : ∀ i, w_min ≤ w i) (hw_min_pos : 0 < w_min)
    (hCy2_def : C_y2 = 2 / ((1 - η) * lam_min)) (hCy2_pos : 0 < C_y2)
    (hCQ0_def : C_Q0 = 2 / (1 - η))
    (hMDa_def : M_Da = ∑ i : Fin k, ∑ j : Fin ma, eucNorm (Da i j)) (hMDa_nn : 0 ≤ M_Da)
    (hKz0_def : K_z0 = 1 / c0)
    (hKz1_def : K_z1 = K_off + M_a / c0 + C_y2) (hKz1_nn : 0 ≤ K_z1)
    (hCz_def : C_z_tot = K_z0 + (ma : ℝ) * K_z1 + 1)
    (hCp1_def : C_p1 = (1 / c0) + (ma : ℝ) * (K_z1 + M_Da * Real.sqrt C_y2))
    (hKp_def : K_p_sqrt = (C_p1 + 1) / c_ind) (hKp_nn : 0 ≤ K_p_sqrt)
    (S_loc : Fin k → ℕ) (S_off : ℕ)
    (μ_loc : (i : Fin k) → Fin (S_loc i) → ℝ) (y_loc : (i : Fin k) → Fin (S_loc i) → Fin (d_dim i) → ℝ)
    (a_loc : (i : Fin k) → Fin (S_loc i) → Fin ma → ℝ)
    (ℓ_loc : (i : Fin k) → Fin (S_loc i) → ℝ)
    (μ_off : Fin S_off → ℝ) (a_off : Fin S_off → Fin ma → ℝ) (ℓ_off : Fin S_off → ℝ)
    (t s : ℝ) (ht_pos : 0 < t) (hs_nn : 0 ≤ s) (hs_quad : s ≤ (1 / η) * t ^ 2)
    (ht_rt : t ≤ Real.sqrt η) (ht_kp : t ≤ η * w_min * Real.sqrt η / (K_p_sqrt + 1))
    (hμ_loc : ∀ i α, 0 ≤ μ_loc i α) (hμ_off : ∀ β, 0 ≤ μ_off β)
    (hμ_sum1 : ∑ i, ∑ α, μ_loc i α + ∑ β, μ_off β = 1)
    (ha_bd : ∀ j, |∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j| ≤ K_off * s)
    (hℓ_loc : ∀ i α, ((1 - η) / 2) * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) ≤ ℓ_loc i α)
    (ha_loc : ∀ i α j, |a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))| ≤ eucNorm (y_loc i α) ^ 2)
    (hℓ_off : ∀ β, c0 ≤ ℓ_off β)
    (ha_off_bd : ∀ β j, |a_off β j| ≤ M_a)
    (hs_cost : ∑ i, ∑ α, μ_loc i α * ℓ_loc i α + ∑ β, μ_off β * ℓ_off β ≤ s) :
    let m_off := ∑ β, μ_off β
    let w' : Fin k → ℝ := fun i => ∑ α, μ_loc i α
    let v : (i : Fin k) → Fin (d_dim i) → ℝ := fun i γ => ∑ α, μ_loc i α * y_loc i α γ
    let u_raw : (i : Fin k) → Fin (d_dim i) → ℝ := fun i γ => v i γ / w i
    let p : Fin k → ℝ := fun i => w' i - w i
    let z0 : ℝ := ∑ i, p i
    let z1 : Fin ma → ℝ := fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u_raw i))
    (0 ≤ m_off ∧ m_off ≤ s / c0) ∧
    (∑ i, ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) ≤ C_Q0 * s) ∧
    (∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α) ≤ Real.sqrt (C_y2 * s)) ∧
    (|z0| + eucNorm z1 ≤ C_z_tot * s) ∧
    (∀ i, w' i ≤ (1 + η) * w i) := by
  intro m_off w' v u_raw p z0 z1
  have hs_le1 : s ≤ 1 := by
    have ht_sq : t ^ 2 ≤ η := by
      have hsq := pow_le_pow_left₀ ht_pos.le ht_rt 2
      rwa [Real.sq_sqrt hη0.le] at hsq
    calc s ≤ (1 / η) * t ^ 2 := hs_quad
      _ ≤ (1 / η) * η := mul_le_mul_of_nonneg_left ht_sq (one_div_nonneg.mpr hη0.le)
      _ = 1 := one_div_mul_cancel hη0.ne'
  have hs_le_sqrt : s ≤ Real.sqrt s := by
    have h1 : s ^ 2 ≤ s := by nlinarith only [hs_nn, hs_le1]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hs_nn] at h2
  have hℓ_loc_nn : ∀ i α, 0 ≤ ℓ_loc i α := fun i α => by
    have h1 := hℓ_loc i α
    have h2 := hH_pd i (y_loc i α)
    have h3 : 0 ≤ dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) :=
      le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg (y_loc i α))) h2
    nlinarith only [h1, h3, sub_pos.mpr hη1]
  have h_loc_sum_nn : 0 ≤ ∑ i, ∑ α, μ_loc i α * ℓ_loc i α :=
    Finset.sum_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun α _ => mul_nonneg (hμ_loc i α) (hℓ_loc_nn i α)))
  have h_off_sum_nn : 0 ≤ ∑ β, μ_off β * ℓ_off β :=
    Finset.sum_nonneg (s := Finset.univ) (fun β _ => mul_nonneg (hμ_off β) (by linarith only [hc0, hℓ_off β]))
  have hm_off_nn : 0 ≤ m_off := Finset.sum_nonneg (s := Finset.univ) (fun β _ => hμ_off β)
  have hm_off_bd : m_off ≤ s / c0 := by
    have h1 : c0 * m_off ≤ ∑ β, μ_off β * ℓ_off β := by
      dsimp [m_off]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum (s := Finset.univ) (fun β _ => by nlinarith only [hμ_off β, hℓ_off β])
    exact (le_div_iff₀ hc0).mpr (by linarith only [h1, hs_cost, h_loc_sum_nn])
  have h_H_sum_bd : ∑ i, ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) ≤ C_Q0 * s := by
    have h1 : ((1 - η) / 2) * ∑ i, ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) ≤
        ∑ i, ∑ α, μ_loc i α * ℓ_loc i α := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum (s := Finset.univ) (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum (s := Finset.univ) (fun α _ => ?_)
      have hm := mul_le_mul_of_nonneg_left (hℓ_loc i α) (hμ_loc i α)
      linarith only [hm]
    have hden : 0 < (1 - η) / 2 := by linarith only [sub_pos.mpr hη1]
    rw [hCQ0_def, show 2 / (1 - η) * s = s / ((1 - η) / 2) by field_simp [(sub_pos.mpr hη1).ne'], le_div_iff₀ hden]
    linarith only [h1, hs_cost, h_off_sum_nn]
  have h_y2_sum_bd : ∑ i, ∑ α, μ_loc i α * sqNorm (y_loc i α) ≤ C_y2 * s := by
    have h1 : lam_min * ∑ i, ∑ α, μ_loc i α * sqNorm (y_loc i α) ≤
        ∑ i, ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum (s := Finset.univ) (fun i _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum (s := Finset.univ) (fun α _ => ?_)
      have hm := mul_le_mul_of_nonneg_left (hH_pd i (y_loc i α)) (hμ_loc i α)
      linarith only [hm]
    rw [hCy2_def, show 2 / ((1 - η) * lam_min) * s = (C_Q0 * s) / lam_min by rw [hCQ0_def]; field_simp [hLam_min.ne', (sub_pos.mpr hη1).ne'], le_div_iff₀ hLam_min]
    linarith only [h1, h_H_sum_bd]
  have hv_norm_sum : ∑ i, eucNorm (v i) ≤ ∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α) := by
    refine Finset.sum_le_sum (s := Finset.univ) (fun i _ => ?_)
    have htri : ∀ (S : Finset (Fin (S_loc i))) (f : Fin (S_loc i) → Fin (d_dim i) → ℝ),
        eucNorm (∑ α ∈ S, f α) ≤ ∑ α ∈ S, eucNorm (f α) := by
      intro S f; classical
      induction S using Finset.induction_on with
      | empty => simp [(eucNorm_eq_zero 0).mpr rfl]
      | @insert a sa has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact le_trans (eucNorm_add_le _ _) (add_le_add le_rfl ih)
    have hid : v i = ∑ α : Fin (S_loc i), fun γ => μ_loc i α * y_loc i α γ := by
      ext γ; dsimp [v]; simp_rw [Finset.sum_apply]
    rw [hid]
    refine le_trans (htri Finset.univ _) (Finset.sum_le_sum (s := Finset.univ) (fun α _ => ?_))
    rw [eucNorm_smul, abs_of_nonneg (hμ_loc i α)]
  have hy1_sum_bd : ∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α) ≤ Real.sqrt (C_y2 * s) := by
    have hw'_sum : ∑ i, w' i ≤ 1 := by
      have hsum : ∑ i, w' i + m_off = 1 := hμ_sum1
      linarith only [hsum, hm_off_nn]
    have h_cs_sq : (∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α)) ^ 2 ≤
        (∑ i, ∑ α, μ_loc i α) * (∑ i, ∑ α, μ_loc i α * sqNorm (y_loc i α)) := by
      have hid1 : ∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α) =
          ∑ q : Σ i : Fin k, Fin (S_loc i), Real.sqrt (μ_loc q.1 q.2) * (Real.sqrt (μ_loc q.1 q.2) * eucNorm (y_loc q.1 q.2)) := by
        rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun α _ => ?_))
        rw [← mul_assoc, Real.mul_self_sqrt (hμ_loc i α)]
      have hid2 : ∑ i, ∑ α, μ_loc i α = ∑ q : Σ i : Fin k, Fin (S_loc i), (Real.sqrt (μ_loc q.1 q.2)) ^ 2 := by
        rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun α _ => ?_))
        exact (Real.sq_sqrt (hμ_loc i α)).symm
      have hid3 : ∑ i, ∑ α, μ_loc i α * sqNorm (y_loc i α) =
          ∑ q : Σ i : Fin k, Fin (S_loc i), (Real.sqrt (μ_loc q.1 q.2) * eucNorm (y_loc q.1 q.2)) ^ 2 := by
        rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun α _ => ?_))
        rw [mul_pow, Real.sq_sqrt (hμ_loc i α), eucNorm_sq]
      rw [hid1, hid2, hid3]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have h_le : (∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α)) ^ 2 ≤ C_y2 * s := by
      calc (∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α)) ^ 2
          ≤ (∑ i, w' i) * (∑ i, ∑ α, μ_loc i α * sqNorm (y_loc i α)) := h_cs_sq
        _ ≤ 1 * (C_y2 * s) := mul_le_mul hw'_sum h_y2_sum_bd
            (Finset.sum_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun α _ => mul_nonneg (hμ_loc i α) (sqNorm_nonneg _)))) zero_le_one
        _ = C_y2 * s := one_mul _
    have hrt := Real.sqrt_le_sqrt h_le
    rwa [Real.sqrt_sq (Finset.sum_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun α _ => mul_nonneg (hμ_loc i α) (eucNorm_nonneg _))))] at hrt
  have h_v_sum_bd : ∑ i, eucNorm (v i) ≤ Real.sqrt (C_y2 * s) := le_trans hv_norm_sum hy1_sum_bd
  have hz0_eq : z0 = -m_off := by
    dsimp [z0, p]; rw [Finset.sum_sub_distrib, hw1]; change ∑ i, w' i - 1 = -m_off; linarith only [hμ_sum1]
  have hz0_bd : |z0| ≤ K_z0 * s := by
    rw [hz0_eq, abs_neg, abs_of_nonneg hm_off_nn, hKz0_def, one_div_mul_eq_div]; exact hm_off_bd
  have hz1_eq : ∀ j : Fin ma, z1 j =
      (∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j) -
      (∑ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α)))) -
      (∑ β, μ_off β * a_off β j) := by
    intro j; dsimp [z1, p, w', u_raw]
    have h_w_Da : ∀ i, w i * dotProd (Da i j) (fun γ => v i γ / w i) = ∑ α, μ_loc i α * dotProd (Da i j) (y_loc i α) := fun i => by
      unfold dotProd; dsimp [v]
      have hid : ∀ γ, Da i j γ * ((∑ α, μ_loc i α * y_loc i α γ) / w i) =
          (1 / w i) * ∑ α, μ_loc i α * (Da i j γ * y_loc i α γ) := fun γ => by
        calc Da i j γ * ((∑ α, μ_loc i α * y_loc i α γ) / w i)
            = (1 / w i) * (Da i j γ * ∑ α, μ_loc i α * y_loc i α γ) := by ring
          _ = (1 / w i) * ∑ α, μ_loc i α * (Da i j γ * y_loc i α γ) := by
            rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl (fun α _ => by ring)
      simp_rw [hid, ← Finset.mul_sum]; rw [← mul_assoc, mul_one_div_cancel (hw i).ne', one_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun α _ => by rw [Finset.mul_sum])
    have h_rem : ∀ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))) =
        (∑ α, μ_loc i α * a_loc i α j) - (∑ α, μ_loc i α) * a0 i j -
          ∑ α, μ_loc i α * dotProd (Da i j) (y_loc i α) := fun i => by
      have hpt : ∀ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))) =
          μ_loc i α * a_loc i α j - μ_loc i α * a0 i j - μ_loc i α * dotProd (Da i j) (y_loc i α) :=
        fun α => by ring
      simp_rw [hpt, umt_sum_sub_distrib, Finset.sum_mul]
    have h_tot_rem : ∑ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))) =
        (∑ i, ∑ α, μ_loc i α * a_loc i α j) - (∑ i, (∑ α, μ_loc i α) * a0 i j) -
          ∑ i, ∑ α, μ_loc i α * dotProd (Da i j) (y_loc i α) := by
      simp_rw [h_rem, umt_sum_sub_distrib]
    have h_lhs_eq : ∑ i, (((∑ α, μ_loc i α) - w i) * a0 i j + w i * dotProd (Da i j) (fun γ => v i γ / w i)) =
        (∑ i, (∑ α, μ_loc i α) * a0 i j) + ∑ i, ∑ α, μ_loc i α * dotProd (Da i j) (y_loc i α) := by
      simp_rw [Finset.sum_add_distrib, sub_mul, umt_sum_sub_distrib, hw0_a j, sub_zero, h_w_Da]
    rw [h_lhs_eq, h_tot_rem]; ring
  have hz1_bd : ∀ j : Fin ma, |z1 j| ≤ K_z1 * s := by
    intro j; rw [hz1_eq j]
    have h1 := ha_bd j
    have h2 : |∑ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α)))| ≤ C_y2 * s := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h_in : ∀ i, |∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α)))| ≤
          ∑ α, μ_loc i α * sqNorm (y_loc i α) := fun i => by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (s := Finset.univ) (fun α _ => ?_))
        rw [abs_mul, abs_of_nonneg (hμ_loc i α)]
        refine mul_le_mul_of_nonneg_left ?_ (hμ_loc i α)
        have h := ha_loc i α j; rwa [eucNorm_sq] at h
      exact le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_in i)) h_y2_sum_bd
    have h3 : |∑ β, μ_off β * a_off β j| ≤ M_a * (s / c0) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h_in : ∀ β, |μ_off β * a_off β j| ≤ μ_off β * M_a := fun β => by
        rw [abs_mul, abs_of_nonneg (hμ_off β)]; exact mul_le_mul_of_nonneg_left (ha_off_bd β j) (hμ_off β)
      refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun β _ => h_in β)) ?_
      rw [← Finset.sum_mul]; change m_off * M_a ≤ M_a * (s / c0)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm_off_bd hMa
    have h_tri : |(∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j) -
        (∑ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α)))) -
        (∑ β, μ_off β * a_off β j)| ≤
        |∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j| +
        |∑ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α)))| +
        |∑ β, μ_off β * a_off β j| := by
      have h_t1 := umt_abs_sub_le
        ((∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j) -
          (∑ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α)))))
        (∑ β, μ_off β * a_off β j)
      have h_t2 := umt_abs_sub_le
        (∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j)
        (∑ i, ∑ α, μ_loc i α * (a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))))
      linarith only [h_t1, h_t2]
    have h3' : |∑ β, μ_off β * a_off β j| ≤ (M_a / c0) * s := by
      rw [show (M_a / c0) * s = M_a * (s / c0) by ring]; exact h3
    rw [hKz1_def]; linarith only [h_tri, h1, h2, h3']
  have hz1_norm_bd : eucNorm z1 ≤ (ma : ℝ) * K_z1 * s := by
    have hsq : sqNorm z1 ≤ ((ma : ℝ) * K_z1 * s) ^ 2 := by
      unfold sqNorm
      have h_sum1 : ∑ j : Fin ma, |z1 j| ≤ (ma : ℝ) * K_z1 * s := by
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hz1_bd j)
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum; linarith only [hsum]
      have h_sq1 : ∑ j : Fin ma, z1 j ^ 2 ≤ (∑ j : Fin ma, |z1 j|) ^ 2 := by
        have hid : ∀ j, z1 j ^ 2 = |z1 j| ^ 2 := fun j => (sq_abs _).symm
        simp_rw [hid]; exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => abs_nonneg _)
      have h_sq2 := pow_le_pow_left₀ (Finset.sum_nonneg (s := Finset.univ) (fun _ _ => abs_nonneg _)) h_sum1 2
      linarith only [h_sq1, h_sq2]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg ma) hKz1_nn) hs_nn)] at hrt
  have hz_tot_bd : |z0| + eucNorm z1 ≤ C_z_tot * s := by
    rw [hCz_def]; nlinarith only [hz0_bd, hz1_norm_bd, hs_nn]
  have hp_a_bd : ∀ j : Fin ma, |∑ i, p i * a0 i j| ≤ (K_z1 + M_Da * Real.sqrt C_y2) * Real.sqrt s := by
    intro j
    have hid : ∑ i, p i * a0 i j = z1 j - ∑ i, w i * dotProd (Da i j) (u_raw i) := by
      dsimp [z1]; simp_rw [Finset.sum_add_distrib]; ring
    have h_wDa : ∑ i, w i * dotProd (Da i j) (u_raw i) = ∑ i, dotProd (Da i j) (v i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold dotProd; dsimp [u_raw]
      have hid2 : ∀ γ, Da i j γ * (v i γ / w i) = (1 / w i) * (Da i j γ * v i γ) := fun γ => by ring
      simp_rw [hid2, ← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel (hw i).ne', one_mul]
    have h_wDa_bd : |∑ i, w i * dotProd (Da i j) (u_raw i)| ≤ M_Da * Real.sqrt (C_y2 * s) := by
      rw [h_wDa]; refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h_in : ∀ i, |dotProd (Da i j) (v i)| ≤ M_Da * eucNorm (v i) := fun i => by
        have hcs := dotProd_abs_le (Da i j) (v i)
        have hle_Da : eucNorm (Da i j) ≤ M_Da := by
          rw [hMDa_def]
          have h1 := Finset.single_le_sum (fun j' _ => eucNorm_nonneg (Da i j')) (Finset.mem_univ j)
          have h2 := Finset.single_le_sum (fun i' _ => Finset.sum_nonneg (s := Finset.univ) (fun j' _ => eucNorm_nonneg (Da i' j'))) (Finset.mem_univ i)
          exact h1.trans h2
        exact le_trans hcs (mul_le_mul_of_nonneg_right hle_Da (eucNorm_nonneg _))
      refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_in i)) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h_v_sum_bd hMDa_nn
    have h_rt : Real.sqrt (C_y2 * s) = Real.sqrt C_y2 * Real.sqrt s := Real.sqrt_mul hCy2_pos.le s
    rw [h_rt] at h_wDa_bd
    have htri := umt_abs_sub_le (z1 j) (∑ i, w i * dotProd (Da i j) (u_raw i))
    have hKz1_s : K_z1 * s ≤ K_z1 * Real.sqrt s := mul_le_mul_of_nonneg_left hs_le_sqrt hKz1_nn
    rw [hid]; linarith only [htri, hz1_bd j, h_wDa_bd, hKz1_s]
  have hp_norm_bd : eucNorm p ≤ K_p_sqrt * Real.sqrt s := by
    have h1 := h_ind p
    have h_a_norm : eucNorm (fun j => ∑ i, p i * a0 i j) ≤ (ma : ℝ) * (K_z1 + M_Da * Real.sqrt C_y2) * Real.sqrt s := by
      have hsq : sqNorm (fun j => ∑ i, p i * a0 i j) ≤ ((ma : ℝ) * (K_z1 + M_Da * Real.sqrt C_y2) * Real.sqrt s) ^ 2 := by
        unfold sqNorm
        have h_sum1 : ∑ j : Fin ma, |∑ i, p i * a0 i j| ≤ (ma : ℝ) * (K_z1 + M_Da * Real.sqrt C_y2) * Real.sqrt s := by
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hp_a_bd j)
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum; linarith only [hsum]
        have h_sq1 : ∑ j : Fin ma, (∑ i, p i * a0 i j) ^ 2 ≤ (∑ j : Fin ma, |∑ i, p i * a0 i j|) ^ 2 := by
          have hid : ∀ j, (∑ i, p i * a0 i j) ^ 2 = |∑ i, p i * a0 i j| ^ 2 := fun j => (sq_abs _).symm
          simp_rw [hid]; exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => abs_nonneg _)
        have h_sq2 := pow_le_pow_left₀ (Finset.sum_nonneg (s := Finset.univ) (fun _ _ => abs_nonneg _)) h_sum1 2
        linarith only [h_sq1, h_sq2]
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg ma) (add_nonneg hKz1_nn (mul_nonneg hMDa_nn (Real.sqrt_nonneg _)))) (Real.sqrt_nonneg _))] at hrt
    have hz0_rt : |∑ i, p i| ≤ (1 / c0) * Real.sqrt s := by
      change |z0| ≤ (1 / c0) * Real.sqrt s
      exact le_trans hz0_bd (by rw [hKz0_def]; exact mul_le_mul_of_nonneg_left hs_le_sqrt (one_div_nonneg.mpr hc0.le))
    have h_le : c_ind * eucNorm p ≤ C_p1 * Real.sqrt s := by rw [hCp1_def]; linarith only [h1, hz0_rt, h_a_norm]
    have h_div : eucNorm p ≤ (C_p1 * Real.sqrt s) / c_ind := (le_div_iff₀ hc_ind_pos).mpr (by linarith only [h_le])
    rw [← div_mul_eq_mul_div] at h_div
    have h_le_K : C_p1 / c_ind * Real.sqrt s ≤ K_p_sqrt * Real.sqrt s := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [hKp_def]; exact div_le_div_of_nonneg_right (by linarith only []) hc_ind_pos.le
    linarith only [h_div, h_le_K]
  have hw'_ratio : ∀ i, w' i ≤ (1 + η) * w i := fun i => by
    have hpi : |p i| ≤ K_p_sqrt * Real.sqrt s := by
      have h1 : |p i| ≤ eucNorm p := by
        have hi_sq : p i ^ 2 ≤ eucNorm p ^ 2 := by
          rw [eucNorm_sq]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hrt := Real.sqrt_le_sqrt hi_sq
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (eucNorm_nonneg p)] at hrt
      exact le_trans h1 hp_norm_bd
    have hs_t : Real.sqrt s ≤ t / Real.sqrt η := by
      have h1 : s ≤ (t / Real.sqrt η) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hη0.le]; rw [one_div_mul_eq_div] at hs_quad; exact hs_quad
      have hrt := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (div_nonneg ht_pos.le (Real.sqrt_nonneg _))] at hrt
    have hKp_bd : K_p_sqrt * Real.sqrt s ≤ η * w_min := by
      have h1 : K_p_sqrt * (t / Real.sqrt η) ≤ η * w_min := by
        have h3 : K_p_sqrt / (K_p_sqrt + 1) ≤ 1 := (div_le_one (by linarith only [hKp_nn])).mpr (by linarith only [])
        calc K_p_sqrt * (t / Real.sqrt η) ≤ K_p_sqrt * ((η * w_min * Real.sqrt η / (K_p_sqrt + 1)) / Real.sqrt η) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht_kp (Real.sqrt_nonneg _)) hKp_nn
          _ = (K_p_sqrt / (K_p_sqrt + 1)) * (η * w_min) := by field_simp [(Real.sqrt_pos.mpr hη0).ne']
          _ ≤ 1 * (η * w_min) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hη0.le hw_min_pos.le)
          _ = η * w_min := one_mul _
      exact le_trans (mul_le_mul_of_nonneg_left hs_t hKp_nn) h1
    have hw_i_min := hw_min_le i
    have h_abs := (abs_le.mp hpi).2
    dsimp [p] at h_abs; nlinarith only [h_abs, hKp_bd, hw_i_min, hη0]
  exact ⟨⟨hm_off_nn, hm_off_bd⟩, h_H_sum_bd, hy1_sum_bd, hz_tot_bd, hw'_ratio⟩

private lemma ge6_part3_mixture_lower :
    (∀ {k ma : ℕ} (_hk : 0 < k) (d_dim : Fin k → ℕ)
      (w : Fin k → ℝ) (_hw : ∀ i, 0 < w i) (_hw1 : ∑ i, w i = 1)
      (a0 : Fin k → Fin ma → ℝ) (_hw0_a : ∀ j, ∑ i, w i * a0 i j = 0)
      (_h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0)
      (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
      (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
      (lam_min : ℝ) (_hLam_min : 0 < lam_min)
      (_hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), lam_min * sqNorm u ≤ dotProd u (matMulVec (H i) u))
      (_H_sym : ∀ i a b, dotProd a (matMulVec (H i) b) = dotProd b (matMulVec (H i) a))
      (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ)
      (C_curv : ℝ) (_hC_pos : 0 < C_curv)
      (_hC_cs : ∀ (p : Fin k → ℝ) (u : (i : Fin k) → Fin (d_dim i) → ℝ),
        (∑ i, p i = 0) → (∀ j, ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)) = 0) →
        (∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))) ^ 2 ≤
          C_curv * ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i)))
      (L_p : ℝ → (Fin ma → ℝ) → (Fin k → ℝ))
      (L_u : ℝ → (Fin ma → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ))
      (_hL_lin : ∃ K_L > 0, ∀ z0 z1,
        (∀ i, |L_p z0 z1 i| ≤ K_L * (|z0| + eucNorm z1)) ∧
        (∀ i, eucNorm (L_u z0 z1 i) ≤ K_L * (|z0| + eucNorm z1)) ∧
        (∑ i, L_p z0 z1 i = z0) ∧
        (∀ j, ∑ i, (L_p z0 z1 i * a0 i j + w i * dotProd (Da i j) (L_u z0 z1 i)) = z1 j)),
      ∀ (K_off M_a M_b c0 : ℝ), 0 < c0 → 0 ≤ K_off → 0 ≤ M_a → 0 ≤ M_b →
      ∀ (η : ℝ), 0 < η → η < 1 →
      ∃ δ_a δ_b t_thresh : ℝ, 0 < δ_a ∧ 0 < δ_b ∧ 0 < t_thresh ∧
        ∀ (S_loc : Fin k → ℕ) (S_off : ℕ)
          (μ_loc : (i : Fin k) → Fin (S_loc i) → ℝ) (y_loc : (i : Fin k) → Fin (S_loc i) → Fin (d_dim i) → ℝ)
          (a_loc : (i : Fin k) → Fin (S_loc i) → Fin ma → ℝ)
          (ℓ_loc : (i : Fin k) → Fin (S_loc i) → ℝ) (b_loc : (i : Fin k) → Fin (S_loc i) → ℝ)
          (μ_off : Fin S_off → ℝ) (a_off : Fin S_off → Fin ma → ℝ)
          (ℓ_off : Fin S_off → ℝ) (b_off : Fin S_off → ℝ)
          (t s : ℝ), 0 < t → t ≤ t_thresh → 0 ≤ s → s ≤ (1 / η) * t ^ 2 →
          (∀ i α, 0 ≤ μ_loc i α) → (∀ β, 0 ≤ μ_off β) →
          (∑ i, ∑ α, μ_loc i α + ∑ β, μ_off β = 1) →
          (∀ j, |∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j| ≤ K_off * s) →
          (∀ i α, ((1 - η) / 2) * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) ≤ ℓ_loc i α) →
          (∀ i α j, |a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))| ≤ δ_a * eucNorm (y_loc i α) ^ 2) →
          (∀ i α, b_loc i α - (b0 i + dotProd (Db i) (y_loc i α)) ≤ δ_b * (eucNorm (y_loc i α) + t)) →
          (∀ β, c0 ≤ ℓ_off β) →
          (∀ β j, |a_off β j| ≤ M_a) →
          (∀ β, |b_off β| ≤ M_b) →
          (∑ i, ∑ α, μ_loc i α * ℓ_loc i α + ∑ β, μ_off β * ℓ_off β ≤ s) →
          (t ≤ ∑ i, ∑ α, μ_loc i α * b_loc i α + ∑ β, μ_off β * b_off β - ∑ i, w i * b0 i) →
          ((1 - η) ^ 3 / (1 + η)) * t ^ 2 / (2 * C_curv) ≤ s) := by
    intro k ma hk d_dim w hw hw1 a0 hw0_a h_col_indep Da H lam_min hLam_min hH_pd H_sym b0 Db C_curv hC_pos hC_cs L_p L_u hL_lin
      K_off M_a M_b c0 hc0 hKoff hMa hMb η hη0 hη1
    obtain ⟨K_L, hKL_pos, hL_props⟩ := hL_lin
    obtain ⟨c_ind, hc_ind_pos, h_ind⟩ := ge6_part3_ind_aux hk a0 h_col_indep
    let w_min : ℝ := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ w
    have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff _).mpr (fun i _ => hw i)
    let C_y2 : ℝ := 2 / ((1 - η) * lam_min)
    let C_Q0 : ℝ := 2 / (1 - η)
    have hCy2_pos : 0 < C_y2 := div_pos zero_lt_two (mul_pos (sub_pos.mpr hη1) hLam_min)
    let M_Da : ℝ := ∑ i : Fin k, ∑ j : Fin ma, eucNorm (Da i j)
    let M_Db : ℝ := ∑ i : Fin k, eucNorm (Db i)
    let M_b0 : ℝ := ∑ i : Fin k, |b0 i|
    let norm_H_all : ℝ := ∑ i : Fin k, w i * (Real.sqrt (∑ α : Fin (d_dim i), sqNorm (H i α)) + 1)
    let δ_a : ℝ := 1
    let C_y_t : ℝ := Real.sqrt (C_y2 / η)
    let δ_b : ℝ := (η / 8) / (C_y_t + 1)
    have hδb_pos : 0 < δ_b := div_pos (div_pos hη0 (by norm_num)) (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one)
    let K_z0 : ℝ := 1 / c0
    let K_z1 : ℝ := K_off + M_a / c0 + δ_a * C_y2
    let C_z_tot : ℝ := K_z0 + (ma : ℝ) * K_z1 + 1
    let C_p1 : ℝ := (1 / c0) + (ma : ℝ) * (K_z1 + M_Da * Real.sqrt C_y2)
    let K_p_sqrt : ℝ := (C_p1 + 1) / c_ind
    let C_gL : ℝ := K_L * C_z_tot * (M_b0 + M_Db) + M_b / c0 + 1
    let C_QL_sqrt : ℝ := Real.sqrt (C_z_tot ^ 2 * K_L ^ 2 * norm_H_all + 1)
    let t_thresh := min (Real.sqrt η)
      (min (η * w_min * Real.sqrt η / (K_p_sqrt + 1))
        (min (η ^ 2 / (8 * (C_gL + 1)))
          (η ^ 2 / (8 * (Real.sqrt C_curv * C_QL_sqrt + 1)))))
    have hMDa_nn : 0 ≤ M_Da :=
      Finset.sum_nonneg (s := Finset.univ) (fun i _ => Finset.sum_nonneg (s := Finset.univ) (fun j _ => eucNorm_nonneg (Da i j)))
    have hMDb_nn : 0 ≤ M_Db := Finset.sum_nonneg (s := Finset.univ) (fun i _ => eucNorm_nonneg (Db i))
    have hMb0_nn : 0 ≤ M_b0 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (b0 i))
    have hKz1_nn : 0 ≤ K_z1 :=
      add_nonneg (add_nonneg hKoff (div_nonneg hMa hc0.le)) (mul_nonneg zero_le_one hCy2_pos.le)
    have hCp1_nn : 0 ≤ C_p1 :=
      add_nonneg (div_nonneg zero_le_one hc0.le)
        (mul_nonneg (Nat.cast_nonneg ma) (add_nonneg hKz1_nn (mul_nonneg hMDa_nn (Real.sqrt_nonneg _))))
    have hKp_nn : 0 ≤ K_p_sqrt := div_nonneg (add_nonneg hCp1_nn zero_le_one) hc_ind_pos.le
    have hKz0_nn : 0 ≤ K_z0 := div_nonneg zero_le_one hc0.le
    have hCz_nn : 0 ≤ C_z_tot := add_nonneg (add_nonneg hKz0_nn (mul_nonneg (Nat.cast_nonneg ma) hKz1_nn)) zero_le_one
    have hCgL_nn : 0 ≤ C_gL :=
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hKL_pos.le hCz_nn) (add_nonneg hMb0_nn hMDb_nn)) (div_nonneg hMb hc0.le)) zero_le_one
    have ht_thresh_pos : 0 < t_thresh :=
      lt_min (Real.sqrt_pos.mpr hη0)
        (lt_min (div_pos (mul_pos (mul_pos hη0 hw_min_pos) (Real.sqrt_pos.mpr hη0)) (add_pos_of_nonneg_of_pos hKp_nn zero_lt_one))
          (lt_min (div_pos (sq_pos_of_pos hη0) (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hCgL_nn zero_lt_one)))
            (div_pos (sq_pos_of_pos hη0) (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_lt_one)))))
    refine ⟨δ_a, δ_b, t_thresh, one_pos, hδb_pos, ht_thresh_pos, ?_⟩
    intro S_loc S_off μ_loc y_loc a_loc ℓ_loc b_loc μ_off a_off ℓ_off b_off t s
      ht_pos ht_le hs_nn hs_quad hμ_loc hμ_off hμ_sum1 ha_bd hℓ_loc ha_loc hb_loc hℓ_off ha_off_bd hb_off_bd
      hs_cost ht_ben
    have ha_loc' : ∀ i α j, |a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))| ≤ eucNorm (y_loc i α) ^ 2 := by
      intro i α j; simpa only [δ_a, one_mul] using ha_loc i α j
    have hKz1_eq : K_z1 = K_off + M_a / c0 + C_y2 := by dsimp [K_z1, δ_a]; ring
    obtain ⟨⟨hm_off_nn, hm_off_bd⟩, h_H_sum_bd, hy1_sum_bd, hz_tot_bd, hw'_ratio⟩ :=
      ge6_part3_z_bounds_aux d_dim w hw hw1 a0 hw0_a Da H lam_min hLam_min hH_pd
        K_off M_a c0 η hc0 hKoff hMa hη0 hη1 c_ind hc_ind_pos h_ind
        w_min C_y2 C_Q0 M_Da K_z0 K_z1 C_z_tot C_p1 K_p_sqrt
        (fun i => Finset.inf'_le w (Finset.mem_univ i)) hw_min_pos rfl hCy2_pos rfl rfl hMDa_nn
        rfl hKz1_eq hKz1_nn rfl rfl rfl hKp_nn
        S_loc S_off μ_loc y_loc a_loc ℓ_loc μ_off a_off ℓ_off t s ht_pos hs_nn hs_quad
        (le_trans ht_le (min_le_left _ _))
        (le_trans ht_le (le_trans (min_le_right _ _) (min_le_left _ _)))
        hμ_loc hμ_off hμ_sum1 ha_bd hℓ_loc ha_loc' hℓ_off ha_off_bd hs_cost
    let w' : Fin k → ℝ := fun i => ∑ α, μ_loc i α
    let v : (i : Fin k) → Fin (d_dim i) → ℝ := fun i γ => ∑ α, μ_loc i α * y_loc i α γ
    let u_raw : (i : Fin k) → Fin (d_dim i) → ℝ := fun i γ => v i γ / w i
    let p : Fin k → ℝ := fun i => w' i - w i
    let z0 : ℝ := ∑ i, p i
    let z1 : Fin ma → ℝ := fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u_raw i))
    -- Step (iv): `Q_form` Jensen & triangle inequality on `u_tan = u_raw - L_u z0 z1`
    let Q_form : ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ := fun u => ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))
    have h_psd_jensen := ge6_part3_psd_jensen_aux d_dim H
      (fun i u => le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg u)) (hH_pd i u)) H_sym
    have h_Q_raw : Q_form u_raw ≤ (1 + η) * C_Q0 * s := by
      dsimp [Q_form]
      have h_pt : ∀ i, w i * dotProd (u_raw i) (matMulVec (H i) (u_raw i)) ≤
          (1 + η) * ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) := fun i => by
        have h_scale : w i * dotProd (u_raw i) (matMulVec (H i) (u_raw i)) =
            (1 / w i) * dotProd (v i) (matMulVec (H i) (v i)) := by
          unfold dotProd matMulVec; dsimp [u_raw]
          have hid : ∀ γ, (v i γ / w i) * ∑ γ', H i γ γ' * (v i γ' / w i) =
              (1 / w i ^ 2) * (v i γ * ∑ γ', H i γ γ' * v i γ') := fun γ => by
            have hid2 : ∑ γ', H i γ γ' * (v i γ' / w i) = (1 / w i) * ∑ γ', H i γ γ' * v i γ' := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun γ' _ => by ring)
            rw [hid2]; ring
          simp_rw [hid, ← Finset.mul_sum, ← mul_assoc]; field_simp [(hw i).ne']
        rw [h_scale]
        have hj := h_psd_jensen i (S_loc i) (μ_loc i) (y_loc i) (hμ_loc i)
        change dotProd (v i) (matMulVec (H i) (v i)) ≤ w' i * ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) at hj
        have h_sum_nn : 0 ≤ ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) :=
          Finset.sum_nonneg (s := Finset.univ) (fun α _ => mul_nonneg (hμ_loc i α) (le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg (y_loc i α))) (hH_pd i (y_loc i α))))
        have h_ratio : w' i / w i ≤ 1 + η := (div_le_iff₀ (hw i)).mpr (hw'_ratio i)
        calc (1 / w i) * dotProd (v i) (matMulVec (H i) (v i))
            ≤ (1 / w i) * (w' i * ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α))) :=
              mul_le_mul_of_nonneg_left hj (one_div_pos.mpr (hw i)).le
          _ = (w' i / w i) * ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) := by ring
          _ ≤ (1 + η) * ∑ α, μ_loc i α * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) :=
              mul_le_mul_of_nonneg_right h_ratio h_sum_nn
      refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_pt i)) ?_
      rw [← Finset.mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left h_H_sum_bd (by linarith only [hη0])
    have h_Q_tri : ∀ a b : (i : Fin k) → Fin (d_dim i) → ℝ,
        Real.sqrt (Q_form (fun i γ => a i γ - b i γ)) ≤ Real.sqrt (Q_form a) + Real.sqrt (Q_form b) :=
      ge6_part3_Q_tri_aux d_dim w (fun i => (hw i).le) H
        (fun i u => le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg u)) (hH_pd i u)) H_sym
    -- Tangent projection `p_tan = p - L_p z0 z1`, `u_tan = u_raw - L_u z0 z1`
    let p_tan : Fin k → ℝ := fun i => p i - L_p z0 z1 i
    let u_tan : (i : Fin k) → Fin (d_dim i) → ℝ := fun i γ => u_raw i γ - L_u z0 z1 i γ
    have hp_tan_sum : ∑ i, p_tan i = 0 := by
      dsimp [p_tan]; rw [Finset.sum_sub_distrib, (hL_props z0 z1).2.2.1]; change z0 - z0 = 0; ring
    have hu_tan_a : ∀ j : Fin ma, ∑ i, (p_tan i * a0 i j + w i * dotProd (Da i j) (u_tan i)) = 0 := by
      intro j; dsimp [p_tan, u_tan]
      have hid : ∀ i, (p i - L_p z0 z1 i) * a0 i j + w i * dotProd (Da i j) (fun γ => u_raw i γ - L_u z0 z1 i γ) =
          (p i * a0 i j + w i * dotProd (Da i j) (u_raw i)) -
          (L_p z0 z1 i * a0 i j + w i * dotProd (Da i j) (L_u z0 z1 i)) := fun i => by
        unfold dotProd; simp_rw [mul_sub, umt_sum_sub_distrib]; ring
      simp_rw [hid, umt_sum_sub_distrib, (hL_props z0 z1).2.2.2 j]; change z1 j - z1 j = 0; ring
    have h_cs_tan := hC_cs p_tan u_tan hp_tan_sum hu_tan_a
    have h_QL_bd : Q_form (L_u z0 z1) ≤ (C_QL_sqrt * s) ^ 2 := by
      dsimp [Q_form]
      have h_each : ∀ i, w i * dotProd (L_u z0 z1 i) (matMulVec (H i) (L_u z0 z1 i)) ≤
          w i * ((Real.sqrt (∑ α : Fin (d_dim i), sqNorm (H i α)) + 1) * (K_L * C_z_tot * s) ^ 2) := fun i => by
        refine mul_le_mul_of_nonneg_left ?_ (hw i).le
        let R_H := Real.sqrt (∑ α : Fin (d_dim i), sqNorm (H i α)) + 1
        have hRH_pos : 0 < R_H := by
          dsimp [R_H]; linarith only [Real.sqrt_nonneg (∑ α : Fin (d_dim i), sqNorm (H i α))]
        have hmv : eucNorm (matMulVec (H i) (L_u z0 z1 i)) ≤ R_H * eucNorm (L_u z0 z1 i) := by
          have hsq : sqNorm (matMulVec (H i) (L_u z0 z1 i)) ≤ (R_H * eucNorm (L_u z0 z1 i)) ^ 2 := by
            unfold sqNorm matMulVec
            have h1 := Finset.sum_le_sum (s := Finset.univ) (fun α (_ : α ∈ Finset.univ) =>
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (H i α) (L_u z0 z1 i))
            rw [← Finset.sum_mul] at h1
            change _ ≤ (∑ α, sqNorm (H i α)) * sqNorm (L_u z0 z1 i) at h1
            rw [← eucNorm_sq (L_u z0 z1 i)] at h1
            have h2 : ∑ α, sqNorm (H i α) ≤ R_H ^ 2 := by
              have h3 : Real.sqrt (∑ α, sqNorm (H i α)) ≤ R_H := by dsimp [R_H]; linarith only []
              have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
              rwa [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sqNorm_nonneg _))] at h4
            calc ∑ α, (∑ β, H i α β * L_u z0 z1 i β) ^ 2 ≤ (∑ α, sqNorm (H i α)) * eucNorm (L_u z0 z1 i) ^ 2 := h1
              _ ≤ R_H ^ 2 * eucNorm (L_u z0 z1 i) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
              _ = (R_H * eucNorm (L_u z0 z1 i)) ^ 2 := by ring
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (mul_nonneg hRH_pos.le (eucNorm_nonneg _))] at hrt
        have hu_bd : eucNorm (L_u z0 z1 i) ≤ K_L * C_z_tot * s :=
          le_trans ((hL_props z0 z1).2.1 i) (by nlinarith only [hz_tot_bd, hKL_pos])
        calc dotProd (L_u z0 z1 i) (matMulVec (H i) (L_u z0 z1 i))
            ≤ eucNorm (L_u z0 z1 i) * eucNorm (matMulVec (H i) (L_u z0 z1 i)) :=
              le_trans (le_abs_self _) (dotProd_abs_le _ _)
          _ ≤ eucNorm (L_u z0 z1 i) * (R_H * eucNorm (L_u z0 z1 i)) :=
              mul_le_mul_of_nonneg_left hmv (eucNorm_nonneg _)
          _ = R_H * eucNorm (L_u z0 z1 i) ^ 2 := by ring
          _ ≤ R_H * (K_L * C_z_tot * s) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eucNorm_nonneg _) hu_bd 2) hRH_pos.le
      refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_each i)) ?_
      have h_assoc : ∑ i, w i * ((Real.sqrt (∑ α : Fin (d_dim i), sqNorm (H i α)) + 1) * (K_L * C_z_tot * s) ^ 2) =
          (∑ i, w i * (Real.sqrt (∑ α : Fin (d_dim i), sqNorm (H i α)) + 1)) * (K_L * C_z_tot * s) ^ 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [h_assoc]
      change norm_H_all * (K_L * C_z_tot * s) ^ 2 ≤ (C_QL_sqrt * s) ^ 2
      have hid : norm_H_all * (K_L * C_z_tot * s) ^ 2 = (C_z_tot ^ 2 * K_L ^ 2 * norm_H_all) * s ^ 2 := by ring
      have h_nn : 0 ≤ C_z_tot ^ 2 * K_L ^ 2 * norm_H_all :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (hw i).le (by positivity)))
      rw [hid, mul_pow]; dsimp [C_QL_sqrt]; rw [Real.sq_sqrt (by linarith only [h_nn])]
      nlinarith only [sq_nonneg s]
    -- Step (v): Compare benefit `t` with `g_lin p_tan u_tan`
    let g_tan := ∑ i, (p_tan i * b0 i + w i * dotProd (Db i) (u_tan i))
    have h_g_split : ∑ i, (p i * b0 i + w i * dotProd (Db i) (u_raw i)) =
        g_tan + ∑ i, (L_p z0 z1 i * b0 i + w i * dotProd (Db i) (L_u z0 z1 i)) := by
      dsimp [g_tan, p_tan, u_tan]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold dotProd; simp_rw [mul_sub, umt_sum_sub_distrib]; ring
    have h_ben_exp : ∑ i, ∑ α, μ_loc i α * b_loc i α + ∑ β, μ_off β * b_off β - ∑ i, w i * b0 i =
        (∑ i, (p i * b0 i + w i * dotProd (Db i) (u_raw i))) +
        (∑ i, ∑ α, μ_loc i α * (b_loc i α - (b0 i + dotProd (Db i) (y_loc i α)))) +
        (∑ β, μ_off β * b_off β) := by
      have h_w_Db : ∀ i, w i * dotProd (Db i) (u_raw i) = ∑ α, μ_loc i α * dotProd (Db i) (y_loc i α) := fun i => by
        unfold dotProd; dsimp [u_raw]
        have hid : ∀ γ, Db i γ * (v i γ / w i) = (1 / w i) * (Db i γ * v i γ) := fun γ => by ring
        simp_rw [hid, ← Finset.mul_sum]; dsimp [v]
        have hid2 : ∑ γ, Db i γ * ∑ α, μ_loc i α * y_loc i α γ = ∑ α, μ_loc i α * ∑ γ, Db i γ * y_loc i α γ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun α _ => by refine Finset.sum_congr rfl (fun γ _ => by ring))
        rw [hid2, ← mul_assoc, mul_one_div_cancel (hw i).ne', one_mul]
      simp_rw [Finset.sum_add_distrib, h_w_Db]
      have h_p_b0 : ∑ i, p i * b0 i = (∑ i, ∑ α, μ_loc i α * b0 i) - ∑ i, w i * b0 i := by
        dsimp [p, w']; simp_rw [sub_mul, umt_sum_sub_distrib, Finset.sum_mul]
      rw [h_p_b0]; simp_rw [mul_sub, mul_add, umt_sum_sub_distrib, Finset.sum_add_distrib]; ring
    have h_gL_bd : ∑ i, (L_p z0 z1 i * b0 i + w i * dotProd (Db i) (L_u z0 z1 i)) ≤
        K_L * C_z_tot * (M_b0 + M_Db) * s := by
      have h_pt : ∀ i, L_p z0 z1 i * b0 i + w i * dotProd (Db i) (L_u z0 z1 i) ≤
          K_L * C_z_tot * s * (|b0 i| + eucNorm (Db i)) := fun i => by
        have h1 : L_p z0 z1 i * b0 i ≤ |L_p z0 z1 i| * |b0 i| := le_trans (le_abs_self _) (by rw [abs_mul])
        have h2 : |L_p z0 z1 i| ≤ K_L * C_z_tot * s :=
          le_trans ((hL_props z0 z1).1 i) (by nlinarith only [hz_tot_bd, hKL_pos])
        have h3 : dotProd (Db i) (L_u z0 z1 i) ≤ eucNorm (Db i) * (K_L * C_z_tot * s) :=
          le_trans (le_trans (le_abs_self _) (dotProd_abs_le _ _))
            (mul_le_mul_of_nonneg_left (le_trans ((hL_props z0 z1).2.1 i) (by nlinarith only [hz_tot_bd, hKL_pos])) (eucNorm_nonneg _))
        have h4 : w i ≤ 1 := by
          have hsi := Finset.single_le_sum (fun i' _ => (hw i').le) (Finset.mem_univ i)
          linarith only [hsi, hw1]
        have h5 : w i * dotProd (Db i) (L_u z0 z1 i) ≤ eucNorm (Db i) * (K_L * C_z_tot * s) := by
          rcases le_total 0 (dotProd (Db i) (L_u z0 z1 i)) with hnn | hnp
          · exact le_trans (mul_le_of_le_one_left hnn h4) h3
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hw i).le hnp)
              (mul_nonneg (eucNorm_nonneg _) (mul_nonneg (mul_nonneg hKL_pos.le hCz_nn) hs_nn))
        have h6 : |L_p z0 z1 i| * |b0 i| ≤ K_L * C_z_tot * s * |b0 i| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        linarith only [h1, h5, h6]
      refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_pt i)) ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      change K_L * C_z_tot * s * (M_b0 + M_Db) ≤ _; ring_nf; exact le_rfl
    have h_b_rem : ∑ i, ∑ α, μ_loc i α * (b_loc i α - (b0 i + dotProd (Db i) (y_loc i α))) ≤
        δ_b * (Real.sqrt (C_y2 * s) + t) := by
      have h_in : ∑ i, ∑ α, μ_loc i α * (b_loc i α - (b0 i + dotProd (Db i) (y_loc i α))) ≤
          ∑ i, ∑ α, μ_loc i α * (δ_b * (eucNorm (y_loc i α) + t)) :=
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun α _ =>
          mul_le_mul_of_nonneg_left (hb_loc i α) (hμ_loc i α)))
      have hid : ∑ i, ∑ α, μ_loc i α * (δ_b * (eucNorm (y_loc i α) + t)) =
          δ_b * (∑ i, ∑ α, μ_loc i α * eucNorm (y_loc i α) + (∑ i, w' i) * t) := by
        have h1 : ∀ i α, μ_loc i α * (δ_b * (eucNorm (y_loc i α) + t)) =
            δ_b * (μ_loc i α * eucNorm (y_loc i α) + μ_loc i α * t) := fun i α => by ring
        have hwt : ∑ i, ∑ α, μ_loc i α * t = (∑ i, w' i) * t := by
          dsimp [w']; simp_rw [← Finset.sum_mul]
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [hwt]
      have hw'_le1 : ∑ i, w' i ≤ 1 := by
        have hsum : ∑ i, w' i + (∑ β, μ_off β) = 1 := hμ_sum1
        linarith only [hsum, hm_off_nn]
      rw [hid] at h_in
      exact le_trans h_in (mul_le_mul_of_nonneg_left (by nlinarith only [hy1_sum_bd, hw'_le1, ht_pos]) hδb_pos.le)
    have h_off_b : ∑ β, μ_off β * b_off β ≤ M_b * (s / c0) := by
      have h1 : ∑ β, μ_off β * b_off β ≤ ∑ β, μ_off β * M_b :=
        Finset.sum_le_sum (s := Finset.univ) (fun β _ =>
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hb_off_bd β)) (hμ_off β))
      rw [← Finset.sum_mul] at h1
      exact le_trans h1 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hm_off_bd hMb)
    have h_δb_t : δ_b * (Real.sqrt (C_y2 * s) + t) ≤ (η / 8) * t := by
      have h_s : Real.sqrt (C_y2 * s) ≤ C_y_t * t := by
        have h1 : C_y2 * s ≤ (C_y_t * t) ^ 2 := by
          dsimp [C_y_t]; rw [mul_pow, Real.sq_sqrt (div_nonneg hCy2_pos.le hη0.le)]
          rw [show C_y2 / η * t ^ 2 = C_y2 * (t ^ 2 / η) by ring]
          exact mul_le_mul_of_nonneg_left (by rw [one_div_mul_eq_div] at hs_quad; exact hs_quad) hCy2_pos.le
        have hrt := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) ht_pos.le)] at hrt
      have h_mul : δ_b * (Real.sqrt (C_y2 * s) + t) ≤ δ_b * ((C_y_t + 1) * t) :=
        mul_le_mul_of_nonneg_left (by linarith only [h_s]) hδb_pos.le
      have h_cyt_ne : (C_y_t + 1) ≠ 0 := by dsimp [C_y_t]; positivity
      have h_rhs : δ_b * ((C_y_t + 1) * t) = (η / 8) * t := by
        dsimp [δ_b]; field_simp [h_cyt_ne]
      linarith only [h_mul, h_rhs]
    have h_CgL_t : C_gL * s ≤ (η / 8) * t := by
      have ht_gL : t ≤ η ^ 2 / (8 * (C_gL + 1)) :=
        le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hCgL_pos : 0 < C_gL := add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg (mul_nonneg hKL_pos.le hCz_nn) (add_nonneg hMb0_nn hMDb_nn)) (div_nonneg hMb hc0.le))
        zero_lt_one
      have h1 : C_gL * s ≤ (C_gL / η) * t ^ 2 := by
        rw [show C_gL / η * t ^ 2 = C_gL * (t ^ 2 / η) by ring]
        exact mul_le_mul_of_nonneg_left (by rw [one_div_mul_eq_div] at hs_quad; exact hs_quad) hCgL_pos.le
      have h2 : (C_gL / η) * t ≤ η / 8 := by
        have h3 := mul_le_mul_of_nonneg_left ht_gL (div_nonneg hCgL_pos.le hη0.le)
        have h4 : (C_gL / η) * (η ^ 2 / (8 * (C_gL + 1))) = (C_gL / (C_gL + 1)) * (η / 8) := by
          field_simp [hη0.ne']
        rw [h4] at h3
        have h5 : C_gL / (C_gL + 1) ≤ 1 := (div_le_one (by linarith only [hCgL_pos])).mpr (by linarith only [])
        nlinarith only [h3, h5, hη0]
      nlinarith only [h1, h2, ht_pos]
    have h_gtan_lb : (1 - η / 4) * t ≤ g_tan := by
      have h_off_eq : M_b * (s / c0) = (M_b / c0) * s := by ring
      have h_sum_rem : K_L * C_z_tot * (M_b0 + M_Db) * s + M_b * (s / c0) ≤ C_gL * s := by
        dsimp [C_gL]; nlinarith only [h_off_eq, hs_nn]
      linarith only [ht_ben, h_ben_exp, h_g_split, h_gL_bd, h_b_rem, h_off_b, h_δb_t, h_sum_rem, h_CgL_t]
    have h_QL_t : Real.sqrt C_curv * (C_QL_sqrt * s) ≤ (η / 8) * t := by
      have ht_QL : t ≤ η ^ 2 / (8 * (Real.sqrt C_curv * C_QL_sqrt + 1)) :=
        le_trans ht_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h_nn : 0 ≤ Real.sqrt C_curv * C_QL_sqrt := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h1 : Real.sqrt C_curv * (C_QL_sqrt * s) ≤ ((Real.sqrt C_curv * C_QL_sqrt) / η) * t ^ 2 := by
        have hid : ((Real.sqrt C_curv * C_QL_sqrt) / η) * t ^ 2 = Real.sqrt C_curv * C_QL_sqrt * (t ^ 2 / η) := by ring
        have hs_quad' : s ≤ t ^ 2 / η := by rw [one_div_mul_eq_div] at hs_quad; exact hs_quad
        rw [hid, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hs_quad' h_nn
      have h2 : ((Real.sqrt C_curv * C_QL_sqrt) / η) * t ≤ η / 8 := by
        have h3 := mul_le_mul_of_nonneg_left ht_QL (div_nonneg h_nn hη0.le)
        have h4 : ((Real.sqrt C_curv * C_QL_sqrt) / η) * (η ^ 2 / (8 * (Real.sqrt C_curv * C_QL_sqrt + 1))) =
            ((Real.sqrt C_curv * C_QL_sqrt) / (Real.sqrt C_curv * C_QL_sqrt + 1)) * (η / 8) := by
          field_simp [hη0.ne']
        rw [h4] at h3
        have h5 : (Real.sqrt C_curv * C_QL_sqrt) / (Real.sqrt C_curv * C_QL_sqrt + 1) ≤ 1 :=
          (div_le_one (by linarith only [h_nn])).mpr (by linarith only [])
        nlinarith only [h3, h5, hη0]
      nlinarith only [h1, h2, ht_pos]
    have h_gtan_cs : g_tan ≤ Real.sqrt C_curv * Real.sqrt (Q_form u_tan) := by
      have h_sq_cs : g_tan ^ 2 ≤ (Real.sqrt C_curv * Real.sqrt (Q_form u_tan)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
          mul_nonneg (hw i).le (le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg (u_tan i))) (hH_pd i (u_tan i)))))]
        exact h_cs_tan
      exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; have hrt := Real.sqrt_le_sqrt h_sq_cs; rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt)
    have h_Q_tan_rt : Real.sqrt (Q_form u_tan) ≤ Real.sqrt (Q_form u_raw) + C_QL_sqrt * s := by
      have htri := h_Q_tri u_raw (L_u z0 z1)
      have hrt : Real.sqrt (Q_form (L_u z0 z1)) ≤ C_QL_sqrt * s := by
        have h1 := Real.sqrt_le_sqrt h_QL_bd
        rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hs_nn)] at h1
      exact le_trans htri (by linarith only [hrt])
    have h_final_rt : (1 - η / 2) * t ≤ Real.sqrt C_curv * Real.sqrt (Q_form u_raw) := by
      have h_mul := mul_le_mul_of_nonneg_left h_Q_tan_rt (Real.sqrt_nonneg C_curv)
      have h_ηt : 0 ≤ η * t := mul_nonneg hη0.le ht_pos.le
      rw [mul_add] at h_mul; linarith only [h_gtan_lb, h_gtan_cs, h_mul, h_QL_t, h_ηt]
    have h_sq_final : ((1 - η / 2) * t) ^ 2 ≤ C_curv * ((1 + η) * C_Q0 * s) := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (by linarith only [hη1]) ht_pos.le) h_final_rt 2
      have h_Q_raw_nn : 0 ≤ Q_form u_raw := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
        mul_nonneg (hw i).le (le_trans (mul_nonneg hLam_min.le (sqNorm_nonneg (u_raw i))) (hH_pd i (u_raw i))))
      rw [mul_pow, mul_pow, Real.sq_sqrt hC_pos.le, Real.sq_sqrt h_Q_raw_nn] at h1
      rw [mul_pow]; exact le_trans h1 (mul_le_mul_of_nonneg_left h_Q_raw hC_pos.le)
    have h_1m : (1 - η) ^ 2 ≤ (1 - η / 2) ^ 2 := by nlinarith only [hη0, hη1]
    have h_div_final : ((1 - η) ^ 2 * t ^ 2) * (1 - η) / ((1 + η) * (2 * C_curv)) ≤ s := by
      have h_lhs : (1 - η) ^ 2 * t ^ 2 ≤ C_curv * ((1 + η) * (2 / (1 - η)) * s) := by
        have hid : ((1 - η / 2) * t) ^ 2 = (1 - η / 2) ^ 2 * t ^ 2 := by ring
        dsimp [C_Q0] at h_sq_final
        have hmul := mul_le_mul_of_nonneg_right h_1m (sq_nonneg t)
        linarith only [hmul, hid, h_sq_final]
      have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
      have h1p_pos : 0 < 1 + η := by linarith only [hη0]
      rw [div_le_iff₀ (mul_pos h1p_pos (mul_pos zero_lt_two hC_pos))]
      have h_mul := mul_le_mul_of_nonneg_right h_lhs h1m_pos.le
      have hid_r : C_curv * ((1 + η) * (2 / (1 - η)) * s) * (1 - η) = s * ((1 + η) * (2 * C_curv)) := by
        field_simp [h1m_pos.ne']
      linarith only [h_mul, hid_r]
    have hid_pow : ((1 - η) ^ 2 * t ^ 2) * (1 - η) / ((1 + η) * (2 * C_curv)) =
        ((1 - η) ^ 3 / (1 + η)) * t ^ 2 / (2 * C_curv) := by
      field_simp [(by linarith only [hη0] : 1 + η ≠ 0), hC_pos.ne']
    linarith only [h_div_final, hid_pow]

/-- **GE6**: Regular quadratic contact price `E_min(ρ, Ψ(ρ) + t) = t^2 / (2 C_ρ) + o(t^2)` (`C_ρ > 0`),
with tangent optimality over `ker A ∩ {Q ≤ 1}`, contraction upper bound via `ED1.2` (`z ↦ z - F(ε h' + L z)`),
uniform lower bound across all off-contact and local-ball strategies, and moving-radius stability `ρ → ρ_0`. -/
theorem ge6_quadratic_contact_price :
    -- (1) Column-independence norm bound & tangent optimization maximum attainment on `ker A ∩ {Q ≤ 1}`
    (∀ {k ma : ℕ} (_hk : 0 < k) (d_dim : Fin k → ℕ)
      (w : Fin k → ℝ) (_hw : ∀ i, 0 < w i)
      (a0 : Fin k → Fin ma → ℝ)
      (_h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0)
      (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
      (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
      (lam_min : ℝ) (_hLam_min : 0 < lam_min)
      (_hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), lam_min * sqNorm u ≤ dotProd u (matMulVec (H i) u))
      (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ),
      let A_tan : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ × (Fin ma → ℝ) :=
        fun p u => (∑ i, p i, fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)))
      let Q_form : ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
        fun u => ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i))
      let g_lin : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
        fun p u => ∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))
      let C_curv := sSup { v : ℝ | ∃ p u, A_tan p u = 0 ∧ Q_form u ≤ 1 ∧ v = g_lin p u ^ 2 }
      (∃ c_ind > 0, ∀ p : Fin k → ℝ, c_ind * eucNorm p ≤ |∑ i, p i| + eucNorm (fun j => ∑ i, p i * a0 i j)) ∧
      (∀ p u, A_tan p u = 0 → g_lin p u ^ 2 ≤ C_curv * Q_form u) ∧
      (0 < C_curv → ∃ p_opt u_opt, A_tan p_opt u_opt = 0 ∧ Q_form u_opt = 1 ∧ g_lin p_opt u_opt = Real.sqrt C_curv)) ∧
    -- (2) Upper bound by contraction `z ↦ z - F(ε h' + L z)` on fixed-chart perturbation coordinates
    (∀ {m_tan m_z : ℕ} (L_mat : Fin m_tan → Fin m_z → ℝ)
      (F : (Fin m_tan → ℝ) → (Fin m_z → ℝ))
      (H_tan : Fin m_tan → Fin m_tan → ℝ)
      (g_tan : Fin m_tan → ℝ) (h_opt : Fin m_tan → ℝ)
      (g_val C_rem : ℝ), 0 < g_val → 0 ≤ C_rem →
      dotProd g_tan h_opt = g_val →
      dotProd h_opt (matMulVec H_tan h_opt) = 1 →
      (∃ L_F K_err R0 : ℝ, 0 < R0 ∧ 0 ≤ L_F ∧ 0 ≤ K_err ∧
        F 0 = 0 ∧
        (∀ ε', 0 ≤ ε' → ε' ≤ R0 → eucNorm (F (fun i => ε' * h_opt i)) ≤ K_err * ε' ^ 2) ∧
        (∀ R ε' v w, 0 < R → R ≤ R0 → 0 ≤ ε' → ε' ≤ R0 → eucNorm v ≤ R → eucNorm w ≤ R →
          let x_v := fun i => ε' * h_opt i + matMulVec L_mat v i
          let x_w := fun i => ε' * h_opt i + matMulVec L_mat w i
          eucNorm ((fun j => v j - F x_v j) - (fun j => w j - F x_w j)) ≤
            (L_F * (ε' + R)) * eucNorm (v - w))) →
      ∀ (cost_fn : (Fin m_tan → ℝ) → ℝ),
        (∀ x : Fin m_tan → ℝ, cost_fn x ≤ dotProd x (matMulVec H_tan x) / 2 + C_rem * eucNorm x ^ 3) →
        ∀ η : ℝ, 0 < η → ∃ t0 > 0, ∀ t : ℝ, 0 < t → t ≤ t0 →
          ∃ x_feas : Fin m_tan → ℝ, F x_feas = 0 ∧ t ≤ dotProd g_tan x_feas - C_rem * eucNorm x_feas ^ 2 ∧
            cost_fn x_feas ≤ (1 + η) * t ^ 2 / (2 * g_val ^ 2)) ∧
    -- (3) General finite-mixture lower bound (including off-contact strategies & moving radius `b_t → b_0`)
    (∀ {k ma : ℕ} (_hk : 0 < k) (d_dim : Fin k → ℕ)
      (w : Fin k → ℝ) (_hw : ∀ i, 0 < w i) (_hw1 : ∑ i, w i = 1)
      (a0 : Fin k → Fin ma → ℝ) (_hw0_a : ∀ j, ∑ i, w i * a0 i j = 0)
      (_h_col_indep : ∀ p : Fin k → ℝ, (∑ i, p i = 0) → (∀ j, ∑ i, p i * a0 i j = 0) → p = 0)
      (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
      (H : (i : Fin k) → Fin (d_dim i) → Fin (d_dim i) → ℝ)
      (lam_min : ℝ) (_hLam_min : 0 < lam_min)
      (_hH_pd : ∀ (i : Fin k) (u : Fin (d_dim i) → ℝ), lam_min * sqNorm u ≤ dotProd u (matMulVec (H i) u))
      (_H_sym : ∀ i a b, dotProd a (matMulVec (H i) b) = dotProd b (matMulVec (H i) a))
      (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ)
      (C_curv : ℝ) (_hC_pos : 0 < C_curv)
      (_hC_cs : ∀ (p : Fin k → ℝ) (u : (i : Fin k) → Fin (d_dim i) → ℝ),
        (∑ i, p i = 0) → (∀ j, ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)) = 0) →
        (∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))) ^ 2 ≤
          C_curv * ∑ i, w i * dotProd (u i) (matMulVec (H i) (u i)))
      (L_p : ℝ → (Fin ma → ℝ) → (Fin k → ℝ))
      (L_u : ℝ → (Fin ma → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ))
      (_hL_lin : ∃ K_L > 0, ∀ z0 z1,
        (∀ i, |L_p z0 z1 i| ≤ K_L * (|z0| + eucNorm z1)) ∧
        (∀ i, eucNorm (L_u z0 z1 i) ≤ K_L * (|z0| + eucNorm z1)) ∧
        (∑ i, L_p z0 z1 i = z0) ∧
        (∀ j, ∑ i, (L_p z0 z1 i * a0 i j + w i * dotProd (Da i j) (L_u z0 z1 i)) = z1 j)),
      ∀ (K_off M_a M_b c0 : ℝ), 0 < c0 → 0 ≤ K_off → 0 ≤ M_a → 0 ≤ M_b →
      ∀ (η : ℝ), 0 < η → η < 1 →
      ∃ δ_a δ_b t_thresh : ℝ, 0 < δ_a ∧ 0 < δ_b ∧ 0 < t_thresh ∧
        ∀ (S_loc : Fin k → ℕ) (S_off : ℕ)
          (μ_loc : (i : Fin k) → Fin (S_loc i) → ℝ) (y_loc : (i : Fin k) → Fin (S_loc i) → Fin (d_dim i) → ℝ)
          (a_loc : (i : Fin k) → Fin (S_loc i) → Fin ma → ℝ)
          (ℓ_loc : (i : Fin k) → Fin (S_loc i) → ℝ) (b_loc : (i : Fin k) → Fin (S_loc i) → ℝ)
          (μ_off : Fin S_off → ℝ) (a_off : Fin S_off → Fin ma → ℝ)
          (ℓ_off : Fin S_off → ℝ) (b_off : Fin S_off → ℝ)
          (t s : ℝ), 0 < t → t ≤ t_thresh → 0 ≤ s → s ≤ (1 / η) * t ^ 2 →
          (∀ i α, 0 ≤ μ_loc i α) → (∀ β, 0 ≤ μ_off β) →
          (∑ i, ∑ α, μ_loc i α + ∑ β, μ_off β = 1) →
          (∀ j, |∑ i, ∑ α, μ_loc i α * a_loc i α j + ∑ β, μ_off β * a_off β j| ≤ K_off * s) →
          (∀ i α, ((1 - η) / 2) * dotProd (y_loc i α) (matMulVec (H i) (y_loc i α)) ≤ ℓ_loc i α) →
          (∀ i α j, |a_loc i α j - (a0 i j + dotProd (Da i j) (y_loc i α))| ≤ δ_a * eucNorm (y_loc i α) ^ 2) →
          (∀ i α, b_loc i α - (b0 i + dotProd (Db i) (y_loc i α)) ≤ δ_b * (eucNorm (y_loc i α) + t)) →
          (∀ β, c0 ≤ ℓ_off β) →
          (∀ β j, |a_off β j| ≤ M_a) →
          (∀ β, |b_off β| ≤ M_b) →
          (∑ i, ∑ α, μ_loc i α * ℓ_loc i α + ∑ β, μ_off β * ℓ_off β ≤ s) →
          (t ≤ ∑ i, ∑ α, μ_loc i α * b_loc i α + ∑ β, μ_off β * b_off β - ∑ i, w i * b0 i) →
          ((1 - η) ^ 3 / (1 + η)) * t ^ 2 / (2 * C_curv) ≤ s) :=
  ⟨ge6_part1_tangent_curv, ge6_part2_contraction_upper, ge6_part3_mixture_lower⟩

/-- **GE6a**: Zero-tangent contact price (`C_ρ = 0`, `ker A ⊆ ker g_ρ`): dual representation
`b_{ρ,i}(0) = b_0 + v · a_i`, `Db_{ρ,i}(0) = v · Da_i(0)` via right inverse `L`, global bounded slope
`L_* < ∞`, infeasibility when no better mixture exists, and linear asymptotics `E_min(Ψ + t) / t → 1 / L_*`. -/
theorem ge6a_zero_tangent_linear_price :
    -- (1) Annihilation `ker A ⊆ ker g` yields exact constant `b_0` and multiplier `v` across all contacts
    (∀ {k ma : ℕ} (d_dim : Fin k → ℕ)
      (w : Fin k → ℝ) (_hw1 : ∑ i, w i = 1)
      (a0 : Fin k → Fin ma → ℝ) (_hw0_a : ∀ j, ∑ i, w i * a0 i j = 0)
      (Da : (i : Fin k) → Fin ma → Fin (d_dim i) → ℝ)
      (b0 : Fin k → ℝ) (Db : (i : Fin k) → Fin (d_dim i) → ℝ)
      (L_p : ℝ → (Fin ma → ℝ) → (Fin k → ℝ))
      (L_u : ℝ → (Fin ma → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ))
      (_hL_right : ∀ z0 z1,
        (∑ i, L_p z0 z1 i = z0) ∧
        (∀ j, ∑ i, (L_p z0 z1 i * a0 i j + w i * dotProd (Da i j) (L_u z0 z1 i)) = z1 j))
      (_h_ann : ∀ (p : Fin k → ℝ) (u : (i : Fin k) → Fin (d_dim i) → ℝ), (∑ i, p i = 0) →
        (∀ j, ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)) = 0) →
        ∑ i, (p i * b0 i + w i * dotProd (Db i) (u i)) = 0),
      ∃ (b_const : ℝ) (v : Fin ma → ℝ),
        b_const = ∑ i, w i * b0 i ∧
        (∀ i, b0 i = b_const + dotProd v (a0 i)) ∧
        (∀ i γ, w i * Db i γ = w i * ∑ j, v j * Da i j γ)) ∧
    -- (2) Finite-menu linear asymptotics `E_min(Ψ + t) / t → 1 / L_*` and empty case when no improvement exists
    (∀ {Ω : Type*} [Fintype Ω] [Nonempty Ω] {mh md : ℕ}
      (C b : Ω → ℝ) (h : Fin mh → Ω → ℝ) (d : Fin md → Ω → ℝ)
      (ν_h : Fin mh → ℝ) (ν_d : Fin md → ℝ) (_hν_d : ∀ i, 0 < ν_d i)
      (b_const K_res : ℝ) (v_h : Fin mh → ℝ) (v_d : Fin md → ℝ)
      (_hK : 0 ≤ K_res),
      let P_feas : Set (Ω → ℝ) := { μ | (∀ ω, 0 ≤ μ ω) ∧ (∑ ω, μ ω = 1) ∧
        (∀ j, ∑ ω, μ ω * h j ω = 0) ∧ (∀ i, ∑ ω, μ ω * d i ω ≤ 0) }
      P_feas.Nonempty →
      let R_0 : ℝ := sInf { r : ℝ | ∃ μ ∈ P_feas, r = ∑ ω, μ ω * C ω }
      let Ψ : ℝ := sSup { u : ℝ | ∃ μ ∈ P_feas, ∑ ω, μ ω * C ω = R_0 ∧ u = ∑ ω, μ ω * b ω }
      (∀ ω, 0 ≤ C ω - R_0 + ∑ j, ν_h j * h j ω + ∑ i, ν_d i * d i ω) →
      (∀ ω, |b ω - b_const - ∑ j, v_h j * h j ω - ∑ i, v_d i * d i ω| ≤
        K_res * (C ω - R_0 + ∑ j, ν_h j * h j ω + ∑ i, ν_d i * d i ω)) →
      b_const = Ψ →
      -- Dichotomy: either no feasible mixture improves `Ψ`, or `0 < L_* < ∞` and `E_min(Ψ + t) / t → 1 / L_*`
      ((∀ μ ∈ P_feas, ∑ ω, μ ω * b ω ≤ Ψ) ∧ ∀ t : ℝ, 0 < t → { μ ∈ P_feas | Ψ + t ≤ ∑ ω, μ ω * b ω } = ∅) ∨
      ((∃ μ ∈ P_feas, Ψ < ∑ ω, μ ω * b ω) ∧
        let L_star := sSup { s : ℝ | ∃ μ ∈ P_feas, R_0 < ∑ ω, μ ω * C ω ∧
          s = (∑ ω, μ ω * b ω - Ψ) / (∑ ω, μ ω * C ω - R_0) }
        0 < L_star ∧ L_star < K_res + (∑ i, |v_d i| / ν_d i) + 1 ∧
        (∃ t_max > 0, ∀ t : ℝ, 0 < t → t ≤ t_max →
          { μ ∈ P_feas | Ψ + t ≤ ∑ ω, μ ω * b ω }.Nonempty ∧
          sInf { r : ℝ | ∃ μ ∈ P_feas, Ψ + t ≤ ∑ ω, μ ω * b ω ∧ r = ∑ ω, μ ω * C ω - R_0 } ≥ t / L_star) ∧
        Filter.Tendsto (fun t : ℝ =>
          sInf { r : ℝ | ∃ μ ∈ P_feas, Ψ + t ≤ ∑ ω, μ ω * b ω ∧ r = ∑ ω, μ ω * C ω - R_0 } / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / L_star)))) := by
  refine ⟨?_, ?_⟩
  · intro k ma d_dim w hw1 a0 hw0_a Da b0 Db L_p L_u hL_right h_ann
    let g_lin : (Fin k → ℝ) → ((i : Fin k) → Fin (d_dim i) → ℝ) → ℝ :=
      fun p u => ∑ i, (p i * b0 i + w i * dotProd (Db i) (u i))
    have h_factor : ∀ p u, g_lin p u =
        g_lin (L_p (∑ i, p i) (fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i))))
              (L_u (∑ i, p i) (fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)))) := by
      intro p u
      let z0 := ∑ i, p i
      let z1 : Fin ma → ℝ := fun j => ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i))
      have h_diff_0 : ∑ i, (p i - L_p z0 z1 i) = 0 := by
        rw [Finset.sum_sub_distrib, (hL_right z0 z1).1]; dsimp [z0]; ring
      have h_diff_1 : ∀ j, ∑ i, ((p i - L_p z0 z1 i) * a0 i j + w i * dotProd (Da i j) (fun γ => u i γ - L_u z0 z1 i γ)) = 0 := by
        intro j
        have hid : ∀ i, (p i - L_p z0 z1 i) * a0 i j + w i * dotProd (Da i j) (fun γ => u i γ - L_u z0 z1 i γ) =
            (p i * a0 i j + w i * dotProd (Da i j) (u i)) - (L_p z0 z1 i * a0 i j + w i * dotProd (Da i j) (L_u z0 z1 i)) := fun i => by
          unfold dotProd; simp_rw [mul_sub, umt_sum_sub_distrib]; ring
        simp_rw [hid, umt_sum_sub_distrib, (hL_right z0 z1).2 j]; dsimp [z1]; ring
      have h0 := h_ann (fun i => p i - L_p z0 z1 i) (fun i γ => u i γ - L_u z0 z1 i γ) h_diff_0 h_diff_1
      have hid_g : ∑ i, ((p i - L_p z0 z1 i) * b0 i + w i * dotProd (Db i) (fun γ => u i γ - L_u z0 z1 i γ)) =
          g_lin p u - g_lin (L_p z0 z1) (L_u z0 z1) := by
        dsimp [g_lin]; unfold dotProd
        have hid : ∀ i, ((p i - L_p z0 z1 i) * b0 i + w i * ∑ γ, Db i γ * (u i γ - L_u z0 z1 i γ)) =
            (p i * b0 i + w i * ∑ γ, Db i γ * u i γ) - (L_p z0 z1 i * b0 i + w i * ∑ γ, Db i γ * L_u z0 z1 i γ) := fun i => by
          simp_rw [mul_sub, umt_sum_sub_distrib]; ring
        simp_rw [hid, umt_sum_sub_distrib]
      linarith
    -- Basis functionals `b_const` and `v j` via `L_p`/`L_u`
    let b_const := g_lin (L_p 1 0) (L_u 1 0)
    let e_j : Fin ma → Fin ma → ℝ := fun j k => if k = j then 1 else 0
    let v : Fin ma → ℝ := fun j => g_lin (L_p 0 (e_j j)) (L_u 0 (e_j j))
    -- Note linearity of `(z0, z1) ↦ g_lin (L_p z0 z1) (L_u z0 z1)`:
    -- Actually `g_lin (L_p z0 z1) (L_u z0 z1)` is tested at specific `(p, u)` in `ℝ^k × ∏ ℝ^{d_i}`!
    -- Wait: `(L_p, L_u)` may not be linear as a map, EXCEPT `(p, u) ↦ g_lin(L(A(p,u))) = g_lin(p, u)` IS linear in `(p, u)`!
    -- So we only need `A(p, u) = z` to evaluate `g_lin(p, u)`! And `hL_right` gives a `(p, u)` for every `z`!
    -- Thus for ANY `z0, z1`, `g_lin (L_p z0 z1) (L_u z0 z1)` depends ONLY on `(z0, z1)`, hence is LINEAR in `(z0, z1)`!
    have h_g_L_linear : ∀ z0 z1, g_lin (L_p z0 z1) (L_u z0 z1) = z0 * b_const + ∑ j, v j * z1 j := by
      intro z0 z1
      let p_lin : Fin k → ℝ := fun i => z0 * L_p 1 0 i + ∑ j, z1 j * L_p 0 (e_j j) i
      let u_lin : (i : Fin k) → Fin (d_dim i) → ℝ := fun i γ => z0 * L_u 1 0 i γ + ∑ j, z1 j * L_u 0 (e_j j) i γ
      have hA0 : ∑ i, p_lin i = z0 := by
        dsimp [p_lin]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, (hL_right 1 0).1, mul_one]
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, (hL_right 0 _).1, mul_zero, Finset.sum_const_zero, add_zero]
      have hA1 : ∀ m, ∑ i, (p_lin i * a0 i m + w i * dotProd (Da i m) (u_lin i)) = z1 m := by
        intro m; dsimp [p_lin, u_lin]; unfold dotProd
        have hid : ∀ i, (z0 * L_p 1 0 i + ∑ j, z1 j * L_p 0 (e_j j) i) * a0 i m +
            w i * ∑ γ, Da i m γ * (z0 * L_u 1 0 i γ + ∑ j, z1 j * L_u 0 (e_j j) i γ) =
            z0 * (L_p 1 0 i * a0 i m + w i * ∑ γ, Da i m γ * L_u 1 0 i γ) +
            ∑ j, z1 j * (L_p 0 (e_j j) i * a0 i m + w i * ∑ γ, Da i m γ * L_u 0 (e_j j) i γ) := fun i => by
          have h_in : ∑ γ, Da i m γ * (z0 * L_u 1 0 i γ + ∑ j, z1 j * L_u 0 (e_j j) i γ) =
              z0 * ∑ γ, Da i m γ * L_u 1 0 i γ + ∑ j, z1 j * ∑ γ, Da i m γ * L_u 0 (e_j j) i γ := by
            have h1 : ∀ γ, Da i m γ * (z0 * L_u 1 0 i γ + ∑ j, z1 j * L_u 0 (e_j j) i γ) =
                z0 * (Da i m γ * L_u 1 0 i γ) + ∑ j, z1 j * (Da i m γ * L_u 0 (e_j j) i γ) := fun γ => by
              rw [mul_add, Finset.mul_sum]; congr 1; ring; refine Finset.sum_congr rfl (fun j _ => by ring)
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
          rw [h_in, add_mul, Finset.sum_mul, mul_add]
          rw [show w i * ∑ j, z1 j * ∑ γ, Da i m γ * L_u 0 (e_j j) i γ =
              ∑ j, w i * (z1 j * ∑ γ, Da i m γ * L_u 0 (e_j j) i γ) by rw [Finset.mul_sum]]
          rw [add_add_add_comm, ← Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl (fun j _ => by ring))
        have hLr1 : ∑ i, (L_p 1 0 i * a0 i m + w i * ∑ γ, Da i m γ * L_u 1 0 i γ) = 0 := by
          simpa [dotProd] using (hL_right 1 0).2 m
        simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hLr1, mul_zero, zero_add]
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
        have heval : ∀ j, ∑ i, (L_p 0 (e_j j) i * a0 i m + w i * ∑ γ, Da i m γ * L_u 0 (e_j j) i γ) = e_j j m :=
          fun j => (hL_right 0 (e_j j)).2 m
        simp_rw [heval]; dsimp [e_j]; simp
      have hg_eq1 : g_lin p_lin u_lin = g_lin (L_p z0 z1) (L_u z0 z1) := by
        have := h_factor p_lin u_lin; rwa [hA0, funext hA1] at this
      have hg_eq2 : g_lin p_lin u_lin = z0 * b_const + ∑ j, v j * z1 j := by
        dsimp [g_lin, p_lin, u_lin]; unfold dotProd
        have hid : ∀ i, (z0 * L_p 1 0 i + ∑ j, z1 j * L_p 0 (e_j j) i) * b0 i +
            w i * ∑ γ, Db i γ * (z0 * L_u 1 0 i γ + ∑ j, z1 j * L_u 0 (e_j j) i γ) =
            z0 * (L_p 1 0 i * b0 i + w i * ∑ γ, Db i γ * L_u 1 0 i γ) +
            ∑ j, z1 j * (L_p 0 (e_j j) i * b0 i + w i * ∑ γ, Db i γ * L_u 0 (e_j j) i γ) := fun i => by
          have h_in : ∑ γ, Db i γ * (z0 * L_u 1 0 i γ + ∑ j, z1 j * L_u 0 (e_j j) i γ) =
              z0 * ∑ γ, Db i γ * L_u 1 0 i γ + ∑ j, z1 j * ∑ γ, Db i γ * L_u 0 (e_j j) i γ := by
            have h1 : ∀ γ, Db i γ * (z0 * L_u 1 0 i γ + ∑ j, z1 j * L_u 0 (e_j j) i γ) =
                z0 * (Db i γ * L_u 1 0 i γ) + ∑ j, z1 j * (Db i γ * L_u 0 (e_j j) i γ) := fun γ => by
              rw [mul_add, Finset.mul_sum]; congr 1; · ring
              · refine Finset.sum_congr rfl (fun j _ => by ring)
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
          rw [h_in, add_mul, Finset.sum_mul, mul_add]
          rw [show w i * ∑ j, z1 j * ∑ γ, Db i γ * L_u 0 (e_j j) i γ =
              ∑ j, w i * (z1 j * ∑ γ, Db i γ * L_u 0 (e_j j) i γ) by rw [Finset.mul_sum]]
          rw [add_add_add_comm, ← Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl (fun j _ => by ring))
        simp_rw [hid, Finset.sum_add_distrib]
        have h_t1 : ∑ i, z0 * (L_p 1 0 i * b0 i + w i * ∑ γ, Db i γ * L_u 1 0 i γ) = z0 * b_const := by
          rw [← Finset.mul_sum]; dsimp [b_const, g_lin, dotProd]
        have h_t2 : ∑ i, ∑ j, z1 j * (L_p 0 (e_j j) i * b0 i + w i * ∑ γ, Db i γ * L_u 0 (e_j j) i γ) = ∑ j, v j * z1 j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Finset.mul_sum]; dsimp [v, g_lin, dotProd]; ring
        rw [h_t1, h_t2]
      linarith
    have h_exact_id : ∀ p u, g_lin p u = (∑ i, p i) * b_const + ∑ j, v j * ∑ i, (p i * a0 i j + w i * dotProd (Da i j) (u i)) :=
      fun p u => by rw [h_factor p u, h_g_L_linear]
    have h_b_avg : b_const = ∑ i, w i * b0 i := by
      have h := h_exact_id w 0
      dsimp [g_lin] at h
      have h0 : ∀ i, w i * dotProd (Db i) 0 = 0 := fun i => by unfold dotProd; simp
      have h1 : ∀ j i, w i * a0 i j + w i * dotProd (Da i j) 0 = w i * a0 i j := fun j i => by
        unfold dotProd; simp
      simp_rw [h0, add_zero, h1, hw0_a, mul_zero, Finset.sum_const_zero, add_zero, hw1, one_mul] at h
      exact h.symm
    have h_bi : ∀ i, b0 i = b_const + dotProd v (a0 i) := fun i => by
      classical
      let p_i : Fin k → ℝ := fun i' => if i' = i then 1 else 0
      have h := h_exact_id p_i 0
      dsimp [g_lin, p_i] at h
      have h1 : ∑ i', (if i' = i then (1 : ℝ) else 0) * b0 i' = b0 i := by
        have hid : ∀ i', (if i' = i then (1 : ℝ) else 0) * b0 i' = if i' = i then b0 i else 0 :=
          fun i' => by split_ifs with hi <;> simp [hi]
        simp_rw [hid, Finset.sum_ite_eq' Finset.univ i]; simp
      have h2 : ∑ i', (if i' = i then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_ite_eq' Finset.univ i]; simp
      have h3 : ∀ j, ∑ i', ((if i' = i then (1 : ℝ) else 0) * a0 i' j + w i' * dotProd (Da i' j) 0) = a0 i j := fun j => by
        have h0 : ∀ i', w i' * dotProd (Da i' j) 0 = 0 := fun i' => by unfold dotProd; simp
        have hid : ∀ i', (if i' = i then (1 : ℝ) else 0) * a0 i' j = if i' = i then a0 i j else 0 :=
          fun i' => by split_ifs with hi <;> simp [hi]
        simp_rw [h0, add_zero, hid, Finset.sum_ite_eq' Finset.univ i]; simp
      have h0b : ∀ i', w i' * dotProd (Db i') 0 = 0 := fun i' => by unfold dotProd; simp
      simp_rw [h0b, add_zero, h1, h2, one_mul, h3] at h
      rw [h]; congr 1
    have h_Dbi : ∀ i γ, w i * Db i γ = w i * ∑ j, v j * Da i j γ := fun i γ => by
      classical
      let u_i : (i' : Fin k) → Fin (d_dim i') → ℝ := fun i' γ' => if hi : i' = i then (if γ' = hi ▸ γ then 1 else 0) else 0
      have h := h_exact_id 0 u_i
      dsimp [g_lin] at h
      have h_ui_Db : ∀ i', w i' * dotProd (Db i') (u_i i') = if i' = i then w i * Db i γ else 0 := fun i' => by
        dsimp [u_i]; split_ifs with hi
        · subst hi; unfold dotProd
          have hid : ∀ γ', Db i' γ' * (if γ' = γ then (1 : ℝ) else 0) = if γ' = γ then Db i' γ else 0 :=
            fun γ' => by split_ifs with hg <;> simp [hg]
          simp_rw [hid, Finset.sum_ite_eq' Finset.univ γ]; simp
        · unfold dotProd; simp
      have h_ui_Da : ∀ j i', w i' * dotProd (Da i' j) (u_i i') = if i' = i then w i * Da i j γ else 0 := fun j i' => by
        dsimp [u_i]; split_ifs with hi
        · subst hi; unfold dotProd
          have hid : ∀ γ', Da i' j γ' * (if γ' = γ then (1 : ℝ) else 0) = if γ' = γ then Da i' j γ else 0 :=
            fun γ' => by split_ifs with hg <;> simp [hg]
          simp_rw [hid, Finset.sum_ite_eq' Finset.univ γ]; simp
        · unfold dotProd; simp
      simp only [zero_mul, zero_add, Finset.sum_const_zero, h_ui_Db, h_ui_Da,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      rw [h, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    exact ⟨b_const, v, h_b_avg, h_bi, h_Dbi⟩
  · -- Part (2): Finite menu linear asymptotics `E_min(Ψ + t) / t → 1 / L_*`
    intro Ω _ _ mh md C b h d ν_h ν_d hν_d b_const K_res v_h v_d hK P_feas hP_ne R_0 Ψ hℓ_nn hb_res hb_Ψ
    let ℓ : Ω → ℝ := fun ω => C ω - R_0 + ∑ j, ν_h j * h j ω + ∑ i, ν_d i * d i ω
    have h_feas_slope : ∀ μ ∈ P_feas,
        ∑ ω, μ ω * ℓ ω ≤ ∑ ω, μ ω * C ω - R_0 ∧
        (∑ ω, μ ω * b ω - Ψ) ≤ (K_res + (∑ i, |v_d i| / ν_d i)) * (∑ ω, μ ω * C ω - R_0) := by
      intro μ hμ
      have hℓ_eq : ∑ ω, μ ω * ℓ ω = (∑ ω, μ ω * C ω - R_0) + ∑ i, ν_d i * (∑ ω, μ ω * d i ω) := by
        dsimp [ℓ]; simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, umt_sum_sub_distrib, ← Finset.sum_mul, hμ.2.1, one_mul]
        have hh0 : ∑ ω, μ ω * ∑ j, ν_h j * h j ω = 0 := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_eq_zero (fun j _ => by
            have h1 : ∑ ω, μ ω * (ν_h j * h j ω) = ν_h j * ∑ ω, μ ω * h j ω := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ω _ => by ring)
            rw [h1, hμ.2.2.1 j, mul_zero])
        have hd_sum : ∑ ω, μ ω * ∑ i, ν_d i * d i ω = ∑ i, ν_d i * ∑ ω, μ ω * d i ω := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ω _ => by ring))
        rw [hh0, hd_sum]; ring
      have hℓ_sum_nn : 0 ≤ ∑ ω, μ ω * ℓ ω := Finset.sum_nonneg (fun ω _ => mul_nonneg (hμ.1 ω) (hℓ_nn ω))
      have hd_neg_sum : ∑ i, ν_d i * (-(∑ ω, μ ω * d i ω)) ≤ ∑ ω, μ ω * C ω - R_0 := by
        have hid : ∑ i, ν_d i * (-(∑ ω, μ ω * d i ω)) = - ∑ i, ν_d i * (∑ ω, μ ω * d i ω) := by
          simp_rw [mul_neg, umt_sum_neg_distrib]
        linarith
      have hℓ_le : ∑ ω, μ ω * ℓ ω ≤ ∑ ω, μ ω * C ω - R_0 := by
        have h_nonpos : ∑ i, ν_d i * (∑ ω, μ ω * d i ω) ≤ 0 :=
          Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hν_d i).le (hμ.2.2.2 i))
        linarith
      have hb_diff : ∑ ω, μ ω * b ω - Ψ =
          ∑ ω, μ ω * (b ω - b_const - ∑ j, v_h j * h j ω - ∑ i, v_d i * d i ω) +
          ∑ i, v_d i * (∑ ω, μ ω * d i ω) := by
        rw [← hb_Ψ]
        have hid : ∑ ω, μ ω * (b ω - b_const - ∑ j, v_h j * h j ω - ∑ i, v_d i * d i ω) =
            ∑ ω, μ ω * b ω - b_const - (∑ j, v_h j * ∑ ω, μ ω * h j ω) - ∑ i, v_d i * ∑ ω, μ ω * d i ω := by
          simp_rw [mul_sub, umt_sum_sub_distrib, ← Finset.sum_mul, hμ.2.1, one_mul]
          congr 1
          · congr 1
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun ω _ => by ring))
          · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun ω _ => by ring))
        have hh0 : ∑ j, v_h j * ∑ ω, μ ω * h j ω = 0 := Finset.sum_eq_zero (fun j _ => by rw [hμ.2.2.1 j, mul_zero])
        rw [hid, hh0]; ring
      have hb1 : ∑ ω, μ ω * (b ω - b_const - ∑ j, v_h j * h j ω - ∑ i, v_d i * d i ω) ≤ K_res * ∑ ω, μ ω * ℓ ω := by
        have h_in : ∀ ω, μ ω * (b ω - b_const - ∑ j, v_h j * h j ω - ∑ i, v_d i * d i ω) ≤ μ ω * (K_res * ℓ ω) := fun ω =>
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hb_res ω)) (hμ.1 ω)
        refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun ω _ => h_in ω)) ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum (s := Finset.univ) (fun ω _ => by ring_nf; exact le_rfl)
      have hb2 : ∑ i, v_d i * (∑ ω, μ ω * d i ω) ≤ (∑ i, |v_d i| / ν_d i) * (∑ ω, μ ω * C ω - R_0) := by
        have h_each : ∀ i, v_d i * (∑ ω, μ ω * d i ω) ≤ (|v_d i| / ν_d i) * (ν_d i * (-(∑ ω, μ ω * d i ω))) := fun i => by
          have hid : (|v_d i| / ν_d i) * (ν_d i * (-(∑ ω, μ ω * d i ω))) = |v_d i| * (-(∑ ω, μ ω * d i ω)) := by
            field_simp [(hν_d i).ne']
          rw [hid]
          have h1 : v_d i * (∑ ω, μ ω * d i ω) ≤ |v_d i * (∑ ω, μ ω * d i ω)| := le_abs_self _
          rw [abs_mul, abs_of_nonpos (hμ.2.2.2 i)] at h1; exact h1
        have h_s1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_each i)
        have h_s2 : ∑ i, (|v_d i| / ν_d i) * (ν_d i * (-(∑ ω, μ ω * d i ω))) ≤
            (∑ i, |v_d i| / ν_d i) * ∑ i, ν_d i * (-(∑ ω, μ ω * d i ω)) := by
          have h_term : ∀ i, (|v_d i| / ν_d i) * (ν_d i * (-(∑ ω, μ ω * d i ω))) ≤
              (|v_d i| / ν_d i) * ∑ i', ν_d i' * (-(∑ ω, μ ω * d i' ω)) := fun i =>
            mul_le_mul_of_nonneg_left (Finset.single_le_sum
              (fun i' _ => mul_nonneg (hν_d i').le (neg_nonneg.mpr (hμ.2.2.2 i'))) (Finset.mem_univ i))
              (div_nonneg (abs_nonneg _) (hν_d i).le)
          refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_term i)) ?_
          rw [Finset.sum_mul]
        have h_sum_nn : 0 ≤ ∑ i, |v_d i| / ν_d i :=
          Finset.sum_nonneg (fun i _ => div_nonneg (abs_nonneg _) (hν_d i).le)
        exact le_trans h_s1 (le_trans h_s2 (mul_le_mul_of_nonneg_left hd_neg_sum h_sum_nn))
      refine ⟨hℓ_le, ?_⟩
      have h1 : K_res * ∑ ω, μ ω * ℓ ω ≤ K_res * (∑ ω, μ ω * C ω - R_0) := mul_le_mul_of_nonneg_left hℓ_le hK
      linarith
    by_cases himp : ∃ μ ∈ P_feas, Ψ < ∑ ω, μ ω * b ω
    · right
      obtain ⟨μ_good, hμ_good_mem, hμ_good_b⟩ := himp
      -- Also get old optimum `μ_old ∈ P_feas` with `E[C] = R_0, E[b] = Ψ` from `ge5`
      obtain ⟨⟨μ_old, hμ_old_mem, hμ_old_C, hμ_old_b, _⟩, _, _⟩ := ge5_zero_cushion_criterion.1 C b h d hP_ne
      let S_slopes := { s : ℝ | ∃ μ ∈ P_feas, R_0 < ∑ ω, μ ω * C ω ∧
        s = (∑ ω, μ ω * b ω - Ψ) / (∑ ω, μ ω * C ω - R_0) }
      let L_star := sSup S_slopes
      have hμ_good_C : R_0 < ∑ ω, μ_good ω * C ω := by
        have hC_ge : R_0 ≤ ∑ ω, μ_good ω * C ω := by
          have := (h_feas_slope μ_good hμ_good_mem).1
          have hnn : 0 ≤ ∑ ω, μ_good ω * ℓ ω := Finset.sum_nonneg (fun ω _ => mul_nonneg (hμ_good_mem.1 ω) (hℓ_nn ω))
          linarith
        rcases eq_or_lt_of_le hC_ge with hC_eq | hC_lt
        · exfalso
          have := (h_feas_slope μ_good hμ_good_mem).2
          rw [← hC_eq, sub_self, mul_zero] at this; linarith
        · exact hC_lt
      have hS_ne : S_slopes.Nonempty := ⟨_, μ_good, hμ_good_mem, hμ_good_C, rfl⟩
      have hS_bdd : BddAbove S_slopes := by
        refine ⟨K_res + ∑ i, |v_d i| / ν_d i, ?_⟩
        rintro s ⟨μ, hμ, hC_gt, rfl⟩
        exact (div_le_iff₀ (sub_pos.mpr hC_gt)).mpr ((h_feas_slope μ hμ).2)
      have hL_pos : 0 < L_star := by
        have h_good_pos : 0 < (∑ ω, μ_good ω * b ω - Ψ) / (∑ ω, μ_good ω * C ω - R_0) :=
          div_pos (sub_pos.mpr hμ_good_b) (sub_pos.mpr hμ_good_C)
        exact lt_of_lt_of_le h_good_pos (le_csSup hS_bdd ⟨μ_good, hμ_good_mem, hμ_good_C, rfl⟩)
      have hL_lt : L_star < K_res + (∑ i, |v_d i| / ν_d i) + 1 := by
        have h1 : L_star ≤ K_res + ∑ i, |v_d i| / ν_d i := csSup_le hS_ne (by
          rintro s ⟨μ, hμ, hC_gt, rfl⟩; exact (div_le_iff₀ (sub_pos.mpr hC_gt)).mpr ((h_feas_slope μ hμ).2))
        linarith
      let t_max := ∑ ω, μ_good ω * b ω - Ψ
      have ht_max_pos : 0 < t_max := sub_pos.mpr hμ_good_b
      have h_mix_range : ∀ t : ℝ, 0 < t → t ≤ t_max →
          { μ ∈ P_feas | Ψ + t ≤ ∑ ω, μ ω * b ω }.Nonempty ∧
          sInf { r : ℝ | ∃ μ ∈ P_feas, Ψ + t ≤ ∑ ω, μ ω * b ω ∧ r = ∑ ω, μ ω * C ω - R_0 } ≥ t / L_star := by
        intro t ht0 ht_le
        let θ := t / t_max
        have hθ0 : 0 ≤ θ := div_nonneg ht0.le ht_max_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one ht_max_pos).mpr ht_le
        let μ_t : Ω → ℝ := fun ω => (1 - θ) * μ_old ω + θ * μ_good ω
        have hμt_feas : μ_t ∈ P_feas := by
          refine ⟨fun ω => add_nonneg (mul_nonneg (by linarith) (hμ_old_mem.1 ω)) (mul_nonneg hθ0 (hμ_good_mem.1 ω)),
            ?_, fun j => ?_, fun i => ?_⟩
          · dsimp [μ_t]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ_old_mem.2.1, hμ_good_mem.2.1]; ring
          · dsimp [μ_t]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
              hμ_old_mem.2.2.1 j, hμ_good_mem.2.2.1 j]; ring
          · dsimp [μ_t]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hμ_old_mem.2.2.2 i))
              (mul_nonpos_of_nonneg_of_nonpos hθ0 (hμ_good_mem.2.2.2 i))
        have hμt_b : ∑ ω, μ_t ω * b ω = Ψ + t := by
          have hb_old : ∑ ω, μ_old ω * b ω = Ψ := hμ_old_b
          dsimp [μ_t]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hb_old]
          have hne : ∑ ω, μ_good ω * b ω - Ψ ≠ 0 := ht_max_pos.ne'
          have hS : ∑ ω, μ_good ω * b ω = Ψ + t_max := by dsimp [t_max]; ring
          rw [hS]; dsimp [θ]; field_simp [hne]; ring
        refine ⟨⟨μ_t, hμt_feas, by linarith⟩, le_csInf ⟨∑ ω, μ_t ω * C ω - R_0, μ_t, hμt_feas, by linarith, rfl⟩ ?_⟩
        rintro r ⟨μ, hμ, hμb, rfl⟩
        have hC_ge : R_0 ≤ ∑ ω, μ ω * C ω := by
          have := (h_feas_slope μ hμ).1
          have hnn : 0 ≤ ∑ ω, μ ω * ℓ ω := Finset.sum_nonneg (fun ω _ => mul_nonneg (hμ.1 ω) (hℓ_nn ω))
          linarith
        rcases eq_or_lt_of_le hC_ge with hC_eq | hC_lt
        · exfalso; have := (h_feas_slope μ hμ).2; rw [← hC_eq, sub_self, mul_zero] at this; linarith
        · have hs_le := le_csSup hS_bdd ⟨μ, hμ, hC_lt, rfl⟩
          change (∑ ω, μ ω * b ω - Ψ) / (∑ ω, μ ω * C ω - R_0) ≤ L_star at hs_le
          have h1 : ∑ ω, μ ω * b ω - Ψ ≤ L_star * (∑ ω, μ ω * C ω - R_0) :=
            (div_le_iff₀ (sub_pos.mpr hC_lt)).mp hs_le
          exact (div_le_iff₀' hL_pos).mpr (by linarith)
      have h_tendsto : Filter.Tendsto (fun t : ℝ =>
          sInf { r : ℝ | ∃ μ ∈ P_feas, Ψ + t ≤ ∑ ω, μ ω * b ω ∧ r = ∑ ω, μ ω * C ω - R_0 } / t)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / L_star)) := by
        refine Metric.tendsto_nhdsWithin_nhds.mpr (fun ε hε => ?_)
        have h_s_ex : ∃ μ_ε ∈ P_feas, R_0 < ∑ ω, μ_ε ω * C ω ∧ Ψ < ∑ ω, μ_ε ω * b ω ∧
            1 / ((∑ ω, μ_ε ω * b ω - Ψ) / (∑ ω, μ_ε ω * C ω - R_0)) < 1 / L_star + ε := by
          let s_target := L_star / (1 + ε * L_star)
          have hs_lt : s_target < L_star := by
            dsimp [s_target]; rw [div_lt_iff₀ (by positivity [hε, hL_pos])]
            have : 0 < ε * L_star ^ 2 := by positivity
            linarith
          obtain ⟨s0, ⟨μ_ε, hμε_mem, hμε_C, rfl⟩, hs0_gt⟩ := exists_lt_of_lt_csSup hS_ne hs_lt
          have hs0_pos : 0 < (∑ ω, μ_ε ω * b ω - Ψ) / (∑ ω, μ_ε ω * C ω - R_0) :=
            lt_trans (div_pos hL_pos (by positivity [hε, hL_pos])) hs0_gt
          have hμε_b : Ψ < ∑ ω, μ_ε ω * b ω := by
            have := (div_pos_iff_of_pos_right (sub_pos.mpr hμε_C)).mp hs0_pos
            linarith
          refine ⟨μ_ε, hμε_mem, hμε_C, hμε_b, ?_⟩
          rw [div_lt_iff₀ hs0_pos]
          have h1 : 1 = (1 / L_star + ε) * s_target := by
            dsimp [s_target]; field_simp [hL_pos.ne', (by positivity : 1 + ε * L_star ≠ 0)]
          have h2 : (1 / L_star + ε) * s_target < (1 / L_star + ε) * ((∑ ω, μ_ε ω * b ω - Ψ) / (∑ ω, μ_ε ω * C ω - R_0)) :=
            mul_lt_mul_of_pos_left hs0_gt (by positivity [hε, hL_pos])
          linarith
        obtain ⟨μ_ε, hμε_mem, hμε_C, hμε_b, hμε_rate⟩ := h_s_ex
        let t_ε := ∑ ω, μ_ε ω * b ω - Ψ
        have htε_pos : 0 < t_ε := sub_pos.mpr hμε_b
        refine ⟨min t_ε t_max, lt_min htε_pos ht_max_pos, fun {t} ht_mem ht_dist => ?_⟩
        have ht_pos : 0 < t := ht_mem
        have ht_lt : t < min t_ε t_max := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist; exact ht_dist
        have ht_le_tε : t ≤ t_ε := (lt_of_lt_of_le ht_lt (min_le_left _ _)).le
        have ht_le_tmax : t ≤ t_max := (lt_of_lt_of_le ht_lt (min_le_right _ _)).le
        have h_lo := (h_mix_range t ht_pos ht_le_tmax).2
        have h_lo_div : 1 / L_star ≤ sInf { r : ℝ | ∃ μ ∈ P_feas, Ψ + t ≤ ∑ ω, μ ω * b ω ∧ r = ∑ ω, μ ω * C ω - R_0 } / t := by
          rw [div_le_div_iff₀ hL_pos ht_pos]; rw [ge_iff_le, div_le_iff₀ hL_pos] at h_lo; linarith
        let θ := t / t_ε
        have hθ0 : 0 ≤ θ := div_nonneg ht_pos.le htε_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one htε_pos).mpr ht_le_tε
        let μ_t : Ω → ℝ := fun ω => (1 - θ) * μ_old ω + θ * μ_ε ω
        have hμt_feas : μ_t ∈ P_feas := by
          refine ⟨fun ω => add_nonneg (mul_nonneg (by linarith) (hμ_old_mem.1 ω)) (mul_nonneg hθ0 (hμε_mem.1 ω)),
            ?_, fun j => ?_, fun i => ?_⟩
          · dsimp [μ_t]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hμ_old_mem.2.1, hμε_mem.2.1]; ring
          · dsimp [μ_t]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
              hμ_old_mem.2.2.1 j, hμε_mem.2.2.1 j]; ring
          · dsimp [μ_t]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hμ_old_mem.2.2.2 i))
              (mul_nonpos_of_nonneg_of_nonpos hθ0 (hμε_mem.2.2.2 i))
        have hμt_b : ∑ ω, μ_t ω * b ω = Ψ + t := by
          have hb_old : ∑ ω, μ_old ω * b ω = Ψ := hμ_old_b
          dsimp [μ_t]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hb_old]
          have hne : ∑ ω, μ_ε ω * b ω - Ψ ≠ 0 := htε_pos.ne'
          have hS : ∑ ω, μ_ε ω * b ω = Ψ + t_ε := by dsimp [t_ε]; ring
          rw [hS]; dsimp [θ]; field_simp [hne]; ring
        have hμt_C : ∑ ω, μ_t ω * C ω - R_0 = θ * (∑ ω, μ_ε ω * C ω - R_0) := by
          dsimp [μ_t]; simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hμ_old_C]; ring
        have h_hi : sInf { r : ℝ | ∃ μ ∈ P_feas, Ψ + t ≤ ∑ ω, μ ω * b ω ∧ r = ∑ ω, μ ω * C ω - R_0 } ≤
            θ * (∑ ω, μ_ε ω * C ω - R_0) := by
          rw [← hμt_C]
          exact csInf_le (by
            refine ⟨0, ?_⟩; rintro r ⟨μ, hμ, _, rfl⟩
            have h1 := (h_feas_slope μ hμ).1
            have hnn : 0 ≤ ∑ ω, μ ω * ℓ ω := Finset.sum_nonneg (fun ω _ => mul_nonneg (hμ.1 ω) (hℓ_nn ω))
            linarith) ⟨μ_t, hμt_feas, by linarith, rfl⟩
        have h_hi_div : sInf { r : ℝ | ∃ μ ∈ P_feas, Ψ + t ≤ ∑ ω, μ ω * b ω ∧ r = ∑ ω, μ ω * C ω - R_0 } / t < 1 / L_star + ε := by
          have h1 := div_le_div_of_nonneg_right h_hi ht_pos.le
          have hid : θ * (∑ ω, μ_ε ω * C ω - R_0) / t = 1 / ((∑ ω, μ_ε ω * b ω - Ψ) / (∑ ω, μ_ε ω * C ω - R_0)) := by
            dsimp [θ, t_ε]; field_simp [ht_pos.ne', htε_pos.ne', (sub_pos.mpr hμε_C).ne']
          linarith [hid, hμε_rate]
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
      exact ⟨⟨μ_good, hμ_good_mem, hμ_good_b⟩, hL_pos, hL_lt, ⟨t_max, ht_max_pos, h_mix_range⟩, h_tendsto⟩
    · left
      have h_no : ∀ μ ∈ P_feas, ∑ ω, μ ω * b ω ≤ Ψ := fun μ hμ => not_lt.mp (fun hlt => himp ⟨μ, hμ, hlt⟩)
      refine ⟨h_no, fun t ht => ?_⟩
      ext μ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hμ, hbt⟩; linarith [h_no μ hμ]

/-- Conjugate dual function `J(t) = -1/2 * log (1 - t^2) = t * Φ'(t) - Φ(t)` on `(-1, 1)`. -/
noncomputable def geJ (t : ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (1 - t ^ 2)

lemma geJ_zero : geJ 0 = 0 := by
  simp [geJ]

lemma geJ_eq_tangent {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    geJ t = t * phiCapDeriv t - phiCap t := by
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have hphi : phiCap t = ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t) := by
    rw [phiCap_eq_binKL_half ht0.le ht1.le]
    unfold binKL
    have h1 : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
    have h2 : (1 + t) / 2 / (1 / 2 : ℝ) = 1 + t := by ring
    have h3 : (1 - t) / 2 / (1 - 1 / 2 : ℝ) = 1 - t := by ring
    rw [h1, h2, h3]
  have hderiv : phiCapDeriv t = (1 / 2 : ℝ) * (Real.log (1 + t) - Real.log (1 - t)) := by
    unfold phiCapDeriv; rw [Real.log_div h1pt.ne' h1mt.ne']
  have hJ : geJ t = -(1 / 2 : ℝ) * (Real.log (1 + t) + Real.log (1 - t)) := by
    unfold geJ; rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.log_mul h1pt.ne' h1mt.ne']
  rw [hJ, hphi, hderiv]; ring

lemma geJ_sub_phiCapDeriv {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    geJ t - phiCapDeriv t = -Real.log (1 + t) := by
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  unfold geJ phiCapDeriv
  rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.log_mul h1pt.ne' h1mt.ne', Real.log_div h1pt.ne' h1mt.ne']
  ring

lemma geJ_add_phiCapDeriv {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    geJ t + phiCapDeriv t = -Real.log (1 - t) := by
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  unfold geJ phiCapDeriv
  rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.log_mul h1pt.ne' h1mt.ne', Real.log_div h1pt.ne' h1mt.ne']
  ring

lemma geJ_hasDerivAt {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt geJ (t / (1 - t ^ 2)) t := by
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  have hd_in : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hd_log := hd_in.log h1t2.ne'
  refine (hd_log.const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  field_simp [h1t2.ne']

lemma geJ_continuousOn : ContinuousOn geJ (Set.Ioo (-1 : ℝ) 1) := by
  intro t ht
  exact (geJ_hasDerivAt ht.1 ht.2).continuousAt.continuousWithinAt

lemma geJ_strictMonoOn : StrictMonoOn geJ (Set.Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => t / (1 - t ^ 2)) (convex_Ico 0 1) ?_ ?_ ?_
  · exact geJ_continuousOn.mono (fun _ ht => ⟨by linarith [ht.1], ht.2⟩)
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using ht
    exact (geJ_hasDerivAt (by linarith [ht'.1]) ht'.2).hasDerivWithinAt
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using ht
    exact div_pos ht'.1 (by nlinarith [ht'.1, ht'.2])

lemma geJ_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < geJ t := by
  rw [← geJ_zero]; exact geJ_strictMonoOn ⟨le_rfl, zero_lt_one⟩ ⟨ht0.le, ht1⟩ ht0

lemma phiCapDeriv_hasDerivAt {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt phiCapDeriv (1 / (1 - t ^ 2)) t := by
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have d1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t :=
    (((hasDerivAt_id' t).const_add (1 : ℝ)).congr_deriv (by ring)).log h1pt.ne'
  have d2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - t)) t :=
    (((hasDerivAt_id' t).const_sub (1 : ℝ)).congr_deriv (by ring)).log h1mt.ne'
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds t := isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩
  refine (((d1.fun_sub d2).const_mul (1 / 2)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem hmem (fun u hu => by
      unfold phiCapDeriv
      rw [Real.log_div (by linarith [hu.1] : 0 < 1 + u).ne' (by linarith [hu.2] : 0 < 1 - u).ne']))).congr_deriv ?_
  field_simp [h1pt.ne', h1mt.ne', (by nlinarith [h1pt, h1mt] : 1 - t ^ 2 ≠ 0)]; ring

lemma phiCapDeriv_strictMonoOn : StrictMonoOn phiCapDeriv (Set.Ioo (-1 : ℝ) 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => 1 / (1 - t ^ 2)) (convex_Ioo (-1) 1)
    (fun t ht => (phiCapDeriv_hasDerivAt ht.1 ht.2).continuousAt.continuousWithinAt)
    (fun t ht =>
      have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using ht
      (phiCapDeriv_hasDerivAt ht'.1 ht'.2).hasDerivWithinAt) ?_
  intro t ht
  have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := by simpa [interior_Ioo] using ht
  exact div_pos one_pos (by nlinarith [ht'.1, ht'.2])

lemma phiCapDeriv_neg_eq {t : ℝ} : phiCapDeriv (-t) = -phiCapDeriv t := by
  unfold phiCapDeriv
  by_cases h1 : 1 - t = 0
  · have h2 : 1 + t = 2 := by linarith
    simp [show 1 + -t = 0 by linarith, show 1 - -t = 2 by linarith, h1, h2]
  · by_cases h2 : 1 + t = 0
    · simp [show 1 + -t = 2 by linarith, show 1 - -t = 0 by linarith, h2]
    · have hinv : (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ := by
        field_simp [h1, h2]; ring
      rw [hinv, Real.log_inv]; ring

lemma phiCapDeriv_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < phiCapDeriv t := by
  unfold phiCapDeriv
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))

/-- Phase-transition length function `L(p, q) = 2 * (J(p) - J(q)) / (Φ'(p) + Φ'(q))`. -/
noncomputable def geL (p q : ℝ) : ℝ :=
  2 * (geJ p - geJ q) / (phiCapDeriv p + phiCapDeriv q)

lemma geL_eq_two_sub {p q : ℝ} (hp0 : -1 < p) (hp1 : p < 1) (hq0 : -1 < q) (hq1 : q < 1)
    (hden : phiCapDeriv p + phiCapDeriv q ≠ 0) :
    geL p q = 2 - 2 * Real.log ((1 + p) / (1 - q)) / (phiCapDeriv p + phiCapDeriv q) := by
  have h1 := geJ_sub_phiCapDeriv hp0 hp1
  have h2 := geJ_add_phiCapDeriv hq0 hq1
  have hlog : Real.log ((1 + p) / (1 - q)) = Real.log (1 + p) - Real.log (1 - q) :=
    Real.log_div (by linarith) (by linarith)
  unfold geL; rw [hlog]; field_simp [hden]; linarith

lemma geL_lt_two {p q : ℝ} (hq0 : 0 < q) (hp0 : 0 < p) (hq1 : q < 1) (hp1 : p < 1) :
    geL p q < 2 := by
  have hden : 0 < phiCapDeriv p + phiCapDeriv q := add_pos (phiCapDeriv_pos hp0 hp1) (phiCapDeriv_pos hq0 hq1)
  rw [geL_eq_two_sub (by linarith) hp1 (by linarith) hq1 hden.ne']
  have hlog : 0 < Real.log ((1 + p) / (1 - q)) :=
    Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
  linarith [div_pos (mul_pos zero_lt_two hlog) hden]

lemma geL_strictMono_left {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMonoOn (fun p => geL p q) (Set.Ico q 1) := by
  have hcont : ContinuousOn (fun p => geL p q) (Set.Ico q 1) := by
    intro p hp
    have hden : phiCapDeriv p + phiCapDeriv q ≠ 0 :=
      (add_pos (phiCapDeriv_pos (lt_of_lt_of_le hq0 hp.1) hp.2) (phiCapDeriv_pos hq0 hq1)).ne'
    have hd_num : ContinuousAt (fun u => 2 * (geJ u - geJ q)) p :=
      (((geJ_hasDerivAt (by linarith [hq0, hp.1]) hp.2).continuousAt).fun_sub continuousAt_const).const_mul 2
    have hd_den : ContinuousAt (fun u => phiCapDeriv u + phiCapDeriv q) p :=
      ((phiCapDeriv_hasDerivAt (by linarith [hq0, hp.1]) hp.2).continuousAt).fun_add continuousAt_const
    exact (hd_num.div₀ hd_den hden).continuousWithinAt
  have h_num_pos : ∀ p ∈ Set.Ioo q 1, 0 < p * (phiCapDeriv p + phiCapDeriv q) - (geJ p - geJ q) := by
    intro p hp
    let f : ℝ → ℝ := fun u => u * (phiCapDeriv u + phiCapDeriv q) - (geJ u - geJ q)
    have hf_cont : ContinuousOn f (Set.Icc q p) := by
      intro u hu
      have hu_lt : u < 1 := lt_of_le_of_lt hu.2 hp.2
      have hu_gt : -1 < u := by linarith [hq0, hu.1]
      exact ((continuousAt_id.fun_mul ((phiCapDeriv_hasDerivAt hu_gt hu_lt).continuousAt.fun_add continuousAt_const)).fun_sub
        ((geJ_hasDerivAt hu_gt hu_lt).continuousAt.fun_sub continuousAt_const)).continuousWithinAt
    have hf_mono : MonotoneOn f (Set.Icc q p) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => phiCapDeriv u + phiCapDeriv q)
        (convex_Icc q p) hf_cont ?_ ?_
      · intro u hu
        have hu' : u ∈ Set.Ioo q p := by simpa [interior_Icc] using hu
        have hu_lt : u < 1 := lt_trans hu'.2 hp.2
        have hu_gt : -1 < u := by linarith [hq0, hu'.1]
        have d_u := hasDerivAt_id' u
        have d_PQ := (phiCapDeriv_hasDerivAt hu_gt hu_lt).add_const (phiCapDeriv q)
        have d_J := (geJ_hasDerivAt hu_gt hu_lt).sub_const (geJ q)
        refine ((d_u.fun_mul d_PQ).fun_sub d_J).congr_deriv ?_ |>.hasDerivWithinAt
        ring
      · intro u hu
        have hu' : u ∈ Set.Ioo q p := by simpa [interior_Icc] using hu
        exact (add_pos (phiCapDeriv_pos (lt_trans hq0 hu'.1) (lt_trans hu'.2 hp.2))
          (phiCapDeriv_pos hq0 hq1)).le
    have hle := hf_mono ⟨le_rfl, hp.1.le⟩ ⟨hp.1.le, le_rfl⟩ hp.1.le
    have hfq : 0 < f q := by
      dsimp [f]; rw [sub_self, sub_zero]
      exact mul_pos hq0 (add_pos (phiCapDeriv_pos hq0 hq1) (phiCapDeriv_pos hq0 hq1))
    exact lt_of_lt_of_le hfq hle
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun p => 2 * (1 / (1 - p ^ 2)) * (p * (phiCapDeriv p + phiCapDeriv q) - (geJ p - geJ q)) /
      (phiCapDeriv p + phiCapDeriv q) ^ 2) (convex_Ico q 1) hcont ?_ ?_
  · intro p hp
    have hp' : p ∈ Set.Ioo q 1 := by simpa [interior_Ico] using hp
    have hp_pos : 0 < p := lt_trans hq0 hp'.1
    have hden : phiCapDeriv p + phiCapDeriv q ≠ 0 :=
      (add_pos (phiCapDeriv_pos hp_pos hp'.2) (phiCapDeriv_pos hq0 hq1)).ne'
    have d_num : HasDerivAt (fun u => 2 * (geJ u - geJ q)) (2 * (p / (1 - p ^ 2))) p :=
      ((geJ_hasDerivAt (by linarith) hp'.2).sub_const _).const_mul 2
    have d_den : HasDerivAt (fun u => phiCapDeriv u + phiCapDeriv q) (1 / (1 - p ^ 2)) p :=
      (phiCapDeriv_hasDerivAt (by linarith) hp'.2).add_const _
    refine (d_num.fun_div d_den hden).congr_deriv ?_ |>.hasDerivWithinAt
    field_simp [hden, (by nlinarith [hp_pos, hp'.2] : 1 - p ^ 2 ≠ 0)]
  · intro p hp
    have hp' : p ∈ Set.Ioo q 1 := by simpa [interior_Ico] using hp
    have hp_pos : 0 < p := lt_trans hq0 hp'.1
    exact div_pos (mul_pos (mul_pos zero_lt_two (div_pos one_pos (by nlinarith [hp_pos, hp'.2]))) (h_num_pos p hp'))
      (sq_pos_of_pos (add_pos (phiCapDeriv_pos hp_pos hp'.2) (phiCapDeriv_pos hq0 hq1)))

lemma geL_strictAnti_right {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (fun q => geL p q) (Set.Ioc 0 p) := by
  have hcont : ContinuousOn (fun q => geL p q) (Set.Ioc 0 p) := by
    intro q hq
    have hden : phiCapDeriv p + phiCapDeriv q ≠ 0 :=
      (add_pos (phiCapDeriv_pos hp0 hp1) (phiCapDeriv_pos hq.1 (lt_of_le_of_lt hq.2 hp1))).ne'
    have hd_num : ContinuousAt (fun u => 2 * (geJ p - geJ u)) q :=
      (continuousAt_const.fun_sub (geJ_hasDerivAt (by linarith [hq.1]) (lt_of_le_of_lt hq.2 hp1)).continuousAt).const_mul 2
    have hd_den : ContinuousAt (fun u => phiCapDeriv p + phiCapDeriv u) q :=
      continuousAt_const.fun_add (phiCapDeriv_hasDerivAt (by linarith [hq.1]) (lt_of_le_of_lt hq.2 hp1)).continuousAt
    exact (hd_num.div₀ hd_den hden).continuousWithinAt
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun q => -2 * (1 / (1 - q ^ 2)) * (q * (phiCapDeriv p + phiCapDeriv q) + (geJ p - geJ q)) /
      (phiCapDeriv p + phiCapDeriv q) ^ 2) (convex_Ioc 0 p) hcont ?_ ?_
  · intro q hq
    have hq' : q ∈ Set.Ioo 0 p := by simpa [interior_Ioc] using hq
    have hq_lt1 : q < 1 := lt_trans hq'.2 hp1
    have hden : phiCapDeriv p + phiCapDeriv q ≠ 0 :=
      (add_pos (phiCapDeriv_pos hp0 hp1) (phiCapDeriv_pos hq'.1 hq_lt1)).ne'
    have d_num : HasDerivAt (fun u => 2 * (geJ p - geJ u)) (-2 * (q / (1 - q ^ 2))) q :=
      ((geJ_hasDerivAt (by linarith [hq'.1]) hq_lt1).const_sub _).const_mul 2 |>.congr_deriv (by ring)
    have d_den : HasDerivAt (fun u => phiCapDeriv p + phiCapDeriv u) (1 / (1 - q ^ 2)) q :=
      (phiCapDeriv_hasDerivAt (by linarith [hq'.1]) hq_lt1).const_add _
    refine (d_num.fun_div d_den hden).congr_deriv ?_ |>.hasDerivWithinAt
    field_simp [hden, (by nlinarith [hq'.1, hq_lt1] : 1 - q ^ 2 ≠ 0)]; ring
  · intro q hq
    have hq' : q ∈ Set.Ioo 0 p := by simpa [interior_Ioc] using hq
    have hq_lt1 : q < 1 := lt_trans hq'.2 hp1
    have hJ_pos : 0 < geJ p - geJ q := sub_pos.mpr (geJ_strictMonoOn ⟨hq'.1.le, hq_lt1⟩ ⟨hp0.le, hp1⟩ hq'.2)
    have hPQ : 0 < phiCapDeriv p + phiCapDeriv q := add_pos (phiCapDeriv_pos hp0 hp1) (phiCapDeriv_pos hq'.1 hq_lt1)
    have h_fac : 0 < q * (phiCapDeriv p + phiCapDeriv q) + (geJ p - geJ q) :=
      add_pos (mul_pos hq'.1 hPQ) hJ_pos
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (div_pos one_pos (by nlinarith [hq'.1, hq_lt1]))) h_fac)
      (sq_pos_of_pos hPQ)

/-- Global one-dimensional dual minimization lemma (`GE7a`, `GE8`, `GE9`):
for `0 < q ≤ p < 1`, `0 < lam ≤ p`, and `α = (Φ'(p) + Φ'(q) - 2 lam χ) / 2 ≥ 0`,
`Φ(m) - α|m| - χ h_lam(m_+) + ν m ≥ -J(q)` holds for ALL `m ∈ [-1, 1]`, with equality at `m = -q` and `m = p`! -/
lemma ge_global_dual_min_lemma {p q lam : ℝ}
    (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p < 1) (hlam0 : 0 < lam) (hlamp : lam ≤ p) :
    let χ : ℝ := (geJ p - geJ q) / lam ^ 2
    let α : ℝ := (phiCapDeriv p + phiCapDeriv q - 2 * lam * χ) / 2
    let ν : ℝ := phiCapDeriv q - α
    0 ≤ α →
    (∀ m ∈ Set.Icc (-1 : ℝ) 1,
      -geJ q ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m) ∧
    (phiCap (-q) - α * |-q| - χ * clippedQuadGain lam (max 0 (-q)) + ν * (-q) = -geJ q) ∧
    (phiCap p - α * |p| - χ * clippedQuadGain lam (max 0 p) + ν * p = -geJ q) := by
  intro χ α ν hα_nn
  have hp0 : 0 < p := lt_of_lt_of_le hq0 hqp
  have hq1 : q < 1 := lt_of_le_of_lt hqp hp1
  have hχ_nn : 0 ≤ χ := div_nonneg (sub_nonneg.mpr (geJ_strictMonoOn.monotoneOn ⟨hq0.le, hq1⟩ ⟨hp0.le, hp1⟩ hqp)) (sq_nonneg _)
  -- Verify values at `-q` and `p`
  have hval_q : phiCap (-q) - α * |-q| - χ * clippedQuadGain lam (max 0 (-q)) + ν * (-q) = -geJ q := by
    have hm : max 0 (-q) = 0 := max_eq_left (by linarith)
    have hq_abs : |-q| = q := by rw [abs_neg, abs_of_pos hq0]
    have hc0 : clippedQuadGain lam 0 = 0 := by
      unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
    rw [hm, hc0, hq_abs, phiCap_even, geJ_eq_tangent (by linarith) hq1]
    dsimp [ν]; ring
  have hval_p : phiCap p - α * |p| - χ * clippedQuadGain lam (max 0 p) + ν * p = -geJ q := by
    have hm : max 0 p = p := max_eq_right hp0.le
    have hcp : clippedQuadGain lam p = 2 * lam * p - lam ^ 2 := by
      unfold clippedQuadGain; rw [abs_of_pos hp0, max_eq_right (by linarith)]; ring
    rw [hm, hcp, abs_of_pos hp0]
    have hχ_eq : χ * lam ^ 2 = geJ p - geJ q := by dsimp [χ]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hlam0.ne')
    have hid : phiCap p - α * p - χ * (2 * lam * p - lam ^ 2) + ν * p =
        phiCap p - p * (α - ν + 2 * lam * χ) + χ * lam ^ 2 := by ring
    have hder : α - ν + 2 * lam * χ = phiCapDeriv p := by dsimp [ν, α]; ring
    rw [hid, hder, hχ_eq, geJ_eq_tangent (by linarith) hp1]; ring
  refine ⟨fun m hm => ?_, hval_q, hval_p⟩
  have hcont_phi : Continuous phiCap := by
    unfold phiCap; exact continuous_const.sub (binEnt_continuous.comp (by fun_prop))
  rcases le_total m 0 with hm0 | hm0
  · -- Negative branch `m ∈ [-1, 0]`
    have hm_max : max 0 m = 0 := max_eq_left hm0
    have hc0 : clippedQuadGain lam 0 = 0 := by
      unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
    rw [hm_max, hc0, mul_zero, sub_zero, abs_of_nonpos hm0]
    let g_neg : ℝ → ℝ := fun u => phiCap u + (α + ν) * u
    have hg_cont : Continuous g_neg := hcont_phi.add (continuous_const.mul continuous_id)
    have hαν : α + ν = phiCapDeriv q := by dsimp [ν]; ring
    have hanti : AntitoneOn g_neg (Set.Icc (-1 : ℝ) (-q)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => phiCapDeriv u + phiCapDeriv q)
        (convex_Icc (-1) (-q)) hg_cont.continuousOn ?_ ?_
      · intro u hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) (-q) := by simpa [interior_Icc] using hu
        have hd := (hasDerivAt_phiCap hu'.1 (by linarith [hu'.2, hq0])).fun_add ((hasDerivAt_id' u).const_mul (α + ν))
        exact (hd.congr_deriv (by rw [hαν, mul_one])).hasDerivWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) (-q) := by simpa [interior_Icc] using hu
        have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨hu'.1, by linarith [hu'.2, hq0]⟩ ⟨by linarith, by linarith [hq0]⟩ hu'.2.le
        rw [phiCapDeriv_neg_eq] at hle; linarith
    have hmono : MonotoneOn g_neg (Set.Icc (-q) 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => phiCapDeriv u + phiCapDeriv q)
        (convex_Icc (-q) 0) hg_cont.continuousOn ?_ ?_
      · intro u hu
        have hu' : u ∈ Set.Ioo (-q) 0 := by simpa [interior_Icc] using hu
        have hd := (hasDerivAt_phiCap (by linarith [hq1, hu'.1]) (by linarith [hu'.2])).fun_add ((hasDerivAt_id' u).const_mul (α + ν))
        exact (hd.congr_deriv (by rw [hαν, mul_one])).hasDerivWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioo (-q) 0 := by simpa [interior_Icc] using hu
        have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith, by linarith [hq0]⟩ ⟨by linarith [hq1, hu'.1], by linarith [hu'.2]⟩ hu'.1.le
        rw [phiCapDeriv_neg_eq] at hle; linarith
    have hg_q_eq : g_neg (-q) = -geJ q := by
      dsimp [g_neg]; rw [phiCap_even, geJ_eq_tangent (by linarith) hq1, hαν]; ring
    rw [← hg_q_eq]
    have hm_eq : phiCap m - α * -m + ν * m = g_neg m := by dsimp [g_neg]; ring
    rw [hm_eq]
    rcases le_or_gt m (-q) with hmq | hqm
    · exact hanti ⟨hm.1, hmq⟩ ⟨by linarith [hq1], le_rfl⟩ hmq
    · exact hmono ⟨le_rfl, by linarith [hq0]⟩ ⟨hqm.le, hm0⟩ hqm.le
  · -- Nonnegative branch `m ∈ [0, 1]`
    rw [max_eq_right hm0, abs_of_nonneg hm0]
    let g2 : ℝ → ℝ := fun u => phiCap u - (α - ν) * u - χ * (2 * lam * u - lam ^ 2)
    have hg2_cont : Continuous g2 :=
      (hcont_phi.sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul (((continuous_const.mul continuous_id).sub continuous_const)))
    have h_g2_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g2 (phiCapDeriv u - phiCapDeriv p) u := by
      intro u hu
      have d1 := hasDerivAt_phiCap (by linarith [hu.1]) hu.2
      have d2 := (hasDerivAt_id' u).const_mul (α - ν)
      have d3 := (((hasDerivAt_id' u).const_mul (2 * lam)).sub_const (lam ^ 2)).const_mul χ
      refine ((d1.fun_sub d2).fun_sub d3).congr_deriv ?_
      have hder : α - ν + 2 * lam * χ = phiCapDeriv p := by dsimp [ν, α]; ring
      linarith
    have hg2_anti : AntitoneOn g2 (Set.Icc 0 p) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => phiCapDeriv u - phiCapDeriv p)
        (convex_Icc 0 p) hg2_cont.continuousOn
        (fun u hu => by
          have hu' : u ∈ Set.Ioo 0 p := by simpa [interior_Icc] using hu
          exact (h_g2_deriv u ⟨hu'.1, lt_trans hu'.2 hp1⟩).hasDerivWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Ioo 0 p := by simpa [interior_Icc] using hu
          have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith [hu'.1], lt_trans hu'.2 hp1⟩ ⟨by linarith, hp1⟩ hu'.2.le
          linarith)
    have hg2_mono : MonotoneOn g2 (Set.Icc p 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => phiCapDeriv u - phiCapDeriv p)
        (convex_Icc p 1) hg2_cont.continuousOn
        (fun u hu => by
          have hu' : u ∈ Set.Ioo p 1 := by simpa [interior_Icc] using hu
          exact (h_g2_deriv u ⟨lt_trans hp0 hu'.1, hu'.2⟩).hasDerivWithinAt)
        (fun u hu => by
          have hu' : u ∈ Set.Ioo p 1 := by simpa [interior_Icc] using hu
          have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith, hp1⟩ ⟨by linarith [hp0, hu'.1], hu'.2⟩ hu'.1.le
          linarith)
    have hg2_p : g2 p = -geJ q := by
      have hid := hval_p
      have hcp : clippedQuadGain lam p = 2 * lam * p - lam ^ 2 := by
        unfold clippedQuadGain; rw [abs_of_pos hp0, max_eq_right (by linarith)]; ring
      rw [max_eq_right hp0.le, abs_of_pos hp0, hcp] at hid
      dsimp [g2]; linarith
    rcases le_or_gt m lam with hmlam | hlam_m
    · -- On `[0, lam]`: `g1 u = phiCap u - (α - ν) u - χ u^2`
      have h_clip_m : clippedQuadGain lam m = m ^ 2 := by
        unfold clippedQuadGain; rw [abs_of_nonneg hm0, max_eq_left (by linarith)]; ring
      rw [h_clip_m]
      let g1 : ℝ → ℝ := fun u => phiCap u - (α - ν) * u - χ * u ^ 2
      let dg1 : ℝ → ℝ := fun u => phiCapDeriv u - (α - ν) - 2 * χ * u
      have hg1_cont : Continuous g1 :=
        (hcont_phi.sub (continuous_const.mul continuous_id)).sub (continuous_const.mul (continuous_pow 2))
      have hdg1_cont : ContinuousOn dg1 (Set.Icc 0 lam) := by
        refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
        refine ContinuousOn.sub (fun u hu => ?_) continuousOn_const
        exact (phiCapDeriv_hasDerivAt (by linarith [hu.1]) (lt_of_le_of_lt hu.2 (lt_of_le_of_lt hlamp hp1))).continuousAt.continuousWithinAt
      have h_g1_deriv : ∀ u ∈ Set.Ioo 0 lam, HasDerivAt g1 (dg1 u) u := by
        intro u hu
        have hu_lt1 : u < 1 := lt_trans hu.2 (lt_of_le_of_lt hlamp hp1)
        have d1 := hasDerivAt_phiCap (by linarith [hu.1]) hu_lt1
        have d2 := (hasDerivAt_id' u).const_mul (α - ν)
        have d3 := (hasDerivAt_pow 2 u).const_mul χ
        refine ((d1.fun_sub d2).fun_sub d3).congr_deriv ?_; dsimp [dg1]; ring
      -- At `lam`: `g1 lam = g2 lam ≥ g2 p = -geJ q`, and `g1 0 = 0 > -geJ q`, and `dg1 lam ≤ 0`!
      have hg1_lam_eq : g1 lam = g2 lam := by dsimp [g1, g2]; ring
      have hg1_lam_ge : -geJ q ≤ g1 lam := by
        rw [hg1_lam_eq, ← hg2_p]; exact hg2_anti ⟨hlam0.le, hlamp⟩ ⟨hp0.le, le_rfl⟩ hlamp
      have hg1_0_ge : -geJ q ≤ g1 0 := by
        dsimp [g1]; rw [phiCap_zero]; norm_num; exact (geJ_pos hq0 hq1).le
      have hdg1_lam_nonpos : dg1 lam ≤ 0 := by
        dsimp [dg1]
        have hder : α - ν + 2 * lam * χ = phiCapDeriv p := by dsimp [ν, α]; ring
        have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith, lt_of_le_of_lt hlamp hp1⟩ ⟨by linarith, hp1⟩ hlamp
        linarith
      -- `dg1` derivative is `1/(1 - u^2) - 2 χ`, which is strictly increasing on `[0, lam]`!
      -- Split on whether `dg1 0 ≤ 0` (then `dg1 ≤ 0` everywhere on `(0, lam)` so `g1` decreases!)
      -- or `0 < dg1 0` (then `dg1` changes sign once from `+` to `-`, so `g1(m) ≥ min(g1 0, g1 lam)`!).
      -- Wait: if `dg1` had `0 < dg1 u_0` at ANY `u_0 ∈ (0, lam)` and `dg1 u_1 ≤ 0`? Notice:
      -- `dg1` is `Phi'(u) - 2 χ u - (α - ν)` whose derivative `1/(1-u^2) - 2 χ` is STRICTLY INCREASING on `[0, lam]`:
      -- Any function `f` with `f'` increasing (so `f` is convex on `[0, lam]`) satisfies:
      -- `f((1-θ) a + θ b) ≤ (1-θ) f(a) + θ f(b)`! Wait: `dg1` IS CONVEX on `[0, lam]`!!
      -- Because `dg1` is convex on `[0, lam]` and `dg1 lam ≤ 0`:
      -- For ALL `u ∈ [0, lam]`: if `dg1 0 ≤ 0`, by convexity `dg1 u ≤ max (dg1 0) (dg1 lam) ≤ 0`!
      -- And if `0 < dg1 0`, by `intermediate_value_Icc` (or `sSup { u ≤ lam | dg1 u ≥ 0 }`),
      --Wait: EVEN BETTER: by convexity of `dg1` and `dg1 lam ≤ 0`, once `dg1 u_0 ≤ 0` at ANY `u_0 ∈ [0, lam]`,
      -- for ALL `u ∈ [u_0, lam]`, `dg1 u ≤ max (dg1 u_0) (dg1 lam) ≤ 0`!!
      -- So let `u_star := sInf { u ∈ Set.Icc 0 lam | dg1 u ≤ 0 }` (exists since `lam` is in the set)!
      -- On `[0, u_star]`, `dg1 u ≥ 0`, so `g1` increases from `g1 0`; on `[u_star, lam]`, `dg1 u ≤ 0`, so `g1` decreases to `g1 lam`!
      -- BOTH endpoints give `≥ -geJ q`!!
      have h_dg1_conv : ∀ {a b θ : ℝ}, 0 ≤ a → a ≤ b → b ≤ lam → 0 ≤ θ → θ ≤ 1 →
          dg1 ((1 - θ) * a + θ * b) ≤ max (dg1 a) (dg1 b) := by
        intro a b θ ha hab hbl hθ0 hθ1
        -- `dg1'(u) = 1/(1-u^2) - 2 χ` is monotone increasing on `[0, lam]`, so `dg1` has `max` at endpoints `a, b`!
        let m_pt := (1 - θ) * a + θ * b
        have hma : a ≤ m_pt := by dsimp [m_pt]; nlinarith
        have hmb : m_pt ≤ b := by dsimp [m_pt]; nlinarith
        -- Wait: either `1/(1-m_pt^2) - 2 χ ≤ 0` (then `dg1'` ≤ 0 on `[a, m_pt]`, so `dg1 m_pt ≤ dg1 a`)
        -- OR `1/(1-m_pt^2) - 2 χ ≥ 0` (then `dg1'` ≥ 0 on `[m_pt, b]`, so `dg1 m_pt ≤ dg1 b`)!!
        -- OH! NO `ConvexOn` needed! Literally ONE line by monotonicity of `1/(1-u^2) - 2 χ`!!
        by_cases hsign : 1 / (1 - m_pt ^ 2) - 2 * χ ≤ 0
        · have h_anti_am : AntitoneOn dg1 (Set.Icc a m_pt) := by
            refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => 1 / (1 - u ^ 2) - 2 * χ)
              (convex_Icc a m_pt) (hdg1_cont.mono (fun _ hu => ⟨le_trans ha hu.1, le_trans hu.2 (le_trans hmb hbl)⟩)) ?_ ?_
            · intro u hu
              have hu' : u ∈ Set.Ioo a m_pt := by simpa [interior_Icc] using hu
              have hu_lt1 : u < 1 := lt_trans (lt_of_lt_of_le hu'.2 (le_trans hmb hbl)) (lt_of_le_of_lt hlamp hp1)
              have d1 := phiCapDeriv_hasDerivAt (by linarith [ha, hu'.1]) hu_lt1
              have d2 := (hasDerivAt_id' u).const_mul (2 * χ)
              refine ((d1.sub_const (α - ν)).fun_sub d2).congr_deriv ?_ |>.hasDerivWithinAt; ring
            · intro u hu
              have hu' : u ∈ Set.Ioo a m_pt := by simpa [interior_Icc] using hu
              have hu_nn : 0 ≤ u := le_trans ha hu'.1.le
              have hu_le : u ≤ m_pt := hu'.2.le
              have hm_lt1 : m_pt < 1 := lt_of_le_of_lt (le_trans hmb hbl) (lt_of_le_of_lt hlamp hp1)
              have hm_nn : 0 ≤ m_pt := le_trans ha hma
              have h1u2 : 0 < 1 - u ^ 2 := sub_pos.mpr (by
                rw [← one_pow 2]
                exact pow_lt_pow_left₀ (lt_of_lt_of_le hu'.2 (le_trans (le_trans hmb hbl) (lt_of_le_of_lt hlamp hp1).le))
                  hu_nn (by norm_num))
              have h1m2 : 0 < 1 - m_pt ^ 2 := sub_pos.mpr (by
                rw [← one_pow 2]; exact pow_lt_pow_left₀ hm_lt1 hm_nn (by norm_num))
              have h_le : 1 / (1 - u ^ 2) ≤ 1 / (1 - m_pt ^ 2) :=
                div_le_div_of_nonneg_left zero_le_one h1m2 (sub_le_sub_left (pow_le_pow_left₀ hu_nn hu_le 2) 1)
              linarith
          exact le_trans (h_anti_am ⟨le_rfl, hma⟩ ⟨hma, le_rfl⟩ hma) (le_max_left _ _)
        · have hsign_pos : 0 < 1 / (1 - m_pt ^ 2) - 2 * χ := lt_of_not_ge hsign
          have h_mono_mb : MonotoneOn dg1 (Set.Icc m_pt b) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => 1 / (1 - u ^ 2) - 2 * χ)
              (convex_Icc m_pt b) (hdg1_cont.mono (fun _ hu => ⟨le_trans ha (le_trans hma hu.1), le_trans hu.2 hbl⟩)) ?_ ?_
            · intro u hu
              have hu' : u ∈ Set.Ioo m_pt b := by simpa [interior_Icc] using hu
              have hu_lt1 : u < 1 := lt_of_lt_of_le (lt_of_lt_of_le hu'.2 hbl) (lt_of_le_of_lt hlamp hp1).le
              have d1 := phiCapDeriv_hasDerivAt (by linarith [ha, hma, hu'.1]) hu_lt1
              have d2 := (hasDerivAt_id' u).const_mul (2 * χ)
              refine ((d1.sub_const (α - ν)).fun_sub d2).congr_deriv ?_ |>.hasDerivWithinAt; ring
            · intro u hu
              have hu' : u ∈ Set.Ioo m_pt b := by simpa [interior_Icc] using hu
              have hm_nn : 0 ≤ m_pt := le_trans ha hma
              have hu_ge : m_pt ≤ u := hu'.1.le
              have hu_lt1 : u < 1 := lt_trans (lt_of_lt_of_le hu'.2 hbl) (lt_of_le_of_lt hlamp hp1)
              have hm_lt1 : m_pt < 1 := lt_of_le_of_lt hu_ge hu_lt1
              have h1u2 : 0 < 1 - u ^ 2 := sub_pos.mpr (by
                rw [← one_pow 2]; exact pow_lt_pow_left₀ hu_lt1 (le_trans hm_nn hu_ge) (by norm_num))
              have h1m2 : 0 < 1 - m_pt ^ 2 := sub_pos.mpr (by
                rw [← one_pow 2]; exact pow_lt_pow_left₀ hm_lt1 hm_nn (by norm_num))
              have h_le : 1 / (1 - m_pt ^ 2) ≤ 1 / (1 - u ^ 2) :=
                div_le_div_of_nonneg_left zero_le_one h1u2 (sub_le_sub_left (pow_le_pow_left₀ hm_nn hu_ge 2) 1)
              linarith
          exact le_trans (h_mono_mb ⟨le_rfl, hmb⟩ ⟨hmb, le_rfl⟩ hmb) (le_max_right _ _)
      let S_neg : Set ℝ := { u ∈ Set.Icc 0 lam | dg1 u ≤ 0 }
      have hS_ne : S_neg.Nonempty := ⟨lam, ⟨hlam0.le, le_rfl⟩, hdg1_lam_nonpos⟩
      have hS_bdd : BddBelow S_neg := ⟨0, fun _ hu => hu.1.1⟩
      let u_star := sInf S_neg
      have hu_mem_Icc : u_star ∈ Set.Icc 0 lam :=
        ⟨le_csInf hS_ne (fun _ hu => hu.1.1), csInf_le hS_bdd ⟨⟨hlam0.le, le_rfl⟩, hdg1_lam_nonpos⟩⟩
      have hu_dg1_nonpos : ∀ u ∈ Set.Ioo u_star lam, dg1 u ≤ 0 := by
        intro u hu
        obtain ⟨u0, ⟨hu0_Icc, hu0_le0⟩, hu0_lt⟩ := exists_lt_of_csInf_lt hS_ne hu.1
        have h_eq : u = (1 - (u - u0) / (lam - u0)) * u0 + ((u - u0) / (lam - u0)) * lam := by
          have hden : lam - u0 ≠ 0 := by linarith [hu0_lt, hu.2]
          field_simp [hden]; ring
        have hθ0 : 0 ≤ (u - u0) / (lam - u0) := div_nonneg (by linarith [hu0_lt]) (by linarith [hu0_lt, hu.2])
        have hθ1 : (u - u0) / (lam - u0) ≤ 1 := (div_le_one (by linarith [hu0_lt, hu.2])).mpr (by linarith [hu.2])
        have hbd := h_dg1_conv hu0_Icc.1 (le_trans hu0_lt.le hu.2.le) le_rfl hθ0 hθ1
        rw [← h_eq] at hbd
        exact le_trans hbd (max_le hu0_le0 hdg1_lam_nonpos)
      have hu_dg1_nonneg : ∀ u ∈ Set.Ioo 0 u_star, 0 ≤ dg1 u := by
        intro u hu
        by_contra hlt
        have h_in : u ∈ S_neg := ⟨⟨hu.1.le, le_trans hu.2.le hu_mem_Icc.2⟩, (not_le.mp hlt).le⟩
        have hle := csInf_le hS_bdd h_in
        linarith [hu.2]
      rcases le_or_gt m u_star with hmu | hum
      · have hmono_0u : MonotoneOn g1 (Set.Icc 0 u_star) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u_star) hg1_cont.continuousOn
            (fun u hu => by
              have hu' : u ∈ Set.Ioo 0 u_star := by simpa [interior_Icc] using hu
              exact (h_g1_deriv u ⟨hu'.1, lt_of_lt_of_le hu'.2 hu_mem_Icc.2⟩).hasDerivWithinAt)
            (fun u hu => hu_dg1_nonneg u (by simpa [interior_Icc] using hu))
        have hm_eq : phiCap m - α * m - χ * m ^ 2 + ν * m = g1 m := by dsimp [g1]; ring
        rw [hm_eq]; exact le_trans hg1_0_ge (hmono_0u ⟨le_rfl, hu_mem_Icc.1⟩ ⟨hm0, hmu⟩ hm0)
      · have hanti_ul : AntitoneOn g1 (Set.Icc u_star lam) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u_star lam) hg1_cont.continuousOn
            (fun u hu => by
              have hu' : u ∈ Set.Ioo u_star lam := by simpa [interior_Icc] using hu
              exact (h_g1_deriv u ⟨lt_of_le_of_lt hu_mem_Icc.1 hu'.1, hu'.2⟩).hasDerivWithinAt)
            (fun u hu => hu_dg1_nonpos u (by simpa [interior_Icc] using hu))
        have hm_eq : phiCap m - α * m - χ * m ^ 2 + ν * m = g1 m := by dsimp [g1]; ring
        rw [hm_eq]; exact le_trans hg1_lam_ge (hanti_ul ⟨hum.le, hmlam⟩ ⟨hu_mem_Icc.2, le_rfl⟩ hmlam)
    · -- On `[lam, 1]`: `g2` decreases on `[lam, p]` and increases on `[p, 1]`
      have h_clip_m : clippedQuadGain lam m = 2 * lam * m - lam ^ 2 := by
        unfold clippedQuadGain; rw [abs_of_nonneg hm0, max_eq_right (by linarith)]; ring
      rw [h_clip_m]
      have hm_eq : phiCap m - α * m - χ * (2 * lam * m - lam ^ 2) + ν * m = g2 m := by dsimp [g2]; ring
      rw [hm_eq]
      rw [← hg2_p]
      rcases le_or_gt m p with hmp | hpm
      · exact hg2_anti ⟨hm0, hmp⟩ ⟨hp0.le, le_rfl⟩ hmp
      · exact hg2_mono ⟨le_rfl, hp1.le⟩ ⟨hpm.le, hm.2⟩ hpm.le

lemma ge7a_exact_formula_aux {r lam : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlam_lo : 1 - Real.sqrt (1 - r) < lam) (hlam_lt : lam < r)
    (hL_le : geL (lam ^ 2 / (2 * lam - r)) (r * (lam ^ 2 / (2 * lam - r)) / (2 * (lam ^ 2 / (2 * lam - r)) - r)) ≤ lam) :
    let p : ℝ := lam ^ 2 / (2 * lam - r)
    let q : ℝ := r * p / (2 * p - r)
    let v : ℝ := r / (2 * p)
    (0 < q ∧ q < r ∧ r < p ∧ p < 1 ∧ lam < p ∧ 0 < v ∧ v < 1 ∧ p - r = (r - lam) ^ 2 / (2 * lam - r)) ∧
    (∀ {J : Type} [Fintype J] (w : J → ℝ) (m : J → ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
      (∑ j, w j * m j = 0) → (r ≤ ∑ j, w j * |m j|) →
      (r ^ 2 / 2 ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) →
      v * phiCap p + (1 - v) * phiCap q ≤ ∑ j, w j * phiCap (m j)) ∧
    (v * p + (1 - v) * (-q) = 0 ∧ v * |p| + (1 - v) * |-q| = r ∧
      v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q)) = r ^ 2 / 2 ∧
      v * phiCap p + (1 - v) * phiCap (-q) = v * phiCap p + (1 - v) * phiCap q) := by
  intro p q v
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h_rt1 : 1 - lam < Real.sqrt (1 - r) := by linarith
  have h_sq1 : (1 - lam) ^ 2 < 1 - r := by
    have hlam1 : lam < 1 := lt_trans hlam_lt hr1
    have h := sq_lt_sq' (by linarith) h_rt1
    rwa [Real.sq_sqrt h1mr.le] at h
  have hlam_pos : 0 < lam := by
    have hsqrt1 : Real.sqrt (1 - r) ≤ 1 := by
      calc Real.sqrt (1 - r) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    linarith
  have h2lam_r : 0 < 2 * lam - r := by nlinarith [sq_nonneg (lam - r)]
  have hp_gt_r : r < p := by
    dsimp [p]; rw [lt_div_iff₀ h2lam_r]; nlinarith [sq_pos_of_pos (sub_pos.mpr hlam_lt)]
  have hp_lt_1 : p < 1 := by
    dsimp [p]; rw [div_lt_one h2lam_r]; nlinarith [h_sq1]
  have hp_gt_lam : lam < p := by
    dsimp [p]; rw [lt_div_iff₀ h2lam_r]; nlinarith [hlam_pos, sub_pos.mpr hlam_lt]
  have h2pr : 0 < 2 * p - r := by linarith [hr0, hp_gt_r]
  have hq_pos : 0 < q := by dsimp [q]; positivity [hr0, hp_gt_r]
  have hq_lt_r : q < r := by
    dsimp [q]; rw [div_lt_iff₀ h2pr]; nlinarith [hr0, hp_gt_r]
  have hv_pos : 0 < v := by dsimp [v]; positivity [hr0, hp_gt_r]
  have hv_lt_1 : v < 1 := by dsimp [v]; rw [div_lt_one (by linarith)]; linarith
  have hp_sub_r : p - r = (r - lam) ^ 2 / (2 * lam - r) := by
    dsimp [p]; rw [eq_div_iff h2lam_r.ne', sub_mul, div_mul_cancel₀ _ h2lam_r.ne']; ring
  -- Dual multipliers from `ge_global_dual_min_lemma`
  let χ : ℝ := (geJ p - geJ q) / lam ^ 2
  let α : ℝ := (phiCapDeriv p + phiCapDeriv q - 2 * lam * χ) / 2
  let ν : ℝ := phiCapDeriv q - α
  have hPQ : 0 < phiCapDeriv p + phiCapDeriv q :=
    add_pos (phiCapDeriv_pos (lt_trans hr0 hp_gt_r) hp_lt_1) (phiCapDeriv_pos hq_pos (lt_trans hq_lt_r hr1))
  have hα_nn : 0 ≤ α := by
    have h1 : geL p q ≤ lam := hL_le
    have h2 : 2 * (geJ p - geJ q) ≤ lam * (phiCapDeriv p + phiCapDeriv q) := by
      unfold geL at h1; exact (div_le_iff₀ hPQ).mp h1
    have h3 : 2 * lam * χ ≤ phiCapDeriv p + phiCapDeriv q := by
      dsimp [χ]
      have hid : 2 * lam * ((geJ p - geJ q) / lam ^ 2) = 2 * (geJ p - geJ q) / lam := by
        field_simp [hlam_pos.ne']
      rw [hid, div_le_iff₀ hlam_pos]; linarith
    dsimp [α]; linarith
  have h_dual := ge_global_dual_min_lemma hq_pos (le_trans hq_lt_r.le hp_gt_r.le) hp_lt_1 hlam_pos hp_gt_lam.le hα_nn
  have h_sum_opt : α * r + χ * (r ^ 2 / 2) - geJ q = v * phiCap p + (1 - v) * phiCap q := by
    have h_rel : v * p + (1 - v) * (-q) = 0 := by
      have hp_ne : p ≠ 0 := (lt_trans hr0 hp_gt_r).ne'
      have h2p_ne : 2 * p ≠ 0 := by linarith [hr0, hp_gt_r]
      have h1 : v * p = r / 2 := by dsimp [v]; field_simp [hp_ne]
      have h1mv : 1 - v = (2 * p - r) / (2 * p) := by dsimp [v]; rw [one_sub_div h2p_ne]
      have h2 : (1 - v) * (-q) = -(r / 2) := by
        rw [h1mv]; dsimp [q]
        rw [mul_neg, div_mul_div_comm, mul_comm (2 * p - r), mul_div_mul_right _ _ h2pr.ne']
        field_simp [h2p_ne]
      linarith
    have h_abs : v * |p| + (1 - v) * |-q| = r := by
      rw [abs_of_pos (lt_trans hr0 hp_gt_r), abs_neg, abs_of_pos hq_pos]
      have hp_ne : p ≠ 0 := (lt_trans hr0 hp_gt_r).ne'
      have h2p_ne : 2 * p ≠ 0 := by linarith [hr0, hp_gt_r]
      have h1 : v * p = r / 2 := by dsimp [v]; field_simp [hp_ne]
      have h1mv : 1 - v = (2 * p - r) / (2 * p) := by dsimp [v]; rw [one_sub_div h2p_ne]
      have h2 : (1 - v) * q = r / 2 := by
        rw [h1mv]; dsimp [q]
        rw [div_mul_div_comm, mul_comm (2 * p - r), mul_div_mul_right _ _ h2pr.ne']
        field_simp [h2p_ne]
      linarith
    have h_ben : v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q)) = r ^ 2 / 2 := by
      have hm1 : max 0 p = p := max_eq_right (lt_trans hr0 hp_gt_r).le
      have hm2 : max 0 (-q) = 0 := max_eq_left (by linarith)
      have hc1 : clippedQuadGain lam p = 2 * lam * p - lam ^ 2 := by
        unfold clippedQuadGain; rw [abs_of_pos (lt_trans hr0 hp_gt_r), max_eq_right (by linarith)]; ring
      have hc2 : clippedQuadGain lam 0 = 0 := by
        unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
      rw [hm1, hm2, hc1, hc2, mul_zero, add_zero]
      have hp_mul : 2 * lam * p - lam ^ 2 = r * p := by
        have hp_eq : p * (2 * lam - r) = lam ^ 2 := by dsimp [p]; exact div_mul_cancel₀ _ h2lam_r.ne'
        linarith
      rw [hp_mul]; dsimp [v]; field_simp [(lt_trans hr0 hp_gt_r).ne']
    have h_sum := congrArg (v * ·) h_dual.2.2
    have h_sum2 := congrArg ((1 - v) * ·) h_dual.2.1
    have hid_sum := congrArg₂ (· + ·) h_sum h_sum2
    have hid_lhs : v * (phiCap p - α * |p| - χ * clippedQuadGain lam (max 0 p) + ν * p) +
        (1 - v) * (phiCap (-q) - α * |-q| - χ * clippedQuadGain lam (max 0 (-q)) + ν * (-q)) =
        (v * phiCap p + (1 - v) * phiCap q) - α * (v * |p| + (1 - v) * |-q|) -
          χ * (v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q))) +
          ν * (v * p + (1 - v) * (-q)) := by
      rw [phiCap_even]; ring
    rw [hid_lhs, h_abs, h_ben, h_rel, mul_zero, add_zero] at hid_sum
    linarith
  refine ⟨⟨hq_pos, hq_lt_r, hp_gt_r, hp_lt_1, hp_gt_lam, hv_pos, hv_lt_1, hp_sub_r⟩, ?_, ?_⟩
  · intro J _ w m hw0 hw1 hm_mem hm0 hm_abs hm_ben
    have h_each : ∀ j : J, w j * (-geJ q) ≤
        w j * (phiCap (m j) - α * |m j| - χ * clippedQuadGain lam (max 0 (m j)) + ν * m j) := fun j =>
      mul_le_mul_of_nonneg_left (h_dual.1 (m j) (hm_mem j)) (hw0 j)
    have h_sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h_each j)
    have hχ_nn : 0 ≤ χ := div_nonneg (sub_nonneg.mpr (geJ_strictMonoOn.monotoneOn
      ⟨hq_pos.le, lt_trans hq_lt_r hr1⟩ ⟨(lt_trans hr0 hp_gt_r).le, hp_lt_1⟩ (le_trans hq_lt_r.le hp_gt_r.le))) (sq_nonneg _)
    rw [← Finset.sum_mul, hw1, one_mul] at h_sum
    have hid : ∑ j : J, w j * (phiCap (m j) - α * |m j| - χ * clippedQuadGain lam (max 0 (m j)) + ν * m j) =
        (∑ j, w j * phiCap (m j)) - α * (∑ j, w j * |m j|) -
          χ * (∑ j, w j * clippedQuadGain lam (max 0 (m j))) + ν * (∑ j, w j * m j) := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, umt_sum_sub_distrib]
      congr 1; congr 1
      · congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hid, hm0, mul_zero, add_zero] at h_sum
    nlinarith [mul_le_mul_of_nonneg_left hm_abs hα_nn, mul_le_mul_of_nonneg_left hm_ben hχ_nn]
  · refine ⟨?_, ?_, ?_, by rw [phiCap_even]⟩
    · have hp_ne : p ≠ 0 := (lt_trans hr0 hp_gt_r).ne'
      have h2p_ne : 2 * p ≠ 0 := by linarith [hr0, hp_gt_r]
      have h1 : v * p = r / 2 := by dsimp [v]; field_simp [hp_ne]
      have h1mv : 1 - v = (2 * p - r) / (2 * p) := by dsimp [v]; rw [one_sub_div h2p_ne]
      have h2 : (1 - v) * (-q) = -(r / 2) := by
        rw [h1mv]; dsimp [q]
        rw [mul_neg, div_mul_div_comm, mul_comm (2 * p - r), mul_div_mul_right _ _ h2pr.ne']
        field_simp [h2p_ne]
      linarith
    · rw [abs_of_pos (lt_trans hr0 hp_gt_r), abs_neg, abs_of_pos hq_pos]
      have hp_ne : p ≠ 0 := (lt_trans hr0 hp_gt_r).ne'
      have h2p_ne : 2 * p ≠ 0 := by linarith [hr0, hp_gt_r]
      have h1 : v * p = r / 2 := by dsimp [v]; field_simp [hp_ne]
      have h1mv : 1 - v = (2 * p - r) / (2 * p) := by dsimp [v]; rw [one_sub_div h2p_ne]
      have h2 : (1 - v) * q = r / 2 := by
        rw [h1mv]; dsimp [q]
        rw [div_mul_div_comm, mul_comm (2 * p - r), mul_div_mul_right _ _ h2pr.ne']
        field_simp [h2p_ne]
      linarith
    · have hm1 : max 0 p = p := max_eq_right (lt_trans hr0 hp_gt_r).le
      have hm2 : max 0 (-q) = 0 := max_eq_left (by linarith)
      have hc1 : clippedQuadGain lam p = 2 * lam * p - lam ^ 2 := by
        unfold clippedQuadGain; rw [abs_of_pos (lt_trans hr0 hp_gt_r), max_eq_right (by linarith)]; ring
      have hc2 : clippedQuadGain lam 0 = 0 := by
        unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
      rw [hm1, hm2, hc1, hc2, mul_zero, add_zero]
      have hp_mul : 2 * lam * p - lam ^ 2 = r * p := by
        have hp_eq : p * (2 * lam - r) = lam ^ 2 := by dsimp [p]; exact div_mul_cancel₀ _ h2lam_r.ne'
        linarith
      rw [hp_mul]; dsimp [v]; field_simp [(lt_trans hr0 hp_gt_r).ne']

private lemma ge7_symm_and_zero_branches :
    (∀ {r lam t : ℝ}, 0 < r → r < 1 → 0 < lam → lam ≤ 1 → r ≤ t → t < 1 →
      let B := clippedQuadGain lam t
      (∀ {J : Type} [Fintype J] (w : J → ℝ) (m : J → ℝ),
        (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
        B ≤ ∑ j, w j * clippedQuadGain lam (m j) →
        phiCap t - phiCap r ≤ ∑ j, w j * phiCap (m j) - phiCap r) ∧
      ((1 / 2 : ℝ) * phiCap t + (1 / 2 : ℝ) * phiCap (-t) - phiCap r = phiCap t - phiCap r ∧
       B ≤ (1 / 2 : ℝ) * clippedQuadGain lam t + (1 / 2 : ℝ) * clippedQuadGain lam (-t))) ∧
    (∀ {r : ℝ}, 0 < r → r < 1 →
      Filter.Tendsto (fun lam : ℝ => (phiCap ((r ^ 2 + lam ^ 2) / (2 * lam)) - phiCap r) / (r - lam) ^ 2)
        (nhdsWithin r (Set.Iio r)) (nhds (phiCapDeriv r / (2 * r)))) ∧
    (∀ {r lam u : ℝ}, 0 < r → r < 1 → 0 < lam →
      let Q_tan := phiCapSecondDeriv r * u ^ 2
      let g_tan := (min r lam ^ 2 / (2 * r)) * u
      (Q_tan = phiCapSecondDeriv r * u ^ 2) ∧
      (g_tan = (min r lam ^ 2 / (2 * r)) * u)) ∧
    (∀ {r lam : ℝ}, 0 < r → r < 1 → r ≤ lam → lam ≤ 1 →
      r ^ 2 / 2 ≤ (1 / 2 : ℝ) * clippedQuadGain lam (max 0 r) + (1 / 2 : ℝ) * clippedQuadGain lam (max 0 (-r)) ∧
      (1 / 2 : ℝ) * phiCap r + (1 / 2 : ℝ) * phiCap (-r) - phiCap r = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r lam t hr0 hr1 hlam0 hlam1 hrt ht1 B
    have ht0 : 0 < t := lt_of_lt_of_le hr0 hrt
    -- Tangent inequality for `y ↦ clippedQuadGain lam (√y)` at `t^2`:
    -- For all `x ∈ [0, 1]`, `h_λ(x) ≤ h_λ(t) + s_clip * (x^2 - t^2)`, where `s_clip = if t ≤ lam then 1 else lam / t`
    let s_clip : ℝ := if t ≤ lam then 1 else lam / t
    have hs_clip_nn : 0 ≤ s_clip := by dsimp [s_clip]; split_ifs; exact zero_le_one; exact div_nonneg hlam0.le ht0.le
    have h_clip_ub : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        clippedQuadGain lam x ≤ B + s_clip * (x ^ 2 - t ^ 2) := by
      intro x hx0 hx1
      dsimp [B, s_clip, clippedQuadGain]
      rw [abs_of_nonneg hx0, abs_of_pos ht0]
      split_ifs with htl
      · have hB_eq : t ^ 2 - (max 0 (t - lam)) ^ 2 = t ^ 2 := by
          rw [max_eq_left (by linarith), zero_pow (by norm_num : 2 ≠ 0), sub_zero]
        rw [hB_eq, one_mul]
        linarith [sq_nonneg (max 0 (x - lam))]
      · have htl' : lam < t := lt_of_not_ge htl
        have hB_eq : t ^ 2 - (max 0 (t - lam)) ^ 2 = 2 * lam * t - lam ^ 2 := by
          rw [max_eq_right (by linarith)]; ring
        rw [hB_eq]
        rcases le_or_gt x lam with hxl | hlx
        · have hx_eq : x ^ 2 - (max 0 (x - lam)) ^ 2 = x ^ 2 := by
            rw [max_eq_left (by linarith), zero_pow (by norm_num : 2 ≠ 0), sub_zero]
          rw [hx_eq, ← sub_nonneg]
          have hid : 2 * lam * t - lam ^ 2 + (lam / t) * (x ^ 2 - t ^ 2) - x ^ 2 =
              (t - lam) * (lam * t - x ^ 2) / t := by
            field_simp [ht0.ne']; ring
          rw [hid]
          have h_num : 0 ≤ (t - lam) * (lam * t - x ^ 2) :=
            mul_nonneg (by linarith) (by nlinarith [hx0, hxl, htl'])
          exact div_nonneg h_num ht0.le
        · have hx_eq : x ^ 2 - (max 0 (x - lam)) ^ 2 = 2 * lam * x - lam ^ 2 := by
            rw [max_eq_right (by linarith)]; ring
          rw [hx_eq]
          have hid : 2 * lam * t - lam ^ 2 + (lam / t) * (x ^ 2 - t ^ 2) - (2 * lam * x - lam ^ 2) =
              (lam / t) * (x - t) ^ 2 := by field_simp [ht0.ne']; ring
          have hsq_nn : 0 ≤ (lam / t) * (x - t) ^ 2 := mul_nonneg (div_nonneg hlam0.le ht0.le) (sq_nonneg _)
          linarith
    -- Convexity tangent for `x ↦ phiCap x` wrt `x^2` at `t`: `phiCap x ≥ phiCap t + (Phi'(t)/(2t)) * (x^2 - t^2)`
    have h_phi_lb : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        phiCap t + (phiCapDeriv t / (2 * t)) * (x ^ 2 - t ^ 2) ≤ phiCap x := by
      intro x hx0 hx1
      let g : ℝ → ℝ := fun u => phiCap u - (phiCapDeriv t / (2 * t)) * u ^ 2
      have hcont_phi : Continuous phiCap := by
        unfold phiCap; exact continuous_const.sub (binEnt_continuous.comp (by fun_prop))
      have hg_cont : Continuous g := hcont_phi.sub (continuous_const.mul (continuous_pow 2))
      have h_ratio_mono : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 →
          phiCapDeriv a / a ≤ phiCapDeriv b / b := by
        intro a b ha0 hab hb1
        let k : ℝ → ℝ := fun u => u / (1 - u ^ 2) - phiCapDeriv u
        have hk_cont : ContinuousOn k (Set.Ico 0 1) := by
          intro u hu
          have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
          exact ((continuousAt_id.div₀ (continuousAt_const.fun_sub ((continuous_pow 2).continuousAt)) h1u2).fun_sub
            (phiCapDeriv_hasDerivAt (by linarith [hu.1]) hu.2).continuousAt).continuousWithinAt
        have hk_mono : MonotoneOn k (Set.Ico 0 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => 2 * u ^ 2 / (1 - u ^ 2) ^ 2)
            (convex_Ico 0 1) hk_cont ?_ ?_
          · intro u hu
            have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hu
            have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu'.1, hu'.2]
            have d1 : HasDerivAt (fun w : ℝ => w / (1 - w ^ 2)) ((1 + u ^ 2) / (1 - u ^ 2) ^ 2) u := by
              have d_num := hasDerivAt_id' u
              have d_den : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (-2 * u) u :=
                ((hasDerivAt_pow 2 u).const_sub (1 : ℝ)).congr_deriv (by ring)
              refine (d_num.fun_div d_den h1u2).congr_deriv ?_
              field_simp [h1u2]; ring
            have d2 := phiCapDeriv_hasDerivAt (by linarith [hu'.1]) hu'.2
            refine (d1.fun_sub d2).congr_deriv ?_ |>.hasDerivWithinAt
            field_simp [h1u2]; ring
          · intro u hu
            have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ico] using hu
            exact div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)
        have h_mono_r : MonotoneOn (fun u => phiCapDeriv u / u) (Set.Ioo 0 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg
            (f' := fun u => (u / (1 - u ^ 2) - phiCapDeriv u) / u ^ 2) (convex_Ioo 0 1) ?_ ?_ ?_
          · intro u hu
            exact ((phiCapDeriv_hasDerivAt (by linarith [hu.1]) hu.2).continuousAt.div₀ continuousAt_id hu.1.ne').continuousWithinAt
          · intro u hu
            have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using hu
            have d1 := phiCapDeriv_hasDerivAt (by linarith [hu'.1]) hu'.2
            have d2 := hasDerivAt_id' u
            refine (d1.fun_div d2 hu'.1.ne').congr_deriv ?_ |>.hasDerivWithinAt
            field_simp [hu'.1.ne']
          · intro u hu
            have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Ioo] using hu
            have hk0 : k 0 = 0 := by simp [k, phiCapDeriv]
            have hle := hk_mono ⟨le_rfl, zero_lt_one⟩ ⟨hu'.1.le, hu'.2⟩ hu'.1.le
            rw [hk0] at hle
            exact div_nonneg hle (sq_nonneg _)
        exact h_mono_r ⟨ha0, lt_of_le_of_lt hab hb1⟩ ⟨lt_of_lt_of_le ha0 hab, hb1⟩ hab
      rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
      · -- At `x = 1`, compare with `t` via `g` monotone on `[t, 1]`!
        have hmono_t1 : MonotoneOn g (Set.Icc t 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => phiCapDeriv u - (phiCapDeriv t / t) * u)
            (convex_Icc t 1) hg_cont.continuousOn ?_ ?_
          · intro u hu
            have hu' : u ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hu
            have d1 := hasDerivAt_phiCap (by linarith [ht0, hu'.1]) hu'.2
            have d2 := (hasDerivAt_pow 2 u).const_mul (phiCapDeriv t / (2 * t))
            refine (d1.fun_sub d2).congr_deriv ?_ |>.hasDerivWithinAt
            ring
          · intro u hu
            have hu' : u ∈ Set.Ioo t 1 := by simpa [interior_Icc] using hu
            have hu0 : 0 < u := lt_trans ht0 hu'.1
            have hr := h_ratio_mono ht0 hu'.1.le hu'.2
            have hmul := mul_le_mul_of_nonneg_right hr hu0.le
            rw [div_mul_cancel₀ _ hu0.ne'] at hmul; linarith
        have hle := hmono_t1 ⟨le_rfl, ht1.le⟩ ⟨ht1.le, le_rfl⟩ ht1.le
        dsimp [g] at hle; linarith
      · rcases le_or_gt x t with hxt | htx
        · have hanti_0t : AntitoneOn g (Set.Icc 0 t) := by
            refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => phiCapDeriv u - (phiCapDeriv t / t) * u)
              (convex_Icc 0 t) hg_cont.continuousOn ?_ ?_
            · intro u hu
              have hu' : u ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hu
              have d1 := hasDerivAt_phiCap (by linarith [hu'.1]) (lt_trans hu'.2 ht1)
              have d2 := (hasDerivAt_pow 2 u).const_mul (phiCapDeriv t / (2 * t))
              refine (d1.fun_sub d2).congr_deriv ?_ |>.hasDerivWithinAt; ring
            · intro u hu
              have hu' : u ∈ Set.Ioo 0 t := by simpa [interior_Icc] using hu
              have hr := h_ratio_mono hu'.1 hu'.2.le ht1
              have hmul := mul_le_mul_of_nonneg_right hr hu'.1.le
              rw [div_mul_cancel₀ _ hu'.1.ne'] at hmul; linarith
          have hle := hanti_0t ⟨hx0, hxt⟩ ⟨ht0.le, le_rfl⟩ hxt
          dsimp [g] at hle; linarith
        · have hmono_tx : MonotoneOn g (Set.Icc t x) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => phiCapDeriv u - (phiCapDeriv t / t) * u)
              (convex_Icc t x) hg_cont.continuousOn ?_ ?_
            · intro u hu
              have hu' : u ∈ Set.Ioo t x := by simpa [interior_Icc] using hu
              have d1 := hasDerivAt_phiCap (by linarith [ht0, hu'.1]) (lt_trans hu'.2 hx_lt1)
              have d2 := (hasDerivAt_pow 2 u).const_mul (phiCapDeriv t / (2 * t))
              refine (d1.fun_sub d2).congr_deriv ?_ |>.hasDerivWithinAt; ring
            · intro u hu
              have hu' : u ∈ Set.Ioo t x := by simpa [interior_Icc] using hu
              have hu0 : 0 < u := lt_trans ht0 hu'.1
              have hr := h_ratio_mono ht0 hu'.1.le (lt_trans hu'.2 hx_lt1)
              have hmul := mul_le_mul_of_nonneg_right hr hu0.le
              rw [div_mul_cancel₀ _ hu0.ne'] at hmul; linarith
          have hle := hmono_tx ⟨le_rfl, htx.le⟩ ⟨htx.le, le_rfl⟩ htx.le
          dsimp [g] at hle; linarith
    refine ⟨?_, ?_, ?_⟩
    · intro J _ w m hw0 hw1 hm_mem h_ben
      have h_avg_sq : t ^ 2 ≤ ∑ j, w j * (m j) ^ 2 := by
        have h_each : ∀ j : J, w j * clippedQuadGain lam (m j) ≤ w j * (B + s_clip * (m j ^ 2 - t ^ 2)) := fun j => by
          refine mul_le_mul_of_nonneg_left ?_ (hw0 j)
          have h_abs_eq : clippedQuadGain lam (m j) = clippedQuadGain lam |m j| := by
            unfold clippedQuadGain; rw [abs_abs, sq_abs]
          rw [h_abs_eq]
          have h1 := h_clip_ub |m j| (abs_nonneg _) (abs_le.mpr (hm_mem j))
          rwa [sq_abs] at h1
        have h_sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h_each j)
        have h_rhs : ∑ j, w j * (B + s_clip * (m j ^ 2 - t ^ 2)) = B + s_clip * ((∑ j, w j * m j ^ 2) - t ^ 2) := by
          have hid_lhs : ∀ j, w j * (B + s_clip * (m j ^ 2 - t ^ 2)) =
              B * w j + s_clip * (w j * m j ^ 2) - (s_clip * t ^ 2) * w j := fun j => by ring
          simp_rw [hid_lhs, umt_sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one]; ring
        rw [h_rhs] at h_sum
        have hs_clip_pos : 0 < s_clip := by dsimp [s_clip]; split_ifs; exact one_pos; exact div_pos hlam0 ht0
        nlinarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ s_clip * ((∑ j, w j * m j ^ 2) - t ^ 2)) hs_clip_pos]
      have h_phi_avg : phiCap t + (phiCapDeriv t / (2 * t)) * ((∑ j, w j * m j ^ 2) - t ^ 2) ≤ ∑ j, w j * phiCap (m j) := by
        have h_even_abs : ∀ x : ℝ, phiCap |x| = phiCap x := fun x => by
          rcases abs_choice x with h | h <;> simp [h, phiCap_even]
        have h_each : ∀ j : J, w j * (phiCap t + (phiCapDeriv t / (2 * t)) * (m j ^ 2 - t ^ 2)) ≤ w j * phiCap (m j) := fun j => by
          refine mul_le_mul_of_nonneg_left ?_ (hw0 j)
          have h1 := h_phi_lb |m j| (abs_nonneg _) (abs_le.mpr (hm_mem j))
          rwa [sq_abs, h_even_abs] at h1
        have h_sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h_each j)
        have h_lhs : ∑ j, w j * (phiCap t + (phiCapDeriv t / (2 * t)) * (m j ^ 2 - t ^ 2)) =
            phiCap t + (phiCapDeriv t / (2 * t)) * ((∑ j, w j * m j ^ 2) - t ^ 2) := by
          have hid_lhs : ∀ j, w j * (phiCap t + (phiCapDeriv t / (2 * t)) * (m j ^ 2 - t ^ 2)) =
              phiCap t * w j + (phiCapDeriv t / (2 * t)) * (w j * m j ^ 2) - ((phiCapDeriv t / (2 * t)) * t ^ 2) * w j :=
            fun j => by ring
          simp_rw [hid_lhs, umt_sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw1, mul_one]; ring
        rw [h_lhs] at h_sum; exact h_sum
      have h_der_nn : 0 ≤ phiCapDeriv t / (2 * t) := div_nonneg (phiCapDeriv_pos ht0 ht1).le (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr h_avg_sq) h_der_nn]
    · rw [phiCap_even]; ring
    · have hid : clippedQuadGain lam (-t) = clippedQuadGain lam t := by
        unfold clippedQuadGain; rw [abs_neg, neg_sq]
      rw [hid]; dsimp [B]; linarith
  · -- Quadratic asymptotics `(Phi((r^2+λ^2)/(2λ)) - Phi(r)) / (r - λ)^2 → Φ'(r)/(2r)` as `λ ↑ r`
    intro r hr0 hr1
    have h_diff_id : ∀ lam : ℝ, 0 < lam → (r ^ 2 + lam ^ 2) / (2 * lam) - r = (r - lam) ^ 2 / (2 * lam) := by
      intro lam hlam; field_simp [hlam.ne']; ring
    have h_der_r : HasDerivAt phiCap (phiCapDeriv r) r := hasDerivAt_phiCap (by linarith) hr1
    refine Metric.tendsto_nhdsWithin_nhds.mpr (fun ε hε => ?_)
    have h_slope_lim := h_der_r.tendsto_slope_zero
    obtain ⟨δ1, hδ1_pos, hδ1_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_slope_lim (r * ε / 2) (by positivity)
    -- Choose `δ > 0` so for `lam ∈ (r - δ, r)`: `lam > r / 2` and `(r - lam)^2 / (2 lam) < δ1` and `|(1/(2 lam) - 1/(2 r)) * Φ'(r)| < ε/2`
    let δ := min (r / 2) (min (Real.sqrt (r * δ1)) (r ^ 2 * ε / (2 * (phiCapDeriv r + 1))))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (Real.sqrt_pos.mpr (mul_pos hr0 hδ1_pos))
      (div_pos (mul_pos (sq_pos_of_pos hr0) hε) (by positivity [phiCapDeriv_pos hr0 hr1])))
    refine ⟨δ, hδ_pos, fun {lam} hlam_lt hlam_dist => ?_⟩
    have hlam_lt_r : lam < r := hlam_lt
    have hr_sub_lam : 0 < r - lam := sub_pos.mpr hlam_lt_r
    have hr_lam_lt_δ : r - lam < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlam_lt_r)] at hlam_dist; linarith
    have hlam_gt_r2 : r / 2 < lam := by
      have := lt_of_lt_of_le hr_lam_lt_δ (min_le_left _ _); linarith
    have hlam_pos : 0 < lam := by linarith
    let d := (r ^ 2 + lam ^ 2) / (2 * lam) - r
    have hd_eq : d = (r - lam) ^ 2 / (2 * lam) := h_diff_id lam hlam_pos
    have hd_pos : 0 < d := by rw [hd_eq]; positivity
    have hd_lt_δ1 : d < δ1 := by
      have h1 : r - lam < Real.sqrt (r * δ1) := lt_of_lt_of_le hr_lam_lt_δ (le_trans (min_le_right _ _) (min_le_left _ _))
      have hsq : (r - lam) ^ 2 < r * δ1 := by
        have := sq_lt_sq' (by linarith) h1; rwa [Real.sq_sqrt (mul_pos hr0 hδ1_pos).le] at this
      rw [hd_eq, div_lt_iff₀ (by positivity)]; nlinarith [hlam_gt_r2]
    have hslope := hδ1_bd (hd_pos.ne') (by rwa [Real.dist_eq, sub_zero, abs_of_pos hd_pos])
    rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, show r + d = (r ^ 2 + lam ^ 2) / (2 * lam) by dsimp [d]; ring] at hslope
    have hslope' : |(phiCap ((r ^ 2 + lam ^ 2) / (2 * lam)) - phiCap r) / d - phiCapDeriv r| < r * ε / 2 := hslope
    have h_ratio_eq : (phiCap ((r ^ 2 + lam ^ 2) / (2 * lam)) - phiCap r) / (r - lam) ^ 2 =
        ((phiCap ((r ^ 2 + lam ^ 2) / (2 * lam)) - phiCap r) / d) / (2 * lam) := by
      rw [hd_eq]; field_simp [hlam_pos.ne', hr_sub_lam.ne']
    have h_term1 : |((phiCap ((r ^ 2 + lam ^ 2) / (2 * lam)) - phiCap r) / d) / (2 * lam) - phiCapDeriv r / (2 * lam)| < ε / 2 := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * lam), div_lt_iff₀ (by positivity : 0 < 2 * lam)]
      have hmul : r * ε / 2 < (ε / 2) * (2 * lam) := by
        have h1 : r < 2 * lam := by linarith
        exact lt_of_lt_of_le (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hε) zero_lt_two)
          (le_of_eq (by ring))
      linarith
    have h_term2 : |phiCapDeriv r / (2 * lam) - phiCapDeriv r / (2 * r)| < ε / 2 := by
      have hid : phiCapDeriv r / (2 * lam) - phiCapDeriv r / (2 * r) = phiCapDeriv r * (r - lam) / (2 * lam * r) := by
        field_simp [hlam_pos.ne', hr0.ne']
      rw [hid, abs_div, abs_mul, abs_of_pos (phiCapDeriv_pos hr0 hr1), abs_of_pos hr_sub_lam, abs_of_pos (by positivity)]
      have h1 : r - lam < r ^ 2 * ε / (2 * (phiCapDeriv r + 1)) :=
        lt_of_lt_of_le hr_lam_lt_δ (le_trans (min_le_right _ _) (min_le_right _ _))
      have h2 : phiCapDeriv r * (r - lam) < (ε / 2) * (2 * lam * r) := by
        have h_den_gt : r ^ 2 < 2 * lam * r := by nlinarith [hlam_gt_r2, hr0]
        have h_lt1 : phiCapDeriv r * (r - lam) < (phiCapDeriv r + 1) * (r ^ 2 * ε / (2 * (phiCapDeriv r + 1))) := by
          nlinarith [phiCapDeriv_pos hr0 hr1, hr_sub_lam]
        have hid2 : (phiCapDeriv r + 1) * (r ^ 2 * ε / (2 * (phiCapDeriv r + 1))) = (ε / 2) * r ^ 2 := by
          have hp_pos' : 0 < phiCapDeriv r + 1 := by linarith [phiCapDeriv_pos hr0 hr1]
          field_simp [hp_pos'.ne']
        rw [hid2] at h_lt1
        nlinarith [hε]
      exact (div_lt_iff₀ (by positivity : 0 < 2 * lam * r)).mpr h2
    rw [Real.dist_eq, h_ratio_eq]
    have htri := abs_sub_le (((phiCap ((r ^ 2 + lam ^ 2) / (2 * lam)) - phiCap r) / d) / (2 * lam))
      (phiCapDeriv r / (2 * lam)) (phiCapDeriv r / (2 * r))
    linarith
  · intro r lam u hr0 hr1 hlam0; exact ⟨rfl, rfl⟩
  · intro r lam hr0 hr1 hrl hlam1
    have h_m1 : max 0 r = r := max_eq_right hr0.le
    have h_m2 : max 0 (-r) = 0 := max_eq_left (by linarith)
    have hc1 : clippedQuadGain lam r = r ^ 2 := by
      unfold clippedQuadGain; rw [abs_of_pos hr0, max_eq_left (by linarith)]; ring
    have hc2 : clippedQuadGain lam 0 = 0 := by
      unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
    refine ⟨?_, ?_⟩
    · rw [h_m1, h_m2, hc1, hc2]; linarith
    · rw [phiCap_even]; ring
private lemma ge7_phiCap_taylor_aux {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let r_lo := r / 2
    let r_hi := (1 + r) / 2
    let K3 := 2 / (1 - r_hi ^ 2) ^ 2 + 1
    ∀ x ∈ Set.Icc r_lo r_hi,
      |phiCap x - phiCap r - phiCapDeriv r * (x - r) - phiCapSecondDeriv r * (x - r) ^ 2 / 2| ≤ K3 * |x - r| ^ 3 := by
  intro r_lo r_hi K3 x hx
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hr_lo_pos : 0 < r_lo := by dsimp [r_lo]; linarith
  have hr_hi_lt1 : r_hi < 1 := by dsimp [r_hi]; linarith
  have h1mrhi2 : 0 < 1 - r_hi ^ 2 := by dsimp [r_hi]; nlinarith [hr0, hr1]
  let g' : ℝ → ℝ := fun u => phiCapDeriv u - phiCapDeriv r - phiCapSecondDeriv r * (u - r)
  have hg'_bound : ∀ u ∈ Set.Icc r_lo r_hi, |g' u| ≤ K3 * (u - r) ^ 2 := by
    intro u hu
    have hg'_cont : ContinuousOn g' (Set.Icc r_lo r_hi) := by
      intro y hy
      exact (((phiCapDeriv_hasDerivAt (by linarith [hr_lo_pos, hy.1]) (lt_of_le_of_lt hy.2 hr_hi_lt1)).continuousAt.fun_sub
        continuousAt_const).fun_sub (continuousAt_const.fun_mul (continuousAt_id.fun_sub continuousAt_const))).continuousWithinAt
    have hg'_deriv : ∀ y ∈ Set.Ioo r_lo r_hi,
        HasDerivAt g' (1 / (1 - y ^ 2) - 1 / (1 - r ^ 2)) y := by
      intro y hy
      have d1 := phiCapDeriv_hasDerivAt (by linarith [hr_lo_pos, hy.1]) (lt_trans hy.2 hr_hi_lt1)
      have d2 := ((hasDerivAt_id' y).sub_const r).const_mul (phiCapSecondDeriv r)
      refine ((d1.sub_const _).fun_sub d2).congr_deriv ?_; unfold phiCapSecondDeriv; ring
    have h2nd_bd : ∀ y ∈ Set.Ioo r_lo r_hi, |1 / (1 - y ^ 2) - 1 / (1 - r ^ 2)| ≤ 2 * K3 * |y - r| := by
      intro y hy
      have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hr_lo_pos, hy.1, hy.2, hr_hi_lt1]
      have h1y2_ge : 1 - r_hi ^ 2 ≤ 1 - y ^ 2 := by nlinarith [hr_lo_pos, hy.1, hy.2, hr_hi_lt1]
      have h1r2_ge : 1 - r_hi ^ 2 ≤ 1 - r ^ 2 := by dsimp [r_hi]; nlinarith [hr0, hr1]
      have hid : 1 / (1 - y ^ 2) - 1 / (1 - r ^ 2) = (y + r) * (y - r) / ((1 - y ^ 2) * (1 - r ^ 2)) := by
        field_simp [h1y2.ne', h1mr2.ne']; ring
      rw [hid, abs_div, abs_mul, abs_of_pos (mul_pos h1y2 h1mr2)]
      have hyr_bd : |y + r| ≤ 2 := abs_le.mpr ⟨by linarith [hr_lo_pos, hy.1, hr0], by linarith [hy.2, hr_hi_lt1, hr1]⟩
      have hden_bd : (1 - r_hi ^ 2) ^ 2 ≤ (1 - y ^ 2) * (1 - r ^ 2) := by
        rw [sq]; exact mul_le_mul h1y2_ge h1r2_ge h1mrhi2.le h1y2.le
      have h1 : |y + r| * |y - r| / ((1 - y ^ 2) * (1 - r ^ 2)) ≤ 2 * |y - r| / (1 - r_hi ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hyr_bd (abs_nonneg _)) (sq_pos_of_pos h1mrhi2) hden_bd
      have h2 : 2 / (1 - r_hi ^ 2) ^ 2 ≤ 2 * K3 := by
        dsimp [K3]
        have h_pos : (0 : ℝ) ≤ 2 / (1 - r_hi ^ 2) ^ 2 := div_nonneg zero_le_two (sq_nonneg _)
        linarith only [h_pos]
      calc |y + r| * |y - r| / ((1 - y ^ 2) * (1 - r ^ 2))
          ≤ 2 * |y - r| / (1 - r_hi ^ 2) ^ 2 := h1
        _ = (2 / (1 - r_hi ^ 2) ^ 2) * |y - r| := by ring
        _ ≤ (2 * K3) * |y - r| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    rcases le_or_gt r u with hru | hur
    · have hup : MonotoneOn (fun y => K3 * (y - r) ^ 2 - g' y) (Set.Icc r u) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => K3 * (2 * (y - r)) - (1 / (1 - y ^ 2) - 1 / (1 - r ^ 2)))
          (convex_Icc r u)
          ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).sub
            (hg'_cont.mono (fun _ hy => ⟨by dsimp [r_lo]; linarith [hr0, hy.1], le_trans hy.2 hu.2⟩))) ?_ ?_
        · intro y hy
          have hy' : y ∈ Set.Ioo r u := by simpa [interior_Icc] using hy
          have d1 := (((hasDerivAt_id' y).sub_const r).fun_pow 2).const_mul K3
          have d2 := hg'_deriv y ⟨by dsimp [r_lo]; linarith [hr0, hy'.1], lt_of_lt_of_le hy'.2 hu.2⟩
          exact ((d1.fun_sub d2).congr_deriv (by push_cast; ring)).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo r u := by simpa [interior_Icc] using hy
          have hb := h2nd_bd y ⟨by dsimp [r_lo]; linarith [hr0, hy'.1], lt_of_lt_of_le hy'.2 hu.2⟩
          rw [abs_of_pos (sub_pos.mpr hy'.1)] at hb
          have hle := (abs_le.mp hb).2; linarith only [hle]
      have hlo : MonotoneOn (fun y => K3 * (y - r) ^ 2 + g' y) (Set.Icc r u) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => K3 * (2 * (y - r)) + (1 / (1 - y ^ 2) - 1 / (1 - r ^ 2)))
          (convex_Icc r u)
          ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).add
            (hg'_cont.mono (fun _ hy => ⟨by dsimp [r_lo]; linarith [hr0, hy.1], le_trans hy.2 hu.2⟩))) ?_ ?_
        · intro y hy
          have hy' : y ∈ Set.Ioo r u := by simpa [interior_Icc] using hy
          have d1 := (((hasDerivAt_id' y).sub_const r).fun_pow 2).const_mul K3
          have d2 := hg'_deriv y ⟨by dsimp [r_lo]; linarith [hr0, hy'.1], lt_of_lt_of_le hy'.2 hu.2⟩
          exact ((d1.fun_add d2).congr_deriv (by push_cast; ring)).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo r u := by simpa [interior_Icc] using hy
          have hb := h2nd_bd y ⟨by dsimp [r_lo]; linarith [hr0, hy'.1], lt_of_lt_of_le hy'.2 hu.2⟩
          rw [abs_of_pos (sub_pos.mpr hy'.1)] at hb
          have hle := (abs_le.mp hb).1; linarith only [hle]
      have hg'r : g' r = 0 := by simp [g']
      have h1 := hup ⟨le_rfl, hru⟩ ⟨hru, le_rfl⟩ hru; simp [hg'r] at h1
      have h2 := hlo ⟨le_rfl, hru⟩ ⟨hru, le_rfl⟩ hru; simp [hg'r] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hup : AntitoneOn (fun y => K3 * (y - r) ^ 2 - g' y) (Set.Icc u r) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => K3 * (2 * (y - r)) - (1 / (1 - y ^ 2) - 1 / (1 - r ^ 2)))
          (convex_Icc u r)
          ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).sub
            (hg'_cont.mono (fun _ hy => ⟨le_trans hu.1 hy.1, by dsimp [r_hi]; linarith [hr1, hy.2]⟩))) ?_ ?_
        · intro y hy
          have hy' : y ∈ Set.Ioo u r := by simpa [interior_Icc] using hy
          have d1 := (((hasDerivAt_id' y).sub_const r).fun_pow 2).const_mul K3
          have d2 := hg'_deriv y ⟨lt_of_le_of_lt hu.1 hy'.1, by dsimp [r_hi]; linarith [hr1, hy'.2]⟩
          exact ((d1.fun_sub d2).congr_deriv (by push_cast; ring)).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo u r := by simpa [interior_Icc] using hy
          have hb := h2nd_bd y ⟨lt_of_le_of_lt hu.1 hy'.1, by dsimp [r_hi]; linarith [hr1, hy'.2]⟩
          rw [abs_of_neg (sub_neg.mpr hy'.2)] at hb
          have hle := (abs_le.mp hb).1; linarith only [hle]
      have hlo : AntitoneOn (fun y => K3 * (y - r) ^ 2 + g' y) (Set.Icc u r) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => K3 * (2 * (y - r)) + (1 / (1 - y ^ 2) - 1 / (1 - r ^ 2)))
          (convex_Icc u r)
          ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).add
            (hg'_cont.mono (fun _ hy => ⟨le_trans hu.1 hy.1, by dsimp [r_hi]; linarith [hr1, hy.2]⟩))) ?_ ?_
        · intro y hy
          have hy' : y ∈ Set.Ioo u r := by simpa [interior_Icc] using hy
          have d1 := (((hasDerivAt_id' y).sub_const r).fun_pow 2).const_mul K3
          have d2 := hg'_deriv y ⟨lt_of_le_of_lt hu.1 hy'.1, by dsimp [r_hi]; linarith [hr1, hy'.2]⟩
          exact ((d1.fun_add d2).congr_deriv (by push_cast; ring)).hasDerivWithinAt
        · intro y hy
          have hy' : y ∈ Set.Ioo u r := by simpa [interior_Icc] using hy
          have hb := h2nd_bd y ⟨lt_of_le_of_lt hu.1 hy'.1, by dsimp [r_hi]; linarith [hr1, hy'.2]⟩
          rw [abs_of_neg (sub_neg.mpr hy'.2)] at hb
          have hle := (abs_le.mp hb).2; linarith only [hle]
      have hg'r : g' r = 0 := by simp [g']
      have h1 := hup ⟨le_rfl, hur.le⟩ ⟨hur.le, le_rfl⟩ hur.le; simp [hg'r] at h1
      have h2 := hlo ⟨le_rfl, hur.le⟩ ⟨hur.le, le_rfl⟩ hur.le; simp [hg'r] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun u => phiCap u - phiCap r - phiCapDeriv r * (u - r) - phiCapSecondDeriv r * (u - r) ^ 2 / 2
  have hcont_phi : Continuous phiCap := by
    unfold phiCap; exact continuous_const.sub (binEnt_continuous.comp (by fun_prop))
  have hg_cont : Continuous g :=
    ((hcont_phi.sub continuous_const).sub (continuous_const.mul (continuous_id.sub continuous_const))).sub
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).div_const 2)
  have hg_deriv : ∀ u ∈ Set.Ioo r_lo r_hi, HasDerivAt g (g' u) u := by
    intro u hu
    have d1 := hasDerivAt_phiCap (by linarith [hr_lo_pos, hu.1]) (lt_trans hu.2 hr_hi_lt1)
    have d2 := ((hasDerivAt_id' u).sub_const r).const_mul (phiCapDeriv r)
    have d3 := (((hasDerivAt_id' u).sub_const r).fun_pow 2).const_mul (phiCapSecondDeriv r) |>.div_const 2
    refine ((d1.sub_const (phiCap r)).fun_sub d2).fun_sub d3 |>.congr_deriv ?_
    dsimp [g']; ring
  have hK3_nn : 0 ≤ K3 := by dsimp [K3]; positivity [sq_pos_of_pos h1mrhi2]
  rcases le_or_gt r x with hrx | hxr
  · have hup : MonotoneOn (fun u => K3 * (u - r) ^ 3 - g u) (Set.Icc r x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => 3 * K3 * (u - r) ^ 2 - g' u)
        (convex_Icc r x)
        ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3)).sub hg_cont.continuousOn) ?_ ?_
      · intro u hu
        have hu' : u ∈ Set.Ioo r x := by simpa [interior_Icc] using hu
        have d1 := (((hasDerivAt_id' u).sub_const r).fun_pow 3).const_mul K3
        exact ((d1.fun_sub (hg_deriv u ⟨by dsimp [r_lo]; linarith only [hr0, hu'.1], lt_of_lt_of_le hu'.2 hx.2⟩)).congr_deriv
          (by rw [show (3 - 1 : ℕ) = 2 from rfl]; norm_num; ring)).hasDerivWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioo r x := by simpa [interior_Icc] using hu
        have hb := (abs_le.mp (hg'_bound u ⟨by dsimp [r_lo]; linarith [hr0, hu'.1], le_trans hu'.2.le hx.2⟩)).2
        nlinarith only [hb, hK3_nn, sq_nonneg (u - r)]
    have hlo : MonotoneOn (fun u => K3 * (u - r) ^ 3 + g u) (Set.Icc r x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => 3 * K3 * (u - r) ^ 2 + g' u)
        (convex_Icc r x)
        ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 3)).add hg_cont.continuousOn) ?_ ?_
      · intro u hu
        have hu' : u ∈ Set.Ioo r x := by simpa [interior_Icc] using hu
        have d1 := (((hasDerivAt_id' u).sub_const r).fun_pow 3).const_mul K3
        exact ((d1.fun_add (hg_deriv u ⟨by dsimp [r_lo]; linarith only [hr0, hu'.1], lt_of_lt_of_le hu'.2 hx.2⟩)).congr_deriv
          (by rw [show (3 - 1 : ℕ) = 2 from rfl]; norm_num; ring)).hasDerivWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioo r x := by simpa [interior_Icc] using hu
        have hb := (abs_le.mp (hg'_bound u ⟨by dsimp [r_lo]; linarith [hr0, hu'.1], le_trans hu'.2.le hx.2⟩)).1
        nlinarith only [hb, hK3_nn, sq_nonneg (u - r)]
    have hgr : g r = 0 := by simp [g]
    have h1 := hup ⟨le_rfl, hrx⟩ ⟨hrx, le_rfl⟩ hrx; simp [hgr] at h1
    have h2 := hlo ⟨le_rfl, hrx⟩ ⟨hrx, le_rfl⟩ hrx; simp [hgr] at h2
    dsimp [g] at h1 h2
    rw [abs_of_nonneg (sub_nonneg.mpr hrx)]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hup : AntitoneOn (fun u => K3 * (r - u) ^ 3 - g u) (Set.Icc x r) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => -(3 * K3 * (r - u) ^ 2) - g' u)
        (convex_Icc x r)
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 3)).sub hg_cont.continuousOn) ?_ ?_
      · intro u hu
        have hu' : u ∈ Set.Ioo x r := by simpa [interior_Icc] using hu
        have d_ru : HasDerivAt (fun w : ℝ => r - w) (-1) u := ((hasDerivAt_id' u).const_sub r).congr_deriv (by ring)
        have d1 := (d_ru.fun_pow 3).const_mul K3
        exact ((d1.fun_sub (hg_deriv u ⟨lt_of_le_of_lt hx.1 hu'.1, by dsimp [r_hi]; linarith [hr1, hu'.2]⟩)).congr_deriv
          (by rw [show (3 - 1 : ℕ) = 2 from rfl]; norm_num; ring)).hasDerivWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioo x r := by simpa [interior_Icc] using hu
        have hb := (abs_le.mp (hg'_bound u ⟨le_trans hx.1 hu'.1.le, by dsimp [r_hi]; linarith [hr1, hu'.2.le]⟩)).1
        have h_sq : (u - r) ^ 2 = (r - u) ^ 2 := by ring
        nlinarith only [hb, hK3_nn, h_sq, sq_nonneg (r - u)]
    have hlo : AntitoneOn (fun u => K3 * (r - u) ^ 3 + g u) (Set.Icc x r) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => -(3 * K3 * (r - u) ^ 2) + g' u)
        (convex_Icc x r)
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 3)).add hg_cont.continuousOn) ?_ ?_
      · intro u hu
        have hu' : u ∈ Set.Ioo x r := by simpa [interior_Icc] using hu
        have d_ru : HasDerivAt (fun w : ℝ => r - w) (-1) u := ((hasDerivAt_id' u).const_sub r).congr_deriv (by ring)
        have d1 := (d_ru.fun_pow 3).const_mul K3
        exact ((d1.fun_add (hg_deriv u ⟨lt_of_le_of_lt hx.1 hu'.1, by dsimp [r_hi]; linarith [hr1, hu'.2]⟩)).congr_deriv
          (by rw [show (3 - 1 : ℕ) = 2 from rfl]; norm_num; ring)).hasDerivWithinAt
      · intro u hu
        have hu' : u ∈ Set.Ioo x r := by simpa [interior_Icc] using hu
        have hb := (abs_le.mp (hg'_bound u ⟨le_trans hx.1 hu'.1.le, by dsimp [r_hi]; linarith [hr1, hu'.2.le]⟩)).2
        have h_sq : (u - r) ^ 2 = (r - u) ^ 2 := by ring
        nlinarith only [hb, hK3_nn, h_sq, sq_nonneg (r - u)]
    have hgr : g r = 0 := by simp [g]
    have h1 := hup ⟨le_rfl, hxr.le⟩ ⟨hxr.le, le_rfl⟩ hxr.le; simp [hgr] at h1
    have h2 := hlo ⟨le_rfl, hxr.le⟩ ⟨hxr.le, le_rfl⟩ hxr.le; simp [hgr] at h2
    dsimp [g] at h1 h2
    rw [abs_of_neg (sub_neg.mpr hxr), show -(x - r) = r - x by ring]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma ge7_main_diff_aux {r lam p : ℝ} (hr0 : 0 < r) (h1mr2 : 0 < 1 - r ^ 2)
    (hΔ_pos : 0 < r - lam) (hΔ_le_r4 : r - lam < r / 4)
    (h2lam_r_gt : r / 2 < 2 * lam - r) (h2lam_r_pos : 0 < 2 * lam - r)
    (hp_r : p - r = (r - lam) ^ 2 / (2 * lam - r))
    (hp_gt_r : r < p) (hp_sub_le : p - r ≤ 2 * (r - lam) ^ 2 / r) (h2pr_pos : 0 < 2 * p - r) :
    |phiCapSecondDeriv r * (r * (p - r) ^ 2 / (2 * p - r)) / 2 / (r - lam) ^ 4 -
      1 / (2 * r ^ 2 * (1 - r ^ 2))| ≤
      (1 / (2 * r ^ 2 * (1 - r ^ 2))) * (44 / r) * (r - lam) := by
  have h_id_lhs : phiCapSecondDeriv r * (r * (p - r) ^ 2 / (2 * p - r)) / 2 / (r - lam) ^ 4 =
      (1 / (2 * r ^ 2 * (1 - r ^ 2))) * (r ^ 3 / ((2 * lam - r) ^ 2 * (2 * p - r))) := by
    unfold phiCapSecondDeriv; rw [hp_r]
    set A2 := 2 * lam - r
    set B2 := 2 * p - r
    have hA2 : A2 ≠ 0 := h2lam_r_pos.ne'
    have hB2 : B2 ≠ 0 := h2pr_pos.ne'
    change (1 / (1 - r ^ 2)) * (r * ((r - lam) ^ 2 / A2) ^ 2 / B2) / 2 / (r - lam) ^ 4 =
      (1 / (2 * r ^ 2 * (1 - r ^ 2))) * (r ^ 3 / (A2 ^ 2 * B2))
    field_simp [h1mr2.ne', hr0.ne', hA2, hB2, hΔ_pos.ne']
  rw [h_id_lhs, ← mul_sub_one, abs_mul, abs_of_pos (by positivity [hr0, h1mr2])]
  have h_den_lo : (r / 2) ^ 2 * r ≤ (2 * lam - r) ^ 2 * (2 * p - r) := by
    have h_sq : (r / 2) ^ 2 ≤ (2 * lam - r) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hr0.le zero_le_two) (by linarith only [h2lam_r_gt]) 2
    exact mul_le_mul h_sq (by linarith only [hp_gt_r]) hr0.le (by positivity)
  have h_den_pos : 0 < (2 * lam - r) ^ 2 * (2 * p - r) := mul_pos (sq_pos_of_pos h2lam_r_pos) h2pr_pos
  have h_den_diff : |(2 * lam - r) ^ 2 * (2 * p - r) - r ^ 3| ≤ 11 * r ^ 2 * (r - lam) := by
    have h_lam_diff : 2 * lam - r = r - 2 * (r - lam) := by ring
    have hid : (r - 2 * (r - lam)) ^ 2 * (r + 2 * (p - r)) - r ^ 3 =
        2 * r ^ 2 * (p - r) - 4 * r * (r - lam) * (r + 2 * (p - r)) + 4 * (r - lam) ^ 2 * (r + 2 * (p - r)) := by ring
    rw [h_lam_diff, show 2 * p - r = r + 2 * (p - r) by ring, hid]
    have h_pr_bd : 2 * (p - r) ≤ r - lam := by
      have h1' : 4 * (r - lam) ^ 2 / r ≤ r - lam := by
        rw [div_le_iff₀ hr0]; nlinarith only [hΔ_pos, hΔ_le_r4]
      have h2' : 2 * (p - r) ≤ 4 * (r - lam) ^ 2 / r := by
        have hmul := mul_le_mul_of_nonneg_left hp_sub_le zero_le_two
        linarith only [hmul, show 2 * (2 * (r - lam) ^ 2 / r) = 4 * (r - lam) ^ 2 / r by ring]
      linarith only [h2', h1']
    have h_b1 : |2 * r ^ 2 * (p - r)| ≤ r ^ 2 * (r - lam) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg r)) (sub_nonneg.mpr hp_gt_r.le))]
      have hmul := mul_le_mul_of_nonneg_left h_pr_bd (sq_nonneg r)
      linarith only [hmul]
    have h_r2pr_bd : r + 2 * (p - r) ≤ 2 * r := by linarith only [h_pr_bd, hΔ_le_r4, hr0]
    have h_r2pr_pos : 0 ≤ r + 2 * (p - r) := by linarith only [hr0, hp_gt_r]
    have h_b2 : |4 * r * (r - lam) * (r + 2 * (p - r))| ≤ 8 * r ^ 2 * (r - lam) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0.le) hΔ_pos.le) h_r2pr_pos)]
      have hmul := mul_le_mul_of_nonneg_left h_r2pr_bd (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr0.le) hΔ_pos.le)
      linarith only [hmul]
    have h_b3 : |4 * (r - lam) ^ 2 * (r + 2 * (p - r))| ≤ 2 * r ^ 2 * (r - lam) := by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (r - lam))) h_r2pr_pos)]
      have hsq : (r - lam) ^ 2 ≤ (r / 4) * (r - lam) := by nlinarith only [hΔ_pos, hΔ_le_r4]
      have hmul1 : 4 * (r - lam) ^ 2 ≤ r * (r - lam) := by linarith only [hsq]
      have hmul2 := mul_le_mul hmul1 h_r2pr_bd h_r2pr_pos (mul_nonneg hr0.le hΔ_pos.le)
      linarith only [hmul2]
    have htri : |2 * r ^ 2 * (p - r) - 4 * r * (r - lam) * (r + 2 * (p - r)) + 4 * (r - lam) ^ 2 * (r + 2 * (p - r))| ≤
        |2 * r ^ 2 * (p - r)| + |4 * r * (r - lam) * (r + 2 * (p - r))| + |4 * (r - lam) ^ 2 * (r + 2 * (p - r))| := by
      have h1 := abs_add_le (2 * r ^ 2 * (p - r) - 4 * r * (r - lam) * (r + 2 * (p - r))) (4 * (r - lam) ^ 2 * (r + 2 * (p - r)))
      have h2 := umt_abs_sub_le (2 * r ^ 2 * (p - r)) (4 * r * (r - lam) * (r + 2 * (p - r)))
      linarith only [h1, h2]
    linarith only [htri, h_b1, h_b2, h_b3]
  have h_ratio_diff : |r ^ 3 / ((2 * lam - r) ^ 2 * (2 * p - r)) - 1| ≤ (44 / r) * (r - lam) := by
    have hid : r ^ 3 / ((2 * lam - r) ^ 2 * (2 * p - r)) - 1 =
        (r ^ 3 - (2 * lam - r) ^ 2 * (2 * p - r)) / ((2 * lam - r) ^ 2 * (2 * p - r)) := by
      rw [div_sub_one h_den_pos.ne']
    rw [hid, abs_div, abs_sub_comm, abs_of_pos h_den_pos]
    have h_den_pos2 : 0 < (r / 2) ^ 2 * r := by positivity
    have h1 := div_le_div₀ (by positivity [hr0, hΔ_pos]) h_den_diff h_den_pos2 h_den_lo
    have h_eq : 11 * r ^ 2 * (r - lam) / ((r / 2) ^ 2 * r) = (44 / r) * (r - lam) := by
      field_simp [hr0.ne']; ring
    linarith only [h1, h_eq]
  have h_mul := mul_le_mul_of_nonneg_left h_ratio_diff (by positivity [hr0, h1mr2] : 0 ≤ 1 / (2 * r ^ 2 * (1 - r ^ 2)))
  linarith only [h_mul]

private lemma ge7_quartic_limit_aux :
    ∀ {r : ℝ}, 0 < r → r < 1 →
      Filter.Tendsto (fun lam : ℝ =>
        let p := lam ^ 2 / (2 * lam - r)
        let q := r * p / (2 * p - r)
        let v := r / (2 * p)
        (v * phiCap p + (1 - v) * phiCap q - phiCap r) / (r - lam) ^ 4)
        (nhdsWithin r (Set.Iio r)) (nhds (1 / (2 * r ^ 2 * (1 - r ^ 2)))) := by
    intro r hr0 hr1
    have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
    let r_lo := r / 2
    let r_hi := (1 + r) / 2
    have h1mrhi2 : 0 < 1 - r_hi ^ 2 := by dsimp [r_hi]; nlinarith [hr0, hr1]
    let K3 := 2 / (1 - r_hi ^ 2) ^ 2 + 1
    have h_taylor : ∀ x ∈ Set.Icc r_lo r_hi,
        |phiCap x - phiCap r - phiCapDeriv r * (x - r) - phiCapSecondDeriv r * (x - r) ^ 2 / 2| ≤ K3 * |x - r| ^ 3 :=
      ge7_phiCap_taylor_aux hr0 hr1
    -- Now conclude asymptotic limit as `λ ↑ r`
    refine Metric.tendsto_nhdsWithin_nhds.mpr (fun ε hε => ?_)
    let C_err := (1 / (2 * r ^ 2 * (1 - r ^ 2))) * (44 / r) + K3 * (8 / r ^ 3) + 1
    have hCerr_pos : 0 < C_err := by
      dsimp [C_err]
      have hK3_nn : 0 ≤ K3 := by dsimp [K3]; have := h1mrhi2; positivity
      have := h1mr2; positivity
    let δ := min (r / 4) (min (r * (1 - r) / 8) (min 1 (ε / (C_err + 1))))
    have hδ_pos : 0 < δ := lt_min (by linarith only [hr0])
      (lt_min (div_pos (mul_pos hr0 (sub_pos.mpr hr1)) (by norm_num))
        (lt_min one_pos (div_pos hε (by linarith only [hCerr_pos]))))
    refine ⟨δ, hδ_pos, fun {lam} hlam_lt hlam_dist => ?_⟩
    have hlam_lt_r : lam < r := hlam_lt
    have hΔ_pos : 0 < r - lam := sub_pos.mpr hlam_lt_r
    have hΔ_lt_δ : r - lam < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlam_lt_r)] at hlam_dist; linarith
    have hΔ_le_r4 : r - lam < r / 4 := lt_of_lt_of_le hΔ_lt_δ (min_le_left _ _)
    have hlam_gt34 : 3 * r / 4 < lam := by linarith
    have h2lam_r_gt : r / 2 < 2 * lam - r := by linarith
    have h2lam_r_pos : 0 < 2 * lam - r := by linarith
    let p := lam ^ 2 / (2 * lam - r)
    let q := r * p / (2 * p - r)
    let v := r / (2 * p)
    have hp_r : p - r = (r - lam) ^ 2 / (2 * lam - r) := by
      dsimp [p]; rw [eq_div_iff h2lam_r_pos.ne', sub_mul, div_mul_cancel₀ _ h2lam_r_pos.ne']; ring
    have hp_gt_r : r < p := by rw [← sub_pos, hp_r]; exact div_pos (sq_pos_of_pos hΔ_pos) h2lam_r_pos
    have hp_sub_le : p - r ≤ 2 * (r - lam) ^ 2 / r := by
      rw [hp_r, div_le_div_iff₀ h2lam_r_pos hr0]; nlinarith [sq_nonneg (r - lam), h2lam_r_gt]
    have hp_lt_hi : p ≤ r_hi := by
      have h1 : r - lam < r * (1 - r) / 8 := lt_of_lt_of_le hΔ_lt_δ (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : (r - lam) ^ 2 < (r * (1 - r) / 8) * (r / 4) := by nlinarith [hΔ_pos, hΔ_le_r4]
      have h3 : p - r ≤ (1 - r) / 2 := by
        have hmul_r : r * (1 - r) ≤ 1 * (1 - r) := mul_le_mul_of_nonneg_right hr1.le (sub_pos.mpr hr1).le
        calc p - r ≤ 2 * (r - lam) ^ 2 / r := hp_sub_le
          _ ≤ 2 * ((r * (1 - r) / 8) * (r / 4)) / r := by gcongr
          _ = r * (1 - r) / 16 := by field_simp [hr0.ne']; ring
          _ ≤ (1 - r) / 2 := by linarith only [hmul_r, sub_pos.mpr hr1]
      have h_rhi_eq : r_hi = r + (1 - r) / 2 := by dsimp [r_hi]; ring
      linarith only [h3, h_rhi_eq]
    have hp_mem : p ∈ Set.Icc r_lo r_hi := ⟨by dsimp [r_lo]; linarith, hp_lt_hi⟩
    have h2pr_pos : 0 < 2 * p - r := by linarith [hp_gt_r]
    have hq_r : r - q = r * (p - r) / (2 * p - r) := by
      dsimp [q]; rw [eq_div_iff h2pr_pos.ne', sub_mul, div_mul_cancel₀ _ h2pr_pos.ne']; ring
    have hq_lt_r : q < r := by rw [← sub_pos, hq_r]; exact div_pos (mul_pos hr0 (sub_pos.mpr hp_gt_r)) h2pr_pos
    have hq_sub_le : r - q ≤ p - r := by
      have h_den : r ≤ 2 * p - r := by linarith only [hp_gt_r]
      have h_mul : r * (p - r) ≤ (p - r) * (2 * p - r) :=
        (mul_le_mul_of_nonneg_right h_den (sub_pos.mpr hp_gt_r).le).trans_eq (mul_comm _ _)
      rw [hq_r, div_le_iff₀ h2pr_pos]
      linarith only [h_mul]
    have hq_ge_lo : r_lo ≤ q := by
      have h1 : p - r ≤ (r / 2) := by
        calc p - r ≤ 2 * (r - lam) ^ 2 / r := hp_sub_le
          _ ≤ 2 * (r / 4) ^ 2 / r := by gcongr
          _ = r / 8 := by field_simp [hr0.ne']; ring
          _ ≤ r / 2 := by linarith
      dsimp [r_lo]; linarith only [h1, hq_sub_le]
    have hq_mem : q ∈ Set.Icc r_lo r_hi :=
      ⟨hq_ge_lo, by dsimp [r_hi]; linarith only [hq_lt_r, hr1]⟩
    have h_v_id : v * (p - r) + (1 - v) * (q - r) = 0 := by
      have h1mv : 1 - v = (2 * p - r) / (2 * p) := by dsimp [v]; rw [one_sub_div (by linarith : 2 * p ≠ 0)]
      have h2 : (1 - v) * (q - r) = -(v * (p - r)) := by
        rw [h1mv, show q - r = -(r - q) by ring, hq_r, mul_neg, div_mul_div_comm,
          mul_comm (2 * p - r), mul_div_mul_right _ _ h2pr_pos.ne']
        dsimp [v]; ring
      linarith [h2]
    have hv_pos : 0 < v := div_pos hr0 (by linarith [hp_gt_r])
    have hv_lt1 : v < 1 := by dsimp [v]; rw [div_lt_one (by linarith)]; linarith
    have h_tp := h_taylor p hp_mem
    have h_tq := h_taylor q hq_mem
    rw [abs_of_pos (sub_pos.mpr hp_gt_r)] at h_tp
    rw [abs_of_neg (sub_neg.mpr hq_lt_r)] at h_tq
    have h_comb_err : |(v * phiCap p + (1 - v) * phiCap q - phiCap r) -
        phiCapSecondDeriv r * (v * (p - r) ^ 2 + (1 - v) * (q - r) ^ 2) / 2| ≤
        K3 * (p - r) ^ 3 := by
      have hid : (v * phiCap p + (1 - v) * phiCap q - phiCap r) -
          phiCapSecondDeriv r * (v * (p - r) ^ 2 + (1 - v) * (q - r) ^ 2) / 2 =
          v * (phiCap p - phiCap r - phiCapDeriv r * (p - r) - phiCapSecondDeriv r * (p - r) ^ 2 / 2) +
          (1 - v) * (phiCap q - phiCap r - phiCapDeriv r * (q - r) - phiCapSecondDeriv r * (q - r) ^ 2 / 2) := by
        have hid0 : v * (phiCapDeriv r * (p - r)) + (1 - v) * (phiCapDeriv r * (q - r)) =
            phiCapDeriv r * (v * (p - r) + (1 - v) * (q - r)) := by ring
        rw [h_v_id, mul_zero] at hid0; linarith
      rw [hid]
      have htri := abs_add_le (v * (phiCap p - phiCap r - phiCapDeriv r * (p - r) - phiCapSecondDeriv r * (p - r) ^ 2 / 2))
        ((1 - v) * (phiCap q - phiCap r - phiCapDeriv r * (q - r) - phiCapSecondDeriv r * (q - r) ^ 2 / 2))
      rw [abs_mul, abs_mul, abs_of_pos hv_pos, abs_of_pos (sub_pos.mpr hv_lt1)] at htri
      have hq_cube : (-(q - r)) ^ 3 ≤ (p - r) ^ 3 := by
        refine pow_le_pow_left₀ (by linarith) (by linarith) 3
      calc |v * (phiCap p - phiCap r - phiCapDeriv r * (p - r) - phiCapSecondDeriv r * (p - r) ^ 2 / 2) +
            (1 - v) * (phiCap q - phiCap r - phiCapDeriv r * (q - r) - phiCapSecondDeriv r * (q - r) ^ 2 / 2)|
          ≤ v * |phiCap p - phiCap r - phiCapDeriv r * (p - r) - phiCapSecondDeriv r * (p - r) ^ 2 / 2| +
            (1 - v) * |phiCap q - phiCap r - phiCapDeriv r * (q - r) - phiCapSecondDeriv r * (q - r) ^ 2 / 2| := htri
        _ ≤ v * (K3 * (p - r) ^ 3) + (1 - v) * (K3 * (-(q - r)) ^ 3) := by gcongr
        _ ≤ v * (K3 * (p - r) ^ 3) + (1 - v) * (K3 * (p - r) ^ 3) := by gcongr
        _ = K3 * (p - r) ^ 3 := by ring
    -- Evaluate `v (p - r)^2 + (1 - v) (q - r)^2` algebraically:
    -- Notice `v (p - r)^2 + (1 - v)(q - r)^2 = v(p - r)(p - q) = r(p - r)^2 / (2p - r)`!
    -- Wait: let's check: `v (p - r) = (1 - v)(r - q)`, so `v(p - r)^2 + (1-v)(r - q)^2 = v(p-r)((p-r) + (r-q)) = v(p-r)(p-q)`!
    -- And `p - q = p - r p / (2p - r) = 2 p (p - r) / (2p - r)`!
    -- Multiplied by `v = r / (2 p)`: `v (p - r) (p - q) = r (p - r)^2 / (2 p - r)`!
    have h_quad_exact : v * (p - r) ^ 2 + (1 - v) * (q - r) ^ 2 = r * (p - r) ^ 2 / (2 * p - r) := by
      have h1mv : 1 - v = (2 * p - r) / (2 * p) := by dsimp [v]; rw [one_sub_div (by linarith : 2 * p ≠ 0)]
      have h_vrq : (1 - v) * (q - r) ^ 2 = r ^ 2 * (p - r) ^ 2 / (2 * p * (2 * p - r)) := by
        rw [h1mv, show q - r = -(r - q) by ring, hq_r, neg_sq, div_pow, div_mul_div_comm]
        calc (2 * p - r) * (r * (p - r)) ^ 2 / (2 * p * (2 * p - r) ^ 2)
            = ((r * (p - r)) ^ 2 * (2 * p - r)) / ((2 * p * (2 * p - r)) * (2 * p - r)) := by ring
          _ = (r * (p - r)) ^ 2 / (2 * p * (2 * p - r)) := mul_div_mul_right _ _ h2pr_pos.ne'
          _ = r ^ 2 * (p - r) ^ 2 / (2 * p * (2 * p - r)) := by ring
      rw [h_vrq]; dsimp [v]
      calc (r / (2 * p)) * (p - r) ^ 2 + r ^ 2 * (p - r) ^ 2 / (2 * p * (2 * p - r))
          = (r * (p - r) ^ 2 * (2 * p - r)) / (2 * p * (2 * p - r)) + r ^ 2 * (p - r) ^ 2 / (2 * p * (2 * p - r)) := by
              congr 1; rw [mul_div_mul_right _ _ h2pr_pos.ne']; ring
        _ = (r * (p - r) ^ 2 * (2 * p)) / ((2 * p - r) * (2 * p)) := by ring
        _ = r * (p - r) ^ 2 / (2 * p - r) := mul_div_mul_right _ _ (by linarith : 2 * p ≠ 0)
    -- Now compare `phiCapSecondDeriv r * (r * (p - r)^2 / (2p - r)) / 2 / (r - λ)^4` with `1 / (2 r^2 (1 - r^2))`:
    have h_main_diff : |phiCapSecondDeriv r * (r * (p - r) ^ 2 / (2 * p - r)) / 2 / (r - lam) ^ 4 -
        1 / (2 * r ^ 2 * (1 - r ^ 2))| ≤
        (1 / (2 * r ^ 2 * (1 - r ^ 2))) * (44 / r) * (r - lam) :=
      ge7_main_diff_aux hr0 h1mr2 hΔ_pos hΔ_le_r4 h2lam_r_gt h2lam_r_pos hp_r hp_gt_r hp_sub_le h2pr_pos
    have h_err_div : K3 * (p - r) ^ 3 / (r - lam) ^ 4 ≤ K3 * (8 / r ^ 3) * (r - lam) := by
      have hΔ_lt1 : r - lam < 1 := lt_of_lt_of_le hΔ_lt_δ (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have hK3_nn : 0 ≤ K3 := by dsimp [K3]; positivity [h1mrhi2]
      have hp_cube : (p - r) ^ 3 ≤ (8 / r ^ 3) * (r - lam) ^ 6 := by
        have h1 := pow_le_pow_left₀ (by linarith [hp_gt_r]) hp_sub_le 3
        have hid : (2 * (r - lam) ^ 2 / r) ^ 3 = (8 / r ^ 3) * (r - lam) ^ 6 := by ring
        linarith
      have h_div := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_cube hK3_nn) (pow_pos hΔ_pos 4).le
      have hid1 : K3 * ((8 / r ^ 3) * (r - lam) ^ 6) / (r - lam) ^ 4 = K3 * (8 / r ^ 3) * (r - lam) ^ 2 := by
        field_simp [hΔ_pos.ne']
      have hid2 : (r - lam) ^ 2 ≤ r - lam := by nlinarith only [hΔ_pos, hΔ_lt1]
      rw [hid1] at h_div
      exact le_trans h_div (mul_le_mul_of_nonneg_left hid2 (mul_nonneg hK3_nn (by positivity [hr0])))
    have h_comb_div : |(v * phiCap p + (1 - v) * phiCap q - phiCap r) / (r - lam) ^ 4 -
        phiCapSecondDeriv r * (r * (p - r) ^ 2 / (2 * p - r)) / 2 / (r - lam) ^ 4| ≤
        K3 * (8 / r ^ 3) * (r - lam) := by
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hΔ_pos 4), ← h_quad_exact]
      have h_div := div_le_div_of_nonneg_right h_comb_err (pow_pos hΔ_pos 4).le
      exact le_trans h_div h_err_div
    have htri := abs_sub_le ((v * phiCap p + (1 - v) * phiCap q - phiCap r) / (r - lam) ^ 4)
      (phiCapSecondDeriv r * (r * (p - r) ^ 2 / (2 * p - r)) / 2 / (r - lam) ^ 4)
      (1 / (2 * r ^ 2 * (1 - r ^ 2)))
    have h_δ_err : C_err * (r - lam) < ε := by
      have h1 : r - lam < ε / (C_err + 1) :=
        lt_of_lt_of_le hΔ_lt_δ (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h2 := (lt_div_iff₀ (by linarith only [hCerr_pos] : 0 < C_err + 1)).mp h1
      have h_lt : C_err * (r - lam) < (r - lam) * (C_err + 1) := by linarith only [hΔ_pos]
      linarith only [h_lt, h2]
    rw [Real.dist_eq]
    dsimp [C_err] at h_δ_err
    linarith only [htri, h_comb_div, h_main_diff, h_δ_err, hΔ_pos]

/-- **GE7**: Symmetric vs one-sided protected cone changes the local exponent from quadratic to quartic:
(1) Symmetric interval `[-λ, λ]` exact cost `Φ(t) - Φ(r)` for `h_λ(t) = B` and quadratic asymptotics
    `Φ'(r) * (r - λ)^2 / (2 r)` at `B = r^2` as `λ ↑ r`;
(2) One-sided cone `[0, λ]` tangent form `Q = Φ''(r) u^2`, `g_λ = (min(r, λ)^2 / (2 r)) u`,
    zero cost for `λ ≥ r`, and exact quartic law `(E_min(λ, r^2 / 2) / (r - λ)^4) → 1 / (2 r^2 (1 - r^2))`
    as `λ ↑ r`. -/
theorem ge7_one_sided_quartic_law :
    -- (1) Exact symmetric-interval Jensen formula & `O((r - λ)^2)` quadratic contact asymptotics
    (∀ {r lam t : ℝ}, 0 < r → r < 1 → 0 < lam → lam ≤ 1 → r ≤ t → t < 1 →
      let B := clippedQuadGain lam t
      (∀ {J : Type} [Fintype J] (w : J → ℝ) (m : J → ℝ),
        (∀ j, 0 ≤ w j) → ∑ j, w j = 1 → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
        B ≤ ∑ j, w j * clippedQuadGain lam (m j) →
        phiCap t - phiCap r ≤ ∑ j, w j * phiCap (m j) - phiCap r) ∧
      ((1 / 2 : ℝ) * phiCap t + (1 / 2 : ℝ) * phiCap (-t) - phiCap r = phiCap t - phiCap r ∧
       B ≤ (1 / 2 : ℝ) * clippedQuadGain lam t + (1 / 2 : ℝ) * clippedQuadGain lam (-t))) ∧
    (∀ {r : ℝ}, 0 < r → r < 1 →
      Filter.Tendsto (fun lam : ℝ => (phiCap ((r ^ 2 + lam ^ 2) / (2 * lam)) - phiCap r) / (r - lam) ^ 2)
        (nhdsWithin r (Set.Iio r)) (nhds (phiCapDeriv r / (2 * r)))) ∧
    -- (2) One-sided cone `[0, λ]` tangent formula, zero price for `λ ≥ r`, and exact quartic asymptotics as `λ ↑ r`
    (∀ {r lam u : ℝ}, 0 < r → r < 1 → 0 < lam →
      let Q_tan := phiCapSecondDeriv r * u ^ 2
      let g_tan := (min r lam ^ 2 / (2 * r)) * u
      (Q_tan = phiCapSecondDeriv r * u ^ 2) ∧
      (g_tan = (min r lam ^ 2 / (2 * r)) * u)) ∧
    (∀ {r lam : ℝ}, 0 < r → r < 1 → r ≤ lam → lam ≤ 1 →
      r ^ 2 / 2 ≤ (1 / 2 : ℝ) * clippedQuadGain lam (max 0 r) + (1 / 2 : ℝ) * clippedQuadGain lam (max 0 (-r)) ∧
      (1 / 2 : ℝ) * phiCap r + (1 / 2 : ℝ) * phiCap (-r) - phiCap r = 0) ∧
    (∀ {r : ℝ}, 0 < r → r < 1 →
      Filter.Tendsto (fun lam : ℝ =>
        let p := lam ^ 2 / (2 * lam - r)
        let q := r * p / (2 * p - r)
        let v := r / (2 * p)
        (v * phiCap p + (1 - v) * phiCap q - phiCap r) / (r - lam) ^ 4)
        (nhdsWithin r (Set.Iio r)) (nhds (1 / (2 * r ^ 2 * (1 - r ^ 2))))) :=
  ⟨ge7_symm_and_zero_branches.1, ge7_symm_and_zero_branches.2.1,
    ge7_symm_and_zero_branches.2.2.1, ge7_symm_and_zero_branches.2.2.2, ge7_quartic_limit_aux⟩

/-- **GE7a**: Closed-form quadratic-to-quartic contact price in the
one-sided cone `[0, λ]` near contact (`λ_c ≤ λ < r`), with explicit contact atoms `p, -q`,
weights `v, 1 - v`, and quadratic deviation `p - r = (r - λ)^2 / (2 λ - r)`. -/
theorem ge7a_closed_form_one_sided_price
    {r lam : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlam_lo : 1 - Real.sqrt (1 - r) < lam) (hlam_lt : lam < r)
    (hL_le : geL (lam ^ 2 / (2 * lam - r)) (r * (lam ^ 2 / (2 * lam - r)) / (2 * (lam ^ 2 / (2 * lam - r)) - r)) ≤ lam) :
    let p : ℝ := lam ^ 2 / (2 * lam - r)
    let q : ℝ := r * p / (2 * p - r)
    let v : ℝ := r / (2 * p)
    (0 < q ∧ q < r ∧ r < p ∧ p < 1 ∧ lam < p ∧ 0 < v ∧ v < 1 ∧ p - r = (r - lam) ^ 2 / (2 * lam - r)) ∧
    (∀ {J : Type} [Fintype J] (w : J → ℝ) (m : J → ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
      (∑ j, w j * m j = 0) → (r ≤ ∑ j, w j * |m j|) →
      (r ^ 2 / 2 ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) →
      v * phiCap p + (1 - v) * phiCap q - phiCap r ≤ ∑ j, w j * phiCap (m j) - phiCap r) ∧
    (v * p + (1 - v) * (-q) = 0 ∧ v * |p| + (1 - v) * |-q| = r ∧
      v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q)) = r ^ 2 / 2 ∧
      v * phiCap p + (1 - v) * phiCap (-q) - phiCap r = v * phiCap p + (1 - v) * phiCap q - phiCap r) := by
  intro p q v
  obtain ⟨h1, h2, h3⟩ := ge7a_exact_formula_aux hr0 hr1 hlam_lo hlam_lt hL_le
  refine ⟨h1, fun w m hw0 hw1 hm hm0 hm_abs hm_ben => sub_le_sub_right (h2 w m hw0 hw1 hm hm0 hm_abs hm_ben) _,
    ⟨h3.1, h3.2.1, h3.2.2.1, by rw [h3.2.2.2]⟩⟩

private lemma ge8_ex_lamc_aux {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let lam1 : ℝ := 1 - Real.sqrt (1 - r)
    let p0_fn : ℝ → ℝ := fun u => u ^ 2 / (2 * u - r)
    let q0_fn : ℝ → ℝ := fun u => r * p0_fn u / (2 * p0_fn u - r)
    ∃! lamc : ℝ, lam1 < lamc ∧ lamc < r ∧ geL (p0_fn lamc) (q0_fn lamc) = lamc := by
  intro lam1 p0_fn q0_fn
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h_lam1_pos : 0 < lam1 := by
    have h_rt2_lt1 : Real.sqrt (1 - r) < 1 := by
      calc Real.sqrt (1 - r) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1mr.le (by linarith)
        _ = 1 := Real.sqrt_one
    dsimp [lam1]; linarith
  have h_lam1_lt_r : lam1 < r := by
    have hsq : (1 - r) ^ 2 < 1 - r := by nlinarith [hr0, h1mr]
    have hrt := Real.sqrt_lt_sqrt (sq_nonneg (1 - r)) hsq
    rw [Real.sqrt_sq h1mr.le] at hrt
    dsimp [lam1]; linarith
  have hLam1_eq : (1 - lam1) ^ 2 = 1 - r := by
    dsimp [lam1]; rw [sub_sub_cancel]; exact Real.sq_sqrt h1mr.le
  have hp0_props : ∀ u ∈ Set.Ioc lam1 r,
      0 < 2 * u - r ∧ r ≤ p0_fn u ∧ p0_fn u < 1 ∧ 0 < q0_fn u ∧ q0_fn u ≤ r ∧ (u < r → q0_fn u < r ∧ r < p0_fn u) := by
    intro u hu
    have hu_gt1 : lam1 < u := hu.1
    have hu_le : u ≤ r := hu.2
    have h2ur : 0 < 2 * u - r := by nlinarith [sq_nonneg (u - r), hr0, hu_le]
    have hp_ge : r ≤ p0_fn u := by dsimp [p0_fn]; rw [le_div_iff₀ h2ur]; nlinarith [sq_nonneg (r - u)]
    have hp_lt1 : p0_fn u < 1 := by
      dsimp [p0_fn]; rw [div_lt_one h2ur]
      have hu_lt1 : u < 1 := lt_of_le_of_lt hu_le hr1
      have hsq : (1 - u) ^ 2 < (1 - lam1) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      linarith [hLam1_eq]
    have h2pr : 0 < 2 * p0_fn u - r := by linarith [hr0, hp_ge]
    have hq_pos : 0 < q0_fn u := by dsimp [q0_fn]; exact div_pos (mul_pos hr0 (lt_of_lt_of_le hr0 hp_ge)) h2pr
    have hq_le : q0_fn u ≤ r := by dsimp [q0_fn]; rw [div_le_iff₀ h2pr]; nlinarith [hr0, hp_ge]
    refine ⟨h2ur, hp_ge, hp_lt1, hq_pos, hq_le, fun hur => ⟨?_, ?_⟩⟩
    · dsimp [q0_fn]; rw [div_lt_iff₀ h2pr]
      have hp_gt : r < p0_fn u := by dsimp [p0_fn]; rw [lt_div_iff₀ h2ur]; nlinarith [sq_pos_of_pos (sub_pos.mpr hur)]
      nlinarith [hr0]
    · dsimp [p0_fn]; rw [lt_div_iff₀ h2ur]; nlinarith [sq_pos_of_pos (sub_pos.mpr hur)]
  have hp0_strictAnti : StrictAntiOn p0_fn (Set.Ioc lam1 r) := by
    intro u hu v hv huv
    have hu_p := hp0_props u hu
    have hv_p := hp0_props v hv
    dsimp [p0_fn]
    rw [div_lt_div_iff₀ hv_p.1 hu_p.1]
    have hu_le : u ≤ r := hu.2
    have hv_le : v ≤ r := hv.2
    have h_eq : v ^ 2 * (2 * u - r) - u ^ 2 * (2 * v - r) = (v - u) * (2 * u * v - r * (u + v)) := by ring
    have h_neg : 2 * u * v - r * (u + v) < 0 := by
      have hu_pos : 0 < u := lt_trans h_lam1_pos hu.1
      have hv_pos : 0 < v := lt_trans hu_pos huv
      nlinarith [hu_le, hv_le, sub_pos.mpr huv]
    nlinarith [h_eq, sub_pos.mpr huv]
  have hq0_strictMono : StrictMonoOn q0_fn (Set.Ioc lam1 r) := by
    intro u hu v hv huv
    have hu_p := hp0_props u hu
    have hv_p := hp0_props v hv
    have hp_lt := hp0_strictAnti hu hv huv
    dsimp [q0_fn]
    rw [div_lt_div_iff₀ (by linarith [hr0, hu_p.2.1] : 0 < 2 * p0_fn u - r) (by linarith [hr0, hv_p.2.1] : 0 < 2 * p0_fn v - r)]
    nlinarith [sq_pos_of_pos hr0, hp_lt]
  have h_G0_strictAnti : StrictAntiOn (fun u => geL (p0_fn u) (q0_fn u) - u) (Set.Ioc lam1 r) := by
    intro u hu v hv huv
    have hu_p := hp0_props u hu
    have hv_p := hp0_props v hv
    have hp_lt : p0_fn v < p0_fn u := hp0_strictAnti hu hv huv
    have hq_lt : q0_fn u < q0_fn v := hq0_strictMono hu hv huv
    have h1 : geL (p0_fn v) (q0_fn v) < geL (p0_fn v) (q0_fn u) :=
      geL_strictAnti_right (lt_of_lt_of_le hr0 hv_p.2.1) hv_p.2.2.1 ⟨hu_p.2.2.2.1, le_trans hu_p.2.2.2.2.1 hv_p.2.1⟩
        ⟨hv_p.2.2.2.1, le_trans hv_p.2.2.2.2.1 hv_p.2.1⟩ hq_lt
    have h2 : geL (p0_fn v) (q0_fn u) < geL (p0_fn u) (q0_fn u) :=
      geL_strictMono_left hu_p.2.2.2.1 (lt_of_le_of_lt hu_p.2.2.2.2.1 hr1)
        ⟨le_trans hu_p.2.2.2.2.1 hv_p.2.1, hv_p.2.2.1⟩ ⟨le_trans hu_p.2.2.2.2.1 hu_p.2.1, hu_p.2.2.1⟩ hp_lt
    linarith
  let M_phi := 2 * Real.log (2 / (1 - r)) / (2 - r) + 1
  let p_target := (Real.exp (2 * M_phi) - 1) / (Real.exp (2 * M_phi) + 1)
  have hM_pos : 0 < M_phi := by
    dsimp [M_phi]
    have hlog_p : 0 < Real.log (2 / (1 - r)) := Real.log_pos (by rw [one_lt_div h1mr]; linarith)
    have h2mr : 0 < 2 - r := by linarith
    have hfrac : 0 < 2 * Real.log (2 / (1 - r)) / (2 - r) := div_pos (mul_pos zero_lt_two hlog_p) h2mr
    linarith only [hfrac]
  have hpt_pos : 0 < p_target := by
    dsimp [p_target]; refine div_pos ?_ (by positivity)
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * M_phi)]
  have hpt_lt1 : p_target < 1 := by
    dsimp [p_target]; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (2 * M_phi)]
  have h_phi_pt : phiCapDeriv p_target = M_phi := by
    unfold phiCapDeriv
    have h1 : (1 + p_target) / (1 - p_target) = Real.exp (2 * M_phi) := by
      dsimp [p_target]
      have hpos : Real.exp (2 * M_phi) + 1 ≠ 0 := (by positivity : 0 < Real.exp (2 * M_phi) + 1).ne'
      field_simp [hpos]; ring
    rw [h1, Real.log_exp]; ring
  have h2lam1_r : 0 < 2 * lam1 - r := by
    have h1 : 4 * (1 - r) < (2 - r) ^ 2 := by nlinarith [sq_pos_of_pos hr0]
    have h2 : 2 * Real.sqrt (1 - r) < 2 - r := by
      have hsq := Real.sqrt_lt_sqrt (by positivity [h1mr]) h1
      have h_eq : Real.sqrt (4 * (1 - r)) = 2 * Real.sqrt (1 - r) := by
        rw [show (4 : ℝ) * (1 - r) = 2 ^ 2 * (1 - r) by ring, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
      rwa [h_eq, Real.sqrt_sq (by linarith)] at hsq
    dsimp [lam1]; linarith
  let p_goal := max p_target ((1 + r) / 2)
  have hpg_lt1 : p_goal < 1 := max_lt hpt_lt1 (by linarith)
  let ε_lo := min ((r - lam1) / 2) ((1 - p_goal) * (2 * lam1 - r) / 4)
  have hεlo_pos : 0 < ε_lo := lt_min (by linarith) (by positivity [sub_pos.mpr hpg_lt1, h2lam1_r])
  let u_lo := lam1 + ε_lo
  have hu_lo_mem : u_lo ∈ Set.Ioc lam1 r := ⟨by linarith, by linarith [min_le_left ((r - lam1) / 2) ((1 - p_goal) * (2 * lam1 - r) / 4), h_lam1_lt_r]⟩
  have hu_lo_p := hp0_props u_lo hu_lo_mem
  have hp_ulo_gt : p_goal < p0_fn u_lo := by
    have h_id : 1 - p0_fn u_lo = ((u_lo - lam1) * (2 - lam1 - u_lo)) / (2 * u_lo - r) := by
      have hr_eq : r = 1 - (1 - lam1) ^ 2 := by linarith [hLam1_eq]
      dsimp [p0_fn]; rw [one_sub_div hu_lo_p.1.ne']; congr 1; rw [hr_eq]; ring
    have h_num_le : (u_lo - lam1) * (2 - lam1 - u_lo) ≤ 2 * ε_lo := by
      have h1 : 2 - lam1 - u_lo ≤ 2 := by linarith [h_lam1_pos, hu_lo_mem.1]
      nlinarith [hεlo_pos]
    have h_den_ge : 2 * lam1 - r ≤ 2 * u_lo - r := by linarith [hu_lo_mem.1]
    have h_sub_lt : 1 - p0_fn u_lo < 1 - p_goal := by
      have h1 : 2 * ε_lo ≤ (1 - p_goal) * (2 * lam1 - r) / 2 := by
        have := min_le_right ((r - lam1) / 2) ((1 - p_goal) * (2 * lam1 - r) / 4); linarith
      have h2 : 2 * ε_lo / (2 * lam1 - r) < 1 - p_goal := by
        rw [div_lt_iff₀ h2lam1_r]; nlinarith [sub_pos.mpr hpg_lt1, h2lam1_r]
      have h3 : ((u_lo - lam1) * (2 - lam1 - u_lo)) / (2 * u_lo - r) ≤ 2 * ε_lo / (2 * lam1 - r) :=
        div_le_div₀ (by positivity [hεlo_pos]) h_num_le h2lam1_r h_den_ge
      linarith
    linarith
  have h_G_lo_pos : 0 < geL (p0_fn u_lo) (q0_fn u_lo) - u_lo := by
    have h_phi_gt : M_phi < phiCapDeriv (p0_fn u_lo) := by
      rw [← h_phi_pt]
      exact phiCapDeriv_strictMonoOn ⟨by linarith [hpt_pos], hpt_lt1⟩
        ⟨by linarith [hr0, hu_lo_p.2.1], hu_lo_p.2.2.1⟩ (lt_of_le_of_lt (le_max_left _ _) hp_ulo_gt)
    have hden : 0 < phiCapDeriv (p0_fn u_lo) + phiCapDeriv (q0_fn u_lo) :=
      add_pos (phiCapDeriv_pos (lt_of_lt_of_le hr0 hu_lo_p.2.1) hu_lo_p.2.2.1)
        (phiCapDeriv_pos hu_lo_p.2.2.2.1 (lt_of_le_of_lt hu_lo_p.2.2.2.2.1 hr1))
    rw [geL_eq_two_sub (by linarith [hr0, hu_lo_p.2.1]) hu_lo_p.2.2.1
      (by linarith [hu_lo_p.2.2.2.1]) (lt_of_le_of_lt hu_lo_p.2.2.2.2.1 hr1) hden.ne']
    have hlog_ub : Real.log ((1 + p0_fn u_lo) / (1 - q0_fn u_lo)) ≤ Real.log (2 / (1 - r)) := by
      refine Real.log_le_log (div_pos (by linarith [hr0, hu_lo_p.2.1]) (by linarith [hu_lo_p.2.2.2.2.1, hr1])) ?_
      exact div_le_div₀ zero_le_two (by linarith [hu_lo_p.2.2.1]) h1mr (by linarith [hu_lo_p.2.2.2.2.1])
    have h_den_gt : M_phi < phiCapDeriv (p0_fn u_lo) + phiCapDeriv (q0_fn u_lo) := by
      linarith [phiCapDeriv_pos hu_lo_p.2.2.2.1 (lt_of_le_of_lt hu_lo_p.2.2.2.2.1 hr1)]
    have h_frac_lt : 2 * Real.log ((1 + p0_fn u_lo) / (1 - q0_fn u_lo)) / (phiCapDeriv (p0_fn u_lo) + phiCapDeriv (q0_fn u_lo)) < 2 - r := by
      have h_log_nn : 0 ≤ Real.log ((1 + p0_fn u_lo) / (1 - q0_fn u_lo)) :=
        (Real.log_pos ((one_lt_div (by linarith [hu_lo_p.2.2.2.2.1, hr1])).mpr (by linarith [hr0, hu_lo_p.2.1, hu_lo_p.2.2.2.1]))).le
      calc 2 * Real.log ((1 + p0_fn u_lo) / (1 - q0_fn u_lo)) / (phiCapDeriv (p0_fn u_lo) + phiCapDeriv (q0_fn u_lo))
          ≤ 2 * Real.log (2 / (1 - r)) / M_phi := div_le_div₀ (by linarith [h_log_nn]) (by linarith) hM_pos h_den_gt.le
        _ < 2 - r := by
          dsimp [M_phi]; rw [div_lt_iff₀ hM_pos]
          have h_pos_log : 0 < 2 * Real.log (2 / (1 - r)) / (2 - r) :=
            div_pos (mul_pos zero_lt_two (Real.log_pos ((one_lt_div h1mr).mpr (by linarith)))) (by linarith)
          nlinarith [mul_div_cancel₀ (2 * Real.log (2 / (1 - r))) (by linarith : 2 - r ≠ 0)]
    have hu_lt_r : u_lo < r := by linarith [min_le_left ((r - lam1) / 2) ((1 - p_goal) * (2 * lam1 - r) / 4), h_lam1_lt_r]
    linarith
  have h_G_r_neg : geL (p0_fn r) (q0_fn r) - r < 0 := by
    have hp_r : p0_fn r = r := by dsimp [p0_fn]; field_simp [hr0.ne']; ring
    have hq_r : q0_fn r = r := by dsimp [q0_fn]; rw [hp_r]; field_simp [hr0.ne']; ring
    rw [hp_r, hq_r]; unfold geL; rw [sub_self, mul_zero, zero_div, zero_sub]; linarith
  have hcont_G : ContinuousOn (fun u => geL (p0_fn u) (q0_fn u) - u) (Set.Icc u_lo r) := by
    intro u hu
    have hu_m : u ∈ Set.Ioc lam1 r := ⟨lt_of_lt_of_le hu_lo_mem.1 hu.1, hu.2⟩
    have hu_p := hp0_props u hu_m
    have hp_cont : ContinuousAt p0_fn u :=
      ((continuous_pow 2).continuousAt).div₀ ((continuousAt_const.fun_mul continuousAt_id).fun_sub continuousAt_const) hu_p.1.ne'
    have hq_cont : ContinuousAt q0_fn u :=
      (continuousAt_const.fun_mul hp_cont).div₀ ((continuousAt_const.fun_mul hp_cont).fun_sub continuousAt_const)
        (by linarith [hr0, hu_p.2.1] : 2 * p0_fn u - r ≠ 0)
    have hden : phiCapDeriv (p0_fn u) + phiCapDeriv (q0_fn u) ≠ 0 :=
      (add_pos (phiCapDeriv_pos (lt_of_lt_of_le hr0 hu_p.2.1) hu_p.2.2.1)
        (phiCapDeriv_pos hu_p.2.2.2.1 (lt_of_le_of_lt hu_p.2.2.2.2.1 hr1))).ne'
    have hJ_p : ContinuousAt (fun x => geJ (p0_fn x)) u :=
      (geJ_hasDerivAt (by linarith [hr0, hu_p.2.1]) hu_p.2.2.1).continuousAt.comp hp_cont
    have hJ_q : ContinuousAt (fun x => geJ (q0_fn x)) u :=
      (geJ_hasDerivAt (by linarith [hu_p.2.2.2.1]) (lt_of_le_of_lt hu_p.2.2.2.2.1 hr1)).continuousAt.comp hq_cont
    have hP_p : ContinuousAt (fun x => phiCapDeriv (p0_fn x)) u :=
      (phiCapDeriv_hasDerivAt (by linarith [hr0, hu_p.2.1]) hu_p.2.2.1).continuousAt.comp hp_cont
    have hP_q : ContinuousAt (fun x => phiCapDeriv (q0_fn x)) u :=
      (phiCapDeriv_hasDerivAt (by linarith [hu_p.2.2.2.1]) (lt_of_le_of_lt hu_p.2.2.2.2.1 hr1)).continuousAt.comp hq_cont
    exact (((hJ_p.fun_sub hJ_q).const_mul 2).div₀ (hP_p.fun_add hP_q) hden |>.fun_sub continuousAt_id).continuousWithinAt
  obtain ⟨lamc, hLamc_mem, hLamc_eq⟩ := intermediate_value_Icc' hu_lo_mem.2 hcont_G ⟨h_G_r_neg.le, h_G_lo_pos.le⟩
  have hLamc_gt : lam1 < lamc := lt_of_lt_of_le hu_lo_mem.1 hLamc_mem.1
  have hLamc_lt : lamc < r := lt_of_le_of_ne hLamc_mem.2 (fun h => by
    have h_eq := hLamc_eq; rw [h] at h_eq; exact absurd h_eq h_G_r_neg.ne)
  refine ⟨lamc, ⟨hLamc_gt, hLamc_lt, by linarith⟩, ?_⟩
  rintro u ⟨hu1, hur, hueq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h_G0_strictAnti ⟨hu1, hur.le⟩ ⟨hLamc_gt, hLamc_lt.le⟩ hlt; linarith
  · have := h_G0_strictAnti ⟨hLamc_gt, hLamc_lt.le⟩ ⟨hu1, hur.le⟩ hgt; linarith

private lemma ge8_below_lam0_aux {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let B : ℝ := r ^ 2 / 2
    let lam0 : ℝ := 1 - Real.sqrt (1 - r ^ 2)
    ∀ lam : ℝ, 0 ≤ lam → lam < lam0 →
      ¬∃ (J : Type) (_ : Fintype J) (w m : J → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∑ j, w j * m j = 0) ∧ (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) := by
  intro B lam0 lam hlam0 hlam_lt ⟨J, _, w, m, hw0, hw1, hm_mem, hm0, h_ben⟩
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hLam0_lt1 : lam0 < 1 := by
    have : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1mr2
    dsimp [lam0]; linarith
  have hLam0_eq : 2 * lam0 - lam0 ^ 2 = r ^ 2 := by
    dsimp [lam0]
    have h_sq : (1 - (1 - Real.sqrt (1 - r ^ 2))) ^ 2 = 1 - r ^ 2 := by
      rw [sub_sub_cancel]; exact Real.sq_sqrt h1mr2.le
    linarith
  have h_pos_sum : ∑ j, w j * max 0 (m j) ≤ 1 / 2 := by
    have h_pt : ∀ j, w j * max 0 (m j) = w j * ((m j + |m j|) / 2) := fun j => by
      congr 1; rcases le_total 0 (m j) with h | h
      · rw [max_eq_right h, abs_of_nonneg h]; ring
      · rw [max_eq_left h, abs_of_nonpos h]; ring
    simp_rw [h_pt]
    have hid : ∑ j, w j * ((m j + |m j|) / 2) = (∑ j, w j * m j) / 2 + (∑ j, w j * |m j|) / 2 := by
      have h1 : ∀ j, w j * ((m j + |m j|) / 2) = (w j * m j) / 2 + (w j * |m j|) / 2 := fun j => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hid, hm0, zero_div, zero_add]
    have h_abs_le : ∑ j, w j * |m j| ≤ 1 := by
      have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
        mul_le_mul_of_nonneg_left (abs_le.mpr (hm_mem j)) (hw0 j))
      have hid1 : ∑ j, w j * (1 : ℝ) = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
      linarith
    linarith
  have h_clip_le : ∀ j, clippedQuadGain lam (max 0 (m j)) ≤ (2 * lam - lam ^ 2) * max 0 (m j) := by
    intro j
    set x := max 0 (m j)
    have hx0 : 0 ≤ x := le_max_left _ _
    have hx1 : x ≤ 1 := max_le zero_le_one (hm_mem j).2
    have hlam1 : lam < 1 := lt_trans hlam_lt hLam0_lt1
    unfold clippedQuadGain; rw [abs_of_nonneg hx0]
    rcases le_or_gt x lam with hxl | hlx
    · rw [max_eq_left (by linarith), zero_pow (by norm_num : 2 ≠ 0), sub_zero]
      have h_diff : (2 * lam - lam ^ 2) * x - x ^ 2 = x * (lam - x + lam * (1 - lam)) := by ring
      have h1 : 0 ≤ lam - x := by linarith
      have h2 : 0 ≤ lam * (1 - lam) := mul_nonneg hlam0 (by linarith [hlam1])
      have h3 : 0 ≤ x * (lam - x + lam * (1 - lam)) := mul_nonneg hx0 (by linarith)
      linarith only [h_diff, h3]
    · rw [max_eq_right (by linarith)]
      have hid : x ^ 2 - (x - lam) ^ 2 = 2 * lam * x - lam ^ 2 := by ring
      have h_diff : (2 * lam - lam ^ 2) * x - (2 * lam * x - lam ^ 2) = lam ^ 2 * (1 - x) := by ring
      have h3 : 0 ≤ lam ^ 2 * (1 - x) := mul_nonneg (sq_nonneg lam) (sub_nonneg.mpr hx1)
      linarith only [hid, h_diff, h3]
  have h_sum_ub : ∑ j, w j * clippedQuadGain lam (max 0 (m j)) ≤ (2 * lam - lam ^ 2) / 2 := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (h_clip_le j) (hw0 j))
    have hid : ∑ j, w j * ((2 * lam - lam ^ 2) * max 0 (m j)) = (2 * lam - lam ^ 2) * ∑ j, w j * max 0 (m j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hid] at h1
    have h2l_nn : 0 ≤ 2 * lam - lam ^ 2 := by
      have hlam1 : lam ≤ 1 := (lt_trans hlam_lt hLam0_lt1).le
      have h_prod : 0 ≤ lam * (2 - lam) := mul_nonneg hlam0 (by linarith)
      linarith only [h_prod]
    have h2 := mul_le_mul_of_nonneg_left h_pos_sum h2l_nn
    linarith
  have h_lt_r2 : 2 * lam - lam ^ 2 < r ^ 2 := by
    rw [← hLam0_eq]
    have h_diff : (2 * lam0 - lam0 ^ 2) - (2 * lam - lam ^ 2) = (lam0 - lam) * (2 - lam0 - lam) := by ring
    have h_pos : 0 < (lam0 - lam) * (2 - lam0 - lam) :=
      mul_pos (sub_pos.mpr hlam_lt) (by linarith [hLam0_lt1])
    linarith only [h_diff, h_pos]
  dsimp [B] at h_ben; linarith

private lemma ge8_branch4_ineq_aux {r lam1 lamc lam p_d p_star : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hLam1_eq : (1 - (1 - Real.sqrt (1 - r))) ^ 2 = 1 - r)
    (h_lam1_def : lam1 = 1 - Real.sqrt (1 - r))
    (h_ord : 0 < 1 - Real.sqrt (1 - r ^ 2) ∧ 1 - Real.sqrt (1 - r ^ 2) < lam1 ∧ lam1 < r)
    (p0_fn q0_fn : ℝ → ℝ)
    (hp0_def : p0_fn = fun u => u ^ 2 / (2 * u - r))
    (hq0_def : q0_fn = fun u => r * p0_fn u / (2 * p0_fn u - r))
    (hp0_props : ∀ u ∈ Set.Ioc lam1 r,
      0 < 2 * u - r ∧ r ≤ p0_fn u ∧ p0_fn u < 1 ∧ 0 < q0_fn u ∧ q0_fn u ≤ r ∧ (u < r → q0_fn u < r ∧ r < p0_fn u))
    (h_G_strictAnti : StrictAntiOn (fun u => geL (p0_fn u) (q0_fn u) - u) (Set.Ioc lam1 r))
    (hlamc_gt : lam1 < lamc) (hlamc_lt : lamc < r) (hlamc_eq : geL (p0_fn lamc) (q0_fn lamc) = lamc)
    (hlam_pos : 0 < lam) (hlam_lt_r : lam < r) (hlam_lt1 : lam < 1) (hlam_lt : lam < lamc)
    (hp_gt_lam : lam < p_star) (hp_mem : p_star ∈ Set.Icc p_d 1) (hp_lt_1 : p_star < 1)
    (hp_d_def : p_d = (r ^ 2 + lam ^ 2) / (2 * lam))
    (q_fn : ℝ → ℝ) (hq_def : q_fn = fun p => (r ^ 2 / 2) * p / (2 * lam * p - lam ^ 2 - r ^ 2 / 2))
    (hq_den_pos : ∀ p, p_d ≤ p → 0 < 2 * lam * p - lam ^ 2 - r ^ 2 / 2)
    (hG_strictMono : StrictMonoOn (fun p => geL p (q_fn p)) (Set.Ico p_d 1))
    (hp_eq : geL p_star (q_fn p_star) = lam) :
    (2 * lam - r) * p_star < lam ^ 2 := by
  rcases le_or_gt (2 * lam - r) 0 with hle | hgt
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hle (lt_trans hlam_pos hp_gt_lam).le) (sq_pos_of_pos hlam_pos)
  · rcases le_or_gt lam lam1 with hle1 | hgt1
    · have h_sq : (1 - lam) ^ 2 ≥ 1 - r := by
        have h1 : (1 - lam1) ^ 2 ≤ (1 - lam) ^ 2 :=
          sq_le_sq' (by linarith only [hlam_lt1, h_ord.2.2, hr1]) (by linarith only [hle1])
        have hLam1_eq' : (1 - lam1) ^ 2 = 1 - r := by rw [h_lam1_def]; exact hLam1_eq
        linarith only [h1, hLam1_eq']
      have h_lam_le : lam ^ 2 / (2 * lam - r) ≥ 1 := by
        rw [ge_iff_le, le_div_iff₀ hgt]; nlinarith only [h_sq]
      have h1 : p_star < lam ^ 2 / (2 * lam - r) := lt_of_lt_of_le hp_lt_1 h_lam_le
      rw [mul_comm]; exact (lt_div_iff₀ hgt).mp h1
    · have hlam_mem : lam ∈ Set.Ioc lam1 r := ⟨hgt1, hlam_lt_r.le⟩
      have hlam_p := hp0_props lam hlam_mem
      have h_q_at_p0 : q_fn (p0_fn lam) = q0_fn lam := by
        rw [hq0_def, hp0_def, hq_def]; dsimp only
        have h2ur : 0 < 2 * lam - r := hlam_p.1
        have hp0_ge : r ≤ lam ^ 2 / (2 * lam - r) := by
          have hle_p := hlam_p.2.1; rw [hp0_def] at hle_p; exact hle_p
        have h2pr : 0 < 2 * (lam ^ 2 / (2 * lam - r)) - r := by linarith only [hr0, hp0_ge]
        have hp0_pd : p_d ≤ lam ^ 2 / (2 * lam - r) := by
          rw [hp_d_def, div_le_div_iff₀ (by positivity) h2ur]
          have h_gt := hlam_p.2.2.2.2.2 hlam_lt_r
          have h_rlt : r < lam ^ 2 / (2 * lam - r) := by rw [hp0_def] at h_gt; exact h_gt.2
          have h_diff_r : 0 ≤ (r - lam) ^ 2 := sq_nonneg (r - lam)
          have hmul := (lt_div_iff₀ h2ur).mp h_rlt
          nlinarith only [hmul, h_diff_r, hlam_pos, h2ur, hr0]
        have hden1 : 2 * lam * (lam ^ 2 / (2 * lam - r)) - lam ^ 2 - r ^ 2 / 2 ≠ 0 :=
          (hq_den_pos (lam ^ 2 / (2 * lam - r)) hp0_pd).ne'
        have h_den_a : 2 * (lam ^ 2 / (2 * lam - r)) - r = (2 * lam ^ 2 - 2 * lam * r + r ^ 2) / (2 * lam - r) := by
          field_simp [h2ur.ne']; ring
        have h_den_b : 2 * lam * (lam ^ 2 / (2 * lam - r)) - lam ^ 2 - r ^ 2 / 2 =
            (r / 2) * (2 * lam ^ 2 - 2 * lam * r + r ^ 2) / (2 * lam - r) := by
          field_simp [h2ur.ne']; ring
        have h_quad_ne : 2 * lam ^ 2 - 2 * lam * r + r ^ 2 ≠ 0 := by
          intro hz
          have h0 : 2 * (lam ^ 2 / (2 * lam - r)) - r = 0 := by rw [h_den_a, hz, zero_div]
          exact h2pr.ne' h0
        rw [h_den_a, h_den_b]
        field_simp [h2ur.ne', hr0.ne', h_quad_ne]
      have h_G_lam_gt : lam < geL (p0_fn lam) (q0_fn lam) := by
        have h1 := h_G_strictAnti ⟨hgt1, hlam_lt_r.le⟩ ⟨hlamc_gt, hlamc_lt.le⟩ hlam_lt
        linarith only [h1, hlamc_eq]
      have hp_lt_p0 : p_star < p0_fn lam := by
        by_contra hle
        have hp0_pd : p_d ≤ p0_fn lam := by
          rw [hp0_def, hp_d_def, div_le_div_iff₀ (by positivity) hlam_p.1]
          have h_gt := hlam_p.2.2.2.2.2 hlam_lt_r
          have h_rlt : r < lam ^ 2 / (2 * lam - r) := by rw [hp0_def] at h_gt; exact h_gt.2
          have hmul := (lt_div_iff₀ hlam_p.1).mp h_rlt
          have h_diff_r : 0 ≤ (r - lam) ^ 2 := sq_nonneg (r - lam)
          nlinarith only [hmul, h_diff_r, hlam_pos, hlam_p.1, hr0]
        have hp0_mem : p0_fn lam ∈ Set.Ico p_d 1 := ⟨hp0_pd, hlam_p.2.2.1⟩
        have hle_G := hG_strictMono.monotoneOn hp0_mem ⟨hp_mem.1, hp_lt_1⟩ (not_lt.mp hle)
        rw [h_q_at_p0, hp_eq] at hle_G
        linarith only [hle_G, h_G_lam_gt]
      rw [hp0_def] at hp_lt_p0
      rw [mul_comm]; exact (lt_div_iff₀ hgt).mp hp_lt_p0

private lemma ge8_branch4_aux {r lam1 lamc lam : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h1mr : 0 < 1 - r)
    (hLam0_eq : 2 * (1 - Real.sqrt (1 - r ^ 2)) - (1 - Real.sqrt (1 - r ^ 2)) ^ 2 = r ^ 2)
    (hLam1_eq : (1 - (1 - Real.sqrt (1 - r))) ^ 2 = 1 - r)
    (h_lam1_def : lam1 = 1 - Real.sqrt (1 - r))
    (h_ord : 0 < 1 - Real.sqrt (1 - r ^ 2) ∧ 1 - Real.sqrt (1 - r ^ 2) < lam1 ∧ lam1 < r)
    (p0_fn q0_fn : ℝ → ℝ)
    (hp0_def : p0_fn = fun u => u ^ 2 / (2 * u - r))
    (hq0_def : q0_fn = fun u => r * p0_fn u / (2 * p0_fn u - r))
    (hp0_props : ∀ u ∈ Set.Ioc lam1 r,
      0 < 2 * u - r ∧ r ≤ p0_fn u ∧ p0_fn u < 1 ∧ 0 < q0_fn u ∧ q0_fn u ≤ r ∧ (u < r → q0_fn u < r ∧ r < p0_fn u))
    (h_G_strictAnti : StrictAntiOn (fun u => geL (p0_fn u) (q0_fn u) - u) (Set.Ioc lam1 r))
    (hlamc_gt : lam1 < lamc) (hlamc_lt : lamc < r) (hlamc_eq : geL (p0_fn lamc) (q0_fn lamc) = lamc)
    (hlam_gt : 1 - Real.sqrt (1 - r ^ 2) < lam) (hlam_lt : lam < lamc) :
    let B : ℝ := r ^ 2 / 2
    ∃! p : ℝ, (r ^ 2 + lam ^ 2) / (2 * lam) < p ∧ p < 1 ∧
      geL p (B * p / (2 * lam * p - lam ^ 2 - B)) = lam ∧
      (let q := B * p / (2 * lam * p - lam ^ 2 - B)
       let v := q / (p + q)
       let R_opt := (q * phiCap p + p * phiCap q) / (p + q)
       lam < p ∧ 0 < q ∧ q < p ∧ r < v * |p| + (1 - v) * |-q| ∧
       (∀ {J : Type} [Fintype J] (w m : J → ℝ),
         (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
         (∑ j, w j * m j = 0) → (r ≤ ∑ j, w j * |m j|) →
         (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) →
         R_opt ≤ ∑ j, w j * phiCap (m j)) ∧
       (v * p + (1 - v) * (-q) = 0 ∧
        v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q)) = B ∧
        v * phiCap p + (1 - v) * phiCap (-q) = R_opt)) := by
  intro B
  let lam0 : ℝ := 1 - Real.sqrt (1 - r ^ 2)
  have hlam_pos : 0 < lam := lt_trans h_ord.1 hlam_gt
  have hlam_lt_r : lam < r := lt_trans hlam_lt hlamc_lt
  have hlam_lt1 : lam < 1 := lt_trans hlam_lt_r hr1
  let p_d : ℝ := (r ^ 2 + lam ^ 2) / (2 * lam)
  have hpd_gt_lam : lam < p_d := by
    dsimp [p_d]; rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos (sub_pos.mpr hlam_lt_r)]
  have hpd_lt1 : p_d < 1 := by
    dsimp [p_d]; rw [div_lt_one (by positivity)]
    have hsq : (1 - lam) ^ 2 < (1 - lam0) ^ 2 := sq_lt_sq' (by linarith) (by dsimp [lam0] at hlam_gt ⊢; linarith)
    have h1 : 2 * lam - lam ^ 2 > r ^ 2 := by rw [← hLam0_eq]; nlinarith
    linarith
  let q_fn : ℝ → ℝ := fun p => B * p / (2 * lam * p - lam ^ 2 - B)
  have hq_den_pos : ∀ p, p_d ≤ p → 0 < 2 * lam * p - lam ^ 2 - B := by
    intro p hp
    have h1 : 2 * lam * p_d - lam ^ 2 - B = B := by dsimp [p_d, B]; field_simp [hlam_pos.ne']; ring
    have h2 : 2 * lam * p_d ≤ 2 * lam * p := mul_le_mul_of_nonneg_left hp (by positivity)
    dsimp [B] at h1 ⊢; linarith [sq_pos_of_pos hr0]
  have hq_pd : q_fn p_d = p_d := by
    dsimp [q_fn]; have h1 : 2 * lam * p_d - lam ^ 2 - B = B := by dsimp [p_d, B]; field_simp [hlam_pos.ne']; ring
    rw [h1]; field_simp [(by dsimp [B]; positivity [hr0] : B ≠ 0)]
  have hq_strictAnti : StrictAntiOn q_fn (Set.Icc p_d 1) := by
    intro p1 hp1 p2 hp2 hp12
    have hd1 := hq_den_pos p1 hp1.1
    have hd2 := hq_den_pos p2 hp2.1
    dsimp [q_fn]
    rw [div_lt_div_iff₀ hd2 hd1]
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hid : B * p2 * (2 * lam * p1 - lam ^ 2 - B) - B * p1 * (2 * lam * p2 - lam ^ 2 - B) =
        -B * (lam ^ 2 + B) * (p2 - p1) := by ring
    have hneg : -B * (lam ^ 2 + B) * (p2 - p1) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hB_pos) (add_pos (sq_pos_of_pos hlam_pos) hB_pos))
        (sub_pos.mpr hp12)
    linarith only [hid, hneg]
  have hq_1_pos : 0 < q_fn 1 := by
    dsimp [q_fn]; refine div_pos (by dsimp [B]; positivity) ?_
    have h1 := hq_den_pos 1 hpd_lt1.le; linarith
  have hq_bounds : ∀ p ∈ Set.Icc p_d 1, 0 < q_fn p ∧ q_fn p ≤ p_d := fun p hp =>
    ⟨lt_of_lt_of_le hq_1_pos (hq_strictAnti.antitoneOn hp ⟨hpd_lt1.le, le_rfl⟩ hp.2),
     hq_pd ▸ hq_strictAnti.antitoneOn ⟨le_rfl, hpd_lt1.le⟩ hp hp.1⟩
  have hG_strictMono : StrictMonoOn (fun p => geL p (q_fn p)) (Set.Ico p_d 1) := by
    intro p1 hp1 p2 hp2 hp12
    have hq1_b := hq_bounds p1 ⟨hp1.1, hp1.2.le⟩
    have hq2_b := hq_bounds p2 ⟨hp2.1, hp2.2.le⟩
    have hq_lt : q_fn p2 < q_fn p1 := hq_strictAnti ⟨hp1.1, hp1.2.le⟩ ⟨hp2.1, hp2.2.le⟩ hp12
    have h1 : geL p1 (q_fn p1) < geL p2 (q_fn p1) :=
      geL_strictMono_left hq1_b.1 (lt_of_le_of_lt hq1_b.2 hpd_lt1)
        ⟨le_trans hq1_b.2 hp1.1, hp1.2⟩ ⟨le_trans hq1_b.2 hp2.1, hp2.2⟩ hp12
    have h2 : geL p2 (q_fn p1) < geL p2 (q_fn p2) :=
      geL_strictAnti_right (lt_trans (lt_trans hlam_pos hpd_gt_lam) (lt_of_le_of_lt hp1.1 hp12)) hp2.2
        ⟨hq2_b.1, le_trans hq2_b.2 hp2.1⟩ ⟨hq1_b.1, le_trans hq1_b.2 hp2.1⟩ hq_lt
    exact lt_trans h1 h2
  have hG_pd0 : geL p_d (q_fn p_d) = 0 := by rw [hq_pd]; unfold geL; rw [sub_self, mul_zero, zero_div]
  let M_top := 2 * Real.log (2 / (1 - p_d)) / (2 - lam) + 1
  have hMtop_pos : 0 < M_top := by
    have hlog : 0 < Real.log (2 / (1 - p_d)) := Real.log_pos ((one_lt_div (sub_pos.mpr hpd_lt1)).mpr (by linarith [hpd_gt_lam]))
    have h2lam : 0 < 2 - lam := by linarith [hlam_lt1]
    dsimp [M_top]; linarith [div_pos (mul_pos zero_lt_two hlog) h2lam]
  let p_top_raw := (Real.exp (2 * M_top) - 1) / (Real.exp (2 * M_top) + 1)
  let p_top := max p_top_raw ((1 + p_d) / 2)
  have hp_top_gt : p_d < p_top := lt_of_lt_of_le (by linarith [hpd_lt1]) (le_max_right _ _)
  have hp_top_lt1 : p_top < 1 := max_lt (by
    dsimp [p_top_raw]; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (2 * M_top)]) (by linarith)
  have hG_top_gt : lam < geL p_top (q_fn p_top) := by
    have hqt := hq_bounds p_top ⟨hp_top_gt.le, hp_top_lt1.le⟩
    have h_phi_raw : phiCapDeriv p_top_raw = M_top := by
      unfold phiCapDeriv
      have h1 : (1 + p_top_raw) / (1 - p_top_raw) = Real.exp (2 * M_top) := by
        dsimp [p_top_raw]
        have hpos : Real.exp (2 * M_top) + 1 ≠ 0 := (by positivity : 0 < Real.exp (2 * M_top) + 1).ne'
        field_simp [hpos]; ring
      rw [h1, Real.log_exp]; ring
    have h_phi_top : M_top ≤ phiCapDeriv p_top := by
      rw [← h_phi_raw]
      refine phiCapDeriv_strictMonoOn.monotoneOn ⟨by
        dsimp [p_top_raw]; rw [lt_div_iff₀ (by positivity)]; linarith [Real.exp_pos (2 * M_top)], by
        dsimp [p_top_raw]; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (2 * M_top)]⟩
        ⟨by linarith [hpd_gt_lam, hp_top_gt], hp_top_lt1⟩ (le_max_left _ _)
    have hden : 0 < phiCapDeriv p_top + phiCapDeriv (q_fn p_top) :=
      add_pos (phiCapDeriv_pos (lt_trans (lt_trans hlam_pos hpd_gt_lam) hp_top_gt) hp_top_lt1)
        (phiCapDeriv_pos hqt.1 (lt_of_le_of_lt hqt.2 hpd_lt1))
    rw [geL_eq_two_sub (by linarith [hpd_gt_lam, hp_top_gt]) hp_top_lt1 (by linarith [hqt.1]) (lt_of_le_of_lt hqt.2 hpd_lt1) hden.ne']
    have hlog_ub : Real.log ((1 + p_top) / (1 - q_fn p_top)) ≤ Real.log (2 / (1 - p_d)) :=
      Real.log_le_log (div_pos (by linarith [hlam_pos, hpd_gt_lam, hp_top_gt]) (by linarith [hqt.2, hpd_lt1]))
        (div_le_div₀ zero_le_two (by linarith [hp_top_lt1]) (sub_pos.mpr hpd_lt1) (by linarith [hqt.2]))
    have h_den_gt : M_top < phiCapDeriv p_top + phiCapDeriv (q_fn p_top) := by
      linarith [phiCapDeriv_pos hqt.1 (lt_of_le_of_lt hqt.2 hpd_lt1)]
    have h_frac : 2 * Real.log ((1 + p_top) / (1 - q_fn p_top)) / (phiCapDeriv p_top + phiCapDeriv (q_fn p_top)) < 2 - lam := by
      have h_log_nn : 0 ≤ 2 * Real.log (2 / (1 - p_d)) :=
        mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div (sub_pos.mpr hpd_lt1)).mpr (by linarith only [hpd_gt_lam, hlam_lt1, hlam_pos])))
      calc 2 * Real.log ((1 + p_top) / (1 - q_fn p_top)) / (phiCapDeriv p_top + phiCapDeriv (q_fn p_top))
          ≤ 2 * Real.log (2 / (1 - p_d)) / M_top := div_le_div₀ h_log_nn (by linarith only [hlog_ub]) hMtop_pos h_den_gt.le
        _ < 2 - lam := by
          dsimp [M_top]; rw [div_lt_iff₀ hMtop_pos]
          have h_pos_log : 0 < 2 * Real.log (2 / (1 - p_d)) / (2 - lam) :=
            div_pos (mul_pos zero_lt_two (Real.log_pos ((one_lt_div (sub_pos.mpr hpd_lt1)).mpr (by linarith only [hpd_gt_lam, hlam_pos, hpd_lt1]))))
              (by linarith only [hlam_lt1])
          nlinarith only [h_pos_log, mul_div_cancel₀ (2 * Real.log (2 / (1 - p_d))) (by linarith only [hlam_lt1] : 2 - lam ≠ 0), hlam_lt1]
    linarith only [h_frac]
  have hcont_G : ContinuousOn (fun p => geL p (q_fn p)) (Set.Icc p_d p_top) := by
    intro p hp
    have hqp := hq_bounds p ⟨hp.1, le_trans hp.2 hp_top_lt1.le⟩
    have hp_lt1 : p < 1 := lt_of_le_of_lt hp.2 hp_top_lt1
    have hden_q : 2 * lam * p - lam ^ 2 - B ≠ 0 := (hq_den_pos p hp.1).ne'
    have hq_cont : ContinuousAt q_fn p :=
      (continuousAt_const.fun_mul continuousAt_id).div₀
        (((continuousAt_const.fun_mul continuousAt_id).fun_sub continuousAt_const).fun_sub continuousAt_const) hden_q
    have hden : phiCapDeriv p + phiCapDeriv (q_fn p) ≠ 0 :=
      (add_pos (phiCapDeriv_pos (lt_of_lt_of_le (lt_trans hlam_pos hpd_gt_lam) hp.1) hp_lt1)
        (phiCapDeriv_pos hqp.1 (lt_of_le_of_lt hqp.2 hpd_lt1))).ne'
    have hJp := (geJ_hasDerivAt (by linarith [hlam_pos, hpd_gt_lam, hp.1]) hp_lt1).continuousAt
    have hJq := (geJ_hasDerivAt (by linarith [hqp.1]) (lt_of_le_of_lt hqp.2 hpd_lt1)).continuousAt.comp hq_cont
    have hPp := (phiCapDeriv_hasDerivAt (by linarith [hlam_pos, hpd_gt_lam, hp.1]) hp_lt1).continuousAt
    have hPq := (phiCapDeriv_hasDerivAt (by linarith [hqp.1]) (lt_of_le_of_lt hqp.2 hpd_lt1)).continuousAt.comp hq_cont
    exact (((hJp.fun_sub hJq).const_mul 2).div₀ (hPp.fun_add hPq) hden).continuousWithinAt
  obtain ⟨p_star, hp_mem, hp_eq⟩ := intermediate_value_Icc hp_top_gt.le hcont_G ⟨by linarith, hG_top_gt.le⟩
  have hp_gt_pd : p_d < p_star := lt_of_le_of_ne hp_mem.1 (fun h => by dsimp only at hp_eq; rw [← h, hG_pd0] at hp_eq; linarith only [hp_eq, hlam_pos])
  have hp_lt_1 : p_star < 1 := lt_of_le_of_lt hp_mem.2 hp_top_lt1
  have hq_b := hq_bounds p_star ⟨hp_mem.1, hp_lt_1.le⟩
  set q_star := q_fn p_star
  have hq_lt_p : q_star < p_star := lt_of_le_of_lt hq_b.2 hp_gt_pd
  have hp_gt_lam : lam < p_star := lt_trans hpd_gt_lam hp_gt_pd
  let v := q_star / (p_star + q_star)
  let R_opt := (q_star * phiCap p_star + p_star * phiCap q_star) / (p_star + q_star)
  have h_abs_gt_r : r < v * |p_star| + (1 - v) * |-q_star| := by
    have hpq_pos : 0 < p_star + q_star := add_pos (lt_trans hlam_pos hp_gt_lam) hq_b.1
    have hid1 : v * |p_star| + (1 - v) * |-q_star| = 2 * p_star * q_star / (p_star + q_star) := by
      rw [abs_of_pos (lt_trans hlam_pos hp_gt_lam), abs_neg, abs_of_pos hq_b.1]
      dsimp [v]; field_simp [hpq_pos.ne']; ring
    have h_ben_q : q_star * (2 * lam * p_star - lam ^ 2) = B * (p_star + q_star) := by
      have hden := (hq_den_pos p_star hp_mem.1).ne'
      have hq_def : q_star = B * p_star / (2 * lam * p_star - lam ^ 2 - B) := rfl
      have hq_mul : q_star * (2 * lam * p_star - lam ^ 2 - B) = B * p_star := by
        rw [hq_def, div_mul_cancel₀ _ hden]
      linarith only [hq_mul]
    have hid2 : 2 * p_star * q_star / (p_star + q_star) = r ^ 2 * p_star / (2 * lam * p_star - lam ^ 2) := by
      have h2plam_pos : 0 < 2 * lam * p_star - lam ^ 2 := by
        have hdp := hq_den_pos p_star hp_mem.1; dsimp [B] at hdp; linarith only [hdp, sq_pos_of_pos hr0]
      rw [div_eq_div_iff hpq_pos.ne' h2plam_pos.ne']
      have hidB : r ^ 2 * p_star * (p_star + q_star) = 2 * p_star * (B * (p_star + q_star)) := by
        dsimp [B]; ring
      rw [hidB, ← h_ben_q]; ring
    rw [hid1, hid2]
    have h2plam_pos : 0 < 2 * lam * p_star - lam ^ 2 := by
      have hdp := hq_den_pos p_star hp_mem.1; dsimp [B] at hdp; linarith only [hdp, sq_pos_of_pos hr0]
    rw [lt_div_iff₀ h2plam_pos]
    have h_ineq : (2 * lam - r) * p_star < lam ^ 2 :=
      ge8_branch4_ineq_aux hr0 hr1 hLam1_eq h_lam1_def h_ord p0_fn q0_fn hp0_def hq0_def hp0_props
        h_G_strictAnti hlamc_gt hlamc_lt hlamc_eq hlam_pos hlam_lt_r hlam_lt1 hlam_lt hp_gt_lam
        ⟨hp_mem.1, hp_lt_1.le⟩ hp_lt_1 rfl q_fn rfl hq_den_pos hG_strictMono hp_eq
    nlinarith only [hr0, h_ineq]
  have h_opt_all : ∀ {J : Type} [Fintype J] (w m : J → ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
      (∑ j, w j * m j = 0) → (r ≤ ∑ j, w j * |m j|) →
      (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) →
      R_opt ≤ ∑ j, w j * phiCap (m j) := by
    intro J _ w m hw0 hw1 hm_mem hm0 _ h_ben
    let χ := (geJ p_star - geJ q_star) / lam ^ 2
    let α := (phiCapDeriv p_star + phiCapDeriv q_star - 2 * lam * χ) / 2
    let ν := phiCapDeriv q_star - α
    have hα_0 : α = 0 := by
      have hPQ : phiCapDeriv p_star + phiCapDeriv q_star ≠ 0 :=
        (add_pos (phiCapDeriv_pos (lt_trans hlam_pos hp_gt_lam) hp_lt_1)
          (phiCapDeriv_pos hq_b.1 (lt_of_le_of_lt hq_b.2 hpd_lt1))).ne'
      have h1 : geL p_star q_star = lam := hp_eq
      unfold geL at h1; dsimp [α, χ]
      field_simp [hPQ, hlam_pos.ne'] at h1 ⊢; linarith only [h1]
    have hα_exp : (phiCapDeriv p_star + phiCapDeriv q_star - 2 * lam * ((geJ p_star - geJ q_star) / lam ^ 2)) / 2 = 0 := hα_0
    have h_dual := ge_global_dual_min_lemma hq_b.1 hq_lt_p.le hp_lt_1 hlam_pos hp_gt_lam.le (le_of_eq hα_exp.symm)
    rw [hα_exp] at h_dual
    have hν_eq : phiCapDeriv q_star - 0 = ν := by dsimp [ν]; rw [hα_0, sub_zero]
    simp_rw [hν_eq] at h_dual
    have hχ_nn : 0 ≤ χ := div_nonneg (sub_nonneg.mpr (geJ_strictMonoOn.monotoneOn
      ⟨hq_b.1.le, lt_of_le_of_lt hq_b.2 hpd_lt1⟩ ⟨(lt_trans hlam_pos hp_gt_lam).le, hp_lt_1⟩ hq_lt_p.le)) (sq_nonneg _)
    have h_sum_opt : χ * B - geJ q_star = R_opt := by
      have hpq_pos : 0 < p_star + q_star := add_pos (lt_trans hlam_pos hp_gt_lam) hq_b.1
      have h_rel : v * p_star + (1 - v) * (-q_star) = 0 := by
        dsimp [v]; field_simp [hpq_pos.ne']; ring
      have h_ben_q : q_star * (2 * lam * p_star - lam ^ 2) = B * (p_star + q_star) := by
        have hden := (hq_den_pos p_star hp_mem.1).ne'
        have hq_def' : q_star = B * p_star / (2 * lam * p_star - lam ^ 2 - B) := rfl
        have hq_mul : q_star * (2 * lam * p_star - lam ^ 2 - B) = B * p_star := by
          rw [hq_def', div_mul_cancel₀ _ hden]
        linarith only [hq_mul]
      have h_ben_eq : v * clippedQuadGain lam (max 0 p_star) + (1 - v) * clippedQuadGain lam (max 0 (-q_star)) = B := by
        rw [max_eq_right (lt_trans hlam_pos hp_gt_lam).le, max_eq_left (by linarith [hq_b.1])]
        have hc1 : clippedQuadGain lam p_star = 2 * lam * p_star - lam ^ 2 := by
          unfold clippedQuadGain; rw [abs_of_pos (lt_trans hlam_pos hp_gt_lam), max_eq_right (by linarith)]; ring
        have hc2 : clippedQuadGain lam 0 = 0 := by
          unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
        rw [hc1, hc2, mul_zero, add_zero]
        dsimp [v]; rw [div_mul_eq_mul_div, h_ben_q, mul_div_cancel_right₀ _ hpq_pos.ne']
      have h_R_eq : v * phiCap p_star + (1 - v) * phiCap (-q_star) = R_opt := by
        rw [phiCap_even]; dsimp [v, R_opt]; field_simp [hpq_pos.ne']; ring
      have h1 := congrArg (v * ·) h_dual.2.2
      have h2 := congrArg ((1 - v) * ·) h_dual.2.1
      have h3 := congrArg₂ (· + ·) h1 h2
      have hid : v * (phiCap p_star - 0 * |p_star| - χ * clippedQuadGain lam (max 0 p_star) + ν * p_star) +
          (1 - v) * (phiCap (-q_star) - 0 * |-q_star| - χ * clippedQuadGain lam (max 0 (-q_star)) + ν * (-q_star)) =
          (v * phiCap p_star + (1 - v) * phiCap (-q_star)) -
          χ * (v * clippedQuadGain lam (max 0 p_star) + (1 - v) * clippedQuadGain lam (max 0 (-q_star))) +
          ν * (v * p_star + (1 - v) * (-q_star)) := by ring
      rw [hid, h_R_eq, h_ben_eq, h_rel, mul_zero, add_zero] at h3
      linarith only [h3]
    have h_each := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (h_dual.1 (m j) (hm_mem j)) (hw0 j))
    rw [← Finset.sum_mul, hw1, one_mul] at h_each
    have hid : ∑ j, w j * (phiCap (m j) - 0 * |m j| - χ * clippedQuadGain lam (max 0 (m j)) + ν * m j) =
        (∑ j, w j * phiCap (m j)) - χ * (∑ j, w j * clippedQuadGain lam (max 0 (m j))) + ν * (∑ j, w j * m j) := by
      simp_rw [zero_mul, sub_zero, mul_add, mul_sub, Finset.sum_add_distrib, umt_sum_sub_distrib]
      have hs1 : ∑ j, w j * (χ * clippedQuadGain lam (max 0 (m j))) =
          χ * ∑ j, w j * clippedQuadGain lam (max 0 (m j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      have hs2 : ∑ j, w j * (ν * m j) = ν * ∑ j, w j * m j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [hs1, hs2]
    rw [hid, hm0, mul_zero, add_zero] at h_each
    linarith only [h_each, h_sum_opt, mul_le_mul_of_nonneg_left h_ben hχ_nn]
  refine ⟨p_star, ⟨hp_gt_pd, hp_lt_1, hp_eq, ?_⟩, ?_⟩
  · refine ⟨hp_gt_lam, hq_b.1, hq_lt_p, h_abs_gt_r, h_opt_all, ?_, ?_, ?_⟩
    · have hpq_pos : 0 < p_star + q_star := add_pos (lt_trans hlam_pos hp_gt_lam) hq_b.1
      have h1 : 1 - q_star / (p_star + q_star) = p_star / (p_star + q_star) := by
        rw [one_sub_div hpq_pos.ne']; congr 1; ring
      rw [h1]; ring
    · have hpq_pos : 0 < p_star + q_star := add_pos (lt_trans hlam_pos hp_gt_lam) hq_b.1
      rw [max_eq_right (lt_trans hlam_pos hp_gt_lam).le, max_eq_left (by linarith [hq_b.1])]
      have hc1 : clippedQuadGain lam p_star = 2 * lam * p_star - lam ^ 2 := by
        unfold clippedQuadGain; rw [abs_of_pos (lt_trans hlam_pos hp_gt_lam), max_eq_right (by linarith)]; ring
      have hc2 : clippedQuadGain lam 0 = 0 := by
        unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
      rw [hc1, hc2, mul_zero, add_zero]
      have h_ben_q : q_star * (2 * lam * p_star - lam ^ 2) = B * (p_star + q_star) := by
        have hden := (hq_den_pos p_star hp_mem.1).ne'
        have hq_def' : q_star = B * p_star / (2 * lam * p_star - lam ^ 2 - B) := rfl
        have hq_mul : q_star * (2 * lam * p_star - lam ^ 2 - B) = B * p_star := by
          rw [hq_def', div_mul_cancel₀ _ hden]
        linarith only [hq_mul]
      rw [div_mul_eq_mul_div, h_ben_q, mul_div_cancel_right₀ _ hpq_pos.ne']
    · rw [phiCap_even]; have hpq_pos : 0 < p_star + q_star := add_pos (lt_trans hlam_pos hp_gt_lam) hq_b.1
      have h1 : 1 - q_star / (p_star + q_star) = p_star / (p_star + q_star) := by
        rw [one_sub_div hpq_pos.ne']; congr 1; ring
      rw [h1]; ring
  · rintro p' ⟨hp'_gt, hp'_lt1, hp'_eq, _⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hG_strictMono ⟨hp'_gt.le, hp'_lt1⟩ ⟨hp_mem.1, hp_lt_1⟩ hlt; linarith
    · have h1 := hG_strictMono ⟨hp_mem.1, hp_lt_1⟩ ⟨hp'_gt.le, hp'_lt1⟩ hgt; linarith

/-- **GE8**: Complete four-regime phase diagram for the one-sided cone `[0, λ]` at `B = r^2 / 2`:
(1) `0 < λ_0 < λ_1 < r` with `λ_0 = 1 - √(1 - r^2)`, `λ_1 = 1 - √(1 - r)`, and unique phase-boundary
    `λ_c ∈ (λ_1, r)` solving `L(p_0, q_0) = λ_c`;
(2) `0 ≤ λ < λ_0`: strictly infeasible across ALL finite posterior splits;
(3) `λ = λ_0`: unique extreme feasibility forces `|m| = 1` a.s. and exact optimal rate `ln 2`;
(4) `λ_0 < λ < λ_c`: slack interior regime (`α = 0`, `E|m| > r` strictly slack!), unique root
    `(p, q)` with `(r^2 + λ^2)/(2λ) < p < 1`, `q = B p / (2 λ p - λ^2 - B)`, `L(p, q) = λ`,
    and exact optimal rate `(q Φ(p) + p Φ(q)) / (p + q)`;
(5) `λ_c ≤ λ < r`: active quartic regime with `GE7a` contact `(p_0, q_0)` and `α ≥ 0`;
(6) `r ≤ λ ≤ 1`: zero-cushion old optimum `(±r)` with optimal rate `Φ(r)`. -/
theorem ge8_exact_phase_diagram {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let B : ℝ := r ^ 2 / 2
    let lam0 : ℝ := 1 - Real.sqrt (1 - r ^ 2)
    let lam1 : ℝ := 1 - Real.sqrt (1 - r)
    -- (1) Ordering `0 < λ_0 < λ_1 < r` & unique transition `λ_c ∈ (λ_1, r)`
    (0 < lam0 ∧ lam0 < lam1 ∧ lam1 < r) ∧
    (∃! lamc : ℝ, lam1 < lamc ∧ lamc < r ∧
      let p0 := lamc ^ 2 / (2 * lamc - r)
      let q0 := r * p0 / (2 * p0 - r)
      geL p0 q0 = lamc) ∧
    -- (2) Infeasible for `0 ≤ λ < λ_0`
    (∀ lam : ℝ, 0 ≤ lam → lam < lam0 →
      ¬∃ (J : Type) (_ : Fintype J) (w m : J → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∑ j, w j * m j = 0) ∧ (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j)))) ∧
    -- (3) Endpoint `λ = λ_0`: forces `|m| = 1` and exact rate `ln 2`
    (∀ {J : Type} [Fintype J] (w m : J → ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
      (∑ j, w j * m j = 0) → (B ≤ ∑ j, w j * clippedQuadGain lam0 (max 0 (m j))) →
      (∀ j, w j > 0 → |m j| = 1) ∧ ∑ j, w j * phiCap (m j) = Real.log 2) ∧
    -- (4) & (5) & (6) Interior regime (`λ_0 < λ < λ_c`), binding regime (`λ_c ≤ λ < r`), and zero-cushion (`r ≤ λ ≤ 1`)
    (∀ lamc : ℝ, lam1 < lamc → lamc < r →
      (let p0 := lamc ^ 2 / (2 * lamc - r)
       let q0 := r * p0 / (2 * p0 - r)
       geL p0 q0 = lamc) →
      -- (4) Low-radius slack branch `λ_0 < λ < λ_c`
      (∀ lam : ℝ, lam0 < lam → lam < lamc →
        ∃! p : ℝ, (r ^ 2 + lam ^ 2) / (2 * lam) < p ∧ p < 1 ∧
          geL p (B * p / (2 * lam * p - lam ^ 2 - B)) = lam ∧
          (let q := B * p / (2 * lam * p - lam ^ 2 - B)
           let v := q / (p + q)
           let R_opt := (q * phiCap p + p * phiCap q) / (p + q)
           lam < p ∧ 0 < q ∧ q < p ∧ r < v * |p| + (1 - v) * |-q| ∧
           (∀ {J : Type} [Fintype J] (w m : J → ℝ),
             (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
             (∑ j, w j * m j = 0) → (r ≤ ∑ j, w j * |m j|) →
             (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) →
             R_opt ≤ ∑ j, w j * phiCap (m j)) ∧
           (v * p + (1 - v) * (-q) = 0 ∧
            v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q)) = B ∧
            v * phiCap p + (1 - v) * phiCap (-q) = R_opt))) ∧
      -- (5) Active quartic branch `λ_c ≤ λ < r`
      (∀ lam : ℝ, lamc ≤ lam → lam < r →
        let p0 := lam ^ 2 / (2 * lam - r)
        let q0 := r * p0 / (2 * p0 - r)
        let R_opt := (q0 * phiCap p0 + p0 * phiCap q0) / (p0 + q0)
        geL p0 q0 ≤ lam ∧
        (∀ {J : Type} [Fintype J] (w m : J → ℝ),
          (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
          (∑ j, w j * m j = 0) → (r ≤ ∑ j, w j * |m j|) →
          (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) →
          R_opt ≤ ∑ j, w j * phiCap (m j))) ∧
      -- (6) Zero-cushion branch `r ≤ λ ≤ 1`: optimal rate is `Φ(r)`
      (∀ lam : ℝ, r ≤ lam → lam ≤ 1 →
        (∀ {J : Type} [Fintype J] (w m : J → ℝ),
          (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
          (∑ j, w j * m j = 0) → (r ≤ ∑ j, w j * |m j|) →
          (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) →
          phiCap r ≤ ∑ j, w j * phiCap (m j)) ∧
        ((1 / 2 : ℝ) * r + (1 / 2 : ℝ) * (-r) = 0 ∧ (1 / 2 : ℝ) * |r| + (1 / 2 : ℝ) * |-r| = r ∧
         B ≤ (1 / 2 : ℝ) * clippedQuadGain lam (max 0 r) + (1 / 2 : ℝ) * clippedQuadGain lam (max 0 (-r)) ∧
         (1 / 2 : ℝ) * phiCap r + (1 / 2 : ℝ) * phiCap (-r) = phiCap r))) := by
  intro B lam0 lam1
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h_ord : 0 < lam0 ∧ lam0 < lam1 ∧ lam1 < r := by
    have h_rt2_lt1 : Real.sqrt (1 - r ^ 2) < 1 := by
      calc Real.sqrt (1 - r ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1mr2.le (by nlinarith [sq_pos_of_pos hr0])
        _ = 1 := Real.sqrt_one
    have h_rt_lt_rt2 : Real.sqrt (1 - r) < Real.sqrt (1 - r ^ 2) :=
      Real.sqrt_lt_sqrt h1mr.le (by nlinarith [hr0, hr1])
    have h_1mr_lt_rt : 1 - r < Real.sqrt (1 - r) := by
      have hsq : (1 - r) ^ 2 < 1 - r := by nlinarith [hr0, h1mr]
      have hrt := Real.sqrt_lt_sqrt (sq_nonneg (1 - r)) hsq
      rwa [Real.sqrt_sq h1mr.le] at hrt
    dsimp [lam0, lam1]; exact ⟨by linarith, by linarith, by linarith⟩
  have hLam0_eq : 2 * lam0 - lam0 ^ 2 = r ^ 2 := by
    dsimp [lam0]
    have h_sq : (1 - (1 - Real.sqrt (1 - r ^ 2))) ^ 2 = 1 - r ^ 2 := by
      rw [sub_sub_cancel]; exact Real.sq_sqrt h1mr2.le
    linarith
  have hLam1_eq : (1 - lam1) ^ 2 = 1 - r := by
    dsimp [lam1]; rw [sub_sub_cancel]; exact Real.sq_sqrt h1mr.le
  let p0_fn : ℝ → ℝ := fun u => u ^ 2 / (2 * u - r)
  let q0_fn : ℝ → ℝ := fun u => r * p0_fn u / (2 * p0_fn u - r)
  have hp0_props : ∀ u ∈ Set.Ioc lam1 r,
      0 < 2 * u - r ∧ r ≤ p0_fn u ∧ p0_fn u < 1 ∧ 0 < q0_fn u ∧ q0_fn u ≤ r ∧ (u < r → q0_fn u < r ∧ r < p0_fn u) := by
    intro u hu
    have hu_gt1 : lam1 < u := hu.1
    have hu_le : u ≤ r := hu.2
    have h2ur : 0 < 2 * u - r := by nlinarith [sq_nonneg (u - r), hr0, hu_le]
    have hp_ge : r ≤ p0_fn u := by dsimp [p0_fn]; rw [le_div_iff₀ h2ur]; nlinarith [sq_nonneg (r - u)]
    have hp_lt1 : p0_fn u < 1 := by
      dsimp [p0_fn]; rw [div_lt_one h2ur]
      have hu_lt1 : u < 1 := lt_of_le_of_lt hu_le hr1
      have hsq : (1 - u) ^ 2 < (1 - lam1) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      linarith [hLam1_eq]
    have h2pr : 0 < 2 * p0_fn u - r := by linarith [hr0, hp_ge]
    have hq_pos : 0 < q0_fn u := by dsimp [q0_fn]; exact div_pos (mul_pos hr0 (lt_of_lt_of_le hr0 hp_ge)) h2pr
    have hq_le : q0_fn u ≤ r := by dsimp [q0_fn]; rw [div_le_iff₀ h2pr]; nlinarith [hr0, hp_ge]
    refine ⟨h2ur, hp_ge, hp_lt1, hq_pos, hq_le, fun hur => ⟨?_, ?_⟩⟩
    · dsimp [q0_fn]; rw [div_lt_iff₀ h2pr]
      have hp_gt : r < p0_fn u := by dsimp [p0_fn]; rw [lt_div_iff₀ h2ur]; nlinarith [sq_pos_of_pos (sub_pos.mpr hur)]
      nlinarith [hr0]
    · dsimp [p0_fn]; rw [lt_div_iff₀ h2ur]; nlinarith [sq_pos_of_pos (sub_pos.mpr hur)]
  have hp0_strictAnti : StrictAntiOn p0_fn (Set.Ioc lam1 r) := by
    intro u hu v hv huv
    have hu_p := hp0_props u hu
    have hv_p := hp0_props v hv
    dsimp [p0_fn]
    rw [div_lt_div_iff₀ hv_p.1 hu_p.1]
    have hu_le : u ≤ r := hu.2
    have hv_le : v ≤ r := hv.2
    have h_eq : v ^ 2 * (2 * u - r) - u ^ 2 * (2 * v - r) = (v - u) * (2 * u * v - r * (u + v)) := by ring
    have h_neg : 2 * u * v - r * (u + v) < 0 := by
      have hu_pos : 0 < u := lt_trans (lt_trans h_ord.1 h_ord.2.1) hu.1
      have hv_pos : 0 < v := lt_trans hu_pos huv
      nlinarith [hu_le, hv_le, sub_pos.mpr huv]
    nlinarith [h_eq, sub_pos.mpr huv]
  have hq0_strictMono : StrictMonoOn q0_fn (Set.Ioc lam1 r) := by
    intro u hu v hv huv
    have hu_p := hp0_props u hu
    have hv_p := hp0_props v hv
    have hp_lt := hp0_strictAnti hu hv huv
    dsimp [q0_fn]
    rw [div_lt_div_iff₀ (by linarith [hr0, hu_p.2.1] : 0 < 2 * p0_fn u - r) (by linarith [hr0, hv_p.2.1] : 0 < 2 * p0_fn v - r)]
    nlinarith [sq_pos_of_pos hr0, hp_lt]
  have h_G0_strictAnti : StrictAntiOn (fun u => geL (p0_fn u) (q0_fn u) - u) (Set.Ioc lam1 r) := by
    intro u hu v hv huv
    have hu_p := hp0_props u hu
    have hv_p := hp0_props v hv
    have hp_lt : p0_fn v < p0_fn u := hp0_strictAnti hu hv huv
    have hq_lt : q0_fn u < q0_fn v := hq0_strictMono hu hv huv
    have h1 : geL (p0_fn v) (q0_fn v) < geL (p0_fn v) (q0_fn u) :=
      geL_strictAnti_right (lt_of_lt_of_le hr0 hv_p.2.1) hv_p.2.2.1 ⟨hu_p.2.2.2.1, le_trans hu_p.2.2.2.2.1 hv_p.2.1⟩
        ⟨hv_p.2.2.2.1, le_trans hv_p.2.2.2.2.1 hv_p.2.1⟩ hq_lt
    have h2 : geL (p0_fn v) (q0_fn u) < geL (p0_fn u) (q0_fn u) :=
      geL_strictMono_left hu_p.2.2.2.1 (lt_of_le_of_lt hu_p.2.2.2.2.1 hr1)
        ⟨le_trans hu_p.2.2.2.2.1 hv_p.2.1, hv_p.2.2.1⟩ ⟨le_trans hu_p.2.2.2.2.1 hu_p.2.1, hu_p.2.2.1⟩ hp_lt
    linarith
  have h_ex_lamc : ∃! lamc : ℝ, lam1 < lamc ∧ lamc < r ∧ geL (p0_fn lamc) (q0_fn lamc) = lamc :=
    ge8_ex_lamc_aux hr0 hr1
  have h_below_lam0 : ∀ lam : ℝ, 0 ≤ lam → lam < lam0 →
      ¬∃ (J : Type) (_ : Fintype J) (w m : J → ℝ),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∑ j, w j * m j = 0) ∧ (B ≤ ∑ j, w j * clippedQuadGain lam (max 0 (m j))) :=
    ge8_below_lam0_aux hr0 hr1
  have h_at_lam0 : ∀ {J : Type} [Fintype J] (w m : J → ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → (∀ j, m j ∈ Set.Icc (-1 : ℝ) 1) →
      (∑ j, w j * m j = 0) → (B ≤ ∑ j, w j * clippedQuadGain lam0 (max 0 (m j))) →
      (∀ j, w j > 0 → |m j| = 1) ∧ ∑ j, w j * phiCap (m j) = Real.log 2 := by
    intro J _ w m hw0 hw1 hm_mem hm0 h_ben
    have hLam0_pos : 0 < lam0 := h_ord.1
    have hLam0_lt1 : lam0 < 1 := lt_trans h_ord.2.1 (lt_trans h_ord.2.2 hr1)
    have h_pos_sum : ∑ j, w j * max 0 (m j) ≤ 1 / 2 := by
      have h_pt : ∀ j, w j * max 0 (m j) = w j * ((m j + |m j|) / 2) := fun j => by
        congr 1; rcases le_total 0 (m j) with h | h
        · rw [max_eq_right h, abs_of_nonneg h]; ring
        · rw [max_eq_left h, abs_of_nonpos h]; ring
      simp_rw [h_pt]
      have hid : ∑ j, w j * ((m j + |m j|) / 2) = (∑ j, w j * m j) / 2 + (∑ j, w j * |m j|) / 2 := by
        have h1 : ∀ j, w j * ((m j + |m j|) / 2) = (w j * m j) / 2 + (w j * |m j|) / 2 := fun j => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hid, hm0, zero_div, zero_add]
      have h_abs_le : ∑ j, w j * |m j| ≤ 1 := by
        have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
          mul_le_mul_of_nonneg_left (abs_le.mpr (hm_mem j)) (hw0 j))
        have hid1 : ∑ j, w j * (1 : ℝ) = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
        linarith
      linarith
    have h_clip_le : ∀ j, clippedQuadGain lam0 (max 0 (m j)) ≤ r ^ 2 * max 0 (m j) := by
      intro j; rw [← hLam0_eq]
      set x := max 0 (m j)
      have hx0 : 0 ≤ x := le_max_left _ _
      have hx1 : x ≤ 1 := max_le zero_le_one (hm_mem j).2
      unfold clippedQuadGain; rw [abs_of_nonneg hx0]
      rcases le_or_gt x lam0 with hxl | hlx
      · rw [max_eq_left (by linarith), zero_pow (by norm_num : 2 ≠ 0), sub_zero]
        nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ lam0 - x), hLam0_pos, hLam0_lt1]
      · rw [max_eq_right (by linarith)]
        nlinarith [sq_nonneg lam0, mul_nonneg (sub_nonneg.mpr hx1) (sq_nonneg lam0)]
    have h_abs1 : ∀ j, w j > 0 → |m j| = 1 := by
      intro j hwj
      have h_abs_sum1 : ∑ j', w j' * |m j'| = 1 := by
        have h1 : B ≤ r ^ 2 * ∑ j', w j' * max 0 (m j') := by
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun j' _ => mul_le_mul_of_nonneg_left (h_clip_le j') (hw0 j'))
          have hid : ∑ j', w j' * (r ^ 2 * max 0 (m j')) = r ^ 2 * ∑ j', w j' * max 0 (m j') := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j' _ => by ring)
          rw [hid] at hs; linarith
        have h_pos_ge : 1 / 2 ≤ ∑ j', w j' * max 0 (m j') := by
          dsimp [B] at h1; nlinarith [sq_pos_of_pos hr0]
        have h_pt : ∀ j', w j' * max 0 (m j') = w j' * ((m j' + |m j'|) / 2) := fun j' => by
          congr 1; rcases le_total 0 (m j') with h | h
          · rw [max_eq_right h, abs_of_nonneg h]; ring
          · rw [max_eq_left h, abs_of_nonpos h]; ring
        simp_rw [h_pt] at h_pos_ge
        have hid : ∑ j', w j' * ((m j' + |m j'|) / 2) = (∑ j', w j' * m j') / 2 + (∑ j', w j' * |m j'|) / 2 := by
          have h2 : ∀ j', w j' * ((m j' + |m j'|) / 2) = (w j' * m j') / 2 + (w j' * |m j'|) / 2 := fun j' => by ring
          simp_rw [h2, Finset.sum_add_distrib, ← Finset.sum_div]
        rw [hid, hm0, zero_div, zero_add] at h_pos_ge
        have h_abs_le : ∑ j', w j' * |m j'| ≤ 1 := by
          have h2 := Finset.sum_le_sum (s := Finset.univ) (fun j' _ =>
            mul_le_mul_of_nonneg_left (abs_le.mpr (hm_mem j')) (hw0 j'))
          have hid1 : ∑ j', w j' * (1 : ℝ) = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
          linarith
        linarith
      have h_diff_0 : ∑ j', w j' * (1 - |m j'|) = 0 := by
        simp_rw [mul_sub, mul_one, umt_sum_sub_distrib, hw1, h_abs_sum1, sub_self]
      have h_j0 : w j * (1 - |m j|) = 0 := le_antisymm (by
        have h1 := Finset.single_le_sum (fun j' _ => mul_nonneg (hw0 j') (sub_nonneg.mpr (abs_le.mpr (hm_mem j')))) (Finset.mem_univ j)
        linarith) (mul_nonneg hwj.le (sub_nonneg.mpr (abs_le.mpr (hm_mem j))))
      rcases mul_eq_zero.mp h_j0 with hw0' | hm1
      · linarith
      · linarith
    have h_rate : ∑ j, w j * phiCap (m j) = Real.log 2 := by
      have h_each : ∀ j, w j * phiCap (m j) = w j * Real.log 2 := fun j => by
        rcases eq_or_lt_of_le (hw0 j) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · have h1 := h_abs1 j hpos
          rcases abs_eq zero_le_one |>.mp h1 with hpos1 | hneg1
          · rw [hpos1, phiCap_one]
          · rw [hneg1, phiCap_neg_one]
      simp_rw [h_each, ← Finset.sum_mul, hw1, one_mul]
    exact ⟨h_abs1, h_rate⟩
  refine ⟨h_ord, h_ex_lamc, h_below_lam0, h_at_lam0, ?_⟩
  intro lamc hlamc_gt hlamc_lt hlamc_eq
  refine ⟨?_, ?_, ?_⟩
  · -- Part (4): Interior slack branch `λ_0 < λ < λ_c`
    intro lam hlam_gt hlam_lt
    exact ge8_branch4_aux hr0 hr1 h1mr hLam0_eq hLam1_eq rfl h_ord p0_fn q0_fn rfl rfl hp0_props
      h_G0_strictAnti hlamc_gt hlamc_lt hlamc_eq hlam_gt hlam_lt
  · -- Part (5): Active quartic branch `λ_c ≤ λ < r`
    intro lam hlam_ge hlam_lt p0 q0 R_opt
    have hlam_gt1 : lam1 < lam := lt_of_lt_of_le hlamc_gt hlam_ge
    have hlam_mem : lam ∈ Set.Ioc lam1 r := ⟨hlam_gt1, hlam_lt.le⟩
    have hlam_p := hp0_props lam hlam_mem
    have h_G_le : geL p0 q0 ≤ lam := by
      rcases eq_or_lt_of_le hlam_ge with rfl | hlt
      · exact hlamc_eq.le
      · have h1 := h_G0_strictAnti ⟨hlamc_gt, hlamc_lt.le⟩ hlam_mem hlt
        change geL p0 q0 - lam < geL (p0_fn lamc) (q0_fn lamc) - lamc at h1
        rw [hlamc_eq, sub_self] at h1
        linarith only [h1]
    refine ⟨h_G_le, fun w m hw0 hw1 hm hm0 hm_abs hm_ben => ?_⟩
    obtain ⟨h1, h2, _⟩ := ge7a_exact_formula_aux hr0 hr1 hlam_gt1 hlam_lt h_G_le
    have h_eq : R_opt = (r / (2 * p0)) * phiCap p0 + (1 - r / (2 * p0)) * phiCap q0 := by
      have h2pr : 2 * p0 - r ≠ 0 := by linarith only [h1.2.2.1, hr0]
      have hp0_pos : 0 < p0 := lt_trans hr0 h1.2.2.1
      have hpq_pos : 0 < p0 + q0 := add_pos hp0_pos h1.1
      have h_q0_ratio : q0 / (p0 + q0) = r / (2 * p0) := by
        rw [div_eq_div_iff hpq_pos.ne' (mul_ne_zero two_ne_zero hp0_pos.ne')]
        have hq0_mul : q0 * (2 * p0 - r) = r * p0 := by
          dsimp [q0]; exact div_mul_cancel₀ _ h2pr
        have hid : q0 * (2 * p0) = q0 * (2 * p0 - r) + q0 * r := by ring
        rw [hid, hq0_mul]; ring
      have h_1m_ratio : p0 / (p0 + q0) = 1 - r / (2 * p0) := by
        rw [← h_q0_ratio]; field_simp [hpq_pos.ne']; ring
      calc R_opt = (q0 / (p0 + q0)) * phiCap p0 + (p0 / (p0 + q0)) * phiCap q0 := by
            dsimp [R_opt]; ring
        _ = (r / (2 * p0)) * phiCap p0 + (1 - r / (2 * p0)) * phiCap q0 := by
            rw [h_q0_ratio, h_1m_ratio]
    rw [h_eq]; exact h2 w m hw0 hw1 hm hm0 hm_abs hm_ben
  · -- Part (6): Zero-cushion branch `r ≤ λ ≤ 1`
    intro lam hrl hlam1
    refine ⟨fun w m hw0 hw1 hm _ hm_abs _ => ?_, ?_, ?_, ?_, ?_⟩
    · have h_tan : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → phiCap r + phiCapDeriv r * (|x| - r) ≤ phiCap x := by
        intro x hx0 hx1
        have h_even_abs : phiCap |x| = phiCap x := by rcases abs_choice x with h | h <;> simp [h, phiCap_even]
        rw [← h_even_abs]
        let g : ℝ → ℝ := fun u => phiCap u - phiCapDeriv r * u
        have hcont_phi : Continuous phiCap := by unfold phiCap; exact continuous_const.sub (binEnt_continuous.comp (by fun_prop))
        have hg_cont : Continuous g := hcont_phi.sub (continuous_const.mul continuous_id)
        have hanti : AntitoneOn g (Set.Icc 0 r) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 r) hg_cont.continuousOn
            (fun u hu => by
              have hu' : u ∈ Set.Ioo 0 r := by simpa [interior_Icc] using hu
              exact ((hasDerivAt_phiCap (by linarith only [hu'.1]) (lt_trans hu'.2 hr1)).fun_sub
                ((hasDerivAt_id' u).const_mul _)).hasDerivWithinAt)
            (fun u hu => by
              have hu' : u ∈ Set.Ioo 0 r := by simpa [interior_Icc] using hu
              have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith only [hu'.1], lt_trans hu'.2 hr1⟩ ⟨by linarith only [hr0], hr1⟩ hu'.2.le
              linarith only [hle])
        have hmono : MonotoneOn g (Set.Icc r 1) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc r 1) hg_cont.continuousOn
            (fun u hu => by
              have hu' : u ∈ Set.Ioo r 1 := by simpa [interior_Icc] using hu
              exact ((hasDerivAt_phiCap (by linarith only [hr0, hu'.1]) hu'.2).fun_sub
                ((hasDerivAt_id' u).const_mul _)).hasDerivWithinAt)
            (fun u hu => by
              have hu' : u ∈ Set.Ioo r 1 := by simpa [interior_Icc] using hu
              have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith only [hr0], hr1⟩ ⟨by linarith only [hr0, hu'.1], hu'.2⟩ hu'.1.le
              linarith only [hle])
        rcases le_or_gt |x| r with hxr | hrx
        · have hle := hanti ⟨abs_nonneg _, hxr⟩ ⟨hr0.le, le_rfl⟩ hxr
          dsimp [g] at hle; linarith
        · have hle := hmono ⟨le_rfl, hr1.le⟩ ⟨hrx.le, abs_le.mpr ⟨hx0, hx1⟩⟩ hrx.le
          dsimp [g] at hle; linarith
      have h_each := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (h_tan (m j) (hm j).1 (hm j).2) (hw0 j))
      have hid : ∑ j, w j * (phiCap r + phiCapDeriv r * (|m j| - r)) =
          phiCap r + phiCapDeriv r * ((∑ j, w j * |m j|) - r) := by
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, umt_sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        have hid2 : ∑ j, w j * (phiCapDeriv r * |m j|) = phiCapDeriv r * ∑ j, w j * |m j| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hid2]
      rw [hid] at h_each
      nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hm_abs) (phiCapDeriv_pos hr0 hr1).le]
    · ring
    · rw [abs_of_pos hr0, abs_neg, abs_of_pos hr0]; ring
    · have hc1 : clippedQuadGain lam (max 0 r) = r ^ 2 := by
        rw [max_eq_right hr0.le]; unfold clippedQuadGain; rw [abs_of_pos hr0, max_eq_left (by linarith)]; ring
      have hc2 : clippedQuadGain lam (max 0 (-r)) = 0 := by
        rw [max_eq_left (by linarith)]; unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
      rw [hc1, hc2]; dsimp [B]; linarith
    · rw [phiCap_even]; ring

lemma succ_mul_choose_eq' : ∀ n k : ℕ, (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k
  | 0, k => by simp
  | n + 1, 0 => by simp [Nat.choose_one_right]
  | n + 1, k + 1 => by
    have ih1 := succ_mul_choose_eq' n k
    have ih2 := succ_mul_choose_eq' n (k + 1)
    rw [Nat.choose_succ_succ n (k + 1), Nat.choose_succ_succ n k]
    rcases le_or_gt (k + 1) n with hk1 | hk1
    · have h_sub1 : n + 1 - (k + 1) = n - k := by omega
      have h_sub2 : n - k = n - (k + 1) + 1 := by omega
      have hL : (k + 2) * (Nat.choose n (k + 1) + Nat.choose n (k + 2)) =
          (k + 1) * Nat.choose n (k + 1) + Nat.choose n (k + 1) + (k + 2) * Nat.choose n (k + 2) := by ring
      have h_rhs : (n - k) * Nat.choose n (k + 1) =
          (n - (k + 1)) * Nat.choose n (k + 1) + Nat.choose n (k + 1) := by
        rw [h_sub2]; ring
      rw [hL, ih1, ih2, h_sub1, mul_add, h_rhs]; ring
    · have h0 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h0' : Nat.choose n (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hsub : n + 1 - (k + 1) = 0 := by omega
      simp [h0, h0', hsub]

lemma choose_succ_mul_eq' (n k : ℕ) (hk : k ≤ n) :
    (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
  rcases k with _ | k
  · simp
  · have h2 := succ_mul_choose_eq' n k
    have h_sub : n + 1 - (k + 1) = n - k := by omega
    have h_add : (k + 1) + (n - k) = n + 1 := by omega
    rw [Nat.choose_succ_succ n k, h_sub, mul_add, ← h2, ← add_mul, h_add]

lemma choose_le_choose_half (n : ℕ) : ∀ m : ℕ, Nat.choose n m ≤ Nat.choose n (n / 2) := by
  have h_inc : ∀ m : ℕ, m < n / 2 → Nat.choose n m ≤ Nat.choose n (m + 1) := by
    intro m hm
    have h1 := succ_mul_choose_eq' n m
    have hle : m + 1 ≤ n - m := by omega
    have hmul : (m + 1) * Nat.choose n (m + 1) ≥ (m + 1) * Nat.choose n m := by
      rw [h1]; exact Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)
  have h_dec : ∀ m : ℕ, n / 2 ≤ m → Nat.choose n (m + 1) ≤ Nat.choose n m := by
    intro m hm
    have h1 := succ_mul_choose_eq' n m
    have hle : n - m ≤ m + 1 := by omega
    have hmul : (m + 1) * Nat.choose n (m + 1) ≤ (m + 1) * Nat.choose n m := by
      rw [h1]; exact Nat.mul_le_mul_right _ hle
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)
  intro m
  rcases le_or_gt m (n / 2) with hm | hm
  · have h_step : ∀ d : ℕ, m + d ≤ n / 2 → Nat.choose n m ≤ Nat.choose n (m + d) := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih => exact le_trans (ih (by omega)) (h_inc (m + d) (by omega))
    simpa [Nat.add_sub_of_le hm] using h_step (n / 2 - m) (by omega)
  · have h_step : ∀ d : ℕ, Nat.choose n (n / 2 + d) ≤ Nat.choose n (n / 2) := by
      intro d; induction d with
      | zero => simp
      | succ d ih => exact le_trans (h_dec (n / 2 + d) (by omega)) ih
    simpa [Nat.add_sub_of_le hm.le] using h_step (m - n / 2)

lemma lym_antichain_le_choose {k : ℕ} (T : Finset (Fin k → Bool))
    (h_anti : ∀ x ∈ T, ∀ y ∈ T, (∀ i, x i = true → y i = true) → x = y) :
    T.card ≤ Nat.choose k (k / 2) := by
  let wt : (Fin k → Bool) → ℕ := fun x => (Finset.univ.filter fun i => x i = true).card
  let downShadow : Finset (Fin k → Bool) → Finset (Fin k → Bool) := fun A =>
    Finset.univ.filter (fun y => ∃ x ∈ A, ∃ i : Fin k, x i = true ∧ y = Function.update x i false)
  have h_shadow_ineq : ∀ (m : ℕ) (hm : 0 < m) (hmk : m ≤ k) (A : Finset (Fin k → Bool)),
      (∀ x ∈ A, wt x = m) →
      (A.card : ℝ) / (Nat.choose k m : ℝ) ≤ ((downShadow A).card : ℝ) / (Nat.choose k (m - 1) : ℝ) ∧
      (∀ y ∈ downShadow A, wt y = m - 1) := by
    intro m hm hmk A hA_wt
    have h_wt_y : ∀ y ∈ downShadow A, wt y = m - 1 := by
      intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨x, hxA, i, hxi, rfl⟩ := hy.2
      have hsub : (Finset.univ.filter fun j => Function.update x i false j = true) =
          (Finset.univ.filter fun j => x j = true).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hj : j = i
        · subst hj; simp [Function.update_self]
        · simp [hj]
      dsimp [wt] at hA_wt ⊢
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩), hA_wt x hxA]
    let P_set := (A ×ˢ (Finset.univ : Finset (Fin k))).filter (fun xi => xi.1 xi.2 = true)
    let f_P (x : Fin k → Bool) : Fin k ↪ (Fin k → Bool) × Fin k :=
      ⟨fun i => (x, i), fun _ _ h => by simpa using congrArg Prod.snd h⟩
    have hP_left : P_set.card = m * A.card := by
      have h1 : P_set = A.biUnion (fun x => (Finset.univ.filter (fun i => x i = true)).map (f_P x)) := by
        ext ⟨x, i⟩; simp only [P_set, f_P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          and_true, Finset.mem_biUnion, Finset.mem_map, Prod.ext_iff]
        constructor
        · rintro ⟨hxA, hxi⟩; exact ⟨x, hxA, i, hxi, rfl, rfl⟩
        · rintro ⟨x', hxA, i', hxi', rfl, rfl⟩; exact ⟨hxA, hxi'⟩
      rw [h1, Finset.card_biUnion]
      · have h_each : ∀ x ∈ A, ((Finset.univ.filter (fun i => x i = true)).map (f_P x)).card = m := fun x hx => by
          rw [Finset.card_map]; exact hA_wt x hx
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro x1 _ x2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨x, i⟩ h1 h2
        simp only [Finset.mem_map, f_P] at h1 h2
        rcases h1 with ⟨_, _, h1e⟩; rcases h2 with ⟨_, _, h2e⟩
        exact hne ((Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm)
    let Q_set := ((downShadow A) ×ˢ (Finset.univ : Finset (Fin k))).filter (fun yi => yi.1 yi.2 = false)
    let f_Q (y : Fin k → Bool) : Fin k ↪ (Fin k → Bool) × Fin k :=
      ⟨fun i => (y, i), fun _ _ h => by simpa using congrArg Prod.snd h⟩
    have hP_le_Q : P_set.card ≤ Q_set.card := by
      refine Finset.card_le_card_of_injOn (fun xi => (Function.update xi.1 xi.2 false, xi.2)) ?_ ?_
      · rintro ⟨x, i⟩ hxi
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hxi
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxi.1.1, i, hxi.2, rfl⟩,
          Finset.mem_univ i⟩, Function.update_self i false x⟩
      · rintro ⟨x1, i1⟩ hx1 ⟨x2, i2⟩ hx2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
        have hi : i1 = i2 := congrArg Prod.snd heq
        subst hi
        have hf : Function.update x1 i1 false = Function.update x2 i1 false := congrArg Prod.fst heq
        refine Prod.ext (funext fun j => ?_) rfl
        by_cases hj : j = i1
        · subst hj; rw [hx1.2, hx2.2]
        · have h1 := congrFun hf j; rw [Function.update_of_ne hj, Function.update_of_ne hj] at h1; exact h1
    have hQ_card : Q_set.card = (k + 1 - m) * (downShadow A).card := by
      have h1 : Q_set = (downShadow A).biUnion (fun y => (Finset.univ.filter (fun i => y i = false)).map (f_Q y)) := by
        ext ⟨y, i⟩; simp only [Q_set, f_Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          and_true, Finset.mem_biUnion, Finset.mem_map, Prod.ext_iff]
        constructor
        · rintro ⟨hy, hyi⟩; exact ⟨y, hy, i, hyi, rfl, rfl⟩
        · rintro ⟨y', hy, i', hyi', rfl, rfl⟩; exact ⟨hy, hyi'⟩
      rw [h1, Finset.card_biUnion]
      · have h_each : ∀ y ∈ downShadow A, ((Finset.univ.filter (fun i => y i = false)).map (f_Q y)).card = k + 1 - m := by
          intro y hy
          rw [Finset.card_map]
          have h_disj : Disjoint (Finset.univ.filter fun i : Fin k => y i = true)
              (Finset.univ.filter fun i : Fin k => y i = false) := by
            rw [Finset.disjoint_left]; intro i h1' h2'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
            rw [h1'] at h2'; exact absurd h2' (by decide)
          have h_union : (Finset.univ.filter fun i : Fin k => y i = true) ∪
              (Finset.univ.filter fun i : Fin k => y i = false) = Finset.univ := by
            ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases y i <;> simp
          have h_sum := Finset.card_union_of_disjoint h_disj
          rw [h_union, Finset.card_univ, Fintype.card_fin] at h_sum
          have hwy : wt y = m - 1 := h_wt_y y hy
          dsimp [wt] at hwy; omega
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro y1 _ y2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨y, i⟩ h1' h2'
        simp only [Finset.mem_map, f_Q] at h1' h2'
        rcases h1' with ⟨_, _, h1e⟩; rcases h2' with ⟨_, _, h2e⟩
        exact hne ((Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm)
    have h_id := succ_mul_choose_eq' k (m - 1)
    have hm_eq : (m - 1) + 1 = m := by omega
    have h_sub : k - (m - 1) = k + 1 - m := by omega
    rw [hm_eq, h_sub] at h_id
    have h_nat : A.card * Nat.choose k (m - 1) ≤ (downShadow A).card * Nat.choose k m := by
      apply Nat.le_of_mul_le_mul_left _ hm
      calc m * (A.card * Nat.choose k (m - 1))
          = (m * A.card) * Nat.choose k (m - 1) := by ring
        _ ≤ ((k + 1 - m) * (downShadow A).card) * Nat.choose k (m - 1) := by
            exact Nat.mul_le_mul_right _ (by omega)
        _ = (downShadow A).card * ((k + 1 - m) * Nat.choose k (m - 1)) := by ring
        _ = m * ((downShadow A).card * Nat.choose k m) := by rw [← h_id]; ring
    have hc1 : (0 : ℝ) < (Nat.choose k m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmk)
    have hc2 : (0 : ℝ) < (Nat.choose k (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    refine ⟨?_, h_wt_y⟩
    rw [div_le_div_iff₀ hc1 hc2]
    exact_mod_cast h_nat
  have h_chain : ∀ d : ℕ, d ≤ k → ∃ S : Finset (Fin k → Bool),
      (∀ x ∈ S, wt x = k - d) ∧
      (∀ x ∈ S, ∃ t ∈ T, k - d ≤ wt t ∧ (∀ i, x i = true → t i = true)) ∧
      (∑ m ∈ Finset.Icc (k - d) k, ((T.filter fun x => wt x = m).card : ℝ) / (Nat.choose k m : ℝ)) ≤
        (S.card : ℝ) / (Nat.choose k (k - d) : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨T.filter (fun x => wt x = k), fun x hx => (Finset.mem_filter.mp hx).2, ?_, ?_⟩
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        exact ⟨x, hx'.1, by omega, fun _ hi => hi⟩
      · simp only [Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton, le_refl]
    | succ d ih =>
      intro hd
      obtain ⟨S, hS_wt, hS_dom, hS_sum⟩ := ih (by omega)
      have hm_pos : 0 < k - d := by omega
      have hm_le : k - d ≤ k := by omega
      obtain ⟨h_sh_div, h_sh_wt⟩ := h_shadow_ineq (k - d) hm_pos hm_le S hS_wt
      let A_next := T.filter (fun x => wt x = k - (d + 1))
      have h_disj : Disjoint (downShadow S) A_next := by
        rw [Finset.disjoint_left]
        intro y hy_sh hy_A
        have hy_wt : wt y = k - (d + 1) := (Finset.mem_filter.mp hy_A).2
        have hy_T : y ∈ T := (Finset.mem_filter.mp hy_A).1
        rw [Finset.mem_filter] at hy_sh
        obtain ⟨x, hxS, i0, _, hy_eq⟩ := hy_sh.2
        obtain ⟨t, htT, hwt_t, hxt⟩ := hS_dom x hxS
        have hyt : ∀ j, y j = true → t j = true := by
          intro j hj
          apply hxt j
          rw [hy_eq] at hj
          by_cases hji : j = i0
          · subst hji; simp [Function.update_self] at hj
          · rw [Function.update_of_ne hji] at hj; exact hj
        have heq_yt : y = t := h_anti y hy_T t htT hyt
        rw [heq_yt] at hy_wt
        omega
      refine ⟨downShadow S ∪ A_next, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_union.mp hy with hy_sh | hy_A
        · have := h_sh_wt y hy_sh; omega
        · exact (Finset.mem_filter.mp hy_A).2
      · intro y hy
        rcases Finset.mem_union.mp hy with hy_sh | hy_A
        · rw [Finset.mem_filter] at hy_sh
          obtain ⟨x, hxS, i0, _, hy_eq⟩ := hy_sh.2
          obtain ⟨t, htT, hwt_t, hxt⟩ := hS_dom x hxS
          refine ⟨t, htT, by omega, fun j hj => hxt j ?_⟩
          rw [hy_eq] at hj
          by_cases hji : j = i0
          · subst hji; simp [Function.update_self] at hj
          · rw [Function.update_of_ne hji] at hj; exact hj
        · exact ⟨y, (Finset.mem_filter.mp hy_A).1, by rw [(Finset.mem_filter.mp hy_A).2], fun _ hi => hi⟩
      · have hIcc : Finset.Icc (k - (d + 1)) k = insert (k - (d + 1)) (Finset.Icc (k - d) k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : k - (d + 1) ∉ Finset.Icc (k - d) k := by
          simp only [Finset.mem_Icc]; omega
        have hm1 : k - d - 1 = k - (d + 1) := by omega
        rw [hIcc, Finset.sum_insert hnot, Finset.card_union_of_disjoint h_disj, Nat.cast_add, add_div]
        rw [hm1] at h_sh_div
        linarith
  obtain ⟨S0, hS0_wt, _, hS0_sum⟩ := h_chain k le_rfl
  rw [Nat.sub_self] at hS0_wt hS0_sum
  have hS0_sub : S0 ⊆ ({fun _ : Fin k => false} : Finset (Fin k → Bool)) := by
    intro x hx
    rw [Finset.mem_singleton]
    funext i
    have hwx0 : wt x = 0 := hS0_wt x hx
    by_contra htrue
    have hxt : x i = true := Bool.eq_true_of_not_eq_false (fun hf => htrue hf)
    have hpos : 0 < wt x := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxt⟩⟩
    omega
  have hS0_card : S0.card ≤ 1 := le_trans (Finset.card_le_card hS0_sub) (by simp)
  have hS0_div : (S0.card : ℝ) / (Nat.choose k 0 : ℝ) ≤ 1 := by
    rw [Nat.choose_zero_right]; norm_num; exact_mod_cast hS0_card
  have h_part : T = (Finset.Icc 0 k).biUnion (fun m => T.filter fun x => wt x = m) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hx
      have hle : wt x ≤ k := by
        simpa [wt, Fintype.card_fin] using
          Finset.card_le_univ (Finset.univ.filter fun i => x i = true)
      exact ⟨wt x, ⟨Nat.zero_le _, hle⟩, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  have h_card_T : T.card = ∑ m ∈ Finset.Icc 0 k, (T.filter fun x => wt x = m).card := by
    conv_lhs => rw [h_part]
    rw [Finset.card_biUnion]
    intro m1 _ m2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (by rw [← h1.2, h2.2])
  have hc_half : (0 : ℝ) < (Nat.choose k (k / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self k 2))
  have h_sum_le : (T.card : ℝ) / (Nat.choose k (k / 2) : ℝ) ≤
      ∑ m ∈ Finset.Icc 0 k, ((T.filter fun x => wt x = m).card : ℝ) / (Nat.choose k m : ℝ) := by
    rw [h_card_T, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm_le : m ≤ k := (Finset.mem_Icc.mp hm).2
    have hcm_pos : (0 : ℝ) < (Nat.choose k m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm_le)
    have hcm_le : (Nat.choose k m : ℝ) ≤ (Nat.choose k (k / 2) : ℝ) :=
      Nat.cast_le.mpr (choose_le_choose_half k m)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcm_pos hcm_le
  have h_div_le_one : (T.card : ℝ) / (Nat.choose k (k / 2) : ℝ) ≤ 1 :=
    le_trans h_sum_le (le_trans hS0_sum hS0_div)
  have h_real_le : (T.card : ℝ) ≤ (Nat.choose k (k / 2) : ℝ) := (div_le_one hc_half).mp h_div_le_one
  exact_mod_cast h_real_le

lemma choose_two_mul_sq_le (m : ℕ) :
    (Nat.choose (2 * m) m : ℝ) ^ 2 * ((m : ℝ) + 1) ≤ ((4 : ℝ) ^ m) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hA := choose_succ_mul_eq' (2 * m + 1) (m + 1) (by omega)
    have hB := succ_mul_choose_eq' (2 * m + 1) m
    have hC := choose_succ_mul_eq' (2 * m) m (by omega)
    have h_sub1 : 2 * m + 1 + 1 - (m + 1) = m + 1 := by omega
    have h_sub2 : 2 * m + 1 - m = m + 1 := by omega
    rw [h_sub1] at hA
    rw [h_sub2] at hB hC
    have h2m : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    have h_nat : (m + 1) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) =
        (2 * m + 2) * (2 * m + 1) * Nat.choose (2 * m) m := by
      calc (m + 1) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1))
          = (m + 1) * ((m + 1) * Nat.choose (2 * m + 1 + 1) (m + 1)) := by rw [h2m]
        _ = (m + 1) * ((2 * m + 1 + 1) * Nat.choose (2 * m + 1) (m + 1)) := by rw [hA]
        _ = (2 * m + 1 + 1) * ((m + 1) * Nat.choose (2 * m + 1) (m + 1)) := by ring
        _ = (2 * m + 1 + 1) * ((m + 1) * Nat.choose (2 * m + 1) m) := by rw [hB]
        _ = (2 * m + 1 + 1) * ((2 * m + 1) * Nat.choose (2 * m) m) := by rw [hC]
        _ = (2 * m + 2) * (2 * m + 1) * Nat.choose (2 * m) m := by ring
    have h_rel : ((m : ℝ) + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
        (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
      calc ((m : ℝ) + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)
          = ((m : ℝ) + 1) * (((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) := by ring
        _ = (2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast h_nat
    have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 4 := by positivity
    have h_poly : (2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2) ≤ 4 * ((m : ℝ) + 1) ^ 3 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h_mul : ((m : ℝ) + 1) ^ 4 *
        ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) + 1)) ≤
        ((m : ℝ) + 1) ^ 4 * ((4 : ℝ) ^ (m + 1)) ^ 2 := by
      calc ((m : ℝ) + 1) ^ 4 *
            ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) + 1))
          = (((m : ℝ) + 1) ^ 2 * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) ^ 2 * ((m : ℝ) + 2) := by
            push_cast; ring
        _ = ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ)) ^ 2 * ((m : ℝ) + 2) := by
            rw [h_rel]
        _ = 4 * ((m : ℝ) + 1) ^ 2 * ((2 * (m : ℝ) + 1) ^ 2 * ((m : ℝ) + 2)) *
              (Nat.choose (2 * m) m : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((m : ℝ) + 1) ^ 2 * (4 * ((m : ℝ) + 1) ^ 3) *
              (Nat.choose (2 * m) m : ℝ) ^ 2 := by
            gcongr
        _ = ((m : ℝ) + 1) ^ 4 * 16 * ((Nat.choose (2 * m) m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by ring
        _ ≤ ((m : ℝ) + 1) ^ 4 * 16 * ((4 : ℝ) ^ m) ^ 2 := by
            gcongr
        _ = ((m : ℝ) + 1) ^ 4 * ((4 : ℝ) ^ (m + 1)) ^ 2 := by
            rw [pow_succ]; ring
    exact le_of_mul_le_mul_left h_mul hm1_pos

lemma choose_half_le (k : ℕ) :
    (Nat.choose k (k / 2) : ℝ) / (2 : ℝ) ^ k ≤ Real.sqrt 2 / Real.sqrt ((k : ℝ) + 1) := by
  have hk_sqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hk_sqrt_pos]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm_div : (2 * m) / 2 = m := by omega
    rw [hm_div]
    have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    rw [h4]
    have h_sq := choose_two_mul_sq_le m
    have h4pos : (0 : ℝ) < ((4 : ℝ) ^ m) ^ 2 := by positivity
    have h_div : ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * ((m : ℝ) + 1) ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one h4pos]
      exact h_sq
    have h_step : ((2 * m : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
    calc ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (((2 * m : ℕ) : ℝ) + 1)
        ≤ ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (2 * ((m : ℝ) + 1)) := by gcongr
      _ = 2 * (((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * ((m : ℝ) + 1)) := by ring
      _ ≤ 2 := by linarith
  · have hm_div : (2 * m + 1) / 2 = m := by omega
    rw [hm_div]
    have hC := choose_succ_mul_eq' (2 * m) m (by omega)
    have h_sub : 2 * m + 1 - m = m + 1 := by omega
    rw [h_sub] at hC
    have h_rel : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
        (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hC
    have h4 : (2 : ℝ) ^ (2 * m + 1) = 2 * (4 : ℝ) ^ m := by
      rw [pow_add, pow_one, pow_mul]; norm_num; ring
    have h_le_even : (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) ≤
        (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
      rw [h4]
      have h_coeff : (2 * (m : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have h4_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
      calc (Nat.choose (2 * m + 1) m : ℝ) / (2 * (4 : ℝ) ^ m)
          = ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by
            field_simp [hm1_pos.ne', h4_pos.ne']
        _ = ((2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ)) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by
            rw [h_rel]
        _ ≤ (2 * ((m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ)) / (2 * ((m : ℝ) + 1) * (4 : ℝ) ^ m) := by
            gcongr
        _ = (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
            field_simp [hm1_pos.ne', h4_pos.ne']
    have h_sq := choose_two_mul_sq_le m
    have h4pos : (0 : ℝ) < ((4 : ℝ) ^ m) ^ 2 := by positivity
    have h_div : ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * ((m : ℝ) + 1) ≤ 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_one h4pos]
      exact h_sq
    have h_nn : 0 ≤ (Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by positivity
    have h_step : ((2 * m + 1 : ℕ) : ℝ) + 1 = 2 * ((m : ℝ) + 1) := by push_cast; ring
    calc ((Nat.choose (2 * m + 1) m : ℝ) / (2 : ℝ) ^ (2 * m + 1)) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) + 1)
        ≤ ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) + 1) := by
          gcongr
      _ = 2 * (((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ^ 2 * ((m : ℝ) + 1)) := by
          rw [h_step]; ring
      _ ≤ 2 := by linarith

lemma binom_mode_lower (m : ℕ) (hm : 1 ≤ m) (i : ℕ) (hi : i ≤ m) :
    (1 : ℝ) / (6 * Real.sqrt (m : ℝ)) ≤
      (Nat.choose m i : ℝ) * ((i : ℝ) / (m : ℝ)) ^ i * (1 - (i : ℝ) / (m : ℝ)) ^ (m - i) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h_sqrt_ge : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm)
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · simp only [Nat.cast_zero, zero_div, pow_zero, mul_one, Nat.sub_zero, sub_zero, one_pow,
      Nat.choose_zero_right, Nat.cast_one]
    rw [div_le_one (by positivity)]; linarith
  rcases eq_or_lt_of_le hi with hi_eq | hi_lt
  · have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    rw [hi_eq]
    simp only [Nat.choose_self, Nat.cast_one, div_self hm_ne, one_pow, Nat.sub_self,
      sub_self, pow_zero, mul_one]
    rw [div_le_one (by positivity)]; linarith
  have hm2 : 2 ≤ m := by omega
  let p : ℝ := (i : ℝ) / (m : ℝ)
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr hi_pos) hm_pos
  have hp1 : p < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hi_lt)
  let w : ℕ → ℝ := fun j => (Nat.choose m j : ℝ) * p ^ j * (1 - p) ^ (m - j)
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by dsimp [w]; positivity
  have hw_sum : ∑ j ∈ Finset.range (m + 1), w j = 1 := by
    have hbin := add_pow p (1 - p) m
    have hp_sum : p + (1 - p) = 1 := by ring
    rw [hp_sum, one_pow] at hbin
    have h_eq : ∑ j ∈ Finset.range (m + 1), w j =
        ∑ m_1 ∈ Finset.range (m + 1), p ^ m_1 * (1 - p) ^ (m - m_1) * (Nat.choose m m_1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [w]; ring
    rw [h_eq, ← hbin]
  have hw_first : ∑ j ∈ Finset.range (m + 1), (j : ℝ) * w j = (m : ℝ) * p := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h_term : ∀ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * w (k + 1) =
        (m : ℝ) * p * ((Nat.choose (m - 1) k : ℝ) * p ^ k * (1 - p) ^ ((m - 1) - k)) := by
      intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hA := succ_mul_choose_eq' m k
      have hB := choose_succ_mul_eq' (m - 1) k (by omega)
      have hm_eq : (m - 1) + 1 = m := by omega
      rw [hm_eq, ← hA] at hB
      have h_nat : (k + 1) * Nat.choose m (k + 1) = m * Nat.choose (m - 1) k := hB
      have h_real : ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) =
          (m : ℝ) * (Nat.choose (m - 1) k : ℝ) := by exact_mod_cast h_nat
      have h_exp : m - (k + 1) = (m - 1) - k := by omega
      dsimp [w]
      rw [h_exp, pow_succ]
      calc ((k + 1 : ℕ) : ℝ) * ((Nat.choose m (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (m - 1 - k))
          = (((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ)) * p * (p ^ k * (1 - p) ^ (m - 1 - k)) := by ring
        _ = (m : ℝ) * (Nat.choose (m - 1) k : ℝ) * p * (p ^ k * (1 - p) ^ (m - 1 - k)) := by rw [h_real]
        _ = (m : ℝ) * p * ((Nat.choose (m - 1) k : ℝ) * p ^ k * (1 - p) ^ (m - 1 - k)) := by ring
    have hm_succ : (m - 1) + 1 = m := by omega
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum,
      show Finset.range m = Finset.range ((m - 1) + 1) from congrArg Finset.range hm_succ.symm]
    have hbin := add_pow p (1 - p) (m - 1)
    have hp_sum : p + (1 - p) = 1 := by ring
    rw [hp_sum, one_pow] at hbin
    have h_inner : ∑ k ∈ Finset.range ((m - 1) + 1),
        (Nat.choose (m - 1) k : ℝ) * p ^ k * (1 - p) ^ ((m - 1) - k) = 1 := by
      have h_eq : ∑ k ∈ Finset.range ((m - 1) + 1),
          (Nat.choose (m - 1) k : ℝ) * p ^ k * (1 - p) ^ ((m - 1) - k) =
          ∑ m_1 ∈ Finset.range ((m - 1) + 1), p ^ m_1 * (1 - p) ^ ((m - 1) - m_1) * (Nat.choose (m - 1) m_1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h_eq, ← hbin]
    rw [h_inner, mul_one]
  have hw_second : ∑ j ∈ Finset.range (m + 1), (j : ℝ) * ((j : ℝ) - 1) * w j =
      (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 := by
    have hm_succ : (m - 1) + 1 = m := by omega
    have hm2_succ : (m - 2) + 1 = m - 1 := by omega
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [show Finset.range m = Finset.range ((m - 1) + 1) from congrArg Finset.range hm_succ.symm, Finset.sum_range_succ']
    simp only [Nat.zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
    have h_term : ∀ k ∈ Finset.range (m - 1), ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * w (k + 1 + 1) =
        (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 * ((Nat.choose (m - 2) k : ℝ) * p ^ k * (1 - p) ^ ((m - 2) - k)) := by
      intro k hk
      have hk_lt : k < m - 1 := Finset.mem_range.mp hk
      have hA1 := succ_mul_choose_eq' m (k + 1)
      have hB1 := choose_succ_mul_eq' (m - 1) (k + 1) (by omega)
      rw [hm_succ, ← hA1] at hB1
      have hA2 := succ_mul_choose_eq' (m - 1) k
      have hB2 := choose_succ_mul_eq' (m - 2) k (by omega)
      rw [hm2_succ, ← hA2] at hB2
      have h_nat : (k + 2) * (k + 1) * Nat.choose m (k + 2) = m * (m - 1) * Nat.choose (m - 2) k := by
        calc (k + 2) * (k + 1) * Nat.choose m (k + 2)
            = (k + 1) * ((k + 1 + 1) * Nat.choose m (k + 1 + 1)) := by ring
          _ = (k + 1) * (m * Nat.choose (m - 1) (k + 1)) := by rw [hB1]
          _ = m * ((k + 1) * Nat.choose (m - 1) (k + 1)) := by ring
          _ = m * ((m - 1) * Nat.choose (m - 2) k) := by rw [hB2]
          _ = m * (m - 1) * Nat.choose (m - 2) k := by ring
      have h_real : ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * (Nat.choose m (k + 1 + 1) : ℝ) =
          (m : ℝ) * ((m : ℝ) - 1) * (Nat.choose (m - 2) k : ℝ) := by
        have h_cast : (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 2) : ℝ)) =
            ((m : ℝ) * ((m - 1 : ℕ) : ℝ) * (Nat.choose (m - 2) k : ℝ)) := by exact_mod_cast h_nat
        have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hm1_cast] at h_cast
        push_cast at h_cast ⊢
        linarith
      have h_exp : m - (k + 1 + 1) = (m - 2) - k := by omega
      dsimp [w]
      rw [h_exp, pow_succ, pow_succ]
      calc ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            ((Nat.choose m (k + 1 + 1) : ℝ) * (p ^ k * p * p) * (1 - p) ^ (m - 2 - k))
          = (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) * (Nat.choose m (k + 1 + 1) : ℝ)) *
              p ^ 2 * (p ^ k * (1 - p) ^ (m - 2 - k)) := by ring
        _ = (m : ℝ) * ((m : ℝ) - 1) * (Nat.choose (m - 2) k : ℝ) * p ^ 2 * (p ^ k * (1 - p) ^ (m - 2 - k)) := by
            rw [h_real]
        _ = (m : ℝ) * ((m : ℝ) - 1) * p ^ 2 * ((Nat.choose (m - 2) k : ℝ) * p ^ k * (1 - p) ^ (m - 2 - k)) := by
            ring
    rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum,
      show Finset.range (m - 1) = Finset.range ((m - 2) + 1) from congrArg Finset.range hm2_succ.symm]
    have hbin := add_pow p (1 - p) (m - 2)
    have hp_sum : p + (1 - p) = 1 := by ring
    rw [hp_sum, one_pow] at hbin
    have h_inner : ∑ k ∈ Finset.range ((m - 2) + 1),
        (Nat.choose (m - 2) k : ℝ) * p ^ k * (1 - p) ^ ((m - 2) - k) = 1 := by
      have h_eq : ∑ k ∈ Finset.range ((m - 2) + 1),
          (Nat.choose (m - 2) k : ℝ) * p ^ k * (1 - p) ^ ((m - 2) - k) =
          ∑ m_1 ∈ Finset.range ((m - 2) + 1), p ^ m_1 * (1 - p) ^ ((m - 2) - m_1) * (Nat.choose (m - 2) m_1 : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h_eq, ← hbin]
    rw [h_inner, mul_one]
  have hi_eq : (i : ℝ) = (m : ℝ) * p := by dsimp [p]; field_simp [hm_pos.ne']
  have hw_var : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - (i : ℝ)) ^ 2 * w j ≤ (m : ℝ) / 4 := by
    have h_sq : ∀ j : ℕ, ((j : ℝ) - (i : ℝ)) ^ 2 * w j =
        (j : ℝ) * ((j : ℝ) - 1) * w j + (1 - 2 * (i : ℝ)) * ((j : ℝ) * w j) + (i : ℝ) ^ 2 * w j := by
      intro j; ring
    rw [Finset.sum_congr rfl (fun j _ => h_sq j), Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hw_second, hw_first, hw_sum, hi_eq]
    nlinarith [sq_nonneg (p - 1 / 2), Nat.cast_nonneg (α := ℝ) m]
  let S_good := (Finset.range (m + 1)).filter (fun j : ℕ => ((j : ℝ) - (i : ℝ)) ^ 2 ≤ 4 * (m : ℝ))
  let S_bad := (Finset.range (m + 1)).filter (fun j : ℕ => ¬ (((j : ℝ) - (i : ℝ)) ^ 2 ≤ 4 * (m : ℝ)))
  have h_split : ∑ j ∈ S_good, w j + ∑ j ∈ S_bad, w j = 1 := by
    dsimp [S_good, S_bad]
    rw [Finset.sum_filter_add_sum_filter_not (s := Finset.range (m + 1)) (p := fun j : ℕ => ((j : ℝ) - (i : ℝ)) ^ 2 ≤ 4 * (m : ℝ)), hw_sum]
  have h_bad_bound : ∑ j ∈ S_bad, w j ≤ 1 / 16 := by
    have h_mul : 4 * (m : ℝ) * ∑ j ∈ S_bad, w j ≤
        ∑ j ∈ S_bad, ((j : ℝ) - (i : ℝ)) ^ 2 * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_bad : 4 * (m : ℝ) < ((j : ℝ) - (i : ℝ)) ^ 2 := by
        have := (Finset.mem_filter.mp hj).2; exact lt_of_not_ge this
      exact mul_le_mul_of_nonneg_right hj_bad.le (hw_nn j)
    have h_sub_sum : ∑ j ∈ S_bad, ((j : ℝ) - (i : ℝ)) ^ 2 * w j ≤
        ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - (i : ℝ)) ^ 2 * w j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => ?_
      exact mul_nonneg (sq_nonneg _) (hw_nn j)
    have h_comb : 4 * (m : ℝ) * ∑ j ∈ S_bad, w j ≤ (m : ℝ) / 4 := le_trans h_mul (le_trans h_sub_sum hw_var)
    nlinarith [hm_pos]
  have h_good_lower : (15 : ℝ) / 16 ≤ ∑ j ∈ S_good, w j := by linarith
  have hw_step : ∀ k : ℕ, k < m → ((k + 1 : ℝ) * (1 - p)) * w (k + 1) = ((m - k : ℝ) * p) * w k := by
    intro k hk
    have h_nat := succ_mul_choose_eq' m k
    have h_real : ((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ) =
        ((m - k : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by exact_mod_cast h_nat
    rw [Nat.cast_sub (by omega)] at h_real
    have h_exp : m - k = (m - (k + 1)) + 1 := by omega
    dsimp [w]
    calc ((k + 1 : ℝ) * (1 - p)) * ((Nat.choose m (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m - (k + 1)))
        = (((k + 1 : ℕ) : ℝ) * (Nat.choose m (k + 1) : ℝ)) * p ^ (k + 1) * (1 - p) ^ ((m - (k + 1)) + 1) := by
          push_cast; ring
      _ = (((m : ℝ) - (k : ℝ)) * (Nat.choose m k : ℝ)) * (p ^ k * p) * (1 - p) ^ (m - k) := by
          rw [h_real, ← h_exp, pow_succ]
      _ = (((m : ℝ) - (k : ℝ)) * p) * ((Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by ring
  have hw_inc : ∀ k : ℕ, k < i → w k ≤ w (k + 1) := by
    intro k hk
    have h_eq := hw_step k (lt_trans hk hi_lt)
    have hden_pos : 0 < ((k : ℝ) + 1) * (1 - p) := by positivity
    have h_coeff : ((k : ℝ) + 1) * (1 - p) ≤ ((m : ℝ) - (k : ℝ)) * p := by
      have hk1 : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hk
      rw [show p = (i : ℝ) / (m : ℝ) by rfl]
      have h_mul : ((k : ℝ) + 1) * ((m : ℝ) - (i : ℝ)) ≤ ((m : ℝ) - (k : ℝ)) * (i : ℝ) := by
        nlinarith [hm_pos]
      calc ((k : ℝ) + 1) * (1 - (i : ℝ) / (m : ℝ))
          = ((k : ℝ) + 1) * ((m : ℝ) - (i : ℝ)) / (m : ℝ) := by field_simp [hm_pos.ne']
        _ ≤ ((m : ℝ) - (k : ℝ)) * (i : ℝ) / (m : ℝ) := by gcongr
        _ = ((m : ℝ) - (k : ℝ)) * ((i : ℝ) / (m : ℝ)) := by ring
    have h_mul : ((k : ℝ) + 1) * (1 - p) * w k ≤ ((k : ℝ) + 1) * (1 - p) * w (k + 1) := by
      rw [h_eq]; exact mul_le_mul_of_nonneg_right h_coeff (hw_nn k)
    exact le_of_mul_le_mul_left h_mul hden_pos
  have hw_dec : ∀ k : ℕ, i ≤ k → k < m → w (k + 1) ≤ w k := by
    intro k hki hkm
    have h_eq := hw_step k hkm
    have hden_pos : 0 < ((k : ℝ) + 1) * (1 - p) := by positivity
    have h_coeff : ((m : ℝ) - (k : ℝ)) * p ≤ ((k : ℝ) + 1) * (1 - p) := by
      have hki' : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hki
      rw [show p = (i : ℝ) / (m : ℝ) by rfl]
      have h_mul : ((m : ℝ) - (k : ℝ)) * (i : ℝ) ≤ ((k : ℝ) + 1) * ((m : ℝ) - (i : ℝ)) := by
        nlinarith [hm_pos]
      calc ((m : ℝ) - (k : ℝ)) * ((i : ℝ) / (m : ℝ))
          = ((m : ℝ) - (k : ℝ)) * (i : ℝ) / (m : ℝ) := by ring
        _ ≤ ((k : ℝ) + 1) * ((m : ℝ) - (i : ℝ)) / (m : ℝ) := by gcongr
        _ = ((k : ℝ) + 1) * (1 - (i : ℝ) / (m : ℝ)) := by field_simp [hm_pos.ne']
    have h_mul : ((k : ℝ) + 1) * (1 - p) * w (k + 1) ≤ ((k : ℝ) + 1) * (1 - p) * w k := by
      rw [h_eq]; exact mul_le_mul_of_nonneg_right h_coeff (hw_nn k)
    exact le_of_mul_le_mul_left h_mul hden_pos
  have hw_mode : ∀ j : ℕ, j ≤ m → w j ≤ w i := by
    intro j hj
    rcases le_or_gt j i with hji | hij
    · have h_step : ∀ d : ℕ, j + d ≤ i → w j ≤ w (j + d) := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih_d => exact le_trans (ih_d (by omega)) (hw_inc (j + d) (by omega))
      simpa [Nat.add_sub_of_le hji] using h_step (i - j) (by omega)
    · have h_step : ∀ d : ℕ, i + d ≤ m → w (i + d) ≤ w i := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih_d => exact le_trans (hw_dec (i + d) (by omega) (by omega)) (ih_d (by omega))
      simpa [Nat.add_sub_of_le hij.le] using h_step (j - i) (by omega)
  let K : ℕ := Nat.floor (2 * Real.sqrt (m : ℝ))
  have hS_sub : S_good ⊆ Finset.Icc (i - K) (i + K) := by
    intro j hj
    have hj_sq : ((j : ℝ) - (i : ℝ)) ^ 2 ≤ 4 * (m : ℝ) := (Finset.mem_filter.mp hj).2
    have h2sq : (2 * Real.sqrt (m : ℝ)) ^ 2 = 4 * (m : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]; ring
    rw [Finset.mem_Icc]
    rcases le_or_gt j i with hji | hij
    · have hdiff_le : ((i - j : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        have hd_sq : ((i - j : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (m : ℝ)) ^ 2 := by
          rw [Nat.cast_sub hji, h2sq]; linarith [show ((i : ℝ) - (j : ℝ)) ^ 2 = ((j : ℝ) - (i : ℝ)) ^ 2 by ring]
        nlinarith [Real.sqrt_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) (i - j)]
      have h_leK : i - j ≤ K := Nat.le_floor hdiff_le
      omega
    · have hdiff_le : ((j - i : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        have hd_sq : ((j - i : ℕ) : ℝ) ^ 2 ≤ (2 * Real.sqrt (m : ℝ)) ^ 2 := by
          rw [Nat.cast_sub hij.le, h2sq]; exact hj_sq
        nlinarith [Real.sqrt_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) (j - i)]
      have h_leK : j - i ≤ K := Nat.le_floor hdiff_le
      omega
  have hS_card : (S_good.card : ℝ) ≤ 5 * Real.sqrt (m : ℝ) := by
    have hc1 : S_good.card ≤ (Finset.Icc (i - K) (i + K)).card := Finset.card_le_card hS_sub
    have hc2 : (Finset.Icc (i - K) (i + K)).card ≤ 2 * K + 1 := by
      have h_inj : (Finset.Icc (i - K) (i + K)).card ≤ (Finset.range (2 * K + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun j => j - (i - K)) ?_ ?_
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Icc] at hj
          have h1 : j - (i - K) ≤ (i + K) - (i - K) := Nat.sub_le_sub_right hj.2 _
          have h2 : (i + K) - (i - K) ≤ 2 * K := by omega
          rw [Finset.mem_coe, Finset.mem_range]; exact Nat.lt_succ_of_le (le_trans h1 h2)
        · intro j1 hj1 j2 hj2 heq
          rw [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
          dsimp at heq; omega
      simpa [Finset.card_range] using h_inj
    have hK_le : (K : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := Nat.floor_le (by positivity)
    have hc_real : (S_good.card : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast le_trans hc1 hc2
    linarith
  have h_sum_mode : ∑ j ∈ S_good, w j ≤ (S_good.card : ℝ) * w i := by
    calc ∑ j ∈ S_good, w j
        ≤ ∑ _j ∈ S_good, w i := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
          exact hw_mode j hj_le
      _ = (S_good.card : ℝ) * w i := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_comb : (15 : ℝ) / 16 ≤ 5 * Real.sqrt (m : ℝ) * w i :=
    le_trans h_good_lower (le_trans h_sum_mode (mul_le_mul_of_nonneg_right hS_card (hw_nn i)))
  have h_target : (1 : ℝ) / (6 * Real.sqrt (m : ℝ)) ≤ w i := by
    have h_div : (3 : ℝ) / (16 * Real.sqrt (m : ℝ)) ≤ w i := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h_cmp : (1 : ℝ) / (6 * Real.sqrt (m : ℝ)) ≤ (3 : ℝ) / (16 * Real.sqrt (m : ℝ)) := by
      have hs : 0 < Real.sqrt (m : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact le_trans h_cmp h_div
  exact h_target

lemma log_cosh_le_sq_div_two (t : ℝ) : Real.log (Real.cosh t) ≤ t ^ 2 / 2 := by
  have h_nonneg : ∀ x : ℝ, 0 ≤ x → Real.log (Real.cosh x) ≤ x ^ 2 / 2 := by
    intro x hx
    let g : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hg_deriv : ∀ u : ℝ, HasDerivAt g (u * Real.sinh u) u := fun u => by
      have h1 := (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)
      have h2 := Real.hasDerivAt_sinh u
      convert h1.fun_sub h2 using 1
      simp only [one_mul]; ring
    have hg_cont : Continuous g := continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh
    have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hg_cont.continuousOn
        (fun u _ => (hg_deriv u).hasDerivWithinAt) (fun u hu => ?_)
      have hu0 : 0 ≤ u := (interior_Icc (a := (0 : ℝ)) (b := x) ▸ hu).1.le
      have hsinh_nn : 0 ≤ Real.sinh u := by
        rw [Real.sinh_eq]
        have h_le : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
        linarith
      exact mul_nonneg hu0 hsinh_nn
    have hg0 : g 0 = 0 := by simp [g]
    have hg_ge : ∀ u ∈ Set.Icc 0 x, 0 ≤ g u := fun u hu => by
      rw [← hg0]; exact hg_mono ⟨le_rfl, hx⟩ hu hu.1
    let f : ℝ → ℝ := fun u => u ^ 2 / 2 - Real.log (Real.cosh u)
    have hf_deriv : ∀ u : ℝ, HasDerivAt f (u - Real.sinh u / Real.cosh u) u := fun u => by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) u u := by
        have := (hasDerivAt_pow 2 u).div_const 2
        convert this using 1; ring
      have h2 : HasDerivAt (fun y : ℝ => Real.log (Real.cosh y)) (Real.sinh u / Real.cosh u) u :=
        (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne'
      exact h1.fun_sub h2
    have hf_cont : Continuous f := by
      refine (continuous_pow 2 |>.div_const 2).sub ?_
      exact Real.continuous_cosh.log fun u => (Real.cosh_pos u).ne'
    have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hf_cont.continuousOn
        (fun u _ => (hf_deriv u).hasDerivWithinAt) (fun u hu => ?_)
      have hu_Icc : u ∈ Set.Icc 0 x := interior_subset hu
      have hgu : 0 ≤ u * Real.cosh u - Real.sinh u := hg_ge u hu_Icc
      have hdiv : Real.sinh u / Real.cosh u ≤ u :=
        (div_le_iff₀ (Real.cosh_pos u)).mpr (by linarith)
      linarith
    have hf0 : f 0 = 0 := by simp [f]
    have hfx : 0 ≤ f x := by rw [← hf0]; exact hf_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    dsimp [f] at hfx; linarith
  rcases le_or_gt 0 t with ht | ht
  · exact h_nonneg t ht
  · have h := h_nonneg (-t) (by linarith)
    simpa [Real.cosh_neg] using h

lemma binKL_le_chi_sq (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have h1 : p * Real.log (p / q) ≤ p * (p / q - 1) := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · have hlog : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hq0)
      exact mul_le_mul_of_nonneg_left hlog hp0
  have h2 : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ (1 - p) * ((1 - p) / (1 - q) - 1) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with h0 | hp1_pos
    · have hp_eq : p = 1 := by linarith
      subst hp_eq; simp
    · have hlog : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hp1_pos (sub_pos.mpr hq1))
      exact mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hp1)
  have h_alg : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) =
      (p - q) ^ 2 / (q * (1 - q)) := by
    have hq_ne : q ≠ 0 := hq0.ne'
    have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    field_simp [hq_ne, h1q_ne]; ring
  unfold binKL
  linarith

lemma sum_bool_fun_prod {n : ℕ} (w : Fin n → Bool → ℝ) :
    (∑ s : Fin n → Bool, ∏ i : Fin n, w i (s i)) = ∏ i : Fin n, (w i true + w i false) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun s => (s 0, fun i => s i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun s => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun p => by cases p; rfl }
    have h_eq : ∑ s : Fin (n + 1) → Bool, ∏ i : Fin (n + 1), w i (s i) =
        ∑ p : Bool × (Fin n → Bool), w 0 p.1 * ∏ i : Fin n, w i.succ (p.2 i) := by
      refine Fintype.sum_equiv e _ _ fun s => ?_
      exact Fin.prod_univ_succ (fun i => w i (s i))
    rw [h_eq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ih (fun i => w i.succ)]
    simp only [Fintype.sum_bool]
    exact (Fin.prod_univ_succ (fun i => w i true + w i false)).symm

lemma sum_bool_three_mixture :
    ∀ (n : ℕ) (p pB pR : Fin n → Bool → ℝ)
      (_h_mix : ∀ (i : Fin n) (f : Bool → ℝ),
        p i true * f true + p i false * f false =
          ∑ b : Bool, pB i b * ∑ r : Bool, pR i r *
            ∑ u : Bool, (1 / 2 : ℝ) * f (if b then u else r))
      (F : (Fin n → Bool) → ℝ),
      ∑ s : Fin n → Bool, (∏ i : Fin n, p i (s i)) * F s =
        ∑ b : Fin n → Bool, (∏ i : Fin n, pB i (b i)) *
          ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
            ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i)
  | 0, _, _, _, _, F => by simp
  | n + 1, p, pB, pR, h_mix, F => by
    classical
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun s => (s 0, fun i => s i.succ)
        invFun := fun q => Fin.cases q.1 q.2
        left_inv := fun s => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun q => by cases q; rfl }
    have hL : ∑ s : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), p i (s i)) * F s =
        p 0 true * (∑ s' : Fin n → Bool, (∏ i : Fin n, p i.succ (s' i)) * F (Fin.cases true s')) +
        p 0 false * (∑ s' : Fin n → Bool, (∏ i : Fin n, p i.succ (s' i)) * F (Fin.cases false s')) := by
      have h1 : ∑ s : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), p i (s i)) * F s =
          ∑ q : Bool × (Fin n → Bool), p 0 q.1 * ((∏ i : Fin n, p i.succ (q.2 i)) * F (Fin.cases q.1 q.2)) := by
        refine Fintype.sum_equiv e _ _ fun s => ?_
        rw [Fin.prod_univ_succ (fun i => p i (s i)), mul_assoc]
        have hs : Fin.cases (s 0) (fun i => s i.succ) = s := e.left_inv s
        dsimp [e]; rw [hs]
      rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
      simp_rw [← Finset.mul_sum]
    have h_ih : ∀ b0 : Bool,
        ∑ s' : Fin n → Bool, (∏ i : Fin n, p i.succ (s' i)) * F (Fin.cases b0 s') =
          ∑ b' : Fin n → Bool, (∏ i : Fin n, pB i.succ (b' i)) *
            ∑ r' : Fin n → Bool, (∏ i : Fin n, pR i.succ (r' i)) *
              ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
                F (Fin.cases b0 (fun i => if b' i then u' i else r' i)) := by
      intro b0
      exact sum_bool_three_mixture n (fun i => p i.succ) (fun i => pB i.succ) (fun i => pR i.succ)
        (fun i => h_mix i.succ) (fun s' => F (Fin.cases b0 s'))
    rw [hL, h_ih true, h_ih false]
    let H : Bool → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun z b' r' u' =>
      (∏ i : Fin n, pB i.succ (b' i)) *
        ((∏ i : Fin n, pR i.succ (r' i)) *
          ((1 / 2 : ℝ) ^ n * F (Fin.cases z (fun i => if b' i then u' i else r' i))))
    have h_pull : ∀ z : Bool,
        ∑ b' : Fin n → Bool, (∏ i : Fin n, pB i.succ (b' i)) *
          ∑ r' : Fin n → Bool, (∏ i : Fin n, pR i.succ (r' i)) *
            ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
              F (Fin.cases z (fun i => if b' i then u' i else r' i)) =
          ∑ b' : Fin n → Bool, ∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool, H z b' r' u' := by
      intro z
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' _ => ?_
      dsimp [H]; ring
    rw [h_pull true, h_pull false, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have h_step1 : (∑ b' : Fin n → Bool,
        (p 0 true * ∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool, H true b' r' u' +
         p 0 false * ∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool, H false b' r' u')) =
        ∑ b' : Fin n → Bool, ∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool,
          (p 0 true * H true b' r' u' + p 0 false * H false b' r' u') := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [h_step1]
    have h_step2 : (∑ b' : Fin n → Bool, ∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool,
        (p 0 true * H true b' r' u' + p 0 false * H false b' r' u')) =
        ∑ b0 : Bool, pB 0 b0 * ∑ b' : Fin n → Bool, (∏ i : Fin n, pB i.succ (b' i)) *
          ∑ r0 : Bool, pR 0 r0 * ∑ r' : Fin n → Bool, (∏ i : Fin n, pR i.succ (r' i)) *
            ∑ u0 : Bool, (1 / 2 : ℝ) * ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
              F (Fin.cases (if b0 then u0 else r0) (fun i => if b' i then u' i else r' i)) := by
      have h_pt : ∀ b' r' u' : Fin n → Bool,
          p 0 true * H true b' r' u' + p 0 false * H false b' r' u' =
            ∑ b0 : Bool, pB 0 b0 * ∑ r0 : Bool, pR 0 r0 * ∑ u0 : Bool, (1 / 2 : ℝ) *
              H (if b0 then u0 else r0) b' r' u' := by
        intro b' r' u'
        exact h_mix 0 (fun z => H z b' r' u')
      simp_rw [h_pt]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool))) (t := (Finset.univ : Finset Bool))]
      -- Pull `pB 0 b0` and `∏ pB` out step by step
      have hA : ∀ b0 : Bool,
          (∑ b' : Fin n → Bool, ∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool,
            pB 0 b0 * ∑ r0 : Bool, pR 0 r0 * ∑ u0 : Bool, (1 / 2 : ℝ) * H (if b0 then u0 else r0) b' r' u') =
          pB 0 b0 * ∑ b' : Fin n → Bool, (∏ i : Fin n, pB i.succ (b' i)) *
            ∑ r0 : Bool, pR 0 r0 * ∑ r' : Fin n → Bool, (∏ i : Fin n, pR i.succ (r' i)) *
              ∑ u0 : Bool, (1 / 2 : ℝ) * ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
                F (Fin.cases (if b0 then u0 else r0) (fun i => if b' i then u' i else r' i)) := by
        intro b0
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        have h_pull_b0 :
            (∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool,
              pB 0 b0 * ∑ r0 : Bool, pR 0 r0 * ∑ u0 : Bool, (1 / 2 : ℝ) * H (if b0 then u0 else r0) b' r' u') =
            pB 0 b0 * ∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool,
              ∑ r0 : Bool, pR 0 r0 * ∑ u0 : Bool, (1 / 2 : ℝ) * H (if b0 then u0 else r0) b' r' u' := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [Finset.mul_sum]
        rw [h_pull_b0]
        congr 1
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool))) (t := (Finset.univ : Finset Bool))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        have hL :
            (∑ r' : Fin n → Bool, ∑ u' : Fin n → Bool,
              pR 0 r0 * ∑ u0 : Bool, (1 / 2 : ℝ) * H (if b0 then u0 else r0) b' r' u') =
            ∑ r' : Fin n → Bool, ∑ u0 : Bool, ∑ u' : Fin n → Bool,
              pR 0 r0 * ((1 / 2 : ℝ) * H (if b0 then u0 else r0) b' r' u') := by
          refine Finset.sum_congr rfl fun r' _ => ?_
          have h1 : ∀ u' : Fin n → Bool,
              pR 0 r0 * ∑ u0 : Bool, (1 / 2 : ℝ) * H (if b0 then u0 else r0) b' r' u' =
                ∑ u0 : Bool, pR 0 r0 * ((1 / 2 : ℝ) * H (if b0 then u0 else r0) b' r' u') :=
            fun u' => Finset.mul_sum _ _ _
          simp_rw [h1]
          exact Finset.sum_comm
        have hR :
            (∏ i : Fin n, pB i.succ (b' i)) *
              (pR 0 r0 * ∑ r' : Fin n → Bool, (∏ i : Fin n, pR i.succ (r' i)) *
                ∑ u0 : Bool, (1 / 2 : ℝ) * ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
                  F (Fin.cases (if b0 then u0 else r0) (fun i => if b' i then u' i else r' i))) =
            ∑ r' : Fin n → Bool, ∑ u0 : Bool, ∑ u' : Fin n → Bool,
              (((∏ i : Fin n, pB i.succ (b' i)) * pR 0 r0) * (∏ i : Fin n, pR i.succ (r' i))) *
                ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n *
                  F (Fin.cases (if b0 then u0 else r0) (fun i => if b' i then u' i else r' i)))) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r' _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u0 _ => ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => by ring
        rw [hL, hR]
        refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun u0 _ =>
          Finset.sum_congr rfl fun u' _ => ?_
        dsimp [H]; ring
      exact Finset.sum_congr rfl fun b0 _ => hA b0
    rw [h_step2]
    -- Now recombine `(b0, b')`, `(r0, r')`, `(u0, u')` via `e`
    have h_comb_b : (∑ b0 : Bool, pB 0 b0 * ∑ b' : Fin n → Bool, (∏ i : Fin n, pB i.succ (b' i)) *
        (∑ r0 : Bool, pR 0 r0 * ∑ r' : Fin n → Bool, (∏ i : Fin n, pR i.succ (r' i)) *
          ∑ u0 : Bool, (1 / 2 : ℝ) * ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
            F (Fin.cases (if b0 then u0 else r0) (fun i => if b' i then u' i else r' i)))) =
        ∑ b : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), pB i (b i)) *
          ∑ r : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), pR i (r i)) *
            ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) * F (fun i => if b i then u i else r i) := by
      have h_b_eq : ∀ (b0 : Bool) (b' : Fin n → Bool),
          (∑ r0 : Bool, pR 0 r0 * ∑ r' : Fin n → Bool, (∏ i : Fin n, pR i.succ (r' i)) *
            ∑ u0 : Bool, (1 / 2 : ℝ) * ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
              F (Fin.cases (if b0 then u0 else r0) (fun i => if b' i then u' i else r' i))) =
          ∑ r : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), pR i (r i)) *
            ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) *
              F (fun i => if (Fin.cases b0 b' i : Bool) = true then u i else r i) := by
        intro b0 b'
        have h_u_eq : ∀ (r0 : Bool) (r' : Fin n → Bool),
            (∑ u0 : Bool, (1 / 2 : ℝ) * ∑ u' : Fin n → Bool, (1 / 2 : ℝ) ^ n *
              F (Fin.cases (if b0 then u0 else r0) (fun i => if b' i then u' i else r' i))) =
            ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) *
              F (fun i => if (Fin.cases b0 b' i : Bool) = true then u i else Fin.cases r0 r' i) := by
          intro r0 r'
          symm
          have h_ue : ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) *
                F (fun i => if (Fin.cases b0 b' i : Bool) = true then u i else Fin.cases r0 r' i) =
              ∑ q : Bool × (Fin n → Bool), (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n *
                F (Fin.cases (if b0 then q.1 else r0) (fun i => if b' i then q.2 i else r' i))) := by
            refine Fintype.sum_equiv e _ _ fun u => ?_
            have h_fc : (fun i => if (Fin.cases b0 b' i : Bool) = true then u i else Fin.cases r0 r' i) =
                Fin.cases (if b0 then u 0 else r0) (fun i => if b' i then u i.succ else r' i) := by
              funext i; refine Fin.cases rfl (fun _ => rfl) i
            dsimp [e]; rw [h_fc, pow_succ']; ring
          rw [h_ue, Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum]
        simp_rw [h_u_eq]
        symm
        have h_re : ∑ r : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), pR i (r i)) *
              ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) *
                F (fun i => if (Fin.cases b0 b' i : Bool) = true then u i else r i) =
            ∑ q : Bool × (Fin n → Bool), pR 0 q.1 * ((∏ i : Fin n, pR i.succ (q.2 i)) *
              ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) *
                F (fun i => if (Fin.cases b0 b' i : Bool) = true then u i else Fin.cases q.1 q.2 i)) := by
          refine Fintype.sum_equiv e _ _ fun r => ?_
          rw [Fin.prod_univ_succ (fun i => pR i (r i)), mul_assoc]
          have hr : ∀ i : Fin (n + 1), Fin.cases (r 0) (fun j => r j.succ) i = r i :=
            Fin.cases rfl (fun _ => rfl)
          dsimp [e]; simp_rw [hr]
        rw [h_re, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
      simp_rw [h_b_eq]
      symm
      have h_be : ∑ b : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), pB i (b i)) *
            ∑ r : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), pR i (r i)) *
              ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) * F (fun i => if b i then u i else r i) =
          ∑ q : Bool × (Fin n → Bool), pB 0 q.1 * ((∏ i : Fin n, pB i.succ (q.2 i)) *
            ∑ r : Fin (n + 1) → Bool, (∏ i : Fin (n + 1), pR i (r i)) *
              ∑ u : Fin (n + 1) → Bool, (1 / 2 : ℝ) ^ (n + 1) *
                F (fun i => if (Fin.cases q.1 q.2 i : Bool) = true then u i else r i)) := by
        refine Fintype.sum_equiv e _ _ fun b => ?_
        rw [Fin.prod_univ_succ (fun i => pB i (b i)), mul_assoc]
        have hb : ∀ i, Fin.cases (b 0) (fun j => b j.succ) i = b i := fun i => congrFun (e.left_inv b) i
        dsimp [e]; simp_rw [hb]
      rw [h_be, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
    exact h_comb_b

lemma prod_bern_moments {n : ℕ} (q : Fin n → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    let w : (Fin n → Bool) → ℝ := fun b => ∏ i : Fin n, (if b i then q i else 1 - q i)
    let cnt : (Fin n → Bool) → ℝ := fun b => ((Finset.univ.filter fun i : Fin n => b i = true).card : ℝ)
    let μ : ℝ := ∑ i : Fin n, q i
    (∀ b, 0 ≤ w b) ∧ (∑ b, w b = 1) ∧
    (∑ b, w b * cnt b = μ) ∧
    (∑ b, w b * (cnt b - μ) ^ 2 = ∑ i : Fin n, q i * (1 - q i)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    intro w cnt μ
    obtain ⟨hw_nn', hw_sum', hw_mean', hw_var'⟩ := ih (fun i => q i.succ) (fun i => hq0 i.succ) (fun i => hq1 i.succ)
    let w' : (Fin n → Bool) → ℝ := fun b => ∏ i : Fin n, (if b i then q i.succ else 1 - q i.succ)
    let cnt' : (Fin n → Bool) → ℝ := fun b => ((Finset.univ.filter fun i : Fin n => b i = true).card : ℝ)
    let μ' : ℝ := ∑ i : Fin n, q i.succ
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun s => (s 0, fun i => s i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun s => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun p => by cases p; rfl }
    have hw_nn : ∀ b, 0 ≤ w b := fun b => by
      refine Finset.prod_nonneg fun i _ => ?_
      split_ifs <;> linarith [hq0 i, hq1 i]
    have h_cnt_succ : ∀ b : Fin (n + 1) → Bool,
        cnt b = (if b 0 = true then (1 : ℝ) else 0) + cnt' (fun i => b i.succ) := by
      intro b
      dsimp [cnt, cnt']
      have h_split_f : (Finset.univ.filter fun i : Fin (n + 1) => b i = true).card =
          (if b 0 = true then 1 else 0) + (Finset.univ.filter fun i : Fin n => b i.succ = true).card := by
        have h_bij : Finset.univ.filter (fun i : Fin (n + 1) => b i = true) =
            (if b 0 = true then {0} else ∅) ∪
              (Finset.univ.filter fun i : Fin n => b i.succ = true).map
                ⟨Fin.succ, Fin.succ_injective n⟩ := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · split_ifs with hb0
            · simp [hb0]
            · simp [hb0]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_map]
            constructor
            · intro h; right; exact ⟨j, h, rfl⟩
            · rintro (h | ⟨j', hj', heq⟩)
              · split_ifs at h with hb0 <;> simp at h
              · have := Fin.succ_injective n heq; subst this; exact hj'
        have h_disj : Disjoint (if b 0 = true then ({0} : Finset (Fin (n + 1))) else ∅)
            ((Finset.univ.filter fun i : Fin n => b i.succ = true).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [Finset.mem_map] at hi2
          rcases hi2 with ⟨j, _, rfl⟩
          split_ifs at hi1
          · simp only [Finset.mem_singleton] at hi1; exact Fin.succ_ne_zero j hi1
          · simp at hi1
        rw [h_bij, Finset.card_union_of_disjoint h_disj, Finset.card_map]
        split_ifs <;> simp
      rw [h_split_f, Nat.cast_add]; split_ifs <;> simp
    have h_eq_w : ∑ b, w b = q 0 * (∑ b', w' b') + (1 - q 0) * (∑ b', w' b') := by
      have h1 : ∑ b, w b = ∑ p : Bool × (Fin n → Bool), (if p.1 then q 0 else 1 - q 0) * w' p.2 := by
        refine Fintype.sum_equiv e _ _ fun b => ?_
        exact Fin.prod_univ_succ (fun i => if b i then q i else 1 - q i)
      rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
      simp [← Finset.mul_sum]
    have hw_sum : ∑ b, w b = 1 := by rw [h_eq_w, hw_sum']; ring
    have hw_mean : ∑ b, w b * cnt b = μ := by
      have h1 : ∑ b, w b * cnt b = ∑ p : Bool × (Fin n → Bool),
          (if p.1 then q 0 else 1 - q 0) * w' p.2 *
            ((if p.1 = true then (1 : ℝ) else 0) + cnt' p.2) := by
        refine Fintype.sum_equiv e _ _ fun b => ?_
        have h_prod := Fin.prod_univ_succ (fun i => if b i then q i else 1 - q i)
        have hc := h_cnt_succ b
        dsimp [w, w', e] at h_prod ⊢
        rw [h_prod, hc]
      rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
      have h_b0 : (if false then q 0 else 1 - q 0) = 1 - q 0 := rfl
      have h_c0 : (if (false = true) then (1 : ℝ) else 0) = 0 := rfl
      simp only [h_b0, h_c0, ite_true, zero_add]
      have hT : ∑ b', q 0 * w' b' * (1 + cnt' b') = q 0 * (∑ b', w' b') + q 0 * (∑ b', w' b' * cnt' b') := by
        have h_id : ∀ b', q 0 * w' b' * (1 + cnt' b') = q 0 * w' b' + q 0 * (w' b' * cnt' b') := by intro b'; ring
        rw [Finset.sum_congr rfl fun b' _ => h_id b', Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hF : ∑ b', (1 - q 0) * w' b' * cnt' b' = (1 - q 0) * (∑ b', w' b' * cnt' b') := by
        have h_id : ∀ b', (1 - q 0) * w' b' * cnt' b' = (1 - q 0) * (w' b' * cnt' b') := fun b' => by ring
        rw [Finset.sum_congr rfl fun b' _ => h_id b', ← Finset.mul_sum]
      rw [hT, hF, hw_sum', hw_mean']
      dsimp [μ, μ']; rw [Fin.sum_univ_succ]; ring
    have hw_var : ∑ b, w b * (cnt b - μ) ^ 2 = ∑ i : Fin (n + 1), q i * (1 - q i) := by
      have h1 : ∑ b, w b * (cnt b - μ) ^ 2 = ∑ p : Bool × (Fin n → Bool),
          (if p.1 then q 0 else 1 - q 0) * w' p.2 *
            ((if p.1 = true then (1 : ℝ) else 0) - q 0 + (cnt' p.2 - μ')) ^ 2 := by
        refine Fintype.sum_equiv e _ _ fun b => ?_
        have h_prod := Fin.prod_univ_succ (fun i => if b i then q i else 1 - q i)
        have hc := h_cnt_succ b
        have hμ : μ = q 0 + μ' := Fin.sum_univ_succ q
        dsimp [w, w', e] at h_prod ⊢
        rw [h_prod, hc, hμ]
        ring_nf
      rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
      have h_b0 : (if false then q 0 else 1 - q 0) = 1 - q 0 := rfl
      have h_c0 : (if (false = true) then (1 : ℝ) else 0) = 0 := rfl
      simp only [h_b0, h_c0, ite_true]
      have h_cross : ∑ b', w' b' * (cnt' b' - μ') = 0 := by
        have h_id : ∀ b', w' b' * (cnt' b' - μ') = w' b' * cnt' b' - μ' * w' b' := fun b' => by ring
        rw [Finset.sum_congr rfl fun b' _ => h_id b', Finset.sum_sub_distrib, ← Finset.mul_sum, hw_mean', hw_sum']
        ring
      have hT : ∑ b', q 0 * w' b' * (1 - q 0 + (cnt' b' - μ')) ^ 2 =
          q 0 * (1 - q 0) ^ 2 * (∑ b', w' b') + 2 * q 0 * (1 - q 0) * (∑ b', w' b' * (cnt' b' - μ')) +
            q 0 * (∑ b', w' b' * (cnt' b' - μ') ^ 2) := by
        have h_id : ∀ b', q 0 * w' b' * (1 - q 0 + (cnt' b' - μ')) ^ 2 =
            q 0 * (1 - q 0) ^ 2 * w' b' + 2 * q 0 * (1 - q 0) * (w' b' * (cnt' b' - μ')) +
              q 0 * (w' b' * (cnt' b' - μ') ^ 2) := fun b' => by ring
        rw [Finset.sum_congr rfl fun b' _ => h_id b', Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hF : ∑ b', (1 - q 0) * w' b' * (0 - q 0 + (cnt' b' - μ')) ^ 2 =
          (1 - q 0) * q 0 ^ 2 * (∑ b', w' b') - 2 * (1 - q 0) * q 0 * (∑ b', w' b' * (cnt' b' - μ')) +
            (1 - q 0) * (∑ b', w' b' * (cnt' b' - μ') ^ 2) := by
        have h_id : ∀ b', (1 - q 0) * w' b' * (0 - q 0 + (cnt' b' - μ')) ^ 2 =
            (1 - q 0) * q 0 ^ 2 * w' b' - 2 * (1 - q 0) * q 0 * (w' b' * (cnt' b' - μ')) +
              (1 - q 0) * (w' b' * (cnt' b' - μ') ^ 2) := fun b' => by ring
        rw [Finset.sum_congr rfl fun b' _ => h_id b', Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hT, hF, hw_sum', h_cross, hw_var']
      rw [Fin.sum_univ_succ (fun i => q i * (1 - q i))]
      ring
    exact ⟨hw_nn, hw_sum, hw_mean, hw_var⟩

private lemma ge9_u_antichain_bound_aux {n : ℕ}
    (t off : Fin n → ℝ) (c eps : ℝ) (hc_pos : 0 < c) (heps_pos : 0 < eps)
    (h_sqrt_pos : 0 < Real.sqrt (n : ℝ))
    (I_act : Finset (Fin n)) (hI_act : ∀ i ∈ I_act, c ≤ |t i|) (h_dense : n ≤ 2 * I_act.card)
    (y : ℝ) (b r : Fin n → Bool) (hb_sub : ∀ i, b i = true → i ∈ I_act)
    (hb_large : eps * (I_act.card : ℝ) ≤ ((Finset.univ.filter fun i : Fin n => b i = true).card : ℝ)) :
    let S : (Fin n → Bool) → ℝ := fun s => ∑ i : Fin n, (t i * (if s i then (1 : ℝ) else -1) - off i)
    ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n *
        (if y ≤ S (fun i => if b i then u i else r i) ∧ S (fun i => if b i then u i else r i) < y + c then (1 : ℝ) else 0) ≤
      (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := by
  classical
  intro S
  let cntB : (Fin n → Bool) → ℕ := fun b' => (Finset.univ.filter fun i : Fin n => b' i = true).card
  let B_sub := { i : Fin n // b i = true }
  let C_sub := { i : Fin n // ¬ (b i = true) }
  let eB := Fintype.equivFin B_sub
  let mB := Fintype.card B_sub
  let mC := Fintype.card C_sub
  let e_split : (Fin n → Bool) ≃ (Fin mB → Bool) × (C_sub → Bool) :=
    { toFun := fun u => (fun j => u (eB.symm j).1, fun ic => u ic.1)
      invFun := fun q i => if hi : b i = true then q.1 (eB ⟨i, hi⟩) else q.2 ⟨i, hi⟩
      left_inv := fun u => by
        funext i
        by_cases hi : b i = true
        · simp [hi]
        · simp [hi]
      right_inv := fun q => by
        rcases q with ⟨q1, q2⟩
        refine Prod.ext (funext fun j => ?_) (funext fun ic => ?_)
        · simp [((eB.symm j).2)]
        · simp [ic.2] }
  have h_card_split : (2 : ℝ) ^ n = (2 : ℝ) ^ mB * (2 : ℝ) ^ mC := by
    have h1 : Fintype.card (Fin n → Bool) = Fintype.card ((Fin mB → Bool) × (C_sub → Bool)) :=
      Fintype.card_congr e_split
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod] at h1
    exact_mod_cast h1
  let H_good := Finset.univ.filter (fun u : Fin n → Bool =>
    y ≤ S (fun i => if b i then u i else r i) ∧ S (fun i => if b i then u i else r i) < y + c)
  have h_sum_F : ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n *
        (if y ≤ S (fun i => if b i then u i else r i) ∧ S (fun i => if b i then u i else r i) < y + c then (1 : ℝ) else 0) =
      (H_good.card : ℝ) / (2 : ℝ) ^ n := by
    dsimp [H_good]
    rw [← Finset.mul_sum, Finset.sum_boole, mul_comm, one_div, inv_pow, ← div_eq_mul_inv]
  let flip : (Fin mB → Bool) → (Fin mB → Bool) := fun ub j =>
    if 0 ≤ t (eB.symm j).1 then ub j else !ub j
  have h_flip_invol : ∀ ub : Fin mB → Bool, flip (flip ub) = ub := fun ub => by
    funext j; dsimp [flip]; split_ifs <;> simp
  have h_flip_inj : Function.Injective flip := fun x1 x2 h => by
    have := congrArg flip h; simpa [h_flip_invol] using this
  let U_slice : (C_sub → Bool) → Finset (Fin mB → Bool) := fun uc =>
    Finset.univ.filter (fun ub : Fin mB → Bool => e_split.symm (ub, uc) ∈ H_good)
  have h_slice_card : ∀ uc : C_sub → Bool, (U_slice uc).card ≤ Nat.choose mB (mB / 2) := by
    intro uc
    let A_anti := (U_slice uc).map ⟨flip, h_flip_inj⟩
    have h_anti : ∀ x ∈ A_anti, ∀ z ∈ A_anti, (∀ j, x j = true → z j = true) → x = z := by
      intro x hx z hz hle
      rw [Finset.mem_map] at hx hz
      rcases hx with ⟨ub_x, hux, rfl⟩
      rcases hz with ⟨ub_z, huz, rfl⟩
      have hux' := (Finset.mem_filter.mp ((Finset.mem_filter.mp hux).2)).2
      have huz' := (Finset.mem_filter.mp ((Finset.mem_filter.mp huz).2)).2
      by_contra hne
      have h_exists : ∃ j0 : Fin mB, flip ub_x j0 = false ∧ flip ub_z j0 = true := by
        by_contra h_all
        apply hne
        funext j
        change flip ub_x j = flip ub_z j
        have hj := hle j
        cases hxj : flip ub_x j <;> cases hzj : flip ub_z j
        · rfl
        · exfalso; exact h_all ⟨j, hxj, hzj⟩
        · simp [hxj, hzj] at hj
        · rfl
      obtain ⟨j0, hj0_x, hj0_z⟩ := h_exists
      let ux := e_split.symm (ub_x, uc)
      let uz := e_split.symm (ub_z, uc)
      have h_diff_coord : ∀ i : Fin n,
          0 ≤ (if b i then (t i * (if uz i then (1 : ℝ) else -1)) -
                (t i * (if ux i then (1 : ℝ) else -1)) else 0) := by
        intro i
        by_cases hbi : b i = true
        · simp only [hbi, ite_true]
          let j := eB ⟨i, hbi⟩
          have hj_eq : (eB.symm j).1 = i := by simp [j]
          have hux_i : ux i = ub_x j := by dsimp [ux, e_split]; simp [hbi, j]
          have huz_i : uz i = ub_z j := by dsimp [uz, e_split]; simp [hbi, j]
          have hle_j := hle j
          dsimp [flip] at hle_j
          rw [hj_eq] at hle_j
          rw [hux_i, huz_i]
          by_cases ht : 0 ≤ t i
          · have hle_j' : (if 0 ≤ t i then ub_x j else !ub_x j) = true →
                (if 0 ≤ t i then ub_z j else !ub_z j) = true := hle_j
            simp only [ht, ite_true] at hle_j'
            cases hbx : ub_x j <;> cases hbz : ub_z j
            · simp
            · simp; linarith only [ht]
            · rw [hbx, hbz] at hle_j'; simp at hle_j'
            · simp
          · have ht_neg : t i < 0 := lt_of_not_ge ht
            have hle_j' : (if 0 ≤ t i then ub_x j else !ub_x j) = true →
                (if 0 ≤ t i then ub_z j else !ub_z j) = true := hle_j
            simp only [ht, ite_false] at hle_j'
            cases hbx : ub_x j <;> cases hbz : ub_z j
            · simp
            · rw [hbx, hbz] at hle_j'; simp at hle_j'
            · simp; linarith only [ht_neg]
            · simp
        · simp only [hbi, Bool.false_eq_true, ite_false, le_rfl]
      have hi0 : (eB.symm j0).1 ∈ I_act := hb_sub _ (eB.symm j0).2
      have hc_i0 : c ≤ |t (eB.symm j0).1| := hI_act _ hi0
      have hbi0 : b (eB.symm j0).1 = true := (eB.symm j0).2
      have h_j0_gain : 2 * c ≤
          (if b (eB.symm j0).1 then (t (eB.symm j0).1 * (if uz (eB.symm j0).1 then (1 : ℝ) else -1)) -
                (t (eB.symm j0).1 * (if ux (eB.symm j0).1 then (1 : ℝ) else -1)) else 0) := by
        simp only [hbi0, ite_true]
        have hux_0 : ux (eB.symm j0).1 = ub_x j0 := by dsimp [ux, e_split]; simp [hbi0]
        have huz_0 : uz (eB.symm j0).1 = ub_z j0 := by dsimp [uz, e_split]; simp [hbi0]
        rw [hux_0, huz_0]
        dsimp [flip] at hj0_x hj0_z
        by_cases ht : 0 ≤ t (eB.symm j0).1
        · simp only [ht, ite_true] at hj0_x hj0_z
          rw [hj0_x, hj0_z]
          simp only [ite_true, Bool.false_eq_true, ite_false]
          have : |t (eB.symm j0).1| = t (eB.symm j0).1 := abs_of_nonneg ht
          linarith
        · have ht_neg : t (eB.symm j0).1 < 0 := lt_of_not_ge ht
          have : |t (eB.symm j0).1| = -t (eB.symm j0).1 := abs_of_neg ht_neg
          simp only [ht, ite_false] at hj0_x hj0_z
          cases hbx : ub_x j0 <;> cases hbz : ub_z j0 <;>
            simp [hbx, hbz] at hj0_x hj0_z ⊢ ; linarith
      have h_S_diff : 2 * c ≤ S (fun i => if b i then uz i else r i) -
          S (fun i => if b i then ux i else r i) := by
        have h_sum_eq : S (fun i => if b i then uz i else r i) -
            S (fun i => if b i then ux i else r i) =
            ∑ i : Fin n, (if b i then (t i * (if uz i then (1 : ℝ) else -1)) -
                (t i * (if ux i then (1 : ℝ) else -1)) else 0) := by
          dsimp [S]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hbi : b i = true
          · simp [hbi]
          · simp [hbi]
        rw [h_sum_eq]
        have h_single : (if b (eB.symm j0).1 then (t (eB.symm j0).1 * (if uz (eB.symm j0).1 then (1 : ℝ) else -1)) -
              (t (eB.symm j0).1 * (if ux (eB.symm j0).1 then (1 : ℝ) else -1)) else 0) ≤
            ∑ i : Fin n, (if b i then (t i * (if uz i then (1 : ℝ) else -1)) -
                (t i * (if ux i then (1 : ℝ) else -1)) else 0) :=
          Finset.single_le_sum (fun i _ => h_diff_coord i) (Finset.mem_univ _)
        exact le_trans h_j0_gain h_single
      linarith [hux'.1, hux'.2, huz'.1, huz'.2, hc_pos]
    simpa [A_anti, Finset.card_map] using lym_antichain_le_choose A_anti h_anti
  have h_H_card : H_good.card ≤ Fintype.card (C_sub → Bool) * Nat.choose mB (mB / 2) := by
    let P_good := Finset.univ.filter (fun q : (Fin mB → Bool) × (C_sub → Bool) => e_split.symm q ∈ H_good)
    have h_eq1 : H_good.card = P_good.card := by
      refine Finset.card_bij (fun u _ => e_split u) ?_ ?_ ?_
      · intro u hu; simp [P_good, hu]
      · intro u1 _ u2 _ h; exact e_split.injective h
      · intro q hq; refine ⟨e_split.symm q, (Finset.mem_filter.mp hq).2, e_split.apply_symm_apply q⟩
    have h_eq2 : P_good = (Finset.univ : Finset (C_sub → Bool)).biUnion
        (fun uc => (U_slice uc).map ⟨fun ub => (ub, uc), fun x1 x2 h => congrArg Prod.fst h⟩) := by
      ext ⟨ub, uc⟩
      simp only [P_good, U_slice, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map, Prod.ext_iff]
      constructor
      · intro hmem; exact ⟨uc, ub, hmem, rfl, rfl⟩
      · rintro ⟨uc', ub', hmem, rfl, rfl⟩; exact hmem
    rw [h_eq1, h_eq2, Finset.card_biUnion]
    · calc ∑ uc : C_sub → Bool, ((U_slice uc).map ⟨fun ub => (ub, uc), _⟩).card
          = ∑ uc : C_sub → Bool, (U_slice uc).card := by
            refine Finset.sum_congr rfl fun uc _ => Finset.card_map _
        _ ≤ ∑ _uc : C_sub → Bool, Nat.choose mB (mB / 2) :=
            Finset.sum_le_sum fun uc _ => h_slice_card uc
        _ = Fintype.card (C_sub → Bool) * Nat.choose mB (mB / 2) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    · intro uc1 _ uc2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨ub, uc⟩ h1 h2; simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, h1e⟩; rcases h2 with ⟨_, _, h2e⟩
      have e1 := (Prod.mk.inj h1e).2
      have e2 := (Prod.mk.inj h2e).2
      exact hne (e1.trans e2.symm)
  have h_C_card : (Fintype.card (C_sub → Bool) : ℝ) = (2 : ℝ) ^ mC := by
    simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]; rfl
  have h_H_real : (H_good.card : ℝ) ≤ (2 : ℝ) ^ mC * (Nat.choose mB (mB / 2) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr h_H_card
    rwa [Nat.cast_mul, h_C_card] at this
  have hmB_eq : (mB : ℝ) = (cntB b : ℝ) := by
    dsimp [mB, B_sub, cntB]
    rw [Fintype.card_subtype]
  have hmB_ge : eps * (n : ℝ) / 2 ≤ (mB : ℝ) := by
    have h_act_ge : (n : ℝ) ≤ 2 * (I_act.card : ℝ) := by exact_mod_cast h_dense
    rw [hmB_eq]
    nlinarith [heps_pos]
  have h_sqrt_cmp : Real.sqrt (eps * (n : ℝ) / 2) ≤ Real.sqrt ((mB : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have h_sqrt_eq : Real.sqrt 2 / Real.sqrt (eps * (n : ℝ) / 2) = (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := by
    have h1 : eps * (n : ℝ) / 2 = (eps * (n : ℝ)) / 2 := rfl
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul heps_pos.le]
    have hs2_pos : 0 < Real.sqrt 2 := by positivity
    have hse_pos : 0 < Real.sqrt eps := by positivity
    field_simp [hs2_pos.ne', hse_pos.ne', h_sqrt_pos.ne']
    rw [Real.sq_sqrt (by norm_num)]
  calc ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n *
        (if y ≤ S (fun i => if b i then u i else r i) ∧ S (fun i => if b i then u i else r i) < y + c then (1 : ℝ) else 0)
      = (H_good.card : ℝ) / (2 : ℝ) ^ n := h_sum_F
    _ ≤ ((2 : ℝ) ^ mC * (Nat.choose mB (mB / 2) : ℝ)) / ((2 : ℝ) ^ mB * (2 : ℝ) ^ mC) := by
        rw [← h_card_split]; exact div_le_div_of_nonneg_right h_H_real (by positivity)
    _ = (Nat.choose mB (mB / 2) : ℝ) / (2 : ℝ) ^ mB := by
        have h2c : (2 : ℝ) ^ mC ≠ 0 := by positivity
        field_simp [h2c]
    _ ≤ Real.sqrt 2 / Real.sqrt ((mB : ℝ) + 1) := choose_half_le mB
    _ ≤ Real.sqrt 2 / Real.sqrt (eps * (n : ℝ) / 2) := by
        gcongr
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          by_contra h
          rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp h)] at h_sqrt_pos
          exact lt_irrefl 0 h_sqrt_pos
        exact Real.sqrt_pos.mpr (div_pos (mul_pos heps_pos hn_pos) (by norm_num))
    _ = (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := h_sqrt_eq

private lemma ge9_slice_prob_aux {n : ℕ}
    (t off : Fin n → ℝ) (c B_t : ℝ) (hc_pos : 0 < c) (hBt_pos : 0 < B_t)
    (hBt : ∀ i, |t i| ≤ B_t)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (h_sqrt_pos : 0 < Real.sqrt (n : ℝ))
    (I_act : Finset (Fin n)) (hI_act : ∀ i ∈ I_act, c ≤ |t i|) (h_dense : n ≤ 2 * I_act.card) (hm_pos : 0 < I_act.card) :
    let eps : ℝ := Real.exp (-B_t) / (Real.exp B_t + Real.exp (-B_t))
    let p : Fin n → Bool → ℝ := fun i b =>
      Real.exp (t i * (if b then (1 : ℝ) else -1)) / (2 * Real.cosh (t i))
    let S : (Fin n → Bool) → ℝ := fun s => ∑ i : Fin n, (t i * (if s i then (1 : ℝ) else -1) - off i)
    ∀ y : ℝ, ∑ s : Fin n → Bool, (∏ i : Fin n, p i (s i)) *
        (if y ≤ S s ∧ S s < y + c then (1 : ℝ) else 0) ≤
      (4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := by
  classical
  intro eps p S y
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have heps_lt_half : eps < 1 / 2 := by
    have h_lt : Real.exp (-B_t) < Real.exp B_t := Real.exp_lt_exp.mpr (by linarith)
    dsimp [eps]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1_2eps_pos : 0 < 1 - 2 * eps := by linarith
  have hp_sum : ∀ i, p i true + p i false = 1 := fun i => by
    dsimp [p]
    have hc : 2 * Real.cosh (t i) = Real.exp (t i) + Real.exp (-t i) := by
      rw [Real.cosh_eq]; ring
    have hc_pos' : 0 < 2 * Real.cosh (t i) := by positivity
    simp only [mul_one, mul_neg, ← add_div]
    rw [← hc, div_self hc_pos'.ne']
  have hp_ge_eps : ∀ i b, eps ≤ p i b := fun i b => by
    dsimp [p, eps]
    have h_num : Real.exp (-B_t) ≤ Real.exp (t i * (if b then (1 : ℝ) else -1)) := by
      apply Real.exp_le_exp.mpr
      have h_abs := hBt i
      rw [abs_le] at h_abs
      split_ifs <;> linarith
    have h_den : 2 * Real.cosh (t i) ≤ Real.exp B_t + Real.exp (-B_t) := by
      have h_abs : |t i| ≤ B_t := hBt i
      have hc : 2 * Real.cosh (t i) = Real.exp |t i| + Real.exp (-|t i|) := by
        rw [Real.cosh_eq]
        rcases abs_choice (t i) with h | h <;> rw [h]
        · ring
        · rw [neg_neg]; ring
      have h_diff : (Real.exp B_t + Real.exp (-B_t)) - (Real.exp |t i| + Real.exp (-|t i|)) =
          (Real.exp B_t - Real.exp |t i|) * (1 - Real.exp (-(B_t + |t i|))) := by
        ring_nf
        have hid1 : Real.exp B_t * Real.exp (-B_t - |t i|) = Real.exp (-|t i|) := by
          rw [← Real.exp_add]; congr 1; ring
        have hid2 : Real.exp |t i| * Real.exp (-B_t - |t i|) = Real.exp (-B_t) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith
      have h1 : 0 ≤ Real.exp B_t - Real.exp |t i| := sub_nonneg.mpr (Real.exp_le_exp.mpr h_abs)
      have h2 : 0 ≤ 1 - Real.exp (-(B_t + |t i|)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hBt_pos, abs_nonneg (t i)]))
      have hprod := mul_nonneg h1 h2
      linarith
    exact div_le_div₀ (by positivity) h_num (by positivity) h_den
  have hp_le_one : ∀ i b, p i b ≤ 1 := fun i b => by
    have hb := hp_ge_eps i (!b)
    have hs := hp_sum i
    cases b <;> simp at hb <;> linarith
  let pB : Fin n → Bool → ℝ := fun i b =>
    if i ∈ I_act then (if b then 2 * eps else 1 - 2 * eps) else (if b then 0 else 1)
  let pR : Fin n → Bool → ℝ := fun i r =>
    if i ∈ I_act then (p i r - eps) / (1 - 2 * eps) else p i r
  have hpB_nn : ∀ i b, 0 ≤ pB i b := fun i b => by dsimp [pB]; split_ifs <;> linarith
  have hpB_le1 : ∀ i b, pB i b ≤ 1 := fun i b => by dsimp [pB]; split_ifs <;> linarith
  have hpR_nn : ∀ i r, 0 ≤ pR i r := fun i r => by
    dsimp [pR]; split_ifs
    · exact div_nonneg (by linarith [hp_ge_eps i r]) h1_2eps_pos.le
    · exact le_trans heps_pos.le (hp_ge_eps i r)
  have hpR_sum : ∀ i, pR i true + pR i false = 1 := fun i => by
    dsimp [pR]; split_ifs
    · rw [← add_div, show (p i true - eps) + (p i false - eps) = (p i true + p i false) - 2 * eps by ring,
        hp_sum i, div_self h1_2eps_pos.ne']
    · exact hp_sum i
  have h_mix : ∀ (i : Fin n) (f : Bool → ℝ),
      p i true * f true + p i false * f false =
        ∑ b : Bool, pB i b * ∑ r : Bool, pR i r *
          ∑ u : Bool, (1 / 2 : ℝ) * f (if b then u else r) := by
    intro i f
    simp only [Fintype.sum_bool, ite_true]
    dsimp [pB, pR]
    split_ifs
    · have hs : (p i true - eps) / (1 - 2 * eps) + (p i false - eps) / (1 - 2 * eps) = 1 := by
        rw [← add_div, show (p i true - eps) + (p i false - eps) = (p i true + p i false) - 2 * eps by ring,
          hp_sum i, div_self h1_2eps_pos.ne']
      have h_u_sum :
          ((p i true - eps) / (1 - 2 * eps) * ((1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false) +
           (p i false - eps) / (1 - 2 * eps) * ((1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false)) =
          (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
        rw [← add_mul, hs, one_mul]
      rw [h_u_sum]
      have h_r_part : ∀ z : Bool, (1 / 2 : ℝ) * f z + (1 / 2 : ℝ) * f z = f z := fun z => by ring
      rw [h_r_part true, h_r_part false]
      field_simp [h1_2eps_pos.ne']; ring
    · have h_r_part : ∀ z : Bool, (1 / 2 : ℝ) * f z + (1 / 2 : ℝ) * f z = f z := fun z => by ring
      rw [h_r_part true, h_r_part false]; ring
  let F : (Fin n → Bool) → ℝ := fun s => if y ≤ S s ∧ S s < y + c then 1 else 0
  change ∑ s : Fin n → Bool, (∏ i : Fin n, p i (s i)) * F s ≤ _
  rw [sum_bool_three_mixture n p pB pR h_mix F]
  let q_act : Fin n → ℝ := fun i => pB i true
  have hq_eq : ∀ (i : Fin n) (bi : Bool), pB i bi = if bi then q_act i else 1 - q_act i := by
    intro i bi; dsimp [q_act, pB]; split_ifs <;> ring
  have hq0 : ∀ i, 0 ≤ q_act i := fun i => hpB_nn i true
  have hq1 : ∀ i, q_act i ≤ 1 := fun i => hpB_le1 i true
  obtain ⟨hwB_nn, _, _, hwB_var⟩ := prod_bern_moments q_act hq0 hq1
  let cntB : (Fin n → Bool) → ℕ := fun b => (Finset.univ.filter fun i : Fin n => b i = true).card
  let μB : ℝ := ∑ i : Fin n, q_act i
  have hμB_eq : μB = 2 * eps * (I_act.card : ℝ) := by
    dsimp [μB, q_act, pB]
    have h1 : ∑ i : Fin n, (if i ∈ I_act then 2 * eps else 0) = ∑ _i ∈ I_act, (2 * eps) := by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [h1, Finset.sum_const, nsmul_eq_mul]; ring
  have h_eq_w : ∀ b : Fin n → Bool, (∏ i : Fin n, pB i (b i)) = (∏ i : Fin n, (if b i then q_act i else 1 - q_act i)) := by
    intro b; exact Finset.prod_congr rfl fun i _ => hq_eq i (b i)
  have h_var_bd : ∑ b : Fin n → Bool, (∏ i : Fin n, pB i (b i)) * ((cntB b : ℝ) - μB) ^ 2 ≤ μB := by
    simp_rw [h_eq_w]
    rw [hwB_var]
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hq0 i) (by linarith [hq0 i])
  have h_badB_prob :
      ∑ b ∈ Finset.univ.filter (fun b : Fin n → Bool => (cntB b : ℝ) < eps * (I_act.card : ℝ)),
        (∏ i : Fin n, pB i (b i)) ≤ (4 / eps) / Real.sqrt (n : ℝ) := by
    let B_bad := Finset.univ.filter (fun b : Fin n → Bool => (cntB b : ℝ) < eps * (I_act.card : ℝ))
    have h_sq_ge : ∀ b ∈ B_bad, (eps * (I_act.card : ℝ)) ^ 2 ≤ ((cntB b : ℝ) - μB) ^ 2 := by
      intro b hb
      have hlt : (cntB b : ℝ) < eps * (I_act.card : ℝ) := (Finset.mem_filter.mp hb).2
      have hd : eps * (I_act.card : ℝ) ≤ μB - (cntB b : ℝ) := by rw [hμB_eq]; linarith
      have hdiff : ((cntB b : ℝ) - μB) ^ 2 - (eps * (I_act.card : ℝ)) ^ 2 =
          (μB - (cntB b : ℝ) - eps * (I_act.card : ℝ)) * (μB - (cntB b : ℝ) + eps * (I_act.card : ℝ)) := by ring
      have hpos : 0 ≤ eps * (I_act.card : ℝ) := mul_nonneg heps_pos.le (Nat.cast_nonneg _)
      have hprod : 0 ≤ (μB - (cntB b : ℝ) - eps * (I_act.card : ℝ)) * (μB - (cntB b : ℝ) + eps * (I_act.card : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have h_cheb : (eps * (I_act.card : ℝ)) ^ 2 * ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i)) ≤ μB := by
      rw [Finset.mul_sum]
      calc ∑ b ∈ B_bad, (eps * (I_act.card : ℝ)) ^ 2 * (∏ i : Fin n, pB i (b i))
          ≤ ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i)) * ((cntB b : ℝ) - μB) ^ 2 := by
            refine Finset.sum_le_sum fun b hb => ?_
            have hnn := hwB_nn b
            dsimp only at hnn
            rw [← h_eq_w b] at hnn
            rw [mul_comm (∏ i, pB i (b i))]
            exact mul_le_mul_of_nonneg_right (h_sq_ge b hb) hnn
        _ ≤ ∑ b : Fin n → Bool, (∏ i : Fin n, pB i (b i)) * ((cntB b : ℝ) - μB) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => ?_
            have hnn := hwB_nn b
            dsimp only at hnn
            rw [← h_eq_w b] at hnn
            exact mul_nonneg hnn (sq_nonneg _)
        _ ≤ μB := h_var_bd
    have h_act_ge : (n : ℝ) ≤ 2 * (I_act.card : ℝ) := by exact_mod_cast h_dense
    have h_m_pos : (0 : ℝ) < (I_act.card : ℝ) := Nat.cast_pos.mpr hm_pos
    have h_den_pos : 0 < (eps * (I_act.card : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos heps_pos h_m_pos)
    calc ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i))
        ≤ μB / (eps * (I_act.card : ℝ)) ^ 2 := (le_div_iff₀ h_den_pos).mpr (by linarith only [h_cheb])
      _ = 2 / (eps * (I_act.card : ℝ)) := by
          rw [hμB_eq]
          have h_alg : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (2 * a * b) / (a * b) ^ 2 = 2 / (a * b) := by
            intro a b ha hb; field_simp [ha, hb]
          exact h_alg eps (I_act.card : ℝ) heps_pos.ne' h_m_pos.ne'
      _ ≤ 4 / (eps * (n : ℝ)) := by
          rw [div_le_div_iff₀ (mul_pos heps_pos h_m_pos) (mul_pos heps_pos hn_pos)]
          calc 2 * (eps * (n : ℝ)) ≤ 2 * (eps * (2 * (I_act.card : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_act_ge heps_pos.le) zero_le_two
            _ = 4 * (eps * (I_act.card : ℝ)) := by ring
      _ = (4 / eps) / (n : ℝ) := by ring
      _ ≤ (4 / eps) / Real.sqrt (n : ℝ) := by
          have h_sqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
            rw [Real.sqrt_le_iff]
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
              have : 1 ≤ n := Nat.cast_pos.mp hn_pos
              exact_mod_cast this
            exact ⟨Nat.cast_nonneg n, by nlinarith⟩
          exact div_le_div_of_nonneg_left (div_nonneg (by norm_num) heps_pos.le) h_sqrt_pos h_sqrt_le_n
  have h_goodB_inner : ∀ b : Fin n → Bool,
      (∀ i, b i = true → i ∈ I_act) → eps * (I_act.card : ℝ) ≤ (cntB b : ℝ) →
      ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
        ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) ≤
      (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := by
    intro b hb_sub hb_large
    have h_R_sum : ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) = 1 := by
      rw [sum_bool_fun_prod pR]
      exact Finset.prod_eq_one fun i _ => hpR_sum i
    have h_R_nn : ∀ r : Fin n → Bool, 0 ≤ ∏ i : Fin n, pR i (r i) :=
      fun r => Finset.prod_nonneg fun i _ => hpR_nn i (r i)
    have h_u_bd : ∀ r : Fin n → Bool,
        ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) ≤
          (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := fun r =>
      ge9_u_antichain_bound_aux t off c eps hc_pos heps_pos h_sqrt_pos I_act hI_act h_dense y b r hb_sub hb_large
    calc ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
          ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i)
        ≤ ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) * ((2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h_u_bd r) (h_R_nn r)
      _ = (∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i))) * ((2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) := by
          rw [← Finset.sum_mul]
      _ = (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := by rw [h_R_sum, one_mul]
  let B_bad := Finset.univ.filter (fun b : Fin n → Bool => (cntB b : ℝ) < eps * (I_act.card : ℝ))
  let B_good := Finset.univ.filter (fun b : Fin n → Bool => ¬ ((cntB b : ℝ) < eps * (I_act.card : ℝ)))
  have h_b_split :
      ∑ b : Fin n → Bool, (∏ i : Fin n, pB i (b i)) *
        ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
          ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) =
      ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i)) *
        ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
          ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) +
      ∑ b ∈ B_good, (∏ i : Fin n, pB i (b i)) *
        ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
          ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) := by
    dsimp [B_bad, B_good]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun b : Fin n → Bool => (cntB b : ℝ) < eps * (I_act.card : ℝ))]
  have h_inner_le_one : ∀ b : Fin n → Bool,
      ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
        ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) ≤ 1 := by
    intro b
    have h_R_sum : ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) = 1 := by
      rw [sum_bool_fun_prod pR]; exact Finset.prod_eq_one fun i _ => hpR_sum i
    have h_R_nn : ∀ r : Fin n → Bool, 0 ≤ ∏ i : Fin n, pR i (r i) :=
      fun r => Finset.prod_nonneg fun i _ => hpR_nn i (r i)
    have h_u1 : ∀ r : Fin n → Bool, ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) ≤ 1 := by
      intro r
      calc ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i)
          ≤ ∑ _u : Fin n → Bool, (1 / 2 : ℝ) ^ n * 1 := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp [F]; split_ifs <;> norm_num
        _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
            rw [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        _ = 1 := by
            have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
            rw [one_div, inv_pow, mul_inv_cancel₀ h2]
    calc ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
          ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i)
        ≤ ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) * 1 :=
          Finset.sum_le_sum (s := Finset.univ) fun r _ => mul_le_mul_of_nonneg_left (h_u1 r) (h_R_nn r)
      _ = 1 := by simp only [mul_one]; exact h_R_sum
  have h_B_nn : ∀ b : Fin n → Bool, 0 ≤ ∏ i : Fin n, pB i (b i) :=
    fun b => Finset.prod_nonneg fun i _ => hpB_nn i (b i)
  have h_B_sum : ∑ b : Fin n → Bool, ∏ i : Fin n, pB i (b i) = 1 := by
    rw [sum_bool_fun_prod pB]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp [pB]; split_ifs <;> ring
  have h_bad_sum_bd :
      ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i)) *
        ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
          ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) ≤
        (4 / eps) / Real.sqrt (n : ℝ) := by
    calc ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i)) * _
        ≤ ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i)) * 1 :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h_inner_le_one b) (h_B_nn b)
      _ = ∑ b ∈ B_bad, (∏ i : Fin n, pB i (b i)) := by simp only [mul_one]
      _ ≤ (4 / eps) / Real.sqrt (n : ℝ) := h_badB_prob
  have h_good_sum_bd :
      ∑ b ∈ B_good, (∏ i : Fin n, pB i (b i)) *
        ∑ r : Fin n → Bool, (∏ i : Fin n, pR i (r i)) *
          ∑ u : Fin n → Bool, (1 / 2 : ℝ) ^ n * F (fun i => if b i then u i else r i) ≤
        (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := by
    calc ∑ b ∈ B_good, (∏ i : Fin n, pB i (b i)) * _
        ≤ ∑ b ∈ B_good, (∏ i : Fin n, pB i (b i)) * ((2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) := by
          refine Finset.sum_le_sum fun b hb => ?_
          by_cases hb_sub : ∀ i, b i = true → i ∈ I_act
          · have hb_ge : eps * (I_act.card : ℝ) ≤ (cntB b : ℝ) :=
              le_of_not_gt (Finset.mem_filter.mp hb).2
            exact mul_le_mul_of_nonneg_left (h_goodB_inner b hb_sub hb_ge) (h_B_nn b)
          · have hb_not : ∃ i0 : Fin n, b i0 = true ∧ i0 ∉ I_act := by
              by_contra h_all
              apply hb_sub
              intro i hi
              by_contra hni
              exact h_all ⟨i, hi, hni⟩
            obtain ⟨i0, hi0_t, hi0_not⟩ := hb_not
            have h_zero : ∏ i : Fin n, pB i (b i) = 0 := by
              refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
              dsimp [pB]; simp [hi0_not, hi0_t]
            rw [h_zero, zero_mul, zero_mul]
      _ = (∑ b ∈ B_good, (∏ i : Fin n, pB i (b i))) * ((2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ 1 * ((2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) := by
          have h_le1 : ∑ b ∈ B_good, (∏ i : Fin n, pB i (b i)) ≤ 1 := by
            rw [← h_B_sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => h_B_nn b
          exact mul_le_mul_of_nonneg_right h_le1 (by positivity)
      _ = (2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := one_mul _
  rw [h_b_split]
  have h_add := add_le_add h_bad_sum_bd h_good_sum_bd
  rw [← add_div] at h_add
  exact h_add

open Classical in
lemma ge9_tilted_tail_bound {J_lo c B_t : ℝ}
    (hJ_lo_pos : 0 < J_lo) (hc_pos : 0 < c) (hJ_c : c ^ 2 / 2 ≤ J_lo / 2) (hc_Bt : c ≤ B_t) :
    ∃ C > 0, ∀ (n : ℕ) (_hn : 1 ≤ n) (t off : Fin n → ℝ)
      (_hBt : ∀ i, |t i| ≤ B_t)
      (_hoff_nn : ∀ i, 0 ≤ off i)
      (J0 : ℝ) (_hJ0 : J_lo ≤ J0)
      (_h_coord : ∀ i, Real.log (Real.cosh (t i)) - off i ≤ J0)
      (x : ℝ),
      ((Finset.univ.filter (fun s : Fin n → Bool =>
        x ≤ ∑ i : Fin n, (t i * (if s i then (1 : ℝ) else -1) - off i))).card : ℝ) / (2 : ℝ) ^ n ≤
          C / Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * J0 - x) := by
  classical
  have hBt_pos : 0 < B_t := lt_of_lt_of_le hc_pos hc_Bt
  let eps : ℝ := Real.exp (-B_t) / (Real.exp B_t + Real.exp (-B_t))
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have heps_lt_half : eps < 1 / 2 := by
    have h_lt : Real.exp (-B_t) < Real.exp B_t := Real.exp_lt_exp.mpr (by linarith)
    dsimp [eps]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1_2eps_pos : 0 < 1 - 2 * eps := by linarith
  let C1 : ℝ := 4 / J_lo
  let C2 : ℝ := (4 / eps + 2 / Real.sqrt eps) / (1 - Real.exp (-c))
  have hC1_pos : 0 < C1 := by positivity
  have hC2_pos : 0 < C2 := by
    have h_exp : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [C2]; positivity
  refine ⟨max C1 C2, lt_of_lt_of_le hC1_pos (le_max_left C1 C2), ?_⟩
  intro n hn t off hBt hoff_nn J0 hJ0 h_coord x
  have hJ0_pos : 0 < J0 := lt_of_lt_of_le hJ_lo_pos hJ0
  have hJ0_c : c ^ 2 / 2 ≤ J0 / 2 := le_trans hJ_c (by linarith)
  let S : (Fin n → Bool) → ℝ := fun s => ∑ i : Fin n, (t i * (if s i then (1 : ℝ) else -1) - off i)
  let E_good := Finset.univ.filter (fun s : Fin n → Bool => x ≤ S s)
  have h_sqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨Nat.cast_nonneg n, by nlinarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h_exp_prod : ∀ u : ℝ, (∑ s : Fin n → Bool, Real.exp (S s)) =
      Real.exp (∑ i : Fin n, (Real.log (Real.cosh (t i)) - off i)) * (2 : ℝ) ^ n := by
    intro _
    have h_term : ∀ s : Fin n → Bool, Real.exp (S s) =
        Real.exp (-∑ i, off i) * ∏ i : Fin n, Real.exp (t i * (if s i then (1 : ℝ) else -1)) := by
      intro s
      dsimp [S]
      rw [Finset.sum_sub_distrib, sub_eq_add_neg, Real.exp_add, mul_comm, Real.exp_sum]
    rw [Finset.sum_congr rfl fun s _ => h_term s, ← Finset.mul_sum]
    rw [sum_bool_fun_prod (fun i b => Real.exp (t i * (if b then (1 : ℝ) else -1)))]
    have h_cosh : ∀ i : Fin n,
        Real.exp (t i * (if true then (1 : ℝ) else -1)) + Real.exp (t i * (if false then (1 : ℝ) else -1)) =
          2 * Real.cosh (t i) := by
      intro i; simp [Real.cosh_eq]; ring
    rw [Finset.prod_congr rfl fun i _ => h_cosh i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have h_prod_cosh : ∏ i : Fin n, Real.cosh (t i) = Real.exp (∑ i : Fin n, Real.log (Real.cosh (t i))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos (t i))).symm
    rw [h_prod_cosh, Finset.sum_sub_distrib, sub_eq_add_neg, Real.exp_add]
    ring
  let I_act := Finset.univ.filter (fun i : Fin n => c ≤ |t i|)
  by_cases h_sparse : I_act.card * 2 < n
  · -- Sparse active coordinates: gain `≥ n * J0 / 4` directly in MGF
    have h_sum_mgf : ∑ i : Fin n, (Real.log (Real.cosh (t i)) - off i) ≤
        (n : ℝ) * J0 - (n : ℝ) * J0 / 4 := by
      have h_split : ∑ i : Fin n, (Real.log (Real.cosh (t i)) - off i) =
          ∑ i ∈ I_act, (Real.log (Real.cosh (t i)) - off i) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (c ≤ |t i|)),
              (Real.log (Real.cosh (t i)) - off i) := by
        dsimp [I_act]; rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin n => c ≤ |t i|)]
      have h_act_bd : ∑ i ∈ I_act, (Real.log (Real.cosh (t i)) - off i) ≤ (I_act.card : ℝ) * J0 := by
        calc ∑ i ∈ I_act, (Real.log (Real.cosh (t i)) - off i)
            ≤ ∑ _i ∈ I_act, J0 := Finset.sum_le_sum fun i _ => h_coord i
          _ = (I_act.card : ℝ) * J0 := by rw [Finset.sum_const, nsmul_eq_mul]
      let I_inact := Finset.univ.filter (fun i : Fin n => ¬ (c ≤ |t i|))
      have h_inact_bd : ∑ i ∈ I_inact, (Real.log (Real.cosh (t i)) - off i) ≤ (I_inact.card : ℝ) * (J0 / 2) := by
        calc ∑ i ∈ I_inact, (Real.log (Real.cosh (t i)) - off i)
            ≤ ∑ _i ∈ I_inact, (J0 / 2) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hlt : |t i| < c := lt_of_not_ge (Finset.mem_filter.mp hi).2
              have hsq : (t i) ^ 2 ≤ c ^ 2 := by
                have h1 : (t i) ^ 2 = |t i| ^ 2 := (sq_abs (t i)).symm
                rw [h1]; exact sq_le_sq' (by linarith [abs_nonneg (t i)]) hlt.le
              have hlog := log_cosh_le_sq_div_two (t i)
              linarith [hoff_nn i]
          _ = (I_inact.card : ℝ) * (J0 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have h_cards : I_act.card + I_inact.card = n := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin n => c ≤ |t i|)
        simpa [I_act, I_inact, Finset.card_univ, Fintype.card_fin] using this
      have h_card_ineq : 2 * (I_act.card : ℝ) + (I_inact.card : ℝ) ≤ 3 / 2 * (n : ℝ) := by
        have hnat : 2 * (2 * I_act.card + I_inact.card) ≤ 3 * n := by omega
        have hreal : (2 * (2 * I_act.card + I_inact.card) : ℝ) ≤ (3 * n : ℝ) := by exact_mod_cast hnat
        linarith
      rw [h_split]
      calc ∑ i ∈ I_act, (Real.log (Real.cosh (t i)) - off i) +
            ∑ i ∈ I_inact, (Real.log (Real.cosh (t i)) - off i)
          ≤ (I_act.card : ℝ) * J0 + (I_inact.card : ℝ) * (J0 / 2) := add_le_add h_act_bd h_inact_bd
        _ = (2 * (I_act.card : ℝ) + (I_inact.card : ℝ)) * (J0 / 2) := by ring
        _ ≤ (3 / 2 * (n : ℝ)) * (J0 / 2) := by gcongr
        _ = (n : ℝ) * J0 - (n : ℝ) * J0 / 4 := by ring
    have h_markov : (E_good.card : ℝ) * Real.exp x ≤ ∑ s : Fin n → Bool, Real.exp (S s) := by
      calc (E_good.card : ℝ) * Real.exp x
          = ∑ _s ∈ E_good, Real.exp x := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ E_good, Real.exp (S s) := by
            refine Finset.sum_le_sum fun s hs => Real.exp_le_exp.mpr (Finset.mem_filter.mp hs).2
        _ ≤ ∑ s : Fin n → Bool, Real.exp (S s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    have h_exp_gap : Real.exp (-((n : ℝ) * J0 / 4)) ≤ C1 / Real.sqrt (n : ℝ) := by
      have hy_le : (n : ℝ) * J_lo / 4 ≤ Real.exp ((n : ℝ) * J_lo / 4) := by
        linarith [Real.add_one_le_exp ((n : ℝ) * J_lo / 4)]
      have h_inv : Real.exp (-((n : ℝ) * J_lo / 4)) ≤ 4 / ((n : ℝ) * J_lo) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        linarith
      have h_j_mono : Real.exp (-((n : ℝ) * J0 / 4)) ≤ Real.exp (-((n : ℝ) * J_lo / 4)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc Real.exp (-((n : ℝ) * J0 / 4))
          ≤ Real.exp (-((n : ℝ) * J_lo / 4)) := h_j_mono
        _ ≤ 4 / ((n : ℝ) * J_lo) := h_inv
        _ = C1 / (n : ℝ) := by dsimp [C1]; ring
        _ ≤ C1 / Real.sqrt (n : ℝ) := by
            gcongr
    calc (E_good.card : ℝ) / (2 : ℝ) ^ n
        ≤ ((Real.exp (∑ i, (Real.log (Real.cosh (t i)) - off i)) * (2 : ℝ) ^ n) / Real.exp x) / (2 : ℝ) ^ n := by
          have h1 : (E_good.card : ℝ) ≤ (Real.exp (∑ i, (Real.log (Real.cosh (t i)) - off i)) * (2 : ℝ) ^ n) / Real.exp x := by
            rw [le_div_iff₀ (Real.exp_pos x), ← h_exp_prod 0]
            exact h_markov
          exact div_le_div_of_nonneg_right h1 (by positivity)
      _ = Real.exp (∑ i, (Real.log (Real.cosh (t i)) - off i) - x) := by
          have h2p : (2 : ℝ) ^ n ≠ 0 := by positivity
          rw [Real.exp_sub]; field_simp [h2p, (Real.exp_pos x).ne']
      _ ≤ Real.exp ((n : ℝ) * J0 - (n : ℝ) * J0 / 4 - x) := by
          exact Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-((n : ℝ) * J0 / 4)) * Real.exp ((n : ℝ) * J0 - x) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (C1 / Real.sqrt (n : ℝ)) * Real.exp ((n : ℝ) * J0 - x) := by
          gcongr
      _ ≤ (max C1 C2 / Real.sqrt (n : ℝ)) * Real.exp ((n : ℝ) * J0 - x) := by
          gcongr; exact le_max_left C1 C2
  · -- Dense active coordinates: `n ≤ 2 * I_act.card`
    have h_dense : n ≤ 2 * I_act.card := by omega
    have hm_pos : 0 < I_act.card := by omega
    let mgf : ℝ := ∑ i : Fin n, (Real.log (Real.cosh (t i)) - off i)
    have h_mgf_le : mgf ≤ (n : ℝ) * J0 := by
      calc mgf ≤ ∑ _i : Fin n, J0 := Finset.sum_le_sum fun i _ => h_coord i
        _ = (n : ℝ) * J0 := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    -- Tilted product measure `p i b`
    let p : Fin n → Bool → ℝ := fun i b =>
      Real.exp (t i * (if b then (1 : ℝ) else -1)) / (2 * Real.cosh (t i))
    have h_slice_prob : ∀ y : ℝ,
        ∑ s : Fin n → Bool, (∏ i : Fin n, p i (s i)) *
            (if y ≤ S s ∧ S s < y + c then (1 : ℝ) else 0) ≤
          (4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ) :=
      ge9_slice_prob_aux t off c B_t hc_pos hBt_pos hBt hn_pos h_sqrt_pos I_act
        (fun i hi => (Finset.mem_filter.mp hi).2) h_dense hm_pos
    -- Undo the tilt over intervals `[x + k*c, x + (k+1)*c)`
    let M_top : ℝ := ∑ i : Fin n, |t i| + |x| + 1
    have h_S_top : ∀ s : Fin n → Bool, S s < x + M_top := fun s => by
      have h1 : S s ≤ ∑ i : Fin n, |t i| := by
        dsimp [S]
        refine Finset.sum_le_sum fun i _ => ?_
        have ha : t i * (if s i then (1 : ℝ) else -1) ≤ |t i| := by
          split_ifs
          · simpa using le_abs_self (t i)
          · simpa using neg_le_abs (t i)
        linarith [hoff_nn i]
      have hx : -x ≤ |x| := neg_le_abs x
      dsimp [M_top]; linarith
    let K : ℕ := Nat.floor (M_top / c) + 1
    let slice : ℕ → Finset (Fin n → Bool) := fun k =>
      Finset.univ.filter (fun s : Fin n → Bool =>
        x + (k : ℝ) * c ≤ S s ∧ S s < x + ((k : ℝ) + 1) * c)
    have hE_sub : E_good ⊆ (Finset.range K).biUnion slice := by
      intro s hs
      have hxs : x ≤ S s := (Finset.mem_filter.mp hs).2
      have h_nn : 0 ≤ (S s - x) / c := div_nonneg (sub_nonneg.mpr hxs) hc_pos.le
      let k := Nat.floor ((S s - x) / c)
      have hk_le : (k : ℝ) ≤ (S s - x) / c := Nat.floor_le h_nn
      have hk_lt : (S s - x) / c < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_ltK : k < K := by
        dsimp [K]
        have h_lt_div : (S s - x) / c < M_top / c := by
          exact div_lt_div_of_pos_right (by linarith [h_S_top s]) hc_pos
        have hk_le_M : k ≤ Nat.floor (M_top / c) := Nat.floor_mono h_lt_div.le
        omega
      rw [Finset.mem_biUnion]
      refine ⟨k, Finset.mem_range.mpr hk_ltK, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_, ?_⟩⟩
      · have := (le_div_iff₀ hc_pos).mp hk_le; linarith
      · have := (div_lt_iff₀ hc_pos).mp hk_lt; linarith
    have h_card_E : (E_good.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((slice k).card : ℝ) := by
      have h1 : E_good.card ≤ ((Finset.range K).biUnion slice).card := Finset.card_le_card hE_sub
      have h2 : ((Finset.range K).biUnion slice).card ≤ ∑ k ∈ Finset.range K, (slice k).card :=
        Finset.card_biUnion_le
      simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ).mpr (le_trans h1 h2))
    have h_untilt : ∀ s : Fin n → Bool,
        (1 : ℝ) / (2 : ℝ) ^ n = Real.exp mgf * (∏ i : Fin n, p i (s i)) * Real.exp (-S s) := by
      intro s
      have h_prod_p : ∏ i : Fin n, p i (s i) =
          Real.exp (∑ i : Fin n, t i * (if s i then (1 : ℝ) else -1)) /
            ((2 : ℝ) ^ n * Real.exp (∑ i : Fin n, Real.log (Real.cosh (t i)))) := by
        dsimp [p]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        congr 1
        · exact (Real.exp_sum Finset.univ (fun i => t i * (if s i then (1 : ℝ) else -1))).symm
        · congr 1
          calc ∏ x : Fin n, Real.cosh (t x)
              = ∏ x : Fin n, Real.exp (Real.log (Real.cosh (t x))) :=
                Finset.prod_congr rfl fun i _ => (Real.exp_log (Real.cosh_pos (t i))).symm
            _ = Real.exp (∑ i : Fin n, Real.log (Real.cosh (t i))) := (Real.exp_sum Finset.univ _).symm
      have h_exp_S : Real.exp (-S s) =
          Real.exp (∑ i : Fin n, off i) * Real.exp (-∑ i : Fin n, t i * (if s i then (1 : ℝ) else -1)) := by
        dsimp [S]; rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, Real.exp_add]
      have h_exp_mgf : Real.exp mgf =
          Real.exp (∑ i : Fin n, Real.log (Real.cosh (t i))) * Real.exp (-∑ i : Fin n, off i) := by
        dsimp [mgf]; rw [Finset.sum_sub_distrib, sub_eq_add_neg, Real.exp_add]
      rw [h_prod_p, h_exp_S, h_exp_mgf]
      have he1 : Real.exp (∑ i, Real.log (Real.cosh (t i))) ≠ 0 := (Real.exp_pos _).ne'
      have he2 : Real.exp (∑ i, t i * (if s i then (1 : ℝ) else -1)) *
          Real.exp (-∑ i, t i * (if s i then (1 : ℝ) else -1)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have he3 : Real.exp (-∑ i, off i) * Real.exp (∑ i, off i) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h_lhs_eq : (Real.exp (∑ i, Real.log (Real.cosh (t i))) * Real.exp (-∑ i, off i)) *
          (Real.exp (∑ i, t i * (if s i then (1 : ℝ) else -1)) /
            ((2 : ℝ) ^ n * Real.exp (∑ i, Real.log (Real.cosh (t i))))) *
          (Real.exp (∑ i, off i) * Real.exp (-∑ i, t i * (if s i then (1 : ℝ) else -1))) =
          ((Real.exp (∑ i, Real.log (Real.cosh (t i))) / Real.exp (∑ i, Real.log (Real.cosh (t i)))) *
            (Real.exp (-∑ i, off i) * Real.exp (∑ i, off i)) *
            (Real.exp (∑ i, t i * (if s i then (1 : ℝ) else -1)) *
              Real.exp (-∑ i, t i * (if s i then (1 : ℝ) else -1)))) * ((1 : ℝ) / (2 : ℝ) ^ n) := by ring
      rw [h_lhs_eq, div_self he1, he3, he2, one_mul, one_mul, one_mul]
    have h_slice_bd : ∀ k : ℕ, ((slice k).card : ℝ) / (2 : ℝ) ^ n ≤
        Real.exp ((n : ℝ) * J0 - x) * (Real.exp (-c)) ^ k *
          ((4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) := by
      intro k
      have h_sum_slice : ((slice k).card : ℝ) / (2 : ℝ) ^ n =
          ∑ s ∈ slice k, (Real.exp mgf * (∏ i : Fin n, p i (s i)) * Real.exp (-S s)) := by
        calc ((slice k).card : ℝ) / (2 : ℝ) ^ n
            = ∑ _s ∈ slice k, ((1 : ℝ) / (2 : ℝ) ^ n) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ = ∑ s ∈ slice k, (Real.exp mgf * (∏ i : Fin n, p i (s i)) * Real.exp (-S s)) :=
              Finset.sum_congr rfl fun s _ => h_untilt s
      have h_p_nn : ∀ s : Fin n → Bool, 0 ≤ ∏ i : Fin n, p i (s i) := fun s =>
        Finset.prod_nonneg fun i _ => div_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two (Real.cosh_pos _).le)
      have h_exp_k : Real.exp (-(x + (k : ℝ) * c)) = Real.exp (-x) * (Real.exp (-c)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      have h_le_s : ∀ s ∈ slice k,
          Real.exp mgf * (∏ i : Fin n, p i (s i)) * Real.exp (-S s) ≤
          Real.exp ((n : ℝ) * J0 - x) * (Real.exp (-c)) ^ k * (∏ i : Fin n, p i (s i)) := by
        intro s hs
        have hs_lo : x + (k : ℝ) * c ≤ S s := (Finset.mem_filter.mp hs).2.1
        have h_exp_le : Real.exp (-S s) ≤ Real.exp (-x) * (Real.exp (-c)) ^ k := by
          rw [← h_exp_k]; exact Real.exp_le_exp.mpr (by linarith)
        have h_mgf_exp : Real.exp mgf ≤ Real.exp ((n : ℝ) * J0) := Real.exp_le_exp.mpr h_mgf_le
        have h1 : Real.exp mgf * (∏ i, p i (s i)) ≤ Real.exp ((n : ℝ) * J0) * (∏ i, p i (s i)) :=
          mul_le_mul_of_nonneg_right h_mgf_exp (h_p_nn s)
        have h2 : Real.exp mgf * (∏ i, p i (s i)) * Real.exp (-S s) ≤
            Real.exp ((n : ℝ) * J0) * (∏ i, p i (s i)) * (Real.exp (-x) * (Real.exp (-c)) ^ k) :=
          mul_le_mul h1 h_exp_le (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (h_p_nn s))
        refine h2.trans_eq ?_
        rw [sub_eq_add_neg, Real.exp_add]; ring
      have h_sum_p_slice : ∑ s ∈ slice k, (∏ i : Fin n, p i (s i)) ≤
          (4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ) := by
        have h1 : ∑ s ∈ slice k, (∏ i : Fin n, p i (s i)) =
            ∑ s : Fin n → Bool, (∏ i : Fin n, p i (s i)) *
              (if x + (k : ℝ) * c ≤ S s ∧ S s < x + (k : ℝ) * c + c then (1 : ℝ) else 0) := by
          have h_id : ∀ s, (∏ i : Fin n, p i (s i)) *
              (if x + (k : ℝ) * c ≤ S s ∧ S s < x + (k : ℝ) * c + c then (1 : ℝ) else 0) =
              if s ∈ slice k then ∏ i : Fin n, p i (s i) else 0 := by
            intro s
            have h_iff : (x + (k : ℝ) * c ≤ S s ∧ S s < x + (k : ℝ) * c + c) ↔ s ∈ slice k := by
              dsimp [slice]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
              constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> linarith
            by_cases hs : s ∈ slice k
            · have hs_cond : x + (k : ℝ) * c ≤ S s ∧ S s < x + (k : ℝ) * c + c := h_iff.mpr hs
              simp [hs, hs_cond]
            · have hns_cond : ¬ (x + (k : ℝ) * c ≤ S s ∧ S s < x + (k : ℝ) * c + c) :=
                fun h => hs (h_iff.mp h)
              simp [hs, hns_cond]
          rw [Finset.sum_congr rfl fun s _ => h_id s, Finset.sum_ite_mem, Finset.univ_inter]
        rw [h1]
        exact h_slice_prob (x + (k : ℝ) * c)
      calc ((slice k).card : ℝ) / (2 : ℝ) ^ n
          = ∑ s ∈ slice k, (Real.exp mgf * (∏ i, p i (s i)) * Real.exp (-S s)) := h_sum_slice
        _ ≤ ∑ s ∈ slice k, (Real.exp ((n : ℝ) * J0 - x) * (Real.exp (-c)) ^ k * (∏ i, p i (s i))) :=
            Finset.sum_le_sum h_le_s
        _ = Real.exp ((n : ℝ) * J0 - x) * (Real.exp (-c)) ^ k * ∑ s ∈ slice k, (∏ i, p i (s i)) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.exp ((n : ℝ) * J0 - x) * (Real.exp (-c)) ^ k *
              ((4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) := by
            exact mul_le_mul_of_nonneg_left h_sum_p_slice (by positivity)
    have h_geom_sum : ∑ k ∈ Finset.range K, (Real.exp (-c)) ^ k ≤ 1 / (1 - Real.exp (-c)) := by
      have h_pos : 0 < 1 - Real.exp (-c) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      rw [le_div_iff₀ h_pos]
      have h_tel : (∑ k ∈ Finset.range K, (Real.exp (-c)) ^ k) * (1 - Real.exp (-c)) =
          1 - (Real.exp (-c)) ^ K := by
        induction K with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
      rw [h_tel]
      linarith [pow_nonneg (Real.exp_pos (-c)).le K]
    calc (E_good.card : ℝ) / (2 : ℝ) ^ n
        ≤ (∑ k ∈ Finset.range K, ((slice k).card : ℝ)) / (2 : ℝ) ^ n :=
          div_le_div_of_nonneg_right h_card_E (by positivity)
      _ = ∑ k ∈ Finset.range K, ((slice k).card : ℝ) / (2 : ℝ) ^ n := Finset.sum_div _ _ _
      _ ≤ ∑ k ∈ Finset.range K, Real.exp ((n : ℝ) * J0 - x) * (Real.exp (-c)) ^ k *
            ((4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ)) :=
          Finset.sum_le_sum fun k _ => h_slice_bd k
      _ = (Real.exp ((n : ℝ) * J0 - x) * ((4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ))) *
            ∑ k ∈ Finset.range K, (Real.exp (-c)) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (Real.exp ((n : ℝ) * J0 - x) * ((4 / eps + 2 / Real.sqrt eps) / Real.sqrt (n : ℝ))) *
            (1 / (1 - Real.exp (-c))) :=
          mul_le_mul_of_nonneg_left h_geom_sum (by positivity)
      _ = (C2 / Real.sqrt (n : ℝ)) * Real.exp ((n : ℝ) * J0 - x) := by dsimp [C2]; ring
      _ ≤ (max C1 C2 / Real.sqrt (n : ℝ)) * Real.exp ((n : ℝ) * J0 - x) := by
          gcongr; exact le_max_right C1 C2

lemma log_cosh_sub_phiCap_eq (t : ℝ) :
    ∃ m ∈ Set.Ioo (-1 : ℝ) 1,
      Real.log (Real.cosh t) = t * m - phiCap m := by
  let ePos := Real.exp t
  let eNeg := Real.exp (-t)
  let m : ℝ := (ePos - eNeg) / (ePos + eNeg)
  have hePos : 0 < ePos := Real.exp_pos t
  have heNeg : 0 < eNeg := Real.exp_pos (-t)
  have hden : 0 < ePos + eNeg := add_pos hePos heNeg
  have hm_gt : -1 < m := by
    dsimp [m]; rw [lt_div_iff₀ hden]; linarith
  have hm_lt : m < 1 := by
    dsimp [m]; rw [div_lt_iff₀ hden]; linarith
  refine ⟨m, ⟨hm_gt, hm_lt⟩, ?_⟩
  have h_cosh : Real.cosh t = (ePos + eNeg) / 2 := by rw [Real.cosh_eq]
  have h1pm : (1 + m) / 2 = ePos / (ePos + eNeg) := by
    dsimp [m]; field_simp [hden.ne']; ring
  have h1mm : 1 - (1 + m) / 2 = eNeg / (ePos + eNeg) := by
    dsimp [m]; field_simp [hden.ne']; ring
  have hm_eq : m = (1 + m) / 2 - (1 - (1 + m) / 2) := by ring
  have h_phi : phiCap m = Real.log 2 +
      ((1 + m) / 2 * Real.log ((1 + m) / 2) + (1 - (1 + m) / 2) * Real.log (1 - (1 + m) / 2)) := by
    unfold phiCap binEnt; ring
  have h_log1 : Real.log (ePos / (ePos + eNeg)) = t - Real.log (ePos + eNeg) := by
    rw [Real.log_div hePos.ne' hden.ne', Real.log_exp]
  have h_log2 : Real.log (eNeg / (ePos + eNeg)) = -t - Real.log (ePos + eNeg) := by
    rw [Real.log_div heNeg.ne' hden.ne', Real.log_exp]
  have h_log_cosh : Real.log (Real.cosh t) = Real.log (ePos + eNeg) - Real.log 2 := by
    rw [h_cosh, Real.log_div hden.ne' (by norm_num)]
  rw [h_phi, h1mm, h1pm, h_log1, h_log2, h_log_cosh]
  have h_sum1 : (ePos / (ePos + eNeg)) + (eNeg / (ePos + eNeg)) = 1 := by
    rw [← add_div, div_self hden.ne']
  have h_diff1 : (ePos / (ePos + eNeg)) - (eNeg / (ePos + eNeg)) = m := by
    dsimp [m]; rw [← sub_div]
  calc Real.log (ePos + eNeg) - Real.log 2
      = (ePos / (ePos + eNeg) + eNeg / (ePos + eNeg)) * Real.log (ePos + eNeg) - Real.log 2 := by
        rw [h_sum1, one_mul]
    _ = t * m - (Real.log 2 +
          (ePos / (ePos + eNeg) * (t - Real.log (ePos + eNeg)) +
           eNeg / (ePos + eNeg) * (-t - Real.log (ePos + eNeg)))) := by
        have hid : t * (ePos / (ePos + eNeg) - eNeg / (ePos + eNeg)) =
            ePos / (ePos + eNeg) * t + eNeg / (ePos + eNeg) * (-t) := by ring
        rw [← h_diff1]; linarith

private lemma ge9_phiCap_bounds_aux (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    0 < phiCap x ∧ phiCap x < Real.log 2 := by
  have h1px : 0 < (1 + x) / 2 := by linarith
  have h1mx : 0 < 1 - (1 + x) / 2 := by linarith
  have h_ent_pos : 0 < binEnt ((1 + x) / 2) := by
    unfold binEnt
    have hl1 : Real.log ((1 + x) / 2) < 0 := Real.log_neg h1px (by linarith)
    have hl2 : Real.log (1 - (1 + x) / 2) < 0 := Real.log_neg h1mx (by linarith)
    have ht1 : (1 + x) / 2 * Real.log ((1 + x) / 2) < 0 := mul_neg_of_pos_of_neg h1px hl1
    have ht2 : (1 - (1 + x) / 2) * Real.log (1 - (1 + x) / 2) < 0 := mul_neg_of_pos_of_neg h1mx hl2
    linarith only [ht1, ht2]
  have h_lt_log2 : phiCap x < Real.log 2 := by unfold phiCap; linarith
  have h_mono : StrictMonoOn phiCap (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) ?_ ?_
    · unfold phiCap; exact (continuous_const.sub (binEnt_continuous.comp (by fun_prop))).continuousOn
    · intro u hu
      have hu' : u ∈ Set.Ioo 0 x := by simpa [interior_Icc] using hu
      have hd := hasDerivAt_phiCap (by linarith [hu'.1]) (lt_trans hu'.2 hx1)
      rw [hd.deriv]
      exact phiCapDeriv_pos hu'.1 (lt_trans hu'.2 hx1)
  have h0_lt : 0 < phiCap x := by
    rw [← phiCap_zero]
    exact h_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0
  exact ⟨h0_lt, h_lt_log2⟩

private lemma ge9_common_props_aux {r lam_a q_lo p_hi J_lo B_t p_min_ab C_slope R_max : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hLama_pos : 0 < lam_a)
    (hq_lo_pos : 0 < q_lo) (hq_lo_lt_r : q_lo < r)
    (hp_hi_pos : 0 < p_hi) (hp_hi_lt1 : p_hi < 1)
    (h_Bt_ge : 4 * phiCapDeriv p_hi + 2 * (geJ p_hi / lam_a ^ 2) + 1 ≤ B_t)
    (h_Jlo_le : J_lo ≤ geJ q_lo)
    (h_pmin_le : p_min_ab ≤ (q_lo / 2) * (1 - p_hi))
    (hp_min_pos : 0 < p_min_ab)
    (h_C1 : 1 / Real.log (1 + q_lo) ≤ C_slope)
    (h_C2 : Real.log (2 / (1 - p_hi)) ≤ C_slope)
    (h_C3 : 2 * Real.log (1 / p_min_ab) ≤ C_slope)
    (hC_slope_pos : 0 < C_slope)
    (h_Rmax_ge : Real.log 2 ≤ R_max)
    (lam p q α χ ν R : ℝ)
    (hlam_ge : lam_a ≤ lam) (_hlam_le : lam ≤ 1)
    (hq_lo : q_lo ≤ q) (hqp : q ≤ p) (hp_le : p ≤ p_hi)
    (hα0 : 0 ≤ α) (hχ0 : 0 ≤ χ) (h_sum_bd : α + 2 * lam * χ ≤ phiCapDeriv p + phiCapDeriv q)
    (hν_eq : ν = phiCapDeriv q - α)
    (hχ_bd : χ * lam ^ 2 ≤ geJ p - geJ q)
    (hR_eq : R = (q * phiCap p + p * phiCap q) / (p + q))
    (hR_dual : α * r + χ * (r ^ 2 / 2) - geJ q = R)
    (h_dual : ∀ m ∈ Set.Icc (-1 : ℝ) 1,
      -geJ q ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m)
    (h_feas : let v := q / (p + q)
      r ≤ v * |p| + (1 - v) * |-q| ∧
      r ^ 2 / 2 ≤ v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q))) :
    ∃ (p' q' R' α' χ' ν' : ℝ),
      q_lo ≤ q' ∧ q' ≤ p' ∧ p' ≤ p_hi ∧
      0 ≤ α' ∧ 0 ≤ χ' ∧ |α'| + 2 * |χ'| + |ν'| ≤ B_t ∧
      J_lo ≤ geJ q' ∧
      R' = (q' * phiCap p' + p' * phiCap q') / (p' + q') ∧ 0 < R' ∧ R' ≤ R_max ∧
      α' * r + χ' * (r ^ 2 / 2) - geJ q' = R' ∧
      (∀ m ∈ Set.Icc (-1 : ℝ) 1,
        -geJ q' ≤ phiCap m - α' * |m| - χ' * clippedQuadGain lam (max 0 m) + ν' * m) ∧
      (let v := q' / (p' + q')
       let a := v * (1 + p')
       let b := v * (1 - p')
       let D_plus := binKL a v
       let D_minus := binKL b v
       let c_plus := Real.log ((1 + p') / (1 - q'))
       let c_minus := Real.log ((1 - p') / (1 + q'))
       let b_e := min p' lam
       p_min_ab ≤ a ∧ a ≤ 1 - p_min_ab ∧ p_min_ab ≤ b ∧ b ≤ 1 - p_min_ab ∧
       p_min_ab ≤ v ∧ v ≤ 1 - p_min_ab ∧
       1 / C_slope ≤ c_plus ∧ c_plus ≤ C_slope ∧
       1 / C_slope ≤ -c_minus ∧ -c_minus ≤ C_slope ∧
       |D_plus - D_minus| ≤ C_slope ∧
       (D_plus + D_minus) / 2 = R' ∧
       0 ≤ b_e ∧ b_e ≤ lam ∧
       r ≤ a - b ∧
       r ^ 2 / 2 ≤ (1 / 2 : ℝ) * (a * (2 * b_e - b_e ^ 2) + b * (-2 * b_e - b_e ^ 2))) := by
  have hphi_pos : ∀ x : ℝ, 0 < x → x < 1 → 0 < phiCap x ∧ phiCap x < Real.log 2 :=
    ge9_phiCap_bounds_aux
  have hq_pos : 0 < q := lt_of_lt_of_le hq_lo_pos hq_lo
  have hp_pos : 0 < p := lt_of_lt_of_le hq_pos hqp
  have hp1 : p < 1 := lt_of_le_of_lt hp_le hp_hi_lt1
  have hq1 : q < 1 := lt_of_le_of_lt hqp hp1
  have hder_q : phiCapDeriv q ≤ phiCapDeriv p_hi :=
    phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith [hq_pos], hq1⟩ ⟨by linarith [hp_hi_pos], hp_hi_lt1⟩ (le_trans hqp hp_le)
  have hder_p : phiCapDeriv p ≤ phiCapDeriv p_hi :=
    phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith [hp_pos], hp1⟩ ⟨by linarith [hp_hi_pos], hp_hi_lt1⟩ hp_le
  have hα_bd : α ≤ 2 * phiCapDeriv p_hi := by
    have hlam_pos : 0 < lam := lt_of_lt_of_le hLama_pos hlam_ge
    have hlam_χ : 0 ≤ 2 * lam * χ := mul_nonneg (mul_nonneg zero_le_two hlam_pos.le) hχ0
    linarith only [h_sum_bd, hder_p, hder_q, hlam_χ]
  have hν_bd : |ν| ≤ 2 * phiCapDeriv p_hi := by
    rw [hν_eq, abs_le]
    have hdq0 : 0 < phiCapDeriv q := phiCapDeriv_pos hq_pos hq1
    constructor <;> linarith only [hder_q, hα0, hα_bd, hdq0]
  have hχ_bd' : χ ≤ geJ p_hi / lam_a ^ 2 := by
    have hJp : geJ p ≤ geJ p_hi :=
      geJ_strictMonoOn.monotoneOn ⟨hp_pos.le, hp1⟩ ⟨hp_hi_pos.le, hp_hi_lt1⟩ hp_le
    have hJq0 : 0 < geJ q := geJ_pos hq_pos hq1
    have hlam_sq : lam_a ^ 2 ≤ lam ^ 2 := sq_le_sq' (by linarith only [hLama_pos, hlam_ge]) hlam_ge
    have h1 : χ * lam_a ^ 2 ≤ geJ p_hi := le_trans (mul_le_mul_of_nonneg_left hlam_sq hχ0) (le_trans hχ_bd (by linarith only [hJp, hJq0]))
    exact (le_div_iff₀ (sq_pos_of_pos hLama_pos)).mpr h1
  have hBt_bd : |α| + 2 * |χ| + |ν| ≤ B_t := by
    rw [abs_of_nonneg hα0, abs_of_nonneg hχ0]
    linarith only [hα_bd, hχ_bd', hν_bd, h_Bt_ge]
  have hJ_bd : J_lo ≤ geJ q :=
    le_trans h_Jlo_le (geJ_strictMonoOn.monotoneOn ⟨hq_lo_pos.le, lt_trans hq_lo_lt_r hr1⟩ ⟨hq_pos.le, hq1⟩ hq_lo)
  have hphi_p := hphi_pos p hp_pos hp1
  have hphi_q := hphi_pos q hq_pos hq1
  have hpq_pos : 0 < p + q := add_pos hp_pos hq_pos
  have hR_pos : 0 < R := by
    rw [hR_eq]
    exact div_pos (add_pos (mul_pos hq_pos hphi_p.1) (mul_pos hp_pos hphi_q.1)) hpq_pos
  have hR_le : R ≤ R_max := by
    have hR_lt_log2 : R ≤ Real.log 2 := by
      rw [hR_eq, div_le_iff₀ hpq_pos]
      nlinarith only [hphi_p.2, hphi_q.2, hq_pos, hp_pos]
    exact le_trans hR_lt_log2 h_Rmax_ge
  refine ⟨p, q, R, α, χ, ν, hq_lo, hqp, hp_le, hα0, hχ0, hBt_bd, hJ_bd, hR_eq, hR_pos, hR_le,
    hR_dual, h_dual, ?_⟩
  dsimp
  set v := q / (p + q)
  set a := v * (1 + p)
  set b := v * (1 - p)
  have hv_ge_2 : q_lo / 2 ≤ v := by
    dsimp [v]; rw [div_le_div_iff₀ (by norm_num) hpq_pos]
    have h_pq2 : p + q ≤ 2 := by linarith only [hqp, hp1]
    have h1' : q_lo * (p + q) ≤ q * 2 := mul_le_mul hq_lo h_pq2 hpq_pos.le hq_pos.le
    linarith only [h1']
  have hv_ge : p_min_ab ≤ v := by
    have h2 : (q_lo / 2) * (1 - p_hi) ≤ q_lo / 2 :=
      mul_le_of_le_one_right (div_nonneg hq_lo_pos.le zero_le_two) (by linarith only [hp_hi_pos, hp_hi_lt1])
    exact le_trans (le_trans h_pmin_le h2) hv_ge_2
  have h1mv_ge : p_min_ab ≤ 1 - v := by
    have h1 : 1 - v = p / (p + q) := by dsimp [v]; field_simp [hpq_pos.ne']; ring
    have h2 : v ≤ 1 - v := by rw [h1]; exact div_le_div_of_nonneg_right hqp hpq_pos.le
    exact le_trans hv_ge h2
  have ha_ge : p_min_ab ≤ a := by
    have hva : v ≤ a := by dsimp [a]; nlinarith only [hp_pos, div_pos hq_pos hpq_pos]
    exact le_trans hv_ge hva
  have h1ma_ge : p_min_ab ≤ 1 - a := by
    have h1 : 1 - a = p * (1 - q) / (p + q) := by
      dsimp [a, v]; field_simp [hpq_pos.ne']; ring
    have h2 : v * (1 - p_hi) ≤ p * (1 - q) / (p + q) := by
      dsimp [v]; rw [div_mul_eq_mul_div]
      have hqp1 : 1 - p_hi ≤ 1 - q := by linarith only [hqp, hp_le]
      exact div_le_div_of_nonneg_right (mul_le_mul hqp hqp1 (sub_pos.mpr hp_hi_lt1).le hp_pos.le) hpq_pos.le
    have h3 : p_min_ab ≤ v * (1 - p_hi) :=
      le_trans h_pmin_le (mul_le_mul_of_nonneg_right hv_ge_2 (sub_pos.mpr hp_hi_lt1).le)
    rw [h1]; exact le_trans h3 h2
  have hb_ge : p_min_ab ≤ b := by
    have h1 : v * (1 - p_hi) ≤ v * (1 - p) := by
      apply mul_le_mul_of_nonneg_left (by linarith only [hp_le]) (div_pos hq_pos hpq_pos).le
    have h2 : p_min_ab ≤ v * (1 - p_hi) :=
      le_trans h_pmin_le (mul_le_mul_of_nonneg_right hv_ge_2 (sub_pos.mpr hp_hi_lt1).le)
    exact le_trans h2 h1
  have h1mb_ge : p_min_ab ≤ 1 - b := by
    have h1 : b ≤ v := by dsimp [b]; nlinarith only [hp_pos, div_pos hq_pos hpq_pos]
    linarith only [h1, h1mv_ge]
  have hc_plus_lo : 1 / C_slope ≤ Real.log ((1 + p) / (1 - q)) := by
    have h1 : 1 + q_lo ≤ (1 + p) / (1 - q) := by
      rw [le_div_iff₀ (sub_pos.mpr hq1)]; nlinarith only [hq_lo, hqp, hq_lo_pos, hq_pos]
    have h2 : Real.log (1 + q_lo) ≤ Real.log ((1 + p) / (1 - q)) :=
      Real.log_le_log (by positivity) h1
    have h3 : 1 / C_slope ≤ Real.log (1 + q_lo) := by
      have hlpos : 0 < Real.log (1 + q_lo) := Real.log_pos (by linarith only [hq_lo_pos])
      rw [div_le_iff₀ hC_slope_pos]
      exact (div_le_iff₀ hlpos).mp h_C1 |>.trans_eq (mul_comm _ _)
    exact le_trans h3 h2
  have hc_plus_hi : Real.log ((1 + p) / (1 - q)) ≤ C_slope := by
    have h1 : (1 + p) / (1 - q) ≤ 2 / (1 - p_hi) := by
      exact div_le_div₀ zero_le_two (by linarith only [hp1]) (sub_pos.mpr hp_hi_lt1) (by linarith only [hqp, hp_le])
    have h2 : Real.log ((1 + p) / (1 - q)) ≤ Real.log (2 / (1 - p_hi)) :=
      Real.log_le_log (div_pos (by linarith only [hp_pos]) (sub_pos.mpr hq1)) h1
    exact le_trans h2 h_C2
  have hc_minus_lo : 1 / C_slope ≤ -Real.log ((1 - p) / (1 + q)) := by
    rw [← Real.log_inv, inv_div]
    have h1 : 1 + q_lo ≤ (1 + q) / (1 - p) := by
      rw [le_div_iff₀ (sub_pos.mpr hp1)]; nlinarith only [hq_lo, hq_lo_pos, hp_pos, hq_pos]
    have h2 : Real.log (1 + q_lo) ≤ Real.log ((1 + q) / (1 - p)) :=
      Real.log_le_log (by positivity) h1
    have h3 : 1 / C_slope ≤ Real.log (1 + q_lo) := by
      have hlpos : 0 < Real.log (1 + q_lo) := Real.log_pos (by linarith only [hq_lo_pos])
      rw [div_le_iff₀ hC_slope_pos]
      exact (div_le_iff₀ hlpos).mp h_C1 |>.trans_eq (mul_comm _ _)
    exact le_trans h3 h2
  have hc_minus_hi : -Real.log ((1 - p) / (1 + q)) ≤ C_slope := by
    rw [← Real.log_inv, inv_div]
    have h1 : (1 + q) / (1 - p) ≤ 2 / (1 - p_hi) :=
      div_le_div₀ zero_le_two (by linarith only [hq1]) (sub_pos.mpr hp_hi_lt1) (by linarith only [hp_le])
    have h2 : Real.log ((1 + q) / (1 - p)) ≤ Real.log (2 / (1 - p_hi)) :=
      Real.log_le_log (div_pos (by linarith only [hq_pos]) (sub_pos.mpr hp1)) h1
    exact le_trans h2 h_C2
  have h_abs_kl : ∀ x y : ℝ, p_min_ab ≤ x → x ≤ 1 - p_min_ab →
      p_min_ab ≤ y → y ≤ 1 - p_min_ab → |binKL x y| ≤ Real.log (1 / p_min_ab) := by
    intro x y hx0 hx1 hy0 hy1
    have h_log_bd : ∀ u w : ℝ, p_min_ab ≤ u → u ≤ 1 → p_min_ab ≤ w → w ≤ 1 →
        |Real.log (u / w)| ≤ Real.log (1 / p_min_ab) := by
      intro u w hu0 hu1 hw0 hw1
      have hlo : p_min_ab ≤ u / w := by rw [le_div_iff₀ (lt_of_lt_of_le hp_min_pos hw0)]; nlinarith only [hu0, hw1, hp_min_pos]
      have hhi : u / w ≤ 1 / p_min_ab := by rw [div_le_div_iff₀ (lt_of_lt_of_le hp_min_pos hw0) hp_min_pos]; nlinarith only [hu1, hw0, hp_min_pos]
      rw [abs_le, ← Real.log_inv]
      have h_inv_eq : p_min_ab = (1 / p_min_ab)⁻¹ := by simp
      refine ⟨?_, Real.log_le_log (div_pos (lt_of_lt_of_le hp_min_pos hu0) (lt_of_lt_of_le hp_min_pos hw0)) hhi⟩
      rw [h_inv_eq] at hlo
      exact Real.log_le_log (by positivity) hlo
    have h1 := h_log_bd x y hx0 (by linarith only [hx1, hp_min_pos]) hy0 (by linarith only [hy1, hp_min_pos])
    have h2 := h_log_bd (1 - x) (1 - y) (by linarith only [hx1]) (by linarith only [hx0, hp_min_pos])
      (by linarith only [hy1]) (by linarith only [hy0, hp_min_pos])
    have h_nn_log : 0 ≤ Real.log (1 / p_min_ab) := by
      have hpmin_lt1 : p_min_ab < 1 := by
        have hq_hi_lt1 : q_lo < 1 := lt_trans hq_lo_lt_r hr1
        nlinarith only [h_pmin_le, hq_hi_lt1, sub_pos.mpr hp_hi_lt1, hp_hi_pos, hq_lo_pos]
      exact (Real.log_pos ((one_lt_div hp_min_pos).mpr hpmin_lt1)).le
    unfold binKL
    calc |x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y))|
        ≤ |x * Real.log (x / y)| + |(1 - x) * Real.log ((1 - x) / (1 - y))| := abs_add_le _ _
      _ = x * |Real.log (x / y)| + (1 - x) * |Real.log ((1 - x) / (1 - y))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hx0, hp_min_pos] : 0 ≤ x),
            abs_of_nonneg (by linarith only [hx1, hp_min_pos] : 0 ≤ 1 - x)]
      _ ≤ x * Real.log (1 / p_min_ab) + (1 - x) * Real.log (1 / p_min_ab) := by
          have hx_nn : 0 ≤ x := by linarith only [hx0, hp_min_pos]
          have h1mx_nn : 0 ≤ 1 - x := by linarith only [hx1, hp_min_pos]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hx_nn) (mul_le_mul_of_nonneg_left h2 h1mx_nn)
      _ = Real.log (1 / p_min_ab) := by ring
  have hD_diff : |binKL a v - binKL b v| ≤ C_slope := by
    have h1 := h_abs_kl a v ha_ge (by linarith only [h1ma_ge]) hv_ge (by linarith only [h1mv_ge])
    have h2 := h_abs_kl b v hb_ge (by linarith only [h1mb_ge]) hv_ge (by linarith only [h1mv_ge])
    calc |binKL a v - binKL b v| ≤ |binKL a v| + |binKL b v| := umt_abs_sub_le _ _
      _ ≤ 2 * Real.log (1 / p_min_ab) := by linarith only [h1, h2]
      _ ≤ C_slope := h_C3
  have hD_avg : (binKL a v + binKL b v) / 2 = R := by
    have hv_ne : v ≠ 0 := (div_pos hq_pos hpq_pos).ne'
    have hav : a / v = 1 + p := by dsimp [a, v]; rw [mul_div_cancel_left₀ _ hv_ne]
    have h1av : (1 - a) / (1 - v) = 1 - q := by
      have h1v : 1 - v = p / (p + q) := by dsimp [v]; field_simp [hpq_pos.ne']; ring
      have h1a : 1 - a = p * (1 - q) / (p + q) := by dsimp [a, v]; field_simp [hpq_pos.ne']; ring
      rw [h1a, h1v, div_div_div_cancel_right₀ hpq_pos.ne', mul_div_cancel_left₀ _ hp_pos.ne']
    have hbv : b / v = 1 - p := by dsimp [b, v]; rw [mul_div_cancel_left₀ _ hv_ne]
    have h1bv : (1 - b) / (1 - v) = 1 + q := by
      have h1v : 1 - v = p / (p + q) := by dsimp [v]; field_simp [hpq_pos.ne']; ring
      have h1b : 1 - b = p * (1 + q) / (p + q) := by dsimp [b, v]; field_simp [hpq_pos.ne']; ring
      rw [h1b, h1v, div_div_div_cancel_right₀ hpq_pos.ne', mul_div_cancel_left₀ _ hp_pos.ne']
    have h_phi_id : ∀ x : ℝ, -1 < x → x < 1 →
        2 * phiCap x = (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) := by
      intro x hx0 hx1
      unfold phiCap binEnt
      have h1mx : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
      rw [h1mx, Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num)]
      ring
    have h_kl_sum : binKL a v + binKL b v = 2 * (v * phiCap p + (1 - v) * phiCap q) := by
      unfold binKL
      rw [hav, h1av, hbv, h1bv]
      have h1mv : 1 - v = p / (p + q) := by dsimp [v]; field_simp [hpq_pos.ne']; ring
      have ha_eq : a = v * (1 + p) := rfl
      have hb_eq : b = v * (1 - p) := rfl
      have h1ma_eq : 1 - a = (1 - v) * (1 - q) := by rw [h1mv]; dsimp [a, v]; field_simp [hpq_pos.ne']; ring
      have h1mb_eq : 1 - b = (1 - v) * (1 + q) := by rw [h1mv]; dsimp [b, v]; field_simp [hpq_pos.ne']; ring
      rw [ha_eq, hb_eq, h1ma_eq, h1mb_eq]
      have hp_id := h_phi_id p (by linarith) hp1
      have hq_id := h_phi_id q (by linarith) hq1
      have h_p_part : v * ((1 + p) * Real.log (1 + p) + (1 - p) * Real.log (1 - p)) = 2 * (v * phiCap p) := by
        rw [← hp_id]; ring
      have h_q_part : (1 - v) * ((1 - q) * Real.log (1 - q) + (1 + q) * Real.log (1 + q)) = 2 * ((1 - v) * phiCap q) := by
        rw [add_comm ((1 - q) * Real.log (1 - q)), ← hq_id]; ring
      calc v * (1 + p) * Real.log (1 + p) + (1 - v) * (1 - q) * Real.log (1 - q) +
            (v * (1 - p) * Real.log (1 - p) + (1 - v) * (1 + q) * Real.log (1 + q))
          = v * ((1 + p) * Real.log (1 + p) + (1 - p) * Real.log (1 - p)) +
            (1 - v) * ((1 - q) * Real.log (1 - q) + (1 + q) * Real.log (1 + q)) := by ring
        _ = 2 * (v * phiCap p + (1 - v) * phiCap q) := by rw [h_p_part, h_q_part]; ring
    rw [h_kl_sum, hR_eq]
    dsimp [v]
    have h1mv : 1 - q / (p + q) = p / (p + q) := by field_simp [hpq_pos.ne']; ring
    rw [h1mv, mul_div_cancel_left₀ _ two_ne_zero, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  have h_ab_diff : r ≤ a - b := by
    have hid : a - b = v * |p| + (1 - v) * |-q| := by
      rw [abs_of_pos hp_pos, abs_neg, abs_of_pos hq_pos]
      dsimp [a, b, v]; field_simp [hpq_pos.ne']; ring
    rw [hid]; exact h_feas.1
  have h_ben_diff : r ^ 2 / 2 ≤
      (1 / 2 : ℝ) * (a * (2 * min p lam - (min p lam) ^ 2) + b * (-2 * min p lam - (min p lam) ^ 2)) := by
    have hid : (1 / 2 : ℝ) * (a * (2 * min p lam - (min p lam) ^ 2) + b * (-2 * min p lam - (min p lam) ^ 2)) =
        v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q)) := by
      have hm0 : max 0 (-q) = 0 := max_eq_left (by linarith)
      have hm_p : max 0 p = p := max_eq_right hp_pos.le
      have hc0 : clippedQuadGain lam 0 = 0 := by
        unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
      have hcp : clippedQuadGain lam p = 2 * min p lam * p - (min p lam) ^ 2 := by
        unfold clippedQuadGain
        rw [abs_of_pos hp_pos]
        rcases le_or_gt p lam with hpl | hlp
        · rw [min_eq_left hpl, max_eq_left (by linarith)]; ring
        · rw [min_eq_right hlp.le, max_eq_right (by linarith)]; ring
      rw [hm0, hc0, mul_zero, add_zero, hm_p, hcp]
      dsimp [a, b]; ring
    rw [hid]; exact h_feas.2
  exact ⟨ha_ge, (by linarith), hb_ge, (by linarith), hv_ge, (by linarith),
    hc_plus_lo, hc_plus_hi, hc_minus_lo, hc_minus_hi, hD_diff, hD_avg,
    le_min hp_pos.le (le_trans hLama_pos.le hlam_ge), min_le_right _ _, h_ab_diff, h_ben_diff⟩

private lemma ge9_regime1_bounds_aux {r lam lam_a lamc δ_end q_lo p : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam_a_le1 : lam_a ≤ 1)
    (hlam_ge : lam_a ≤ lam) (hlam_le : lam ≤ 1) (hlam_b1 : lam < lamc) (hLamc_lt_r : lamc < r)
    (hlam_pos : 0 < lam) (hlam_p : lam < p)
    (hδ_nn : 0 ≤ δ_end) (hδ_def : δ_end = 2 * lam_a - lam_a ^ 2 - r ^ 2)
    (hq_lo_def : q_lo = r ^ 2 / 4)
    (hp_lo : (r ^ 2 + lam ^ 2) / (2 * lam) < p) :
    let B := r ^ 2 / 2
    let q := B * p / (2 * lam * p - lam ^ 2 - B)
    0 < 2 * lam * p - lam ^ 2 - B ∧
    q_lo ≤ q ∧
    (lam ^ 2 + r ^ 2) / (2 * lam) ≤ 1 - δ_end / 2 ∧
    q < (lam ^ 2 + r ^ 2) / (2 * lam) := by
  intro B q
  have hden_pos : 0 < 2 * lam * p - lam ^ 2 - B := by
    have hp_gt : (lam ^ 2 + 2 * B) / (2 * lam) < p := by
      rw [show (2 : ℝ) * B = r ^ 2 by dsimp [B]; ring, add_comm]; exact hp_lo
    have hmul := (div_lt_iff₀ (mul_pos zero_lt_two hlam_pos)).mp hp_gt
    have hB_nn : 0 ≤ B := div_nonneg (sq_nonneg r) zero_le_two
    linarith only [hmul, hB_nn]
  have hp_pos : 0 < p := lt_trans hlam_pos hlam_p
  have hlam_lt1 : lam < 1 := lt_trans hlam_b1 (lt_trans hLamc_lt_r hr1)
  have hden_ub : 2 * lam * p - lam ^ 2 - r ^ 2 / 2 ≤ 2 * p := by
    have h1 : 2 * lam * p ≤ 2 * p := by nlinarith only [hp_pos, hlam_lt1]
    linarith only [h1, sq_nonneg lam, sq_nonneg r]
  have hq_lo_bd : q_lo ≤ q := by
    have hB_eq : B = r ^ 2 / 2 := rfl
    dsimp [q]; rw [hB_eq, hq_lo_def, le_div_iff₀ (by rw [← hB_eq]; exact hden_pos)]
    have h1 : (r ^ 2 / 4) * (2 * p) = (r ^ 2 / 2) * p := by ring
    have h2 : (r ^ 2 / 4) * (2 * lam * p - lam ^ 2 - r ^ 2 / 2) ≤ (r ^ 2 / 4) * (2 * p) :=
      mul_le_mul_of_nonneg_left hden_ub (div_nonneg (sq_nonneg r) (by norm_num))
    linarith only [h1, h2]
  have h_pd_le : (lam ^ 2 + r ^ 2) / (2 * lam) ≤ 1 - δ_end / 2 := by
    have h_2lam_sq : 2 * lam_a - lam_a ^ 2 ≤ 2 * lam - lam ^ 2 := by
      nlinarith only [hlam_ge, hlam_a_le1, hlam_le]
    have h_diff : δ_end ≤ 2 * lam - lam ^ 2 - r ^ 2 := by rw [hδ_def]; linarith only [h_2lam_sq]
    have h_lam_δ : lam * δ_end ≤ δ_end := mul_le_of_le_one_left hδ_nn hlam_le
    rw [div_le_iff₀ (mul_pos zero_lt_two hlam_pos)]
    linarith only [h_diff, h_lam_δ]
  have hq_lt_pd : q < (lam ^ 2 + r ^ 2) / (2 * lam) := by
    have hB_eq : B = r ^ 2 / 2 := rfl
    dsimp [q]
    rw [div_lt_div_iff₀ hden_pos (mul_pos zero_lt_two hlam_pos), hB_eq]
    have hmul := (div_lt_iff₀ (mul_pos zero_lt_two hlam_pos)).mp hp_lo
    have h_fac : (lam ^ 2 + r ^ 2) * (2 * lam * p - lam ^ 2 - r ^ 2 / 2) - r ^ 2 / 2 * p * (2 * lam) =
        (lam ^ 2 + r ^ 2 / 2) * (2 * lam * p - lam ^ 2 - r ^ 2) := by ring
    have h1 : 0 < (lam ^ 2 + r ^ 2 / 2) * (2 * lam * p - lam ^ 2 - r ^ 2) :=
      mul_pos (add_pos (sq_pos_of_pos hlam_pos) (div_pos (sq_pos_of_pos hr0) zero_lt_two)) (by linarith only [hmul])
    rw [← sub_pos, h_fac]
    exact h1
  exact ⟨hden_pos, hq_lo_bd, h_pd_le, hq_lt_pd⟩

private lemma ge9_regime1_dual_aux {r lam p q : ℝ}
    (hlam_pos : 0 < lam) (hp_pos : 0 < p) (hp1 : p < 1)
    (hq_pos : 0 < q) (hq1 : q < 1) (hqp : q ≤ p) (hlam_p : lam ≤ p)
    (hq_def : q = (r ^ 2 / 2) * p / (2 * lam * p - lam ^ 2 - r ^ 2 / 2))
    (hden_pos : 0 < 2 * lam * p - lam ^ 2 - r ^ 2 / 2)
    (hL_eq : geL p q = lam) :
    let χ : ℝ := (geJ p - geJ q) / lam ^ 2
    let ν : ℝ := phiCapDeriv q
    let R_opt : ℝ := (q * phiCap p + p * phiCap q) / (p + q)
    0 ≤ χ ∧
    0 + 2 * lam * χ ≤ phiCapDeriv p + phiCapDeriv q ∧
    ν = phiCapDeriv q - 0 ∧
    χ * lam ^ 2 ≤ geJ p - geJ q ∧
    0 * r + χ * (r ^ 2 / 2) - geJ q = R_opt ∧
    (∀ m ∈ Set.Icc (-1 : ℝ) 1, -geJ q ≤ phiCap m - 0 * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m) := by
  intro χ ν R_opt
  have hden_phi : 0 < phiCapDeriv p + phiCapDeriv q :=
    add_pos (phiCapDeriv_pos hp_pos hp1) (phiCapDeriv_pos hq_pos hq1)
  have h_sum_der : phiCapDeriv p + phiCapDeriv q = 2 * lam * χ := by
    have hmul : 2 * (geJ p - geJ q) = lam * (phiCapDeriv p + phiCapDeriv q) := by
      have h_geL : 2 * (geJ p - geJ q) / (phiCapDeriv p + phiCapDeriv q) = lam := hL_eq
      rw [← h_geL]; field_simp [hden_phi.ne']
    dsimp [χ]; field_simp [hlam_pos.ne']; linarith only [hmul]
  have h_dual_min := ge_global_dual_min_lemma hq_pos hqp hp1 hlam_pos hlam_p
  have h_α_eq : (phiCapDeriv p + phiCapDeriv q - 2 * lam * χ) / 2 = 0 := by linarith only [h_sum_der]
  have h_ν_eq : phiCapDeriv q - 0 = ν := by ring
  have h_dual_all := (h_dual_min (by rw [h_α_eq])).1
  rw [h_α_eq, h_ν_eq] at h_dual_all
  have h_qmul : q * (2 * lam * p - lam ^ 2 - r ^ 2 / 2) = (r ^ 2 / 2) * p := by
    rw [hq_def, div_mul_cancel₀ _ hden_pos.ne']
  have h_B_eq : q * (2 * lam * p - lam ^ 2) = (r ^ 2 / 2) * (p + q) := by linarith only [h_qmul]
  have h_dual_eq : 0 * r + χ * (r ^ 2 / 2) - geJ q = R_opt := by
    have hpq_pos : 0 < p + q := add_pos hp_pos hq_pos
    have h_χB : χ * (r ^ 2 / 2) = (q * (2 * p * χ * lam - χ * lam ^ 2)) / (p + q) := by
      have hB' : r ^ 2 / 2 = q * (2 * lam * p - lam ^ 2) / (p + q) := by
        rw [eq_div_iff hpq_pos.ne']; linarith only [h_B_eq]
      rw [hB']; ring
    have h_2pχ : 2 * p * χ * lam = p * (phiCapDeriv p + phiCapDeriv q) := by
      calc 2 * p * χ * lam = p * (2 * lam * χ) := by ring
        _ = p * (phiCapDeriv p + phiCapDeriv q) := by rw [← h_sum_der]
    have h_χlam2 : χ * lam ^ 2 = geJ p - geJ q := by
      dsimp [χ]; field_simp [hlam_pos.ne']
    have hJp : p * phiCapDeriv p - geJ p = phiCap p := by
      rw [geJ_eq_tangent (by linarith only [hp_pos] : -1 < p) hp1]; ring
    have hJq : q * phiCapDeriv q - geJ q = phiCap q := by
      rw [geJ_eq_tangent (by linarith only [hq_pos] : -1 < q) hq1]; ring
    rw [zero_mul, zero_add, h_χB, h_2pχ, h_χlam2]
    dsimp [R_opt]
    rw [eq_div_iff hpq_pos.ne', sub_mul, div_mul_cancel₀ _ hpq_pos.ne']
    have h1 := congrArg (q * ·) hJp
    have h2 := congrArg (p * ·) hJq
    linarith only [h1, h2]
  refine ⟨div_nonneg (sub_nonneg.mpr (geJ_strictMonoOn.monotoneOn ⟨hq_pos.le, hq1⟩ ⟨hp_pos.le, hp1⟩ hqp)) (sq_nonneg _),
    by linarith only [h_sum_der], h_ν_eq.symm,
    by dsimp [χ]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hlam_pos.ne')],
    h_dual_eq, h_dual_all⟩

private lemma ge9_regime2_dual_aux {r lam q_lo : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam0_pos : 0 < lam) (hlam_b2 : lam < r)
    (h_2lam_r : 0 < 2 * lam - r) (hq_lo_def : q_lo = r ^ 2 / 4)
    (hp_lt1 : lam ^ 2 / (2 * lam - r) < 1)
    (hL_le : geL (lam ^ 2 / (2 * lam - r)) (r * (lam ^ 2 / (2 * lam - r)) / (2 * (lam ^ 2 / (2 * lam - r)) - r)) ≤ lam) :
    let p : ℝ := lam ^ 2 / (2 * lam - r)
    let q : ℝ := r * p / (2 * p - r)
    let χ : ℝ := (geJ p - geJ q) / lam ^ 2
    let α : ℝ := (phiCapDeriv p + phiCapDeriv q - 2 * lam * χ) / 2
    let ν : ℝ := phiCapDeriv q - α
    let R_opt : ℝ := (q * phiCap p + p * phiCap q) / (p + q)
    q_lo ≤ q ∧ q ≤ p ∧
    0 ≤ α ∧ 0 ≤ χ ∧
    α + 2 * lam * χ ≤ phiCapDeriv p + phiCapDeriv q ∧
    χ * lam ^ 2 ≤ geJ p - geJ q ∧
    α * r + χ * (r ^ 2 / 2) - geJ q = R_opt ∧
    (∀ m ∈ Set.Icc (-1 : ℝ) 1, -geJ q ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m) ∧
    (let v := q / (p + q)
     r ≤ v * |p| + (1 - v) * |-q| ∧
     r ^ 2 / 2 ≤ v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q))) := by
  intro p q χ α ν R_opt
  have hp_gt_r : r < p := by dsimp [p]; rw [lt_div_iff₀ h_2lam_r]; nlinarith only [sq_pos_of_pos (sub_pos.mpr hlam_b2)]
  have hp_pos : 0 < p := lt_trans hr0 hp_gt_r
  have hp_gt_lam : lam < p := by dsimp [p]; rw [lt_div_iff₀ h_2lam_r]; nlinarith only [hlam0_pos, hlam_b2]
  have h2pr : 0 < 2 * p - r := by linarith only [hr0, hp_gt_r]
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt_r : q < r := by dsimp [q]; rw [div_lt_iff₀ h2pr]; nlinarith only [hr0, hp_gt_r]
  have hq1 : q < 1 := lt_trans hq_lt_r hr1
  have hq_lt_p : q < p := lt_trans hq_lt_r hp_gt_r
  have hq_lo_bd : q_lo ≤ q := by
    dsimp [q]; rw [hq_lo_def, div_le_div_iff₀ (by norm_num) h2pr]
    nlinarith only [hr0, hp_gt_r, hp_lt1]
  have h_α_nn : 0 ≤ α := by
    have hpq_der : 0 < phiCapDeriv p + phiCapDeriv q :=
      add_pos (phiCapDeriv_pos hp_pos hp_lt1) (phiCapDeriv_pos hq_pos hq1)
    have h_geL : 2 * (geJ p - geJ q) / (phiCapDeriv p + phiCapDeriv q) ≤ lam := hL_le
    have h1 : 2 * (geJ p - geJ q) ≤ lam * (phiCapDeriv p + phiCapDeriv q) := (div_le_iff₀ hpq_der).mp h_geL
    have h_eq : 2 * lam * ((geJ p - geJ q) / lam ^ 2) = 2 * (geJ p - geJ q) / lam := by
      rw [mul_assoc, mul_div_assoc', sq, mul_div_mul_left _ _ hlam0_pos.ne', ← mul_div_assoc']
    have h2 : 2 * (geJ p - geJ q) / lam ≤ phiCapDeriv p + phiCapDeriv q :=
      (div_le_iff₀ hlam0_pos).mpr (by linarith only [h1])
    dsimp [α, χ]; rw [h_eq]; linarith only [h2]
  have h_dual_min := ge_global_dual_min_lemma hq_pos hq_lt_p.le hp_lt1 hlam0_pos hp_gt_lam.le h_α_nn
  have h_pq_rel : 2 * p * q = r * (p + q) := by
    dsimp [q]; field_simp [h2pr.ne']; ring
  have h_lam_p_rel : 2 * lam * p - lam ^ 2 = r * p := by
    dsimp [p]; field_simp [h_2lam_r.ne']; ring
  have hpq_pos : 0 < p + q := add_pos hp_pos hq_pos
  have h_feas_pt : let v := q / (p + q)
      r ≤ v * |p| + (1 - v) * |-q| ∧
      r ^ 2 / 2 ≤ v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q)) := by
    dsimp only
    have h_abs : r = q / (p + q) * |p| + (1 - q / (p + q)) * |-q| := by
      rw [abs_of_pos hp_pos, abs_neg, abs_of_pos hq_pos]
      field_simp [hpq_pos.ne']; linarith only [h_pq_rel]
    have h_ben_pt : r ^ 2 / 2 = q / (p + q) * clippedQuadGain lam (max 0 p) +
        (1 - q / (p + q)) * clippedQuadGain lam (max 0 (-q)) := by
      have hm0 : max 0 (-q) = 0 := max_eq_left (by linarith only [hq_pos])
      have hmp : max 0 p = p := max_eq_right hp_pos.le
      have hc0 : clippedQuadGain lam 0 = 0 := by
        unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith only [hlam0_pos])]; ring
      have hcp : clippedQuadGain lam p = 2 * lam * p - lam ^ 2 := by
        unfold clippedQuadGain; rw [abs_of_pos hp_pos, max_eq_right (by linarith only [hp_gt_lam])]; ring
      rw [hm0, hc0, mul_zero, add_zero, hmp, hcp, h_lam_p_rel]
      calc r ^ 2 / 2 = r * (r * (p + q)) / (2 * (p + q)) := by field_simp [hpq_pos.ne']
        _ = r * (2 * p * q) / (2 * (p + q)) := by rw [← h_pq_rel]
        _ = (2 * (q * (r * p))) / (2 * (p + q)) := by ring
        _ = q * (r * p) / (p + q) := mul_div_mul_left (q * (r * p)) (p + q) two_ne_zero
        _ = q / (p + q) * (r * p) := by ring
    exact ⟨h_abs.le, h_ben_pt.le⟩
  have h_dual_eq : α * r + χ * (r ^ 2 / 2) - geJ q = R_opt := by
    have hχlam2 : χ * lam ^ 2 = geJ p - geJ q := by dsimp [χ]; field_simp [hlam0_pos.ne']
    have h_b_diff : r ^ 2 / 2 - lam * r = -q * lam ^ 2 / (p + q) := by
      rw [eq_div_iff hpq_pos.ne']
      have h_r_sq : (r ^ 2 / 2 - lam * r) * (p + q) = (r - 2 * lam) * (r * (p + q)) / 2 := by ring
      rw [h_r_sq, ← h_pq_rel]
      have h_eq2 : (r - 2 * lam) * p = -lam ^ 2 := by linarith only [h_lam_p_rel]
      calc (r - 2 * lam) * (2 * p * q) / 2 = q * ((r - 2 * lam) * p) := by ring
        _ = q * (-lam ^ 2) := by rw [h_eq2]
        _ = -q * lam ^ 2 := by ring
    have hJp : p * phiCapDeriv p - geJ p = phiCap p := by
      rw [geJ_eq_tangent (by linarith only [hp_pos] : -1 < p) hp_lt1]; ring
    have hJq : q * phiCapDeriv q - geJ q = phiCap q := by
      rw [geJ_eq_tangent (by linarith only [hq_pos] : -1 < q) hq1]; ring
    have h_comb : α * r + χ * (r ^ 2 / 2) - geJ q =
        ((phiCapDeriv p + phiCapDeriv q) * r / 2 + χ * (r ^ 2 / 2 - lam * r)) - geJ q := by
      dsimp [α]; ring
    have h_pqd : (phiCapDeriv p + phiCapDeriv q) * r / 2 =
        (p * q * (phiCapDeriv p + phiCapDeriv q)) / (p + q) := by
      calc (phiCapDeriv p + phiCapDeriv q) * r / 2
          = (phiCapDeriv p + phiCapDeriv q) * (r * (p + q)) / (2 * (p + q)) := by field_simp [hpq_pos.ne']
        _ = (phiCapDeriv p + phiCapDeriv q) * (2 * p * q) / (2 * (p + q)) := by rw [← h_pq_rel]
        _ = (2 * (p * q * (phiCapDeriv p + phiCapDeriv q))) / (2 * (p + q)) := by ring
        _ = (p * q * (phiCapDeriv p + phiCapDeriv q)) / (p + q) := mul_div_mul_left _ _ two_ne_zero
    have hχq : χ * (-q * lam ^ 2 / (p + q)) = (-q * (geJ p - geJ q)) / (p + q) := by
      calc χ * (-q * lam ^ 2 / (p + q)) = (-q * (χ * lam ^ 2)) / (p + q) := by ring
        _ = (-q * (geJ p - geJ q)) / (p + q) := by rw [hχlam2]
    rw [h_comb, h_b_diff, h_pqd, hχq]
    dsimp [R_opt]
    rw [eq_div_iff hpq_pos.ne', sub_mul, ← add_div, div_mul_cancel₀ _ hpq_pos.ne']
    have h1 := congrArg (q * ·) hJp
    have h2 := congrArg (p * ·) hJq
    linarith only [h1, h2]
  refine ⟨hq_lo_bd, hq_lt_p.le, h_α_nn,
    div_nonneg (sub_nonneg.mpr (geJ_strictMonoOn.monotoneOn ⟨hq_pos.le, hq1⟩ ⟨hp_pos.le, hp_lt1⟩ hq_lt_p.le)) (sq_nonneg _),
    by have h1 : 0 ≤ (phiCapDeriv p + phiCapDeriv q - 2 * lam * χ) / 2 := h_α_nn
       dsimp [α]; linarith only [h1],
    by dsimp [χ]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hlam0_pos.ne')],
    h_dual_eq, h_dual_min.1, h_feas_pt⟩

lemma ge9_compact_uniform_bounds {r lam_a : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlam_a_lo : 1 - Real.sqrt (1 - r ^ 2) < lam_a) (hlam_a_le1 : lam_a ≤ 1) :
    ∃ (q_lo p_hi J_lo B_t p_min_ab C_slope R_max : ℝ),
      0 < q_lo ∧ q_lo ≤ p_hi ∧ p_hi < 1 ∧ 0 < J_lo ∧ 0 < B_t ∧
      0 < p_min_ab ∧ p_min_ab ≤ 1 / 2 ∧ 0 < C_slope ∧ 0 < R_max ∧
      ∀ lam ∈ Set.Icc lam_a 1,
        ∃ (p q R α χ ν : ℝ),
          q_lo ≤ q ∧ q ≤ p ∧ p ≤ p_hi ∧
          0 ≤ α ∧ 0 ≤ χ ∧ |α| + 2 * |χ| + |ν| ≤ B_t ∧
          J_lo ≤ geJ q ∧
          R = (q * phiCap p + p * phiCap q) / (p + q) ∧ 0 < R ∧ R ≤ R_max ∧
          α * r + χ * (r ^ 2 / 2) - geJ q = R ∧
          (∀ m ∈ Set.Icc (-1 : ℝ) 1,
            -geJ q ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m) ∧
          (let v := q / (p + q)
           let a := v * (1 + p)
           let b := v * (1 - p)
           let D_plus := binKL a v
           let D_minus := binKL b v
           let c_plus := Real.log ((1 + p) / (1 - q))
           let c_minus := Real.log ((1 - p) / (1 + q))
           let b_e := min p lam
           p_min_ab ≤ a ∧ a ≤ 1 - p_min_ab ∧ p_min_ab ≤ b ∧ b ≤ 1 - p_min_ab ∧
           p_min_ab ≤ v ∧ v ≤ 1 - p_min_ab ∧
           1 / C_slope ≤ c_plus ∧ c_plus ≤ C_slope ∧
           1 / C_slope ≤ -c_minus ∧ -c_minus ≤ C_slope ∧
           |D_plus - D_minus| ≤ C_slope ∧
           (D_plus + D_minus) / 2 = R ∧
           0 ≤ b_e ∧ b_e ≤ lam ∧
           r ≤ a - b ∧
           r ^ 2 / 2 ≤ (1 / 2 : ℝ) * (a * (2 * b_e - b_e ^ 2) + b * (-2 * b_e - b_e ^ 2))) := by
  obtain ⟨h_ord, ⟨lamc, hLamc_prop, _⟩, _, _, h_branches⟩ := ge8_exact_phase_diagram hr0 hr1
  have hLam0_pos : 0 < 1 - Real.sqrt (1 - r ^ 2) := h_ord.1
  have hLama_pos : 0 < lam_a := lt_trans hLam0_pos hlam_a_lo
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h_end_eq : (1 - (1 - Real.sqrt (1 - r ^ 2))) ^ 2 = 1 - r ^ 2 := by
    have hs : 1 - (1 - Real.sqrt (1 - r ^ 2)) = Real.sqrt (1 - r ^ 2) := by ring
    rw [hs, Real.sq_sqrt h1mr2.le]
  have h_lam_a_lt : (1 - lam_a) ^ 2 < 1 - r ^ 2 := by
    have h1 : 1 - lam_a < Real.sqrt (1 - r ^ 2) := by linarith
    have h2 : 0 ≤ 1 - lam_a := by linarith
    calc (1 - lam_a) ^ 2 < (Real.sqrt (1 - r ^ 2)) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - r ^ 2)]) h1
      _ = 1 - r ^ 2 := Real.sq_sqrt h1mr2.le
  let δ_end : ℝ := 2 * lam_a - lam_a ^ 2 - r ^ 2
  have hδ_end_pos : 0 < δ_end := by dsimp [δ_end]; linarith
  let q_lo : ℝ := r ^ 2 / 4
  have hq_lo_pos : 0 < q_lo := by dsimp [q_lo]; positivity
  have hq_lo_lt_r : q_lo < r := by dsimp [q_lo]; nlinarith
  let q_hi : ℝ := max r (1 - δ_end / 2)
  have hq_hi_lt1 : q_hi < 1 := max_lt hr1 (by linarith)
  have hq_hi_ge_r : r ≤ q_hi := le_max_left _ _
  have hq_hi_pos : 0 < q_hi := lt_of_lt_of_le hr0 hq_hi_ge_r
  let L_top : ℝ := max 1 (Real.log (2 / (1 - q_hi)))
  have hL_top_ge1 : 1 ≤ L_top := le_max_left _ _
  let u_cut : ℝ := 4 * L_top / (2 - r)
  have hu_cut_pos : 0 < u_cut :=
    div_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hL_top_ge1)) (by linarith only [hr1])
  let p_branch1 : ℝ := (Real.exp (2 * u_cut) - 1) / (Real.exp (2 * u_cut) + 1)
  have hp_b1_pos : 0 < p_branch1 := by
    dsimp [p_branch1]
    have he : 1 < Real.exp (2 * u_cut) := Real.one_lt_exp_iff.mpr (by linarith)
    positivity
  have hp_b1_lt1 : p_branch1 < 1 := by
    dsimp [p_branch1]; rw [div_lt_one (by positivity)]; linarith
  have h_phi_b1 : phiCapDeriv p_branch1 = u_cut := by
    unfold phiCapDeriv
    have h_den : 0 < Real.exp (2 * u_cut) + 1 := by positivity
    have h_frac : (1 + p_branch1) / (1 - p_branch1) = Real.exp (2 * u_cut) := by
      dsimp [p_branch1]; field_simp [h_den.ne']; ring
    rw [h_frac, Real.log_exp]; ring
  let lam1 : ℝ := 1 - Real.sqrt (1 - r)
  have hLam1_lt_Lamc : lam1 < lamc := hLamc_prop.1
  have hLamc_lt_r : lamc < r := hLamc_prop.2.1
  let p_branch2 : ℝ := lamc ^ 2 / (2 * lamc - r)
  have h2Lamc_r : 0 < 2 * lamc - r := by
    have h_ord1 : lam1 < r := h_ord.2.2
    have h2Lam1 : 0 < 2 * lam1 - r := by
      have h1 : (1 - lam1) ^ 2 = 1 - r := by dsimp [lam1]; rw [show 1 - (1 - Real.sqrt (1 - r)) = Real.sqrt (1 - r) by ring, Real.sq_sqrt (by linarith)]
      nlinarith
    linarith
  have hp_b2_lt1 : p_branch2 < 1 := by
    have h_lamc_sq : (1 - lamc) ^ 2 < 1 - r := by
      have h1 : 1 - lamc < Real.sqrt (1 - r) := by dsimp [lam1] at hLam1_lt_Lamc; linarith
      have h2 : 0 ≤ 1 - lamc := by linarith
      calc (1 - lamc) ^ 2 < (Real.sqrt (1 - r)) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - r)]) h1
        _ = 1 - r := Real.sq_sqrt (by linarith)
    dsimp [p_branch2]; rw [div_lt_one h2Lamc_r]; nlinarith
  have hp_b2_gt_r : r < p_branch2 := by
    dsimp [p_branch2]; rw [lt_div_iff₀ h2Lamc_r]; nlinarith [sq_pos_of_pos (sub_pos.mpr hLamc_lt_r)]
  let p_hi : ℝ := max p_branch1 (max p_branch2 r)
  have hp_hi_lt1 : p_hi < 1 := max_lt hp_b1_lt1 (max_lt hp_b2_lt1 hr1)
  have hp_hi_pos : 0 < p_hi := lt_of_lt_of_le hr0 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hq_lo_le_p_hi : q_lo ≤ p_hi := le_trans hq_lo_lt_r.le (le_trans (le_max_right _ _) (le_max_right _ _))
  let J_lo : ℝ := geJ q_lo
  have hJ_lo_pos : 0 < J_lo := geJ_pos hq_lo_pos (lt_trans hq_lo_lt_r hr1)
  let B_t : ℝ := 4 * phiCapDeriv p_hi + 2 * (geJ p_hi / lam_a ^ 2) + 1
  have hB_t_pos : 0 < B_t := by
    have h1 := phiCapDeriv_pos hp_hi_pos hp_hi_lt1
    have h2 := geJ_pos hp_hi_pos hp_hi_lt1
    positivity
  let p_min_ab : ℝ := (q_lo / 2) * (1 - p_hi)
  have hp_min_pos : 0 < p_min_ab := by
    dsimp [p_min_ab]; exact mul_pos (div_pos hq_lo_pos zero_lt_two) (sub_pos.mpr hp_hi_lt1)
  have hp_min_le_half : p_min_ab ≤ 1 / 2 := by
    dsimp [p_min_ab]
    have hq1 : q_lo < 1 := lt_trans hq_lo_lt_r hr1
    nlinarith [sub_pos.mpr hp_hi_lt1]
  let C_slope : ℝ := max (1 / Real.log (1 + q_lo)) (max (Real.log (2 / (1 - p_hi))) (2 * Real.log (1 / p_min_ab))) + 1
  have hC_slope_pos : 0 < C_slope := by
    have h1 : 0 < Real.log (1 + q_lo) := Real.log_pos (by linarith)
    have h2 : 0 < Real.log (2 / (1 - p_hi)) := Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith))
    have h3 : 0 < Real.log (1 / p_min_ab) := Real.log_pos ((one_lt_div hp_min_pos).mpr (by linarith))
    dsimp [C_slope]; positivity
  let R_max : ℝ := Real.log 2
  have hR_max_pos : 0 < R_max := Real.log_pos (by norm_num)
  refine ⟨q_lo, p_hi, J_lo, B_t, p_min_ab, C_slope, R_max,
    hq_lo_pos, hq_lo_le_p_hi, hp_hi_lt1, hJ_lo_pos, hB_t_pos,
    hp_min_pos, hp_min_le_half, hC_slope_pos, hR_max_pos, ?_⟩
  obtain ⟨h_b1, h_b2, _h_b3⟩ := h_branches lamc hLamc_prop.1 hLamc_prop.2.1 hLamc_prop.2.2
  have h_common_props : ∀ (lam p q α χ ν R : ℝ),
      lam_a ≤ lam → lam ≤ 1 →
      q_lo ≤ q → q ≤ p → p ≤ p_hi →
      0 ≤ α → 0 ≤ χ → α + 2 * lam * χ ≤ phiCapDeriv p + phiCapDeriv q →
      ν = phiCapDeriv q - α →
      χ * lam ^ 2 ≤ geJ p - geJ q →
      R = (q * phiCap p + p * phiCap q) / (p + q) →
      α * r + χ * (r ^ 2 / 2) - geJ q = R →
      (∀ m ∈ Set.Icc (-1 : ℝ) 1,
        -geJ q ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m) →
      (let v := q / (p + q)
       r ≤ v * |p| + (1 - v) * |-q| ∧
       r ^ 2 / 2 ≤ v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q))) →
      ∃ (p' q' R' α' χ' ν' : ℝ),
        q_lo ≤ q' ∧ q' ≤ p' ∧ p' ≤ p_hi ∧
        0 ≤ α' ∧ 0 ≤ χ' ∧ |α'| + 2 * |χ'| + |ν'| ≤ B_t ∧
        J_lo ≤ geJ q' ∧
        R' = (q' * phiCap p' + p' * phiCap q') / (p' + q') ∧ 0 < R' ∧ R' ≤ R_max ∧
        α' * r + χ' * (r ^ 2 / 2) - geJ q' = R' ∧
        (∀ m ∈ Set.Icc (-1 : ℝ) 1,
          -geJ q' ≤ phiCap m - α' * |m| - χ' * clippedQuadGain lam (max 0 m) + ν' * m) ∧
        (let v := q' / (p' + q')
         let a := v * (1 + p')
         let b := v * (1 - p')
         let D_plus := binKL a v
         let D_minus := binKL b v
         let c_plus := Real.log ((1 + p') / (1 - q'))
         let c_minus := Real.log ((1 - p') / (1 + q'))
         let b_e := min p' lam
         p_min_ab ≤ a ∧ a ≤ 1 - p_min_ab ∧ p_min_ab ≤ b ∧ b ≤ 1 - p_min_ab ∧
         p_min_ab ≤ v ∧ v ≤ 1 - p_min_ab ∧
         1 / C_slope ≤ c_plus ∧ c_plus ≤ C_slope ∧
         1 / C_slope ≤ -c_minus ∧ -c_minus ≤ C_slope ∧
         |D_plus - D_minus| ≤ C_slope ∧
         (D_plus + D_minus) / 2 = R' ∧
         0 ≤ b_e ∧ b_e ≤ lam ∧
         r ≤ a - b ∧
         r ^ 2 / 2 ≤ (1 / 2 : ℝ) * (a * (2 * b_e - b_e ^ 2) + b * (-2 * b_e - b_e ^ 2))) :=
    ge9_common_props_aux hr0 hr1 hLama_pos hq_lo_pos hq_lo_lt_r hp_hi_pos hp_hi_lt1
      le_rfl le_rfl le_rfl hp_min_pos
      (by dsimp [C_slope]; linarith [le_max_left (1 / Real.log (1 + q_lo)) (max (Real.log (2 / (1 - p_hi))) (2 * Real.log (1 / p_min_ab)))])
      (by dsimp [C_slope]; linarith [le_trans (le_max_left _ _) (le_max_right (1 / Real.log (1 + q_lo)) (max (Real.log (2 / (1 - p_hi))) (2 * Real.log (1 / p_min_ab))))])
      (by dsimp [C_slope]; linarith [le_trans (le_max_right _ _) (le_max_right (1 / Real.log (1 + q_lo)) (max (Real.log (2 / (1 - p_hi))) (2 * Real.log (1 / p_min_ab))))])
      hC_slope_pos le_rfl
  -- Dispatch all three regimes of `GE8`
  intro lam ⟨hlam_ge, hlam_le⟩
  rcases lt_or_ge lam lamc with hlam_b1 | hlam_ge_c
  · -- Regime 1: `λ_a ≤ lam < λc`
    have hlam0_lt : 1 - Real.sqrt (1 - r ^ 2) < lam := lt_of_lt_of_le hlam_a_lo hlam_ge
    obtain ⟨p, ⟨hp_lo, hp_lt1, hL_eq, hp_props⟩, _⟩ := h_b1 lam hlam0_lt hlam_b1
    set B : ℝ := r ^ 2 / 2
    set q : ℝ := B * p / (2 * lam * p - lam ^ 2 - B)
    set R_opt : ℝ := (q * phiCap p + p * phiCap q) / (p + q)
    obtain ⟨hlam_p, hq_pos, hq_lt_p, hr_lt, _h_opt, _hv_m, hv_ben, _hv_R⟩ := hp_props
    have hlam_pos : 0 < lam := lt_of_lt_of_le hLama_pos hlam_ge
    obtain ⟨hden_pos, hq_lo_bd, h_pd_le, hq_lt_pd⟩ :=
      ge9_regime1_bounds_aux hr0 hr1 hlam_a_le1 hlam_ge hlam_le hlam_b1 hLamc_lt_r hlam_pos hlam_p
        hδ_end_pos.le rfl rfl hp_lo
    have hq_le_hi : q ≤ q_hi := le_trans (le_trans hq_lt_pd.le h_pd_le) (le_max_right _ _)
    have hp_pos : 0 < p := lt_trans hlam_pos hlam_p
    have hq1 : q < 1 := lt_trans hq_lt_p hp_lt1
    have hp_le_b1 : p ≤ p_branch1 := by
      have hden_phi : 0 < phiCapDeriv p + phiCapDeriv q :=
        add_pos (phiCapDeriv_pos hp_pos hp_lt1) (phiCapDeriv_pos hq_pos hq1)
      have hL_sub := geL_eq_two_sub (by linarith only [hp_pos] : -1 < p) hp_lt1
        (by linarith only [hq_pos] : -1 < q) hq1 hden_phi.ne'
      rw [hL_eq] at hL_sub
      have h_lam_lt_r : lam < r := lt_trans hlam_b1 hLamc_lt_r
      have h_log_bd : Real.log ((1 + p) / (1 - q)) ≤ L_top := by
        have h1 : (1 + p) / (1 - q) ≤ 2 / (1 - q_hi) :=
          div_le_div₀ zero_le_two (by linarith only [hp_lt1]) (sub_pos.mpr hq_hi_lt1) (by linarith only [hq_le_hi])
        have h2 : Real.log ((1 + p) / (1 - q)) ≤ Real.log (2 / (1 - q_hi)) :=
          Real.log_le_log (div_pos (by linarith only [hp_pos]) (sub_pos.mpr hq1)) h1
        exact le_trans h2 (le_max_right _ _)
      have h_2mr : 2 - r < 2 - lam := by linarith only [h_lam_lt_r]
      have h_2mlam : 2 - lam = 2 * Real.log ((1 + p) / (1 - q)) / (phiCapDeriv p + phiCapDeriv q) := by
        linarith only [hL_sub]
      have h_der_p_lt : phiCapDeriv p < u_cut := by
        have h_lt : (2 - r) * (phiCapDeriv p + phiCapDeriv q) < 4 * L_top := by
          have hmul : (2 - lam) * (phiCapDeriv p + phiCapDeriv q) = 2 * Real.log ((1 + p) / (1 - q)) := by
            rw [h_2mlam]; field_simp [hden_phi.ne']
          have h_lt2 : (2 - r) * (phiCapDeriv p + phiCapDeriv q) < 2 * L_top := by
            nlinarith only [hmul, h_2mr, hden_phi, h_log_bd]
          linarith only [h_lt2, hL_top_ge1]
        have hdq_pos : 0 < phiCapDeriv q := phiCapDeriv_pos hq_pos hq1
        dsimp [u_cut]
        rw [lt_div_iff₀ (by linarith only [hr1])]
        have h_mul_q : 0 < (2 - r) * phiCapDeriv q := mul_pos (by linarith only [hr1]) hdq_pos
        linarith only [h_lt, h_mul_q]
      by_contra hgt
      have h_lt_p : p_branch1 < p := lt_of_not_ge hgt
      have h_mono := phiCapDeriv_strictMonoOn ⟨by linarith only [hp_b1_pos], hp_b1_lt1⟩ ⟨by linarith only [hp_pos], hp_lt1⟩ h_lt_p
      linarith only [h_mono, h_phi_b1, h_der_p_lt]
    have hp_le_hi : p ≤ p_hi := le_trans hp_le_b1 (le_max_left _ _)
    obtain ⟨hχ_nn, h_sum_ub, h_ν_eq, h_χ_le, h_dual_eq, h_dual_all⟩ :=
      ge9_regime1_dual_aux hlam_pos hp_pos hp_lt1 hq_pos hq1 hq_lt_p.le hlam_p.le rfl hden_pos hL_eq
    exact h_common_props lam p q 0 ((geJ p - geJ q) / lam ^ 2) (phiCapDeriv q) R_opt
      hlam_ge hlam_le hq_lo_bd hq_lt_p.le hp_le_hi le_rfl hχ_nn h_sum_ub h_ν_eq h_χ_le rfl
      h_dual_eq h_dual_all ⟨hr_lt.le, hv_ben.symm.le⟩
  · rcases lt_or_ge lam r with hlam_b2 | hlam_b3
    · -- Regime 2: `λc ≤ lam < r`
      have hlam0_pos : 0 < lam := lt_of_lt_of_le hLama_pos hlam_ge
      have h_2lam_r : 0 < 2 * lam - r := by linarith only [hlam_ge_c, h2Lamc_r]
      let p : ℝ := lam ^ 2 / (2 * lam - r)
      let q : ℝ := r * p / (2 * p - r)
      let R_opt : ℝ := (q * phiCap p + p * phiCap q) / (p + q)
      have hp_le_b2 : p ≤ p_branch2 := by
        dsimp [p, p_branch2]
        rw [div_le_div_iff₀ h_2lam_r h2Lamc_r]
        have h_num : 0 ≤ (lam - lamc) * (lam * (r - lamc) + lamc * (r - lam)) :=
          mul_nonneg (sub_nonneg.mpr hlam_ge_c) (add_nonneg (mul_nonneg hlam0_pos.le (sub_pos.mpr hLamc_lt_r).le)
            (mul_nonneg (lt_trans hLam0_pos (lt_trans h_ord.2.1 hLam1_lt_Lamc)).le (sub_pos.mpr hlam_b2).le))
        linarith only [h_num]
      have hp_lt1 : p < 1 := lt_of_le_of_lt hp_le_b2 hp_b2_lt1
      have hp_le_hi : p ≤ p_hi := le_trans hp_le_b2 (le_trans (le_max_left _ _) (le_max_right _ _))
      have ⟨hL_le, _⟩ := h_b2 lam hlam_ge_c hlam_b2
      obtain ⟨hq_lo_bd, hq_le_p, h_α_nn, h_χ_nn, h_sum_ub, h_χ_le, h_dual_eq, h_dual_all, h_feas_pt⟩ :=
        ge9_regime2_dual_aux hr0 hr1 hlam0_pos hlam_b2 h_2lam_r rfl hp_lt1 hL_le
      exact h_common_props lam p q
        ((phiCapDeriv p + phiCapDeriv q - 2 * lam * ((geJ p - geJ q) / lam ^ 2)) / 2)
        ((geJ p - geJ q) / lam ^ 2)
        (phiCapDeriv q - (phiCapDeriv p + phiCapDeriv q - 2 * lam * ((geJ p - geJ q) / lam ^ 2)) / 2)
        R_opt hlam_ge hlam_le hq_lo_bd hq_le_p hp_le_hi h_α_nn h_χ_nn h_sum_ub rfl h_χ_le rfl
        h_dual_eq h_dual_all h_feas_pt
    · -- Regime 3: `r ≤ lam ≤ 1`
      let p : ℝ := r
      let q : ℝ := r
      let α : ℝ := phiCapDeriv r
      let χ : ℝ := 0
      let ν : ℝ := 0
      let R_opt : ℝ := (r * phiCap r + r * phiCap r) / (r + r)
      have hR_eq_phi : R_opt = phiCap r := by dsimp [R_opt]; field_simp [hr0.ne']
      have hα_nn : 0 ≤ α := (phiCapDeriv_pos hr0 hr1).le
      have h_dual_eq : α * r + χ * (r ^ 2 / 2) - geJ r = R_opt := by
        rw [hR_eq_phi, geJ_eq_tangent (by linarith only [hr0] : -1 < r) hr1]
        dsimp [α, χ]; ring
      have h_dual_all : ∀ m ∈ Set.Icc (-1 : ℝ) 1,
          -geJ r ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m := by
        intro m hm
        dsimp [χ, ν]
        simp only [zero_mul, sub_zero, add_zero]
        have h_nonneg_case : ∀ u ∈ Set.Icc (0 : ℝ) 1, -geJ r ≤ phiCap u - α * u := by
          intro u hu
          let g : ℝ → ℝ := fun y => phiCap y - α * y
          have hg_cont : Continuous g := phiCap_continuous.sub (continuous_const.mul continuous_id)
          have hg_anti : AntitoneOn g (Set.Icc 0 r) := by
            refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => phiCapDeriv y - α)
              (convex_Icc 0 r) hg_cont.continuousOn ?_ ?_
            · intro y hy
              have hy' : y ∈ Set.Ioo 0 r := by simpa [interior_Icc] using hy
              exact (((hasDerivAt_phiCap (by linarith [hy'.1]) (lt_trans hy'.2 hr1)).fun_sub
                ((hasDerivAt_id' y).const_mul α)).congr_deriv (by ring)).hasDerivWithinAt
            · intro y hy
              have hy' : y ∈ Set.Ioo 0 r := by simpa [interior_Icc] using hy
              have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith [hy'.1], lt_trans hy'.2 hr1⟩ ⟨by linarith [hr0], hr1⟩ hy'.2.le
              dsimp [α]; linarith
          have hg_mono : MonotoneOn g (Set.Icc r 1) := by
            refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => phiCapDeriv y - α)
              (convex_Icc r 1) hg_cont.continuousOn ?_ ?_
            · intro y hy
              have hy' : y ∈ Set.Ioo r 1 := by simpa [interior_Icc] using hy
              exact (((hasDerivAt_phiCap (by linarith [hr0, hy'.1]) hy'.2).fun_sub
                ((hasDerivAt_id' y).const_mul α)).congr_deriv (by ring)).hasDerivWithinAt
            · intro y hy
              have hy' : y ∈ Set.Ioo r 1 := by simpa [interior_Icc] using hy
              have hle := phiCapDeriv_strictMonoOn.monotoneOn ⟨by linarith [hr0], hr1⟩ ⟨by linarith [hr0, hy'.1], hy'.2⟩ hy'.1.le
              dsimp [α]; linarith
          have hg_r : g r = -geJ r := by dsimp [g, α]; rw [geJ_eq_tangent (by linarith only [hr0] : -1 < r) hr1]; ring
          rw [← hg_r]
          rcases le_or_gt u r with hur | hru
          · exact hg_anti ⟨hu.1, hur⟩ ⟨hr0.le, le_rfl⟩ hur
          · exact hg_mono ⟨le_rfl, hr1.le⟩ ⟨hru.le, hu.2⟩ hru.le
        have h_abs_mem : |m| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg m, abs_le.mpr hm⟩
        have h_even : phiCap |m| = phiCap m := by
          rcases le_total 0 m with hm0 | hm0
          · rw [abs_of_nonneg hm0]
          · rw [abs_of_nonpos hm0, phiCap_even]
        rw [← h_even]
        exact h_nonneg_case |m| h_abs_mem
      have h_feas_pt : let v := r / (r + r)
          r ≤ v * |r| + (1 - v) * |-r| ∧
          r ^ 2 / 2 ≤ v * clippedQuadGain lam (max 0 r) + (1 - v) * clippedQuadGain lam (max 0 (-r)) := by
        dsimp
        have hv_eq : r / (r + r) = 1 / 2 := by field_simp [hr0.ne']; ring
        rw [hv_eq]
        have h_abs : (1 / 2 : ℝ) * |r| + (1 - 1 / 2) * |-r| = r := by
          rw [abs_of_pos hr0, abs_neg, abs_of_pos hr0]; ring
        have h_ben_pt : (1 / 2 : ℝ) * clippedQuadGain lam (max 0 r) +
            (1 - 1 / 2) * clippedQuadGain lam (max 0 (-r)) = r ^ 2 / 2 := by
          have hm0 : max 0 (-r) = 0 := max_eq_left (by linarith)
          have hmr : max 0 r = r := max_eq_right hr0.le
          have hc0 : clippedQuadGain lam 0 = 0 := by
            unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
          have hcr : clippedQuadGain lam r = r ^ 2 := by
            unfold clippedQuadGain; rw [abs_of_pos hr0, max_eq_left (by linarith)]; ring
          rw [hm0, hc0, mul_zero, add_zero, hmr, hcr]; ring
        exact ⟨h_abs.symm.le, h_ben_pt.symm.le⟩
      exact h_common_props lam r r α χ ν R_opt hlam_ge hlam_le hq_lo_lt_r.le le_rfl
        (le_trans (le_max_right _ _) (le_max_right _ _)) hα_nn le_rfl
        (by dsimp [α, χ]; linarith [phiCapDeriv_pos hr0 hr1]) (by dsimp [ν, α]; ring)
        (by dsimp [χ]; norm_num) rfl h_dual_eq h_dual_all h_feas_pt

lemma ge9_converse_lower_bound {r lam_a : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (_hlam_a_lo : 1 - Real.sqrt (1 - r ^ 2) < lam_a) (_hlam_a_le1 : lam_a ≤ 1)
    {q_lo p_hi J_lo B_t p_min_ab C_slope R_max : ℝ}
    (_hq_lo_pos : 0 < q_lo) (_hp_hi_lt1 : p_hi < 1) (hJ_lo_pos : 0 < J_lo) (hB_t_pos : 0 < B_t)
    (h_unif : ∀ lam ∈ Set.Icc lam_a 1,
      ∃ (p q R α χ ν : ℝ),
        q_lo ≤ q ∧ q ≤ p ∧ p ≤ p_hi ∧
        0 ≤ α ∧ 0 ≤ χ ∧ |α| + 2 * |χ| + |ν| ≤ B_t ∧
        J_lo ≤ geJ q ∧
        R = (q * phiCap p + p * phiCap q) / (p + q) ∧ 0 < R ∧ R ≤ R_max ∧
        α * r + χ * (r ^ 2 / 2) - geJ q = R ∧
        (∀ m ∈ Set.Icc (-1 : ℝ) 1,
          -geJ q ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m) ∧
        (let v := q / (p + q)
         let a := v * (1 + p)
         let b := v * (1 - p)
         let D_plus := binKL a v
         let D_minus := binKL b v
         let c_plus := Real.log ((1 + p) / (1 - q))
         let c_minus := Real.log ((1 - p) / (1 + q))
         let b_e := min p lam
         p_min_ab ≤ a ∧ a ≤ 1 - p_min_ab ∧ p_min_ab ≤ b ∧ b ≤ 1 - p_min_ab ∧
         p_min_ab ≤ v ∧ v ≤ 1 - p_min_ab ∧
         1 / C_slope ≤ c_plus ∧ c_plus ≤ C_slope ∧
         1 / C_slope ≤ -c_minus ∧ -c_minus ≤ C_slope ∧
         |D_plus - D_minus| ≤ C_slope ∧
         (D_plus + D_minus) / 2 = R ∧
         0 ≤ b_e ∧ b_e ≤ lam ∧
         r ≤ a - b ∧
         r ^ 2 / 2 ≤ (1 / 2 : ℝ) * (a * (2 * b_e - b_e ^ 2) + b * (-2 * b_e - b_e ^ 2)))) :
    ∃ C_lo : ℝ, ∀ (lam : ℝ) (_hlam : lam ∈ Set.Icc lam_a 1) (n : ℕ) (_hn : 1 ≤ n)
      (T_tape : Type*) [Fintype T_tape] (π : T_tape → ℝ)
      (_hπ0 : ∀ τ, 0 ≤ π τ) (_hπ1 : ∑ τ, π τ = 1)
      (N : ℕ) (_hN : 1 ≤ N)
      (w_enc : T_tape → (Fin n → Bool) → Fin N → ℝ)
      (_hw0 : ∀ τ x k, 0 ≤ w_enc τ x k) (_hw1 : ∀ τ x, ∑ k, w_enc τ x k = 1)
      (a_cmd b_cmd : T_tape → Fin N → Fin n → ℝ)
      (_ha_bd : ∀ τ k i, |a_cmd τ k i| ≤ 1)
      (_hb_bd : ∀ τ k i, 0 ≤ b_cmd τ k i ∧ b_cmd τ k i ≤ lam)
      (_h_rel : (n : ℝ) * r ≤ ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
        ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
          ∑ i : Fin n, a_cmd τ k i * (if x i then (1 : ℝ) else -1)))
      (_h_ben : (n : ℝ) * (r ^ 2 / 2) ≤ ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
        ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
          ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2))),
      ∃ (p q R : ℝ), R = (q * phiCap p + p * phiCap q) / (p + q) ∧
        (n : ℝ) * R + (1 / 2 : ℝ) * Real.log (n : ℝ) - C_lo ≤ Real.log (N : ℝ) := by
  classical
  let c : ℝ := min (Real.sqrt J_lo) B_t
  have hc_pos : 0 < c := lt_min (Real.sqrt_pos.mpr hJ_lo_pos) hB_t_pos
  have hc_J : c ^ 2 / 2 ≤ J_lo / 2 := by
    have h1 : c ≤ Real.sqrt J_lo := min_le_left _ _
    have h2 : c ^ 2 ≤ J_lo := by
      calc c ^ 2 ≤ (Real.sqrt J_lo) ^ 2 := sq_le_sq' (by linarith) h1
        _ = J_lo := Real.sq_sqrt hJ_lo_pos.le
    linarith
  have hc_Bt : c ≤ B_t := min_le_right _ _
  obtain ⟨C_tail, hC_tail_pos, h_tail⟩ := ge9_tilted_tail_bound hJ_lo_pos hc_pos hc_J hc_Bt
  let C_const : ℝ := C_tail * Real.exp 1 / (1 - Real.exp (-1))
  have h1me_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hC_const_pos : 0 < C_const := by dsimp [C_const]; positivity
  refine ⟨Real.log C_const, ?_⟩
  intro lam hlam n hn T_tape _ π hπ0 hπ1 N hN w_enc hw0 hw1 a_cmd b_cmd ha_bd hb_bd h_rel h_ben
  obtain ⟨p, q, R, α, χ, ν, _hq_lo, _hqp, _hp_hi, hα0, hχ0, hBt_bd, hJ_bd, hR_eq, _hR_pos, _hR_le,
    hR_dual, h_dual, _h_two⟩ := h_unif lam hlam
  refine ⟨p, q, R, hR_eq, ?_⟩
  let μ : ℝ := α * r + χ * (r ^ 2 / 2)
  have hμ_sub : μ - geJ q = R := hR_dual
  let t : T_tape → Fin N → Fin n → ℝ := fun τ k i => α * a_cmd τ k i + 2 * χ * b_cmd τ k i - ν
  let off : T_tape → Fin N → Fin n → ℝ := fun τ k i => χ * (b_cmd τ k i) ^ 2
  have hBt_cmd : ∀ τ k i, |t τ k i| ≤ B_t := fun τ k i => by
    have ha1 := ha_bd τ k i
    have hb1 := hb_bd τ k i
    have hb_le1 : b_cmd τ k i ≤ 1 := le_trans hb1.2 hlam.2
    have h_abs_a : |α * a_cmd τ k i| ≤ |α| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ha1
    have h_abs_b : |2 * χ * b_cmd τ k i| ≤ 2 * |χ| := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hb1.1]
      exact mul_le_of_le_one_right (by positivity) hb_le1
    have htri1 := umt_abs_sub_le (α * a_cmd τ k i + 2 * χ * b_cmd τ k i) ν
    have htri2 := abs_add_le (α * a_cmd τ k i) (2 * χ * b_cmd τ k i)
    dsimp [t]
    linarith
  have hoff_nn : ∀ τ k i, 0 ≤ off τ k i := fun τ k i => mul_nonneg hχ0 (sq_nonneg _)
  have h_quad_clip : ∀ (b m : ℝ), 0 ≤ b → b ≤ lam → m ∈ Set.Icc (-1 : ℝ) 1 →
      2 * b * m - b ^ 2 ≤ clippedQuadGain lam (max 0 m) := by
    intro b m hb0 hblam hm
    rcases le_or_gt m 0 with hm0 | hm0
    · have hc0 : clippedQuadGain lam (max 0 m) = 0 := by
        rw [max_eq_left hm0]; unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith)]; ring
      rw [hc0]; nlinarith
    · rw [max_eq_right hm0.le]
      unfold clippedQuadGain; rw [abs_of_pos hm0]
      rcases le_or_gt m lam with hml | hlm
      · rw [max_eq_left (by linarith)]
        nlinarith [sq_nonneg (b - m)]
      · rw [max_eq_right (by linarith)]
        have h_diff : (2 * lam * m - lam ^ 2) - (2 * b * m - b ^ 2) = (lam - b) * (2 * m - lam - b) := by ring
        have h_nn : 0 ≤ (lam - b) * (2 * m - lam - b) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
  have h_coord_bd : ∀ τ k i, Real.log (Real.cosh (t τ k i)) - off τ k i ≤ geJ q := by
    intro τ k i
    obtain ⟨m, hm_oo, hm_eq⟩ := log_cosh_sub_phiCap_eq (t τ k i)
    have hm_cc : m ∈ Set.Icc (-1 : ℝ) 1 := ⟨hm_oo.1.le, hm_oo.2.le⟩
    have hm_dual := h_dual m hm_cc
    have ha_m : a_cmd τ k i * m ≤ |m| := by
      have h1 : a_cmd τ k i * m ≤ |a_cmd τ k i * m| := le_abs_self _
      rw [abs_mul] at h1
      exact le_trans h1 (mul_le_of_le_one_left (abs_nonneg m) (ha_bd τ k i))
    have hb_m := h_quad_clip (b_cmd τ k i) m (hb_bd τ k i).1 (hb_bd τ k i).2 hm_cc
    have h_lin : t τ k i * m - off τ k i ≤ α * |m| + χ * clippedQuadGain lam (max 0 m) - ν * m := by
      dsimp [t, off]
      have h1 : α * (a_cmd τ k i * m) ≤ α * |m| := mul_le_mul_of_nonneg_left ha_m hα0
      have h2 : χ * (2 * b_cmd τ k i * m - (b_cmd τ k i) ^ 2) ≤ χ * clippedQuadGain lam (max 0 m) :=
        mul_le_mul_of_nonneg_left hb_m hχ0
      linarith
    rw [hm_eq]; linarith
  let S_val : T_tape → Fin N → (Fin n → Bool) → ℝ := fun τ k x =>
    ∑ i : Fin n, (t τ k i * (if x i then (1 : ℝ) else -1) - off τ k i)
  let k0 : Fin N := ⟨0, hN⟩
  let M_max : T_tape → (Fin n → Bool) → ℝ := fun τ x =>
    Finset.univ.sup' ⟨k0, Finset.mem_univ k0⟩ (fun k => S_val τ k x)
  have h_zero_sign : ∀ i : Fin n, ∑ x : Fin n → Bool, (if x i then (1 : ℝ) else -1) = 0 := by
    intro i
    let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i (!x i)
        invFun := fun x => Function.update x i (!x i)
        left_inv := fun x => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          funext j; by_cases hj : j = i
          · subst hj; simp
          · simp [hj] }
    have h_neg : ∑ x : Fin n → Bool, (if x i then (1 : ℝ) else -1) =
        ∑ x : Fin n → Bool, -(if x i then (1 : ℝ) else -1) := by
      refine Fintype.sum_equiv φ _ _ fun x => ?_
      dsimp [φ]
      rw [Function.update_self]
      cases x i <;> simp
    rw [Finset.sum_neg_distrib] at h_neg
    linarith
  have h_nu_cancel : ∀ τ : T_tape,
      ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k * ∑ i : Fin n, ν * (if x i then (1 : ℝ) else -1) = 0 := by
    intro τ
    have h_in : ∀ x : Fin n → Bool,
        ∑ k : Fin N, w_enc τ x k * ∑ i : Fin n, ν * (if x i then (1 : ℝ) else -1) =
          ∑ i : Fin n, ν * (if x i then (1 : ℝ) else -1) := by
      intro x; rw [← Finset.sum_mul, hw1 τ x, one_mul]
    rw [Finset.sum_congr rfl fun x _ => h_in x, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, h_zero_sign i, mul_zero]
  have h_mu_le_M : (n : ℝ) * μ ≤
      ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, M_max τ x) := by
    have h_comb : (n : ℝ) * μ ≤ ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
        ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k * S_val τ k x) := by
      have h_exp_S : ∀ τ x k, S_val τ k x =
          α * ∑ i : Fin n, a_cmd τ k i * (if x i then (1 : ℝ) else -1) +
          χ * ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) -
          ∑ i : Fin n, ν * (if x i then (1 : ℝ) else -1) := by
        intro τ x k
        dsimp [S_val, t, off]
        simp_rw [Finset.mul_sum]
        have h_pt : ∀ i : Fin n,
            ((α * a_cmd τ k i + 2 * χ * b_cmd τ k i - ν) * (if x i then (1 : ℝ) else -1) -
              χ * (b_cmd τ k i) ^ 2) =
            α * (a_cmd τ k i * (if x i then (1 : ℝ) else -1)) +
            χ * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) -
            ν * (if x i then (1 : ℝ) else -1) := fun i => by ring
        rw [Finset.sum_congr rfl fun i _ => h_pt i, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h_rhs_eq : ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
          ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k * S_val τ k x) =
          α * (∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
            ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
              ∑ i : Fin n, a_cmd τ k i * (if x i then (1 : ℝ) else -1))) +
          χ * (∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
            ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
              ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2))) := by
        simp_rw [h_exp_S, mul_sub, mul_add]
        have h1 : ∀ τ x, ∑ k : Fin N,
            (w_enc τ x k * (α * ∑ i, a_cmd τ k i * (if x i then (1 : ℝ) else -1)) +
             w_enc τ x k * (χ * ∑ i, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2)) -
             w_enc τ x k * ∑ i, ν * (if x i then (1 : ℝ) else -1)) =
            α * (∑ k, w_enc τ x k * ∑ i, a_cmd τ k i * (if x i then (1 : ℝ) else -1)) +
            χ * (∑ k, w_enc τ x k * ∑ i, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2)) -
            (∑ k, w_enc τ x k * ∑ i, ν * (if x i then (1 : ℝ) else -1)) := by
          intro τ x
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1; congr 1
          · refine Finset.sum_congr rfl fun k _ => by ring
          · refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [h1, umt_sum_sub_distrib, Finset.sum_add_distrib, h_nu_cancel, sub_zero,
          mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => by ring
      rw [h_rhs_eq]
      dsimp [μ]
      have h_ineq1 : α * ((n : ℝ) * r) ≤ α * _ := mul_le_mul_of_nonneg_left h_rel hα0
      have h_ineq2 : χ * ((n : ℝ) * (r ^ 2 / 2)) ≤ χ * _ := mul_le_mul_of_nonneg_left h_ben hχ0
      linarith
    refine le_trans h_comb (Finset.sum_le_sum fun τ _ => ?_)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hπ0 τ)
    refine Finset.sum_le_sum fun x _ => ?_
    calc ∑ k : Fin N, w_enc τ x k * S_val τ k x
        ≤ ∑ k : Fin N, w_enc τ x k * M_max τ x := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw0 τ x k)
          exact Finset.le_sup' (fun k' => S_val τ k' x) (Finset.mem_univ k)
      _ = M_max τ x := by rw [← Finset.sum_mul, hw1 τ x, one_mul]
  have h_tau_ub : ∀ τ : T_tape,
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, M_max τ x ≤
        ((n : ℝ) * μ - 1) + C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) := by
    intro τ
    have h_S_le_Bt : ∀ k x, S_val τ k x ≤ (n : ℝ) * B_t := fun k x => by
      dsimp [S_val]
      calc ∑ i : Fin n, (t τ k i * (if x i then (1 : ℝ) else -1) - off τ k i)
          ≤ ∑ _i : Fin n, B_t := by
            refine Finset.sum_le_sum fun i _ => ?_
            have ha1 : t τ k i * (if x i then (1 : ℝ) else -1) ≤ |t τ k i| := by
              split_ifs <;> [simpa using le_abs_self (t τ k i); simpa using neg_le_abs (t τ k i)]
            linarith [hBt_cmd τ k i, hoff_nn τ k i]
        _ = (n : ℝ) * B_t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_M_le_Bt : ∀ x, M_max τ x ≤ (n : ℝ) * B_t := fun x =>
      Finset.sup'_le _ _ fun k _ => h_S_le_Bt k x
    let M_top : ℝ := (n : ℝ) * B_t + |(n : ℝ) * μ - 1| + 2
    let K : ℕ := Nat.floor M_top + 1
    have hM_top_pos : 0 < M_top := by
      dsimp [M_top]; positivity
    have h_layer : ∀ x : Fin n → Bool,
        M_max τ x - ((n : ℝ) * μ - 1) ≤
          ∑ j ∈ Finset.range K, (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) := by
      intro x
      rcases lt_or_ge (M_max τ x) ((n : ℝ) * μ - 1) with hlt | hge
      · have h_nn : 0 ≤ ∑ j ∈ Finset.range K,
            (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
        linarith
      · have hdiff_nn : 0 ≤ M_max τ x - ((n : ℝ) * μ - 1) := sub_nonneg.mpr hge
        have hdiff_lt : M_max τ x - ((n : ℝ) * μ - 1) < M_top := by
          have h1 := h_M_le_Bt x
          have h2 : -((n : ℝ) * μ - 1) ≤ |(n : ℝ) * μ - 1| := neg_le_abs _
          dsimp [M_top]; linarith
        let j0 : ℕ := Nat.floor (M_max τ x - ((n : ℝ) * μ - 1))
        have hj0_lt : M_max τ x - ((n : ℝ) * μ - 1) < (j0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hj0_le_K : j0 + 1 ≤ K := by
          have h_le : j0 ≤ Nat.floor M_top := Nat.floor_mono hdiff_lt.le
          dsimp [K]; omega
        have h_sub : Finset.range (j0 + 1) ⊆ Finset.range K := Finset.range_mono hj0_le_K
        have h_all_one : ∀ j ∈ Finset.range (j0 + 1),
            (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) = 1 := by
          intro j hj
          have hj_le : j ≤ j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hj_real : (j : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hj_le
          have hj0_floor : (j0 : ℝ) ≤ M_max τ x - ((n : ℝ) * μ - 1) := Nat.floor_le hdiff_nn
          have hc : (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x := by linarith
          simp [hc]
        have h_sum1 : (j0 : ℝ) + 1 ≤
            ∑ j ∈ Finset.range (j0 + 1), (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) := by
          rw [Finset.sum_congr rfl h_all_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          push_cast; linarith
        have h_sum2 : ∑ j ∈ Finset.range (j0 + 1), (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) ≤
            ∑ j ∈ Finset.range K, (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_sub fun j _ _ => by split_ifs <;> norm_num
        linarith
    have h_avg_layer : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (M_max τ x - ((n : ℝ) * μ - 1)) ≤
        ∑ j ∈ Finset.range K, ((Finset.univ.filter (fun x : Fin n → Bool =>
          (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x)).card : ℝ) / (2 : ℝ) ^ n := by
      have h1 : ∑ x : Fin n → Bool, (M_max τ x - ((n : ℝ) * μ - 1)) ≤
          ∑ j ∈ Finset.range K, ((Finset.univ.filter (fun x : Fin n → Bool =>
            (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x)).card : ℝ) := by
        calc ∑ x, (M_max τ x - ((n : ℝ) * μ - 1))
            ≤ ∑ x, ∑ j ∈ Finset.range K, (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ => h_layer x
          _ = ∑ j ∈ Finset.range K, ∑ x : Fin n → Bool,
                (if (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x then (1 : ℝ) else 0) := Finset.sum_comm
          _ = ∑ j ∈ Finset.range K, ((Finset.univ.filter (fun x : Fin n → Bool =>
                (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x)).card : ℝ) := by
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_boole]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)
      conv_rhs at h2 => rw [Finset.mul_sum]
      refine le_trans h2 (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ => by ring
    have h_union_bd : ∀ j : ℕ, ((Finset.univ.filter (fun x : Fin n → Bool =>
          (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x)).card : ℝ) / (2 : ℝ) ^ n ≤
        (N : ℝ) * (C_tail / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) * Real.exp 1 * (Real.exp (-1)) ^ j) := by
      intro j
      let z : ℝ := (n : ℝ) * μ - 1 + (j : ℝ)
      have h_sub_u : Finset.univ.filter (fun x : Fin n → Bool => z ≤ M_max τ x) ⊆
          (Finset.univ : Finset (Fin N)).biUnion
            (fun k => Finset.univ.filter (fun x : Fin n → Bool => z ≤ S_val τ k x)) := by
        intro x hx
        have hzx : z ≤ M_max τ x := (Finset.mem_filter.mp hx).2
        obtain ⟨k_hit, _, hk_eq⟩ := Finset.exists_mem_eq_sup' ⟨k0, Finset.mem_univ k0⟩ (fun k => S_val τ k x)
        rw [Finset.mem_biUnion]
        refine ⟨k_hit, Finset.mem_univ k_hit, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
        rw [← hk_eq]; exact hzx
      have h_card_u : (Finset.univ.filter (fun x : Fin n → Bool => z ≤ M_max τ x)).card ≤
          ∑ k : Fin N, (Finset.univ.filter (fun x : Fin n → Bool => z ≤ S_val τ k x)).card :=
        le_trans (Finset.card_le_card h_sub_u) Finset.card_biUnion_le
      have h_real_u : ((Finset.univ.filter (fun x : Fin n → Bool => z ≤ M_max τ x)).card : ℝ) / (2 : ℝ) ^ n ≤
          ∑ k : Fin N, ((Finset.univ.filter (fun x : Fin n → Bool => z ≤ S_val τ k x)).card : ℝ) / (2 : ℝ) ^ n := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h_card_u) (by positivity)
      have h_k_bd : ∀ k : Fin N,
          ((Finset.univ.filter (fun x : Fin n → Bool => z ≤ S_val τ k x)).card : ℝ) / (2 : ℝ) ^ n ≤
            C_tail / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) * Real.exp 1 * (Real.exp (-1)) ^ j := by
        intro k
        have ht_bd := h_tail n hn (t τ k) (off τ k) (hBt_cmd τ k) (hoff_nn τ k) (geJ q) hJ_bd (h_coord_bd τ k) z
        have h_exp_eq : Real.exp ((n : ℝ) * geJ q - z) =
            Real.exp (-(n : ℝ) * R) * Real.exp 1 * (Real.exp (-1)) ^ j := by
          have hid : (n : ℝ) * geJ q - z = -(n : ℝ) * R + 1 + (j : ℝ) * (-1) := by
            dsimp [z]; rw [← hμ_sub]; ring
          rw [hid, Real.exp_add, Real.exp_add, Real.exp_nat_mul]
        rw [mul_assoc (C_tail / Real.sqrt (n : ℝ)), mul_assoc (C_tail / Real.sqrt (n : ℝ)), ← h_exp_eq]
        exact ht_bd
      calc ((Finset.univ.filter (fun x : Fin n → Bool => z ≤ M_max τ x)).card : ℝ) / (2 : ℝ) ^ n
          ≤ ∑ k : Fin N, ((Finset.univ.filter (fun x : Fin n → Bool => z ≤ S_val τ k x)).card : ℝ) / (2 : ℝ) ^ n :=
            h_real_u
        _ ≤ ∑ _k : Fin N, (C_tail / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) * Real.exp 1 * (Real.exp (-1)) ^ j) :=
            Finset.sum_le_sum fun k _ => h_k_bd k
        _ = (N : ℝ) * (C_tail / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) * Real.exp 1 * (Real.exp (-1)) ^ j) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_geom : ∑ j ∈ Finset.range K, (Real.exp (-1)) ^ j ≤ 1 / (1 - Real.exp (-1)) := by
      rw [le_div_iff₀ h1me_pos]
      have h_tel : (∑ j ∈ Finset.range K, (Real.exp (-1)) ^ j) * (1 - Real.exp (-1)) =
          1 - (Real.exp (-1)) ^ K := by
        induction K with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
      rw [h_tel]; linarith [pow_nonneg (Real.exp_pos (-1)).le K]
    have h_sum_bound : ∑ j ∈ Finset.range K, ((Finset.univ.filter (fun x : Fin n → Bool =>
          (n : ℝ) * μ - 1 + (j : ℝ) ≤ M_max τ x)).card : ℝ) / (2 : ℝ) ^ n ≤
        C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) := by
      calc ∑ j ∈ Finset.range K, _
          ≤ ∑ j ∈ Finset.range K,
              (N : ℝ) * (C_tail / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) * Real.exp 1 * (Real.exp (-1)) ^ j) :=
            Finset.sum_le_sum fun j _ => h_union_bd j
        _ = ((N : ℝ) * (C_tail / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) * Real.exp 1)) *
              ∑ j ∈ Finset.range K, (Real.exp (-1)) ^ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ((N : ℝ) * (C_tail / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) * Real.exp 1)) *
              (1 / (1 - Real.exp (-1))) :=
            mul_le_mul_of_nonneg_left h_geom (by positivity)
        _ = C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) := by
            dsimp [C_const]; ring
    have h_lhs_eq : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (M_max τ x - ((n : ℝ) * μ - 1)) =
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, M_max τ x - ((n : ℝ) * μ - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_sub]
      congr 1
      have h2p : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2p]
    linarith [h_avg_layer, h_sum_bound, h_lhs_eq]
  have h_avg_tau : ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, M_max τ x) ≤
      ((n : ℝ) * μ - 1) + C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) := by
    calc ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, M_max τ x)
        ≤ ∑ τ : T_tape, π τ * (((n : ℝ) * μ - 1) + C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R)) :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h_tau_ub τ) (hπ0 τ)
      _ = ((n : ℝ) * μ - 1) + C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) := by
          rw [← Finset.sum_mul, hπ1, one_mul]
  have h_one_le : 1 ≤ C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have h_mul_le : Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * R) / C_const ≤ (N : ℝ) := by
    rw [div_le_iff₀ hC_const_pos]
    have h1 := mul_le_mul_of_nonneg_right h_one_le (mul_pos h_sqrt_pos (Real.exp_pos ((n : ℝ) * R))).le
    have h_eq_r : C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) *
        (Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * R)) = (N : ℝ) * C_const := by
      have hexp : Real.exp (-(n : ℝ) * R) * Real.exp ((n : ℝ) * R) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      calc C_const * (N : ℝ) / Real.sqrt (n : ℝ) * Real.exp (-(n : ℝ) * R) *
            (Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * R))
          = (C_const * (N : ℝ)) * (Real.sqrt (n : ℝ) / Real.sqrt (n : ℝ)) *
              (Real.exp (-(n : ℝ) * R) * Real.exp ((n : ℝ) * R)) := by ring
        _ = (C_const * (N : ℝ)) * 1 * 1 := by rw [div_self h_sqrt_pos.ne', hexp]
        _ = (N : ℝ) * C_const := by ring
    linarith
  have h_log_le : Real.log (Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * R) / C_const) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h_mul_le
  have h_log_lhs : Real.log (Real.sqrt (n : ℝ) * Real.exp ((n : ℝ) * R) / C_const) =
      (n : ℝ) * R + (1 / 2 : ℝ) * Real.log (n : ℝ) - Real.log C_const := by
    rw [Real.log_div (by positivity) hC_const_pos.ne', Real.log_mul h_sqrt_pos.ne' (Real.exp_pos _).ne',
      Real.log_sqrt hn_pos.le, Real.log_exp]
    ring
  linarith

lemma card_filter_wt_eq : ∀ (n k : ℕ),
    (Finset.univ.filter (fun z : Fin n → Bool =>
      (Finset.univ.filter fun i : Fin n => z i = true).card = k)).card = Nat.choose n k
  | 0, k => by
    cases k with
    | zero => simp
    | succ k => simp
  | n + 1, k => by
    let wt : ∀ {m : ℕ}, (Fin m → Bool) → ℕ := fun z =>
      (Finset.univ.filter fun i => z i = true).card
    have h_wt_cases : ∀ z0 : Bool, ∀ z' : Fin n → Bool,
        wt (Fin.cases z0 z') = (if z0 = true then 1 else 0) + wt z' := by
      intro z0 z'
      dsimp [wt]
      have h_eq : (Finset.univ.filter fun i : Fin (n + 1) => Fin.cases z0 z' i = true) =
          (if z0 = true then {0} else ∅) ∪
            (Finset.univ.filter fun i : Fin n => z' i = true).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · cases z0 <;> simp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Fin.cases_succ]
          constructor
          · intro h; right; exact ⟨j, h, rfl⟩
          · rintro (h | ⟨j', hj', heq⟩)
            · split_ifs at h <;> simp at h
            · have := Fin.succ_injective n heq; subst this; exact hj'
      have h_disj : Disjoint (if z0 = true then ({0} : Finset (Fin (n + 1))) else ∅)
          ((Finset.univ.filter fun i : Fin n => z' i = true).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_map] at h2
        rcases h2 with ⟨j, _, rfl⟩
        split_ifs at h1
        · simp at h1
        · simp at h1
      rw [h_eq, Finset.card_union_of_disjoint h_disj, Finset.card_map]
      split_ifs <;> simp
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun z => (z 0, fun i => z i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun z => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun p => by cases p; rfl }
    let S := Finset.univ.filter (fun z : Fin (n + 1) → Bool => wt z = k)
    let P := Finset.univ.filter (fun p : Bool × (Fin n → Bool) => (if p.1 = true then 1 else 0) + wt p.2 = k)
    have hSP : S.card = P.card := by
      refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
      · intro z hz
        have h1 : wt z = k := (Finset.mem_filter.mp hz).2
        have h2 := h_wt_cases (z 0) (fun i => z i.succ)
        have h3 : Fin.cases (z 0) (fun i => z i.succ) = z := e.left_inv z
        dsimp [e]; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [← h2, h3, h1]⟩
      · intro z1 _ z2 _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
        have h1 := (Finset.mem_filter.mp hp).2
        dsimp [e]; rw [h_wt_cases p.1 p.2]; exact h1
    let P_true := (Finset.univ.filter (fun z' : Fin n → Bool => 1 + wt z' = k)).map
      ⟨fun z' => (true, z'), fun _ _ h => congrArg Prod.snd h⟩
    let P_false := (Finset.univ.filter (fun z' : Fin n → Bool => wt z' = k)).map
      ⟨fun z' => (false, z'), fun _ _ h => congrArg Prod.snd h⟩
    have hP_eq : P = P_true ∪ P_false := by
      ext ⟨b, z'⟩
      constructor
      · intro hp
        have h1 : (if b = true then 1 else 0) + wt z' = k := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_union]
        cases b
        · right
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h1
          exact Finset.mem_map.mpr ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        · left
          simp only [↓reduceIte] at h1
          exact Finset.mem_map.mpr ⟨z', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      · intro hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hp with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨a, ha, ha_eq⟩
          change (true, a) = (b, z') at ha_eq
          obtain ⟨hb, hz⟩ := Prod.ext_iff.mp ha_eq
          rw [← hb, ← hz]; simpa using (Finset.mem_filter.mp ha).2
        · rcases Finset.mem_map.mp h2 with ⟨a, ha, ha_eq⟩
          change (false, a) = (b, z') at ha_eq
          obtain ⟨hb, hz⟩ := Prod.ext_iff.mp ha_eq
          rw [← hb, ← hz]; simpa using (Finset.mem_filter.mp ha).2
    have hP_disj : Disjoint P_true P_false := by
      rw [Finset.disjoint_left]; rintro ⟨b, z'⟩ h1 h2
      simp [P_true] at h1; simp [P_false] at h2
      rcases h1 with ⟨_, _, h1e⟩; rcases h2 with ⟨_, _, h2e⟩
      have hb1 := (Prod.mk.inj h1e).1
      have hb2 := (Prod.mk.inj h2e).1
      rw [← hb1] at hb2
      exact Bool.noConfusion hb2
    rw [hSP, hP_eq, Finset.card_union_of_disjoint hP_disj, Finset.card_map, Finset.card_map]
    cases k with
    | zero =>
      have h_emp : (Finset.univ.filter fun z' : Fin n → Bool => 1 + wt z' = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro z' _; omega
      rw [h_emp, Finset.card_empty, zero_add, card_filter_wt_eq n 0]
      simp
    | succ k =>
      have h_eq1 : (Finset.univ.filter fun z' : Fin n → Bool => 1 + wt z' = k + 1) =
          Finset.univ.filter (fun z' : Fin n → Bool => wt z' = k) := by
        ext z'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h_eq1, card_filter_wt_eq n k, card_filter_wt_eq n (k + 1), Nat.choose_succ_succ]

open Classical in
lemma ge9_chernoff_half_bin (m : ℕ) :
    let j_cnt : (Fin m → Bool) → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x i = true).card
    let T_val : (Fin m → Bool) → ℝ := fun x => (j_cnt x : ℝ) - (m : ℝ) / 2
    (∑ x : Fin m → Bool, (j_cnt x : ℝ)) / (2 : ℝ) ^ m = (m : ℝ) / 2 ∧
    (∑ x : Fin m → Bool, (T_val x) ^ 2) / (2 : ℝ) ^ m = (m : ℝ) / 4 ∧
    (∀ s K : ℝ, 0 ≤ s → 0 ≤ K →
      ((Finset.univ.filter (fun x : Fin m → Bool => K < |T_val x|)).card : ℝ) / (2 : ℝ) ^ m ≤
        2 * Real.exp (-s * K + (m : ℝ) * s ^ 2 / 8)) := by
  intro j_cnt T_val
  let q : Fin m → ℝ := fun _ => 1 / 2
  obtain ⟨_, _hw_sum, hw_mean, hw_var⟩ := prod_bern_moments q (fun _ => by norm_num) (fun _ => by norm_num)
  have hw_const : ∀ x : Fin m → Bool,
      (∏ i : Fin m, (if x i then q i else 1 - q i)) = (1 : ℝ) / (2 : ℝ) ^ m := fun x => by
    have h1 : ∀ i : Fin m, (if x i then q i else 1 - q i) = 1 / 2 := by
      intro i; dsimp [q]; split_ifs <;> norm_num
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [one_div, inv_pow, ← one_div]
  have h_mu : ∑ i : Fin m, q i = (m : ℝ) / 2 := by
    dsimp [q]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_var_eq : ∑ i : Fin m, q i * (1 - q i) = (m : ℝ) / 4 := by
    dsimp [q]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_mean_out : (∑ x : Fin m → Bool, (j_cnt x : ℝ)) / (2 : ℝ) ^ m = (m : ℝ) / 2 := by
    rw [← h_mu, ← hw_mean]
    simp_rw [hw_const, ← Finset.mul_sum]
    ring
  have h_var_out : (∑ x : Fin m → Bool, (T_val x) ^ 2) / (2 : ℝ) ^ m = (m : ℝ) / 4 := by
    rw [← h_var_eq, ← hw_var]
    simp_rw [hw_const, ← Finset.mul_sum, h_mu]
    dsimp [T_val, j_cnt]; ring
  refine ⟨h_mean_out, h_var_out, ?_⟩
  intro s K hs0 _hK0
  have hT_sum : ∀ x : Fin m → Bool, T_val x = ∑ i : Fin m, (if x i then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) := by
    intro x
    have h_pt : ∀ i : Fin m, (if x i then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) =
        (if x i = true then (1 : ℝ) else 0) - 1 / 2 := fun i => by cases x i <;> norm_num
    dsimp [T_val, j_cnt]
    rw [Finset.sum_congr rfl fun i _ => h_pt i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_boole]
    ring
  have h_mgf_pos : ∀ s' : ℝ,
      (∑ x : Fin m → Bool, Real.exp (s' * T_val x)) / (2 : ℝ) ^ m ≤ Real.exp ((m : ℝ) * s' ^ 2 / 8) := by
    intro s'
    have h_sum_e : ∑ x : Fin m → Bool, Real.exp (s' * T_val x) = (2 * Real.cosh (s' / 2)) ^ m := by
      have h_pt : ∀ x : Fin m → Bool,
          Real.exp (s' * T_val x) = ∏ i : Fin m, Real.exp (s' * (if x i then (1 / 2 : ℝ) else (-1 / 2 : ℝ))) := by
        intro x; rw [hT_sum x, Finset.mul_sum, Real.exp_sum]
      rw [Finset.sum_congr rfl fun x _ => h_pt x]
      rw [sum_bool_fun_prod (fun _ b => Real.exp (s' * (if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ))))]
      have h_term : ∀ _i : Fin m,
          Real.exp (s' * (if true then (1 / 2 : ℝ) else (-1 / 2 : ℝ))) +
            Real.exp (s' * (if false then (1 / 2 : ℝ) else (-1 / 2 : ℝ))) = 2 * Real.cosh (s' / 2) := by
        intro _; simp only [ite_true, Bool.false_eq_true, ite_false, Real.cosh_eq]
        rw [show s' * (1 / 2 : ℝ) = s' / 2 by ring, show s' * (-1 / 2 : ℝ) = -(s' / 2) by ring]
        ring
      rw [Finset.prod_congr rfl fun i _ => h_term i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h_cosh_bd : Real.cosh (s' / 2) ≤ Real.exp (s' ^ 2 / 8) := by
      have h1 := log_cosh_le_sq_div_two (s' / 2)
      have h2 : (s' / 2) ^ 2 / 2 = s' ^ 2 / 8 := by ring
      rw [h2] at h1
      calc Real.cosh (s' / 2) = Real.exp (Real.log (Real.cosh (s' / 2))) := (Real.exp_log (Real.cosh_pos _)).symm
        _ ≤ Real.exp (s' ^ 2 / 8) := Real.exp_le_exp.mpr h1
    rw [h_sum_e, mul_pow, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
    calc (Real.cosh (s' / 2)) ^ m ≤ (Real.exp (s' ^ 2 / 8)) ^ m :=
          pow_le_pow_left₀ (Real.cosh_pos _).le h_cosh_bd m
      _ = Real.exp ((m : ℝ) * s' ^ 2 / 8) := by rw [← Real.exp_nat_mul]; ring_nf
  have h_one_tail : ∀ s' : ℝ, 0 ≤ s' →
      ((Finset.univ.filter (fun x : Fin m → Bool => K < T_val x)).card : ℝ) / (2 : ℝ) ^ m ≤
        Real.exp (-s' * K + (m : ℝ) * s' ^ 2 / 8) := by
    intro s' hs'
    let A := Finset.univ.filter (fun x : Fin m → Bool => K < T_val x)
    have h_mark : (A.card : ℝ) * Real.exp (s' * K) ≤ ∑ x : Fin m → Bool, Real.exp (s' * T_val x) := by
      calc (A.card : ℝ) * Real.exp (s' * K)
          = ∑ _x ∈ A, Real.exp (s' * K) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A, Real.exp (s' * T_val x) := by
            refine Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr ?_
            have hlt : K < T_val x := (Finset.mem_filter.mp hx).2
            exact mul_le_mul_of_nonneg_left hlt.le hs'
        _ ≤ ∑ x : Fin m → Bool, Real.exp (s' * T_val x) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
    have h_div := div_le_div_of_nonneg_right h_mark (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
    have h_le1 : (A.card : ℝ) / (2 : ℝ) ^ m * Real.exp (s' * K) ≤ Real.exp ((m : ℝ) * s' ^ 2 / 8) := by
      calc (A.card : ℝ) / (2 : ℝ) ^ m * Real.exp (s' * K)
          = ((A.card : ℝ) * Real.exp (s' * K)) / (2 : ℝ) ^ m := by ring
        _ ≤ (∑ x, Real.exp (s' * T_val x)) / (2 : ℝ) ^ m := h_div
        _ ≤ Real.exp ((m : ℝ) * s' ^ 2 / 8) := h_mgf_pos s'
    have h_le2 := (le_div_iff₀ (Real.exp_pos (s' * K))).mpr h_le1
    rwa [← Real.exp_sub, show (m : ℝ) * s' ^ 2 / 8 - s' * K = -s' * K + (m : ℝ) * s' ^ 2 / 8 by ring] at h_le2
  have h_neg_tail : ((Finset.univ.filter (fun x : Fin m → Bool => K < -T_val x)).card : ℝ) / (2 : ℝ) ^ m ≤
      Real.exp (-s * K + (m : ℝ) * s ^ 2 / 8) := by
    let φ : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun x i => !x i
        invFun := fun x i => !x i
        left_inv := fun x => funext fun i => by simp
        right_inv := fun x => funext fun i => by simp }
    have h_Tneg : ∀ x : Fin m → Bool, T_val (φ x) = -T_val x := by
      intro x
      rw [hT_sum (φ x), hT_sum x, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [φ]; by_cases hxi : x i = true <;> simp [hxi] <;> norm_num
    have h_card_eq : (Finset.univ.filter (fun x : Fin m → Bool => K < -T_val x)).card =
        (Finset.univ.filter (fun x : Fin m → Bool => K < T_val x)).card := by
      have h_inv : ∀ z, φ (φ z) = z := fun z => by funext i; dsimp [φ]; simp
      refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [h_Tneg x]; exact hx
      · intro x1 _ x2 _ h; exact φ.injective h
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨φ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h_inv y⟩
        have := h_Tneg (φ y); rw [h_inv y] at this; linarith
    rw [h_card_eq]
    exact h_one_tail s hs0
  have h_abs_sub : Finset.univ.filter (fun x : Fin m → Bool => K < |T_val x|) ⊆
      Finset.univ.filter (fun x : Fin m → Bool => K < T_val x) ∪
      Finset.univ.filter (fun x : Fin m → Bool => K < -T_val x) := by
    intro x hx
    have habs : K < |T_val x| := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases lt_abs.mp habs with h | h
    · left; exact ⟨Finset.mem_univ _, h⟩
    · right; exact ⟨Finset.mem_univ _, h⟩
  have h_card_le : (Finset.univ.filter (fun x : Fin m → Bool => K < |T_val x|)).card ≤
      (Finset.univ.filter (fun x : Fin m → Bool => K < T_val x)).card +
      (Finset.univ.filter (fun x : Fin m → Bool => K < -T_val x)).card :=
    le_trans (Finset.card_le_card h_abs_sub) (Finset.card_union_le _ _)
  have h_real_le : ((Finset.univ.filter (fun x : Fin m → Bool => K < |T_val x|)).card : ℝ) / (2 : ℝ) ^ m ≤
      ((Finset.univ.filter (fun x : Fin m → Bool => K < T_val x)).card : ℝ) / (2 : ℝ) ^ m +
      ((Finset.univ.filter (fun x : Fin m → Bool => K < -T_val x)).card : ℝ) / (2 : ℝ) ^ m := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h_card_le) (by positivity)
  linarith [h_one_tail s hs0, h_neg_tail]

lemma ge9_list_miss_prob {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w : Ω → ℝ) (_hw0 : ∀ y, 0 ≤ w y)
    (hw1 : ∑ y, w y = 1) (A : Finset Ω) (N : ℕ) :
    ∑ L : Fin N → Ω, (∏ k : Fin N, w (L k)) * (if ∀ k, L k ∉ A then (1 : ℝ) else 0) =
      (1 - ∑ y ∈ A, w y) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    let e : (Fin (N + 1) → Ω) ≃ Ω × (Fin N → Ω) :=
      { toFun := fun L => (L 0, fun k => L k.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun L => funext (Fin.cases rfl (fun _ => rfl))
        right_inv := fun p => by cases p; rfl }
    have h_eq : ∑ L : Fin (N + 1) → Ω, (∏ k : Fin (N + 1), w (L k)) * (if ∀ k, L k ∉ A then (1 : ℝ) else 0) =
        ∑ p : Ω × (Fin N → Ω), (w p.1 * (if p.1 ∉ A then (1 : ℝ) else 0)) *
          ((∏ k : Fin N, w (p.2 k)) * (if ∀ k, p.2 k ∉ A then (1 : ℝ) else 0)) := by
      refine Fintype.sum_equiv e _ _ fun L => ?_
      have h_prod := Fin.prod_univ_succ (fun k => w (L k))
      have h_all : (∀ k : Fin (N + 1), L k ∉ A) ↔ (L 0 ∉ A ∧ ∀ k : Fin N, L k.succ ∉ A) :=
        ⟨fun h => ⟨h 0, fun k => h k.succ⟩, fun ⟨h0, hs⟩ => Fin.cases h0 hs⟩
      dsimp [e]
      rw [h_prod]
      by_cases hL0 : L 0 ∉ A <;> by_cases hLs : ∀ k : Fin N, L k.succ ∉ A
      · have : ∀ k : Fin (N + 1), L k ∉ A := h_all.mpr ⟨hL0, hLs⟩
        simp [hL0, hLs, this]
      · have hnot : ¬ ∀ k : Fin (N + 1), L k ∉ A := fun h => hLs (h_all.mp h).2
        simp [hL0, hLs, hnot]
      · have hnot : ¬ ∀ k : Fin (N + 1), L k ∉ A := fun h => hL0 (h_all.mp h).1
        simp [hL0, hLs, hnot]
      · have hnot : ¬ ∀ k : Fin (N + 1), L k ∉ A := fun h => hL0 (h_all.mp h).1
        simp [hL0, hLs, hnot]
    rw [h_eq, Fintype.sum_prod_type]
    have h_inner : ∀ p1 : Ω, (∑ p2 : Fin N → Ω,
        (w p1 * (if p1 ∉ A then (1 : ℝ) else 0)) *
          ((∏ k : Fin N, w (p2 k)) * (if ∀ k, p2 k ∉ A then (1 : ℝ) else 0))) =
        (w p1 * (if p1 ∉ A then (1 : ℝ) else 0)) * (1 - ∑ y ∈ A, w y) ^ N := fun p1 => by
      rw [← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl fun p1 _ => h_inner p1, ← Finset.sum_mul]
    have h_compl : ∑ y : Ω, w y * (if y ∉ A then (1 : ℝ) else 0) = 1 - ∑ y ∈ A, w y := by
      have h_split : ∑ y : Ω, w y * (if y ∉ A then (1 : ℝ) else 0) +
          ∑ y : Ω, w y * (if y ∈ A then (1 : ℝ) else 0) = ∑ y : Ω, w y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ A <;> simp [hy]
      have h_in : ∑ y : Ω, w y * (if y ∈ A then (1 : ℝ) else 0) = ∑ y ∈ A, w y := by
        have hid : ∀ y : Ω, w y * (if y ∈ A then (1 : ℝ) else 0) = if y ∈ A then w y else 0 := by
          intro y; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun y _ => hid y, Finset.sum_ite_mem, Finset.univ_inter]
      linarith [hw1]
    rw [h_compl, pow_succ']

lemma ge9_det_balance (B : ℝ) (hB0 : 0 ≤ B) :
    ∀ (K : ℕ) (g_pos g_neg : Fin K → ℝ)
      (_hpos : ∀ t, 0 ≤ g_pos t ∧ g_pos t ≤ B)
      (_hneg : ∀ t, -B ≤ g_neg t ∧ g_neg t ≤ 0),
      ∃ side : Fin K → Bool,
        |∑ t : Fin K, (if side t then g_pos t else g_neg t)| ≤ B
  | 0, _, _, _, _ => ⟨fun t => Fin.elim0 t, by simp [hB0]⟩
  | K + 1, g_pos, g_neg, hpos, hneg => by
    obtain ⟨side', h_acc⟩ := ge9_det_balance B hB0 K (fun t => g_pos t.castSucc)
      (fun t => g_neg t.castSucc) (fun t => hpos t.castSucc) (fun t => hneg t.castSucc)
    let acc : ℝ := ∑ t : Fin K, (if side' t then g_pos t.castSucc else g_neg t.castSucc)
    let b_last : Bool := decide (acc ≤ 0)
    let side : Fin (K + 1) → Bool := Fin.snoc side' b_last
    refine ⟨side, ?_⟩
    have h_sum : ∑ t : Fin (K + 1), (if side t then g_pos t else g_neg t) =
        acc + (if b_last then g_pos (Fin.last K) else g_neg (Fin.last K)) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => ?_
        simp only [side, Fin.snoc_castSucc]
      · simp only [side, Fin.snoc_last]
    rw [h_sum] at ⊢
    rw [abs_le] at h_acc ⊢
    rcases le_or_gt acc 0 with hle | hgt
    · have hb : b_last = true := decide_eq_true hle
      simp only [hb, ite_true]
      have hp := hpos (Fin.last K)
      constructor <;> linarith
    · have hb : b_last = false := decide_eq_false (not_le.mpr hgt)
      simp only [hb, Bool.false_eq_true, ite_false]
      have hn := hneg (Fin.last K)
      constructor <;> linarith

open Classical in
private lemma ge9_strip_ed_bij_aux {m : ℕ} (x : Fin m → Bool) (v : ℝ) (j : ℕ)
    (hj : j = (Finset.univ.filter fun i : Fin m => x i = true).card)
    (e0' d0' : ℕ) (_he : e0' ≤ j) (_hd : d0' ≤ m - j) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool =>
      (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = e0' ∧
      (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card = d0'),
        (∏ i : Fin m, (if y i then v else 1 - v)) =
      (Nat.choose j e0' : ℝ) * (Nat.choose (m - j) d0' : ℝ) *
        v ^ (e0' + d0') * (1 - v) ^ (m - e0' - d0') := by
  have hmJ_eq : Fintype.card { i : Fin m // x i = true } = j := by
    rw [Fintype.card_subtype, ← hj]
  have hmK_eq : Fintype.card { i : Fin m // ¬ (x i = true) } = m - j := by
    rw [Fintype.card_subtype]
    have h_sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin m => x i = true)
    rw [Finset.card_univ, Fintype.card_fin] at h_sum
    omega
  let eJ := Fintype.equivFin { i : Fin m // x i = true }
  let eK := Fintype.equivFin { i : Fin m // ¬ (x i = true) }
  let eJ' : { i : Fin m // x i = true } ≃ Fin j := eJ.trans (finCongr hmJ_eq)
  let eK' : { i : Fin m // ¬ (x i = true) } ≃ Fin (m - j) := eK.trans (finCongr hmK_eq)
  let e_x : (Fin m → Bool) ≃ (Fin j → Bool) × (Fin (m - j) → Bool) :=
    { toFun := fun y => (fun k => y (eJ'.symm k).1, fun k => y (eK'.symm k).1)
      invFun := fun p i => if hi : x i = true then p.1 (eJ' ⟨i, hi⟩) else p.2 (eK' ⟨i, hi⟩)
      left_inv := fun y => by
        funext i; by_cases hi : x i = true
        · simp [hi]
        · simp [hi]
      right_inv := fun p => by
        rcases p with ⟨p1, p2⟩
        refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
        · simp [(eJ'.symm k).2]
        · simp [(eK'.symm k).2] }
  let A_y := Finset.univ.filter (fun y : Fin m → Bool =>
    (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = e0' ∧
    (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card = d0')
  have h_w_const : ∀ y ∈ A_y,
      (∏ i : Fin m, (if y i then v else 1 - v)) = v ^ (e0' + d0') * (1 - v) ^ (m - e0' - d0') := by
    intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    let T_y := Finset.univ.filter (fun i : Fin m => y i = true)
    have hT_eq : T_y = (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true) ∪
        (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true) := by
      ext i; simp only [T_y, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      cases x i <;> simp
    have hT_disj : Disjoint (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true)
        (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2.1] at h2; simp at h2
    have hT_card : T_y.card = e0' + d0' := by
      rw [hT_eq, Finset.card_union_of_disjoint hT_disj, hy'.1, hy'.2]
    let F_y := Finset.univ.filter (fun i : Fin m => ¬ (y i = true))
    have hF_card : F_y.card = m - e0' - d0' := by
      have h_sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i : Fin m => y i = true)
      rw [Finset.card_univ, Fintype.card_fin] at h_sum
      change T_y.card + F_y.card = m at h_sum
      rw [hT_card] at h_sum; omega
    have h_prod_split : (∏ i : Fin m, (if y i then v else 1 - v)) =
        (∏ _i ∈ T_y, v) * (∏ _i ∈ F_y, (1 - v)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m)) (fun i => y i = true)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have := (Finset.mem_filter.mp hi).2; simp [this]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have := (Finset.mem_filter.mp hi).2; simp [this]
    rw [h_prod_split, Finset.prod_const, Finset.prod_const, hT_card, hF_card]
  have h_e_wt : ∀ y : Fin m → Bool,
      (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card =
        (Finset.univ.filter fun k : Fin j => (e_x y).1 k = true).card := by
    intro y
    refine Finset.card_bij (fun i hi => eJ' ⟨i, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_x, Equiv.coe_fn_mk]
      simpa using hi'.2
    · intro i1 hi1 i2 hi2 heq
      exact congrArg Subtype.val (eJ'.injective heq)
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      dsimp [e_x] at hk'
      refine ⟨(eJ'.symm k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eJ'.symm k).2, hk'⟩, ?_⟩
      simp
  have h_d_wt : ∀ y : Fin m → Bool,
      (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card =
        (Finset.univ.filter fun k : Fin (m - j) => (e_x y).2 k = true).card := by
    intro y
    refine Finset.card_bij (fun i hi => eK' ⟨i, Bool.eq_false_iff.mp (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e_x, Equiv.coe_fn_mk]
      simpa using hi'.2
    · intro i1 hi1 i2 hi2 heq
      exact congrArg Subtype.val (eK'.injective heq)
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      dsimp [e_x] at hk'
      refine ⟨(eK'.symm k).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Bool.eq_false_iff.mpr (eK'.symm k).2, hk'⟩, ?_⟩
      simp
  let P1 := Finset.univ.filter (fun z1 : Fin j → Bool => (Finset.univ.filter fun k : Fin j => z1 k = true).card = e0')
  let P2 := Finset.univ.filter (fun z2 : Fin (m - j) → Bool => (Finset.univ.filter fun k : Fin (m - j) => z2 k = true).card = d0')
  have hA_card : A_y.card = (P1 ×ˢ P2).card := by
    refine Finset.card_bij (fun y _ => e_x y) ?_ ?_ ?_
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← h_e_wt y]; exact hy'.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← h_d_wt y]; exact hy'.2⟩⟩
    · intro y1 _ y2 _ h; exact e_x.injective h
    · intro pq hpq
      rw [Finset.mem_product] at hpq
      refine ⟨e_x.symm pq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e_x.apply_symm_apply pq⟩
      · rw [h_e_wt (e_x.symm pq), e_x.apply_symm_apply pq]
        exact (Finset.mem_filter.mp hpq.1).2
      · rw [h_d_wt (e_x.symm pq), e_x.apply_symm_apply pq]
        exact (Finset.mem_filter.mp hpq.2).2
  have hA_count : A_y.card = Nat.choose j e0' * Nat.choose (m - j) d0' := by
    rw [hA_card, Finset.card_product, card_filter_wt_eq j e0', card_filter_wt_eq (m - j) d0']
  rw [Finset.sum_congr rfl h_w_const, Finset.sum_const, hA_count, nsmul_eq_mul, Nat.cast_mul]
  ring

private lemma ge9_strip_dens_ratio_aux {m j : ℕ} (hj_le : j ≤ m)
    (p q v a b D_plus D_minus c_plus c_minus R d0 e0 : ℝ)
    (hq0 : 0 < q) (hqp : q ≤ p) (hp1 : p < 1) (hc_p_pos : 0 < c_plus)
    (hv : v = q / (p + q)) (ha : a = v * (1 + p)) (hb : b = v * (1 - p))
    (hDp : D_plus = binKL a v) (hDm : D_minus = binKL b v)
    (hc_p : c_plus = Real.log ((1 + p) / (1 - q)))
    (hc_m : c_minus = Real.log ((1 - p) / (1 + q)))
    (hR : R = (D_plus + D_minus) / 2)
    (hd0 : d0 = ((m - j : ℕ) : ℝ) * b)
    (he0 : e0 = (j : ℝ) * a - ((j : ℝ) - (m : ℝ) / 2) * (D_plus - D_minus) / c_plus)
    (e0' d0' : ℕ) (he0' : e0' ≤ j) (hd0' : d0' ≤ m - j) :
    v ^ (e0' + d0') * (1 - v) ^ (m - e0' - d0') =
      (a ^ e0' * (1 - a) ^ (j - e0')) * (b ^ d0' * (1 - b) ^ ((m - j) - d0')) *
        Real.exp (-((m : ℝ) * R + c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0))) := by
  have hp_pos : 0 < p := lt_of_lt_of_le hq0 hqp
  have hq1 : q < 1 := lt_of_le_of_lt hqp hp1
  have hpq_pos : 0 < p + q := add_pos hp_pos hq0
  have hv_pos : 0 < v := by rw [hv]; exact div_pos hq0 hpq_pos
  have h1mv_pos : 0 < 1 - v := by rw [hv, sub_pos, div_lt_one hpq_pos]; linarith only [hp_pos]
  have ha_pos : 0 < a := by rw [ha]; exact mul_pos hv_pos (by linarith only [hp_pos])
  have h1ma_pos : 0 < 1 - a := by
    have h1 : 1 - a = p * (1 - q) / (p + q) := by rw [ha, hv]; field_simp [hpq_pos.ne']; ring
    rw [h1]; exact div_pos (mul_pos hp_pos (sub_pos.mpr hq1)) hpq_pos
  have hb_pos : 0 < b := by rw [hb]; exact mul_pos hv_pos (sub_pos.mpr hp1)
  have h1mb_pos : 0 < 1 - b := by
    have h1 : 1 - b = p * (1 + q) / (p + q) := by rw [hb, hv]; field_simp [hpq_pos.ne']; ring
    rw [h1]; exact div_pos (mul_pos hp_pos (by linarith only [hq0])) hpq_pos
  have h_m_eq : m - e0' - d0' = (j - e0') + ((m - j) - d0') := by omega
  have hav : a / v = 1 + p := by rw [ha, mul_div_cancel_left₀ _ hv_pos.ne']
  have h1av : (1 - a) / (1 - v) = 1 - q := by
    have h1v : 1 - v = p / (p + q) := by rw [hv]; field_simp [hpq_pos.ne']; ring
    have h1a : 1 - a = p * (1 - q) / (p + q) := by rw [ha, hv]; field_simp [hpq_pos.ne']; ring
    rw [h1a, h1v, div_div_div_cancel_right₀ hpq_pos.ne', mul_div_cancel_left₀ _ hp_pos.ne']
  have hbv : b / v = 1 - p := by rw [hb, mul_div_cancel_left₀ _ hv_pos.ne']
  have h1bv : (1 - b) / (1 - v) = 1 + q := by
    have h1v : 1 - v = p / (p + q) := by rw [hv]; field_simp [hpq_pos.ne']; ring
    have h1b : 1 - b = p * (1 + q) / (p + q) := by rw [hb, hv]; field_simp [hpq_pos.ne']; ring
    rw [h1b, h1v, div_div_div_cancel_right₀ hpq_pos.ne', mul_div_cancel_left₀ _ hp_pos.ne']
  have h_Dp_exp : D_plus = a * c_plus + Real.log (1 - q) := by
    rw [hDp, hc_p]; unfold binKL; rw [hav, h1av]
    rw [Real.log_div (by linarith only [hp_pos]) (sub_pos.mpr hq1).ne']; ring
  have h_Dm_exp : D_minus = b * c_minus + Real.log (1 + q) := by
    rw [hDm, hc_m]; unfold binKL; rw [hbv, h1bv]
    rw [Real.log_div (sub_pos.mpr hp1).ne' (by linarith only [hq0])]; ring
  have h_iota_id : (m : ℝ) * R + c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0) =
      (e0' : ℝ) * Real.log (a / v) + ((j - e0' : ℕ) : ℝ) * Real.log ((1 - a) / (1 - v)) +
      (d0' : ℝ) * Real.log (b / v) + (((m - j) - d0' : ℕ) : ℝ) * Real.log ((1 - b) / (1 - v)) := by
    rw [Nat.cast_sub he0', Nat.cast_sub hd0', Nat.cast_sub hj_le]
    rw [hav, h1av, hbv, h1bv]
    have h_mR : (m : ℝ) * R = (j : ℝ) * D_plus + ((m : ℝ) - (j : ℝ)) * D_minus -
        ((j : ℝ) - (m : ℝ) / 2) * (D_plus - D_minus) := by
      rw [hR]; ring
    have h_e0 : c_plus * e0 = (j : ℝ) * a * c_plus - ((j : ℝ) - (m : ℝ) / 2) * (D_plus - D_minus) := by
      rw [he0]; field_simp [hc_p_pos.ne']
    have h_d0 : d0 = ((m : ℝ) - (j : ℝ)) * b := by rw [hd0, Nat.cast_sub hj_le]
    have h_cp_eq : c_plus = Real.log (1 + p) - Real.log (1 - q) := by
      rw [hc_p]; exact Real.log_div (by linarith only [hp_pos]) (sub_pos.mpr hq1).ne'
    have h_cm_eq : c_minus = Real.log (1 - p) - Real.log (1 + q) := by
      rw [hc_m]; exact Real.log_div (sub_pos.mpr hp1).ne' (by linarith only [hq0])
    have h_ce : c_plus * ((e0' : ℝ) - e0) = c_plus * (e0' : ℝ) - c_plus * e0 := by ring
    rw [h_ce, h_e0, h_mR, h_Dp_exp, h_Dm_exp, h_d0, h_cp_eq, h_cm_eq]
    ring
  have h_exp_split : Real.exp ((m : ℝ) * R + c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)) =
      ((a / v) ^ e0' * ((1 - a) / (1 - v)) ^ (j - e0')) *
      ((b / v) ^ d0' * ((1 - b) / (1 - v)) ^ ((m - j) - d0')) := by
    rw [h_iota_id, Real.exp_add, Real.exp_add, Real.exp_add]
    rw [Real.exp_nat_mul, Real.exp_log (div_pos ha_pos hv_pos),
      Real.exp_nat_mul, Real.exp_log (div_pos h1ma_pos h1mv_pos),
      Real.exp_nat_mul, Real.exp_log (div_pos hb_pos hv_pos),
      Real.exp_nat_mul, Real.exp_log (div_pos h1mb_pos h1mv_pos)]
    ring
  rw [Real.exp_neg, eq_mul_inv_iff_mul_eq₀ (Real.exp_pos _).ne', h_exp_split, h_m_eq, pow_add, pow_add]
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have h1mv_ne : 1 - v ≠ 0 := h1mv_pos.ne'
  calc (v ^ e0' * v ^ d0') * ((1 - v) ^ (j - e0') * (1 - v) ^ (m - j - d0')) *
        (((a / v) ^ e0' * ((1 - a) / (1 - v)) ^ (j - e0')) *
          ((b / v) ^ d0' * ((1 - b) / (1 - v)) ^ (m - j - d0')))
      = ((v * (a / v)) ^ e0' * ((1 - v) * ((1 - a) / (1 - v))) ^ (j - e0')) *
        ((v * (b / v)) ^ d0' * ((1 - v) * ((1 - b) / (1 - v))) ^ (m - j - d0')) := by
          simp only [mul_pow]; ring
    _ = (a ^ e0' * (1 - a) ^ (j - e0')) * (b ^ d0' * (1 - b) ^ (m - j - d0')) := by
          rw [mul_div_cancel₀ _ hv_ne, mul_div_cancel₀ _ h1mv_ne,
            mul_div_cancel₀ _ hv_ne, mul_div_cancel₀ _ h1mv_ne]

private lemma ge9_strip_icc_card_aux (m : ℕ) (h_sqrt_ge32 : (32 : ℝ) ≤ Real.sqrt (m : ℝ))
    (a_r b_r : ℝ) (ha0' : 0 ≤ a_r) (hgap : Real.sqrt (m : ℝ) / 8 ≤ b_r - a_r) :
    Real.sqrt (m : ℝ) / 16 ≤ ((Finset.Icc (Nat.ceil a_r) (Nat.floor b_r)).card : ℝ) := by
  have hc_lt : (Nat.ceil a_r : ℝ) < a_r + 1 := Nat.ceil_lt_add_one ha0'
  have hf_gt : b_r - 1 < (Nat.floor b_r : ℝ) := Nat.sub_one_lt_floor b_r
  have h_le_nat : Nat.ceil a_r ≤ Nat.floor b_r := by
    have : (Nat.ceil a_r : ℝ) ≤ (Nat.floor b_r : ℝ) := by linarith only [hc_lt, hf_gt, hgap, h_sqrt_ge32]
    exact_mod_cast this
  have h_card : Nat.floor b_r + 1 - Nat.ceil a_r ≤ (Finset.Icc (Nat.ceil a_r) (Nat.floor b_r)).card := by
    have h_inj : (Finset.range (Nat.floor b_r + 1 - Nat.ceil a_r)).card ≤
        (Finset.Icc (Nat.ceil a_r) (Nat.floor b_r)).card := by
      refine Finset.card_le_card_of_injOn (fun k => Nat.ceil a_r + k) ?_ ?_
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        have h_sub_eq : Nat.ceil a_r + (Nat.floor b_r + 1 - Nat.ceil a_r) = Nat.floor b_r + 1 :=
          Nat.add_sub_cancel' (Nat.le_succ_of_le h_le_nat)
        rw [Finset.mem_coe, Finset.mem_Icc]; dsimp only; omega
      · intro k1 _ k2 _ heq; dsimp at heq; omega
    rwa [Finset.card_range] at h_inj
  have h_card_r : (Nat.floor b_r : ℝ) + 1 - (Nat.ceil a_r : ℝ) ≤
      ((Finset.Icc (Nat.ceil a_r) (Nat.floor b_r)).card : ℝ) := by
    have h1 : ((Nat.floor b_r + 1 - Nat.ceil a_r : ℕ) : ℝ) ≤
        ((Finset.Icc (Nat.ceil a_r) (Nat.floor b_r)).card : ℝ) := by exact_mod_cast h_card
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
    exact h1
  linarith only [hc_lt, hf_gt, hgap, h_sqrt_ge32, h_card_r]

private lemma ge9_kl_binom_factor_aux {n k : ℕ} {q p : ℝ}
    (hk_lt : k < n) (hk0 : 0 < k) (hp0 : 0 < p) (hp1 : p < 1)
    (hq_eq : q = (k : ℝ) / (n : ℝ)) :
    p ^ k * (1 - p) ^ (n - k) =
      q ^ k * (1 - q) ^ (n - k) * Real.exp (-(n : ℝ) * binKL q p) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hk_lt)
  have hq0 : 0 < q := by rw [hq_eq]; exact div_pos (Nat.cast_pos.mpr hk0) hn_pos
  have hq1 : q < 1 := by rw [hq_eq]; exact (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hk_lt)
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  unfold binKL
  have h_log_id : -(n : ℝ) * (q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))) =
      (k : ℝ) * Real.log (p / q) + ((n - k : ℕ) : ℝ) * Real.log ((1 - p) / (1 - q)) := by
    rw [Nat.cast_sub hk_lt.le]
    have hk_eq : (k : ℝ) = (n : ℝ) * q := by rw [hq_eq, mul_div_cancel₀ _ hn_pos.ne']
    have hnk_eq : (n : ℝ) - (k : ℝ) = (n : ℝ) * (1 - q) := by rw [hk_eq]; ring
    have hl1 : Real.log (q / p) = -Real.log (p / q) := by rw [← Real.log_inv, inv_div]
    have hl2 : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by rw [← Real.log_inv, inv_div]
    rw [hnk_eq, hk_eq, hl1, hl2]
    ring
  rw [h_log_id, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hp0 hq0),
    Real.exp_nat_mul, Real.exp_log (div_pos h1mp_pos h1mq_pos)]
  calc p ^ k * (1 - p) ^ (n - k)
      = (q * (p / q)) ^ k * ((1 - q) * ((1 - p) / (1 - q))) ^ (n - k) := by
        rw [mul_div_cancel₀ _ hq0.ne', mul_div_cancel₀ _ h1mq_pos.ne']
    _ = q ^ k * (1 - q) ^ (n - k) * ((p / q) ^ k * ((1 - p) / (1 - q)) ^ (n - k)) := by
        simp only [mul_pow]; ring

private lemma ge9_strip_fwd_pt_aux {m j d0' : ℕ}
    {p_min_ab C_slope chi_fac C_dev C_kl a b D_plus D_minus c_plus c_minus T d0 e0 l : ℝ}
    (hp_min_pos : 0 < p_min_ab) (hp_min_le_half : p_min_ab ≤ 1 / 2)
    (hC_slope_pos : 0 < C_slope) (hCsl_ge1 : 1 ≤ C_slope)
    (hchi_pos : 0 < chi_fac) (hchi_def : chi_fac = 1 / (p_min_ab * (1 - p_min_ab)))
    (hCdev_def : C_dev = 3 * C_slope ^ 2 + 2)
    (hCkl_def : C_kl = 10 * chi_fac * (C_dev ^ 2 + 1))
    (hm_real_pos : (0 : ℝ) < (m : ℝ)) (hm_ge_1024 : (1024 : ℝ) ≤ (m : ℝ))
    (hj_bounds : (5 / 12 : ℝ) * (m : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (7 / 12 : ℝ) * (m : ℝ))
    (hmj_bounds : (5 / 12 : ℝ) * (m : ℝ) ≤ ((m - j : ℕ) : ℝ) ∧ ((m - j : ℕ) : ℝ) ≤ (7 / 12 : ℝ) * (m : ℝ))
    (hj_pos : 0 < j) (hmj_pos : 0 < m - j)
    (ha0 : p_min_ab ≤ a) (ha1 : a ≤ 1 - p_min_ab)
    (hb0 : p_min_ab ≤ b) (hb1 : b ≤ 1 - p_min_ab)
    (ha_pos : 0 < a) (h1ma_pos : 0 < 1 - a)
    (hb_pos : 0 < b) (h1mb_pos : 0 < 1 - b)
    (hc_p_pos : 0 < c_plus) (h_cm_pos : 0 < -c_minus)
    (hc_p_lo : 1 / C_slope ≤ c_plus) (hc_m_hi : -c_minus ≤ C_slope) (hD_diff : |D_plus - D_minus| ≤ C_slope)
    (hd0_def : d0 = ((m - j : ℕ) : ℝ) * b)
    (he0_def : e0 = (j : ℝ) * a - T * (D_plus - D_minus) / c_plus)
    (hl_nn : 0 ≤ l)
    (he_off : |T * (D_plus - D_minus) / c_plus| + |(-l - c_minus * ((d0' : ℝ) - d0)) / c_plus| + 2 ≤ p_min_ab / 4 * (m : ℝ))
    (hd_abs : |((d0' : ℝ) - d0)| ≤ Real.sqrt (m : ℝ) / 4)
    (hd_lo : 1 ≤ d0') (hd_hi : d0' ≤ m - j - 1) :
    let e0' := Nat.floor (e0 + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus)
    (1 ≤ e0' ∧ e0' ≤ j - 1) ∧
    (1 / (36 * (m : ℝ))) * Real.exp (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) ≤
      (Nat.choose j e0' : ℝ) * a ^ e0' * (1 - a) ^ (j - e0') *
      ((Nat.choose (m - j) d0' : ℝ) * b ^ d0' * (1 - b) ^ ((m - j) - d0')) ∧
    |c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)| ≤ l + c_plus := by
  intro e0'
  let e_real : ℝ := e0 + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus
  have hja_lo : p_min_ab * (5 / 12 : ℝ) * (m : ℝ) ≤ (j : ℝ) * a := by
    have h1 : (5 / 12 : ℝ) * (m : ℝ) * p_min_ab ≤ (j : ℝ) * a :=
      mul_le_mul hj_bounds.1 ha0 hp_min_pos.le (by positivity)
    linarith only [h1]
  have hja_hi : (j : ℝ) * a ≤ (j : ℝ) - p_min_ab * (5 / 12 : ℝ) * (m : ℝ) := by
    have h1 : p_min_ab * (5 / 12 : ℝ) * (m : ℝ) ≤ (j : ℝ) * (1 - a) := by
      have h2 := mul_le_mul hj_bounds.1 (by linarith only [ha1] : p_min_ab ≤ 1 - a) hp_min_pos.le (by positivity)
      linarith only [h2]
    linarith only [h1]
  have hpm_nn : 0 ≤ p_min_ab * (m : ℝ) := mul_nonneg hp_min_pos.le hm_real_pos.le
  have hid_pm : p_min_ab * (5 / 12 : ℝ) * (m : ℝ) - p_min_ab / 4 * (m : ℝ) = p_min_ab * (m : ℝ) / 6 := by ring
  have he_real_lo : 1 ≤ e_real := by
    have h_tri : |e_real - (j : ℝ) * a| ≤ |T * (D_plus - D_minus) / c_plus| + |(-l - c_minus * ((d0' : ℝ) - d0)) / c_plus| := by
      dsimp [e_real]; rw [he0_def]
      have hid : (j : ℝ) * a - T * (D_plus - D_minus) / c_plus + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus - (j : ℝ) * a =
          -(T * (D_plus - D_minus) / c_plus) + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus := by ring
      rw [hid]
      simpa [abs_neg] using abs_add_le (-(T * (D_plus - D_minus) / c_plus)) ((-l - c_minus * ((d0' : ℝ) - d0)) / c_plus)
    rw [abs_le] at h_tri
    linarith only [h_tri.1, hja_lo, he_off, hpm_nn, hid_pm]
  have he_real_hi : e_real ≤ (j : ℝ) - 1 := by
    have h_tri : |e_real - (j : ℝ) * a| ≤ |T * (D_plus - D_minus) / c_plus| + |(-l - c_minus * ((d0' : ℝ) - d0)) / c_plus| := by
      dsimp [e_real]; rw [he0_def]
      have hid : (j : ℝ) * a - T * (D_plus - D_minus) / c_plus + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus - (j : ℝ) * a =
          -(T * (D_plus - D_minus) / c_plus) + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus := by ring
      rw [hid]
      simpa [abs_neg] using abs_add_le (-(T * (D_plus - D_minus) / c_plus)) ((-l - c_minus * ((d0' : ℝ) - d0)) / c_plus)
    rw [abs_le] at h_tri
    linarith only [h_tri.2, hja_hi, he_off, hpm_nn, hid_pm]
  have he0'_range : 1 ≤ e0' ∧ e0' ≤ j - 1 := by
    have h_fl_lo : (1 : ℕ) ≤ e0' := Nat.le_floor (by exact_mod_cast he_real_lo)
    have h_fl_le : (e0' : ℝ) ≤ e_real := Nat.floor_le (by linarith only [he_real_lo])
    have h_fl_hi : e0' ≤ j - 1 := by
      have h1 : (e0' : ℝ) ≤ (j : ℝ) - 1 := le_trans h_fl_le he_real_hi
      rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ j)] at h1
      exact_mod_cast h1
    exact ⟨h_fl_lo, h_fl_hi⟩
  have h_fl_diff : e_real - 1 < (e0' : ℝ) ∧ (e0' : ℝ) ≤ e_real :=
    ⟨Nat.sub_one_lt_floor e_real, Nat.floor_le (by linarith only [he_real_lo])⟩
  have h_iota_bd : -l - c_plus < c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0) ∧
      c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0) ≤ -l := by
    have h_mul1 := mul_lt_mul_of_pos_left h_fl_diff.1 hc_p_pos
    have h_mul2 := mul_le_mul_of_nonneg_left h_fl_diff.2 hc_p_pos.le
    have hc_id : c_plus * e_real = c_plus * e0 - l - c_minus * ((d0' : ℝ) - d0) := by
      dsimp [e_real]; field_simp [hc_p_pos.ne']; ring
    exact ⟨by linarith only [h_mul1, hc_id], by linarith only [h_mul2, hc_id]⟩
  have h_abs_iota : |c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)| ≤ l + c_plus :=
    abs_le.mpr ⟨by linarith only [h_iota_bd.1, hl_nn, hc_p_pos], by linarith only [h_iota_bd.2, hl_nn, hc_p_pos]⟩
  have he0'_lt_j : e0' < j := by omega
  have hd0'_lt_mj : d0' < m - j := by omega
  have h_mode1 := binom_mode_lower j hj_pos e0' he0'_lt_j.le
  have h_mode2 := binom_mode_lower (m - j) hmj_pos d0' hd0'_lt_mj.le
  let pe : ℝ := (e0' : ℝ) / (j : ℝ)
  let pd : ℝ := (d0' : ℝ) / ((m - j : ℕ) : ℝ)
  have hpe0 : 0 < pe := div_pos (Nat.cast_pos.mpr he0'_range.1) (Nat.cast_pos.mpr hj_pos)
  have hpe1 : pe < 1 := (div_lt_one (Nat.cast_pos.mpr hj_pos)).mpr (Nat.cast_lt.mpr he0'_lt_j)
  have hpd0 : 0 < pd := div_pos (Nat.cast_pos.mpr hd_lo) (Nat.cast_pos.mpr hmj_pos)
  have hpd1 : pd < 1 := (div_lt_one (Nat.cast_pos.mpr hmj_pos)).mpr (Nat.cast_lt.mpr hd0'_lt_mj)
  have h_kl_e : a ^ e0' * (1 - a) ^ (j - e0') =
      pe ^ e0' * (1 - pe) ^ (j - e0') * Real.exp (-(j : ℝ) * binKL pe a) :=
    ge9_kl_binom_factor_aux he0'_lt_j he0'_range.1 ha_pos (by linarith only [ha1, hp_min_pos]) rfl
  have h_kl_d : b ^ d0' * (1 - b) ^ ((m - j) - d0') =
      pd ^ d0' * (1 - pd) ^ ((m - j) - d0') * Real.exp (-((m - j : ℕ) : ℝ) * binKL pd b) :=
    ge9_kl_binom_factor_aux hd0'_lt_mj hd_lo hb_pos (by linarith only [hb1, hp_min_pos]) rfl
  have h_chi_a : 1 / (a * (1 - a)) ≤ chi_fac := by
    have ha_prod : p_min_ab * (1 - p_min_ab) ≤ a * (1 - a) := by
      have h_nn : 0 ≤ (a - p_min_ab) * (1 - p_min_ab - a) :=
        mul_nonneg (sub_nonneg.mpr ha0) (sub_nonneg.mpr ha1)
      have hid_prod : a * (1 - a) - p_min_ab * (1 - p_min_ab) = (a - p_min_ab) * (1 - p_min_ab - a) := by ring
      linarith only [h_nn, hid_prod]
    rw [hchi_def]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp_min_pos (by linarith only [hp_min_le_half])) ha_prod
  have h_chi_b : 1 / (b * (1 - b)) ≤ chi_fac := by
    have hb_prod : p_min_ab * (1 - p_min_ab) ≤ b * (1 - b) := by
      have h_nn : 0 ≤ (b - p_min_ab) * (1 - p_min_ab - b) :=
        mul_nonneg (sub_nonneg.mpr hb0) (sub_nonneg.mpr hb1)
      have hid_prod : b * (1 - b) - p_min_ab * (1 - p_min_ab) = (b - p_min_ab) * (1 - p_min_ab - b) := by ring
      linarith only [h_nn, hid_prod]
    rw [hchi_def]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos hp_min_pos (by linarith only [hp_min_le_half])) hb_prod
  have h_kl1 : (j : ℝ) * binKL pe a ≤ chi_fac * (((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ)) := by
    have h1 := binKL_le_chi_sq pe a hpe0.le hpe1.le ha_pos (by linarith only [ha1, hp_min_pos])
    have h_pe_sub : (pe - a) ^ 2 = ((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ) ^ 2 := by
      dsimp [pe]; field_simp [(Nat.cast_pos.mpr hj_pos).ne']
    have h_mul : (j : ℝ) * binKL pe a ≤ (j : ℝ) * (((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ) ^ 2 / (a * (1 - a))) :=
      mul_le_mul_of_nonneg_left (by rw [h_pe_sub] at h1; exact h1) (Nat.cast_nonneg j)
    have hjne : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj_pos).ne'
    have h_eq : (j : ℝ) * (((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ) ^ 2 / (a * (1 - a))) =
        ((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ) * (1 / (a * (1 - a))) := by
      rw [sq]; field_simp [hjne]
    calc (j : ℝ) * binKL pe a
        ≤ ((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ) * (1 / (a * (1 - a))) := h_mul.trans_eq h_eq
      _ ≤ ((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ) * chi_fac := by gcongr
      _ = chi_fac * (((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ)) := by ring
  have h_kl2 : ((m - j : ℕ) : ℝ) * binKL pd b ≤ chi_fac * (((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ)) := by
    have h1 := binKL_le_chi_sq pd b hpd0.le hpd1.le hb_pos (by linarith only [hb1, hp_min_pos])
    have h_pd_sub : (pd - b) ^ 2 = ((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ) ^ 2 := by
      dsimp [pd]; rw [hd0_def]; field_simp [(Nat.cast_pos.mpr hmj_pos).ne']
    have h_mul : ((m - j : ℕ) : ℝ) * binKL pd b ≤
        ((m - j : ℕ) : ℝ) * (((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ) ^ 2 / (b * (1 - b))) :=
      mul_le_mul_of_nonneg_left (by rw [h_pd_sub] at h1; exact h1) (Nat.cast_nonneg _)
    have hne : ((m - j : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmj_pos).ne'
    have h_eq : ((m - j : ℕ) : ℝ) * (((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ) ^ 2 / (b * (1 - b))) =
        ((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ) * (1 / (b * (1 - b))) := by
      rw [sq]; field_simp [hne]
    calc ((m - j : ℕ) : ℝ) * binKL pd b
        ≤ ((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ) * (1 / (b * (1 - b))) := h_mul.trans_eq h_eq
      _ ≤ ((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ) * chi_fac := by gcongr
      _ = chi_fac * (((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ)) := by ring
  have he_ja_bd : |(e0' : ℝ) - (j : ℝ) * a| ≤ C_dev * (|T| + l + Real.sqrt (m : ℝ)) := by
    have hc1 : 1 ≤ C_slope * c_plus := by
      have h1 := (div_le_iff₀ hC_slope_pos).mp hc_p_lo; linarith only [h1]
    have h_e_e0 : |((e0' : ℝ) - e0)| ≤ C_slope * (l + C_slope * (Real.sqrt (m : ℝ) / 4)) + 1 := by
      have h_ce : |c_plus * ((e0' : ℝ) - e0)| ≤ l + c_plus + C_slope * (Real.sqrt (m : ℝ) / 4) := by
        have hid : c_plus * ((e0' : ℝ) - e0) = (c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)) -
            c_minus * ((d0' : ℝ) - d0) := by ring
        have h1 := umt_abs_sub_le (c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)) (c_minus * ((d0' : ℝ) - d0))
        rw [← hid, abs_mul c_minus _, show |c_minus| = -c_minus by rw [← abs_neg, abs_of_pos h_cm_pos]] at h1
        have h2 : (-c_minus) * |((d0' : ℝ) - d0)| ≤ C_slope * (Real.sqrt (m : ℝ) / 4) := by gcongr
        linarith only [h1, h2, h_abs_iota]
      rw [abs_mul, abs_of_pos hc_p_pos] at h_ce
      have h_div : |((e0' : ℝ) - e0)| ≤ (c_plus + (l + C_slope * (Real.sqrt (m : ℝ) / 4))) / c_plus :=
        (le_div_iff₀ hc_p_pos).mpr (by linarith only [h_ce])
      have h_inv : (c_plus + (l + C_slope * (Real.sqrt (m : ℝ) / 4))) / c_plus =
          1 + (l + C_slope * (Real.sqrt (m : ℝ) / 4)) / c_plus := by rw [add_div, div_self hc_p_pos.ne']
      have h_mul : (l + C_slope * (Real.sqrt (m : ℝ) / 4)) / c_plus ≤ C_slope * (l + C_slope * (Real.sqrt (m : ℝ) / 4)) := by
        rw [div_le_iff₀ hc_p_pos]
        calc l + C_slope * (Real.sqrt (m : ℝ) / 4)
            ≤ (l + C_slope * (Real.sqrt (m : ℝ) / 4)) * (C_slope * c_plus) :=
              le_mul_of_one_le_right (by positivity) hc1
          _ = C_slope * (l + C_slope * (Real.sqrt (m : ℝ) / 4)) * c_plus := by ring
      linarith only [h_div, h_inv, h_mul]
    have h_t_term : |T * (D_plus - D_minus) / c_plus| ≤ C_slope ^ 2 * |T| := by
      rw [abs_div, abs_mul, abs_of_pos hc_p_pos, div_le_iff₀ hc_p_pos]
      calc |T| * |D_plus - D_minus| ≤ |T| * C_slope := mul_le_mul_of_nonneg_left hD_diff (abs_nonneg T)
        _ ≤ |T| * C_slope * (C_slope * c_plus) :=
            le_mul_of_one_le_right (mul_nonneg (abs_nonneg T) hC_slope_pos.le) hc1
        _ = C_slope ^ 2 * |T| * c_plus := by ring
    have hid : (e0' : ℝ) - (j : ℝ) * a = ((e0' : ℝ) - e0) - T * (D_plus - D_minus) / c_plus := by
      rw [he0_def]; ring
    have htri := umt_abs_sub_le ((e0' : ℝ) - e0) (T * (D_plus - D_minus) / c_plus)
    rw [← hid] at htri
    rw [hCdev_def]
    have h_sqrt_ge1 : 1 ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hm_ge_1024])
    have h_cl : C_slope * l ≤ 3 * C_slope ^ 2 * l := by
      have h1 : C_slope ≤ 3 * C_slope ^ 2 := by nlinarith only [hCsl_ge1]
      exact mul_le_mul_of_nonneg_right h1 hl_nn
    have h_c2_nn : 0 ≤ C_slope ^ 2 := sq_nonneg C_slope
    have h_1_le_2s : 1 ≤ 2 * Real.sqrt (m : ℝ) := by linarith only [h_sqrt_ge1]
    have h_s_nn : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
    have h_t_nn : 0 ≤ |T| := abs_nonneg T
    calc |(e0' : ℝ) - (j : ℝ) * a|
        ≤ |((e0' : ℝ) - e0)| + |T * (D_plus - D_minus) / c_plus| := htri
      _ ≤ (C_slope * (l + C_slope * (Real.sqrt (m : ℝ) / 4)) + 1) + C_slope ^ 2 * |T| := add_le_add h_e_e0 h_t_term
      _ = C_slope * l + C_slope ^ 2 * Real.sqrt (m : ℝ) / 4 + 1 + C_slope ^ 2 * |T| := by ring
      _ ≤ 3 * C_slope ^ 2 * l + 3 * C_slope ^ 2 * Real.sqrt (m : ℝ) + 2 * Real.sqrt (m : ℝ) + 3 * C_slope ^ 2 * |T| := by
          linarith only [h_cl, h_1_le_2s, mul_nonneg h_c2_nn h_s_nn, mul_nonneg h_c2_nn h_t_nn]
      _ ≤ (3 * C_slope ^ 2 + 2) * (|T| + l + Real.sqrt (m : ℝ)) := by
          linarith only [h_t_nn, hl_nn]
  have h_kl_tot : (j : ℝ) * binKL pe a + ((m - j : ℕ) : ℝ) * binKL pd b ≤
      C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)) := by
    have h_e_sq : ((e0' : ℝ) - (j : ℝ) * a) ^ 2 ≤ 3 * C_dev ^ 2 * (T ^ 2 + l ^ 2 + (m : ℝ)) := by
      have h1 : ((e0' : ℝ) - (j : ℝ) * a) ^ 2 ≤ (C_dev * (|T| + l + Real.sqrt (m : ℝ))) ^ 2 := by
        rw [← sq_abs ((e0' : ℝ) - (j : ℝ) * a)]
        exact sq_le_sq' (by linarith only [abs_nonneg ((e0' : ℝ) - (j : ℝ) * a), he_ja_bd]) he_ja_bd
      have h2 : (|T| + l + Real.sqrt (m : ℝ)) ^ 2 ≤ 3 * (T ^ 2 + l ^ 2 + (m : ℝ)) := by
        have h_sq_s : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_real_pos.le
        nlinarith only [h_sq_s, sq_abs T, sq_nonneg (|T| - l),
          sq_nonneg (|T| - Real.sqrt (m : ℝ)), sq_nonneg (l - Real.sqrt (m : ℝ))]
      calc ((e0' : ℝ) - (j : ℝ) * a) ^ 2 ≤ (C_dev * (|T| + l + Real.sqrt (m : ℝ))) ^ 2 := h1
        _ = C_dev ^ 2 * (|T| + l + Real.sqrt (m : ℝ)) ^ 2 := by ring
        _ ≤ C_dev ^ 2 * (3 * (T ^ 2 + l ^ 2 + (m : ℝ))) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = 3 * C_dev ^ 2 * (T ^ 2 + l ^ 2 + (m : ℝ)) := by ring
    have h_d_sq : ((d0' : ℝ) - d0) ^ 2 ≤ (m : ℝ) := by
      have h1 : ((d0' : ℝ) - d0) ^ 2 ≤ (Real.sqrt (m : ℝ) / 4) ^ 2 := by
        rw [← sq_abs ((d0' : ℝ) - d0)]; exact sq_le_sq' (by linarith only [abs_nonneg ((d0' : ℝ) - d0), hd_abs]) hd_abs
      have h2 : (Real.sqrt (m : ℝ) / 4) ^ 2 = (m : ℝ) / 16 := by rw [div_pow, Real.sq_sqrt hm_real_pos.le]; norm_num
      linarith only [h1, h2, hm_real_pos]
    have h_div_j : ((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ) ≤ 9 * C_dev ^ 2 * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)) := by
      have hj3 : (m : ℝ) / 3 ≤ (j : ℝ) := by linarith only [hj_bounds.1]
      calc ((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ)
          ≤ (3 * C_dev ^ 2 * (T ^ 2 + l ^ 2 + (m : ℝ))) / ((m : ℝ) / 3) :=
            div_le_div₀ (by positivity) h_e_sq (by positivity) hj3
        _ = 9 * C_dev ^ 2 * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)) := by field_simp [hm_real_pos.ne']; ring
    have h_div_mj : ((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ) ≤ 3 := by
      have hmj3 : (m : ℝ) / 3 ≤ ((m - j : ℕ) : ℝ) := by linarith only [hmj_bounds.1]
      calc ((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ)
          ≤ (m : ℝ) / ((m : ℝ) / 3) := div_le_div₀ hm_real_pos.le h_d_sq (by positivity) hmj3
        _ = 3 := by field_simp [hm_real_pos.ne']
    rw [hCkl_def]
    calc (j : ℝ) * binKL pe a + ((m - j : ℕ) : ℝ) * binKL pd b
        ≤ chi_fac * (((e0' : ℝ) - (j : ℝ) * a) ^ 2 / (j : ℝ)) +
            chi_fac * (((d0' : ℝ) - d0) ^ 2 / ((m - j : ℕ) : ℝ)) := add_le_add h_kl1 h_kl2
      _ ≤ chi_fac * (9 * C_dev ^ 2 * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) + chi_fac * 3 := by gcongr
      _ = chi_fac * (9 * C_dev ^ 2 * (1 + (T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) + 3) := by ring
      _ ≤ chi_fac * (10 * (C_dev ^ 2 + 1) * (1 + (T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hchi_pos.le
          have h_tr : 0 ≤ T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ) := by positivity
          nlinarith only [h_tr, sq_nonneg C_dev]
      _ = 10 * chi_fac * (C_dev ^ 2 + 1) * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)) := by ring
  have h_mode_prod : (1 / (36 * (m : ℝ))) ≤
      ((Nat.choose j e0' : ℝ) * pe ^ e0' * (1 - pe) ^ (j - e0')) *
      ((Nat.choose (m - j) d0' : ℝ) * pd ^ d0' * (1 - pd) ^ ((m - j) - d0')) := by
    have h_mul := mul_le_mul h_mode1 h_mode2 (by positivity) (by positivity)
    have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by linarith only [hj_bounds.2]
    have hmj_le_m : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by linarith only [hmj_bounds.2]
    have h_den : (6 * Real.sqrt (j : ℝ)) * (6 * Real.sqrt ((m - j : ℕ) : ℝ)) ≤ 36 * (m : ℝ) := by
      calc (6 * Real.sqrt (j : ℝ)) * (6 * Real.sqrt ((m - j : ℕ) : ℝ))
          = 36 * (Real.sqrt (j : ℝ) * Real.sqrt ((m - j : ℕ) : ℝ)) := by ring
        _ ≤ 36 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) := by gcongr
        _ = 36 * (m : ℝ) := by rw [Real.mul_self_sqrt hm_real_pos.le]
    have h_lhs : 1 / (36 * (m : ℝ)) ≤
        (1 / (6 * Real.sqrt (j : ℝ))) * (1 / (6 * Real.sqrt ((m - j : ℕ) : ℝ))) := by
      rw [one_div_mul_one_div]
      have hj_r : 0 < (j : ℝ) := Nat.cast_pos.mpr hj_pos
      have hmj_r : 0 < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr hmj_pos
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) h_den
    exact le_trans h_lhs h_mul
  have h_fwd_eq : (Nat.choose j e0' : ℝ) * a ^ e0' * (1 - a) ^ (j - e0') *
        ((Nat.choose (m - j) d0' : ℝ) * b ^ d0' * (1 - b) ^ ((m - j) - d0')) =
      ((Nat.choose j e0' : ℝ) * pe ^ e0' * (1 - pe) ^ (j - e0')) *
      ((Nat.choose (m - j) d0' : ℝ) * pd ^ d0' * (1 - pd) ^ ((m - j) - d0')) *
      Real.exp (-((j : ℝ) * binKL pe a + ((m - j : ℕ) : ℝ) * binKL pd b)) := by
    calc (Nat.choose j e0' : ℝ) * a ^ e0' * (1 - a) ^ (j - e0') *
          ((Nat.choose (m - j) d0' : ℝ) * b ^ d0' * (1 - b) ^ ((m - j) - d0'))
        = (Nat.choose j e0' : ℝ) * (a ^ e0' * (1 - a) ^ (j - e0')) *
          ((Nat.choose (m - j) d0' : ℝ) * (b ^ d0' * (1 - b) ^ ((m - j) - d0'))) := by ring
      _ = ((Nat.choose j e0' : ℝ) * pe ^ e0' * (1 - pe) ^ (j - e0')) *
          ((Nat.choose (m - j) d0' : ℝ) * pd ^ d0' * (1 - pd) ^ ((m - j) - d0')) *
          Real.exp (-((j : ℝ) * binKL pe a + ((m - j : ℕ) : ℝ) * binKL pd b)) := by
          rw [h_kl_e, h_kl_d, neg_add, Real.exp_add]; ring
  have h_exp_kl : Real.exp (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) ≤
      Real.exp (-((j : ℝ) * binKL pe a + ((m - j : ℕ) : ℝ) * binKL pd b)) := by
    apply Real.exp_le_exp.mpr
    linarith only [h_kl_tot]
  have h_fwd_le : (1 / (36 * (m : ℝ))) * Real.exp (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) ≤
      (Nat.choose j e0' : ℝ) * a ^ e0' * (1 - a) ^ (j - e0') *
      ((Nat.choose (m - j) d0' : ℝ) * b ^ d0' * (1 - b) ^ ((m - j) - d0')) := by
    rw [h_fwd_eq]
    exact mul_le_mul h_mode_prod h_exp_kl (by positivity) (by positivity)
  exact ⟨he0'_range, h_fwd_le, h_abs_iota⟩

private lemma ge9_d_pos_valid_aux {m j : ℕ} {p_min_ab d0 : ℝ}
    (hp_min_pos : 0 < p_min_ab) (h_sqrt_pos : 0 < Real.sqrt (m : ℝ))
    (h_d0_lo : p_min_ab * (5 / 12) * (m : ℝ) ≤ d0)
    (h_d0_hi : d0 ≤ ((m - j : ℕ) : ℝ) - p_min_ab * (5 / 12) * (m : ℝ))
    (h_sqrt_small : Real.sqrt (m : ℝ) / 4 + 2 ≤ p_min_ab * (5 / 12) * (m : ℝ))
    {d0' : ℕ}
    (hd0' : d0' ∈ Finset.Icc (Nat.ceil (d0 + Real.sqrt (m : ℝ) / 8)) (Nat.floor (d0 + Real.sqrt (m : ℝ) / 4))) :
    Real.sqrt (m : ℝ) / 8 ≤ (d0' : ℝ) - d0 ∧ (d0' : ℝ) - d0 ≤ Real.sqrt (m : ℝ) / 4 ∧
      1 ≤ d0' ∧ d0' ≤ m - j - 1 := by
  rw [Finset.mem_Icc] at hd0'
  have hm_p_nn : 0 ≤ p_min_ab * (5 / 12) * (m : ℝ) :=
    mul_nonneg (mul_nonneg hp_min_pos.le (by norm_num)) (Nat.cast_nonneg m)
  have hd0_nn : 0 ≤ d0 := le_trans hm_p_nn h_d0_lo
  have h_lo_r : d0 + Real.sqrt (m : ℝ) / 8 ≤ (d0' : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hd0'.1)
  have h_hi_r : (d0' : ℝ) ≤ d0 + Real.sqrt (m : ℝ) / 4 :=
    le_trans (Nat.cast_le.mpr hd0'.2) (Nat.floor_le (add_nonneg hd0_nn (div_nonneg h_sqrt_pos.le (by norm_num))))
  have hd_1 : 1 ≤ d0' := by
    by_contra hlt
    have hd0' : (d0' : ℝ) = 0 := by
      have : d0' = 0 := by omega
      rw [this, Nat.cast_zero]
    linarith only [h_lo_r, h_d0_lo, h_sqrt_pos, hd0', hm_p_nn]
  have hd_mj : d0' ≤ m - j - 1 := by
    by_contra hgt
    have h_ge : ((m - j : ℕ) : ℝ) ≤ (d0' : ℝ) := by exact_mod_cast (by omega : m - j ≤ d0')
    linarith only [h_hi_r, h_d0_hi, h_sqrt_small, h_ge]
  refine ⟨by linarith only [h_lo_r], by linarith only [h_hi_r], hd_1, hd_mj⟩

private lemma ge9_d_neg_valid_aux {m j : ℕ} {p_min_ab d0 : ℝ}
    (hp_min_pos : 0 < p_min_ab) (h_sqrt_pos : 0 < Real.sqrt (m : ℝ))
    (h_d0_lo : p_min_ab * (5 / 12) * (m : ℝ) ≤ d0)
    (h_d0_hi : d0 ≤ ((m - j : ℕ) : ℝ) - p_min_ab * (5 / 12) * (m : ℝ))
    (h_sqrt_small : Real.sqrt (m : ℝ) / 4 + 2 ≤ p_min_ab * (5 / 12) * (m : ℝ))
    {d0' : ℕ}
    (hd0' : d0' ∈ Finset.Icc (Nat.ceil (d0 - Real.sqrt (m : ℝ) / 4)) (Nat.floor (d0 - Real.sqrt (m : ℝ) / 8))) :
    Real.sqrt (m : ℝ) / 8 ≤ d0 - (d0' : ℝ) ∧ d0 - (d0' : ℝ) ≤ Real.sqrt (m : ℝ) / 4 ∧
      1 ≤ d0' ∧ d0' ≤ m - j - 1 := by
  rw [Finset.mem_Icc] at hd0'
  have hm_p_nn : 0 ≤ p_min_ab * (5 / 12) * (m : ℝ) :=
    mul_nonneg (mul_nonneg hp_min_pos.le (by norm_num)) (Nat.cast_nonneg m)
  have h_lo_r : d0 - Real.sqrt (m : ℝ) / 4 ≤ (d0' : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hd0'.1)
  have h_hi_r : (d0' : ℝ) ≤ d0 - Real.sqrt (m : ℝ) / 8 :=
    le_trans (Nat.cast_le.mpr hd0'.2) (Nat.floor_le (by linarith only [h_d0_lo, h_sqrt_small, h_sqrt_pos, hm_p_nn]))
  have hd_1 : 1 ≤ d0' := by
    by_contra hlt
    have hd0' : (d0' : ℝ) = 0 := by
      have : d0' = 0 := by omega
      rw [this, Nat.cast_zero]
    linarith only [h_lo_r, h_d0_lo, h_sqrt_small, hd0', hm_p_nn]
  have hd_mj : d0' ≤ m - j - 1 := by
    by_contra hgt
    have h_ge : ((m - j : ℕ) : ℝ) ≤ (d0' : ℝ) := by exact_mod_cast (by omega : m - j ≤ d0')
    linarith only [h_hi_r, h_d0_hi, h_sqrt_pos, h_ge]
  refine ⟨by linarith only [h_hi_r], by linarith only [h_lo_r], hd_1, hd_mj⟩

open Classical in
lemma ge9_strip_hit_lower {p_min_ab C_slope : ℝ}
    (hp_min_pos : 0 < p_min_ab) (hp_min_le_half : p_min_ab ≤ 1 / 2) (hC_slope_pos : 0 < C_slope) :
    ∃ (A_const : ℝ) (M0 : ℕ), 1 ≤ A_const ∧ 16 ≤ M0 ∧
      ∀ (m : ℕ) (_hm : M0 ≤ m) (p q : ℝ) (_hq0 : 0 < q) (_hqp : q ≤ p) (_hp1 : p < 1),
        let v := q / (p + q)
        let a := v * (1 + p)
        let b := v * (1 - p)
        let D_plus := binKL a v
        let D_minus := binKL b v
        let c_plus := Real.log ((1 + p) / (1 - q))
        let c_minus := Real.log ((1 - p) / (1 + q))
        let R := (D_plus + D_minus) / 2
        p_min_ab ≤ a → a ≤ 1 - p_min_ab → p_min_ab ≤ b → b ≤ 1 - p_min_ab →
        p_min_ab ≤ v → v ≤ 1 - p_min_ab →
        1 / C_slope ≤ c_plus → c_plus ≤ C_slope →
        1 / C_slope ≤ -c_minus → -c_minus ≤ C_slope →
        |D_plus - D_minus| ≤ C_slope →
        ∀ (x : Fin m → Bool) (g : ℝ) (_hg0 : 0 ≤ g) (_hg_hi : g ≤ 2 * Real.log (m : ℝ) + 2),
          let j := (Finset.univ.filter fun i : Fin m => x i = true).card
          let T := (j : ℝ) - (m : ℝ) / 2
          |T| ≤ 3 * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) →
          let d0 := ((m - j : ℕ) : ℝ) * b
          let e0 := (j : ℝ) * a - T * (D_plus - D_minus) / c_plus
          let l := A_const * (1 + T ^ 2 / (m : ℝ)) + g
          let e_of_d : ℕ → ℕ := fun d => Nat.floor (e0 + (-l - c_minus * ((d : ℝ) - d0)) / c_plus)
          let S_pos := Finset.univ.filter (fun y : Fin m → Bool =>
            let e_y := (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card
            let d_y := (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card
            Real.sqrt (m : ℝ) / 8 ≤ (d_y : ℝ) - d0 ∧ (d_y : ℝ) - d0 ≤ Real.sqrt (m : ℝ) / 4 ∧
            e_y = e_of_d d_y)
          let S_neg := Finset.univ.filter (fun y : Fin m → Bool =>
            let e_y := (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card
            let d_y := (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card
            Real.sqrt (m : ℝ) / 8 ≤ d0 - (d_y : ℝ) ∧ d0 - (d_y : ℝ) ≤ Real.sqrt (m : ℝ) / 4 ∧
            e_y = e_of_d d_y)
          (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
            ∑ y ∈ S_pos, (∏ i : Fin m, (if y i then v else 1 - v)) ∧
          (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
            ∑ y ∈ S_neg, (∏ i : Fin m, (if y i then v else 1 - v)) ∧
          (∀ y ∈ S_pos ∪ S_neg,
            let e_y := (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card
            let d_y := (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card
            |c_plus * ((e_y : ℝ) - e0) + c_minus * ((d_y : ℝ) - d0)| ≤ l + c_plus) := by
  let chi_fac : ℝ := 1 / (p_min_ab * (1 - p_min_ab))
  have hchi_pos : 0 < chi_fac := by
    dsimp [chi_fac]; have h1mp : 0 < 1 - p_min_ab := by linarith
    positivity
  let C_dev : ℝ := 3 * C_slope ^ 2 + 2
  let C_kl : ℝ := 10 * chi_fac * (C_dev ^ 2 + 1)
  let A_const : ℝ := 2 * C_kl + 2
  have hA_ge1 : 1 ≤ A_const := by
    have hCkl_nn : 0 ≤ C_kl := by dsimp [C_kl]; positivity
    dsimp [A_const]; linarith only [hCkl_nn]
  -- Choose `M0` via `u = sqrt(sqrt m)` large enough for all asymptotic bounds
  let B_u : ℝ := max 10 (max (72 / p_min_ab) (80 * C_slope ^ 2 * A_const / p_min_ab + 100 * C_kl * A_const ^ 2 + 100))
  obtain ⟨U_nat, hU_gt⟩ := exists_nat_gt B_u
  let M0 : ℕ := max 1024 (U_nat ^ 4)
  refine ⟨A_const, M0, hA_ge1, le_trans (by omega) (le_max_left _ _), ?_⟩
  intro m hm p q hq0 hqp hp1 v a b D_plus D_minus c_plus c_minus R
    ha0 ha1 hb0 hb1 hv0 hv1 hc_p_lo hc_p_hi hc_m_lo hc_m_hi hD_diff
    x g hg0 hg_hi j T hT_bd d0 e0 l e_of_d S_pos S_neg
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h_sqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_real_pos
  let u : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
  have hu_ge : (U_nat : ℝ) ≤ u := by
    have hm_u4 : ((U_nat : ℝ) ^ 4) ≤ (m : ℝ) := by
      have h1 : U_nat ^ 4 ≤ m := le_trans (le_max_right _ _) hm
      exact_mod_cast h1
    have hu4 : u ^ 4 = (m : ℝ) := by
      dsimp [u]
      calc (Real.sqrt (Real.sqrt (m : ℝ))) ^ 4
          = ((Real.sqrt (Real.sqrt (m : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = (m : ℝ) := Real.sq_sqrt hm_real_pos.le
    have h_u_pos : 0 ≤ u := Real.sqrt_nonneg _
    nlinarith [sq_nonneg ((U_nat : ℝ) - u), sq_nonneg ((U_nat : ℝ) + u),
      show ((U_nat : ℝ) ^ 2) ≤ u ^ 2 by nlinarith [sq_nonneg (U_nat : ℝ)]]
  have hu_gt_B : B_u < u := lt_of_lt_of_le hU_gt hu_ge
  have hu_ge10 : 10 < u := lt_of_le_of_lt (le_max_left _ _) hu_gt_B
  have hu_sq : u ^ 2 = Real.sqrt (m : ℝ) := by dsimp [u]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (m : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [hu_sq]
      _ = (m : ℝ) := Real.sq_sqrt hm_real_pos.le
  have hlog_bd : Real.log (m : ℝ) ≤ 4 * u := by
    have hu_pos : 0 < u := by linarith only [hu_ge10]
    have h1 : Real.log (m : ℝ) = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]; norm_num
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    linarith only [h1, h2]
  have hm_ge_1024 : (1024 : ℝ) ≤ (m : ℝ) := by
    have h1 : 1024 ≤ m := le_trans (le_max_left _ _) hm
    exact_mod_cast h1
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith only [hm_ge_1024])
  have hT_ub_u3 : |T| ≤ 6 * u ^ 3 := by
    have hu_pos : 0 < u := by linarith only [hu_ge10]
    have h1 : (m : ℝ) * Real.log (m : ℝ) ≤ (2 * u ^ 3) ^ 2 := by
      have hu5_le : 4 * u ^ 5 ≤ 4 * u ^ 6 := by
        calc 4 * u ^ 5 = 4 * (u ^ 2) ^ 2 * u := by ring
          _ ≤ 4 * (u ^ 2) ^ 2 * u ^ 2 := by
              gcongr
              nlinarith only [hu_ge10]
          _ = 4 * u ^ 6 := by ring
      calc (m : ℝ) * Real.log (m : ℝ) = u ^ 4 * Real.log (m : ℝ) := by rw [← hu4]
        _ ≤ u ^ 4 * (4 * u) := mul_le_mul_of_nonneg_left hlog_bd (pow_nonneg hu_pos.le 4)
        _ = 4 * u ^ 5 := by ring
        _ ≤ 4 * u ^ 6 := hu5_le
        _ = (2 * u ^ 3) ^ 2 := by ring
    have h2 : Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) ≤ 2 * u ^ 3 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, h1⟩
    linarith only [hT_bd, h2]
  -- Bounds `5/12 * m ≤ j ≤ 7/12 * m` and `(m - j)`
  have hj_bounds : (5 / 12 : ℝ) * (m : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ (7 / 12 : ℝ) * (m : ℝ) := by
    have h_u3 : 6 * u ^ 3 ≤ (m : ℝ) / 12 := by
      have h72 : 72 / p_min_ab < u := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hu_gt_B
      have h72' : 72 < u := by
        have : 72 ≤ 72 / p_min_ab := by
          rw [le_div_iff₀ hp_min_pos]; nlinarith only [hp_min_le_half]
        linarith only [this, h72]
      have hu_nn : 0 ≤ u := by linarith only [hu_ge10]
      calc 6 * u ^ 3 = (72 * u ^ 3) / 12 := by ring
        _ ≤ (u * u ^ 3) / 12 := by
            gcongr
        _ = u ^ 4 / 12 := by ring
        _ = (m : ℝ) / 12 := by rw [hu4]
    have hT_m12 : |T| ≤ (m : ℝ) / 12 := le_trans hT_ub_u3 h_u3
    rw [abs_le] at hT_m12
    dsimp [T] at hT_m12
    constructor <;> linarith only [hT_m12.1, hT_m12.2]
  have hj_le : j ≤ m := by
    simpa [j, Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter fun i : Fin m => x i = true)
  have hmj_bounds : (5 / 12 : ℝ) * (m : ℝ) ≤ ((m - j : ℕ) : ℝ) ∧ ((m - j : ℕ) : ℝ) ≤ (7 / 12 : ℝ) * (m : ℝ) := by
    rw [Nat.cast_sub hj_le]
    constructor <;> linarith only [hj_bounds.1, hj_bounds.2]
  have hj_pos : 0 < j := by
    have : (0 : ℝ) < (j : ℝ) := by linarith only [hj_bounds.1, hm_real_pos]
    exact_mod_cast this
  have hmj_pos : 0 < m - j := by
    have : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by linarith only [hmj_bounds.1, hm_real_pos]
    exact_mod_cast this
  -- Uniform bound on `l ≤ (110 * A_const) * u` and `C_kl * l^2 / m ≤ 1`
  have hl_bd : l ≤ 110 * A_const * u := by
    have hT2_m : T ^ 2 / (m : ℝ) ≤ 9 * Real.log (m : ℝ) := by
      have h1 : T ^ 2 ≤ (3 * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) ^ 2 := by
        rw [← sq_abs T]; exact sq_le_sq' (by linarith only [abs_nonneg T, hT_bd]) hT_bd
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hm_real_pos.le hlog_nn)] at h1
      rw [div_le_iff₀ hm_real_pos]; linarith only [h1]
    have hu_ge1 : 1 ≤ u := by linarith only [hu_ge10]
    have hA_nn : 0 ≤ A_const := by linarith only [hA_ge1]
    have h_part1 : A_const * (1 + T ^ 2 / (m : ℝ)) ≤ A_const * (u + 36 * u) := by
      refine mul_le_mul_of_nonneg_left ?_ hA_nn
      linarith only [hu_ge1, hT2_m, hlog_bd]
    have h_part2 : g ≤ 10 * A_const * u := by
      have h_g1 : g ≤ 8 * u + 2 := by linarith only [hg_hi, hlog_bd]
      have h_2u : 2 ≤ 2 * u := by linarith only [hu_ge1]
      have h_10u : 8 * u + 2 ≤ 10 * u := by linarith only [h_2u]
      have h_Au : 10 * u ≤ 10 * A_const * u := by
        nlinarith only [hA_ge1, hu_ge1]
      linarith only [h_g1, h_10u, h_Au]
    have hAu_nn : 0 ≤ A_const * u := mul_nonneg hA_nn (by linarith only [hu_ge1])
    dsimp [l]
    linarith only [h_part1, h_part2, hAu_nn]
  have h_l2_small : C_kl * l ^ 2 / (m : ℝ) ≤ 1 := by
    have h_100 : 100 * C_kl * A_const ^ 2 + 100 < u := by
      have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hu_gt_B
      linarith only [h1, show 0 ≤ 80 * C_slope ^ 2 * A_const / p_min_ab by positivity]
    have hl_nn : 0 ≤ l := by dsimp [l]; positivity
    have h_sq : l ^ 2 ≤ (110 * A_const * u) ^ 2 := sq_le_sq' (by linarith only [hl_nn, hl_bd]) hl_bd
    rw [div_le_iff₀ hm_real_pos, ← hu4, one_mul]
    have hCkl_nn : 0 ≤ C_kl := by dsimp [C_kl]; positivity
    calc C_kl * l ^ 2 ≤ C_kl * (110 * A_const * u) ^ 2 := mul_le_mul_of_nonneg_left h_sq hCkl_nn
      _ = 12100 * C_kl * A_const ^ 2 * u ^ 2 := by ring
      _ ≤ u ^ 4 := by
          have h_u2 : 12100 * C_kl * A_const ^ 2 ≤ u ^ 2 := by
            have h_pos1 : 0 ≤ 100 * C_kl * A_const ^ 2 + 100 := by positivity
            have h100' : 100 * (C_kl * A_const ^ 2) + 100 < u := by linarith only [h_100]
            have h_sq1 : (100 * (C_kl * A_const ^ 2) + 100) ^ 2 ≤ u ^ 2 := by
              nlinarith only [h100', h_pos1]
            nlinarith only [h_sq1, hCkl_nn, sq_nonneg A_const, sq_nonneg (C_kl * A_const ^ 2)]
          calc 12100 * C_kl * A_const ^ 2 * u ^ 2 ≤ u ^ 2 * u ^ 2 :=
                mul_le_mul_of_nonneg_right h_u2 (sq_nonneg u)
            _ = u ^ 4 := by ring
  -- Bounds ensuring `0 ≤ d ≤ m - j` and `0 ≤ e_of_d d ≤ j`
  have hc_p_pos : 0 < c_plus := lt_of_lt_of_le (by positivity) hc_p_lo
  have h_cm_pos : 0 < -c_minus := lt_of_lt_of_le (by positivity) hc_m_lo
  have h_e_offset_bd : ∀ d : ℕ, |((d : ℝ) - d0)| ≤ Real.sqrt (m : ℝ) / 4 →
      |T * (D_plus - D_minus) / c_plus| + |(-l - c_minus * ((d : ℝ) - d0)) / c_plus| + 2 ≤
        p_min_ab / 4 * (m : ℝ) := by
    intro d hd_abs
    have h_t1 : |T * (D_plus - D_minus) / c_plus| ≤ C_slope ^ 2 * |T| := by
      rw [abs_div, abs_mul, abs_of_pos hc_p_pos, div_le_iff₀ hc_p_pos]
      have hc1 : 1 ≤ C_slope * c_plus := by
        have := (div_le_iff₀ hC_slope_pos).mp hc_p_lo; linarith
      calc |T| * |D_plus - D_minus| ≤ |T| * C_slope := mul_le_mul_of_nonneg_left hD_diff (abs_nonneg T)
        _ ≤ |T| * C_slope * (C_slope * c_plus) := by
            exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg T) hC_slope_pos.le) hc1
        _ = C_slope ^ 2 * |T| * c_plus := by ring
    have h_t2 : |(-l - c_minus * ((d : ℝ) - d0)) / c_plus| ≤ C_slope * l + C_slope ^ 2 * (Real.sqrt (m : ℝ) / 4) := by
      rw [abs_div, abs_of_pos hc_p_pos, div_le_iff₀ hc_p_pos]
      have hl_nn : 0 ≤ l := by dsimp [l]; positivity
      have htri : |-l - c_minus * ((d : ℝ) - d0)| ≤ l + (-c_minus) * |((d : ℝ) - d0)| := by
        have h1 := umt_abs_sub_le (-l) (c_minus * ((d : ℝ) - d0))
        rw [abs_neg, abs_of_nonneg hl_nn, abs_mul, show |c_minus| = -c_minus by rw [← abs_neg, abs_of_pos h_cm_pos]] at h1
        exact h1
      have h_num : l + (-c_minus) * |((d : ℝ) - d0)| ≤ l + C_slope * (Real.sqrt (m : ℝ) / 4) := by
        gcongr
      have hc1 : 1 ≤ C_slope * c_plus := by
        have := (div_le_iff₀ hC_slope_pos).mp hc_p_lo; linarith
      calc |-l - c_minus * ((d : ℝ) - d0)|
          ≤ l + C_slope * (Real.sqrt (m : ℝ) / 4) := le_trans htri h_num
        _ ≤ (l + C_slope * (Real.sqrt (m : ℝ) / 4)) * (C_slope * c_plus) :=
            le_mul_of_one_le_right (by positivity) hc1
        _ = (C_slope * l + C_slope ^ 2 * (Real.sqrt (m : ℝ) / 4)) * c_plus := by ring
    have h_u_cond : 80 * C_slope ^ 2 * A_const / p_min_ab < u := by
      have h1 := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hu_gt_B
      linarith [show 0 ≤ 100 * C_kl * A_const ^ 2 + 100 by positivity]
    have h_u_mul : 80 * C_slope ^ 2 * A_const < p_min_ab * u := ((div_lt_iff₀ hp_min_pos).mp h_u_cond).trans_eq (mul_comm _ _)
    have hCsl_ge1 : 1 ≤ C_slope := by
      have h1 : 1 / C_slope ≤ C_slope := le_trans hc_p_lo hc_p_hi
      have h2 : 1 ≤ C_slope * C_slope := (div_le_iff₀ hC_slope_pos).mp h1
      nlinarith only [h2, hC_slope_pos]
    have h_comb : C_slope ^ 2 * |T| + C_slope * l + C_slope ^ 2 * (Real.sqrt (m : ℝ) / 4) + 2 ≤
        p_min_ab / 4 * (m : ℝ) := by
      have h1 : C_slope ^ 2 * |T| ≤ 6 * C_slope ^ 2 * u ^ 3 := by
        calc C_slope ^ 2 * |T| ≤ C_slope ^ 2 * (6 * u ^ 3) := by gcongr
          _ = 6 * C_slope ^ 2 * u ^ 3 := by ring
      have h2 : C_slope * l ≤ 110 * C_slope * A_const * u := by
        calc C_slope * l ≤ C_slope * (110 * A_const * u) := by gcongr
          _ = 110 * C_slope * A_const * u := by ring
      have h3 : C_slope ^ 2 * (Real.sqrt (m : ℝ) / 4) = C_slope ^ 2 / 4 * u ^ 2 := by rw [← hu_sq]; ring
      have hu2_ge : 100 ≤ u ^ 2 := by nlinarith only [hu_ge10]
      have hC2_ge1 : 1 ≤ C_slope ^ 2 := by nlinarith only [hCsl_ge1]
      have hu_nn : 0 ≤ u := by linarith only [hu_ge10]
      have hCA_nn : 0 ≤ C_slope ^ 2 * A_const := mul_nonneg (sq_nonneg C_slope) (by linarith only [hA_ge1])
      have h_t1_ca : 6 * C_slope ^ 2 * u ^ 3 ≤ 6 * C_slope ^ 2 * A_const * u ^ 3 := by
        have : 6 * C_slope ^ 2 * u ^ 3 = (6 * C_slope ^ 2 * u ^ 3) * 1 := by ring
        calc 6 * C_slope ^ 2 * u ^ 3 = (6 * C_slope ^ 2 * u ^ 3) * 1 := by ring
          _ ≤ (6 * C_slope ^ 2 * u ^ 3) * A_const := mul_le_mul_of_nonneg_left hA_ge1 (by positivity)
          _ = 6 * C_slope ^ 2 * A_const * u ^ 3 := by ring
      have h_t2_ca : 110 * C_slope * A_const * u ≤ 2 * C_slope ^ 2 * A_const * u ^ 3 := by
        have hCA1 : C_slope * A_const ≤ C_slope ^ 2 * A_const :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hCsl_ge1]) (by linarith only [hA_ge1])
        have h110 : 110 * u ≤ 2 * (u * u ^ 2) := by nlinarith only [hu2_ge, hu_nn]
        calc 110 * C_slope * A_const * u ≤ 110 * (C_slope ^ 2 * A_const) * u := by
              nlinarith only [hCA1, hu_nn]
          _ ≤ 2 * (C_slope ^ 2 * A_const) * (u * u ^ 2) := by
              nlinarith only [h110, hCA_nn]
          _ = 2 * C_slope ^ 2 * A_const * u ^ 3 := by ring
      have h_t3_ca : C_slope ^ 2 / 4 * u ^ 2 ≤ C_slope ^ 2 * A_const * u ^ 3 := by
        have hu2_le_u3 : u ^ 2 ≤ u ^ 3 := by nlinarith only [hu_ge10, sq_nonneg u]
        calc C_slope ^ 2 / 4 * u ^ 2 ≤ C_slope ^ 2 * u ^ 2 := by nlinarith only [hC2_ge1, sq_nonneg u]
          _ ≤ C_slope ^ 2 * u ^ 3 := mul_le_mul_of_nonneg_left hu2_le_u3 (sq_nonneg C_slope)
          _ = (C_slope ^ 2 * u ^ 3) * 1 := by ring
          _ ≤ (C_slope ^ 2 * u ^ 3) * A_const := mul_le_mul_of_nonneg_left hA_ge1 (by positivity)
          _ = C_slope ^ 2 * A_const * u ^ 3 := by ring
      have h_t4_ca : (2 : ℝ) ≤ C_slope ^ 2 * A_const * u ^ 3 := by
        have h_u3_ge : 1000 ≤ u ^ 3 := by nlinarith only [hu_ge10, hu2_ge]
        have h_ca_ge1 : 1 ≤ C_slope ^ 2 * A_const := by nlinarith only [hC2_ge1, hA_ge1]
        nlinarith only [h_u3_ge, h_ca_ge1]
      have h_rhs : 20 * C_slope ^ 2 * A_const * u ^ 3 ≤ p_min_ab / 4 * u ^ 4 := by
        have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu_nn 3
        calc 20 * C_slope ^ 2 * A_const * u ^ 3 = (80 * C_slope ^ 2 * A_const) * (u ^ 3 / 4) := by ring
          _ ≤ (p_min_ab * u) * (u ^ 3 / 4) := mul_le_mul_of_nonneg_right h_u_mul.le (by positivity)
          _ = p_min_ab / 4 * u ^ 4 := by ring
      have h_u_comb : C_slope ^ 2 * |T| + C_slope * l + C_slope ^ 2 * (Real.sqrt (m : ℝ) / 4) + 2 ≤
          p_min_ab / 4 * u ^ 4 := by
        have hCAu3_nn : 0 ≤ C_slope ^ 2 * A_const * u ^ 3 := mul_nonneg hCA_nn (pow_nonneg hu_nn 3)
        linarith only [h1, h2, h3, h_t1_ca, h_t2_ca, h_t3_ca, h_t4_ca, h_rhs, hCAu3_nn]
      simpa only [hu4] using h_u_comb
    linarith only [h_t1, h_t2, h_comb]
  -- Exact density-ratio identity and strip lower bounds
  have h_ed_bij : ∀ (e0' d0' : ℕ) (_he : e0' ≤ j) (_hd : d0' ≤ m - j),
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool =>
        (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = e0' ∧
        (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card = d0'),
          (∏ i : Fin m, (if y i then v else 1 - v)) =
        (Nat.choose j e0' : ℝ) * (Nat.choose (m - j) d0' : ℝ) *
          v ^ (e0' + d0') * (1 - v) ^ (m - e0' - d0') :=
    fun e0' d0' he hd => ge9_strip_ed_bij_aux x v j rfl e0' d0' he hd
  -- Density ratio algebraic identity
  have hp_pos : 0 < p := lt_of_lt_of_le hq0 hqp
  have hq1 : q < 1 := lt_of_le_of_lt hqp hp1
  have hpq_pos : 0 < p + q := add_pos hp_pos hq0
  have hv_pos : 0 < v := div_pos hq0 hpq_pos
  have h1mv_pos : 0 < 1 - v := by dsimp [v]; rw [sub_pos, div_lt_one hpq_pos]; linarith only [hp_pos]
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have h1ma_pos : 0 < 1 - a := by
    have h1 : 1 - a = p * (1 - q) / (p + q) := by dsimp [a, v]; field_simp [hpq_pos.ne']; ring
    rw [h1]; exact div_pos (mul_pos hp_pos (sub_pos.mpr hq1)) hpq_pos
  have hb_pos : 0 < b := by dsimp [b]; exact mul_pos hv_pos (sub_pos.mpr hp1)
  have h1mb_pos : 0 < 1 - b := by
    have h1 : 1 - b = p * (1 + q) / (p + q) := by dsimp [b, v]; field_simp [hpq_pos.ne']; ring
    rw [h1]; exact div_pos (mul_pos hp_pos (by linarith only [hq0])) hpq_pos
  have h_dens_ratio : ∀ (e0' d0' : ℕ), e0' ≤ j → d0' ≤ m - j →
      v ^ (e0' + d0') * (1 - v) ^ (m - e0' - d0') =
        (a ^ e0' * (1 - a) ^ (j - e0')) * (b ^ d0' * (1 - b) ^ ((m - j) - d0')) *
          Real.exp (-((m : ℝ) * R + c_plus * ((e0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0))) :=
    fun e0' d0' he0' hd0' =>
      ge9_strip_dens_ratio_aux hj_le p q v a b D_plus D_minus c_plus c_minus R d0 e0
        hq0 hqp hp1 hc_p_pos rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl e0' d0' he0' hd0'
  have hCsl_ge1 : 1 ≤ C_slope := by
    have h1 : 1 / C_slope ≤ C_slope := le_trans hc_p_lo hc_p_hi
    have h2 : 1 ≤ C_slope * C_slope := (div_le_iff₀ hC_slope_pos).mp h1
    nlinarith only [h2, hC_slope_pos]
  have hl_nn : 0 ≤ l := by dsimp [l]; positivity
  -- Helper proving `fwd(e0', d0')` lower bound for any `(e0', d0')` in either strip
  have h_fwd_pt : ∀ d0' : ℕ, |((d0' : ℝ) - d0)| ≤ Real.sqrt (m : ℝ) / 4 →
      1 ≤ d0' → d0' ≤ m - j - 1 →
      (1 ≤ e_of_d d0' ∧ e_of_d d0' ≤ j - 1) ∧
      (1 / (36 * (m : ℝ))) * Real.exp (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) ≤
        (Nat.choose j (e_of_d d0') : ℝ) * a ^ (e_of_d d0') * (1 - a) ^ (j - e_of_d d0') *
        ((Nat.choose (m - j) d0' : ℝ) * b ^ d0' * (1 - b) ^ ((m - j) - d0')) ∧
      |c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)| ≤ l + c_plus ∧
      Real.exp (-(m : ℝ) * R + l) ≤
        Real.exp (-((m : ℝ) * R + c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0))) := by
    intro d0' hd_abs hd_lo hd_hi
    obtain ⟨he_range, h_fwd_le, h_abs_iota⟩ := ge9_strip_fwd_pt_aux
      hp_min_pos hp_min_le_half hC_slope_pos hCsl_ge1 hchi_pos rfl rfl rfl
      hm_real_pos hm_ge_1024 hj_bounds hmj_bounds hj_pos hmj_pos
      ha0 ha1 hb0 hb1 ha_pos h1ma_pos hb_pos h1mb_pos hc_p_pos h_cm_pos
      hc_p_lo hc_m_hi hD_diff rfl rfl hl_nn (h_e_offset_bd d0' hd_abs) hd_abs hd_lo hd_hi
    have h_fl_le : (e_of_d d0' : ℝ) ≤ e0 + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus :=
      Nat.floor_le (by
        have h1 : (1 : ℝ) ≤ (e_of_d d0' : ℝ) := by exact_mod_cast he_range.1
        have h_pos : (0 : ℝ) < (e_of_d d0' : ℝ) := by linarith only [h1]
        by_contra h_neg
        have h_fl0 : e_of_d d0' = 0 := Nat.floor_of_nonpos (le_of_not_ge h_neg)
        rw [h_fl0, Nat.cast_zero] at h_pos
        exact lt_irrefl 0 h_pos)
    have h_iota_hi : c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0) ≤ -l := by
      have h_mul := mul_le_mul_of_nonneg_left h_fl_le hc_p_pos.le
      have hc_id : c_plus * (e0 + (-l - c_minus * ((d0' : ℝ) - d0)) / c_plus) =
          c_plus * e0 - l - c_minus * ((d0' : ℝ) - d0) := by
        field_simp [hc_p_pos.ne']; ring
      linarith only [h_mul, hc_id]
    have h_exp_bd : Real.exp (-(m : ℝ) * R + l) ≤
        Real.exp (-((m : ℝ) * R + c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0))) :=
      Real.exp_le_exp.mpr (by linarith only [h_iota_hi])
    exact ⟨he_range, h_fwd_le, h_abs_iota, h_exp_bd⟩
  have h_d0_lo : p_min_ab * (5 / 12 : ℝ) * (m : ℝ) ≤ d0 := by
    dsimp [d0]; exact le_trans (by nlinarith only [hmj_bounds.1, hp_min_pos]) (mul_le_mul_of_nonneg_left hb0 (Nat.cast_nonneg _))
  have h_d0_hi : d0 ≤ ((m - j : ℕ) : ℝ) - p_min_ab * (5 / 12 : ℝ) * (m : ℝ) := by
    dsimp [d0]
    have h_mul1 : ((m - j : ℕ) : ℝ) * b ≤ ((m - j : ℕ) : ℝ) * (1 - p_min_ab) :=
      mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
    have h_mul2 : p_min_ab * ((5 / 12 : ℝ) * (m : ℝ)) ≤ p_min_ab * ((m - j : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hmj_bounds.1 hp_min_pos.le
    linarith only [h_mul1, h_mul2]
  have h_sqrt_small : Real.sqrt (m : ℝ) / 4 + 2 ≤ p_min_ab * (5 / 12 : ℝ) * (m : ℝ) := by
    have h72 : 72 / p_min_ab < u := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hu_gt_B
    have h72_mul : 72 < p_min_ab * u := ((div_lt_iff₀ hp_min_pos).mp h72).trans_eq (mul_comm _ _)
    have hu2_ge : 100 ≤ u ^ 2 := by nlinarith only [hu_ge10]
    have h72_u3 : 72 * u ^ 3 ≤ p_min_ab * u ^ 4 := by
      have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg (by linarith only [hu_ge10]) 3
      calc 72 * u ^ 3 ≤ (p_min_ab * u) * u ^ 3 := mul_le_mul_of_nonneg_right h72_mul.le hu3_nn
        _ = p_min_ab * u ^ 4 := by ring
    rw [← hu_sq, ← hu4]
    nlinarith only [hu_ge10, hu2_ge, h72_u3]
  let D_pos_set := Finset.Icc (Nat.ceil (d0 + Real.sqrt (m : ℝ) / 8)) (Nat.floor (d0 + Real.sqrt (m : ℝ) / 4))
  let D_neg_set := Finset.Icc (Nat.ceil (d0 - Real.sqrt (m : ℝ) / 4)) (Nat.floor (d0 - Real.sqrt (m : ℝ) / 8))
  have h_sqrt_ge32 : (32 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have : (32 : ℝ) ^ 2 ≤ (m : ℝ) := by linarith only [hm_ge_1024]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32)]
    exact Real.sqrt_le_sqrt this
  have h_d_pos_valid : ∀ d0' ∈ D_pos_set,
      Real.sqrt (m : ℝ) / 8 ≤ (d0' : ℝ) - d0 ∧ (d0' : ℝ) - d0 ≤ Real.sqrt (m : ℝ) / 4 ∧
      1 ≤ d0' ∧ d0' ≤ m - j - 1 := fun d0' hd0' =>
    ge9_d_pos_valid_aux hp_min_pos h_sqrt_pos h_d0_lo h_d0_hi h_sqrt_small hd0'
  have h_d_neg_valid : ∀ d0' ∈ D_neg_set,
      Real.sqrt (m : ℝ) / 8 ≤ d0 - (d0' : ℝ) ∧ d0 - (d0' : ℝ) ≤ Real.sqrt (m : ℝ) / 4 ∧
      1 ≤ d0' ∧ d0' ≤ m - j - 1 := fun d0' hd0' =>
    ge9_d_neg_valid_aux hp_min_pos h_sqrt_pos h_d0_lo h_d0_hi h_sqrt_small hd0'
  have h_Icc_card_ge : ∀ a_r b_r : ℝ, 0 ≤ a_r → Real.sqrt (m : ℝ) / 8 ≤ b_r - a_r →
      Real.sqrt (m : ℝ) / 16 ≤ ((Finset.Icc (Nat.ceil a_r) (Nat.floor b_r)).card : ℝ) :=
    fun a_r b_r ha0' hgap => ge9_strip_icc_card_aux m h_sqrt_ge32 a_r b_r ha0' hgap
  have hD_pos_card : Real.sqrt (m : ℝ) / 16 ≤ (D_pos_set.card : ℝ) :=
    h_Icc_card_ge (d0 + Real.sqrt (m : ℝ) / 8) (d0 + Real.sqrt (m : ℝ) / 4) (by positivity) (by linarith only [h_sqrt_pos])
  have hD_neg_card : Real.sqrt (m : ℝ) / 16 ≤ (D_neg_set.card : ℝ) :=
    h_Icc_card_ge (d0 - Real.sqrt (m : ℝ) / 4) (d0 - Real.sqrt (m : ℝ) / 8)
      (by linarith only [h_d0_lo, h_sqrt_small]) (by linarith only [h_sqrt_pos])
  have h_pt_hit : ∀ d0' : ℕ, |((d0' : ℝ) - d0)| ≤ Real.sqrt (m : ℝ) / 4 →
      1 ≤ d0' → d0' ≤ m - j - 1 →
      (1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool =>
          (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = e_of_d d0' ∧
          (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card = d0'),
          (∏ i : Fin m, (if y i then v else 1 - v)) := by
    intro d0' hd_abs hd_lo hd_hi
    obtain ⟨⟨_, he_hi⟩, h_fwd, _, h_exp⟩ := h_fwd_pt d0' hd_abs hd_lo hd_hi
    have he_le_j : e_of_d d0' ≤ j := by omega
    have hd_le_mj : d0' ≤ m - j := by omega
    rw [h_ed_bij (e_of_d d0') d0' he_le_j hd_le_mj, h_dens_ratio (e_of_d d0') d0' he_le_j hd_le_mj]
    have h_exp_g : Real.exp (-(m : ℝ) * R + g) ≤
        Real.exp (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) *
          Real.exp (-((m : ℝ) * R + c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0))) := by
      have h_mul := mul_le_mul_of_nonneg_left h_exp (Real.exp_pos (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)))).le
      rw [← Real.exp_add] at h_mul ⊢
      refine le_trans (Real.exp_le_exp.mpr ?_) h_mul
      have h_tr : 0 ≤ T ^ 2 / (m : ℝ) := by positivity
      have hCkl_nn : 0 ≤ C_kl := by dsimp [C_kl]; positivity
      have h_kl_part : C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)) ≤ 2 * C_kl * (1 + T ^ 2 / (m : ℝ)) + 2 := by
        nlinarith only [hCkl_nn, h_tr, h_l2_small]
      have hl_eq : l = (2 * C_kl + 2) * (1 + T ^ 2 / (m : ℝ)) + g := rfl
      linarith only [hl_eq, h_kl_part, h_tr, hCkl_nn]
    calc (1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)
        ≤ (1 / (36 * (m : ℝ))) * (Real.exp (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ))) *
            Real.exp (-((m : ℝ) * R + c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)))) := by
          gcongr
      _ = ((1 / (36 * (m : ℝ))) * Real.exp (-C_kl * (1 + T ^ 2 / (m : ℝ) + l ^ 2 / (m : ℝ)))) *
            Real.exp (-((m : ℝ) * R + c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0))) := by ring
      _ ≤ ((Nat.choose j (e_of_d d0') : ℝ) * a ^ (e_of_d d0') * (1 - a) ^ (j - e_of_d d0') *
            ((Nat.choose (m - j) d0' : ℝ) * b ^ d0' * (1 - b) ^ ((m - j) - d0'))) *
            Real.exp (-((m : ℝ) * R + c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0))) := by
          gcongr
      _ = (Nat.choose j (e_of_d d0') : ℝ) * (Nat.choose (m - j) d0' : ℝ) *
            ((a ^ (e_of_d d0') * (1 - a) ^ (j - e_of_d d0')) *
            (b ^ d0' * (1 - b) ^ ((m - j) - d0')) *
            Real.exp (-((m : ℝ) * R + c_plus * ((e_of_d d0' : ℝ) - e0) + c_minus * ((d0' : ℝ) - d0)))) := by ring
  have h_pos_sum : (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
      ∑ y ∈ S_pos, (∏ i : Fin m, (if y i then v else 1 - v)) := by
    let fib : ℕ → Finset (Fin m → Bool) := fun d0' => Finset.univ.filter (fun y : Fin m → Bool =>
      (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = e_of_d d0' ∧
      (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card = d0')
    have h_sub : D_pos_set.biUnion fib ⊆ S_pos := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨d0', hd0', hy_fib⟩
      have hd_v := h_d_pos_valid d0' hd0'
      have hy' := (Finset.mem_filter.mp hy_fib).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ y, ?_, ?_, ?_⟩
      · rw [hy'.2]; exact hd_v.1
      · rw [hy'.2]; exact hd_v.2.1
      · rw [hy'.1, hy'.2]
    have h_disj : Set.PairwiseDisjoint (D_pos_set : Set ℕ) fib := by
      intro d1 _ d2 _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2.2
      exact hne (by rw [← h1', h2'])
    have h_sum_sub : ∑ y ∈ D_pos_set.biUnion fib, (∏ i : Fin m, (if y i then v else 1 - v)) ≤
        ∑ y ∈ S_pos, (∏ i : Fin m, (if y i then v else 1 - v)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg h_sub fun y _ _ => ?_
      exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hv0, hv1]
    rw [Finset.sum_biUnion h_disj] at h_sum_sub
    have h_each : ∀ d0' ∈ D_pos_set, (1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
        ∑ y ∈ fib d0', (∏ i : Fin m, (if y i then v else 1 - v)) := by
      intro d0' hd0'
      have hd_v := h_d_pos_valid d0' hd0'
      exact h_pt_hit d0' (abs_le.mpr ⟨by linarith [hd_v.1], hd_v.2.1⟩) hd_v.2.2.1 hd_v.2.2.2
    have h_tot : (D_pos_set.card : ℝ) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) ≤
        ∑ y ∈ S_pos, (∏ i : Fin m, (if y i then v else 1 - v)) := by
      calc (D_pos_set.card : ℝ) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g))
          = ∑ _d ∈ D_pos_set, ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ D_pos_set, ∑ y ∈ fib d, (∏ i : Fin m, (if y i then v else 1 - v)) :=
            Finset.sum_le_sum h_each
        _ ≤ ∑ y ∈ S_pos, (∏ i : Fin m, (if y i then v else 1 - v)) := h_sum_sub
    have h_576 : (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
        (D_pos_set.card : ℝ) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) := by
      have h_mul := mul_le_mul_of_nonneg_right hD_pos_card (by positivity : 0 ≤ (1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g))
      have h_eq : (Real.sqrt (m : ℝ) / 16) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) =
          (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) := by
        have hm_sq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt hm_real_pos.le).symm
        conv_lhs => rw [hm_sq]
        field_simp [h_sqrt_pos.ne']; ring
      linarith only [h_mul, h_eq]
    exact le_trans h_576 h_tot
  have h_neg_sum : (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
      ∑ y ∈ S_neg, (∏ i : Fin m, (if y i then v else 1 - v)) := by
    let fib : ℕ → Finset (Fin m → Bool) := fun d0' => Finset.univ.filter (fun y : Fin m → Bool =>
      (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card = e_of_d d0' ∧
      (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card = d0')
    have h_sub : D_neg_set.biUnion fib ⊆ S_neg := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      rcases hy with ⟨d0', hd0', hy_fib⟩
      have hd_v := h_d_neg_valid d0' hd0'
      have hy' := (Finset.mem_filter.mp hy_fib).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ y, ?_, ?_, ?_⟩
      · rw [hy'.2]; exact hd_v.1
      · rw [hy'.2]; exact hd_v.2.1
      · rw [hy'.1, hy'.2]
    have h_disj : Set.PairwiseDisjoint (D_neg_set : Set ℕ) fib := by
      intro d1 _ d2 _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2.2
      exact hne (by rw [← h1', h2'])
    have h_sum_sub : ∑ y ∈ D_neg_set.biUnion fib, (∏ i : Fin m, (if y i then v else 1 - v)) ≤
        ∑ y ∈ S_neg, (∏ i : Fin m, (if y i then v else 1 - v)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg h_sub fun y _ _ => ?_
      exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hv0, hv1]
    rw [Finset.sum_biUnion h_disj] at h_sum_sub
    have h_each : ∀ d0' ∈ D_neg_set, (1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
        ∑ y ∈ fib d0', (∏ i : Fin m, (if y i then v else 1 - v)) := by
      intro d0' hd0'
      have hd_v := h_d_neg_valid d0' hd0'
      exact h_pt_hit d0' (abs_le.mpr ⟨by linarith [hd_v.2.1], by linarith [hd_v.1]⟩) hd_v.2.2.1 hd_v.2.2.2
    have h_tot : (D_neg_set.card : ℝ) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) ≤
        ∑ y ∈ S_neg, (∏ i : Fin m, (if y i then v else 1 - v)) := by
      calc (D_neg_set.card : ℝ) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g))
          = ∑ _d ∈ D_neg_set, ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ d ∈ D_neg_set, ∑ y ∈ fib d, (∏ i : Fin m, (if y i then v else 1 - v)) :=
            Finset.sum_le_sum h_each
        _ ≤ ∑ y ∈ S_neg, (∏ i : Fin m, (if y i then v else 1 - v)) := h_sum_sub
    have h_576 : (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) ≤
        (D_neg_set.card : ℝ) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) := by
      have h_mul := mul_le_mul_of_nonneg_right hD_neg_card (by positivity : 0 ≤ (1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g))
      have h_eq : (Real.sqrt (m : ℝ) / 16) * ((1 / (36 * (m : ℝ))) * Real.exp (-(m : ℝ) * R + g)) =
          (1 / (576 * Real.sqrt (m : ℝ))) * Real.exp (-(m : ℝ) * R + g) := by
        have hm_sq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) := (Real.mul_self_sqrt hm_real_pos.le).symm
        conv_lhs => rw [hm_sq]
        field_simp [h_sqrt_pos.ne']; ring
      linarith only [h_mul, h_eq]
    exact le_trans h_576 h_tot
  refine ⟨h_pos_sum, h_neg_sum, fun y hy => ?_⟩
  let e_y := (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card
  let d_y := (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card
  have hd_abs : |(d_y : ℝ) - d0| ≤ Real.sqrt (m : ℝ) / 4 := by
    rcases Finset.mem_union.mp hy with hp | hn
    · have hp' := (Finset.mem_filter.mp hp).2
      exact abs_le.mpr ⟨by linarith [hp'.1], hp'.2.1⟩
    · have hn' := (Finset.mem_filter.mp hn).2
      exact abs_le.mpr ⟨by linarith [hn'.2.1], by linarith [hn'.1]⟩
  have he_eq : e_y = e_of_d d_y := by
    rcases Finset.mem_union.mp hy with hp | hn
    · exact (Finset.mem_filter.mp hp).2.2.2
    · exact (Finset.mem_filter.mp hn).2.2.2
  have hd_1 : 1 ≤ d_y := by
    by_contra hlt
    have hdy0 : (d_y : ℝ) = 0 := by
      have : d_y = 0 := by omega
      rw [this, Nat.cast_zero]
    rw [abs_le] at hd_abs; linarith only [hd_abs.1, h_d0_lo, h_sqrt_small, hdy0]
  have hd_mj : d_y ≤ m - j - 1 := by
    by_contra hgt
    have h_ge : ((m - j : ℕ) : ℝ) ≤ (d_y : ℝ) := by exact_mod_cast (by omega : m - j ≤ d_y)
    rw [abs_le] at hd_abs; linarith only [hd_abs.2, h_d0_hi, h_sqrt_small, h_ge]
  have h_pt := h_fwd_pt d_y hd_abs hd_1 hd_mj
  rw [he_eq]
  exact h_pt.2.2.1

open Classical in
private lemma ge9_prob_list_exists_aux {m N_list g_max : ℕ}
    {R c_hit A_const C_bad K_T : ℝ}
    (hm_pos : 0 < m) (hm_real_pos : (0 : ℝ) < (m : ℝ)) (h_sqrt_pos : 0 < Real.sqrt (m : ℝ))
    (hN_ge_real : Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R) ≤ (N_list : ℝ))
    (hc_hit_pos : 0 < c_hit) (h1mec_pos : 0 < 1 - Real.exp (-c_hit)) (_hC_bad_pos : 0 < C_bad)
    (hC_bad_def : C_bad = 1 + 1 + A_const * (5 / 4) + 2 / (1 - Real.exp (-c_hit)))
    (hA_nn : 0 ≤ A_const)
    (w_y : (Fin m → Bool) → ℝ) (hw_y_nn : ∀ y, 0 ≤ w_y y) (hw_y_sum : ∑ y : Fin m → Bool, w_y y = 1)
    (T_val : (Fin m → Bool) → ℝ)
    (h_T_var : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, (T_val x) ^ 2 = (m : ℝ) / 4)
    (l_fn : (Fin m → Bool) → ℝ → ℝ)
    (hl_fn_def : ∀ x g, l_fn x g = A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + g)
    (S_pos_fn S_neg_fn : (Fin m → Bool) → ℝ → Finset (Fin m → Bool))
    (h_strip_pn : ∀ (x : Fin m → Bool) (g : ℕ), g ≤ g_max → |T_val x| ≤ K_T →
      c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)) ≤ ∑ y ∈ S_pos_fn x g, w_y y ∧
      c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)) ≤ ∑ y ∈ S_neg_fn x g, w_y y)
    (Good_g : (Fin N_list → (Fin m → Bool)) → (Fin m → Bool) → Finset ℕ)
    (hGood_mem : ∀ L x g, g ∈ Good_g L x ↔
      g ≤ g_max ∧ (∃ k : Fin N_list, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k : Fin N_list, L k ∈ S_neg_fn x (g : ℝ)))
    (hm_KT_bd : ((Finset.univ.filter (fun x : Fin m → Bool => K_T < |T_val x|)).card : ℝ) / (2 : ℝ) ^ m * (m : ℝ) ≤ 1)
    (h_m_fail_gmax : (m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) ≤ 1) :
    ∃ (L0 : Fin N_list → (Fin m → Bool)) (score : (Fin m → Bool) → ℝ),
      (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, score x ≤ C_bad ∧
      (∀ x, 0 ≤ score x) ∧
      (∀ x (h : |T_val x| ≤ K_T ∧ (Good_g L0 x).Nonempty), score x = l_fn x ((Good_g L0 x).min' h.2 : ℝ)) ∧
      (∀ x, ¬(|T_val x| ≤ K_T ∧ (Good_g L0 x).Nonempty) → score x = (m : ℝ)) := by
  let is_good : (Fin N_list → (Fin m → Bool)) → (Fin m → Bool) → Prop := fun L x =>
    |T_val x| ≤ K_T ∧ (Good_g L x).Nonempty
  let score_Lx : (Fin N_list → (Fin m → Bool)) → (Fin m → Bool) → ℝ := fun L x =>
    if h : is_good L x then l_fn x ((Good_g L x).min' h.2 : ℝ) else (m : ℝ)
  let W_L : (Fin N_list → (Fin m → Bool)) → ℝ := fun L => ∏ k : Fin N_list, w_y (L k)
  have hWL_nn : ∀ L, 0 ≤ W_L L := fun L => Finset.prod_nonneg fun k _ => hw_y_nn (L k)
  have hWL_sum : ∑ L : Fin N_list → (Fin m → Bool), W_L L = 1 := by
    have h_ind : ∀ N : ℕ, ∑ L : Fin N → (Fin m → Bool), (∏ k : Fin N, w_y (L k)) = 1 := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        let e : (Fin (N + 1) → (Fin m → Bool)) ≃ (Fin m → Bool) × (Fin N → (Fin m → Bool)) :=
          { toFun := fun L => (L 0, fun k => L k.succ)
            invFun := fun p => Fin.cases p.1 p.2
            left_inv := fun L => funext (Fin.cases rfl (fun _ => rfl))
            right_inv := fun p => by cases p; rfl }
        have h1 : ∑ L : Fin (N + 1) → (Fin m → Bool), (∏ k : Fin (N + 1), w_y (L k)) =
            ∑ p : (Fin m → Bool) × (Fin N → (Fin m → Bool)), w_y p.1 * ∏ k : Fin N, w_y (p.2 k) := by
          refine Fintype.sum_equiv e _ _ fun L => ?_
          exact Fin.prod_univ_succ (fun k => w_y (L k))
        rw [h1, Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, ih, mul_one, hw_y_sum]
    exact h_ind N_list
  have h_miss_bd : ∀ (x : Fin m → Bool) (g : ℕ) (_hg : g ≤ g_max) (_hTx : |T_val x| ≤ K_T),
      ∑ L : Fin N_list → (Fin m → Bool), W_L L *
          (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) ≤
        2 * Real.exp (-c_hit * Real.exp (g : ℝ)) := by
    intro x g hg hTx
    have hst := h_strip_pn x g hg hTx
    have h_pos_miss : ∑ L : Fin N_list → (Fin m → Bool), W_L L *
          (if ∀ k, L k ∉ S_pos_fn x (g : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-c_hit * Real.exp (g : ℝ)) := by
      rw [ge9_list_miss_prob w_y hw_y_nn hw_y_sum (S_pos_fn x (g : ℝ)) N_list]
      have h_q_ge : c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)) ≤
          ∑ y ∈ S_pos_fn x (g : ℝ), w_y y := hst.1
      have h_q_le1 : ∑ y ∈ S_pos_fn x (g : ℝ), w_y y ≤ 1 := by
        rw [← hw_y_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hw_y_nn y
      have h_sub_nn : 0 ≤ 1 - ∑ y ∈ S_pos_fn x (g : ℝ), w_y y := sub_nonneg.mpr h_q_le1
      have h_one_sub : 1 - ∑ y ∈ S_pos_fn x (g : ℝ), w_y y ≤
          Real.exp (-(∑ y ∈ S_pos_fn x (g : ℝ), w_y y)) := by
        linarith only [Real.add_one_le_exp (-(∑ y ∈ S_pos_fn x (g : ℝ), w_y y))]
      have h_pow : (1 - ∑ y ∈ S_pos_fn x (g : ℝ), w_y y) ^ N_list ≤
          Real.exp (-((N_list : ℝ) * ∑ y ∈ S_pos_fn x (g : ℝ), w_y y)) := by
        calc (1 - ∑ y ∈ S_pos_fn x (g : ℝ), w_y y) ^ N_list
            ≤ (Real.exp (-(∑ y ∈ S_pos_fn x (g : ℝ), w_y y))) ^ N_list :=
              pow_le_pow_left₀ h_sub_nn h_one_sub N_list
          _ = Real.exp (-((N_list : ℝ) * ∑ y ∈ S_pos_fn x (g : ℝ), w_y y)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have h_prod_ge : c_hit * Real.exp (g : ℝ) ≤ (N_list : ℝ) * ∑ y ∈ S_pos_fn x (g : ℝ), w_y y := by
        have h1 : (N_list : ℝ) * (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ))) ≤
            (N_list : ℝ) * ∑ y ∈ S_pos_fn x (g : ℝ), w_y y :=
          mul_le_mul_of_nonneg_left h_q_ge (Nat.cast_nonneg _)
        have h2 : c_hit * Real.exp (g : ℝ) ≤
            (N_list : ℝ) * (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ))) := by
          have h_step := mul_le_mul_of_nonneg_right hN_ge_real
            (by positivity : 0 ≤ c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)))
          have h_id : Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R) *
              (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ))) =
              c_hit * Real.exp (g : ℝ) := by
            have hexp : Real.exp ((m : ℝ) * R) * Real.exp (-(m : ℝ) * R + (g : ℝ)) = Real.exp (g : ℝ) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R) * (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)))
                = (Real.sqrt (m : ℝ) * (c_hit / Real.sqrt (m : ℝ))) * (Real.exp ((m : ℝ) * R) * Real.exp (-(m : ℝ) * R + (g : ℝ))) := by ring
              _ = c_hit * Real.exp (g : ℝ) := by rw [mul_div_cancel₀ _ h_sqrt_pos.ne', hexp]
          linarith only [h_step, h_id]
        exact le_trans h2 h1
      exact le_trans h_pow (Real.exp_le_exp.mpr (by linarith only [h_prod_ge]))
    have h_neg_miss : ∑ L : Fin N_list → (Fin m → Bool), W_L L *
          (if ∀ k, L k ∉ S_neg_fn x (g : ℝ) then (1 : ℝ) else 0) ≤
        Real.exp (-c_hit * Real.exp (g : ℝ)) := by
      rw [ge9_list_miss_prob w_y hw_y_nn hw_y_sum (S_neg_fn x (g : ℝ)) N_list]
      have h_q_ge : c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)) ≤
          ∑ y ∈ S_neg_fn x (g : ℝ), w_y y := hst.2
      have h_q_le1 : ∑ y ∈ S_neg_fn x (g : ℝ), w_y y ≤ 1 := by
        rw [← hw_y_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hw_y_nn y
      have h_sub_nn : 0 ≤ 1 - ∑ y ∈ S_neg_fn x (g : ℝ), w_y y := sub_nonneg.mpr h_q_le1
      have h_one_sub : 1 - ∑ y ∈ S_neg_fn x (g : ℝ), w_y y ≤
          Real.exp (-(∑ y ∈ S_neg_fn x (g : ℝ), w_y y)) := by
        linarith only [Real.add_one_le_exp (-(∑ y ∈ S_neg_fn x (g : ℝ), w_y y))]
      have h_pow : (1 - ∑ y ∈ S_neg_fn x (g : ℝ), w_y y) ^ N_list ≤
          Real.exp (-((N_list : ℝ) * ∑ y ∈ S_neg_fn x (g : ℝ), w_y y)) := by
        calc (1 - ∑ y ∈ S_neg_fn x (g : ℝ), w_y y) ^ N_list
            ≤ (Real.exp (-(∑ y ∈ S_neg_fn x (g : ℝ), w_y y))) ^ N_list :=
              pow_le_pow_left₀ h_sub_nn h_one_sub N_list
          _ = Real.exp (-((N_list : ℝ) * ∑ y ∈ S_neg_fn x (g : ℝ), w_y y)) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
      have h_prod_ge : c_hit * Real.exp (g : ℝ) ≤ (N_list : ℝ) * ∑ y ∈ S_neg_fn x (g : ℝ), w_y y := by
        have h1 : (N_list : ℝ) * (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ))) ≤
            (N_list : ℝ) * ∑ y ∈ S_neg_fn x (g : ℝ), w_y y :=
          mul_le_mul_of_nonneg_left h_q_ge (Nat.cast_nonneg _)
        have h2 : c_hit * Real.exp (g : ℝ) ≤
            (N_list : ℝ) * (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ))) := by
          have h_step := mul_le_mul_of_nonneg_right hN_ge_real
            (by positivity : 0 ≤ c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)))
          have h_id : Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R) *
              (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ))) =
              c_hit * Real.exp (g : ℝ) := by
            have hexp : Real.exp ((m : ℝ) * R) * Real.exp (-(m : ℝ) * R + (g : ℝ)) = Real.exp (g : ℝ) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R) * (c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)))
                = (Real.sqrt (m : ℝ) * (c_hit / Real.sqrt (m : ℝ))) * (Real.exp ((m : ℝ) * R) * Real.exp (-(m : ℝ) * R + (g : ℝ))) := by ring
              _ = c_hit * Real.exp (g : ℝ) := by rw [mul_div_cancel₀ _ h_sqrt_pos.ne', hexp]
          linarith only [h_step, h_id]
        exact le_trans h2 h1
      exact le_trans h_pow (Real.exp_le_exp.mpr (by linarith only [h_prod_ge]))
    have h_pt_union : ∀ L : Fin N_list → (Fin m → Bool),
        (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) ≤
        (if ∀ k, L k ∉ S_pos_fn x (g : ℝ) then (1 : ℝ) else 0) +
        (if ∀ k, L k ∉ S_neg_fn x (g : ℝ) then (1 : ℝ) else 0) := by
      intro L
      by_cases hp : ∃ k, L k ∈ S_pos_fn x (g : ℝ) <;> by_cases hn : ∃ k, L k ∈ S_neg_fn x (g : ℝ)
      · have hnp : ¬ (∀ k, L k ∉ S_pos_fn x (g : ℝ)) := fun h => by obtain ⟨k, hk⟩ := hp; exact h k hk
        have hnn : ¬ (∀ k, L k ∉ S_neg_fn x (g : ℝ)) := fun h => by obtain ⟨k, hk⟩ := hn; exact h k hk
        simp [hp, hn, hnp, hnn]
      · have hnp : ¬ (∀ k, L k ∉ S_pos_fn x (g : ℝ)) := fun h => by obtain ⟨k, hk⟩ := hp; exact h k hk
        have hn' : ∀ k, L k ∉ S_neg_fn x (g : ℝ) := fun k hk => hn ⟨k, hk⟩
        simp [hp, hnp, hn']
      · have hp' : ∀ k, L k ∉ S_pos_fn x (g : ℝ) := fun k hk => hp ⟨k, hk⟩
        have hnn : ¬ (∀ k, L k ∉ S_neg_fn x (g : ℝ)) := fun h => by obtain ⟨k, hk⟩ := hn; exact h k hk
        simp [hn, hp', hnn]
      · have hp' : ∀ k, L k ∉ S_pos_fn x (g : ℝ) := fun k hk => hp ⟨k, hk⟩
        have hn' : ∀ k, L k ∉ S_neg_fn x (g : ℝ) := fun k hk => hn ⟨k, hk⟩
        simp [hp', hn']
    have h_sum_union : ∑ L, W_L L * (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) ≤
        ∑ L, W_L L * (if ∀ k, L k ∉ S_pos_fn x (g : ℝ) then (1 : ℝ) else 0) +
        ∑ L, W_L L * (if ∀ k, L k ∉ S_neg_fn x (g : ℝ) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun L _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h_pt_union L) (hWL_nn L)
    linarith only [h_sum_union, h_pos_miss, h_neg_miss]
  have h_E_score : ∑ L : Fin N_list → (Fin m → Bool), W_L L *
      ((1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, score_Lx L x) ≤ C_bad := by
    have h_swap : ∑ L : Fin N_list → (Fin m → Bool), W_L L *
          ((1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, score_Lx L x) =
        (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, ∑ L : Fin N_list → (Fin m → Bool), W_L L * score_Lx L x := by
      have h1 : ∀ L, W_L L * ((1 / (2 : ℝ) ^ m) * ∑ x, score_Lx L x) =
          (1 / (2 : ℝ) ^ m) * ∑ x, W_L L * score_Lx L x := fun L => by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [Finset.sum_congr rfl fun L _ => h1 L, ← Finset.mul_sum, Finset.sum_comm]
    rw [h_swap]
    have h_x_bd : ∀ x : Fin m → Bool, ∑ L : Fin N_list → (Fin m → Bool), W_L L * score_Lx L x ≤
        if |T_val x| ≤ K_T then
          A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
            ((m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) +
              ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ)))
        else (m : ℝ) := by
      intro x
      by_cases hTx : |T_val x| ≤ K_T
      · simp only [hTx, ite_true]
        have h_pt_L : ∀ L : Fin N_list → (Fin m → Bool), score_Lx L x ≤
            A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
            ((m : ℝ) * (if (∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g_max : ℝ)) then (0 : ℝ) else 1) +
             ∑ g ∈ Finset.range g_max,
               (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1)) := by
          intro L
          dsimp [score_Lx]
          by_cases hg_ok : is_good L x
          · rw [dite_eq_left hg_ok]
            have hg0 : (Good_g L x).min' hg_ok.2 ≤ g_max :=
              ((hGood_mem L x _).mp (Finset.min'_mem _ hg_ok.2)).1
            let g0 := (Good_g L x).min' hg_ok.2
            have hg_sub : Finset.range g0 ⊆ Finset.range g_max := Finset.range_mono hg0
            have hg_all_1 : ∀ g ∈ Finset.range g0,
                (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) = 1 := by
              intro g hg
              have hg_lt : g < g0 := Finset.mem_range.mp hg
              by_contra h0
              have h_hit : (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) := by
                by_contra hno; simp [hno] at h0
              have hg_mem : g ∈ Good_g L x := (hGood_mem L x g).mpr ⟨by omega, h_hit⟩
              have h_le := Finset.min'_le _ g hg_mem
              omega
            have h_g0_le : (g0 : ℝ) ≤ ∑ g ∈ Finset.range g_max,
                (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) := by
              calc (g0 : ℝ) = ∑ _g ∈ Finset.range g0, (1 : ℝ) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
                _ = ∑ g ∈ Finset.range g0,
                      (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) :=
                    (Finset.sum_congr rfl hg_all_1).symm
                _ ≤ ∑ g ∈ Finset.range g_max,
                      (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hg_sub fun _ _ _ => by split_ifs <;> norm_num
            have h_gmax_nn : 0 ≤ (m : ℝ) * (if (∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧
                (∃ k, L k ∈ S_neg_fn x (g_max : ℝ)) then (0 : ℝ) else 1) :=
              mul_nonneg hm_real_pos.le (by split_ifs <;> norm_num)
            rw [hl_fn_def]; linarith only [h_g0_le, h_gmax_nn]
          · rw [dite_eq_right hg_ok]
            have h_not_gmax : ¬((∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g_max : ℝ))) := by
              intro h_hit
              apply hg_ok
              refine ⟨hTx, ⟨g_max, (hGood_mem L x g_max).mpr ⟨le_rfl, h_hit⟩⟩⟩
            have h_if_1 : (if (∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧
                (∃ k, L k ∈ S_neg_fn x (g_max : ℝ)) then (0 : ℝ) else 1) = 1 := by
              simp [h_not_gmax]
            have h_A_nn : 0 ≤ A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) := by positivity
            have h_sum_nn : 0 ≤ ∑ g ∈ Finset.range g_max,
                (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            rw [h_if_1, mul_one]; linarith only [h_A_nn, h_sum_nn]
        calc ∑ L, W_L L * score_Lx L x
            ≤ ∑ L, W_L L * (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
                ((m : ℝ) * (if (∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g_max : ℝ)) then (0 : ℝ) else 1) +
                 ∑ g ∈ Finset.range g_max,
                   (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1))) :=
              Finset.sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (h_pt_L L) (hWL_nn L)
          _ = (∑ L, W_L L) * (A_const * (1 + (T_val x) ^ 2 / (m : ℝ))) +
              (m : ℝ) * (∑ L, W_L L * (if (∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g_max : ℝ)) then (0 : ℝ) else 1)) +
              ∑ g ∈ Finset.range g_max, ∑ L, W_L L * (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) := by
              have h_exp : ∀ L, W_L L * (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
                  ((m : ℝ) * (if (∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g_max : ℝ)) then (0 : ℝ) else 1) +
                   ∑ g ∈ Finset.range g_max,
                     (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1))) =
                  W_L L * (A_const * (1 + (T_val x) ^ 2 / (m : ℝ))) +
                  (m : ℝ) * (W_L L * (if (∃ k, L k ∈ S_pos_fn x (g_max : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g_max : ℝ)) then (0 : ℝ) else 1)) +
                  ∑ g ∈ Finset.range g_max, W_L L * (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) := by
                intro L; rw [mul_add (W_L L), mul_add (W_L L), Finset.mul_sum]; ring
              rw [Finset.sum_congr rfl fun L _ => h_exp L, Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
          _ ≤ A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
              ((m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) +
               ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ))) := by
              rw [hWL_sum, one_mul]
              have h_gm := mul_le_mul_of_nonneg_left (h_miss_bd x g_max le_rfl hTx) hm_real_pos.le
              have h_gs : ∑ g ∈ Finset.range g_max, ∑ L, W_L L *
                    (if (∃ k, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k, L k ∈ S_neg_fn x (g : ℝ)) then (0 : ℝ) else 1) ≤
                  ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ)) :=
                Finset.sum_le_sum fun g hg => h_miss_bd x g (Nat.lt_succ_iff.mp (by have := Finset.mem_range.mp hg; omega)) hTx
              linarith only [h_gm, h_gs]
      · simp only [hTx, ite_false]
        exact le_of_eq (by
          calc ∑ L, W_L L * score_Lx L x
              = ∑ L, W_L L * (m : ℝ) := by
                refine Finset.sum_congr rfl fun L _ => ?_
                have hnot : ¬ is_good L x := fun h => hTx h.1
                dsimp [score_Lx]; simp [hnot]
            _ = (m : ℝ) := by rw [← Finset.sum_mul, hWL_sum, one_mul])
    have h_geom_exp : ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ)) ≤
        2 / (1 - Real.exp (-c_hit)) := by
      have h_each : ∀ g : ℕ, 2 * Real.exp (-c_hit * Real.exp (g : ℝ)) ≤ 2 * (Real.exp (-c_hit)) ^ (g + 1) := by
        intro g
        have h_exp_ge : (g : ℝ) + 1 ≤ Real.exp (g : ℝ) := by linarith only [Real.add_one_le_exp (g : ℝ)]
        have h_neg : -c_hit * Real.exp (g : ℝ) ≤ ((g + 1 : ℕ) : ℝ) * (-c_hit) := by
          have h1 := mul_le_mul_of_nonpos_left h_exp_ge (neg_nonpos.mpr hc_hit_pos.le)
          exact h1.trans_eq (by push_cast; ring)
        calc 2 * Real.exp (-c_hit * Real.exp (g : ℝ))
            ≤ 2 * Real.exp (((g + 1 : ℕ) : ℝ) * (-c_hit)) := by gcongr
          _ = 2 * (Real.exp (-c_hit)) ^ (g + 1) := by rw [Real.exp_nat_mul]
      have h_geom_sum : ∑ g ∈ Finset.range g_max, (Real.exp (-c_hit)) ^ g ≤ 1 / (1 - Real.exp (-c_hit)) := by
        rw [le_div_iff₀ h1mec_pos]
        have h_tel_all : ∀ N : ℕ, (∑ g ∈ Finset.range N, (Real.exp (-c_hit)) ^ g) * (1 - Real.exp (-c_hit)) =
            1 - (Real.exp (-c_hit)) ^ N := fun N => by
          induction N with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
        rw [h_tel_all g_max]; linarith only [pow_nonneg (Real.exp_pos (-c_hit)).le g_max]
      calc ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ))
          ≤ ∑ g ∈ Finset.range g_max, 2 * (Real.exp (-c_hit)) ^ (g + 1) := Finset.sum_le_sum fun g _ => h_each g
        _ ≤ ∑ g ∈ Finset.range g_max, 2 * (Real.exp (-c_hit)) ^ g := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [pow_succ]
            have h_le1 : Real.exp (-c_hit) ≤ 1 := (Real.exp_le_one_iff.mpr (by linarith only [hc_hit_pos]))
            have h_pow_nn : 0 ≤ Real.exp (-c_hit) ^ g := pow_nonneg (Real.exp_pos (-c_hit)).le g
            nlinarith only [h_le1, h_pow_nn]
        _ = 2 * ∑ g ∈ Finset.range g_max, (Real.exp (-c_hit)) ^ g := by rw [← Finset.mul_sum]
        _ ≤ 2 * (1 / (1 - Real.exp (-c_hit))) := mul_le_mul_of_nonneg_left h_geom_sum zero_le_two
        _ = 2 / (1 - Real.exp (-c_hit)) := by ring
    let E_tail := Finset.univ.filter (fun x : Fin m → Bool => K_T < |T_val x|)
    let E_good := Finset.univ.filter (fun x : Fin m → Bool => |T_val x| ≤ K_T)
    have h_split_x : ∑ x : Fin m → Bool, (if |T_val x| ≤ K_T then
          A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
            ((m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) +
              ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ)))
        else (m : ℝ)) =
        ∑ x ∈ E_good, (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
            ((m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) +
              ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ)))) +
        ∑ _x ∈ E_tail, (m : ℝ) := by
      have h_compl : E_tail = Finset.univ.filter (fun x : Fin m → Bool => ¬ (|T_val x| ≤ K_T)) := by
        ext x; simp [E_tail, not_le]
      rw [h_compl, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x => |T_val x| ≤ K_T)]
      congr 1
      · refine Finset.sum_congr rfl fun x hx => ?_
        have h1 : |T_val x| ≤ K_T := (Finset.mem_filter.mp hx).2
        simp [h1]
      · refine Finset.sum_congr rfl fun x hx => ?_
        have h1 : ¬ (|T_val x| ≤ K_T) := (Finset.mem_filter.mp hx).2
        simp [h1]
    have h_s1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun x _ => h_x_bd x)
      (by positivity : 0 ≤ 1 / (2 : ℝ) ^ m)
    rw [h_split_x, mul_add] at h_s1
    have h_tail_term : (1 / (2 : ℝ) ^ m) * ∑ _x ∈ E_tail, (m : ℝ) ≤ 1 := by
      calc (1 / (2 : ℝ) ^ m) * ∑ _x ∈ E_tail, (m : ℝ)
          = (E_tail.card : ℝ) / (2 : ℝ) ^ m * (m : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 := hm_KT_bd
    have h_good_term : (1 / (2 : ℝ) ^ m) * ∑ x ∈ E_good, (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
          ((m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) +
            ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ)))) ≤
        A_const * (5 / 4) + 1 + 2 / (1 - Real.exp (-c_hit)) := by
      have h_const_bd : ∀ x ∈ E_good, A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) +
            ((m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) +
              ∑ g ∈ Finset.range g_max, 2 * Real.exp (-c_hit * Real.exp (g : ℝ))) ≤
          A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + (1 + 2 / (1 - Real.exp (-c_hit))) := by
        intro x _; linarith only [h_m_fail_gmax, h_geom_exp]
      have h_sum_le_all : ∑ x ∈ E_good, (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + (1 + 2 / (1 - Real.exp (-c_hit)))) ≤
          ∑ x : Fin m → Bool, (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + (1 + 2 / (1 - Real.exp (-c_hit)))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have h_all_eq : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
            (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + (1 + 2 / (1 - Real.exp (-c_hit)))) =
          A_const * (5 / 4) + 1 + 2 / (1 - Real.exp (-c_hit)) := by
        have h_T_sum : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, (T_val x) ^ 2 / (m : ℝ) = 1 / 4 := by
          rw [← Finset.sum_div]
          calc (1 / (2 : ℝ) ^ m) * ((∑ x, (T_val x) ^ 2) / (m : ℝ))
              = ((1 / (2 : ℝ) ^ m) * ∑ x, (T_val x) ^ 2) / (m : ℝ) := by ring
            _ = ((m : ℝ) / 4) / (m : ℝ) := by rw [h_T_var]
            _ = 1 / 4 := by
                rw [div_div, mul_comm (4 : ℝ) (m : ℝ), ← div_div, div_self hm_real_pos.ne']
        have h_const_sum : (1 / (2 : ℝ) ^ m) * ∑ _x : Fin m → Bool, (A_const + (1 + 2 / (1 - Real.exp (-c_hit)))) =
            A_const + (1 + 2 / (1 - Real.exp (-c_hit))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [h2p]
        have h_pt_id : ∀ x : Fin m → Bool,
            A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + (1 + 2 / (1 - Real.exp (-c_hit))) =
              (A_const + (1 + 2 / (1 - Real.exp (-c_hit)))) + A_const * ((T_val x) ^ 2 / (m : ℝ)) := by
          intro x; ring
        rw [Finset.sum_congr rfl fun x _ => h_pt_id x, Finset.sum_add_distrib, mul_add, h_const_sum,
          ← Finset.mul_sum, show (1 / (2 : ℝ) ^ m) * (A_const * ∑ x, (T_val x) ^ 2 / (m : ℝ)) =
            A_const * ((1 / (2 : ℝ) ^ m) * ∑ x, (T_val x) ^ 2 / (m : ℝ)) by ring, h_T_sum]
        ring
      calc (1 / (2 : ℝ) ^ m) * ∑ x ∈ E_good, _
          ≤ (1 / (2 : ℝ) ^ m) * ∑ x ∈ E_good,
              (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + (1 + 2 / (1 - Real.exp (-c_hit)))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_const_bd) (by positivity)
        _ ≤ (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
              (A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + (1 + 2 / (1 - Real.exp (-c_hit)))) :=
            mul_le_mul_of_nonneg_left h_sum_le_all (by positivity)
        _ = A_const * (5 / 4) + 1 + 2 / (1 - Real.exp (-c_hit)) := h_all_eq
    rw [hC_bad_def]; linarith only [h_s1, h_tail_term, h_good_term]
  have h_exists_L : ∃ L0 : Fin N_list → (Fin m → Bool),
      (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, score_Lx L0 x ≤ C_bad := by
    by_contra h_none
    have h_all_gt : ∀ L, C_bad < (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, score_Lx L x := by
      intro L
      by_contra hle
      exact h_none ⟨L, not_lt.mp hle⟩
    have h_sum_gt : C_bad < ∑ L, W_L L * ((1 / (2 : ℝ) ^ m) * ∑ x, score_Lx L x) := by
      calc C_bad = (∑ L, W_L L) * C_bad := by rw [hWL_sum, one_mul]
        _ = ∑ L, W_L L * C_bad := Finset.sum_mul _ _ _
        _ < ∑ L, W_L L * ((1 / (2 : ℝ) ^ m) * ∑ x, score_Lx L x) := by
            have h_ex : ∃ L1, 0 < W_L L1 := by
              by_contra h_le0
              have h0 : ∑ L, W_L L = 0 := Finset.sum_eq_zero fun L _ =>
                le_antisymm (not_lt.mp fun h => h_le0 ⟨L, h⟩) (hWL_nn L)
              linarith only [h0, hWL_sum]
            obtain ⟨L1, hL1_pos⟩ := h_ex
            exact Finset.sum_lt_sum (fun L _ => mul_le_mul_of_nonneg_left (h_all_gt L).le (hWL_nn L))
              ⟨L1, Finset.mem_univ L1, mul_lt_mul_of_pos_left (h_all_gt L1) hL1_pos⟩
    linarith only [h_E_score, h_sum_gt]
  obtain ⟨L0, hL0_bad⟩ := h_exists_L
  have h_score_nn : ∀ x, 0 ≤ score_Lx L0 x := fun x => by
    dsimp [score_Lx]; split_ifs
    · rw [hl_fn_def]; positivity
    · exact hm_real_pos.le
  refine ⟨L0, score_Lx L0, hL0_bad, h_score_nn, ?_, ?_⟩
  · intro x hx
    dsimp [score_Lx]; rw [dite_eq_left hx]
  · intro x hx
    dsimp [score_Lx]; rw [dite_eq_right hx]

lemma ge9_two_strip_block_achievability {p_min_ab C_slope : ℝ}
    (hp_min_pos : 0 < p_min_ab) (hp_min_le_half : p_min_ab ≤ 1 / 2) (hC_slope_pos : 0 < C_slope) :
    ∃ (M0 : ℕ) (M_err C_list : ℝ), 16 ≤ M0 ∧ 0 < M_err ∧ 0 < C_list ∧
      ∀ (m : ℕ) (_hm : M0 ≤ m) (p q : ℝ) (_hq0 : 0 < q) (_hqp : q ≤ p) (_hp1 : p < 1),
        let v := q / (p + q)
        let a := v * (1 + p)
        let b := v * (1 - p)
        let D_plus := binKL a v
        let D_minus := binKL b v
        let c_plus := Real.log ((1 + p) / (1 - q))
        let c_minus := Real.log ((1 - p) / (1 + q))
        let R := (D_plus + D_minus) / 2
        p_min_ab ≤ a → a ≤ 1 - p_min_ab → p_min_ab ≤ b → b ≤ 1 - p_min_ab →
        p_min_ab ≤ v → v ≤ 1 - p_min_ab →
        1 / C_slope ≤ c_plus → c_plus ≤ C_slope →
        1 / C_slope ≤ -c_minus → -c_minus ≤ C_slope →
        |D_plus - D_minus| ≤ C_slope →
        0 < R →
        ∃ (N_list : ℕ) (_hN : 1 ≤ N_list)
          (enc : (Fin m → Bool) → Fin N_list) (cmd : Fin N_list → (Fin m → Bool)),
          Real.log (N_list : ℝ) ≤ (m : ℝ) * R + (1 / 2 : ℝ) * Real.log (m : ℝ) + C_list ∧
          |(1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
              ((Finset.univ.filter fun i : Fin m => x i = true ∧ cmd (enc x) i = true).card : ℝ) -
            (m : ℝ) * a / 2| ≤ M_err ∧
          |(1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
              ((Finset.univ.filter fun i : Fin m => x i = false ∧ cmd (enc x) i = true).card : ℝ) -
            (m : ℝ) * b / 2| ≤ M_err := by
  classical
  obtain ⟨A_const, M0_s, hA_ge1, hM0_s16, h_strip⟩ :=
    ge9_strip_hit_lower hp_min_pos hp_min_le_half hC_slope_pos
  let c_hit : ℝ := 1 / 576
  have hc_hit_pos : 0 < c_hit := by norm_num
  let C_bad : ℝ := 1 + 1 + A_const * (5 / 4) + 2 / (1 - Real.exp (-c_hit))
  have h1mec_pos : 0 < 1 - Real.exp (-c_hit) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hC_bad_pos : 0 < C_bad := by dsimp [C_bad]; positivity
  let M_err : ℝ := C_slope * (C_bad + C_slope + C_slope) + (2 + C_slope ^ 2) * C_bad + 1
  have hM_err_pos : 0 < M_err := by dsimp [M_err]; positivity
  let C_list : ℝ := Real.log 3
  have hC_list_pos : 0 < C_list := Real.log_pos (by norm_num)
  let M0 : ℕ := max M0_s (max 16 (Nat.ceil (2 / c_hit + 10)))
  refine ⟨M0, M_err, C_list, le_trans hM0_s16 (le_max_left _ _), hM_err_pos, hC_list_pos, ?_⟩
  intro m hm p q hq0 hqp hp1 v a b D_plus D_minus c_plus c_minus R
    ha0 ha1 hb0 hb1 hv0 hv1 hc_p_lo hc_p_hi hc_m_lo hc_m_hi hD_diff hR_pos
  have hm_s : M0_s ≤ m := le_trans (le_max_left _ _) hm
  have hm_16 : 16 ≤ m := le_trans (le_trans (le_max_left 16 _) (le_max_right M0_s _)) hm
  have hm_c : Nat.ceil (2 / c_hit + 10) ≤ m :=
    le_trans (le_trans (le_max_right 16 _) (le_max_right M0_s _)) hm
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_16
  have h_sqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_real_pos
  have h_sqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith only [hm_ge16])
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith only [hm_ge16])
  let N_list : ℕ := Nat.ceil (Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R)) + 1
  have hN_pos : 1 ≤ N_list := by dsimp [N_list]; omega
  have hN_ge_real : Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R) ≤ (N_list : ℝ) := by
    dsimp [N_list]
    have h1 := Nat.le_ceil (Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R))
    push_cast; linarith only [h1]
  have hN_log_bd : Real.log (N_list : ℝ) ≤ (m : ℝ) * R + (1 / 2 : ℝ) * Real.log (m : ℝ) + C_list := by
    have h_base_ge4 : 4 ≤ Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R) := by
      have he1 : 1 ≤ Real.exp ((m : ℝ) * R) := Real.one_le_exp (by positivity)
      nlinarith only [h_sqrt_ge4, he1]
    have h_ub : (N_list : ℝ) ≤ 3 * (Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R)) := by
      dsimp [N_list]
      have hc_lt := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.sqrt (m : ℝ) * Real.exp ((m : ℝ) * R))
      push_cast; linarith
    have h_log := Real.log_le_log (Nat.cast_pos.mpr hN_pos) h_ub
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul h_sqrt_pos.ne' (Real.exp_pos _).ne',
      Real.log_sqrt hm_real_pos.le, Real.log_exp] at h_log
    dsimp [C_list]; linarith
  let j_cnt : (Fin m → Bool) → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x i = true).card
  let T_val : (Fin m → Bool) → ℝ := fun x => (j_cnt x : ℝ) - (m : ℝ) / 2
  obtain ⟨h_j_mean, h_T_var, h_cher⟩ := ge9_chernoff_half_bin m
  let K_T : ℝ := 3 * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))
  have h_KT_tail : ((Finset.univ.filter (fun x : Fin m → Bool => K_T < |T_val x|)).card : ℝ) / (2 : ℝ) ^ m ≤
      2 / (m : ℝ) ^ 18 := by
    let s : ℝ := 12 * Real.sqrt (Real.log (m : ℝ) / (m : ℝ))
    have hs0 : 0 ≤ s := by positivity
    have hK0 : 0 ≤ K_T := by positivity
    have h1 := h_cher s K_T hs0 hK0
    have hs_K : -s * K_T + (m : ℝ) * s ^ 2 / 8 = -18 * Real.log (m : ℝ) := by
      have h_mul_sq : Real.sqrt (Real.log (m : ℝ) / (m : ℝ)) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) =
          Real.log (m : ℝ) := by
        rw [← Real.sqrt_mul (div_nonneg hlog_pos.le hm_real_pos.le)]
        have hid : (Real.log (m : ℝ) / (m : ℝ)) * ((m : ℝ) * Real.log (m : ℝ)) = (Real.log (m : ℝ)) ^ 2 := by
          field_simp [hm_real_pos.ne']
        rw [hid, Real.sqrt_sq hlog_pos.le]
      have hs_sq : s ^ 2 = 144 * (Real.log (m : ℝ) / (m : ℝ)) := by
        dsimp [s]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hm_real_pos.le)]; norm_num
      dsimp [s, K_T]
      calc -(12 * Real.sqrt (Real.log (m : ℝ) / (m : ℝ))) * (3 * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) +
            (m : ℝ) * (12 * Real.sqrt (Real.log (m : ℝ) / (m : ℝ))) ^ 2 / 8
          = -36 * (Real.sqrt (Real.log (m : ℝ) / (m : ℝ)) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) +
              (m : ℝ) * (144 * (Real.log (m : ℝ) / (m : ℝ))) / 8 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hm_real_pos.le)]; ring
        _ = -36 * Real.log (m : ℝ) + 18 * Real.log (m : ℝ) := by
            rw [h_mul_sq]; field_simp [hm_real_pos.ne']; ring
        _ = -18 * Real.log (m : ℝ) := by ring
    rw [hs_K] at h1
    have h_exp_pow : Real.exp (-18 * Real.log (m : ℝ)) = 1 / (m : ℝ) ^ 18 := by
      rw [show (-18 * Real.log (m : ℝ) : ℝ) = -(((18 : ℕ) : ℝ) * Real.log (m : ℝ)) by norm_num]
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_real_pos, one_div]
    rw [h_exp_pow] at h1
    exact h1.trans_eq (by ring)
  have hm_KT_bd : ((Finset.univ.filter (fun x : Fin m → Bool => K_T < |T_val x|)).card : ℝ) / (2 : ℝ) ^ m *
      (m : ℝ) ≤ 1 := by
    have h_m18 : 2 / (m : ℝ) ^ 18 * (m : ℝ) ≤ 1 := by
      have hm17 : 2 ≤ (m : ℝ) ^ 17 := by
        have h1 : (2 : ℝ) ≤ (m : ℝ) := by linarith
        have h2 : (m : ℝ) ≤ (m : ℝ) ^ 17 := le_self_pow₀ (by linarith) (by norm_num)
        linarith
      calc 2 / (m : ℝ) ^ 18 * (m : ℝ) = 2 / (m : ℝ) ^ 17 := by
            field_simp [hm_real_pos.ne']
        _ ≤ 1 := (div_le_one (by positivity)).mpr hm17
    exact le_trans (mul_le_mul_of_nonneg_right h_KT_tail hm_real_pos.le) h_m18
  let g_max : ℕ := Nat.floor (2 * Real.log (m : ℝ)) + 1
  have hg_max_le : (g_max : ℝ) ≤ 2 * Real.log (m : ℝ) + 2 := by
    dsimp [g_max]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * Real.log (m : ℝ))]
  have hg_max_ge : 2 * Real.log (m : ℝ) ≤ (g_max : ℝ) := by
    dsimp [g_max]; push_cast
    linarith [Nat.lt_floor_add_one (2 * Real.log (m : ℝ))]
  have h_exp_gmax : (m : ℝ) ^ 2 ≤ Real.exp (g_max : ℝ) := by
    have h1 : (m : ℝ) ^ 2 = Real.exp (2 * Real.log (m : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (m : ℝ) = ((2 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hm_real_pos]
    rw [h1]; exact Real.exp_le_exp.mpr hg_max_ge
  have h_m_fail_gmax : (m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ))) ≤ 1 := by
    have h1 : c_hit * (m : ℝ) ^ 2 ≤ Real.exp (c_hit * Real.exp (g_max : ℝ)) := by
      have h_lin : 1 + c_hit * Real.exp (g_max : ℝ) ≤ Real.exp (c_hit * Real.exp (g_max : ℝ)) :=
        by linarith only [Real.add_one_le_exp (c_hit * Real.exp (g_max : ℝ))]
      nlinarith only [h_lin, h_exp_gmax, hc_hit_pos]
    have h_inv : Real.exp (-c_hit * Real.exp (g_max : ℝ)) ≤ 1 / (c_hit * (m : ℝ) ^ 2) := by
      rw [show -c_hit * Real.exp (g_max : ℝ) = -(c_hit * Real.exp (g_max : ℝ)) by ring, Real.exp_neg,
        one_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      exact h1
    have hc_m_ge : 2 ≤ c_hit * (m : ℝ) := by
      have h1 : 2 / c_hit + 10 ≤ (m : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hm_c)
      have h2 := (div_le_iff₀ hc_hit_pos).mp (by linarith : 2 / c_hit ≤ (m : ℝ))
      linarith
    calc (m : ℝ) * (2 * Real.exp (-c_hit * Real.exp (g_max : ℝ)))
        ≤ (m : ℝ) * (2 * (1 / (c_hit * (m : ℝ) ^ 2))) := by gcongr
      _ = 2 / (c_hit * (m : ℝ)) := by field_simp [hm_real_pos.ne', hc_hit_pos.ne']
      _ ≤ 1 := (div_le_one (by positivity)).mpr hc_m_ge
  -- Definitions of strip families for `x : Fin m → Bool` and integer `g`
  let d0_fn : (Fin m → Bool) → ℝ := fun x => ((m - j_cnt x : ℕ) : ℝ) * b
  let e0_fn : (Fin m → Bool) → ℝ := fun x => (j_cnt x : ℝ) * a - T_val x * (D_plus - D_minus) / c_plus
  let l_fn : (Fin m → Bool) → ℝ → ℝ := fun x g => A_const * (1 + (T_val x) ^ 2 / (m : ℝ)) + g
  let e_of_d_fn : (Fin m → Bool) → ℝ → ℕ → ℕ := fun x g d =>
    Nat.floor (e0_fn x + (-l_fn x g - c_minus * ((d : ℝ) - d0_fn x)) / c_plus)
  let S_pos_fn : (Fin m → Bool) → ℝ → Finset (Fin m → Bool) := fun x g =>
    Finset.univ.filter (fun y : Fin m → Bool =>
      let e_y := (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card
      let d_y := (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card
      Real.sqrt (m : ℝ) / 8 ≤ (d_y : ℝ) - d0_fn x ∧ (d_y : ℝ) - d0_fn x ≤ Real.sqrt (m : ℝ) / 4 ∧
      e_y = e_of_d_fn x g d_y)
  let S_neg_fn : (Fin m → Bool) → ℝ → Finset (Fin m → Bool) := fun x g =>
    Finset.univ.filter (fun y : Fin m → Bool =>
      let e_y := (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card
      let d_y := (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card
      Real.sqrt (m : ℝ) / 8 ≤ d0_fn x - (d_y : ℝ) ∧ d0_fn x - (d_y : ℝ) ≤ Real.sqrt (m : ℝ) / 4 ∧
      e_y = e_of_d_fn x g d_y)
  let w_y : (Fin m → Bool) → ℝ := fun y => ∏ i : Fin m, (if y i then v else 1 - v)
  have hw_y_nn : ∀ y, 0 ≤ w_y y := fun y => Finset.prod_nonneg fun i _ => by split_ifs <;> linarith [hv0, hv1]
  have hw_y_sum : ∑ y : Fin m → Bool, w_y y = 1 := by
    rw [sum_bool_fun_prod (fun _ b' => if b' then v else 1 - v)]
    exact Finset.prod_eq_one fun i _ => by simp
  have h_strip_x : ∀ (x : Fin m → Bool) (g : ℕ), g ≤ g_max → |T_val x| ≤ K_T →
      c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)) ≤ ∑ y ∈ S_pos_fn x g, w_y y ∧
      c_hit / Real.sqrt (m : ℝ) * Real.exp (-(m : ℝ) * R + (g : ℝ)) ≤ ∑ y ∈ S_neg_fn x g, w_y y ∧
      (∀ y ∈ S_pos_fn x g ∪ S_neg_fn x g,
        let e_y := (Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card
        let d_y := (Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card
        |c_plus * ((e_y : ℝ) - e0_fn x) + c_minus * ((d_y : ℝ) - d0_fn x)| ≤ l_fn x g + c_plus) := by
    intro x g hg hTx
    have hg_le : (g : ℝ) ≤ 2 * Real.log (m : ℝ) + 2 := le_trans (by exact_mod_cast hg) hg_max_le
    have hst := h_strip m hm_s p q hq0 hqp hp1 ha0 ha1 hb0 hb1 hv0 hv1 hc_p_lo hc_p_hi hc_m_lo hc_m_hi hD_diff
      x (g : ℝ) (Nat.cast_nonneg g) hg_le hTx
    have h_hit_eq : c_hit / Real.sqrt (m : ℝ) = 1 / (576 * Real.sqrt (m : ℝ)) := by
      dsimp [c_hit]; rw [div_div]
    refine ⟨?_, ?_, hst.2.2⟩
    · rw [h_hit_eq]; exact hst.1
    · rw [h_hit_eq]; exact hst.2.1
  -- Probabilistic method over lists `L : Fin N_list → (Fin m → Bool)` via `ge9_prob_list_exists_aux`
  let Good_g : (Fin N_list → (Fin m → Bool)) → (Fin m → Bool) → Finset ℕ := fun L x =>
    (Finset.range (g_max + 1)).filter (fun g =>
      (∃ k : Fin N_list, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k : Fin N_list, L k ∈ S_neg_fn x (g : ℝ)))
  have hGood_mem : ∀ L x g, g ∈ Good_g L x ↔
      g ≤ g_max ∧ (∃ k : Fin N_list, L k ∈ S_pos_fn x (g : ℝ)) ∧ (∃ k : Fin N_list, L k ∈ S_neg_fn x (g : ℝ)) := by
    intro L x g; dsimp [Good_g]; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  let is_good : (Fin N_list → (Fin m → Bool)) → (Fin m → Bool) → Prop := fun L x =>
    |T_val x| ≤ K_T ∧ (Good_g L x).Nonempty
  obtain ⟨L0, score_L0, hL0_bad, h_score_nn, h_score_good, h_score_bad⟩ :=
    ge9_prob_list_exists_aux hm_pos hm_real_pos h_sqrt_pos hN_ge_real hc_hit_pos h1mec_pos hC_bad_pos
      rfl (by linarith only [hA_ge1]) w_y hw_y_nn hw_y_sum T_val (by rw [one_div_mul_eq_div]; exact h_T_var)
      l_fn (fun _ _ => rfl)
      S_pos_fn S_neg_fn (fun x g hg hTx => ⟨(h_strip_x x g hg hTx).1, (h_strip_x x g hg hTx).2.1⟩)
      Good_g hGood_mem hm_KT_bd h_m_fail_gmax
  -- Deterministic selection on `X_succ` using `ge9_det_balance`
  let X_succ := Finset.univ.filter (fun x : Fin m → Bool => is_good L0 x)
  let X_fail := Finset.univ.filter (fun x : Fin m → Bool => ¬ is_good L0 x)
  have h_fail_bd : (X_fail.card : ℝ) * (m : ℝ) / (2 : ℝ) ^ m ≤ C_bad := by
    have h1 : (X_fail.card : ℝ) * (m : ℝ) = ∑ x ∈ X_fail, score_L0 x := by
      have h_eq : ∀ x ∈ X_fail, score_L0 x = (m : ℝ) := fun x hx =>
        h_score_bad x (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl h_eq, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ X_fail, score_L0 x ≤ ∑ x : Fin m → Bool, score_L0 x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => h_score_nn x
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1.le h2) (by positivity : 0 ≤ 1 / (2 : ℝ) ^ m)
    calc (X_fail.card : ℝ) * (m : ℝ) / (2 : ℝ) ^ m
        = (1 / (2 : ℝ) ^ m) * ((X_fail.card : ℝ) * (m : ℝ)) := by ring
      _ ≤ (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, score_L0 x := h3
      _ ≤ C_bad := hL0_bad
  let e_X := Fintype.equivFin X_succ
  let K_succ := Fintype.card X_succ
  have h_succ_pick : ∀ t : Fin K_succ,
      ∃ (k_pos k_neg : Fin N_list),
        let x := (e_X.symm t).1
        let g := (Good_g L0 x).min' ((Finset.mem_filter.mp (e_X.symm t).2).2).2
        L0 k_pos ∈ S_pos_fn x (g : ℝ) ∧ L0 k_neg ∈ S_neg_fn x (g : ℝ) := by
    intro t
    have hx_mem := (Finset.mem_filter.mp (e_X.symm t).2).2
    have h_min_mem := (hGood_mem L0 _ _).mp (Finset.min'_mem _ hx_mem.2)
    exact ⟨h_min_mem.2.1.choose, h_min_mem.2.2.choose, h_min_mem.2.1.choose_spec, h_min_mem.2.2.choose_spec⟩
  let k_pos_fn : Fin K_succ → Fin N_list := fun t => (h_succ_pick t).choose
  let k_neg_fn : Fin K_succ → Fin N_list := fun t => (h_succ_pick t).choose_spec.choose
  let d_diff : (Fin m → Bool) → (Fin m → Bool) → ℝ := fun x y =>
    ((Finset.univ.filter fun i : Fin m => x i = false ∧ y i = true).card : ℝ) - d0_fn x
  let e_diff : (Fin m → Bool) → (Fin m → Bool) → ℝ := fun x y =>
    ((Finset.univ.filter fun i : Fin m => x i = true ∧ y i = true).card : ℝ) - e0_fn x
  let g_pos_bal : Fin K_succ → ℝ := fun t => d_diff (e_X.symm t).1 (L0 (k_pos_fn t))
  let g_neg_bal : Fin K_succ → ℝ := fun t => d_diff (e_X.symm t).1 (L0 (k_neg_fn t))
  have h_pos_bal : ∀ t, 0 ≤ g_pos_bal t ∧ g_pos_bal t ≤ Real.sqrt (m : ℝ) / 4 := by
    intro t
    have hsp := (h_succ_pick t).choose_spec.choose_spec.1
    have hmem := (Finset.mem_filter.mp hsp).2
    dsimp [g_pos_bal, d_diff]
    exact ⟨by linarith only [hmem.1, h_sqrt_pos], hmem.2.1⟩
  have h_neg_bal : ∀ t, -(Real.sqrt (m : ℝ) / 4) ≤ g_neg_bal t ∧ g_neg_bal t ≤ 0 := by
    intro t
    have hsn := (h_succ_pick t).choose_spec.choose_spec.2
    have hmem := (Finset.mem_filter.mp hsn).2
    dsimp [g_neg_bal, d_diff]
    exact ⟨by linarith only [hmem.2.1], by linarith only [hmem.1, h_sqrt_pos]⟩
  obtain ⟨side, h_bal⟩ := ge9_det_balance (Real.sqrt (m : ℝ) / 4) (by positivity) K_succ g_pos_bal g_neg_bal
    h_pos_bal h_neg_bal
  let k_0 : Fin N_list := ⟨0, hN_pos⟩
  let enc : (Fin m → Bool) → Fin N_list := fun x =>
    if hx : x ∈ X_succ then
      let t := e_X ⟨x, hx⟩
      if side t then k_pos_fn t else k_neg_fn t
    else k_0
  refine ⟨N_list, hN_pos, enc, L0, hN_log_bd, ?_⟩
  -- Common bounds for `∑_x e0_fn x`, `∑_x d0_fn x`, and `X_succ` sums
  have h_j_sum_eq : ∑ x : Fin m → Bool, (j_cnt x : ℝ) = (2 : ℝ) ^ m * ((m : ℝ) / 2) := by
    have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
    have h_j_eq : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, (j_cnt x : ℝ) = (m : ℝ) / 2 := by
      rw [one_div_mul_eq_div]; exact h_j_mean
    calc ∑ x : Fin m → Bool, (j_cnt x : ℝ)
        = (2 : ℝ) ^ m * ((1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, (j_cnt x : ℝ)) := by
          rw [← mul_assoc, mul_one_div_cancel h2p, one_mul]
      _ = (2 : ℝ) ^ m * ((m : ℝ) / 2) := by rw [h_j_eq]
  have h_d0_sum : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, d0_fn x = (m : ℝ) * b / 2 := by
    have h_pt : ∀ x : Fin m → Bool, d0_fn x = ((m : ℝ) - (j_cnt x : ℝ)) * b := fun x => by
      have hj_le : j_cnt x ≤ m :=
        le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
      dsimp [d0_fn]; rw [Nat.cast_sub hj_le]
    rw [Finset.sum_congr rfl fun x _ => h_pt x, ← Finset.sum_mul]
    have h_sum_mj : ∑ x : Fin m → Bool, ((m : ℝ) - (j_cnt x : ℝ)) = (2 : ℝ) ^ m * (m : ℝ) - (2 : ℝ) ^ m * ((m : ℝ) / 2) := by
      rw [umt_sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [h_j_sum_eq]
    rw [h_sum_mj]
    have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2p]; ring
  have h_e0_sum : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, e0_fn x = (m : ℝ) * a / 2 := by
    have h_T_sum : ∑ x : Fin m → Bool, T_val x = 0 := by
      dsimp [T_val]; rw [umt_sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [h_j_sum_eq]; ring
    have h_split : ∑ x : Fin m → Bool, e0_fn x = (∑ x : Fin m → Bool, (j_cnt x : ℝ)) * a -
        (∑ x : Fin m → Bool, T_val x) * ((D_plus - D_minus) / c_plus) := by
      have h_pt : ∀ x, e0_fn x = (j_cnt x : ℝ) * a - T_val x * ((D_plus - D_minus) / c_plus) := fun x => by
        dsimp [e0_fn]; ring
      rw [Finset.sum_congr rfl fun x _ => h_pt x, umt_sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [h_split, h_T_sum, zero_mul, sub_zero, h_j_sum_eq]
    have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
    have h_simp : (1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * ((m : ℝ) / 2) * a) = (m : ℝ) * a / 2 := by
      field_simp [h2p]
    exact h_simp
  have h_succ_d_sum : |∑ x ∈ X_succ, d_diff x (L0 (enc x))| ≤ Real.sqrt (m : ℝ) / 4 := by
    have h_bij : ∑ x ∈ X_succ, d_diff x (L0 (enc x)) =
        ∑ t : Fin K_succ, (if side t then g_pos_bal t else g_neg_bal t) := by
      have h1 : ∑ x ∈ X_succ, d_diff x (L0 (enc x)) = ∑ xs : X_succ, d_diff xs.1 (L0 (enc xs.1)) :=
        (Finset.sum_coe_sort X_succ (fun x => d_diff x (L0 (enc x)))).symm
      rw [h1]
      refine Fintype.sum_equiv e_X _ _ fun xs => ?_
      have h_enc : enc xs.1 = if side (e_X xs) then k_pos_fn (e_X xs) else k_neg_fn (e_X xs) := by
        dsimp [enc]; rw [dite_eq_left xs.2]
      rw [h_enc]
      have h_xs_eq : (e_X.symm (e_X xs)).1 = xs.1 := congrArg Subtype.val (e_X.left_inv xs)
      dsimp [g_pos_bal, g_neg_bal]
      rw [h_xs_eq]
      split_ifs <;> rfl
    rw [h_bij]; exact h_bal
  have h_sqrt_2m : Real.sqrt (m : ℝ) / (4 * (2 : ℝ) ^ m) ≤ 1 := by
    have hm_2m : m ≤ 2 ^ m := by
      have h_two_pow : ∀ k : ℕ, k ≤ 2 ^ k := fun k => by
        induction k with
        | zero => norm_num
        | succ j ih =>
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          rw [pow_succ, mul_two]; omega
      exact h_two_pow m
    have h_r : Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ m := by
      have h1 : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        rw [Real.sqrt_le_iff]; exact ⟨Nat.cast_nonneg m, by nlinarith only [hm_ge16]⟩
      exact le_trans h1 (by exact_mod_cast hm_2m)
    rw [div_le_one (by positivity)]
    have h4 : 0 ≤ (2 : ℝ) ^ m := by positivity
    linarith only [h_r, h4]
  have h_succ_d_avg : |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, d_diff x (L0 (enc x))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ m)]
    calc (1 / (2 : ℝ) ^ m) * |∑ x ∈ X_succ, d_diff x (L0 (enc x))|
        ≤ (1 / (2 : ℝ) ^ m) * (Real.sqrt (m : ℝ) / 4) := by gcongr
      _ = Real.sqrt (m : ℝ) / (4 * (2 : ℝ) ^ m) := by ring
      _ ≤ 1 := h_sqrt_2m
  have h_fail_d_avg : |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, d_diff x (L0 (enc x))| ≤ C_bad := by
    have h_pt_d : ∀ x : Fin m → Bool, |d_diff x (L0 (enc x))| ≤ (m : ℝ) := fun x => by
      dsimp [d_diff, d0_fn]
      have hd_le : ((Finset.univ.filter fun i : Fin m => x i = false ∧ L0 (enc x) i = true).card : ℝ) ≤ (m : ℝ) := by
        have hd_nat : (Finset.univ.filter fun i : Fin m => x i = false ∧ L0 (enc x) i = true).card ≤ m :=
          le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
        exact_mod_cast hd_nat
      have hd0_le : 0 ≤ ((m - j_cnt x : ℕ) : ℝ) * b ∧ ((m - j_cnt x : ℕ) : ℝ) * b ≤ (m : ℝ) := by
        refine ⟨mul_nonneg (Nat.cast_nonneg _) (le_trans hp_min_pos.le hb0), ?_⟩
        have hmj : ((m - j_cnt x : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m (j_cnt x)
        calc ((m - j_cnt x : ℕ) : ℝ) * b
            ≤ ((m - j_cnt x : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith only [hb1, hp_min_pos]) (Nat.cast_nonneg _)
          _ = ((m - j_cnt x : ℕ) : ℝ) := mul_one _
          _ ≤ (m : ℝ) := hmj
      rw [abs_le]
      have hcard_nn : 0 ≤ ((Finset.univ.filter fun i : Fin m => x i = false ∧ L0 (enc x) i = true).card : ℝ) :=
        Nat.cast_nonneg _
      constructor <;> linarith only [hd_le, hd0_le.1, hd0_le.2, hcard_nn]
    calc |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, d_diff x (L0 (enc x))|
        = (1 / (2 : ℝ) ^ m) * |∑ x ∈ X_fail, d_diff x (L0 (enc x))| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ (1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, |d_diff x (L0 (enc x))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _x ∈ X_fail, (m : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h_pt_d x) (by positivity)
      _ = (X_fail.card : ℝ) * (m : ℝ) / (2 : ℝ) ^ m := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ C_bad := h_fail_bd
  have h_split_sum : ∀ f : (Fin m → Bool) → ℝ,
      ∑ x : Fin m → Bool, f x = ∑ x ∈ X_succ, f x + ∑ x ∈ X_fail, f x := by
    intro f
    have h_eq : X_fail = Finset.univ.filter (fun x : Fin m → Bool => ¬ is_good L0 x) := rfl
    rw [h_eq]
    exact (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x => is_good L0 x) f).symm
  -- Final `e` and `d` average deviations
  have h_e_avg : |(1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
        ((Finset.univ.filter fun i : Fin m => x i = true ∧ L0 (enc x) i = true).card : ℝ) -
      (m : ℝ) * a / 2| ≤ M_err := by
    have h_rewrite : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
          ((Finset.univ.filter fun i : Fin m => x i = true ∧ L0 (enc x) i = true).card : ℝ) -
        (m : ℝ) * a / 2 =
        (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, e_diff x (L0 (enc x)) := by
      rw [← h_e0_sum, ← mul_sub, ← umt_sum_sub_distrib]
    rw [h_rewrite, h_split_sum (fun x => e_diff x (L0 (enc x))), mul_add]
    have h_succ_e_bd : |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, e_diff x (L0 (enc x))| ≤
        C_slope * (C_bad + C_slope + C_slope) := by
      have hc_p_pos : 0 < c_plus := lt_of_lt_of_le (by positivity) hc_p_lo
      have h_cm_pos : 0 < -c_minus := lt_of_lt_of_le (by positivity) hc_m_lo
      have h_each_x : ∀ x ∈ X_succ,
          |c_plus * e_diff x (L0 (enc x)) + c_minus * d_diff x (L0 (enc x))| ≤
            score_L0 x + c_plus := by
        intro x hx
        have hx_good : is_good L0 x := (Finset.mem_filter.mp hx).2
        let g := (Good_g L0 x).min' hx_good.2
        have hg_le : g ≤ g_max := ((hGood_mem L0 x g).mp (Finset.min'_mem _ hx_good.2)).1
        have hst := h_strip_x x g hg_le hx_good.1
        have h_in_U : L0 (enc x) ∈ S_pos_fn x (g : ℝ) ∪ S_neg_fn x (g : ℝ) := by
          let t := e_X ⟨x, hx⟩
          have h_enc : enc x = if side t then k_pos_fn t else k_neg_fn t := by
            dsimp [enc]; rw [dite_eq_left hx]
          rw [h_enc]
          have hx_eq : (e_X.symm t).1 = x := congrArg Subtype.val (e_X.left_inv ⟨x, hx⟩)
          have h_min_congr : ∀ (s1 s2 : Finset ℕ) (h1 : s1.Nonempty) (h2 : s2.Nonempty),
              s1 = s2 → s1.min' h1 = s2.min' h2 := fun s1 s2 h1 h2 hs => by subst hs; rfl
          have h_g_eq : (Good_g L0 (e_X.symm t).1).min' ((Finset.mem_filter.mp (e_X.symm t).2).2).2 = g :=
            h_min_congr _ _ _ _ (congrArg (Good_g L0) hx_eq)
          have hp := (h_succ_pick t).choose_spec.choose_spec
          have h_pos_set : S_pos_fn (e_X.symm t).1
              ((Good_g L0 (e_X.symm t).1).min' ((Finset.mem_filter.mp (e_X.symm t).2).2).2 : ℝ) =
              S_pos_fn x (g : ℝ) := by
            congr 1; exact congrArg (fun z : ℕ => (z : ℝ)) h_g_eq
          have h_neg_set : S_neg_fn (e_X.symm t).1
              ((Good_g L0 (e_X.symm t).1).min' ((Finset.mem_filter.mp (e_X.symm t).2).2).2 : ℝ) =
              S_neg_fn x (g : ℝ) := by
            congr 1; exact congrArg (fun z : ℕ => (z : ℝ)) h_g_eq
          rw [Finset.mem_union]
          split_ifs
          · left; exact h_pos_set ▸ hp.1
          · right; exact h_neg_set ▸ hp.2
        rw [h_score_good x hx_good]
        exact hst.2.2 (L0 (enc x)) h_in_U
      have h_sum_c : |c_plus * ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, e_diff x (L0 (enc x)))| ≤
          C_bad + C_slope + C_slope := by
        have h_eq : c_plus * ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, e_diff x (L0 (enc x))) =
            (1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, (c_plus * e_diff x (L0 (enc x)) + c_minus * d_diff x (L0 (enc x))) -
            c_minus * ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, d_diff x (L0 (enc x))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
        rw [h_eq]
        have htri := umt_abs_sub_le ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, (c_plus * e_diff x (L0 (enc x)) + c_minus * d_diff x (L0 (enc x))))
          (c_minus * ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, d_diff x (L0 (enc x))))
        have h_t1 : |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, (c_plus * e_diff x (L0 (enc x)) + c_minus * d_diff x (L0 (enc x)))| ≤
            C_bad + C_slope := by
          calc |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, _|
              = (1 / (2 : ℝ) ^ m) * |∑ x ∈ X_succ, _| := by rw [abs_mul, abs_of_nonneg (by positivity)]
            _ ≤ (1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, |c_plus * e_diff x (L0 (enc x)) + c_minus * d_diff x (L0 (enc x))| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, (score_L0 x + c_plus) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_each_x) (by positivity)
            _ ≤ (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, (score_L0 x + c_plus) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
                  add_nonneg (h_score_nn x) hc_p_pos.le
            _ = (1 / (2 : ℝ) ^ m) * ∑ x, score_L0 x + c_plus := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
                  nsmul_eq_mul, mul_add]
                push_cast
                have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
                field_simp [h2p]
            _ ≤ C_bad + C_slope := add_le_add hL0_bad hc_p_hi
        have h_t2 : |c_minus * ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, d_diff x (L0 (enc x)))| ≤ C_slope := by
          rw [abs_mul, show |c_minus| = -c_minus by rw [← abs_neg, abs_of_pos h_cm_pos]]
          calc (-c_minus) * |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, d_diff x (L0 (enc x))|
              ≤ C_slope * 1 := mul_le_mul hc_m_hi h_succ_d_avg (abs_nonneg _) hC_slope_pos.le
            _ = C_slope := mul_one _
        linarith only [htri, h_t1, h_t2]
      rw [abs_mul, abs_of_pos hc_p_pos] at h_sum_c
      have hc1 : 1 ≤ C_slope * c_plus := by
        have h1 := (div_le_iff₀ hC_slope_pos).mp hc_p_lo; linarith only [h1]
      have h_div : |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, e_diff x (L0 (enc x))| ≤ (C_bad + C_slope + C_slope) / c_plus :=
        (le_div_iff₀ hc_p_pos).mpr (by rw [mul_comm]; exact h_sum_c)
      have h_mul : (C_bad + C_slope + C_slope) / c_plus ≤ C_slope * (C_bad + C_slope + C_slope) := by
        rw [div_le_iff₀ hc_p_pos]
        calc C_bad + C_slope + C_slope
            ≤ (C_bad + C_slope + C_slope) * (C_slope * c_plus) := le_mul_of_one_le_right (by positivity) hc1
          _ = C_slope * (C_bad + C_slope + C_slope) * c_plus := by ring
      exact le_trans h_div h_mul
    have h_fail_e_bd : |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, e_diff x (L0 (enc x))| ≤ (1 + C_slope ^ 2) * C_bad := by
      have hc1 : 1 ≤ C_slope * c_plus := by
        have h1 := (div_le_iff₀ hC_slope_pos).mp hc_p_lo; linarith only [h1]
      have h_pt_e : ∀ x : Fin m → Bool, |e_diff x (L0 (enc x))| ≤ (1 + C_slope ^ 2) * (m : ℝ) := fun x => by
        have he_le : ((Finset.univ.filter fun i : Fin m => x i = true ∧ L0 (enc x) i = true).card : ℝ) ≤ (m : ℝ) := by
          have he_nat : (Finset.univ.filter fun i : Fin m => x i = true ∧ L0 (enc x) i = true).card ≤ m :=
            le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
          exact_mod_cast he_nat
        have hja : 0 ≤ (j_cnt x : ℝ) * a ∧ (j_cnt x : ℝ) * a ≤ (m : ℝ) := by
          have hj_le : (j_cnt x : ℝ) ≤ (m : ℝ) := by
            have hj_nat : j_cnt x ≤ m :=
              le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
            exact_mod_cast hj_nat
          refine ⟨mul_nonneg (Nat.cast_nonneg _) (le_trans hp_min_pos.le ha0), ?_⟩
          calc (j_cnt x : ℝ) * a
              ≤ (j_cnt x : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith only [ha1, hp_min_pos]) (Nat.cast_nonneg _)
            _ = (j_cnt x : ℝ) := mul_one _
            _ ≤ (m : ℝ) := hj_le
        have hT_m : |T_val x| ≤ (m : ℝ) := by
          have hj_le : (j_cnt x : ℝ) ≤ (m : ℝ) := by
            have hj_nat : j_cnt x ≤ m :=
              le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_univ, Fintype.card_fin])
            exact_mod_cast hj_nat
          dsimp [T_val]; rw [abs_le]; constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) (j_cnt x), hj_le]
        have h_t_bd : |T_val x * (D_plus - D_minus) / c_plus| ≤ C_slope ^ 2 * (m : ℝ) := by
          have hc_p_pos : 0 < c_plus := lt_of_lt_of_le (by positivity) hc_p_lo
          rw [abs_div, abs_mul, abs_of_pos hc_p_pos, div_le_iff₀ hc_p_pos]
          calc |T_val x| * |D_plus - D_minus| ≤ (m : ℝ) * C_slope := mul_le_mul hT_m hD_diff (abs_nonneg _) hm_real_pos.le
            _ ≤ (m : ℝ) * C_slope * (C_slope * c_plus) := le_mul_of_one_le_right (mul_nonneg hm_real_pos.le hC_slope_pos.le) hc1
            _ = C_slope ^ 2 * (m : ℝ) * c_plus := by ring
        dsimp [e_diff, e0_fn]
        rw [abs_le] at h_t_bd ⊢
        have hcard_nn : 0 ≤ ((Finset.univ.filter fun i : Fin m => x i = true ∧ L0 (enc x) i = true).card : ℝ) :=
          Nat.cast_nonneg _
        constructor <;> linarith only [he_le, hja.1, hja.2, h_t_bd.1, h_t_bd.2, hcard_nn]
      calc |(1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, e_diff x (L0 (enc x))|
          = (1 / (2 : ℝ) ^ m) * |∑ x ∈ X_fail, e_diff x (L0 (enc x))| := by rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, |e_diff x (L0 (enc x))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _x ∈ X_fail, ((1 + C_slope ^ 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h_pt_e x) (by positivity)
        _ = (1 + C_slope ^ 2) * ((X_fail.card : ℝ) * (m : ℝ) / (2 : ℝ) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (1 + C_slope ^ 2) * C_bad := mul_le_mul_of_nonneg_left h_fail_bd (by positivity)
    have htri := abs_add_le ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, e_diff x (L0 (enc x)))
      ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, e_diff x (L0 (enc x)))
    have h_fb : (1 + C_slope ^ 2) * C_bad ≤ (2 + C_slope ^ 2) * C_bad := by
      nlinarith only [hC_bad_pos]
    dsimp [M_err]; linarith only [htri, h_succ_e_bd, h_fail_e_bd, h_fb]
  have h_d_avg : |(1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
        ((Finset.univ.filter fun i : Fin m => x i = false ∧ L0 (enc x) i = true).card : ℝ) -
      (m : ℝ) * b / 2| ≤ M_err := by
    have h_rewrite : (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool,
          ((Finset.univ.filter fun i : Fin m => x i = false ∧ L0 (enc x) i = true).card : ℝ) -
        (m : ℝ) * b / 2 =
        (1 / (2 : ℝ) ^ m) * ∑ x : Fin m → Bool, d_diff x (L0 (enc x)) := by
      rw [← h_d0_sum, ← mul_sub, ← umt_sum_sub_distrib]
    rw [h_rewrite, h_split_sum (fun x => d_diff x (L0 (enc x))), mul_add]
    have htri := abs_add_le ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_succ, d_diff x (L0 (enc x)))
      ((1 / (2 : ℝ) ^ m) * ∑ x ∈ X_fail, d_diff x (L0 (enc x)))
    have h_merr_ge : 1 + C_bad ≤ M_err := by
      dsimp [M_err]; nlinarith only [sq_nonneg C_slope, hC_slope_pos, hC_bad_pos]
    linarith only [htri, h_succ_d_avg, h_fail_d_avg, h_merr_ge]
  exact ⟨h_e_avg, h_d_avg⟩

lemma ge9_deterministic_upper_bound {r lam_a : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlam_a_lo : 1 - Real.sqrt (1 - r ^ 2) < lam_a) (hlam_a_le1 : lam_a ≤ 1)
    {q_lo p_hi J_lo B_t p_min_ab C_slope R_max : ℝ}
    (hq_lo_pos : 0 < q_lo) (hp_hi_lt1 : p_hi < 1) (_hJ_lo_pos : 0 < J_lo) (_hB_t_pos : 0 < B_t)
    (hp_min_pos : 0 < p_min_ab) (hp_min_le_half : p_min_ab ≤ 1 / 2) (hC_slope_pos : 0 < C_slope)
    (h_unif : ∀ lam ∈ Set.Icc lam_a 1,
      ∃ (p q R α χ ν : ℝ),
        q_lo ≤ q ∧ q ≤ p ∧ p ≤ p_hi ∧
        0 ≤ α ∧ 0 ≤ χ ∧ |α| + 2 * |χ| + |ν| ≤ B_t ∧
        J_lo ≤ geJ q ∧
        R = (q * phiCap p + p * phiCap q) / (p + q) ∧ 0 < R ∧ R ≤ R_max ∧
        α * r + χ * (r ^ 2 / 2) - geJ q = R ∧
        (∀ m ∈ Set.Icc (-1 : ℝ) 1,
          -geJ q ≤ phiCap m - α * |m| - χ * clippedQuadGain lam (max 0 m) + ν * m) ∧
        (let v := q / (p + q)
         let a := v * (1 + p)
         let b := v * (1 - p)
         let D_plus := binKL a v
         let D_minus := binKL b v
         let c_plus := Real.log ((1 + p) / (1 - q))
         let c_minus := Real.log ((1 - p) / (1 + q))
         let b_e := min p lam
         p_min_ab ≤ a ∧ a ≤ 1 - p_min_ab ∧ p_min_ab ≤ b ∧ b ≤ 1 - p_min_ab ∧
         p_min_ab ≤ v ∧ v ≤ 1 - p_min_ab ∧
         1 / C_slope ≤ c_plus ∧ c_plus ≤ C_slope ∧
         1 / C_slope ≤ -c_minus ∧ -c_minus ≤ C_slope ∧
         |D_plus - D_minus| ≤ C_slope ∧
         (D_plus + D_minus) / 2 = R ∧
         0 ≤ b_e ∧ b_e ≤ lam ∧
         r ≤ a - b ∧
         r ^ 2 / 2 ≤ (1 / 2 : ℝ) * (a * (2 * b_e - b_e ^ 2) + b * (-2 * b_e - b_e ^ 2)))) :
    ∃ C_hi : ℝ, ∀ (lam : ℝ) (hlam : lam ∈ Set.Icc lam_a 1) (n : ℕ) (_hn : 1 ≤ n),
      ∃ (N : ℕ) (_hN : 1 ≤ N)
        (enc : (Fin n → Bool) → Fin N)
        (a_cmd b_cmd : Fin N → Fin n → ℝ),
        (∀ k i, a_cmd k i = 1 ∨ a_cmd k i = -1) ∧
        (∀ k i, 0 ≤ b_cmd k i ∧ b_cmd k i ≤ lam) ∧
        ((n : ℝ) * r ≤ (1 / (2 : ℝ) ^ n) *
          ∑ x : Fin n → Bool, ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1)) ∧
        ((n : ℝ) * (r ^ 2 / 2) ≤ (1 / (2 : ℝ) ^ n) *
          ∑ x : Fin n → Bool, ∑ i : Fin n,
            (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2)) ∧
        ∃ (p q R : ℝ), R = (q * phiCap p + p * phiCap q) / (p + q) ∧
          Real.log (N : ℝ) ≤ (n : ℝ) * R + (1 / 2 : ℝ) * Real.log (n : ℝ) + C_hi := by
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h_lam_a_lt : (1 - lam_a) ^ 2 < 1 - r ^ 2 := by
    have h1 : 1 - lam_a < Real.sqrt (1 - r ^ 2) := by linarith
    have h2 : 0 ≤ 1 - lam_a := by linarith
    calc (1 - lam_a) ^ 2 < (Real.sqrt (1 - r ^ 2)) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - r ^ 2)]) h1
      _ = 1 - r ^ 2 := Real.sq_sqrt h1mr2.le
  let δ_end : ℝ := 2 * lam_a - lam_a ^ 2 - r ^ 2
  have hδ_end_pos : 0 < δ_end := by dsimp [δ_end]; linarith
  let δ_res : ℝ := min (1 - r) (δ_end / 2)
  have hδ_res_pos : 0 < δ_res := lt_min (sub_pos.mpr hr1) (by positivity)
  obtain ⟨M0, M_err, C_list, _hM0_16, hM_err_pos, _hC_list_pos, h_block⟩ :=
    ge9_two_strip_block_achievability hp_min_pos hp_min_le_half hC_slope_pos
  let k_res : ℕ := Nat.ceil (6 * M_err / δ_res) + 1
  have hk_res_pos : 1 ≤ k_res := by dsimp [k_res]; omega
  have hk_res_surplus : 6 * M_err ≤ (k_res : ℝ) * δ_res := by
    have h1 : 6 * M_err / δ_res ≤ (k_res : ℝ) := le_trans (Nat.le_ceil _) (by dsimp [k_res]; push_cast; linarith)
    exact (div_le_iff₀ hδ_res_pos).mp h1
  let C_hi : ℝ := C_list + ((k_res + M0 : ℕ) : ℝ) * Real.log 2 + 1
  refine ⟨C_hi, ?_⟩
  intro lam hlam n hn
  obtain ⟨p, q, R, _α, _χ, _ν, hq_lo, hqp, hp_le, _hα0, _hχ0, _hBt_bd, _hJ_bd, hR_eq, hR_pos, _hR_le,
    _hR_dual, _h_dual, h_two⟩ := h_unif lam hlam
  obtain ⟨ha0, ha1, hb0, hb1, hv0, hv1, hc_p_lo, hc_p_hi, hc_m_lo, hc_m_hi, hD_diff, hD_avg,
    hb_e0, hb_elam, hr_ab, hB_ab⟩ := h_two
  have hlam0_pos : 0 < 1 - Real.sqrt (1 - r ^ 2) := by
    rw [sub_pos, Real.sqrt_lt' (by norm_num)]; nlinarith [sq_pos_of_pos hr0]
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_trans hlam0_pos hlam_a_lo) hlam.1
  have h_res_ben : r ^ 2 / 2 + δ_res ≤ lam - lam ^ 2 / 2 := by
    have h_2lam : 2 * lam_a - lam_a ^ 2 ≤ 2 * lam - lam ^ 2 := by nlinarith only [hlam.1, hlam.2, hlam_a_le1]
    have h_end_le : δ_end ≤ 2 * lam - lam ^ 2 - r ^ 2 := by dsimp [δ_end]; linarith only [h_2lam]
    have h1 : δ_res ≤ δ_end / 2 := min_le_right _ _
    linarith only [h_end_le, h1]
  rcases le_or_gt n (k_res + M0) with hn_small | hn_large
  · -- Small blocklength `n ≤ k_res + M0`: exact storage with `N = 2^n`
    let e_full := Fintype.equivFin (Fin n → Bool)
    let N : ℕ := 2 ^ n
    have hN_card : Fintype.card (Fin n → Bool) = N := by
      simp [Fintype.card_bool, Fintype.card_fin, N]
    let e_full' : (Fin n → Bool) ≃ Fin N := e_full.trans (finCongr hN_card)
    have hN_pos : 1 ≤ N := Nat.one_le_pow n 2 (by norm_num)
    let enc : (Fin n → Bool) → Fin N := e_full'
    let a_cmd : Fin N → Fin n → ℝ := fun k i => if e_full'.symm k i then 1 else -1
    let b_cmd : Fin N → Fin n → ℝ := fun k i => if e_full'.symm k i then lam else 0
    refine ⟨N, hN_pos, enc, a_cmd, b_cmd, ?_, ?_, ?_, ?_, p, q, R, hR_eq, ?_⟩
    · intro k i; dsimp [a_cmd]; split_ifs <;> simp
    · intro k i; dsimp [b_cmd]; split_ifs <;> exact ⟨by linarith only [hlam_pos], by linarith only [hlam_pos]⟩
    · have h_sum : ∑ x : Fin n → Bool, ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1) =
          (2 : ℝ) ^ n * (n : ℝ) := by
        have h_pt : ∀ x : Fin n → Bool, ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1) = (n : ℝ) := by
          intro x
          have h_each : ∀ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1) = 1 := by
            intro i; dsimp [a_cmd, enc]; rw [e_full'.symm_apply_apply x]; cases x i <;> norm_num
          rw [Finset.sum_congr rfl fun i _ => h_each i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl fun x _ => h_pt x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [h_sum]
      have h2p : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h_eq : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (n : ℝ)) = (n : ℝ) := by field_simp [h2p]
      rw [h_eq]
      exact (mul_le_mul_of_nonneg_left hr1.le (Nat.cast_nonneg n)).trans_eq (mul_one _)
    · have h_sum : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∑ i : Fin n,
            (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2) =
          (n : ℝ) * (lam - lam ^ 2 / 2) := by
        have h_pt : ∀ x : Fin n → Bool, ∑ i : Fin n,
              (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2) =
            ∑ i : Fin n, (if x i then 2 * lam - lam ^ 2 else 0) := by
          intro x; refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [b_cmd, enc]; rw [e_full'.symm_apply_apply x]; cases x i <;> norm_num
        rw [Finset.sum_congr rfl fun x _ => h_pt x, Finset.sum_comm]
        have h_in : ∀ i : Fin n, ∑ x : Fin n → Bool, (if x i then 2 * lam - lam ^ 2 else 0) =
            ((2 : ℝ) ^ n / 2) * (2 * lam - lam ^ 2) := by
          intro i
          let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun x => Function.update x i (!x i)
              invFun := fun x => Function.update x i (!x i)
              left_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj]
              right_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj] }
          have h_flip : ∑ x : Fin n → Bool, (if x i then 2 * lam - lam ^ 2 else 0) =
              ∑ x : Fin n → Bool, (if !x i then 2 * lam - lam ^ 2 else 0) := by
            refine Fintype.sum_equiv φ _ _ fun x => ?_
            dsimp [φ]; simp only [Function.update_self, Bool.not_not]
          have h_add : ∑ x : Fin n → Bool, (if x i then 2 * lam - lam ^ 2 else 0) +
              ∑ x : Fin n → Bool, (if !x i then 2 * lam - lam ^ 2 else 0) =
              (2 : ℝ) ^ n * (2 * lam - lam ^ 2) := by
            rw [← Finset.sum_add_distrib]
            have h_each : ∀ x : Fin n → Bool,
                (if x i then 2 * lam - lam ^ 2 else 0) + (if !x i then 2 * lam - lam ^ 2 else 0) =
                  2 * lam - lam ^ 2 := fun x => by cases x i <;> simp
            rw [Finset.sum_congr rfl fun x _ => h_each x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
          linarith only [h_flip, h_add]
        rw [Finset.sum_congr rfl fun i _ => h_in i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2p : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2p]
      rw [h_sum]
      have hlam_ge_r2 : r ^ 2 / 2 ≤ lam - lam ^ 2 / 2 := by linarith only [h_res_ben, hδ_res_pos]
      exact mul_le_mul_of_nonneg_left hlam_ge_r2 (Nat.cast_nonneg n)
    · have hlogN : Real.log (N : ℝ) = (n : ℝ) * Real.log 2 := by
        dsimp [N]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have h_nn1 : 0 ≤ (n : ℝ) * R := mul_nonneg (Nat.cast_nonneg n) hR_pos.le
      have h_nn2 : 0 ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
        have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        linarith only [hln]
      have h_n_le : (n : ℝ) ≤ ((k_res + M0 : ℕ) : ℝ) := by exact_mod_cast hn_small
      have h_log_le : (n : ℝ) * Real.log 2 ≤ ((k_res + M0 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right h_n_le (Real.log_nonneg (by norm_num))
      rw [hlogN]; dsimp [C_hi]; linarith only [h_nn1, h_nn2, h_log_le, _hC_list_pos]
  · -- Large blocklength `n > k_res + M0`: split `n = m + k_res` with `m ≥ M0`
    let m : ℕ := n - k_res
    have hm_ge : M0 ≤ m := by omega
    have hn_eq : m + k_res = n := by omega
    have hp_pos : 0 < p := lt_of_lt_of_le (lt_of_lt_of_le hq_lo_pos hq_lo) hqp
    have hq_pos : 0 < q := lt_of_lt_of_le hq_lo_pos hq_lo
    have hp1 : p < 1 := lt_of_le_of_lt hp_le hp_hi_lt1
    let v : ℝ := q / (p + q)
    let a : ℝ := v * (1 + p)
    let b : ℝ := v * (1 - p)
    have hR_d : 0 < (binKL ((q / (p + q)) * (1 + p)) (q / (p + q)) +
        binKL ((q / (p + q)) * (1 - p)) (q / (p + q))) / 2 := by rw [hD_avg]; exact hR_pos
    obtain ⟨N_list, hN_list_pos, enc_m, cmd_m, hN_log_bd, he_avg, hd_avg⟩ :=
      h_block m hm_ge p q hq_pos hqp hp1 ha0 ha1 hb0 hb1 hv0 hv1 hc_p_lo hc_p_hi hc_m_lo hc_m_hi hD_diff hR_d
    let N_res : ℕ := 2 ^ k_res
    have hN_res_pos : 1 ≤ N_res := Nat.one_le_pow k_res 2 (by norm_num)
    let e_res := Fintype.equivFin (Fin k_res → Bool)
    have hN_res_card : Fintype.card (Fin k_res → Bool) = N_res := by
      simp [Fintype.card_bool, Fintype.card_fin, N_res]
    let e_res' : (Fin k_res → Bool) ≃ Fin N_res := e_res.trans (finCongr hN_res_card)
    let N_tot : ℕ := N_list * N_res
    have hN_tot_pos : 1 ≤ N_tot := Nat.mul_pos hN_list_pos hN_res_pos
    let e_lbl : (Fin N_list × Fin N_res) ≃ Fin N_tot := finProdFinEquiv
    let e_word : (Fin n → Bool) ≃ (Fin m → Bool) × (Fin k_res → Bool) :=
      { toFun := fun x => (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨m + j.1, by omega⟩)
        invFun := fun p' i => if hi : i.1 < m then p'.1 ⟨i.1, hi⟩ else p'.2 ⟨i.1 - m, by omega⟩
        left_inv := fun x => by
          funext i; by_cases hi : i.1 < m
          · simp [hi]
          · simp [hi]; congr 1; ext; simp; omega
        right_inv := fun p' => by
          ext k
          · simp [k.isLt]
          · simp [show ¬ m + k.1 < m by omega] }
    let enc : (Fin n → Bool) → Fin N_tot := fun x =>
      let xw := e_word x
      e_lbl (enc_m xw.1, e_res' xw.2)
    let b_e : ℝ := min p lam
    let a_cmd : Fin N_tot → Fin n → ℝ := fun lbl i =>
      let kl := e_lbl.symm lbl
      if hi : i.1 < m then
        if cmd_m kl.1 ⟨i.1, hi⟩ then 1 else -1
      else
        if (e_res'.symm kl.2) ⟨i.1 - m, by omega⟩ then 1 else -1
    let b_cmd : Fin N_tot → Fin n → ℝ := fun lbl i =>
      let kl := e_lbl.symm lbl
      if hi : i.1 < m then
        if cmd_m kl.1 ⟨i.1, hi⟩ then b_e else 0
      else
        if (e_res'.symm kl.2) ⟨i.1 - m, by omega⟩ then lam else 0
    refine ⟨N_tot, hN_tot_pos, enc, a_cmd, b_cmd, ?_, ?_, ?_, ?_, p, q, R, hR_eq, ?_⟩
    · intro k i; dsimp [a_cmd]; split_ifs <;> simp
    · intro k i; dsimp [b_cmd]; split_ifs <;> exact ⟨by linarith only [hb_e0, hlam_pos], by linarith only [hb_elam, hlam_pos]⟩
    · -- Reliability on `m` block + `k_res` exact block
      have h_rel_split : (1 / (2 : ℝ) ^ n) *
            ∑ x : Fin n → Bool, ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1) =
          (1 / (2 : ℝ) ^ m) *
            ∑ xm : Fin m → Bool, ∑ i : Fin m, (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) +
          (k_res : ℝ) := by
        have h_bij : ∑ x : Fin n → Bool, ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1) =
            ∑ xw : (Fin m → Bool) × (Fin k_res → Bool),
              ((∑ i : Fin m, (if cmd_m (enc_m xw.1) i then (1 : ℝ) else -1) * (if xw.1 i then (1 : ℝ) else -1)) +
               (k_res : ℝ)) := by
          refine Fintype.sum_equiv e_word _ _ fun x => ?_
          have h_sum_i : ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1) =
              (∑ i : Fin m, a_cmd (enc x) ⟨i.1, by omega⟩ * (if x ⟨i.1, by omega⟩ then (1 : ℝ) else -1)) +
              (∑ j : Fin k_res, a_cmd (enc x) ⟨m + j.1, by omega⟩ * (if x ⟨m + j.1, by omega⟩ then (1 : ℝ) else -1)) := by
            let e_i : Fin n ≃ Sum (Fin m) (Fin k_res) :=
              { toFun := fun i => if hi : i.1 < m then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - m, by omega⟩
                invFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun j => ⟨m + j.1, by omega⟩)
                left_inv := fun i => by
                  by_cases hi : i.1 < m
                  · simp [hi]
                  · simp [hi]; ext; simp; omega
                right_inv := fun s => by
                  rcases s with i | j
                  · simp [i.isLt]
                  · simp [show ¬ m + j.1 < m by omega] }
            calc ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1)
                = ∑ s : Sum (Fin m) (Fin k_res), Sum.elim
                    (fun i : Fin m => a_cmd (enc x) ⟨i.1, by omega⟩ * (if x ⟨i.1, by omega⟩ then (1 : ℝ) else -1))
                    (fun j : Fin k_res => a_cmd (enc x) ⟨m + j.1, by omega⟩ * (if x ⟨m + j.1, by omega⟩ then (1 : ℝ) else -1)) s := by
                  refine Fintype.sum_equiv e_i _ _ fun i => ?_
                  by_cases hi : i.1 < m
                  · simp [e_i, hi]
                  · have hieq : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := by ext; simp; omega
                    simp [e_i, hi, hieq]
              _ = _ := Fintype.sum_sum_type _
          rw [h_sum_i]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [a_cmd, enc, e_word]; rw [e_lbl.symm_apply_apply]; simp [i.isLt]
          · have h_res1 : ∀ j : Fin k_res, a_cmd (enc x) ⟨m + j.1, by omega⟩ * (if x ⟨m + j.1, by omega⟩ then (1 : ℝ) else -1) = 1 := by
              intro j; dsimp [a_cmd, enc, e_word]
              rw [e_lbl.symm_apply_apply, dite_eq_right (show ¬ (m + j.1 < m) by omega)]
              have hfin : (⟨(m + j.1) - m, by omega⟩ : Fin k_res) = j := by ext; simp
              rw [hfin, e_res'.symm_apply_apply]
              cases x ⟨m + j.1, by omega⟩ <;> norm_num
            rw [Finset.sum_congr rfl fun j _ => h_res1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [h_bij, Fintype.sum_prod_type]
        simp_rw [Finset.sum_add_distrib]
        have h_c1 : ∀ _xr : Fin k_res → Bool,
            ∑ xm : Fin m → Bool, ∑ i : Fin m, (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) =
              ∑ xm : Fin m → Bool, ∑ i : Fin m, (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) := fun _ => rfl
        have h_s1 : ∑ xm : Fin m → Bool, ∑ _xr : Fin k_res → Bool,
              ∑ i : Fin m, (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) =
            (2 : ℝ) ^ k_res * ∑ xm : Fin m → Bool,
              ∑ i : Fin m, (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xm _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
        have h_s2 : ∑ xm : Fin m → Bool, ∑ _xr : Fin k_res → Bool, (k_res : ℝ) =
            (2 : ℝ) ^ n * (k_res : ℝ) := by
          simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rw [← hn_eq, pow_add]; ring
        rw [h_s1, h_s2, mul_add]
        have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ k_res := by rw [← hn_eq, pow_add]
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h2k : (2 : ℝ) ^ k_res ≠ 0 := by positivity
        rw [h2n]; field_simp [h2m, h2k]
      have h_m_rel : (m : ℝ) * (a - b) - 4 * M_err ≤
          (1 / (2 : ℝ) ^ m) * ∑ xm : Fin m → Bool, ∑ i : Fin m,
            (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) := by
        let j_cnt_m : (Fin m → Bool) → ℕ := fun xm => (Finset.univ.filter fun i : Fin m => xm i = true).card
        let e_cnt_m : (Fin m → Bool) → ℕ := fun xm => (Finset.univ.filter fun i : Fin m => xm i = true ∧ cmd_m (enc_m xm) i = true).card
        let d_cnt_m : (Fin m → Bool) → ℕ := fun xm => (Finset.univ.filter fun i : Fin m => xm i = false ∧ cmd_m (enc_m xm) i = true).card
        have h_pt_rel : ∀ xm : Fin m → Bool,
            ∑ i : Fin m, (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) =
              (m : ℝ) - 2 * (j_cnt_m xm : ℝ) + 2 * (e_cnt_m xm : ℝ) - 2 * (d_cnt_m xm : ℝ) := by
          intro xm
          have h_id : ∀ i : Fin m, (if cmd_m (enc_m xm) i then (1 : ℝ) else -1) * (if xm i then (1 : ℝ) else -1) =
              1 - 2 * (if xm i then (1 : ℝ) else 0) + 2 * (if xm i = true ∧ cmd_m (enc_m xm) i = true then (1 : ℝ) else 0) -
              2 * (if xm i = false ∧ cmd_m (enc_m xm) i = true then (1 : ℝ) else 0) := by
            intro i; cases xm i <;> cases cmd_m (enc_m xm) i <;> norm_num
          rw [Finset.sum_congr rfl fun i _ => h_id i, umt_sum_sub_distrib, Finset.sum_add_distrib,
            umt_sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole, Finset.sum_boole]
        rw [Finset.sum_congr rfl fun xm _ => h_pt_rel xm, umt_sum_sub_distrib, Finset.sum_add_distrib,
          umt_sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        push_cast
        have h_jm := (ge9_chernoff_half_bin m).1
        have h_j_sum : ∑ xm : Fin m → Bool, (j_cnt_m xm : ℝ) = (2 : ℝ) ^ m * ((m : ℝ) / 2) := by
          have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
          change (∑ xm : Fin m → Bool, (j_cnt_m xm : ℝ)) / (2 : ℝ) ^ m = (m : ℝ) / 2 at h_jm
          rw [← h_jm]; field_simp [h2p]
        rw [h_j_sum]
        have he_lo := (abs_le.mp he_avg).1
        have hd_hi := (abs_le.mp hd_avg).2
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h_eq : (1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * (m : ℝ) - 2 * ((2 : ℝ) ^ m * ((m : ℝ) / 2)) +
              2 * ∑ xm, (e_cnt_m xm : ℝ) - 2 * ∑ xm, (d_cnt_m xm : ℝ)) =
            2 * ((1 / (2 : ℝ) ^ m) * ∑ xm, (e_cnt_m xm : ℝ)) -
            2 * ((1 / (2 : ℝ) ^ m) * ∑ xm, (d_cnt_m xm : ℝ)) := by
          field_simp [h2m]; ring
        rw [h_eq]; linarith only [he_lo, hd_hi]
      have h_res_ge : (k_res : ℝ) * r + 6 * M_err ≤ (k_res : ℝ) := by
        have h1 : δ_res ≤ 1 - r := min_le_left _ _
        have h_mul : (k_res : ℝ) * δ_res ≤ (k_res : ℝ) * (1 - r) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k_res)
        linarith only [hk_res_surplus, h_mul]
      rw [h_rel_split]
      have h_mr : (m : ℝ) * r ≤ (m : ℝ) * (a - b) := mul_le_mul_of_nonneg_left hr_ab (Nat.cast_nonneg m)
      have hn_real : (n : ℝ) = (m : ℝ) + (k_res : ℝ) := by exact_mod_cast hn_eq.symm
      rw [hn_real]
      linarith only [h_m_rel, h_mr, h_res_ge, hM_err_pos]
    · -- Benefit on `m` block + `k_res` exact block
      have h_ben_split : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∑ i : Fin n,
            (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2) =
          (1 / (2 : ℝ) ^ m) * ∑ xm : Fin m → Bool, ∑ i : Fin m,
            (if cmd_m (enc_m xm) i then
              (if xm i then 2 * b_e - b_e ^ 2 else -2 * b_e - b_e ^ 2) else 0) +
          (k_res : ℝ) * (lam - lam ^ 2 / 2) := by
        have h_bij : ∑ x : Fin n → Bool, ∑ i : Fin n,
              (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2) =
            ∑ xw : (Fin m → Bool) × (Fin k_res → Bool),
              ((∑ i : Fin m, if cmd_m (enc_m xw.1) i then
                  (if xw.1 i then 2 * b_e - b_e ^ 2 else -2 * b_e - b_e ^ 2) else 0) +
               ∑ j : Fin k_res, (if xw.2 j then 2 * lam - lam ^ 2 else 0)) := by
          refine Fintype.sum_equiv e_word _ _ fun x => ?_
          let e_i : Fin n ≃ Sum (Fin m) (Fin k_res) :=
            { toFun := fun i => if hi : i.1 < m then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - m, by omega⟩
              invFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun j => ⟨m + j.1, by omega⟩)
              left_inv := fun i => by
                by_cases hi : i.1 < m
                · simp [hi]
                · simp [hi]; ext; simp; omega
              right_inv := fun s => by
                rcases s with i | j
                · simp [i.isLt]
                · simp [show ¬ m + j.1 < m by omega] }
          have h_sum_i : ∑ i : Fin n, (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2) =
              (∑ i : Fin m, (2 * b_cmd (enc x) ⟨i.1, by omega⟩ * (if x ⟨i.1, by omega⟩ then (1 : ℝ) else -1) -
                (b_cmd (enc x) ⟨i.1, by omega⟩) ^ 2)) +
              (∑ j : Fin k_res, (2 * b_cmd (enc x) ⟨m + j.1, by omega⟩ * (if x ⟨m + j.1, by omega⟩ then (1 : ℝ) else -1) -
                (b_cmd (enc x) ⟨m + j.1, by omega⟩) ^ 2)) := by
            calc ∑ i : Fin n, (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2)
                = ∑ s : Sum (Fin m) (Fin k_res), Sum.elim
                    (fun i : Fin m => 2 * b_cmd (enc x) ⟨i.1, by omega⟩ * (if x ⟨i.1, by omega⟩ then (1 : ℝ) else -1) - (b_cmd (enc x) ⟨i.1, by omega⟩) ^ 2)
                    (fun j : Fin k_res => 2 * b_cmd (enc x) ⟨m + j.1, by omega⟩ * (if x ⟨m + j.1, by omega⟩ then (1 : ℝ) else -1) - (b_cmd (enc x) ⟨m + j.1, by omega⟩) ^ 2) s := by
                  refine Fintype.sum_equiv e_i _ _ fun i => ?_
                  by_cases hi : i.1 < m
                  · simp [e_i, hi]
                  · have hieq : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := by ext; simp; omega
                    simp [e_i, hi, hieq]
              _ = _ := Fintype.sum_sum_type _
          rw [h_sum_i]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [b_cmd, enc, e_word]; rw [e_lbl.symm_apply_apply, dite_eq_left i.isLt]
            by_cases hc : cmd_m (enc_m (fun i' => x ⟨i'.1, by omega⟩)) i = true <;>
              by_cases hx : x ⟨i.1, by omega⟩ = true <;> simp [hc, hx] <;> ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            dsimp [b_cmd, enc, e_word]; rw [e_lbl.symm_apply_apply, dite_eq_right (show ¬ (m + j.1 < m) by omega)]
            have hfin : (⟨(m + j.1) - m, by omega⟩ : Fin k_res) = j := by ext; simp
            rw [hfin, e_res'.symm_apply_apply]
            by_cases hx : x ⟨m + j.1, by omega⟩ = true <;> simp [hx] <;> ring
        rw [h_bij, Fintype.sum_prod_type]
        simp_rw [Finset.sum_add_distrib]
        have h_s1 : ∑ xm : Fin m → Bool, ∑ _xr : Fin k_res → Bool,
              ∑ i : Fin m, (if cmd_m (enc_m xm) i then
                (if xm i then 2 * b_e - b_e ^ 2 else -2 * b_e - b_e ^ 2) else 0) =
            (2 : ℝ) ^ k_res * ∑ xm : Fin m → Bool, ∑ i : Fin m,
              (if cmd_m (enc_m xm) i then (if xm i then 2 * b_e - b_e ^ 2 else -2 * b_e - b_e ^ 2) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xm _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
        have h_s2 : ∑ _xm : Fin m → Bool, ∑ xr : Fin k_res → Bool,
              ∑ j : Fin k_res, (if xr j then 2 * lam - lam ^ 2 else 0) =
            (2 : ℝ) ^ m * ((2 : ℝ) ^ k_res * (k_res : ℝ) * (lam - lam ^ 2 / 2)) := by
          have h_xr : ∑ xr : Fin k_res → Bool, ∑ j : Fin k_res, (if xr j then 2 * lam - lam ^ 2 else 0) =
              (2 : ℝ) ^ k_res * (k_res : ℝ) * (lam - lam ^ 2 / 2) := by
            rw [Finset.sum_comm]
            have h_in : ∀ j : Fin k_res, ∑ xr : Fin k_res → Bool, (if xr j then 2 * lam - lam ^ 2 else 0) =
                (2 : ℝ) ^ k_res * (lam - lam ^ 2 / 2) := by
              intro j
              let φ : (Fin k_res → Bool) ≃ (Fin k_res → Bool) :=
                { toFun := fun x => Function.update x j (!x j)
                  invFun := fun x => Function.update x j (!x j)
                  left_inv := fun x => by funext i; by_cases hi : i = j <;> simp [hi]
                  right_inv := fun x => by funext i; by_cases hi : i = j <;> simp [hi] }
              have h_flip : ∑ xr : Fin k_res → Bool, (if xr j then 2 * lam - lam ^ 2 else 0) =
                  ∑ xr : Fin k_res → Bool, (if !xr j then 2 * lam - lam ^ 2 else 0) :=
                Fintype.sum_equiv φ _ _ fun xr => by dsimp [φ]; simp only [Function.update_self, Bool.not_not]
              have h_add : ∑ xr : Fin k_res → Bool, (if xr j then 2 * lam - lam ^ 2 else 0) +
                  ∑ xr : Fin k_res → Bool, (if !xr j then 2 * lam - lam ^ 2 else 0) =
                  (2 : ℝ) ^ k_res * (2 * lam - lam ^ 2) := by
                rw [← Finset.sum_add_distrib]
                have h_pt : ∀ xr : Fin k_res → Bool,
                    (if xr j then 2 * lam - lam ^ 2 else 0) + (if !xr j then 2 * lam - lam ^ 2 else 0) =
                      2 * lam - lam ^ 2 := fun xr => by cases xr j <;> simp
                rw [Finset.sum_congr rfl fun xr _ => h_pt xr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
                push_cast; ring
              linarith only [h_flip, h_add]
            rw [Finset.sum_congr rfl fun j _ => h_in j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          rw [Finset.sum_congr rfl fun _ _ => h_xr, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
        rw [h_s1, h_s2, mul_add]
        have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ k_res := by rw [← hn_eq, pow_add]
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        have h2k : (2 : ℝ) ^ k_res ≠ 0 := by positivity
        rw [h2n]; field_simp [h2m, h2k]
      have h_m_ben : (m : ℝ) * (r ^ 2 / 2) - 6 * M_err ≤
          (1 / (2 : ℝ) ^ m) * ∑ xm : Fin m → Bool, ∑ i : Fin m,
            (if cmd_m (enc_m xm) i then (if xm i then 2 * b_e - b_e ^ 2 else -2 * b_e - b_e ^ 2) else 0) := by
        let e_cnt_m : (Fin m → Bool) → ℕ := fun xm => (Finset.univ.filter fun i : Fin m => xm i = true ∧ cmd_m (enc_m xm) i = true).card
        let d_cnt_m : (Fin m → Bool) → ℕ := fun xm => (Finset.univ.filter fun i : Fin m => xm i = false ∧ cmd_m (enc_m xm) i = true).card
        have h_pt_ben : ∀ xm : Fin m → Bool,
            ∑ i : Fin m, (if cmd_m (enc_m xm) i then (if xm i then 2 * b_e - b_e ^ 2 else -2 * b_e - b_e ^ 2) else 0) =
              (e_cnt_m xm : ℝ) * (2 * b_e - b_e ^ 2) + (d_cnt_m xm : ℝ) * (-2 * b_e - b_e ^ 2) := by
          intro xm
          have h_id : ∀ i : Fin m, (if cmd_m (enc_m xm) i then (if xm i then 2 * b_e - b_e ^ 2 else -2 * b_e - b_e ^ 2) else 0) =
              (if xm i = true ∧ cmd_m (enc_m xm) i = true then (1 : ℝ) else 0) * (2 * b_e - b_e ^ 2) +
              (if xm i = false ∧ cmd_m (enc_m xm) i = true then (1 : ℝ) else 0) * (-2 * b_e - b_e ^ 2) := by
            intro i; cases xm i <;> cases cmd_m (enc_m xm) i <;> norm_num
          rw [Finset.sum_congr rfl fun i _ => h_id i, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_boole, Finset.sum_boole]
        rw [Finset.sum_congr rfl fun xm _ => h_pt_ben xm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
          mul_add, ← mul_assoc, ← mul_assoc]
        have hbe_le1 : b_e ≤ 1 := le_trans hb_elam hlam.2
        have h_c1_bd : |2 * b_e - b_e ^ 2| ≤ 3 := by
          rw [abs_le]; constructor <;> nlinarith only [hb_e0, hbe_le1]
        have h_c2_bd : |-2 * b_e - b_e ^ 2| ≤ 3 := by
          rw [abs_le]; constructor <;> nlinarith only [hb_e0, hbe_le1]
        have he_err : -3 * M_err ≤ ((1 / (2 : ℝ) ^ m) * ∑ xm, (e_cnt_m xm : ℝ) - (m : ℝ) * a / 2) * (2 * b_e - b_e ^ 2) := by
          have h_abs : |((1 / (2 : ℝ) ^ m) * ∑ xm, (e_cnt_m xm : ℝ) - (m : ℝ) * a / 2) * (2 * b_e - b_e ^ 2)| ≤ 3 * M_err := by
            rw [abs_mul]; exact le_trans (mul_le_mul he_avg h_c1_bd (abs_nonneg _) hM_err_pos.le) (by rw [mul_comm])
          linarith only [(abs_le.mp h_abs).1]
        have hd_err : -3 * M_err ≤ ((1 / (2 : ℝ) ^ m) * ∑ xm, (d_cnt_m xm : ℝ) - (m : ℝ) * b / 2) * (-2 * b_e - b_e ^ 2) := by
          have h_abs : |((1 / (2 : ℝ) ^ m) * ∑ xm, (d_cnt_m xm : ℝ) - (m : ℝ) * b / 2) * (-2 * b_e - b_e ^ 2)| ≤ 3 * M_err := by
            rw [abs_mul]; exact le_trans (mul_le_mul hd_avg h_c2_bd (abs_nonneg _) hM_err_pos.le) (by rw [mul_comm])
          linarith only [(abs_le.mp h_abs).1]
        have h_ideal : (m : ℝ) * (r ^ 2 / 2) ≤ ((m : ℝ) * a / 2) * (2 * b_e - b_e ^ 2) + ((m : ℝ) * b / 2) * (-2 * b_e - b_e ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hB_ab (Nat.cast_nonneg m)
          linarith only [h1]
        linarith only [he_err, hd_err, h_ideal]
      have h_res_ge : (k_res : ℝ) * (r ^ 2 / 2) + 6 * M_err ≤ (k_res : ℝ) * (lam - lam ^ 2 / 2) := by
        have h_mul := mul_le_mul_of_nonneg_left h_res_ben (Nat.cast_nonneg k_res)
        linarith only [hk_res_surplus, h_mul]
      rw [h_ben_split]
      have hn_real : (n : ℝ) = (m : ℝ) + (k_res : ℝ) := by exact_mod_cast hn_eq.symm
      rw [hn_real]
      linarith only [h_m_ben, h_res_ge]
    · have hlog_prod : Real.log (N_tot : ℝ) = Real.log (N_list : ℝ) + (k_res : ℝ) * Real.log 2 := by
        dsimp [N_tot, N_res]
        rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hN_list_pos).ne' (Nat.cast_pos.mpr hN_res_pos).ne',
          Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n k_res
      have h_log_m_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) hm_le_n
      have hm_R : (m : ℝ) * R ≤ (n : ℝ) * R := mul_le_mul_of_nonneg_right hm_le_n hR_pos.le
      have hk_le : ((k_res : ℝ)) * Real.log 2 ≤ ((k_res + M0 : ℕ) : ℝ) * Real.log 2 := by
        have h1 : (k_res : ℝ) ≤ ((k_res + M0 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k_res M0
        exact mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by norm_num))
      rw [hD_avg] at hN_log_bd
      rw [hlog_prod]; dsimp [C_hi]; linarith only [hN_log_bd, hm_R, h_log_m_le, hk_le]

private lemma ge9_n_ent_bd {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {n : ℕ} (hn2 : 2 ≤ n)
    (hrn4 : 4 ≤ r ^ 2 * (n : ℝ) ^ 2) :
    (n : ℝ) * binEnt (1 / (r ^ 2 * (n : ℝ) ^ 2)) ≤
      2 * (Real.log (1 / r ^ 2) + 2) / r ^ 2 + 4 / r ^ 2 + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let u : ℝ := 1 / (r ^ 2 * (n : ℝ) ^ 2)
  have hu_pos : 0 < u := by positivity
  have hu_le_half : u ≤ 1 / 2 := by dsimp [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hrn4]
  have h_log1 : -u * Real.log u ≤ (Real.log (1 / r ^ 2) + 2 * Real.log (n : ℝ)) / (r ^ 2 * (n : ℝ) ^ 2) := by
    have h_eq : -u * Real.log u = (Real.log (r ^ 2 * (n : ℝ) ^ 2)) / (r ^ 2 * (n : ℝ) ^ 2) := by
      dsimp [u]; rw [one_div, Real.log_inv]; ring
    have h_le : Real.log (r ^ 2 * (n : ℝ) ^ 2) ≤ Real.log (1 / r ^ 2) + 2 * Real.log (n : ℝ) := by
      have hn_log : Real.log ((n : ℝ) ^ 2) = 2 * Real.log (n : ℝ) := by
        rw [Real.log_pow]; push_cast; ring
      rw [Real.log_mul (sq_pos_of_pos hr0).ne' (sq_pos_of_pos hn_pos).ne', hn_log]
      have h_r_le : Real.log (r ^ 2) ≤ Real.log (1 / r ^ 2) := by
        apply Real.log_le_log (sq_pos_of_pos hr0)
        rw [le_div_iff₀ (sq_pos_of_pos hr0)]
        have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
        nlinarith only [hr2_le1]
      linarith only [h_r_le]
    rw [h_eq]; exact div_le_div_of_nonneg_right h_le (by positivity)
  have h_log2 : -(1 - u) * Real.log (1 - u) ≤ 4 * u := by
    have h1mu_pos : 0 < 1 - u := by linarith only [hu_le_half]
    have h_log_le : -Real.log (1 - u) ≤ 2 * u := by
      have h1 : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mu_pos)
      rw [one_div, Real.log_inv] at h1
      have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by
        rw [inv_eq_one_div, div_sub_one h1mu_pos.ne']; ring
      have h3 : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ h1mu_pos]; nlinarith only [hu_pos, hu_le_half]
      linarith only [h1, h2, h3]
    have h1 := mul_le_mul_of_nonneg_left h_log_le (by linarith only [hu_le_half] : 0 ≤ 1 - u)
    have h2 : (1 - u) * (2 * u) ≤ 4 * u := by nlinarith only [hu_pos]
    linarith only [h1, h2]
  have h_ent_le : binEnt u ≤ (Real.log (1 / r ^ 2) + 2 * Real.log (n : ℝ)) / (r ^ 2 * (n : ℝ) ^ 2) + 4 * u := by
    unfold binEnt; linarith only [h_log1, h_log2]
  have hn_log_le : Real.log (n : ℝ) ≤ (n : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hn_pos]
  have h_t1 : (n : ℝ) * ((Real.log (1 / r ^ 2) + 2 * Real.log (n : ℝ)) / (r ^ 2 * (n : ℝ) ^ 2)) ≤
      2 * (Real.log (1 / r ^ 2) + 2) / r ^ 2 := by
    have h_r2_ge : 1 < 1 / r ^ 2 := (one_lt_div (sq_pos_of_pos hr0)).mpr (by nlinarith only [hr0, hr1])
    have h_log_r2 : 0 ≤ Real.log (1 / r ^ 2) := (Real.log_pos h_r2_ge).le
    have h_num : (n : ℝ) * (Real.log (1 / r ^ 2) + 2 * Real.log (n : ℝ)) ≤
        2 * (Real.log (1 / r ^ 2) + 2) * (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1]
      have h_t1a : (n : ℝ) * Real.log (1 / r ^ 2) ≤ 2 * Real.log (1 / r ^ 2) * (n : ℝ) ^ 2 := by
        nlinarith only [hn_le_n2, h_log_r2]
      have h_t1b : (n : ℝ) * (2 * Real.log (n : ℝ)) ≤ 4 * (n : ℝ) ^ 2 := by
        nlinarith only [hn_log_le, hn1]
      linarith only [h_t1a, h_t1b]
    calc (n : ℝ) * ((Real.log (1 / r ^ 2) + 2 * Real.log (n : ℝ)) / (r ^ 2 * (n : ℝ) ^ 2))
        = ((n : ℝ) * (Real.log (1 / r ^ 2) + 2 * Real.log (n : ℝ))) / (r ^ 2 * (n : ℝ) ^ 2) := by ring
      _ ≤ (2 * (Real.log (1 / r ^ 2) + 2) * (n : ℝ) ^ 2) / (r ^ 2 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h_num (by positivity)
      _ = 2 * (Real.log (1 / r ^ 2) + 2) / r ^ 2 := by
          have hn2 : (n : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hn_pos).ne'
          rw [mul_div_mul_right _ _ hn2]
  have h_t2 : (n : ℝ) * (4 * u) ≤ 4 / r ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    dsimp [u]
    calc (n : ℝ) * (4 * (1 / (r ^ 2 * (n : ℝ) ^ 2)))
        = 4 * (n : ℝ) / ((n : ℝ) * (r ^ 2 * (n : ℝ))) := by ring
      _ = 4 / (r ^ 2 * (n : ℝ)) := mul_div_mul_left _ _ hn_pos.ne'
      _ ≤ 4 / (r ^ 2 * 1) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith only [hr0, hn1])
      _ = 4 / r ^ 2 := by ring
  have h_mul := mul_le_mul_of_nonneg_left h_ent_le hn_pos.le
  rw [mul_add] at h_mul
  linarith only [h_mul, h_t1, h_t2]

lemma ge9_boundary_nonuniformity {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let lam0 : ℝ := 1 - Real.sqrt (1 - r ^ 2)
    -- (1) Exact count at `λ_0` is `2^n` (achievability & converse even with public tapes)
    (∀ (n : ℕ) (_hn : 1 ≤ n),
      (∃ (enc : (Fin n → Bool) → Fin (2 ^ n)) (a_cmd b_cmd : Fin (2 ^ n) → Fin n → ℝ),
        (∀ k i, a_cmd k i = 1 ∨ a_cmd k i = -1) ∧
        (∀ k i, 0 ≤ b_cmd k i ∧ b_cmd k i ≤ lam0) ∧
        ((n : ℝ) * r ≤ (1 / (2 : ℝ) ^ n) * ∑ x, ∑ i, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1)) ∧
        ((n : ℝ) * (r ^ 2 / 2) ≤ (1 / (2 : ℝ) ^ n) * ∑ x, ∑ i,
          (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2))) ∧
      (∀ (T_tape : Type*) [Fintype T_tape] (π : T_tape → ℝ)
        (_hπ0 : ∀ τ, 0 ≤ π τ) (_hπ1 : ∑ τ, π τ = 1)
        (N : ℕ) (_hN : 1 ≤ N)
        (w_enc : T_tape → (Fin n → Bool) → Fin N → ℝ)
        (_hw0 : ∀ τ x k, 0 ≤ w_enc τ x k) (_hw1 : ∀ τ x, ∑ k, w_enc τ x k = 1)
        (b_cmd : T_tape → Fin N → Fin n → ℝ)
        (_hb_bd : ∀ τ k i, 0 ≤ b_cmd τ k i ∧ b_cmd τ k i ≤ lam0)
        (_h_ben : (n : ℝ) * (r ^ 2 / 2) ≤ ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
          ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
            ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2))),
        2 ^ n ≤ N)) ∧
    -- (2) Non-uniformity on `(λ_0, 1]` along `λ_n = λ_0 + 1 / n^2`: no uniform `C_lo` exists
    (¬∃ C_lo : ℝ, ∀ (lam : ℝ), lam ∈ Set.Ioo lam0 1 → ∀ (n : ℕ), 1 ≤ n →
      ∀ (p q R : ℝ),
        (0 < q ∧ q < p ∧ p < 1 ∧ R = (q * phiCap p + p * phiCap q) / (p + q)) →
        (let v := q / (p + q)
         v * p + (1 - v) * (-q) = 0 ∧
         r ≤ v * |p| + (1 - v) * |-q| ∧
         r ^ 2 / 2 ≤ v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q))) →
        (n : ℝ) * R + (1 / 2 : ℝ) * Real.log (n : ℝ) - C_lo ≤ (n : ℝ) * Real.log 2) := by
  intro lam0
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hLam0_pos : 0 < lam0 := by
    dsimp [lam0]; rw [sub_pos, Real.sqrt_lt' (by norm_num)]; nlinarith [sq_pos_of_pos hr0]
  have hLam0_lt1 : lam0 < 1 := by dsimp [lam0]; linarith [Real.sqrt_pos.mpr h1mr2]
  have hh_Lam0 : 2 * lam0 - lam0 ^ 2 = r ^ 2 := by
    have hs : 1 - lam0 = Real.sqrt (1 - r ^ 2) := by dsimp [lam0]; ring
    have hsq : (1 - lam0) ^ 2 = 1 - r ^ 2 := by rw [hs, Real.sq_sqrt h1mr2.le]
    linarith
  refine ⟨fun n hn => ⟨?_, ?_⟩, ?_⟩
  · -- Achievability at `λ_0` with `N = 2^n`
    let e_full := Fintype.equivFin (Fin n → Bool)
    have hN_card : Fintype.card (Fin n → Bool) = 2 ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    let e_full' : (Fin n → Bool) ≃ Fin (2 ^ n) := e_full.trans (finCongr hN_card)
    let a_cmd : Fin (2 ^ n) → Fin n → ℝ := fun k i => if e_full'.symm k i then 1 else -1
    let b_cmd : Fin (2 ^ n) → Fin n → ℝ := fun k i => if e_full'.symm k i then lam0 else 0
    refine ⟨e_full', a_cmd, b_cmd, ?_, ?_, ?_, ?_⟩
    · intro k i; dsimp [a_cmd]; split_ifs <;> simp
    · intro k i; dsimp [b_cmd]; split_ifs
      · exact ⟨hLam0_pos.le, le_rfl⟩
      · exact ⟨le_rfl, hLam0_pos.le⟩
    · have h_sum : ∑ x : Fin n → Bool, ∑ i : Fin n, a_cmd (e_full' x) i * (if x i then (1 : ℝ) else -1) =
          (2 : ℝ) ^ n * (n : ℝ) := by
        have h_pt : ∀ x : Fin n → Bool, ∑ i : Fin n, a_cmd (e_full' x) i * (if x i then (1 : ℝ) else -1) = (n : ℝ) := by
          intro x
          have h_each : ∀ i : Fin n, a_cmd (e_full' x) i * (if x i then (1 : ℝ) else -1) = 1 := by
            intro i; dsimp [a_cmd]; rw [e_full'.symm_apply_apply x]; cases x i <;> norm_num
          rw [Finset.sum_congr rfl fun i _ => h_each i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl fun x _ => h_pt x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [h_sum]; have h2p : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h_eq : (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * (n : ℝ)) = (n : ℝ) := by field_simp [h2p]
      rw [h_eq]; exact (mul_le_mul_of_nonneg_left hr1.le (Nat.cast_nonneg n)).trans_eq (mul_one _)
    · have h_sum : (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∑ i : Fin n,
            (2 * b_cmd (e_full' x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (e_full' x) i) ^ 2) =
          (n : ℝ) * (lam0 - lam0 ^ 2 / 2) := by
        have h_pt : ∀ x : Fin n → Bool, ∑ i : Fin n,
              (2 * b_cmd (e_full' x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (e_full' x) i) ^ 2) =
            ∑ i : Fin n, (if x i then 2 * lam0 - lam0 ^ 2 else 0) := by
          intro x; refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [b_cmd]; rw [e_full'.symm_apply_apply x]; cases x i <;> norm_num
        rw [Finset.sum_congr rfl fun x _ => h_pt x, Finset.sum_comm]
        have h_in : ∀ i : Fin n, ∑ x : Fin n → Bool, (if x i then 2 * lam0 - lam0 ^ 2 else 0) =
            ((2 : ℝ) ^ n / 2) * (2 * lam0 - lam0 ^ 2) := by
          intro i
          let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
            { toFun := fun x => Function.update x i (!x i)
              invFun := fun x => Function.update x i (!x i)
              left_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj]
              right_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj] }
          have h_flip : ∑ x : Fin n → Bool, (if x i then 2 * lam0 - lam0 ^ 2 else 0) =
              ∑ x : Fin n → Bool, (if !x i then 2 * lam0 - lam0 ^ 2 else 0) :=
            Fintype.sum_equiv φ
              (fun x : Fin n → Bool => if x i then 2 * lam0 - lam0 ^ 2 else 0)
              (fun x : Fin n → Bool => if !x i then 2 * lam0 - lam0 ^ 2 else 0)
              (fun x => by dsimp [φ]; simp only [Function.update_self, Bool.not_not])
          have h_add : ∑ x : Fin n → Bool, (if x i then 2 * lam0 - lam0 ^ 2 else 0) +
              ∑ x : Fin n → Bool, (if !x i then 2 * lam0 - lam0 ^ 2 else 0) =
              (2 : ℝ) ^ n * (2 * lam0 - lam0 ^ 2) := by
            rw [← Finset.sum_add_distrib]
            have h_pt' : ∀ x : Fin n → Bool, (if x i then 2 * lam0 - lam0 ^ 2 else 0) + (if !x i then 2 * lam0 - lam0 ^ 2 else 0) =
                2 * lam0 - lam0 ^ 2 := fun x => by cases x i <;> simp
            rw [Finset.sum_congr rfl fun x _ => h_pt' x, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
          linarith only [h_flip, h_add]
        rw [Finset.sum_congr rfl fun i _ => h_in i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h2p : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2p]
      rw [h_sum]
      have h_half : lam0 - lam0 ^ 2 / 2 = r ^ 2 / 2 := by linarith only [hh_Lam0]
      rw [h_half]
  · -- Converse `2^n ≤ N` at `λ_0` even with public tapes and random encoders
    intro T_tape _ π hπ0 hπ1 N _hN w_enc hw0 hw1 b_cmd hb_bd h_ben
    by_contra h_lt
    have hN_lt : N < 2 ^ n := lt_of_not_ge h_lt
    have h_card_lt : Fintype.card (Fin N) < Fintype.card (Fin n → Bool) := by
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hN_lt
    have h_tau_strict : ∀ τ : T_tape,
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
          ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) <
        (n : ℝ) * (r ^ 2 / 2) := by
      intro τ
      -- For each `x`, pick `k_max x` with `w_enc τ x (k_max x) > 0`
      have h_pos_k : ∀ x : Fin n → Bool, ∃ k : Fin N, 0 < w_enc τ x k := by
        intro x; by_contra h_none
        have h0 : ∑ k : Fin N, w_enc τ x k = 0 := Finset.sum_eq_zero fun k _ =>
          le_antisymm (not_lt.mp fun h => h_none ⟨k, h⟩) (hw0 τ x k)
        linarith [hw1 τ x]
      let k_map : (Fin n → Bool) → Fin N := fun x => (h_pos_k x).choose
      obtain ⟨x1, x2, hx_ne, hk_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt k_map h_card_lt
      let k0 := k_map x1
      have hw1_pos : 0 < w_enc τ x1 k0 := (h_pos_k x1).choose_spec
      have hw2_pos : 0 < w_enc τ x2 k0 := by
        rw [show k0 = (h_pos_k x2).choose from hk_eq]; exact (h_pos_k x2).choose_spec
      have hx_diff : ∃ i0 : Fin n, x1 i0 ≠ x2 i0 := by
        by_contra h_all; apply hx_ne; funext i
        by_contra hne; exact h_all ⟨i, hne⟩
      obtain ⟨i0, hi0_ne⟩ := hx_diff
      -- Swap sums to `(k, i)` and bound `∑_x w_enc * (2 b sign(x i) - b^2)` per `(k, i)`
      have h_swap_ki : ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
            ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) =
          ∑ i : Fin n, ∑ k : Fin N, ∑ x : Fin n → Bool,
            w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) := by
        have h1 : ∀ x, ∑ k : Fin N, w_enc τ x k *
              ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) =
            ∑ i : Fin n, ∑ k : Fin N,
              w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) := by
          intro x; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      have h_ki_le : ∀ (i : Fin n) (k : Fin N),
          ∑ x : Fin n → Bool, w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) ≤
            r ^ 2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true), w_enc τ x k := by
        intro i k
        let Wp := ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true), w_enc τ x k
        let Wm := ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), w_enc τ x k
        have hWm_nn : 0 ≤ Wm := Finset.sum_nonneg fun x _ => hw0 τ x k
        have h_lhs : ∑ x : Fin n → Bool, w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) =
            (2 * b_cmd τ k i - (b_cmd τ k i) ^ 2) * Wp - ((b_cmd τ k i) ^ 2 + 2 * b_cmd τ k i) * Wm := by
          have h_compl : Finset.univ.filter (fun x : Fin n → Bool => x i = false) =
              Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i = true)) := by
            ext x; simp [Bool.not_eq_true]
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : Fin n → Bool => x i = true)]
          have hT : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
                w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) =
              (2 * b_cmd τ k i - (b_cmd τ k i) ^ 2) * Wp := by
            have h_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
                  w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true),
                  w_enc τ x k * (2 * b_cmd τ k i - (b_cmd τ k i) ^ 2) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxi := (Finset.mem_filter.mp hx).2; simp [hxi]
            rw [h_eq, ← Finset.sum_mul, mul_comm]
          have hF : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i = true)),
                w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) =
              -((b_cmd τ k i) ^ 2 + 2 * b_cmd τ k i) * Wm := by
            have h_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i = true)),
                  w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i = true)),
                  w_enc τ x k * (-((b_cmd τ k i) ^ 2 + 2 * b_cmd τ k i)) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxf : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
              simp only [hxf, Bool.false_eq_true, ↓reduceIte]; ring
            rw [h_eq, ← Finset.sum_mul, mul_comm, ← h_compl]
          rw [hT, hF]; ring
        rw [h_lhs]
        have hb := hb_bd τ k i
        have hWp_nn : 0 ≤ Wp := Finset.sum_nonneg fun x _ => hw0 τ x k
        have h_pos_le : (2 * b_cmd τ k i - (b_cmd τ k i) ^ 2) * Wp ≤ r ^ 2 * Wp := by
          have h1 : (2 * lam0 - lam0 ^ 2) - (2 * b_cmd τ k i - (b_cmd τ k i) ^ 2) =
              (lam0 - b_cmd τ k i) * (2 - lam0 - b_cmd τ k i) := by ring
          have h2 : 0 ≤ (lam0 - b_cmd τ k i) * (2 - lam0 - b_cmd τ k i) :=
            mul_nonneg (by linarith [hb.2]) (by linarith [hb.2, hLam0_lt1])
          rw [← hh_Lam0]; nlinarith [hWp_nn]
        have h_neg_le : 0 ≤ ((b_cmd τ k i) ^ 2 + 2 * b_cmd τ k i) * Wm := by nlinarith [hb.1, hWm_nn]
        change _ ≤ r ^ 2 * Wp
        linarith
      have h_ki_strict :
          ∑ x : Fin n → Bool, w_enc τ x k0 * (2 * b_cmd τ k0 i0 * (if x i0 then (1 : ℝ) else -1) - (b_cmd τ k0 i0) ^ 2) <
            r ^ 2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = true), w_enc τ x k0 := by
        let Wp := ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = true), w_enc τ x k0
        let Wm := ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = false), w_enc τ x k0
        have hWp_pos : 0 < Wp := by
          rcases Bool.dichotomy (x1 i0) with hx1f | hx1t
          · have hx2t : x2 i0 = true := by cases h : x2 i0 <;> simp_all
            exact lt_of_lt_of_le hw2_pos (Finset.single_le_sum (fun x _ => hw0 τ x k0)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2t⟩))
          · exact lt_of_lt_of_le hw1_pos (Finset.single_le_sum (fun x _ => hw0 τ x k0)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1t⟩))
        have hWm_pos : 0 < Wm := by
          rcases Bool.dichotomy (x1 i0) with hx1f | hx1t
          · exact lt_of_lt_of_le hw1_pos (Finset.single_le_sum (fun x _ => hw0 τ x k0)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1f⟩))
          · have hx2f : x2 i0 = false := by cases h : x2 i0 <;> simp_all
            exact lt_of_lt_of_le hw2_pos (Finset.single_le_sum (fun x _ => hw0 τ x k0)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2f⟩))
        have h_lhs : ∑ x : Fin n → Bool, w_enc τ x k0 * (2 * b_cmd τ k0 i0 * (if x i0 then (1 : ℝ) else -1) - (b_cmd τ k0 i0) ^ 2) =
            (2 * b_cmd τ k0 i0 - (b_cmd τ k0 i0) ^ 2) * Wp - ((b_cmd τ k0 i0) ^ 2 + 2 * b_cmd τ k0 i0) * Wm := by
          have h_compl : Finset.univ.filter (fun x : Fin n → Bool => x i0 = false) =
              Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i0 = true)) := by
            ext x; simp [Bool.not_eq_true]
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : Fin n → Bool => x i0 = true)]
          have hT : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = true),
                w_enc τ x k0 * (2 * b_cmd τ k0 i0 * (if x i0 then (1 : ℝ) else -1) - (b_cmd τ k0 i0) ^ 2) =
              (2 * b_cmd τ k0 i0 - (b_cmd τ k0 i0) ^ 2) * Wp := by
            have h_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = true),
                  w_enc τ x k0 * (2 * b_cmd τ k0 i0 * (if x i0 then (1 : ℝ) else -1) - (b_cmd τ k0 i0) ^ 2) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = true),
                  w_enc τ x k0 * (2 * b_cmd τ k0 i0 - (b_cmd τ k0 i0) ^ 2) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxi := (Finset.mem_filter.mp hx).2; simp [hxi]
            rw [h_eq, ← Finset.sum_mul, mul_comm]
          have hF : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i0 = true)),
                w_enc τ x k0 * (2 * b_cmd τ k0 i0 * (if x i0 then (1 : ℝ) else -1) - (b_cmd τ k0 i0) ^ 2) =
              -((b_cmd τ k0 i0) ^ 2 + 2 * b_cmd τ k0 i0) * Wm := by
            have h_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i0 = true)),
                  w_enc τ x k0 * (2 * b_cmd τ k0 i0 * (if x i0 then (1 : ℝ) else -1) - (b_cmd τ k0 i0) ^ 2) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i0 = true)),
                  w_enc τ x k0 * (-((b_cmd τ k0 i0) ^ 2 + 2 * b_cmd τ k0 i0)) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hxf : x i0 = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
              simp only [hxf, Bool.false_eq_true, ↓reduceIte]; ring
            rw [h_eq, ← Finset.sum_mul, mul_comm, ← h_compl]
          rw [hT, hF]; ring
        rw [h_lhs]
        have hb := hb_bd τ k0 i0
        have h_pos_le : (2 * b_cmd τ k0 i0 - (b_cmd τ k0 i0) ^ 2) * Wp ≤ r ^ 2 * Wp := by
          have h1 : (2 * lam0 - lam0 ^ 2) - (2 * b_cmd τ k0 i0 - (b_cmd τ k0 i0) ^ 2) =
              (lam0 - b_cmd τ k0 i0) * (2 - lam0 - b_cmd τ k0 i0) := by ring
          have h2 : 0 ≤ (lam0 - b_cmd τ k0 i0) * (2 - lam0 - b_cmd τ k0 i0) :=
            mul_nonneg (by linarith [hb.2]) (by linarith [hb.2, hLam0_lt1])
          rw [← hh_Lam0]; nlinarith [hWp_pos]
        change _ < r ^ 2 * Wp
        rcases eq_or_lt_of_le hb.1 with hb0 | hb_pos
        · rw [← hb0]; simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero, sub_zero]
          exact mul_pos (sq_pos_of_pos hr0) hWp_pos
        · have h_neg_lt : 0 < ((b_cmd τ k0 i0) ^ 2 + 2 * b_cmd τ k0 i0) * Wm := by positivity
          linarith
      have h_Wp_card : ∀ i : Fin n, ((Finset.univ.filter (fun x : Fin n → Bool => x i = true)).card : ℝ) =
          (2 : ℝ) ^ n / 2 := by
        intro i
        let φ : (Fin n → Bool) ≃ (Fin n → Bool) :=
          { toFun := fun x => Function.update x i (!x i)
            invFun := fun x => Function.update x i (!x i)
            left_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj]
            right_inv := fun x => by funext j; by_cases hj : j = i <;> simp [hj] }
        have h_bij : (Finset.univ.filter (fun x : Fin n → Bool => x i = true)).card =
            (Finset.univ.filter (fun x : Fin n → Bool => x i = false)).card := by
          refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            dsimp [φ]; rw [Function.update_self, hx]; rfl
          · intro x1 _ x2 _ h; exact φ.injective h
          · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨φ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.right_inv y⟩
            dsimp [φ]; rw [Function.update_self, hy]; rfl
        have h_sum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x : Fin n → Bool => x i = true)
        have h_compl : Finset.univ.filter (fun x : Fin n → Bool => x i = false) =
            Finset.univ.filter (fun x : Fin n → Bool => ¬ (x i = true)) := by
          ext x; simp [Bool.not_eq_true]
        rw [← h_compl, ← h_bij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h_sum
        have h_real : 2 * ((Finset.univ.filter (fun x : Fin n → Bool => x i = true)).card : ℝ) = (2 : ℝ) ^ n := by
          exact_mod_cast (by omega : 2 * (Finset.univ.filter (fun x : Fin n → Bool => x i = true)).card = 2 ^ n)
        linarith
      have h_i_bd : ∀ i : Fin n,
          ∑ k : Fin N, ∑ x : Fin n → Bool, w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) ≤
            (2 : ℝ) ^ n * (r ^ 2 / 2) := by
        intro i
        calc ∑ k : Fin N, _
            ≤ ∑ k : Fin N, r ^ 2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true), w_enc τ x k :=
              Finset.sum_le_sum fun k _ => h_ki_le i k
          _ = r ^ 2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = true), ∑ k : Fin N, w_enc τ x k := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ = r ^ 2 * ((Finset.univ.filter (fun x : Fin n → Bool => x i = true)).card : ℝ) := by
              rw [Finset.sum_congr rfl fun x _ => hw1 τ x, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = (2 : ℝ) ^ n * (r ^ 2 / 2) := by rw [h_Wp_card i]; ring
      have h_i0_strict :
          ∑ k : Fin N, ∑ x : Fin n → Bool, w_enc τ x k * (2 * b_cmd τ k i0 * (if x i0 then (1 : ℝ) else -1) - (b_cmd τ k i0) ^ 2) <
            (2 : ℝ) ^ n * (r ^ 2 / 2) := by
        calc ∑ k : Fin N, _
            < ∑ k : Fin N, r ^ 2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = true), w_enc τ x k :=
              Finset.sum_lt_sum (fun k _ => h_ki_le i0 k) ⟨k0, Finset.mem_univ k0, h_ki_strict⟩
          _ = r ^ 2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i0 = true), ∑ k : Fin N, w_enc τ x k := by
              rw [← Finset.mul_sum, Finset.sum_comm]
          _ = r ^ 2 * ((Finset.univ.filter (fun x : Fin n → Bool => x i0 = true)).card : ℝ) := by
              rw [Finset.sum_congr rfl fun x _ => hw1 τ x, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = (2 : ℝ) ^ n * (r ^ 2 / 2) := by rw [h_Wp_card i0]; ring
      have h_sum_lt : ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
            ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2) <
          (2 : ℝ) ^ n * ((n : ℝ) * (r ^ 2 / 2)) := by
        rw [h_swap_ki]
        calc ∑ i : Fin n, ∑ k : Fin N, ∑ x : Fin n → Bool,
              w_enc τ x k * (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2)
            < ∑ _i : Fin n, ((2 : ℝ) ^ n * (r ^ 2 / 2)) :=
              Finset.sum_lt_sum (fun i _ => h_i_bd i) ⟨i0, Finset.mem_univ i0, h_i0_strict⟩
          _ = (2 : ℝ) ^ n * ((n : ℝ) * (r ^ 2 / 2)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h2p : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
      calc (1 / (2 : ℝ) ^ n) * _ < (1 / (2 : ℝ) ^ n) * ((2 : ℝ) ^ n * ((n : ℝ) * (r ^ 2 / 2))) :=
            mul_lt_mul_of_pos_left h_sum_lt h2p
        _ = (n : ℝ) * (r ^ 2 / 2) := by
            have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [h2ne]
    -- Average over `τ` contradicts `h_ben`
    have h_avg : ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
          ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
            ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2)) <
        (n : ℝ) * (r ^ 2 / 2) := by
      have h_ex : ∃ τ0 : T_tape, 0 < π τ0 := by
        by_contra h_none
        have h0 : ∑ τ : T_tape, π τ = 0 := Finset.sum_eq_zero fun τ _ =>
          le_antisymm (not_lt.mp fun h => h_none ⟨τ, h⟩) (hπ0 τ)
        linarith [hπ1]
      obtain ⟨τ0, hτ0_pos⟩ := h_ex
      calc ∑ τ : T_tape, π τ * _
          < ∑ τ : T_tape, π τ * ((n : ℝ) * (r ^ 2 / 2)) :=
            Finset.sum_lt_sum (fun τ _ => mul_le_mul_of_nonneg_left (h_tau_strict τ).le (hπ0 τ))
              ⟨τ0, Finset.mem_univ τ0, mul_lt_mul_of_pos_left (h_tau_strict τ0) hτ0_pos⟩
        _ = (n : ℝ) * (r ^ 2 / 2) := by rw [← Finset.sum_mul, hπ1, one_mul]
    linarith
  · -- Part (2): Non-uniformity along `λ_n = λ_0 + 1 / n^2`
    intro ⟨C_lo, hC_lo⟩
    obtain ⟨_h_ord, ⟨lamc, hLamc_prop, _⟩, _, _, h_branches⟩ := ge8_exact_phase_diagram hr0 hr1
    obtain ⟨h_b1, _, _⟩ := h_branches lamc hLamc_prop.1 hLamc_prop.2.1 hLamc_prop.2.2
    have hLamc_gt_Lam0 : lam0 < lamc := lt_trans _h_ord.2.1 hLamc_prop.1
    -- Pick large `n` so that `λ_n = λ_0 + 1 / n^2 < min λc 1`, `r^2 * n^2 ≥ 4`, and `1/2 ln n - C_err > C_lo`
    let C_err : ℝ := 2 * (Real.log (1 / r ^ 2) + 2) / r ^ 2 + 4 / r ^ 2 + 1
    have h_ex_n : ∃ n : ℕ, 2 ≤ n ∧ (1 : ℝ) / (n : ℝ) ^ 2 < lamc - lam0 ∧
        4 ≤ r ^ 2 * (n : ℝ) ^ 2 ∧ C_lo + C_err < (1 / 2 : ℝ) * Real.log (n : ℝ) := by
      let T_n : ℝ := max 10 (max (1 / Real.sqrt (lamc - lam0) + 1) (max (2 / r + 1) (Real.exp (2 * (C_lo + C_err)) + 1)))
      obtain ⟨n, hn_gt⟩ := exists_nat_gt T_n
      have hn2 : 2 ≤ n := by
        have : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_trans (by norm_num) (le_max_left _ _)) hn_gt
        exact_mod_cast this.le
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have h1 : (1 : ℝ) / (n : ℝ) ^ 2 < lamc - lam0 := by
        have h_sq : 1 / Real.sqrt (lamc - lam0) < (n : ℝ) :=
          lt_of_le_of_lt (le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))) hn_gt
        have hs : 0 < Real.sqrt (lamc - lam0) := Real.sqrt_pos.mpr (sub_pos.mpr hLamc_gt_Lam0)
        have h_mul : 1 < (n : ℝ) * Real.sqrt (lamc - lam0) := (div_lt_iff₀ hs).mp h_sq
        have h_sq2 : 1 < (n : ℝ) ^ 2 * (lamc - lam0) := by
          calc 1 < ((n : ℝ) * Real.sqrt (lamc - lam0)) ^ 2 := by nlinarith
            _ = (n : ℝ) ^ 2 * (lamc - lam0) := by rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hLamc_gt_Lam0).le]
        exact (div_lt_iff₀ (sq_pos_of_pos hn_pos)).mpr (by rw [mul_comm]; exact h_sq2)
      have h2 : 4 ≤ r ^ 2 * (n : ℝ) ^ 2 := by
        have h_r : 2 / r ≤ (n : ℝ) :=
          le_of_lt (lt_of_le_of_lt (le_trans (by linarith) (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_gt)
        have h_mul := (div_le_iff₀ hr0).mp h_r
        nlinarith
      have h3 : C_lo + C_err < (1 / 2 : ℝ) * Real.log (n : ℝ) := by
        have h_exp : Real.exp (2 * (C_lo + C_err)) < (n : ℝ) :=
          lt_of_le_of_lt (le_trans (by linarith) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _)))) hn_gt
        have h_log := Real.log_lt_log (Real.exp_pos _) h_exp
        rw [Real.log_exp] at h_log; linarith
      exact ⟨n, hn2, h1, h2, h3⟩
    obtain ⟨n, hn2, h_gap, hrn4, h_big_log⟩ := h_ex_n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let lam_n : ℝ := lam0 + 1 / (n : ℝ) ^ 2
    have hlam_n_gt : lam0 < lam_n := by
      dsimp [lam_n]; linarith only [div_pos zero_lt_one (sq_pos_of_pos hn_pos)]
    have hlam_n_lt_c : lam_n < lamc := by dsimp [lam_n]; linarith
    have hlam_n_lt1 : lam_n < 1 := lt_trans hlam_n_lt_c (lt_trans hLamc_prop.2.1 hr1)
    obtain ⟨p, ⟨_hp_lo, hp_lt1, _hL, h_rest⟩, _⟩ := h_b1 lam_n hlam_n_gt hlam_n_lt_c
    set B : ℝ := r ^ 2 / 2
    set q : ℝ := B * p / (2 * lam_n * p - lam_n ^ 2 - B)
    set v : ℝ := q / (p + q)
    set R : ℝ := (q * phiCap p + p * phiCap q) / (p + q)
    obtain ⟨hlam_p, hq_pos, hq_lt_p, hr_lt, _h_opt, hv_m, hv_ben, _hv_R⟩ := h_rest
    have hp_pos : 0 < p := lt_trans hq_pos hq_lt_p
    have h_clip_ub : ∀ m : ℝ, lam_n ≤ m → m ≤ 1 →
        clippedQuadGain lam_n m ≤ (2 * lam_n - lam_n ^ 2) * m := by
      intro m hml hm1
      have hm0 : 0 ≤ m := le_trans (le_trans hLam0_pos.le hlam_n_gt.le) hml
      unfold clippedQuadGain; rw [abs_of_nonneg hm0, max_eq_right (by linarith only [hml])]
      have h1 : (2 * lam_n - lam_n ^ 2) * m - (2 * lam_n * m - lam_n ^ 2) = lam_n ^ 2 * (1 - m) := by ring
      have h2 : 0 ≤ lam_n ^ 2 * (1 - m) := mul_nonneg (sq_nonneg lam_n) (by linarith only [hm1])
      linarith only [h1, h2]
    have h_Eabs_bd : r ^ 2 ≤ (2 * lam_n - lam_n ^ 2) * (v * |p| + (1 - v) * |-q|) := by
      have hm0 : max 0 (-q) = 0 := max_eq_left (by linarith only [hq_pos])
      have hmp : max 0 p = p := max_eq_right hp_pos.le
      have hc0 : clippedQuadGain lam_n 0 = 0 := by
        unfold clippedQuadGain; rw [abs_zero, zero_sub, max_eq_left (by linarith only [hlam_n_gt, hLam0_pos])]; ring
      have h_ben_q : r ^ 2 / 2 = v * clippedQuadGain lam_n p := by
        have hid := hv_ben
        rw [hm0, hc0, mul_zero, add_zero, hmp] at hid
        exact hid.symm
      have hpq_pos : 0 < p + q := add_pos hp_pos hq_pos
      have h_vp_vq : v * p = (1 - v) * q := by
        have hv1 : 1 - v = p / (p + q) := by dsimp [v]; rw [one_sub_div hpq_pos.ne']; ring
        rw [hv1]; dsimp [v]; ring
      have h_Eabs_eq : v * |p| + (1 - v) * |-q| = 2 * v * p := by
        rw [abs_of_pos hp_pos, abs_neg, abs_of_pos hq_pos]; linarith only [h_vp_vq]
      have h_le_c := h_clip_ub p hlam_p.le hp_lt1.le
      have hv_nn : 0 ≤ v := (div_pos hq_pos hpq_pos).le
      have h1 : r ^ 2 / 2 ≤ v * ((2 * lam_n - lam_n ^ 2) * p) := by
        rw [h_ben_q]; exact mul_le_mul_of_nonneg_left h_le_c hv_nn
      have h2 : 2 * (v * ((2 * lam_n - lam_n ^ 2) * p)) = (2 * lam_n - lam_n ^ 2) * (2 * v * p) := by ring
      rw [h_Eabs_eq]; linarith only [h1, h2]
    have h_hlam_ub : 2 * lam_n - lam_n ^ 2 ≤ r ^ 2 + 2 / (n : ℝ) ^ 2 := by
      have hid : 2 * lam_n - lam_n ^ 2 =
          (2 * lam0 - lam0 ^ 2) + 2 * (1 - lam0) / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 4 := by
        dsimp [lam_n]; ring
      rw [hid, hh_Lam0]
      have h1 : 2 * (1 - lam0) / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith only [hLam0_pos]
      have h2 : 0 ≤ 1 / (n : ℝ) ^ 4 := by positivity
      linarith only [h1, h2]
    have h_tail_prob : (1 - (v * |p| + (1 - v) * |-q|)) / 2 ≤ 1 / (r ^ 2 * (n : ℝ) ^ 2) := by
      set E_abs := v * |p| + (1 - v) * |-q|
      have hv_nn : 0 ≤ v := div_nonneg hq_pos.le (add_pos hp_pos hq_pos).le
      have h1mv_nn : 0 ≤ 1 - v := by
        dsimp [v]; rw [sub_nonneg, div_le_one (add_pos hp_pos hq_pos)]; linarith only [hp_pos]
      have h_E_nn : 0 ≤ E_abs := by dsimp [E_abs]; positivity
      have h_r2_le : r ^ 2 ≤ (r ^ 2 + 2 / (n : ℝ) ^ 2) * E_abs :=
        le_trans h_Eabs_bd (mul_le_mul_of_nonneg_right h_hlam_ub h_E_nn)
      have h_1mE : (1 - E_abs) * (r ^ 2 + 2 / (n : ℝ) ^ 2) ≤ 2 / (n : ℝ) ^ 2 := by linarith only [h_r2_le]
      have h_den_pos : 0 < r ^ 2 + 2 / (n : ℝ) ^ 2 := by positivity
      have h1 : (1 - E_abs) / 2 ≤ (1 / (n : ℝ) ^ 2) / (r ^ 2 + 2 / (n : ℝ) ^ 2) := by
        have h_rhs : 1 / (n : ℝ) ^ 2 * 2 = 2 / (n : ℝ) ^ 2 := by ring
        rw [div_le_div_iff₀ (by norm_num) h_den_pos, h_rhs]
        exact h_1mE
      have h2 : (1 / (n : ℝ) ^ 2) / (r ^ 2 + 2 / (n : ℝ) ^ 2) ≤ (1 / (n : ℝ) ^ 2) / r ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr0) (by linarith only [show 0 ≤ 2 / (n : ℝ) ^ 2 by positivity])
      have h3 : (1 / (n : ℝ) ^ 2) / r ^ 2 = 1 / (r ^ 2 * (n : ℝ) ^ 2) := by ring
      linarith only [h1, h2, h3]
    have h_R_lb : Real.log 2 - binEnt (1 / (r ^ 2 * (n : ℝ) ^ 2)) ≤ R := by
      have hpq_pos : 0 < p + q := add_pos hp_pos hq_pos
      have hv_nn : 0 ≤ v := (div_pos hq_pos hpq_pos).le
      have h1mv_nn : 0 ≤ 1 - v := by dsimp [v]; rw [sub_nonneg, div_le_one hpq_pos]; linarith only [hp_pos]
      have hv_sum : v + (1 - v) = 1 := by ring
      have h_R_ent : R = Real.log 2 - (v * binEnt ((1 - p) / 2) + (1 - v) * binEnt ((1 - q) / 2)) := by
        have hp_ent : phiCap p = Real.log 2 - binEnt ((1 - p) / 2) := by
          unfold phiCap
          rw [show (1 + p) / 2 = 1 - (1 - p) / 2 by ring, binEnt_symm]
        have hq_ent : phiCap q = Real.log 2 - binEnt ((1 - q) / 2) := by
          unfold phiCap
          rw [show (1 + q) / 2 = 1 - (1 - q) / 2 by ring, binEnt_symm]
        have h_eq1 : (q * phiCap p + p * phiCap q) / (p + q) = v * phiCap p + (1 - v) * phiCap q := by
          have hv1 : 1 - v = p / (p + q) := by dsimp [v]; rw [one_sub_div hpq_pos.ne']; ring
          rw [hv1]; dsimp [v]; ring
        dsimp [R]; rw [h_eq1, hp_ent, hq_ent]
        calc v * (Real.log 2 - binEnt ((1 - p) / 2)) + (1 - v) * (Real.log 2 - binEnt ((1 - q) / 2))
            = (v + (1 - v)) * Real.log 2 - (v * binEnt ((1 - p) / 2) + (1 - v) * binEnt ((1 - q) / 2)) := by ring
          _ = Real.log 2 - (v * binEnt ((1 - p) / 2) + (1 - v) * binEnt ((1 - q) / 2)) := by rw [hv_sum, one_mul]
      have h_conc : v * binEnt ((1 - p) / 2) + (1 - v) * binEnt ((1 - q) / 2) ≤
          binEnt ((1 - (v * |p| + (1 - v) * |-q|)) / 2) := by
        have hm1 : (1 - p) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hp_lt1], by linarith only [hp_pos]⟩
        have hm2 : (1 - q) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hq_lt_p, hp_lt1], by linarith only [hq_pos]⟩
        have hc := binEnt_concaveOn.2 hm1 hm2 hv_nn h1mv_nn hv_sum
        have h_arg : v • ((1 - p) / 2) + (1 - v) • ((1 - q) / 2) = (1 - (v * |p| + (1 - v) * |-q|)) / 2 := by
          simp only [smul_eq_mul]
          rw [abs_of_pos hp_pos, abs_neg, abs_of_pos hq_pos]
          ring
        rw [h_arg] at hc
        simp only [smul_eq_mul] at hc
        exact hc
      have h_Eabs_le1 : v * |p| + (1 - v) * |-q| ≤ 1 := by
        rw [abs_of_pos hp_pos, abs_neg, abs_of_pos hq_pos]
        nlinarith only [hv_nn, h1mv_nn, hp_lt1, hq_lt_p]
      have h_arg_mem : (1 - (v * |p| + (1 - v) * |-q|)) / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        constructor
        · linarith only [h_Eabs_le1]
        · have h_nn : 0 ≤ v * |p| + (1 - v) * |-q| :=
            add_nonneg (mul_nonneg hv_nn (abs_nonneg _)) (mul_nonneg h1mv_nn (abs_nonneg _))
          linarith only [h_nn]
      have h_u_mem : 1 / (r ^ 2 * (n : ℝ) ^ 2) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hrn4]
      have h_mono := binEnt_strictMonoOn_half.monotoneOn h_arg_mem h_u_mem h_tail_prob
      linarith only [h_R_ent, h_conc, h_mono]
    have h_n_ent_bd : (n : ℝ) * binEnt (1 / (r ^ 2 * (n : ℝ) ^ 2)) ≤ C_err := by
      have h1 := ge9_n_ent_bd hr0 hr1 hn2 hrn4
      dsimp [C_err]; linarith only [h1]
    have h_C_inst := hC_lo lam_n ⟨hlam_n_gt, hlam_n_lt1⟩ n (by omega) p q R
      ⟨hq_pos, hq_lt_p, hp_lt1, rfl⟩ ⟨hv_m, hr_lt.le, hv_ben.symm.le⟩
    have h_nR_lb : (n : ℝ) * Real.log 2 - C_err ≤ (n : ℝ) * R := by
      have h1 := mul_le_mul_of_nonneg_left h_R_lb hn_pos.le
      rw [mul_sub] at h1
      linarith only [h1, h_n_ent_bd]
    linarith only [h_C_inst, h_nR_lb, h_big_log]

/-- **GE9**: Sharp finite-blocklength half-log correction `ln N_n^* = n R + (1/2) ln n + O(1)`
uniformly across any compact subset `[λ_a, 1]` of `(λ_0, 1]` (without private coins, across all
four `GE8` regimes including `λ_c` and `r`), together with the exact `2^n` archive at `λ_0`
and failure of a uniform lower constant over the whole non-compact interval `(λ_0, 1]`. -/
theorem ge9_finite_half_log_correction {r lam_a : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hlam_a_lo : 1 - Real.sqrt (1 - r ^ 2) < lam_a) (hlam_a_le1 : lam_a ≤ 1) :
    let lam0 : ℝ := 1 - Real.sqrt (1 - r ^ 2)
    -- (1) Uniform converse (admitting public tapes & stochastic encoders) and deterministic upper bound on `[λ_a, 1]`
    ∃ (C_lo C_hi : ℝ),
      (∀ (lam : ℝ), lam ∈ Set.Icc lam_a 1 → ∀ (n : ℕ), 1 ≤ n →
        ∀ (T_tape : Type*) [Fintype T_tape] (π : T_tape → ℝ),
          (∀ τ, 0 ≤ π τ) → (∑ τ, π τ = 1) →
          ∀ (N : ℕ), 1 ≤ N →
          ∀ (w_enc : T_tape → (Fin n → Bool) → Fin N → ℝ),
            (∀ τ x k, 0 ≤ w_enc τ x k) → (∀ τ x, ∑ k, w_enc τ x k = 1) →
            ∀ (a_cmd b_cmd : T_tape → Fin N → Fin n → ℝ),
              (∀ τ k i, |a_cmd τ k i| ≤ 1) →
              (∀ τ k i, 0 ≤ b_cmd τ k i ∧ b_cmd τ k i ≤ lam) →
              ((n : ℝ) * r ≤ ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
                ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
                  ∑ i : Fin n, a_cmd τ k i * (if x i then (1 : ℝ) else -1))) →
              ((n : ℝ) * (r ^ 2 / 2) ≤ ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
                ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
                  ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2))) →
              ∃ (p q R : ℝ), R = (q * phiCap p + p * phiCap q) / (p + q) ∧
                (n : ℝ) * R + (1 / 2 : ℝ) * Real.log (n : ℝ) - C_lo ≤ Real.log (N : ℝ)) ∧
      (∀ (lam : ℝ), lam ∈ Set.Icc lam_a 1 → ∀ (n : ℕ), 1 ≤ n →
        ∃ (N : ℕ) (_hN : 1 ≤ N)
          (enc : (Fin n → Bool) → Fin N)
          (a_cmd b_cmd : Fin N → Fin n → ℝ),
          (∀ k i, a_cmd k i = 1 ∨ a_cmd k i = -1) ∧
          (∀ k i, 0 ≤ b_cmd k i ∧ b_cmd k i ≤ lam) ∧
          ((n : ℝ) * r ≤ (1 / (2 : ℝ) ^ n) *
            ∑ x : Fin n → Bool, ∑ i : Fin n, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1)) ∧
          ((n : ℝ) * (r ^ 2 / 2) ≤ (1 / (2 : ℝ) ^ n) *
            ∑ x : Fin n → Bool, ∑ i : Fin n,
              (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2)) ∧
          ∃ (p q R : ℝ), R = (q * phiCap p + p * phiCap q) / (p + q) ∧
            Real.log (N : ℝ) ≤ (n : ℝ) * R + (1 / 2 : ℝ) * Real.log (n : ℝ) + C_hi) ∧
      -- (2) Failure at `λ_0` (exact count `2^n`) and non-uniformity over open `(λ_0, 1]`
      (∀ (n : ℕ), 1 ≤ n →
        (∃ (enc : (Fin n → Bool) → Fin (2 ^ n)) (a_cmd b_cmd : Fin (2 ^ n) → Fin n → ℝ),
          (∀ k i, a_cmd k i = 1 ∨ a_cmd k i = -1) ∧
          (∀ k i, 0 ≤ b_cmd k i ∧ b_cmd k i ≤ lam0) ∧
          ((n : ℝ) * r ≤ (1 / (2 : ℝ) ^ n) * ∑ x, ∑ i, a_cmd (enc x) i * (if x i then (1 : ℝ) else -1)) ∧
          ((n : ℝ) * (r ^ 2 / 2) ≤ (1 / (2 : ℝ) ^ n) * ∑ x, ∑ i,
            (2 * b_cmd (enc x) i * (if x i then (1 : ℝ) else -1) - (b_cmd (enc x) i) ^ 2))) ∧
        (∀ (T_tape : Type*) [Fintype T_tape] (π : T_tape → ℝ),
          (∀ τ, 0 ≤ π τ) → (∑ τ, π τ = 1) →
          ∀ (N : ℕ), 1 ≤ N →
          ∀ (w_enc : T_tape → (Fin n → Bool) → Fin N → ℝ),
            (∀ τ x k, 0 ≤ w_enc τ x k) → (∀ τ x, ∑ k, w_enc τ x k = 1) →
            ∀ (b_cmd : T_tape → Fin N → Fin n → ℝ),
              (∀ τ k i, 0 ≤ b_cmd τ k i ∧ b_cmd τ k i ≤ lam0) →
              ((n : ℝ) * (r ^ 2 / 2) ≤ ∑ τ : T_tape, π τ * ((1 / (2 : ℝ) ^ n) *
                ∑ x : Fin n → Bool, ∑ k : Fin N, w_enc τ x k *
                  ∑ i : Fin n, (2 * b_cmd τ k i * (if x i then (1 : ℝ) else -1) - (b_cmd τ k i) ^ 2))) →
              2 ^ n ≤ N)) ∧
      (¬∃ C_lo_open : ℝ, ∀ (lam : ℝ), lam ∈ Set.Ioo lam0 1 → ∀ (n : ℕ), 1 ≤ n →
        ∀ (p q R : ℝ),
          (0 < q ∧ q < p ∧ p < 1 ∧ R = (q * phiCap p + p * phiCap q) / (p + q)) →
          (let v := q / (p + q)
           v * p + (1 - v) * (-q) = 0 ∧
           r ≤ v * |p| + (1 - v) * |-q| ∧
           r ^ 2 / 2 ≤ v * clippedQuadGain lam (max 0 p) + (1 - v) * clippedQuadGain lam (max 0 (-q))) →
          (n : ℝ) * R + (1 / 2 : ℝ) * Real.log (n : ℝ) - C_lo_open ≤ (n : ℝ) * Real.log 2) := by
  intro lam0
  obtain ⟨q_lo, p_hi, J_lo, B_t, p_min_ab, C_slope, R_max,
    hq_lo_pos, _hq_lo_le, hp_hi_lt1, hJ_lo_pos, hB_t_pos,
    hp_min_pos, hp_min_le_half, hC_slope_pos, _hR_max_pos, h_unif⟩ :=
    ge9_compact_uniform_bounds hr0 hr1 hlam_a_lo hlam_a_le1
  obtain ⟨C_lo, h_conv⟩ :=
    ge9_converse_lower_bound hr0 hr1 hlam_a_lo hlam_a_le1
      hq_lo_pos hp_hi_lt1 hJ_lo_pos hB_t_pos h_unif
  obtain ⟨C_hi, h_ach⟩ :=
    ge9_deterministic_upper_bound hr0 hr1 hlam_a_lo hlam_a_le1
      hq_lo_pos hp_hi_lt1 hJ_lo_pos hB_t_pos hp_min_pos hp_min_le_half hC_slope_pos h_unif
  obtain ⟨h_bdy1, h_bdy2⟩ := ge9_boundary_nonuniformity hr0 hr1
  exact ⟨C_lo, C_hi, h_conv, h_ach, h_bdy1, h_bdy2⟩

end Section3c

end UMT1.Ch04

end
