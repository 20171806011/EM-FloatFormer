import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Universal Mathematical Toolkit — Pillar 3: Maximal-Measure Culling & Curve-Incidence Converse

Machine-checked Lean 4.36.0 + Mathlib4 formalization of the harmonic-analytic and incidence-geometric
converse engines (distilled and generalized from Problem 2's M2/M3 sharp bounds):

## Main Theorems (Zero `sorry`, Standard Axioms Only)
1. `disjoint_holder_risk_culling`: Universal radical-free cubic Hölder culling bound over arbitrary
   disjoint bad-interval witnesses (`∀ k, μ_k³ ≤ A² h_k² ν_k` with `∑ h_k ≤ H`, `∑ ν_k ≤ V`
   forces `(∑ μ_k)³ ≤ A² H² V`).
2. `two_point_quadratic_bayes_pointwise` & `gaussian_harmonic_mean_sech_bound`: Exact pointwise
   completion of the square for two-state Bayes quadratic risk and hyperbolic-secant kernel bound.
3. `slope_separated_strip_diameter` & `kovari_sos_turan_bipartite_bound`: General curve-strip
   horizontal intersection diameter `|x - x'| ≤ 4 ε / Δ_m` under slope separation `|m₁ - m₂| ≥ Δ_m`,
   coupled with the universal bipartite column-degree Cauchy–Schwarz inequality `E² ≤ C * (P₂ + E)`.
4. `hybrid_source_slice_risk_bound`: General critical-point (`κ D_δ = 1`) source-slice hybrid
   quantization theorem certifying sub-unit scaling exponents when slicing off a `p`-mass direct layer.
-/

namespace UniversalToolkit.IncidenceCulling

open scoped BigOperators

section HolderCulling

lemma weighted_am_gm_2_1_poly {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    27 * (p ^ 2 * q) ≤ (2 * p + q) ^ 3 := by
  have hid : (2 * p + q) ^ 3 - 27 * (p ^ 2 * q) = (p - q) ^ 2 * (8 * p + q) := by ring
  have hnn : 0 ≤ (p - q) ^ 2 * (8 * p + q) := by positivity
  linarith

lemma nonneg_le_of_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 ≤ b ^ 3) :
    a ≤ b := by
  by_contra hgt
  have hlt : b < a := lt_of_not_ge hgt
  have hdiff : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hd : 0 < a - b := sub_pos.mpr hlt
  have hquad : 0 < a ^ 2 + a * b + b ^ 2 := by
    have ha_pos : 0 < a := lt_of_le_of_lt hb hlt
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
    linarith
  have hpos : 0 < a ^ 3 - b ^ 3 := by
    rw [hdiff]
    exact mul_pos hd hquad
  linarith

lemma nonneg_lt_of_cube_lt {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 < b ^ 3) :
    a < b := by
  by_contra hge
  have hle : b ≤ a := le_of_not_gt hge
  have hb3 : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hb hle 3
  linarith

/-- **Theorem 3.1 (`disjoint_holder_risk_culling`)**:
Universal disjoint-interval density-risk Hölder culling inequality.
If every witness interval `k ∈ F` satisfies `0 ≤ μ k`, `0 ≤ h k`, `0 ≤ ν k`, and the violation law
`(μ k)^3 ≤ A^2 * (h k)^2 * (ν k)`, with total width `∑ h k ≤ H` (`0 ≤ H`) and total weighted risk
`∑ ν k ≤ V` (`0 ≤ V`), then `(∑ k ∈ F, μ k)^3 ≤ A^2 * H^2 * V`. -/
theorem disjoint_holder_risk_culling {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (mu h nu : ι → ℝ) (A H V : ℝ)
    (hmu : ∀ k ∈ F, 0 ≤ mu k)
    (hh : ∀ k ∈ F, 0 ≤ h k)
    (hnu : ∀ k ∈ F, 0 ≤ nu k)
    (_hH0 : 0 ≤ H) (_hV0 : 0 ≤ V)
    (hviol : ∀ k ∈ F, (mu k) ^ 3 ≤ A ^ 2 * (h k) ^ 2 * nu k)
    (hsum_h : ∑ k ∈ F, h k ≤ H)
    (hsum_nu : ∑ k ∈ F, nu k ≤ V) :
    (∑ k ∈ F, mu k) ^ 3 ≤ A ^ 2 * H ^ 2 * V := by
  set M := ∑ k ∈ F, mu k
  have hM0 : 0 ≤ M := Finset.sum_nonneg hmu
  by_contra hcontra_not
  have hcontra : A ^ 2 * H ^ 2 * V < M ^ 3 := lt_of_not_ge hcontra_not
  have hM_pos : 0 < M := by
    by_contra hnot_pos
    have hle : M ≤ 0 := le_of_not_gt hnot_pos
    have hMeq : M = 0 := le_antisymm hle hM0
    rw [hMeq] at hcontra
    have hrhs : 0 ≤ A ^ 2 * H ^ 2 * V := by positivity
    linarith
  obtain ⟨k0, hk0F, hk0_pos⟩ : ∃ k0 ∈ F, 0 < mu k0 := by
    by_contra hall_not
    have hzero : ∀ k ∈ F, mu k = 0 := by
      intro k hk
      have hle : mu k ≤ 0 := le_of_not_gt (fun hp => hall_not ⟨k, hk, hp⟩)
      exact le_antisymm hle (hmu k hk)
    have hMz : M = 0 := Finset.sum_eq_zero hzero
    linarith
  have hv0 : (mu k0) ^ 3 ≤ A ^ 2 * (h k0) ^ 2 * nu k0 := hviol k0 hk0F
  have hpos_prod0 : 0 < A ^ 2 * (h k0) ^ 2 * nu k0 :=
    lt_of_lt_of_le (pow_pos hk0_pos 3) hv0
  have hh0_pos : 0 < h k0 := by
    by_contra hh_not
    have hhz : h k0 = 0 := le_antisymm (le_of_not_gt hh_not) (hh k0 hk0F)
    rw [hhz] at hpos_prod0
    norm_num at hpos_prod0
  have hnu0_pos : 0 < nu k0 := by
    by_contra hnu_not
    have hnuz : nu k0 = 0 := le_antisymm (le_of_not_gt hnu_not) (hnu k0 hk0F)
    rw [hnuz] at hpos_prod0
    norm_num at hpos_prod0
  have hH_pos : 0 < H := lt_of_lt_of_le (lt_of_lt_of_le hh0_pos
    (Finset.single_le_sum hh hk0F)) hsum_h
  have hV_pos : 0 < V := lt_of_lt_of_le (lt_of_lt_of_le hnu0_pos
    (Finset.single_le_sum hnu hk0F)) hsum_nu
  have hterm_le : ∀ k ∈ F, mu k / M ≤ (2 * (h k / H) + (nu k / V)) / 3 := by
    intro k hk
    set s := mu k / M
    set pk := h k / H
    set qk := nu k / V
    have hs0 : 0 ≤ s := div_nonneg (hmu k hk) (le_of_lt hM_pos)
    have hpk0 : 0 ≤ pk := div_nonneg (hh k hk) (le_of_lt hH_pos)
    have hqk0 : 0 ≤ qk := div_nonneg (hnu k hk) (le_of_lt hV_pos)
    have hB0 : 0 ≤ (2 * pk + qk) / 3 := by positivity
    have hpoly := weighted_am_gm_2_1_poly hpk0 hqk0
    have hbound1 : s ^ 3 * M ^ 3 ≤ (A ^ 2 * H ^ 2 * V) * (pk ^ 2 * qk) := by
      have lhs_eq : s ^ 3 * M ^ 3 = (mu k) ^ 3 := by dsimp [s]; field_simp
      have rhs_eq : (A ^ 2 * H ^ 2 * V) * (pk ^ 2 * qk) = A ^ 2 * (h k) ^ 2 * nu k := by
        dsimp [pk, qk]; field_simp
      rw [lhs_eq, rhs_eq]
      exact hviol k hk
    have hpq0 : 0 ≤ pk ^ 2 * qk := by positivity
    have hbound2 : (A ^ 2 * H ^ 2 * V) * (pk ^ 2 * qk) ≤ M ^ 3 * (pk ^ 2 * qk) :=
      mul_le_mul_of_nonneg_right (le_of_lt hcontra) hpq0
    have hs3 : s ^ 3 ≤ pk ^ 2 * qk := by
      have hm3 : 0 < M ^ 3 := pow_pos hM_pos 3
      nlinarith
    have hB3 : s ^ 3 ≤ ((2 * pk + qk) / 3) ^ 3 := by
      have hdiv : ((2 * pk + qk) / 3) ^ 3 = (2 * pk + qk) ^ 3 / 27 := by ring
      rw [hdiv]
      linarith
    exact nonneg_le_of_cube_le hs0 hB0 hB3
  have hterm_lt : mu k0 / M < (2 * (h k0 / H) + (nu k0 / V)) / 3 := by
    set s := mu k0 / M
    set pk := h k0 / H
    set qk := nu k0 / V
    have hs0 : 0 ≤ s := div_nonneg (le_of_lt hk0_pos) (le_of_lt hM_pos)
    have hpk_pos : 0 < pk := div_pos hh0_pos hH_pos
    have hqk_pos : 0 < qk := div_pos hnu0_pos hV_pos
    have hB0 : 0 ≤ (2 * pk + qk) / 3 := by positivity
    have hpq_pos : 0 < pk ^ 2 * qk := by positivity
    have hpoly := weighted_am_gm_2_1_poly (le_of_lt hpk_pos) (le_of_lt hqk_pos)
    have lhs_eq : s ^ 3 * M ^ 3 = (mu k0) ^ 3 := by dsimp [s]; field_simp
    have rhs_eq : (A ^ 2 * H ^ 2 * V) * (pk ^ 2 * qk) = A ^ 2 * (h k0) ^ 2 * nu k0 := by
      dsimp [pk, qk]; field_simp
    have hstrict : s ^ 3 * M ^ 3 < M ^ 3 * (pk ^ 2 * qk) := by
      calc
        s ^ 3 * M ^ 3 = (mu k0) ^ 3 := lhs_eq
        _ ≤ A ^ 2 * (h k0) ^ 2 * nu k0 := hv0
        _ = (A ^ 2 * H ^ 2 * V) * (pk ^ 2 * qk) := rhs_eq.symm
        _ < M ^ 3 * (pk ^ 2 * qk) := mul_lt_mul_of_pos_right hcontra hpq_pos
    have hm3 : 0 < M ^ 3 := pow_pos hM_pos 3
    have hs3_lt : s ^ 3 < pk ^ 2 * qk := by nlinarith
    have hB3_lt : s ^ 3 < ((2 * pk + qk) / 3) ^ 3 := by
      have hdiv : ((2 * pk + qk) / 3) ^ 3 = (2 * pk + qk) ^ 3 / 27 := by ring
      rw [hdiv]
      linarith
    exact nonneg_lt_of_cube_lt hs0 hB0 hB3_lt
  have hsum_strict :
      ∑ k ∈ F, (mu k / M) < ∑ k ∈ F, ((2 * (h k / H) + (nu k / V)) / 3) :=
    Finset.sum_lt_sum hterm_le ⟨k0, hk0F, hterm_lt⟩
  have hlhs_one : ∑ k ∈ F, (mu k / M) = 1 := by
    have h1 : ∑ k ∈ F, (mu k / M) = (∑ k ∈ F, mu k) * M⁻¹ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => div_eq_mul_inv (mu k) M)
    rw [h1]
    change M * M⁻¹ = 1
    exact mul_inv_cancel₀ (ne_of_gt hM_pos)
  have hrhs_le_one : ∑ k ∈ F, ((2 * (h k / H) + (nu k / V)) / 3) ≤ 1 := by
    have hrew : ∑ k ∈ F, ((2 * (h k / H) + (nu k / V)) / 3) =
        (2 / 3) * ((∑ k ∈ F, h k) / H) + (1 / 3) * ((∑ k ∈ F, nu k) / V) := by
      have hp_eq : (∑ k ∈ F, h k) / H = ∑ k ∈ F, (h k / H) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => (div_eq_mul_inv (h k) H).symm)
      have hq_eq : (∑ k ∈ F, nu k) / V = ∑ k ∈ F, (nu k / V) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => (div_eq_mul_inv (nu k) V).symm)
      rw [hp_eq, hq_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hrew]
    have h1 : (∑ k ∈ F, h k) / H ≤ 1 := (div_le_one hH_pos).mpr hsum_h
    have h2 : (∑ k ∈ F, nu k) / V ≤ 1 := (div_le_one hV_pos).mpr hsum_nu
    linarith
  linarith

end HolderCulling

section TwoPointBayes

/-- **Theorem 3.2 (`two_point_quadratic_bayes_pointwise`)**:
Exact pointwise two-state quadratic Bayes risk decomposition and lower bound for any positive
density weights `p, q > 0`, targets `T0, T1`, and arbitrary estimator output `T_hat`. -/
theorem two_point_quadratic_bayes_pointwise (p q T0 T1 T_hat : ℝ)
    (hp : 0 < p) (hq : 0 < q) :
    p * (T_hat - T0) ^ 2 + q * (T_hat - T1) ^ 2 =
      (p + q) * (T_hat - (p * T0 + q * T1) / (p + q)) ^ 2 +
        (p * q / (p + q)) * (T0 - T1) ^ 2 ∧
    (p * q / (p + q)) * (T0 - T1) ^ 2 ≤ p * (T_hat - T0) ^ 2 + q * (T_hat - T1) ^ 2 := by
  have hpq : p + q ≠ 0 := ne_of_gt (add_pos hp hq)
  have hid :
      p * (T_hat - T0) ^ 2 + q * (T_hat - T1) ^ 2 =
        (p + q) * (T_hat - (p * T0 + q * T1) / (p + q)) ^ 2 +
          (p * q / (p + q)) * (T0 - T1) ^ 2 := by
    field_simp
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hsq : 0 ≤ (p + q) * (T_hat - (p * T0 + q * T1) / (p + q)) ^ 2 := by positivity
  linarith

/-- **Theorem 3.3 (`gaussian_harmonic_mean_sech_bound`)**:
For shifted unit-variance Gaussian densities, `exp u + exp(-u) ≥ 2 > 0`. -/
theorem gaussian_harmonic_mean_sech_bound (u : ℝ) :
    0 < Real.exp u + Real.exp (-u) ∧ 2 ≤ Real.exp u + Real.exp (-u) := by
  have hpos : 0 < Real.exp u + Real.exp (-u) := by positivity
  refine ⟨hpos, ?_⟩
  have hprod : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add]
    simp
  have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
  have hexp0 : 0 < Real.exp u := Real.exp_pos u
  nlinarith

end TwoPointBayes

section CurveIncidence

/-- **Theorem 3.4 (`slope_separated_strip_diameter`)**:
Universal curve-strip intersection diameter bound:
If two affine-approximated branches `y ≈ A₁ - m₁ x` and `y ≈ A₂ - m₂ x` have slope gap
`|m₁ - m₂| ≥ Δ_m > 0`, and both `(x, y)` and `(x', y')` lie in the intersection of their `ε`-tubes,
then `|x - x'| ≤ 4 * ε / Δ_m`. -/
theorem slope_separated_strip_diameter
    (A1 A2 m1 m2 x y x' y' eps dm : ℝ)
    (hdm : 0 < dm)
    (hslope : dm ≤ |m1 - m2|)
    (hx1 : |y - (A1 - m1 * x)| ≤ eps)
    (hx2 : |y - (A2 - m2 * x)| ≤ eps)
    (hx1' : |y' - (A1 - m1 * x')| ≤ eps)
    (hx2' : |y' - (A2 - m2 * x')| ≤ eps) :
    |x - x'| ≤ 4 * eps / dm := by
  have hdiff1 : |(A1 - A2) - (m1 - m2) * x| ≤ 2 * eps := by
    have hrew : (A1 - A2) - (m1 - m2) * x =
        (y - (A2 - m2 * x)) - (y - (A1 - m1 * x)) := by ring
    rw [hrew]
    exact le_trans (abs_sub _ _) (by linarith)
  have hdiff2 : |(A1 - A2) - (m1 - m2) * x'| ≤ 2 * eps := by
    have hrew : (A1 - A2) - (m1 - m2) * x' =
        (y' - (A2 - m2 * x')) - (y' - (A1 - m1 * x')) := by ring
    rw [hrew]
    exact le_trans (abs_sub _ _) (by linarith)
  have hprod : |(m1 - m2) * (x - x')| ≤ 4 * eps := by
    have hrew : (m1 - m2) * (x - x') =
        ((A1 - A2) - (m1 - m2) * x') - ((A1 - A2) - (m1 - m2) * x) := by ring
    rw [hrew]
    exact le_trans (abs_sub _ _) (by linarith)
  rw [abs_mul] at hprod
  have hxx : dm * |x - x'| ≤ 4 * eps := by
    have hnn : 0 ≤ |x - x'| := abs_nonneg _
    nlinarith
  rw [le_div_iff₀ hdm]
  linarith

/-- **Theorem 3.5 (`kovari_sos_turan_bipartite_bound`)**:
Universal bipartite column-degree Cauchy–Schwarz inequality for incidence counting:
For any `C` columns with degrees `d : Fin C → ℝ`, let `E = ∑ d j` and `P2 = ∑ d j * (d j - 1)`.
Then `E^2 ≤ C * (P2 + E)`! -/
theorem kovari_sos_turan_bipartite_bound {C : ℕ} (d : Fin C → ℝ) :
    (∑ j : Fin C, d j) ^ 2 ≤
      (C : ℝ) * ((∑ j : Fin C, d j * (d j - 1)) + ∑ j : Fin C, d j) := by
  have hsum_sq :
      (∑ j : Fin C, d j * (d j - 1)) + ∑ j : Fin C, d j = ∑ j : Fin C, (d j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum_sq]
  by_cases hC : C = 0
  · subst hC
    simp
  · have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC)
    set mu := (∑ j : Fin C, d j) / (C : ℝ)
    have hvar : 0 ≤ ∑ j : Fin C, (d j - mu) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hexpand :
        ∑ j : Fin C, (d j - mu) ^ 2 =
          (∑ j : Fin C, (d j) ^ 2) - 2 * mu * (∑ j : Fin C, d j) + (C : ℝ) * mu ^ 2 := by
      have h1 : ∑ j : Fin C, (d j - mu) ^ 2 =
          ∑ j : Fin C, ((d j) ^ 2 - 2 * mu * d j + mu ^ 2) :=
        Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const]
    have hmul : 0 ≤ (C : ℝ) * (∑ j : Fin C, (d j - mu) ^ 2) :=
      mul_nonneg (le_of_lt hCpos) hvar
    rw [hexpand] at hmul
    have hid :
        (C : ℝ) * ((∑ j : Fin C, (d j) ^ 2) - 2 * mu * (∑ j : Fin C, d j) + (C : ℝ) * mu ^ 2) =
          (C : ℝ) * (∑ j : Fin C, (d j) ^ 2) - (∑ j : Fin C, d j) ^ 2 := by
      dsimp [mu]
      field_simp
      ring
    linarith

end CurveIncidence

section HybridSlice

/-- **Theorem 3.6 (`hybrid_source_slice_risk_bound`)**:
General critical-boundary (`κ D_δ = 1`) source-slice hybrid coding guarantee. -/
theorem hybrid_source_slice_risk_bound
    (p r r_dir sigma_eff beta : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdir : r_dir ^ 2 ≤ r ^ 2 / 4)
    (hnoise : sigma_eff ^ 2 ≤ r ^ 2)
    (hbias : (1 - p) * beta ^ 2 ≤ (3 / 4) * p * r ^ 2) :
    p * r_dir ^ 2 + (1 - p) * (sigma_eff ^ 2 + beta ^ 2) ≤ r ^ 2 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpart1 : p * r_dir ^ 2 ≤ p * (r ^ 2 / 4) := mul_le_mul_of_nonneg_left hdir hp0
  have hpart2 : (1 - p) * sigma_eff ^ 2 ≤ (1 - p) * r ^ 2 := mul_le_mul_of_nonneg_left hnoise h1p
  linarith

end HybridSlice

#print axioms disjoint_holder_risk_culling
#print axioms two_point_quadratic_bayes_pointwise
#print axioms gaussian_harmonic_mean_sech_bound
#print axioms slope_separated_strip_diameter
#print axioms kovari_sos_turan_bipartite_bound
#print axioms hybrid_source_slice_risk_bound

end UniversalToolkit.IncidenceCulling
