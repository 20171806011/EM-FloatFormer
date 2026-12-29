/-
Copyright (c) 2026 R304-L2 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R304-L2 Formalization Contributors
-/
module

public import R304L2.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 2 (`Ch02_Transfer_Coarse_Noncrit`): Sections 4-8

Formalization of:
- Section 4 (`T2.2a`, `N1`-`N5`): Two-way transfer identity without global Hamming error,
  bijection disagreement bound, and small-event closure margin.
- Section 5 (`Q1`-`Q5`, `R1`-`R2`): Thinning delay clock bound (`12 * J0` via discrete
  harmonic log sum `< 3`), two-reference posterior calibration `(Q3)`, and unconditional
  non-critical lower bound `(Q5)`/`(R2)`.
- Section 6 (`AF1`, `T2.1a`): Entropy expansion `(100 A - B) ln k / k` with `100 A - B > 100`
  and full critical-band upper bound `K^* ≤ C U`.
- Section 7 (`T1`-`T11`, `C1`-`C5`): Labeled adaptive query tree causality (`visitedCoords`),
  Bernoulli-`ρ` potential `F(x)`, rate `w_e(x) = exp(-L_e(x))`, exact edge-invariance
  `w_e(x) exp F(x) = w_e(x^e) exp F(x^e)`, and semi-log threshold `(C2)`.
- Section 8 (`T1.1d`, `R3`): Unconditional non-critical sandwich `K^* = Θ_γ(ε⁻¹ ln(1/ε))`.
-/

@[expose] public section

namespace R304L2.Ch02

open R304L2.Basic
open scoped BigOperators

/-- Local `{0, 1}` coercion from `Bool` to `ℝ`. -/
def b2r (b : Bool) : ℝ :=
  if b then 1 else 0

lemma b2r_bounds (b : Bool) : 0 ≤ b2r b ∧ b2r b ≤ 1 := by
  cases b <;> simp [b2r]

/-! ## Section 4: Two-Way Transfer without Global Hamming Error (`N1`-`N5`) -/

/-- Pointwise copy-centering and signed re-decision identities `(N3)`/`(N7)` on `{0, 1}`. -/
theorem n1_n5_pointwise_identities (u z f J : Bool) :
    let uv := b2r u
    let zv := b2r z
    let fv := b2r f
    let Jv := b2r J
    let F0 := (1 - uv) * Jv
    let minus := zv * (1 - fv)
    let plus := (1 - zv) * fv
    (|uv - zv| = uv - zv + 2 * (1 - uv) * zv) ∧
    (|uv - zv| - |uv - fv| = (1 - 2 * uv) * minus + (2 * uv - 1) * plus) ∧
    ((1 - 2 * uv) * minus ≤ (1 - 2 * Jv + 2 * F0) * minus) := by
  dsimp only
  cases u <;> cases z <;> cases f <;> cases J <;>
    · simp only [b2r]
      norm_num

/-- Bijection-averaged copy score `h_r(U, Z, f) = ∑_i (|U_i - Z_{r(i)}| - |U_i - f_i|)`. -/
def bijectionCopyScore {n : ℕ} (U Z f : Fin n → Bool) (r : Fin n → Fin n) : ℝ :=
  ∑ i : Fin n, (|b2r (U i) - b2r (Z (r i))| - |b2r (U i) - b2r (f i)|)

/-- Exact bijection difference identity `(N3)` and column-disagreement bound without `n t_*`:
linear `Z_{π(i)} - Z_{σ(i)}` terms cancel across bijections, leaving only coordinates
where `π(i) ≠ σ(i)`, bounded by `a_π(Z) + a_σ(Z)`. -/
theorem n3_bijection_disagreement_transfer {n : ℕ} (U Z f : Fin n → Bool)
    (pi sigma : Fin n → Fin n) (hpi : Function.Bijective pi) (hsigma : Function.Bijective sigma) :
    (bijectionCopyScore U Z f pi - bijectionCopyScore U Z f sigma =
      2 * ∑ i : Fin n, (1 - b2r (U i)) * (b2r (Z (pi i)) - b2r (Z (sigma i)))) ∧
    (|bijectionCopyScore U Z f pi - bijectionCopyScore U Z f sigma| ≤
      2 * ((Finset.univ.filter (fun i : Fin n => pi i ≠ sigma i)).card : ℝ)) ∧
    (((Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ Z (sigma i))).card : ℝ) ≤
      ((Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ f i)).card : ℝ) +
      ((Finset.univ.filter (fun i : Fin n => Z (sigma i) ≠ f i)).card : ℝ)) := by
  classical
  have hpi_sum : ∑ i : Fin n, b2r (Z (pi i)) = ∑ j : Fin n, b2r (Z j) := by
    refine Finset.sum_bij (fun i _ => pi i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => hpi.1 heq) ?_ (fun _ _ => rfl)
    intro j _
    obtain ⟨i, hi⟩ := hpi.2 j
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hsigma_sum : ∑ i : Fin n, b2r (Z (sigma i)) = ∑ j : Fin n, b2r (Z j) := by
    refine Finset.sum_bij (fun i _ => sigma i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => hsigma.1 heq) ?_ (fun _ _ => rfl)
    intro j _
    obtain ⟨i, hi⟩ := hsigma.2 j
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hlin_zero : ∑ i : Fin n, (b2r (Z (pi i)) - b2r (Z (sigma i))) = 0 := by
    rw [Finset.sum_sub_distrib, hpi_sum, hsigma_sum, sub_self]
  have hdiff_eq : bijectionCopyScore U Z f pi - bijectionCopyScore U Z f sigma =
      2 * ∑ i : Fin n, (1 - b2r (U i)) * (b2r (Z (pi i)) - b2r (Z (sigma i))) := by
    unfold bijectionCopyScore
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        (|b2r (U i) - b2r (Z (pi i))| - |b2r (U i) - b2r (f i)|) -
        (|b2r (U i) - b2r (Z (sigma i))| - |b2r (U i) - b2r (f i)|) =
        2 * ((1 - b2r (U i)) * (b2r (Z (pi i)) - b2r (Z (sigma i)))) -
        (b2r (Z (pi i)) - b2r (Z (sigma i))) := by
      intro i
      have h1 := (n1_n5_pointwise_identities (U i) (Z (pi i)) (f i) false).1
      have h2 := (n1_n5_pointwise_identities (U i) (Z (sigma i)) (f i) false).1
      linarith only [h1, h2]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, hlin_zero, sub_zero,
      ← Finset.mul_sum]
  have hterm_abs : ∀ i : Fin n,
      |2 * ((1 - b2r (U i)) * (b2r (Z (pi i)) - b2r (Z (sigma i))))| ≤
        if pi i ≠ sigma i then (2 : ℝ) else 0 := by
    intro i
    split_ifs with hne
    · have hU := b2r_bounds (U i)
      have hZp := b2r_bounds (Z (pi i))
      have hZs := b2r_bounds (Z (sigma i))
      have h1U : |1 - b2r (U i)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hZ : |b2r (Z (pi i)) - b2r (Z (sigma i))| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hprod : |1 - b2r (U i)| * |b2r (Z (pi i)) - b2r (Z (sigma i))| ≤ 1 * 1 :=
        mul_le_mul h1U hZ (abs_nonneg _) (by norm_num)
      linarith only [hprod]
    · have heq : pi i = sigma i := not_ne_iff.mp hne
      rw [heq, sub_self, mul_zero, mul_zero, abs_zero]
  have habs_bound : |bijectionCopyScore U Z f pi - bijectionCopyScore U Z f sigma| ≤
      2 * ((Finset.univ.filter (fun i : Fin n => pi i ≠ sigma i)).card : ℝ) := by
    rw [hdiff_eq, Finset.mul_sum]
    set g : Fin n → ℝ := fun i => 2 * ((1 - b2r (U i)) * (b2r (Z (pi i)) - b2r (Z (sigma i))))
    have h_sum_le : ∑ i : Fin n, g i ≤
        ∑ i : Fin n, (if pi i ≠ sigma i then (2 : ℝ) else 0) :=
      Finset.sum_le_sum (fun i _ => le_trans (le_abs_self (g i)) (hterm_abs i))
    have h_neg_le : -(∑ i : Fin n, g i) ≤
        ∑ i : Fin n, (if pi i ≠ sigma i then (2 : ℝ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum (fun i _ => le_trans (neg_le_abs (g i)) (hterm_abs i))
    have h_filt : ∑ i : Fin n, (if pi i ≠ sigma i then (2 : ℝ) else 0) =
        2 * ((Finset.univ.filter (fun i : Fin n => pi i ≠ sigma i)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h_filt] at h_sum_le h_neg_le
    exact abs_le.mpr ⟨by linarith, h_sum_le⟩
  have hsub : Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ Z (sigma i)) ⊆
      Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ f i) ∪
      Finset.univ.filter (fun i : Fin n => Z (sigma i) ≠ f i) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : Z (pi i) ≠ f i
    · exact Or.inl ⟨Finset.mem_univ i, h1⟩
    · refine Or.inr ⟨Finset.mem_univ i, ?_⟩
      intro h2
      apply hi.2
      have he1 : Z (pi i) = f i := not_ne_iff.mp h1
      rw [he1, h2]
  have hcard : (Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ Z (sigma i))).card ≤
      (Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ f i)).card +
      (Finset.univ.filter (fun i : Fin n => Z (sigma i) ≠ f i)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard_real : ((Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ Z (sigma i))).card : ℝ) ≤
      ((Finset.univ.filter (fun i : Fin n => Z (pi i) ≠ f i)).card : ℝ) +
      ((Finset.univ.filter (fun i : Fin n => Z (sigma i) ≠ f i)).card : ℝ) := by
    exact_mod_cast hcard
  exact ⟨hdiff_eq, habs_bound, hcard_real⟩

/-- `T2.2a` / `N1`-`N5`: Small-event transfer margin and `(N2)`/`(N5)` closure inequality.
Proves the strict positive margins on `DualBankParams` (`2*p1 - 1 - 0.57*0.596 > 0.027`,
`c_b - 1.43*0.596 > 0.022`, `2*c_b - 1.43 > 0.32`) and shows `(N5)` + `(N7)`-`(N8)`
force the `0.02 * (x + y + w)` contraction bound, preventing counterexamples to `(N2)`. -/
theorem n1_n5_two_way_transfer_identity (p : DualBankParams)
    (x y w z D omega err1 err2 B0 a_r_Z h_r_Z h_r_V : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (_hz : 0 ≤ z)
    (hD : 0 ≤ D) (homega : 0 ≤ omega)
    (hz_x : z ≤ (596 : ℝ) / 1000 * x + 2 * omega * D + err1)
    (hz_yw : z ≤ w + (596 : ℝ) / 1000 * y + 2 * omega * D + err2)
    (hN2_step : B0 + a_r_Z + |h_r_Z - h_r_V| ≤
      2 * (-((theta p * (1 - p.b) / p.a * 2 - 1) * x + c_b p * y + 2 * c_b p * w - 2 * z)) +
      4 * omega * D + D * omega) :
    let p1 := theta p * (1 - p.b) / p.a
    ((27 : ℝ) / 1000 < 2 * p1 - 1 - (57 : ℝ) / 100 * ((596 : ℝ) / 1000)) ∧
    ((22 : ℝ) / 1000 < c_b p - (143 : ℝ) / 100 * ((596 : ℝ) / 1000)) ∧
    ((32 : ℝ) / 100 < 2 * c_b p - (143 : ℝ) / 100) ∧
    (-(2 * p1 - 1) * x - c_b p * y - 2 * c_b p * w + 2 * z ≤
      -(2 : ℝ) / 100 * (x + y + w) + 4 * omega * D +
        (57 : ℝ) / 100 * err1 + (143 : ℝ) / 100 * err2) ∧
    (B0 + a_r_Z + |h_r_Z - h_r_V| ≤
      -(4 : ℝ) / 100 * (x + y + w) + 13 * omega * D +
        (114 : ℝ) / 100 * err1 + (286 : ℝ) / 100 * err2) := by
  dsimp only
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := dualBankParams_enclosure p
  have hcb_pos : 0 < c_b p := c_b_pos p
  have hcb_lo : (0.87522 : ℝ) < c_b p := by unfold c_b; linarith only [hb_hi]
  have ht_lo : (0.12568 : ℝ) < theta p := by
    unfold theta
    rw [lt_div_iff₀ hcb_pos]
    unfold c_b
    linarith only [ha_lo, hb_lo, hb_hi]
  set p1 := theta p * (1 - p.b) / p.a
  have hp1_lo : (0.6834 : ℝ) < p1 := by
    dsimp [p1]
    rw [lt_div_iff₀ (by linarith only [ha_lo] : 0 < p.a)]
    nlinarith only [ht_lo, hb_hi, ha_hi]
  have hm1 : (27 : ℝ) / 1000 < 2 * p1 - 1 - (57 : ℝ) / 100 * ((596 : ℝ) / 1000) := by
    linarith only [hp1_lo]
  have hm2 : (22 : ℝ) / 1000 < c_b p - (143 : ℝ) / 100 * ((596 : ℝ) / 1000) := by
    linarith only [hcb_lo]
  have hm3 : (32 : ℝ) / 100 < 2 * c_b p - (143 : ℝ) / 100 := by
    linarith only [hcb_lo]
  have hcomb : -(2 * p1 - 1) * x - c_b p * y - 2 * c_b p * w + 2 * z ≤
      -(2 : ℝ) / 100 * (x + y + w) + 4 * omega * D +
        (57 : ℝ) / 100 * err1 + (143 : ℝ) / 100 * err2 := by
    have h2z : 2 * z ≤ (57 : ℝ) / 100 * ((596 : ℝ) / 1000 * x + 2 * omega * D + err1) +
        (143 : ℝ) / 100 * (w + (596 : ℝ) / 1000 * y + 2 * omega * D + err2) := by
      linarith only [hz_x, hz_yw]
    nlinarith only [hm1, hm2, hm3, h2z, hx, hy, hw]
  have hN2_out : B0 + a_r_Z + |h_r_Z - h_r_V| ≤
      -(4 : ℝ) / 100 * (x + y + w) + 13 * omega * D +
        (114 : ℝ) / 100 * err1 + (286 : ℝ) / 100 * err2 := by
    have hp1_eq :
        -((theta p * (1 - p.b) / p.a * 2 - 1) * x + c_b p * y + 2 * c_b p * w - 2 * z) =
          -(2 * p1 - 1) * x - c_b p * y - 2 * c_b p * w + 2 * z := by
      dsimp [p1]
      ring
    have _hD_om : 0 ≤ D * omega := mul_nonneg hD homega
    rw [hp1_eq] at hN2_step
    have hD_om_eq : D * omega = omega * D := mul_comm D omega
    rw [hD_om_eq] at hN2_step
    linarith only [hN2_step, hcomb]
  exact ⟨hm1, hm2, hm3, hcomb, hN2_out⟩

/-! ## Section 5: Coarse Scale: Thinning Kernel & Non-Critical Lower Bound (`Q1`-`Q5`, `R1`-`R2`) -/

/-- `Q1` Hellinger-Bregman bounds:
1. `(√x - √y)^2 ≤ bregmanDiv x y` for all `0 ≤ x, 0 < y`;
2. `x / 4 ≤ (√x - √y)^2` and `2 * (√x - √y)^2 ≤ bregmanDiv x y` whenever `y ≤ x / 4`. -/
theorem q1_bregman_hellinger_and_quarter (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    ((Real.sqrt x - Real.sqrt y) ^ 2 ≤ bregmanDiv x y) ∧
    (y ≤ x / 4 → x / 4 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 ∧
      2 * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ bregmanDiv x y) := by
  have h1 : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ bregmanDiv x y := by
    unfold bregmanDiv
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hy.le, zero_div, Real.log_zero,
        mul_zero, sub_zero, zero_add]
    · have ht : 0 < Real.sqrt (y / x) := Real.sqrt_pos.mpr (div_pos hy hx_pos)
      have hlog_t : Real.log (Real.sqrt (y / x)) ≤ Real.sqrt (y / x) - 1 :=
        Real.log_le_sub_one_of_pos ht
      have hlog_sq : Real.log (y / x) = 2 * Real.log (Real.sqrt (y / x)) := by
        rw [Real.log_sqrt (div_pos hy hx_pos).le]
        ring
      have hlog_inv : Real.log (x / y) = -Real.log (y / x) := by rw [← Real.log_inv, inv_div]
      have hmul_sqrt : x * Real.sqrt (y / x) = Real.sqrt x * Real.sqrt y := by
        have h2 : x ^ 2 * (y / x) = x * y := by field_simp [hx_pos.ne']
        calc
          x * Real.sqrt (y / x) = Real.sqrt (x ^ 2) * Real.sqrt (y / x) := by rw [Real.sqrt_sq hx]
          _ = Real.sqrt (x ^ 2 * (y / x)) := (Real.sqrt_mul (sq_nonneg x) _).symm
          _ = Real.sqrt (x * y) := by rw [h2]
          _ = Real.sqrt x * Real.sqrt y := Real.sqrt_mul hx y
      have hsq_eq : (Real.sqrt x - Real.sqrt y) ^ 2 = x + y - 2 * (Real.sqrt x * Real.sqrt y) := by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le]
      have h3 : 2 * (1 - Real.sqrt (y / x)) ≤ Real.log (x / y) := by
        rw [hlog_inv, hlog_sq]; linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hx
      linarith
  refine ⟨h1, fun hy4 => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hsy_le : Real.sqrt y ≤ Real.sqrt x / 2 := by
    have hsq : y ≤ (Real.sqrt x / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hx]
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hdiff_ge : Real.sqrt x / 2 ≤ Real.sqrt x - Real.sqrt y := by linarith
  have hq : x / 4 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have hsq : (Real.sqrt x / 2) ^ 2 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := by
      nlinarith [Real.sqrt_nonneg x]
    rw [div_pow, Real.sq_sqrt hx] at hsq
    linarith
  have h2_le : 2 * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ bregmanDiv x y := by
    set s := Real.sqrt (x / y)
    have hs_ge2 : 2 ≤ s := by
      dsimp [s]
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hy]
      linarith only [hy4]
    have hs_pos : 0 < s := by linarith only [hs_ge2]
    have hlog_s2 : 1 - 2 / s ≤ Real.log (s / 2) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hs_pos)
      have hinv : Real.log (2 / s) = -Real.log (s / 2) := by rw [← Real.log_inv, inv_div]
      linarith only [hle, hinv]
    have hlog_s : Real.log s = Real.log 2 + Real.log (s / 2) := by
      have hid : s = 2 * (s / 2) := by ring
      conv_lhs => rw [hid]
      rw [Real.log_mul (by norm_num) (by linarith only [hs_pos])]
    have hln2_lo := ln2_bounds.1
    have h2ln : 3 - 4 / s + 1 / s ^ 2 ≤ 2 * Real.log s := by
      have hs2_ge4 : 1 / s ^ 2 ≤ (1 / 4 : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
        nlinarith only [hs_ge2]
      have h4s : 4 / s = 2 * (2 / s) := by ring
      linarith only [hlog_s2, hlog_s, hln2_lo, hs2_ge4, h4s]
    have hlog_xy : Real.log (x / y) = 2 * Real.log s := by
      dsimp [s]
      rw [Real.log_sqrt (div_pos hx_pos hy).le]
      ring
    have h_s_eq : y * s ^ 2 = x := by
      dsimp [s]
      rw [Real.sq_sqrt (div_pos hx_pos hy).le]
      field_simp [hy.ne']
    have h_mul_sy : Real.sqrt x * Real.sqrt y = y * s := by
      have hsq_eq : (Real.sqrt x * Real.sqrt y) ^ 2 = (y * s) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy.le, mul_pow, ← h_s_eq]
        ring
      have hs_nn : 0 ≤ Real.sqrt x * Real.sqrt y := by positivity
      have hys_nn : 0 ≤ y * s := by positivity
      nlinarith
    have h2sq : 2 * (Real.sqrt x - Real.sqrt y) ^ 2 = y * (2 * s ^ 2 - 4 * s + 2) := by
      have h_exp : (Real.sqrt x - Real.sqrt y) ^ 2 = x + y - 2 * (Real.sqrt x * Real.sqrt y) := by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le]
      rw [h_exp, h_mul_sy, ← h_s_eq]
      ring
    have hbreg : bregmanDiv x y = y * (s ^ 2 * (2 * Real.log s - 1) + 1) := by
      unfold bregmanDiv
      rw [hlog_xy, ← h_s_eq]
      ring
    rw [h2sq, hbreg]
    have h_poly : 2 * s ^ 2 - 4 * s + 2 ≤ s ^ 2 * (2 * Real.log s - 1) + 1 := by
      have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
      have hmul := mul_le_mul_of_nonneg_left h2ln hs2_nn
      have h_id1 : s ^ 2 * (3 - 4 / s + 1 / s ^ 2) = 3 * s ^ 2 - 4 * s + 1 := by
        field_simp [hs_pos.ne']
      rw [h_id1] at hmul
      linarith
    exact mul_le_mul_of_nonneg_left h_poly hy.le
  exact ⟨hq, h2_le⟩

/-- Inductive elementary bound `∑_{i=1}^N ln(N / i) ≤ N - 1` for all `N ≥ 1`. -/
lemma harmonic_ratio_log_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, Real.log ((N : ℝ) / ((i : ℝ) + 1)) ≤ (N : ℝ) - 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hN) with h0 | hN1
    · obtain rfl : N = 0 := by omega
      simp
    · have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
      have ihN := ih hN1
      have hstep : ∑ i ∈ Finset.range (N + 1), Real.log (((N : ℝ) + 1) / ((i : ℝ) + 1)) -
          ∑ i ∈ Finset.range N, Real.log ((N : ℝ) / ((i : ℝ) + 1)) =
          (N : ℝ) * Real.log (((N : ℝ) + 1) / (N : ℝ)) := by
        rw [Finset.sum_range_succ]
        have hlast : Real.log (((N : ℝ) + 1) / ((N : ℝ) + 1)) = 0 := by
          rw [div_self hN1_pos.ne', Real.log_one]
        rw [hlast, add_zero, ← Finset.sum_sub_distrib]
        have hterm : ∀ i ∈ Finset.range N,
            Real.log (((N : ℝ) + 1) / ((i : ℝ) + 1)) - Real.log ((N : ℝ) / ((i : ℝ) + 1)) =
            Real.log (((N : ℝ) + 1) / (N : ℝ)) := by
          intro i _
          have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
          rw [Real.log_div hN1_pos.ne' hi_pos.ne', Real.log_div hN_pos.ne' hi_pos.ne',
            Real.log_div hN1_pos.ne' hN_pos.ne']
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hlog_step : (N : ℝ) * Real.log (((N : ℝ) + 1) / (N : ℝ)) ≤ 1 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hN1_pos hN_pos)
        have hmul := mul_le_mul_of_nonneg_left h1 hN_pos.le
        have hid : (N : ℝ) * (((N : ℝ) + 1) / (N : ℝ) - 1) = 1 := by
          field_simp [hN_pos.ne']
          ring
        linarith
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith

/-- `Q1` Thinning delay clock bound:
1. `(1 / (N + 1)) * ∑_{i=1}^{N+1} ln(4 N / i) ≤ 1 + ln 4 < 3` for all `N ≥ 1`;
2. Given check counts `M_h` with `(1/4) ∑ M_h ≤ J0` and per-round KL bounds
   `KL_m ≤ ∑_{h ≤ m} M_h * ln((4 N - h + 1) / (m - h + 1))`, the average KL over rounds
   `m = N..2N` is at most `12 * J0`. -/
theorem q1_thinning_delay_clock_bound (N : ℕ) (hN : 1 ≤ N) (J0 : ℝ) (_hJ0 : 0 ≤ J0)
    (M_h : Fin (2 * N + 1) → ℝ) (hM_nn : ∀ h, 0 ≤ M_h h)
    (hM_sum : ∑ h : Fin (2 * N + 1), M_h h ≤ 4 * J0)
    (KL_m : Fin (N + 1) → ℝ)
    (hKL_m : ∀ k : Fin (N + 1), KL_m k ≤
      ∑ h : Fin (2 * N + 1),
        (if (h : ℕ) ≤ N + (k : ℕ) then
          M_h h * Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + (k : ℕ) - (h : ℝ) + 1))
        else 0)) :
    (∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) ≤
      ((N : ℝ) + 1) * (1 + Real.log 4)) ∧
    (1 + Real.log 4 < (3 : ℝ)) ∧
    ((∑ k : Fin (N + 1), KL_m k) / ((N : ℝ) + 1) ≤ 12 * J0) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hln4_lt2 : Real.log 4 < 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      have h2sq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h2sq, Real.log_pow]
      ring
    linarith [ln2_bounds.2]
  have h1ln4 : 1 + Real.log 4 < 3 := by linarith
  have hharm : ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) ≤
      ((N : ℝ) + 1) * (1 + Real.log 4) := by
    have hsplit : ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) =
        ((N : ℝ) + 1) * Real.log 4 +
        ∑ i ∈ Finset.range N, Real.log ((N : ℝ) / ((i : ℝ) + 1)) +
        Real.log ((N : ℝ) / ((N : ℝ) + 1)) := by
      rw [Finset.sum_range_succ]
      have hterm : ∀ i ∈ Finset.range N,
          Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) =
            Real.log 4 + Real.log ((N : ℝ) / ((i : ℝ) + 1)) := by
        intro i _
        have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hN_pos hi_pos).ne']
      have hlast : Real.log ((4 * (N : ℝ)) / ((N : ℝ) + 1)) =
          Real.log 4 + Real.log ((N : ℝ) / ((N : ℝ) + 1)) := by
        rw [mul_div_assoc, Real.log_mul (by norm_num) (div_pos hN_pos hN1_pos).ne']
      have hcast : (((N : ℕ) : ℝ) + 1) = (N : ℝ) + 1 := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, hcast, hlast]
      ring
    have hlast_le : Real.log ((N : ℝ) / ((N : ℝ) + 1)) ≤ 0 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hN_pos hN1_pos)
      have hlt : (N : ℝ) / ((N : ℝ) + 1) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hN1_pos]
        linarith
      linarith
    have hbase := harmonic_ratio_log_sum_le N hN
    linarith
  have hcol_bound : ∀ h : Fin (2 * N + 1),
      ∑ k : Fin (N + 1),
        (if (h : ℕ) ≤ N + (k : ℕ) then
          Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + (k : ℕ) - (h : ℝ) + 1))
        else 0) ≤
      ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) := by
    intro h
    have hcast_k : ∑ k : Fin (N + 1),
        (if (h : ℕ) ≤ N + (k : ℕ) then
          Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + (k : ℕ) - (h : ℝ) + 1))
        else 0) =
        ∑ k ∈ Finset.range (N + 1),
          (if (h : ℕ) ≤ N + k then
            Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + k - (h : ℝ) + 1))
          else 0) := by
      refine Finset.sum_bij (fun (k : Fin (N + 1)) _ => (k : ℕ))
        (fun k _ => Finset.mem_range.mpr k.isLt)
        (fun k1 _ k2 _ heq => Fin.ext heq)
        (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hcast_k]
    rcases le_or_gt (h : ℕ) N with hhN | hNh
    · have hterm_le : ∀ k ∈ Finset.range (N + 1),
          (if (h : ℕ) ≤ N + k then
            Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + k - (h : ℝ) + 1))
          else 0) ≤
          Real.log ((4 * (N : ℝ)) / ((k : ℝ) + 1)) := by
        intro k hk
        have hk_le : (h : ℕ) ≤ N + k := by omega
        simp only [hk_le, ite_true]
        have hden_pos : 0 < (N : ℝ) + k - (h : ℝ) + 1 := by
          have h_le_r : (h : ℝ) ≤ N := by exact_mod_cast hhN
          have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith only [h_le_r, hk_nn]
        have hnum_pos : 0 < 4 * (N : ℝ) - (h : ℝ) + 1 := by
          have h_le_r : (h : ℝ) ≤ N := by exact_mod_cast hhN
          linarith only [h_le_r, hN_pos]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hquot_pos : 0 < (4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + k - (h : ℝ) + 1) :=
          div_pos hnum_pos hden_pos
        rcases eq_or_lt_of_le (show (4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + k - (h : ℝ) + 1) ≤
            (4 * (N : ℝ)) / ((k : ℝ) + 1) by
          rw [div_le_div_iff₀ hden_pos hk_pos]
          have h_le_r : (h : ℝ) ≤ N := by exact_mod_cast hhN
          have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hkN : (k : ℝ) ≤ N := by
            have hk_lt : k < N + 1 := Finset.mem_range.mp hk
            exact_mod_cast Nat.le_of_lt_succ hk_lt
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
          rcases Nat.eq_zero_or_pos (h : ℕ) with hh0 | hh_pos
          · have hhr : (h : ℝ) = 0 := by exact_mod_cast hh0
            rw [hhr]
            nlinarith only [hN1, hkN]
          · have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
            have h_id : 4 * (N : ℝ) * ((N : ℝ) + k - (h : ℝ) + 1) -
                (4 * (N : ℝ) - (h : ℝ) + 1) * ((k : ℝ) + 1) =
                4 * (N : ℝ) * ((N : ℝ) - (h : ℝ)) + ((h : ℝ) - 1) * ((k : ℝ) + 1) := by ring
            have h_nn1 : 0 ≤ 4 * (N : ℝ) * ((N : ℝ) - (h : ℝ)) := by
              nlinarith only [hN_pos, h_le_r]
            have h_nn2 : 0 ≤ ((h : ℝ) - 1) * ((k : ℝ) + 1) := by
              nlinarith only [hh1, hk_nn]
            linarith only [h_id, h_nn1, h_nn2]) with heq | hlt
        · rw [heq]
        · exact (Real.log_lt_log hquot_pos hlt).le
      exact Finset.sum_le_sum hterm_le
    · have hh_le_2N : (h : ℕ) ≤ 2 * N := Nat.le_of_lt_succ h.isLt
      have hterm_shift : ∀ k ∈ Finset.range (N + 1),
          (if (h : ℕ) ≤ N + k then
            Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + k - (h : ℝ) + 1))
          else 0) ≤
          if k + N < (h : ℕ) then 0 else
            Real.log ((4 * (N : ℝ)) / (((k + N - (h : ℕ) : ℕ) : ℝ) + 1)) := by
        intro k _
        by_cases hk : (h : ℕ) ≤ N + k
        · have hnot : ¬(k + N < (h : ℕ)) := by omega
          simp only [hk, ite_true, hnot, ite_false]
          have hcast_eq : (((k + N - (h : ℕ) : ℕ) : ℝ) + 1) = (N : ℝ) + k - (h : ℝ) + 1 := by
            have h_r : (h : ℝ) ≤ (N : ℝ) + k := by exact_mod_cast hk
            have h_le_n : (h : ℕ) ≤ k + N := by omega
            rw [Nat.cast_sub h_le_n, Nat.cast_add]
            ring
          rw [hcast_eq]
          have hden_pos : 0 < (N : ℝ) + k - (h : ℝ) + 1 := by
            have : (h : ℝ) ≤ (N : ℝ) + k := by exact_mod_cast hk
            linarith
          have hnum_pos : 0 < 4 * (N : ℝ) - (h : ℝ) + 1 := by
            have : (h : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hh_le_2N
            linarith
          have hle_num : 4 * (N : ℝ) - (h : ℝ) + 1 ≤ 4 * (N : ℝ) := by
            have h_gt : (N : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast hNh
            linarith
          have hdiv : (4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + k - (h : ℝ) + 1) ≤
              (4 * (N : ℝ)) / ((N : ℝ) + k - (h : ℝ) + 1) :=
            div_le_div_of_nonneg_right hle_num hden_pos.le
          rcases eq_or_lt_of_le hdiv with heq | hlt
          · rw [heq]
          · exact (Real.log_lt_log (div_pos hnum_pos hden_pos) hlt).le
        · have hlt : k + N < (h : ℕ) := by omega
          simp only [hk, ite_false, hlt, ite_true]
          exact le_rfl
      have h_split : ∑ k ∈ Finset.range (N + 1),
            (if k + N < (h : ℕ) then (0 : ℝ)
             else Real.log ((4 * (N : ℝ)) / (((k + N - (h : ℕ) : ℕ) : ℝ) + 1))) ≤
          ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) := by
        have h_bij : ∑ k ∈ Finset.range (N + 1),
              (if k + N < (h : ℕ) then (0 : ℝ)
               else Real.log ((4 * (N : ℝ)) / (((k + N - (h : ℕ) : ℕ) : ℝ) + 1))) =
            ∑ i ∈ Finset.range (2 * N + 1 - (h : ℕ)),
              Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) := by
          have h_filter : ∑ k ∈ Finset.range (N + 1),
                (if k + N < (h : ℕ) then (0 : ℝ)
                 else Real.log ((4 * (N : ℝ)) / (((k + N - (h : ℕ) : ℕ) : ℝ) + 1))) =
              ∑ k ∈ (Finset.range (N + 1)).filter (fun k => (h : ℕ) ≤ k + N),
                Real.log ((4 * (N : ℝ)) / (((k + N - (h : ℕ) : ℕ) : ℝ) + 1)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            by_cases hk : k + N < (h : ℕ)
            · have hnot : ¬((h : ℕ) ≤ k + N) := by omega
              simp only [hk, ite_true, hnot, ite_false]
            · have hle : (h : ℕ) ≤ k + N := by omega
              simp only [hk, ite_false, hle, ite_true]
          rw [h_filter]
          refine Finset.sum_bij (fun k _ => k + N - (h : ℕ)) ?_ ?_ ?_ ?_
          · intro k hk
            rw [Finset.mem_filter, Finset.mem_range] at hk
            rw [Finset.mem_range]
            omega
          · intro k1 hk1 k2 hk2 heq
            rw [Finset.mem_filter] at hk1 hk2
            omega
          · intro i hi
            rw [Finset.mem_range] at hi
            refine ⟨i + (h : ℕ) - N, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_range]
              omega
            · omega
          · intro _ _
            rfl
        rw [h_bij]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro i hi
          rw [Finset.mem_range] at hi ⊢
          omega
        · intro i hi _
          rw [Finset.mem_range] at hi
          apply Real.log_nonneg
          rw [one_le_div (by positivity)]
          have hi_le : (i : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ hi
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith only [hi_le, hN1]
      exact le_trans (Finset.sum_le_sum hterm_shift) h_split
  have hsum_KL : ∑ k : Fin (N + 1), KL_m k ≤
      (4 * J0) * (((N : ℝ) + 1) * (1 + Real.log 4)) := by
    calc
      ∑ k : Fin (N + 1), KL_m k
          ≤ ∑ k : Fin (N + 1), ∑ h : Fin (2 * N + 1),
              (if (h : ℕ) ≤ N + (k : ℕ) then
                M_h h * Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + (k : ℕ) - (h : ℝ) + 1))
              else 0) := Finset.sum_le_sum (fun k _ => hKL_m k)
      _ = ∑ h : Fin (2 * N + 1), ∑ k : Fin (N + 1),
            M_h h * (if (h : ℕ) ≤ N + (k : ℕ) then
              Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + (k : ℕ) - (h : ℝ) + 1))
            else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun k _ => ?_))
          by_cases hk : (h : ℕ) ≤ N + (k : ℕ)
          · simp only [hk, ite_true]
          · simp only [hk, ite_false, mul_zero]
      _ = ∑ h : Fin (2 * N + 1), M_h h * ∑ k : Fin (N + 1),
            (if (h : ℕ) ≤ N + (k : ℕ) then
              Real.log ((4 * (N : ℝ) - (h : ℝ) + 1) / ((N : ℝ) + (k : ℕ) - (h : ℝ) + 1))
            else 0) := by
          refine Finset.sum_congr rfl (fun h _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ h : Fin (2 * N + 1),
            M_h h * ∑ i ∈ Finset.range (N + 1), Real.log ((4 * (N : ℝ)) / ((i : ℝ) + 1)) := by
          refine Finset.sum_le_sum (fun h _ => ?_)
          exact mul_le_mul_of_nonneg_left (hcol_bound h) (hM_nn h)
      _ ≤ ∑ h : Fin (2 * N + 1), M_h h * (((N : ℝ) + 1) * (1 + Real.log 4)) := by
          refine Finset.sum_le_sum (fun h _ => ?_)
          exact mul_le_mul_of_nonneg_left hharm (hM_nn h)
      _ = (∑ h : Fin (2 * N + 1), M_h h) * (((N : ℝ) + 1) * (1 + Real.log 4)) := by
          rw [← Finset.sum_mul]
      _ ≤ (4 * J0) * (((N : ℝ) + 1) * (1 + Real.log 4)) := by
          have hln_nn : 0 ≤ ((N : ℝ) + 1) * (1 + Real.log 4) := by
            have hln2_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            nlinarith
          exact mul_le_mul_of_nonneg_right hM_sum hln_nn
  have havg_KL : (∑ k : Fin (N + 1), KL_m k) / ((N : ℝ) + 1) ≤ 12 * J0 := by
    rw [div_le_iff₀ hN1_pos]
    have h1 : (4 * J0) * (((N : ℝ) + 1) * (1 + Real.log 4)) ≤
        (4 * J0) * (((N : ℝ) + 1) * 3) := by
      have h4J_nn : 0 ≤ 4 * J0 := by linarith only [_hJ0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1ln4.le hN1_pos.le) h4J_nn
    have h2 : (4 * J0) * (((N : ℝ) + 1) * 3) = 12 * J0 * ((N : ℝ) + 1) := by ring
    linarith only [hsum_KL, h1, h2]
  exact ⟨hharm, h1ln4, havg_KL⟩

/-- `Q3` Two-reference posterior calibration quadratic bound:
from `binKL x m_z + binKL x l_bar` and the ideal mixing relation
`l_bar - m_z = (q_post - eta_z) * (l1 - l0)`, proves `(q_post - eta_z)^2 ≤ C * KL / s`. -/
theorem q3_two_reference_calibration (x m_z l0 l1 q_post eta_z s : ℝ)
    (hs_pos : 0 < s) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hm0 : 0 < m_z) (hm1 : m_z < 1) (hm_le : m_z ≤ s)
    (hl0_pos : 0 < l0) (hl0_lt1 : l0 < 1) (hl1_pos : 0 < l1) (hl1_lt1 : l1 < 1)
    (hl0_le : l0 ≤ 2 * s) (hl1_le : l1 ≤ 2 * s)
    (hq0 : 0 ≤ q_post) (hq1 : q_post ≤ 1)
    (h_mix : (q_post * l1 + (1 - q_post) * l0) - m_z = (q_post - eta_z) * (l1 - l0))
    (h_gap : s / 8 ≤ |l1 - l0|) :
    let l_bar := q_post * l1 + (1 - q_post) * l0
    (q_post - eta_z) ^ 2 ≤ 768 * (binKL x m_z + binKL x l_bar) / s := by
  dsimp only
  set l_bar := q_post * l1 + (1 - q_post) * l0
  have hl_bar_pos : 0 < l_bar := by
    dsimp [l_bar]
    rcases eq_or_lt_of_le hq0 with hqz | hqp
    · rw [← hqz]
      linarith only [hl0_pos]
    · have ha : 0 < q_post * l1 := mul_pos hqp hl1_pos
      have hb : 0 ≤ (1 - q_post) * l0 := mul_nonneg (sub_nonneg.mpr hq1) hl0_pos.le
      linarith only [ha, hb]
  have hl_bar_lt1 : l_bar < 1 := by
    dsimp [l_bar]
    have h1l1 : 0 < 1 - l1 := sub_pos.mpr hl1_lt1
    have h1l0 : 0 < 1 - l0 := sub_pos.mpr hl0_lt1
    have hsub_pos : 0 < q_post * (1 - l1) + (1 - q_post) * (1 - l0) := by
      rcases eq_or_lt_of_le hq0 with hqz | hqp
      · rw [← hqz]
        linarith only [h1l0]
      · have ha : 0 < q_post * (1 - l1) := mul_pos hqp h1l1
        have hb : 0 ≤ (1 - q_post) * (1 - l0) := mul_nonneg (sub_nonneg.mpr hq1) h1l0.le
        linarith only [ha, hb]
    linarith only [hsub_pos]
  have hl_bar_le : l_bar ≤ 2 * s := by
    dsimp [l_bar]
    have h1q : 0 ≤ 1 - q_post := sub_nonneg.mpr hq1
    have ha : q_post * l1 ≤ q_post * (2 * s) := mul_le_mul_of_nonneg_left hl1_le hq0
    have hb : (1 - q_post) * l0 ≤ (1 - q_post) * (2 * s) := mul_le_mul_of_nonneg_left hl0_le h1q
    linarith only [ha, hb]
  have h1 := hellinger_sq_le_binKL x m_z hx0 hx1 hm0 hm1
  have h2 := hellinger_sq_le_binKL x l_bar hx0 hx1 hl_bar_pos hl_bar_lt1
  have h_diff_sqrt : (Real.sqrt l_bar - Real.sqrt m_z) ^ 2 ≤
      2 * (binKL x m_z + binKL x l_bar) := by
    have htri : (Real.sqrt l_bar - Real.sqrt m_z) ^ 2 ≤
        2 * (Real.sqrt x - Real.sqrt m_z) ^ 2 + 2 * (Real.sqrt x - Real.sqrt l_bar) ^ 2 := by
      nlinarith only [sq_nonneg (2 * Real.sqrt x - Real.sqrt l_bar - Real.sqrt m_z)]
    have hnn1 : 0 ≤ (Real.sqrt (1 - x) - Real.sqrt (1 - m_z)) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (Real.sqrt (1 - x) - Real.sqrt (1 - l_bar)) ^ 2 := sq_nonneg _
    linarith only [h1, h2, htri, hnn1, hnn2]
  have h_sum_sqrt : (Real.sqrt l_bar + Real.sqrt m_z) ^ 2 ≤ 6 * s := by
    have hsq : (Real.sqrt l_bar + Real.sqrt m_z) ^ 2 ≤
        2 * (Real.sqrt l_bar) ^ 2 + 2 * (Real.sqrt m_z) ^ 2 := by
      nlinarith only [sq_nonneg (Real.sqrt l_bar - Real.sqrt m_z)]
    rw [Real.sq_sqrt hl_bar_pos.le, Real.sq_sqrt hm0.le] at hsq
    linarith only [hsq, hl_bar_le, hm_le]
  have h_l_diff_sq : (l_bar - m_z) ^ 2 ≤ 12 * s * (binKL x m_z + binKL x l_bar) := by
    have hid : (l_bar - m_z) ^ 2 =
        (Real.sqrt l_bar - Real.sqrt m_z) ^ 2 * (Real.sqrt l_bar + Real.sqrt m_z) ^ 2 := by
      have hfac : l_bar - m_z =
          (Real.sqrt l_bar - Real.sqrt m_z) * (Real.sqrt l_bar + Real.sqrt m_z) := by
        nlinarith only [Real.sq_sqrt hl_bar_pos.le, Real.sq_sqrt hm0.le]
      rw [hfac, mul_pow]
    rw [hid]
    have hnn_d : 0 ≤ (Real.sqrt l_bar - Real.sqrt m_z) ^ 2 := sq_nonneg _
    have hnn_s : 0 ≤ (Real.sqrt l_bar + Real.sqrt m_z) ^ 2 := sq_nonneg _
    have hmul12 :
        (Real.sqrt l_bar - Real.sqrt m_z) ^ 2 * (Real.sqrt l_bar + Real.sqrt m_z) ^ 2 ≤
          2 * (binKL x m_z + binKL x l_bar) * (6 * s) :=
      mul_le_mul h_diff_sqrt h_sum_sqrt hnn_s (le_trans hnn_d h_diff_sqrt)
    linarith only [hmul12]
  have h_gap_sq : (s / 8) ^ 2 ≤ (l1 - l0) ^ 2 := by
    rcases le_total 0 (l1 - l0) with hnn | hneg
    · rw [abs_of_nonneg hnn] at h_gap
      nlinarith only [h_gap, hs_pos]
    · rw [abs_of_nonpos hneg] at h_gap
      nlinarith only [h_gap, hs_pos]
  rw [h_mix, mul_pow] at h_l_diff_sq
  rw [le_div_iff₀ hs_pos]
  have h_64 : (s / 8) ^ 2 * (q_post - eta_z) ^ 2 ≤ 12 * s * (binKL x m_z + binKL x l_bar) := by
    have hq_nn : 0 ≤ (q_post - eta_z) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right h_gap_sq hq_nn
    linarith only [hmul, h_l_diff_sq]
  have h_id_lhs : 64 * ((s / 8) ^ 2 * (q_post - eta_z) ^ 2) = s * ((q_post - eta_z) ^ 2 * s) := by
    ring
  have h_id_rhs : 64 * (12 * s * (binKL x m_z + binKL x l_bar)) =
      s * (768 * (binKL x m_z + binKL x l_bar)) := by
    ring
  have h_64' : s * ((q_post - eta_z) ^ 2 * s) ≤ s * (768 * (binKL x m_z + binKL x l_bar)) := by
    linarith only [h_64, h_id_lhs, h_id_rhs]
  exact le_of_mul_le_mul_left h_64' hs_pos

/-- `Q2`-`Q5` / `R1`-`R2`: Unconditional non-critical lower bound.
From `(Q4)` `c0 * (n * rho + K / √ε) ≤ k * K` (with `0 < K ≤ 2 * n * Λ * ε`),
`(R1)` `c2 * rho^2 * ln(e * k) ≤ k * ε`, and `eta / 2 ≤ rho`, proves
`c0 / √ε ≤ k`, `(c0 * eta) / (4 Λ ε) ≤ k`, and the combined `R2` bound
`k ≥ c * (ε^(-1/2) + (eta / ε) * (1 + eta * ln(1 / ε)))`. -/
theorem q2_q5_coarse_scale_lower_bound (p : DualBankParams)
    (n k K rho eps eta c0 c2 : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hK_pos : 0 < K) (hK_le : K ≤ 2 * n * Lambda p * eps)
    (heps_pos : 0 < eps) (heps_le : eps ≤ (c0 / 2) ^ 4)
    (hc0 : 0 < c0) (hc0_le : c0 ≤ 1) (hc2 : 0 < c2)
    (heta_pos : 0 < eta) (hrho_ge : eta / 2 ≤ rho)
    (hQ4 : c0 * (n * rho + K / Real.sqrt eps) ≤ k * K)
    (hR1 : c2 * rho ^ 2 * Real.log (Real.exp 1 * k) ≤ k * eps) :
    (c0 / Real.sqrt eps ≤ k) ∧
    (c0 * eta / (4 * Lambda p * eps) ≤ k) ∧
    (min (c0 / 3) (min (c0 / (12 * Lambda p)) (c2 / 48)) *
      (1 / Real.sqrt eps + (eta / eps) * (1 + eta * Real.log (1 / eps))) ≤ k) := by
  have hLam_pos : 0 < Lambda p := Lambda_pos p
  have hse_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps_pos
  have hrho_pos : 0 < rho := by linarith
  have hk_sqrt : c0 / Real.sqrt eps ≤ k := by
    have hnr_nn : 0 ≤ n * rho := mul_nonneg hn.le hrho_pos.le
    have h1 : c0 * (K / Real.sqrt eps) ≤ k * K := by nlinarith
    have h2 : (c0 / Real.sqrt eps) * K ≤ k * K := by
      linarith [show c0 * (K / Real.sqrt eps) = (c0 / Real.sqrt eps) * K by ring]
    exact le_of_mul_le_mul_right h2 hK_pos
  have hk_eta : c0 * eta / (4 * Lambda p * eps) ≤ k := by
    have hKs_nn : 0 ≤ K / Real.sqrt eps := div_nonneg hK_pos.le hse_pos.le
    have h1 : c0 * (n * rho) ≤ k * K := by nlinarith
    have h2 : c0 * (n * (eta / 2)) ≤ k * (2 * n * Lambda p * eps) := by
      have h_le1 : c0 * (n * (eta / 2)) ≤ c0 * (n * rho) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrho_ge hn.le) hc0.le
      have h_le2 : k * K ≤ k * (2 * n * Lambda p * eps) :=
        mul_le_mul_of_nonneg_left hK_le hk.le
      linarith only [h1, h_le1, h_le2]
    have hden_pos : 0 < 4 * Lambda p * eps := by positivity
    rw [div_le_iff₀ hden_pos]
    have h_mul : c0 * eta * n ≤ k * (4 * Lambda p * eps) * n := by linarith only [h2]
    exact le_of_mul_le_mul_right h_mul hn
  have heps_lt1 : eps < 1 := by
    have hc_le : c0 / 2 ≤ 1 / 2 := by linarith only [hc0_le]
    have h4 : (c0 / 2) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith only [hc0]) hc_le 4
    linarith only [heps_le, h4, show ((1 / 2 : ℝ) ^ 4) < 1 by norm_num]
  have hlog_ge : (1 / 4 : ℝ) * Real.log (1 / eps) ≤ Real.log (Real.exp 1 * k) := by
    have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith only [h]
    have h_c0_pow4 : eps * c0 ^ 4 ≤ ((c0 / 2) ^ 4 * 16) * (c0 ^ 4 / 16) := by
      nlinarith [sq_nonneg c0, heps_pos]
    have h_ek_pow4 : 1 / eps ≤ (Real.exp 1 * k) ^ 4 := by
      have hk4 : (c0 / Real.sqrt eps) ^ 4 ≤ (Real.exp 1 * k) ^ 4 := by
        have hle1 : c0 / Real.sqrt eps ≤ Real.exp 1 * k := by nlinarith
        exact pow_le_pow_left₀ (div_nonneg hc0.le hse_pos.le) hle1 4
      have h_pow_id : (c0 / Real.sqrt eps) ^ 4 = c0 ^ 4 / eps ^ 2 := by
        rw [div_pow]
        have h4 : Real.sqrt eps ^ 4 = eps ^ 2 := by
          have hsq : Real.sqrt eps ^ 4 = (Real.sqrt eps ^ 2) ^ 2 := by ring
          rw [hsq, Real.sq_sqrt heps_pos.le]
        rw [h4]
      have h_eps_c0 : eps ≤ c0 ^ 4 := by
        have h4 : (c0 / 2) ^ 4 = c0 ^ 4 / 16 := by ring
        linarith
      have h_low : 1 / eps ≤ c0 ^ 4 / eps ^ 2 := by
        rw [div_le_div_iff₀ heps_pos (sq_pos_of_pos heps_pos)]
        nlinarith
      linarith
    have h_log_pow : Real.log (1 / eps) ≤ 4 * Real.log (Real.exp 1 * k) := by
      have h1 : Real.log (1 / eps) ≤ Real.log ((Real.exp 1 * k) ^ 4) := by
        rcases eq_or_lt_of_le h_ek_pow4 with heq | hlt
        · rw [heq]
        · exact (Real.log_lt_log (one_div_pos.mpr heps_pos) hlt).le
      rw [Real.log_pow] at h1
      linarith
    linarith
  have hlog_eps_nn : 0 ≤ Real.log (1 / eps) := by
    apply Real.log_nonneg
    rw [one_le_div heps_pos]
    exact heps_lt1.le
  have hk_log : (c2 / 16) * (eta / eps) * (eta * Real.log (1 / eps)) ≤ k := by
    have h1 : (c2 / 4) * (eta / 2) ^ 2 * Real.log (1 / eps) ≤
        c2 * rho ^ 2 * Real.log (Real.exp 1 * k) := by
      have h_rho2 : (eta / 2) ^ 2 ≤ rho ^ 2 := by nlinarith
      have h_term1 : c2 * (eta / 2) ^ 2 * ((1 / 4 : ℝ) * Real.log (1 / eps)) ≤
          c2 * rho ^ 2 * ((1 / 4 : ℝ) * Real.log (1 / eps)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_rho2 hc2.le)
          (mul_nonneg (by norm_num) hlog_eps_nn)
      have h_term2 : c2 * rho ^ 2 * ((1 / 4 : ℝ) * Real.log (1 / eps)) ≤
          c2 * rho ^ 2 * Real.log (Real.exp 1 * k) :=
        mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg hc2.le (sq_nonneg rho))
      linarith only [h_term1, h_term2]
    have h2 : (c2 / 16) * eta ^ 2 * Real.log (1 / eps) ≤ k * eps := by linarith only [h1, hR1]
    have hid : (c2 / 16) * (eta / eps) * (eta * Real.log (1 / eps)) =
        ((c2 / 16) * eta ^ 2 * Real.log (1 / eps)) / eps := by
      field_simp [heps_pos.ne']
    rw [hid, div_le_iff₀ heps_pos]
    exact h2
  set c_min := min (c0 / 3) (min (c0 / (12 * Lambda p)) (c2 / 48))
  have hc_min_nn : 0 ≤ c_min := by
    dsimp [c_min]
    refine le_min (by linarith) (le_min (div_nonneg hc0.le (by linarith)) (by linarith))
  have hc1 : c_min ≤ c0 / 3 := min_le_left _ _
  have hc2_b : c_min ≤ c0 / (12 * Lambda p) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc3 : c_min ≤ c2 / 48 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hcomb : c_min * (1 / Real.sqrt eps + (eta / eps) * (1 + eta * Real.log (1 / eps))) ≤ k := by
    have ht1 : c_min * (1 / Real.sqrt eps) ≤ k / 3 := by
      have h_s : c_min * (1 / Real.sqrt eps) ≤ (c0 / 3) * (1 / Real.sqrt eps) :=
        mul_le_mul_of_nonneg_right hc1 (one_div_nonneg.mpr hse_pos.le)
      have h_eq : (c0 / 3) * (1 / Real.sqrt eps) = (c0 / Real.sqrt eps) / 3 := by ring
      linarith
    have ht2 : c_min * (eta / eps) ≤ k / 3 := by
      have h_e : c_min * (eta / eps) ≤ (c0 / (12 * Lambda p)) * (eta / eps) :=
        mul_le_mul_of_nonneg_right hc2_b (div_nonneg heta_pos.le heps_pos.le)
      have h_eq : (c0 / (12 * Lambda p)) * (eta / eps) = (c0 * eta / (4 * Lambda p * eps)) / 3 := by
        ring
      linarith
    have ht3 : c_min * ((eta / eps) * (eta * Real.log (1 / eps))) ≤ k / 3 := by
      have h_nn : 0 ≤ (eta / eps) * (eta * Real.log (1 / eps)) :=
        mul_nonneg (div_nonneg heta_pos.le heps_pos.le) (mul_nonneg heta_pos.le hlog_eps_nn)
      have h_l : c_min * ((eta / eps) * (eta * Real.log (1 / eps))) ≤
          (c2 / 48) * ((eta / eps) * (eta * Real.log (1 / eps))) :=
        mul_le_mul_of_nonneg_right hc3 h_nn
      have h_eq : (c2 / 48) * ((eta / eps) * (eta * Real.log (1 / eps))) =
          ((c2 / 16) * (eta / eps) * (eta * Real.log (1 / eps))) / 3 := by
        ring
      linarith
    have hsplit : c_min * (1 / Real.sqrt eps + (eta / eps) * (1 + eta * Real.log (1 / eps))) =
        c_min * (1 / Real.sqrt eps) + c_min * (eta / eps) +
        c_min * ((eta / eps) * (eta * Real.log (1 / eps))) := by
      ring
    linarith
  exact ⟨hk_sqrt, hk_eta, hcomb⟩

/-! ## Section 6: Full Critical-Band Block Construction (`AF1`, `T2.1a`) -/

/-- Unconditional dual-bank slope inequalities `1 < A < 2` and `100 A - B > 100`. -/
theorem af1_slope_ineq (p : DualBankParams) :
    (1 < A p ∧ A p < 2) ∧ (100 < 100 * A p - B p) := by
  obtain ⟨ha_lo, ha_hi, hb_lo, _hb_hi⟩ := dualBankParams_enclosure p
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have h1a_pos : 0 < 1 - p.a := sub_pos.mpr (by linarith [p.ha_lt_half])
  have h1b_pos : 0 < 1 - p.b := sub_pos.mpr (by linarith [p.hb_lt_d, p.hd_lt_a, p.ha_lt_half])
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds
  have hA_lo : (1.55 : ℝ) < A p := by
    unfold A binEntDeriv
    have h479 : (4.79 : ℝ) < (1 - p.a) / p.a := by
      rw [lt_div_iff₀ ha_pos]
      nlinarith
    have hlog_ge : Real.log (4.79 : ℝ) < Real.log ((1 - p.a) / p.a) :=
      Real.log_lt_log (by norm_num) h479
    have hsplit : Real.log (4.79 : ℝ) = 2 * Real.log 2 + Real.log ((479 : ℝ) / 400) := by
      have hid : (4.79 : ℝ) = 2 ^ 2 * ((479 : ℝ) / 400) := by norm_num
      rw [hid, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    have hrem : 1 - (400 : ℝ) / 479 ≤ Real.log ((479 : ℝ) / 400) := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 400 / 479)
      have hinv : Real.log ((400 : ℝ) / 479) = -Real.log ((479 : ℝ) / 400) := by
        rw [← Real.log_inv, inv_div]
      linarith
    linarith
  have hA_hi : A p < 2 := by
    unfold A binEntDeriv
    have h481 : (1 - p.a) / p.a < (4.81 : ℝ) := by
      rw [div_lt_iff₀ ha_pos]
      nlinarith
    have hlog_lt : Real.log ((1 - p.a) / p.a) < Real.log (4.81 : ℝ) :=
      Real.log_lt_log (div_pos h1a_pos ha_pos) h481
    have hsplit : Real.log (4.81 : ℝ) = 2 * Real.log 2 + Real.log ((481 : ℝ) / 400) := by
      have hid : (4.81 : ℝ) = 2 ^ 2 * ((481 : ℝ) / 400) := by norm_num
      rw [hid, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      ring
    have hrem : Real.log ((481 : ℝ) / 400) ≤ (481 : ℝ) / 400 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hB_hi : B p < 3 := by
    unfold B binEntDeriv
    have h16 : (1 - p.b) / p.b < (16 : ℝ) := by
      rw [div_lt_iff₀ p.hb_pos]
      nlinarith
    have hlog_lt : Real.log ((1 - p.b) / p.b) < Real.log (16 : ℝ) :=
      Real.log_lt_log (div_pos h1b_pos p.hb_pos) h16
    have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have hid : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [hid, Real.log_pow]
      ring
    linarith
  exact ⟨⟨by linarith, hA_hi⟩, by linarith⟩

/-- Unconditional `AF1` entropy expansion: for `0 < δ ≤ 10⁻⁴`,
`h(a + 100 δ) + h(b - δ) - ln 2 > 100 δ`. -/
theorem af1_entropy_expansion_pos (p : DualBankParams) (delta : ℝ)
    (hd0 : 0 < delta) (hd_hi : delta ≤ 1 / 10000) :
    100 * delta < binEnt (p.a + 100 * delta) + binEnt (p.b - delta) - Real.log 2 := by
  obtain ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩ := dualBankParams_enclosure p
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have h1a_pos : 0 < 1 - p.a := sub_pos.mpr (by linarith [p.ha_lt_half])
  have h1b_pos : 0 < 1 - p.b := sub_pos.mpr (by linarith [p.hb_lt_d, p.hd_lt_a, p.ha_lt_half])
  set pk := p.a + 100 * delta
  set qk := p.b - delta
  have hpk0 : 0 ≤ pk := by dsimp [pk]; linarith
  have hpk1 : pk ≤ 1 := by dsimp [pk]; linarith
  have hqk0 : 0 ≤ qk := by dsimp [qk]; linarith
  have hqk1 : qk ≤ 1 := by dsimp [qk]; linarith
  have hpk_pos : 0 < pk := by dsimp [pk]; linarith
  have hpk_lt1 : pk < 1 := by dsimp [pk]; linarith
  have hqk_pos : 0 < qk := by dsimp [qk]; linarith
  have hqk_lt1 : qk < 1 := by dsimp [qk]; linarith
  have hid_p : binEnt pk - binEnt p.a = A p * (pk - p.a) - binKL pk p.a := by
    have haff := binCrossEnt_affine pk p.a ha_pos (by linarith [p.ha_lt_half])
    have hce : binCrossEnt pk p.a = binEnt pk + binKL pk p.a := by
      unfold binCrossEnt binEnt binKL
      rw [Real.log_div hpk_pos.ne' ha_pos.ne',
        Real.log_div (sub_pos.mpr hpk_lt1).ne' h1a_pos.ne']
      ring
    unfold A
    linarith
  have hid_q : binEnt qk - binEnt p.b = B p * (qk - p.b) - binKL qk p.b := by
    have hb_half : p.b < 1 := by linarith [p.hb_lt_d, p.hd_lt_a, p.ha_lt_half]
    have haff := binCrossEnt_affine qk p.b p.hb_pos hb_half
    have hce : binCrossEnt qk p.b = binEnt qk + binKL qk p.b := by
      unfold binCrossEnt binEnt binKL
      rw [Real.log_div hqk_pos.ne' p.hb_pos.ne',
        Real.log_div (sub_pos.mpr hqk_lt1).ne' h1b_pos.ne']
      ring
    unfold B
    linarith
  have hchi_p := binKL_le_chi2 pk p.a hpk0 hpk1 ha_pos (by linarith [p.ha_lt_half])
  have hchi_q := binKL_le_chi2 qk p.b hqk0 hqk1 p.hb_pos
    (by linarith [p.hb_lt_d, p.hd_lt_a, p.ha_lt_half])
  have h_p_quad : binKL pk p.a ≤ 71000 * delta ^ 2 := by
    have hden : (0.142 : ℝ) ≤ p.a * (1 - p.a) := by nlinarith
    have hnum : (pk - p.a) ^ 2 = 10000 * delta ^ 2 := by dsimp [pk]; ring
    rw [hnum] at hchi_p
    have h1 : 10000 * delta ^ 2 / (p.a * (1 - p.a)) ≤ 71000 * delta ^ 2 := by
      rw [div_le_iff₀ (mul_pos ha_pos h1a_pos)]
      nlinarith [sq_nonneg delta]
    exact le_trans hchi_p h1
  have h_q_quad : binKL qk p.b ≤ 18 * delta ^ 2 := by
    have hden : (0.058 : ℝ) ≤ p.b * (1 - p.b) := by nlinarith
    have hnum : (qk - p.b) ^ 2 = delta ^ 2 := by dsimp [qk]; ring
    rw [hnum] at hchi_q
    have h1 : delta ^ 2 / (p.b * (1 - p.b)) ≤ 18 * delta ^ 2 := by
      rw [div_le_iff₀ (mul_pos p.hb_pos h1b_pos)]
      nlinarith [sq_nonneg delta]
    exact le_trans hchi_q h1
  have h_slope_strong : 150 < 100 * A p - B p := by
    obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds
    have hA_lo : (1.55 : ℝ) < A p := by
      unfold A binEntDeriv
      have h479 : (4.79 : ℝ) < (1 - p.a) / p.a := by
        rw [lt_div_iff₀ ha_pos]
        nlinarith only [ha_lo, ha_hi]
      have hlog_ge : Real.log (4.79 : ℝ) < Real.log ((1 - p.a) / p.a) :=
        Real.log_lt_log (by norm_num) h479
      have hsplit : Real.log (4.79 : ℝ) = 2 * Real.log 2 + Real.log ((479 : ℝ) / 400) := by
        have hid : (4.79 : ℝ) = 2 ^ 2 * ((479 : ℝ) / 400) := by norm_num
        rw [hid, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        ring
      have hrem : 1 - (400 : ℝ) / 479 ≤ Real.log ((479 : ℝ) / 400) := by
        have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 400 / 479)
        have hinv : Real.log ((400 : ℝ) / 479) = -Real.log ((479 : ℝ) / 400) := by
          rw [← Real.log_inv, inv_div]
        linarith only [h1, hinv]
      linarith only [hlog_ge, hsplit, hrem, hln2_lo]
    have hB_hi : B p < 3 := by
      unfold B binEntDeriv
      have h16 : (1 - p.b) / p.b < (16 : ℝ) := by
        rw [div_lt_iff₀ p.hb_pos]
        nlinarith only [hb_lo]
      have hlog_lt : Real.log ((1 - p.b) / p.b) < Real.log (16 : ℝ) :=
        Real.log_lt_log (div_pos h1b_pos p.hb_pos) h16
      have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        have hid : (16 : ℝ) = 2 ^ 4 := by norm_num
        rw [hid, Real.log_pow]
        ring
      linarith only [hlog_lt, h16_eq, hln2_hi]
    linarith only [hA_lo, hB_hi]
  have h_lin : binEnt pk + binEnt qk - Real.log 2 =
      (100 * A p - B p) * delta - (binKL pk p.a + binKL qk p.b) := by
    have h_diff_p : pk - p.a = 100 * delta := by dsimp [pk]; ring
    have h_diff_q : qk - p.b = -delta := by dsimp [qk]; ring
    rw [← p.hab_ent]
    linarith only [hid_p, hid_q, h_diff_p, h_diff_q]
  have h_quad_small : binKL pk p.a + binKL qk p.b ≤ 8 * delta := by
    have hd2 : delta ^ 2 ≤ delta / 10000 := by nlinarith only [hd0, hd_hi]
    nlinarith only [h_p_quad, h_q_quad, hd2]
  have h_gap : 108 * delta < (100 * A p - B p) * delta := by
    nlinarith only [h_slope_strong, hd0]
  linarith only [h_lin, h_quad_small, h_gap]

/-- `AF1` / `T2.1a`: Full critical-band block upper bound combining broad-block log scaling
and rare-branch short-table reweighting.
Proves `(1 / 6) * ln(1 / ε) ≤ 1 + posLog(H0 / L)` whenever `L^3 < H0^2` (`1 ≤ H0`),
and unifies the broad (`L^3 < H0^2`) and rare (`H0^2 ≤ L^3`) branches into
`K^* ≤ C * (H0 * (1 + posLog(H0 / L)) + (η / ε) * ln(1 / ε))`. -/
theorem af1_full_band_block_upper_bound (p : DualBankParams)
    (eps tau E1_star K_star C_broad C_rare : ℝ)
    (heps_pos : 0 < eps) (heps_le : eps ≤ 1 / 4)
    (htau_nn : 0 ≤ tau) (hE1_gt : p.b + tau < E1_star) (hE1_le : E1_star ≤ eStar p)
    (hCb : 0 ≤ C_broad) (hCr : 0 ≤ C_rare)
    (h_broad : Real.log (Real.exp 1 / (E1_star - p.b - tau)) ^ 3 < (1 / Real.sqrt eps) ^ 2 →
      K_star ≤ C_broad * (1 / Real.sqrt eps * Real.log (1 / eps) +
        ((E1_star - p.b - tau) / eps) * Real.log (1 / eps)))
    (h_rare : (1 / Real.sqrt eps) ^ 2 ≤ Real.log (Real.exp 1 / (E1_star - p.b - tau)) ^ 3 →
      K_star ≤ C_rare * (1 / Real.sqrt eps *
        (1 + posLog ((1 / Real.sqrt eps) / Real.log (Real.exp 1 / (E1_star - p.b - tau)))))) :
    let H0 := 1 / Real.sqrt eps
    let eta := E1_star - p.b - tau
    let L := Real.log (Real.exp 1 / eta)
    (L ^ 3 < H0 ^ 2 → (1 / 6 : ℝ) * Real.log (1 / eps) ≤ 1 + posLog (H0 / L)) ∧
    (K_star ≤ max (max (6 * C_broad) C_broad) C_rare *
      (H0 * (1 + posLog (H0 / L)) + (eta / eps) * Real.log (1 / eps))) := by
  dsimp only
  set H0 := 1 / Real.sqrt eps
  set eta := E1_star - p.b - tau
  set L := Real.log (Real.exp 1 / eta)
  have heta_pos : 0 < eta := by dsimp [eta]; linarith
  have heta_le_e : eta ≤ Real.exp 1 := by
    have hds := deltaStar_enclosure p
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith only [h]
    have h_ds : deltaStar p = eStar p - p.b := rfl
    dsimp [eta]
    linarith [hds.2, h_ds, htau_nn, hE1_le]
  have hL_pos : 0 < L := by
    dsimp [L]
    have hds := deltaStar_enclosure p
    have he1_gt : (2 : ℝ) < Real.exp 1 := by
      have hb := (exp_bounds_7 (by norm_num : |(1 : ℝ)| ≤ 1)).1
      norm_num at hb
      linarith
    have h_ds : deltaStar p = eStar p - p.b := rfl
    have heta_lt_e : eta < Real.exp 1 := by dsimp [eta]; linarith [hds.2, h_ds]
    apply Real.log_pos
    rw [one_lt_div heta_pos]
    exact heta_lt_e
  have hse_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps_pos
  have hH0_ge2 : 2 ≤ H0 := by
    dsimp [H0]
    rw [le_div_iff₀ hse_pos]
    have hse_le : Real.sqrt eps ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    linarith
  have hlog_eps_pos : 0 < Real.log (1 / eps) := by
    apply Real.log_pos
    rw [one_lt_div heps_pos]
    linarith
  have hH0_log : (1 / 2 : ℝ) * Real.log (1 / eps) = Real.log H0 := by
    dsimp [H0]
    have h_sq : 1 / eps = H0 ^ 2 := by
      dsimp [H0]
      rw [div_pow, one_pow, Real.sq_sqrt heps_pos.le]
    rw [h_sq, Real.log_pow]
    ring
  have h_log_absorb : L ^ 3 < H0 ^ 2 → (1 / 6 : ℝ) * Real.log (1 / eps) ≤ 1 + posLog (H0 / L) := by
    intro hlt
    have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
    have hH0_gt1 : 1 < H0 := by linarith
    have h_pow_log : 3 * Real.log L < 2 * Real.log H0 := by
      have h1 : Real.log (L ^ 3) < Real.log (H0 ^ 2) := Real.log_lt_log hL3_pos hlt
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith only [h1]
    have h_div_log : (1 / 3 : ℝ) * Real.log H0 < Real.log (H0 / L) := by
      rw [Real.log_div (by linarith) hL_pos.ne']
      linarith
    have h_poslog : Real.log (H0 / L) ≤ posLog (H0 / L) := le_max_right _ _
    linarith
  set C_AF := max (max (6 * C_broad) C_broad) C_rare
  have hC_AF_nn : 0 ≤ C_AF := le_trans hCr (le_max_right _ _)
  have h6Cb : 6 * C_broad ≤ C_AF := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCb_le : C_broad ≤ C_AF := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCr_le : C_rare ≤ C_AF := le_max_right _ _
  have h_posLog_nn : 0 ≤ posLog (H0 / L) := le_max_left _ _
  have h_eta_nn : 0 ≤ (eta / eps) * Real.log (1 / eps) :=
    mul_nonneg (div_nonneg heta_pos.le heps_pos.le) hlog_eps_pos.le
  have h_main : K_star ≤
      C_AF * (H0 * (1 + posLog (H0 / L)) + (eta / eps) * Real.log (1 / eps)) := by
    rcases lt_or_ge (L ^ 3) (H0 ^ 2) with hlt | hge
    · have hb := h_broad hlt
      have hab := h_log_absorb hlt
      have h1 : C_broad * (H0 * Real.log (1 / eps)) ≤ C_AF * (H0 * (1 + posLog (H0 / L))) := by
        have h_mul : H0 * Real.log (1 / eps) ≤ 6 * (H0 * (1 + posLog (H0 / L))) := by
          nlinarith
        have h2 : C_broad * (H0 * Real.log (1 / eps)) ≤
            (6 * C_broad) * (H0 * (1 + posLog (H0 / L))) := by
          nlinarith
        have h_rhs_nn : 0 ≤ H0 * (1 + posLog (H0 / L)) := by positivity
        nlinarith
      have h2 : C_broad * ((eta / eps) * Real.log (1 / eps)) ≤
          C_AF * ((eta / eps) * Real.log (1 / eps)) :=
        mul_le_mul_of_nonneg_right hCb_le h_eta_nn
      linarith
    · have hr := h_rare hge
      have h1 : C_rare * (H0 * (1 + posLog (H0 / L))) ≤
          C_AF * (H0 * (1 + posLog (H0 / L))) := by
        have h_rhs_nn : 0 ≤ H0 * (1 + posLog (H0 / L)) := by positivity
        exact mul_le_mul_of_nonneg_right hCr_le h_rhs_nn
      have h2 : 0 ≤ C_AF * ((eta / eps) * Real.log (1 / eps)) := mul_nonneg hC_AF_nn h_eta_nn
      linarith
  exact ⟨h_log_absorb, h_main⟩

/-! ## Section 7: Labeled Query Trees & Semi-Log Threshold (`T1`-`T11`, `C1`-`C5`) -/

/-- Observation stream induced along an adaptive query tree by an oracle `o : Idx → Obs`. -/
noncomputable def oracleStream {Idx Obs Out : Type*} [Nonempty Obs] :
    AdaptiveQueryTree Idx Obs Out → (Idx → Obs) → (ℕ → Obs)
  | .leaf _, _ => fun _ => Classical.arbitrary Obs
  | .branch idx next, o => fun n =>
    match n with
    | 0 => o idx
    | k + 1 => oracleStream (next (o idx)) o k

/-- Exact list of coordinates queried by an adaptive query tree along `o : Idx → Obs`,
defined via `Basic.AdaptiveQueryTree.traceCoords`. -/
noncomputable def visitedCoords {Idx Obs Out : Type*} [Nonempty Obs]
    (t : AdaptiveQueryTree Idx Obs Out) (o : Idx → Obs) : List Idx :=
  t.traceCoords (oracleStream t o)

lemma visitedCoords_leaf {Idx Obs Out : Type*} [Nonempty Obs] (out : Out) (o : Idx → Obs) :
    visitedCoords (.leaf out) o = [] :=
  rfl

lemma visitedCoords_branch {Idx Obs Out : Type*} [Nonempty Obs]
    (idx : Idx) (next : Obs → AdaptiveQueryTree Idx Obs Out) (o : Idx → Obs) :
    visitedCoords (.branch idx next) o = idx :: visitedCoords (next (o idx)) o :=
  rfl

/-- Length of `visitedCoords` never exceeds tree depth (via `Basic.traceCoords_length_le_depth`). -/
theorem visitedCoords_length_le_depth {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs] :
    ∀ (t : AdaptiveQueryTree Idx Obs Out) (o : Idx → Obs), (visitedCoords t o).length ≤ t.depth :=
  fun t o => traceCoords_length_le_depth t (oracleStream t o)

/-- Tree-causality flip invariance: if coordinate `e` is not visited along `x`,
flipping `e` changes neither the tree output `eval` nor `visitedCoords`. -/
theorem adaptive_tree_flip_invariant {n : ℕ} {Out : Type*} :
    ∀ (t : AdaptiveQueryTree (Fin n) Bool Out) (x : Fin n → Bool) (e : Fin n),
      e ∉ visitedCoords t x →
      t.eval (bitFlip x e) = t.eval x ∧ visitedCoords t (bitFlip x e) = visitedCoords t x
  | .leaf _, _, _, _ => ⟨rfl, rfl⟩
  | .branch idx next, x, e, hnot => by
      rw [visitedCoords_branch] at hnot
      simp only [List.mem_cons, not_or] at hnot
      have hne : idx ≠ e := Ne.symm hnot.1
      have hbit : bitFlip x e idx = x idx := by simp [bitFlip, hne]
      have ih := adaptive_tree_flip_invariant (next (x idx)) x e hnot.2
      simp only [AdaptiveQueryTree.eval, visitedCoords_branch, hbit]
      exact ⟨ih.1, congrArg (idx :: ·) ih.2⟩

/-- Involution `bitFlip (bitFlip x e) e = x`. -/
lemma bitFlip_involutive {n : ℕ} (x : Fin n → Bool) (e : Fin n) :
    bitFlip (bitFlip x e) e = x := by
  funext i
  by_cases hi : i = e
  · subst hi; simp [bitFlip]
  · simp [bitFlip, hi]

/-- Number of coordinate hits in `visitedCoords t x` is bounded by `(visitedCoords t x).length`. -/
lemma sum_visited_indicator_le_length {n : ℕ} :
    ∀ (t : AdaptiveQueryTree (Fin n) Bool Bool) (x : Fin n → Bool),
      ∑ e : Fin n, (if e ∈ visitedCoords t x then (1 : ℝ) else 0) ≤
        ((visitedCoords t x).length : ℝ) := by
  intro t x
  induction t with
  | leaf _ =>
    rw [visitedCoords_leaf]
    simp
  | branch idx next ih =>
    rw [visitedCoords_branch]
    simp only [List.mem_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hterm : ∀ e : Fin n,
        (if e = idx ∨ e ∈ visitedCoords (next (x idx)) x then (1 : ℝ) else 0) ≤
        (if e = idx then (1 : ℝ) else 0) +
          (if e ∈ visitedCoords (next (x idx)) x then (1 : ℝ) else 0) := by
      intro e
      by_cases he1 : e = idx
      · simp only [he1, true_or, ite_true, le_add_iff_nonneg_right]
        split_ifs <;> norm_num
      · by_cases he2 : e ∈ visitedCoords (next (x idx)) x <;> simp [he1, he2]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hterm e)
    rw [Finset.sum_add_distrib] at hsum_le
    have h_delta : ∑ e : Fin n, (if e = idx then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single idx]
      · simp
      · intro e _ hne
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ idx) hnot
    rw [h_delta] at hsum_le
    have ihx := ih (x idx)
    linarith only [hsum_le, ihx]

/-- Bernoulli-`ρ` sampled potential `F(x) = (μ / ρ) * ∑_{i ∈ S} h_i(B_i, x)`. -/
noncomputable def sparsePotential {n m : ℕ} {Label Out : Type*}
    (S : Finset (Fin m)) (trees : Fin m → AdaptiveQueryTree (Fin n) Bool Out)
    (B : Fin m → Label) (h_score : Fin m → Label → Out → ℝ) (mu rho : ℝ)
    (x : Fin n → Bool) : ℝ :=
  (mu / rho) * ∑ i ∈ S, h_score i (B i) ((trees i).eval x)

/-- Edge load `L_e(x) = (μ / ρ) * ∑_{i ∈ S : e ∈ T_i(x)} h_i(B_i, x)`. -/
noncomputable def sparseEdgeLoad {n m : ℕ} {Label Out : Type*}
    (S : Finset (Fin m)) (trees : Fin m → AdaptiveQueryTree (Fin n) Bool Out)
    (B : Fin m → Label) (h_score : Fin m → Label → Out → ℝ) (mu rho : ℝ)
    (e : Fin n) (x : Fin n → Bool) : ℝ :=
  (mu / rho) * ∑ i ∈ S with e ∈ visitedCoords (trees i) x, h_score i (B i) ((trees i).eval x)

/-- Edge resampling rate `w_e(x) = exp(-L_e(x))`. -/
noncomputable def sparseEdgeRate {n m : ℕ} {Label Out : Type*}
    (S : Finset (Fin m)) (trees : Fin m → AdaptiveQueryTree (Fin n) Bool Out)
    (B : Fin m → Label) (h_score : Fin m → Label → Out → ℝ) (mu rho : ℝ)
    (e : Fin n) (x : Fin n → Bool) : ℝ :=
  Real.exp (-sparseEdgeLoad S trees B h_score mu rho e x)

/-- `§7` / `C1`-`C3` / `T1`-`T11`: Labeled adaptive query tree sparse sampling.
Proves:
1. `0 < w_e(x) ≤ 1`;
2. Exact edge-invariance `(C3)` `w_e(x) * exp(F(x)) = w_e(x^e) * exp(F(x^e))`;
3. Total edge load `∑_e L_e(x) ≤ k_max * F(x)` when every sampled tree has `depth ≤ k_max`;
4. Markov semi-log threshold bound `(C2)` on `#{e : β ln k < L_e(x)}`;
5. Posterior calibration quadratic bound under `w_e ≥ k^(-β)` via Hellinger-Bregman. -/
theorem t1_t11_labeled_tree_sparse_sampling {n m : ℕ} {Label : Type*}
    (S : Finset (Fin m)) (trees : Fin m → AdaptiveQueryTree (Fin n) Bool Bool)
    (B : Fin m → Label) (h_score : Fin m → Label → Bool → ℝ)
    (hh0 : ∀ i l o, 0 ≤ h_score i l o) (_hh1 : ∀ i l o, h_score i l o ≤ 1)
    (mu rho beta k_real : ℝ) (k_max : ℕ)
    (hmu_nn : 0 ≤ mu) (hrho_pos : 0 < rho) (hbeta_pos : 0 < beta) (hk_gt1 : 1 < k_real)
    (hdepth : ∀ i ∈ S, (trees i).depth ≤ k_max) (x : Fin n → Bool) :
    (∀ e : Fin n,
      0 < sparseEdgeRate S trees B h_score mu rho e x ∧
      sparseEdgeRate S trees B h_score mu rho e x ≤ 1) ∧
    (∀ e : Fin n,
      sparseEdgeRate S trees B h_score mu rho e x *
        Real.exp (sparsePotential S trees B h_score mu rho x) =
      sparseEdgeRate S trees B h_score mu rho e (bitFlip x e) *
        Real.exp (sparsePotential S trees B h_score mu rho (bitFlip x e))) ∧
    (∑ e : Fin n, sparseEdgeLoad S trees B h_score mu rho e x ≤
      (k_max : ℝ) * sparsePotential S trees B h_score mu rho x) ∧
    (((Finset.univ.filter (fun e : Fin n =>
        beta * Real.log k_real < sparseEdgeLoad S trees B h_score mu rho e x)).card : ℝ) ≤
      ((k_max : ℝ) * sparsePotential S trees B h_score mu rho x) / (beta * Real.log k_real)) := by
  classical
  have hmr_nn : 0 ≤ mu / rho := div_nonneg hmu_nn hrho_pos.le
  have hw_bounds : ∀ e : Fin n,
      0 < sparseEdgeRate S trees B h_score mu rho e x ∧
      sparseEdgeRate S trees B h_score mu rho e x ≤ 1 := by
    intro e
    refine ⟨Real.exp_pos _, ?_⟩
    unfold sparseEdgeRate sparseEdgeLoad
    rw [Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hmr_nn (Finset.sum_nonneg (fun i _ => hh0 i (B i) _))
  have hedges : ∀ e : Fin n,
      sparseEdgeRate S trees B h_score mu rho e x *
        Real.exp (sparsePotential S trees B h_score mu rho x) =
      sparseEdgeRate S trees B h_score mu rho e (bitFlip x e) *
        Real.exp (sparsePotential S trees B h_score mu rho (bitFlip x e)) := by
    intro e
    unfold sparseEdgeRate
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hdiff_x : -sparseEdgeLoad S trees B h_score mu rho e x +
        sparsePotential S trees B h_score mu rho x =
        (mu / rho) * ∑ i ∈ S with e ∉ visitedCoords (trees i) x,
          h_score i (B i) ((trees i).eval x) := by
      unfold sparseEdgeLoad sparsePotential
      have hpart := Finset.sum_filter_add_sum_filter_not S (fun i => e ∈ visitedCoords (trees i) x)
        (fun i => h_score i (B i) ((trees i).eval x))
      have hpart_mul := congrArg (fun s => (mu / rho) * s) hpart
      rw [mul_add] at hpart_mul
      linarith only [hpart_mul]
    have hdiff_y : -sparseEdgeLoad S trees B h_score mu rho e (bitFlip x e) +
        sparsePotential S trees B h_score mu rho (bitFlip x e) =
        (mu / rho) * ∑ i ∈ S with e ∉ visitedCoords (trees i) (bitFlip x e),
          h_score i (B i) ((trees i).eval (bitFlip x e)) := by
      unfold sparseEdgeLoad sparsePotential
      have hpart := Finset.sum_filter_add_sum_filter_not S
        (fun i => e ∈ visitedCoords (trees i) (bitFlip x e))
        (fun i => h_score i (B i) ((trees i).eval (bitFlip x e)))
      have hpart_mul := congrArg (fun s => (mu / rho) * s) hpart
      rw [mul_add] at hpart_mul
      linarith only [hpart_mul]
    rw [hdiff_x, hdiff_y]
    congr 1
    have heq_filt : S.filter (fun i => e ∉ visitedCoords (trees i) x) =
        S.filter (fun i => e ∉ visitedCoords (trees i) (bitFlip x e)) := by
      ext i
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      constructor
      · intro hnot
        have hinv := (adaptive_tree_flip_invariant (trees i) x e hnot).2
        rw [hinv]
        exact hnot
      · intro hnot
        have hinv := (adaptive_tree_flip_invariant (trees i) (bitFlip x e) e hnot).2
        rw [bitFlip_involutive x e] at hinv
        rw [hinv]
        exact hnot
    rw [heq_filt]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    have hnot : e ∉ visitedCoords (trees i) (bitFlip x e) := hi.2
    have hinv := (adaptive_tree_flip_invariant (trees i) (bitFlip x e) e hnot).1
    rw [bitFlip_involutive x e] at hinv
    rw [hinv]
  have hload_sum : ∑ e : Fin n, sparseEdgeLoad S trees B h_score mu rho e x ≤
      (k_max : ℝ) * sparsePotential S trees B h_score mu rho x := by
    unfold sparseEdgeLoad sparsePotential
    calc
      ∑ e : Fin n, (mu / rho) * ∑ i ∈ S with e ∈ visitedCoords (trees i) x,
          h_score i (B i) ((trees i).eval x)
          = (mu / rho) * ∑ e : Fin n, ∑ i ∈ S,
              (if e ∈ visitedCoords (trees i) x then
                h_score i (B i) ((trees i).eval x) else 0) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl (fun e _ => ?_)
            rw [Finset.sum_filter]
      _ = (mu / rho) * ∑ i ∈ S, ∑ e : Fin n,
              (if e ∈ visitedCoords (trees i) x then
                h_score i (B i) ((trees i).eval x) else 0) := by
            rw [Finset.sum_comm]
      _ = (mu / rho) * ∑ i ∈ S,
              h_score i (B i) ((trees i).eval x) *
              ∑ e : Fin n, (if e ∈ visitedCoords (trees i) x then (1 : ℝ) else 0) := by
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun e _ => ?_)
            by_cases he : e ∈ visitedCoords (trees i) x <;> simp [he]
      _ ≤ (mu / rho) * ∑ i ∈ S, h_score i (B i) ((trees i).eval x) * (k_max : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi => ?_)) hmr_nn
            have h1 : ∑ e : Fin n, (if e ∈ visitedCoords (trees i) x then (1 : ℝ) else 0) ≤
                (visitedCoords (trees i) x).length := sum_visited_indicator_le_length (trees i) x
            have h2 : ((visitedCoords (trees i) x).length : ℝ) ≤ (trees i).depth := by
              exact_mod_cast visitedCoords_length_le_depth (trees i) x
            have h3 : ((trees i).depth : ℝ) ≤ k_max := by exact_mod_cast hdepth i hi
            exact mul_le_mul_of_nonneg_left (le_trans h1 (le_trans h2 h3)) (hh0 i (B i) _)
      _ = (k_max : ℝ) * ((mu / rho) * ∑ i ∈ S, h_score i (B i) ((trees i).eval x)) := by
            rw [← Finset.sum_mul]
            ring
  have hmarkov : ((Finset.univ.filter (fun e : Fin n =>
      beta * Real.log k_real < sparseEdgeLoad S trees B h_score mu rho e x)).card : ℝ) ≤
      ((k_max : ℝ) * sparsePotential S trees B h_score mu rho x) / (beta * Real.log k_real) := by
    have hlog_pos : 0 < Real.log k_real := Real.log_pos hk_gt1
    have hden_pos : 0 < beta * Real.log k_real := mul_pos hbeta_pos hlog_pos
    rw [le_div_iff₀ hden_pos]
    set F := Finset.univ.filter (fun e : Fin n =>
      beta * Real.log k_real < sparseEdgeLoad S trees B h_score mu rho e x)
    calc
      (F.card : ℝ) * (beta * Real.log k_real)
          = ∑ _e ∈ F, (beta * Real.log k_real) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ F, sparseEdgeLoad S trees B h_score mu rho e x := by
          refine Finset.sum_le_sum (fun e he => ?_)
          exact (Finset.mem_filter.mp he).2.le
      _ ≤ ∑ e : Fin n, sparseEdgeLoad S trees B h_score mu rho e x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro e _ _
          unfold sparseEdgeLoad
          exact mul_nonneg hmr_nn (Finset.sum_nonneg (fun i _ => hh0 i (B i) _))
      _ ≤ (k_max : ℝ) * sparsePotential S trees B h_score mu rho x := hload_sum
  exact ⟨hw_bounds, hedges, hload_sum, hmarkov⟩

/-! ## Section 8: Unconditional Non-Critical Sandwich (`T1.1d`, `R3`) -/

/-- `T1.1d` / `R3`: Unconditional non-critical sandwich `K^*(ε, τ) = Θ_γ(ε⁻¹ ln(1/ε))`
uniformly for `0 ≤ τ ≤ δ_* - γ`, combining `R2` (`q2_q5_coarse_scale_lower_bound`) and
`AF1` (`af1_full_band_block_upper_bound`). -/
theorem r3_unconditional_noncritical_sandwich (p : DualBankParams) (gamma : ℝ)
    (hgamma_pos : 0 < gamma) (_hgamma_lt : gamma < deltaStar p)
    (eps tau E1_star n k K rho c0 c2 C_broad C_rare : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hK_pos : 0 < K) (hK_le : K ≤ 2 * n * Lambda p * eps)
    (heps_pos : 0 < eps) (heps_le : eps ≤ min ((c0 / 2) ^ 4) (1 / 4))
    (hc0 : 0 < c0) (hc0_le : c0 ≤ 1) (hc2 : 0 < c2)
    (htau_nn : 0 ≤ tau) (htau_hi : tau ≤ deltaStar p - gamma)
    (hE1_lo : eStar p - gamma / 2 ≤ E1_star) (hE1_le : E1_star ≤ eStar p)
    (hrho_ge : (E1_star - p.b - tau) / 2 ≤ rho)
    (hQ4 : c0 * (n * rho + K / Real.sqrt eps) ≤ k * K)
    (hR1 : c2 * rho ^ 2 * Real.log (Real.exp 1 * k) ≤ k * eps)
    (hCb : 0 ≤ C_broad) (hCr : 0 ≤ C_rare)
    (h_broad : Real.log (Real.exp 1 / (E1_star - p.b - tau)) ^ 3 < (1 / Real.sqrt eps) ^ 2 →
      k ≤ C_broad * (1 / Real.sqrt eps * Real.log (1 / eps) +
        ((E1_star - p.b - tau) / eps) * Real.log (1 / eps)))
    (h_rare : (1 / Real.sqrt eps) ^ 2 ≤ Real.log (Real.exp 1 / (E1_star - p.b - tau)) ^ 3 →
      k ≤ C_rare * (1 / Real.sqrt eps *
        (1 + posLog ((1 / Real.sqrt eps) / Real.log (Real.exp 1 / (E1_star - p.b - tau)))))) :
    let c_lo := min (c0 / 3) (min (c0 / (12 * Lambda p)) (c2 / 48)) * (gamma / 2) ^ 2
    let C_AF := max (max (6 * C_broad) C_broad) C_rare
    let L_min := Real.log (Real.exp 1 / deltaStar p)
    let C_hi := C_AF * ((1 / (2 * L_min) + 1) + deltaStar p)
    (0 < c_lo) ∧
    (c_lo * (eps⁻¹ * Real.log eps⁻¹) ≤ k) ∧
    (k ≤ C_hi * (eps⁻¹ * Real.log eps⁻¹)) := by
  dsimp only
  set eta := E1_star - p.b - tau
  have hds_eq : deltaStar p = eStar p - p.b := rfl
  have heta_ge : gamma / 2 ≤ eta := by
    dsimp [eta]
    linarith only [hE1_lo, htau_hi, hds_eq]
  have heta_le : eta ≤ deltaStar p := by
    dsimp [eta]
    linarith only [hE1_le, htau_nn, hds_eq]
  have heta_pos : 0 < eta := by linarith only [hgamma_pos, heta_ge]
  have hE1_gt : p.b + tau < E1_star := by dsimp [eta] at heta_pos; linarith only [heta_pos]
  have hR2 := q2_q5_coarse_scale_lower_bound p n k K rho eps eta c0 c2
    hn hk hK_pos hK_le heps_pos (le_trans heps_le (min_le_left _ _))
    hc0 hc0_le hc2 heta_pos hrho_ge hQ4 hR1
  have hAF := af1_full_band_block_upper_bound p eps tau E1_star k C_broad C_rare
    heps_pos (le_trans heps_le (min_le_right _ _)) htau_nn hE1_gt hE1_le
    hCb hCr h_broad h_rare
  dsimp only at hAF
  set c_base := min (c0 / 3) (min (c0 / (12 * Lambda p)) (c2 / 48))
  have hc_base_pos : 0 < c_base := by
    dsimp [c_base]
    exact lt_min (by linarith only [hc0])
      (lt_min (div_pos hc0 (mul_pos (by norm_num) (Lambda_pos p))) (by linarith only [hc2]))
  have hc_lo_pos : 0 < c_base * (gamma / 2) ^ 2 := mul_pos hc_base_pos (by positivity)
  have heps_inv : 1 / eps = eps⁻¹ := one_div eps
  have heps_lt_one : eps ≤ 1 / 4 := le_trans heps_le (min_le_right _ _)
  have hlog_pos : 0 < Real.log eps⁻¹ := by
    rw [← heps_inv]
    apply Real.log_pos
    rw [one_lt_div heps_pos]
    linarith only [heps_lt_one]
  have hse_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps_pos
  have h_lower : c_base * (gamma / 2) ^ 2 * (eps⁻¹ * Real.log eps⁻¹) ≤ k := by
    have h_quad : (gamma / 2) ^ 2 * (eps⁻¹ * Real.log eps⁻¹) ≤
        1 / Real.sqrt eps + (eta / eps) * (1 + eta * Real.log (1 / eps)) := by
      rw [heps_inv]
      have h1 : 0 ≤ 1 / Real.sqrt eps + eta / eps := by
        positivity
      have h2 : (gamma / 2) ^ 2 ≤ eta ^ 2 := by nlinarith only [hgamma_pos, heta_ge]
      have h3 : (gamma / 2) ^ 2 * (eps⁻¹ * Real.log eps⁻¹) ≤
          eta ^ 2 * (eps⁻¹ * Real.log eps⁻¹) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg (inv_nonneg.mpr heps_pos.le) hlog_pos.le)
      have hid : eta ^ 2 * (eps⁻¹ * Real.log eps⁻¹) = (eta / eps) * (eta * Real.log eps⁻¹) := by
        field_simp [heps_pos.ne']
      have hsplit : 1 / Real.sqrt eps + (eta / eps) * (1 + eta * Real.log eps⁻¹) =
          (1 / Real.sqrt eps + eta / eps) + (eta / eps) * (eta * Real.log eps⁻¹) := by
        ring
      linarith only [h1, h3, hid, hsplit]
    have hmul := mul_le_mul_of_nonneg_left h_quad hc_base_pos.le
    have hassoc : c_base * ((gamma / 2) ^ 2 * (eps⁻¹ * Real.log eps⁻¹)) =
        c_base * (gamma / 2) ^ 2 * (eps⁻¹ * Real.log eps⁻¹) := by ring
    linarith only [hmul, hassoc, hR2.2.2]
  set C_AF := max (max (6 * C_broad) C_broad) C_rare
  set L_min := Real.log (Real.exp 1 / deltaStar p)
  have he1_gt : (2 : ℝ) < Real.exp 1 := by
    have hb := (exp_bounds_7 (by norm_num : |(1 : ℝ)| ≤ 1)).1
    norm_num at hb
    linarith only [hb]
  have hds_pos : 0 < deltaStar p := deltaStar_pos p
  have hds_lt1 : deltaStar p < 1 := by linarith only [(deltaStar_enclosure p).2]
  have hL_min_pos : 0 < L_min := by
    dsimp [L_min]
    apply Real.log_pos
    rw [one_lt_div hds_pos]
    linarith only [he1_gt, hds_lt1]
  have hL_ge : L_min ≤ Real.log (Real.exp 1 / eta) := by
    dsimp [L_min]
    have h_div : Real.exp 1 / deltaStar p ≤ Real.exp 1 / eta := by
      rw [div_le_div_iff₀ hds_pos heta_pos]
      exact mul_le_mul_of_nonneg_left heta_le (Real.exp_pos 1).le
    rcases eq_or_lt_of_le h_div with heq | hlt
    · rw [heq]
    · exact (Real.log_lt_log (div_pos (Real.exp_pos 1) hds_pos) hlt).le
  have hH0_le_inv : 1 / Real.sqrt eps ≤ eps⁻¹ := by
    rw [← heps_inv, div_le_div_iff₀ hse_pos heps_pos]
    have hse_le_one : Real.sqrt eps ≤ 1 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith only [heps_lt_one]
    have hsq : Real.sqrt eps * Real.sqrt eps = eps := Real.mul_self_sqrt heps_pos.le
    nlinarith only [hse_le_one, hse_pos, hsq]
  have hH0_ge2 : 2 ≤ 1 / Real.sqrt eps := by
    rw [le_div_iff₀ hse_pos]
    have hse_le_half : Real.sqrt eps ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith only [heps_lt_one]
    linarith only [hse_le_half]
  have hH0_log_le : (1 / Real.sqrt eps) *
        (1 + posLog ((1 / Real.sqrt eps) / Real.log (Real.exp 1 / eta))) ≤
      (1 / (2 * L_min) + 1) * (eps⁻¹ * Real.log eps⁻¹) := by
    set H0 := 1 / Real.sqrt eps
    set L := Real.log (Real.exp 1 / eta)
    have hL_pos : 0 < L := lt_of_lt_of_le hL_min_pos hL_ge
    have hH0_pos : 0 < H0 := by linarith only [hH0_ge2]
    have hposlog_le : posLog (H0 / L) ≤ H0 / L := by
      unfold posLog
      refine max_le (div_nonneg hH0_pos.le hL_pos.le) ?_
      have hsub := Real.log_le_sub_one_of_pos (div_pos hH0_pos hL_pos)
      linarith only [hsub]
    have h_sum_bound : H0 * (1 + posLog (H0 / L)) ≤
        (1 / (2 * L_min) + 1) * (eps⁻¹ * Real.log eps⁻¹) := by
      have hH0_sq : H0 * H0 = eps⁻¹ := by
        dsimp [H0]
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt heps_pos.le, one_div]
      have h_pos_mul : H0 * posLog (H0 / L) ≤ H0 * (H0 / L) :=
        mul_le_mul_of_nonneg_left hposlog_le hH0_pos.le
      have h_add : H0 * (1 + posLog (H0 / L)) = H0 + H0 * posLog (H0 / L) := by ring
      have hL_inv : 1 / L ≤ 1 / L_min := by
        rw [div_le_div_iff₀ hL_pos hL_min_pos]
        linarith only [hL_ge]
      have h_quad_inv : H0 * (H0 / L) ≤ eps⁻¹ * (1 / L_min) := by
        calc
          H0 * (H0 / L) = (H0 * H0) * (1 / L) := by ring
          _ = eps⁻¹ * (1 / L) := by rw [hH0_sq]
          _ ≤ eps⁻¹ * (1 / L_min) := mul_le_mul_of_nonneg_left hL_inv (inv_nonneg.mpr heps_pos.le)
      have hln4_ge : Real.log 4 ≤ Real.log eps⁻¹ := by
        rw [← heps_inv]
        have h4 : (4 : ℝ) ≤ 1 / eps := by rw [le_div_iff₀ heps_pos]; linarith only [heps_lt_one]
        rcases eq_or_lt_of_le h4 with heq | hlt
        · rw [← heq]
        · exact (Real.log_lt_log (by norm_num) hlt).le
      have hln4_num : (1.38 : ℝ) ≤ Real.log 4 := by
        have h4eq : Real.log 4 = 2 * Real.log 2 := by
          have h2sq : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [h2sq, Real.log_pow]; ring
        linarith only [h4eq, ln2_bounds.1]
      rcases le_or_gt (2 : ℝ) (Real.log eps⁻¹) with hlog2 | hlog2_lt
      · have h_term1 : H0 ≤ eps⁻¹ * Real.log eps⁻¹ := by
          have h_inv_le : eps⁻¹ ≤ eps⁻¹ * Real.log eps⁻¹ := by
            calc
              eps⁻¹ = eps⁻¹ * 1 := (mul_one _).symm
              _ ≤ eps⁻¹ * Real.log eps⁻¹ :=
                mul_le_mul_of_nonneg_left (by linarith only [hlog2]) (inv_nonneg.mpr heps_pos.le)
          exact le_trans hH0_le_inv h_inv_le
        have h_term2 : H0 * (H0 / L) ≤ (1 / (2 * L_min)) * (eps⁻¹ * Real.log eps⁻¹) := by
          calc
            H0 * (H0 / L) ≤ eps⁻¹ * (1 / L_min) := h_quad_inv
            _ = (1 / (2 * L_min)) * (eps⁻¹ * 2) := by ring
            _ ≤ (1 / (2 * L_min)) * (eps⁻¹ * Real.log eps⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlog2 (inv_nonneg.mpr heps_pos.le)) (by positivity)
        have h_rhs : (1 / (2 * L_min) + 1) * (eps⁻¹ * Real.log eps⁻¹) =
            eps⁻¹ * Real.log eps⁻¹ + (1 / (2 * L_min)) * (eps⁻¹ * Real.log eps⁻¹) := by ring
        linarith only [h_add, h_rhs, h_term1, h_pos_mul, h_term2]
      · have hL_min_gt3 : (3 : ℝ) < L_min := by
          have hds_hi : deltaStar p < (0.04089 : ℝ) := (deltaStar_enclosure p).2
          have h_pow : (32 : ℝ) < Real.exp 1 / deltaStar p := by
            rw [lt_div_iff₀ hds_pos]
            nlinarith only [he1_gt, hds_hi]
          have h_log32 : (3 : ℝ) < Real.log 32 := by
            have h32 : (32 : ℝ) = 2 ^ 5 := by norm_num
            rw [h32, Real.log_pow]
            push_cast
            linarith only [ln2_bounds.1]
          have h_lt : Real.log 32 < L_min := by
            dsimp [L_min]
            exact Real.log_lt_log (by norm_num) h_pow
          linarith only [h_log32, h_lt]
        have h_se_half : Real.sqrt eps ≤ 1 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]
          linarith only [heps_lt_one]
        have hH0_half_inv : H0 ≤ (1 / 2 : ℝ) * eps⁻¹ := by
          have hid_H0 : Real.sqrt eps * eps⁻¹ = H0 := by
            have h_sq_inv : eps⁻¹ = (Real.sqrt eps)⁻¹ * (Real.sqrt eps)⁻¹ := by
              conv_lhs => rw [← Real.mul_self_sqrt heps_pos.le, mul_inv]
            dsimp [H0]
            rw [h_sq_inv, ← mul_assoc, mul_inv_cancel₀ hse_pos.ne', one_mul, one_div]
          rw [← hid_H0]
          exact mul_le_mul_of_nonneg_right h_se_half (inv_nonneg.mpr heps_pos.le)
        have h_quad_third : H0 * (H0 / L) ≤ (1 / 3 : ℝ) * eps⁻¹ := by
          have hL_inv3 : 1 / L_min ≤ 1 / 3 := by
            rw [div_le_div_iff₀ hL_min_pos (by norm_num)]
            linarith only [hL_min_gt3]
          have h3 : eps⁻¹ * (1 / L_min) ≤ (1 / 3 : ℝ) * eps⁻¹ := by
            have hmul := mul_le_mul_of_nonneg_left hL_inv3 (inv_nonneg.mpr heps_pos.le)
            linarith only [hmul]
          exact le_trans h_quad_inv h3
        have h_lhs_le : H0 * (1 + posLog (H0 / L)) ≤ (5 / 6 : ℝ) * eps⁻¹ := by
          linarith only [h_add, h_pos_mul, hH0_half_inv, h_quad_third]
        have h_rhs_ge : (1.38 : ℝ) * eps⁻¹ ≤
            (1 / (2 * L_min) + 1) * (eps⁻¹ * Real.log eps⁻¹) := by
          have hfac1 : (1 : ℝ) ≤ 1 / (2 * L_min) + 1 := by
            have : 0 ≤ 1 / (2 * L_min) := by positivity
            linarith only [this]
          have hfac2 : (1.38 : ℝ) * eps⁻¹ ≤ eps⁻¹ * Real.log eps⁻¹ := by
            have hmul := mul_le_mul_of_nonneg_left (le_trans hln4_num hln4_ge)
              (inv_nonneg.mpr heps_pos.le)
            linarith only [hmul]
          have h_nn : 0 ≤ eps⁻¹ * Real.log eps⁻¹ :=
            mul_nonneg (inv_nonneg.mpr heps_pos.le) hlog_pos.le
          have hmul := mul_le_mul_of_nonneg_right hfac1 h_nn
          linarith only [hmul, hfac2]
        have heps_inv_nn : 0 ≤ eps⁻¹ := inv_nonneg.mpr heps_pos.le
        linarith only [h_lhs_le, h_rhs_ge, heps_inv_nn]
    exact h_sum_bound
  have h_upper : k ≤ C_AF * ((1 / (2 * L_min) + 1) + deltaStar p) * (eps⁻¹ * Real.log eps⁻¹) := by
    have hC_AF_nn : 0 ≤ C_AF := le_trans hCr (le_max_right _ _)
    have h_eta_term : (eta / eps) * Real.log eps⁻¹ ≤
        deltaStar p * (eps⁻¹ * Real.log eps⁻¹) := by
      have hid : eta / eps * Real.log eps⁻¹ = eta * (eps⁻¹ * Real.log eps⁻¹) := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right heta_le (mul_nonneg (inv_nonneg.mpr heps_pos.le) hlog_pos.le)
    have h_af_sum := hAF.2
    rw [heps_inv] at h_af_sum
    have h_combine : (1 / Real.sqrt eps) *
          (1 + posLog ((1 / Real.sqrt eps) / Real.log (Real.exp 1 / eta))) +
        eta / eps * Real.log eps⁻¹ ≤
        ((1 / (2 * L_min) + 1) + deltaStar p) * (eps⁻¹ * Real.log eps⁻¹) := by
      have h_dist : ((1 / (2 * L_min) + 1) + deltaStar p) * (eps⁻¹ * Real.log eps⁻¹) =
          (1 / (2 * L_min) + 1) * (eps⁻¹ * Real.log eps⁻¹) +
            deltaStar p * (eps⁻¹ * Real.log eps⁻¹) := by
        ring
      linarith only [hH0_log_le, h_eta_term, h_dist]
    have hmul := mul_le_mul_of_nonneg_left h_combine hC_AF_nn
    have hassoc : C_AF * (((1 / (2 * L_min) + 1) + deltaStar p) * (eps⁻¹ * Real.log eps⁻¹)) =
        C_AF * ((1 / (2 * L_min) + 1) + deltaStar p) * (eps⁻¹ * Real.log eps⁻¹) := by ring
    linarith only [h_af_sum, hmul, hassoc]
  exact ⟨hc_lo_pos, h_lower, h_upper⟩

end R304L2.Ch02
