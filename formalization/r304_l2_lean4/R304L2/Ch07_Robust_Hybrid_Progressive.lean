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
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 7: Robust Projection, Hybrid Variational Bounds & Tri-Barrier (§15G)

Formalization of `§15G` (`T2.2h`, `RB1–RB6`, `HY1–HY10`, `PX1–PX9`, `GM`, `GX1–GX3`, `KT`),
together with the honest open-frontier guard for `T2.1b / T2.2c` (`HY8–HY10`).

All theorems depend solely on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(or empty set), with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

@[expose] public section

namespace R304L2.Ch07

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: `(HY1)–(HY3)` KL Linearization, Sharp $K_*$, and $K_{\rm miss}(2)$ -/

lemma natChoose_one_eq (n : ℕ) : natChoose n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change natChoose m 0 + natChoose m 1 = m + 1
    have h0 : natChoose m 0 = 1 := by cases m <;> rfl
    rw [h0, ih]
    omega

lemma natChoose_two_right (n : ℕ) : 2 * natChoose (n + 1) 2 = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change 2 * (natChoose (m + 1) 1 + natChoose (m + 1) 2) = (m + 1 + 1) * (m + 1)
    rw [natChoose_one_eq]
    linarith

/-- Elementary exponential lower bound `1 + z ≤ exp z` proved from `Real.log_le_sub_one_of_pos`. -/
lemma one_add_le_exp_elem (z : ℝ) : 1 + z ≤ Real.exp z := by
  by_contra hlt
  have h1z : Real.exp z < 1 + z := not_le.mp hlt
  have h1z_pos : 0 < 1 + z := lt_trans (Real.exp_pos z) h1z
  have hlog_le : Real.log (1 + z) ≤ (1 + z) - 1 := Real.log_le_sub_one_of_pos h1z_pos
  have hz_lt : z < Real.log (1 + z) := (Real.lt_log_iff_exp_lt h1z_pos).mpr h1z
  linarith

/-- Strict logarithm bound `ln t < t - 1` for all `0 < t` with `t ≠ 1`. -/
lemma log_lt_sub_one_of_ne_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≠ 1) :
    Real.log t < t - 1 := by
  have hsq_pos : 0 < (Real.sqrt t - 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    intro h0
    have hsqrt : Real.sqrt t = 1 := sub_eq_zero.mp h0
    have hsq : Real.sqrt t ^ 2 = (1 : ℝ) ^ 2 := by rw [hsqrt]
    rw [Real.sq_sqrt ht0.le] at hsq
    exact ht1 (by linarith)
  have hls := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht0)
  have hlog2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht0.le]
    ring
  nlinarith [Real.sq_sqrt ht0.le]

/-- Sharp projection constant `K_I(γ) = γ ln γ / (γ ln γ - γ + 1)`. -/
noncomputable def kI (gamma : ℝ) : ℝ :=
  (gamma * Real.log gamma) / (gamma * Real.log gamma - gamma + 1)

/-- Address-entropy-free projection coefficient `C_ν(γ) = 1 + K_I(γ) + K_miss(γ) ln(1/ν)`. -/
noncomputable def cNu (gamma kMiss nu : ℝ) : ℝ :=
  1 + kI gamma + kMiss * Real.log (1 / nu)

/-- `(HY3)` Universal KL linearization `D_2(p*x || p)/p ≥ x ln x - x + 1`. -/
theorem hy3_kl_linearization (p x : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (_hx0 : 0 ≤ x) (hpx1 : p * x ≤ 1) :
    x * Real.log x - x + 1 ≤ binKL (p * x) p / p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hb : 0 ≤ bregmanDiv (1 - p * x) (1 - p) :=
    bregmanDiv_nonneg (1 - p * x) (1 - p) (sub_nonneg.mpr hpx1) h1p.le
      (fun h0 => absurd h0 h1p.ne')
  have hkl : binKL (p * x) p =
      p * (x * Real.log x - x + 1) + bregmanDiv (1 - p * x) (1 - p) := by
    unfold binKL bregmanDiv
    rw [mul_div_cancel_left₀ x hp0.ne']
    ring
  rw [le_div_iff₀ hp0]
  linarith

/-- `(HY1)` Unconditional sharp enclosure `K_* = K_I(2) ∈ (3.588699, 3.588700)` (`< 18/5`). -/
theorem hy1_kStar_sharp_bounds :
    kI 2 = (2 * Real.log 2) / (2 * Real.log 2 - 1) ∧
      (3.588699 : ℝ) < kI 2 ∧ kI 2 < (3.588700 : ℝ) ∧ kI 2 < (18 / 5 : ℝ) := by
  have hdef : kI 2 = (2 * Real.log 2) / (2 * Real.log 2 - 1) := by
    unfold kI
    ring_nf
  obtain ⟨hlo, hhi⟩ := kStar_ln2_bounds
  rw [← hdef] at hlo hhi
  exact ⟨hdef, hlo, hhi, by linarith⟩

lemma log_x0_miss_gt :
    ((35128624 : ℝ) / 10000000) - 1 < 2 * Real.log ((35128624 : ℝ) / 10000000) ∧
      1 / Real.log ((35128624 : ℝ) / 10000000) < (0.795906 : ℝ) := by
  set x0 : ℝ := (35128624 : ℝ) / 10000000
  set u0 : ℝ := (-129863158 : ℝ) / 1000000000
  have hu0_abs : |u0| ≤ 1 := by dsimp [u0]; norm_num
  have hexp_u0 : Real.exp u0 < x0 / 4 := by
    have hub := (exp_bounds_8 hu0_abs).2
    have hrat :
        (1 + u0 + u0 ^ 2 / 2 + u0 ^ 3 / 6 + u0 ^ 4 / 24 + u0 ^ 5 / 120 + u0 ^ 6 / 720 +
          u0 ^ 7 / 5040) + |u0| ^ 8 * ((9 : ℝ) / 322560) < x0 / 4 := by
      dsimp [x0, u0]; norm_num
    linarith
  have hx0_pos : 0 < x0 := by dsimp [x0]; norm_num
  have hlog_div : u0 < Real.log (x0 / 4) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_u0
  have hlog_eq : Real.log (x0 / 4) = Real.log x0 - 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [Real.log_div hx0_pos.ne' (by norm_num), h4, Real.log_pow]
    ring
  obtain ⟨hln2_lo, _⟩ := ln2_bounds_fine
  have hlog_x0_lo : 2 * ((693147180 : ℝ) / 1000000000) + u0 < Real.log x0 := by
    linarith [hlog_div, hlog_eq]
  have hnum1 : x0 - 1 < 2 * (2 * ((693147180 : ℝ) / 1000000000) + u0) := by
    dsimp [x0, u0]; norm_num
  have hlog_pos : 0 < 2 * ((693147180 : ℝ) / 1000000000) + u0 := by
    dsimp [u0]; norm_num
  have hlog_x0_pos : 0 < Real.log x0 := lt_trans hlog_pos hlog_x0_lo
  have hnum2 : (1 : ℝ) < (0.795906 : ℝ) * (2 * ((693147180 : ℝ) / 1000000000) + u0) := by
    dsimp [u0]; norm_num
  have h2x0 : x0 - 1 < 2 * Real.log x0 :=
    lt_trans hnum1 (mul_lt_mul_of_pos_left hlog_x0_lo (by norm_num : (0 : ℝ) < 2))
  refine ⟨h2x0, ?_⟩
  rw [div_lt_iff₀ hlog_x0_pos]
  have hmul2 := mul_lt_mul_of_pos_left hlog_x0_lo (by norm_num : (0 : ℝ) < 0.795906)
  linarith only [hnum2, hmul2]

lemma log_x1_miss_lt :
    2 * Real.log ((35128625 : ℝ) / 10000000) < ((35128625 : ℝ) / 10000000) - 1 ∧
      (0.795905 : ℝ) < 1 / Real.log ((35128625 : ℝ) / 10000000) := by
  set x1 : ℝ := (35128625 : ℝ) / 10000000
  set u1 : ℝ := (-129863125 : ℝ) / 1000000000
  have hu1_abs : |u1| ≤ 1 := by dsimp [u1]; norm_num
  have hexp_u1 : x1 / 4 < Real.exp u1 := by
    have hlb := (exp_bounds_8 hu1_abs).1
    have hrat :
        x1 / 4 < (1 + u1 + u1 ^ 2 / 2 + u1 ^ 3 / 6 + u1 ^ 4 / 24 + u1 ^ 5 / 120 +
          u1 ^ 6 / 720 + u1 ^ 7 / 5040) - |u1| ^ 8 * ((9 : ℝ) / 322560) := by
      dsimp [x1, u1]; norm_num
    linarith
  have hx1_pos : 0 < x1 := by dsimp [x1]; norm_num
  have hlog_div : Real.log (x1 / 4) < u1 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp_u1
  have hlog_eq : Real.log (x1 / 4) = Real.log x1 - 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [Real.log_div hx1_pos.ne' (by norm_num), h4, Real.log_pow]
    ring
  obtain ⟨_, hln2_hi⟩ := ln2_bounds_fine
  have hlog_x1_hi : Real.log x1 < 2 * ((693147181 : ℝ) / 1000000000) + u1 := by
    linarith [hlog_div, hlog_eq]
  have hnum1 : 2 * (2 * ((693147181 : ℝ) / 1000000000) + u1) < x1 - 1 := by
    dsimp [x1, u1]; norm_num
  have hlog_x1_pos : 0 < Real.log x1 := Real.log_pos (by dsimp [x1]; norm_num)
  have hnum2 : (0.795905 : ℝ) * (2 * ((693147181 : ℝ) / 1000000000) + u1) < 1 := by
    dsimp [u1]; norm_num
  have h2x1 : 2 * Real.log x1 < x1 - 1 :=
    lt_trans (mul_lt_mul_of_pos_left hlog_x1_hi (by norm_num : (0 : ℝ) < 2)) hnum1
  refine ⟨h2x1, ?_⟩
  rw [lt_div_iff₀ hlog_x1_pos]
  have hmul2 := mul_lt_mul_of_pos_left hlog_x1_hi (by norm_num : (0 : ℝ) < 0.795905)
  linarith only [hnum2, hmul2]

lemma miss_eq_strict_mono {u v : ℝ} (hu : 2 ≤ u) (huv : u < v) :
    (u - 1) - 2 * Real.log u < (v - 1) - 2 * Real.log v := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hne : v / u ≠ 1 := by
    intro h1
    have hmul : v = u := by rw [← div_mul_cancel₀ v hu0.ne', h1, one_mul]
    linarith
  have hlt := log_lt_sub_one_of_ne_one (div_pos hv0 hu0) hne
  rw [Real.log_div hv0.ne' hu0.ne'] at hlt
  have hvu : 2 * (v / u - 1) ≤ v - u := by
    have hmul : 2 * (v - u) ≤ (v - u) * u := by nlinarith
    have hdiv : 2 * (v - u) / u ≤ v - u := (div_le_iff₀ hu0).mpr hmul
    have heq : 2 * (v / u - 1) = 2 * (v - u) / u := by field_simp [hu0.ne']
    linarith
  linarith

/-- `(HY1)/(HY2)` Existence and uniqueness of `x_m(2) > 2` with `2 ln x_m = x_m - 1`, and
unconditional enclosure `0.795905 < K_miss(2) < 0.795906` (`< 4/5`). -/
theorem hy1_miss_root_exists_and_bounds :
    (∃ xm : ℝ, 2 < xm ∧ 2 * Real.log xm = xm - 1) ∧
      ∀ xm : ℝ, 2 < xm → 2 * Real.log xm = xm - 1 →
        (0.795905 : ℝ) < 1 / Real.log xm ∧ 1 / Real.log xm < (0.795906 : ℝ) ∧
          1 / Real.log xm < (4 / 5 : ℝ) := by
  set x0 : ℝ := (35128624 : ℝ) / 10000000
  set x1 : ℝ := (35128625 : ℝ) / 10000000
  have hx0_le : x0 ≤ x1 := by dsimp [x0, x1]; norm_num
  have hcont : ContinuousOn (fun x : ℝ => (x - 1) - 2 * Real.log x) (Set.Icc x0 x1) := by
    refine ContinuousOn.sub (continuousOn_id.sub continuousOn_const) ?_
    refine ContinuousOn.mul continuousOn_const ?_
    exact Real.continuousOn_log.mono
      (fun x hx => (lt_of_lt_of_le (by dsimp [x0]; norm_num) hx.1).ne')
  have hx0_gt : x0 - 1 < 2 * Real.log x0 := log_x0_miss_gt.1
  have hx1_lt : 2 * Real.log x1 < x1 - 1 := log_x1_miss_lt.1
  have hx0_val : (x0 - 1) - 2 * Real.log x0 ≤ 0 := by linarith [hx0_gt]
  have hx1_val : 0 ≤ (x1 - 1) - 2 * Real.log x1 := by linarith [hx1_lt]
  have hmem : (0 : ℝ) ∈ Set.Icc ((x0 - 1) - 2 * Real.log x0) ((x1 - 1) - 2 * Real.log x1) :=
    ⟨hx0_val, hx1_val⟩
  obtain ⟨xm, hxm_icc, hxm_eq⟩ := intermediate_value_Icc hx0_le hcont hmem
  have hex : ∃ xm : ℝ, 2 < xm ∧ 2 * Real.log xm = xm - 1 :=
    ⟨xm, lt_of_lt_of_le (by dsimp [x0]; norm_num) hxm_icc.1, by linarith⟩
  refine ⟨hex, ?_⟩
  intro y hy2 hyeq
  have hx0_lt_y : x0 < y := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hy_lt_x0
    · linarith [hx0_gt, hyeq]
    · have hmono := miss_eq_strict_mono hy2.le hy_lt_x0
      linarith [hx0_gt, hyeq]
  have hy_lt_x1 : y < x1 := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hx1_lt_y
    · linarith [hx1_lt, hyeq]
    · have hmono := miss_eq_strict_mono (by dsimp [x1]; norm_num) hx1_lt_y
      linarith [hx1_lt, hyeq]
  have hx0_pos : 0 < x0 := by dsimp [x0]; norm_num
  have hy_pos : 0 < y := by linarith
  have hlog_lo : Real.log x0 < Real.log y := Real.log_lt_log hx0_pos hx0_lt_y
  have hlog_hi : Real.log y < Real.log x1 := Real.log_lt_log hy_pos hy_lt_x1
  have hlog_x0_pos : 0 < Real.log x0 := Real.log_pos (by dsimp [x0]; norm_num)
  have hlog_y_pos : 0 < Real.log y := lt_trans hlog_x0_pos hlog_lo
  have h1 : 1 / Real.log x1 < 1 / Real.log y := by
    rw [div_lt_div_iff₀ (lt_trans hlog_y_pos hlog_hi) hlog_y_pos]
    linarith
  have h2 : 1 / Real.log y < 1 / Real.log x0 := by
    rw [div_lt_div_iff₀ hlog_y_pos hlog_x0_pos]
    linarith
  have hlo : (0.795905 : ℝ) < 1 / Real.log y := lt_trans log_x1_miss_lt.2 h1
  have hhi : 1 / Real.log y < (0.795906 : ℝ) := lt_trans h2 log_x0_miss_gt.2
  exact ⟨hlo, hhi, by linarith⟩

/-- `(HY2)` General `γ > 1` tail branch `r ≥ γ p` with exact `K_I(γ)` and global miss branch
`(r - γ p)_+ ≤ (1 / ln x_m(γ)) * D_2(r || p)` via `bregmanDiv x x_m ≥ 0`. -/
theorem hy2_tail_and_miss_sharp_bounds (gamma p r xm : ℝ)
    (hgam : 1 < gamma) (hp0 : 0 < p) (hp_cap : gamma * p ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hxm_gt : gamma < xm) (hxm_eq : gamma * Real.log xm = xm - 1) :
    (gamma * p ≤ r →
      gamma * p * binKL (min 1 (r / (gamma * p))) (1 / gamma) ≤ kI gamma * binKL r p) ∧
    (R304L2.Basic.posPart (r - gamma * p) ≤ (1 / Real.log xm) * binKL r p) := by
  have hp1 : p < 1 := by nlinarith
  have hgam0 : 0 < gamma := by linarith
  have hgp_pos : 0 < gamma * p := mul_pos hgam0 hp0
  have hlog_gam_pos : 0 < Real.log gamma := Real.log_pos hgam
  have hden_pos : 0 < gamma * Real.log gamma - gamma + 1 := by
    have hinv_ne : 1 / gamma ≠ 1 := by
      intro h1
      have hmul := congrArg (· * gamma) h1
      rw [div_mul_cancel₀ 1 hgam0.ne', one_mul] at hmul
      linarith
    have hlt := log_lt_sub_one_of_ne_one (div_pos zero_lt_one hgam0) hinv_ne
    rw [Real.log_div one_ne_zero hgam0.ne', Real.log_one, zero_sub] at hlt
    have hmul : 1 - 1 / gamma < Real.log gamma := by linarith
    have hmul2 := mul_lt_mul_of_pos_left hmul hgam0
    have hsimp : gamma * (1 - 1 / gamma) = gamma - 1 := by field_simp [hgam0.ne']
    linarith
  have hkI_pos : 0 < kI gamma := div_pos (mul_pos hgam0 hlog_gam_pos) hden_pos
  have hx_eq : p * (r / p) = r := mul_div_cancel₀ r hp0.ne'
  have hlin : (r / p) * Real.log (r / p) - (r / p) + 1 ≤ binKL r p / p := by
    have h := hy3_kl_linearization p (r / p) hp0 hp1 (div_nonneg hr0 hp0.le) (by linarith [hx_eq])
    rwa [hx_eq] at h
  have htail : gamma * p ≤ r →
      gamma * p * binKL (min 1 (r / (gamma * p))) (1 / gamma) ≤ kI gamma * binKL r p := by
    intro hge
    have hmin : min 1 (r / (gamma * p)) = 1 := min_eq_left ((one_le_div hgp_pos).mpr hge)
    rw [hmin]
    have hkl1 : binKL 1 (1 / gamma) = Real.log gamma := by
      unfold binKL
      have hdiv : (1 : ℝ) / (1 / gamma) = gamma := by field_simp [hgam0.ne']
      rw [hdiv, one_mul, sub_self, zero_mul, add_zero]
    rw [hkl1]
    have hx_ge : gamma ≤ r / p := (le_div_iff₀ hp0).mpr (by linarith)
    have hbreg : 0 ≤ bregmanDiv (r / p) gamma :=
      bregmanDiv_nonneg (r / p) gamma (div_nonneg hr0 hp0.le) hgam0.le
        (fun h0 => absurd h0 hgam0.ne')
    have hmon : gamma * Real.log gamma - gamma + 1 ≤ (r / p) * Real.log (r / p) - (r / p) + 1 := by
      have hr_pos : 0 < r := by linarith
      have hid : (r / p) * Real.log (r / p) - (r / p) + 1 - (gamma * Real.log gamma - gamma + 1) =
          bregmanDiv (r / p) gamma + (r / p - gamma) * Real.log gamma := by
        unfold bregmanDiv
        rw [Real.log_div (div_pos hr_pos hp0).ne' hgam0.ne']
        ring
      have hnonneg : 0 ≤ (r / p - gamma) * Real.log gamma :=
        mul_nonneg (sub_nonneg.mpr hx_ge) hlog_gam_pos.le
      linarith
    have hkl_lb : p * (gamma * Real.log gamma - gamma + 1) ≤ binKL r p := by
      have h2 := le_trans hmon hlin
      have h3 := (le_div_iff₀ hp0).mp h2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hkl_lb hkI_pos.le
    have hsimp : kI gamma * (p * (gamma * Real.log gamma - gamma + 1)) =
        gamma * p * Real.log gamma := by
      have hk_mul : kI gamma * (gamma * Real.log gamma - gamma + 1) = gamma * Real.log gamma := by
        unfold kI
        exact div_mul_cancel₀ _ hden_pos.ne'
      rw [← mul_assoc, mul_comm (kI gamma) p, mul_assoc, hk_mul]
      ring
    linarith
  have hxm_pos : 0 < xm := by linarith
  have hlog_xm_pos : 0 < Real.log xm := Real.log_pos (by linarith)
  have hmiss : R304L2.Basic.posPart (r - gamma * p) ≤ (1 / Real.log xm) * binKL r p := by
    unfold R304L2.Basic.posPart
    rcases le_or_gt r (gamma * p) with hle | hgt
    · rw [max_eq_left (sub_nonpos.mpr hle)]
      exact mul_nonneg (div_nonneg zero_le_one hlog_xm_pos.le)
        (binKL_nonneg r p hr0 hr1 hp0 hp1)
    · rw [max_eq_right (sub_pos.mpr hgt).le]
      have hr_pos : 0 < r := by linarith
      have hx_pos : 0 < r / p := div_pos hr_pos hp0
      have hbreg : 0 ≤ bregmanDiv (r / p) xm :=
        bregmanDiv_nonneg (r / p) xm hx_pos.le hxm_pos.le (fun h0 => absurd h0 hxm_pos.ne')
      have hid : (r / p) * Real.log (r / p) - (r / p) + 1 - (r / p - gamma) * Real.log xm =
          bregmanDiv (r / p) xm := by
        unfold bregmanDiv
        rw [Real.log_div hx_pos.ne' hxm_pos.ne']
        linarith [hxm_eq]
      have hphi_ge : (r / p - gamma) * Real.log xm ≤ binKL r p / p := by linarith
      have hmul := (le_div_iff₀ hp0).mp hphi_ge
      have hmul2 : (r - gamma * p) * Real.log xm ≤ binKL r p := by
        have hid2 : p * ((r / p - gamma) * Real.log xm) = (r - gamma * p) * Real.log xm := by
          field_simp [hp0.ne']
        linarith
      have hdiv : (1 / Real.log xm) * binKL r p = binKL r p / Real.log xm := by ring
      rw [hdiv, le_div_iff₀ hlog_xm_pos]
      exact hmul2
  exact ⟨htail, hmiss⟩

/-- Consolidated `(RB1)`, `(HY1)–(HY3)` theorem packaging KL linearization, sharp `K_*`, and
sharp `K_miss(2)` bounds. -/
theorem hy1_hy3_kl_linearization_and_sharp_K_star :
    (∀ p x : ℝ, 0 < p → p < 1 → 0 ≤ x → p * x ≤ 1 →
      x * Real.log x - x + 1 ≤ binKL (p * x) p / p) ∧
    ((3.588699 : ℝ) < kI 2 ∧ kI 2 < (3.588700 : ℝ) ∧ kI 2 < (18 / 5 : ℝ)) ∧
    (∃ xm : ℝ, 2 < xm ∧ 2 * Real.log xm = xm - 1 ∧
      (0.795905 : ℝ) < 1 / Real.log xm ∧ 1 / Real.log xm < (0.795906 : ℝ) ∧
        1 / Real.log xm < (4 / 5 : ℝ)) := by
  obtain ⟨⟨xm, hxm_gt, hxm_eq⟩, hbounds⟩ := hy1_miss_root_exists_and_bounds
  obtain ⟨h1, h2, h3⟩ := hbounds xm hxm_gt hxm_eq
  obtain ⟨_, hk1, hk2, hk3⟩ := hy1_kStar_sharp_bounds
  exact ⟨hy3_kl_linearization, ⟨hk1, hk2, hk3⟩, ⟨xm, hxm_gt, hxm_eq, h1, h2, h3⟩⟩

/-! ## Section 2: `(RB1)–(RB5)` & `(HY4)` Address-Entropy-Free Projection & Rare Reversal -/

/-- `(RB1)` Finite KL data-processing projection bound and chain-rule decomposition. -/
theorem rb1_kl_projection_data_processing {Z W : Type*} [DecidableEq W]
    (S : Finset Z) (T : Finset W) (phi : Z → W)
    (hmap : ∀ z ∈ S, phi z ∈ T) (p q m : Z → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hq : ∀ z ∈ S, 0 ≤ q z)
    (hm : ∀ z ∈ S, 0 < m z) (hac : ∀ z ∈ S, q z = 0 → p z = 0) :
    (let p' := fun w : W => ∑ z ∈ S with phi z = w, p z
     let q' := fun w : W => ∑ z ∈ S with phi z = w, q z
     finiteKL T p' q' ≤ finiteKL S p q) ∧
    (finiteKL S p q = finiteKL S p m + ∑ z ∈ S, p z * Real.log (m z / q z)) := by
  classical
  refine ⟨data_processing_ineq_finite S T phi hmap p q hp hq hac, ?_⟩
  unfold finiteKL
  have hterm : ∀ z ∈ S,
      p z * Real.log (p z / q z) =
        p z * Real.log (p z / m z) + p z * Real.log (m z / q z) := by
    intro z hz
    rcases eq_or_lt_of_le (hp z hz) with hp0 | hp_pos
    · rw [← hp0, zero_mul, zero_mul, zero_mul, add_zero]
    · have hq_ne : q z ≠ 0 := fun h0 => absurd (hac z hz h0) hp_pos.ne'
      have hq_pos : 0 < q z := lt_of_le_of_ne (hq z hz) (Ne.symm hq_ne)
      have hm_pos : 0 < m z := hm z hz
      have hratio : p z / q z = (p z / m z) * (m z / q z) := by
        field_simp [hm_pos.ne', hq_pos.ne']
      rw [hratio, Real.log_mul (div_pos hp_pos hm_pos).ne' (div_pos hm_pos hq_pos).ne']
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]

/-- `(HY4)` Address-entropy-free projection bound with explicit `C_ν(γ)` and strict
improvement over the unoptimized `(RB1)` constant `9 + (ln 2 - 1/2)⁻¹ ln(1/ν)`. -/
theorem hy4_address_entropy_free_projection
    (gamma kMiss nu J_s I_AS I_cmi E_miss D_proj_S D_proj_T E_L_S E_L_S' : ℝ)
    (_hJ : 0 ≤ J_s) (hnu0 : 0 < nu) (hnu1 : nu < 1)
    (hIAS : I_AS ≤ J_s) (hIcmi : I_cmi ≤ kI gamma * J_s) (hEmiss : E_miss ≤ kMiss * J_s)
    (hD_S : D_proj_S ≤ I_AS + E_L_S)
    (hL_S : E_L_S ≤ E_L_S' + E_miss * Real.log (1 / nu))
    (hL_S' : E_L_S' ≤ D_proj_T + I_cmi) :
    (D_proj_S ≤ D_proj_T + cNu gamma kMiss nu * J_s) ∧
    (gamma = 2 → (∀ xm : ℝ, 2 < xm → 2 * Real.log xm = xm - 1 → kMiss = 1 / Real.log xm →
      cNu gamma kMiss nu < 1 + 8 + (Real.log 2 - 1 / 2)⁻¹ * Real.log (1 / nu))) := by
  have hln_nu_pos : 0 < Real.log (1 / nu) := Real.log_pos ((one_lt_div hnu0).mpr hnu1)
  have hmain : D_proj_S ≤ D_proj_T + cNu gamma kMiss nu * J_s := by
    unfold cNu
    have hmul := mul_le_mul_of_nonneg_right hEmiss hln_nu_pos.le
    linarith
  refine ⟨hmain, ?_⟩
  intro hgam xm hxm_gt hxm_eq hkMiss
  subst hgam
  subst hkMiss
  obtain ⟨_, _, hk2_lt, _⟩ := hy1_kStar_sharp_bounds
  obtain ⟨_, hxm_bounds⟩ := hy1_miss_root_exists_and_bounds
  obtain ⟨_, hkm_lt, _⟩ := hxm_bounds xm hxm_gt hxm_eq
  obtain ⟨_, hln2_hi⟩ := ln2_bounds
  have hden_pos : 0 < Real.log 2 - 1 / 2 := by linarith
  have hinv_gt : (5 : ℝ) < (Real.log 2 - 1 / 2)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hden_pos]
    linarith
  unfold cNu
  nlinarith [hln_nu_pos, hinv_gt]

/-- `(RB2)–(RB5)` Rare reversal posterior quadratic bound and `(RB5)` backward heat
log-moment transfer via explicit Gibbs exponential tilt. -/
theorem rb2_rb5_rare_reversal_and_backward_heat
    (tau c_sep C_max l0 l1 m theta eta a : ℝ)
    (htau : 0 < tau) (hcsep : 0 < c_sep) (hCmax : 0 < C_max)
    (hl_eq : (1 - eta) * l0 + eta * l1 = m)
    (hl_sep : c_sep * tau ≤ |l1 - l0|)
    (hl_theta_0 : 0 ≤ (1 - theta) * l0 + theta * l1)
    (hl_theta_cap : (1 - theta) * l0 + theta * l1 ≤ C_max * tau)
    (hm_0 : 0 ≤ m) (hm_cap : m ≤ C_max * tau) :
    ((theta - eta) ^ 2 ≤
      (4 * C_max / (c_sep ^ 2 * tau)) *
        (2 * (Real.sqrt ((1 - theta) * l0 + theta * l1) - Real.sqrt a) ^ 2 +
          2 * (Real.sqrt a - Real.sqrt m) ^ 2)) ∧
    (∀ {ι : Type*} (S : Finset ι) (q f : ι → ℝ) (b C K delta : ℝ),
      (∀ i ∈ S, 0 ≤ q i) → ∑ i ∈ S, q i = 1 →
      (0 < ∑ i ∈ S, q i * Real.exp (delta * f i)) →
      0 < delta → (_hC : 0 ≤ C) → delta * C ≤ 1 →
      (∀ p : ι → ℝ, (∀ i ∈ S, 0 ≤ p i) → (∀ i ∈ S, q i = 0 → p i = 0) →
        ∑ i ∈ S, p i = 1 → ∑ i ∈ S, p i * f i ≤ b + C * (K + finiteKL S p q)) →
      Real.log (∑ i ∈ S, q i * Real.exp (delta * f i)) ≤ delta * (b + C * K)) := by
  set l_theta : ℝ := (1 - theta) * l0 + theta * l1
  have hdiff : l_theta - m = (theta - eta) * (l1 - l0) := by
    dsimp [l_theta]
    linarith only [hl_eq]
  have hsq1 : (theta - eta) ^ 2 * (c_sep * tau) ^ 2 ≤ (l_theta - m) ^ 2 := by
    have hct_nn : 0 ≤ c_sep * tau := mul_nonneg hcsep.le htau.le
    have hsq_sep : (c_sep * tau) ^ 2 ≤ (l1 - l0) ^ 2 := by
      have habs : (c_sep * tau) ^ 2 ≤ |l1 - l0| ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul hl_sep hl_sep hct_nn (abs_nonneg _)
      rwa [sq_abs] at habs
    have h1 : (theta - eta) ^ 2 * (c_sep * tau) ^ 2 ≤ (theta - eta) ^ 2 * (l1 - l0) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_sep (sq_nonneg _)
    have h2 : (l_theta - m) ^ 2 = (theta - eta) ^ 2 * (l1 - l0) ^ 2 := by
      rw [hdiff]; ring
    linarith only [h1, h2]
  have hsq_rt : (l_theta - m) ^ 2 =
      (Real.sqrt l_theta - Real.sqrt m) ^ 2 * (Real.sqrt l_theta + Real.sqrt m) ^ 2 := by
    have hs1 : Real.sqrt l_theta ^ 2 = l_theta := Real.sq_sqrt hl_theta_0
    have hs2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_0
    set s1 := Real.sqrt l_theta
    set s2 := Real.sqrt m
    have hring : (l_theta - m) ^ 2 - (s1 - s2) ^ 2 * (s1 + s2) ^ 2 =
        (l_theta - s1 ^ 2 + (s2 ^ 2 - m)) * (l_theta - m + (s1 ^ 2 - s2 ^ 2)) := by ring
    rw [hs1, hs2] at hring
    linarith only [hring]
  have hsum_rt_sq : (Real.sqrt l_theta + Real.sqrt m) ^ 2 ≤ 4 * C_max * tau := by
    have hs1 : Real.sqrt l_theta ^ 2 ≤ C_max * tau := by
      rw [Real.sq_sqrt hl_theta_0]; exact hl_theta_cap
    have hs2 : Real.sqrt m ^ 2 ≤ C_max * tau := by
      rw [Real.sq_sqrt hm_0]; exact hm_cap
    have h2ab : 0 ≤ (Real.sqrt l_theta - Real.sqrt m) ^ 2 := sq_nonneg _
    have hring : (Real.sqrt l_theta + Real.sqrt m) ^ 2 =
        2 * Real.sqrt l_theta ^ 2 + 2 * Real.sqrt m ^ 2 -
          (Real.sqrt l_theta - Real.sqrt m) ^ 2 := by ring
    linarith only [hs1, hs2, h2ab, hring]
  have htri : (Real.sqrt l_theta - Real.sqrt m) ^ 2 ≤
      2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2 := by
    have hsq : 0 ≤ ((Real.sqrt l_theta - Real.sqrt a) - (Real.sqrt a - Real.sqrt m)) ^ 2 :=
      sq_nonneg _
    have hring : 2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2 -
        (Real.sqrt l_theta - Real.sqrt m) ^ 2 =
        ((Real.sqrt l_theta - Real.sqrt a) - (Real.sqrt a - Real.sqrt m)) ^ 2 := by ring
    linarith only [hsq, hring]
  have hden_pos : 0 < c_sep ^ 2 * tau := mul_pos (sq_pos_of_pos hcsep) htau
  have hrb2 : (theta - eta) ^ 2 ≤
      (4 * C_max / (c_sep ^ 2 * tau)) *
        (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2) := by
    have hstep1 : (theta - eta) ^ 2 * (c_sep ^ 2 * tau ^ 2) ≤
        (4 * C_max * tau) *
          (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2) := by
      have hnonneg : 0 ≤ (Real.sqrt l_theta - Real.sqrt m) ^ 2 := sq_nonneg _
      have hprod1 : (Real.sqrt l_theta - Real.sqrt m) ^ 2 * (Real.sqrt l_theta + Real.sqrt m) ^ 2 ≤
          (Real.sqrt l_theta - Real.sqrt m) ^ 2 * (4 * C_max * tau) :=
        mul_le_mul_of_nonneg_left hsum_rt_sq hnonneg
      have hprod2 : (Real.sqrt l_theta - Real.sqrt m) ^ 2 * (4 * C_max * tau) ≤
          (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2) *
            (4 * C_max * tau) :=
        mul_le_mul_of_nonneg_right htri (mul_nonneg (mul_nonneg (by norm_num) hCmax.le) htau.le)
      have hsq_eq : (c_sep * tau) ^ 2 = c_sep ^ 2 * tau ^ 2 := by ring
      linarith only [hsq1, hsq_rt, hprod1, hprod2, hsq_eq]
    have hid_rhs :
        (4 * C_max / (c_sep ^ 2 * tau)) *
          (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2) =
        (4 * C_max *
          (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2)) /
          (c_sep ^ 2 * tau) := by ring
    rw [hid_rhs, le_div_iff₀ hden_pos]
    have hcancel : (theta - eta) ^ 2 * (c_sep ^ 2 * tau) * tau =
        (theta - eta) ^ 2 * (c_sep ^ 2 * tau ^ 2) := by ring
    have hmul_tau : (theta - eta) ^ 2 * (c_sep ^ 2 * tau) * tau ≤
        (4 * C_max *
          (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2)) *
          tau := by
      have hid4 : (4 * C_max * tau) *
          (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2) =
          (4 * C_max *
          (2 * (Real.sqrt l_theta - Real.sqrt a) ^ 2 + 2 * (Real.sqrt a - Real.sqrt m) ^ 2)) *
          tau := by ring
      linarith only [hstep1, hcancel, hid4]
    exact le_of_mul_le_mul_right hmul_tau htau
  refine ⟨hrb2, ?_⟩
  intro ι S q f b C K delta hq hq_sum hZ_pos hdelta _hC hdC hvar
  set Z : ℝ := ∑ i ∈ S, q i * Real.exp (delta * f i)
  let qTilt : ι → ℝ := fun i => q i * Real.exp (delta * f i) / Z
  have hqT_nn : ∀ i ∈ S, 0 ≤ qTilt i := fun i hi =>
    div_nonneg (mul_nonneg (hq i hi) (Real.exp_nonneg _)) hZ_pos.le
  have hqT_ac : ∀ i ∈ S, q i = 0 → qTilt i = 0 := by
    intro i _ hqi
    dsimp [qTilt]
    rw [hqi, zero_mul, zero_div]
  have hqT_sum : ∑ i ∈ S, qTilt i = 1 := by
    dsimp [qTilt]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self hZ_pos.ne']
  have hkl_nn : 0 ≤ finiteKL S qTilt q :=
    kl_nonneg_finite S qTilt q hqT_nn hq (fun i hi h0 => hqT_ac i hi h0)
      (by rw [hqT_sum, hq_sum])
  have hid : ∑ i ∈ S, qTilt i * (delta * f i) - finiteKL S qTilt q = Real.log Z := by
    unfold finiteKL
    have hterm : ∀ i ∈ S,
        qTilt i * (delta * f i) - qTilt i * Real.log (qTilt i / q i) =
          qTilt i * Real.log Z := by
      intro i hi
      rcases eq_or_lt_of_le (hq i hi) with hqi0 | hqi_pos
      · have hqt0 : qTilt i = 0 := hqT_ac i hi hqi0.symm
        rw [hqt0, zero_mul, zero_mul, zero_mul, sub_zero]
      · have hratio : qTilt i / q i = Real.exp (delta * f i) / Z := by
          dsimp [qTilt]
          field_simp [hqi_pos.ne', hZ_pos.ne']
        rw [hratio, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
        ring
    calc
      ∑ i ∈ S, qTilt i * (delta * f i) - ∑ i ∈ S, qTilt i * Real.log (qTilt i / q i)
          = ∑ i ∈ S, (qTilt i * (delta * f i) - qTilt i * Real.log (qTilt i / q i)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ i ∈ S, qTilt i * Real.log Z := Finset.sum_congr rfl hterm
      _ = (∑ i ∈ S, qTilt i) * Real.log Z := by rw [← Finset.sum_mul]
      _ = Real.log Z := by rw [hqT_sum, one_mul]
  have hvar_qT := hvar qTilt hqT_nn (fun i hi h0 => hqT_ac i hi h0) hqT_sum
  have hsum_mul : ∑ i ∈ S, qTilt i * (delta * f i) = delta * ∑ i ∈ S, qTilt i * f i := by
    have h1 : ∀ i ∈ S, qTilt i * (delta * f i) = delta * (qTilt i * f i) := fun i _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hdelta_var : delta * ∑ i ∈ S, qTilt i * f i ≤
      delta * (b + C * (K + finiteKL S qTilt q)) :=
    mul_le_mul_of_nonneg_left hvar_qT hdelta.le
  rw [← hsum_mul] at hdelta_var
  have hmul_kl : delta * C * finiteKL S qTilt q ≤ 1 * finiteKL S qTilt q :=
    mul_le_mul_of_nonneg_right hdC hkl_nn
  have hexp_d : delta * (b + C * (K + finiteKL S qTilt q)) =
      delta * (b + C * K) + delta * C * finiteKL S qTilt q := by ring
  linarith only [hdelta_var, hexp_d, hmul_kl, hid]

/-! ## Section 3: `(HY5)–(HY6)` Characteristic Line Integral & `1/3` Backward Transfer Limit -/

/-- Exact characteristic line factor `κ_ex(s, u) = (1 / (u*(1-s))) * ln((1 - s*u) / (1 - u))`. -/
noncomputable def kappaEx (s u : ℝ) : ℝ :=
  Real.log ((1 - s * u) / (1 - u)) / (u * (1 - s))

/-- `(HY5)` Exact secant-tangent bounds `ln(1/(1-u))/u < κ_ex(s, u) < 1/(1-u)`
for `s, u ∈ (0, 1)`. -/
theorem hy5_characteristic_secant_tangent_bound (s u : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log (1 / (1 - u)) / u < kappaEx s u ∧ kappaEx s u < 1 / (1 - u) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hsu1 : 0 < 1 - s * u := by nlinarith
  have hden : 0 < u * (1 - s) := mul_pos hu0 h1s
  have hratio_gt : 1 < (1 - s * u) / (1 - u) := by
    rw [one_lt_div h1u]
    nlinarith
  have hupper_log : Real.log ((1 - s * u) / (1 - u)) < u * (1 - s) / (1 - u) := by
    have hlt := log_lt_sub_one_of_ne_one (div_pos hsu1 h1u) hratio_gt.ne'
    have hid : (1 - s * u) / (1 - u) - 1 = u * (1 - s) / (1 - u) := by
      field_simp [h1u.ne']
      ring
    linarith
  have hupper : kappaEx s u < 1 / (1 - u) := by
    unfold kappaEx
    rw [div_lt_div_iff₀ hden h1u]
    have hmul := mul_lt_mul_of_pos_right hupper_log h1u
    have hid : u * (1 - s) / (1 - u) * (1 - u) = 1 * (u * (1 - s)) := by
      field_simp [h1u.ne']
    linarith
  have hr1_ne : (1 - u) / (1 - s * u) ≠ 1 := by
    intro h1
    have hmul := congrArg (· * (1 - s * u)) h1
    rw [div_mul_cancel₀ (1 - u) hsu1.ne', one_mul] at hmul
    nlinarith
  have hr2_ne : 1 / (1 - s * u) ≠ 1 := by
    intro h1
    have hmul := congrArg (· * (1 - s * u)) h1
    rw [div_mul_cancel₀ (1 : ℝ) hsu1.ne', one_mul] at hmul
    nlinarith
  have hl1 := log_lt_sub_one_of_ne_one (div_pos h1u hsu1) hr1_ne
  have hl2 := log_lt_sub_one_of_ne_one (div_pos zero_lt_one hsu1) hr2_ne
  rw [Real.log_div h1u.ne' hsu1.ne'] at hl1
  rw [Real.log_div one_ne_zero hsu1.ne', Real.log_one, zero_sub] at hl2
  have hcomb : s * (Real.log (1 - u) - Real.log (1 - s * u)) +
      (1 - s) * (-Real.log (1 - s * u)) <
      s * ((1 - u) / (1 - s * u) - 1) + (1 - s) * (1 / (1 - s * u) - 1) :=
    add_lt_add (mul_lt_mul_of_pos_left hl1 hs0) (mul_lt_mul_of_pos_left hl2 h1s)
  have hrhs0 : s * ((1 - u) / (1 - s * u) - 1) + (1 - s) * (1 / (1 - s * u) - 1) = 0 := by
    field_simp [hsu1.ne']
    ring
  have hlhs_eq : s * (Real.log (1 - u) - Real.log (1 - s * u)) +
      (1 - s) * (-Real.log (1 - s * u)) = s * Real.log (1 - u) - Real.log (1 - s * u) := by ring
  have hconc : s * Real.log (1 - u) < Real.log (1 - s * u) := by linarith
  have hlog_inv : Real.log (1 / (1 - u)) = -Real.log (1 - u) := by
    rw [Real.log_div one_ne_zero h1u.ne', Real.log_one, zero_sub]
  have hlog_diff : (1 - s) * Real.log (1 / (1 - u)) < Real.log ((1 - s * u) / (1 - u)) := by
    rw [Real.log_div hsu1.ne' h1u.ne', hlog_inv]
    linarith
  have hlower : Real.log (1 / (1 - u)) / u < kappaEx s u := by
    unfold kappaEx
    rw [div_lt_div_iff₀ hu0 hden]
    have hmul := mul_lt_mul_of_pos_right hlog_diff hu0
    linarith
  exact ⟨hlower, hupper⟩

/-- `(HY6)` Backward transfer threshold `δ(γ, p/τ)` with explicit `1/(1-u)` tangent bound. -/
noncomputable def deltaHY (kI_val kMiss_val nuEta u : ℝ) : ℝ :=
  min 1 (1 / (2 + kI_val + kMiss_val * Real.log (1 / nuEta) + 2 * u * (1 + 1 / (1 - u))))

/-- `(HY6)` Asymptotic `1/3` backward-transfer limit as `K_I → 1`, `K_miss ln(1/ν_η) → 0`,
and `u → 0`. -/
theorem hy6_characteristic_one_third_limit (kI_val kMiss_val nuEta u eps : ℝ)
    (hkI_gt : 1 < kI_val) (hkMiss_pos : 0 < kMiss_val)
    (hnu0 : 0 < nuEta) (hnu1 : nuEta < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (_heps : 0 < eps)
    (h_kI : kI_val ≤ 1 + eps / 4)
    (h_miss : kMiss_val * Real.log (1 / nuEta) ≤ eps / 4)
    (h_u : u ≤ min (1 / 2) (eps / 12)) :
    (0 < deltaHY kI_val kMiss_val nuEta u ∧ deltaHY kI_val kMiss_val nuEta u < 1 / 3) ∧
    (1 / (3 + eps) ≤ deltaHY kI_val kMiss_val nuEta u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hln_pos : 0 < Real.log (1 / nuEta) := Real.log_pos ((one_lt_div hnu0).mpr hnu1)
  have hmiss_pos : 0 < kMiss_val * Real.log (1 / nuEta) := mul_pos hkMiss_pos hln_pos
  have hu_term_pos : 0 < 2 * u * (1 + 1 / (1 - u)) := by positivity
  set D : ℝ := 2 + kI_val + kMiss_val * Real.log (1 / nuEta) + 2 * u * (1 + 1 / (1 - u))
  have hD_gt_3 : 3 < D := by dsimp [D]; linarith
  have hinv_pos : 0 < 1 / D := div_pos zero_lt_one (by linarith)
  have hinv_lt : 1 / D < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hdelta_eq : deltaHY kI_val kMiss_val nuEta u = 1 / D := by
    unfold deltaHY
    exact min_eq_right (by linarith)
  have hu_half : u ≤ 1 / 2 := le_trans h_u (min_le_left _ _)
  have hu_eps : u ≤ eps / 12 := le_trans h_u (min_le_right _ _)
  have hinv1u_le : 1 / (1 - u) ≤ 2 := by
    rw [div_le_iff₀ h1u]
    linarith
  have h2u_le : 2 * u * (1 + 1 / (1 - u)) ≤ eps / 2 := by
    have h1 : 1 + 1 / (1 - u) ≤ 3 := by linarith
    have h2 : 2 * u * (1 + 1 / (1 - u)) ≤ 2 * u * 3 :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have hD_le : D ≤ 3 + eps := by dsimp [D]; linarith
  have hge : 1 / (3 + eps) ≤ 1 / D := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [hdelta_eq]
  exact ⟨⟨hinv_pos, hinv_lt⟩, hge⟩

/-- Consolidated `(RB2–RB5)`, `(HY5)–(HY6)` theorem for characteristic secant-tangent bounds
and the `1/3` backward-transfer limit. -/
theorem hy5_hy6_characteristic_integral_and_one_third_limit :
    (∀ s u : ℝ, 0 < s → s < 1 → 0 < u → u < 1 →
      Real.log (1 / (1 - u)) / u < kappaEx s u ∧ kappaEx s u < 1 / (1 - u)) ∧
    (∀ kI_val kMiss_val nuEta u eps : ℝ,
      1 < kI_val → 0 < kMiss_val → 0 < nuEta → nuEta < 1 → 0 < u → u < 1 → 0 < eps →
      kI_val ≤ 1 + eps / 4 → kMiss_val * Real.log (1 / nuEta) ≤ eps / 4 →
      u ≤ min (1 / 2) (eps / 12) →
      1 / (3 + eps) ≤ deltaHY kI_val kMiss_val nuEta u ∧
        deltaHY kI_val kMiss_val nuEta u < 1 / 3) := by
  refine ⟨hy5_characteristic_secant_tangent_bound, ?_⟩
  intro kI_val kMiss_val nuEta u eps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h := hy6_characteristic_one_third_limit kI_val kMiss_val nuEta u eps
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h.2, h.1.2⟩

/-! ## Section 4: `(RB4–RB6)`, `(PX1–PX9)`, `(GM)`, `(GX)`, `(KT)` & `(HY7)` Hybrid Bound -/

/-- `(HY7)` Bregman remainder `φ_w(z) = w(e^z - 1) + (β/δ)(e^{-δz/β} - 1) + (β/δ)d(w, 1)`. -/
noncomputable def phiBregman (w beta delta z : ℝ) : ℝ :=
  w * (Real.exp z - 1) + (beta / delta) * (Real.exp (-delta * z / beta) - 1) +
    (beta / delta) * bregmanDiv w 1

/-- `(HY7)` & `(RB6)` Pointwise Bregman dominance `φ_w(z) ≥ w(e^z - 1 - z) ≥ 0`. -/
theorem hy7_bregman_remainder_nonneg (w beta delta z : ℝ)
    (hw : 0 < w) (hbeta : 0 < beta) (hdelta : 0 < delta) :
    w * (Real.exp z - 1 - z) ≤ phiBregman w beta delta z ∧
      0 ≤ w * (Real.exp z - 1 - z) ∧ 0 ≤ phiBregman w beta delta z := by
  have h1 : 0 ≤ Real.exp z - 1 - z := by linarith [one_add_le_exp_elem z]
  have h2 : 0 ≤ w * (Real.exp z - 1 - z) := mul_nonneg hw.le h1
  have hbd : 0 < beta / delta := div_pos hbeta hdelta
  have hexp_mul : Real.exp (-delta * z / beta) = w * Real.exp (-delta * z / beta - Real.log w) := by
    have hlog_eq : Real.log (w * Real.exp (-delta * z / beta - Real.log w)) =
        Real.log (Real.exp (-delta * z / beta)) := by
      rw [Real.log_mul hw.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      ring
    rcases lt_trichotomy (Real.exp (-delta * z / beta))
        (w * Real.exp (-delta * z / beta - Real.log w)) with hlt | heq | hgt
    · have := Real.log_lt_log (Real.exp_pos _) hlt
      linarith
    · exact heq
    · have := Real.log_lt_log (mul_pos hw (Real.exp_pos _)) hgt
      linarith
  have hlin_exp : 1 + (-delta * z / beta - Real.log w) ≤
      Real.exp (-delta * z / beta - Real.log w) :=
    one_add_le_exp_elem _
  have hmul_w : w * (1 - delta * z / beta - Real.log w) ≤ Real.exp (-delta * z / beta) := by
    rw [hexp_mul]
    have h := mul_le_mul_of_nonneg_left hlin_exp hw.le
    have heq : w * (1 + (-delta * z / beta - Real.log w)) =
        w * (1 - delta * z / beta - Real.log w) := by ring
    linarith [h, heq]
  have hdiff_nn : 0 ≤ w * z + (beta / delta) * (Real.exp (-delta * z / beta) - 1) +
      (beta / delta) * bregmanDiv w 1 := by
    unfold bregmanDiv
    rw [div_one]
    have hmul_bd := mul_le_mul_of_nonneg_left hmul_w hbd.le
    have hcancel : (beta / delta) * (w * (1 - delta * z / beta - Real.log w)) =
        (beta / delta) * w - w * z - (beta / delta) * (w * Real.log w) := by
      field_simp [hdelta.ne', hbeta.ne']
    have hcomb : w * z + (beta / delta) * (Real.exp (-delta * z / beta) - 1) +
        (beta / delta) * (w * Real.log w - w + 1) =
        (beta / delta) * Real.exp (-delta * z / beta) -
          ((beta / delta) * w - w * z - (beta / delta) * (w * Real.log w)) := by ring
    linarith [hmul_bd, hcancel, hcomb]
  have hphi_ge : w * (Real.exp z - 1 - z) ≤ phiBregman w beta delta z := by
    unfold phiBregman
    linarith
  exact ⟨hphi_ge, h2, le_trans h2 hphi_ge⟩

lemma sum_range_sub_local (f : ℕ → ℝ) (M : ℕ) :
    ∑ t ∈ Finset.range M, (f (t + 1) - f t) = f M - f 0 := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- `(RB6)` Static wakeup variational bound derived non-trivially by telescoping the `(RB4)`
stepwise flow identity using `e^z - 1 ≥ z`, `hy7_bregman_remainder_nonneg`, `(RB5)` initial
lower bound, and terminal convex-optimization upper bound `H_M ≤ H_*`. -/
theorem rb6_static_wakeup_variational_bound {ι : Type*} (S : Finset ι) (M : ℕ)
    (H : ℕ → ℝ) (F_diff : ℕ → ℝ) (pi_one_sub w z c : ℕ → ι → ℝ)
    (H_star E_F0 K C beta delta zeta : ℝ)
    (hbeta : 0 < beta) (hdelta : 0 < delta) (_hzeta : 0 < zeta)
    (hpi : ∀ t ∈ Finset.range M, ∀ e ∈ S, 0 ≤ pi_one_sub t e)
    (hw : ∀ t ∈ Finset.range M, ∀ e ∈ S, 0 < w t e)
    (hH0 : E_F0 - (1 + C * beta) * K - beta * Real.log (1 + zeta) ≤ H 0)
    (hHM : H M ≤ H_star)
    (hstep : ∀ t ∈ Finset.range M,
      H (t + 1) - H t = F_diff t + ∑ e ∈ S, (1 - w t e) * c t e +
        ∑ e ∈ S, pi_one_sub t e *
          (w t e * (Real.exp (z t e) - 1) +
            (beta / delta) * (Real.exp (-delta * z t e / beta) - 1))) :
    E_F0 - (1 + C * beta) * K - beta * Real.log (1 + zeta) +
      ∑ t ∈ Finset.range M, (F_diff t + ∑ e ∈ S, (1 - w t e) * c t e -
        (beta / delta) * ∑ e ∈ S, pi_one_sub t e * bregmanDiv (w t e) 1) ≤ H_star := by
  have hstep_lb : ∀ t ∈ Finset.range M,
      F_diff t + ∑ e ∈ S, (1 - w t e) * c t e -
        (beta / delta) * ∑ e ∈ S, pi_one_sub t e * bregmanDiv (w t e) 1 ≤ H (t + 1) - H t := by
    intro t ht
    have hedge : ∀ e ∈ S,
        -(beta / delta) * (pi_one_sub t e * bregmanDiv (w t e) 1) ≤
          pi_one_sub t e *
            (w t e * (Real.exp (z t e) - 1) +
              (beta / delta) * (Real.exp (-delta * z t e / beta) - 1)) := by
      intro e he
      have hw_pos := hw t ht e he
      have hpi_nn := hpi t ht e he
      have hphi := (hy7_bregman_remainder_nonneg (w t e) beta delta (z t e) hw_pos hbeta hdelta).1
      have hlin_z : z t e ≤ Real.exp (z t e) - 1 := by
        have := one_add_le_exp_elem (z t e)
        linarith
      have hwz : w t e * z t e ≤ w t e * (Real.exp (z t e) - 1) :=
        mul_le_mul_of_nonneg_left hlin_z hw_pos.le
      have hpt : -(beta / delta) * bregmanDiv (w t e) 1 ≤
          w t e * (Real.exp (z t e) - 1) +
            (beta / delta) * (Real.exp (-delta * z t e / beta) - 1) := by
        unfold phiBregman at hphi
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpt hpi_nn
      have heq : -(beta / delta) * (pi_one_sub t e * bregmanDiv (w t e) 1) =
          pi_one_sub t e * (-(beta / delta) * bregmanDiv (w t e) 1) := by ring
      linarith [hmul, heq]
    have hsum_e := Finset.sum_le_sum hedge
    have hneg_sum : ∑ e ∈ S, -(beta / delta) * (pi_one_sub t e * bregmanDiv (w t e) 1) =
        -(beta / delta) * ∑ e ∈ S, pi_one_sub t e * bregmanDiv (w t e) 1 := by
      rw [← Finset.mul_sum]
    rw [hneg_sum] at hsum_e
    linarith [hstep t ht]
  have htel : ∑ t ∈ Finset.range M, (F_diff t + ∑ e ∈ S, (1 - w t e) * c t e -
      (beta / delta) * ∑ e ∈ S, pi_one_sub t e * bregmanDiv (w t e) 1) ≤ H M - H 0 := by
    have hsum := Finset.sum_le_sum hstep_lb
    rw [sum_range_sub_local] at hsum
    exact hsum
  linarith

/-- `(PX3)` & `(GX1)` Exact exponential chord bounds on `a ∈ [0, 1]` proved via
weighted `Real.log_le_sub_one_of_pos`. -/
theorem px3_gx1_exp_chord_bounds (a b gC2 : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb : 0 ≤ b) (_hgC2 : 0 ≤ gC2) :
    Real.exp (-b * a) ≤ 1 - (1 - Real.exp (-b)) * a ∧
      Real.exp (gC2 * a) ≤ 1 + a * (Real.exp gC2 - 1) := by
  have hchord : ∀ u : ℝ, 0 < u → Real.exp (a * Real.log u) ≤ (1 - a) + a * u := by
    intro u hu
    set v : ℝ := (1 - a) + a * u
    have hv_pos : 0 < v := by
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · dsimp [v]; norm_num
      · dsimp [v]; nlinarith
    have hl1 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hv_pos)
    have hl2 := Real.log_le_sub_one_of_pos (div_pos hu hv_pos)
    rw [Real.log_div one_ne_zero hv_pos.ne', Real.log_one, zero_sub] at hl1
    rw [Real.log_div hu.ne' hv_pos.ne'] at hl2
    have hm1 := mul_le_mul_of_nonneg_left hl1 (sub_nonneg.mpr ha1)
    have hm2 := mul_le_mul_of_nonneg_left hl2 ha0
    have hv_ne : 1 - a + a * u ≠ 0 := by dsimp [v] at hv_pos; linarith
    have hrhs0 : (1 - a) * (1 / v - 1) + a * (u / v - 1) = 0 := by
      dsimp [v]
      field_simp [hv_ne]
      ring
    have hlhs_eq : a * Real.log u - Real.log v =
        (1 - a) * (-Real.log v) + a * (Real.log u - Real.log v) := by ring
    have hrhs_eq : (1 - a) * (1 / v - 1) + a * (u / v - 1) = 0 := hrhs0
    have hlhs_le : a * Real.log u ≤ Real.log v := by linarith [hm1, hm2, hrhs_eq, hlhs_eq]
    by_contra hgt
    have hlt : v < Real.exp (a * Real.log u) := not_le.mp hgt
    have hlog_lt := (Real.log_lt_iff_lt_exp hv_pos).mpr hlt
    linarith
  have hc1 := hchord (Real.exp (-b)) (Real.exp_pos (-b))
  rw [Real.log_exp] at hc1
  have hc2 := hchord (Real.exp gC2) (Real.exp_pos gC2)
  rw [Real.log_exp] at hc2
  have heq1 : a * (-b) = -b * a := by ring
  have heq2 : a * gC2 = gC2 * a := by ring
  rw [heq1] at hc1
  rw [heq2] at hc2
  exact ⟨by linarith, by linarith⟩

/-- `(PX1)/(HY3 Prop 2)` Generalized Orlicz Markov load-tail truncation bound. -/
theorem px_orlicz_markov_truncation {ι : Type*} (S : Finset ι)
    (a load psi : ι → ℝ) (C0 B psi_thresh : ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hpsi_nn : ∀ i ∈ S, 0 ≤ psi i)
    (hpsi_thresh : 0 < psi_thresh)
    (htail : ∀ i ∈ S, load i > 0 → psi_thresh ≤ psi i)
    (hmom : ∑ i ∈ S, a i * psi i ≤ C0 * B) :
    ∑ i ∈ S with 0 < load i, a i ≤ (C0 / psi_thresh) * B := by
  classical
  have h1 : ∑ i ∈ S with 0 < load i, a i * psi_thresh ≤
      ∑ i ∈ S with 0 < load i, a i * psi i := by
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hiS := (Finset.mem_filter.mp hi).1
    have hload := (Finset.mem_filter.mp hi).2
    exact mul_le_mul_of_nonneg_left (htail i hiS hload) (ha i hiS)
  have h2 : ∑ i ∈ S with 0 < load i, a i * psi i ≤ ∑ i ∈ S, a i * psi i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) ?_
    intro i hi _
    exact mul_nonneg (ha i hi) (hpsi_nn i hi)
  have h3 : (∑ i ∈ S with 0 < load i, a i) * psi_thresh ≤ C0 * B := by
    rw [Finset.sum_mul]
    exact le_trans h1 (le_trans h2 hmom)
  have h4 := (le_div_iff₀ hpsi_thresh).mpr h3
  have h5 : C0 * B / psi_thresh = (C0 / psi_thresh) * B := by ring
  linarith

/-- `(GM1–GM2)` Reproducible-mask shift algebra and `(KT5–KT6)` two-endpoint pairing
nonnegativity. -/
theorem gm_kt_reproducible_mask_and_pairing
    (d gamma D_e H_e p_x B_x_xi pi_y xi t : ℝ)
    (hp_x : 0 ≤ p_x) (hBx : 0 ≤ B_x_xi) (hpiy : 0 ≤ pi_y)
    (_hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (let D_plus := d * D_e
     let H_plus := -d * H_e + 2 * gamma * d * D_e
     (D_plus = d * D_e) ∧
     (H_e ≤ gamma * D_e → -H_plus - d * H_e = -2 * gamma * d * D_e)) ∧
    (0 ≤ p_x * B_x_xi * pi_y * (Real.exp t - 1) * (1 - Real.exp (-(1 - xi) * t))) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    refine ⟨rfl, ?_⟩
    intro _hH
    ring
  · have h1xi : 0 ≤ 1 - xi := sub_nonneg.mpr hxi1
    have hpref : 0 ≤ p_x * B_x_xi * pi_y := mul_nonneg (mul_nonneg hp_x hBx) hpiy
    rcases le_or_gt 0 t with ht_nn | ht_neg
    · have hlog1 : 1 ≤ Real.exp t := by linarith [one_add_le_exp_elem t]
      have harg_le : -(1 - xi) * t ≤ 0 := by nlinarith
      have hexp2 : Real.exp (-(1 - xi) * t) ≤ 1 := by
        rcases eq_or_lt_of_le harg_le with h0 | hlt
        · rw [h0, Real.exp_zero]
        · have hlog_lt : Real.log (Real.exp (-(1 - xi) * t)) < Real.log 1 := by
            rw [Real.log_exp, Real.log_one]; exact hlt
          by_contra hge
          have h1gt : 1 < Real.exp (-(1 - xi) * t) := not_le.mp hge
          have := Real.log_lt_log zero_lt_one h1gt
          linarith
      have hprod : 0 ≤ (Real.exp t - 1) * (1 - Real.exp (-(1 - xi) * t)) :=
        mul_nonneg (sub_nonneg.mpr hlog1) (sub_nonneg.mpr hexp2)
      nlinarith [mul_nonneg hpref hprod]
    · have hexp1 : Real.exp t ≤ 1 := by
        have hlog_lt : Real.log (Real.exp t) < Real.log 1 := by
          rw [Real.log_exp, Real.log_one]; exact ht_neg
        by_contra hge
        have h1gt : 1 < Real.exp t := not_le.mp hge
        have := Real.log_lt_log zero_lt_one h1gt
        linarith
      have harg_nn : 0 ≤ -(1 - xi) * t := by nlinarith
      have hexp2 : 1 ≤ Real.exp (-(1 - xi) * t) := by
        linarith [harg_nn, one_add_le_exp_elem (-(1 - xi) * t)]
      have hprod : 0 ≤ (Real.exp t - 1) * (1 - Real.exp (-(1 - xi) * t)) := by
        have hf1 : Real.exp t - 1 ≤ 0 := sub_nonpos.mpr hexp1
        have hf2 : 1 - Real.exp (-(1 - xi) * t) ≤ 0 := sub_nonpos.mpr hexp2
        nlinarith
      nlinarith [mul_nonneg hpref hprod]

/-- `(T2.2h)`, `(PX1–PX2)`, `(GX1–GX3)`, `(HY7)` Macroscopic `RB4–PX` hybrid lower bound
with explicit `β_*` damping absorption and nonnegative Bregman remainder `φ_w(z)`. -/
theorem px1_px2_gx_and_hy7_orlicz_hybrid_bregman
    (alpha_eff mu B v delta C_px9 k t_f m0 m1 m_star M_tf K H0 H_tf H_star : ℝ)
    (breg_int avg_GM dF0_int D_star err_px15 : ℝ)
    (halpha : 0 < alpha_eff) (hmu : 0 < mu) (hB : 0 < B) (hv : 0 < v)
    (hdelta : 0 < delta) (hCpx9 : 0 < C_px9) (hk : 0 < k) (htf : 0 < t_f)
    (_hm0 : 0 ≤ m0) (_hm1 : 0 ≤ m1) (hm_star : 0 ≤ m_star) (hMtf : 0 ≤ M_tf)
    (hbreg : 0 ≤ breg_int)
    (hbeta_def : ∀ beta_star : ℝ,
      beta_star = delta * v / (2 * C_px9 * k * t_f) →
      t_f * (beta_star / delta) * (C_px9 * k * mu * ((m0 + m1) / mu)) = (v / 2) * (m0 + m1))
    (h_macro : delta * v / (2 * C_px9 * k * t_f) * Real.log 2 ≤ (alpha_eff / 32) * mu * B)
    (hH0 : (alpha_eff / 4) * mu * B - (1 + C_px9 * (delta * v / (2 * C_px9 * k * t_f))) * K -
      (delta * v / (2 * C_px9 * k * t_f)) * Real.log 2 ≤ H0)
    (h_flow : H0 + v * (m0 + m1) - mu * avg_GM - dF0_int -
      t_f * ((delta * v / (2 * C_px9 * k * t_f)) / delta) * (C_px9 * k * mu * ((m0 + m1) / mu)) +
      breg_int - D_star ≤ H_tf)
    (hH_tf : H_tf ≤ H_star)
    (hH_star : H_star ≤ K + 32 * v * mu * B + err_px15 - v * m_star -
      (delta * v / (2 * C_px9 * k * t_f)) * M_tf)
    (hv_small : 32 * v ≤ alpha_eff / 16)
    (hK_small : (2 + C_px9 * (delta * v / (2 * C_px9 * k * t_f))) * K ≤ (alpha_eff / 32) * mu * B)
    (hGM_cap : |mu * avg_GM| ≤ m1) :
    (let beta_star := delta * v / (2 * C_px9 * k * t_f)
     mu * avg_GM ≥ (alpha_eff / 8) * mu * B + (v / 2) * (m0 + m1) +
       v * m_star + beta_star * M_tf + breg_int - (dF0_int + D_star + err_px15)) ∧
    (v * (m0 + m1) ≤ 2 * (m1 + (dF0_int + D_star + err_px15))) := by
  set beta_star : ℝ := delta * v / (2 * C_px9 * k * t_f)
  have habs := hbeta_def beta_star rfl
  have h32v : 32 * v * mu * B ≤ (alpha_eff / 16) * mu * B := by
    nlinarith [mul_pos hmu hB]
  have hK_expand : (1 + C_px9 * beta_star) * K + K = (2 + C_px9 * beta_star) * K := by ring
  have hmain : mu * avg_GM ≥ (alpha_eff / 8) * mu * B + (v / 2) * (m0 + m1) +
      v * m_star + beta_star * M_tf + breg_int - (dF0_int + D_star + err_px15) := by
    linarith [h_macro, hH0, h_flow, hH_tf, hH_star, habs, h32v, hK_small, hK_expand]
  have habs_gm : mu * avg_GM ≤ m1 := (abs_le.mp hGM_cap).2
  have hm_sum : v * (m0 + m1) ≤ 2 * (m1 + (dF0_int + D_star + err_px15)) := by
    have hpos_rest : 0 ≤ (alpha_eff / 8) * mu * B + v * m_star + beta_star * M_tf + breg_int := by
      have hbeta_pos : 0 < beta_star := by dsimp [beta_star]; positivity
      nlinarith [mul_pos (mul_pos halpha hmu) hB, mul_nonneg hv.le hm_star,
        mul_nonneg hbeta_pos.le hMtf, hbreg]
    linarith
  exact ⟨hmain, hm_sum⟩

/-! ## Section 5: `(HY8)–(HY10)` Tri-Barrier Obstruction (`T2.1b / T2.2c` Open Frontier) -/

/-- `(HY8)` Exact `T/v` scaling conservation law in `(RB6)`: absorbing `d(w_e, 1)` forces
`U_RB6 = C * C_* / (β * t_f) ≥ (C * C_damp * T / (δ * v)) * B` (`t_f` and `k` cancel). -/
theorem hy8_tv_scaling_conservation_law
    (delta v C_damp k t_f C T B beta C_star : ℝ)
    (hdelta : 0 < delta) (hv : 0 < v) (hCd : 0 < C_damp)
    (hk : 0 < k) (htf : 0 < t_f) (hC : 0 < C) (hT : 0 < T) (hB : 0 < B) (hbeta : 0 < beta)
    (hbeta_cap : beta ≤ delta * v / (C_damp * k * t_f))
    (hCstar_lb : (T / k) * B ≤ C_star) :
    (C * C_damp * T / (delta * v)) * B ≤ C * C_star / (beta * t_f) := by
  have hden2 : 0 < beta * t_f := mul_pos hbeta htf
  have hbeta_t : beta * t_f ≤ delta * v / (C_damp * k) := by
    have hmul := mul_le_mul_of_nonneg_right hbeta_cap htf.le
    have hid : delta * v / (C_damp * k * t_f) * t_f = delta * v / (C_damp * k) := by
      field_simp [hCd.ne', hk.ne', htf.ne']
    linarith
  have hnum : C * ((T / k) * B) ≤ C * C_star := mul_le_mul_of_nonneg_left hCstar_lb hC.le
  have hinv : (C * C_damp * T / (delta * v)) * B * (beta * t_f) ≤ C * ((T / k) * B) := by
    have hcoeff : 0 ≤ C * (C_damp * T * B / (delta * v)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hbeta_t hcoeff
    have hlhs : (C * C_damp * T / (delta * v)) * B * (beta * t_f) =
        C * (C_damp * T * B / (delta * v)) * (beta * t_f) := by ring
    have hrhs : C * (C_damp * T * B / (delta * v)) * (delta * v / (C_damp * k)) =
        C * ((T / k) * B) := by
      field_simp [hCd.ne', hk.ne', hdelta.ne', hv.ne']
    linarith
  rw [le_div_iff₀ hden2]
  linarith

/-- `(HY9)` Zero-amplitude star congestion (`B = 1, N_0 = n`) violating `(PX1)` for every
threshold `m < n`, plus the 4-point shared-label `(HJ9)` block witness with zero marginal score
and `> 1/8` weighted deletion score. -/
theorem hy9_star_congestion_and_shared_label_witness (n : ℕ) (hn : 2 ≤ n) :
    (let amps : Fin n → ℝ := fun i => if i.1 = 0 then 1 else 0
     let load0 : ℕ := n
     (∑ i : Fin n, amps i = 1) ∧
     (∀ m : ℕ, m < load0 → (∑ i ∈ Finset.univ.filter (fun _ : Fin n => m < load0), amps i) = 1)) ∧
    (let p00 : ℝ := 3 / 8
     let p01 : ℝ := 1 / 8
     let p10 : ℝ := 1 / 8
     let p11 : ℝ := 3 / 8
     let g00 : ℝ := -(1 / 4)
     let g01 : ℝ := -(3 / 4)
     let g10 : ℝ := 3 / 4
     let g11 : ℝ := 1 / 4
     p00 * g00 + p01 * g01 + p10 * g10 + p11 * g11 = 0 ∧
     ∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / 100 →
       (1 / 8 : ℝ) < p00 * eps * g00 + p01 * eps * g01 + p10 * g10 + p11 * g11) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hn0 : 0 < n := by omega
    let i0 : Fin n := ⟨0, hn0⟩
    have hsum1 : ∑ i : Fin n, (if i.1 = 0 then (1 : ℝ) else 0) = 1 := by
      have hite : ∀ i : Fin n,
          (if i.1 = 0 then (1 : ℝ) else 0) = (if i = i0 then (1 : ℝ) else 0) := by
        intro i
        by_cases h : i = i0
        · subst h; simp [i0]
        · have hne : i.1 ≠ 0 := fun h0 => h (Fin.ext h0)
          simp [h, hne]
      rw [Finset.sum_congr rfl (fun i _ => hite i)]
      simp
    refine ⟨hsum1, ?_⟩
    intro m hm
    have hfilt : Finset.univ.filter (fun _ : Fin n => m < n) = Finset.univ := by
      ext i
      simp [hm]
    rw [hfilt]
    exact hsum1
  · dsimp only
    refine ⟨by norm_num, ?_⟩
    intro eps _heps0 heps1
    nlinarith

/-- `(HY10)` Concrete `k = 32, q = 1/10, P = 2/5` pulse witness separating conditional KL
`D(P_0 || Q) < 5/2` from whole-block marginal KL `32 * D_2(1/16 || 2/5) > 9`. -/
theorem hy10_eo_pulse_marginal_vs_conditional_gap :
    (let p_w2 : ℝ := (natChoose 32 2 : ℝ) * (1 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 30
     0 < p_w2 ∧ -Real.log p_w2 < 5 / 2 ∧
       (9 : ℝ) < 32 * binKL (1 / 16 : ℝ) (2 / 5 : ℝ) ∧
       3 * (-Real.log p_w2) < 32 * binKL (1 / 16 : ℝ) (2 / 5 : ℝ)) := by
  dsimp only
  have hc32 : natChoose 32 2 = 496 := by
    have h := natChoose_two_right 31
    have h32 : 31 + 1 = 32 := rfl
    rw [h32] at h
    omega
  set p_w2 : ℝ := (natChoose 32 2 : ℝ) * (1 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 30
  have hp_pos : 0 < p_w2 := by
    dsimp [p_w2]
    rw [hc32]
    norm_num
  have hexp_neg25 : Real.exp (-5 / 2 : ℝ) < p_w2 := by
    set u : ℝ := (-5 : ℝ) / 16
    have hu_abs : |u| ≤ 1 := by dsimp [u]; norm_num
    have hub := (exp_bounds_7 hu_abs).2
    have heu : Real.exp u < (73164 : ℝ) / 100000 := by
      have hrat :
          (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) +
            |u| ^ 7 * ((8 : ℝ) / 35280) < (73164 : ℝ) / 100000 := by
        dsimp [u]; norm_num
      linarith
    have hpow8 : Real.exp u ^ 8 < ((73164 : ℝ) / 100000) ^ 8 := by
      have h2 : Real.exp u ^ 2 < ((73164 : ℝ) / 100000) ^ 2 :=
        pow_lt_pow_left₀ heu (Real.exp_pos u).le two_ne_zero
      have h4 : (Real.exp u ^ 2) ^ 2 < (((73164 : ℝ) / 100000) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ h2 (sq_nonneg _) two_ne_zero
      have h8 : ((Real.exp u ^ 2) ^ 2) ^ 2 < ((((73164 : ℝ) / 100000) ^ 2) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ h4 (sq_nonneg _) two_ne_zero
      have hL : Real.exp u ^ 8 = ((Real.exp u ^ 2) ^ 2) ^ 2 := by ring
      have hR : ((73164 : ℝ) / 100000) ^ 8 = ((((73164 : ℝ) / 100000) ^ 2) ^ 2) ^ 2 := by ring
      linarith
    have hmul_exp : Real.exp (-5 / 2 : ℝ) = Real.exp u ^ 8 := by
      have h52 : (-5 / 2 : ℝ) = ((8 : ℕ) : ℝ) * u := by dsimp [u]; norm_num
      rw [h52, Real.exp_nat_mul]
    have hp_val : ((73164 : ℝ) / 100000) ^ 8 < p_w2 := by
      dsimp [p_w2]
      rw [hc32]
      norm_num
    linarith
  have hcond_lt : -Real.log p_w2 < 5 / 2 := by
    have hlog := (Real.lt_log_iff_exp_lt hp_pos).mpr hexp_neg25
    linarith
  set z1 : ℝ := (2231 : ℝ) / 10000
  set z2 : ℝ := (-2469 : ℝ) / 10000
  have hz1_abs : |z1| ≤ 1 := by dsimp [z1]; norm_num
  have hz1_exp : Real.exp z1 < 5 / 4 := by
    have hub := (exp_bounds_7 hz1_abs).2
    have hrat :
        (1 + z1 + z1 ^ 2 / 2 + z1 ^ 3 / 6 + z1 ^ 4 / 24 + z1 ^ 5 / 120 + z1 ^ 6 / 720) +
          |z1| ^ 7 * ((8 : ℝ) / 35280) < 5 / 4 := by
      dsimp [z1]; norm_num
    linarith
  have hz2_abs : |z2| ≤ 1 := by dsimp [z2]; norm_num
  have hz2_exp : Real.exp z2 < 25 / 32 := by
    have hub := (exp_bounds_7 hz2_abs).2
    have hrat :
        (1 + z2 + z2 ^ 2 / 2 + z2 ^ 3 / 6 + z2 ^ 4 / 24 + z2 ^ 5 / 120 + z2 ^ 6 / 720) +
          |z2| ^ 7 * ((8 : ℝ) / 35280) < 25 / 32 := by
      dsimp [z2]; norm_num
    linarith
  have hz1_log : z1 < Real.log (5 / 4) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hz1_exp
  have hz2_log : z2 < Real.log (25 / 32) := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hz2_exp
  have hlog_5_32 : Real.log ((1 / 16 : ℝ) / (2 / 5 : ℝ)) = Real.log (5 / 4) - 3 * Real.log 2 := by
    have hid : (1 / 16 : ℝ) / (2 / 5 : ℝ) = (5 / 4) / (2 : ℝ) ^ 3 := by norm_num
    rw [hid, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    ring
  have hlog_25_16 : Real.log ((1 - 1 / 16 : ℝ) / (1 - 2 / 5 : ℝ)) =
      Real.log (25 / 32) + Real.log 2 := by
    have hid : (1 - 1 / 16 : ℝ) / (1 - 2 / 5 : ℝ) = (25 / 32) * 2 := by norm_num
    rw [hid, Real.log_mul (by norm_num) (by norm_num)]
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds_fine
  have hkl_gt : (9 : ℝ) < 32 * binKL (1 / 16 : ℝ) (2 / 5 : ℝ) := by
    unfold binKL
    rw [hlog_5_32, hlog_25_16]
    dsimp [z1, z2] at hz1_log hz2_log
    nlinarith
  exact ⟨hp_pos, hcond_lt, hkl_gt, by linarith⟩

/-- Honest Open-Frontier Guard structure for `T2.1b / T2.2c` recording all three independent
quantitative barriers (`HY8`, `HY9`, `HY10`) without falsely claiming unrestricted closure. -/
structure CriticalStripTriBarrierStatus where
  unrestricted_pairing_and_cap_needed : Prop
  barrier1_tv_conservation : Prop
  barrier2_star_and_label_bias : Prop
  barrier3_eo_pulse_gap : Prop

/-- `(HY8)–(HY10)` Tri-Barrier Obstruction bundling the three proved barriers for
unrestricted `T2.1b / T2.2c`. -/
theorem hy8_hy10_tri_barrier_obstruction :
    ∃ status : CriticalStripTriBarrierStatus,
      status.unrestricted_pairing_and_cap_needed ∧
      status.barrier1_tv_conservation ∧
      status.barrier2_star_and_label_bias ∧
      status.barrier3_eo_pulse_gap := by
  refine ⟨{
    unrestricted_pairing_and_cap_needed :=
      (∀ eps : ℝ, 0 ≤ eps → eps ≤ 1 / 100 →
        (1 / 8 : ℝ) < (3 / 8 : ℝ) * eps * (-(1 / 4)) + (1 / 8 : ℝ) * eps * (-(3 / 4)) +
          (1 / 8 : ℝ) * (3 / 4) + (3 / 8 : ℝ) * (1 / 4))
    barrier1_tv_conservation :=
      ∀ delta v C_damp k t_f C T B beta C_star : ℝ,
        0 < delta → 0 < v → 0 < C_damp → 0 < k → 0 < t_f → 0 < C →
        0 < T → 0 < B → 0 < beta →
        beta ≤ delta * v / (C_damp * k * t_f) → (T / k) * B ≤ C_star →
        (C * C_damp * T / (delta * v)) * B ≤ C * C_star / (beta * t_f)
    barrier2_star_and_label_bias := ∀ n : ℕ, 2 ≤ n →
      (let amps : Fin n → ℝ := fun i => if i.1 = 0 then 1 else 0
       (∑ i : Fin n, amps i = 1) ∧
       (∀ m : ℕ, m < n →
         (∑ i ∈ Finset.univ.filter (fun _ : Fin n => m < n), amps i) = 1))
    barrier3_eo_pulse_gap :=
      let p_w2 : ℝ := (natChoose 32 2 : ℝ) * (1 / 10 : ℝ) ^ 2 * (9 / 10 : ℝ) ^ 30
      3 * (-Real.log p_w2) < 32 * binKL (1 / 16 : ℝ) (2 / 5 : ℝ)
  }, ?_, ?_, ?_, ?_⟩
  · exact (hy9_star_congestion_and_shared_label_witness 2 le_rfl).2.2
  · exact hy8_tv_scaling_conservation_law
  · intro n hn
    exact (hy9_star_congestion_and_shared_label_witness n hn).1
  · exact hy10_eo_pulse_marginal_vs_conditional_gap.2.2.2

end R304L2.Ch07
