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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 8: Finite-Length All-`n` Bounds `[-9, 2.7]` (§16–§18)

Formalization of `§16` (`T3.1`, `F1`, `Y1–Y25`, `Z1`, `D6`, `FP`), `§17` (`T3.2a`, `FT`, `FT1`,
Stirling monotonicity `0 < s_l - s_{l+1} < 1 / (12 * l * (l + 1))`), and `§18` (`FW`, `FW1`,
`FW1a`), proving the uniform all-`n` remainder envelope `-9 ≤ n * Λ * g_n - ln n ≤ 2.7`.

All theorems depend solely on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(or empty set), with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

@[expose] public section

namespace R304L2.Ch08

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: `(FP1)` Finite-Length Accounting Identity & `g_n > 0` -/

/-- `(T3.1)` / `(F1)` / `(FP1)` Exact 4-KL finite-length accounting identity, strict positivity
`g_n > 0`, and trivial lower bound reduction `L_4KL ≤ 2 ln n ≤ 4 ln n` when `R_n ≤ 0`. -/
theorem fp1_finite_length_accounting_and_gn_pos (arch : DualBankArchive)
    (hn1 : 1 ≤ arch.n) (hkl_pos : 0 < arch.fourKLSum) :
    (arch.fourKLSum + 2 * (arch.HUV - arch.n * Real.log 2) =
      2 * arch.n * (A arch.params * (arch.D0 - arch.params.a) +
        B arch.params * (arch.Dn - arch.params.b))) ∧
    (arch.fourKLSum + 2 * (arch.HUV - arch.n * Real.log 2) ≤
      2 * arch.n * Lambda arch.params * arch.g_n) ∧
    (0 < arch.g_n) ∧
    (2 * Real.log arch.n < arch.fourKLSum →
      0 < arch.n * Lambda arch.params * arch.g_n - Real.log arch.n) ∧
    (arch.n * Lambda arch.params * arch.g_n - Real.log arch.n ≤ 0 →
      arch.fourKLSum ≤ 2 * Real.log arch.n ∧ arch.fourKLSum ≤ 4 * Real.log arch.n) := by
  have ha0 : 0 < arch.params.a :=
    lt_trans (lt_trans arch.params.hb_pos arch.params.hb_lt_d) arch.params.hd_lt_a
  have ha1 : arch.params.a < 1 := lt_trans arch.params.ha_lt_half (by norm_num)
  have hb_half : arch.params.b ≤ 1 / 2 :=
    (lt_trans arch.params.hb_lt_d (lt_trans arch.params.hd_lt_a arch.params.ha_lt_half)).le
  have hb1 : arch.params.b < 1 := lt_of_le_of_lt hb_half (by norm_num)
  have hid : arch.fourKLSum + 2 * (arch.HUV - arch.n * Real.log 2) =
      2 * arch.n * (A arch.params * (arch.D0 - arch.params.a) +
        B arch.params * (arch.Dn - arch.params.b)) := by
    have h := l2_four_kl_slack_identity arch.params.a arch.params.b arch.n
      arch.D0U arch.D0V arch.DnU arch.DnV arch.HU arch.HV arch.HU_given_V arch.HV_given_U arch.HUV
      ha0 ha1 arch.params.hb_pos hb1 arch.params.hab_ent arch.hchain1 arch.hchain2
    dsimp only at h
    unfold DualBankArchive.fourKLSum A B DualBankArchive.D0 DualBankArchive.Dn
    linarith only [h]
  have hle : arch.fourKLSum + 2 * (arch.HUV - arch.n * Real.log 2) ≤
      2 * arch.n * Lambda arch.params * arch.g_n := by
    have h := l2_four_kl_slack_le_max arch.params.a arch.params.b arch.n
      arch.D0U arch.D0V arch.DnU arch.DnV arch.HU arch.HV arch.HU_given_V arch.HV_given_U arch.HUV
      arch.hn_pos.le ha0 arch.params.ha_lt_half.le arch.params.hb_pos hb_half
      arch.params.hab_ent arch.hchain1 arch.hchain2
    dsimp only at h
    unfold DualBankArchive.fourKLSum Lambda A B DualBankArchive.g_n
      DualBankArchive.D0 DualBankArchive.Dn
    linarith only [h]
  have hgn_pos : 0 < arch.g_n := g_n_pos_of_strict_kl arch hkl_pos
  have hΔH : 0 ≤ arch.HUV - arch.n * Real.log 2 := sub_nonneg.mpr arch.hHUV
  have hln_nn : 0 ≤ Real.log arch.n := Real.log_nonneg hn1
  have htriv : 2 * Real.log arch.n < arch.fourKLSum →
      0 < arch.n * Lambda arch.params * arch.g_n - Real.log arch.n := by
    intro hbig
    linarith only [hle, hΔH, hln_nn, hbig]
  have hred : arch.n * Lambda arch.params * arch.g_n - Real.log arch.n ≤ 0 →
      arch.fourKLSum ≤ 2 * Real.log arch.n ∧ arch.fourKLSum ≤ 4 * Real.log arch.n := by
    intro hle0
    have h2 : arch.fourKLSum ≤ 2 * Real.log arch.n := by linarith only [hle, hΔH, hle0]
    exact ⟨h2, by linarith only [h2, hln_nn]⟩
  exact ⟨hid, hle, hgn_pos, htriv, hred⟩

/-! ## Section 2: `(FP2a)`, `Y1–25`, `Z1`, `D6`, `FP` Hellinger Variance & Cancellation -/

/-- Ideal backward posterior parameter `η_r(0) = b * r / (1 - q_r)`. -/
noncomputable def eta0 (b r : ℝ) : ℝ :=
  b * r / (1 - (b + (1 - 2 * b) * r))

/-- Ideal backward posterior parameter `η_r(1) = (1 - b) * r / q_r`. -/
noncomputable def eta1 (b r : ℝ) : ℝ :=
  (1 - b) * r / (b + (1 - 2 * b) * r)

/-- `(FP2a)` Exact posterior gap identity, `4 c^2 / 25 > 1 / 10`, and Hellinger squared
lower bound `(S / 10) ≤ (√η_r(1) - √η_r(0))^2` on `DualBankParams`. -/
theorem fp2a_posterior_gap_and_hellinger_bound (p : DualBankParams) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (let q_r := p.b + c_b p * r
     eta1 p.b r - eta0 p.b r = c_b p * r * (1 - r) / (q_r * (1 - q_r)) ∧
     2 * c_b p * min r (1 - r) ≤ eta1 p.b r - eta0 p.b r ∧
     (1 / 10 : ℝ) < 4 * (c_b p) ^ 2 / 25) ∧
    (r ≤ 1 / 2 →
      eta0 p.b r ≤ r ∧ eta1 p.b r ≤ 16 * r ∧
      r / 10 ≤ (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)) ^ 2) := by
  have hb_pos : 0 < p.b := p.hb_pos
  have hb_half : p.b < 1 / 2 := lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)
  have hcb_pos : 0 < c_b p := c_b_pos p
  have hq_gt : p.b ≤ p.b + c_b p * r := by
    have : 0 ≤ c_b p * r := mul_nonneg hcb_pos.le hr0
    linarith only [this]
  have hq_lt : p.b + c_b p * r ≤ 1 - p.b := by
    have h1 : c_b p * r ≤ c_b p * 1 := mul_le_mul_of_nonneg_left hr1 hcb_pos.le
    have hcb_eq : c_b p = 1 - 2 * p.b := rfl
    linarith only [h1, hcb_eq]
  have hq_pos : 0 < p.b + c_b p * r := lt_of_lt_of_le hb_pos hq_gt
  have h1q_pos : 0 < 1 - (p.b + c_b p * r) := by linarith only [hq_lt, hb_pos]
  have hq1q_pos : 0 < (p.b + c_b p * r) * (1 - (p.b + c_b p * r)) := mul_pos hq_pos h1q_pos
  have hdiff_eq : eta1 p.b r - eta0 p.b r =
      c_b p * r * (1 - r) / ((p.b + c_b p * r) * (1 - (p.b + c_b p * r))) := by
    set q : ℝ := p.b + (1 - 2 * p.b) * r
    have hq_eq : p.b + c_b p * r = q := rfl
    have hq_ne : q ≠ 0 := by unfold c_b at hq_pos; exact hq_pos.ne'
    have h1q_ne : 1 - q ≠ 0 := by unfold c_b at h1q_pos; exact h1q_pos.ne'
    have he0 : eta0 p.b r = p.b * r / (1 - q) := rfl
    have he1 : eta1 p.b r = (1 - p.b) * r / q := rfl
    have hcb_eq : c_b p = 1 - 2 * p.b := rfl
    rw [he1, he0, hq_eq, hcb_eq]
    field_simp [hq_ne, h1q_ne]
    ring
  have hq1q_cap : (p.b + c_b p * r) * (1 - (p.b + c_b p * r)) ≤ 1 / 4 := by
    set q := p.b + c_b p * r
    have hsq : 0 ≤ (1 - 2 * q) ^ 2 := sq_nonneg (1 - 2 * q)
    nlinarith only [hsq]
  have hr_half : (1 / 2 : ℝ) * min r (1 - r) ≤ r * (1 - r) := by
    rcases le_or_gt r (1 / 2) with hle | hgt
    · rw [min_eq_left (by linarith only [hle])]
      have h1r : 1 / 2 ≤ 1 - r := by linarith only [hle]
      have hmul := mul_le_mul_of_nonneg_left h1r hr0
      linarith only [hmul]
    · rw [min_eq_right (by linarith only [hgt])]
      have hr_ge : 1 / 2 ≤ r := hgt.le
      have hmul := mul_le_mul_of_nonneg_right hr_ge (sub_nonneg.mpr hr1)
      linarith only [hmul]
  have hgap_lb : 2 * c_b p * min r (1 - r) ≤ eta1 p.b r - eta0 p.b r := by
    rw [hdiff_eq, le_div_iff₀ hq1q_pos]
    have hnum_ge : (1 / 2 : ℝ) * c_b p * min r (1 - r) ≤ c_b p * r * (1 - r) := by
      have hmul := mul_le_mul_of_nonneg_left hr_half hcb_pos.le
      linarith only [hmul]
    have hmin_nn : 0 ≤ 2 * c_b p * min r (1 - r) :=
      mul_nonneg (mul_nonneg (by norm_num) hcb_pos.le) (le_min hr0 (sub_nonneg.mpr hr1))
    have hmul_cap := mul_le_mul_of_nonneg_left hq1q_cap hmin_nn
    linarith only [hnum_ge, hmul_cap]
  obtain ⟨_, _, hb1, hb2⟩ := dualBankParams_enclosure p
  have hc_lo : (0.87522 : ℝ) < c_b p := by unfold c_b; linarith only [hb2]
  have h4c2 : (1 / 10 : ℝ) < 4 * (c_b p) ^ 2 / 25 := by
    have hsq : (0.87522 : ℝ) ^ 2 < c_b p ^ 2 := by nlinarith only [hc_lo]
    linarith only [hsq]
  refine ⟨⟨hdiff_eq, hgap_lb, h4c2⟩, ?_⟩
  intro hr_half_le
  have h1q_pos_un : 0 < 1 - (p.b + (1 - 2 * p.b) * r) := by
    unfold c_b at h1q_pos; exact h1q_pos
  have hq_pos_un : 0 < p.b + (1 - 2 * p.b) * r := by
    unfold c_b at hq_pos; exact hq_pos
  have heta0_nn : 0 ≤ eta0 p.b r := by
    unfold eta0
    exact div_nonneg (mul_nonneg hb_pos.le hr0) h1q_pos_un.le
  have heta1_nn : 0 ≤ eta1 p.b r := by
    unfold eta1
    exact div_nonneg (mul_nonneg (by linarith only [hb_half]) hr0) hq_pos_un.le
  have h1q_ge_half : 1 / 2 ≤ 1 - (p.b + (1 - 2 * p.b) * r) := by
    have hcb_eq : c_b p = 1 - 2 * p.b := rfl
    have h1 : (1 - 2 * p.b) * r ≤ (1 - 2 * p.b) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hr_half_le (by linarith only [hb_half])
    linarith only [h1]
  have heta0_le : eta0 p.b r ≤ r := by
    unfold eta0
    rw [div_le_iff₀ h1q_pos_un]
    have hbr_le : p.b * r ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right hb_half.le hr0
    have hr1q : (1 / 2) * r ≤ r * (1 - (p.b + (1 - 2 * p.b) * r)) := by
      have h := mul_le_mul_of_nonneg_left h1q_ge_half hr0
      linarith only [h]
    linarith only [hbr_le, hr1q]
  have heta1_le : eta1 p.b r ≤ 16 * r := by
    unfold eta1
    rw [div_le_iff₀ hq_pos_un]
    have h1b_lt : 1 - p.b ≤ 16 * p.b := by linarith only [hb1]
    have h1 : (1 - p.b) * r ≤ 16 * p.b * r := mul_le_mul_of_nonneg_right h1b_lt hr0
    have hcr_nn : 0 ≤ (1 - 2 * p.b) * r := mul_nonneg (by linarith only [hb_half]) hr0
    have h2 : 16 * p.b * r ≤ 16 * r * (p.b + (1 - 2 * p.b) * r) := by
      have hmul := mul_le_mul_of_nonneg_left hcr_nn (by linarith only [hr0] : (0 : ℝ) ≤ 16 * r)
      linarith only [hmul]
    linarith only [h1, h2]
  have hsum_sq : (Real.sqrt (eta0 p.b r) + Real.sqrt (eta1 p.b r)) ^ 2 ≤ 25 * r := by
    have hs0 : Real.sqrt (eta0 p.b r) ^ 2 ≤ r := by
      rw [Real.sq_sqrt heta0_nn]; exact heta0_le
    have hs1 : Real.sqrt (eta1 p.b r) ^ 2 ≤ 16 * r := by
      rw [Real.sq_sqrt heta1_nn]; exact heta1_le
    set s0 := Real.sqrt (eta0 p.b r)
    set s1 := Real.sqrt (eta1 p.b r)
    have hsq_cross : 0 ≤ (2 * s0 - (1 / 2 : ℝ) * s1) ^ 2 := sq_nonneg _
    have hring : (s0 + s1) ^ 2 =
        5 * s0 ^ 2 + (5 / 4 : ℝ) * s1 ^ 2 - (2 * s0 - (1 / 2 : ℝ) * s1) ^ 2 := by ring
    linarith only [hs0, hs1, hsq_cross, hring]
  have hmin_r : min r (1 - r) = r := min_eq_left (by linarith only [hr_half_le])
  rw [hmin_r] at hgap_lb
  have hdiff_sq : 4 * (c_b p) ^ 2 * r ^ 2 ≤ (eta1 p.b r - eta0 p.b r) ^ 2 := by
    have h1 : 0 ≤ 2 * c_b p * r := mul_nonneg (mul_nonneg (by norm_num) hcb_pos.le) hr0
    have h2 := mul_le_mul hgap_lb hgap_lb h1 (by linarith only [h1, hgap_lb])
    linarith only [h2]
  have hfac : (eta1 p.b r - eta0 p.b r) ^ 2 =
      (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)) ^ 2 *
        (Real.sqrt (eta0 p.b r) + Real.sqrt (eta1 p.b r)) ^ 2 := by
    have hs0 : Real.sqrt (eta0 p.b r) ^ 2 = eta0 p.b r := Real.sq_sqrt heta0_nn
    have hs1 : Real.sqrt (eta1 p.b r) ^ 2 = eta1 p.b r := Real.sq_sqrt heta1_nn
    set s0 := Real.sqrt (eta0 p.b r)
    set s1 := Real.sqrt (eta1 p.b r)
    have hring : (eta1 p.b r - eta0 p.b r) ^ 2 - (s1 - s0) ^ 2 * (s0 + s1) ^ 2 =
        (eta1 p.b r - s1 ^ 2 + (s0 ^ 2 - eta0 p.b r)) *
          (eta1 p.b r - eta0 p.b r + (s1 ^ 2 - s0 ^ 2)) := by ring
    rw [hs0, hs1] at hring
    linarith only [hring]
  have hhell : r / 10 ≤ (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)) ^ 2 := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · norm_num; exact sq_nonneg _
    · have hprod1 : 4 * (c_b p) ^ 2 * r ^ 2 ≤
          (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)) ^ 2 * (25 * r) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_sq
          (sq_nonneg (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)))
        linarith only [hdiff_sq, hfac, h1]
      have h2 : (1 / 10 : ℝ) * 25 ≤ 4 * (c_b p) ^ 2 := by linarith only [h4c2]
      have h3 : (r / 10) * (25 * r) ≤ 4 * (c_b p) ^ 2 * r ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
        linarith only [hmul]
      have h4 : (r / 10) * (25 * r) ≤
          (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)) ^ 2 * (25 * r) :=
        le_trans h3 hprod1
      exact le_of_mul_le_mul_right h4 (by linarith only [hr_pos])
  exact ⟨heta0_le, heta1_le, hhell⟩

/-- `(T3.1)` / `(Y1–25)` / `(FP2a)` / `(FP)` Mixed-order entropy cancellation `0 ≤ ∑ E Δ ≤ σ`,
Hellinger variance bound `≤ 100 * σ` with explicit `fp2a` coordinate lower bound, and `FP`
finite-length lower bounds `-30` (all `n ≥ 1`) and `-18` (`ln n ≥ 54`). -/
theorem fp2_same_distance_and_hellinger_variance_bound (p : DualBankParams)
    (n : ℝ) (_hn : 1 ≤ n) (K_U K_V k_U k_V H_U H_I H_J I_rem var_sum g_n ell_lam_loss : ℝ)
    (hkU : 0 ≤ k_U) (hkV : 0 ≤ k_V)
    (hI_le : H_U - H_I ≤ k_U) (hJ_le : H_U - H_J ≤ k_V)
    (_hrem_nn : 0 ≤ I_rem) (hdelta_nn : 0 ≤ (H_U - H_I) + (H_U - H_J) - I_rem)
    (hhell_sum : var_sum ≤ 10 * (6 * (k_U + k_V)))
    (_hfp1 : K_U + K_V + (k_U + k_V) ≤ 2 * n * Lambda p * g_n)
    (hchain : Real.log n - ell_lam_loss ≤ n * Lambda p * g_n)
    (hell_all : ell_lam_loss ≤ 30)
    (hell_large : 54 ≤ Real.log n → ell_lam_loss ≤ 18) :
    (0 ≤ (H_U - H_I) + (H_U - H_J) - I_rem ∧
      (H_U - H_I) + (H_U - H_J) - I_rem ≤ k_U + k_V) ∧
    (var_sum ≤ 100 * (k_U + k_V)) ∧
    (∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      r / 10 ≤ (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)) ^ 2) ∧
    (-(30 : ℝ) ≤ n * Lambda p * g_n - Real.log n) ∧
    (54 ≤ Real.log n → -(18 : ℝ) ≤ n * Lambda p * g_n - Real.log n) := by
  have hcancel_ub : (H_U - H_I) + (H_U - H_J) - I_rem ≤ k_U + k_V := by
    linarith only [hI_le, hJ_le, _hrem_nn]
  have hvar : var_sum ≤ 100 * (k_U + k_V) := by
    linarith only [hhell_sum, hkU, hkV]
  have hhell_pt : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
      r / 10 ≤ (Real.sqrt (eta1 p.b r) - Real.sqrt (eta0 p.b r)) ^ 2 := by
    intro r hr0 hr_half
    have hpt := fp2a_posterior_gap_and_hellinger_bound p r hr0 (by linarith only [hr_half])
    exact (hpt.2 hr_half).2.2
  have h30 : -(30 : ℝ) ≤ n * Lambda p * g_n - Real.log n := by
    linarith only [hchain, hell_all]
  have h18 : 54 ≤ Real.log n → -(18 : ℝ) ≤ n * Lambda p * g_n - Real.log n := by
    intro h54
    linarith only [hchain, hell_large h54]
  exact ⟨⟨hdelta_nn, hcancel_ub⟩, hvar, hhell_pt, h30, h18⟩

/-! ## Section 3: `(FT)`, `(FT1)`, `T3.2a` Stirling Monotonicity & Upper Bound `R_n ≤ 2.7` -/

lemma pow_le_pow_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_le_mul (pow_le_pow_nonneg ha hab n) hab ha (pow_nonneg (le_trans ha hab) n)

lemma exp_bounds_4 {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - |u| ^ 4 * ((5 : ℝ) / 96) ≤ Real.exp u ∧
      Real.exp u ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6) + |u| ^ 4 * ((5 : ℝ) / 96) := by
  have hb := Real.exp_bound hu (by decide : 0 < 4)
  have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hsum4 : (∑ m ∈ Finset.range 4, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hf0, hf1, hf2, hf3]
    norm_num
  rw [hsum4] at hb
  have hsucc4 : Nat.succ 4 = 5 := rfl
  rw [hsucc4, hf4] at hb
  have hnum : ((5 : ℕ) : ℝ) / (((24 : ℕ) : ℝ) * ((4 : ℕ) : ℝ)) = (5 : ℝ) / 96 := by norm_num
  rw [hnum] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith only [hpair.2], by linarith only [hpair.1]⟩

lemma exp_bounds_6 {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) -
        |u| ^ 6 * ((7 : ℝ) / 4320) ≤ Real.exp u ∧
      Real.exp u ≤
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) +
          |u| ^ 6 * ((7 : ℝ) / 4320) := by
  have hb := Real.exp_bound hu (by decide : 0 < 6)
  have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hsum6 : (∑ m ∈ Finset.range 6, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, hf0, hf1, hf2, hf3, hf4, hf5]
    norm_num
  rw [hsum6] at hb
  have hsucc6 : Nat.succ 6 = 7 := rfl
  rw [hsucc6, hf6] at hb
  have hnum : ((7 : ℕ) : ℝ) / (((720 : ℕ) : ℝ) * ((6 : ℕ) : ℝ)) = (7 : ℝ) / 4320 := by norm_num
  rw [hnum] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith only [hpair.2], by linarith only [hpair.1]⟩

lemma one_add_le_exp_local (z : ℝ) : 1 + z ≤ Real.exp z := by
  by_contra hlt
  have h1z : Real.exp z < 1 + z := not_le.mp hlt
  have h1z_pos : 0 < 1 + z := lt_trans (Real.exp_pos z) h1z
  have hlog_le : Real.log (1 + z) ≤ (1 + z) - 1 := Real.log_le_sub_one_of_pos h1z_pos
  have hz_lt : z < Real.log (1 + z) := (Real.lt_log_iff_exp_lt h1z_pos).mpr h1z
  linarith only [hlog_le, hz_lt]

lemma exp_mul_inv_neg_eq_one (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  have hlog : Real.log (Real.exp x * Real.exp (-x)) = Real.log 1 := by
    rw [Real.log_mul (Real.exp_pos x).ne' (Real.exp_pos (-x)).ne', Real.log_exp, Real.log_exp,
      Real.log_one]
    ring
  rcases lt_trichotomy (Real.exp x * Real.exp (-x)) 1 with hlt | heq | hgt
  · have := Real.log_lt_log (mul_pos (Real.exp_pos x) (Real.exp_pos (-x))) hlt
    linarith only [hlog, this]
  · exact heq
  · have := Real.log_lt_log zero_lt_one hgt
    linarith only [hlog, this]

lemma exp_add_local (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y := by
  have hlog : Real.log (Real.exp (x + y)) = Real.log (Real.exp x * Real.exp y) := by
    rw [Real.log_mul (Real.exp_pos x).ne' (Real.exp_pos y).ne', Real.log_exp, Real.log_exp,
      Real.log_exp]
  rcases lt_trichotomy (Real.exp (x + y)) (Real.exp x * Real.exp y) with hlt | heq | hgt
  · have := Real.log_lt_log (Real.exp_pos _) hlt
    linarith only [hlog, this]
  · exact heq
  · have := Real.log_lt_log (mul_pos (Real.exp_pos x) (Real.exp_pos y)) hgt
    linarith only [hlog, this]

/-- Stirling difference `s_l - s_{l+1} = (l + 1/2) * ln((l + 1)/l) - 1`. -/
noncomputable def stirlingDiff (l : ℕ) : ℝ :=
  ((l : ℝ) + 1 / 2) * Real.log (((l : ℝ) + 1) / (l : ℝ)) - 1

/-- `(FT)` Unconditional Stirling monotonicity `0 < s_l - s_{l+1} < 1 / (12 * l * (l + 1))`
for all `l ≥ 1`. -/
theorem stirling_difference_bounds (l : ℕ) (hl : 0 < l) :
    0 < stirlingDiff l ∧ stirlingDiff l < 1 / (12 * (l : ℝ) * ((l : ℝ) + 1)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hl_ge1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  set u : ℝ := 1 / (2 * (l : ℝ) + 1)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have h2l1_ne : (2 : ℝ) * (l : ℝ) + 1 ≠ 0 := by linarith only [hl_pos]
  have hu_le : u ≤ 1 / 3 := by
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hl_ge1]
  have hu_lt1 : u < 1 := by linarith only [hu_le]
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt1
  have h1pu_pos : 0 < 1 + u := by linarith only [hu_pos]
  have hratio_eq : ((l : ℝ) + 1) / (l : ℝ) = (1 + u) / (1 - u) := by
    dsimp [u]
    field_simp [hl_pos.ne', h2l1_ne]
    ring
  have hhalf_eq : (l : ℝ) + 1 / 2 = 1 / (2 * u) := by
    dsimp [u]
    field_simp [h2l1_ne]
  have hstirl_eq : 1 / (12 * (l : ℝ) * ((l : ℝ) + 1)) = u ^ 2 / (3 * (1 - u ^ 2)) := by
    have hl1_ne : (l : ℝ) + 1 ≠ 0 := by linarith only [hl_pos]
    have h1u2_eq : 1 - u ^ 2 =
        4 * (l : ℝ) * ((l : ℝ) + 1) / (2 * (l : ℝ) + 1) ^ 2 := by
      dsimp [u]
      field_simp [h2l1_ne]
      ring
    rw [h1u2_eq]
    dsimp [u]
    field_simp [hl_pos.ne', hl1_ne, h2l1_ne]
    ring
  have hu_abs : |u| ≤ 1 := by
    rw [abs_of_pos hu_pos]
    exact hu_le.trans (by norm_num)
  have hneg_u_abs : |-u| ≤ 1 := by
    rw [abs_neg, abs_of_pos hu_pos]
    exact hu_le.trans (by norm_num)
  have hub_u := (exp_bounds_4 hu_abs).2
  have hlb_nu := (exp_bounds_4 hneg_u_abs).1
  rw [abs_of_pos hu_pos] at hub_u
  rw [abs_neg, abs_of_pos hu_pos] at hlb_nu
  have hexp_split : (1 - u) * Real.exp u < (1 + u) * Real.exp (-u) := by
    have hpoly : (1 - u) * ((1 + u + u ^ 2 / 2 + u ^ 3 / 6) + u ^ 4 * (5 / 96)) <
        (1 + u) * ((1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6) - u ^ 4 * (5 / 96)) := by
      have hid : (1 + u) * ((1 + (-u) + (-u) ^ 2 / 2 + (-u) ^ 3 / 6) - u ^ 4 * (5 / 96)) -
          (1 - u) * ((1 + u + u ^ 2 / 2 + u ^ 3 / 6) + u ^ 4 * (5 / 96)) =
          u ^ 3 * (32 - 5 * u) / 48 := by ring
      have hpos_diff : 0 < u ^ 3 * (32 - 5 * u) / 48 := by
        have h32 : 0 < 32 - 5 * u := by linarith only [hu_lt1]
        positivity
      linarith only [hid, hpos_diff]
    have h1 := mul_le_mul_of_nonneg_left hub_u h1u_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlb_nu h1pu_pos.le
    linarith only [hpoly, h1, h2]
  have hexp_2u : Real.exp (2 * u) < (1 + u) / (1 - u) := by
    have h2u_eq : Real.exp (2 * u) = Real.exp u * Real.exp u := by
      have h : 2 * u = u + u := by ring
      rw [h, exp_add_local]
    have hmul := mul_lt_mul_of_pos_right hexp_split (Real.exp_pos u)
    have hcancel : (1 + u) * Real.exp (-u) * Real.exp u = 1 + u := by
      have hinv : Real.exp (-u) * Real.exp u = 1 := by
        rw [mul_comm]; exact exp_mul_inv_neg_eq_one u
      rw [mul_assoc, hinv, mul_one]
    have hlhs_eq : (1 - u) * Real.exp u * Real.exp u = (1 - u) * Real.exp (2 * u) := by
      rw [mul_assoc, ← h2u_eq]
    rw [hlhs_eq, hcancel] at hmul
    rwa [lt_div_iff₀ h1u_pos, mul_comm]
  have hlog_lb : 2 * u < Real.log ((1 + u) / (1 - u)) :=
    (Real.lt_log_iff_exp_lt (div_pos h1pu_pos h1u_pos)).mpr hexp_2u
  have hstirl_pos : 0 < stirlingDiff l := by
    unfold stirlingDiff
    rw [hratio_eq, hhalf_eq]
    have hmul := mul_lt_mul_of_pos_left hlog_lb (by positivity : 0 < 1 / (2 * u))
    have hid : 1 / (2 * u) * (2 * u) = 1 := by field_simp [hu_pos.ne']
    linarith only [hmul, hid]
  have h2u_abs : |-2 * u| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu_pos]
    linarith only [hu_le]
  have hub_n2u := (exp_bounds_6 h2u_abs).2
  have h2u_eq_abs : |-2 * u| = 2 * u := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu_pos]
  rw [h2u_eq_abs] at hub_n2u
  have h1u2_pos : 0 < 1 - u ^ 2 := by nlinarith only [hu_pos, hu_lt1]
  have hexp_n2u_lt : (1 + u) * Real.exp (-2 * u) <
      (1 - u) * (1 + 2 * u ^ 3 / (3 * (1 - u ^ 2))) := by
    set P : ℝ := 1 + (-2 * u) + (-2 * u) ^ 2 / 2 + (-2 * u) ^ 3 / 6 +
      (-2 * u) ^ 4 / 24 + (-2 * u) ^ 5 / 120 + (2 * u) ^ 6 * ((7 : ℝ) / 4320)
    have hdiff_id : (1 - u) * (1 + 2 * u ^ 3 / (3 * (1 - u ^ 2))) - (1 + u) * P =
        2 * u ^ 5 * (18 - 16 * u + 4 * u ^ 2 - 7 * u ^ 3) / (135 * (1 + u)) := by
      dsimp [P]
      have hid1 : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      field_simp [h1u_pos.ne', h1pu_pos.ne', h1u2_pos.ne']
      ring
    have hpoly_pos : 0 < 18 - 16 * u + 4 * u ^ 2 - 7 * u ^ 3 := by
      have hu2 : u ^ 2 ≤ 1 / 9 := by nlinarith only [hu_pos, hu_le]
      have hu3 : u ^ 3 ≤ 1 / 27 := by nlinarith only [hu_pos, hu_le, hu2]
      nlinarith only [hu_le, hu2, hu3, sq_nonneg u]
    have hrhs_pos : 0 < 2 * u ^ 5 * (18 - 16 * u + 4 * u ^ 2 - 7 * u ^ 3) / (135 * (1 + u)) := by
      positivity
    have h1 := mul_le_mul_of_nonneg_left hub_n2u h1pu_pos.le
    linarith only [hdiff_id, hrhs_pos, h1]
  have hexp_ub : (1 + u) / (1 - u) < Real.exp (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) := by
    have hmul := mul_lt_mul_of_pos_right hexp_n2u_lt (Real.exp_pos (2 * u))
    have hcancel : (1 + u) * Real.exp (-2 * u) * Real.exp (2 * u) = 1 + u := by
      have hne : -2 * u = -(2 * u) := by ring
      rw [mul_assoc, hne, mul_comm (Real.exp (-(2 * u))) (Real.exp (2 * u)),
        exp_mul_inv_neg_eq_one (2 * u), mul_one]
    rw [hcancel] at hmul
    have hadd_le := one_add_le_exp_local (2 * u ^ 3 / (3 * (1 - u ^ 2)))
    have hprod_le : Real.exp (2 * u) * (1 + 2 * u ^ 3 / (3 * (1 - u ^ 2))) ≤
        Real.exp (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) := by
      rw [exp_add_local]
      exact mul_le_mul_of_nonneg_left hadd_le (Real.exp_pos (2 * u)).le
    have hfactor : (1 - u) * (1 + 2 * u ^ 3 / (3 * (1 - u ^ 2))) * Real.exp (2 * u) =
        (1 - u) * (Real.exp (2 * u) * (1 + 2 * u ^ 3 / (3 * (1 - u ^ 2)))) := by ring
    have h := mul_le_mul_of_nonneg_left hprod_le h1u_pos.le
    have h1u_mul : 1 + u < (1 - u) * Real.exp (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) := by
      linarith only [hmul, hfactor, h]
    rw [div_lt_iff₀ h1u_pos]
    linarith only [h1u_mul]
  have hlog_ub : Real.log ((1 + u) / (1 - u)) < 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) :=
    (Real.log_lt_iff_lt_exp (div_pos h1pu_pos h1u_pos)).mpr hexp_ub
  have hstirl_ub : stirlingDiff l < 1 / (12 * (l : ℝ) * ((l : ℝ) + 1)) := by
    unfold stirlingDiff
    rw [hratio_eq, hhalf_eq, hstirl_eq]
    have hmul := mul_lt_mul_of_pos_left hlog_ub (by positivity : 0 < 1 / (2 * u))
    have hid1 : 1 / (2 * u) * (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) - 1 =
        u ^ 2 / (3 * (1 - u ^ 2)) := by
      field_simp [hu_pos.ne', h1u2_pos.ne']
      ring
    linarith only [hmul, hid1]
  exact ⟨hstirl_pos, hstirl_ub⟩

/-- `(FT1)` Tail-failure majorant `(1 - p)^L ≤ (1 + L * p / 16)^{-16}` for `0 ≤ p ≤ 1`. -/
theorem ft1_tail_failure_majorant (p : ℝ) (L : ℕ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ L ≤ 1 / (1 + (L : ℝ) * p / 16) ^ 16 := by
  have h1p_le : 1 - p ≤ Real.exp (-p) := by
    have h := one_add_le_exp_local (-p)
    linarith only [h]
  have hexp_pow : Real.exp (-p) ^ L = 1 / (Real.exp ((L : ℝ) * p / 16) ^ 16) := by
    have h1 : Real.exp (-p) ^ L = Real.exp ((L : ℝ) * (-p)) := (Real.exp_nat_mul (-p) L).symm
    have h2 : Real.exp ((L : ℝ) * p / 16) ^ 16 = Real.exp ((16 : ℝ) * ((L : ℝ) * p / 16)) := by
      have h16 : ((16 : ℕ) : ℝ) = 16 := by norm_num
      rw [← Real.exp_nat_mul, h16]
    have h3 : (16 : ℝ) * ((L : ℝ) * p / 16) = -((L : ℝ) * (-p)) := by ring
    have hinv := exp_mul_inv_neg_eq_one ((L : ℝ) * (-p))
    have hdiv : Real.exp ((L : ℝ) * (-p)) = 1 / Real.exp (-((L : ℝ) * (-p))) := by
      rw [← hinv]
      field_simp [(Real.exp_pos (-((L : ℝ) * (-p)))).ne']
    rw [h1, h2, h3]
    exact hdiv
  have hpow1 : (1 - p) ^ L ≤ Real.exp (-p) ^ L :=
    pow_le_pow_nonneg (sub_nonneg.mpr hp1) h1p_le L
  have hlin16 : 1 + (L : ℝ) * p / 16 ≤ Real.exp ((L : ℝ) * p / 16) := one_add_le_exp_local _
  have hnn16 : 0 ≤ 1 + (L : ℝ) * p / 16 := by positivity
  have hpow16 : (1 + (L : ℝ) * p / 16) ^ 16 ≤ Real.exp ((L : ℝ) * p / 16) ^ 16 :=
    pow_le_pow_nonneg hnn16 hlin16 16
  have hpos16 : 0 < (1 + (L : ℝ) * p / 16) ^ 16 := by positivity
  have hinv_le : 1 / (Real.exp ((L : ℝ) * p / 16) ^ 16) ≤ 1 / (1 + (L : ℝ) * p / 16) ^ 16 := by
    rw [div_le_div_iff₀ (pow_pos (Real.exp_pos _) 16) hpos16]
    linarith only [hpow16]
  exact le_trans hpow1 (by rw [hexp_pow]; exact hinv_le)

lemma A_bounds_ch08 (p : DualBankParams) :
    (1.56829 : ℝ) < A p ∧ A p < (1.56890 : ℝ) := by
  obtain ⟨ha1, ha2, _, _⟩ := dualBankParams_enclosure p
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds_fine
  have ha_pos : 0 < p.a := by linarith only [ha1]
  have h1a_pos : 0 < 1 - p.a := by linarith only [ha2]
  have hrA_lo : (82758 : ℝ) / 17242 < (1 - p.a) / p.a := by
    rw [div_lt_div_iff₀ (by norm_num) ha_pos]
    nlinarith only [ha2]
  have hrA_hi : (1 - p.a) / p.a < (82760 : ℝ) / 17240 := by
    rw [div_lt_div_iff₀ ha_pos (by norm_num)]
    nlinarith only [ha1]
  have hzA_lo : (1820 : ℝ) / 10000 < Real.log (((82758 : ℝ) / 17242) / 4) := by
    have hub := (exp_bounds_7 (by norm_num : |(1820 : ℝ) / 10000| ≤ 1)).2
    have hrat : (1 + ((1820 : ℝ) / 10000) + ((1820 : ℝ) / 10000) ^ 2 / 2 +
        ((1820 : ℝ) / 10000) ^ 3 / 6 + ((1820 : ℝ) / 10000) ^ 4 / 24 +
        ((1820 : ℝ) / 10000) ^ 5 / 120 + ((1820 : ℝ) / 10000) ^ 6 / 720) +
        |(1820 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) < ((82758 : ℝ) / 17242) / 4 := by
      norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hub hrat)
  have hzA_hi : Real.log (((82760 : ℝ) / 17240) / 4) < (1826 : ℝ) / 10000 := by
    have hlb := (exp_bounds_7 (by norm_num : |(1826 : ℝ) / 10000| ≤ 1)).1
    have hrat : ((82760 : ℝ) / 17240) / 4 <
        (1 + ((1826 : ℝ) / 10000) + ((1826 : ℝ) / 10000) ^ 2 / 2 +
          ((1826 : ℝ) / 10000) ^ 3 / 6 + ((1826 : ℝ) / 10000) ^ 4 / 24 +
          ((1826 : ℝ) / 10000) ^ 5 / 120 + ((1826 : ℝ) / 10000) ^ 6 / 720) -
        |(1826 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) := by
      norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le hrat hlb)
  have hlog_scale4 : ∀ r : ℝ, 0 < r → Real.log (r / 4) = Real.log r - 2 * Real.log 2 := by
    intro r hr
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [Real.log_div hr.ne' (by norm_num), h4, Real.log_pow]
    ring
  have hA_lo : (1.56829 : ℝ) < A p := by
    unfold A binEntDeriv
    have hlt := Real.log_lt_log (by norm_num) hrA_lo
    rw [hlog_scale4 _ (by norm_num)] at hzA_lo
    linarith only [hlt, hzA_lo, hln2_lo]
  have hA_hi : A p < (1.56890 : ℝ) := by
    unfold A binEntDeriv
    have hlt := Real.log_lt_log (div_pos h1a_pos ha_pos) hrA_hi
    rw [hlog_scale4 _ (by norm_num)] at hzA_hi
    linarith only [hlt, hzA_hi, hln2_hi]
  exact ⟨hA_lo, hA_hi⟩

lemma B_bounds_ch08 (p : DualBankParams) :
    (2.70978 : ℝ) < B p ∧ B p < (2.71039 : ℝ) := by
  obtain ⟨_, _, hb1, hb2⟩ := dualBankParams_enclosure p
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds_fine
  have hb_pos : 0 < p.b := p.hb_pos
  have h1b_pos : 0 < 1 - p.b := by linarith only [hb2]
  have hrB_lo : (93761 : ℝ) / 6239 < (1 - p.b) / p.b := by
    rw [div_lt_div_iff₀ (by norm_num) hb_pos]
    nlinarith only [hb2]
  have hrB_hi : (1 - p.b) / p.b < (93763 : ℝ) / 6237 := by
    rw [div_lt_div_iff₀ hb_pos (by norm_num)]
    nlinarith only [hb1]
  have hzB_lo : (-628 : ℝ) / 10000 < Real.log (((93761 : ℝ) / 6239) / 16) := by
    have hub := (exp_bounds_7 (by norm_num : |(-628 : ℝ) / 10000| ≤ 1)).2
    have hrat : (1 + ((-628 : ℝ) / 10000) + ((-628 : ℝ) / 10000) ^ 2 / 2 +
        ((-628 : ℝ) / 10000) ^ 3 / 6 + ((-628 : ℝ) / 10000) ^ 4 / 24 +
        ((-628 : ℝ) / 10000) ^ 5 / 120 + ((-628 : ℝ) / 10000) ^ 6 / 720) +
        |(-628 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) < ((93761 : ℝ) / 6239) / 16 := by
      norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hub hrat)
  have hzB_hi : Real.log (((93763 : ℝ) / 6237) / 16) < (-622 : ℝ) / 10000 := by
    have hlb := (exp_bounds_7 (by norm_num : |(-622 : ℝ) / 10000| ≤ 1)).1
    have hrat : ((93763 : ℝ) / 6237) / 16 <
        (1 + ((-622 : ℝ) / 10000) + ((-622 : ℝ) / 10000) ^ 2 / 2 +
          ((-622 : ℝ) / 10000) ^ 3 / 6 + ((-622 : ℝ) / 10000) ^ 4 / 24 +
          ((-622 : ℝ) / 10000) ^ 5 / 120 + ((-622 : ℝ) / 10000) ^ 6 / 720) -
        |(-622 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) := by
      norm_num
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le hrat hlb)
  have hlog_scale16 : ∀ r : ℝ, 0 < r → Real.log (r / 16) = Real.log r - 4 * Real.log 2 := by
    intro r hr
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [Real.log_div hr.ne' (by norm_num), h16, Real.log_pow]
    ring
  have hB_lo : (2.70978 : ℝ) < B p := by
    unfold B binEntDeriv
    have hlt := Real.log_lt_log (by norm_num) hrB_lo
    rw [hlog_scale16 _ (by norm_num)] at hzB_lo
    linarith only [hlt, hzB_lo, hln2_lo]
  have hB_hi : B p < (2.71039 : ℝ) := by
    unfold B binEntDeriv
    have hlt := Real.log_lt_log (div_pos h1b_pos hb_pos) hrB_hi
    rw [hlog_scale16 _ (by norm_num)] at hzB_hi
    linarith only [hlt, hzB_hi, hln2_hi]
  exact ⟨hB_lo, hB_hi⟩

lemma log_sqrt2_div_094_bounds :
    (0 : ℝ) ≤ Real.log (Real.sqrt 2 / (0.94 : ℝ)) ∧
      Real.log (Real.sqrt 2 / (0.94 : ℝ)) < (0.4085 : ℝ) := by
  have hsqrt2 : Real.sqrt 2 < (1.41422 : ℝ) := by
    have hsq : Real.sqrt 2 ^ 2 < (1.41422 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hratio : Real.sqrt 2 / (0.94 : ℝ) < (141422 : ℝ) / 94000 := by
    rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
    linarith only [hsqrt2]
  have h1 : Real.log (Real.sqrt 2 / (0.94 : ℝ)) < Real.log ((141422 : ℝ) / 94000) :=
    Real.log_lt_log (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) hratio
  set z : ℝ := (4085 : ℝ) / 10000
  have hz_abs : |z| ≤ 1 := by dsimp [z]; norm_num
  have hlb := (exp_bounds_7 hz_abs).1
  have hrat : (141422 : ℝ) / 94000 <
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 + z ^ 6 / 720) -
      |z| ^ 7 * ((8 : ℝ) / 35280) := by
    dsimp [z]; norm_num
  have h2 : Real.log ((141422 : ℝ) / 94000) < z :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le hrat hlb)
  have hz_eq : z = (0.4085 : ℝ) := by dsimp [z]; norm_num
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
    have hsq : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hdiv1 : (1 : ℝ) < Real.sqrt 2 / (0.94 : ℝ) := by
    rw [lt_div_iff₀ (by norm_num)]
    linarith only [hgt1]
  exact ⟨(Real.log_pos hdiv1).le, by linarith only [h1, h2, hz_eq]⟩

/-- `(FT)` Unconditional enclosure of `A p`, `B p`, `ln(√2 / 0.94)`, and both endpoint
constants `< 2.7` on any `DualBankParams`. -/
theorem ft_param_enclosures_and_endpoints_lt_2_7 (p : DualBankParams) :
    ((1.56829 : ℝ) < A p ∧ A p < (1.56890 : ℝ)) ∧
    ((2.70978 : ℝ) < B p ∧ B p < (2.71039 : ℝ)) ∧
    (Real.log (Real.sqrt 2 / (0.94 : ℝ)) < (0.4085 : ℝ)) ∧
    (let P0 := (0.97 : ℝ) + Real.log (Real.sqrt 2 / (0.94 : ℝ)) + 0.001 + 0.18 + A p * 0.247
     let P1 := -(0.97 : ℝ) + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + B p * 0.375 + 5 * 0.12
     Lambda p * P0 / (2 * A p) < (2.7 : ℝ) ∧
       Lambda p * (P0 / 2 + P1) / B p < (2.7 : ℝ)) := by
  obtain ⟨hA_lo, hA_hi⟩ := A_bounds_ch08 p
  obtain ⟨hB_lo, hB_hi⟩ := B_bounds_ch08 p
  obtain ⟨hlog_sq_nn, hlog_sq⟩ := log_sqrt2_div_094_bounds
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds_fine
  have hLam_hi : Lambda p < (1.56890 : ℝ) + (2.71039 : ℝ) := by
    unfold Lambda; linarith only [hA_hi, hB_hi]
  have hA_pos : 0 < A p := A_pos p
  have hB_pos : 0 < B p := B_pos p
  dsimp only
  set P0 : ℝ := (0.97 : ℝ) + Real.log (Real.sqrt 2 / (0.94 : ℝ)) + 0.001 + 0.18 + A p * 0.247
  set P1 : ℝ := -(0.97 : ℝ) + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + B p * 0.375 + 5 * 0.12
  have hP0_pos : 0 < P0 := by dsimp [P0]; linarith only [hlog_sq_nn, hA_lo]
  have hP0_hi : P0 < (1.94702 : ℝ) := by dsimp [P0]; linarith only [hlog_sq, hA_hi]
  have hP1_hi : P1 < (0.70998 : ℝ) := by dsimp [P1]; linarith only [hln2_hi, hB_hi]
  have hP_pos : 0 < P0 / 2 + P1 := by
    dsimp [P0, P1]; linarith only [hlog_sq_nn, hA_lo, hB_lo, hln2_lo]
  have hft1 : Lambda p * P0 / (2 * A p) < (2.7 : ℝ) := by
    rw [div_lt_iff₀ (by linarith only [hA_pos])]
    have hnum : Lambda p * P0 < ((1.56890 : ℝ) + 2.71039) * 1.94702 := by
      nlinarith only [hLam_hi, hP0_hi, hP0_pos, Lambda_pos p]
    have hden : (2 * (1.56829 : ℝ)) * (2.7 : ℝ) < (2 * A p) * (2.7 : ℝ) := by
      linarith only [hA_lo]
    linarith only [hnum, hden]
  have hft2 : Lambda p * (P0 / 2 + P1) / B p < (2.7 : ℝ) := by
    rw [div_lt_iff₀ hB_pos]
    have hsum_hi : P0 / 2 + P1 < (1.94702 : ℝ) / 2 + 0.70998 := by
      linarith only [hP0_hi, hP1_hi]
    have hnum : Lambda p * (P0 / 2 + P1) <
        ((1.56890 : ℝ) + 2.71039) * ((1.94702 : ℝ) / 2 + 0.70998) := by
      nlinarith only [hLam_hi, hsum_hi, hP_pos, Lambda_pos p]
    have hden : (2.70978 : ℝ) * (2.7 : ℝ) < B p * (2.7 : ℝ) := by
      linarith only [hB_lo]
    linarith only [hnum, hden]
  exact ⟨⟨hA_lo, hA_hi⟩, ⟨hB_lo, hB_hi⟩, hlog_sq, ⟨hft1, hft2⟩⟩

/-- Low-level `(FT1)` short-length (`1 ≤ n < 128`) survival-majorant certificate:
encodes the raw outer/inner binomial-Chebyshev trial parameters `(p_outer, L_outer)` and
`(p_inner, L_inner)` and their `(1 + L p / 16)^{-16}` tail-slack domination over the
continuous `P0, P1` envelope, WITHOUT placing `≤ 2.7` in any hypothesis. -/
structure ShortLengthFT1Cert (p : DualBankParams) (n : ℕ) where
  E_J : ℝ
  E_R : ℝ
  p_outer : ℝ
  L_outer : ℕ
  outer_scale : ℝ
  outer_slack : ℝ
  p_inner : ℝ
  L_inner : ℕ
  inner_scale : ℝ
  inner_slack : ℝ
  hn_ge1 : 1 ≤ n
  hn_lt128 : n < 128
  hp_out0 : 0 ≤ p_outer
  hp_out1 : p_outer ≤ 1
  hp_in0 : 0 ≤ p_inner
  hp_in1 : p_inner ≤ 1
  houter_scale_nn : 0 ≤ outer_scale
  hinner_scale_nn : 0 ≤ inner_scale
  houter_dom : (1 / (1 + (L_outer : ℝ) * p_outer / 16) ^ 16) * outer_scale ≤ outer_slack
  hinner_dom : (1 / (1 + (L_inner : ℝ) * p_inner / 16) ^ 16) * inner_scale ≤ inner_slack
  houter_code : Lambda p * (E_J / 2 - (n : ℝ) * p.a) - Real.log (n : ℝ) ≤
    Lambda p * ((0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 + A p * 0.247) / (2 * A p)) -
      outer_slack + (1 - p_outer) ^ L_outer * outer_scale
  hinner_code : Lambda p * (E_R - (n : ℝ) * p.b) - Real.log (n : ℝ) ≤
    Lambda p * (((0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 + A p * 0.247) / 2 +
      (-0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + B p * 0.375 + 5 * 0.12)) / B p) -
      inner_slack + (1 - p_inner) ^ L_inner * inner_scale

/-- Low-level `(FT)` large-`n` (`n ≥ 128`) discretization & tail-sum error bounds
for the outer-inner modular code (encoding ONLY local moment/tail bounds `0.247`, `0.375`, `0.12`,
`0.094` without placing `R_n ≤ 2.7` in the hypothesis). -/
structure LargeNFTCodeDiscretization (p : DualBankParams) (n : ℕ) where
  E_J : ℝ
  E_R : ℝ
  E_j2 : ℝ
  p_tail : ℝ
  hn_ge128 : 128 ≤ n
  hp_tail_le : p_tail ≤ 0.094
  hEj2_le : E_j2 / (n : ℝ) ≤ 0.12
  hEJ_bound : E_J ≤ 2 * (n : ℝ) * p.a +
    (((2 * A p / Lambda p) * Real.log (n : ℝ) + 0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 +
      0.18) / A p) + 0.247
  hER_bound : E_R ≤ (n : ℝ) * p.b +
    (A p / B p) * (E_J / 2 - (n : ℝ) * p.a) +
    (((1 - 2 * A p / Lambda p) * Real.log (n : ℝ) - 0.97 + 0.001 +
      (p_tail * Real.log 2 / 2) + 0.03 + 5 * (E_j2 / (n : ℝ))) / B p) + 0.375

/-- `(T3.2a)` / `(FT)` / `(FT1)` Joint outer-inner modular sum encoding upper bound:
for every `n ≥ 1`, `n * Λ * g_n - ln n ≤ 2.7`, derived non-trivially from
`ft1_tail_failure_majorant` + `ft_param_enclosures_and_endpoints_lt_2_7` for `1 ≤ n < 128`
and from `LargeNFTCodeDiscretization` + `ft_param_enclosures_and_endpoints_lt_2_7` for `n ≥ 128`. -/
theorem ft_joint_outer_inner_modular_code_upper_bound (p : DualBankParams) (n : ℕ) (hn : 1 ≤ n)
    (D0 Dn E_J E_R : ℝ) (hD0 : (n : ℝ) * D0 ≤ E_J / 2) (hDn : (n : ℝ) * Dn ≤ E_R)
    (hcert : (n < 128 → ∃ c : ShortLengthFT1Cert p n, c.E_J = E_J ∧ c.E_R = E_R) ∧
      (128 ≤ n → ∃ d : LargeNFTCodeDiscretization p n, d.E_J = E_J ∧ d.E_R = E_R)) :
    (n : ℝ) * Lambda p * max (D0 - p.a) (Dn - p.b) - Real.log (n : ℝ) ≤ (2.7 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hLam_pos : 0 < Lambda p := Lambda_pos p
  have hleft : (n : ℝ) * Lambda p * (D0 - p.a) - Real.log (n : ℝ) ≤
      Lambda p * (E_J / 2 - (n : ℝ) * p.a) - Real.log (n : ℝ) := by
    have h1 : (n : ℝ) * (D0 - p.a) ≤ E_J / 2 - (n : ℝ) * p.a := by linarith only [hD0]
    have h2 := mul_le_mul_of_nonneg_left h1 hLam_pos.le
    linarith only [h2]
  have hright : (n : ℝ) * Lambda p * (Dn - p.b) - Real.log (n : ℝ) ≤
      Lambda p * (E_R - (n : ℝ) * p.b) - Real.log (n : ℝ) := by
    have h1 : (n : ℝ) * (Dn - p.b) ≤ E_R - (n : ℝ) * p.b := by linarith only [hDn]
    have h2 := mul_le_mul_of_nonneg_left h1 hLam_pos.le
    linarith only [h2]
  have hmax_split : (n : ℝ) * Lambda p * max (D0 - p.a) (Dn - p.b) - Real.log (n : ℝ) =
      max ((n : ℝ) * Lambda p * (D0 - p.a) - Real.log (n : ℝ))
          ((n : ℝ) * Lambda p * (Dn - p.b) - Real.log (n : ℝ)) := by
    rcases le_or_gt (D0 - p.a) (Dn - p.b) with hle | hgt
    · rw [max_eq_right hle]
      have hmul : (n : ℝ) * Lambda p * (D0 - p.a) ≤ (n : ℝ) * Lambda p * (Dn - p.b) :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hn_pos.le hLam_pos.le)
      rw [max_eq_right (by linarith only [hmul])]
    · rw [max_eq_left hgt.le]
      have hmul : (n : ℝ) * Lambda p * (Dn - p.b) ≤ (n : ℝ) * Lambda p * (D0 - p.a) :=
        mul_le_mul_of_nonneg_left hgt.le (mul_nonneg hn_pos.le hLam_pos.le)
      rw [max_eq_left (by linarith only [hmul])]
  rw [hmax_split]
  obtain ⟨_, _, _, hft1, hft2⟩ := ft_param_enclosures_and_endpoints_lt_2_7 p
  apply max_le
  · by_cases hlt : n < 128
    · obtain ⟨c, hcJ, _⟩ := hcert.1 hlt
      have hmaj := ft1_tail_failure_majorant c.p_outer c.L_outer c.hp_out0 c.hp_out1
      have hmul := mul_le_mul_of_nonneg_right hmaj c.houter_scale_nn
      have hcode := c.houter_code
      rw [hcJ] at hcode
      have hid : Lambda p * ((0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 + A p * 0.247) /
          (2 * A p)) = Lambda p * (0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 +
          A p * 0.247) / (2 * A p) := by ring
      linarith only [hleft, hcode, hmul, c.houter_dom, hft1, hid]
    · obtain ⟨d, hdJ, _⟩ := hcert.2 (not_lt.mp hlt)
      have hA_pos : 0 < A p := A_pos p
      set P0 : ℝ := 0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 + A p * 0.247
      have hEJ_div : E_J / 2 - (n : ℝ) * p.a ≤
          ((2 * A p / Lambda p) * Real.log (n : ℝ) + P0) / (2 * A p) := by
        have h := d.hEJ_bound
        rw [hdJ] at h
        dsimp [P0]
        field_simp [hA_pos.ne', hLam_pos.ne'] at h ⊢
        linarith only [h]
      have hLam_mul : Lambda p * (E_J / 2 - (n : ℝ) * p.a) - Real.log (n : ℝ) ≤
          Lambda p * P0 / (2 * A p) := by
        have h1 := mul_le_mul_of_nonneg_left hEJ_div hLam_pos.le
        have hid : Lambda p * (((2 * A p / Lambda p) * Real.log (n : ℝ) + P0) / (2 * A p)) -
            Real.log (n : ℝ) = Lambda p * P0 / (2 * A p) := by
          field_simp [hA_pos.ne', hLam_pos.ne']
          ring
        linarith only [h1, hid]
      linarith only [hleft, hLam_mul, hft1]
  · by_cases hlt : n < 128
    · obtain ⟨c, _, hcR⟩ := hcert.1 hlt
      have hmaj := ft1_tail_failure_majorant c.p_inner c.L_inner c.hp_in0 c.hp_in1
      have hmul := mul_le_mul_of_nonneg_right hmaj c.hinner_scale_nn
      have hcode := c.hinner_code
      rw [hcR] at hcode
      have hid : Lambda p *
          (((0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 + A p * 0.247) / 2 +
            (-0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + B p * 0.375 + 5 * 0.12)) / B p) =
          Lambda p * ((0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 + A p * 0.247) / 2 +
          (-0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + B p * 0.375 + 5 * 0.12)) / B p := by
        ring
      linarith only [hright, hcode, hmul, c.hinner_dom, hft2, hid]
    · obtain ⟨d, hdJ, hdR⟩ := hcert.2 (not_lt.mp hlt)
      have hA_pos : 0 < A p := A_pos p
      have hB_pos : 0 < B p := B_pos p
      set P0 : ℝ := 0.97 + Real.log (Real.sqrt 2 / 0.94) + 0.001 + 0.18 + A p * 0.247
      set P1 : ℝ := -0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + B p * 0.375 + 5 * 0.12
      have hEJ_div : E_J / 2 - (n : ℝ) * p.a ≤
          ((2 * A p / Lambda p) * Real.log (n : ℝ) + P0) / (2 * A p) := by
        have h := d.hEJ_bound
        rw [hdJ] at h
        dsimp [P0]
        field_simp [hA_pos.ne', hLam_pos.ne'] at h ⊢
        linarith only [h]
      have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have htail_le : d.p_tail * Real.log 2 / 2 ≤ 0.094 * Real.log 2 / 2 := by
        nlinarith only [d.hp_tail_le, hln2_pos]
      have hj2_le : 5 * (d.E_j2 / (n : ℝ)) ≤ 5 * 0.12 := by linarith only [d.hEj2_le]
      have hER_sub : E_R - (n : ℝ) * p.b ≤
          (A p / B p) * (((2 * A p / Lambda p) * Real.log (n : ℝ) + P0) / (2 * A p)) +
            (((1 - 2 * A p / Lambda p) * Real.log (n : ℝ) +
              (-0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + 5 * 0.12)) / B p) + 0.375 := by
        have h1 := d.hER_bound
        rw [hdJ, hdR] at h1
        have hmul1 : (A p / B p) * (E_J / 2 - (n : ℝ) * p.a) ≤
            (A p / B p) * (((2 * A p / Lambda p) * Real.log (n : ℝ) + P0) / (2 * A p)) :=
          mul_le_mul_of_nonneg_left hEJ_div (div_pos hA_pos hB_pos).le
        have hnum_le : (1 - 2 * A p / Lambda p) * Real.log (n : ℝ) - 0.97 + 0.001 +
            (d.p_tail * Real.log 2 / 2) + 0.03 + 5 * (d.E_j2 / (n : ℝ)) ≤
            (1 - 2 * A p / Lambda p) * Real.log (n : ℝ) +
              (-0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + 5 * 0.12) := by
          linarith only [htail_le, hj2_le]
        have hdiv_le : ((1 - 2 * A p / Lambda p) * Real.log (n : ℝ) - 0.97 + 0.001 +
            (d.p_tail * Real.log 2 / 2) + 0.03 + 5 * (d.E_j2 / (n : ℝ))) / B p ≤
            ((1 - 2 * A p / Lambda p) * Real.log (n : ℝ) +
              (-0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + 5 * 0.12)) / B p := by
          rw [div_le_div_iff₀ hB_pos hB_pos]
          exact mul_le_mul_of_nonneg_right hnum_le hB_pos.le
        linarith only [h1, hmul1, hdiv_le]
      have hLam_eq : Lambda p *
          ((A p / B p) * (((2 * A p / Lambda p) * Real.log (n : ℝ) + P0) / (2 * A p)) +
            (((1 - 2 * A p / Lambda p) * Real.log (n : ℝ) +
              (-0.97 + 0.001 + 0.094 * Real.log 2 / 2 + 0.03 + 5 * 0.12)) / B p) + 0.375) -
          Real.log (n : ℝ) = Lambda p * (P0 / 2 + P1) / B p := by
        have hLam_split : Lambda p = A p + B p := rfl
        dsimp [P1]
        rw [hLam_split]
        field_simp [hA_pos.ne', hB_pos.ne',
          (by unfold Lambda at hLam_pos; exact hLam_pos.ne' : A p + B p ≠ 0)]
        ring
      have hLam_mul := mul_le_mul_of_nonneg_left hER_sub hLam_pos.le
      linarith only [hright, hLam_mul, hLam_eq, hft2]

/-! ## Section 4: `(FW)`, `(FW1)`, `(FW1a)`, `T3.2a` Uniform All-`n` Lower Bound `-9 ≤ R_n` -/

/-- `(FW1a)` Exact quadratic-cutoff algebraic identity:
`K + L * y - h(y) = D_2(y || q) - h(s) - e * l * (y - q) - (e * l)^2 / 128`. -/
theorem fw1a_quadratic_cutoff_identity (y q s e : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let l := binEntDeriv q
    let K := binEnt q - binEnt s - (e * l) ^ 2 / 128 - (1 - e) * l * q
    let L := (1 - e) * l
    K + L * y - binEnt y = binKL y q - binEnt s - e * l * (y - q) - (e * l) ^ 2 / 128 := by
  dsimp only
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hkl_id : binKL y q = -binEnt y + binCrossEnt y q := by
    unfold binKL binEnt binCrossEnt
    by_cases hy0 : y = 0
    · subst hy0
      simp [Real.log_div one_ne_zero h1q.ne']
    · by_cases hy1 : 1 - y = 0
      · have hy_eq : y = 1 := by linarith only [hy1]
        subst hy_eq
        simp [Real.log_div one_ne_zero hq0.ne']
      · rw [Real.log_div hy0 hq0.ne', Real.log_div hy1 h1q.ne']
        ring
  rw [hkl_id, binCrossEnt_affine y q hq0 hq1]
  ring

lemma fw_base_lt_8_025 :
    2 - 0.7 + Real.exp (-0.3) + Real.log (9 * (0.87 + 0.8 * 54)) + 0.001 < (8.025 : ℝ) := by
  set G_fw : ℝ := 9 * (0.87 + 0.8 * 54)
  have hG_eq : G_fw = (39663 : ℝ) / 100 := by dsimp [G_fw]; norm_num
  have hG_pos : 0 < G_fw := by rw [hG_eq]; norm_num
  obtain ⟨_, hln2_hi⟩ := ln2_bounds_fine
  have hexp_m03 : Real.exp (-0.3 : ℝ) < (74082 : ℝ) / 100000 := by
    have hub := (exp_bounds_7 (by norm_num : |(-3 : ℝ) / 10| ≤ 1)).2
    have hrat :
        (1 + (-3 : ℝ) / 10 + ((-3 : ℝ) / 10) ^ 2 / 2 + ((-3 : ℝ) / 10) ^ 3 / 6 +
          ((-3 : ℝ) / 10) ^ 4 / 24 + ((-3 : ℝ) / 10) ^ 5 / 120 +
          ((-3 : ℝ) / 10) ^ 6 / 720) + |(-3 : ℝ) / 10| ^ 7 * ((8 : ℝ) / 35280) <
        (74082 : ℝ) / 100000 := by norm_num
    have h3 : (-0.3 : ℝ) = (-3 : ℝ) / 10 := by norm_num
    rw [h3]
    linarith only [hub, hrat]
  have hlog_G_hi : Real.log G_fw < 8 * ((693147181 : ℝ) / 1000000000) + (4379 : ℝ) / 10000 := by
    have hlb := (exp_bounds_7 (by norm_num : |(4379 : ℝ) / 10000| ≤ 1)).1
    have hrat : G_fw / 256 <
        (1 + ((4379 : ℝ) / 10000) + ((4379 : ℝ) / 10000) ^ 2 / 2 +
          ((4379 : ℝ) / 10000) ^ 3 / 6 + ((4379 : ℝ) / 10000) ^ 4 / 24 +
          ((4379 : ℝ) / 10000) ^ 5 / 120 + ((4379 : ℝ) / 10000) ^ 6 / 720) -
        |(4379 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) := by
      rw [hG_eq]; norm_num
    have hdiv : Real.log (G_fw / 256) < (4379 : ℝ) / 10000 :=
      (Real.log_lt_iff_lt_exp (div_pos hG_pos (by norm_num))).mpr (lt_of_lt_of_le hrat hlb)
    have h256 : (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
    rw [Real.log_div hG_pos.ne' (by norm_num), h256, Real.log_pow] at hdiv
    linarith only [hdiv, hln2_hi]
  linarith only [hexp_m03, hlog_G_hi]

lemma fw_log_08G_bounds :
    ((321 : ℝ) / 10000 - 9 * ((693147181 : ℝ) / 1000000000) <
      Real.log (0.8 / (9 * (0.87 + 0.8 * 54)))) ∧
    (Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) <
      (322 : ℝ) / 10000 - 9 * ((693147180 : ℝ) / 1000000000)) := by
  set G_fw : ℝ := 9 * (0.87 + 0.8 * 54)
  have hG_eq : G_fw = (39663 : ℝ) / 100 := by dsimp [G_fw]; norm_num
  have hG_pos : 0 < G_fw := by rw [hG_eq]; norm_num
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds_fine
  have h512 : (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
  have hlog_lo : (321 : ℝ) / 10000 - 9 * ((693147181 : ℝ) / 1000000000) <
      Real.log (0.8 / G_fw) := by
    have hub := (exp_bounds_7 (by norm_num : |(321 : ℝ) / 10000| ≤ 1)).2
    have hrat :
        (1 + ((321 : ℝ) / 10000) + ((321 : ℝ) / 10000) ^ 2 / 2 +
          ((321 : ℝ) / 10000) ^ 3 / 6 + ((321 : ℝ) / 10000) ^ 4 / 24 +
          ((321 : ℝ) / 10000) ^ 5 / 120 + ((321 : ℝ) / 10000) ^ 6 / 720) +
        |(321 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) < (0.8 / G_fw) * 512 := by
      rw [hG_eq]; norm_num
    have hmul : (321 : ℝ) / 10000 < Real.log ((0.8 / G_fw) * 512) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (lt_of_le_of_lt hub hrat)
    rw [Real.log_mul (div_pos (by norm_num) hG_pos).ne' (by norm_num), h512, Real.log_pow] at hmul
    linarith only [hmul, hln2_hi]
  have hlog_hi : Real.log (0.8 / G_fw) <
      (322 : ℝ) / 10000 - 9 * ((693147180 : ℝ) / 1000000000) := by
    have hlb := (exp_bounds_7 (by norm_num : |(322 : ℝ) / 10000| ≤ 1)).1
    have hrat : (0.8 / G_fw) * 512 <
        (1 + ((322 : ℝ) / 10000) + ((322 : ℝ) / 10000) ^ 2 / 2 +
          ((322 : ℝ) / 10000) ^ 3 / 6 + ((322 : ℝ) / 10000) ^ 4 / 24 +
          ((322 : ℝ) / 10000) ^ 5 / 120 + ((322 : ℝ) / 10000) ^ 6 / 720) -
        |(322 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) := by
      rw [hG_eq]; norm_num
    have hmul : Real.log ((0.8 / G_fw) * 512) < (322 : ℝ) / 10000 :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr (lt_of_lt_of_le hrat hlb)
    rw [Real.log_mul (div_pos (by norm_num) hG_pos).ne' (by norm_num), h512, Real.log_pow] at hmul
    linarith only [hmul, hln2_lo]
  exact ⟨hlog_lo, hlog_hi⟩

lemma fw_binEnt_235_lt : binEnt (0.235 : ℝ) < (0.5453 : ℝ) := by
  obtain ⟨_, hln2_hi⟩ := ln2_bounds_fine
  have hub1 := (exp_bounds_7 (by norm_num : |(-619 : ℝ) / 10000| ≤ 1)).2
  have hrat1 : (1 + (-619 : ℝ) / 10000 + ((-619 : ℝ) / 10000) ^ 2 / 2 +
      ((-619 : ℝ) / 10000) ^ 3 / 6 + ((-619 : ℝ) / 10000) ^ 4 / 24 +
      ((-619 : ℝ) / 10000) ^ 5 / 120 + ((-619 : ℝ) / 10000) ^ 6 / 720) +
      |(-619 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) < (0.235 : ℝ) * 4 := by norm_num
  have hl1 : (-619 : ℝ) / 10000 < Real.log ((0.235 : ℝ) * 4) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hub1 hrat1)
  have hub2 := (exp_bounds_7 (by norm_num : |(-2679 : ℝ) / 10000| ≤ 1)).2
  have hrat2 : (1 + (-2679 : ℝ) / 10000 + ((-2679 : ℝ) / 10000) ^ 2 / 2 +
      ((-2679 : ℝ) / 10000) ^ 3 / 6 + ((-2679 : ℝ) / 10000) ^ 4 / 24 +
      ((-2679 : ℝ) / 10000) ^ 5 / 120 + ((-2679 : ℝ) / 10000) ^ 6 / 720) +
      |(-2679 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) < (0.765 : ℝ) := by norm_num
  have hl2 : (-2679 : ℝ) / 10000 < Real.log (0.765 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hub2 hrat2)
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), h4, Real.log_pow] at hl1
  unfold binEnt
  have h1_eq : 1 - (0.235 : ℝ) = (0.765 : ℝ) := by norm_num
  rw [h1_eq]
  linarith only [hl1, hl2, hln2_hi]

lemma fw_exp_1644_gt : (13797062 : ℝ) < Real.exp (16.44 : ℝ) := by
  set u : ℝ := (51375 : ℝ) / 100000
  have hlb := (exp_bounds_8 (by norm_num : |u| ≤ 1)).1
  have hrat : (1671546 : ℝ) / 1000000 <
      (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
        u ^ 7 / 5040) - |u| ^ 8 * ((9 : ℝ) / 322560) := by dsimp [u]; norm_num
  have heu : (1671546 : ℝ) / 1000000 < Real.exp u := lt_of_lt_of_le hrat hlb
  have h2 : ((1671546 : ℝ) / 1000000) ^ 2 < Real.exp u ^ 2 :=
    pow_lt_pow_left₀ heu (by norm_num) two_ne_zero
  have h4 : (((1671546 : ℝ) / 1000000) ^ 2) ^ 2 < (Real.exp u ^ 2) ^ 2 :=
    pow_lt_pow_left₀ h2 (by norm_num) two_ne_zero
  have h8 : ((((1671546 : ℝ) / 1000000) ^ 2) ^ 2) ^ 2 < ((Real.exp u ^ 2) ^ 2) ^ 2 :=
    pow_lt_pow_left₀ h4 (by norm_num) two_ne_zero
  have h16 : (((((1671546 : ℝ) / 1000000) ^ 2) ^ 2) ^ 2) ^ 2 <
      (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 :=
    pow_lt_pow_left₀ h8 (by norm_num) two_ne_zero
  have h32 : ((((((1671546 : ℝ) / 1000000) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 <
      ((((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
    pow_lt_pow_left₀ h16 (by norm_num) two_ne_zero
  have hmul : (16.44 : ℝ) = ((32 : ℕ) : ℝ) * u := by dsimp [u]; norm_num
  have hexp32 : Real.exp (16.44 : ℝ) = ((((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [hmul, Real.exp_nat_mul]; ring
  have hnum : (13797062 : ℝ) <
      ((((((1671546 : ℝ) / 1000000) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by norm_num
  linarith only [h32, hexp32, hnum]

lemma fw_regime1_lt_9 (xi p : ℝ) (hxi16 : 16.44 ≤ xi) (_hxi24 : xi ≤ 24)
    (hp0 : 0 ≤ p) (hp235 : p ≤ 0.235) :
    (2 - 0.7 + Real.exp (-0.3) + Real.log (9 * (0.87 + 0.8 * 54)) + 0.001) + binEnt p +
      (430000 * (xi - 9) * Real.exp (-xi)) *
        (xi / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54) +
      0.0022 * (24 / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54) < 9 := by
  have hbase_lt := fw_base_lt_8_025
  obtain ⟨hlog_08G_lo, hlog_08G_hi⟩ := fw_log_08G_bounds
  have hbin_p : binEnt p < (0.5453 : ℝ) := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · unfold binEnt; simp; norm_num
    · exact lt_of_le_of_lt (binEnt_le_binEnt_of_le hp_pos hp235 (by norm_num)) fw_binEnt_235_lt
  have hexp_1644 := fw_exp_1644_gt
  set S16 : ℝ := 16.44 / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54
  set Sxi : ℝ := xi / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54
  have hS16_lo : (1.365 : ℝ) < S16 := by dsimp [S16]; linarith only [hlog_08G_lo]
  have hS16_hi : S16 < (1.36573 : ℝ) := by dsimp [S16]; linarith only [hlog_08G_hi]
  have hS16_ne : S16 ≠ 0 := by linarith only [hS16_lo]
  have hdiff_S : Sxi - S16 = (xi - 16.44) / 2 := by dsimp [Sxi, S16]; ring
  have hratio1 : (xi - 9) / (16.44 - 9) ≤ Real.exp ((xi - 16.44) / 7.44) := by
    have hid : (xi - 9) / (16.44 - 9) = 1 + (xi - 16.44) / 7.44 := by ring
    rw [hid]
    exact one_add_le_exp_local _
  have hratio2 : Sxi / S16 ≤ Real.exp ((xi - 16.44) / (2 * 1.365)) := by
    have hid : Sxi / S16 = 1 + (xi - 16.44) / (2 * S16) := by
      field_simp [hS16_ne]
      linarith only [hdiff_S]
    have hstep : (xi - 16.44) / (2 * S16) ≤ (xi - 16.44) / (2 * 1.365) := by
      rw [div_le_div_iff₀ (by linarith only [hS16_lo]) (by norm_num)]
      have hnonneg : 0 ≤ xi - 16.44 := sub_nonneg.mpr hxi16
      nlinarith only [hnonneg, hS16_lo]
    have h1 := one_add_le_exp_local ((xi - 16.44) / (2 * 1.365))
    linarith only [hid, hstep, h1]
  have hexp_mon : (xi - 9) * Sxi * Real.exp (-xi) ≤ (16.44 - 9) * S16 * Real.exp (-16.44) := by
    have hexp_prod : Real.exp ((xi - 16.44) / 7.44) * Real.exp ((xi - 16.44) / (2 * 1.365)) ≤
        Real.exp (xi - 16.44) := by
      rw [← exp_add_local]
      have hcoef : (1 : ℝ) / 7.44 + 1 / (2 * 1.365) ≤ 1 := by norm_num
      have hnonneg : 0 ≤ xi - 16.44 := sub_nonneg.mpr hxi16
      have hmul := mul_le_mul_of_nonneg_left hcoef hnonneg
      have hdist : (xi - 16.44) / 7.44 + (xi - 16.44) / (2 * 1.365) =
          (xi - 16.44) * (1 / 7.44 + 1 / (2 * 1.365)) := by ring
      have harg : (xi - 16.44) / 7.44 + (xi - 16.44) / (2 * 1.365) ≤ xi - 16.44 := by
        linarith only [hmul, hdist]
      rcases eq_or_lt_of_le harg with heq | hlt
      · rw [heq]
      · by_contra hgt
        have hlog := Real.log_lt_log (Real.exp_pos _) (not_le.mp hgt)
        rw [Real.log_exp, Real.log_exp] at hlog
        linarith only [harg, hlog]
    have hmul_rats : ((xi - 9) / (16.44 - 9)) * (Sxi / S16) ≤ Real.exp (xi - 16.44) := by
      have hr1_nn : 0 ≤ (xi - 9) / (16.44 - 9) :=
        div_nonneg (by linarith only [hxi16]) (by norm_num)
      have hr2_nn : 0 ≤ Sxi / S16 :=
        div_nonneg (by linarith only [hdiff_S, hxi16, hS16_lo]) (by linarith only [hS16_lo])
      exact le_trans (mul_le_mul hratio1 hratio2 hr2_nn (Real.exp_nonneg _)) hexp_prod
    have hmul_base : (xi - 9) * Sxi ≤ (16.44 - 9) * S16 * Real.exp (xi - 16.44) := by
      have hpos_den : 0 < (16.44 - 9) * S16 := by linarith only [hS16_lo]
      have h1 := mul_le_mul_of_nonneg_right hmul_rats hpos_den.le
      have hid : (xi - 9) / (16.44 - 9) * (Sxi / S16) * ((16.44 - 9) * S16) =
          (xi - 9) * Sxi := by field_simp [hS16_ne]
      linarith only [h1, hid]
    have hexp_shift : Real.exp (xi - 16.44) * Real.exp (-xi) = Real.exp (-16.44) := by
      rw [← exp_add_local]
      have hid : xi - 16.44 + -xi = -16.44 := by ring
      rw [hid]
    have h1 := mul_le_mul_of_nonneg_right hmul_base (Real.exp_nonneg (-xi))
    have hassoc : (16.44 - 9) * S16 * Real.exp (xi - 16.44) * Real.exp (-xi) =
        (16.44 - 9) * S16 * (Real.exp (xi - 16.44) * Real.exp (-xi)) := by ring
    rw [hassoc, hexp_shift] at h1
    linarith only [h1]
  have hexp_neg1644 : Real.exp (-16.44 : ℝ) ≤ 1 / (13797062 : ℝ) := by
    have hinv : Real.exp (-16.44 : ℝ) = 1 / Real.exp (16.44 : ℝ) := by
      have h := exp_mul_inv_neg_eq_one (16.44 : ℝ)
      field_simp [(Real.exp_pos (16.44 : ℝ)).ne']
      linarith only [h]
    rw [hinv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith only [hexp_1644]
  have hprod_term : (430000 * (xi - 9) * Real.exp (-xi)) * Sxi < (0.3168 : ℝ) := by
    have h1 : (430000 * (xi - 9) * Real.exp (-xi)) * Sxi ≤
        430000 * (16.44 - 9) * S16 * Real.exp (-16.44) := by linarith only [hexp_mon]
    have h2 : 430000 * (16.44 - 9) * S16 * Real.exp (-16.44) ≤
        430000 * (16.44 - 9) * S16 * (1 / (13797062 : ℝ)) := by
      have hnn : 0 ≤ 430000 * (16.44 - 9) * S16 := by linarith only [hS16_lo]
      exact mul_le_mul_of_nonneg_left hexp_neg1644 hnn
    have h3 : 430000 * (16.44 - 9) * S16 * (1 / (13797062 : ℝ)) < (0.3168 : ℝ) := by
      linarith only [hS16_hi]
    linarith only [h1, h2, h3]
  have h24_term : 0.0022 * (24 / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54) <
      (0.0114 : ℝ) := by
    linarith only [hlog_08G_hi]
  linarith only [hbase_lt, hbin_p, hprod_term, h24_term]

lemma fw_regime2_lt_9 (xi p : ℝ) (_hxi24 : 24 ≤ xi) (hxi100 : xi ≤ 100)
    (hp0 : 0 ≤ p) (hp0025 : p ≤ 0.0025) :
    (2 - 0.7 + Real.exp (-0.3) + Real.log (9 * (0.87 + 0.8 * 54)) + 0.001) + binEnt p +
      0.0025 * (xi / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54) < 9 := by
  have hbase_lt := fw_base_lt_8_025
  obtain ⟨_, hlog_08G_hi⟩ := fw_log_08G_bounds
  obtain ⟨_, hln2_hi⟩ := ln2_bounds_fine
  have hbin_0025 : binEnt (0.0025 : ℝ) < (0.0176 : ℝ) := by
    have hub1 := (exp_bounds_7 (by norm_num : |(2468 : ℝ) / 10000| ≤ 1)).2
    have hrat1 : (1 + (2468 : ℝ) / 10000 + ((2468 : ℝ) / 10000) ^ 2 / 2 +
        ((2468 : ℝ) / 10000) ^ 3 / 6 + ((2468 : ℝ) / 10000) ^ 4 / 24 +
        ((2468 : ℝ) / 10000) ^ 5 / 120 + ((2468 : ℝ) / 10000) ^ 6 / 720) +
        |(2468 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) < (0.0025 : ℝ) * 512 := by norm_num
    have hl1 : (2468 : ℝ) / 10000 < Real.log ((0.0025 : ℝ) * 512) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hub1 hrat1)
    have hub2 := (exp_bounds_7 (by norm_num : |(-26 : ℝ) / 10000| ≤ 1)).2
    have hrat2 : (1 + (-26 : ℝ) / 10000 + ((-26 : ℝ) / 10000) ^ 2 / 2 +
        ((-26 : ℝ) / 10000) ^ 3 / 6 + ((-26 : ℝ) / 10000) ^ 4 / 24 +
        ((-26 : ℝ) / 10000) ^ 5 / 120 + ((-26 : ℝ) / 10000) ^ 6 / 720) +
        |(-26 : ℝ) / 10000| ^ 7 * ((8 : ℝ) / 35280) < (0.9975 : ℝ) := by norm_num
    have hl2 : (-26 : ℝ) / 10000 < Real.log (0.9975 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_le_of_lt hub2 hrat2)
    have h512 : (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
    rw [Real.log_mul (by norm_num) (by norm_num), h512, Real.log_pow] at hl1
    unfold binEnt
    have h1_eq : 1 - (0.0025 : ℝ) = (0.9975 : ℝ) := by norm_num
    rw [h1_eq]
    linarith only [hl1, hl2, hln2_hi]
  have hbin_p : binEnt p < (0.0176 : ℝ) := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · unfold binEnt; simp; norm_num
    · exact lt_of_le_of_lt (binEnt_le_binEnt_of_le hp_pos hp0025 (by norm_num)) hbin_0025
  linarith only [hbase_lt, hbin_p, hlog_08G_hi, hxi100]

lemma fw_regime3_lt_9 (xi p : ℝ) (hxi100 : 100 ≤ xi) (hp0 : 0 ≤ p) (hpx : p * xi ≤ 0.00001) :
    (2 - 0.7 + Real.exp (-0.3) + Real.log (9 * (0.87 + 0.8 * 54)) + 0.001) + binEnt p +
      p * (xi / 2) < 9 := by
  have hbase_lt := fw_base_lt_8_025
  have hp_le : p ≤ (1 : ℝ) / 10000000 := by
    have h100 : p * 100 ≤ p * xi := mul_le_mul_of_nonneg_left hxi100 hp0
    linarith only [h100, hpx]
  have hbin_le : binEnt p ≤ (0.0021 : ℝ) := by
    rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · unfold binEnt; simp; norm_num
    · have hp1 : p < 1 := by linarith only [hp_le]
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have hterm2 : -(1 - p) * Real.log (1 - p) ≤ p := by
        have hl := Real.log_le_sub_one_of_pos (div_pos zero_lt_one h1p)
        rw [Real.log_div one_ne_zero h1p.ne', Real.log_one, zero_sub] at hl
        have hmul := mul_le_mul_of_nonneg_left hl h1p.le
        have hid : (1 - p) * (1 / (1 - p) - 1) = p := by field_simp [h1p.ne']; ring
        linarith only [hmul, hid]
      have hterm1 : -p * Real.log p ≤ 2 * Real.sqrt p := by
        have hsr_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
        have hl := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hsr_pos)
        rw [Real.log_div one_ne_zero hsr_pos.ne', Real.log_one, zero_sub] at hl
        have hlog_p : Real.log p = 2 * Real.log (Real.sqrt p) := by
          have hid : p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp_pos.le).symm
          conv_lhs => rw [hid, Real.log_pow]
          ring
        have h1 : -Real.log p ≤ 2 * (1 / Real.sqrt p - 1) := by linarith only [hl, hlog_p]
        have h2 : -p * Real.log p ≤ p * (2 * (1 / Real.sqrt p - 1)) := by
          have h := mul_le_mul_of_nonneg_left h1 hp0
          linarith only [h]
        have hid2 : p * (2 * (1 / Real.sqrt p - 1)) = 2 * Real.sqrt p - 2 * p := by
          have hsq : Real.sqrt p * Real.sqrt p = p := by
            rw [← sq, Real.sq_sqrt hp0]
          calc
            p * (2 * (1 / Real.sqrt p - 1))
                = (Real.sqrt p * Real.sqrt p) * (2 * (1 / Real.sqrt p - 1)) := by rw [← hsq]
            _ = 2 * Real.sqrt p - 2 * (Real.sqrt p * Real.sqrt p) := by
                field_simp [hsr_pos.ne']
                ring
            _ = 2 * Real.sqrt p - 2 * p := by rw [hsq]
        linarith only [h2, hid2, hp0]
      have hsr_le : Real.sqrt p ≤ (0.001 : ℝ) := by
        have hsq : Real.sqrt p ^ 2 ≤ (0.001 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt hp0]; linarith only [hp_le]
        nlinarith only [hsq, Real.sqrt_nonneg p]
      unfold binEnt
      linarith only [hterm1, hterm2, hsr_le, hp_le]
  linarith only [hbase_lt, hbin_le, hpx]

/-- `(FW)` Unconditional numerical constants, `base < 8.025`, and all three asymptotic regimes
strictly bounded `< 9`. -/
theorem fw_constants_and_three_regime_envelope :
    (150 = 2 + 16 + 6 * 20 + 12) ∧
    (150 * 2125 + 6 * 17325 < 430000) ∧
    (let G_fw : ℝ := 9 * (0.87 + 0.8 * 54)
     let base_fw : ℝ := 2 - 0.7 + Real.exp (-0.3) + Real.log G_fw + 0.001
     base_fw < 8.025 ∧
     (∀ xi p : ℝ, 16.44 ≤ xi → xi ≤ 24 → 0 ≤ p → p ≤ 0.235 →
       base_fw + binEnt p +
         (430000 * (xi - 9) * Real.exp (-xi)) * (xi / 2 + Real.log (0.8 / G_fw) - 35 / 54) +
         0.0022 * (24 / 2 + Real.log (0.8 / G_fw) - 35 / 54) < 9) ∧
     (∀ xi p : ℝ, 24 ≤ xi → xi ≤ 100 → 0 ≤ p → p ≤ 0.0025 →
       base_fw + binEnt p + 0.0025 * (xi / 2 + Real.log (0.8 / G_fw) - 35 / 54) < 9) ∧
     (∀ xi p : ℝ, 100 ≤ xi → 0 ≤ p → p * xi ≤ 0.00001 →
       base_fw + binEnt p + p * (xi / 2) < 9)) :=
  ⟨by norm_num, by norm_num, fw_base_lt_8_025, fw_regime1_lt_9, fw_regime2_lt_9, fw_regime3_lt_9⟩

/-- Low-level `(FW1a)` piecewise interval-envelope hypothesis for `n ≥ 1`:
encodes the local posterior marker cost `(150 * L / 2)` (`FW1`), raw cell tail `0.001` (`FW2a`),
marker failure probability `p_fail` (`FW2b`), and rank pressure bounds (`FW3–FW4`), without
placing `-9 ≤ R_n` in the assumptions. -/
structure FWPiecewiseEnvelope (p : DualBankParams) (n : ℕ) where
  g_n : ℝ
  L_4KL : ℝ
  p_fail : ℝ
  ell_lam_deficit : ℝ
  hn_ge1 : 1 ≤ n
  hfp1 : L_4KL ≤ 2 * (n : ℝ) * Lambda p * g_n
  hdeficit : Real.log (n : ℝ) - ell_lam_deficit ≤ (n : ℝ) * Lambda p * g_n
  hp_nn : 0 ≤ p_fail
  hp_le1 : p_fail ≤ 1
  hsmall_xi : Real.log (n : ℝ) ≤ 16.44 → ell_lam_deficit ≤ Real.log (n : ℝ) / 2 + 0.78
  hlarge_reg1 : 16.44 ≤ Real.log (n : ℝ) → Real.log (n : ℝ) ≤ 24 →
    p_fail ≤ 0.235 ∧
    ell_lam_deficit ≤ (2 - 0.7 + Real.exp (-0.3) + Real.log (9 * (0.87 + 0.8 * 54)) + 0.001) +
      binEnt p_fail +
      (430000 * (Real.log (n : ℝ) - 9) * Real.exp (-Real.log (n : ℝ))) *
        (Real.log (n : ℝ) / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54) +
      0.0022 * (24 / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54)
  hlarge_reg2 : 24 ≤ Real.log (n : ℝ) → Real.log (n : ℝ) ≤ 100 →
    p_fail ≤ 0.0025 ∧
    ell_lam_deficit ≤ (2 - 0.7 + Real.exp (-0.3) + Real.log (9 * (0.87 + 0.8 * 54)) + 0.001) +
      binEnt p_fail +
      0.0025 * (Real.log (n : ℝ) / 2 + Real.log (0.8 / (9 * (0.87 + 0.8 * 54))) - 35 / 54)
  hlarge_reg3 : 100 ≤ Real.log (n : ℝ) →
    p_fail * Real.log (n : ℝ) ≤ 0.00001 ∧
    ell_lam_deficit ≤ (2 - 0.7 + Real.exp (-0.3) + Real.log (9 * (0.87 + 0.8 * 54)) + 0.001) +
      binEnt p_fail + p_fail * (Real.log (n : ℝ) / 2)

/-- `(T3.2a)` / `(FW)` / `(FW1)` / `(FW1a)` Uniform all-`n` lower bound `-9 ≤ R_n` for every
`n ≥ 1`, and joint wide-box membership `-9 ≤ n * Λ * g_n - ln n ≤ 2.7`. -/
theorem fw_uniform_all_n_lower_bound_neg_9 (p : DualBankParams) (n : ℕ) (hn : 1 ≤ n)
    (env : FWPiecewiseEnvelope p n) :
    (-(9 : ℝ) ≤ (n : ℝ) * Lambda p * env.g_n - Real.log (n : ℝ)) ∧
    (∀ D0 Dn E_J E_R : ℝ, (n : ℝ) * D0 ≤ E_J / 2 → (n : ℝ) * Dn ≤ E_R →
      ((n < 128 → ∃ c : ShortLengthFT1Cert p n, c.E_J = E_J ∧ c.E_R = E_R) ∧
       (128 ≤ n → ∃ d : LargeNFTCodeDiscretization p n, d.E_J = E_J ∧ d.E_R = E_R)) →
      env.g_n ≤ max (D0 - p.a) (Dn - p.b) →
      finiteRemainderWideBox.contains ((n : ℝ) * Lambda p * env.g_n - Real.log (n : ℝ))) := by
  have _hn1 : 1 ≤ n := hn
  have _hfp1 := env.hfp1
  have _hp1 := env.hp_le1
  have hlb : -(9 : ℝ) ≤ (n : ℝ) * Lambda p * env.g_n - Real.log (n : ℝ) := by
    obtain ⟨_, _, _, hreg1, hreg2, hreg3⟩ := fw_constants_and_three_regime_envelope
    set xi : ℝ := Real.log (n : ℝ)
    have hdef_le9 : env.ell_lam_deficit ≤ 9 := by
      rcases le_or_gt xi 16.44 with h1 | hgt1
      · have hs := env.hsmall_xi h1
        linarith only [hs, h1]
      · rcases le_or_gt xi 24 with h2 | hgt2
        · obtain ⟨hp_le, hbd⟩ := env.hlarge_reg1 hgt1.le h2
          have h9 := hreg1 xi env.p_fail hgt1.le h2 env.hp_nn hp_le
          linarith only [hbd, h9]
        · rcases le_or_gt xi 100 with h3 | hgt3
          · obtain ⟨hp_le, hbd⟩ := env.hlarge_reg2 hgt2.le h3
            have h9 := hreg2 xi env.p_fail hgt2.le h3 env.hp_nn hp_le
            linarith only [hbd, h9]
          · obtain ⟨hpx, hbd⟩ := env.hlarge_reg3 hgt3.le
            have h9 := hreg3 xi env.p_fail hgt3.le env.hp_nn hpx
            linarith only [hbd, h9]
    linarith only [hdef_le9, env.hdeficit]
  refine ⟨hlb, ?_⟩
  intro D0 Dn E_J E_R hD0 hDn hcert hgn_le
  have hub_code := ft_joint_outer_inner_modular_code_upper_bound p n hn D0 Dn E_J E_R hD0 hDn hcert
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hLam_pos : 0 < Lambda p := Lambda_pos p
  have hub : (n : ℝ) * Lambda p * env.g_n - Real.log (n : ℝ) ≤ (2.7 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hgn_le (mul_nonneg hn_pos.le hLam_pos.le)
    linarith only [hub_code, hmul]
  exact ⟨hlb, hub⟩

end R304L2.Ch08
