/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Ch07_P1_PositiveAndMetric

/-! Section 4 of Chapter 7: Symbolic potential positivity and Gibbs converse. -/

@[expose] public section

namespace UMT2

open scoped BigOperators

/- ## Section 4: Symbolic `Φ ≥ 0`, Ceiling-Slack Retention, and `(21.8)–(21.9)` Converse -/

section Step5GibbsConverse

/-- Symbolic Case B potential `Φ(b_U, a_0, a_out, g_tilde)` of §21.5. -/
noncomputable def phiExpr (p q S_star c_K c_M b_U a0 a_out tg r1_val : ℝ) : ℝ :=
  let g_lb := min (q * (1 - a0 * b_U))
    (min (q * (1 - a_out))
      (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg))))
  let h_u0 := min ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val))
  S_star * g_lb - b_U * h_u0 - (1 - b_U - a_out) * (c_K + c_M + 1)

/-- Symbolic Case A (`b_U ≤ 1/2`) with explicit ceiling-slack retention. -/
lemma step5_caseA_symbolic (p q S_star c_K c_M L_scale logMt logK logM1 : ℝ)
    (hp : 0 < p) (hpq : p < q) (hcK0 : 0 ≤ c_K) (hcM0 : 0 ≤ c_M) (hLs : 0 < L_scale)
    (hlogMt : L_scale ≤ logMt) (hlogK : c_K * L_scale ≤ logK) (hlogM1 : c_M * L_scale ≤ logM1)
    (hS_mid : c_K + c_M + 1 ≤ S_star * ((p + q) / 2))
    (hS_q : c_K + c_M + 1 ≤ S_star * q)
    (b_U a_max g_val H_val : ℝ) (_hbU0 : 0 ≤ b_U) (hbU12 : b_U ≤ 1 / 2)
    (ham0 : 0 ≤ a_max) (ham1 : a_max ≤ 1)
    (hg_lb : min (q * (1 - a_max)) (q - b_U * (q - p)) ≤ g_val)
    (hH_ub : H_val ≤ 1 + (1 - a_max) * (logMt + logK + logM1)) :
    (c_K + c_M + 1) * L_scale - 1 ≤
      (logMt + logK + logM1) + (S_star * L_scale) * g_val - H_val := by
  let logN : ℝ := logMt + logK + logM1
  have hcKM_pos : 0 < c_K + c_M + 1 := by linarith [hcK0, hcM0]
  have hS_nn : 0 ≤ S_star := by
    have hq_pos : 0 < q := lt_trans hp hpq
    nlinarith
  have hlogN_ge : (c_K + c_M + 1) * L_scale ≤ logN := by
    dsimp [logN]; linarith [hlogMt, hlogK, hlogM1]
  have hnet_slack : a_max * ((c_K + c_M + 1) * L_scale) ≤ a_max * logN :=
    mul_le_mul_of_nonneg_left hlogN_ge ham0
  have hlogN_sub_H : a_max * ((c_K + c_M + 1) * L_scale) - 1 ≤ logN - H_val := by
    have heq : logN - (1 + (1 - a_max) * logN) = a_max * logN - 1 := by ring
    linarith [hH_ub, hnet_slack]
  have hg_ge : (1 - a_max) * (c_K + c_M + 1) ≤ S_star * g_val := by
    have hmul := mul_le_mul_of_nonneg_left hg_lb hS_nn
    rcases le_or_gt (q * (1 - a_max)) (q - b_U * (q - p)) with hmin | hmin
    · rw [min_eq_left hmin] at hmul
      have h1am : 0 ≤ 1 - a_max := sub_nonneg.mpr ham1
      have hsq : (1 - a_max) * (c_K + c_M + 1) ≤ (1 - a_max) * (S_star * q) :=
        mul_le_mul_of_nonneg_left hS_q h1am
      linarith
    · rw [min_eq_right hmin.le] at hmul
      have hmid_le : (p + q) / 2 ≤ q - b_U * (q - p) := by
        have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq.le
        have h1 : b_U * (q - p) ≤ (1 / 2) * (q - p) := mul_le_mul_of_nonneg_right hbU12 hqp
        linarith
      have hS_ge : c_K + c_M + 1 ≤ S_star * g_val := by
        have h2 := mul_le_mul_of_nonneg_left hmid_le hS_nn
        linarith [hS_mid]
      have hle_am : (1 - a_max) * (c_K + c_M + 1) ≤ 1 * (c_K + c_M + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hcKM_pos.le
      linarith
  have hmul_L : (c_K + c_M + 1) * L_scale ≤
      a_max * ((c_K + c_M + 1) * L_scale) + (S_star * L_scale) * g_val := by
    have h2 := mul_le_mul_of_nonneg_right hg_ge hLs.le
    have heq : a_max * ((c_K + c_M + 1) * L_scale) +
        (1 - a_max) * (c_K + c_M + 1) * L_scale = (c_K + c_M + 1) * L_scale := by ring
    linarith
  linarith

/-- Full symbolic positivity of `Φ(b_U, a_0, a_out, g_tilde)` in Case B (`b_U ≥ 1/2`)
    over arbitrary real parameters satisfying `(21.5)` and Step 3 bounds. -/
lemma step5_caseB_phi_nonneg_symbolic (p q S_star c_K c_M b_U a0 a_out tg r1_val : ℝ)
    (hp : 0 < p) (hpq : p < q) (hcK0 : 0 ≤ c_K) (hcM0 : 0 ≤ c_M)
    (hbU_ge : 1 / 2 ≤ b_U) (hbU_le : b_U ≤ 1)
    (ha0_0 : 0 ≤ a0) (ha0_1 : a0 ≤ 1)
    (haout_0 : 0 ≤ a_out) (haout_ub : a_out ≤ 1 - b_U)
    (_htg0 : 0 ≤ tg) (_htg1 : tg ≤ 1) (hr1_le1 : r1_val ≤ 1)
    (hS_q : c_K + c_M + 1 ≤ S_star * q)
    (hS_mid : c_K / 2 + c_M + 1 ≤ S_star * ((p + q) / 2))
    (hS_line : c_M + 1 - r1_val ≤ S_star * (p + (q - p) * tg)) :
    0 ≤ phiExpr p q S_star c_K c_M b_U a0 a_out tg r1_val := by
  have hcM1_nn : 0 ≤ c_M + 1 := by linarith
  have hcKM_nn : 0 ≤ c_K + c_M + 1 := by linarith
  have hS_q_M : c_M + 1 ≤ S_star * q := by linarith
  have hS_nn : 0 ≤ S_star := by
    have hq_pos : 0 < q := lt_trans hp hpq
    nlinarith
  have h1mbU : 0 ≤ 1 - b_U := sub_nonneg.mpr hbU_le
  have hbU0 : 0 ≤ b_U := by linarith
  let h_u0 := min ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val))
  have h_u0_le1 : h_u0 ≤ (1 - a0) * (c_M + 1) := min_le_left _ _
  have h_u0_le_full : h_u0 ≤ c_M + 1 := by
    have hle : (1 - a0) * (c_M + 1) ≤ 1 * (c_M + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hcM1_nn
    linarith
  have h_u0_le2 : h_u0 ≤ c_M + 1 - r1_val := by
    have h2 : h_u0 ≤ (1 - a0) * c_M + max 0 (1 - r1_val) := min_le_right _ _
    have hmax_eq : max 0 (1 - r1_val) = 1 - r1_val := max_eq_right (sub_nonneg.mpr hr1_le1)
    have hcm : (1 - a0) * c_M ≤ 1 * c_M := mul_le_mul_of_nonneg_right (by linarith) hcM0
    linarith
  have hrem_le : 1 - b_U - a_out ≤ 1 - b_U := by linarith
  have hb1 : 0 ≤ S_star * (q * (1 - a0 * b_U)) - b_U * h_u0 -
      (1 - b_U - a_out) * (c_K + c_M + 1) := by
    have heq : S_star * (q * (1 - a0 * b_U)) - b_U * ((1 - a0) * (c_M + 1)) -
        (1 - b_U) * (c_K + c_M + 1) =
        (1 - b_U) * (S_star * q - (c_K + c_M + 1)) +
        b_U * (1 - a0) * (S_star * q - (c_M + 1)) := by ring
    have ht1 : 0 ≤ (1 - b_U) * (S_star * q - (c_K + c_M + 1)) :=
      mul_nonneg h1mbU (sub_nonneg.mpr hS_q)
    have ht2 : 0 ≤ b_U * (1 - a0) * (S_star * q - (c_M + 1)) :=
      mul_nonneg (mul_nonneg hbU0 (sub_nonneg.mpr ha0_1)) (sub_nonneg.mpr hS_q_M)
    have hbu_hu0 : b_U * h_u0 ≤ b_U * ((1 - a0) * (c_M + 1)) :=
      mul_le_mul_of_nonneg_left h_u0_le1 hbU0
    have hrem : (1 - b_U - a_out) * (c_K + c_M + 1) ≤ (1 - b_U) * (c_K + c_M + 1) :=
      mul_le_mul_of_nonneg_right hrem_le hcKM_nn
    linarith
  have hb2 : 0 ≤ S_star * (q * (1 - a_out)) - b_U * h_u0 -
      (1 - b_U - a_out) * (c_K + c_M + 1) := by
    have heq : S_star * (q * (1 - a_out)) - b_U * (c_M + 1) -
        (1 - b_U - a_out) * (c_K + c_M + 1) =
        b_U * (S_star * q - (c_M + 1)) +
        (1 - b_U - a_out) * (S_star * q - (c_K + c_M + 1)) := by ring
    have ht1 : 0 ≤ b_U * (S_star * q - (c_M + 1)) :=
      mul_nonneg hbU0 (sub_nonneg.mpr hS_q_M)
    have ht2 : 0 ≤ (1 - b_U - a_out) * (S_star * q - (c_K + c_M + 1)) :=
      mul_nonneg (sub_nonneg.mpr haout_ub) (sub_nonneg.mpr hS_q)
    have hbu_hu0 : b_U * h_u0 ≤ b_U * (c_M + 1) :=
      mul_le_mul_of_nonneg_left h_u0_le_full hbU0
    linarith
  have hb3 : 0 ≤ S_star * (q - (1 - b_U) * (q - p)) - b_U * h_u0 -
      (1 - b_U - a_out) * (c_K + c_M + 1) := by
    have heq : S_star * (q - (1 - b_U) * (q - p)) - b_U * (c_M + 1) -
        (1 - b_U) * (c_K + c_M + 1) =
        (2 * b_U - 1) * (S_star * q - (c_M + 1)) +
        2 * (1 - b_U) * (S_star * ((p + q) / 2) - (c_K / 2 + c_M + 1)) := by ring
    have ht1 : 0 ≤ (2 * b_U - 1) * (S_star * q - (c_M + 1)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hS_q_M)
    have ht2 : 0 ≤ 2 * (1 - b_U) * (S_star * ((p + q) / 2) - (c_K / 2 + c_M + 1)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hS_mid)
    have hbu_hu0 : b_U * h_u0 ≤ b_U * (c_M + 1) :=
      mul_le_mul_of_nonneg_left h_u0_le_full hbU0
    have hrem : (1 - b_U - a_out) * (c_K + c_M + 1) ≤ (1 - b_U) * (c_K + c_M + 1) :=
      mul_le_mul_of_nonneg_right hrem_le hcKM_nn
    linarith
  have hb4 : 0 ≤ S_star * (q - b_U * (q - p) * (1 - tg)) - b_U * h_u0 -
      (1 - b_U - a_out) * (c_K + c_M + 1) := by
    have heq : S_star * (q - b_U * (q - p) * (1 - tg)) - b_U * (c_M + 1 - r1_val) -
        (1 - b_U) * (c_K + c_M + 1) =
        (1 - b_U) * (S_star * q - (c_K + c_M + 1)) +
        b_U * (S_star * (p + (q - p) * tg) - (c_M + 1 - r1_val)) := by ring
    have ht1 : 0 ≤ (1 - b_U) * (S_star * q - (c_K + c_M + 1)) :=
      mul_nonneg h1mbU (sub_nonneg.mpr hS_q)
    have ht2 : 0 ≤ b_U * (S_star * (p + (q - p) * tg) - (c_M + 1 - r1_val)) :=
      mul_nonneg hbU0 (sub_nonneg.mpr hS_line)
    have hbu_hu0 : b_U * h_u0 ≤ b_U * (c_M + 1 - r1_val) :=
      mul_le_mul_of_nonneg_left h_u0_le2 hbU0
    have hrem : (1 - b_U - a_out) * (c_K + c_M + 1) ≤ (1 - b_U) * (c_K + c_M + 1) :=
      mul_le_mul_of_nonneg_right hrem_le hcKM_nn
    linarith
  unfold phiExpr
  dsimp only
  change 0 ≤ S_star * min (q * (1 - a0 * b_U))
    (min (q * (1 - a_out))
      (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) -
    b_U * h_u0 - (1 - b_U - a_out) * (c_K + c_M + 1)
  rcases min_cases (q * (1 - a0 * b_U)) (min (q * (1 - a_out))
      (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hb1
  · rw [h]
    rcases min_cases (q * (1 - a_out))
        (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg))) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h2]; exact hb2
    · rw [h2]
      rcases min_cases (q - (1 - b_U) * (q - p))
          (q - b_U * (q - p) * (1 - tg)) with ⟨h3, _⟩ | ⟨h3, _⟩
      · rw [h3]; exact hb3
      · rw [h3]; exact hb4

/-- Case B ceiling-slack retention over arbitrary non-power-of-two `(K, M1)` and `logMt`:
    explicitly verifies nonnegative net coefficients `b_U + a_out ≥ 0` on `logK` and
    `b_U * a_0 + a_out ≥ 0` on `logM1`, yielding
    `log N_live + s^* g - H ≥ (c_K + c_M + 1 + Φ) * L_scale - 2`. -/
lemma step5_caseB_ceiling_slack_symbolic (p q S_star c_K c_M L_scale logMt logK logM1 : ℝ)
    (b_U a0 a_out tg r1_val g_val H_val : ℝ)
    (hLs : 0 < L_scale) (hS_nn : 0 ≤ S_star)
    (hlogMt : L_scale ≤ logMt) (hlogK : c_K * L_scale ≤ logK) (hlogM1 : c_M * L_scale ≤ logM1)
    (hbU0 : 0 ≤ b_U) (ha0_0 : 0 ≤ a0) (haout0 : 0 ≤ a_out)
    (hr1_0 : 0 ≤ r1_val) (hr1_1 : r1_val ≤ 1)
    (hg_lb : min (q * (1 - a0 * b_U))
      (min (q * (1 - a_out))
        (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) ≤ g_val)
    (hH_ub1 : H_val ≤ 2 + b_U * ((1 - a0) * (logMt + logM1)) +
      (1 - b_U - a_out) * (logMt + logK + logM1))
    (hH_ub2 : H_val ≤ 2 + b_U * ((1 - a0) * logM1 + (1 - r1_val) * logMt) +
      (1 - b_U - a_out) * (logMt + logK + logM1)) :
    (c_K + c_M + 1 + phiExpr p q S_star c_K c_M b_U a0 a_out tg r1_val) * L_scale - 2 ≤
      (logMt + logK + logM1) + (S_star * L_scale) * g_val - H_val := by
  let logN : ℝ := logMt + logK + logM1
  have hc_K_coeff : 0 ≤ b_U + a_out := by linarith
  have hc_M_coeff : 0 ≤ b_U * a0 + a_out := by nlinarith
  have hc_Mt_coeff2 : 0 ≤ b_U * r1_val + a_out := by nlinarith
  have hbound1 :
      ((c_K + c_M + 1) - b_U * ((1 - a0) * (c_M + 1)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale - 2 ≤ logN - H_val := by
    have heq_lhs : ((c_K + c_M + 1) - b_U * ((1 - a0) * (c_M + 1)) -
          (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale =
        (b_U + a_out) * (c_K * L_scale) + (b_U * a0 + a_out) * (c_M * L_scale) +
          (b_U * a0 + a_out) * L_scale := by ring
    have heq_rhs : logN - (2 + b_U * ((1 - a0) * (logMt + logM1)) +
          (1 - b_U - a_out) * logN) =
        (b_U + a_out) * logK + (b_U * a0 + a_out) * logM1 +
          (b_U * a0 + a_out) * logMt - 2 := by
      dsimp [logN]; ring
    have h1 := mul_le_mul_of_nonneg_left hlogK hc_K_coeff
    have h2 := mul_le_mul_of_nonneg_left hlogM1 hc_M_coeff
    have h3 := mul_le_mul_of_nonneg_left hlogMt hc_M_coeff
    linarith [hH_ub1, heq_lhs, heq_rhs]
  have hbound2 :
      ((c_K + c_M + 1) - b_U * ((1 - a0) * c_M + max 0 (1 - r1_val)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale - 2 ≤ logN - H_val := by
    have hmax_eq : max 0 (1 - r1_val) = 1 - r1_val := max_eq_right (sub_nonneg.mpr hr1_1)
    rw [hmax_eq]
    have heq_lhs : ((c_K + c_M + 1) - b_U * ((1 - a0) * c_M + (1 - r1_val)) -
          (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale =
        (b_U + a_out) * (c_K * L_scale) + (b_U * a0 + a_out) * (c_M * L_scale) +
          (b_U * r1_val + a_out) * L_scale := by ring
    have heq_rhs : logN - (2 + b_U * ((1 - a0) * logM1 + (1 - r1_val) * logMt) +
          (1 - b_U - a_out) * logN) =
        (b_U + a_out) * logK + (b_U * a0 + a_out) * logM1 +
          (b_U * r1_val + a_out) * logMt - 2 := by
      dsimp [logN]; ring
    have h1 := mul_le_mul_of_nonneg_left hlogK hc_K_coeff
    have h2 := mul_le_mul_of_nonneg_left hlogM1 hc_M_coeff
    have h3 := mul_le_mul_of_nonneg_left hlogMt hc_Mt_coeff2
    linarith [hH_ub2, heq_lhs, heq_rhs]
  have hlogN_sub_H :
      ((c_K + c_M + 1) - b_U * min ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale - 2 ≤ logN - H_val := by
    rcases min_cases ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val)) with
      ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact hbound1
    · rw [h]; exact hbound2
  have hg_mul : S_star * min (q * (1 - a0 * b_U))
      (min (q * (1 - a_out))
        (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) * L_scale ≤
      (S_star * L_scale) * g_val := by
    have h1 := mul_le_mul_of_nonneg_left hg_lb (mul_nonneg hS_nn hLs.le)
    linarith
  have heq_phi : (c_K + c_M + 1 + phiExpr p q S_star c_K c_M b_U a0 a_out tg r1_val) * L_scale =
      ((c_K + c_M + 1) - b_U * min ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale +
      S_star * min (q * (1 - a0 * b_U))
        (min (q * (1 - a_out))
          (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) * L_scale := by
    unfold phiExpr
    ring
  linarith

private lemma step5_caseB_ceiling_slack_L_scale (p q S_star c_K c_M L_scale logMt logK logM1 : ℝ)
    (b_U a0 a_out tg r1_val g_val H_val : ℝ)
    (hLs : 0 < L_scale) (hS_nn : 0 ≤ S_star)
    (hlogMt : L_scale ≤ logMt) (hlogK : c_K * L_scale ≤ logK) (hlogM1 : c_M * L_scale ≤ logM1)
    (hbU0 : 0 ≤ b_U) (ha0_0 : 0 ≤ a0) (haout0 : 0 ≤ a_out) (hr1_1 : r1_val ≤ 1)
    (hg_lb : min (q * (1 - a0 * b_U))
      (min (q * (1 - a_out))
        (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) ≤ g_val)
    (hH_ub1 : H_val ≤ 2 + b_U * ((1 - a0) * (logMt + logM1)) +
      (1 - b_U - a_out) * (logMt + logK + logM1))
    (hH_ub2 : H_val ≤ 2 + b_U * ((1 - a0) * logM1 + (logMt - L_scale * r1_val)) +
      (1 - b_U - a_out) * (logMt + logK + logM1)) :
    (c_K + c_M + 1 + phiExpr p q S_star c_K c_M b_U a0 a_out tg r1_val) * L_scale - 2 ≤
      (logMt + logK + logM1) + (S_star * L_scale) * g_val - H_val := by
  let logN : ℝ := logMt + logK + logM1
  have hc_K_coeff : 0 ≤ b_U + a_out := by linarith
  have hc_M_coeff : 0 ≤ b_U * a0 + a_out := by nlinarith
  have hbound1 :
      ((c_K + c_M + 1) - b_U * ((1 - a0) * (c_M + 1)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale - 2 ≤ logN - H_val := by
    have heq_lhs : ((c_K + c_M + 1) - b_U * ((1 - a0) * (c_M + 1)) -
          (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale =
        (b_U + a_out) * (c_K * L_scale) + (b_U * a0 + a_out) * (c_M * L_scale) +
          (b_U * a0 + a_out) * L_scale := by ring
    have heq_rhs : logN - (2 + b_U * ((1 - a0) * (logMt + logM1)) +
          (1 - b_U - a_out) * logN) =
        (b_U + a_out) * logK + (b_U * a0 + a_out) * logM1 +
          (b_U * a0 + a_out) * logMt - 2 := by
      dsimp [logN]; ring
    have h1 := mul_le_mul_of_nonneg_left hlogK hc_K_coeff
    have h2 := mul_le_mul_of_nonneg_left hlogM1 hc_M_coeff
    have h3 := mul_le_mul_of_nonneg_left hlogMt hc_M_coeff
    linarith [hH_ub1, heq_lhs, heq_rhs]
  have hbound2 :
      ((c_K + c_M + 1) - b_U * ((1 - a0) * c_M + max 0 (1 - r1_val)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale - 2 ≤ logN - H_val := by
    have hmax_eq : max 0 (1 - r1_val) = 1 - r1_val := max_eq_right (sub_nonneg.mpr hr1_1)
    rw [hmax_eq]
    have heq_lhs : ((c_K + c_M + 1) - b_U * ((1 - a0) * c_M + (1 - r1_val)) -
          (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale =
        (b_U + a_out) * (c_K * L_scale) + (b_U * a0 + a_out) * (c_M * L_scale) +
          b_U * r1_val * L_scale + a_out * L_scale := by ring
    have heq_rhs : logN - (2 + b_U * ((1 - a0) * logM1 + (logMt - L_scale * r1_val)) +
          (1 - b_U - a_out) * logN) =
        (b_U + a_out) * logK + (b_U * a0 + a_out) * logM1 +
          b_U * r1_val * L_scale + a_out * logMt - 2 := by
      dsimp [logN]; ring
    have h1 := mul_le_mul_of_nonneg_left hlogK hc_K_coeff
    have h2 := mul_le_mul_of_nonneg_left hlogM1 hc_M_coeff
    have h3 := mul_le_mul_of_nonneg_left hlogMt haout0
    linarith [hH_ub2, heq_lhs, heq_rhs]
  have hlogN_sub_H :
      ((c_K + c_M + 1) - b_U * min ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale - 2 ≤ logN - H_val := by
    rcases min_cases ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val)) with
      ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact hbound1
    · rw [h]; exact hbound2
  have hg_mul : S_star * min (q * (1 - a0 * b_U))
      (min (q * (1 - a_out))
        (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) * L_scale ≤
      (S_star * L_scale) * g_val := by
    have h1 := mul_le_mul_of_nonneg_left hg_lb (mul_nonneg hS_nn hLs.le)
    linarith
  have heq_phi : (c_K + c_M + 1 + phiExpr p q S_star c_K c_M b_U a0 a_out tg r1_val) * L_scale =
      ((c_K + c_M + 1) - b_U * min ((1 - a0) * (c_M + 1)) ((1 - a0) * c_M + max 0 (1 - r1_val)) -
        (1 - b_U - a_out) * (c_K + c_M + 1)) * L_scale +
      S_star * min (q * (1 - a0 * b_U))
        (min (q * (1 - a_out))
          (min (q - (1 - b_U) * (q - p)) (q - b_U * (q - p) * (1 - tg)))) * L_scale := by
    unfold phiExpr
    ring
  linarith

private lemma shannonEntropy_equiv_ch07 {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → ℝ) :
    shannonEntropy (fun a => p (e a)) = shannonEntropy p := by
  unfold shannonEntropy
  congr 1
  exact Equiv.sum_comp e (fun b => if p b = 0 then 0 else p b * log2 (p b))

private lemma shannonEntropy_chain_rule_ch07 {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsProbDist p) :
    let margA : α → ℝ := fun a => ∑ b : β, p (a, b)
    let condB : α → β → ℝ := fun a b => if margA a = 0 then 0 else p (a, b) / margA a
    shannonEntropy p = shannonEntropy margA + ∑ a : α, margA a * shannonEntropy (condB a) := by
  intro margA condB
  have hmarg_nn : ∀ a, 0 ≤ margA a := fun a => Finset.sum_nonneg (fun b _ => hp.1 (a, b))
  have hcond_sum : ∀ a, margA a ≠ 0 → ∑ b : β, condB a b = 1 := by
    intro a ha
    dsimp [condB]
    simp only [ha, ↓reduceIte]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self ha
  have hterm : ∀ a : α,
      (-(∑ b : β, if p (a, b) = 0 then 0 else p (a, b) * log2 (p (a, b)))) =
        (-(if margA a = 0 then 0 else margA a * log2 (margA a))) +
          margA a * shannonEntropy (condB a) := by
    intro a
    by_cases ha : margA a = 0
    · have hp0 : ∀ b : β, p (a, b) = 0 := fun b => by
        have hle := Finset.single_le_sum (fun b' _ => hp.1 (a, b')) (Finset.mem_univ b)
        exact le_antisymm (by linarith) (hp.1 (a, b))
      simp [ha, hp0]
    · have ha_pos : 0 < margA a := lt_of_le_of_ne (hmarg_nn a) (Ne.symm ha)
      unfold shannonEntropy
      conv_rhs => rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      have hsub : ∀ b : β,
          -(if p (a, b) = 0 then 0 else p (a, b) * log2 (p (a, b))) =
            -(if p (a, b) = 0 then 0 else p (a, b) * log2 (margA a)) +
              margA a * (-(if condB a b = 0 then 0 else condB a b * log2 (condB a b))) := by
        intro b
        by_cases hpb : p (a, b) = 0
        · have hcb : condB a b = 0 := by simp [condB, ha, hpb]
          simp [hpb, hcb]
        · have hpb_pos : 0 < p (a, b) := lt_of_le_of_ne (hp.1 (a, b)) (Ne.symm hpb)
          have hcb : condB a b = p (a, b) / margA a := by simp [condB, ha]
          have hcb_ne : condB a b ≠ 0 := by rw [hcb]; exact div_ne_zero hpb ha
          simp only [hpb, hcb_ne, ↓reduceIte]
          rw [hcb, log2_div_sub hpb_pos ha_pos]
          field [ha]
      have hsum_neg : (∑ b : β, -(if p (a, b) = 0 then 0 else p (a, b) * log2 (p (a, b)))) =
          ∑ b : β, (-(if p (a, b) = 0 then 0 else p (a, b) * log2 (margA a)) +
            margA a * (-(if condB a b = 0 then 0 else condB a b * log2 (condB a b)))) :=
        Finset.sum_congr rfl (fun b _ => hsub b)
      rw [← Finset.sum_neg_distrib, hsum_neg, Finset.sum_add_distrib]
      congr 1
      have heq1 : (∑ b : β, -(if p (a, b) = 0 then 0 else p (a, b) * log2 (margA a))) =
          -(∑ b : β, p (a, b) * log2 (margA a)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases hpb : p (a, b) = 0 <;> simp [hpb]
      rw [heq1, ← Finset.sum_mul]
      simp [ha, margA]
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have h1 : -(∑ a : α, ∑ b : β, if p (a, b) = 0 then 0 else p (a, b) * log2 (p (a, b))) =
      ∑ a : α, (-(∑ b : β, if p (a, b) = 0 then 0 else p (a, b) * log2 (p (a, b)))) := by
    rw [← Finset.sum_neg_distrib]
  rw [h1]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_neg_distrib]

private lemma shannonEntropy_restrict_eq {α : Type*} [Fintype α]
    (S : Finset α) {p : α → ℝ} (hsupp : ∀ x ∉ S, p x = 0) :
    shannonEntropy p =
      -∑ x : { y : α // y ∈ S },
        if p x.1 = 0 then 0 else p x.1 * log2 (p x.1) := by
  classical
  unfold shannonEntropy
  congr 1
  have hsplit := fin_pred_sum_split (fun x => if p x = 0 then 0 else p x * log2 (p x)) S
  have hzero : ∑ x ∈ Finset.univ \ S, (if p x = 0 then 0 else p x * log2 (p x)) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hnot : x ∉ S := (Finset.mem_sdiff.mp hx).2
    simp [hsupp x hnot]
  rw [hzero, add_zero] at hsplit
  rw [← hsplit, Finset.sum_subtype S (fun _ => Iff.rfl)]

/-- `(21.8)` Gibbs + entropy subadditivity converse over arbitrary blocklengths `b ≥ 1`
    for a uniform product prior `U_{Live}^b` on any nonempty subset `Live ⊆ Fin T.X`. -/
lemma gibbs_live_subset_rate_lower (T : LossTable) (Live : Finset (Fin T.X))
    (hLive : Live.Nonempty) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (s_raw C_lb : ℝ) (hs0 : 0 ≤ s_raw)
    (hsingle : ∀ ν : Fin T.X → ℝ, IsProbDist ν → (∀ x ∉ Live, ν x = 0) →
      C_lb ≤ log2 (Live.card : ℝ) + s_raw * g T ν - shannonEntropy ν) :
    C_lb - s_raw * (D : ℝ) ≤ R_J T D hD0 := by
  have hN_pos : 0 < Live.card := Finset.card_pos.mpr hLive
  have hN_posR : (0 : ℝ) < (Live.card : ℝ) := Nat.cast_pos.mpr hN_pos
  have hbridge := (operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1).2.2
  rw [hbridge]
  refine le_ciInf (fun b => ?_)
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  let π₀ : Word T.X b.1 → ℝ := fun u =>
    if ∀ i, u i ∈ Live then ((Live.card : ℝ) ^ b.1)⁻¹ else 0
  have hsum_ind : ∑ u : Word T.X b.1, (if ∀ i, u i ∈ Live then (1 : ℝ) else 0) =
      (Live.card : ℝ) ^ b.1 := by
    have hprod : ∀ u : Word T.X b.1,
        (if ∀ i, u i ∈ Live then (1 : ℝ) else 0) =
          ∏ i : Fin b.1, (if u i ∈ Live then (1 : ℝ) else 0) := by
      intro u
      by_cases hu : ∀ i, u i ∈ Live
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        have hex : ∃ i, u i ∉ Live := by
          by_contra hno
          exact hu (fun i => by by_contra hni; exact hno ⟨i, hni⟩)
        obtain ⟨i₀, hi₀⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun _ x => if x ∈ Live then (1 : ℝ) else 0)]
    have hfac : ∀ _i : Fin b.1,
        ∑ x : Fin T.X, (if x ∈ Live then (1 : ℝ) else 0) = (Live.card : ℝ) := by
      intro _
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun x : Fin T.X => x ∈ Live) = Live := by ext x; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_const, Finset.card_fin]
  have hπ₀ : IsProbDist π₀ := by
    refine ⟨fun u => by dsimp [π₀]; split_ifs <;> positivity, ?_⟩
    dsimp [π₀]
    have h1 : ∑ u : Word T.X b.1, (if ∀ i, u i ∈ Live then ((Live.card : ℝ) ^ b.1)⁻¹ else 0) =
        ((Live.card : ℝ) ^ b.1)⁻¹ * ∑ u : Word T.X b.1,
          (if ∀ i, u i ∈ Live then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
    rw [h1, hsum_ind, inv_mul_cancel₀ (pow_pos hN_posR b.1).ne']
  have hVb_le : V_b T b s_raw ≤ (2 : ℝ) ^ (-(b.1 : ℝ) * C_lb) := by
    have hbdd_outer : BddBelow { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
        v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
          w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s_raw * l u) } } := by
      refine ⟨0, ?_⟩
      rintro v ⟨P, hP, rfl⟩
      refine le_csSup_of_le ⟨1, ?_⟩ ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
        (Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))
      rintro w ⟨l, hl, rfl⟩
      calc
        ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s_raw * l u)
            ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (hl.1 u))) (hP.1 u))
        _ = 1 := by simpa using hP.2
    refine le_trans (csInf_le hbdd_outer ⟨π₀, hπ₀, rfl⟩) ?_
    refine csSup_le ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩ ?_
    rintro _ ⟨l, hl, rfl⟩
    let Z : ℝ := ∑ u : Word T.X b.1, π₀ u * (2 : ℝ) ^ (-s_raw * l u)
    obtain ⟨x₀, hx₀⟩ := hLive
    let u₀ : Word T.X b.1 := fun _ => x₀
    have hZ_pos : 0 < Z := by
      have hu₀_in : ∀ i, u₀ i ∈ Live := fun _ => hx₀
      have hterm_pos : 0 < π₀ u₀ * (2 : ℝ) ^ (-s_raw * l u₀) := by
        dsimp [π₀]
        rw [ite_eq_left_iff.mpr (fun hno => absurd hu₀_in hno)]
        exact mul_pos (inv_pos.mpr (pow_pos hN_posR b.1)) (Real.rpow_pos_of_pos (by norm_num) _)
      have hle := Finset.single_le_sum
        (f := fun u : Word T.X b.1 => π₀ u * (2 : ℝ) ^ (-s_raw * l u))
        (fun u _ => mul_nonneg (hπ₀.1 u) (Real.rpow_nonneg (by norm_num) _))
        (Finset.mem_univ u₀)
      linarith
    let μ : Word T.X b.1 → ℝ := fun u => (π₀ u * (2 : ℝ) ^ (-s_raw * l u)) / Z
    have hμ : IsProbDist μ := by
      refine ⟨fun u => div_nonneg (mul_nonneg (hπ₀.1 u) (Real.rpow_nonneg (by norm_num) _))
        hZ_pos.le, ?_⟩
      dsimp [μ]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      exact div_self hZ_pos.ne'
    have hμ_supp : ∀ u, (¬ ∀ i, u i ∈ Live) → μ u = 0 := fun u hu => by
      dsimp [μ, π₀]
      simp [hu]
    have hmarg_supp : ∀ (i : Fin b.1) (x : Fin T.X), x ∉ Live →
        (∑ u : Word T.X b.1, if u i = x then μ u else 0) = 0 := by
      intro i x hx
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hux : u i = x
      · have hnot : ¬ ∀ j, u j ∈ Live := fun hall => hx (hux ▸ hall i)
        simp [hux, hμ_supp u hnot]
      · simp [hux]
    have hH_gibbs : shannonEntropy μ =
        (b.1 : ℝ) * log2 (Live.card : ℝ) + s_raw * (∑ u : Word T.X b.1, μ u * l u) + log2 Z := by
      unfold shannonEntropy
      have hterm : ∀ u : Word T.X b.1,
          (if μ u = 0 then (0 : ℝ) else μ u * log2 (μ u)) =
            μ u * (-(b.1 : ℝ) * log2 (Live.card : ℝ) - s_raw * l u - log2 Z) := by
        intro u
        by_cases hmu0 : μ u = 0
        · simp [hmu0]
        · have hu_in : ∀ i, u i ∈ Live := by
            by_contra hnot
            exact hmu0 (hμ_supp u hnot)
          have hpi_eq : π₀ u = ((Live.card : ℝ) ^ b.1)⁻¹ := by dsimp [π₀]; simp [hu_in]
          have hmu_eq : μ u = ((Live.card : ℝ) ^ b.1)⁻¹ * (2 : ℝ) ^ (-s_raw * l u) / Z := by
            dsimp [μ]; rw [hpi_eq]
          have hlog_eq : log2 (μ u) =
              -(b.1 : ℝ) * log2 (Live.card : ℝ) - s_raw * l u - log2 Z := by
            rw [hmu_eq, log2_div_sub (mul_pos (inv_pos.mpr (pow_pos hN_posR b.1))
              (Real.rpow_pos_of_pos (by norm_num) _)) hZ_pos,
              log2_mul_add (inv_pos.mpr (pow_pos hN_posR b.1))
                (Real.rpow_pos_of_pos (by norm_num) _),
              log2_two_rpow]
            have hinv : log2 (((Live.card : ℝ) ^ b.1)⁻¹) = -(b.1 : ℝ) * log2 (Live.card : ℝ) := by
              rw [← one_div, log2_div_sub one_pos (pow_pos hN_posR b.1), log2_one, zero_sub,
                log2_pow_eq hN_posR b.1]
              ring
            rw [hinv]
            ring
          simp only [hmu0, ↓reduceIte, hlog_eq]
      rw [Finset.sum_congr rfl (fun u _ => hterm u)]
      have hexp : ∑ u : Word T.X b.1,
          μ u * (-(b.1 : ℝ) * log2 (Live.card : ℝ) - s_raw * l u - log2 Z) =
          -(b.1 : ℝ) * log2 (Live.card : ℝ) * (∑ u, μ u) -
          s_raw * (∑ u, μ u * l u) - log2 Z * (∑ u, μ u) := by
        have hpt : ∀ u : Word T.X b.1,
            μ u * (-(b.1 : ℝ) * log2 (Live.card : ℝ) - s_raw * l u - log2 Z) =
            (-(b.1 : ℝ) * log2 (Live.card : ℝ)) * μ u - s_raw * (μ u * l u) - log2 Z * μ u :=
          fun u => by ring
        rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hexp, hμ.2, mul_one, mul_one]
      ring
    have hsubadd := shannonEntropy_word_le_sum hμ
    have huv := hl.2.2 μ hμ
    have hneg_logZ : (b.1 : ℝ) * C_lb ≤ -log2 Z := by
      have hsum_single : (b.1 : ℝ) * C_lb ≤
          ∑ i : Fin b.1, (log2 (Live.card : ℝ) +
            s_raw * g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) -
            shannonEntropy (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) := by
        calc
          (b.1 : ℝ) * C_lb = ∑ _i : Fin b.1, C_lb := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ ≤ ∑ i : Fin b.1, (log2 (Live.card : ℝ) +
              s_raw * g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) -
              shannonEntropy (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) :=
            Finset.sum_le_sum (fun i _ => hsingle _ (marginal_isProbDist hμ i) (hmarg_supp i))
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum] at hsum_single
      have hmul_uv : s_raw * ∑ i : Fin b.1, g T (fun x => ∑ u, if u i = x then μ u else 0) ≤
          s_raw * ∑ u : Word T.X b.1, μ u * l u :=
        mul_le_mul_of_nonneg_left huv hs0
      linarith [hH_gibbs, hsubadd, hsum_single, hmul_uv]
    have hlog_le : log2 Z ≤ -(b.1 : ℝ) * C_lb := by linarith
    have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
    rwa [two_rpow_log2_ch07 hZ_pos] at hrpow
  have hCb_ge : (b.1 : ℝ) * C_lb ≤ C_b T b s_raw := by
    have hVb_pos : 0 < V_b T b s_raw := V_b_pos T b hs0
    have hlog := log2_le_log2 hVb_pos hVb_le
    rw [log2_two_rpow] at hlog
    unfold C_b
    linarith
  have hRb_ge : (b.1 : ℝ) * (C_lb - s_raw * (D : ℝ)) ≤ R_b T b D := by
    have hmem := le_csSup (R_b_set_bddAbove T b hD0) ⟨s_raw, hs0, rfl⟩
    change _ ≤ R_b T b D at hmem
    linarith [show (b.1 : ℝ) * (C_lb - s_raw * (D : ℝ)) =
      (b.1 : ℝ) * C_lb - s_raw * (b.1 : ℝ) * (D : ℝ) by ring]
  exact (le_div_iff₀ hb_pos).mpr (by linarith)

private lemma step5_caseB_hg_ge (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (Δ0 L H : ℚ) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0)
    (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (ν : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X → ℝ)
    (νL : (Fin ρ.X × Fin K) × Fin M1 → ℝ)
    (hg_sum_split : ∀ (q0 : Fin ρ.Q)
      (z : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).A),
      ∑ y : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X,
        ν y * ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c y q0 z : ℝ) =
      ∑ xuv : (Fin ρ.X × Fin K) × Fin M1, νL xuv *
        ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c
          (twoScaleLive ρ.X K M1 ρ.A xuv.1.1 xuv.1.2 xuv.2) q0 z : ℝ))
    (p_u : Fin K → ℝ) (hp_u : IsProbDist p_u) (u₀ : Fin K) (b_U : ℝ)
    (hbU_pos : 0 < b_U) (hbU_eq : b_U = p_u u₀)
    (hp_u_def : p_u = fun u => ∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u), v))
    (haux_cost : ∀ (q0 : Fin ρ.Q) (act : Fin ρ.A) (u' : Fin K),
      (Δ0 : ℝ) * ((q : ℝ) - p_u u' * ((q : ℝ) - (p : ℝ))) ≤
        ∑ y : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X,
          ν y * ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c y q0
            (twoScaleAux ρ.X K M1 ρ.A act u') : ℝ))
    (hlive_cost : ∀ (q0 : Fin ρ.Q) (x' : Fin ρ.X) (u' : Fin K) (v' : Fin M1),
      (Δ0 : ℝ) * ((q : ℝ) * (1 - νL ((x', u'), v'))) =
        ∑ y : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X,
          ν y * ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c y q0
            (twoScaleLive ρ.X K M1 ρ.A x' u' v') : ℝ))
    (a0 : ℝ) (hνL_in_u0_le : ∀ x v, νL ((x, u₀), v) ≤ a0 * b_U)
    (a_out : ℝ) (hνL_out_le : ∀ x u v, u ≠ u₀ → νL ((x, u), v) ≤ a_out)
    (ν_tilde : Fin ρ.X → ℝ)
    (hν_tilde_eq : ∀ x, b_U * ν_tilde x = ∑ v : Fin M1, νL ((x, u₀), v))
    (hν_tilde_sum : ∑ x : Fin ρ.X, ν_tilde x = 1)
    (tg : ℝ) (htg_def : tg = g ρ ν_tilde) :
    (Δ0 : ℝ) * min ((q : ℝ) * (1 - a0 * b_U))
      (min ((q : ℝ) * (1 - a_out))
        (min ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ)))
          ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) * (1 - tg)))) ≤
      g (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).toLossTable ν := by
  let Tplus := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
  have hΔ0R : (0 : ℝ) < (Δ0 : ℝ) := Rat.cast_pos.mpr hΔ0
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpqR : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  have q_posR_nn : (0 : ℝ) ≤ (q : ℝ) := le_trans hpR.le hpqR.le
  obtain ⟨qBest, _, hqBest⟩ :=
    Finset.exists_mem_eq_sup' (fin_univ_nonempty ρ.hQ) (fun q' => h_q ρ ν_tilde q')
  have htg_eq : tg = h_q ρ ν_tilde qBest := htg_def.trans hqBest
  refine le_trans ?_ (Finset.le_sup' (fun q' => h_q Tplus.toLossTable ν q')
    (Finset.mem_univ qBest))
  refine Finset.le_inf' (fin_univ_nonempty Tplus.hA) _ (fun z _ => ?_)
  have hz_eq : z = (twoScaleEquiv ρ.X K M1 ρ.A)
      ((twoScaleEquiv ρ.X K M1 ρ.A).symm z) :=
    ((twoScaleEquiv ρ.X K M1 ρ.A).apply_symm_apply z).symm
  cases hsz : (twoScaleEquiv ρ.X K M1 ρ.A).symm z with
  | inl xuv =>
    rcases xuv with ⟨⟨x', u'⟩, v'⟩
    have hz_live : z = twoScaleLive ρ.X K M1 ρ.A x' u' v' := by rw [hz_eq, hsz]; rfl
    rw [hz_live, ← hlive_cost qBest x' u' v']
    by_cases hu : u' = u₀
    · refine mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) ?_) hΔ0R.le
      have hle := hνL_in_u0_le x' v'
      rw [hu]
      exact mul_le_mul_of_nonneg_left (by linarith) q_posR_nn
    · refine mul_le_mul_of_nonneg_left
        (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_)) hΔ0R.le
      have hle := hνL_out_le x' u' v' hu
      exact mul_le_mul_of_nonneg_left (by linarith) q_posR_nn
  | inr au =>
    rcases au with ⟨act, u'⟩
    have hz_aux : z = twoScaleAux ρ.X K M1 ρ.A act u' := by rw [hz_eq, hsz]; rfl
    rw [hz_aux]
    by_cases hu : u' = u₀
    · rw [hu]
      rw [hg_sum_split qBest (twoScaleAux ρ.X K M1 ρ.A act u₀)]
      have hsum_exact :
          ∑ xuv : (Fin ρ.X × Fin K) × Fin M1,
            νL xuv * (Tplus.c (twoScaleLive ρ.X K M1 ρ.A xuv.1.1 xuv.1.2 xuv.2) qBest
              (twoScaleAux ρ.X K M1 ρ.A act u₀) : ℝ) =
          (Δ0 : ℝ) * ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) *
            (1 - ∑ x : Fin ρ.X, ν_tilde x * (ρ.c x qBest act : ℝ))) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hsplit_u : ∀ x : Fin ρ.X,
            (∑ u : Fin K, ∑ v : Fin M1,
              νL ((x, u), v) * (Tplus.c (twoScaleLive ρ.X K M1 ρ.A x u v) qBest
                (twoScaleAux ρ.X K M1 ρ.A act u₀) : ℝ)) =
            (∑ v : Fin M1, νL ((x, u₀), v) *
              ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c x qBest act : ℝ))) +
            (∑ u ∈ Finset.univ.erase u₀, ∑ v : Fin M1, νL ((x, u), v) * (H : ℝ)) := by
          intro x
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
          congr 1
          · refine Finset.sum_congr rfl (fun v _ => ?_)
            dsimp [Tplus]
            rw [twoScaleMetric_live_aux_eq_affine]
          · refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v _ => ?_))
            have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
            dsimp [Tplus]
            rw [twoScaleMetric_live_aux]
            simp [hne]
        simp_rw [hsplit_u, Finset.sum_add_distrib]
        have hpart1 : (∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u₀), v) *
              ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c x qBest act : ℝ))) =
            b_U * ((L : ℝ) + ((H : ℝ) - (L : ℝ)) *
              ∑ x : Fin ρ.X, ν_tilde x * (ρ.c x qBest act : ℝ)) := by
          have hpt : ∀ x : Fin ρ.X,
              (∑ v : Fin M1, νL ((x, u₀), v) *
                ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c x qBest act : ℝ))) =
              b_U * (ν_tilde x *
                ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c x qBest act : ℝ))) := by
            intro x
            rw [← Finset.sum_mul, ← hν_tilde_eq x]
            ring
          rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum]
          congr 1
          have hpt2 : ∀ x : Fin ρ.X,
              ν_tilde x * ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c x qBest act : ℝ)) =
              (L : ℝ) * ν_tilde x +
                ((H : ℝ) - (L : ℝ)) * (ν_tilde x * (ρ.c x qBest act : ℝ)) :=
            fun x => by ring
          rw [Finset.sum_congr rfl (fun x _ => hpt2 x), Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, hν_tilde_sum, mul_one]
        have hpart2 : (∑ x : Fin ρ.X, ∑ u ∈ Finset.univ.erase u₀, ∑ v : Fin M1,
              νL ((x, u), v) * (H : ℝ)) = (1 - b_U) * (H : ℝ) := by
          have hpt : ∀ x : Fin ρ.X,
              (∑ u ∈ Finset.univ.erase u₀, ∑ v : Fin M1, νL ((x, u), v) * (H : ℝ)) =
              (H : ℝ) * ∑ u ∈ Finset.univ.erase u₀, ∑ v : Fin M1, νL ((x, u), v) := by
            intro x
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => mul_comm _ _)
          rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, Finset.sum_comm]
          have hrem : ∑ u ∈ Finset.univ.erase u₀, p_u u = 1 - b_U := by
            have hadd := Finset.add_sum_erase Finset.univ p_u (Finset.mem_univ u₀)
            rw [hp_u.2, ← hbU_eq] at hadd
            linarith
          have hswap2 : (∑ u ∈ Finset.univ.erase u₀, ∑ x : Fin ρ.X, ∑ v : Fin M1,
              νL ((x, u), v)) = ∑ u ∈ Finset.univ.erase u₀, p_u u := by
            rw [hp_u_def]
          rw [hswap2, hrem, mul_comm]
        rw [hpart1, hpart2, hL_eq, hH_eq]
        push_cast
        ring
      rw [hsum_exact]
      have htg_le_act : tg ≤ ∑ x : Fin ρ.X, ν_tilde x * (ρ.c x qBest act : ℝ) := by
        rw [htg_eq]
        exact Finset.inf'_le _ (Finset.mem_univ act)
      refine mul_le_mul_of_nonneg_left
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) ?_))) hΔ0R.le
      have hqp_nn : (0 : ℝ) ≤ (q : ℝ) - (p : ℝ) := sub_nonneg.mpr hpqR.le
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_left htg_le_act 1)
        (mul_nonneg hbU_pos.le hqp_nn)
      linarith
    · have hpu_le : p_u u' ≤ 1 - b_U := by
        have hpair : p_u u₀ + p_u u' ≤ ∑ u : Fin K, p_u u := by
          have hsub : ({u₀, u'} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hp_u.1 u)
          rw [Finset.sum_pair (fun h => hu h.symm)] at hle
          exact hle
        linarith [hp_u.2, hbU_eq]
      have h1 := haux_cost qBest act u'
      have h2 : (Δ0 : ℝ) * ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ))) ≤
          (Δ0 : ℝ) * ((q : ℝ) - p_u u' * ((q : ℝ) - (p : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hΔ0R.le
        have hqp_nn : (0 : ℝ) ≤ (q : ℝ) - (p : ℝ) := sub_nonneg.mpr hpqR.le
        linarith [mul_le_mul_of_nonneg_right hpu_le hqp_nn]
      exact le_trans (mul_le_mul_of_nonneg_left
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        hΔ0R.le) (le_trans h2 h1)

private lemma step5_entropy_split_u {ρ : LossTable} {K M1 : ℕ}
    (u₀ : Fin K) (OutSet : Finset ((Fin ρ.X × Fin K) × Fin M1))
    (hOut_eq : OutSet = Finset.univ.filter (fun xuv => xuv.1.2 ≠ u₀))
    (νL : (Fin ρ.X × Fin K) × Fin M1 → ℝ) (hνL : IsProbDist νL)
    (b_U : ℝ) (hbU_pos : 0 < b_U)
    (hbU_eq : b_U = ∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u₀), v))
    (cond_u0 : Fin ρ.X × Fin M1 → ℝ)
    (hcond_eq : cond_u0 = fun xv => νL ((xv.1, u₀), xv.2) / b_U) :
    shannonEntropy νL = binEntropy b_U + b_U * shannonEntropy cond_u0 +
      (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) +
        (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) := by
  have hsum_in : -(∑ xuv ∈ Finset.univ \ OutSet,
      if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) =
      b_U * shannonEntropy cond_u0 - (b_U * log2 b_U) := by
    have hf : Finset.univ \ OutSet =
        Finset.univ.filter (fun xuv : (Fin ρ.X × Fin K) × Fin M1 => xuv.1.2 = u₀) := by
      ext xuv; simp [hOut_eq]
    rw [hf]
    let f : Fin ρ.X × Fin M1 → (Fin ρ.X × Fin K) × Fin M1 := fun xv => ((xv.1, u₀), xv.2)
    have hinj : Function.Injective f := fun a b hab =>
      Prod.ext (congrArg (fun z : (Fin ρ.X × Fin K) × Fin M1 => z.1.1) hab)
        (congrArg (fun z : (Fin ρ.X × Fin K) × Fin M1 => z.2) hab)
    have himg : (Finset.univ : Finset (Fin ρ.X × Fin M1)).image f =
        Finset.univ.filter (fun xuv : (Fin ρ.X × Fin K) × Fin M1 => xuv.1.2 = u₀) := by
      ext ⟨⟨x, u⟩, v⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
      constructor
      · rintro ⟨⟨x', v'⟩, h⟩; exact (congrArg (fun z => z.1.2) h).symm
      · intro hu; exact ⟨(x, v), by subst hu; rfl⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    unfold shannonEntropy
    conv_rhs => rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    have hpt : ∀ xv : Fin ρ.X × Fin M1,
        -(if νL (f xv) = 0 then 0 else νL (f xv) * log2 (νL (f xv))) =
          -(b_U * (if cond_u0 xv = 0 then 0 else cond_u0 xv * log2 (cond_u0 xv))) -
            (νL (f xv) * log2 b_U) := by
      intro xv
      by_cases h0 : νL (f xv) = 0
      · have hc0 : cond_u0 xv = 0 := by simp [hcond_eq, f, h0]
        simp [h0, hc0]
      · have hpos : 0 < νL (f xv) := lt_of_le_of_ne (hνL.1 (f xv)) (Ne.symm h0)
        have hc_eq : cond_u0 xv = νL (f xv) / b_U := by rw [hcond_eq]
        have hc_ne : cond_u0 xv ≠ 0 := by rw [hc_eq]; exact div_ne_zero h0 hbU_pos.ne'
        simp only [h0, hc_ne, ↓reduceIte]
        rw [hc_eq, log2_div_sub hpos hbU_pos]
        field [hbU_pos.ne']
    conv_lhs => rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl (fun xv _ => hpt xv), Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_in_bU : ∑ xv : Fin ρ.X × Fin M1, νL (f xv) = b_U := by
      rw [Fintype.sum_prod_type]; exact hbU_eq.symm
    rw [hsum_in_bU]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsplit_tot := fin_pred_sum_split
    (fun xuv => if νL xuv = 0 then (0 : ℝ) else νL xuv * log2 (νL xuv)) OutSet
  have hsum : binEntropy b_U =
      -(b_U * log2 b_U + (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) := by
    unfold binEntropy shannonEntropy
    rw [Fintype.sum_bool]
    simp [hbU_pos.ne']
  have hbin : binEntropy b_U =
      -(b_U * log2 b_U) - (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U)) := by
    rw [hsum]; ring
  unfold shannonEntropy at hsum_in ⊢
  linarith

private lemma step5_out_entropy_ub {ρ : LossTable} {K M1 : ℕ}
    (OutSet : Finset ((Fin ρ.X × Fin K) × Fin M1))
    (νL : (Fin ρ.X × Fin K) × Fin M1 → ℝ) (hνL : IsProbDist νL)
    (b_U a_out logMt logK logM1 : ℝ)
    (hbU_1 : b_U ≤ 1) (haout_0 : 0 ≤ a_out) (haout_ub : a_out ≤ 1 - b_U)
    (hOut_sum : ∑ xuv ∈ OutSet, νL xuv = 1 - b_U)
    (haout_def : ∀ hne : OutSet.Nonempty, a_out = OutSet.sup' hne νL)
    (hlog_card : log2 (Fintype.card ((Fin ρ.X × Fin K) × Fin M1) : ℝ) =
      logMt + logK + logM1) :
    (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) +
      (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) ≤
      (1 - b_U) + (1 - b_U - a_out) * (logMt + logK + logM1) := by
  by_cases hbU_eq1 : b_U = 1
  · have h1m0 : 1 - b_U = 0 := by linarith
    have hOut0 : ∀ xuv ∈ OutSet, νL xuv = 0 := fun xuv hx => by
      have hle := Finset.single_le_sum (fun y _ => hνL.1 y) hx
      linarith [hOut_sum, hνL.1 xuv]
    have haout0' : a_out = 0 := le_antisymm (by linarith [haout_ub]) haout_0
    have hsum0 : ∑ xuv ∈ OutSet, (if νL xuv = 0 then (0 : ℝ) else νL xuv * log2 (νL xuv)) =
        0 := Finset.sum_eq_zero (fun xuv hx => by simp [hOut0 xuv hx])
    rw [hsum0, h1m0, haout0']
    simp
  · have hbU_lt1 : b_U < 1 := lt_of_le_of_ne hbU_1 hbU_eq1
    have h1mbU_pos : 0 < 1 - b_U := sub_pos.mpr hbU_lt1
    have hOut_ne : OutSet.Nonempty := by
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      rw [hno, Finset.sum_empty] at hOut_sum
      linarith
    let outDist : { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet } → ℝ :=
      fun w => νL w.1 / (1 - b_U)
    have houtDist : IsProbDist outDist := by
      refine ⟨fun w => div_nonneg (hνL.1 w.1) h1mbU_pos.le, ?_⟩
      dsimp [outDist]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv,
        Finset.sum_attach OutSet νL, hOut_sum, div_self h1mbU_pos.ne']
    obtain ⟨wMax, hwMax_mem, hwMax⟩ := Finset.exists_mem_eq_sup' hOut_ne νL
    have haout_eq : a_out = νL wMax := (haout_def hOut_ne).trans hwMax
    have hle_ent := @shannonEntropy_le_one_add_one_sub_max { w // w ∈ OutSet } inferInstance
      ⟨⟨wMax, hwMax_mem⟩⟩ outDist houtDist ⟨wMax, hwMax_mem⟩
    have hcard_le : (Fintype.card { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet } : ℝ) ≤
        (Fintype.card ((Fin ρ.X × Fin K) × Fin M1) : ℝ) := by
      have h1 : Fintype.card { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet } = OutSet.card :=
        Fintype.card_coe OutSet
      have h2 : OutSet.card ≤ Fintype.card ((Fin ρ.X × Fin K) × Fin M1) :=
        Finset.card_le_univ OutSet
      exact_mod_cast (le_trans h1.le h2)
    have hsub_pos : (0 : ℝ) <
        (Fintype.card { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet } : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨wMax, hwMax_mem⟩⟩)
    have hlog_le : log2 (Fintype.card { w // w ∈ OutSet } : ℝ) ≤ logMt + logK + logM1 := by
      rw [← hlog_card]
      exact log2_le_log2 hsub_pos hcard_le
    have h1m_out_nn : 0 ≤ 1 - outDist ⟨wMax, hwMax_mem⟩ :=
      sub_nonneg.mpr (isProbDist_le_one houtDist _)
    have hmul_ent : shannonEntropy outDist ≤
        1 + (1 - a_out / (1 - b_U)) * (logMt + logK + logM1) := by
      have h1 : outDist ⟨wMax, hwMax_mem⟩ = a_out / (1 - b_U) := by rw [haout_eq]
      rw [h1] at hle_ent h1m_out_nn
      exact le_trans hle_ent
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le h1m_out_nn))
    have hrel_ent :
        (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) +
          (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) =
        (1 - b_U) * shannonEntropy outDist := by
      simp only [h1mbU_pos.ne', ↓reduceIte]
      unfold shannonEntropy
      have hpt : ∀ w : { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet },
          (1 - b_U) * (-(if outDist w = 0 then 0 else outDist w * log2 (outDist w))) =
            -(if νL w.1 = 0 then 0 else νL w.1 * log2 (νL w.1)) +
              νL w.1 * log2 (1 - b_U) := by
        intro w
        by_cases hw0 : νL w.1 = 0
        · have ho0 : outDist w = 0 := by simp [outDist, hw0]
          simp [hw0, ho0]
        · have hw_pos : 0 < νL w.1 := lt_of_le_of_ne (hνL.1 w.1) (Ne.symm hw0)
          have ho_eq : outDist w = νL w.1 / (1 - b_U) := rfl
          have ho_ne : outDist w ≠ 0 := by rw [ho_eq]; exact div_ne_zero hw0 h1mbU_pos.ne'
          simp only [hw0, ho_ne, ↓reduceIte]
          rw [ho_eq, log2_div_sub hw_pos h1mbU_pos]
          field [h1mbU_pos.ne']
      have hsum_out :
          (1 - b_U) * (-∑ w : { w // w ∈ OutSet },
              if outDist w = 0 then 0 else outDist w * log2 (outDist w)) =
            ∑ w : { w // w ∈ OutSet },
              (1 - b_U) * (-(if outDist w = 0 then 0 else outDist w * log2 (outDist w))) := by
        conv_lhs => rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      have hs1_sub : (∑ w : { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet },
          if νL w.1 = 0 then 0 else νL w.1 * log2 (νL w.1)) =
          ∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv) :=
        (Finset.sum_subtype OutSet (fun _ => Iff.rfl)
          (fun xuv => if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv))).symm
      have hsum_w : (∑ w : { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet },
          νL w.1 * log2 (1 - b_U)) = (1 - b_U) * log2 (1 - b_U) := by
        have hattach : (∑ w : { w : (Fin ρ.X × Fin K) × Fin M1 // w ∈ OutSet }, νL w.1) =
            ∑ xuv ∈ OutSet, νL xuv :=
          (Finset.sum_subtype OutSet (fun _ => Iff.rfl) νL).symm
        rw [← Finset.sum_mul, hattach, hOut_sum]
      rw [hsum_out, Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib,
        Finset.sum_neg_distrib, hs1_sub, hsum_w]
    rw [hrel_ent]
    have hmul := mul_le_mul_of_nonneg_left hmul_ent h1mbU_pos.le
    have heq_rhs : (1 - b_U) * (1 + (1 - a_out / (1 - b_U)) * (logMt + logK + logM1)) =
        (1 - b_U) + (1 - b_U - a_out) * (logMt + logK + logM1) := by
      field [h1mbU_pos.ne']
    linarith

private lemma step5_u0_entropy_ub2 (ρ : LossTable) {M1 : ℕ} (hM1 : 0 < M1)
    (L_scale logMt logM1 a0 r1_val : ℝ)
    (hlogMt_eq : logMt = log2 (ρ.X : ℝ)) (hlogM1_eq : logM1 = log2 (M1 : ℝ))
    (cond_u0 : Fin ρ.X × Fin M1 → ℝ) (hcond_u0 : IsProbDist cond_u0)
    (xv_max : Fin ρ.X × Fin M1) (ha0_le : a0 ≤ cond_u0 xv_max)
    (ν_tilde : Fin ρ.X → ℝ) (hν_tilde_def : ν_tilde = fun x => ∑ v : Fin M1, cond_u0 (x, v))
    (hν_tilde : IsProbDist ν_tilde)
    (r1_tilde : ℝ → ℝ) (hr1_val_eq : r1_val = r1_tilde (g ρ ν_tilde))
    (hρ_ent : ∀ ν : Fin ρ.X → ℝ, IsProbDist ν →
      shannonEntropy ν ≤ log2 (ρ.X : ℝ) - L_scale * r1_tilde (g ρ ν)) :
    shannonEntropy cond_u0 ≤ 1 + (1 - a0) * logM1 + (logMt - L_scale * r1_val) := by
  have hch := shannonEntropy_chain_rule_ch07 hcond_u0
  dsimp only at hch
  have hmarg_pt : ∀ a : Fin ρ.X, (∑ v : Fin M1, cond_u0 (a, v)) = ν_tilde a :=
    fun a => congrFun hν_tilde_def.symm a
  simp only [hmarg_pt] at hch
  let condV : Fin ρ.X → Fin M1 → ℝ := fun x v =>
    if ν_tilde x = 0 then 0 else cond_u0 (x, v) / ν_tilde x
  have hcondV_sum : ∀ x, ν_tilde x ≠ 0 → ∑ v : Fin M1, condV x v = 1 := fun x hx => by
    dsimp [condV]; simp only [hx, ↓reduceIte]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, congrFun hν_tilde_def.symm x]
    exact div_self hx
  have hV_ub : ∀ x : Fin ρ.X,
      ν_tilde x * shannonEntropy (condV x) ≤
        ν_tilde x + (ν_tilde x - Finset.univ.sup' (fin_univ_nonempty hM1)
          (fun v => cond_u0 (x, v))) * logM1 := by
    intro x
    by_cases hx0 : ν_tilde x = 0
    · have hc0 : ∀ v, cond_u0 (x, v) = 0 := fun v => by
        have hle := Finset.single_le_sum (fun v' _ => hcond_u0.1 (x, v')) (Finset.mem_univ v)
        have hsum_v : ∑ v', cond_u0 (x, v') = ν_tilde x := congrFun hν_tilde_def.symm x
        exact le_antisymm (by linarith) (hcond_u0.1 (x, v))
      have hsup0 :
          Finset.univ.sup' (fin_univ_nonempty hM1) (fun v => cond_u0 (x, v)) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ (fun v _ => (hc0 v).le)) ?_
        have h0 := Finset.le_sup' (fun v => cond_u0 (x, v)) (Finset.mem_univ ⟨0, hM1⟩)
        rw [hc0] at h0; exact h0
      simp [hx0, hsup0, condV]
    · have hx_pos : 0 < ν_tilde x := lt_of_le_of_ne (hν_tilde.1 x) (Ne.symm hx0)
      have hcv_prob : IsProbDist (condV x) :=
        ⟨fun _ => by
          dsimp [condV]; simp only [hx0, ↓reduceIte]
          exact div_nonneg (hcond_u0.1 _) hx_pos.le, hcondV_sum x hx0⟩
      obtain ⟨vMax, _, hvMax⟩ :=
        Finset.exists_mem_eq_sup' (fin_univ_nonempty hM1) (condV x)
      have hle := @shannonEntropy_le_one_add_one_sub_max _ inferInstance ⟨vMax⟩ (condV x)
        hcv_prob vMax
      rw [Fintype.card_fin, ← hlogM1_eq] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hx_pos.le
      have hsup_eq : ν_tilde x * (1 - condV x vMax) =
          ν_tilde x - Finset.univ.sup' (fin_univ_nonempty hM1)
            (fun v => cond_u0 (x, v)) := by
        have hsup1 : Finset.univ.sup' (fin_univ_nonempty hM1) (fun v => cond_u0 (x, v)) =
            ν_tilde x * condV x vMax := by
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le _ _ (fun v _ => ?_)
            have hv_le := Finset.le_sup' (condV x) (Finset.mem_univ v)
            rw [hvMax] at hv_le
            have hmul_v := mul_le_mul_of_nonneg_left hv_le hx_pos.le
            have heq_v : ν_tilde x * condV x v = cond_u0 (x, v) := by
              dsimp [condV]; simp only [hx0, ↓reduceIte]; field [hx0]
            linarith
          · have hv_eq : ν_tilde x * condV x vMax = cond_u0 (x, vMax) := by
              dsimp [condV]; simp only [hx0, ↓reduceIte]; field [hx0]
            rw [hv_eq]
            exact Finset.le_sup' (fun v => cond_u0 (x, v)) (Finset.mem_univ vMax)
        rw [hsup1]; ring
      have heq_r : ν_tilde x * (1 + (1 - condV x vMax) * logM1) =
          ν_tilde x + (ν_tilde x * (1 - condV x vMax)) * logM1 := by ring
      rw [heq_r, hsup_eq] at hmul
      exact hmul
  have hsum_V : ∑ x : Fin ρ.X, ν_tilde x * shannonEntropy (condV x) ≤
      1 + (1 - a0) * logM1 := by
    have h1 := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hV_ub x)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hν_tilde.2] at h1
    have hmax_ge : a0 ≤ ∑ x : Fin ρ.X, Finset.univ.sup' (fin_univ_nonempty hM1)
        (fun v => cond_u0 (x, v)) := by
      have hsingle_x : Finset.univ.sup' (fin_univ_nonempty hM1)
          (fun v => cond_u0 (xv_max.1, v)) ≤
          ∑ x : Fin ρ.X, Finset.univ.sup' (fin_univ_nonempty hM1)
            (fun v => cond_u0 (x, v)) :=
        Finset.single_le_sum (fun x _ => le_trans (hcond_u0.1 (x, ⟨0, hM1⟩))
          (Finset.le_sup' (fun v => cond_u0 (x, v)) (Finset.mem_univ ⟨0, hM1⟩)))
          (Finset.mem_univ xv_max.1)
      have ha0_le' : a0 ≤ Finset.univ.sup' (fin_univ_nonempty hM1)
          (fun v => cond_u0 (xv_max.1, v)) :=
        le_trans ha0_le
          (Finset.le_sup' (fun v => cond_u0 (xv_max.1, v)) (Finset.mem_univ xv_max.2))
      exact le_trans ha0_le' hsingle_x
    have hlogM1_nn : 0 ≤ logM1 := by
      rw [hlogM1_eq]; exact log2_nonneg (by exact_mod_cast (show 1 ≤ M1 from hM1))
    have hmul_M1 : (1 - ∑ x : Fin ρ.X, Finset.univ.sup' (fin_univ_nonempty hM1)
        (fun v => cond_u0 (x, v))) * logM1 ≤ (1 - a0) * logM1 :=
      mul_le_mul_of_nonneg_right (by linarith) hlogM1_nn
    linarith
  have hX_ent := hρ_ent ν_tilde hν_tilde
  rw [← hlogMt_eq, ← hr1_val_eq] at hX_ent
  change shannonEntropy cond_u0 =
    shannonEntropy ν_tilde + ∑ x : Fin ρ.X, ν_tilde x * shannonEntropy (condV x) at hch
  linarith

private lemma step5_caseB_live_lb (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (Δ0 L H : ℚ) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0)
    (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) (d0 : ℚ)
    (L_scale c_K c_M S_star r_eff s_bit : ℝ) (hLs : 0 < L_scale)
    (hcK0 : 0 ≤ c_K) (hcM0 : 0 ≤ c_M) (hS_nn : 0 ≤ S_star)
    (hs_bit_eq : s_bit = S_star * ((q : ℝ) - (p : ℝ)))
    (hcM_eq : c_M = S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) - (1 - r_eff))
    (hS_mid : c_K + c_M + 1 ≤ S_star * (((p : ℝ) + (q : ℝ)) / 2))
    (hS_q : c_K + c_M + 1 ≤ S_star * (q : ℝ))
    (hlog_m : L_scale ≤ log2 (ρ.X : ℝ))
    (hlog_K : c_K * L_scale ≤ log2 (K : ℝ))
    (hlog_M1 : c_M * L_scale ≤ log2 (M1 : ℝ))
    (r1_tilde : ℝ → ℝ)
    (hr1_bounds : ∀ tg, 0 ≤ tg → tg ≤ 1 → 0 ≤ r1_tilde tg ∧ r1_tilde tg ≤ 1)
    (hr1_line : ∀ tg, 0 ≤ tg → tg ≤ 1 → r_eff + s_bit * ((d0 : ℝ) - tg) ≤ r1_tilde tg)
    (hρ_ent : ∀ ν : Fin ρ.X → ℝ, IsProbDist ν →
      shannonEntropy ν ≤ log2 (ρ.X : ℝ) - L_scale * r1_tilde (g ρ ν))
    (ν : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X → ℝ)
    (νL : (Fin ρ.X × Fin K) × Fin M1 → ℝ) (hνL : IsProbDist νL)
    (hH_eq_nu : shannonEntropy ν = shannonEntropy νL)
    (hg_sum_split : ∀ (q0 : Fin ρ.Q)
      (z : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).A),
      ∑ y : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X,
        ν y * ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c y q0 z : ℝ) =
      ∑ xuv : (Fin ρ.X × Fin K) × Fin M1, νL xuv *
        ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c
          (twoScaleLive ρ.X K M1 ρ.A xuv.1.1 xuv.1.2 xuv.2) q0 z : ℝ))
    (liveCard : ℕ) (hLive_card : liveCard = ρ.X * K * M1)
    (hlogLive : log2 (liveCard : ℝ) = log2 (ρ.X : ℝ) + log2 (K : ℝ) + log2 (M1 : ℝ))
    (p_u : Fin K → ℝ) (hp_u : IsProbDist p_u) (u₀ : Fin K)
    (hbU_gt : 1 / 2 < p_u u₀) (hbU_1 : p_u u₀ ≤ 1)
    (hp_u_def : p_u = fun u => ∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u), v))
    (haux_cost : ∀ (q0 : Fin ρ.Q) (act : Fin ρ.A) (u' : Fin K),
      (Δ0 : ℝ) * ((q : ℝ) - p_u u' * ((q : ℝ) - (p : ℝ))) ≤
        ∑ y : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X,
          ν y * ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c y q0
            (twoScaleAux ρ.X K M1 ρ.A act u') : ℝ))
    (hlive_cost : ∀ (q0 : Fin ρ.Q) (x' : Fin ρ.X) (u' : Fin K) (v' : Fin M1),
      (Δ0 : ℝ) * ((q : ℝ) * (1 - νL ((x', u'), v'))) =
        ∑ y : Fin (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).X,
          ν y * ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c y q0
            (twoScaleLive ρ.X K M1 ρ.A x' u' v') : ℝ)) :
    let Tplus := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
    (c_K + c_M + 1) * L_scale - 2 ≤
      log2 (liveCard : ℝ) + (S_star * L_scale / (Δ0 : ℝ)) * g Tplus.toLossTable ν -
        shannonEntropy ν := by
  intro Tplus
  let b_U : ℝ := p_u u₀
  have hbU_0 : 0 ≤ b_U := hp_u.1 u₀
  have hbU_pos : 0 < b_U := by dsimp [b_U]; linarith
  have hsum_u0 : ∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u₀), v) = b_U := by
    dsimp [b_U]; exact (congrFun hp_u_def u₀).symm
  let cond_u0 : Fin ρ.X × Fin M1 → ℝ := fun xv => νL ((xv.1, u₀), xv.2) / b_U
  have hcond_u0 : IsProbDist cond_u0 := by
    refine ⟨fun _ => div_nonneg (hνL.1 _) hbU_pos.le, ?_⟩
    dsimp [cond_u0]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, Fintype.sum_prod_type, hsum_u0,
      div_self hbU_pos.ne']
  obtain ⟨xv_max, _, hxv_max⟩ := Finset.exists_mem_eq_sup'
    (⟨⟨⟨0, ρ.hX⟩, ⟨0, hM1⟩⟩, Finset.mem_univ _⟩ :
      (Finset.univ : Finset (Fin ρ.X × Fin M1)).Nonempty) cond_u0
  let a0 : ℝ := cond_u0 xv_max
  have ha0_0 : 0 ≤ a0 := hcond_u0.1 xv_max
  have ha0_1 : a0 ≤ 1 := isProbDist_le_one hcond_u0 xv_max
  have hcond_le : ∀ xv, cond_u0 xv ≤ a0 := fun xv => by
    dsimp [a0]; rw [← hxv_max]; exact Finset.le_sup' cond_u0 (Finset.mem_univ xv)
  have hνL_in_u0_le : ∀ x v, νL ((x, u₀), v) ≤ a0 * b_U := fun x v => by
    have h1 := hcond_le (x, v)
    dsimp [cond_u0] at h1
    exact (div_le_iff₀ hbU_pos).mp h1
  let OutSet : Finset ((Fin ρ.X × Fin K) × Fin M1) :=
    Finset.univ.filter (fun xuv => xuv.1.2 ≠ u₀)
  let a_out : ℝ := if hne : OutSet.Nonempty then OutSet.sup' hne νL else 0
  have haout_0 : 0 ≤ a_out := by
    dsimp [a_out]
    split_ifs with hne
    · obtain ⟨w, hw⟩ := hne
      exact le_trans (hνL.1 w) (Finset.le_sup' νL hw)
    · exact le_rfl
  have hOut_sum : ∑ xuv ∈ OutSet, νL xuv = 1 - b_U := by
    have hsplit := fin_pred_sum_split νL OutSet
    have hin_sum : ∑ xuv ∈ Finset.univ \ OutSet, νL xuv = b_U := by
      have hf : Finset.univ \ OutSet =
          Finset.univ.filter (fun xuv : (Fin ρ.X × Fin K) × Fin M1 => xuv.1.2 = u₀) := by
        ext xuv; simp [OutSet]
      rw [hf]
      have heq_in : ∑ xuv ∈ Finset.univ.filter (fun xuv : (Fin ρ.X × Fin K) × Fin M1 =>
          xuv.1.2 = u₀), νL xuv =
          ∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u₀), v) := by
        let f : Fin ρ.X × Fin M1 → (Fin ρ.X × Fin K) × Fin M1 := fun xv => ((xv.1, u₀), xv.2)
        have hinj : Function.Injective f := fun a b hab => by
          have h1 := congrArg (fun z : (Fin ρ.X × Fin K) × Fin M1 => z.1.1) hab
          have h2 := congrArg (fun z : (Fin ρ.X × Fin K) × Fin M1 => z.2) hab
          exact Prod.ext h1 h2
        have himg : (Finset.univ : Finset (Fin ρ.X × Fin M1)).image f =
            Finset.univ.filter (fun xuv : (Fin ρ.X × Fin K) × Fin M1 => xuv.1.2 = u₀) := by
          ext ⟨⟨x, u⟩, v⟩
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
          constructor
          · rintro ⟨⟨x', v'⟩, h⟩
            have h2 := congrArg (fun z => z.1.2) h
            exact h2.symm
          · intro hu
            exact ⟨(x, v), by subst hu; rfl⟩
        rw [← himg, Finset.sum_image (fun a _ b _ hab => hinj hab), Fintype.sum_prod_type]
      rw [heq_in, hsum_u0]
    linarith [hνL.2]
  have haout_ub : a_out ≤ 1 - b_U := by
    dsimp [a_out]
    split_ifs with hne
    · refine Finset.sup'_le hne _ (fun w hw => ?_)
      have hle := Finset.single_le_sum (fun x _ => hνL.1 x) hw
      linarith
    · linarith
  have hνL_out_le : ∀ x u v, u ≠ u₀ → νL ((x, u), v) ≤ a_out := fun x u v hu => by
    have hmem : ((x, u), v) ∈ OutSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    have hne : OutSet.Nonempty := ⟨_, hmem⟩
    dsimp [a_out]
    simp only [hne, ↓reduceDIte]
    exact Finset.le_sup' νL hmem
  let ν_tilde : Fin ρ.X → ℝ := fun x => ∑ v : Fin M1, cond_u0 (x, v)
  have hν_tilde : IsProbDist ν_tilde := by
    refine ⟨fun _ => Finset.sum_nonneg (fun _ _ => hcond_u0.1 _), ?_⟩
    dsimp [ν_tilde]
    exact (Fintype.sum_prod_type cond_u0).symm.trans hcond_u0.2
  let tg : ℝ := g ρ ν_tilde
  have htg0 : 0 ≤ tg := g_nonneg ρ hν_tilde.1
  have htg1 : tg ≤ 1 := g_le_one ρ hν_tilde
  let r1_val : ℝ := r1_tilde tg
  have hr1_b := hr1_bounds tg htg0 htg1
  have hr1_l := hr1_line tg htg0 htg1
  have hr1_line_S : c_M + 1 - r1_val ≤ S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * tg) := by
    have heq : S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * tg) =
        (c_M + 1) - (r_eff + s_bit * ((d0 : ℝ) - tg)) := by
      rw [hcM_eq, hs_bit_eq]; ring
    linarith
  have hg_ge : (Δ0 : ℝ) * min ((q : ℝ) * (1 - a0 * b_U))
      (min ((q : ℝ) * (1 - a_out))
        (min ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ)))
          ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) * (1 - tg)))) ≤ g Tplus.toLossTable ν :=
    step5_caseB_hg_ge ρ hbin p q hp hpq Δ0 L H hΔ0 hL_eq hH_eq hL hLH hH2L hH1 K M1 hK hM1
      ν νL hg_sum_split p_u hp_u u₀ b_U hbU_pos rfl hp_u_def haux_cost hlive_cost a0
      hνL_in_u0_le a_out hνL_out_le ν_tilde (fun x => by
        dsimp [ν_tilde, cond_u0]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        field [hbU_pos.ne'])
      hν_tilde.2 tg rfl
  let s_raw : ℝ := S_star * L_scale / (Δ0 : ℝ)
  have hΔ0R : (0 : ℝ) < (Δ0 : ℝ) := Rat.cast_pos.mpr hΔ0
  have hs_raw_nn : 0 ≤ s_raw := div_nonneg (mul_nonneg hS_nn hLs.le) hΔ0R.le
  have hs_g : (S_star * L_scale) * min ((q : ℝ) * (1 - a0 * b_U))
      (min ((q : ℝ) * (1 - a_out))
        (min ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ)))
          ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) * (1 - tg)))) ≤
        s_raw * g Tplus.toLossTable ν := by
    have hmul := mul_le_mul_of_nonneg_left hg_ge hs_raw_nn
    have heq : s_raw * ((Δ0 : ℝ) * min ((q : ℝ) * (1 - a0 * b_U))
        (min ((q : ℝ) * (1 - a_out))
          (min ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ)))
            ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) * (1 - tg))))) =
        (S_star * L_scale) * min ((q : ℝ) * (1 - a0 * b_U))
          (min ((q : ℝ) * (1 - a_out))
            (min ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ)))
              ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) * (1 - tg)))) := by
      dsimp [s_raw]; field [hΔ0R.ne']
    linarith
  let logMt : ℝ := log2 (ρ.X : ℝ)
  let logK : ℝ := log2 (K : ℝ)
  let logM1 : ℝ := log2 (M1 : ℝ)
  have hH_split_u : shannonEntropy νL = binEntropy b_U +
      b_U * shannonEntropy cond_u0 +
      (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) +
        (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) :=
    step5_entropy_split_u u₀ OutSet rfl νL hνL b_U hbU_pos hsum_u0.symm cond_u0 rfl
  have hlog_card_eq : log2 (Fintype.card ((Fin ρ.X × Fin K) × Fin M1) : ℝ) =
      logMt + logK + logM1 := by
    have hcard_eq : (Fintype.card ((Fin ρ.X × Fin K) × Fin M1) : ℝ) =
        (liveCard : ℝ) := by
      rw [hLive_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
    rw [hcard_eq, hlogLive]
  have hH_out_ub :
      (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) +
        (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) ≤
      (1 - b_U) + (1 - b_U - a_out) * (logMt + logK + logM1) :=
    step5_out_entropy_ub OutSet νL hνL b_U a_out logMt logK logM1 hbU_1 haout_0 haout_ub
      hOut_sum (fun hne => by dsimp [a_out]; simp only [hne, ↓reduceDIte]) hlog_card_eq
  have hH_u0_ub1 : shannonEntropy cond_u0 ≤ 1 + (1 - a0) * (logMt + logM1) := by
    have h1 := @shannonEntropy_le_one_add_one_sub_max (Fin ρ.X × Fin M1) inferInstance
      ⟨(⟨0, ρ.hX⟩, ⟨0, hM1⟩)⟩ cond_u0 hcond_u0 xv_max
    have hcard : log2 (Fintype.card (Fin ρ.X × Fin M1) : ℝ) = logMt + logM1 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hcast : ((ρ.X * M1 : ℕ) : ℝ) = (ρ.X : ℝ) * (M1 : ℝ) := by push_cast; rfl
      rw [hcast, log2_mul_add (Nat.cast_pos.mpr ρ.hX) (Nat.cast_pos.mpr hM1)]
    rw [hcard] at h1
    exact h1
  have hH_u0_ub2 : shannonEntropy cond_u0 ≤
      1 + (1 - a0) * logM1 + (logMt - L_scale * r1_val) :=
    step5_u0_entropy_ub2 ρ hM1 L_scale logMt logM1 a0 r1_val rfl rfl
      cond_u0 hcond_u0 xv_max le_rfl ν_tilde rfl hν_tilde r1_tilde rfl hρ_ent
  have hbin_le1 : binEntropy b_U ≤ 1 := (binEntropy_bounds ⟨hbU_0, hbU_1⟩).2
  have hH_ub1 : shannonEntropy ν ≤ 2 + b_U * ((1 - a0) * (logMt + logM1)) +
      (1 - b_U - a_out) * (logMt + logK + logM1) := by
    rw [hH_eq_nu, hH_split_u]
    have hm := mul_le_mul_of_nonneg_left hH_u0_ub1 hbU_pos.le
    linarith
  have hH_ub2 : shannonEntropy ν ≤ 2 + b_U * ((1 - a0) * logM1 + (logMt - L_scale * r1_val)) +
      (1 - b_U - a_out) * (logMt + logK + logM1) := by
    rw [hH_eq_nu, hH_split_u]
    have hm := mul_le_mul_of_nonneg_left hH_u0_ub2 hbU_pos.le
    linarith
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpqR : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  have hS_mid_strong : c_K / 2 + c_M + 1 ≤ S_star * (((p : ℝ) + (q : ℝ)) / 2) := by
    linarith [hcK0, hS_mid]
  have hPhi_nn := step5_caseB_phi_nonneg_symbolic (p : ℝ) (q : ℝ) S_star c_K c_M
    b_U a0 a_out tg r1_val hpR hpqR hcK0 hcM0 hbU_gt.le hbU_1 ha0_0 ha0_1
    haout_0 haout_ub htg0 htg1 hr1_b.2 hS_q hS_mid_strong hr1_line_S
  have hslack := step5_caseB_ceiling_slack_L_scale (p : ℝ) (q : ℝ) S_star c_K c_M
    L_scale logMt logK logM1 b_U a0 a_out tg r1_val
    (min ((q : ℝ) * (1 - a0 * b_U))
      (min ((q : ℝ) * (1 - a_out))
        (min ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ)))
          ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) * (1 - tg)))))
    (shannonEntropy ν) hLs hS_nn hlog_m hlog_K hlog_M1 hbU_pos.le ha0_0 haout_0
    hr1_b.2 le_rfl hH_ub1 hH_ub2
  have hPhi_mul : (c_K + c_M + 1) * L_scale ≤
      (c_K + c_M + 1 + phiExpr (p : ℝ) (q : ℝ) S_star c_K c_M b_U a0 a_out tg r1_val) *
        L_scale := by
    nlinarith
  rw [hlogLive]
  linarith

/-- Step 5 `(21.8)–(21.9)` converse on `T⁺ = buildTwoScaleMetric ρ ...`:
    given ANY binary `ρ` satisfying the 1-letter `(21.5)` entropy-rate lower bound
    `(log2 ρ.X - H(ν̃)) / L_scale ≥ r1_tilde (g ρ ν̃)` with `0 ≤ r1_tilde ≤ 1` and
    `r_eff + s_bit (d_0 - tg) ≤ r1_tilde tg`, every live distribution `ν` satisfies Case A
    (`b_U ≤ 1/2`) or Case B (`b_U > 1/2`) with `Φ ≥ 0`, establishing `(21.9)`:
    `R_J(T⁺, D) / L_scale ≥ (c_K + c_M + 1) - d * S_star - 2 / L_scale`. -/
theorem step5_phi_positivity_and_ceiling_slack (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (Δ0 D L H : ℚ) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0)
    (hD0 : 0 < D) (hDL : D < L) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (d d0 : ℚ) (hd_eq : D = d * Δ0) (_hd0 : 0 < d0) (_hd0_lt : d0 < 1 / 2)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (L_scale c_K c_M S_star r_eff s_bit : ℝ) (hLs : 0 < L_scale)
    (hcK0 : 0 ≤ c_K) (hcM0 : 0 ≤ c_M)
    (hs_bit_eq : s_bit = S_star * ((q : ℝ) - (p : ℝ)))
    (hcM_eq : c_M = S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) - (1 - r_eff))
    (hS_mid : c_K + c_M + 1 ≤ S_star * (((p : ℝ) + (q : ℝ)) / 2))
    (hS_q : c_K + c_M + 1 ≤ S_star * (q : ℝ))
    (hlog_m : L_scale ≤ log2 (ρ.X : ℝ))
    (hlog_K : c_K * L_scale ≤ log2 (K : ℝ))
    (hlog_M1 : c_M * L_scale ≤ log2 (M1 : ℝ))
    (r1_tilde : ℝ → ℝ)
    (hr1_bounds : ∀ tg, 0 ≤ tg → tg ≤ 1 → 0 ≤ r1_tilde tg ∧ r1_tilde tg ≤ 1)
    (hr1_line : ∀ tg, 0 ≤ tg → tg ≤ 1 → r_eff + s_bit * ((d0 : ℝ) - tg) ≤ r1_tilde tg)
    (hρ_ent : ∀ ν : Fin ρ.X → ℝ, IsProbDist ν →
      shannonEntropy ν ≤ log2 (ρ.X : ℝ) - L_scale * r1_tilde (g ρ ν)) :
    have hL : 0 < L := by rw [hL_eq]; exact mul_pos (Nat.cast_pos.mpr hp) hΔ0
    have hLH : L < H := by
      rw [hL_eq, hH_eq]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hpq) hΔ0
    let Tplus := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
    (c_K + c_M + 1) - (d : ℝ) * S_star - 2 / L_scale ≤
      R_J Tplus.toLossTable D hD0.le / L_scale := by
  intro hL hLH Tplus
  have hD_le1 : D ≤ 1 := le_trans hDL.le (le_trans hLH.le hH1)
  have hΔ0R : (0 : ℝ) < (Δ0 : ℝ) := Rat.cast_pos.mpr hΔ0
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpqR : (p : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hpq
  have hq_posR : (0 : ℝ) < (q : ℝ) := lt_trans hpR hpqR
  have hS_nn : 0 ≤ S_star := by nlinarith [hS_q, hq_posR]
  let s_raw : ℝ := S_star * L_scale / (Δ0 : ℝ)
  have hs_raw_nn : 0 ≤ s_raw := div_nonneg (mul_nonneg hS_nn hLs.le) hΔ0R.le
  let liveMap : (Fin ρ.X × Fin K) × Fin M1 → Fin Tplus.X := fun p =>
    twoScaleLive ρ.X K M1 ρ.A p.1.1 p.1.2 p.2
  have hlive_inj : Function.Injective liveMap := by
    intro a b hab
    have h1 := (twoScaleEquiv ρ.X K M1 ρ.A).injective hab
    exact Sum.inl.inj h1
  let LiveSet : Finset (Fin Tplus.X) := Finset.univ.image liveMap
  have hLive_ne : LiveSet.Nonempty :=
    ⟨liveMap ((⟨0, ρ.hX⟩, ⟨0, hK⟩), ⟨0, hM1⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hLive_card : LiveSet.card = ρ.X * K * M1 := by
    rw [Finset.card_image_of_injective _ hlive_inj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  let logMt : ℝ := log2 (ρ.X : ℝ)
  let logK : ℝ := log2 (K : ℝ)
  let logM1 : ℝ := log2 (M1 : ℝ)
  have hlogLive : log2 (LiveSet.card : ℝ) = logMt + logK + logM1 := by
    rw [hLive_card]
    have hcast : ((ρ.X * K * M1 : ℕ) : ℝ) = (ρ.X : ℝ) * (K : ℝ) * (M1 : ℝ) := by
      push_cast; ring
    rw [hcast, log2_mul_add (mul_pos (Nat.cast_pos.mpr ρ.hX) (Nat.cast_pos.mpr hK))
      (Nat.cast_pos.mpr hM1), log2_mul_add (Nat.cast_pos.mpr ρ.hX) (Nat.cast_pos.mpr hK)]
  have hsingle : ∀ ν : Fin Tplus.X → ℝ, IsProbDist ν → (∀ z ∉ LiveSet, ν z = 0) →
      (c_K + c_M + 1) * L_scale - 2 ≤
        log2 (LiveSet.card : ℝ) + s_raw * g Tplus.toLossTable ν - shannonEntropy ν := by
    intro ν hν hsupp
    let νL : (Fin ρ.X × Fin K) × Fin M1 → ℝ := fun xuv => ν (liveMap xuv)
    have hνL_sum : ∑ xuv : (Fin ρ.X × Fin K) × Fin M1, νL xuv = 1 := by
      have h1 := fin_pred_sum_split ν LiveSet
      have hzero : ∑ z ∈ Finset.univ \ LiveSet, ν z = 0 :=
        Finset.sum_eq_zero (fun z hz => hsupp z (Finset.mem_sdiff.mp hz).2)
      rw [hzero, add_zero, hν.2] at h1
      rw [← h1]
      dsimp [LiveSet]
      exact (Finset.sum_image (fun a _ b _ hab => hlive_inj hab)).symm
    have hνL : IsProbDist νL := ⟨fun xuv => hν.1 (liveMap xuv), hνL_sum⟩
    have hH_nu_eq : shannonEntropy ν = shannonEntropy νL := by
      rw [shannonEntropy_restrict_eq LiveSet (fun z hz => by simp [hsupp z hz])]
      unfold shannonEntropy
      congr 1
      let eSub : (Fin ρ.X × Fin K) × Fin M1 ≃ { y : Fin Tplus.X // y ∈ LiveSet } :=
        Equiv.ofBijective (fun xuv => ⟨liveMap xuv, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          ⟨fun a b hab => hlive_inj (congrArg Subtype.val hab),
           fun ⟨y, hy⟩ => by
             obtain ⟨xuv, _, rfl⟩ := Finset.mem_image.mp hy
             exact ⟨xuv, rfl⟩⟩
      exact (Equiv.sum_comp eSub (fun s =>
        if ν s.1 = 0 then (0 : ℝ) else ν s.1 * log2 (ν s.1))).symm
    have hg_sum_split : ∀ (q0 : Fin ρ.Q) (z : Fin Tplus.A),
        ∑ y : Fin Tplus.X, ν y * (Tplus.c y q0 z : ℝ) =
          ∑ xuv : (Fin ρ.X × Fin K) × Fin M1,
            νL xuv * (Tplus.c (liveMap xuv) q0 z : ℝ) := by
      intro q0 z
      have h1 := fin_pred_sum_split (fun y => ν y * (Tplus.c y q0 z : ℝ)) LiveSet
      have hz0 : ∑ y ∈ Finset.univ \ LiveSet, ν y * (Tplus.c y q0 z : ℝ) = 0 :=
        Finset.sum_eq_zero (fun y hy => by
          rw [hsupp y (Finset.mem_sdiff.mp hy).2, zero_mul])
      rw [hz0, add_zero] at h1
      rw [← h1]
      dsimp [LiveSet]
      exact Finset.sum_image (fun a _ b _ hab => hlive_inj hab)
    let p_u : Fin K → ℝ := fun u => ∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u), v)
    have hp_u : IsProbDist p_u := by
      refine ⟨fun u => Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun v _ => hνL.1 _)), ?_⟩
      dsimp [p_u]
      calc
        ∑ u : Fin K, ∑ x : Fin ρ.X, ∑ v : Fin M1, νL ((x, u), v)
            = ∑ x : Fin ρ.X, ∑ u : Fin K, ∑ v : Fin M1, νL ((x, u), v) := Finset.sum_comm
        _ = ∑ xuv : (Fin ρ.X × Fin K) × Fin M1, νL xuv := by
            rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        _ = 1 := hνL.2
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty hK) p_u
    let b_U : ℝ := p_u u₀
    have hbU_0 : 0 ≤ b_U := hp_u.1 u₀
    have hbU_1 : b_U ≤ 1 := isProbDist_le_one hp_u u₀
    have hp_u_le : ∀ u : Fin K, p_u u ≤ b_U := fun u => by
      dsimp [b_U]; rw [← hu₀]; exact Finset.le_sup' p_u (Finset.mem_univ u)
    have haux_cost : ∀ (q0 : Fin ρ.Q) (act : Fin ρ.A) (u' : Fin K),
        (Δ0 : ℝ) * ((q : ℝ) - p_u u' * ((q : ℝ) - (p : ℝ))) ≤
          ∑ y : Fin Tplus.X, ν y *
            (Tplus.c y q0 (twoScaleAux ρ.X K M1 ρ.A act u') : ℝ) := by
      intro q0 act u'
      rw [hg_sum_split q0 (twoScaleAux ρ.X K M1 ρ.A act u')]
      have hterm_ge : ∀ xuv : (Fin ρ.X × Fin K) × Fin M1,
          (if xuv.1.2 = u' then (L : ℝ) else (H : ℝ)) * νL xuv ≤
            νL xuv * (Tplus.c (liveMap xuv) q0 (twoScaleAux ρ.X K M1 ρ.A act u') : ℝ) := by
        intro ⟨⟨x, u⟩, v⟩
        dsimp [liveMap]
        rw [twoScaleMetric_live_aux]
        by_cases hu : u = u'
        · simp only [hu, ↓reduceIte]
          split_ifs with hif
          · linarith
          · have hLH_R : (L : ℝ) ≤ (H : ℝ) := Rat.cast_le.mpr hLH.le
            nlinarith [hνL.1 ((x, u'), v)]
        · simp only [hu, false_and, ↓reduceIte]
          linarith
      have hsum_ge : ∑ xuv : (Fin ρ.X × Fin K) × Fin M1,
          (if xuv.1.2 = u' then (L : ℝ) else (H : ℝ)) * νL xuv =
          (Δ0 : ℝ) * ((q : ℝ) - p_u u' * ((q : ℝ) - (p : ℝ))) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hswap : (∑ x : Fin ρ.X, ∑ u : Fin K, ∑ v : Fin M1,
            (if u = u' then (L : ℝ) else (H : ℝ)) * νL ((x, u), v)) =
            ∑ u : Fin K, (if u = u' then (L : ℝ) else (H : ℝ)) * p_u u := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          dsimp [p_u]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
        rw [hswap]
        have hsplit_u : ∑ u : Fin K, (if u = u' then (L : ℝ) else (H : ℝ)) * p_u u =
            (L : ℝ) * p_u u' + (H : ℝ) * (1 - p_u u') := by
          have hpt : ∀ u : Fin K, (if u = u' then (L : ℝ) else (H : ℝ)) * p_u u =
              (H : ℝ) * p_u u + (if u = u' then ((L : ℝ) - (H : ℝ)) * p_u u else 0) := by
            intro u; split_ifs <;> ring
          rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib, ← Finset.mul_sum,
            hp_u.2]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
        rw [hsplit_u, hL_eq, hH_eq]
        push_cast
        ring
      exact le_trans (le_of_eq hsum_ge.symm)
        (Finset.sum_le_sum (fun xuv _ => hterm_ge xuv))
    have hlive_cost : ∀ (q0 : Fin ρ.Q) (x' : Fin ρ.X) (u' : Fin K) (v' : Fin M1),
        (Δ0 : ℝ) * ((q : ℝ) * (1 - νL ((x', u'), v'))) =
          ∑ y : Fin Tplus.X, ν y *
            (Tplus.c y q0 (twoScaleLive ρ.X K M1 ρ.A x' u' v') : ℝ) := by
      intro q0 x' u' v'
      rw [hg_sum_split q0 (twoScaleLive ρ.X K M1 ρ.A x' u' v')]
      have hterm : ∀ xuv : (Fin ρ.X × Fin K) × Fin M1,
          νL xuv * (Tplus.c (liveMap xuv) q0 (twoScaleLive ρ.X K M1 ρ.A x' u' v') : ℝ) =
            if xuv = ((x', u'), v') then 0 else (H : ℝ) * νL xuv := by
        intro ⟨⟨x, u⟩, v⟩
        dsimp [liveMap]
        rw [twoScaleMetric_live_live]
        by_cases heq : (x, u, v) = (x', u', v')
        · obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp heq
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
          simp
        · have heq2 : ((x, u), v) ≠ ((x', u'), v') := fun h => heq (by
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            have hx : x = x' := congrArg Prod.fst h1
            have hu : u = u' := congrArg Prod.snd h1
            exact Prod.ext hx (Prod.ext hu h2))
          simp [heq, heq2, mul_comm]
      rw [Finset.sum_congr rfl (fun xuv _ => hterm xuv)]
      have hadd : ∑ xuv : (Fin ρ.X × Fin K) × Fin M1,
          ((if xuv = ((x', u'), v') then (0 : ℝ) else (H : ℝ) * νL xuv) +
            (if xuv = ((x', u'), v') then (H : ℝ) * νL xuv else 0)) =
          ∑ xuv : (Fin ρ.X × Fin K) × Fin M1, (H : ℝ) * νL xuv :=
        Finset.sum_congr rfl (fun xuv _ => by split_ifs <;> ring)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hνL.2, mul_one] at hadd
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hadd
      have hsum_eq : (∑ xuv, if xuv = ((x', u'), v') then (0 : ℝ) else (H : ℝ) * νL xuv) =
          (H : ℝ) * (1 - νL ((x', u'), v')) := by linarith
      rw [hsum_eq, hH_eq]
      push_cast
      ring
    by_cases hbU_case : b_U ≤ 1 / 2
    · obtain ⟨xuv_max, _, hxuv_max⟩ := Finset.exists_mem_eq_sup'
        (⟨⟨⟨⟨0, ρ.hX⟩, ⟨0, hK⟩⟩, ⟨0, hM1⟩⟩, Finset.mem_univ _⟩ :
          (Finset.univ : Finset ((Fin ρ.X × Fin K) × Fin M1)).Nonempty) νL
      let a_max : ℝ := νL xuv_max
      have ham0 : 0 ≤ a_max := hνL.1 xuv_max
      have ham1 : a_max ≤ 1 := isProbDist_le_one hνL xuv_max
      have hνL_le : ∀ xuv, νL xuv ≤ a_max := fun xuv => by
        dsimp [a_max]; rw [← hxuv_max]; exact Finset.le_sup' νL (Finset.mem_univ xuv)
      have hH_ub : shannonEntropy ν ≤ 1 + (1 - a_max) * (logMt + logK + logM1) := by
        rw [hH_nu_eq]
        have hle := @shannonEntropy_le_one_add_one_sub_max _ inferInstance ⟨xuv_max⟩
          νL hνL xuv_max
        have hcard_eq : (Fintype.card ((Fin ρ.X × Fin K) × Fin M1) : ℝ) =
            (LiveSet.card : ℝ) := by
          rw [hLive_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_fin]
        rw [hcard_eq, hlogLive] at hle
        exact hle
      let q0 : Fin ρ.Q := ⟨0, ρ.hQ⟩
      have hg_ge : (Δ0 : ℝ) * min ((q : ℝ) * (1 - a_max))
          ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ))) ≤ g Tplus.toLossTable ν := by
        refine le_trans ?_ (Finset.le_sup' (fun q' => h_q Tplus.toLossTable ν q')
          (Finset.mem_univ q0))
        refine Finset.le_inf' (fin_univ_nonempty Tplus.hA) _ (fun z _ => ?_)
        have hz_eq : z = (twoScaleEquiv ρ.X K M1 ρ.A)
            ((twoScaleEquiv ρ.X K M1 ρ.A).symm z) :=
          ((twoScaleEquiv ρ.X K M1 ρ.A).apply_symm_apply z).symm
        cases hsz : (twoScaleEquiv ρ.X K M1 ρ.A).symm z with
        | inl xuv =>
          rcases xuv with ⟨⟨x', u'⟩, v'⟩
          have hz_live : z = twoScaleLive ρ.X K M1 ρ.A x' u' v' := by
            rw [hz_eq, hsz]; rfl
          rw [hz_live, ← hlive_cost q0 x' u' v']
          refine mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) ?_) hΔ0R.le
          exact mul_le_mul_of_nonneg_left (by linarith [hνL_le ((x', u'), v')]) q_posR_nn
        | inr au =>
          rcases au with ⟨act, u'⟩
          have hz_aux : z = twoScaleAux ρ.X K M1 ρ.A act u' := by
            rw [hz_eq, hsz]; rfl
          rw [hz_aux]
          have h1 := haux_cost q0 act u'
          have h2 : (Δ0 : ℝ) * ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ))) ≤
              (Δ0 : ℝ) * ((q : ℝ) - p_u u' * ((q : ℝ) - (p : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hΔ0R.le
            have hqp_nn : (0 : ℝ) ≤ (q : ℝ) - (p : ℝ) := sub_nonneg.mpr hpqR.le
            linarith [mul_le_mul_of_nonneg_right (hp_u_le u') hqp_nn]
          exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hΔ0R.le) (le_trans h2 h1)
      have hs_g : (S_star * L_scale) * min ((q : ℝ) * (1 - a_max))
          ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ))) ≤ s_raw * g Tplus.toLossTable ν := by
        have hmul := mul_le_mul_of_nonneg_left hg_ge hs_raw_nn
        have heq : s_raw * ((Δ0 : ℝ) * min ((q : ℝ) * (1 - a_max))
            ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)))) =
            (S_star * L_scale) * min ((q : ℝ) * (1 - a_max))
              ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ))) := by
          dsimp [s_raw]; field [hΔ0R.ne']
        linarith
      have hcaseA := step5_caseA_symbolic (p : ℝ) (q : ℝ) S_star c_K c_M L_scale
        logMt logK logM1 hpR hpqR hcK0 hcM0 hLs hlog_m hlog_K hlog_M1 hS_mid hS_q
        b_U a_max (min ((q : ℝ) * (1 - a_max)) ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ))))
        (shannonEntropy ν) hbU_0 hbU_case ham0 ham1 le_rfl hH_ub
      rw [hlogLive]
      linarith
    · exact step5_caseB_live_lb ρ hbin p q hp hpq Δ0 L H hΔ0 hL_eq hH_eq hL hLH hH2L hH1
        K M1 hK hM1 d0 L_scale c_K c_M S_star r_eff s_bit hLs hcK0 hcM0 hS_nn hs_bit_eq
        hcM_eq hS_mid hS_q hlog_m hlog_K hlog_M1 r1_tilde hr1_bounds hr1_line hρ_ent ν νL
        hνL hH_nu_eq hg_sum_split LiveSet.card hLive_card hlogLive p_u hp_u u₀
        (not_le.mp hbU_case) hbU_1 rfl haux_cost hlive_cost
  have hgibbs := gibbs_live_subset_rate_lower Tplus.toLossTable LiveSet hLive_ne D hD0.le hD_le1
    s_raw ((c_K + c_M + 1) * L_scale - 2) hs_raw_nn hsingle
  have hs_D : s_raw * (D : ℝ) = (d : ℝ) * S_star * L_scale := by
    dsimp [s_raw]
    rw [hd_eq]
    push_cast
    field [hΔ0R.ne']
  rw [hs_D] at hgibbs
  rw [le_div_iff₀ hLs]
  calc
    ((c_K + c_M + 1) - (d : ℝ) * S_star - 2 / L_scale) * L_scale
        = ((c_K + c_M + 1) * L_scale - 2) - (d : ℝ) * S_star * L_scale := by
          field [hLs.ne']
    _ ≤ R_J Tplus.toLossTable D hD0.le := hgibbs
where
  q_posR_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity

end Step5GibbsConverse

end UMT2
