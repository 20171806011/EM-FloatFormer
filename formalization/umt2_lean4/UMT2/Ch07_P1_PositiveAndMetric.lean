/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch04_ArithmeticHierarchyAndS
public import UMT2.Ch05_BinaryLiftAndTwoPrices
public import UMT2.Ch06_MetricAndBandwidth
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Field

/-!
# UMT-2 Chapter 7: Fixed-Cutpoint vs. Input-Cutpoint Separation Below `L` (§21.5)

Formalizes the flagship §21.5 separation theorem on two-price metric class `M_{L,H}^{metr}`
(`0 < D < L < H < 2 * L`, `H ≤ 1`):
1. Unconditional positive side (no `S`):
   - `one_price_lower_bound_below_L`, `uniform_cloning_slope_divergence`
   - `dedup_questions_preserves_R_J`, `M_star`, `fixed_cutpoint_decidable_below_L`
   - `d_zero_input_cutpoint_decidable`
2. Asymmetric two-scale metric embedding (`(21.6)`) and `(21.5)–(21.9)` algebra:
   - `buildTwoScaleMetric`, `two_scale_metric_is_InMetricClassLH`
   - `step2_exact_quadratic_identity_21_5`, `step3_parameter_consistency`
   - `step4_yes_achievability_21_7`, `step5_phi_positivity_and_ceiling_slack`
   - Conditional on `(hS : BCVIIPromise C)` (via pre-metric `Step2ConvexSource`):
     `step6_yes_no_gap_and_input_completeness_cond`, `input_cut_lt_Sigma01_complete_below_L`,
     `input_cut_ge_Pi01_complete_below_L`, `input_cut_const_error_0prime_hard_below_L`.
3. Explicit excluded boundaries & regression witnesses:
   - `boundary_H_eq_2L_forces_neg_cM`, `nonmetric_zero_offdiag_fixed_cut_hard_note`,
     `witness_check_cutpoint_separation`.
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 0: Shared Logarithm & Entropy Helpers -/

section Helpers

lemma two_rpow_log2_ch07 {y : ℝ} (hy : 0 < y) : (2 : ℝ) ^ log2 y = y := by
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    Real.exp_log hy]

private lemma log2_lt_log2_ch07 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

private lemma nat_le_two_pow_log_bound (x : ℕ) (hx : 0 < x) :
    x ≤ 2 ^ Nat.ceil (log2 (x : ℝ)) := by
  have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hceil : log2 (x : ℝ) ≤ (Nat.ceil (log2 (x : ℝ)) : ℝ) := Nat.le_ceil _
  have hpow : (x : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (log2 (x : ℝ)) : ℝ) := by
    calc
      (x : ℝ) = (2 : ℝ) ^ log2 (x : ℝ) := (two_rpow_log2_ch07 hxR).symm
      _ ≤ (2 : ℝ) ^ (Nat.ceil (log2 (x : ℝ)) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
  have hcast : ((2 ^ Nat.ceil (log2 (x : ℝ)) : ℕ) : ℝ) =
      (2 : ℝ) ^ (Nat.ceil (log2 (x : ℝ)) : ℝ) := by
    rw [Real.rpow_natCast]
    push_cast
    rfl
  rw [← hcast] at hpow
  exact_mod_cast hpow

lemma fin_pred_sum_split {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (S : Finset α) :
    (∑ x ∈ S, p x) + (∑ x ∈ Finset.univ \ S, p x) = ∑ x : α, p x := by
  have hdisj : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
  have hunion : S ∪ (Finset.univ \ S) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ S)
  rw [← Finset.sum_union hdisj, hunion]

end Helpers

/-! ## Section 1: Unconditional Positive Side Below `L` (No `S`) -/

section UnconditionalPositive

/-- Universal two-price metric lower bound below `L` (§21.1, §21.5), plus the exact
    Hamming rate lower bound for `2 ≤ T.X`. -/
theorem one_price_lower_bound_below_L (T : MetricLossTable) (L H : ℚ)
    (hLH : InMetricClassLH L H T) (D : ℚ) (hD0 : 0 ≤ D) (hDL : D < L) :
    (1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1 ≤ R_J T.toLossTable D hD0 ∧
    (2 ≤ T.X →
      (1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1 ≤
        hammingRateFormula T.X ((D : ℝ) / (L : ℝ))) := by
  have hL_pos : 0 < L := hLH.1
  have hδ0 : 0 ≤ (D : ℝ) / (L : ℝ) :=
    div_nonneg (Rat.cast_nonneg.mpr hD0) (Rat.cast_pos.mpr hL_pos).le
  have hδ1 : (D : ℝ) / (L : ℝ) < 1 :=
    (div_lt_one (Rat.cast_pos.mpr hL_pos)).mpr (Rat.cast_lt.mpr hDL)
  exact ⟨one_price_metric_lower_bound T L H hLH D hD0 hDL,
    fun hM => one_price_hamming_lower_bound_ineq T.X hM hδ0 hδ1⟩

private lemma metric_entry_le_min_H_one (T : MetricLossTable) (L H : ℚ)
    (hLH : InMetricClassLH L H T) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    (T.c x q a : ℝ) ≤ min (H : ℝ) 1 := by
  have hle1 : (T.c x q a : ℝ) ≤ 1 := by exact_mod_cast (T.h_bounds x q a).2
  have hleH : (T.c x q a : ℝ) ≤ (H : ℝ) := by
    by_cases hxa : x.1 = a.1
    · have ha_eq : a = ⟨x.1, Nat.lt_of_lt_of_eq x.2 T.eq_dim.symm⟩ := Fin.ext hxa.symm
      rw [ha_eq, T.diag_zero]
      have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast lt_trans hLH.1 hLH.2.1
      simp [hH_pos.le]
    · let y : Fin T.X := ⟨a.1, Nat.lt_of_lt_of_eq a.2 T.eq_dim⟩
      have ha_eq : a = ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ := Fin.ext rfl
      rw [ha_eq]
      rcases hLH.2.2.2 x y q hxa with hL_eq | hH_eq
      · rw [hL_eq]; exact_mod_cast hLH.2.1.le
      · rw [hH_eq]
  exact le_min hleH hle1

private lemma metric_g_le_min_H_one (T : MetricLossTable) (L H : ℚ)
    (hLH : InMetricClassLH L H T) {p : Fin T.X → ℝ} (hp : IsProbDist p) :
    g T.toLossTable p ≤ min (H : ℝ) 1 := by
  refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
  let a0 : Fin T.A := ⟨0, T.hA⟩
  refine le_trans (Finset.inf'_le _ (Finset.mem_univ a0)) ?_
  calc
    ∑ x : Fin T.X, p x * (T.c x q a0 : ℝ)
        ≤ ∑ x : Fin T.X, p x * min (H : ℝ) 1 :=
          Finset.sum_le_sum (fun x _ =>
            mul_le_mul_of_nonneg_left (metric_entry_le_min_H_one T L H hLH x q a0) (hp.1 x))
    _ = min (H : ℝ) 1 := by rw [← Finset.sum_mul, hp.2, one_mul]

private lemma metric_C_b_le_mul_H (T : MetricLossTable) (L H : ℚ)
    (hLH : InMetricClassLH L H T) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    C_b T.toLossTable b s ≤ s * (b.1 : ℝ) * (H : ℝ) := by
  have hmin_nn : 0 ≤ min (H : ℝ) 1 := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast lt_trans hLH.1 hLH.2.1
    exact le_min hH_pos.le zero_le_one
  have hmin_le1 : min (H : ℝ) 1 ≤ 1 := min_le_right _ _
  have hmin_leH : min (H : ℝ) 1 ≤ (H : ℝ) := min_le_left _ _
  let lH : Word T.X b.1 → ℝ := fun _ => (b.1 : ℝ) * min (H : ℝ) 1
  have hlH : IsUpperVector T.toLossTable b lH := by
    refine ⟨fun _ => mul_nonneg (Nat.cast_nonneg _) hmin_nn, fun _ => ?_, fun μ hμ => ?_⟩
    · calc
        (b.1 : ℝ) * min (H : ℝ) 1 ≤ (b.1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hmin_le1 (Nat.cast_nonneg _)
        _ = (b.1 : ℝ) := mul_one _
    · calc
        ∑ i : Fin b.1, g T.toLossTable (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
            ≤ ∑ _i : Fin b.1, min (H : ℝ) 1 :=
              Finset.sum_le_sum (fun i _ =>
                metric_g_le_min_H_one T L H hLH (marginal_isProbDist hμ i))
        _ = (b.1 : ℝ) * min (H : ℝ) 1 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = ∑ u : Word T.X b.1, μ u * lH u := by
              dsimp [lH]
              rw [← Finset.sum_mul, hμ.2, one_mul]
  have hbdd_outer : BddBelow { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
      v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T.toLossTable b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } } := by
    refine ⟨0, ?_⟩
    rintro v ⟨P, hP, rfl⟩
    refine le_csSup_of_le ⟨1, ?_⟩ ⟨fun _ => (b.1 : ℝ), const_upperVector T.toLossTable b, rfl⟩ ?_
    · rintro w ⟨l, hl, rfl⟩
      calc
        ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u)
            ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
        _ = 1 := by simpa using hP.2
    · exact Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))
  have hV_ge : (2 : ℝ) ^ (-s * ((b.1 : ℝ) * min (H : ℝ) 1)) ≤ V_b T.toLossTable b s := by
    unfold V_b
    refine le_csInf ⟨_, _, isProbDist_dirac (word_nonempty T.toLossTable b).some, rfl⟩ ?_
    rintro v ⟨P, hP, rfl⟩
    have hbdd_in : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T.toLossTable b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩
      rintro w ⟨l, hl, rfl⟩
      calc
        ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u)
            ≤ ∑ u : Word T.X b.1, P u * 1 := Finset.sum_le_sum (fun u _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
        _ = 1 := by simpa using hP.2
    have heq : (2 : ℝ) ^ (-s * ((b.1 : ℝ) * min (H : ℝ) 1)) =
        ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * lH u) := by
      dsimp [lH]
      rw [← Finset.sum_mul, hP.2, one_mul]
    rw [heq]
    exact le_csSup hbdd_in ⟨lH, hlH, rfl⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-s * ((b.1 : ℝ) * min (H : ℝ) 1)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hlog := log2_le_log2 hpow_pos hV_ge
  rw [log2_two_rpow] at hlog
  have hCb_le : C_b T.toLossTable b s ≤ s * (b.1 : ℝ) * min (H : ℝ) 1 := by
    unfold C_b
    linarith
  have hmin_mul : s * (b.1 : ℝ) * min (H : ℝ) 1 ≤ s * (b.1 : ℝ) * (H : ℝ) :=
    mul_le_mul_of_nonneg_left hmin_leH (mul_nonneg hs (Nat.cast_nonneg _))
  exact le_trans hCb_le hmin_mul

/-- Why uniform cloning fails below `L`: every optimizing slope `s*` at budget `D < L`
    satisfies `s* ≥ ((1 - D/L) log2 |X| - 1) / (H - D)`, hence diverges to `∞` as `|X| → ∞`,
    forcing `2 ^ (-s* * (H - L)) → 0` unconditionally. -/
theorem uniform_cloning_slope_divergence (L H D : ℚ) (hD0 : 0 ≤ D) (hDL : D < L) (hLH : L < H) :
    (∀ (T : MetricLossTable) (_hT : InMetricClassLH L H T) (b : ℕ+) (sStar : ℝ) (_hs0 : 0 ≤ sStar),
      R_J T.toLossTable D hD0 ≤
        (C_b T.toLossTable b sStar - sStar * (b.1 : ℝ) * (D : ℝ)) / (b.1 : ℝ) →
      ((1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1) / ((H : ℝ) - (D : ℝ)) ≤ sStar) ∧
    (∀ (B : ℝ) (ε : ℝ), 0 < ε → ∃ X₀ : ℕ,
      ∀ (T : MetricLossTable) (_hT : InMetricClassLH L H T) (b : ℕ+) (sStar : ℝ) (_hs0 : 0 ≤ sStar),
        X₀ ≤ T.X →
        R_J T.toLossTable D hD0 ≤
          (C_b T.toLossTable b sStar - sStar * (b.1 : ℝ) * (D : ℝ)) / (b.1 : ℝ) →
        B ≤ sStar ∧ (2 : ℝ) ^ (-sStar * ((H : ℝ) - (L : ℝ))) < ε) := by
  have hL_pos : 0 < L := lt_of_le_of_lt hD0 hDL
  have hHL_posR : (0 : ℝ) < (H : ℝ) - (L : ℝ) := by exact_mod_cast sub_pos.mpr hLH
  have hHD_posR : (0 : ℝ) < (H : ℝ) - (D : ℝ) := by
    exact_mod_cast sub_pos.mpr (lt_trans hDL hLH)
  have h1d_posR : (0 : ℝ) < 1 - (D : ℝ) / (L : ℝ) := by
    have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hdiv : (D : ℝ) / (L : ℝ) < 1 := (div_lt_one hL_posR).mpr (Rat.cast_lt.mpr hDL)
    linarith
  have hpoint : ∀ (T : MetricLossTable) (hT : InMetricClassLH L H T) (b : ℕ+) (sStar : ℝ),
      0 ≤ sStar →
      R_J T.toLossTable D hD0 ≤
        (C_b T.toLossTable b sStar - sStar * (b.1 : ℝ) * (D : ℝ)) / (b.1 : ℝ) →
      ((1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1) / ((H : ℝ) - (D : ℝ)) ≤ sStar := by
    intro T hT b sStar hs0 hopt
    have hlb := one_price_metric_lower_bound T L H hT D hD0 hDL
    have hCb := metric_C_b_le_mul_H T L H hT b hs0
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hdiv_le : (C_b T.toLossTable b sStar - sStar * (b.1 : ℝ) * (D : ℝ)) / (b.1 : ℝ) ≤
        sStar * ((H : ℝ) - (D : ℝ)) := by
      rw [div_le_iff₀ hb_pos]
      have heq : sStar * ((H : ℝ) - (D : ℝ)) * (b.1 : ℝ) =
          sStar * (b.1 : ℝ) * (H : ℝ) - sStar * (b.1 : ℝ) * (D : ℝ) := by ring
      linarith
    have hcomb : (1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1 ≤ sStar * ((H : ℝ) - (D : ℝ)) :=
      le_trans hlb (le_trans hopt hdiv_le)
    exact (div_le_iff₀ hHD_posR).mpr hcomb
  refine ⟨hpoint, fun B ε hε => ?_⟩
  let M_target : ℝ := max B ((-log2 ε + 1) / ((H : ℝ) - (L : ℝ)))
  let k_exp : ℕ := Nat.ceil (max 0 ((M_target * ((H : ℝ) - (D : ℝ)) + 1) /
    (1 - (D : ℝ) / (L : ℝ)))) + 1
  refine ⟨2 ^ k_exp, fun T hT b sStar hs0 hX hopt => ?_⟩
  have hs_lb := hpoint T hT b sStar hs0 hopt
  have hk_gt : (M_target * ((H : ℝ) - (D : ℝ)) + 1) / (1 - (D : ℝ) / (L : ℝ)) ≤
      (k_exp : ℝ) := by
    have hceil : max 0 ((M_target * ((H : ℝ) - (D : ℝ)) + 1) / (1 - (D : ℝ) / (L : ℝ))) ≤
        (Nat.ceil (max 0 ((M_target * ((H : ℝ) - (D : ℝ)) + 1) /
          (1 - (D : ℝ) / (L : ℝ)))) : ℝ) := Nat.le_ceil _
    have hk_eq : (k_exp : ℝ) =
        (Nat.ceil (max 0 ((M_target * ((H : ℝ) - (D : ℝ)) + 1) /
          (1 - (D : ℝ) / (L : ℝ)))) : ℝ) + 1 := by
      dsimp [k_exp]; push_cast; rfl
    linarith [le_max_right 0 ((M_target * ((H : ℝ) - (D : ℝ)) + 1) / (1 - (D : ℝ) / (L : ℝ)))]
  have hlogX_ge : (k_exp : ℝ) ≤ log2 (T.X : ℝ) := by
    have hpowR : ((2 : ℝ) ^ k_exp) ≤ (T.X : ℝ) := by exact_mod_cast hX
    have hlog := log2_le_log2 (pow_pos (by norm_num) k_exp) hpowR
    rwa [log2_pow_eq (by norm_num) k_exp, log2_two, mul_one] at hlog
  have hM_le_s : M_target ≤ sStar := by
    have h1 : M_target * ((H : ℝ) - (D : ℝ)) + 1 ≤
        (1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) := by
      have h2 := le_trans hk_gt hlogX_ge
      have h3 := (div_le_iff₀ h1d_posR).mp h2
      linarith
    have h2 : M_target ≤ ((1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1) / ((H : ℝ) - (D : ℝ)) :=
      (le_div_iff₀ hHD_posR).mpr (by linarith)
    exact le_trans h2 hs_lb
  have hB_le : B ≤ sStar := le_trans (le_max_left _ _) hM_le_s
  have hlog_eps : (-log2 ε + 1) / ((H : ℝ) - (L : ℝ)) ≤ sStar :=
    le_trans (le_max_right _ _) hM_le_s
  have hexp_lt : -sStar * ((H : ℝ) - (L : ℝ)) < log2 ε := by
    have hmul := (div_le_iff₀ hHL_posR).mp hlog_eps
    linarith
  have hrpow_lt : (2 : ℝ) ^ (-sStar * ((H : ℝ) - (L : ℝ))) < (2 : ℝ) ^ log2 ε :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
  rw [two_rpow_log2_ch07 hε] at hrpow_lt
  exact ⟨hB_le, hrpow_lt⟩

/-- Two loss tables have the same question-slice set when their `X, A` dimensions agree
    and every question slice of one appears in the other. -/
def SameQuestionSet (T₁ T₂ : LossTable) : Prop :=
  ∃ (hX : T₁.X = T₂.X) (hA : T₁.A = T₂.A),
    (∀ q₁ : Fin T₁.Q, ∃ q₂ : Fin T₂.Q, ∀ (x : Fin T₁.X) (a : Fin T₁.A),
      T₁.c x q₁ a = T₂.c ⟨x.1, hX ▸ x.2⟩ q₂ ⟨a.1, hA ▸ a.2⟩) ∧
    (∀ q₂ : Fin T₂.Q, ∃ q₁ : Fin T₁.Q, ∀ (x : Fin T₂.X) (a : Fin T₂.A),
      T₂.c x q₂ a = T₁.c ⟨x.1, hX.symm ▸ x.2⟩ q₁ ⟨a.1, hA.symm ▸ a.2⟩)

lemma same_question_set_preserves_g {T₁ T₂ : LossTable} (h : SameQuestionSet T₁ T₂)
    (p : Fin T₁.X → ℝ) :
    g T₁ p = g T₂ (fun x => p ⟨x.1, h.1.symm ▸ x.2⟩) := by
  rcases h with ⟨hX, hA, h12, h21⟩
  let p₂ : Fin T₂.X → ℝ := fun x => p ⟨x.1, hX.symm ▸ x.2⟩
  let eX : Fin T₁.X ≃ Fin T₂.X :=
    { toFun := fun x => ⟨x.1, hX ▸ x.2⟩
      invFun := fun x => ⟨x.1, hX.symm ▸ x.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  let eA : Fin T₁.A ≃ Fin T₂.A :=
    { toFun := fun a => ⟨a.1, hA ▸ a.2⟩
      invFun := fun a => ⟨a.1, hA.symm ▸ a.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (fin_univ_nonempty T₁.hQ) _ (fun q₁ _ => ?_)
    obtain ⟨q₂, hq⟩ := h12 q₁
    have hq_eq : h_q T₁ p q₁ = h_q T₂ p₂ q₂ := by
      unfold h_q
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' (fin_univ_nonempty T₂.hA) _ (fun a₂ _ => ?_)
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ (eA.symm a₂))) ?_
        rw [← Equiv.sum_comp eX.symm]
        refine le_of_eq (Finset.sum_congr rfl (fun x₂ _ => ?_))
        have hcost := hq (eX.symm x₂) (eA.symm a₂)
        have hx1 : (⟨(eX.symm x₂).1, Nat.lt_of_lt_of_eq (eX.symm x₂).2 hX⟩ : Fin T₂.X) = x₂ :=
          Fin.ext rfl
        have ha1 : (⟨(eA.symm a₂).1, Nat.lt_of_lt_of_eq (eA.symm a₂).2 hA⟩ : Fin T₂.A) = a₂ :=
          Fin.ext rfl
        rw [hx1, ha1] at hcost
        rw [hcost]; rfl
      · refine Finset.le_inf' (fin_univ_nonempty T₁.hA) _ (fun a₁ _ => ?_)
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ (eA a₁))) ?_
        rw [← Equiv.sum_comp eX]
        refine le_of_eq (Finset.sum_congr rfl (fun x₁ _ => ?_))
        have hcost := hq x₁ a₁
        rw [hcost]
        rfl
    rw [hq_eq]
    exact Finset.le_sup' (fun q => h_q T₂ p₂ q) (Finset.mem_univ q₂)
  · refine Finset.sup'_le (fin_univ_nonempty T₂.hQ) _ (fun q₂ _ => ?_)
    obtain ⟨q₁, hq⟩ := h21 q₂
    have hq_eq : h_q T₂ p₂ q₂ = h_q T₁ p q₁ := by
      unfold h_q
      refine le_antisymm ?_ ?_
      · refine Finset.le_inf' (fin_univ_nonempty T₁.hA) _ (fun a₁ _ => ?_)
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ (eA a₁))) ?_
        rw [← Equiv.sum_comp eX]
        refine le_of_eq (Finset.sum_congr rfl (fun x₁ _ => ?_))
        have hcost := hq (eX x₁) (eA a₁)
        have hx1 : (⟨(eX x₁).1, Nat.lt_of_lt_of_eq (eX x₁).2 hX.symm⟩ : Fin T₁.X) = x₁ :=
          Fin.ext rfl
        have ha1 : (⟨(eA a₁).1, Nat.lt_of_lt_of_eq (eA a₁).2 hA.symm⟩ : Fin T₁.A) = a₁ :=
          Fin.ext rfl
        rw [hx1, ha1] at hcost
        rw [hcost]
        rfl
      · refine Finset.le_inf' (fin_univ_nonempty T₂.hA) _ (fun a₂ _ => ?_)
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ (eA.symm a₂))) ?_
        rw [← Equiv.sum_comp eX.symm]
        refine le_of_eq (Finset.sum_congr rfl (fun x₂ _ => ?_))
        have hcost := hq x₂ a₂
        rw [hcost]
        rfl
    rw [hq_eq]
    exact Finset.le_sup' (fun q => h_q T₁ p q) (Finset.mem_univ q₁)

private lemma same_question_set_K_J_le {T₁ T₂ : LossTable} (h : SameQuestionSet T₁ T₂)
    (b : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    K_J T₂ b D hD0 ≤ K_J T₁ b D hD0 := by
  classical
  rcases h with ⟨hX, hA, _, h21⟩
  let eX : Fin T₁.X ≃ Fin T₂.X :=
    { toFun := fun x => ⟨x.1, hX ▸ x.2⟩
      invFun := fun x => ⟨x.1, hX.symm ▸ x.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  let eA : Fin T₁.A ≃ Fin T₂.A :=
    { toFun := fun a => ⟨a.1, hA ▸ a.2⟩
      invFun := fun a => ⟨a.1, hA.symm ▸ a.2⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Fin.ext rfl }
  let eW : Word T₁.X b.1 ≃ Word T₂.X b.1 :=
    { toFun := fun w i => eX (w i)
      invFun := fun w i => eX.symm (w i)
      left_inv := fun _ => funext (fun _ => Fin.ext rfl)
      right_inv := fun _ => funext (fun _ => Fin.ext rfl) }
  obtain ⟨hKle, hK1, cov₁, hcov₁, hfeas₁⟩ := K_J_spec T₁ b D hD0
  have hcov₂ : HasJCoverSize T₂ b D (K_J T₁ b D hD0) := by
    refine ⟨hK1, fun k => (cov₁ k).image eW, fun u => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := hcov₁ (eW.symm u)
      exact ⟨k, Finset.mem_image.mpr ⟨eW.symm u, hk, eW.apply_symm_apply u⟩⟩
    · obtain ⟨dec₁, hdec₁⟩ := hfeas₁ k
      let pickQ : Fin T₂.Q → Fin T₁.Q := fun q₂ => (h21 q₂).choose
      let dec₂ : JDecoder T₂ b.1 := fun q₂ i =>
        { probs := fun a₂ => (dec₁ (fun j => pickQ (q₂ j)) i).probs (eA.symm a₂)
          nonneg := fun a₂ => (dec₁ _ i).nonneg _
          sum_one := by
            have h1 : (∑ a₂ : Fin T₂.A, (dec₁ (fun j => pickQ (q₂ j)) i).probs (eA.symm a₂)) =
                ∑ a₁ : Fin T₁.A, (dec₁ (fun j => pickQ (q₂ j)) i).probs a₁ :=
              Equiv.sum_comp eA.symm (fun a₁ => (dec₁ (fun j => pickQ (q₂ j)) i).probs a₁)
            exact h1.trans (dec₁ _ i).sum_one }
      refine ⟨dec₂, fun x₂ hx₂ q₂ => ?_⟩
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx₂
      have hbd := hdec₁ x₁ hx₁ (fun j => pickQ (q₂ j))
      have hsum_eq :
          (∑ i : Fin b.1, ∑ a₂ : Fin T₂.A,
            (dec₂ q₂ i).probs a₂ * (T₂.c (eW x₁ i) (q₂ i) a₂ : ℝ)) =
          ∑ i : Fin b.1, ∑ a₁ : Fin T₁.A,
            (dec₁ (fun j => pickQ (q₂ j)) i).probs a₁ *
              (T₁.c (x₁ i) (pickQ (q₂ i)) a₁ : ℝ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Equiv.sum_comp eA]
        refine Finset.sum_congr rfl (fun a₁ _ => ?_)
        dsimp [dec₂]
        have hcost := (h21 (q₂ i)).choose_spec (eW x₁ i) (eA a₁)
        have he1 : (⟨(eW x₁ i).1, Nat.lt_of_lt_of_eq (eW x₁ i).2 hX.symm⟩ : Fin T₁.X) = x₁ i :=
          Fin.ext rfl
        have he2 : (⟨(eA a₁).1, Nat.lt_of_lt_of_eq (eA a₁).2 hA.symm⟩ : Fin T₁.A) = a₁ :=
          Fin.ext rfl
        rw [he1, he2] at hcost
        change (dec₁ (fun j => pickQ (q₂ j)) i).probs a₁ * (T₂.c (eW x₁ i) (q₂ i) (eA a₁) : ℝ) = _
        rw [hcost]
      rw [hsum_eq]
      exact hbd
  have hpow₂ : K_J T₁ b D hD0 ≤ T₂.X ^ b.1 := by rw [← hX]; exact hKle
  exact Nat.find_min' (exists_exact_J_cover T₂ b D hD0) ⟨hpow₂, hcov₂⟩

lemma same_question_set_symm {T₁ T₂ : LossTable} (h : SameQuestionSet T₁ T₂) :
    SameQuestionSet T₂ T₁ := by
  rcases h with ⟨hX, hA, h12, h21⟩
  exact ⟨hX.symm, hA.symm, h21, h12⟩

lemma same_question_set_preserves_K_J {T₁ T₂ : LossTable} (h : SameQuestionSet T₁ T₂)
    (b : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    K_J T₁ b D hD0 = K_J T₂ b D hD0 :=
  le_antisymm
    (same_question_set_K_J_le (same_question_set_symm h) b D hD0)
    (same_question_set_K_J_le h b D hD0)

lemma same_question_set_preserves_R_J {T₁ T₂ : LossTable} (h : SameQuestionSet T₁ T₂)
    (D : ℚ) (hD0 : 0 ≤ D) :
    R_J T₁ D hD0 = R_J T₂ D hD0 := by
  unfold R_J
  congr 1
  ext b
  rw [same_question_set_preserves_K_J h b D hD0]

/-- Canonical deduplicated list of distinct question indices of `T`. -/
def dedupQuestionIdxs (T : LossTable) : List (Fin T.Q) :=
  (List.finRange T.Q).filter (fun q =>
    decide (∀ q' : Fin T.Q, q'.1 < q.1 → ∃ x a, T.c x q' a ≠ T.c x q a))

lemma dedupQuestionIdxs_nonempty (T : LossTable) : 0 < (dedupQuestionIdxs T).length := by
  have hmem : (⟨0, T.hQ⟩ : Fin T.Q) ∈ dedupQuestionIdxs T := by
    unfold dedupQuestionIdxs
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, ?_⟩
    simp
  exact List.length_pos_of_mem hmem

/-- Loss table obtained from `T` by removing duplicate question rows. -/
def dedupQuestions (T : LossTable) : LossTable where
  X := T.X
  Q := (dedupQuestionIdxs T).length
  A := T.A
  hX := T.hX
  hQ := dedupQuestionIdxs_nonempty T
  hA := T.hA
  c := fun x q a => T.c x ((dedupQuestionIdxs T)[q.1]'q.2) a
  h_bounds := fun x _ a => T.h_bounds x _ a
  h_row_min := fun x _ => T.h_row_min x _

/-- Deduplicating identical question rows preserves `g`, `K_J`, and `R_J`. -/
theorem dedup_questions_preserves_R_J (T : LossTable) :
    SameQuestionSet T (dedupQuestions T) ∧
    (∀ p : Fin T.X → ℝ, g T p = g (dedupQuestions T) p) ∧
    (∀ (b : ℕ+) (D : ℚ) (hD0 : 0 ≤ D),
      K_J T b D hD0 = K_J (dedupQuestions T) b D hD0) ∧
    (∀ (D : ℚ) (hD0 : 0 ≤ D), R_J T D hD0 = R_J (dedupQuestions T) D hD0) := by
  have hsame : SameQuestionSet T (dedupQuestions T) := by
    refine ⟨rfl, rfl, fun q₁ => ?_, fun q₂ => ⟨(dedupQuestionIdxs T)[q₂.1]'q₂.2, fun _ _ => rfl⟩⟩
    classical
    have hex : ∃ n : ℕ, ∃ hn : n < T.Q,
        ∀ x a, T.c x ⟨n, hn⟩ a = T.c x q₁ a := ⟨q₁.1, q₁.2, fun _ _ => rfl⟩
    let n₀ : ℕ := Nat.find hex
    have hn₀_spec := Nat.find_spec hex
    obtain ⟨hn₀, hq₀⟩ := hn₀_spec
    let q₀ : Fin T.Q := ⟨n₀, hn₀⟩
    have hmem : q₀ ∈ dedupQuestionIdxs T := by
      unfold dedupQuestionIdxs
      rw [List.mem_filter]
      refine ⟨List.mem_finRange q₀, decide_eq_true (fun q' hq' => ?_)⟩
      by_contra hnot
      have hsame_q : ∀ x a, T.c x q' a = T.c x q₁ a := by
        intro x a
        have h1 : T.c x q' a = T.c x q₀ a := by
          by_contra hne
          exact hnot ⟨x, a, hne⟩
        exact h1.trans (hq₀ x a)
      have hmin := Nat.find_min hex (show q'.1 < n₀ from hq')
      exact hmin ⟨q'.2, hsame_q⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨idx, hidx_lt⟩, fun x a => ?_⟩
    change T.c x q₁ a = T.c x ((dedupQuestionIdxs T)[idx]'hidx_lt) a
    rw [hidx_eq]
    exact (hq₀ x a).symm
  refine ⟨hsame, fun p => same_question_set_preserves_g hsame p,
    fun b D hD0 => same_question_set_preserves_K_J hsame b D hD0,
    fun D hD0 => same_question_set_preserves_R_J hsame D hD0⟩

/-- Explicit computable alphabet cutoff `M_*(r, D, L) = 2^(⌈(r+1)/(1 - D/L)⌉ + 1)` (§21.5). -/
def M_star (r D L : ℚ) : ℕ :=
  2 ^ (Nat.ceil ((r + 1) / (1 - D / L)) + 1)

lemma M_star_cutoff_gt (r D L H : ℚ) (_hr : 0 < r) (hD0 : 0 ≤ D) (hDL : D < L)
    (T : MetricLossTable) (hT : InMetricClassLH L H T) (hbig : M_star r D L ≤ T.X) :
    (r : ℝ) < R_J T.toLossTable D hD0 := by
  have hL_pos : 0 < L := lt_of_le_of_lt hD0 hDL
  have h1d_posQ : 0 < 1 - D / L := sub_pos.mpr ((div_lt_one hL_pos).mpr hDL)
  have h1d_posR : (0 : ℝ) < 1 - (D : ℝ) / (L : ℝ) := by exact_mod_cast h1d_posQ
  let k : ℕ := Nat.ceil ((r + 1) / (1 - D / L)) + 1
  have hk_gt : ((r : ℝ) + 1) / (1 - (D : ℝ) / (L : ℝ)) < (k : ℝ) := by
    have hceil : (((r + 1) / (1 - D / L) : ℚ) : ℝ) ≤
        (Nat.ceil ((r + 1) / (1 - D / L)) : ℝ) := by
      exact_mod_cast Nat.le_ceil ((r + 1) / (1 - D / L))
    push_cast at hceil
    have hk_eq : (k : ℝ) = (Nat.ceil ((r + 1) / (1 - D / L)) : ℝ) + 1 := by
      dsimp [k]; push_cast; rfl
    linarith
  have hlogX_ge : (k : ℝ) ≤ log2 (T.X : ℝ) := by
    have hpow : 2 ^ k ≤ T.X := hbig
    have hpowR : ((2 : ℝ) ^ k) ≤ (T.X : ℝ) := by exact_mod_cast hpow
    have hlog := log2_le_log2 (pow_pos (by norm_num) k) hpowR
    rwa [log2_pow_eq (by norm_num) k, log2_two, mul_one] at hlog
  have hlin_gt : (r : ℝ) < (1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1 := by
    have hlt := lt_of_lt_of_le hk_gt hlogX_ge
    have hmul := (div_lt_iff₀ h1d_posR).mp hlt
    linarith
  exact lt_of_lt_of_le hlin_gt (one_price_metric_lower_bound T L H hT D hD0 hDL)

/-- Check equality of two `RatRep`s via `ratRepLe`. -/
def ratRepEq (a b : RatRep) : Bool :=
  ratRepLe a b && ratRepLe b a

lemma ratRepEq_iff (a b : RatRep) : ratRepEq a b = true ↔ ratRepToRat a = ratRepToRat b := by
  unfold ratRepEq
  simp only [Bool.and_eq_true, ratRepLe_iff]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.symm.le⟩⟩

lemma primrec_ratRepEq : Primrec₂ ratRepEq :=
  Primrec.to₂ (Primrec.and.comp (primrec_ratRepLe.comp Primrec.fst Primrec.snd)
    (primrec_ratRepLe.comp Primrec.snd Primrec.fst))

/-- Bitmask encoding a single question slice `q` by positions where `cost = H`. -/
def qMaskOf (Hrep : RatRep) (d : LossTableData) (q : ℕ) : ℕ :=
  sumRange (d.1 * d.1) (fun idx =>
    if ratRepEq (tableDataCost d (idx / d.1) q (idx % d.1)) Hrep = true then 2 ^ idx else 0)

lemma primrec_qMaskOf (Hrep : RatRep) :
    Primrec (fun p : LossTableData × ℕ => qMaskOf Hrep p.1 p.2) := by
  unfold qMaskOf
  have hg : Primrec (fun s : (LossTableData × ℕ) × ℕ =>
      if ratRepEq (tableDataCost s.1.1 (s.2 / s.1.1.1) s.1.2 (s.2 % s.1.1.1)) Hrep = true then
        2 ^ s.2
      else 0) := by
    have hd : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.1.1) := Primrec.fst.comp Primrec.fst
    have hq : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have hidx : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.2) := Primrec.snd
    have hX : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.1.1.1) := Primrec.fst.comp hd
    have hx := Primrec.nat_div.comp hidx hX
    have hy := Primrec.nat_mod.comp hidx hX
    have hcost := primrec_tableDataCost.comp
      (Primrec.pair hd (Primrec.pair hx (Primrec.pair hq hy)))
    have hcond := primrec_ratRepEq.comp hcost (Primrec.const Hrep)
    exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
      (primrec_nat_pow.comp (Primrec.const 2) hidx) (Primrec.const 0)
  exact primrec_sumRange (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp Primrec.fst)) (Primrec₂.mk hg)

/-- Filter `List.range n` by a Boolean predicate via `List.foldr`. -/
def natListFilterRange (n : ℕ) (p : ℕ → Bool) : List ℕ :=
  (List.range n).foldr (fun m acc => if p m = true then m :: acc else acc) []

lemma natListFilterRange_sublist (n : ℕ) (p : ℕ → Bool) :
    (natListFilterRange n p).Sublist (List.range n) := by
  unfold natListFilterRange
  induction List.range n with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons]
    split_ifs
    · exact List.Sublist.cons_cons a ih
    · exact List.Sublist.cons a ih

lemma mem_natListFilterRange (n : ℕ) (p : ℕ → Bool) (m : ℕ) :
    m ∈ natListFilterRange n p ↔ m < n ∧ p m = true := by
  unfold natListFilterRange
  have hgen : ∀ (L : List ℕ) (m : ℕ),
      m ∈ L.foldr (fun x acc => if p x then x :: acc else acc) [] ↔ m ∈ L ∧ p m = true := by
    intro L m
    induction L with
    | nil => simp
    | cons _ L ih =>
      simp only [List.foldr_cons]
      split_ifs with ha
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hm, hpm⟩)
          · exact ⟨Or.inl rfl, ha⟩
          · exact ⟨Or.inr hm, hpm⟩
        · rintro ⟨(rfl | hm), hpm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hm, hpm⟩
      · simp only [ih, List.mem_cons]
        constructor
        · rintro ⟨hm, hpm⟩; exact ⟨Or.inr hm, hpm⟩
        · rintro ⟨(rfl | hm), hpm⟩
          · exact absurd hpm (by simp [ha])
          · exact ⟨hm, hpm⟩
  rw [hgen (List.range n) m, List.mem_range]

/-- Canonical sorted deduplicated question-mask list for a `LossTableData`. -/
def canonQList (Hrep : RatRep) (d : LossTableData) : List ℕ :=
  natListFilterRange (2 ^ (d.1 * d.1))
    (fun m => anyRange d.2.1 (fun q => decide (qMaskOf Hrep d q = m)))

/-- Computable canonical signature of an encoded `{L, H}` metric table. -/
def metricCanonSig (Hrep : RatRep) (x : ℕ) : ℕ :=
  match decodeLossTableData x with
  | some d => Nat.pair d.1 (encodeNatList (canonQList Hrep d)) + 1
  | none => 0

private lemma primrec_qMaskOf_of {α : Type*} [Primcodable α] (Hrep : RatRep)
    {fd : α → LossTableData} {fq : α → ℕ} (hfd : Primrec fd) (hfq : Primrec fq) :
    Primrec (fun a => qMaskOf Hrep (fd a) (fq a)) := by
  unfold qMaskOf
  have hg : Primrec (fun s : α × ℕ =>
      if ratRepEq (tableDataCost (fd s.1) (s.2 / (fd s.1).1) (fq s.1)
        (s.2 % (fd s.1).1)) Hrep = true then
        2 ^ s.2
      else 0) := by
    have hd : Primrec (fun s : α × ℕ => fd s.1) := hfd.comp Primrec.fst
    have hq : Primrec (fun s : α × ℕ => fq s.1) := hfq.comp Primrec.fst
    have hidx : Primrec (fun s : α × ℕ => s.2) := Primrec.snd
    have hX : Primrec (fun s : α × ℕ => (fd s.1).1) := Primrec.fst.comp hd
    have hx := Primrec.nat_div.comp hidx hX
    have hy := Primrec.nat_mod.comp hidx hX
    have hcost := primrec_tableDataCost.comp
      (Primrec.pair hd (Primrec.pair hx (Primrec.pair hq hy)))
    have hcond := primrec_ratRepEq.comp hcost (Primrec.const Hrep)
    exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
      (primrec_nat_pow.comp (Primrec.const 2) hidx) (Primrec.const 0)
  have hdX : Primrec (fun a => (fd a).1) := Primrec.fst.comp hfd
  exact primrec_sumRange (Primrec.nat_mul.comp hdX hdX) (Primrec₂.mk hg)

private lemma primrec_canonBoolPred_of {α : Type*} [Primcodable α] (Hrep : RatRep)
    {fd : α → LossTableData} {fm : α → ℕ} (hfd : Primrec fd) (hfm : Primrec fm) :
    Primrec (fun a =>
      anyRange (fd a).2.1 (fun q => decide (qMaskOf Hrep (fd a) q = fm a))) := by
  have hQ : Primrec (fun a => (fd a).2.1) :=
    (Primrec.fst.comp Primrec.snd).comp hfd
  have hud : Primrec (fun s : α × ℕ => fd s.1) := hfd.comp Primrec.fst
  have hum : Primrec (fun s : α × ℕ => fm s.1) := hfm.comp Primrec.fst
  have hmask := primrec_qMaskOf_of Hrep hud Primrec.snd
  exact primrec_anyRange hQ
    (Primrec₂.mk ((PrimrecRel.decide Primrec.eq).comp hmask hum))

private lemma primrec_canonQList_step (Hrep : RatRep) :
    Primrec (fun p : LossTableData × ℕ × List ℕ =>
      if anyRange p.1.2.1 (fun q => decide (qMaskOf Hrep p.1 q = p.2.1)) = true then
        p.2.1 :: p.2.2
      else p.2.2) := by
  have hcond := primrec_canonBoolPred_of Hrep
    (Primrec.fst : Primrec (fun p : LossTableData × ℕ × List ℕ => p.1))
    (Primrec.fst.comp Primrec.snd : Primrec (fun p : LossTableData × ℕ × List ℕ => p.2.1))
  have hcons : Primrec (fun p : LossTableData × ℕ × List ℕ => p.2.1 :: p.2.2) :=
    Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true)) hcons
    (Primrec.snd.comp Primrec.snd)

private lemma primrec_canonQList (Hrep : RatRep) : Primrec (canonQList Hrep) := by
  have hn : Primrec (fun d : LossTableData => List.range (2 ^ (d.1 * d.1))) :=
    Primrec.list_range.comp (primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
  exact Primrec.list_foldr hn (Primrec.const [])
    (Primrec.to₂ (primrec_canonQList_step Hrep))

lemma primrec_metricCanonSig (Hrep : RatRep) : Primrec (metricCanonSig Hrep) := by
  have hcanon := primrec_canonQList Hrep
  have hsome : Primrec (fun p : ℕ × LossTableData =>
      Nat.pair p.2.1 (encodeNatList (canonQList Hrep p.2)) + 1) :=
    Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
      (primrec_encodeNatList.comp (hcanon.comp Primrec.snd)))
  have hcore := Primrec.option_casesOn primrec_decodeLossTableData (Primrec.const 0)
    (Primrec.to₂ hsome)
  exact hcore.of_eq (fun x => by
    unfold metricCanonSig
    cases decodeLossTableData x <;> rfl)

private lemma sumRange_two_pow_bit (n : ℕ) (p : ℕ → Bool) {i : ℕ} (hi : i < n) :
    (sumRange n (fun j => if p j then 2 ^ j else 0) / 2 ^ i) % 2 =
      if p i then 1 else 0 := by
  have hsum_eq_all : ∀ k : ℕ, sumRange k (fun j => if p j then 2 ^ j else 0) =
      ∑ j : Fin k, (if p j.1 then 2 ^ j.1 else 0) := fun k => by
    induction k with
    | zero => simp [sumRange]
    | succ _ ih =>
      unfold sumRange at ih ⊢
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
  have hsum_eq := hsum_eq_all n
  have hsplit : ∑ j : Fin n, (if p j.1 then 2 ^ j.1 else 0) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i),
        if p j.1 then 2 ^ j.1 else 0) +
      (if p i then 2 ^ i else 0) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j.1),
        if p j.1 then 2 ^ j.1 else 0) := by
    let iFin : Fin n := ⟨i, hi⟩
    have hlt_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i),
          if p j.1 then 2 ^ j.1 else 0) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j.1),
          if p j.1 then 2 ^ j.1 else 0) =
        ∑ j ∈ Finset.univ.erase iFin, (if p j.1 then 2 ^ j.1 else 0) := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
        dsimp only [iFin]
        constructor
        · rintro (h | h)
          · exact Nat.ne_of_lt h
          · exact Nat.ne_of_gt h
        · intro h
          rcases Nat.lt_trichotomy j.1 i with h1 | h1 | h1
          · exact Or.inl h1
          · exact absurd h1 h
          · exact Or.inr h1
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        omega
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun j => if p j.1 then 2 ^ j.1 else 0) (Finset.mem_univ iFin)
    have hi_term : (if p iFin.1 then 2 ^ iFin.1 else 0) = if p i then 2 ^ i else 0 := rfl
    linarith
  have hlow_lt : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i),
      if p j.1 then 2 ^ j.1 else 0) < 2 ^ i := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i), (if p j.1 then 2 ^ j.1 else 0)
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i), 2 ^ j.1 :=
            Finset.sum_le_sum (fun j _ => by split_ifs <;> simp)
      _ ≤ ∑ j ∈ Finset.range i, 2 ^ j := by
            let f : Fin n → ℕ := fun j => j.1
            have hinj : Set.InjOn f ↑(Finset.univ.filter (fun j : Fin n => j.1 < i)) :=
              fun a _ b _ h => Fin.ext h
            have himg : (Finset.univ.filter (fun j : Fin n => j.1 < i)).image f ⊆
                Finset.range i := by
              intro m hm
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
              rw [Finset.mem_filter] at hj
              exact Finset.mem_range.mpr hj.2
            calc
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i), 2 ^ j.1
                  = ∑ m ∈ (Finset.univ.filter (fun j : Fin n => j.1 < i)).image f, 2 ^ m := by
                    rw [Finset.sum_image hinj]
              _ ≤ ∑ m ∈ Finset.range i, 2 ^ m :=
                    Finset.sum_le_sum_of_subset himg
      _ = 2 ^ i - 1 := by
            have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := fun m => by
              induction m with
              | zero => simp
              | succ k ih =>
                rw [Finset.sum_range_succ, ih, pow_succ]
                have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
                omega
            exact hgeom i
      _ < 2 ^ i := Nat.sub_lt (pow_pos (by decide) i) (by decide)
  have hdvd_hi : 2 ^ (i + 1) ∣
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j.1), if p j.1 then 2 ^ j.1 else 0 := by
    refine Finset.dvd_sum (fun j hj => ?_)
    rw [Finset.mem_filter] at hj
    split_ifs
    · exact Nat.pow_dvd_pow 2 hj.2
    · exact dvd_zero _
  obtain ⟨k, hk⟩ := hdvd_hi
  let low := ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i),
    if p j.1 then 2 ^ j.1 else 0
  have h2i_pos : 0 < 2 ^ i := pow_pos (by decide) i
  have hdiv : sumRange n (fun j => if p j then 2 ^ j else 0) / 2 ^ i =
      (if p i then 1 else 0) + 2 * k := by
    rw [hsum_eq, hsplit, hk]
    change (low + (if p i then 2 ^ i else 0) + 2 ^ (i + 1) * k) / 2 ^ i = _
    have hrew : low + (if p i then 2 ^ i else 0) + 2 ^ (i + 1) * k =
        low + 2 ^ i * ((if p i then 1 else 0) + 2 * k) := by
      rw [pow_succ']
      split_ifs <;> ring
    rw [hrew, Nat.add_mul_div_left _ _ h2i_pos, Nat.div_eq_of_lt hlow_lt, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_left]
  split_ifs <;> simp

private lemma qMaskOf_lt_pow (Hrep : RatRep) (d : LossTableData) (q : ℕ) :
    qMaskOf Hrep d q < 2 ^ (d.1 * d.1) := by
  unfold qMaskOf
  have hsum : ∀ m : ℕ, sumRange m (fun idx =>
      if ratRepEq (tableDataCost d (idx / d.1) q (idx % d.1)) Hrep then
        2 ^ idx
      else 0) < 2 ^ m := by
    intro m
    induction m with
    | zero => simp [sumRange]
    | succ _ ih =>
      unfold sumRange at ih ⊢
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [pow_succ']
      split_ifs <;> omega
  exact hsum (d.1 * d.1)

private lemma metricCanonSig_eq_imp_same_question_set {L H : ℚ}
    {T₁ T₂ : MetricLossTable} (h1 : InMetricClassLH L H T₁) (h2 : InMetricClassLH L H T₂)
    (hsig : metricCanonSig (ratToRatRep H) (encodeMetricTable T₁) =
      metricCanonSig (ratToRatRep H) (encodeMetricTable T₂)) :
    SameQuestionSet T₁.toLossTable T₂.toLossTable := by
  obtain ⟨rs₁, hdec₁, _, hcost₁⟩ := decodeLossTableData_encodeLossTable T₁.toLossTable
  obtain ⟨rs₂, hdec₂, _, hcost₂⟩ := decodeLossTableData_encodeLossTable T₂.toLossTable
  let d₁ : LossTableData := (T₁.X, T₁.Q, T₁.A, rs₁)
  let d₂ : LossTableData := (T₂.X, T₂.Q, T₂.A, rs₂)
  change metricCanonSig (ratToRatRep H) (encodeLossTable T₁.toLossTable) =
    metricCanonSig (ratToRatRep H) (encodeLossTable T₂.toLossTable) at hsig
  unfold metricCanonSig at hsig
  rw [hdec₁, hdec₂] at hsig
  have hpair := Nat.pair_eq_pair.mp (Nat.succ.inj hsig)
  have hX : T₁.X = T₂.X := hpair.1
  have hA : T₁.A = T₂.A := by rw [T₁.eq_dim, T₂.eq_dim, hX]
  have hlist_eq : canonQList (ratToRatRep H) d₁ = canonQList (ratToRatRep H) d₂ := by
    have he := congrArg decodeNatList hpair.2
    simpa [decodeNatList_encodeNatList] using he
  have hqmask_match : ∀ q₁ : Fin T₁.Q, ∀ q₂ : Fin T₂.Q,
      qMaskOf (ratToRatRep H) d₁ q₁.1 = qMaskOf (ratToRatRep H) d₂ q₂.1 →
      ∀ (x : Fin T₁.X) (a : Fin T₁.A),
        T₁.c x q₁ a = T₂.c ⟨x.1, hX ▸ x.2⟩ q₂ ⟨a.1, hA ▸ a.2⟩ := by
    intro q₁ q₂ hmq x a
    have hidx_lt : x.1 * T₁.X + a.1 < T₁.X * T₁.X := by
      have haX : a.1 < T₁.X := Nat.lt_of_lt_of_eq a.2 T₁.eq_dim
      have h1' : (x.1 + 1) * T₁.X ≤ T₁.X * T₁.X := Nat.mul_le_mul_right T₁.X x.2
      rw [Nat.succ_mul] at h1'
      omega
    have hbit1 := sumRange_two_pow_bit (d₁.1 * d₁.1)
      (fun idx => ratRepEq (tableDataCost d₁ (idx / d₁.1) q₁.1 (idx % d₁.1)) (ratToRatRep H))
      hidx_lt
    have hbit2 := sumRange_two_pow_bit (d₂.1 * d₂.1)
      (fun idx => ratRepEq (tableDataCost d₂ (idx / d₂.1) q₂.1 (idx % d₂.1)) (ratToRatRep H))
      (by dsimp [d₂]; rw [← hX]; exact hidx_lt)
    have hm12 : (qMaskOf (ratToRatRep H) d₁ q₁.1 / 2 ^ (x.1 * T₁.X + a.1)) % 2 =
        (qMaskOf (ratToRatRep H) d₂ q₂.1 / 2 ^ (x.1 * T₁.X + a.1)) % 2 := by rw [hmq]
    change (sumRange (d₁.1 * d₁.1) _ / 2 ^ (x.1 * T₁.X + a.1)) % 2 =
      (sumRange (d₂.1 * d₂.1) _ / 2 ^ (x.1 * T₁.X + a.1)) % 2 at hm12
    rw [hbit1, hbit2] at hm12
    have hdiv1 : (x.1 * T₁.X + a.1) / d₁.1 = x.1 := by
      dsimp [d₁]
      have haX : a.1 < T₁.X := Nat.lt_of_lt_of_eq a.2 T₁.eq_dim
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ T₁.hX, Nat.div_eq_of_lt haX, zero_add]
    have hmod1 : (x.1 * T₁.X + a.1) % d₁.1 = a.1 := by
      dsimp [d₁]
      have haX : a.1 < T₁.X := Nat.lt_of_lt_of_eq a.2 T₁.eq_dim
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haX]
    have hdiv2 : (x.1 * T₁.X + a.1) / d₂.1 = x.1 := by
      dsimp [d₂]; rw [← hX]
      have haX : a.1 < T₁.X := Nat.lt_of_lt_of_eq a.2 T₁.eq_dim
      rw [add_comm, mul_comm, Nat.add_mul_div_left _ _ T₁.hX, Nat.div_eq_of_lt haX, zero_add]
    have hmod2 : (x.1 * T₁.X + a.1) % d₂.1 = a.1 := by
      dsimp [d₂]; rw [← hX]
      have haX : a.1 < T₁.X := Nat.lt_of_lt_of_eq a.2 T₁.eq_dim
      rw [add_comm, mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haX]
    rw [hdiv1, hmod1] at hm12
    rw [hdiv2, hmod2] at hm12
    have hbool : ratRepEq (tableDataCost d₁ x.1 q₁.1 a.1) (ratToRatRep H) =
        ratRepEq (tableDataCost d₂ x.1 q₂.1 a.1) (ratToRatRep H) := by
      cases b1 : ratRepEq (tableDataCost d₁ x.1 q₁.1 a.1) (ratToRatRep H) <;>
        cases b2 : ratRepEq (tableDataCost d₂ x.1 q₂.1 a.1) (ratToRatRep H) <;>
        simp [b1, b2] at hm12 ⊢
    have hiff : (T₁.c x q₁ a = H) ↔ (T₂.c ⟨x.1, hX ▸ x.2⟩ q₂ ⟨a.1, hA ▸ a.2⟩ = H) := by
      have hc1 := hcost₁ x q₁ a
      have hc2 := hcost₂ ⟨x.1, hX ▸ x.2⟩ q₂ ⟨a.1, hA ▸ a.2⟩
      have he1 := ratRepEq_iff (tableDataCost d₁ x.1 q₁.1 a.1) (ratToRatRep H)
      have he2 := ratRepEq_iff (tableDataCost d₂ x.1 q₂.1 a.1) (ratToRatRep H)
      rw [hc1, ratRepToRat_ratToRatRep] at he1
      change ratRepToRat (tableDataCost d₂ x.1 q₂.1 a.1) =
        T₂.c ⟨x.1, hX ▸ x.2⟩ q₂ ⟨a.1, hA ▸ a.2⟩ at hc2
      rw [hc2, ratRepToRat_ratToRatRep] at he2
      rw [← he1, ← he2, hbool]
    by_cases hxa : x.1 = a.1
    · have ha1 : a = ⟨x.1, Nat.lt_of_lt_of_eq x.2 T₁.eq_dim.symm⟩ := Fin.ext hxa.symm
      have ha2 : (⟨a.1, hA ▸ a.2⟩ : Fin T₂.A) =
          ⟨x.1, T₂.eq_dim ▸ (hX ▸ x.2)⟩ := Fin.ext hxa.symm
      rw [ha2, T₂.diag_zero, ha1, T₁.diag_zero]
    · let y₁ : Fin T₁.X := ⟨a.1, Nat.lt_of_lt_of_eq a.2 T₁.eq_dim⟩
      let y₂ : Fin T₂.X := ⟨a.1, hX ▸ y₁.2⟩
      have ha1 : a = ⟨y₁.1, Nat.lt_of_lt_of_eq y₁.2 T₁.eq_dim.symm⟩ := Fin.ext rfl
      have ha2 : (⟨a.1, hA ▸ a.2⟩ : Fin T₂.A) =
          ⟨y₂.1, Nat.lt_of_lt_of_eq y₂.2 T₂.eq_dim.symm⟩ := Fin.ext rfl
      have h1_LH := h1.2.2.2 x y₁ q₁ hxa
      have h2_LH := h2.2.2.2 ⟨x.1, hX ▸ x.2⟩ y₂ q₂ hxa
      rw [← ha1] at h1_LH
      rw [← ha2] at h2_LH
      have hLneH : L ≠ H := h1.2.1.ne
      rcases h1_LH with hc1L | hc1H
      · have hnot1 : T₁.c x q₁ a ≠ H := by rw [hc1L]; exact hLneH
        have hnot2 : T₂.c ⟨x.1, hX ▸ x.2⟩ q₂ ⟨a.1, hA ▸ a.2⟩ ≠ H := fun hh => hnot1 (hiff.mpr hh)
        rcases h2_LH with hc2L | hc2H
        · rw [hc1L, hc2L]
        · exact absurd hc2H hnot2
      · rw [hc1H, (hiff.mp hc1H)]
  refine ⟨hX, hA, fun q₁ => ?_, fun q₂ => ?_⟩
  · let m := qMaskOf (ratToRatRep H) d₁ q₁.1
    have hmem1 : m ∈ canonQList (ratToRatRep H) d₁ := by
      rw [canonQList, mem_natListFilterRange]
      refine ⟨qMaskOf_lt_pow (ratToRatRep H) d₁ q₁.1, ?_⟩
      rw [anyRange_eq_true]
      exact ⟨q₁.1, q₁.2, decide_eq_true rfl⟩
    rw [hlist_eq, canonQList, mem_natListFilterRange] at hmem1
    rw [anyRange_eq_true] at hmem1
    obtain ⟨q₂n, hq₂n, hmq⟩ := hmem1.2
    rw [decide_eq_true_eq] at hmq
    exact ⟨⟨q₂n, hq₂n⟩, hqmask_match q₁ ⟨q₂n, hq₂n⟩ hmq.symm⟩
  · let m := qMaskOf (ratToRatRep H) d₂ q₂.1
    have hmem2 : m ∈ canonQList (ratToRatRep H) d₂ := by
      rw [canonQList, mem_natListFilterRange]
      refine ⟨qMaskOf_lt_pow (ratToRatRep H) d₂ q₂.1, ?_⟩
      rw [anyRange_eq_true]
      exact ⟨q₂.1, q₂.2, decide_eq_true rfl⟩
    rw [← hlist_eq, canonQList, mem_natListFilterRange] at hmem2
    rw [anyRange_eq_true] at hmem2
    obtain ⟨q₁n, hq₁n, hmq⟩ := hmem2.2
    rw [decide_eq_true_eq] at hmq
    refine ⟨⟨q₁n, hq₁n⟩, fun x a => ?_⟩
    have heq := hqmask_match ⟨q₁n, hq₁n⟩ q₂ hmq ⟨x.1, hX.symm ▸ x.2⟩ ⟨a.1, hA.symm ▸ a.2⟩
    exact heq.symm
where
  anyRange_eq_true (n : ℕ) (p : ℕ → Bool) :
      anyRange n p = true ↔ ∃ i, i < n ∧ p i = true := by
    unfold anyRange
    simp [List.any_eq_true]

private lemma finite_sublists_ch07 (L0 : List ℕ) : { l : List ℕ | l.Sublist L0 }.Finite := by
  induction L0 with
  | nil =>
    exact (Set.finite_singleton []).subset (fun l hl => by cases hl; rfl)
  | cons a L0 ih =>
    have hsub : { l : List ℕ | l.Sublist (a :: L0) } ⊆
        { l | l.Sublist L0 } ∪ (fun l => a :: l) '' { l | l.Sublist L0 } := by
      intro _ hl
      cases hl with
      | cons _ h => exact Or.inl h
      | cons_cons _ h => exact Or.inr ⟨_, h, rfl⟩
    exact (ih.union (ih.image _)).subset hsub

def natMemList (s : ℕ) : List ℕ → Bool
  | [] => false
  | a :: l => decide (s = a) || natMemList s l

lemma natMemList_iff (s : ℕ) (l : List ℕ) : natMemList s l = true ↔ s ∈ l := by
  induction l with
  | nil => simp [natMemList]
  | cons _ _ ih =>
    simp only [natMemList, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, ih]

lemma primrec_natMemList (l : List ℕ) : Primrec (fun s => natMemList s l) := by
  induction l with
  | nil => exact Primrec.const false
  | cons a _ ih =>
    exact Primrec.or.comp ((PrimrecRel.decide Primrec.eq).comp
      Primrec.id (Primrec.const a)) ih

private lemma nonuniform_metric_below_Mstar_decidable (r D L H : ℚ) (hr : 0 < r)
    (hD0 : 0 ≤ D) (hDL : D < L) (hLH : L < H) (hH2L : H ≤ 2 * L)
    (P : MetricLossTable → Prop)
    (hP_canon : ∀ T₁ T₂, InMetricClassLH L H T₁ → InMetricClassLH L H T₂ →
      T₁.X < M_star r D L →
      metricCanonSig (ratToRatRep H) (encodeMetricTable T₁) =
        metricCanonSig (ratToRatRep H) (encodeMetricTable T₂) →
      (P T₁ ↔ P T₂))
    (hP_large : ∃ b_high : Bool, ∀ T, InMetricClassLH L H T → M_star r D L ≤ T.X →
      (b_high = true ↔ P T)) :
    ∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧
      ∀ T : MetricLossTable, InMetricClassLH L H T →
        (dec (encodeMetricTable T) = true ↔ P T) := by
  classical
  let _ := hD0
  let _ := hDL
  let _ := hLH
  let _ := hH2L
  let _ := hr
  let M := M_star r D L
  let S_fin : Set ℕ := { s : ℕ | ∃ T : MetricLossTable, InMetricClassLH L H T ∧ T.X < M ∧
    P T ∧ s = metricCanonSig (ratToRatRep H) (encodeMetricTable T) }
  have hS_finite : S_fin.Finite := by
    let B_list := List.range (2 ^ (M * M))
    let pairs := (Set.Iio M) ×ˢ { l : List ℕ | l.Sublist B_list }
    have hpairs : pairs.Finite := (Set.finite_Iio M).prod (finite_sublists_ch07 B_list)
    have hsub : S_fin ⊆ (fun p : ℕ × List ℕ => Nat.pair p.1 (encodeNatList p.2) + 1) '' pairs := by
      rintro s ⟨T, _, hTM, _, rfl⟩
      obtain ⟨rs, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
      let d : LossTableData := (T.X, T.Q, T.A, rs)
      have hsub_range : (canonQList (ratToRatRep H) d).Sublist B_list := by
        have hrange_sub : ∀ a b : ℕ, a ≤ b → (List.range a).Sublist (List.range b) := by
          intro _ _ hab
          induction hab with
          | refl => exact List.Sublist.refl _
          | step _ ih =>
            rw [List.range_succ]
            exact ih.trans (List.sublist_append_left _ _)
        refine (natListFilterRange_sublist _ _).trans (hrange_sub _ _ ?_)
        refine Nat.pow_le_pow_right (by decide) ?_
        exact Nat.mul_le_mul hTM.le hTM.le
      refine ⟨(T.X, canonQList (ratToRatRep H) d), ⟨hTM, hsub_range⟩, ?_⟩
      change Nat.pair T.X (encodeNatList (canonQList (ratToRatRep H) d)) + 1 =
        metricCanonSig (ratToRatRep H) (encodeLossTable T.toLossTable)
      unfold metricCanonSig
      rw [hdec]
    exact (hpairs.image _).subset hsub
  let L_const : List ℕ := hS_finite.toFinset.toList
  have hL_const : ∀ s, s ∈ L_const ↔ s ∈ S_fin := fun s => by
    dsimp [L_const]
    rw [Finset.mem_toList, hS_finite.mem_toFinset]
  obtain ⟨b_high, hb_high⟩ := hP_large
  let dec : ℕ → Bool := fun x =>
    match decodeLossTableData x with
    | some d =>
      if d.1 < M then natMemList (metricCanonSig (ratToRatRep H) x) L_const
      else b_high
    | none => false
  have hdec_prim : Primrec dec := by
    have hsome : Primrec (fun p : ℕ × LossTableData =>
        if p.2.1 < M then natMemList (metricCanonSig (ratToRatRep H) p.1) L_const
        else b_high) := by
      have hlt : PrimrecPred (fun p : ℕ × LossTableData => p.2.1 < M) :=
        Primrec.nat_lt.comp (Primrec.fst.comp
          (Primrec.snd : Primrec (fun p : ℕ × LossTableData => p.2)))
          (Primrec.const M)
      have hmem : Primrec (fun p : ℕ × LossTableData =>
          natMemList (metricCanonSig (ratToRatRep H) p.1) L_const) :=
        (primrec_natMemList L_const).comp
          ((primrec_metricCanonSig (ratToRatRep H)).comp Primrec.fst)
      exact Primrec.ite hlt hmem (Primrec.const b_high)
    have hdec_core := Primrec.option_casesOn primrec_decodeLossTableData (Primrec.const false)
      (Primrec.to₂ hsome)
    exact hdec_core.of_eq (fun x => by
      dsimp [dec]; cases decodeLossTableData x <;> rfl)
  refine ⟨dec, primrec_to_compPred1 hdec_prim, fun T hT => ?_⟩
  obtain ⟨_, hdec_T, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
  change dec (encodeLossTable T.toLossTable) = true ↔ P T
  dsimp [dec]
  rw [hdec_T]
  by_cases hTM : T.X < M
  · simp only [hTM, ↓reduceIte, natMemList_iff, hL_const]
    constructor
    · rintro ⟨T', hT', hTM', hPT', hsig⟩
      exact (hP_canon T' T hT' hT hTM' hsig.symm).mp hPT'
    · intro hPT
      exact ⟨T, hT, hTM, hPT, rfl⟩
  · have hge : M ≤ T.X := not_lt.mp hTM
    simp only [hTM, ↓reduceIte]
    exact hb_high T hT hge

/-- Fixed-cutpoint decidability below `L` (§21.1, §21.5): for fixed rational `0 < D < L < H < 2L`
    and fixed rational threshold `r > 0`, every comparison `<, ≥, ≤, =, ≠, >` on `M_{L,H}^{metr}`
    is computably decidable (nonuniformly in `(r, D, L, H)` via finite deduplicated lookup below
    `M_star r D L`). -/
theorem fixed_cutpoint_decidable_below_L (r D L H : ℚ) (hr : 0 < r)
    (hD : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) :
    (∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧
      ∀ T : MetricLossTable, InMetricClassLH L H T →
        (dec (encodeMetricTable T) = true ↔ R_J T.toLossTable D hD.le < (r : ℝ))) ∧
    (∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧
      ∀ T : MetricLossTable, InMetricClassLH L H T →
        (dec (encodeMetricTable T) = true ↔ (r : ℝ) ≤ R_J T.toLossTable D hD.le)) ∧
    (∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧
      ∀ T : MetricLossTable, InMetricClassLH L H T →
        (dec (encodeMetricTable T) = true ↔ R_J T.toLossTable D hD.le ≤ (r : ℝ))) ∧
    (∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧
      ∀ T : MetricLossTable, InMetricClassLH L H T →
        (dec (encodeMetricTable T) = true ↔ R_J T.toLossTable D hD.le = (r : ℝ))) ∧
    (∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧
      ∀ T : MetricLossTable, InMetricClassLH L H T →
        (dec (encodeMetricTable T) = true ↔ R_J T.toLossTable D hD.le ≠ (r : ℝ))) ∧
    (∃ dec : ℕ → Bool, mathlibComputableModel.ComputablePred1 dec ∧
      ∀ T : MetricLossTable, InMetricClassLH L H T →
        (dec (encodeMetricTable T) = true ↔ (r : ℝ) < R_J T.toLossTable D hD.le)) := by
  have hcanon_eq : ∀ T₁ T₂ : MetricLossTable, InMetricClassLH L H T₁ → InMetricClassLH L H T₂ →
      metricCanonSig (ratToRatRep H) (encodeMetricTable T₁) =
        metricCanonSig (ratToRatRep H) (encodeMetricTable T₂) →
      R_J T₁.toLossTable D hD.le = R_J T₂.toLossTable D hD.le := fun T₁ T₂ h1 h2 hsig =>
    same_question_set_preserves_R_J (metricCanonSig_eq_imp_same_question_set h1 h2 hsig) D hD.le
  have hcut : ∀ T : MetricLossTable, InMetricClassLH L H T → M_star r D L ≤ T.X →
      (r : ℝ) < R_J T.toLossTable D hD.le := fun T hT hbig =>
    M_star_cutoff_gt r D L H hr hD.le hDL T hT hbig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nonuniform_metric_below_Mstar_decidable r D L H hr hD.le hDL hLH hH2L.le
      (fun T => R_J T.toLossTable D hD.le < (r : ℝ))
      (fun T₁ T₂ h1 h2 _ hsig => by rw [hcanon_eq T₁ T₂ h1 h2 hsig])
      ⟨false, fun T hT hbig =>
        ⟨fun h => by simp at h, fun h => absurd (hcut T hT hbig) (not_lt.mpr h.le)⟩⟩
  · exact nonuniform_metric_below_Mstar_decidable r D L H hr hD.le hDL hLH hH2L.le
      (fun T => (r : ℝ) ≤ R_J T.toLossTable D hD.le)
      (fun T₁ T₂ h1 h2 _ hsig => by rw [hcanon_eq T₁ T₂ h1 h2 hsig])
      ⟨true, fun T hT hbig => ⟨fun _ => (hcut T hT hbig).le, fun _ => rfl⟩⟩
  · exact nonuniform_metric_below_Mstar_decidable r D L H hr hD.le hDL hLH hH2L.le
      (fun T => R_J T.toLossTable D hD.le ≤ (r : ℝ))
      (fun T₁ T₂ h1 h2 _ hsig => by rw [hcanon_eq T₁ T₂ h1 h2 hsig])
      ⟨false, fun T hT hbig =>
        ⟨fun h => by simp at h, fun h => absurd (hcut T hT hbig) (not_lt.mpr h)⟩⟩
  · exact nonuniform_metric_below_Mstar_decidable r D L H hr hD.le hDL hLH hH2L.le
      (fun T => R_J T.toLossTable D hD.le = (r : ℝ))
      (fun T₁ T₂ h1 h2 _ hsig => by rw [hcanon_eq T₁ T₂ h1 h2 hsig])
      ⟨false, fun T hT hbig => ⟨fun h => by simp at h, fun h => absurd h (hcut T hT hbig).ne'⟩⟩
  · exact nonuniform_metric_below_Mstar_decidable r D L H hr hD.le hDL hLH hH2L.le
      (fun T => R_J T.toLossTable D hD.le ≠ (r : ℝ))
      (fun T₁ T₂ h1 h2 _ hsig => by rw [hcanon_eq T₁ T₂ h1 h2 hsig])
      ⟨true, fun T hT hbig => ⟨fun _ => (hcut T hT hbig).ne', fun _ => rfl⟩⟩
  · exact nonuniform_metric_below_Mstar_decidable r D L H hr hD.le hDL hLH hH2L.le
      (fun T => (r : ℝ) < R_J T.toLossTable D hD.le)
      (fun T₁ T₂ h1 h2 _ hsig => by rw [hcanon_eq T₁ T₂ h1 h2 hsig])
      ⟨true, fun T hT hbig => ⟨fun _ => hcut T hT hbig, fun _ => rfl⟩⟩

lemma metric_D_zero_R_J_eq_log2 (T : MetricLossTable) (L H : ℚ)
    (hLH : InMetricClassLH L H T) :
    R_J T.toLossTable 0 (le_refl 0) = log2 (T.X : ℝ) := by
  classical
  have hzero := (budget_zero_fractional_cover T.toLossTable).1
  rw [hzero]
  congr 1
  let H0 := zeroCoverHypergraph T.toLossTable 0
  have hcard_le1 : ∀ F ∈ H0.edges, F.card ≤ 1 := by
    intro F hF
    have hmem : ∀ q : Fin T.Q, ∃ a : Simplex T.A T.hA,
        ∀ x ∈ F, ∑ act : Fin T.A, a.probs act * (T.c x q act : ℝ) ≤ max ((0 : ℚ) : ℝ) 0 := by
      dsimp [H0, zeroCoverHypergraph] at hF
      exact (Finset.mem_filter.mp hF).2
    obtain ⟨a, ha⟩ := hmem ⟨0, T.hQ⟩
    have hex_act : ∃ act₀ : Fin T.A, 0 < a.probs act₀ := by
      by_contra hno
      have hall0 : ∀ act : Fin T.A, a.probs act = 0 := fun act =>
        le_antisymm (not_lt.mp (fun h => hno ⟨act, h⟩)) (a.nonneg act)
      have hsum0 : ∑ act : Fin T.A, a.probs act = 0 := Finset.sum_eq_zero (fun act _ => hall0 act)
      linarith [a.sum_one]
    obtain ⟨act₀, hact₀_pos⟩ := hex_act
    have hx_eq : ∀ x ∈ F, x.1 = act₀.1 := by
      intro x hx
      have hle0 := ha x hx
      simp only [Rat.cast_zero, max_self] at hle0
      have hsingle : a.probs act₀ * (T.c x ⟨0, T.hQ⟩ act₀ : ℝ) ≤
          ∑ act : Fin T.A, a.probs act * (T.c x ⟨0, T.hQ⟩ act : ℝ) :=
        Finset.single_le_sum (fun act _ => mul_nonneg (a.nonneg act)
          (Rat.cast_nonneg.mpr (T.h_bounds x ⟨0, T.hQ⟩ act).1)) (Finset.mem_univ act₀)
      have hprod0 : a.probs act₀ * (T.c x ⟨0, T.hQ⟩ act₀ : ℝ) = 0 :=
        le_antisymm (le_trans hsingle hle0)
          (mul_nonneg (a.nonneg act₀) (Rat.cast_nonneg.mpr (T.h_bounds x ⟨0, T.hQ⟩ act₀).1))
      have hc0 : (T.c x ⟨0, T.hQ⟩ act₀ : ℝ) = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left hact₀_pos.ne'
      by_contra hne
      let y : Fin T.X := ⟨act₀.1, Nat.lt_of_lt_of_eq act₀.2 T.eq_dim⟩
      have hact_eq : act₀ = ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ := Fin.ext rfl
      rw [hact_eq] at hc0
      have hc0Q : T.c x ⟨0, T.hQ⟩ ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ = 0 := by
        exact_mod_cast hc0
      rcases hLH.2.2.2 x y ⟨0, T.hQ⟩ hne with hL_eq | hH_eq
      · linarith [hLH.1, hL_eq]
      · linarith [hLH.1, hLH.2.1, hH_eq]
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    exact Fin.ext ((hx_eq x₁ hx₁).trans (hx_eq x₂ hx₂).symm)
  have hX_le : (T.X : ℝ) ≤ fracCover H0 := by
    refine le_csInf (fracCover_set_nonempty H0) ?_
    rintro v ⟨z, hz, rfl⟩
    have hsum_x : (T.X : ℝ) ≤ ∑ x : Fin T.X, ∑ F ∈ H0.edges, if x ∈ F then z F else 0 := by
      calc
        (T.X : ℝ) = ∑ _x : Fin T.X, (1 : ℝ) := by simp
        _ ≤ ∑ x : Fin T.X, ∑ F ∈ H0.edges, if x ∈ F then z F else 0 :=
            Finset.sum_le_sum (fun x _ => hz.2.2 x)
    rw [Finset.sum_comm] at hsum_x
    have hinner : ∑ F ∈ H0.edges, ∑ x : Fin T.X, (if x ∈ F then z F else 0) ≤
        ∑ F ∈ H0.edges, z F := by
      refine Finset.sum_le_sum (fun F hF => ?_)
      have hcard_sum : ∑ x : Fin T.X, (if x ∈ F then z F else 0) = (F.card : ℝ) * z F := by
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun x : Fin T.X => x ∈ F) = F := by
          ext x; simp
        rw [hf, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_sum]
      have hc1 : (F.card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1 F hF
      calc
        (F.card : ℝ) * z F ≤ 1 * z F := mul_le_mul_of_nonneg_right hc1 (hz.1 F)
        _ = z F := one_mul _
    exact le_trans hsum_x hinner
  have hle_X : fracCover H0 ≤ (T.X : ℝ) := by
    let z : Finset (Fin T.X) → ℝ := fun F => if F.card = 1 then 1 else 0
    have hz : IsFracCover H0 z := by
      refine ⟨fun F => by dsimp [z]; split_ifs <;> norm_num, fun F _ => ?_, fun x => ?_⟩
      · -- Wait: `F ∉ H0.edges` might still have `F.card = 1`? No! Every `{x}` IS in `H0.edges`!
        by_contra hne
        have hc1 : F.card = 1 := by
          dsimp [z] at hne
          by_contra hc
          simp [hc] at hne
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
        have hmem : ({x} : Finset (Fin T.X)) ∈ H0.edges := by
          dsimp [H0, zeroCoverHypergraph]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun q => ?_⟩
          obtain ⟨a0, ha0⟩ := T.h_row_min x q
          refine ⟨diracSimplex T.hA a0, fun x' hx' => ?_⟩
          rw [Finset.mem_singleton.mp hx']
          simp [diracSimplex, ha0]
        contradiction
      · have hmem : ({x} : Finset (Fin T.X)) ∈ H0.edges := by
          dsimp [H0, zeroCoverHypergraph]
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun q => ?_⟩
          obtain ⟨a0, ha0⟩ := T.h_row_min x q
          refine ⟨diracSimplex T.hA a0, fun x' hx' => ?_⟩
          rw [Finset.mem_singleton.mp hx']
          simp [diracSimplex, ha0]
        have h1 : (1 : ℝ) ≤ if x ∈ ({x} : Finset (Fin T.X)) then z {x} else 0 := by
          simp [z]
        have h2 : (if x ∈ ({x} : Finset (Fin T.X)) then z {x} else 0) ≤
            ∑ F ∈ H0.edges, if x ∈ F then z F else 0 :=
          Finset.single_le_sum (f := fun F => if x ∈ F then z F else 0) (fun F _ => by
            by_cases hx : x ∈ F
            · simp only [hx, ↓reduceIte, z]; split_ifs <;> norm_num
            · simp only [hx, ↓reduceIte]; exact le_rfl) hmem
        exact le_trans h1 h2
    have hsum_z : ∑ F ∈ H0.edges, z F = (T.X : ℝ) := by
      let singletons : Finset (Finset (Fin T.X)) := Finset.univ.image (fun x : Fin T.X => {x})
      have hsub : singletons ⊆ H0.edges := by
        intro F hF
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hF
        dsimp [H0, zeroCoverHypergraph]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun q => ?_⟩
        obtain ⟨a0, ha0⟩ := T.h_row_min x q
        refine ⟨diracSimplex T.hA a0, fun x' hx' => ?_⟩
        rw [Finset.mem_singleton.mp hx']
        simp [diracSimplex, ha0]
      have hsplit := Finset.sum_subset (f := z) hsub (fun F _ hnot => by
        dsimp [z]
        by_cases hc : F.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
          exact absurd (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) hnot
        · simp [hc])
      rw [← hsplit, Finset.sum_image (fun x _ y _ hxy => Finset.singleton_injective hxy)]
      calc
        ∑ x : Fin T.X, z {x} = ∑ _x : Fin T.X, (1 : ℝ) :=
          Finset.sum_congr rfl (fun x _ => by simp [z])
        _ = (T.X : ℝ) := by simp
    rw [← hsum_z]
    exact csInf_le (fracCover_set_bddBelow H0) ⟨z, hz, rfl⟩
  exact le_antisymm hle_X hX_le

/-- Uniform computable input-cutpoint decider at `D = 0`: `R_J(T, 0) < a/b ↔ |X|^b < 2^a`. -/
def dZeroMetricLtDecider (x : ℕ) : Bool :=
  let p := Nat.unpair x
  match decodeLossTableData p.1, decodeRatRep p.2 with
  | some d, some rRep =>
    ratRepLt (false, 0, 1) rRep && decide (d.1 ^ rRep.2.2 < 2 ^ rRep.2.1)
  | _, _ => false

private lemma primrec_dZero_step2 :
    Primrec (fun s : (ℕ × LossTableData) × RatRep =>
      ratRepLt (false, 0, 1) s.2 && decide (s.1.2.1 ^ s.2.2.2 < 2 ^ s.2.2.1)) := by
  have hpos : Primrec (fun s : (ℕ × LossTableData) × RatRep =>
      ratRepLt (false, 0, 1) s.2) :=
    primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) Primrec.snd
  have hd1 : Primrec (fun s : (ℕ × LossTableData) × RatRep => s.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hden : Primrec (fun s : (ℕ × LossTableData) × RatRep => s.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hnum : Primrec (fun s : (ℕ × LossTableData) × RatRep => s.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hpow : Primrec (fun s : (ℕ × LossTableData) × RatRep =>
      decide (s.1.2.1 ^ s.2.2.2 < 2 ^ s.2.2.1)) :=
    (PrimrecRel.decide Primrec.nat_lt).comp
      (primrec_nat_pow.comp hd1 hden) (primrec_nat_pow.comp (Primrec.const 2) hnum)
  exact Primrec.and.comp hpos hpow

private lemma primrec_dZeroMetricLtDecider : Primrec dZeroMetricLtDecider := by
  have hd : Primrec (fun x : ℕ => decodeLossTableData (Nat.unpair x).1) :=
    primrec_decodeLossTableData.comp (Primrec.fst.comp Primrec.unpair)
  have hr : Primrec (fun x : ℕ => decodeRatRep (Nat.unpair x).2) :=
    primrec_decodeRatRep.comp (Primrec.snd.comp Primrec.unpair)
  have hsome1 := Primrec.option_casesOn (hr.comp Primrec.fst) (Primrec.const false)
    (Primrec.to₂ primrec_dZero_step2)
  have hcore := Primrec.option_casesOn hd (Primrec.const false) (Primrec.to₂ hsome1)
  exact hcore.of_eq (fun x => by
    unfold dZeroMetricLtDecider
    dsimp only
    cases decodeLossTableData (Nat.unpair x).1 <;>
      cases decodeRatRep (Nat.unpair x).2 <;> rfl)

/-- At `D = 0`, every metric table `T ∈ M_{L,H}^{metr}` has `R_J(T, 0) = log2 |X|`, yielding
    a uniform computable decider for `{(T, r) | R_J(T, 0) < r}` reducing to `|X|^b < 2^a`. -/
theorem d_zero_input_cutpoint_decidable :
    mathlibComputableModel.ComputablePred1 dZeroMetricLtDecider ∧
    ∀ (L H : ℚ), 0 < L → L < H → H ≤ 2 * L →
      ∀ (T : MetricLossTable), InMetricClassLH L H T →
        (R_J T.toLossTable 0 (le_refl 0) = log2 (T.X : ℝ) ∧
        (∀ (a b : ℕ), 0 < b →
          (R_J T.toLossTable 0 (le_refl 0) < (a : ℝ) / (b : ℝ) ↔ T.X ^ b < 2 ^ a)) ∧
        ∀ (r : ℚ),
          dZeroMetricLtDecider (Nat.pair (encodeMetricTable T) (encodeRat r)) = true ↔
            R_J T.toLossTable 0 (le_refl 0) < (r : ℝ)) := by
  have hprim : Primrec dZeroMetricLtDecider := primrec_dZeroMetricLtDecider
  refine ⟨primrec_to_compPred1 hprim, fun L H _ _ _ T hT => ?_⟩
  have hRJ0 := metric_D_zero_R_J_eq_log2 T L H hT
  have hiff_ab : ∀ a b : ℕ, 0 < b →
      (R_J T.toLossTable 0 (le_refl 0) < (a : ℝ) / (b : ℝ) ↔ T.X ^ b < 2 ^ a) := by
    intro a b hb
    rw [hRJ0]
    have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hX_posR : (0 : ℝ) < (T.X : ℝ) := Nat.cast_pos.mpr T.hX
    rw [lt_div_iff₀ hb_posR, mul_comm, ← log2_pow_eq hX_posR b,
      show (a : ℝ) = log2 (((2 ^ a : ℕ) : ℝ)) by
        rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num) a, log2_two, mul_one]]
    constructor
    · intro hlog
      have hlog' : Real.log ((T.X : ℝ) ^ b) < Real.log ((2 : ℝ) ^ a) := by
        unfold log2 at hlog
        rw [Nat.cast_pow, Nat.cast_ofNat] at hlog
        exact (div_lt_div_iff_of_pos_right log_two_pos).mp hlog
      have hcast : (T.X : ℝ) ^ b < (2 : ℝ) ^ a :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog'
      exact_mod_cast hcast
    · intro hlt
      have hcast : (T.X : ℝ) ^ b < (2 : ℝ) ^ a := by exact_mod_cast hlt
      have hlog' : Real.log ((T.X : ℝ) ^ b) < Real.log ((2 : ℝ) ^ a) :=
        Real.log_lt_log (by positivity) hcast
      unfold log2
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (div_lt_div_iff_of_pos_right log_two_pos).mpr hlog'
  refine ⟨hRJ0, hiff_ab, fun r => ?_⟩
  obtain ⟨_, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
  change dZeroMetricLtDecider (Nat.pair (encodeLossTable T.toLossTable) (encodeRat r)) = true ↔
    R_J T.toLossTable 0 (le_refl 0) < (r : ℝ)
  unfold dZeroMetricLtDecider
  rw [Nat.unpair_pair]; dsimp only; rw [hdec, decodeRatRep_encodeRat]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ratRepLt_iff, ratRepToRat_ratToRatRep]
  have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  rw [h0]
  constructor
  · rintro ⟨hr_pos, hpow⟩
    have hrR : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      have hnat : (r.num : ℝ) = (r.num.natAbs : ℝ) := by
        have h1 : ((r.num.natAbs : ℤ) : ℝ) = (r.num : ℝ) :=
          congrArg ((↑) : ℤ → ℝ) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le)
        rw [Int.cast_natCast] at h1
        exact h1.symm
      have hdiv : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
        have hq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        calc
          (r : ℝ) = (((r.num : ℚ) / (r.den : ℚ) : ℚ) : ℝ) := congrArg ((↑) : ℚ → ℝ) hq
          _ = (r.num : ℝ) / (r.den : ℝ) := by push_cast; rfl
      rw [hdiv, hnat]
    rw [hrR]
    exact (hiff_ab r.num.natAbs r.den r.den_pos).mpr hpow
  · intro hlt
    have hr_posR : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt (R_J_nonneg _ _ _) hlt
    have hr_pos : 0 < r := Rat.cast_pos.mp hr_posR
    refine ⟨hr_pos, ?_⟩
    have hrR : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      have hnat : (r.num : ℝ) = (r.num.natAbs : ℝ) := by
        have h1 : ((r.num.natAbs : ℤ) : ℝ) = (r.num : ℝ) :=
          congrArg ((↑) : ℤ → ℝ) (Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le)
        rw [Int.cast_natCast] at h1
        exact h1.symm
      have hdiv : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
        have hq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
        calc
          (r : ℝ) = (((r.num : ℚ) / (r.den : ℚ) : ℚ) : ℝ) := congrArg ((↑) : ℚ → ℝ) hq
          _ = (r.num : ℝ) / (r.den : ℝ) := by push_cast; rfl
      rw [hdiv, hnat]
    rw [hrR] at hlt
    exact (hiff_ab r.num.natAbs r.den r.den_pos).mp hlt

end UnconditionalPositive

/-! ## Section 2: Asymmetric Two-Scale Metric Embedding `(21.6)` & Exact `(21.5)` Algebra -/

section TwoScaleAndConvexity

/-- Canonical bijection `((Fin Xbin × Fin K) × Fin M1) ⊕ (Fin Abin × Fin K) ≃ Fin (...)`. -/
def twoScaleEquiv (Xbin K M1 Abin : ℕ) :
    ((Fin Xbin × Fin K) × Fin M1) ⊕ (Fin Abin × Fin K) ≃
      Fin (Xbin * K * M1 + Abin * K) :=
  (Equiv.sumCongr
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin M1))).trans finProdFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv

/-- Live letter `(x, u, v)` embedded into `Fin (Xbin * K * M1 + Abin * K)`. -/
def twoScaleLive (Xbin K M1 Abin : ℕ) (x : Fin Xbin) (u : Fin K) (v : Fin M1) :
    Fin (Xbin * K * M1 + Abin * K) :=
  twoScaleEquiv Xbin K M1 Abin (Sum.inl ((x, u), v))

/-- Auxiliary letter `(a, u)` embedded into `Fin (Xbin * K * M1 + Abin * K)`. -/
def twoScaleAux (Xbin K M1 Abin : ℕ) (a : Fin Abin) (u : Fin K) :
    Fin (Xbin * K * M1 + Abin * K) :=
  twoScaleEquiv Xbin K M1 Abin (Sum.inr (a, u))

/-- Pairwise distance `(21.6)` in normalized `{0, L, H}` units on the disjoint sum. -/
def twoScalePairDist (ρ : LossTable) (L H : ℚ) (K M1 : ℕ) (q : Fin ρ.Q)
    (a b : ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K)) : ℚ :=
  if a = b then 0
  else match a, b with
    | Sum.inl _, Sum.inl _ => H
    | Sum.inr _, Sum.inr _ => L
    | Sum.inl ((x, u), _), Sum.inr (act, u') =>
        if u = u' ∧ ρ.c x q act = 0 then L else H
    | Sum.inr (act, u'), Sum.inl ((x, u), _) =>
        if u = u' ∧ ρ.c x q act = 0 then L else H

lemma twoScalePairDist_bounds (ρ : LossTable) (L H : ℚ) (K M1 : ℕ) (q : Fin ρ.Q)
    (hLH : L < H) (a b : ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K)) (hab : a ≠ b) :
    L ≤ twoScalePairDist ρ L H K M1 q a b ∧ twoScalePairDist ρ L H K M1 q a b ≤ H := by
  unfold twoScalePairDist
  simp only [hab, ↓reduceIte]
  rcases a with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rcases b with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> dsimp only
  · exact ⟨hLH.le, le_rfl⟩
  · split_ifs
    · exact ⟨le_rfl, hLH.le⟩
    · exact ⟨hLH.le, le_rfl⟩
  · split_ifs
    · exact ⟨le_rfl, hLH.le⟩
    · exact ⟨hLH.le, le_rfl⟩
  · exact ⟨le_rfl, hLH.le⟩

lemma twoScalePairDist_nonneg (ρ : LossTable) (L H : ℚ) (K M1 : ℕ) (q : Fin ρ.Q)
    (hL : 0 < L) (hLH : L < H) (a b : ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K)) :
    0 ≤ twoScalePairDist ρ L H K M1 q a b := by
  by_cases hab : a = b
  · simp [twoScalePairDist, hab]
  · exact le_trans hL.le (twoScalePairDist_bounds ρ L H K M1 q hLH a b hab).1

/-- Asymmetric two-scale metric embedding `T^+` (`(21.6)`) over
    `X^+ = (X_bin × [K] × [M1]) ⊔ (A_bin × [K])`. -/
def buildTwoScaleMetric (ρ : LossTable)
    (_hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) : MetricLossTable where
  X := ρ.X * K * M1 + ρ.A * K
  Q := ρ.Q
  A := ρ.X * K * M1 + ρ.A * K
  hX := Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos ρ.hX hK) hM1) (ρ.A * K)
  hQ := ρ.hQ
  hA := Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos ρ.hX hK) hM1) (ρ.A * K)
  c := fun i q j =>
    twoScalePairDist ρ L H K M1 q
      ((twoScaleEquiv ρ.X K M1 ρ.A).symm i)
      ((twoScaleEquiv ρ.X K M1 ρ.A).symm j)
  h_bounds := fun i q j => by
    by_cases hij : (twoScaleEquiv ρ.X K M1 ρ.A).symm i =
        (twoScaleEquiv ρ.X K M1 ρ.A).symm j
    · simp [twoScalePairDist, hij]
    · have hb := twoScalePairDist_bounds ρ L H K M1 q hLH _ _ hij
      exact ⟨le_trans hL.le hb.1, le_trans hb.2 hH1⟩
  h_row_min := fun i q => ⟨i, by simp [twoScalePairDist]⟩
  eq_dim := rfl
  diag_zero := fun i q => by simp [twoScalePairDist]
  symm := fun i j _ => by
    dsimp [twoScalePairDist]
    by_cases hij : (twoScaleEquiv ρ.X K M1 ρ.A).symm i =
        (twoScaleEquiv ρ.X K M1 ρ.A).symm j
    · rw [hij]
    · have hji : (twoScaleEquiv ρ.X K M1 ρ.A).symm j ≠
          (twoScaleEquiv ρ.X K M1 ρ.A).symm i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte]
      rcases (twoScaleEquiv ρ.X K M1 ρ.A).symm i with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;>
        rcases (twoScaleEquiv ρ.X K M1 ρ.A).symm j with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rfl
  tri := fun i j k q => by
    let a := (twoScaleEquiv ρ.X K M1 ρ.A).symm i
    let b := (twoScaleEquiv ρ.X K M1 ρ.A).symm j
    let c := (twoScaleEquiv ρ.X K M1 ρ.A).symm k
    change twoScalePairDist ρ L H K M1 q a c ≤
      twoScalePairDist ρ L H K M1 q a b + twoScalePairDist ρ L H K M1 q b c
    by_cases hac : a = c
    · rw [hac]
      simp only [twoScalePairDist, ↓reduceIte]
      exact add_nonneg (twoScalePairDist_nonneg ρ L H K M1 q hL hLH c b)
        (twoScalePairDist_nonneg ρ L H K M1 q hL hLH b c)
    · by_cases hab : a = b
      · rw [hab]; simp [twoScalePairDist]
      · by_cases hbc : b = c
        · rw [hbc]; simp [twoScalePairDist]
        · have h1 := (twoScalePairDist_bounds ρ L H K M1 q hLH a c hac).2
          have h2 := (twoScalePairDist_bounds ρ L H K M1 q hLH a b hab).1
          have h3 := (twoScalePairDist_bounds ρ L H K M1 q hLH b c hbc).1
          linarith [hH2L]

/-- Generic proof that `buildTwoScaleMetric` belongs to `InMetricClassLH L H` for every binary
    base `ρ`, `K ≥ 1`, `M1 ≥ 1`, and `0 < L < H ≤ 2L` (`H ≤ 1`), covering all 8 live/aux
    triangle combinations algebraically. -/
theorem two_scale_metric_is_InMetricClassLH (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) :
    let Tplus := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
    InMetricClassLH L H Tplus ∧
    Tplus.X = ρ.X * K * M1 + ρ.A * K ∧
    Tplus.Q = ρ.Q ∧
    Tplus.A = ρ.X * K * M1 + ρ.A * K := by
  intro Tplus
  refine ⟨⟨hL, hLH, hH2L, fun i j _ hij => ?_⟩, rfl, rfl, rfl⟩
  dsimp [Tplus, buildTwoScaleMetric] at i j hij ⊢
  have hij' : i ≠ j := fun h => hij (congrArg Fin.val h)
  have hne : (twoScaleEquiv ρ.X K M1 ρ.A).symm i ≠
      (twoScaleEquiv ρ.X K M1 ρ.A).symm j :=
    fun h => hij' ((twoScaleEquiv ρ.X K M1 ρ.A).symm.injective h)
  dsimp [twoScalePairDist]
  simp only [hne, ↓reduceIte]
  rcases (twoScaleEquiv ρ.X K M1 ρ.A).symm i with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;>
    rcases (twoScaleEquiv ρ.X K M1 ρ.A).symm j with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩
  · exact Or.inr rfl
  · dsimp only; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · dsimp only; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inl rfl

lemma twoScaleMetric_live_live (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) (q : Fin ρ.Q)
    (x x' : Fin ρ.X) (u u' : Fin K) (v v' : Fin M1) :
    (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c
      (twoScaleLive ρ.X K M1 ρ.A x u v) q (twoScaleLive ρ.X K M1 ρ.A x' u' v') =
      if (x, u, v) = (x', u', v') then 0 else H := by
  dsimp [buildTwoScaleMetric, twoScaleLive, twoScalePairDist]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases h : (x, u, v) = (x', u', v')
  · obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
    simp
  · have hne : (Sum.inl ((x, u), v) :
        ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K)) ≠ Sum.inl ((x', u'), v') := by
      intro heq
      have h1 := Sum.inl.inj heq
      apply h
      have hxu := congrArg Prod.fst h1
      have hv := congrArg Prod.snd h1
      have hx := congrArg Prod.fst hxu
      have hu := congrArg Prod.snd hxu
      subst hx hu hv
      rfl
    simp [h, hne]

lemma twoScaleMetric_live_aux (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) (q : Fin ρ.Q)
    (x : Fin ρ.X) (u : Fin K) (v : Fin M1) (act : Fin ρ.A) (u' : Fin K) :
    (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c
      (twoScaleLive ρ.X K M1 ρ.A x u v) q (twoScaleAux ρ.X K M1 ρ.A act u') =
      if u = u' ∧ ρ.c x q act = 0 then L else H := by
  dsimp [buildTwoScaleMetric, twoScaleLive, twoScaleAux, twoScalePairDist]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hne : (Sum.inl ((x, u), v) :
      ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K)) ≠ Sum.inr (act, u') := by
    intro h; cases h
  simp [hne]

lemma twoScaleMetric_aux_aux (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) (q : Fin ρ.Q)
    (act act' : Fin ρ.A) (u u' : Fin K) :
    (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c
      (twoScaleAux ρ.X K M1 ρ.A act u) q (twoScaleAux ρ.X K M1 ρ.A act' u') =
      if (act, u) = (act', u') then 0 else L := by
  dsimp [buildTwoScaleMetric, twoScaleAux, twoScalePairDist]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases h : (act, u) = (act', u')
  · cases h; simp
  · have hne : (Sum.inr (act, u) :
        ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K)) ≠ Sum.inr (act', u') := by
      intro heq; exact h (Sum.inr.inj heq)
    simp [h, hne]

lemma twoScaleMetric_live_aux_eq_affine (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) (q : Fin ρ.Q)
    (x : Fin ρ.X) (u : Fin K) (v : Fin M1) (act : Fin ρ.A) :
    ((buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1).c
      (twoScaleLive ρ.X K M1 ρ.A x u v) q (twoScaleAux ρ.X K M1 ρ.A act u) : ℝ) =
      (L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c x q act : ℝ) := by
  rw [twoScaleMetric_live_aux]
  rcases hbin x q act with h0 | h1
  · simp [h0]
  · rw [h1]; simp

/-- Unscaled linear deficit `r_t'(x) = 1 - ((P_0 - 1) / d_0) * (x - d_0)` in `(21.5)`. -/
noncomputable def step2Deficit (P0 d0 x : ℝ) : ℝ :=
  1 - ((P0 - 1) / d0) * (x - d0)

/-- Supporting lower line `M_lin(x) = r_eff + s_bit * (d_0 - x)` in `(21.5)`. -/
noncomputable def step2Linear (P0 d0 c0 x : ℝ) : ℝ :=
  (1 + (7 / 16 : ℝ) * c0) + ((P0 - 1) / d0) * (1 + c0 / 2) * (d0 - x)

/-- Step 2 exact quadratic identity `(21.5)` and 3-point convexity extension across
    `x_* < d_0 < x_1`: any nonnegative convex function `f` on `[0, 1]` satisfying the
    scaled quadratic bound `α * (r_t'(x) + c_0 * r_t'(x)^2) ≤ f x` on `[d_0, x_1)`,
    `f d_0 ≥ α * (1 + c_0)`, and `f x_1 = 0` dominates `max 0 (α * M_lin(x))` on all
    `x ∈ [0, 1]`. -/
theorem step2_exact_quadratic_identity_21_5 (P0 d0 c0 x : ℝ) (hd0 : d0 ≠ 0) :
    (step2Deficit P0 d0 x + c0 * (step2Deficit P0 d0 x) ^ 2) - step2Linear P0 d0 c0 x =
      c0 * (step2Deficit P0 d0 x - 1 / 4) ^ 2 ∧
    step2Linear P0 d0 c0 d0 = 1 + (7 / 16 : ℝ) * c0 ∧
    (P0 ≠ 1 → step2Linear P0 d0 c0 (d0 * P0 / (P0 - 1)) = -(1 / 16 : ℝ) * c0) ∧
    (1 < P0 → 0 < d0 → 0 ≤ c0 → 0 ≤ (1 - d0) * P0 - 1 →
      ∀ (α : ℝ) (f : ℝ → ℝ), 0 ≤ α →
        (∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ f y) →
        (∀ a b lam, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ lam → lam ≤ 1 →
          f (lam * a + (1 - lam) * b) ≤ lam * f a + (1 - lam) * f b) →
        α * (1 + c0) ≤ f d0 →
        f (d0 * P0 / (P0 - 1)) = 0 →
        (∀ y, d0 ≤ y → y < d0 * P0 / (P0 - 1) →
          α * (step2Deficit P0 d0 y + c0 * (step2Deficit P0 d0 y) ^ 2) ≤ f y) →
        ∀ y, 0 ≤ y → y ≤ 1 → max 0 (α * step2Linear P0 d0 c0 y) ≤ f y) := by
  have hid : (step2Deficit P0 d0 x + c0 * (step2Deficit P0 d0 x) ^ 2) -
      step2Linear P0 d0 c0 x = c0 * (step2Deficit P0 d0 x - 1 / 4) ^ 2 := by
    unfold step2Deficit step2Linear
    field [hd0]
  have hd0_val : step2Linear P0 d0 c0 d0 = 1 + (7 / 16 : ℝ) * c0 := by
    unfold step2Linear
    ring
  have hx1_val : P0 ≠ 1 → step2Linear P0 d0 c0 (d0 * P0 / (P0 - 1)) = -(1 / 16 : ℝ) * c0 := by
    intro hP1
    have hsub : P0 - 1 ≠ 0 := sub_ne_zero.mpr hP1
    unfold step2Linear
    field [hd0, hsub]
  refine ⟨hid, hd0_val, hx1_val, ?_⟩
  intro hP0_gt1 hd0_pos hc0_nn hx1_le1 α f hα_nn hf_nn hf_conv hf_d0 hf_x1 hf_mid y hy0 hy1
  let x1 : ℝ := d0 * P0 / (P0 - 1)
  have hP01_pos : 0 < P0 - 1 := sub_pos.mpr hP0_gt1
  have hx1_gt_d0 : d0 < x1 := by
    dsimp [x1]
    rw [lt_div_iff₀ hP01_pos]
    nlinarith
  have hx1_le1' : x1 ≤ 1 := by
    dsimp [x1]
    rw [div_le_one hP01_pos]
    linarith
  have hd0_le1 : d0 ≤ 1 := le_trans hx1_gt_d0.le hx1_le1'
  refine max_le (hf_nn y hy0 hy1) ?_
  by_cases hy_lt : y < d0
  · by_contra hlt_not
    have hlt : f y < α * step2Linear P0 d0 c0 y := lt_of_not_ge hlt_not
    have hden_pos : 0 < x1 - y := by linarith
    let lam : ℝ := (x1 - d0) / (x1 - y)
    have hlam_pos : 0 < lam := div_pos (by linarith) hden_pos
    have hlam_lt1 : lam < 1 := (div_lt_one hden_pos).mpr (by linarith)
    have h1mlam_nn : 0 ≤ 1 - lam := by linarith
    have hcomb_eq : lam * y + (1 - lam) * x1 = d0 := by
      dsimp [lam]
      field_simp [hden_pos.ne']; ring
    have hconv_d0 := hf_conv y x1 lam hy0 hy1 (by linarith [hd0_pos]) hx1_le1' hlam_pos.le
      hlam_lt1.le
    rw [hcomb_eq, hf_x1, mul_zero, add_zero] at hconv_d0
    have hlin_comb : step2Linear P0 d0 c0 d0 =
        lam * step2Linear P0 d0 c0 y + (1 - lam) * step2Linear P0 d0 c0 x1 := by
      unfold step2Linear
      rw [← hcomb_eq]
      ring
    have hlin_x1 : step2Linear P0 d0 c0 x1 = -(1 / 16 : ℝ) * c0 := hx1_val hP0_gt1.ne'
    have hf_d0_lt : f d0 < α * step2Linear P0 d0 c0 d0 + α * ((1 - lam) * ((1 / 16 : ℝ) * c0)) := by
      have hmul := mul_lt_mul_of_pos_left hlt hlam_pos
      have h1 : lam * f y < lam * (α * step2Linear P0 d0 c0 y) := hmul
      have h2 : α * step2Linear P0 d0 c0 d0 =
          lam * (α * step2Linear P0 d0 c0 y) + (1 - lam) * (α * step2Linear P0 d0 c0 x1) := by
        rw [hlin_comb]; ring
      rw [hlin_x1] at h2
      linarith
    have hslack_le : (1 - lam) * ((1 / 16 : ℝ) * c0) ≤ (9 / 16 : ℝ) * c0 := by
      have hle1 : 1 - lam ≤ 1 := by linarith
      have hle2 : (1 - lam) * ((1 / 16 : ℝ) * c0) ≤ 1 * ((1 / 16 : ℝ) * c0) :=
        mul_le_mul_of_nonneg_right hle1 (by positivity)
      linarith
    have hmul_slack : α * ((1 - lam) * ((1 / 16 : ℝ) * c0)) ≤ α * ((9 / 16 : ℝ) * c0) :=
      mul_le_mul_of_nonneg_left hslack_le hα_nn
    have hbound_d0 : α * step2Linear P0 d0 c0 d0 + α * ((9 / 16 : ℝ) * c0) = α * (1 + c0) := by
      rw [hd0_val]; ring
    linarith
  · have hy_ge : d0 ≤ y := not_lt.mp hy_lt
    by_cases hy_mid : y < x1
    · have hid_y : (step2Deficit P0 d0 y + c0 * (step2Deficit P0 d0 y) ^ 2) -
          step2Linear P0 d0 c0 y = c0 * (step2Deficit P0 d0 y - 1 / 4) ^ 2 := by
        unfold step2Deficit step2Linear
        field [hd0_pos.ne']
      have hsq_nn : 0 ≤ c0 * (step2Deficit P0 d0 y - 1 / 4) ^ 2 :=
        mul_nonneg hc0_nn (sq_nonneg _)
      have hlin_le : step2Linear P0 d0 c0 y ≤
          step2Deficit P0 d0 y + c0 * (step2Deficit P0 d0 y) ^ 2 := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hlin_le hα_nn) (hf_mid y hy_ge hy_mid)
    · have hy_ge_x1 : x1 ≤ y := not_lt.mp hy_mid
      have hs_nn : 0 ≤ ((P0 - 1) / d0) * (1 + c0 / 2) := by positivity
      have hlin_le_x1 : step2Linear P0 d0 c0 y ≤ step2Linear P0 d0 c0 x1 := by
        unfold step2Linear
        have hsub : d0 - y ≤ d0 - x1 := by linarith
        linarith [mul_le_mul_of_nonneg_left hsub hs_nn]
      have hlin_le0 : step2Linear P0 d0 c0 y ≤ 0 := by
        rw [hx1_val hP0_gt1.ne'] at hlin_le_x1
        linarith [show -(1 / 16 : ℝ) * c0 ≤ 0 by linarith]
      have hmul_le0 : α * step2Linear P0 d0 c0 y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα_nn hlin_le0
      exact le_trans hmul_le0 (hf_nn y hy0 hy1)

end TwoScaleAndConvexity

/-! ## Section 3: Parameter Consistency (`Step 3`) & YES Achievability (`Step 4`, `(21.7)`) -/

section Step3AndStep4

/-- Step 3 parameter consistency:
    1. For every `0 < p < q < 2p` and `d_0 = 1/10`, there exists `η ∈ (0, 1/4)` giving
       `(1 - η)(p + (q-p)d_0) / ((1 + (1-η)d_0)(q-p)) > 1`.
    2. Whenever `s_bit` and `r_eff` satisfy the asymptotic threshold inequalities, we obtain
       `c_M > 0`, `S_* (p+q)/2 - (c_M + 1) > 0`, `c_K > 0`, `S_* q > c_K + c_M + 1`, and
       `S_yes - S_* = (r_eff - r_yes) / (p + (q - p) d_0) > 0`.
    3. Sufficiently large `(P_0, L_per_t)` (with overhead `ovh ≥ 0`) always satisfy those
       threshold inequalities. -/
theorem step3_parameter_consistency (p q : ℕ) (hp : 0 < p) (hpq : p < q) (hq2p : q < 2 * p) :
    let d0 : ℚ := 1 / 10
    (∃ η : ℚ, 0 < η ∧ η < 1 / 4 ∧
      1 < (1 - η) * ((p : ℚ) + ((q : ℚ) - (p : ℚ)) * d0) /
        ((1 + (1 - η) * d0) * ((q : ℚ) - (p : ℚ)))) ∧
    (∀ (r_eff r_yes s_bit : ℝ), 0 ≤ r_yes → r_yes < r_eff → 0 < s_bit →
      let S_star := s_bit / ((q : ℝ) - (p : ℝ))
      let c_M := S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) - (1 - r_eff)
      let slack_mid := S_star * (((p : ℝ) + (q : ℝ)) / 2) - (c_M + 1)
      let c_K := slack_mid / 2
      let S_yes := (c_M + 1 - r_yes) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))
      1 < S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) →
      r_eff < (1 / 2 - (d0 : ℝ)) * s_bit →
      0 < c_M ∧ 0 < slack_mid ∧ 0 < c_K ∧
        c_K + c_M + 1 < S_star * (((p : ℝ) + (q : ℝ)) / 2) ∧
        c_K + c_M + 1 < S_star * (q : ℝ) ∧
        S_star < S_yes ∧
        S_yes - S_star = (r_eff - r_yes) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) ∧
    (∀ (c0 : ℝ) (_ : 0 < c0) (_ : c0 ≤ 1) (ovh : ℝ) (_ : 0 ≤ ovh),
      ∃ (η : ℚ), 0 < η ∧ η < 1 / 4 ∧
      ∃ P0_min : ℝ, 2 ≤ P0_min ∧ ∀ P0 : ℝ, P0_min ≤ P0 →
        let d19 : ℝ := (1 - (η : ℝ)) * (d0 : ℝ)
        let L_per_t : ℝ := (1 + 1 / d19) * (P0 + ovh)
        let r_eff : ℝ := (1 + (7 / 16 : ℝ) * c0) / L_per_t
        let r_yes : ℝ := 1 / L_per_t
        let s_bit : ℝ := (P0 - 1) / ((d0 : ℝ) * L_per_t) * (1 + c0 / 2)
        let S_star := s_bit / ((q : ℝ) - (p : ℝ))
        0 ≤ r_yes ∧ r_yes < r_eff ∧ 0 < s_bit ∧
          1 < S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) ∧
          r_eff < (1 / 2 - (d0 : ℝ)) * s_bit) := by
  intro d0
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp
  have hqpQ : (0 : ℚ) < (q : ℚ) - (p : ℚ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq
    linarith
  have h2pqQ : (0 : ℚ) < 2 * (p : ℚ) - (q : ℚ) := by
    have : (q : ℚ) < 2 * (p : ℚ) := by exact_mod_cast hq2p
    linarith
  let η : ℚ := min (1 / 8 : ℚ) ((2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos h2pqQ (by positivity))
  have hη_lt : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_ratio : 1 < (1 - η) * ((p : ℚ) + ((q : ℚ) - (p : ℚ)) * d0) /
      ((1 + (1 - η) * d0) * ((q : ℚ) - (p : ℚ))) := by
    have h1m_pos : 0 < 1 - η := by linarith
    have hden_pos : 0 < (1 + (1 - η) * d0) * ((q : ℚ) - (p : ℚ)) := by
      have hd0_pos : (0 : ℚ) < d0 := by norm_num
      positivity
    rw [one_lt_div hden_pos]
    have hηp : η * (p : ℚ) ≤ (2 * (p : ℚ) - (q : ℚ)) / 4 := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 8 : ℚ)
        ((2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)))) hpQ.le
      have heq : (2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)) * (p : ℚ) =
          (2 * (p : ℚ) - (q : ℚ)) / 4 := by
        field [hpQ.ne']
      linarith
    nlinarith
  refine ⟨⟨η, hη_pos, hη_lt, hη_ratio⟩, ?_, ?_⟩
  · intro r_eff r_yes s_bit hry0 hry_lt hs_pos S_star c_M slack_mid c_K S_yes hcM1 hmid1
    have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by exact_mod_cast hqpQ
    have hden_pos : 0 < (p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hd0R : (0 : ℝ) < (d0 : ℝ) := by norm_num
      positivity
    have hcM_pos : 0 < c_M := by dsimp [c_M]; linarith
    have hmid_eq : slack_mid = (1 / 2 - (d0 : ℝ)) * s_bit - r_eff := by
      dsimp [slack_mid, c_M, S_star]
      field [hqpR.ne']
    have hslack_pos : 0 < slack_mid := by rw [hmid_eq]; linarith
    have hcK_pos : 0 < c_K := by dsimp [c_K]; linarith
    have hmid_gt : c_K + c_M + 1 < S_star * (((p : ℝ) + (q : ℝ)) / 2) := by
      dsimp [c_K, slack_mid] at hslack_pos ⊢; linarith
    have hq_gt : c_K + c_M + 1 < S_star * (q : ℝ) := by
      have hS_pos : 0 < S_star := div_pos hs_pos hqpR
      have hhalf_lt : ((p : ℝ) + (q : ℝ)) / 2 < (q : ℝ) := by linarith
      have hm := mul_lt_mul_of_pos_left hhalf_lt hS_pos
      linarith
    have hSyes_sub : S_yes - S_star =
        (r_eff - r_yes) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
      dsimp [S_yes, c_M]
      field [hden_pos.ne']
    have hSyes_gt : S_star < S_yes := by
      have hpos : 0 < (r_eff - r_yes) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) :=
        div_pos (sub_pos.mpr hry_lt) hden_pos
      linarith
    exact ⟨hcM_pos, hslack_pos, hcK_pos, hmid_gt, hq_gt, hSyes_gt, hSyes_sub⟩
  · intro c0 hc0_pos _ ovh hovh_nn
    refine ⟨η, hη_pos, hη_lt, ?_⟩
    have hη_ratioR : 1 < (1 - (η : ℝ)) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) /
        ((1 + (1 - (η : ℝ)) * (d0 : ℝ)) * ((q : ℝ) - (p : ℝ))) := by
      exact_mod_cast hη_ratio
    have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by exact_mod_cast hqpQ
    have hd0R : (0 : ℝ) < (d0 : ℝ) := by norm_num
    have h1mη_pos : 0 < 1 - (η : ℝ) := by
      have : (η : ℝ) < ((1 / 4 : ℚ) : ℝ) := Rat.cast_lt.mpr hη_lt
      norm_num at this; linarith
    let d19 : ℝ := (1 - (η : ℝ)) * (d0 : ℝ)
    have hd19_pos : 0 < d19 := mul_pos h1mη_pos hd0R
    let target : ℝ := (1 - (η : ℝ)) / (1 + d19)
    have hden_pos : 0 < (p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      positivity
    have htarget_gt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
        target := by
      dsimp [target, d19]
      rw [div_lt_div_iff₀ hden_pos (by positivity)]
      have h1 := (one_lt_div (by positivity : 0 < (1 + (1 - (η : ℝ)) * (d0 : ℝ)) *
        ((q : ℝ) - (p : ℝ)))).mp hη_ratioR
      linarith
    let ε_gap : ℝ := target - ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))
    have hε_pos : 0 < ε_gap := sub_pos.mpr htarget_gt
    have hcoeff_eq : target = (1 / ((d0 : ℝ) * (1 + 1 / d19))) := by
      dsimp [target, d19]
      field [hd0R.ne', h1mη_pos.ne', hd19_pos.ne']
    let B1 : ℝ := (target * (1 + ovh) / ε_gap) + 1
    let B2 : ℝ := (1 + (7 / 16 : ℝ) * c0) /
      ((1 / 2 - (d0 : ℝ)) * (((q : ℝ) - (p : ℝ)) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) + 1
    let P0_min : ℝ := max 2 (max B1 B2)
    refine ⟨P0_min, le_max_left _ _, fun P0 hP0 => ?_⟩
    have hP0_ge2 : 2 ≤ P0 := le_trans (le_max_left _ _) hP0
    have hP0_geB1 : B1 ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP0
    have hP0_geB2 : B2 ≤ P0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP0
    let L_per_t : ℝ := (1 + 1 / d19) * (P0 + ovh)
    have hLpt_pos : 0 < L_per_t := by
      dsimp [L_per_t]
      have : 0 < P0 + ovh := by linarith
      positivity
    let r_eff : ℝ := (1 + (7 / 16 : ℝ) * c0) / L_per_t
    let r_yes : ℝ := 1 / L_per_t
    let s_bit : ℝ := (P0 - 1) / ((d0 : ℝ) * L_per_t) * (1 + c0 / 2)
    let S_star : ℝ := s_bit / ((q : ℝ) - (p : ℝ))
    have hry0 : 0 ≤ r_yes := by dsimp [r_yes]; positivity
    have hry_lt : r_yes < r_eff := by
      dsimp [r_yes, r_eff]
      exact div_lt_div_of_pos_right (by linarith) hLpt_pos
    have hs_pos : 0 < s_bit := by
      dsimp [s_bit]
      have : 0 < P0 - 1 := by linarith
      positivity
    have hbase_gt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
        (P0 - 1) / ((d0 : ℝ) * L_per_t) := by
      have heq_sub : target - (P0 - 1) / ((d0 : ℝ) * L_per_t) =
          target * (1 + ovh) / (P0 + ovh) := by
        dsimp [L_per_t]
        rw [hcoeff_eq]
        have h1d : 0 < 1 + 1 / d19 := by positivity
        have hPo : 0 < P0 + ovh := by linarith
        field [hd0R.ne', h1d.ne', hPo.ne', hd19_pos.ne']
      have hdiv_lt : target * (1 + ovh) / (P0 + ovh) < ε_gap := by
        have hPo_gt : target * (1 + ovh) / ε_gap < P0 + ovh := by
          dsimp [B1] at hP0_geB1
          linarith
        rw [div_lt_iff₀ (by linarith : 0 < P0 + ovh)]
        have := (div_lt_iff₀ hε_pos).mp hPo_gt
        linarith
      dsimp [ε_gap] at hdiv_lt; linarith
    have hcM1 : 1 < S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
      have hs_gt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) < s_bit := by
        have h1c : (P0 - 1) / ((d0 : ℝ) * L_per_t) < s_bit := by
          dsimp [s_bit]
          have hpos : 0 < (P0 - 1) / ((d0 : ℝ) * L_per_t) := by
            have : 0 < P0 - 1 := by linarith
            positivity
          nlinarith
        exact lt_trans hbase_gt h1c
      dsimp [S_star]
      have h1 := mul_lt_mul_of_pos_right hs_gt hden_pos
      have hdiv_eq : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) *
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) = (q : ℝ) - (p : ℝ) :=
        div_mul_cancel₀ _ hden_pos.ne'
      rw [hdiv_eq] at h1
      rw [div_mul_eq_mul_div, lt_div_iff₀ hqpR, one_mul]
      linarith
    have hmid1 : r_eff < (1 / 2 - (d0 : ℝ)) * s_bit := by
      have hmin_s : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) < s_bit := by
        have h1c : (P0 - 1) / ((d0 : ℝ) * L_per_t) < s_bit := by
          dsimp [s_bit]
          have hpos : 0 < (P0 - 1) / ((d0 : ℝ) * L_per_t) := by
            have : 0 < P0 - 1 := by linarith
            positivity
          nlinarith
        exact lt_trans hbase_gt h1c
      have hd12 : (0 : ℝ) < 1 / 2 - (d0 : ℝ) := by
        have : (d0 : ℝ) = 1 / 10 := by norm_num
        linarith
      have hrhs_gt : (1 / 2 - (d0 : ℝ)) *
          (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) <
          (1 / 2 - (d0 : ℝ)) * s_bit := mul_lt_mul_of_pos_left hmin_s hd12
      have hlhs_lt : r_eff < (1 / 2 - (d0 : ℝ)) *
          (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by
        dsimp [r_eff, L_per_t]
        have h1d : 1 < 1 + 1 / d19 := by
          have : 0 < 1 / d19 := by positivity
          linarith
        have hPo : B2 ≤ P0 + ovh := by linarith
        have hden_big : (1 + (7 / 16 : ℝ) * c0) /
            ((1 / 2 - (d0 : ℝ)) * (((q : ℝ) - (p : ℝ)) /
              ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) < (1 + 1 / d19) * (P0 + ovh) := by
          have hB2_lt : (1 + (7 / 16 : ℝ) * c0) /
              ((1 / 2 - (d0 : ℝ)) * (((q : ℝ) - (p : ℝ)) /
                ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) < P0 + ovh := by
            dsimp [B2] at hP0_geB2
            linarith
          nlinarith [show (0 : ℝ) < P0 + ovh by linarith]
        have hden_small_pos : 0 < (1 / 2 - (d0 : ℝ)) *
            (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by positivity
        rw [div_lt_iff₀ (by positivity : 0 < (1 + 1 / d19) * (P0 + ovh))]
        have h2 := (div_lt_iff₀ hden_small_pos).mp hden_big
        linarith
      exact lt_trans hlhs_lt hrhs_gt
    exact ⟨hry0, hry_lt, hs_pos, hcM1, hmid1⟩

/-- Mode 2 clustering + projection upper bound for `buildTwoScaleMetric`: at budget
    `D₂ = L + (H - L) * d₀`, `K_J(T⁺, b, D₂) ≤ K^b * K_J(ρ, b, d₀)` for every `b : ℕ+`. -/
lemma two_scale_mode2_K_J_le (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (d0 : ℚ) (hd0 : 0 ≤ d0) (_hd01 : d0 ≤ 1) (b : ℕ+) :
    let Tplus := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
    let D2 : ℚ := L + (H - L) * d0
    have hD2 : 0 ≤ D2 := by nlinarith [hL, hLH, hd0]
    K_J Tplus.toLossTable b D2 hD2 ≤ K ^ b.1 * K_J ρ b d0 hd0 := by
  classical
  intro Tplus D2 hD2
  obtain ⟨hK_pow, hK1, cov₀, hcov₀, hfeas₀⟩ := K_J_spec ρ b d0 hd0
  let xFixed : Fin ρ.X := ⟨0, ρ.hX⟩
  let projX : Fin Tplus.X → Fin ρ.X := fun w =>
    match (twoScaleEquiv ρ.X K M1 ρ.A).symm w with
    | Sum.inl ((x, _), _) => x
    | Sum.inr _ => xFixed
  let projU : Fin Tplus.X → Fin K := fun w =>
    match (twoScaleEquiv ρ.X K M1 ρ.A).symm w with
    | Sum.inl ((_, u), _) => u
    | Sum.inr (_, u) => u
  let eU : Word K b.1 ≃ Fin (K ^ b.1) :=
    { toFun := fun u => Fin.cast (by simp [Fintype.card_fin])
        (Fintype.equivFin (Word K b.1) u)
      invFun := fun k => (Fintype.equivFin (Word K b.1)).symm
        (Fin.cast (by simp [Fintype.card_fin]) k)
      left_inv := fun u => by simp
      right_inv := fun k => by ext; simp }
  let K_tot : ℕ := K ^ b.1 * K_J ρ b d0 hd0
  have hK_tot_pos : 1 ≤ K_tot := Nat.mul_pos (pow_pos hK b.1) hK1
  let eIdx : Fin K_tot ≃ Fin (K ^ b.1) × Fin (K_J ρ b d0 hd0) :=
    finProdFinEquiv.symm
  let cov : Fin K_tot → Finset (Word Tplus.X b.1) := fun idx =>
    let p := eIdx idx
    Finset.univ.filter (fun w : Word Tplus.X b.1 =>
      (fun i => projU (w i)) = eU.symm p.1 ∧ (fun i => projX (w i)) ∈ cov₀ p.2)
  have hcov : ∀ w : Word Tplus.X b.1, ∃ idx, w ∈ cov idx := by
    intro w
    obtain ⟨k₀, hk₀⟩ := hcov₀ (fun i => projX (w i))
    refine ⟨eIdx.symm (eU (fun i => projU (w i)), k₀), ?_⟩
    dsimp [cov]
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [eIdx.apply_symm_apply]
    exact ⟨by simp, hk₀⟩
  have hfeas : ∀ idx, ∃ dec : JDecoder Tplus.toLossTable b.1,
      IsJFeasible Tplus.toLossTable b D2 (cov idx) dec := by
    intro idx
    let p := eIdx idx
    let uVec : Fin b.1 → Fin K := eU.symm p.1
    obtain ⟨dec₀, hdec₀⟩ := hfeas₀ p.2
    let pushProbs : Fin b.1 → Simplex ρ.A ρ.hA → Simplex Tplus.A Tplus.hA := fun i s =>
      { probs := fun z =>
          match (twoScaleEquiv ρ.X K M1 ρ.A).symm z with
          | Sum.inl _ => 0
          | Sum.inr (act, u') => if u' = uVec i then s.probs act else 0
        nonneg := fun z => by
          cases (twoScaleEquiv ρ.X K M1 ρ.A).symm z with
          | inl _ => exact le_rfl
          | inr au =>
            dsimp
            split_ifs
            · exact s.nonneg au.1
            · exact le_rfl
        sum_one := by
          let eSum := twoScaleEquiv ρ.X K M1 ρ.A
          have hsum_e : (∑ z : Fin Tplus.A, (match eSum.symm z with
              | Sum.inl _ => (0 : ℝ)
              | Sum.inr (act, u') => if u' = uVec i then s.probs act else 0)) =
              ∑ x : ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K),
                (match eSum.symm (eSum x) with
                | Sum.inl _ => (0 : ℝ)
                | Sum.inr (act, u') => if u' = uVec i then s.probs act else 0) := by
            dsimp [Tplus, buildTwoScaleMetric]
            exact (Equiv.sum_comp eSum (fun z : Fin (ρ.X * K * M1 + ρ.A * K) =>
              match eSum.symm z with
              | Sum.inl _ => (0 : ℝ)
              | Sum.inr (act, u') => if u' = uVec i then s.probs act else 0)).symm
          rw [hsum_e, Fintype.sum_sum_type]
          have hr_eq : ∀ au : Fin ρ.A × Fin K,
              (match eSum.symm (eSum (Sum.inr au)) with
               | Sum.inl _ => (0 : ℝ)
               | Sum.inr (act, u') => if u' = uVec i then s.probs act else 0) =
                if au.2 = uVec i then s.probs au.1 else 0 := fun au => by
            rw [eSum.symm_apply_apply]
          have hl_eq : ∀ xuv : (Fin ρ.X × Fin K) × Fin M1,
              (match eSum.symm (eSum (Sum.inl xuv)) with
               | Sum.inl _ => (0 : ℝ)
               | Sum.inr (act, u') => if u' = uVec i then s.probs act else 0) = 0 := fun xuv => by
            rw [eSum.symm_apply_apply]
          simp_rw [hl_eq, hr_eq]
          rw [Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
          have hinner : ∀ act : Fin ρ.A,
              (∑ u' : Fin K, if u' = uVec i then s.probs act else 0) = s.probs act := fun act => by
            simp
          simp_rw [hinner]
          exact s.sum_one }
    let dec : JDecoder Tplus.toLossTable b.1 := fun q i => pushProbs i (dec₀ q i)
    refine ⟨dec, fun w hw q => ?_⟩
    dsimp [cov] at hw
    rw [Finset.mem_filter] at hw
    obtain ⟨_, hu_eq, hx_mem⟩ := hw
    have hρ_bd := hdec₀ (fun i => projX (w i)) hx_mem q
    have hcoord : ∀ i : Fin b.1,
        (∑ z : Fin Tplus.A, (dec q i).probs z * (Tplus.c (w i) (q i) z : ℝ)) ≤
          (L : ℝ) + ((H : ℝ) - (L : ℝ)) *
            ∑ act : Fin ρ.A, (dec₀ q i).probs act * (ρ.c (projX (w i)) (q i) act : ℝ) := by
      intro i
      let eSum := twoScaleEquiv ρ.X K M1 ρ.A
      have hui : projU (w i) = uVec i := congrFun hu_eq i
      dsimp [Tplus, buildTwoScaleMetric] at q
      have hsum_e : (∑ z : Fin Tplus.A,
          (pushProbs i (dec₀ q i)).probs z * (Tplus.c (w i) (q i) z : ℝ)) =
          ∑ x : ((Fin ρ.X × Fin K) × Fin M1) ⊕ (Fin ρ.A × Fin K),
            (pushProbs i (dec₀ q i)).probs (eSum x) *
              (Tplus.c (w i) (q i) (eSum x) : ℝ) :=
        (Equiv.sum_comp eSum (fun z : Fin (ρ.X * K * M1 + ρ.A * K) =>
          (pushProbs i (dec₀ q i)).probs z * (Tplus.c (w i) (q i) z : ℝ))).symm
      rw [hsum_e, Fintype.sum_sum_type]
      have hl0 : ∀ xuv : (Fin ρ.X × Fin K) × Fin M1,
          (pushProbs i (dec₀ q i)).probs (eSum (Sum.inl xuv)) *
            (Tplus.c (w i) (q i) (eSum (Sum.inl xuv)) : ℝ) = 0 := fun xuv => by
        dsimp [pushProbs]
        rw [eSum.symm_apply_apply]
        simp
      simp_rw [hl0, Finset.sum_const_zero, zero_add]
      have hr_term : ∀ au : Fin ρ.A × Fin K,
          (pushProbs i (dec₀ q i)).probs (eSum (Sum.inr au)) *
            (Tplus.c (w i) (q i) (eSum (Sum.inr au)) : ℝ) =
            if au.2 = uVec i then
              (dec₀ q i).probs au.1 * (Tplus.c (w i) (q i) (eSum (Sum.inr au)) : ℝ)
            else 0 := fun au => by
        dsimp [pushProbs]
        rw [eSum.symm_apply_apply]
        by_cases hau : au.2 = uVec i <;> simp [hau]
      simp_rw [hr_term, Fintype.sum_prod_type]
      have hsum_u : ∀ act : Fin ρ.A,
          (∑ u' : Fin K, if u' = uVec i then
            (dec₀ q i).probs act * (Tplus.c (w i) (q i) (eSum (Sum.inr (act, u'))) : ℝ)
            else 0) =
          (dec₀ q i).probs act *
            (Tplus.c (w i) (q i) (twoScaleAux ρ.X K M1 ρ.A act (uVec i)) : ℝ) := fun act => by
        simp [twoScaleAux, eSum]
      simp_rw [hsum_u]
      have hpt : ∀ act : Fin ρ.A,
          (Tplus.c (w i) (q i) (twoScaleAux ρ.X K M1 ρ.A act (uVec i)) : ℝ) ≤
            (L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c (projX (w i)) (q i) act : ℝ) := by
        intro act
        have hwi_eq : w i = eSum (eSum.symm (w i)) := (eSum.apply_symm_apply (w i)).symm
        cases hsw : eSum.symm (w i) with
        | inl xuv =>
          rcases xuv with ⟨⟨x, u⟩, v⟩
          have hpx : projX (w i) = x := by dsimp [projX]; rw [hsw]
          have hpu : projU (w i) = u := by dsimp [projU]; rw [hsw]
          have hu_uVec : u = uVec i := hpu.symm.trans hui
          have hwi_live : w i = twoScaleLive ρ.X K M1 ρ.A x (uVec i) v := by
            rw [hwi_eq, hsw, hu_uVec]; rfl
          rw [hpx]
          dsimp [Tplus]
          rw [hwi_live]
          exact le_of_eq (twoScaleMetric_live_aux_eq_affine ρ hbin L H hL hLH hH2L hH1 K M1
            hK hM1 (q i) x (uVec i) v act)
        | inr au =>
          rcases au with ⟨act', u'⟩
          have hpu : projU (w i) = u' := by dsimp [projU]; rw [hsw]
          have hu_uVec : u' = uVec i := hpu.symm.trans hui
          have hwi_aux : w i = twoScaleAux ρ.X K M1 ρ.A act' (uVec i) := by
            rw [hwi_eq, hsw, hu_uVec]; rfl
          rw [hwi_aux]
          have hc_eq := twoScaleMetric_aux_aux ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1 (q i)
            act' act (uVec i) (uVec i)
          have hle_L : (Tplus.c (twoScaleAux ρ.X K M1 ρ.A act' (uVec i)) (q i)
              (twoScaleAux ρ.X K M1 ρ.A act (uVec i)) : ℝ) ≤ (L : ℝ) := by
            rw [hc_eq]
            split_ifs
            · simp only [Rat.cast_zero]; exact Rat.cast_nonneg.mpr hL.le
            · exact le_rfl
          have hρ_nn : 0 ≤ ((H : ℝ) - (L : ℝ)) *
              (ρ.c (projX (twoScaleAux ρ.X K M1 ρ.A act' (uVec i))) (q i) act : ℝ) :=
            mul_nonneg (sub_nonneg.mpr (Rat.cast_le.mpr hLH.le))
              (Rat.cast_nonneg.mpr (ρ.h_bounds _ _ _).1)
          linarith
      calc
        ∑ act : Fin ρ.A, (dec₀ q i).probs act *
            (Tplus.c (w i) (q i) (twoScaleAux ρ.X K M1 ρ.A act (uVec i)) : ℝ)
            ≤ ∑ act : Fin ρ.A, (dec₀ q i).probs act *
                ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c (projX (w i)) (q i) act : ℝ)) :=
              Finset.sum_le_sum (fun act _ => mul_le_mul_of_nonneg_left (hpt act)
                ((dec₀ q i).nonneg act))
        _ = (L : ℝ) * (∑ act : Fin ρ.A, (dec₀ q i).probs act) +
              ((H : ℝ) - (L : ℝ)) *
                ∑ act : Fin ρ.A, (dec₀ q i).probs act * (ρ.c (projX (w i)) (q i) act : ℝ) := by
              have hpt_add : ∀ act : Fin ρ.A, (dec₀ q i).probs act *
                  ((L : ℝ) + ((H : ℝ) - (L : ℝ)) * (ρ.c (projX (w i)) (q i) act : ℝ)) =
                  (L : ℝ) * (dec₀ q i).probs act + ((H : ℝ) - (L : ℝ)) *
                    ((dec₀ q i).probs act * (ρ.c (projX (w i)) (q i) act : ℝ)) :=
                fun _ => by ring
              rw [Finset.sum_congr rfl (fun act _ => hpt_add act), Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (L : ℝ) + ((H : ℝ) - (L : ℝ)) *
              ∑ act : Fin ρ.A, (dec₀ q i).probs act * (ρ.c (projX (w i)) (q i) act : ℝ) := by
              rw [(dec₀ q i).sum_one, mul_one]
    calc
      ∑ i : Fin b.1, ∑ z : Fin Tplus.A, (dec q i).probs z * (Tplus.c (w i) (q i) z : ℝ)
          ≤ ∑ i : Fin b.1, ((L : ℝ) + ((H : ℝ) - (L : ℝ)) *
              ∑ act : Fin ρ.A, (dec₀ q i).probs act * (ρ.c (projX (w i)) (q i) act : ℝ)) :=
            Finset.sum_le_sum (fun i _ => hcoord i)
      _ = (b.1 : ℝ) * (L : ℝ) + ((H : ℝ) - (L : ℝ)) *
            ∑ i : Fin b.1, ∑ act : Fin ρ.A,
              (dec₀ q i).probs act * (ρ.c (projX (w i)) (q i) act : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum]
      _ ≤ (b.1 : ℝ) * (L : ℝ) + ((H : ℝ) - (L : ℝ)) * ((b.1 : ℝ) * (d0 : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ_bd
              (sub_nonneg.mpr (Rat.cast_le.mpr hLH.le)))
      _ = (b.1 : ℝ) * (D2 : ℝ) := by dsimp [D2]; push_cast; ring
  have hK_tot_le : K_tot ≤ Tplus.X ^ b.1 := by
    have hX_le : K * ρ.X ≤ Tplus.X := by
      have h1 : K * ρ.X = ρ.X * K := Nat.mul_comm K ρ.X
      have h2 : ρ.X * K ≤ ρ.X * K * M1 := Nat.le_mul_of_pos_right _ hM1
      have h3 : ρ.X * K * M1 ≤ ρ.X * K * M1 + ρ.A * K := Nat.le_add_right _ _
      exact le_trans (le_of_eq h1) (le_trans h2 h3)
    calc
      K_tot = K ^ b.1 * K_J ρ b d0 hd0 := rfl
      _ ≤ K ^ b.1 * ρ.X ^ b.1 := Nat.mul_le_mul_left _ hK_pow
      _ = (K * ρ.X) ^ b.1 := (Nat.mul_pow K ρ.X b.1).symm
      _ ≤ Tplus.X ^ b.1 := Nat.pow_le_pow_left hX_le b.1
  exact Nat.find_min' (exists_exact_J_cover Tplus.toLossTable b D2 hD2)
    ⟨hK_tot_le, hK_tot_pos, cov, hcov, hfeas⟩

lemma two_scale_mode2_R_J_le (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (d0 : ℚ) (hd0 : 0 ≤ d0) (hd01 : d0 ≤ 1) :
    let Tplus := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
    let D2 : ℚ := L + (H - L) * d0
    have hD2 : 0 ≤ D2 := by nlinarith [hL, hLH, hd0]
    R_J Tplus.toLossTable D2 hD2 ≤ log2 (K : ℝ) + R_J ρ d0 hd0 := by
  intro Tplus D2 hD2
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hbdd : BddBelow (Set.range (fun b : ℕ+ =>
      log2 (K_J Tplus.toLossTable b D2 hD2 : ℝ) / (b.1 : ℝ))) :=
    ⟨0, by rintro _ ⟨b, rfl⟩
           exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ _ _ _))
             (Nat.cast_nonneg _)⟩
  have hle_b : ∀ b : ℕ+,
      R_J Tplus.toLossTable D2 hD2 ≤
        log2 (K : ℝ) + log2 (K_J ρ b d0 hd0 : ℝ) / (b.1 : ℝ) := by
    intro b
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hKJ_le := two_scale_mode2_K_J_le ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1 d0 hd0 hd01 b
    have hKJ_pos : (0 : ℝ) < (K_J Tplus.toLossTable b D2 hD2 : ℝ) :=
      Nat.cast_pos.mpr (K_J_ge_one _ _ _ _)
    have hK0_pos : (0 : ℝ) < (K_J ρ b d0 hd0 : ℝ) :=
      Nat.cast_pos.mpr (K_J_ge_one _ _ _ _)
    have hlog_le : log2 (K_J Tplus.toLossTable b D2 hD2 : ℝ) ≤
        (b.1 : ℝ) * log2 (K : ℝ) + log2 (K_J ρ b d0 hd0 : ℝ) := by
      have hcast : ((K ^ b.1 * K_J ρ b d0 hd0 : ℕ) : ℝ) =
          (K : ℝ) ^ b.1 * (K_J ρ b d0 hd0 : ℝ) := by push_cast; rfl
      have h1 := log2_le_log2 hKJ_pos (show (K_J Tplus.toLossTable b D2 hD2 : ℝ) ≤
          ((K ^ b.1 * K_J ρ b d0 hd0 : ℕ) : ℝ) from by exact_mod_cast hKJ_le)
      rw [hcast, log2_mul_add (pow_pos hK_posR b.1) hK0_pos, log2_pow_eq hK_posR b.1] at h1
      exact h1
    have hdiv_le : log2 (K_J Tplus.toLossTable b D2 hD2 : ℝ) / (b.1 : ℝ) ≤
        log2 (K : ℝ) + log2 (K_J ρ b d0 hd0 : ℝ) / (b.1 : ℝ) := by
      have h2 := div_le_div_of_nonneg_right hlog_le hb_pos.le
      rw [add_div, mul_div_cancel_left₀ _ hb_pos.ne'] at h2
      exact h2
    exact le_trans (ciInf_le hbdd b) hdiv_le
  have hle_sub : R_J Tplus.toLossTable D2 hD2 - log2 (K : ℝ) ≤ R_J ρ d0 hd0 := by
    refine le_ciInf (fun b => ?_)
    linarith [hle_b b]
  linarith

/-- Step 4 YES-side achievability `(21.7)` via Mode 1 (exact transmission) + Mode 2
    (clustering + `ρ` decoder projection) time-sharing. -/
theorem step4_yes_achievability_21_7 (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (p q : ℕ) (hp : 0 < p) (hpq : p < q)
    (Δ0 D L H : ℚ) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0)
    (hD0 : 0 < D) (hDL : D < L) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (d d0 : ℚ) (hd_eq : D = d * Δ0) (hd0 : 0 ≤ d0) (hd01 : d0 ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (L_scale c_K c_M r_yes : ℝ) (hLs : 0 < L_scale)
    (hA_le : ρ.A ≤ ρ.X * M1)
    (hlog_m : log2 (ρ.X : ℝ) ≤ L_scale)
    (hlog_K : log2 (K : ℝ) ≤ c_K * L_scale + 1)
    (hlog_M1 : log2 (M1 : ℝ) ≤ c_M * L_scale + 1)
    (hR_yes : R_J ρ d0 hd0 ≤ r_yes * L_scale) :
    have hL : 0 < L := by rw [hL_eq]; exact mul_pos (Nat.cast_pos.mpr hp) hΔ0
    have hLH : L < H := by
      rw [hL_eq, hH_eq]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hpq) hΔ0
    let Tplus := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
    R_J Tplus.toLossTable D hD0.le / L_scale ≤
      (c_K + c_M + 1) - (d : ℝ) * ((c_M + 1 - r_yes) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) + 3 / L_scale := by
  intro hL hLH Tplus
  let D2 : ℚ := L + (H - L) * d0
  have hD2_pos : 0 < D2 := by dsimp [D2]; nlinarith [hL, hLH, hd0]
  have hD2_gt_D : D < D2 := by dsimp [D2]; nlinarith [hLH, hd0, hDL]
  let α : ℚ := D / D2
  have hα0 : 0 ≤ α := div_nonneg hD0.le hD2_pos.le
  have hα1 : α ≤ 1 := (div_le_one hD2_pos).mpr hD2_gt_D.le
  have hmix : (1 - α) * 0 + α * D2 = D := by
    dsimp [α]
    field [hD2_pos.ne']
  have hconv := R_J_time_sharing_convex Tplus.toLossTable 0 D2 (1 - α)
    (le_refl 0) hD2_pos.le (sub_nonneg.mpr hα1) (by linarith)
  have h1m1mα : 1 - (1 - α) = α := by ring
  simp only [h1m1mα, hmix] at hconv
  have hMode1 : R_J Tplus.toLossTable 0 (le_refl 0) ≤ (c_K + c_M + 1) * L_scale + 3 := by
    have hord := rate_ordering_and_fekete Tplus.toLossTable 0 (le_refl 0) zero_le_one
    have hX_le : Tplus.X ≤ 2 * (ρ.X * K * M1) := by
      change ρ.X * K * M1 + ρ.A * K ≤ 2 * (ρ.X * K * M1)
      have hAK : ρ.A * K ≤ ρ.X * M1 * K := Nat.mul_le_mul_right K hA_le
      nlinarith
    have hN_pos : (0 : ℝ) < (ρ.X * K * M1 : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos ρ.hX hK) hM1
    have hX_pos : (0 : ℝ) < (Tplus.X : ℝ) := Nat.cast_pos.mpr Tplus.hX
    have hlog_X : log2 (Tplus.X : ℝ) ≤ (c_K + c_M + 1) * L_scale + 3 := by
      have h1 := log2_le_log2 hX_pos (show (Tplus.X : ℝ) ≤
          ((2 * (ρ.X * K * M1) : ℕ) : ℝ) from by exact_mod_cast hX_le)
      have hcast2 : ((2 * (ρ.X * K * M1) : ℕ) : ℝ) =
          2 * ((ρ.X : ℝ) * (K : ℝ) * (M1 : ℝ)) := by push_cast; ring
      have hXK_pos : (0 : ℝ) < (ρ.X : ℝ) * (K : ℝ) :=
        mul_pos (Nat.cast_pos.mpr ρ.hX) (Nat.cast_pos.mpr hK)
      rw [hcast2, log2_mul_add (by norm_num) (mul_pos hXK_pos (Nat.cast_pos.mpr hM1)), log2_two,
        log2_mul_add hXK_pos (Nat.cast_pos.mpr hM1),
        log2_mul_add (Nat.cast_pos.mpr ρ.hX) (Nat.cast_pos.mpr hK)] at h1
      linarith
    linarith [hord.2.1, hord.2.2.1, hord.2.2.2]
  have hMode2 := two_scale_mode2_R_J_le ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1 d0 hd0 hd01
  have hD2_eq : (D2 : ℝ) = (Δ0 : ℝ) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
    dsimp [D2]; rw [hL_eq, hH_eq]; push_cast; ring
  have hden_ne : (p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ) ≠ 0 := by
    have h1 : (0 : ℝ) < (D2 : ℝ) := Rat.cast_pos.mpr hD2_pos
    rw [hD2_eq] at h1
    exact right_ne_zero_of_mul h1.ne'
  have hαR : (α : ℝ) = (d : ℝ) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
    dsimp [α]; push_cast
    rw [hd_eq, hD2_eq]
    have hΔ0R : (0 : ℝ) < (Δ0 : ℝ) := Rat.cast_pos.mpr hΔ0
    push_cast
    field [hΔ0R.ne', hden_ne]
  have h1mα_nn : 0 ≤ ((1 - α : ℚ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hα1
  have hα_nn : 0 ≤ (α : ℝ) := by exact_mod_cast hα0
  have hcomb : R_J Tplus.toLossTable D hD0.le ≤
      ((1 - α : ℚ) : ℝ) * ((c_K + c_M + 1) * L_scale + 3) +
      (α : ℝ) * ((c_K * L_scale + 1) + r_yes * L_scale) := by
    have ht1 := mul_le_mul_of_nonneg_left hMode1 h1mα_nn
    have ht2 := mul_le_mul_of_nonneg_left
      (show R_J Tplus.toLossTable D2 (by nlinarith [hL, hLH, hd0]) ≤
          (c_K * L_scale + 1) + r_yes * L_scale from by
        dsimp at hMode2; linarith [hMode2, hlog_K, hR_yes]) hα_nn
    linarith [hconv]
  have hconst3 : ((1 - α : ℚ) : ℝ) * 3 + (α : ℝ) * 1 ≤ 3 := by
    push_cast
    nlinarith [hα_nn]
  have hlin_rhs :
      ((1 - α : ℚ) : ℝ) * ((c_K + c_M + 1) * L_scale + 3) +
      (α : ℝ) * ((c_K * L_scale + 1) + r_yes * L_scale) ≤
      ((c_K + c_M + 1) - (α : ℝ) * (c_M + 1 - r_yes)) * L_scale + 3 := by
    have heq : ((1 - α : ℚ) : ℝ) * ((c_K + c_M + 1) * L_scale + 3) +
        (α : ℝ) * ((c_K * L_scale + 1) + r_yes * L_scale) =
        ((c_K + c_M + 1) - (α : ℝ) * (c_M + 1 - r_yes)) * L_scale +
          (((1 - α : ℚ) : ℝ) * 3 + (α : ℝ) * 1) := by
      push_cast; ring
    linarith [heq, hconst3]
  have hfin : R_J Tplus.toLossTable D hD0.le ≤
      ((c_K + c_M + 1) - (d : ℝ) * ((c_M + 1 - r_yes) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) * L_scale + 3 := by
    have hα_mul : (α : ℝ) * (c_M + 1 - r_yes) =
        (d : ℝ) * ((c_M + 1 - r_yes) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by
      rw [hαR]; ring
    rw [← hα_mul]
    linarith [hcomb, hlin_rhs]
  rw [div_le_iff₀ hLs]
  calc
    R_J Tplus.toLossTable D hD0.le ≤
        ((c_K + c_M + 1) - (d : ℝ) * ((c_M + 1 - r_yes) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) * L_scale + 3 := hfin
    _ = ((c_K + c_M + 1) - (d : ℝ) * ((c_M + 1 - r_yes) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) + 3 / L_scale) * L_scale := by
        field [hLs.ne', hden_ne]

end Step3AndStep4

end UMT2
