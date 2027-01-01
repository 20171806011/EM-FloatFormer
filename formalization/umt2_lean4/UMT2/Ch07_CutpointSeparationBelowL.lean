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

private lemma two_rpow_log2_ch07 {y : ℝ} (hy : 0 < y) : (2 : ℝ) ^ log2 y = y := by
  unfold log2
  rw [div_eq_mul_inv, mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_inv_log hy (by norm_num) (by norm_num)]
  exact Real.exp_log hy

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

private lemma fin_pred_sum_split {α : Type*} [Fintype α] [DecidableEq α]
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
    · have ha_eq : a = ⟨x.1, T.eq_dim ▸ x.2⟩ := Fin.ext hxa.symm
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
    (∀ (T : MetricLossTable) (hT : InMetricClassLH L H T) (b : ℕ+) (sStar : ℝ) (hs0 : 0 ≤ sStar),
      R_J T.toLossTable D hD0 ≤
        (C_b T.toLossTable b sStar - sStar * (b.1 : ℝ) * (D : ℝ)) / (b.1 : ℝ) →
      ((1 - (D : ℝ) / (L : ℝ)) * log2 (T.X : ℝ) - 1) / ((H : ℝ) - (D : ℝ)) ≤ sStar) ∧
    (∀ (B : ℝ) (ε : ℝ), 0 < ε → ∃ X₀ : ℕ,
      ∀ (T : MetricLossTable) (hT : InMetricClassLH L H T) (b : ℕ+) (sStar : ℝ) (hs0 : 0 ≤ sStar),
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
        have hx1 : (⟨(eX.symm x₂).1, hX ▸ (eX.symm x₂).2⟩ : Fin T₂.X) = x₂ := Fin.ext rfl
        have ha1 : (⟨(eA.symm a₂).1, hA ▸ (eA.symm a₂).2⟩ : Fin T₂.A) = a₂ := Fin.ext rfl
        rw [hx1, ha1] at hcost
        rw [hcost]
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
        have hx1 : (⟨(eX x₁).1, hX.symm ▸ (eX x₁).2⟩ : Fin T₁.X) = x₁ := Fin.ext rfl
        have ha1 : (⟨(eA a₁).1, hA.symm ▸ (eA a₁).2⟩ : Fin T₁.A) = a₁ := Fin.ext rfl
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
            rw [← Equiv.sum_comp eA.symm]
            exact (dec₁ _ i).sum_one }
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
        have he1 : (⟨(eW x₁ i).1, hX.symm ▸ (eW x₁ i).2⟩ : Fin T₁.X) = x₁ i := Fin.ext rfl
        have he2 : (⟨(eA a₁).1, hA.symm ▸ (eA a₁).2⟩ : Fin T₁.A) = a₁ := Fin.ext rfl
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
  h_bounds := fun x q a => T.h_bounds x _ a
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
  refine primrec_sumRange (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp Primrec.fst)) ?_
  refine Primrec.to₂ ?_
  have hd : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.1.1) := Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
  have hidx : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.2) := Primrec.snd
  have hX : Primrec (fun s : (LossTableData × ℕ) × ℕ => s.1.1.1) := Primrec.fst.comp hd
  have hx := Primrec.nat_div.comp hidx hX
  have hy := Primrec.nat_mod.comp hidx hX
  have hcost := primrec_tableDataCost.comp (Primrec.pair hd (Primrec.pair hx (Primrec.pair hq hy)))
  have hcond := primrec_ratRepEq.comp hcost (Primrec.const Hrep)
  exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
    (primrec_nat_pow.comp (Primrec.const 2) hidx) (Primrec.const 0)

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
    · exact List.Sublist.cons₂ a ih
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

lemma primrec_metricCanonSig (Hrep : RatRep) : Primrec (metricCanonSig Hrep) := by
  have hcanon : Primrec (canonQList Hrep) := by
    unfold canonQList natListFilterRange
    have hn : Primrec (fun d : LossTableData => List.range (2 ^ (d.1 * d.1))) :=
      Primrec.list_range.comp (primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp Primrec.fst Primrec.fst))
    have hpred : Primrec₂ (fun (d : LossTableData) (m : ℕ) =>
        anyRange d.2.1 (fun q => decide (qMaskOf Hrep d q = m))) := by
      refine Primrec.to₂ ?_
      refine primrec_anyRange (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) ?_
      refine Primrec.to₂ ?_
      have hd := Primrec.fst.comp Primrec.fst
      have hm := Primrec.snd.comp Primrec.fst
      have hq := Primrec.snd
      have hmask := (primrec_qMaskOf Hrep).comp (Primrec.pair hd hq)
      exact (PrimrecRel.decide Primrec.eq).comp hmask hm
    refine Primrec.list_foldr hn (Primrec.const []) (Primrec.to₂ ?_)
    have hcond := hpred.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
    have hcons := Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)
    exact Primrec.ite (Primrec.eq.comp hcond (Primrec.const true))
      hcons (Primrec.snd.comp Primrec.snd)
  refine (Primrec.option_casesOn (σ := ℕ) primrec_decodeLossTableData (Primrec.const 0)
    (Primrec.to₂ ?_)).of_eq (fun x => by
      unfold metricCanonSig
      cases decodeLossTableData x <;> rfl)
  exact Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd)
    (primrec_encodeNatList.comp (hcanon.comp Primrec.snd)))

private lemma sumRange_two_pow_bit (n : ℕ) (p : ℕ → Bool) {i : ℕ} (hi : i < n) :
    (sumRange n (fun j => if p j then 2 ^ j else 0) / 2 ^ i) % 2 =
      if p i then 1 else 0 := by
  have hsum_eq : sumRange n (fun j => if p j then 2 ^ j else 0) =
      ∑ j : Fin n, (if p j.1 then 2 ^ j.1 else 0) := by
    induction n with
    | zero => simp [sumRange]
    | succ _ ih =>
      unfold sumRange at ih ⊢
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Fin.sum_univ_castSucc]
      have ih' : (List.map (fun j => if p j then 2 ^ j else 0) (List.range m)).sum =
          ∑ j : Fin m, if p j.1 then 2 ^ j.1 else 0 := ih (by omega)
      simp only [Fin.val_castSucc, Fin.val_last] at ih' ⊢
      rw [← ih']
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
          Finset.mem_erase, ne_eq, Fin.ext_iff, iFin]
        omega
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
            induction i with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
              omega
      _ < 2 ^ i := Nat.sub_lt (pow_pos (by decide) i) (by decide)
  have hdvd_hi : 2 ^ (i + 1) ∣
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j.1), if p j.1 then 2 ^ j.1 else 0 := by
    refine Finset.dvd_sum (fun j hj => ?_)
    rw [Finset.mem_filter] at hj
    split_ifs
    · exact Nat.pow_dvd_pow 2 hj.2.2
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
      rw [show d₂.1 = T₂.X from rfl, show d₂.2.1 = T₂.Q from rfl,
        show d₂.2.2.1 = T₂.A from rfl] at hc2
      change ratRepToRat (tableDataCost d₂ x.1 q₂.1 a.1) =
        T₂.c ⟨x.1, hX ▸ x.2⟩ q₂ ⟨a.1, hA ▸ a.2⟩ at hc2
      rw [hc2, ratRepToRat_ratToRatRep] at he2
      rw [← he1, ← he2, hbool]
    by_cases hxa : x.1 = a.1
    · have ha1 : a = ⟨x.1, T₁.eq_dim ▸ x.2⟩ := Fin.ext hxa.symm
      have ha2 : (⟨a.1, hA ▸ a.2⟩ : Fin T₂.A) =
          ⟨x.1, T₂.eq_dim ▸ (hX ▸ x.2)⟩ := Fin.ext hxa.symm
      rw [ha1, T₁.diag_zero, ha2, T₂.diag_zero]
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
      | cons₂ _ h => exact Or.inr ⟨_, h, rfl⟩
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
    refine (Primrec.option_casesOn (σ := Bool) primrec_decodeLossTableData (Primrec.const false)
      (Primrec.to₂ ?_)).of_eq (fun x => by
        dsimp [dec]; cases decodeLossTableData x <;> rfl)
    have hlt := Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.const M)
    have hmem := (primrec_natMemList L_const).comp
      ((primrec_metricCanonSig (ratToRatRep H)).comp Primrec.fst)
    exact Primrec.ite hlt hmem (Primrec.const b_high)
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
      ⟨false, fun T hT hbig => ⟨fun h => by simp at h, fun h => (hcut T hT hbig).ne' h⟩⟩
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
  have hzero := (budget_zero_fractional_cover T.toLossTable).1
  rw [hzero]
  congr 1
  let H0 := zeroCoverHypergraph T.toLossTable 0
  have hcard_le1 : ∀ F ∈ H0.edges, F.card ≤ 1 := by
    intro F hF
    have hmem : ∀ q : Fin T.Q, ∃ a : Simplex T.A T.hA,
        ∀ x ∈ F, ∑ act : Fin T.A, a.probs act * (T.c x q act : ℝ) ≤ max ((0 : ℚ) : ℝ) 0 := by
      simpa [H0, zeroCoverHypergraph] using (Finset.mem_filter.mp hF).2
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
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun q => ?_⟩
          obtain ⟨a0, ha0⟩ := T.h_row_min x q
          refine ⟨diracSimplex T.hA a0, fun x' hx' => ?_⟩
          rw [Finset.mem_singleton.mp hx']
          simp [diracSimplex, ha0]
        contradiction
      · have hmem : ({x} : Finset (Fin T.X)) ∈ H0.edges := by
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
          Finset.single_le_sum (fun F _ => by
            by_cases hx : x ∈ F
            · simp only [hx, z]; split_ifs <;> norm_num
            · simp [hx]) hmem
        exact le_trans h1 h2
    have hsum_z : ∑ F ∈ H0.edges, z F = (T.X : ℝ) := by
      let singletons : Finset (Finset (Fin T.X)) := Finset.univ.image (fun x : Fin T.X => {x})
      have hsub : singletons ⊆ H0.edges := by
        intro F hF
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hF
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun q => ?_⟩
        obtain ⟨a0, ha0⟩ := T.h_row_min x q
        refine ⟨diracSimplex T.hA a0, fun x' hx' => ?_⟩
        rw [Finset.mem_singleton.mp hx']
        simp [diracSimplex, ha0]
      have hsplit := Finset.sum_subset hsub (fun F _ hnot => by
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
  have hprim : Primrec dZeroMetricLtDecider := by
    have hd := primrec_decodeLossTableData.comp (Primrec.fst.comp Primrec.unpair)
    have hr := primrec_decodeRatRep.comp (Primrec.snd.comp Primrec.unpair)
    refine (Primrec.option_casesOn (σ := Bool) hd (Primrec.const false) (Primrec.to₂ ?_)).of_eq
      (fun x => by
        unfold dZeroMetricLtDecider
        cases decodeLossTableData (Nat.unpair x).1 <;> cases decodeRatRep (Nat.unpair x).2 <;> rfl)
    refine Primrec.option_casesOn (σ := Bool) (hr.comp Primrec.fst)
      (Primrec.const false) (Primrec.to₂ ?_)
    have hpos := primrec_ratRepLt.comp (Primrec.const (false, 0, 1)) Primrec.snd
    have hd1 : Primrec (fun s : (ℕ × LossTableData) × RatRep => s.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hden : Primrec (fun s : (ℕ × LossTableData) × RatRep => s.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hnum : Primrec (fun s : (ℕ × LossTableData) × RatRep => s.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hpow := (PrimrecRel.decide Primrec.nat_lt).comp
      (primrec_nat_pow.comp hd1 hden) (primrec_nat_pow.comp (Primrec.const 2) hnum)
    exact Primrec.and.comp hpos hpow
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
      have hlog' : Real.log ((T.X ^ b : ℕ) : ℝ) < Real.log ((2 ^ a : ℕ) : ℝ) := by
        unfold log2 at hlog
        rw [Nat.cast_pow] at hlog
        exact (div_lt_div_iff_of_pos_right log_two_pos).mp hlog
      have hcast : ((T.X ^ b : ℕ) : ℝ) < ((2 ^ a : ℕ) : ℝ) :=
        (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog'
      exact_mod_cast hcast
    · intro hlt
      have hcast : ((T.X ^ b : ℕ) : ℝ) < ((2 ^ a : ℕ) : ℝ) := by exact_mod_cast hlt
      have hlog' : Real.log ((T.X ^ b : ℕ) : ℝ) < Real.log ((2 ^ a : ℕ) : ℝ) :=
        Real.log_lt_log (by positivity) hcast
      unfold log2
      rw [Nat.cast_pow]
      exact (div_lt_div_iff_of_pos_right log_two_pos).mpr hlog'
  refine ⟨hRJ0, hiff_ab, fun r => ?_⟩
  obtain ⟨_, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
  change dZeroMetricLtDecider (Nat.pair (encodeLossTable T.toLossTable) (encodeRat r)) = true ↔
    R_J T.toLossTable 0 (le_refl 0) < (r : ℝ)
  unfold dZeroMetricLtDecider
  rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ratRepLt_iff, ratRepToRat_ratToRatRep]
  have h0 : ratRepToRat (false, 0, 1) = 0 := by simp [ratRepToRat]
  rw [h0]
  constructor
  · rintro ⟨hr_pos, hpow⟩
    have hrR : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      rw [← Rat.num_div_den r]
      have hnat : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le
      push_cast; rw [← hnat]; norm_cast
    rw [hrR]
    exact (hiff_ab r.num.natAbs r.den r.den_pos).mpr hpow
  · intro hlt
    have hr_posR : (0 : ℝ) < (r : ℝ) := lt_of_le_of_lt (R_J_nonneg _ _ _) hlt
    have hr_pos : 0 < r := Rat.cast_pos.mp hr_posR
    refine ⟨hr_pos, ?_⟩
    have hrR : (r : ℝ) = (r.num.natAbs : ℝ) / (r.den : ℝ) := by
      rw [← Rat.num_div_den r]
      have hnat : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr_pos).le
      push_cast; rw [← hnat]; norm_cast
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
  rcases a with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rcases b with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩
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
    · have hji : (twoScaleEquiv ρ.X K M1 ρ.A).symm j =
          (twoScaleEquiv ρ.X K M1 ρ.A).symm i := hij.symm
      simp [hij, hji]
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
    · subst hac
      simp only [twoScalePairDist, eq_self_iff_true, ↓reduceIte]
      exact add_nonneg (twoScalePairDist_nonneg ρ L H K M1 q hL hLH a b)
        (twoScalePairDist_nonneg ρ L H K M1 q hL hLH b a)
    · by_cases hab : a = b
      · subst hab; simp [twoScalePairDist]
      · by_cases hbc : b = c
        · subst hbc; simp [twoScalePairDist]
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
  have hij' : i ≠ j := fun h => hij (congrArg Fin.val h)
  have hne : (twoScaleEquiv ρ.X K M1 ρ.A).symm i ≠
      (twoScaleEquiv ρ.X K M1 ρ.A).symm j :=
    fun h => hij' ((twoScaleEquiv ρ.X K M1 ρ.A).symm.injective h)
  dsimp [Tplus, buildTwoScaleMetric, twoScalePairDist]
  simp only [hne, ↓reduceIte]
  rcases (twoScaleEquiv ρ.X K M1 ρ.A).symm i with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;>
    rcases (twoScaleEquiv ρ.X K M1 ρ.A).symm j with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩
  · exact Or.inr rfl
  · split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · split_ifs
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
  · have hc_ne : ¬(u = u ∧ ρ.c x q act = 0) :=
      fun h => by rw [h1] at h; exact one_ne_zero h.2
    simp only [hc_ne, ↓reduceIte]
    rw [h1, Rat.cast_one]
    ring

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
      field [hden_pos.ne']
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
      dsimp [c_K, slack_mid]; linarith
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
      have : (η : ℝ) < 1 / 4 := by exact_mod_cast hη_lt
      linarith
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
      linarith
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
        have h1d : 1 < 1 + 1 / d19 := by positivity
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
    { toFun := fun u => Fin.cast (by simp [Fintype.card_fun, Fintype.card_fin])
        (Fintype.equivFin (Word K b.1) u)
      invFun := fun k => (Fintype.equivFin (Word K b.1)).symm
        (Fin.cast (by simp [Fintype.card_fun, Fintype.card_fin]) k)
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
          | inr au => dsimp; split_ifs; exact s.nonneg au.1; exact le_rfl
        sum_one := by
          let eSum := twoScaleEquiv ρ.X K M1 ρ.A
          change ∑ z : Fin Tplus.X, _ = 1
          rw [← Equiv.sum_comp eSum]
          rw [Fintype.sum_sum_type]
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
      change ∑ z : Fin Tplus.X, (pushProbs i (dec₀ q i)).probs z * (Tplus.c (w i) (q i) z : ℝ) ≤ _
      rw [← Equiv.sum_comp eSum, Fintype.sum_sum_type]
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
        split_ifs <;> simp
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
          rw [hwi_live, hpx]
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
            · exact Rat.cast_nonneg.mpr hL.le
            · exact le_rfl
          have hρ_nn : 0 ≤ ((H : ℝ) - (L : ℝ)) * (ρ.c (projX (w i)) (q i) act : ℝ) :=
            mul_nonneg (by exact_mod_cast sub_pos.mpr hLH |>.le)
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
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun act _ => by ring)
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
            add_le_add_left (mul_le_mul_of_nonneg_left hρ_bd
              (by exact_mod_cast sub_pos.mpr hLH |>.le)) _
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
      have h1 := log2_le_log2 hKJ_pos (by exact_mod_cast hKJ_le)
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
  rw [h1m1mα, hmix] at hconv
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
      have h1 := log2_le_log2 hX_pos (by exact_mod_cast hX_le)
      have hcast2 : ((2 * (ρ.X * K * M1) : ℕ) : ℝ) =
          2 * ((ρ.X : ℝ) * (K : ℝ) * (M1 : ℝ)) := by push_cast; ring
      rw [hcast2, log2_mul_add (by norm_num) (by positivity), log2_two,
        log2_mul_add (mul_pos (Nat.cast_pos.mpr ρ.hX) (Nat.cast_pos.mpr hK))
          (Nat.cast_pos.mpr hM1),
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
    have ht2 := mul_le_mul_of_nonneg_left (by linarith [hMode2, hlog_K, hR_yes]) hα_nn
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
    linarith [hcomb, hlin_rhs, hα_mul]
  rw [div_le_iff₀ hLs]
  calc
    R_J Tplus.toLossTable D hD0.le ≤
        ((c_K + c_M + 1) - (d : ℝ) * ((c_M + 1 - r_yes) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) * L_scale + 3 := hfin
    _ = ((c_K + c_M + 1) - (d : ℝ) * ((c_M + 1 - r_yes) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) + 3 / L_scale) * L_scale := by
        field [hLs.ne', hden_ne]

end Step3AndStep4

/-! ## Section 4: Symbolic `Φ ≥ 0`, Ceiling-Slack Retention, and `(21.8)–(21.9)` Converse -/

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
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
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
      · have heq1 : (∑ b : β, -(if p (a, b) = 0 then 0 else p (a, b) * log2 (margA a))) =
            -(∑ b : β, p (a, b) * log2 (margA a)) := by
          rw [← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun b _ => ?_)
          by_cases hpb : p (a, b) = 0 <;> simp [hpb]
        rw [heq1, ← Finset.sum_mul]
        simp [ha, margA]
      · refine Finset.sum_congr rfl (fun b _ => by ring)
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  have h1 : -(∑ a : α, ∑ b : β, if p (a, b) = 0 then 0 else p (a, b) * log2 (p (a, b))) =
      ∑ a : α, (-(∑ b : β, if p (a, b) = 0 then 0 else p (a, b) * log2 (p (a, b)))) := by
    rw [← Finset.sum_neg_distrib]
  rw [h1]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  unfold shannonEntropy
  rw [Finset.sum_neg_distrib]

private lemma shannonEntropy_restrict_eq {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {p : α → ℝ} (hsupp : ∀ x ∉ S, p x = 0) :
    shannonEntropy p =
      -∑ x : { y : α // y ∈ S },
        if p x.1 = 0 then 0 else p x.1 * log2 (p x.1) := by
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
    simp_rw [hfac, Finset.prod_const, Finset.card_fin]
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
        simp only [hu₀_in, ↓reduceIte]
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
    · subst hu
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
      (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) -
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
      Prod.ext (congrArg (fun z => z.1.1) hab) (congrArg Prod.snd hab)
    have himg : (Finset.univ : Finset (Fin ρ.X × Fin M1)).image f =
        Finset.univ.filter (fun xuv : (Fin ρ.X × Fin K) × Fin M1 => xuv.1.2 = u₀) := by
      ext ⟨⟨x, u⟩, v⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
      constructor
      · rintro ⟨⟨x', v'⟩, h⟩; exact (congrArg (fun z => z.1.2) h).symm
      · intro hu; exact ⟨(x, v), by subst hu; rfl⟩
    rw [← himg, Finset.sum_image (fun a _ b _ hab => hinj hab)]
    unfold shannonEntropy
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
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
    rw [Finset.sum_congr rfl (fun xv _ => hpt xv), Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_in_bU : ∑ xv : Fin ρ.X × Fin M1, νL (f xv) = b_U := by
      rw [Fintype.sum_prod_type]; exact hbU_eq.symm
    rw [hsum_in_bU, ← Finset.sum_neg_distrib]
    congr 1
    rw [← Finset.mul_sum]
    ring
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
  unfold shannonEntropy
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
    (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) -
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
        Finset.sum_subtype OutSet (fun _ => Iff.rfl), hOut_sum, div_self h1mbU_pos.ne']
    obtain ⟨wMax, hwMax_mem, hwMax⟩ := Finset.exists_mem_eq_sup' hOut_ne νL
    have haout_eq : a_out = νL wMax := (haout_def hOut_ne).trans hwMax.symm
    have hle_ent := shannonEntropy_le_one_add_one_sub_max houtDist ⟨wMax, hwMax_mem⟩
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
      have h1 : outDist ⟨wMax, hwMax_mem⟩ = a_out / (1 - b_U) := by rw [haout_eq]; rfl
      rw [h1] at hle_ent h1m_out_nn
      exact le_trans hle_ent
        (add_le_add_left (mul_le_mul_of_nonneg_left hlog_le h1m_out_nn) 1)
    have hrel_ent :
        (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) -
          (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) =
        (1 - b_U) * shannonEntropy outDist := by
      simp only [h1mbU_pos.ne', ↓reduceIte]
      unfold shannonEntropy
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_subtype OutSet (fun _ => Iff.rfl)]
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
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun w _ => by ring)
      rw [← Finset.mul_sum]
      change _ = (1 - b_U) * (-∑ w : { w // w ∈ OutSet },
          if outDist w = 0 then 0 else outDist w * log2 (outDist w))
      rw [hsum_out, Finset.sum_congr rfl (fun w _ => hpt w), Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.sum_mul,
        Finset.sum_subtype OutSet (fun _ => Iff.rfl), hOut_sum]
      ring
    rw [hrel_ent]
    have hmul := mul_le_mul_of_nonneg_left hmul_ent h1mbU_pos.le
    have heq_rhs : (1 - b_U) * (1 + (1 - a_out / (1 - b_U)) * (logMt + logK + logM1)) =
        (1 - b_U) + (1 - b_U - a_out) * (logMt + logK + logM1) := by
      field [h1mbU_pos.ne']
    linarith

private lemma step5_u0_entropy_ub2 (ρ : LossTable) {M1 : ℕ} (hM1 : 0 < M1)
    (L_scale logMt logM1 a0 r1_val : ℝ)
    (hlogMt_eq : logMt = log2 (ρ.X : ℝ)) (hlogM1_eq : logM1 = log2 (M1 : ℝ))
    (hlog_m : L_scale ≤ logMt)
    (cond_u0 : Fin ρ.X × Fin M1 → ℝ) (hcond_u0 : IsProbDist cond_u0)
    (xv_max : Fin ρ.X × Fin M1) (ha0_le : a0 ≤ cond_u0 xv_max)
    (ν_tilde : Fin ρ.X → ℝ) (hν_tilde_def : ν_tilde = fun x => ∑ v : Fin M1, cond_u0 (x, v))
    (hν_tilde : IsProbDist ν_tilde)
    (r1_tilde : ℝ → ℝ) (hr1_val_eq : r1_val = r1_tilde (g ρ ν_tilde))
    (hr1_0 : 0 ≤ r1_val)
    (hρ_ent : ∀ ν : Fin ρ.X → ℝ, IsProbDist ν →
      shannonEntropy ν ≤ log2 (ρ.X : ℝ) - L_scale * r1_tilde (g ρ ν)) :
    shannonEntropy cond_u0 ≤ 1 + (1 - a0) * logM1 + (1 - r1_val) * logMt := by
  have hch := shannonEntropy_chain_rule_ch07 hcond_u0
  dsimp only at hch
  have hmarg_eq : (fun x : Fin ρ.X => ∑ v : Fin M1, cond_u0 (x, v)) = ν_tilde := hν_tilde_def.symm
  rw [hmarg_eq] at hch
  let condV : Fin ρ.X → Fin M1 → ℝ := fun x v =>
    if ν_tilde x = 0 then 0 else cond_u0 (x, v) / ν_tilde x
  have hcondV_sum : ∀ x, ν_tilde x ≠ 0 → ∑ v : Fin M1, condV x v = 1 := fun x hx => by
    dsimp [condV]; simp only [hx, ↓reduceIte]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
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
      have hle := shannonEntropy_le_one_add_one_sub_max hcv_prob vMax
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
      rw [hlogM1_eq]; exact log2_nonneg (by exact_mod_cast hM1)
    have hmul_M1 : (1 - ∑ x : Fin ρ.X, Finset.univ.sup' (fin_univ_nonempty hM1)
        (fun v => cond_u0 (x, v))) * logM1 ≤ (1 - a0) * logM1 :=
      mul_le_mul_of_nonneg_right (by linarith) hlogM1_nn
    linarith
  have hX_ent := hρ_ent ν_tilde hν_tilde
  rw [← hlogMt_eq, ← hr1_val_eq] at hX_ent
  have hX_ub : shannonEntropy ν_tilde ≤ (1 - r1_val) * logMt := by
    have heq : logMt - L_scale * r1_val ≤ (1 - r1_val) * logMt := by
      have hmul := mul_le_mul_of_nonneg_right hlog_m hr1_0
      linarith
    exact le_trans hX_ent heq
  rw [hch]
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
          have h1 := congrArg (fun z => z.1.1) hab
          have h2 := congrArg Prod.snd hab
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
        rw [← Finset.mul_sum]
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
      (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) -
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
      (-(∑ xuv ∈ OutSet, if νL xuv = 0 then 0 else νL xuv * log2 (νL xuv)) -
        (if 1 - b_U = 0 then 0 else (1 - b_U) * log2 (1 - b_U))) ≤
      (1 - b_U) + (1 - b_U - a_out) * (logMt + logK + logM1) :=
    step5_out_entropy_ub OutSet νL hνL b_U a_out logMt logK logM1 hbU_1 haout_0 haout_ub
      hOut_sum (fun hne => by dsimp [a_out]; simp only [hne, ↓reduceDIte]) hlog_card_eq
  have hH_u0_ub1 : shannonEntropy cond_u0 ≤ 1 + (1 - a0) * (logMt + logM1) := by
    have h1 := shannonEntropy_le_one_add_one_sub_max hcond_u0 xv_max
    have hcard : log2 (Fintype.card (Fin ρ.X × Fin M1) : ℝ) = logMt + logM1 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hcast : ((ρ.X * M1 : ℕ) : ℝ) = (ρ.X : ℝ) * (M1 : ℝ) := by push_cast; rfl
      rw [hcast, log2_mul_add (Nat.cast_pos.mpr ρ.hX) (Nat.cast_pos.mpr hM1)]
    rw [hcard] at h1
    exact h1
  have hH_u0_ub2 : shannonEntropy cond_u0 ≤
      1 + (1 - a0) * logM1 + (1 - r1_val) * logMt :=
    step5_u0_entropy_ub2 ρ hM1 L_scale logMt logM1 a0 r1_val rfl rfl hlog_m
      cond_u0 hcond_u0 xv_max le_rfl ν_tilde rfl hν_tilde r1_tilde rfl hr1_b.1 hρ_ent
  have hbin_le1 : binEntropy b_U ≤ 1 := (binEntropy_bounds ⟨hbU_0, hbU_1⟩).2
  have hH_ub1 : shannonEntropy ν ≤ 2 + b_U * ((1 - a0) * (logMt + logM1)) +
      (1 - b_U - a_out) * (logMt + logK + logM1) := by
    rw [hH_eq_nu, hH_split_u]
    have hm := mul_le_mul_of_nonneg_left hH_u0_ub1 hbU_pos.le
    linarith
  have hH_ub2 : shannonEntropy ν ≤ 2 + b_U * ((1 - a0) * logM1 + (1 - r1_val) * logMt) +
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
  have hslack := step5_caseB_ceiling_slack_symbolic (p : ℝ) (q : ℝ) S_star c_K c_M
    L_scale logMt logK logM1 b_U a0 a_out tg r1_val
    (min ((q : ℝ) * (1 - a0 * b_U))
      (min ((q : ℝ) * (1 - a_out))
        (min ((q : ℝ) - (1 - b_U) * ((q : ℝ) - (p : ℝ)))
          ((q : ℝ) - b_U * ((q : ℝ) - (p : ℝ)) * (1 - tg)))))
    (shannonEntropy ν) hLs hS_nn hlog_m hlog_K hlog_M1 hbU_pos.le ha0_0 haout_0
    hr1_b.1 hr1_b.2 le_rfl hH_ub1 hH_ub2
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
      rw [hg_sum_split]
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
            hp_u.2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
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
      rw [hg_sum_split]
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
            rw [congrArg Prod.fst h1, congrArg Prod.snd h1, h2])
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
        have hle := shannonEntropy_le_one_add_one_sub_max hνL xuv_max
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

/-! ## Section 5: Input-Cutpoint `Σ⁰₁` / `Π⁰₁` Completeness and `0'`-Hardness below `L` -/

section InputCutpointCompleteness

/-- Input-cutpoint `<` language on encoded metric tables in `M_{L,H}^{metr}`. -/
def MetricRatLt (L H D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : MetricLossTable) (r : ℚ),
    InMetricClassLH L H T ∧
    x = Nat.pair (encodeMetricTable T) (encodeRat r) ∧
    R_J T.toLossTable D hD0 < (r : ℝ)

/-- Input-cutpoint `≥` language on encoded metric tables in `M_{L,H}^{metr}`. -/
def MetricRatGe (L H D : ℚ) (hD0 : 0 ≤ D) : ℕ → Prop :=
  fun x => ∃ (T : MetricLossTable) (r : ℚ),
    InMetricClassLH L H T ∧
    x = Nat.pair (encodeMetricTable T) (encodeRat r) ∧
    (r : ℝ) ≤ R_J T.toLossTable D hD0

/-- Decidable check verifying decoded `LossTableData` represents `InMetricClassLH L H`. -/
def checkMetricDataLH (L H : ℚ) (d : LossTableData) : Bool :=
  let Lrep := ratToRatRep L
  let Hrep := ratToRatRep H
  decide (0 < L ∧ L < H ∧ H ≤ 2 * L) &&
  decide (d.1 = d.2.2.1) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x => ratRepEq (tableDataCost d x q x) (false, 0, 1))) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x =>
      allRange d.1 (fun y =>
        ratRepEq (tableDataCost d x q y) (tableDataCost d y q x)))) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x =>
      allRange d.1 (fun y =>
        allRange d.1 (fun z =>
          ratRepLe (tableDataCost d x q z)
            (ratRepAdd (tableDataCost d x q y) (tableDataCost d y q z)))))) &&
  allRange d.2.1 (fun q =>
    allRange d.1 (fun x =>
      allRange d.1 (fun y =>
        decide (x = y) ||
        (ratRepEq (tableDataCost d x q y) Lrep ||
          ratRepEq (tableDataCost d x q y) Hrep))))

lemma primrec_checkMetricDataLH (L H : ℚ) : Primrec (checkMetricDataLH L H) := by
  have hdX : Primrec (fun d : LossTableData => d.1) := Primrec.fst
  have hdQ : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
  have hdA : Primrec (fun d : LossTableData => d.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h1 : Primrec (fun _ : LossTableData => decide (0 < L ∧ L < H ∧ H ≤ 2 * L)) :=
    Primrec.const _
  have h2 : Primrec (fun d : LossTableData => decide (d.1 = d.2.2.1)) :=
    (PrimrecRel.decide Primrec.eq).comp hdX hdA
  have h3 : Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q =>
        allRange d.1 (fun x => ratRepEq (tableDataCost d x q x) (false, 0, 1)))) := by
    refine primrec_allRange hdQ (Primrec.to₂ ?_)
    refine primrec_allRange (hdX.comp Primrec.fst) (Primrec.to₂ ?_)
    have sd := Primrec.fst.comp Primrec.fst
    have sq := Primrec.snd.comp Primrec.fst
    exact primrec_ratRepEq.comp (primrec_tableDataCost.comp
      (Primrec.pair sd (Primrec.pair Primrec.snd (Primrec.pair sq Primrec.snd))))
      (Primrec.const (false, 0, 1))
  have h4 : Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q => allRange d.1 (fun x => allRange d.1 (fun y =>
        ratRepEq (tableDataCost d x q y) (tableDataCost d y q x))))) := by
    refine primrec_allRange hdQ (Primrec.to₂ ?_)
    refine primrec_allRange (hdX.comp Primrec.fst) (Primrec.to₂ ?_)
    refine primrec_allRange (hdX.comp (Primrec.fst.comp Primrec.fst)) (Primrec.to₂ ?_)
    have sd := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have sq := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have sx := Primrec.snd.comp Primrec.fst
    exact primrec_ratRepEq.comp
      (primrec_tableDataCost.comp (Primrec.pair sd (Primrec.pair sx (Primrec.pair sq Primrec.snd))))
      (primrec_tableDataCost.comp (Primrec.pair sd (Primrec.pair Primrec.snd (Primrec.pair sq sx))))
  have h5 : Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q => allRange d.1 (fun x => allRange d.1 (fun y =>
        allRange d.1 (fun z => ratRepLe (tableDataCost d x q z)
          (ratRepAdd (tableDataCost d x q y) (tableDataCost d y q z))))))) := by
    refine primrec_allRange hdQ (Primrec.to₂ ?_)
    refine primrec_allRange (hdX.comp Primrec.fst) (Primrec.to₂ ?_)
    refine primrec_allRange (hdX.comp (Primrec.fst.comp Primrec.fst)) (Primrec.to₂ ?_)
    refine primrec_allRange
      (hdX.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.to₂ ?_)
    have sd := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have sq := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have sx := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have sy := Primrec.snd.comp Primrec.fst
    exact primrec_ratRepLe.comp
      (primrec_tableDataCost.comp (Primrec.pair sd (Primrec.pair sx (Primrec.pair sq Primrec.snd))))
      (primrec_ratRepAdd.comp
        (primrec_tableDataCost.comp (Primrec.pair sd (Primrec.pair sx (Primrec.pair sq sy))))
        (primrec_tableDataCost.comp
          (Primrec.pair sd (Primrec.pair sy (Primrec.pair sq Primrec.snd)))))
  have h6 : Primrec (fun d : LossTableData =>
      allRange d.2.1 (fun q => allRange d.1 (fun x => allRange d.1 (fun y =>
        decide (x = y) ||
        (ratRepEq (tableDataCost d x q y) (ratToRatRep L) ||
          ratRepEq (tableDataCost d x q y) (ratToRatRep H)))))) := by
    refine primrec_allRange hdQ (Primrec.to₂ ?_)
    refine primrec_allRange (hdX.comp Primrec.fst) (Primrec.to₂ ?_)
    refine primrec_allRange (hdX.comp (Primrec.fst.comp Primrec.fst)) (Primrec.to₂ ?_)
    have sd := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have sq := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have sx := Primrec.snd.comp Primrec.fst
    have c_xy := primrec_tableDataCost.comp
      (Primrec.pair sd (Primrec.pair sx (Primrec.pair sq Primrec.snd)))
    exact Primrec.or.comp
      ((PrimrecRel.decide Primrec.eq).comp sx Primrec.snd)
      (Primrec.or.comp (primrec_ratRepEq.comp c_xy (Primrec.const (ratToRatRep L)))
        (primrec_ratRepEq.comp c_xy (Primrec.const (ratToRatRep H))))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5) h6

lemma checkMetricDataLH_encodeMetricTable (L H : ℚ) (T : MetricLossTable)
    (hT : InMetricClassLH L H T) {d : LossTableData}
    (hdec : decodeLossTableData (encodeMetricTable T) = some d) :
    checkMetricDataLH L H d = true := by
  obtain ⟨T', hT', hdX, hdQ, hdA, hcost⟩ := decodeLossTableData_some_imp _ d hdec
  have hTeq : T' = T.toLossTable := encodeLossTable_injective hT'.symm
  subst hTeq
  rcases hT with ⟨hL0, hLH, hH2L, h2p⟩
  unfold checkMetricDataLH
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allRange_eq_true]
  refine ⟨⟨⟨⟨⟨⟨hL0, hLH, hH2L⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hdX, hdA]; exact T.eq_dim.symm
  · intro q hq x hx
    rw [ratRepEq_iff]; rw [hdQ] at hq; rw [hdX] at hx
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨x, T.eq_dim ▸ hx⟩, T.diag_zero]; rfl
  · intro q hq x hx y hy
    rw [ratRepEq_iff]; rw [hdQ] at hq; rw [hdX] at hx hy
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, T.eq_dim ▸ hy⟩,
      hcost ⟨y, hy⟩ ⟨q, hq⟩ ⟨x, T.eq_dim ▸ hx⟩]
    exact T.symm ⟨x, hx⟩ ⟨y, hy⟩ ⟨q, hq⟩
  · intro q hq x hx y hy z hz
    rw [ratRepLe_iff, ratRepToRat_add]; rw [hdQ] at hq; rw [hdX] at hx hy hz
    rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨z, T.eq_dim ▸ hz⟩,
      hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, T.eq_dim ▸ hy⟩, hcost ⟨y, hy⟩ ⟨q, hq⟩ ⟨z, T.eq_dim ▸ hz⟩]
    exact T.tri ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ ⟨q, hq⟩
  · intro q hq x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      rw [ratRepEq_iff, ratRepEq_iff, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
      rw [hdQ] at hq; rw [hdX] at hx hy
      rw [hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨y, Nat.lt_of_lt_of_eq hy T.eq_dim.symm⟩]
      exact h2p ⟨x, hx⟩ ⟨y, hy⟩ ⟨q, hq⟩ hxy

lemma exists_metric_of_checkMetricDataLH (L H : ℚ) (c : ℕ) (d : LossTableData)
    (hdec : decodeLossTableData c = some d) (hchk : checkMetricDataLH L H d = true) :
    ∃ T : MetricLossTable, InMetricClassLH L H T ∧ encodeMetricTable T = c := by
  obtain ⟨T0, hc, hdX, hdQ, hdA, hcost⟩ := decodeLossTableData_some_imp c d hdec
  unfold checkMetricDataLH at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, allRange_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hL0, hLH, hH2L⟩, hXA⟩, hdiag⟩, hsymm⟩, htri⟩, h2p⟩
  have heq_dim : T0.A = T0.X := hdA.symm.trans (hXA.symm.trans hdX)
  let T : MetricLossTable :=
    { toLossTable := T0
      eq_dim := heq_dim
      diag_zero := fun x q => by
        have h1 := (ratRepEq_iff _ _).mp (hdiag q.1 (hdQ ▸ q.2) x.1 (hdX ▸ x.2))
        rw [← hcost x q ⟨x.1, heq_dim ▸ x.2⟩]; simpa [ratRepToRat] using h1
      symm := fun x y q => by
        have h1 := (ratRepEq_iff _ _).mp
          (hsymm q.1 (hdQ ▸ q.2) x.1 (hdX ▸ x.2) y.1 (hdX ▸ y.2))
        rw [← hcost x q ⟨y.1, heq_dim ▸ y.2⟩, ← hcost y q ⟨x.1, heq_dim ▸ x.2⟩]; exact h1
      tri := fun x y z q => by
        have h1 := (ratRepLe_iff _ _).mp
          (htri q.1 (hdQ ▸ q.2) x.1 (hdX ▸ x.2) y.1 (hdX ▸ y.2) z.1 (hdX ▸ z.2))
        rw [ratRepToRat_add] at h1
        rw [← hcost x q ⟨z.1, heq_dim ▸ z.2⟩, ← hcost x q ⟨y.1, heq_dim ▸ y.2⟩,
          ← hcost y q ⟨z.1, heq_dim ▸ z.2⟩]
        exact h1 }
  refine ⟨T, ⟨hL0, hLH, hH2L, fun x y q hne => ?_⟩, hc.symm⟩
  rcases h2p q.1 (hdQ ▸ q.2) x.1 (hdX ▸ x.2) y.1 (hdX ▸ y.2) with hxy | hLH'
  · exact absurd hxy hne
  · rw [← hcost x q ⟨y.1, Nat.lt_of_lt_of_eq y.2 heq_dim.symm⟩]
    rcases hLH' with hL' | hH'
    · rw [ratRepEq_iff, ratRepToRat_ratToRatRep] at hL'; exact Or.inl hL'
    · rw [ratRepEq_iff, ratRepToRat_ratToRatRep] at hH'; exact Or.inr hH'

/-- Unconditional `Σ⁰₁` membership of `MetricRatLt L H D`. -/
theorem metric_rat_lt_in_Sigma01 (L H D : ℚ)
    (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH1 : H ≤ 1) :
    Sigma01 mathlibComputableModel (MetricRatLt L H D hD0.le) := by
  have hD1 : D ≤ 1 := le_trans hDL.le (le_trans hLH.le hH1)
  let R_m : ℕ → ℕ → Bool := fun x w =>
    let p := Nat.unpair x
    match decodeLossTableData p.1, decodeRatRep p.2 with
    | some d, some r => checkMetricDataLH L H d && checkRatJCover d (ratToRatRep D) r w
    | _, _ => false
  have hR_prim : Primrec₂ R_m := by
    have h1 := primrec_decodeLossTableData.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    have h2 := primrec_decodeRatRep.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
    have hR_core : Primrec (fun pw : ℕ × ℕ =>
        Option.casesOn (decodeLossTableData (Nat.unpair pw.1).1) false (fun d =>
          Option.casesOn (decodeRatRep (Nat.unpair pw.1).2) false (fun r =>
            checkMetricDataLH L H d && checkRatJCover d (ratToRatRep D) r pw.2))) := by
      refine Primrec.option_casesOn (σ := Bool) h1 (Primrec.const false) (Primrec.to₂ ?_)
      refine Primrec.option_casesOn (σ := Bool) (h2.comp Primrec.fst)
        (Primrec.const false) (Primrec.to₂ ?_)
      exact Primrec.and.comp ((primrec_checkMetricDataLH L H).comp (Primrec.snd.comp Primrec.fst))
        (primrec_checkRatJCover.comp (Primrec.pair
          (Primrec.pair (Primrec.snd.comp Primrec.fst)
            (Primrec.pair (Primrec.const (ratToRatRep D)) Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
    exact Primrec.to₂ (hR_core.of_eq (fun pw => by
      dsimp [R_m]
      cases decodeLossTableData (Nat.unpair pw.1).1 <;>
        cases decodeRatRep (Nat.unpair pw.1).2 <;> rfl))
  refine ⟨R_m, primrec_to_compPred2 hR_prim, fun x => ?_⟩
  constructor
  · rintro ⟨T, r, hT, rfl, hlt⟩
    obtain ⟨_, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
    have hchk := checkMetricDataLH_encodeMetricTable L H T hT hdec
    obtain ⟨w, hw⟩ := (R_J_lt_iff_exists_ratJCover T.toLossTable D hD0 hD1 r _ hdec).mp hlt
    refine ⟨w, ?_⟩
    dsimp [R_m]; rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]; simp [hchk, hw]
  · rintro ⟨w, hw⟩
    dsimp [R_m] at hw
    cases hd : decodeLossTableData (Nat.unpair x).1 with
    | none => simp [hd] at hw
    | some d =>
      cases hr : decodeRatRep (Nat.unpair x).2 with
      | none => simp [hd, hr] at hw
      | some rRep =>
        simp only [hd, hr, Bool.and_eq_true] at hw
        obtain ⟨T, hT_class, hT_enc⟩ := exists_metric_of_checkMetricDataLH L H _ d hd hw.1
        obtain ⟨_, r, hr_eq, rfl⟩ := (decodeRatRep_some_iff _ rRep).mp hr
        have hx : x = Nat.pair (encodeMetricTable T) (encodeRat r) := by
          rw [hT_enc, ← hr_eq, Nat.pair_unpair]
        have hdec_T : decodeLossTableData (encodeLossTable T.toLossTable) = some d := by
          change decodeLossTableData (encodeMetricTable T) = some d; rw [hT_enc]; exact hd
        exact ⟨T, r, hT_class, hx,
          (R_J_lt_iff_exists_ratJCover T.toLossTable D hD0 hD1 r d hdec_T).mpr ⟨w, hw.2⟩⟩

/-- Unconditional `Π⁰₁` membership of `MetricRatGe L H D`. -/
theorem metric_rat_ge_in_Pi01 (L H D : ℚ)
    (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH1 : H ≤ 1) :
    Pi01 mathlibComputableModel (MetricRatGe L H D hD0.le) := by
  obtain ⟨R_lt, hR_lt_comp, hR_lt_spec⟩ := metric_rat_lt_in_Sigma01 L H D hD0 hDL hLH hH1
  let validMetricPair : ℕ → Bool := fun x =>
    let p := Nat.unpair x
    match decodeLossTableData p.1, decodeRatRep p.2 with
    | some d, some _ => checkMetricDataLH L H d
    | _, _ => false
  have hval_prim : Primrec validMetricPair := by
    have h1 := primrec_decodeLossTableData.comp (Primrec.fst.comp Primrec.unpair)
    have h2 := primrec_decodeRatRep.comp (Primrec.snd.comp Primrec.unpair)
    have hval_core : Primrec (fun x : ℕ =>
        Option.casesOn (decodeLossTableData (Nat.unpair x).1) false (fun d =>
          Option.casesOn (decodeRatRep (Nat.unpair x).2) false (fun _ =>
            checkMetricDataLH L H d))) := by
      refine Primrec.option_casesOn (σ := Bool) h1 (Primrec.const false) (Primrec.to₂ ?_)
      refine Primrec.option_casesOn (σ := Bool) (h2.comp Primrec.fst)
        (Primrec.const false) (Primrec.to₂ ?_)
      exact (primrec_checkMetricDataLH L H).comp (Primrec.snd.comp Primrec.fst)
    exact hval_core.of_eq (fun x => by
      dsimp [validMetricPair]
      cases decodeLossTableData (Nat.unpair x).1 <;>
        cases decodeRatRep (Nat.unpair x).2 <;> rfl)
  let R_ge : ℕ → ℕ → Bool := fun x w => validMetricPair x && !(R_lt x w)
  have hR_ge_comp : mathlibComputableModel.ComputablePred2 R_ge :=
    Primrec.and.to_comp.comp ((hval_prim.to_comp.comp Computable.fst).pair
      (Primrec.not.to_comp.comp hR_lt_comp))
  refine ⟨R_ge, hR_ge_comp, fun x => ?_⟩
  constructor
  · rintro ⟨T, r, hT, rfl, hge⟩ w
    obtain ⟨_, hdec, _⟩ := decodeLossTableData_encodeLossTable T.toLossTable
    have hchk := checkMetricDataLH_encodeMetricTable L H T hT hdec
    have hv : validMetricPair (Nat.pair (encodeMetricTable T) (encodeRat r)) = true := by
      dsimp [validMetricPair]; rw [Nat.unpair_pair, hdec, decodeRatRep_encodeRat]; exact hchk
    have hn : R_lt (Nat.pair (encodeMetricTable T) (encodeRat r)) w = false := by
      by_contra h
      have h' : R_lt (Nat.pair (encodeMetricTable T) (encodeRat r)) w = true :=
        Bool.eq_true_of_not_eq_false h
      obtain ⟨T', r', _, heq, hlt⟩ := (hR_lt_spec _).mp ⟨w, h'⟩
      have hp := Nat.pair_eq_pair.mp heq
      have hTeq : T'.toLossTable = T.toLossTable := encodeLossTable_injective hp.1
      have hreq := encodeRat_injective hp.2
      rw [hTeq, hreq] at hlt
      linarith
    simp [R_ge, hv, hn]
  · intro hw
    have h0 := hw 0
    dsimp [R_ge] at h0
    simp only [Bool.and_eq_true] at h0
    have hv := h0.1
    dsimp [validMetricPair] at hv
    cases hd : decodeLossTableData (Nat.unpair x).1 with
    | none => simp [hd] at hv
    | some d =>
      cases hr : decodeRatRep (Nat.unpair x).2 with
      | none => simp [hd, hr] at hv
      | some rRep =>
        simp only [hd, hr] at hv
        obtain ⟨T, hT_class, hT_enc⟩ := exists_metric_of_checkMetricDataLH L H _ d hd hv
        obtain ⟨_, r, hr_eq, _⟩ := (decodeRatRep_some_iff _ rRep).mp hr
        have hx : x = Nat.pair (encodeMetricTable T) (encodeRat r) := by
          rw [hT_enc, ← hr_eq, Nat.pair_unpair]
        refine ⟨T, r, hT_class, hx, ?_⟩
        by_contra hlt_not
        obtain ⟨w, hRw⟩ := (hR_lt_spec x).mp ⟨T, r, hT_class, hx, lt_of_not_ge hlt_not⟩
        have hww := hw w
        dsimp [R_ge] at hww
        rw [hRw] at hww
        simp at hww

/-- Smallest `k < N` satisfying `p k = true` (returning `N` if none). -/
def minNatBelow (N : ℕ) (p : ℕ → Bool) : ℕ :=
  (List.range N).foldr (fun k acc => if p k = true then k else acc) N

lemma primrec_minNatBelow {α : Type*} [Primcodable α] {fn : α → ℕ} {p : α → ℕ → Bool}
    (hfn : Primrec fn) (hp : Primrec₂ p) :
    Primrec (fun a => minNatBelow (fn a) (p a)) := by
  refine (Primrec.list_foldr (Primrec.list_range.comp hfn) hfn (Primrec.to₂ ?_)).of_eq
    (fun _ => rfl)
  exact Primrec.ite (Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.const true)) (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma foldr_min_aux (N : ℕ) (p : ℕ → Bool) :
    ∀ l : List ℕ, List.Pairwise (· < ·) l → (∃ x ∈ l, p x = true) →
      let y := l.foldr (fun k acc => if p k = true then k else acc) N
      y ∈ l ∧ p y = true ∧ ∀ z ∈ l, z < y → p z = false := by
  intro l hpw hex
  induction l with
  | nil => rcases hex with ⟨x, hx, _⟩; simp at hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw; dsimp
    cases ha : p a
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      have hex_t : ∃ x ∈ t, p x = true := by
        obtain ⟨x, hx, hpx⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hxt
        · rw [ha] at hpx; simp at hpx
        · exact ⟨x, hxt, hpx⟩
      obtain ⟨hy_t, hpy, hmin_t⟩ := ih hpw.2 hex_t
      refine ⟨List.mem_cons_of_mem a hy_t, hpy, fun z hz hlt => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact ha
      · exact hmin_t z hzt hlt
    · simp only [ha, ↓reduceIte]
      refine ⟨List.mem_cons_self, ha, fun z hz hlt => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · exact absurd (lt_trans hlt (hpw.1 z hzt)) (lt_irrefl a)

lemma minNatBelow_spec (N : ℕ) (p : ℕ → Bool) (hex : ∃ m < N, p m = true) :
    let k := minNatBelow N p
    k < N ∧ p k = true ∧ ∀ j < k, p j = false := by
  obtain ⟨m, hm, hpm⟩ := hex
  have hpw : List.Pairwise (· < ·) (List.range N) := by
    induction N with
    | zero => simp
    | succ _ ih =>
      rw [List.range_succ, List.pairwise_append]
      exact ⟨ih, by simp, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact List.mem_range.mp ha⟩
  have h := foldr_min_aux N p (List.range N) hpw ⟨m, List.mem_range.mpr hm, hpm⟩
  dsimp at h
  exact ⟨List.mem_range.mp h.1, h.2.1, fun j hj =>
    h.2.2 j (List.mem_range.mpr (lt_trans hj (List.mem_range.mp h.1))) hj⟩

/-- Computable ceiling of `2 ^ ((a / b) * m)` via bounded `Nat` root search. -/
def ceilPow2Root (a b m : ℕ) : ℕ :=
  minNatBelow (2 ^ (a * m) + 1) (fun k => decide (1 ≤ k ∧ 2 ^ (a * m) ≤ k ^ b))

lemma primrec_ceilPow2Root :
    Primrec (fun s : (ℕ × ℕ) × ℕ => ceilPow2Root s.1.1 s.1.2 s.2) := by
  have hN : Primrec (fun s : (ℕ × ℕ) × ℕ => 2 ^ (s.1.1 * s.2) + 1) :=
    Primrec.succ.comp (primrec_nat_pow.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hp : Primrec₂ (fun (s : (ℕ × ℕ) × ℕ) (k : ℕ) =>
      decide (1 ≤ k ∧ 2 ^ (s.1.1 * s.2) ≤ k ^ s.1.2)) := by
    refine Primrec.to₂ ?_
    have h1 := (PrimrecRel.decide Primrec.nat_le).comp
      (Primrec.const 1) Primrec.snd
    have h2 := (PrimrecRel.decide Primrec.nat_le).comp
      (primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)))
      (primrec_nat_pow.comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    exact (Primrec.and.comp h1 h2).of_eq (fun z => by
      by_cases h1b : 1 ≤ z.2 <;> by_cases h2b : 2 ^ (z.1.1.1 * z.1.2) ≤ z.2 ^ z.1.1.2 <;>
        simp [h1b, h2b])
  exact primrec_minNatBelow hN hp

lemma ceilPow2Root_bounds (a b m : ℕ) (hb : 0 < b) :
    0 < ceilPow2Root a b m ∧
    ((a : ℝ) / (b : ℝ)) * (m : ℝ) ≤ log2 (ceilPow2Root a b m : ℝ) ∧
    log2 (ceilPow2Root a b m : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * (m : ℝ) + 1 := by
  let M := 2 ^ (a * m)
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hM_pow : M ≤ M ^ b := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ b := Nat.pow_le_pow_right hM1 hb
  have hspec := minNatBelow_spec (M + 1) (fun k => decide (1 ≤ k ∧ M ≤ k ^ b))
    ⟨M, Nat.lt_succ_self M, by simp [hM1, hM_pow]⟩
  dsimp at hspec
  change ceilPow2Root a b m < M + 1 ∧ _ at hspec
  set k := ceilPow2Root a b m
  have hk_prop : 1 ≤ k ∧ M ≤ k ^ b := of_decide_eq_true hspec.2.1
  have hk_pos : 0 < k := hk_prop.1
  have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlow : ((a : ℝ) / (b : ℝ)) * (m : ℝ) ≤ log2 (k : ℝ) := by
    have hlog := log2_le_log2 hM_posR (by exact_mod_cast hk_prop.2 : (M : ℝ) ≤ ((k ^ b : ℕ) : ℝ))
    have hlogM : log2 (M : ℝ) = (a : ℝ) * (m : ℝ) := by
      dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num) (a * m),
        log2_two, mul_one, Nat.cast_mul]
    have hlogK : log2 ((k ^ b : ℕ) : ℝ) = (b : ℝ) * log2 (k : ℝ) := by
      rw [Nat.cast_pow, log2_pow_eq hk_posR b]
    rw [hlogM, hlogK] at hlog
    rw [div_mul_eq_mul_div, div_le_iff₀ hb_posR]; linarith
  have hhigh : log2 (k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * (m : ℝ) + 1 := by
    by_cases hk1 : k = 1
    · rw [hk1, Nat.cast_one, log2_one]; positivity
    · have hk2 : 2 ≤ k := by omega
      have hkm1_false := hspec.2.2 (k - 1) (by omega)
      have hkm1_lt : (k - 1) ^ b < M := by
        by_contra hge
        have ht : decide (1 ≤ k - 1 ∧ M ≤ (k - 1) ^ b) = true :=
          decide_eq_true ⟨by omega, not_lt.mp hge⟩
        rw [ht] at hkm1_false; simp at hkm1_false
      have hmul_lt : (2 * (k - 1)) ^ b < 2 ^ b * M := by
        rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_left hkm1_lt (pow_pos (by omega) b)
      have hnat : k ^ b < 2 ^ (b + a * m) :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) b)
          (by calc (2 * (k - 1)) ^ b < 2 ^ b * M := hmul_lt
              _ = 2 ^ (b + a * m) := by dsimp [M]; rw [pow_add])
      have hlog := log2_le_log2 (pow_pos hk_posR b) (by exact_mod_cast hnat.le)
      have hlogK : log2 ((k : ℝ) ^ b) = (b : ℝ) * log2 (k : ℝ) := log2_pow_eq hk_posR b
      have hlogR : log2 ((2 ^ (b + a * m) : ℕ) : ℝ) = (b : ℝ) + (a : ℝ) * (m : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num), log2_two, mul_one,
          Nat.cast_add, Nat.cast_mul]
      rw [Nat.cast_pow] at hlog; rw [hlogK, hlogR] at hlog
      have hdiv : log2 (k : ℝ) ≤ ((b : ℝ) + (a : ℝ) * (m : ℝ)) / (b : ℝ) :=
        (le_div_iff₀ hb_posR).mpr (by linarith)
      have heq : ((b : ℝ) + (a : ℝ) * (m : ℝ)) / (b : ℝ) =
          ((a : ℝ) / (b : ℝ)) * (m : ℝ) + 1 := by field [hb_posR.ne']
      linarith
  exact ⟨hk_pos, hlow, hhigh⟩

/-- Entrywise `RatRep` cost for `buildTwoScaleMetric`. -/
def twoScaleEntryRatRep (d : LossTableData) (Lrep Hrep : RatRep) (K M1 i q j : ℕ) : RatRep :=
  let NL := d.1 * K * M1
  if i = j then (false, 0, 1)
  else if i < NL then
    if j < NL then Hrep
    else
      if (i / M1) % K = (j - NL) % K then
        if ratRepEq (tableDataCost d ((i / M1) / K) q ((j - NL) / K)) (false, 0, 1) = true
        then Lrep else Hrep
      else Hrep
  else
    if j < NL then
      if (j / M1) % K = (i - NL) % K then
        if ratRepEq (tableDataCost d ((j / M1) / K) q ((i - NL) / K)) (false, 0, 1) = true
        then Lrep else Hrep
      else Hrep
    else Lrep

/-- Primitive-recursive Gödel-code builder for `buildTwoScaleMetric`. -/
def twoScaleMetricCode (Lrep Hrep : RatRep) (K M1 dCode : ℕ) : ℕ :=
  if K = 0 ∨ M1 = 0 then 0 else
  match decodeLossTableData dCode with
  | none => 0
  | some d =>
    let Xplus := d.1 * K * M1 + d.2.2.1 * K
    let Qplus := d.2.1
    let entries := (List.range (Xplus * Qplus * Xplus)).map (fun idx =>
      let i := idx / (Qplus * Xplus)
      let rem := idx % (Qplus * Xplus)
      encodeRatRep (twoScaleEntryRatRep d Lrep Hrep K M1 i (rem / Xplus) (rem % Xplus)))
    Nat.pair Xplus (Nat.pair Qplus (Nat.pair Xplus (encodeNatList entries)))

lemma primrec_twoScaleEntryRatRep (Lrep Hrep : RatRep) :
    Primrec (fun z : (((LossTableData × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) =>
      twoScaleEntryRatRep z.1.1.1 Lrep Hrep z.1.1.2 z.1.2 z.2.1.1 z.2.1.2 z.2.2) := by
  let sd := Primrec.fst.comp (Primrec.fst.comp
    (Primrec.fst : Primrec (fun z : (((LossTableData × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)) => z.1)))
  let sK := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  let sM1 := Primrec.snd.comp Primrec.fst
  let si := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  let sq := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  let sj := Primrec.snd.comp Primrec.snd
  let sNL := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.fst.comp sd) sK) sM1
  let hEq1 := primrec_ratRepEq.comp (primrec_tableDataCost.comp (Primrec.pair sd
    (Primrec.pair (Primrec.nat_div.comp (Primrec.nat_div.comp si sM1) sK)
      (Primrec.pair sq (Primrec.nat_div.comp (Primrec.nat_sub.comp sj sNL) sK)))))
    (Primrec.const (false, 0, 1))
  let hEq2 := primrec_ratRepEq.comp (primrec_tableDataCost.comp (Primrec.pair sd
    (Primrec.pair (Primrec.nat_div.comp (Primrec.nat_div.comp sj sM1) sK)
      (Primrec.pair sq (Primrec.nat_div.comp (Primrec.nat_sub.comp si sNL) sK)))))
    (Primrec.const (false, 0, 1))
  let b1 := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp si sM1) sK)
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp sj sNL) sK))
    (Primrec.ite (Primrec.eq.comp hEq1 (Primrec.const true))
      (Primrec.const Lrep) (Primrec.const Hrep)) (Primrec.const Hrep)
  let b2 := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp sj sM1) sK)
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp si sNL) sK))
    (Primrec.ite (Primrec.eq.comp hEq2 (Primrec.const true))
      (Primrec.const Lrep) (Primrec.const Hrep)) (Primrec.const Hrep)
  exact (Primrec.ite (Primrec.eq.comp si sj) (Primrec.const (false, 0, 1))
    (Primrec.ite (Primrec.nat_lt.comp si sNL)
      (Primrec.ite (Primrec.nat_lt.comp sj sNL) (Primrec.const Hrep) b1)
      (Primrec.ite (Primrec.nat_lt.comp sj sNL) b2 (Primrec.const Lrep)))).of_eq (fun _ => rfl)

lemma primrec_twoScaleMetricCode (Lrep Hrep : RatRep) :
    Primrec (fun p : (ℕ × ℕ) × ℕ => twoScaleMetricCode Lrep Hrep p.1.1 p.1.2 p.2) := by
  have hstep : Primrec (fun s : (LossTableData × ℕ) × ℕ =>
      let d := s.1.1; let K := s.1.2; let M1 := s.2
      let Xplus := d.1 * K * M1 + d.2.2.1 * K; let Qplus := d.2.1
      let entries := (List.range (Xplus * Qplus * Xplus)).map (fun idx =>
        let i := idx / (Qplus * Xplus); let rem := idx % (Qplus * Xplus)
        encodeRatRep (twoScaleEntryRatRep d Lrep Hrep K M1 i (rem / Xplus) (rem % Xplus)))
      Nat.pair Xplus (Nat.pair Qplus (Nat.pair Xplus (encodeNatList entries)))) := by
    let sd := Primrec.fst.comp (Primrec.fst :
      Primrec (fun s : (LossTableData × ℕ) × ℕ => s.1))
    let sK := Primrec.snd.comp Primrec.fst
    let sM1 := Primrec.snd
    let sXp := Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp sd) sK) sM1)
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp sd))) sK)
    let sQp := Primrec.fst.comp (Primrec.snd.comp sd)
    have hentry : Primrec₂ (fun (s : (LossTableData × ℕ) × ℕ) (idx : ℕ) =>
        let d := s.1.1; let K := s.1.2; let M1 := s.2
        let Xplus := d.1 * K * M1 + d.2.2.1 * K; let Qplus := d.2.1
        let i := idx / (Qplus * Xplus); let rem := idx % (Qplus * Xplus)
        encodeRatRep (twoScaleEntryRatRep d Lrep Hrep K M1 i (rem / Xplus) (rem % Xplus))) := by
      refine Primrec.to₂ ?_
      let zXp := sXp.comp Primrec.fst
      let zQX := Primrec.nat_mul.comp (sQp.comp Primrec.fst) zXp
      let zrem := Primrec.nat_mod.comp Primrec.snd zQX
      exact primrec_encodeRatRep.comp ((primrec_twoScaleEntryRatRep Lrep Hrep).comp
        (Primrec.pair Primrec.fst (Primrec.pair (Primrec.nat_div.comp Primrec.snd zQX)
          (Primrec.pair (Primrec.nat_div.comp zrem zXp) (Primrec.nat_mod.comp zrem zXp)))))
    exact Primrec₂.natPair.comp sXp (Primrec₂.natPair.comp sQp (Primrec₂.natPair.comp sXp
      (primrec_encodeNatList.comp (Primrec.list_map (Primrec.list_range.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp sXp sQp) sXp)) hentry))))
  have hdec := Primrec.option_casesOn (σ := ℕ) (primrec_decodeLossTableData.comp Primrec.snd)
    (Primrec.const 0) (Primrec.to₂ (hstep.comp (Primrec.pair (Primrec.pair Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  have hcond := Primrec.ite (Primrec.eq.comp (Primrec.nat_mul.comp
    (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
    (Primrec.const 0) hdec
  refine hcond.of_eq (fun p => ?_)
  dsimp [twoScaleMetricCode]
  by_cases hKM : p.1.1 = 0 ∨ p.1.2 = 0
  · have hmul : p.1.1 * p.1.2 = 0 := by rcases hKM with h | h <;> simp [h]
    simp [hKM, hmul]
  · have hmul : p.1.1 * p.1.2 ≠ 0 := Nat.mul_ne_zero (fun h => hKM (Or.inl h))
      (fun h => hKM (Or.inr h))
    simp only [hKM, hmul, ↓reduceIte]; cases hd : decodeLossTableData p.2 <;> simp [hd]

lemma twoScaleEquiv_symm_coord (Xbin K M1 Abin : ℕ) (hK : 0 < K) (hM1 : 0 < M1)
    (i : Fin (Xbin * K * M1 + Abin * K)) :
    (i.1 < Xbin * K * M1 →
      ∃ (hi : i.1 < Xbin * K * M1),
        (twoScaleEquiv Xbin K M1 Abin).symm i =
          Sum.inl ((⟨(i.1 / M1) / K, by
              have h1 : i.1 / M1 < Xbin * K := by rw [Nat.div_lt_iff_lt_mul hM1]; exact hi
              rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩,
            ⟨(i.1 / M1) % K, Nat.mod_lt _ hK⟩), ⟨i.1 % M1, Nat.mod_lt _ hM1⟩)) ∧
    (Xbin * K * M1 ≤ i.1 →
      (twoScaleEquiv Xbin K M1 Abin).symm i =
        Sum.inr (⟨(i.1 - Xbin * K * M1) / K, by
            have h1 : i.1 - Xbin * K * M1 < Abin * K := by omega
            rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩,
          ⟨(i.1 - Xbin * K * M1) % K, Nat.mod_lt _ hK⟩)) := by
  constructor
  · intro hi
    refine ⟨hi, ?_⟩
    have hi_eq : i = Fin.castAdd (Abin * K) ⟨i.1, hi⟩ := rfl
    rw [hi_eq]
    simp only [twoScaleEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
      Equiv.refl_apply]
    rfl
  · intro hge
    have hk : i.1 - Xbin * K * M1 < Abin * K := by omega
    have hi_eq : i = Fin.natAdd (Xbin * K * M1) ⟨i.1 - Xbin * K * M1, hk⟩ := by
      ext; simp only [Fin.val_natAdd]; omega
    rw [hi_eq]
    simp only [twoScaleEquiv, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr]
    rfl

lemma twoScaleEntry_cross_eq (ρ : LossTable) (L H : ℚ) (K M1 : ℕ) (rs : List RatRep)
    (hcost : ∀ x q a, ratRepToRat (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) x.1 q.1 a.1) = ρ.c x q a)
    (hK : 0 < K) (hM1 : 0 < M1) (iL q jR : ℕ)
    (hiL : iL < ρ.X * K * M1) (hq : q < ρ.Q) (hjR : jR < ρ.A * K) :
    ratRepToRat (if (iL / M1) % K = jR % K then
        if ratRepEq (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) ((iL / M1) / K) q (jR / K))
          (false, 0, 1) = true then ratToRatRep L else ratToRatRep H
      else ratToRatRep H) =
      (if (⟨(iL / M1) % K, Nat.mod_lt _ hK⟩ : Fin K) = ⟨jR % K, Nat.mod_lt _ hK⟩ ∧
          ρ.c ⟨(iL / M1) / K, by
              have h1 : iL / M1 < ρ.X * K := by rw [Nat.div_lt_iff_lt_mul hM1]; exact hiL
              rw [Nat.div_lt_iff_lt_mul hK]; exact h1⟩
            ⟨q, hq⟩
            ⟨jR / K, by rw [Nat.div_lt_iff_lt_mul hK]; exact hjR⟩ = 0
      then L else H) := by
  have hx_lt : (iL / M1) / K < ρ.X := by
    have h1 : iL / M1 < ρ.X * K := by rw [Nat.div_lt_iff_lt_mul hM1]; exact hiL
    rw [Nat.div_lt_iff_lt_mul hK]; exact h1
  have ha_lt : jR / K < ρ.A := by rw [Nat.div_lt_iff_lt_mul hK]; exact hjR
  have hce := hcost ⟨(iL / M1) / K, hx_lt⟩ ⟨q, hq⟩ ⟨jR / K, ha_lt⟩
  have hreq : ratRepEq (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) ((iL / M1) / K) q (jR / K))
      (false, 0, 1) = true ↔ ρ.c ⟨(iL / M1) / K, hx_lt⟩ ⟨q, hq⟩ ⟨jR / K, ha_lt⟩ = 0 := by
    rw [ratRepEq_iff, hce]; rfl
  by_cases hu : (iL / M1) % K = jR % K
  · have hu_fin : (⟨(iL / M1) % K, Nat.mod_lt _ hK⟩ : Fin K) =
        ⟨jR % K, Nat.mod_lt _ hK⟩ := Fin.ext hu
    by_cases hc0 : ratRepEq (tableDataCost (ρ.X, ρ.Q, ρ.A, rs) ((iL / M1) / K) q (jR / K))
        (false, 0, 1) = true
    · simp [hu, hu_fin, hc0, hreq.mp hc0, ratRepToRat_ratToRatRep]
    · have hc0' : ρ.c _ _ _ ≠ 0 := fun h => hc0 (hreq.mpr h)
      simp [hu, hu_fin, hc0, hc0', ratRepToRat_ratToRatRep]
  · have hu_fin : (⟨(iL / M1) % K, Nat.mod_lt _ hK⟩ : Fin K) ≠
        ⟨jR % K, Nat.mod_lt _ hK⟩ := fun h => hu (congrArg Fin.val h)
    simp [hu, hu_fin, ratRepToRat_ratToRatRep]

lemma twoScaleMetricCode_eq (ρ : LossTable)
    (hbin : ∀ x q a, ρ.c x q a = 0 ∨ ρ.c x q a = 1)
    (L H : ℚ) (hL : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1)
    (K M1 : ℕ) (hK : 0 < K) (hM1 : 0 < M1) :
    twoScaleMetricCode (ratToRatRep L) (ratToRatRep H) K M1 (encodeLossTable ρ) =
      encodeMetricTable (buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1) := by
  obtain ⟨rs, hdec, _, hcost⟩ := decodeLossTableData_encodeLossTable ρ
  let Tp := buildTwoScaleMetric ρ hbin L H hL hLH hH2L hH1 K M1 hK hM1
  have hKM : ¬ (K = 0 ∨ M1 = 0) := by omega
  dsimp [twoScaleMetricCode]; simp only [hKM, ↓reduceIte, hdec]
  have hlen_rhs :
      (((List.finRange Tp.X).map fun x => ((List.finRange Tp.Q).map fun q =>
        (List.finRange Tp.A).map fun a => encodeRat (Tp.c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) []).length = Tp.X * Tp.Q * Tp.A := by
    rw [flatten_map_finRange_length Tp.X _ (Tp.Q * Tp.A)
      (fun _ => flatten_map_finRange_length Tp.Q _ Tp.A (fun _ => by simp))]; ring
  have hL_eq :
      (List.range (Tp.X * Tp.Q * Tp.X)).map (fun idx =>
        let i := idx / (Tp.Q * Tp.X); let rem := idx % (Tp.Q * Tp.X)
        encodeRatRep (twoScaleEntryRatRep (ρ.X, ρ.Q, ρ.A, rs)
          (ratToRatRep L) (ratToRatRep H) K M1 i (rem / Tp.X) (rem % Tp.X))) =
      ((List.finRange Tp.X).map fun x => ((List.finRange Tp.Q).map fun q =>
        (List.finRange Tp.A).map fun a => encodeRat (Tp.c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) [] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen_rhs]; rfl)
      (fun idx h1 h2 => ?_)
    rw [List.length_map, List.length_range] at h1
    have hQX_pos : 0 < Tp.Q * Tp.X := Nat.mul_pos Tp.hQ Tp.hX
    let i := idx / (Tp.Q * Tp.X); let rem := idx % (Tp.Q * Tp.X)
    let q := rem / Tp.X; let j := rem % Tp.X
    have hi_lt : i < Tp.X := Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact h1)
    have hq_lt : q < Tp.Q := Nat.div_lt_of_lt_mul (Nat.mod_lt _ hQX_pos)
    have hj_lt : j < Tp.X := Nat.mod_lt _ Tp.hX
    have hidx_eq : (i * Tp.Q + q) * Tp.A + j = idx := by
      have h1' := Nat.div_add_mod idx (Tp.Q * Tp.X); have h2' := Nat.div_add_mod rem Tp.X
      have hAeq : Tp.A = Tp.X := Tp.eq_dim; dsimp [i, rem, q, j] at *; rw [hAeq]; nlinarith
    have hget_rhs := encodeLossTable_entries_get Tp.toLossTable
      ⟨i, hi_lt⟩ ⟨q, hq_lt⟩ ⟨j, Tp.eq_dim ▸ hj_lt⟩
    rw [hidx_eq, ← List.getElem?_eq_getElem h2] at hget_rhs
    rw [Option.some.inj hget_rhs.symm]
    simp only [List.getElem_map, List.getElem_range]
    let rep := twoScaleEntryRatRep (ρ.X, ρ.Q, ρ.A, rs)
      (ratToRatRep L) (ratToRatRep H) K M1 i q j
    have hrep_can : ratRepCanonical rep = true := by
      dsimp [rep, twoScaleEntryRatRep]; split_ifs <;> first | rfl | exact ratToRatRep_canonical _
    rw [← encodeRat_ratRepToRat_of_canonical hrep_can]
    congr 1
    have hci := twoScaleEquiv_symm_coord ρ.X K M1 ρ.A hK hM1 ⟨i, hi_lt⟩
    have hcj := twoScaleEquiv_symm_coord ρ.X K M1 ρ.A hK hM1 ⟨j, hj_lt⟩
    dsimp [Tp, buildTwoScaleMetric, twoScalePairDist, rep, twoScaleEntryRatRep]
    by_cases hij : i = j
    · have hij_fin : (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨i, hi_lt⟩ =
          (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨j, hj_lt⟩ := by congr 1; exact Fin.ext hij
      simp [hij, hij_fin, ratRepToRat]
    · have hij_fin : (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨i, hi_lt⟩ ≠
          (twoScaleEquiv ρ.X K M1 ρ.A).symm ⟨j, hj_lt⟩ :=
        fun h => hij (congrArg Fin.val ((twoScaleEquiv ρ.X K M1 ρ.A).symm.injective h))
      simp only [hij, hij_fin, ↓reduceIte]
      by_cases hiL : i < ρ.X * K * M1
      · obtain ⟨_, hsi⟩ := hci.1 hiL
        by_cases hjL : j < ρ.X * K * M1
        · obtain ⟨_, hsj⟩ := hcj.1 hjL; rw [hsi, hsj]; simp [hiL, hjL, ratRepToRat_ratToRatRep]
        · have hj_ge : ρ.X * K * M1 ≤ j := not_lt.mp hjL
          have hjR : j - ρ.X * K * M1 < ρ.A * K := by have := hj_lt; dsimp [Tp] at this; omega
          rw [hsi, hcj.2 hj_ge]; simp only [hiL, hjL, ↓reduceIte]
          exact twoScaleEntry_cross_eq ρ L H K M1 rs hcost hK hM1 i q (j - ρ.X * K * M1)
            hiL hq_lt hjR
      · have hi_ge : ρ.X * K * M1 ≤ i := not_lt.mp hiL
        have hiR : i - ρ.X * K * M1 < ρ.A * K := by have := hi_lt; dsimp [Tp] at this; omega
        by_cases hjL : j < ρ.X * K * M1
        · obtain ⟨_, hsj⟩ := hcj.1 hjL
          rw [hci.2 hi_ge, hsj]; simp only [hiL, hjL, ↓reduceIte]
          exact twoScaleEntry_cross_eq ρ L H K M1 rs hcost hK hM1 j q (i - ρ.X * K * M1)
            hjL hq_lt hiR
        · rw [hci.2 hi_ge, hcj.2 (not_lt.mp hjL)]; simp [hiL, hjL, ratRepToRat_ratToRatRep]
  unfold encodeMetricTable encodeLossTable; rw [hL_eq]; rfl

lemma ratRepCanonical_add (a b : RatRep) : ratRepCanonical (ratRepAdd a b) = true := by
  unfold ratRepAdd; split_ifs <;> exact ratRepCanonical_normRatRep _ _ _

lemma ratRepCanonical_sub (a b : RatRep) : ratRepCanonical (ratRepSub a b) = true := by
  unfold ratRepSub; exact ratRepCanonical_add _ _

lemma ratRepCanonical_mul (a b : RatRep) : ratRepCanonical (ratRepMul a b) = true := by
  unfold ratRepMul; exact ratRepCanonical_normRatRep _ _ _

lemma ratRepCanonical_div (a b : RatRep) : ratRepCanonical (ratRepDiv a b) = true := by
  unfold ratRepDiv; split_ifs; rfl; exact ratRepCanonical_mul _ _

/-- Strictly pre-metric §7.5 + §19 binary-lift source curve interface conditional on `hS`.
    Contains ONLY binary `LossTable` properties (no metric embedding, no `InMetricClassLH`,
    and no reducibility assumptions). -/
structure Step2ConvexSource (C : ComputableModel) (hS : BCVIIPromise C) where
  c0 : ℕ → ℚ
  hc0_bounds : ∀ e, 0 < c0 e ∧ c0 e ≤ 1
  ovh : ℕ → ℚ
  hovh_nn : ∀ e, 0 ≤ ovh e
  srcTable : ℚ → ℕ → ℕ → ℕ → LossTable
  srcTable_bin : ∀ P0 L_nat t e x q a,
    (srcTable P0 L_nat t e).c x q a = 0 ∨ (srcTable P0 L_nat t e).c x q a = 1
  srcTable_X_eq : ∀ P0 L_nat t e, 2 ≤ P0 →
    (srcTable P0 L_nat t e).X = 2 ^ (t * L_nat)
  srcTable_A_le : ∀ P0 L_nat t e,
    (srcTable P0 L_nat t e).A ≤ (srcTable P0 L_nat t e).X
  yes_rate : ∀ P0 L_nat t e, 2 ≤ P0 → 0 < L_nat → 0 < t → C.Halts e →
    R_J (srcTable P0 L_nat t e) (1 / 10) (by norm_num) ≤ (t : ℝ)
  no_convex_entropy : ∀ P0 L_nat t e, 2 ≤ P0 → 0 < L_nat → 0 < t →
    (P0 : ℝ) + (ovh e : ℝ) ≤ (L_nat : ℝ) → ¬ C.Halts e →
    ∃ f : ℝ → ℝ,
      (∀ y, 0 ≤ y → y ≤ 1 → 0 ≤ f y) ∧
      (∀ a b lam, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ lam → lam ≤ 1 →
        f (lam * a + (1 - lam) * b) ≤ lam * f a + (1 - lam) * f b) ∧
      (1 + (c0 e : ℝ)) / (L_nat : ℝ) ≤ f (1 / 10) ∧
      f ((1 / 10 : ℝ) * (P0 : ℝ) / ((P0 : ℝ) - 1)) = 0 ∧
      (∀ y, (1 / 10 : ℝ) ≤ y → y < (1 / 10 : ℝ) * (P0 : ℝ) / ((P0 : ℝ) - 1) →
        (step2Deficit (P0 : ℝ) (1 / 10) y +
          (c0 e : ℝ) * (step2Deficit (P0 : ℝ) (1 / 10) y) ^ 2) / (L_nat : ℝ) ≤ f y) ∧
      (∀ ν : Fin (srcTable P0 L_nat t e).X → ℝ, IsProbDist ν →
        shannonEntropy ν ≤ log2 ((srcTable P0 L_nat t e).X : ℝ) -
          ((t : ℝ) * (L_nat : ℝ)) * min 1 (f (g (srcTable P0 L_nat t e) ν)))

/-- Concrete `Mathlib` computability witness for `Step2ConvexSource`. -/
structure Step2ConvexSourceComputable (hS : BCVIIPromise mathlibComputableModel)
    (hSrc : Step2ConvexSource mathlibComputableModel hS) where
  c0_comp : Computable (fun e => encodeRat (hSrc.c0 e))
  ovh_comp : Computable (fun e => encodeRat (hSrc.ovh e))
  srcTable_comp : ∀ (fP0 : ℕ → ℚ) (fL ft : ℕ → ℕ),
    Computable (fun e => encodeRat (fP0 e)) → Computable fL → Computable ft →
    Computable (fun e => encodeLossTable (hSrc.srcTable (fP0 e) (fL e) (ft e) e))

def step6Eta (p q : ℕ) : ℚ :=
  min (1 / 8 : ℚ) ((2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)))

def step6D19 (p q : ℕ) : ℚ := (1 - step6Eta p q) * (1 / 10)
def step6Q19 (p q : ℕ) : ℚ := 1 + 1 / step6D19 p q
def step6GapDen (p q : ℕ) : ℚ := (p : ℚ) + ((q : ℚ) - (p : ℚ)) * (1 / 10)
def step6Target (p q : ℕ) : ℚ := (1 - step6Eta p q) / (1 + step6D19 p q)
def step6EpsGap (p q : ℕ) : ℚ := step6Target p q - ((q : ℚ) - (p : ℚ)) / step6GapDen p q
def step6SlopeDen (p q : ℕ) : ℚ :=
  (1 / 2 - (1 / 10 : ℚ)) * (((q : ℚ) - (p : ℚ)) / step6GapDen p q)

def step6B1Rep (p q : ℕ) (ovhRep : RatRep) : RatRep :=
  ratRepAdd (ratRepDiv (ratRepMul (ratToRatRep (step6Target p q))
    (ratRepAdd (false, 1, 1) ovhRep)) (ratToRatRep (step6EpsGap p q))) (false, 1, 1)

def step6B2Rep (p q : ℕ) (c0Rep : RatRep) : RatRep :=
  ratRepAdd (ratRepDiv (ratRepAdd (false, 1, 1) (ratRepMul (false, 7, 16) c0Rep))
    (ratToRatRep (step6SlopeDen p q))) (false, 1, 1)

def step6P0MinRep (p q : ℕ) (c0Rep ovhRep : RatRep) : RatRep :=
  let b1 := step6B1Rep p q ovhRep; let b2 := step6B2Rep p q c0Rep
  let m12 := if ratRepLe b1 b2 = true then b2 else b1
  if ratRepLe (false, 2, 1) m12 = true then m12 else (false, 2, 1)

def step6KMul (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  let r := ratRepAdd (ratRepAdd (step6P0MinRep p q c0Rep ovhRep) ovhRep) (false, e, 1)
  r.2.1 / (if r.2.2 = 0 then 1 else r.2.2) + 1

def step6P0Rep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepSub (false, step6KMul p q c0Rep ovhRep e * (step6Q19 p q).den, 1) ovhRep

def step6LNat (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  step6KMul p q c0Rep ovhRep e * (step6Q19 p q).num.natAbs

def step6REffRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepAdd (false, 1, 1) (ratRepMul (false, 7, 16) c0Rep))
    (false, step6LNat p q c0Rep ovhRep e, 1)

def step6RYesRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (false, 1, 1) (false, step6LNat p q c0Rep ovhRep e, 1)

def step6SBitRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepMul (ratRepDiv (ratRepSub (step6P0Rep p q c0Rep ovhRep e) (false, 1, 1))
    (ratRepMul (false, 1, 10) (false, step6LNat p q c0Rep ovhRep e, 1)))
    (ratRepAdd (false, 1, 1) (ratRepDiv c0Rep (false, 2, 1)))

def step6SStarRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (step6SBitRep p q c0Rep ovhRep e) (ratToRatRep ((q : ℚ) - (p : ℚ)))

def step6CMRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepSub (ratRepMul (step6SStarRep p q c0Rep ovhRep e) (ratToRatRep (step6GapDen p q)))
    (ratRepSub (false, 1, 1) (step6REffRep p q c0Rep ovhRep e))

def step6CKRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepSub (ratRepMul (step6SStarRep p q c0Rep ovhRep e)
    (ratToRatRep (((p : ℚ) + (q : ℚ)) / 2)))
    (ratRepAdd (step6CMRep p q c0Rep ovhRep e) (false, 1, 1))) (false, 2, 1)

def step6SYesRep (p q : ℕ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepSub (ratRepAdd (step6CMRep p q c0Rep ovhRep e) (false, 1, 1))
    (step6RYesRep p q c0Rep ovhRep e)) (ratToRatRep (step6GapDen p q))

def step6TVal (p q d : ℕ) (err : ℚ) (c0Rep : RatRep) : ℕ :=
  let g := ratRepDiv (ratRepMul (ratRepMul (false, 7, 16) c0Rep) (false, d, 1))
    (ratToRatRep (step6GapDen p q))
  let tr := ratRepDiv (ratToRatRep (2 * err + 5)) g
  tr.2.1 / (if tr.2.2 = 0 then 1 else tr.2.2) + 1

def step6MScale (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  step6TVal p q d err c0Rep * step6LNat p q c0Rep ovhRep e

def step6KVal (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  let r := step6CKRep p q c0Rep ovhRep e
  ceilPow2Root r.2.1 r.2.2 (step6MScale p q d err c0Rep ovhRep e)

def step6M1Val (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : ℕ :=
  let r := step6CMRep p q c0Rep ovhRep e
  ceilPow2Root r.2.1 r.2.2 (step6MScale p q d err c0Rep ovhRep e)

def step6YBdRep (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepAdd (ratRepMul (ratRepSub (ratRepAdd (ratRepAdd (step6CKRep p q c0Rep ovhRep e)
    (step6CMRep p q c0Rep ovhRep e)) (false, 1, 1))
    (ratRepMul (false, d, 1) (step6SYesRep p q c0Rep ovhRep e)))
    (false, step6MScale p q d err c0Rep ovhRep e, 1)) (false, 3, 1)

def step6NBdRep (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepSub (ratRepMul (ratRepSub (ratRepAdd (ratRepAdd (step6CKRep p q c0Rep ovhRep e)
    (step6CMRep p q c0Rep ovhRep e)) (false, 1, 1))
    (ratRepMul (false, d, 1) (step6SStarRep p q c0Rep ovhRep e)))
    (false, step6MScale p q d err c0Rep ovhRep e, 1)) (false, 2, 1)

def step6CutRep (p q d : ℕ) (err : ℚ) (c0Rep ovhRep : RatRep) (e : ℕ) : RatRep :=
  ratRepDiv (ratRepAdd (step6YBdRep p q d err c0Rep ovhRep e)
    (step6NBdRep p q d err c0Rep ovhRep e)) (false, 2, 1)

lemma primrec_step6_params (p q d : ℕ) (err : ℚ) :
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6P0Rep p q z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6LNat p q z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6TVal p q d err z.1.1) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6KVal p q d err z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6M1Val p q d err z.1.1 z.1.2 z.2) ∧
    Primrec (fun z : (RatRep × RatRep) × ℕ => step6CutRep p q d err z.1.1 z.1.2 z.2) := by
  let zc0 : Primrec (fun z : (RatRep × RatRep) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  let zov : Primrec (fun z : (RatRep × RatRep) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  let ze : Primrec (fun z : (RatRep × RatRep) × ℕ => z.2) := Primrec.snd
  have hb1 := primrec_ratRepAdd.comp (primrec_ratRepDiv.comp (primrec_ratRepMul.comp
    (Primrec.const (ratToRatRep (step6Target p q)))
    (primrec_ratRepAdd.comp (Primrec.const (false, 1, 1)) zov))
    (Primrec.const (ratToRatRep (step6EpsGap p q)))) (Primrec.const (false, 1, 1))
  have hb2 := primrec_ratRepAdd.comp (primrec_ratRepDiv.comp (primrec_ratRepAdd.comp
    (Primrec.const (false, 1, 1)) (primrec_ratRepMul.comp (Primrec.const (false, 7, 16)) zc0))
    (Primrec.const (ratToRatRep (step6SlopeDen p q)))) (Primrec.const (false, 1, 1))
  have hp0m : Primrec (fun z : (RatRep × RatRep) × ℕ => step6P0MinRep p q z.1.1 z.1.2) := by
    have hm12 := Primrec.ite (Primrec.eq.comp (primrec_ratRepLe.comp hb1 hb2) (Primrec.const true))
      hb2 hb1
    exact (Primrec.ite (Primrec.eq.comp (primrec_ratRepLe.comp (Primrec.const (false, 2, 1)) hm12)
      (Primrec.const true)) hm12 (Primrec.const (false, 2, 1))).of_eq (fun _ => rfl)
  have hkm : Primrec (fun z : (RatRep × RatRep) × ℕ => step6KMul p q z.1.1 z.1.2 z.2) := by
    have hr := primrec_ratRepAdd.comp (primrec_ratRepAdd.comp hp0m zov)
      (Primrec.pair (Primrec.const false) (Primrec.pair ze (Primrec.const 1)))
    have hrd := Primrec.snd.comp (Primrec.snd.comp hr)
    exact (Primrec.succ.comp (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp hr))
      (Primrec.ite (Primrec.eq.comp hrd (Primrec.const 0)) (Primrec.const 1) hrd))).of_eq
      (fun _ => rfl)
  have hp0 : Primrec (fun z : (RatRep × RatRep) × ℕ => step6P0Rep p q z.1.1 z.1.2 z.2) :=
    primrec_ratRepSub.comp (Primrec.pair (Primrec.const false) (Primrec.pair
      (Primrec.nat_mul.comp hkm (Primrec.const (step6Q19 p q).den)) (Primrec.const 1))) zov
  have hl : Primrec (fun z : (RatRep × RatRep) × ℕ => step6LNat p q z.1.1 z.1.2 z.2) :=
    Primrec.nat_mul.comp hkm (Primrec.const (step6Q19 p q).num.natAbs)
  have hreff := primrec_ratRepDiv.comp (primrec_ratRepAdd.comp (Primrec.const (false, 1, 1))
    (primrec_ratRepMul.comp (Primrec.const (false, 7, 16)) zc0))
    (Primrec.pair (Primrec.const false) (Primrec.pair hl (Primrec.const 1)))
  have hryes := primrec_ratRepDiv.comp (Primrec.const (false, 1, 1))
    (Primrec.pair (Primrec.const false) (Primrec.pair hl (Primrec.const 1)))
  have hsbit := primrec_ratRepMul.comp (primrec_ratRepDiv.comp
    (primrec_ratRepSub.comp hp0 (Primrec.const (false, 1, 1)))
    (primrec_ratRepMul.comp (Primrec.const (false, 1, 10))
      (Primrec.pair (Primrec.const false) (Primrec.pair hl (Primrec.const 1)))))
    (primrec_ratRepAdd.comp (Primrec.const (false, 1, 1))
      (primrec_ratRepDiv.comp zc0 (Primrec.const (false, 2, 1))))
  have hsstar := primrec_ratRepDiv.comp hsbit (Primrec.const (ratToRatRep ((q : ℚ) - (p : ℚ))))
  have hcm := primrec_ratRepSub.comp
    (primrec_ratRepMul.comp hsstar (Primrec.const (ratToRatRep (step6GapDen p q))))
    (primrec_ratRepSub.comp (Primrec.const (false, 1, 1)) hreff)
  have hck := primrec_ratRepDiv.comp (primrec_ratRepSub.comp
    (primrec_ratRepMul.comp hsstar (Primrec.const (ratToRatRep (((p : ℚ) + (q : ℚ)) / 2))))
    (primrec_ratRepAdd.comp hcm (Primrec.const (false, 1, 1)))) (Primrec.const (false, 2, 1))
  have hsyes := primrec_ratRepDiv.comp (primrec_ratRepSub.comp
    (primrec_ratRepAdd.comp hcm (Primrec.const (false, 1, 1))) hryes)
    (Primrec.const (ratToRatRep (step6GapDen p q)))
  have ht : Primrec (fun z : (RatRep × RatRep) × ℕ => step6TVal p q d err z.1.1) := by
    have hg := primrec_ratRepDiv.comp (primrec_ratRepMul.comp
      (primrec_ratRepMul.comp (Primrec.const (false, 7, 16)) zc0) (Primrec.const (false, d, 1)))
      (Primrec.const (ratToRatRep (step6GapDen p q)))
    have htr := primrec_ratRepDiv.comp (Primrec.const (ratToRatRep (2 * err + 5))) hg
    have htrd := Primrec.snd.comp (Primrec.snd.comp htr)
    exact (Primrec.succ.comp (Primrec.nat_div.comp (Primrec.fst.comp (Primrec.snd.comp htr))
      (Primrec.ite (Primrec.eq.comp htrd (Primrec.const 0)) (Primrec.const 1) htrd))).of_eq
      (fun _ => rfl)
  have hmscale := Primrec.nat_mul.comp ht hl
  have hK : Primrec (fun z : (RatRep × RatRep) × ℕ => step6KVal p q d err z.1.1 z.1.2 z.2) :=
    primrec_ceilPow2Root.comp (Primrec.pair (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp hck)) (Primrec.snd.comp (Primrec.snd.comp hck))) hmscale)
  have hM1 : Primrec (fun z : (RatRep × RatRep) × ℕ => step6M1Val p q d err z.1.1 z.1.2 z.2) :=
    primrec_ceilPow2Root.comp (Primrec.pair (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp hcm)) (Primrec.snd.comp (Primrec.snd.comp hcm))) hmscale)
  have hmRep := Primrec.pair (Primrec.const false) (Primrec.pair hmscale (Primrec.const 1))
  have hybd := primrec_ratRepAdd.comp (primrec_ratRepMul.comp (primrec_ratRepSub.comp
    (primrec_ratRepAdd.comp (primrec_ratRepAdd.comp hck hcm) (Primrec.const (false, 1, 1)))
    (primrec_ratRepMul.comp (Primrec.const (false, d, 1)) hsyes)) hmRep)
    (Primrec.const (false, 3, 1))
  have hnbd := primrec_ratRepSub.comp (primrec_ratRepMul.comp (primrec_ratRepSub.comp
    (primrec_ratRepAdd.comp (primrec_ratRepAdd.comp hck hcm) (Primrec.const (false, 1, 1)))
    (primrec_ratRepMul.comp (Primrec.const (false, d, 1)) hsstar)) hmRep)
    (Primrec.const (false, 2, 1))
  have hcut : Primrec (fun z : (RatRep × RatRep) × ℕ => step6CutRep p q d err z.1.1 z.1.2 z.2) :=
    primrec_ratRepDiv.comp (primrec_ratRepAdd.comp hybd hnbd) (Primrec.const (false, 2, 1))
  exact ⟨hp0, hl, ht, hK, hM1, hcut⟩

lemma rat_ceil_gt (r : ℚ) (hr : 0 < r) : r < ((r.num.natAbs / r.den + 1 : ℕ) : ℚ) := by
  have hnum : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr.le)
  have hq_eq : r = (r.num.natAbs : ℚ) / (r.den : ℚ) := by rw [hnum, Rat.num_div_den]
  have hdiv_lt : r.num.natAbs < (r.num.natAbs / r.den + 1) * r.den := by
    have hdm := Nat.div_add_mod r.num.natAbs r.den; have hmod := Nat.mod_lt r.num.natAbs r.den_pos
    nlinarith
  rw [hq_eq, div_lt_iff₀ (Nat.cast_pos.mpr r.den_pos)]
  exact_mod_cast hdiv_lt

lemma rat_common_denom_3 (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) :
    ∃ (p q d : ℕ) (Δ0 : ℚ), 0 < d ∧ d < p ∧ p < q ∧ q < 2 * p ∧ 0 < Δ0 ∧
      L = (p : ℚ) * Δ0 ∧ H = (q : ℚ) * Δ0 ∧ D = (d : ℚ) * Δ0 := by
  let denCom := L.den * H.den * D.den
  have hden_pos : 0 < denCom := Nat.mul_pos (Nat.mul_pos L.den_pos H.den_pos) D.den_pos
  let Δ0 : ℚ := 1 / (denCom : ℚ)
  let p := L.num.natAbs * H.den * D.den
  let q := H.num.natAbs * L.den * D.den
  let d := D.num.natAbs * L.den * H.den
  have hL0 : 0 < L := lt_trans hD0 hDL
  have hH0 : 0 < H := lt_trans hL0 hLH
  have hLd : (L.den : ℚ) ≠ 0 := by exact_mod_cast L.den_pos.ne'
  have hHd : (H.den : ℚ) ≠ 0 := by exact_mod_cast H.den_pos.ne'
  have hDd : (D.den : ℚ) ≠ 0 := by exact_mod_cast D.den_pos.ne'
  have hL_eq : L = (p : ℚ) * Δ0 := by
    have hn : (L.num.natAbs : ℚ) = L.num := by
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hL0.le)
    dsimp [p, Δ0, denCom]; push_cast; rw [hn, ← Rat.num_div_den L]; field [hLd, hHd, hDd]
  have hH_eq : H = (q : ℚ) * Δ0 := by
    have hn : (H.num.natAbs : ℚ) = H.num := by
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hH0.le)
    dsimp [q, Δ0, denCom]; push_cast; rw [hn, ← Rat.num_div_den H]; field [hLd, hHd, hDd]
  have hD_eq : D = (d : ℚ) * Δ0 := by
    have hn : (D.num.natAbs : ℚ) = D.num := by
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hD0.le)
    dsimp [d, Δ0, denCom]; push_cast; rw [hn, ← Rat.num_div_den D]; field [hLd, hHd, hDd]
  have hΔ0 : 0 < Δ0 := by positivity
  refine ⟨p, q, d, Δ0, ?_, ?_, ?_, ?_, hΔ0, hL_eq, hH_eq, hD_eq⟩
  · exact_mod_cast (show (0 : ℚ) < (d : ℚ) by nlinarith)
  · exact_mod_cast (show (d : ℚ) < (p : ℚ) by nlinarith)
  · exact_mod_cast (show (p : ℚ) < (q : ℚ) by nlinarith)
  · exact_mod_cast (show (q : ℚ) < 2 * (p : ℚ) by nlinarith)

/-- Step 6 YES-vs-NO gap theorem conditional on `(hS : BCVIIPromise C)` and
    `(hSrc : Step2ConvexSource C hS)`: constructs explicit two-scale metric tables
    `Tplus e ∈ M_{L,H}^{metr}` and input cutpoints `cut e` achieving
    `R_J^NO - R_J^YES ≥ t(e) * ((7/16) * c₀(e) * d / (p + (q - p) * d₀)) - 5 > 2 * err`. -/
private lemma step6_global_params (p q : ℕ) (hp_pos : 0 < p) (hpq : p < q) (hq2p : q < 2 * p) :
    0 < step6Eta p q ∧ step6Eta p q < 1 / 4 ∧ 0 < step6D19 p q ∧ 11 < step6Q19 p q ∧
      0 < step6Q19 p q ∧ 0 < step6EpsGap p q ∧ 0 < step6SlopeDen p q := by
  let d0 : ℚ := 1 / 10
  let η : ℚ := step6Eta p q
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos
  have hqpQ : (0 : ℚ) < (q : ℚ) - (p : ℚ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; linarith
  have h2pqQ : (0 : ℚ) < 2 * (p : ℚ) - (q : ℚ) := by
    have : (q : ℚ) < 2 * (p : ℚ) := by exact_mod_cast hq2p; linarith
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos h2pqQ (by positivity))
  have hη_lt : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_ratioQ : 1 < (1 - η) * ((p : ℚ) + ((q : ℚ) - (p : ℚ)) * d0) /
      ((1 + (1 - η) * d0) * ((q : ℚ) - (p : ℚ))) := by
    have h1m_pos : 0 < 1 - η := by linarith
    have hd0_pos : (0 : ℚ) < d0 := by norm_num
    rw [one_lt_div (by positivity)]
    have hηp : η * (p : ℚ) ≤ (2 * (p : ℚ) - (q : ℚ)) / 4 := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / 8 : ℚ)
        ((2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)))) hpQ.le
      have heq : (2 * (p : ℚ) - (q : ℚ)) / (4 * (p : ℚ)) * (p : ℚ) =
          (2 * (p : ℚ) - (q : ℚ)) / 4 := by field [hpQ.ne']
      linarith
    nlinarith
  have hd19_pos : 0 < step6D19 p q := by dsimp [step6D19]; linarith
  have hq19_gt : 11 < step6Q19 p q := by
    have h1 : step6D19 p q < 1 / 10 := by dsimp [step6D19]; nlinarith [hη_pos]
    have h2 : (10 : ℚ) < 1 / step6D19 p q := by rw [lt_div_iff₀ hd19_pos]; nlinarith
    dsimp [step6Q19]; linarith
  have hq19_pos : 0 < step6Q19 p q := by linarith
  have heps_pos : 0 < step6EpsGap p q := by
    dsimp [step6EpsGap, step6Target, step6GapDen, step6D19]
    have hden1 : 0 < (p : ℚ) + ((q : ℚ) - (p : ℚ)) * (1 / 10) := by positivity
    have hden2 : 0 < 1 + (1 - step6Eta p q) * (1 / 10) := by
      have : 0 < 1 - step6Eta p q := by linarith
      positivity
    rw [sub_pos, div_lt_div_iff₀ hden1 hden2]
    have h1 := (one_lt_div (by positivity : 0 < (1 + (1 - η) * d0) * ((q : ℚ) - (p : ℚ)))).mp
      hη_ratioQ
    dsimp [η, d0] at h1; linarith
  have hslopeden_pos : 0 < step6SlopeDen p q := by
    dsimp [step6SlopeDen, step6GapDen]; positivity
  exact ⟨hη_pos, hη_lt, hd19_pos, hq19_gt, hq19_pos, heps_pos, hslopeden_pos⟩

private lemma step6_per_e_rat_setup (p q : ℕ) (c0 ovh : ℚ) (e : ℕ)
    (hovh_nn : 0 ≤ ovh) (hq19_gt : 11 < step6Q19 p q) (hq19_pos : 0 < step6Q19 p q) :
    let c0r := ratToRatRep c0
    let ovhr := ratToRatRep ovh
    let B1 : ℚ := step6Target p q * (1 + ovh) / step6EpsGap p q + 1
    let B2 : ℚ := (1 + (7 / 16 : ℚ) * c0) / step6SlopeDen p q + 1
    let P0 : ℚ := ratRepToRat (step6P0Rep p q c0r ovhr e)
    let L_nat : ℕ := step6LNat p q c0r ovhr e
    let r_effQ : ℚ := (1 + (7 / 16 : ℚ) * c0) / (L_nat : ℚ)
    let r_yesQ : ℚ := 1 / (L_nat : ℚ)
    let s_bitQ : ℚ := (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + c0 / 2)
    let S_starQ : ℚ := s_bitQ / ((q : ℚ) - (p : ℚ))
    let c_MQ : ℚ := S_starQ * step6GapDen p q - (1 - r_effQ)
    let c_KQ : ℚ := (S_starQ * (((p : ℚ) + (q : ℚ)) / 2) - (c_MQ + 1)) / 2
    let S_yesQ : ℚ := (c_MQ + 1 - r_yesQ) / step6GapDen p q
    2 ≤ P0 ∧ B1 ≤ P0 ∧ B2 ≤ P0 ∧ 0 < L_nat ∧
      (L_nat : ℚ) = step6Q19 p q * (P0 + ovh) ∧
      (P0 : ℝ) + (ovh : ℝ) ≤ (L_nat : ℝ) ∧
      ratRepToRat (step6REffRep p q c0r ovhr e) = r_effQ ∧
      ratRepToRat (step6RYesRep p q c0r ovhr e) = r_yesQ ∧
      ratRepToRat (step6SBitRep p q c0r ovhr e) = s_bitQ ∧
      ratRepToRat (step6SStarRep p q c0r ovhr e) = S_starQ ∧
      ratRepToRat (step6CMRep p q c0r ovhr e) = c_MQ ∧
      ratRepToRat (step6CKRep p q c0r ovhr e) = c_KQ ∧
      ratRepToRat (step6SYesRep p q c0r ovhr e) = S_yesQ := by
  intro c0r ovhr B1 B2 P0 L_nat r_effQ r_yesQ s_bitQ S_starQ c_MQ c_KQ S_yesQ
  let P0_min : ℚ := max 2 (max B1 B2)
  have hB1_eq : ratRepToRat (step6B1Rep p q ovhr) = B1 := by
    dsimp [step6B1Rep, B1, ovhr]
    rw [ratRepToRat_add, ratRepToRat_div, ratRepToRat_mul, ratRepToRat_add,
      ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
    simp [ratRepToRat]
  have hB2_eq : ratRepToRat (step6B2Rep p q c0r) = B2 := by
    dsimp [step6B2Rep, B2, c0r]
    rw [ratRepToRat_add, ratRepToRat_div, ratRepToRat_add, ratRepToRat_mul,
      ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
    simp [ratRepToRat]
  have hP0min_eq : ratRepToRat (step6P0MinRep p q c0r ovhr) = P0_min := by
    dsimp [step6P0MinRep, P0_min]
    have h12 : ratRepToRat (if ratRepLe (step6B1Rep p q ovhr) (step6B2Rep p q c0r) = true
        then step6B2Rep p q c0r else step6B1Rep p q ovhr) = max B1 B2 := by
      split_ifs with h
      · rw [ratRepLe_iff, hB1_eq, hB2_eq] at h; rw [hB2_eq, max_eq_right h]
      · have hlt : B2 < B1 := lt_of_not_ge (fun hle =>
          h (by rw [ratRepLe_iff, hB1_eq, hB2_eq]; exact hle))
        rw [hB1_eq, max_eq_left hlt.le]
    split_ifs with h2
    · rw [ratRepLe_iff, h12] at h2
      rw [h12, max_eq_right (by simpa [ratRepToRat] using h2 : (2 : ℚ) ≤ max B1 B2)]
    · have hlt : max B1 B2 < 2 := lt_of_not_ge (fun hle =>
        h2 (by rw [ratRepLe_iff, h12]; simpa [ratRepToRat] using hle))
      rw [max_eq_left hlt.le]; simp [ratRepToRat]
  let req : ℚ := P0_min + ovh + (e : ℚ)
  have hreq_pos : 0 < req := by
    dsimp [req, P0_min]; linarith [le_max_left (2 : ℚ) (max B1 B2), hovh_nn]
  let reqRep := ratRepAdd (ratRepAdd (step6P0MinRep p q c0r ovhr) ovhr) (false, e, 1)
  have hreqRep_id : reqRep = ratToRatRep req := by
    have hreq_eq : ratRepToRat reqRep = req := by
      dsimp [reqRep, req, ovhr]; rw [ratRepToRat_add, ratRepToRat_add, hP0min_eq,
        ratRepToRat_ratToRatRep]; simp [ratRepToRat]
    rw [← hreq_eq]
    exact (ratToRatRep_ratRepToRat_of_canonical reqRep (ratRepCanonical_add _ _)).symm
  have hkmul_eq : step6KMul p q c0r ovhr e = req.num.natAbs / req.den + 1 := by
    change reqRep.2.1 / (if reqRep.2.2 = 0 then 1 else reqRep.2.2) + 1 = _
    rw [hreqRep_id]; simp [ratToRatRep]
  let kMul := step6KMul p q c0r ovhr e
  have hkMul_gt : req < (kMul : ℚ) := by rw [hkmul_eq]; exact rat_ceil_gt req hreq_pos
  have hkMul_pos : 0 < kMul := by dsimp [kMul]; rw [hkmul_eq]; exact Nat.succ_pos _
  have hP0_eq : P0 = (kMul : ℚ) * ((step6Q19 p q).den : ℚ) - ovh := by
    dsimp [P0, step6P0Rep, kMul, ovhr]
    rw [ratRepToRat_sub, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  have hP0_ge : P0_min ≤ P0 := by
    have hk1 : (kMul : ℚ) ≤ (kMul : ℚ) * ((step6Q19 p q).den : ℚ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (step6Q19 p q).den_pos)
    linarith [hkMul_gt]
  have hP0_ge2 : 2 ≤ P0 := le_trans (le_max_left _ _) hP0_ge
  have hP0_geB1 : B1 ≤ P0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP0_ge
  have hP0_geB2 : B2 ≤ P0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hP0_ge
  have hLnat_pos : 0 < L_nat := by
    dsimp [L_nat, step6LNat]
    exact Nat.mul_pos hkMul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq19_pos).ne')
  have hLnat_eq : (L_nat : ℚ) = step6Q19 p q * (P0 + ovh) := by
    dsimp [L_nat, step6LNat]
    have hn : ((step6Q19 p q).num.natAbs : ℚ) = (step6Q19 p q).num := by
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq19_pos.le)
    have hq_eq : step6Q19 p q = ((step6Q19 p q).num.natAbs : ℚ) / ((step6Q19 p q).den : ℚ) := by
      rw [hn, Rat.num_div_den]
    have hden_ne : ((step6Q19 p q).den : ℚ) ≠ 0 := by exact_mod_cast (step6Q19 p q).den_pos.ne'
    rw [hP0_eq, Nat.cast_mul, hq_eq]; field [hden_ne]
  have hLnat_ge_P0 : (P0 : ℝ) + (ovh : ℝ) ≤ (L_nat : ℝ) := by
    have h1 : P0 + ovh ≤ (L_nat : ℚ) := by
      rw [hLnat_eq]; nlinarith [hq19_gt, show 0 ≤ P0 + ovh by linarith [hovh_nn]]
    exact_mod_cast h1
  have hr_eff_eq : ratRepToRat (step6REffRep p q c0r ovhr e) = r_effQ := by
    dsimp [step6REffRep, r_effQ, c0r, ovhr]; rw [ratRepToRat_div, ratRepToRat_add,
      ratRepToRat_mul, ratRepToRat_ratToRatRep]; simp [ratRepToRat, L_nat]
  have hr_yes_eq : ratRepToRat (step6RYesRep p q c0r ovhr e) = r_yesQ := by
    dsimp [step6RYesRep, r_yesQ, c0r, ovhr]; rw [ratRepToRat_div]
    simp [ratRepToRat, L_nat]
  have hs_bit_eq : ratRepToRat (step6SBitRep p q c0r ovhr e) = s_bitQ := by
    dsimp [step6SBitRep, s_bitQ, c0r, ovhr]; rw [ratRepToRat_mul, ratRepToRat_div,
      ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_add, ratRepToRat_div,
      ratRepToRat_ratToRatRep]
    simp [ratRepToRat, P0, L_nat]
  have hS_star_eq : ratRepToRat (step6SStarRep p q c0r ovhr e) = S_starQ := by
    dsimp [step6SStarRep, S_starQ]; rw [ratRepToRat_div, hs_bit_eq, ratRepToRat_ratToRatRep]
  have hcM_eq : ratRepToRat (step6CMRep p q c0r ovhr e) = c_MQ := by
    dsimp [step6CMRep, c_MQ]; rw [ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_sub, hS_star_eq,
      hr_eff_eq, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  have hcK_eq : ratRepToRat (step6CKRep p q c0r ovhr e) = c_KQ := by
    dsimp [step6CKRep, c_KQ]; rw [ratRepToRat_div, ratRepToRat_sub, ratRepToRat_mul,
      ratRepToRat_add, hS_star_eq, hcM_eq, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  have hS_yes_eq : ratRepToRat (step6SYesRep p q c0r ovhr e) = S_yesQ := by
    dsimp [step6SYesRep, S_yesQ]; rw [ratRepToRat_div, ratRepToRat_sub, ratRepToRat_add,
      hcM_eq, hr_yes_eq, ratRepToRat_ratToRatRep]; simp [ratRepToRat]
  exact ⟨hP0_ge2, hP0_geB1, hP0_geB2, hLnat_pos, hLnat_eq, hLnat_ge_P0,
    hr_eff_eq, hr_yes_eq, hs_bit_eq, hS_star_eq, hcM_eq, hcK_eq, hS_yes_eq⟩

private lemma step6_per_e_slope_conds (p q : ℕ) (c0 ovh P0 : ℚ) (L_nat : ℕ)
    (hp_pos : 0 < p) (hpq : p < q) (hq2p : q < 2 * p)
    (hc0_pos : 0 < c0) (hovh_nn : 0 ≤ ovh)
    (hη_lt : step6Eta p q < 1 / 4) (hq19_pos : 0 < step6Q19 p q)
    (heps_pos : 0 < step6EpsGap p q) (hslopeden_pos : 0 < step6SlopeDen p q)
    (hP0_ge2 : 2 ≤ P0)
    (hP0_geB1 : step6Target p q * (1 + ovh) / step6EpsGap p q + 1 ≤ P0)
    (hP0_geB2 : (1 + (7 / 16 : ℚ) * c0) / step6SlopeDen p q + 1 ≤ P0)
    (hLnat_pos : 0 < L_nat) (hLnat_eq : (L_nat : ℚ) = step6Q19 p q * (P0 + ovh)) :
    let r_effQ : ℚ := (1 + (7 / 16 : ℚ) * c0) / (L_nat : ℚ)
    let s_bitQ : ℚ := (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + c0 / 2)
    let S_starQ : ℚ := s_bitQ / ((q : ℚ) - (p : ℚ))
    let c_MQ : ℚ := S_starQ * step6GapDen p q - (1 - r_effQ)
    let c_KQ : ℚ := (S_starQ * (((p : ℚ) + (q : ℚ)) / 2) - (c_MQ + 1)) / 2
    0 < c_MQ ∧ 0 < c_KQ ∧
      (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (((p : ℝ) + (q : ℝ)) / 2) ∧
      (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (q : ℝ) := by
  intro r_effQ s_bitQ S_starQ c_MQ c_KQ
  let r_yesQ : ℚ := 1 / (L_nat : ℚ)
  let d0 : ℚ := 1 / 10
  have hs3 := step3_parameter_consistency p q hp_pos hpq hq2p
  have hqpQ : (0 : ℚ) < (q : ℚ) - (p : ℚ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; linarith
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  have hP0_gt1R : (1 : ℝ) < (P0 : ℝ) := by exact_mod_cast (by linarith [hP0_ge2] : 1 < P0)
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by exact_mod_cast hqpQ
  have hd0R : (0 : ℝ) < (d0 : ℝ) := by norm_num
  have hry0R : 0 ≤ (r_yesQ : ℝ) := by dsimp [r_yesQ]; positivity
  have hry_ltR : (r_yesQ : ℝ) < (r_effQ : ℝ) := by
    dsimp [r_yesQ, r_effQ]; push_cast; rw [div_lt_div_iff_of_pos_right hLnat_posR]
    have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
  have hs_posR : 0 < (s_bitQ : ℝ) := by
    dsimp [s_bitQ]; push_cast
    have h2 : 0 < 1 + (c0 : ℝ) / 2 := by
      have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
    have h1 : 0 < (P0 : ℝ) - 1 := sub_pos.mpr hP0_gt1R
    positivity
  have hcM1_cond : 1 < (S_starQ : ℝ) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
    have hden_posR : 0 < (p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ) := by positivity
    have hmul_c0 : (1 : ℝ) ≤ 1 + (c0 : ℝ) / 2 := by
      have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
    have htarget_eq : (step6Target p q : ℝ) = 1 / ((d0 : ℝ) * (step6Q19 p q : ℝ)) := by
      dsimp [step6Target, step6Q19, step6D19, d0]; push_cast
      have h1m : 0 < 1 - (step6Eta p q : ℝ) := by
        have : (step6Eta p q : ℝ) < 1 / 4 := by exact_mod_cast hη_lt; linarith
      field [h1m.ne']
    have hepsR : (0 : ℝ) < (step6EpsGap p q : ℝ) := Rat.cast_pos.mpr heps_pos
    have hB1R : (step6Target p q : ℝ) * (1 + (ovh : ℝ)) / (step6EpsGap p q : ℝ) + 1 ≤
        (P0 : ℝ) := by exact_mod_cast hP0_geB1
    have hclean : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) *
        ((P0 : ℝ) + (ovh : ℝ)) < (step6Target p q : ℝ) * ((P0 : ℝ) - 1) := by
      have heps_P0 : (step6Target p q : ℝ) < (step6EpsGap p q : ℝ) * (P0 : ℝ) := by
        have h1 := (div_le_iff₀ hepsR).mp (by linarith [hB1R])
        have : (0 : ℝ) ≤ (ovh : ℝ) := Rat.cast_nonneg.mpr hovh_nn
        nlinarith
      have heq_eps : (step6EpsGap p q : ℝ) = (step6Target p q : ℝ) -
          ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
        dsimp [step6EpsGap, step6GapDen, d0]; push_cast; rfl
      have : (0 : ℝ) ≤ (ovh : ℝ) := Rat.cast_nonneg.mpr hovh_nn
      nlinarith
    have hq19_posR : (0 : ℝ) < (step6Q19 p q : ℝ) := Rat.cast_pos.mpr hq19_pos
    have hLnat_posR' : (L_nat : ℝ) = (step6Q19 p q : ℝ) *
        ((P0 : ℝ) + (ovh : ℝ)) := by exact_mod_cast hLnat_eq
    rw [htarget_eq] at hclean
    have hmain : (L_nat : ℝ) * (((q : ℝ) - (p : ℝ)) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) < ((P0 : ℝ) - 1) / (d0 : ℝ) := by
      calc (L_nat : ℝ) * (((q : ℝ) - (p : ℝ)) /
              ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))
            = ((d0 : ℝ) * (step6Q19 p q : ℝ)) * (((q : ℝ) - (p : ℝ)) /
                ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) *
                ((P0 : ℝ) + (ovh : ℝ)) / (d0 : ℝ)) := by
              rw [hLnat_posR']; field [hd0R.ne', hq19_posR.ne', hden_posR.ne']
        _ < ((d0 : ℝ) * (step6Q19 p q : ℝ)) *
              ((1 / ((d0 : ℝ) * (step6Q19 p q : ℝ)) * ((P0 : ℝ) - 1)) / (d0 : ℝ)) :=
            mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hclean hd0R) (mul_pos hd0R hq19_posR)
        _ = ((P0 : ℝ) - 1) / (d0 : ℝ) := by field [hd0R.ne', hq19_posR.ne']
    have hs_gt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
        (s_bitQ : ℝ) := by
      have hsbit_gt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
          (P0 - 1 : ℝ) / ((d0 : ℝ) * (L_nat : ℝ)) := by
        rw [lt_div_iff₀ (mul_pos hd0R hLnat_posR)]
        calc ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) *
                ((d0 : ℝ) * (L_nat : ℝ))
              = (d0 : ℝ) * ((L_nat : ℝ) * (((q : ℝ) - (p : ℝ)) /
                  ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)))) := by ring
          _ < (d0 : ℝ) * (((P0 : ℝ) - 1) / (d0 : ℝ)) := mul_lt_mul_of_pos_left hmain hd0R
          _ = (P0 : ℝ) - 1 := by field [hd0R.ne']
      dsimp [s_bitQ]; push_cast
      have h1 := le_mul_of_one_le_right (by positivity :
        0 ≤ (P0 - 1 : ℝ) / ((d0 : ℝ) * (L_nat : ℝ))) hmul_c0
      linarith
    dsimp [S_starQ]; push_cast
    calc (1 : ℝ) = (((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) / ((q : ℝ) - (p : ℝ))) *
            (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by
          field [hden_posR.ne', hqpR.ne']
      _ < (((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) / ((q : ℝ) - (p : ℝ))) * (s_bitQ : ℝ) :=
          mul_lt_mul_of_pos_left hs_gt (div_pos hden_posR hqpR)
      _ = (s_bitQ : ℝ) / ((q : ℝ) - (p : ℝ)) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) := by
          ring
  have hmid1_cond : (r_effQ : ℝ) < (1 / 2 - (d0 : ℝ)) * (s_bitQ : ℝ) := by
    have hB2R : (1 + (7 / 16 : ℝ) * (c0 : ℝ)) / (step6SlopeDen p q : ℝ) + 1 ≤
        (P0 : ℝ) := by exact_mod_cast hP0_geB2
    have hsdR : (0 : ℝ) < (step6SlopeDen p q : ℝ) := Rat.cast_pos.mpr hslopeden_pos
    have h1 : 1 + (7 / 16 : ℝ) * (c0 : ℝ) <
        (step6SlopeDen p q : ℝ) * ((P0 : ℝ) - 1) :=
      lt_of_le_of_lt ((div_le_iff₀ hsdR).mp (by linarith)) (by nlinarith)
    have hratio_lt : ((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ)) <
        1 / (d0 : ℝ) := by
      have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      rw [div_lt_div_iff₀ (by positivity) hd0R]; linarith
    have h12d0 : 0 < 1 / 2 - (d0 : ℝ) := by dsimp [d0]; norm_num
    have h2 : (step6SlopeDen p q : ℝ) * ((P0 : ℝ) - 1) <
        (1 / 2 - (d0 : ℝ)) * (((P0 : ℝ) - 1) / (d0 : ℝ)) := by
      have hsd_eq : (step6SlopeDen p q : ℝ) = (1 / 2 - (d0 : ℝ)) *
          (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by
        dsimp [step6SlopeDen, step6GapDen, d0]; push_cast; rfl
      rw [hsd_eq]
      calc _ = (1 / 2 - (d0 : ℝ)) * ((P0 : ℝ) - 1) *
                (((q : ℝ) - (p : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (d0 : ℝ))) := by ring
        _ < (1 / 2 - (d0 : ℝ)) * ((P0 : ℝ) - 1) * (1 / (d0 : ℝ)) :=
            mul_lt_mul_of_pos_left hratio_lt (mul_pos h12d0 (sub_pos.mpr hP0_gt1R))
        _ = _ := by ring
    have hmc : 1 ≤ 1 + (c0 : ℝ) / 2 := by
      have : (0 : ℝ) < (c0 : ℝ) := Rat.cast_pos.mpr hc0_pos; linarith
    have h3 : 1 + (7 / 16 : ℝ) * (c0 : ℝ) <
        (1 / 2 - (d0 : ℝ)) * (((P0 : ℝ) - 1) / (d0 : ℝ) * (1 + (c0 : ℝ) / 2)) := by
      have hle := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity :
        0 ≤ ((P0 : ℝ) - 1) / (d0 : ℝ)) hmc) h12d0.le
      linarith
    dsimp [r_effQ, s_bitQ]; push_cast
    calc (1 + (7 / 16 : ℝ) * (c0 : ℝ)) / (L_nat : ℝ)
          < (1 / 2 - (d0 : ℝ)) * (((P0 : ℝ) - 1) / (d0 : ℝ) *
              (1 + (c0 : ℝ) / 2)) / (L_nat : ℝ) :=
            div_lt_div_of_pos_right h3 hLnat_posR
      _ = (1 / 2 - (d0 : ℝ)) * ((P0 - 1 : ℝ) / ((d0 : ℝ) * (L_nat : ℝ)) *
            (1 + (c0 : ℝ) / 2)) := by ring
  obtain ⟨hcMQ_posR, _, hcKQ_posR, hmid_gtR, hq_gtR, _, _⟩ :=
    hs3.2.1 (r_effQ : ℝ) (r_yesQ : ℝ) (s_bitQ : ℝ) hry0R hry_ltR hs_posR hcM1_cond hmid1_cond
  exact ⟨by exact_mod_cast hcMQ_posR, by exact_mod_cast hcKQ_posR, hmid_gtR, hq_gtR⟩

private lemma step6_per_e_yes_case (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (p q d : ℕ) (Δ0 : ℚ) (hp_pos : 0 < p) (hpq : p < q) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0) (hD_eq : D = (d : ℚ) * Δ0)
    (e : ℕ) (P0 : ℚ) (L_nat t K M1 : ℕ) (c_KQ c_MQ S_yesQ : ℚ)
    (hP0_ge2 : 2 ≤ P0) (hLnat_pos : 0 < L_nat) (ht_pos : 0 < t) (hK : 0 < K) (hM1 : 0 < M1)
    (hSyes_def : (S_yesQ : ℝ) = ((c_MQ : ℝ) + 1 - 1 / (L_nat : ℝ)) /
      ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ)))
    (hK_le : (K : ℝ) ≤ 2 ^ ((c_KQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) * 2)
    (hM1_le : (M1 : ℝ) ≤ 2 ^ ((c_MQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) * 2) :
    let Tpe := buildTwoScaleMetric
      (hSrc.srcTable P0 L_nat t e) (hSrc.srcTable_bin P0 L_nat t e)
      L H (lt_trans hD0 hDL) hLH hH2L.le hH1 K M1 hK hM1
    C.Halts e →
    R_J Tpe.toLossTable D hD0.le ≤
      (((c_KQ + c_MQ + 1) - (d : ℚ) * S_yesQ) * ((t * L_nat : ℕ) : ℚ) + 3 : ℝ) := by
  intro _Tpe hHalts
  let m_scale := t * L_nat
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  have hmscale_posR : (0 : ℝ) < (m_scale : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos ht_pos hLnat_pos)
  have hmscale_eqR : (m_scale : ℝ) = (t : ℝ) * (L_nat : ℝ) := by
    dsimp [m_scale]; push_cast; rfl
  let ρ := hSrc.srcTable P0 L_nat t e
  have hlog_m : log2 (ρ.X : ℝ) = (m_scale : ℝ) := by
    dsimp [ρ]; rw [hSrc.srcTable_X_eq P0 L_nat t e hP0_ge2]
    rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num) (t * L_nat),
      log2_two, mul_one]; rfl
  have hR_yes : R_J ρ (1 / 10 : ℚ) (by norm_num) ≤ (1 / (L_nat : ℝ)) * (m_scale : ℝ) := by
    have hry_mul : (1 / (L_nat : ℝ)) * (m_scale : ℝ) = (t : ℝ) := by
      rw [hmscale_eqR]; field [hLnat_posR.ne']
    rw [hry_mul]
    exact hSrc.yes_rate P0 L_nat t e hP0_ge2 hLnat_pos ht_pos hHalts
  have hs4 := step4_yes_achievability_21_7 ρ (hSrc.srcTable_bin P0 L_nat t e)
    p q hp_pos hpq Δ0 D L H hΔ0 hL_eq hH_eq hD0 hDL hH2L.le hH1 d (1 / 10 : ℚ) hD_eq
    (by norm_num) (by norm_num) K M1 hK hM1 (m_scale : ℝ) (c_KQ : ℝ) (c_MQ : ℝ)
    (1 / (L_nat : ℝ)) hmscale_posR
    (le_trans (hSrc.srcTable_A_le P0 L_nat t e) (Nat.le_mul_of_pos_right ρ.X hM1))
    hlog_m.le hK_le hM1_le hR_yes
  dsimp at hs4
  have hmul := (div_le_iff₀ hmscale_posR).mp hs4
  have hrhs_eq : (((c_KQ : ℝ) + (c_MQ : ℝ) + 1) - (d : ℝ) * (((c_MQ : ℝ) + 1 -
      1 / (L_nat : ℝ)) / ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) +
      3 / (m_scale : ℝ)) * (m_scale : ℝ) =
      (((c_KQ + c_MQ + 1) - (d : ℚ) * S_yesQ) * (m_scale : ℚ) + 3 : ℝ) := by
    rw [← hSyes_def]; push_cast; field [hmscale_posR.ne']
  rw [hrhs_eq] at hmul; exact hmul

private lemma step6_per_e_no_case (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (p q d : ℕ) (Δ0 : ℚ) (hp_pos : 0 < p) (hpq : p < q) (hΔ0 : 0 < Δ0)
    (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0) (hD_eq : D = (d : ℚ) * Δ0)
    (hq19_gt : 11 < step6Q19 p q)
    (e : ℕ) (P0 : ℚ) (L_nat t K M1 : ℕ) (r_effQ s_bitQ S_starQ c_MQ c_KQ : ℚ)
    (hP0_ge2 : 2 ≤ P0) (hLnat_pos : 0 < L_nat) (ht_pos : 0 < t) (hK : 0 < K) (hM1 : 0 < M1)
    (hLnat_eq : (L_nat : ℚ) = step6Q19 p q * (P0 + hSrc.ovh e))
    (hLnat_ge_P0 : (P0 : ℝ) + (hSrc.ovh e : ℝ) ≤ (L_nat : ℝ))
    (hr_eff_def : r_effQ = (1 + (7 / 16 : ℚ) * hSrc.c0 e) / (L_nat : ℚ))
    (hs_bit_def : s_bitQ = (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + hSrc.c0 e / 2))
    (hS_star_def : S_starQ = s_bitQ / ((q : ℚ) - (p : ℚ)))
    (hcM_def : c_MQ = S_starQ * step6GapDen p q - (1 - r_effQ))
    (hcMQ_pos : 0 < c_MQ) (hcKQ_pos : 0 < c_KQ)
    (hmid_gtR : (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (((p : ℝ) + (q : ℝ)) / 2))
    (hq_gtR : (c_KQ : ℝ) + (c_MQ : ℝ) + 1 < (S_starQ : ℝ) * (q : ℝ))
    (hK_ge : 2 ^ ((c_KQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) ≤ (K : ℝ))
    (hM1_ge : 2 ^ ((c_MQ : ℝ) * ((t * L_nat : ℕ) : ℝ)) ≤ (M1 : ℝ)) :
    let Tpe := buildTwoScaleMetric
      (hSrc.srcTable P0 L_nat t e) (hSrc.srcTable_bin P0 L_nat t e)
      L H (lt_trans hD0 hDL) hLH hH2L.le hH1 K M1 hK hM1
    ¬ C.Halts e →
    (((c_KQ + c_MQ + 1) - (d : ℚ) * S_starQ) * ((t * L_nat : ℕ) : ℚ) - 2 : ℝ) ≤
      R_J Tpe.toLossTable D hD0.le := by
  intro _Tpe hNoHalts
  let m_scale := t * L_nat
  have hc0_b := hSrc.hc0_bounds e
  have hovh_nn := hSrc.hovh_nn e
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  have hmscale_posR : (0 : ℝ) < (m_scale : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos ht_pos hLnat_pos)
  have hmscale_eqR : (m_scale : ℝ) = (t : ℝ) * (L_nat : ℝ) := by
    dsimp [m_scale]; push_cast; rfl
  have hP0_gt1R : (1 : ℝ) < (P0 : ℝ) := by exact_mod_cast (by linarith : 1 < P0)
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; exact_mod_cast sub_pos.mpr this
  have hd0R : (0 : ℝ) < ((1 / 10 : ℚ) : ℝ) := by norm_num
  have hs_posR : 0 < (s_bitQ : ℝ) := by
    rw [hs_bit_def]; push_cast
    have h2 : 0 < 1 + (hSrc.c0 e : ℝ) / 2 := by
      have : (0 : ℝ) < (hSrc.c0 e : ℝ) := Rat.cast_pos.mpr hc0_b.1; linarith
    have h1 : 0 < (P0 : ℝ) - 1 := sub_pos.mpr hP0_gt1R
    positivity
  let ρ := hSrc.srcTable P0 L_nat t e
  have hlog_m : log2 (ρ.X : ℝ) = (m_scale : ℝ) := by
    dsimp [ρ]; rw [hSrc.srcTable_X_eq P0 L_nat t e hP0_ge2]
    rw [Nat.cast_pow, Nat.cast_ofNat, log2_pow_eq (by norm_num) (t * L_nat),
      log2_two, mul_one]; rfl
  obtain ⟨f, hf_nn, hf_conv, hf_d0, hf_x1, hf_quad, hρ_ent⟩ :=
    hSrc.no_convex_entropy P0 L_nat t e hP0_ge2 hLnat_pos ht_pos hLnat_ge_P0 hNoHalts
  have hs2 := (step2_exact_quadratic_identity_21_5 (P0 : ℝ) (1 / 10 : ℝ)
    (hSrc.c0 e : ℝ) 0 (by norm_num)).2.2.2 hP0_gt1R (by norm_num)
    (Rat.cast_nonneg.mpr hc0_b.1.le) (by linarith) (1 / (L_nat : ℝ)) f
    (by positivity) hf_nn hf_conv (by rw [one_div, mul_comm, ← div_eq_mul_inv]; exact hf_d0)
    hf_x1 (fun y hy1 hy2 => by
      have h := hf_quad y hy1 hy2; rw [one_div, mul_comm, ← div_eq_mul_inv]; exact h)
  let r1_tilde : ℝ → ℝ := fun tg => min 1 (f tg)
  have htop_lt1 : (r_effQ : ℝ) + (s_bitQ : ℝ) * ((1 / 10 : ℚ) : ℝ) < 1 := by
    have hc0_le1R : (hSrc.c0 e : ℝ) ≤ 1 := Rat.cast_le.mpr hc0_b.2
    have hq19_ge11 : (11 : ℝ) ≤ (step6Q19 p q : ℝ) := by exact_mod_cast hq19_gt.le
    have hovh_nnR : (0 : ℝ) ≤ (hSrc.ovh e : ℝ) := Rat.cast_nonneg.mpr hovh_nn
    have hL11 : 11 * (P0 : ℝ) ≤ (L_nat : ℝ) := by
      have h1 : (L_nat : ℝ) = (step6Q19 p q : ℝ) *
          ((P0 : ℝ) + (hSrc.ovh e : ℝ)) := by exact_mod_cast hLnat_eq
      nlinarith
    have hnum_le : 1 + (7 / 16 : ℝ) * (hSrc.c0 e : ℝ) +
        ((P0 : ℝ) - 1) * (1 + (hSrc.c0 e : ℝ) / 2) < (L_nat : ℝ) := by nlinarith
    have heq : (r_effQ : ℝ) + (s_bitQ : ℝ) * ((1 / 10 : ℚ) : ℝ) =
        (1 + (7 / 16 : ℝ) * (hSrc.c0 e : ℝ) +
          ((P0 : ℝ) - 1) * (1 + (hSrc.c0 e : ℝ) / 2)) / (L_nat : ℝ) := by
      rw [hr_eff_def, hs_bit_def]; push_cast; field [hd0R.ne', hLnat_posR.ne']
    rw [heq, div_lt_one hLnat_posR]; exact hnum_le
  have hr1_line : ∀ tg, 0 ≤ tg → tg ≤ 1 →
      (r_effQ : ℝ) + (s_bitQ : ℝ) * (((1 / 10 : ℚ) : ℝ) - tg) ≤ r1_tilde tg := by
    intro tg h0 h1
    have hlin_eq : (r_effQ : ℝ) + (s_bitQ : ℝ) * (((1 / 10 : ℚ) : ℝ) - tg) =
        (1 / (L_nat : ℝ)) * step2Linear (P0 : ℝ) (1 / 10 : ℝ) (hSrc.c0 e : ℝ) tg := by
      rw [hr_eff_def, hs_bit_def]; dsimp [step2Linear]; push_cast; field [hLnat_posR.ne']
    exact le_min (by have := hs_posR.le; nlinarith)
      (by rw [hlin_eq]; exact le_trans (le_max_right _ _) (hs2 tg h0 h1))
  have hs5 := step5_phi_positivity_and_ceiling_slack ρ (hSrc.srcTable_bin P0 L_nat t e)
    p q hp_pos hpq Δ0 D L H hΔ0 hL_eq hH_eq hD0 hDL hH2L.le hH1 d (1 / 10 : ℚ) hD_eq
    (by norm_num) (by norm_num) K M1 hK hM1 (m_scale : ℝ) (c_KQ : ℝ) (c_MQ : ℝ) (S_starQ : ℝ)
    (r_effQ : ℝ) (s_bitQ : ℝ) hmscale_posR (Rat.cast_nonneg.mpr hcKQ_pos.le)
    (Rat.cast_nonneg.mpr hcMQ_pos.le)
    (by rw [hS_star_def]; push_cast; field [hqpR.ne'])
    (by rw [hcM_def]; dsimp [step6GapDen]; push_cast; ring)
    hmid_gtR.le hq_gtR.le hlog_m.ge hK_ge hM1_ge r1_tilde
    (fun tg h0 h1 => ⟨le_min (by norm_num) (hf_nn tg h0 h1), min_le_left _ _⟩)
    hr1_line (fun ν hν => by have := hρ_ent ν hν; rwa [← hmscale_eqR] at this)
  dsimp at hs5
  have hmul := (le_div_iff₀ hmscale_posR).mp hs5
  have hlhs_eq : (((c_KQ : ℝ) + (c_MQ : ℝ) + 1) - (d : ℝ) * (S_starQ : ℝ) -
      2 / (m_scale : ℝ)) * (m_scale : ℝ) =
      (((c_KQ + c_MQ + 1) - (d : ℚ) * S_starQ) * (m_scale : ℚ) - 2 : ℝ) := by
    push_cast; field [hmscale_posR.ne']
  rw [hlhs_eq] at hmul; exact hmul

private lemma step6_per_e_spec (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (herr : 0 < err) (p q d : ℕ) (Δ0 : ℚ) (hp_pos : 0 < p) (hpq : p < q) (hq2p : q < 2 * p)
    (hΔ0 : 0 < Δ0) (hL_eq : L = (p : ℚ) * Δ0) (hH_eq : H = (q : ℚ) * Δ0)
    (hD_eq : D = (d : ℚ) * Δ0) (hη_lt : step6Eta p q < 1 / 4) (hq19_gt : 11 < step6Q19 p q)
    (hq19_pos : 0 < step6Q19 p q) (heps_pos : 0 < step6EpsGap p q)
    (hslopeden_pos : 0 < step6SlopeDen p q) (e : ℕ) :
    let c0r := ratToRatRep (hSrc.c0 e)
    let ovhr := ratToRatRep (hSrc.ovh e)
    let P0 := ratRepToRat (step6P0Rep p q c0r ovhr e)
    let L_nat := step6LNat p q c0r ovhr e
    let t := step6TVal p q d err c0r
    let K := step6KVal p q d err c0r ovhr e
    let M1 := step6M1Val p q d err c0r ovhr e
    let cut := ratRepToRat (step6CutRep p q d err c0r ovhr e)
    0 < L_nat ∧ 0 < t ∧ 0 < K ∧ 0 < M1 ∧
    ∃ (y_bd n_bd : ℚ),
      cut = (y_bd + n_bd) / 2 ∧
      (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 ≤
        (n_bd : ℝ) - (y_bd : ℝ) ∧
      2 * (err : ℝ) < (n_bd : ℝ) - (y_bd : ℝ) ∧
      ∀ (hK : 0 < K) (hM1 : 0 < M1),
        let Tpe := buildTwoScaleMetric
          (hSrc.srcTable P0 L_nat t e) (hSrc.srcTable_bin P0 L_nat t e)
          L H (lt_trans hD0 hDL) hLH hH2L.le hH1 K M1 hK hM1
        InMetricClassLH L H Tpe ∧
        (C.Halts e → R_J Tpe.toLossTable D hD0.le ≤ (y_bd : ℝ)) ∧
        (¬ C.Halts e → (n_bd : ℝ) ≤ R_J Tpe.toLossTable D hD0.le) := by
  intro c0r ovhr P0 L_nat t K M1 cut
  have hc0_b := hSrc.hc0_bounds e
  have hovh_nn := hSrc.hovh_nn e
  have hL0 : 0 < L := lt_trans hD0 hDL
  obtain ⟨hP0_ge2, hP0_geB1, hP0_geB2, hLnat_pos, hLnat_eq, hLnat_ge_P0, hr_eff_eq, hr_yes_eq,
    hs_bit_eq, hS_star_eq, hcM_eq, hcK_eq, hS_yes_eq⟩ :=
    step6_per_e_rat_setup p q (hSrc.c0 e) (hSrc.ovh e) e hovh_nn hq19_gt hq19_pos
  let r_effQ : ℚ := (1 + (7 / 16 : ℚ) * hSrc.c0 e) / (L_nat : ℚ)
  let r_yesQ : ℚ := 1 / (L_nat : ℚ)
  let s_bitQ : ℚ := (P0 - 1) / ((1 / 10 : ℚ) * (L_nat : ℚ)) * (1 + hSrc.c0 e / 2)
  let S_starQ : ℚ := s_bitQ / ((q : ℚ) - (p : ℚ))
  let c_MQ : ℚ := S_starQ * step6GapDen p q - (1 - r_effQ)
  let c_KQ : ℚ := (S_starQ * (((p : ℚ) + (q : ℚ)) / 2) - (c_MQ + 1)) / 2
  let S_yesQ : ℚ := (c_MQ + 1 - r_yesQ) / step6GapDen p q
  obtain ⟨hcMQ_pos, hcKQ_pos, hmid_gtR, hq_gtR⟩ :=
    step6_per_e_slope_conds p q (hSrc.c0 e) (hSrc.ovh e) P0 L_nat hp_pos hpq hq2p hc0_b.1
      hovh_nn hη_lt hq19_pos heps_pos hslopeden_pos hP0_ge2 hP0_geB1 hP0_geB2 hLnat_pos hLnat_eq
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have : (p : ℚ) < (q : ℚ) := Nat.cast_lt.mpr hpq; exact_mod_cast sub_pos.mpr this
  have hLnat_posR : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr hLnat_pos
  let gapPerT : ℚ := (7 / 16 : ℚ) * (hSrc.c0 e) * (d : ℚ) / step6GapDen p q
  have hgapPerT_pos : 0 < gapPerT := by
    dsimp [gapPerT, step6GapDen]; have := hc0_b.1; positivity
  let trQ : ℚ := (2 * err + 5) / gapPerT
  have htrQ_pos : 0 < trQ := div_pos (by linarith [herr]) hgapPerT_pos
  let gapRep := ratRepDiv (ratRepMul (ratRepMul (false, 7, 16) c0r) (false, d, 1))
    (ratToRatRep (step6GapDen p q))
  let trRep := ratRepDiv (ratToRatRep (2 * err + 5)) gapRep
  have htrRep_id : trRep = ratToRatRep trQ := by
    have heq : ratRepToRat trRep = trQ := by
      dsimp [trRep, gapRep, trQ, gapPerT, c0r]
      rw [ratRepToRat_div, ratRepToRat_div, ratRepToRat_mul, ratRepToRat_mul,
        ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep, ratRepToRat_ratToRatRep]
      simp [ratRepToRat]
    rw [← heq]; exact (ratToRatRep_ratRepToRat_of_canonical trRep (ratRepCanonical_div _ _)).symm
  have ht_eq : t = trQ.num.natAbs / trQ.den + 1 := by
    change trRep.2.1 / (if trRep.2.2 = 0 then 1 else trRep.2.2) + 1 = _
    rw [htrRep_id]; simp [ratToRatRep]
  have ht_pos : 0 < t := by rw [ht_eq]; exact Nat.succ_pos _
  have ht_gapR : 2 * (err : ℝ) < (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
      ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 := by
    have ht_gtR : (trQ : ℝ) < (t : ℝ) := by
      exact_mod_cast (by rw [ht_eq]; exact rat_ceil_gt trQ htrQ_pos)
    have hgapR : (0 : ℝ) < (gapPerT : ℝ) := Rat.cast_pos.mpr hgapPerT_pos
    have h1 : 2 * (err : ℝ) + 5 < (t : ℝ) * (gapPerT : ℝ) := by
      have htrR : (trQ : ℝ) = (2 * (err : ℝ) + 5) / (gapPerT : ℝ) := by
        dsimp [trQ]; push_cast; rfl
      rw [htrR, div_lt_iff₀ hgapR] at ht_gtR; exact ht_gtR
    have hgap_eq : (gapPerT : ℝ) = (7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ)) := by
      dsimp [gapPerT, step6GapDen]; push_cast; rfl
    rw [hgap_eq] at h1; linarith
  let m_scale := step6MScale p q d err c0r ovhr e
  have hcK_id : step6CKRep p q c0r ovhr e = ratToRatRep c_KQ := by
    rw [← hcK_eq]; exact (ratToRatRep_ratRepToRat_of_canonical _ (ratRepCanonical_div _ _)).symm
  have hcM_id : step6CMRep p q c0r ovhr e = ratToRatRep c_MQ := by
    rw [← hcM_eq]; exact (ratToRatRep_ratRepToRat_of_canonical _ (ratRepCanonical_sub _ _)).symm
  have hK_eq : K = ceilPow2Root c_KQ.num.natAbs c_KQ.den m_scale := by
    dsimp [K, step6KVal]; rw [hcK_id]; rfl
  have hM1_eq : M1 = ceilPow2Root c_MQ.num.natAbs c_MQ.den m_scale := by
    dsimp [M1, step6M1Val]; rw [hcM_id]; rfl
  have hK_bd := ceilPow2Root_bounds c_KQ.num.natAbs c_KQ.den m_scale c_KQ.den_pos
  have hM1_bd := ceilPow2Root_bounds c_MQ.num.natAbs c_MQ.den m_scale c_MQ.den_pos
  rw [← hK_eq] at hK_bd; rw [← hM1_eq] at hM1_bd
  have hcKQ_rat : ((c_KQ.num.natAbs : ℝ) / (c_KQ.den : ℝ)) = (c_KQ : ℝ) := by
    have hn : (c_KQ.num.natAbs : ℚ) = c_KQ.num := by
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hcKQ_pos.le)
    exact_mod_cast (by rw [hn, Rat.num_div_den] : (c_KQ.num.natAbs : ℚ) / c_KQ.den = c_KQ)
  have hcMQ_rat : ((c_MQ.num.natAbs : ℝ) / (c_MQ.den : ℝ)) = (c_MQ : ℝ) := by
    have hn : (c_MQ.num.natAbs : ℚ) = c_MQ.num := by
      exact_mod_cast Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hcMQ_pos.le)
    exact_mod_cast (by rw [hn, Rat.num_div_den] : (c_MQ.num.natAbs : ℚ) / c_MQ.den = c_MQ)
  rw [hcKQ_rat] at hK_bd; rw [hcMQ_rat] at hM1_bd
  let y_bd : ℚ := ((c_KQ + c_MQ + 1) - (d : ℚ) * S_yesQ) * (m_scale : ℚ) + 3
  let n_bd : ℚ := ((c_KQ + c_MQ + 1) - (d : ℚ) * S_starQ) * (m_scale : ℚ) - 2
  have hybd_eq : ratRepToRat (step6YBdRep p q d err c0r ovhr e) = y_bd := by
    dsimp [step6YBdRep, y_bd]; rw [ratRepToRat_add, ratRepToRat_mul, ratRepToRat_sub,
      ratRepToRat_add, ratRepToRat_add, ratRepToRat_mul, hcK_eq, hcM_eq, hS_yes_eq]
    dsimp [m_scale]; simp [ratRepToRat]
  have hnbd_eq : ratRepToRat (step6NBdRep p q d err c0r ovhr e) = n_bd := by
    dsimp [step6NBdRep, n_bd]; rw [ratRepToRat_sub, ratRepToRat_mul, ratRepToRat_sub,
      ratRepToRat_add, ratRepToRat_add, ratRepToRat_mul, hcK_eq, hcM_eq, hS_star_eq]
    dsimp [m_scale]; simp [ratRepToRat]
  have hcut_eq : cut = (y_bd + n_bd) / 2 := by
    dsimp [cut, step6CutRep]; rw [ratRepToRat_div, ratRepToRat_add, hybd_eq, hnbd_eq]
    simp [ratRepToRat]
  have hmscale_eqR : (m_scale : ℝ) = (t : ℝ) * (L_nat : ℝ) := by
    dsimp [m_scale, step6MScale]; push_cast; rfl
  have hdiff_eq : (n_bd : ℝ) - (y_bd : ℝ) =
      (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
        ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 := by
    have hdenR : (p : ℝ) + ((q : ℝ) - (p : ℝ)) * ((1 / 10 : ℚ) : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      have : (0 : ℝ) < (q : ℝ) - (p : ℝ) := hqpR
      have : (0 : ℝ) < ((1 / 10 : ℚ) : ℝ) := by norm_num
      positivity
    have h1 : (S_yesQ : ℝ) - (S_starQ : ℝ) =
        ((r_effQ : ℝ) - (r_yesQ : ℝ)) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * ((1 / 10 : ℚ) : ℝ)) := by
      dsimp [S_yesQ, c_MQ, S_starQ, step6GapDen]
      push_cast; field [hdenR]
    have h2 : (r_effQ : ℝ) - (r_yesQ : ℝ) =
        ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ)) / (L_nat : ℝ) := by
      dsimp [r_effQ, r_yesQ]; push_cast; ring
    have hmul : (m_scale : ℝ) * ((d : ℝ) * ((S_yesQ : ℝ) - (S_starQ : ℝ))) =
        (t : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
          ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * ((1 / 10 : ℚ) : ℝ))) := by
      rw [hmscale_eqR, h1, h2]; field [hLnat_posR.ne', hdenR]
    dsimp [n_bd, y_bd]; push_cast at *; linarith [hmul]
  refine ⟨hLnat_pos, ht_pos, hK_bd.1, hM1_bd.1, y_bd, n_bd, hcut_eq, hdiff_eq.ge,
    by rw [hdiff_eq]; exact ht_gapR, fun hK hM1 => ?_⟩
  intro _Tpe
  refine ⟨(two_scale_metric_is_InMetricClassLH _ _ L H hL0 hLH hH2L.le hH1 _ _ hK hM1).1, ?_, ?_⟩
  · exact step6_per_e_yes_case C hS hSrc L D H hD0 hDL hLH hH2L hH1 p q d Δ0
      hp_pos hpq hΔ0 hL_eq hH_eq hD_eq e P0 L_nat t K M1 c_KQ c_MQ S_yesQ
      hP0_ge2 hLnat_pos ht_pos hK hM1
      (by dsimp [S_yesQ, r_yesQ, step6GapDen]; push_cast; rfl) hK_bd.2.2 hM1_bd.2.2
  · exact step6_per_e_no_case C hS hSrc L D H hD0 hDL hLH hH2L hH1 p q d Δ0
      hp_pos hpq hΔ0 hL_eq hH_eq hD_eq hq19_gt e P0 L_nat t K M1
      r_effQ s_bitQ S_starQ c_MQ c_KQ hP0_ge2 hLnat_pos ht_pos hK hM1 hLnat_eq hLnat_ge_P0
      rfl rfl rfl rfl hcMQ_pos hcKQ_pos hmid_gtR hq_gtR hK_bd.2.1 hM1_bd.2.1

theorem step6_yes_no_gap_and_input_completeness_cond (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (herr : 0 < err) :
    ∃ (p q d : ℕ) (Δ0 : ℚ) (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ)
      (P0_fn : ℕ → ℚ) (L_nat_fn t_fn K_fn M1_fn : ℕ → ℕ),
      0 < d ∧ d < p ∧ p < q ∧ q < 2 * p ∧ 0 < Δ0 ∧
      L = (p : ℚ) * Δ0 ∧ H = (q : ℚ) * Δ0 ∧ D = (d : ℚ) * Δ0 ∧
      (∀ e,
        P0_fn e = ratRepToRat (step6P0Rep p q (ratToRatRep (hSrc.c0 e))
          (ratToRatRep (hSrc.ovh e)) e) ∧
        L_nat_fn e = step6LNat p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
        t_fn e = step6TVal p q d err (ratToRatRep (hSrc.c0 e)) ∧
        K_fn e = step6KVal p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
        M1_fn e = step6M1Val p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
        cut e = ratRepToRat (step6CutRep p q d err (ratToRatRep (hSrc.c0 e))
          (ratToRatRep (hSrc.ovh e)) e) ∧
        InMetricClassLH L H (Tplus e) ∧
        0 < t_fn e ∧ 0 < L_nat_fn e ∧ 0 < K_fn e ∧ 0 < M1_fn e ∧
        ∃ (y_bd n_bd : ℚ),
          cut e = (y_bd + n_bd) / 2 ∧
          (t_fn e : ℝ) * ((7 / 16 : ℝ) * (hSrc.c0 e : ℝ) * (d : ℝ) /
            ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * (1 / 10 : ℝ))) - 5 ≤
            (n_bd : ℝ) - (y_bd : ℝ) ∧
          2 * (err : ℝ) < (n_bd : ℝ) - (y_bd : ℝ) ∧
          (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (y_bd : ℝ)) ∧
          (¬ C.Halts e → (n_bd : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le) ∧
          (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (cut e : ℝ) - (err : ℝ)) ∧
          (¬ C.Halts e → (cut e : ℝ) + (err : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le) ∧
          (∀ hK : 0 < K_fn e, ∀ hM1 : 0 < M1_fn e,
            Tplus e = buildTwoScaleMetric
              (hSrc.srcTable (P0_fn e) (L_nat_fn e) (t_fn e) e)
              (hSrc.srcTable_bin (P0_fn e) (L_nat_fn e) (t_fn e) e)
              L H (lt_trans hD0 hDL) hLH hH2L.le hH1 (K_fn e) (M1_fn e) hK hM1)) := by
  obtain ⟨p, q, d, Δ0, hd_pos, hdp, hpq, hq2p, hΔ0, hL_eq, hH_eq, hD_eq⟩ :=
    rat_common_denom_3 L D H hD0 hDL hLH hH2L
  have hp_pos : 0 < p := lt_trans hd_pos hdp
  obtain ⟨_, hη_lt, _, hq19_gt, hq19_pos, heps_pos, hslopeden_pos⟩ :=
    step6_global_params p q hp_pos hpq hq2p
  let P0_fn : ℕ → ℚ := fun e =>
    ratRepToRat (step6P0Rep p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e)
  let L_nat_fn : ℕ → ℕ := fun e =>
    step6LNat p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e
  let t_fn : ℕ → ℕ := fun e => step6TVal p q d err (ratToRatRep (hSrc.c0 e))
  let K_fn : ℕ → ℕ := fun e =>
    step6KVal p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e
  let M1_fn : ℕ → ℕ := fun e =>
    step6M1Val p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e
  let cut : ℕ → ℚ := fun e =>
    ratRepToRat (step6CutRep p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e)
  have hper_e := fun e => step6_per_e_spec C hS hSrc L D H err hD0 hDL hLH hH2L hH1 herr
    p q d Δ0 hp_pos hpq hq2p hΔ0 hL_eq hH_eq hD_eq hη_lt hq19_gt hq19_pos heps_pos
    hslopeden_pos e
  let Tplus : ℕ → MetricLossTable := fun e =>
    buildTwoScaleMetric
      (hSrc.srcTable (P0_fn e) (L_nat_fn e) (t_fn e) e)
      (hSrc.srcTable_bin (P0_fn e) (L_nat_fn e) (t_fn e) e)
      L H (lt_trans hD0 hDL) hLH hH2L.le hH1 (K_fn e) (M1_fn e)
      (hper_e e).2.2.1 (hper_e e).2.2.2.1
  refine ⟨p, q, d, Δ0, Tplus, cut, P0_fn, L_nat_fn, t_fn, K_fn, M1_fn,
    hd_pos, hdp, hpq, hq2p, hΔ0, hL_eq, hH_eq, hD_eq, fun e => ?_⟩
  rcases hper_e e with ⟨hLn, htn, hKn, hMn, y_bd, n_bd, hcut_eq, hgap_ge, hgap_gt, hres⟩
  have hT := hres hKn hMn; dsimp at hT
  have herr_R : (err : ℝ) < ((n_bd : ℝ) - (y_bd : ℝ)) / 2 := by linarith
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hT.1, htn, hLn, hKn, hMn, y_bd, n_bd,
    hcut_eq, hgap_ge, hgap_gt, hT.2.1, hT.2.2, ?_, ?_, fun _ _ => rfl⟩
  · intro hHalts
    have h1 := hT.2.1 hHalts
    have h2 : (cut e : ℝ) = ((y_bd : ℝ) + (n_bd : ℝ)) / 2 := by rw [hcut_eq]; push_cast; rfl
    linarith
  · intro hNoHalts
    have h1 := hT.2.2 hNoHalts
    have h2 : (cut e : ℝ) = ((y_bd : ℝ) + (n_bd : ℝ)) / 2 := by rw [hcut_eq]; push_cast; rfl
    linarith

lemma step6_mathlib_pair_computable
    (hS : BCVIIPromise mathlibComputableModel)
    (hSrc : Step2ConvexSource mathlibComputableModel hS)
    (hComp : Step2ConvexSourceComputable hS hSrc)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (p q d : ℕ) (Tplus : ℕ → MetricLossTable) (cut P0_fn : ℕ → ℚ)
    (L_nat_fn t_fn K_fn M1_fn : ℕ → ℕ)
    (hspec : ∀ e,
      P0_fn e = ratRepToRat (step6P0Rep p q (ratToRatRep (hSrc.c0 e))
        (ratToRatRep (hSrc.ovh e)) e) ∧
      L_nat_fn e = step6LNat p q (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
      t_fn e = step6TVal p q d err (ratToRatRep (hSrc.c0 e)) ∧
      K_fn e = step6KVal p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
      M1_fn e = step6M1Val p q d err (ratToRatRep (hSrc.c0 e)) (ratToRatRep (hSrc.ovh e)) e ∧
      cut e = ratRepToRat (step6CutRep p q d err (ratToRatRep (hSrc.c0 e))
        (ratToRatRep (hSrc.ovh e)) e) ∧
      0 < K_fn e ∧ 0 < M1_fn e ∧
      (∀ hK : 0 < K_fn e, ∀ hM1 : 0 < M1_fn e,
        Tplus e = buildTwoScaleMetric
          (hSrc.srcTable (P0_fn e) (L_nat_fn e) (t_fn e) e)
          (hSrc.srcTable_bin (P0_fn e) (L_nat_fn e) (t_fn e) e)
          L H (lt_trans hD0 hDL) hLH hH2L.le hH1 (K_fn e) (M1_fn e) hK hM1)) :
    Computable (fun e => Nat.pair (encodeMetricTable (Tplus e)) (encodeRat (cut e))) := by
  have hprim := primrec_step6_params p q d err
  have hz_comp : ∀ (g : ℕ → ℚ), Computable (fun e => encodeRat (g e)) →
      Computable (fun e => ratToRatRep (g e)) := fun g hg =>
    ((Primrec.option_getD.comp primrec_decodeRatRep (Primrec.const (false, 0, 1))).to_comp.comp
      hg).of_eq (fun e => by rw [decodeRatRep_encodeRat]; rfl)
  have hz_all : Computable (fun e => ((ratToRatRep (hSrc.c0 e), ratToRatRep (hSrc.ovh e)), e)) :=
    ((hz_comp hSrc.c0 hComp.c0_comp).pair (hz_comp hSrc.ovh hComp.ovh_comp)).pair Computable.id
  have hP0_comp : Computable (fun e => encodeRat (P0_fn e)) :=
    (primrec_encodeRatRep.to_comp.comp (hprim.1.to_comp.comp hz_all)).of_eq (fun e => by
      rw [(hspec e).1]
      exact (encodeRat_ratRepToRat_of_canonical (ratRepCanonical_sub _ _)).symm)
  have hL_comp : Computable L_nat_fn :=
    (hprim.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.1).symm)
  have ht_comp : Computable t_fn :=
    (hprim.2.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.2.1).symm)
  have hK_comp : Computable K_fn :=
    (hprim.2.2.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.2.2.1).symm)
  have hM1_comp : Computable M1_fn :=
    (hprim.2.2.2.2.1.to_comp.comp hz_all).of_eq (fun e => ((hspec e).2.2.2.2.1).symm)
  have hcut_comp : Computable (fun e => encodeRat (cut e)) :=
    (primrec_encodeRatRep.to_comp.comp (hprim.2.2.2.2.2.to_comp.comp hz_all)).of_eq (fun e => by
      rw [(hspec e).2.2.2.2.2.1]
      exact (encodeRat_ratRepToRat_of_canonical (ratRepCanonical_div _ _)).symm)
  have hsrc_comp := hComp.srcTable_comp P0_fn L_nat_fn t_fn hP0_comp hL_comp ht_comp
  have hTp_comp : Computable (fun e => encodeMetricTable (Tplus e)) :=
    ((primrec_twoScaleMetricCode (ratToRatRep L) (ratToRatRep H)).to_comp.comp
      ((hK_comp.pair hM1_comp).pair hsrc_comp)).of_eq (fun e => by
        obtain ⟨_, _, _, _, _, _, hKn, hMn, hTeq⟩ := hspec e
        rw [hTeq hKn hMn]
        exact twoScaleMetricCode_eq _ _ L H (lt_trans hD0 hDL) hLH hH2L.le hH1 _ _ hKn hMn)
  exact Primrec₂.natPair.to_comp.comp (hTp_comp.pair hcut_comp)

/-- Input-cutpoint `Σ⁰₁`-completeness below `L`. -/
theorem input_cut_lt_Sigma01_complete_below_L
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1) :
    Sigma01 mathlibComputableModel (MetricRatLt L H D hD0.le) ∧
    (∀ (C : ComputableModel) (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS),
      ∃ (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ),
        (∀ e, InMetricClassLH L H (Tplus e)) ∧
        ManyOneReducible C C.Halts
          (fun e => R_J (Tplus e).toLossTable D hD0.le < (cut e : ℝ))) ∧
    (∀ (hS : BCVIIPromise mathlibComputableModel)
      (hSrc : Step2ConvexSource mathlibComputableModel hS)
      (hComp : Step2ConvexSourceComputable hS hSrc),
      ManyOneReducible mathlibComputableModel mathlibComputableModel.Halts
        (MetricRatLt L H D hD0.le)) := by
  refine ⟨metric_rat_lt_in_Sigma01 L H D hD0 hDL hLH hH1, ?_, ?_⟩
  · intro C hS hSrc
    obtain ⟨_, _, _, _, Tplus, cut, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond C hS hSrc L D H 1 hD0 hDL hLH hH2L hH1
        (by norm_num)
    refine ⟨Tplus, cut, fun e => (hspec e).2.2.2.2.2.2.1, ⟨id, C.comp_id, fun e => ?_⟩⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    exact ⟨fun hH => by have := hy hH; linarith, fun hlt => by
      by_contra hnh; have := hn hnh; linarith⟩
  · intro hS hSrc hComp
    obtain ⟨p, q, d, _, Tplus, cut, P0_fn, L_nat_fn, t_fn, K_fn, M1_fn,
      _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond mathlibComputableModel hS hSrc L D H 1
        hD0 hDL hLH hH2L hH1 (by norm_num)
    have hred_comp := step6_mathlib_pair_computable hS hSrc hComp L D H 1 hD0 hDL hLH hH2L hH1
      p q d Tplus cut P0_fn L_nat_fn t_fn K_fn M1_fn (fun e => by
        obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, hKn, hMn, _, _, _, _, _, _, _, _, _, hT⟩ :=
          hspec e
        exact ⟨h1, h2, h3, h4, h5, h6, hKn, hMn, hT⟩)
    refine ⟨fun e => Nat.pair (encodeMetricTable (Tplus e)) (encodeRat (cut e)), hred_comp,
      fun e => ?_⟩
    obtain ⟨_, _, _, _, _, _, hIn, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    constructor
    · intro hH; exact ⟨Tplus e, cut e, hIn, rfl, by have := hy hH; linarith⟩
    · rintro ⟨T', r', _, heq, hlt⟩
      have hp := Nat.pair_eq_pair.mp heq
      have hTeq : T'.toLossTable = (Tplus e).toLossTable := encodeLossTable_injective hp.1
      rw [hTeq, encodeRat_injective hp.2] at hlt
      by_contra hnh; have := hn hnh; linarith

/-- Input-cutpoint `Π⁰₁`-completeness below `L`. -/
theorem input_cut_ge_Pi01_complete_below_L
    (L D H : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1) :
    Pi01 mathlibComputableModel (MetricRatGe L H D hD0.le) ∧
    (∀ (C : ComputableModel) (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS),
      ∃ (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ),
        (∀ e, InMetricClassLH L H (Tplus e)) ∧
        ManyOneReducible C (fun e => ¬ C.Halts e)
          (fun e => (cut e : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le)) ∧
    (∀ (hS : BCVIIPromise mathlibComputableModel)
      (hSrc : Step2ConvexSource mathlibComputableModel hS)
      (hComp : Step2ConvexSourceComputable hS hSrc),
      ManyOneReducible mathlibComputableModel (fun e => ¬ mathlibComputableModel.Halts e)
        (MetricRatGe L H D hD0.le)) := by
  refine ⟨metric_rat_ge_in_Pi01 L H D hD0 hDL hLH hH1, ?_, ?_⟩
  · intro C hS hSrc
    obtain ⟨_, _, _, _, Tplus, cut, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond C hS hSrc L D H 1 hD0 hDL hLH hH2L hH1
        (by norm_num)
    refine ⟨Tplus, cut, fun e => (hspec e).2.2.2.2.2.2.1, ⟨id, C.comp_id, fun e => ?_⟩⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    exact ⟨fun hnh => by have := hn hnh; linarith, fun hge hH => by have := hy hH; linarith⟩
  · intro hS hSrc hComp
    obtain ⟨p, q, d, _, Tplus, cut, P0_fn, L_nat_fn, t_fn, K_fn, M1_fn,
      _, _, _, _, _, _, _, _, hspec⟩ :=
      step6_yes_no_gap_and_input_completeness_cond mathlibComputableModel hS hSrc L D H 1
        hD0 hDL hLH hH2L hH1 (by norm_num)
    have hred_comp := step6_mathlib_pair_computable hS hSrc hComp L D H 1 hD0 hDL hLH hH2L hH1
      p q d Tplus cut P0_fn L_nat_fn t_fn K_fn M1_fn (fun e => by
        obtain ⟨h1, h2, h3, h4, h5, h6, _, _, _, hKn, hMn, _, _, _, _, _, _, _, _, _, hT⟩ :=
          hspec e
        exact ⟨h1, h2, h3, h4, h5, h6, hKn, hMn, hT⟩)
    refine ⟨fun e => Nat.pair (encodeMetricTable (Tplus e)) (encodeRat (cut e)), hred_comp,
      fun e => ?_⟩
    obtain ⟨_, _, _, _, _, _, hIn, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    constructor
    · intro hnh; exact ⟨Tplus e, cut e, hIn, rfl, by have := hn hnh; linarith⟩
    · rintro ⟨T', r', _, heq, hge⟩ hH
      have hp := Nat.pair_eq_pair.mp heq
      have hTeq : T'.toLossTable = (Tplus e).toLossTable := encodeLossTable_injective hp.1
      rw [hTeq, encodeRat_injective hp.2] at hge
      have := hy hH; linarith

/-- Constant-error `0'`-degree hardness below `L` conditional on `hS : BCVIIPromise C` and
    `hSrc : Step2ConvexSource C hS`: for every fixed constant `err > 0`, no computable predicate
    decides any additive `err`-approximation of `R_J(·, D)` on `M_{L,H}^{metr}`. -/
theorem input_cut_const_error_0prime_hard_below_L (C : ComputableModel)
    (hS : BCVIIPromise C) (hSrc : Step2ConvexSource C hS)
    (L D H err : ℚ) (hD0 : 0 < D) (hDL : D < L) (hLH : L < H) (hH2L : H < 2 * L) (hH1 : H ≤ 1)
    (herr : 0 < err) :
    ∃ (Tplus : ℕ → MetricLossTable) (cut : ℕ → ℚ),
      (∀ e, InMetricClassLH L H (Tplus e)) ∧
      (∀ e, (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (cut e : ℝ) - (err : ℝ)) ∧
        (¬ C.Halts e → (cut e : ℝ) + (err : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le)) ∧
      (∀ (q : MetricLossTable → ℚ),
        (∀ T : MetricLossTable, InMetricClassLH L H T →
          |(q T : ℝ) - R_J T.toLossTable D hD0.le| ≤ (err : ℝ)) →
        (∀ e, C.Halts e ↔ q (Tplus e) ≤ cut e) ∧
        ¬ C.ComputablePred1 (fun e => decide (q (Tplus e) ≤ cut e))) := by
  obtain ⟨_, _, _, _, Tplus, cut, _, _, _, _, _, _, _, _, _, _, _, _, _, hspec⟩ :=
    step6_yes_no_gap_and_input_completeness_cond C hS hSrc L D H err hD0 hDL hLH hH2L hH1 herr
  have hbounds : ∀ e, InMetricClassLH L H (Tplus e) ∧
      (C.Halts e → R_J (Tplus e).toLossTable D hD0.le ≤ (cut e : ℝ) - (err : ℝ)) ∧
      (¬ C.Halts e → (cut e : ℝ) + (err : ℝ) ≤ R_J (Tplus e).toLossTable D hD0.le) := by
    intro e
    obtain ⟨_, _, _, _, _, _, hIn, _, _, _, _, _, _, _, _, _, _, _, hy, hn, _⟩ := hspec e
    exact ⟨hIn, hy, hn⟩
  refine ⟨Tplus, cut, fun e => (hbounds e).1, fun e => (hbounds e).2, fun q hq => ?_⟩
  have hiff : ∀ e, C.Halts e ↔ q (Tplus e) ≤ cut e := by
    intro e
    have hacc := abs_sub_le_iff.mp (hq (Tplus e) (hbounds e).1)
    constructor
    · intro hH; have := (hbounds e).2.1 hH; exact_mod_cast (by linarith : (q (Tplus e) : ℝ) ≤ cut e)
    · intro hqle
      by_contra hnh
      have h2 := (hbounds e).2.2 hnh
      have hqleR : (q (Tplus e) : ℝ) ≤ (cut e : ℝ) := by exact_mod_cast hqle
      have herrR : (0 : ℝ) < (err : ℝ) := Rat.cast_pos.mpr herr
      linarith
  exact ⟨hiff, fun hcomp => C.halts_undecidable ⟨fun e => decide (q (Tplus e) ≤ cut e), hcomp,
    fun e => by rw [decide_eq_true_eq, ← hiff e]⟩⟩

end InputCutpointCompleteness

/-! ## Section 6: Excluded Boundaries and Exact Rational Regression Witnesses -/

section ExplicitExcludedBoundariesAndWitnesses

/-- Boundary `H = 2L` (`q = 2p`): for every `d_0 > 0`, the ideal ratio equals `1` at `η = 0` and
    stays strictly `< 1` for `η ∈ (0, 1)`; under finite overhead `ovh ≥ 0` at `η = 0`, `c_M < 0`
    iff `(c_0 / 2) * (P_0 - 1) + (1 + 7 / 16 * c_0) * (d_0 / (1 + d_0)) < 1 + ovh`, forcing
    `c_M < 0` at `c_0 = 0` for all `P_0 > 1, ovh ≥ 0`. -/
theorem boundary_H_eq_2L_forces_neg_cM (p : ℕ) (hp : 0 < p) (d0 : ℝ) (hd0 : 0 < d0) :
    let q : ℕ := 2 * p
    (∀ η : ℝ, 0 ≤ η → η < 1 →
      let R := (1 - η) * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * d0) /
        ((1 + (1 - η) * d0) * ((q : ℝ) - (p : ℝ)))
      (η = 0 → R = 1) ∧ (0 < η → R < 1)) ∧
    (∀ (P0 ovh c0 : ℝ), 1 < P0 → 0 ≤ ovh → 0 ≤ c0 →
      let L_per_t := (1 + 1 / d0) * (P0 + ovh)
      let r_eff := (1 + (7 / 16 : ℝ) * c0) / L_per_t
      let s_bit := (P0 - 1) / (d0 * L_per_t) * (1 + c0 / 2)
      let S_star := s_bit / ((q : ℝ) - (p : ℝ))
      let c_M := S_star * ((p : ℝ) + ((q : ℝ) - (p : ℝ)) * d0) - (1 - r_eff)
      (c_M < 0 ↔
        (c0 / 2) * (P0 - 1) + (1 + (7 / 16 : ℝ) * c0) * (d0 / (1 + d0)) < 1 + ovh) ∧
      (c0 = 0 → c_M < 0)) := by
  intro q
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_eq : (q : ℝ) = 2 * (p : ℝ) := by dsimp [q]; push_cast; ring
  constructor
  · intro η hη0 hη1 R
    have h1m_pos : 0 < 1 - η := sub_pos.mpr hη1
    have hden_pos : 0 < (1 + (1 - η) * d0) * ((q : ℝ) - (p : ℝ)) := by
      rw [hq_eq]; have : (q : ℝ) - (p : ℝ) = (p : ℝ) := by linarith
      positivity
    constructor
    · intro h0
      dsimp [R]; rw [h0, hq_eq]
      have h2pp : 2 * (p : ℝ) - (p : ℝ) = (p : ℝ) := by ring
      rw [h2pp]
      field [hpR.ne']
    · intro hpos
      dsimp [R]; rw [div_lt_one hden_pos, hq_eq]
      have hsub : (1 - η) * (1 + d0) < 1 + (1 - η) * d0 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right hsub hpR]
  · intro P0 ovh c0 hP0 hovh hc0 L_per_t r_eff s_bit S_star c_M
    have hP0ovh : 0 < P0 + ovh := by linarith
    have h1d0 : 0 < 1 + d0 := by linarith
    have hLpt_pos : 0 < L_per_t := by dsimp [L_per_t]; positivity
    have hcM_eq : c_M = ((c0 / 2) * (P0 - 1) +
        (1 + (7 / 16 : ℝ) * c0) * (d0 / (1 + d0)) - (1 + ovh)) / (P0 + ovh) := by
      dsimp [c_M, S_star, s_bit, r_eff, L_per_t]
      rw [hq_eq]
      field [hpR.ne', hd0.ne', h1d0.ne', hP0ovh.ne']
    have hiff : c_M < 0 ↔
        (c0 / 2) * (P0 - 1) + (1 + (7 / 16 : ℝ) * c0) * (d0 / (1 + d0)) < 1 + ovh := by
      rw [hcM_eq, div_lt_zero_iff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · linarith
        · linarith
      · intro hlt
        exact Or.inl ⟨by linarith, hP0ovh⟩
    refine ⟨hiff, fun hc0_eq => hiff.mpr ?_⟩
    rw [hc0_eq]
    have hfrac : d0 / (1 + d0) < 1 := (div_lt_one h1d0).mpr (by linarith)
    linarith

/-- Linear rescaling of a general `LossTable` by `L ∈ [0, 1]` (permitting off-diagonal zeros). -/
def scaleLossTable (L : ℚ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (T : LossTable) : LossTable where
  X := T.X
  Q := T.Q
  A := T.A
  hX := T.hX
  hQ := T.hQ
  hA := T.hA
  c := fun x q a => L * T.c x q a
  h_bounds := fun x q a =>
    ⟨mul_nonneg hL0 (T.h_bounds x q a).1,
      (mul_le_mul hL1 (T.h_bounds x q a).2 (T.h_bounds x q a).1
        zero_le_one).trans_eq (one_mul 1)⟩
  h_row_min := fun x q => by
    obtain ⟨a0, ha0⟩ := T.h_row_min x q
    exact ⟨a0, by simp [ha0]⟩

lemma scaleLossTable_R_J (L D : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) (hD0 : 0 ≤ D)
    (T : LossTable) :
    R_J (scaleLossTable L hL0.le hL1 T) (L * D) (mul_nonneg hL0.le hD0) = R_J T D hD0 := by
  let Ts := scaleLossTable L hL0.le hL1 T
  have hL0R : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL0
  have hfeas : ∀ (b : ℕ+) (B : Finset (Word T.X b.1)) (dec : JDecoder T b.1),
      IsJFeasible Ts b (L * D) B dec ↔ IsJFeasible T b D B dec := by
    intro b _B dec
    have hsum_eq : ∀ (x : Word T.X b.1) (q : Fin b.1 → Fin T.Q),
        (∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (Ts.c (x i) (q i) a : ℝ)) =
        (L : ℝ) * ∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec q i).probs a * (T.c (x i) (q i) a : ℝ) := by
      intro x q
      simp only [Ts, scaleLossTable, Rat.cast_mul, ← mul_assoc, mul_comm _ (L : ℝ),
        mul_assoc, ← Finset.mul_sum]
    have hbd_eq : (b.1 : ℝ) * ((L * D : ℚ) : ℝ) = (L : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := by
      push_cast; ring
    constructor
    · intro h x hx q
      have hx1 := h x hx q
      rw [hsum_eq, hbd_eq] at hx1
      exact le_of_mul_le_mul_left hx1 hL0R
    · intro h x hx q
      rw [hsum_eq, hbd_eq]
      exact mul_le_mul_of_nonneg_left (h x hx q) hL0R.le
  have hKJ : ∀ b : ℕ+, K_J Ts b (L * D) (mul_nonneg hL0.le hD0) = K_J T b D hD0 := by
    intro b
    refine le_antisymm ?_ ?_
    · have hs := K_J_spec T b D hD0
      refine Nat.find_min' (exists_exact_J_cover Ts b (L * D) (mul_nonneg hL0.le hD0))
        ⟨hs.1, hs.2.1, ?_⟩
      obtain ⟨cov, hcov, hdec⟩ := hs.2.2
      exact ⟨cov, hcov, fun k => by obtain ⟨dec, hd⟩ := hdec k; exact ⟨dec, (hfeas _ _ _).mpr hd⟩⟩
    · have hs := K_J_spec Ts b (L * D) (mul_nonneg hL0.le hD0)
      refine Nat.find_min' (exists_exact_J_cover T b D hD0) ⟨hs.1, hs.2.1, ?_⟩
      obtain ⟨cov, hcov, hdec⟩ := hs.2.2
      exact ⟨cov, hcov, fun k => by obtain ⟨dec, hd⟩ := hdec k; exact ⟨dec, (hfeas _ _ _).mp hd⟩⟩
  have hVb : ∀ b : ℕ+, V_b Ts b (L * D) (mul_nonneg hL0.le hD0) = V_b T b D hD0 := fun b => by
    unfold V_b; rw [hKJ b]
  have hRb : ∀ b : ℕ+, R_b Ts b (L * D) (mul_nonneg hL0.le hD0) = R_b T b D hD0 := fun b => by
    unfold R_b; rw [hVb b]
  unfold R_J
  congr 1
  ext v
  simp [hRb]

/-- Primitive-recursive code transformer scaling every loss entry by `Lrep`. -/
def scaleLossTableCode (Lrep : RatRep) (dCode : ℕ) : ℕ :=
  match decodeLossTableData dCode with
  | none => 0
  | some d =>
    let entries := (List.range (d.1 * d.2.1 * d.2.2.1)).map (fun idx =>
      let x := idx / (d.2.1 * d.2.2.1)
      let rem := idx % (d.2.1 * d.2.2.1)
      encodeRatRep (ratRepMul Lrep (tableDataCost d x (rem / d.2.2.1) (rem % d.2.2.1))))
    Nat.pair d.1 (Nat.pair d.2.1 (Nat.pair d.2.2.1 (encodeNatList entries)))

lemma primrec_scaleLossTableCode (Lrep : RatRep) : Primrec (scaleLossTableCode Lrep) := by
  have hstep : Primrec (fun d : LossTableData =>
      let entries := (List.range (d.1 * d.2.1 * d.2.2.1)).map (fun idx =>
        let x := idx / (d.2.1 * d.2.2.1)
        let rem := idx % (d.2.1 * d.2.2.1)
        encodeRatRep (ratRepMul Lrep (tableDataCost d x (rem / d.2.2.1) (rem % d.2.2.1))))
      Nat.pair d.1 (Nat.pair d.2.1 (Nat.pair d.2.2.1 (encodeNatList entries)))) := by
    let hdX : Primrec (fun d : LossTableData => d.1) := Primrec.fst
    let hdQ : Primrec (fun d : LossTableData => d.2.1) := Primrec.fst.comp Primrec.snd
    let hdA : Primrec (fun d : LossTableData => d.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hentry : Primrec₂ (fun (d : LossTableData) (idx : ℕ) =>
        let x := idx / (d.2.1 * d.2.2.1)
        let rem := idx % (d.2.1 * d.2.2.1)
        encodeRatRep (ratRepMul Lrep (tableDataCost d x (rem / d.2.2.1) (rem % d.2.2.1)))) := by
      refine Primrec.to₂ ?_
      let dQA := Primrec.nat_mul.comp (hdQ.comp Primrec.fst) (hdA.comp Primrec.fst)
      let drem := Primrec.nat_mod.comp Primrec.snd dQA
      exact primrec_encodeRatRep.comp (primrec_ratRepMul.comp (Primrec.const Lrep)
        (primrec_tableDataCost.comp (Primrec.pair Primrec.fst
          (Primrec.pair (Primrec.nat_div.comp Primrec.snd dQA)
            (Primrec.pair (Primrec.nat_div.comp drem (hdA.comp Primrec.fst))
              (Primrec.nat_mod.comp drem (hdA.comp Primrec.fst)))))))
    exact Primrec₂.natPair.comp hdX (Primrec₂.natPair.comp hdQ (Primrec₂.natPair.comp hdA
      (primrec_encodeNatList.comp (Primrec.list_map (Primrec.list_range.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp hdX hdQ) hdA)) hentry))))
  refine (Primrec.option_casesOn (σ := ℕ) primrec_decodeLossTableData (Primrec.const 0)
    (Primrec.to₂ (hstep.comp Primrec.snd))).of_eq (fun x => ?_)
  dsimp [scaleLossTableCode]; cases decodeLossTableData x <;> rfl

lemma scaleLossTableCode_eq (L : ℚ) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (T : LossTable) :
    scaleLossTableCode (ratToRatRep L) (encodeLossTable T) =
      encodeLossTable (scaleLossTable L hL0 hL1 T) := by
  obtain ⟨rs, hdec, _, hcost⟩ := decodeLossTableData_encodeLossTable T
  let Ts := scaleLossTable L hL0 hL1 T
  dsimp [scaleLossTableCode]; rw [hdec]
  have hlen : (((List.finRange Ts.X).map fun x => ((List.finRange Ts.Q).map fun q =>
      (List.finRange Ts.A).map fun a => encodeRat (Ts.c x q a)).foldr (· ++ ·) []).foldr
      (· ++ ·) []).length = Ts.X * Ts.Q * Ts.A := by
    rw [flatten_map_finRange_length Ts.X _ (Ts.Q * Ts.A)
      (fun _ => flatten_map_finRange_length Ts.Q _ Ts.A (fun _ => by simp))]; ring
  have hL_eq : (List.range (T.X * T.Q * T.A)).map (fun idx =>
      let x := idx / (T.Q * T.A); let rem := idx % (T.Q * T.A)
      encodeRatRep (ratRepMul (ratToRatRep L)
        (tableDataCost (T.X, T.Q, T.A, rs) x (rem / T.A) (rem % T.A)))) =
      ((List.finRange Ts.X).map fun x => ((List.finRange Ts.Q).map fun q =>
        (List.finRange Ts.A).map fun a => encodeRat (Ts.c x q a)).foldr (· ++ ·) []).foldr
        (· ++ ·) [] := by
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hlen]; rfl)
      (fun idx h1 h2 => ?_)
    rw [List.length_map, List.length_range] at h1
    have hQA_pos : 0 < T.Q * T.A := Nat.mul_pos T.hQ T.hA
    let x := idx / (T.Q * T.A); let rem := idx % (T.Q * T.A)
    let q := rem / T.A; let a := rem % T.A
    have hx : x < T.X := Nat.div_lt_of_lt_mul (by rw [← Nat.mul_assoc]; exact h1)
    have hq : q < T.Q := Nat.div_lt_of_lt_mul (Nat.mod_lt _ hQA_pos)
    have ha : a < T.A := Nat.mod_lt _ T.hA
    have hidx : (x * Ts.Q + q) * Ts.A + a = idx := by
      have h1' := Nat.div_add_mod idx (T.Q * T.A); have h2' := Nat.div_add_mod rem T.A
      dsimp [Ts, scaleLossTable, x, rem, q, a] at *; nlinarith
    have hget := encodeLossTable_entries_get Ts ⟨x, hx⟩ ⟨q, hq⟩ ⟨a, ha⟩
    rw [hidx, ← List.getElem?_eq_getElem h2] at hget
    rw [Option.some.inj hget.symm]
    simp only [List.getElem_map, List.getElem_range]
    rw [← encodeRat_ratRepToRat_of_canonical (ratRepCanonical_mul _ _)]
    congr 1
    rw [ratRepToRat_mul, ratRepToRat_ratToRatRep, hcost ⟨x, hx⟩ ⟨q, hq⟩ ⟨a, ha⟩]
  unfold encodeLossTable; rw [hL_eq]; rfl

/-- Boundary note: when off-diagonal zero costs are permitted (stepping outside `M_{L,H}^{metr}`),
    linearly scaling a general binary table by `L` reduces budget `D ∈ (0, 1)` to `L * D < L` while
    preserving fixed-cutpoint `Σ⁰₁`-hardness directly from `hS : BCVIIPromise C`. -/
theorem nonmetric_zero_offdiag_fixed_cut_hard_note (C : ComputableModel) (hS : BCVIIPromise C)
    (L D r0 : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) (hD0 : 0 < D) (hD1 : D < 1) (hr0 : 0 < r0) :
    L * D < L ∧
    ManyOneReducible C C.Halts
      (fun e => R_J (scaleLossTable L hL0.le hL1
        (permTestToLossTable (hS.compile e) D r0 (condStrictRt hS D r0 e)))
        (L * D) (mul_nonneg hL0.le hD0.le) < (r0 : ℝ)) ∧
    (∀ hSm : BCVIIPromise mathlibComputableModel,
      ManyOneReducible mathlibComputableModel mathlibComputableModel.Halts
        (LossTableFixedLt (L * D) r0 (mul_nonneg hL0.le hD0.le))) := by
  have hLD_lt : L * D < L := by nlinarith
  refine ⟨hLD_lt, ?_, ?_⟩
  · obtain ⟨f, hf_comp, hf_spec⟩ := strict_cut_Sigma01_hard_cond C hS D r0 hD0 hD1 hr0
    refine ⟨f, hf_comp, fun e => ?_⟩
    rw [hf_spec e, scaleLossTable_R_J L D hL0 hL1 hD0.le]
  · intro hSm
    obtain ⟨f, hf_comp, hf_spec⟩ := strict_cut_Sigma01_hard_mathlib_cond hSm D r0 hD0 hD1 hr0
    refine ⟨fun e => scaleLossTableCode (ratToRatRep L) (f e),
      (primrec_scaleLossTableCode (ratToRatRep L)).to_comp.comp hf_comp, fun e => ?_⟩
    rw [hf_spec e]
    constructor
    · rintro ⟨T, hT, hlt⟩
      refine ⟨scaleLossTable L hL0.le hL1 T, ?_, ?_⟩
      · rw [← hT]; exact (scaleLossTableCode_eq L hL0.le hL1 T).symm
      · rwa [scaleLossTable_R_J L D hL0 hL1 hD0.le]
    · rintro ⟨Ts, hTs, hlt⟩
      have hdec : (decodeLossTableData (f e)).isSome = true := by
        by_cases hnone : decodeLossTableData (f e) = none
        · have h0 : scaleLossTableCode (ratToRatRep L) (f e) = 0 := by
            dsimp [scaleLossTableCode]; rw [hnone]
          have henc0 : encodeLossTable Ts = 0 := hTs.trans h0
          exfalso
          unfold encodeLossTable at henc0
          have hpair0 : Nat.pair 0 0 = 0 := rfl
          rw [← hpair0, Nat.pair_eq_pair] at henc0
          exact Ts.hX.ne' henc0.1
        · exact Option.isSome_iff_ne_none.mpr hnone
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hdec
      obtain ⟨T, hTeq, _⟩ := decodeLossTableData_some_imp _ d hd
      have hTs_eq : Ts = scaleLossTable L hL0.le hL1 T := by
        apply encodeLossTable_injective
        rw [hTs, hTeq, scaleLossTableCode_eq L hL0.le hL1 T]
      rw [hTs_eq, scaleLossTable_R_J L D hL0 hL1 hD0.le] at hlt
      exact ⟨T, hTeq.symm, hlt⟩

def witnessK2 : LossTable where
  X := 2; Q := 1; A := 2; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x _ a => if x.1 = a.1 then 0 else 1
  h_bounds := fun x _ a => by split_ifs <;> norm_num
  h_row_min := fun x _ => ⟨⟨x.1, x.2⟩, by simp⟩

def witnessK3 : LossTable where
  X := 3; Q := 1; A := 3; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x _ a => if x.1 = a.1 then 0 else 1
  h_bounds := fun x _ a => by split_ifs <;> norm_num
  h_row_min := fun x _ => ⟨⟨x.1, x.2⟩, by simp⟩

def witnessC4TwoQ : LossTable where
  X := 4; Q := 2; A := 2; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x q a => if (if q.1 = 0 then x.1 / 2 else x.1 % 2) = a.1 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun x q => ⟨⟨if q.1 = 0 then x.1 / 2 else x.1 % 2, by
    have hx := x.2; split_ifs <;> omega⟩, by simp⟩

def witnessRhoEasy : LossTable where
  X := 8; Q := 1; A := 2; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun _ _ a => if a.1 = 0 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun _ _ => ⟨0, by simp⟩

def witnessRhoHard : LossTable where
  X := 8; Q := 1; A := 8; hX := by norm_num; hQ := by norm_num; hA := by norm_num
  c := fun x _ a => if x.1 = a.1 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun x _ => ⟨⟨x.1, x.2⟩, by simp⟩

/-- Exact rational regression witness suite verifying `k2`, `k3`, `c4_two_q` two-scale metrics,
    `(21.5)` midpoint identities, Gate-2 ceiling-slack regression at
    `L_scale = 20, K = 2, M1 = 2, b_U = 979/1000`, and 8-letter separation witness. -/
theorem witness_check_cutpoint_separation :
    let Tk2 := buildTwoScaleMetric witnessK2 (fun _ _ _ => by
      dsimp [witnessK2]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    let Tk3 := buildTwoScaleMetric witnessK3 (fun _ _ _ => by
      dsimp [witnessK3]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    let Tc4 := buildTwoScaleMetric witnessC4TwoQ (fun _ _ _ => by
      dsimp [witnessC4TwoQ]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    (InMetricClassLH (1 / 3) (1 / 2) Tk2 ∧ Tk2.X = 12) ∧
    (InMetricClassLH (1 / 3) (1 / 2) Tk3 ∧ Tk3.X = 18) ∧
    (InMetricClassLH (1 / 3) (1 / 2) Tc4 ∧ Tc4.X = 20) ∧
    (step2Deficit 10 (1 / 10) (19 / 180) + (1 / 4) * (step2Deficit 10 (1 / 10) (19 / 180)) ^ 2 -
        step2Linear 10 (1 / 10) (1 / 4) (19 / 180) = 1 / 64 ∧
      step2Linear 10 (1 / 10) (1 / 4) (1 / 9) = -(1 / 64)) ∧
    (0 ≤ phiExpr 2 3 (1 / 2) (1 / 20) (1 / 20) (979 / 1000) (1 / 10) (1 / 100) (1 / 5) (2 / 5) ∧
      phiExpr 2 3 (1 / 2) (1 / 20) (1 / 20) (979 / 1000) (1 / 10) (1 / 100) (1 / 5) (2 / 5) =
        92969 / 200000 ∧
      (0 : ℝ) ≤ (979 / 1000 : ℝ) + (1 / 100 : ℝ) ∧
      (0 : ℝ) ≤ (979 / 1000 : ℝ) * (1 / 10 : ℝ) + (1 / 100 : ℝ)) ∧
    (let Te := buildTwoScaleMetric witnessRhoEasy (fun _ _ _ => by
        dsimp [witnessRhoEasy]; split_ifs <;> simp) (2 / 5) (3 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
      let Th := buildTwoScaleMetric witnessRhoHard (fun _ _ _ => by
        dsimp [witnessRhoHard]; split_ifs <;> simp) (2 / 5) (3 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
      InMetricClassLH (2 / 5) (3 / 5) Te ∧ InMetricClassLH (2 / 5) (3 / 5) Th ∧
      R_J Te.toLossTable (2 / 5) (by norm_num) ≤ 2 ∧
      (1 - (1 / 4 : ℝ) / (2 / 5 : ℝ)) * log2 (Th.X : ℝ) - 1 ≤
        R_J Th.toLossTable (1 / 4) (by norm_num)) := by
  intro Tk2 Tk3 Tc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := two_scale_metric_is_InMetricClassLH witnessK2 (fun _ _ _ => by
      dsimp [witnessK2]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    exact ⟨h.1, by dsimp [Tk2, buildTwoScaleMetric, witnessK2]; rfl⟩
  · have h := two_scale_metric_is_InMetricClassLH witnessK3 (fun _ _ _ => by
      dsimp [witnessK3]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    exact ⟨h.1, by dsimp [Tk3, buildTwoScaleMetric, witnessK3]; rfl⟩
  · have h := two_scale_metric_is_InMetricClassLH witnessC4TwoQ (fun _ _ _ => by
      dsimp [witnessC4TwoQ]; split_ifs <;> simp) (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    exact ⟨h.1, by dsimp [Tc4, buildTwoScaleMetric, witnessC4TwoQ]; rfl⟩
  · constructor
    · rw [(step2_exact_quadratic_identity_21_5 10 (1 / 10) (1 / 4) (19 / 180) (by norm_num)).1]
      unfold step2Deficit; norm_num
    · exact (step2_exact_quadratic_identity_21_5 10 (1 / 10) (1 / 4) 0
        (by norm_num)).2.2.1 (by norm_num)
  · have hphi := step5_caseB_phi_nonneg_symbolic 2 3 (1 / 2) (1 / 20) (1 / 20)
      (979 / 1000) (1 / 10) (1 / 100) (1 / 5) (2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have heval : phiExpr 2 3 (1 / 2) (1 / 20) (1 / 20) (979 / 1000) (1 / 10) (1 / 100) (1 / 5)
        (2 / 5) = 92969 / 200000 := by
      unfold phiExpr; norm_num
    exact ⟨hphi, heval, by norm_num, by norm_num⟩
  · intro Te Th
    have he := two_scale_metric_is_InMetricClassLH witnessRhoEasy (fun _ _ _ => by
      dsimp [witnessRhoEasy]; split_ifs <;> simp) (2 / 5) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    have hh := two_scale_metric_is_InMetricClassLH witnessRhoHard (fun _ _ _ => by
      dsimp [witnessRhoHard]; split_ifs <;> simp) (2 / 5) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
    have hTe_mode2 := two_scale_mode2_R_J_le witnessRhoEasy (fun _ _ _ => by
      dsimp [witnessRhoEasy]; split_ifs <;> simp) (2 / 5) (3 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 (by norm_num) (by norm_num)
      0 (by norm_num) le_rfl
    have hRho0 : R_J witnessRhoEasy 0 (by norm_num) = 0 := by
      have hfeas : HasJCoverSize witnessRhoEasy 1 0 1 := by
        refine ⟨le_rfl, fun _ => Finset.univ, fun _ => ⟨0, Finset.mem_univ _⟩, fun _ =>
          ⟨fun _ _ => diracSimplex witnessRhoEasy.hA 0, fun x _ q => ?_⟩⟩
        simp [witnessRhoEasy, diracSimplex]
      have hKJ1 : K_J witnessRhoEasy 1 0 (by norm_num) = 1 :=
        le_antisymm (Nat.find_min' (exists_exact_J_cover witnessRhoEasy 1 0 (by norm_num))
          ⟨Nat.one_le_pow 1 witnessRhoEasy.X witnessRhoEasy.hX, hfeas⟩)
          (K_J_ge_one _ _ _ _)
      have hVb0 : V_b witnessRhoEasy 1 0 (by norm_num) = 0 := by
        unfold V_b; rw [hKJ1]; simp
      have hRb0 : R_b witnessRhoEasy 1 0 (by norm_num) = 0 := by
        unfold R_b; rw [hVb0]; simp
      have hge0 : 0 ≤ R_J witnessRhoEasy 0 (by norm_num) := by
        unfold R_J
        refine le_csInf ⟨0, 1, hRb0⟩ ?_
        rintro v ⟨b, rfl⟩
        unfold R_b V_b
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ _ _ _)) (by positivity)
      have hle0 : R_J witnessRhoEasy 0 (by norm_num) ≤ 0 := by
        unfold R_J; exact csInf_le ⟨0, by
          rintro v ⟨b, rfl⟩; unfold R_b V_b
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one _ _ _ _)) (by positivity)⟩
          ⟨1, hRb0⟩
      exact le_antisymm hle0 hge0
    have hTe_ub : R_J Te.toLossTable (2 / 5) (by norm_num) ≤ 2 := by
      have h3 : R_J Te.toLossTable ((2 / 5 : ℚ) + (3 / 5 - 2 / 5) * 0) (by norm_num) ≤
          log2 ((2 : ℕ) : ℝ) + R_J witnessRhoEasy 0 (by norm_num) := hTe_mode2
      rw [hRho0, add_zero, Nat.cast_ofNat, log2_two] at h3
      have h3' : R_J Te.toLossTable ((2 / 5 : ℚ) + (3 / 5 - 2 / 5) * 0) (by norm_num) ≤ 2 :=
        le_trans h3 (by norm_num)
      convert h3' using 2
      norm_num
    have hTh_lb := one_price_lower_bound_below_L Th (2 / 5) (3 / 5) hh.1 (1 / 4)
      (by norm_num) (by norm_num)
    exact ⟨he.1, hh.1, hTe_ub, hTh_lb.1⟩

end ExplicitExcludedBoundariesAndWitnesses

end UMT2
