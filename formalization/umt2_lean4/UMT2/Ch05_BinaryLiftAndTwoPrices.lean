/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch03_HypergraphAndNonAdditivity
public import UMT2.Ch05_P1_BinaryLift
public import UMT2.Ch05_P2_TwoActionAnd100x30x3
public import UMT2.Ch05_P3_Witness50x18x2
public import UMT2.Ch05_P4_ScaledGuardAndCriticalScale

/-!
# UMT-2 Chapter 5: Binary Lifts, Two-Price `50 × 18 × 2` Witness & Scaled Guard `T_s`

Umbrella module aggregating `Ch05_P1`..`Ch05_P4` and exposing the 9 `#print axioms` targets.
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Exported Theorem Wrappers (`#print axioms` Targets) -/

/-- Sharp balanced size test `(19.2a)` (§19.1). -/
theorem sharp_balanced_size_test (K L S : ℕ) (hK : 0 < K) (hL : 0 < L) (hS : 0 < S) :
    (2 ^ S ≤ L → (K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K) ∧
    (((K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K) ↔ ∀ (m : ℕ), m ≤ K * L →
        ∀ (p : Fin (K * L) → ℝ), IsProbDist p → ∀ (C : Finset (Fin (K * L))), C.card = m →
            (∑ u ∈ C, p u) - 1 + ((Nat.choose (K * L - m) L : ℝ) / (Nat.choose (K * L) L : ℝ)) ≤
              klDiv p (fun _ => 1 / ((K * L : ℕ) : ℝ)) / (S : ℝ)) :=
  sharp_balanced_size_test_core K L S hK hL hS

/-- Exact finite bipartite Hall discrepancy coupling `(19.2)` via Sion's minimax theorem. -/
theorem bipartite_hall_coupling {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Bool) (p : α → ℝ) (q : β → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q) (ε : ℝ)
    (hhall : ∀ C : Finset α,
      (∑ u ∈ C, p u) - (∑ r ∈ Finset.univ.filter (fun r => ∃ u ∈ C, E u r = true), q r) ≤ ε) :
    ∃ W : α → β → ℝ, (∀ u r, 0 ≤ W u r) ∧ (∀ u, ∑ r, W u r = p u) ∧ (∀ r, ∑ u, W u r = q r) ∧
      (∑ u : α, ∑ r : β, (if E u r = true then 0 else W u r)) ≤ ε :=
  bipartite_hall_coupling_core E p q hp hq ε hhall

/-- Exact equality `V_b (binaryLiftTable T S) b s = V_b T b s` on `0 ≤ s ≤ S`. -/
theorem binaryLift_V_b_eq_on_interval (T : LossTable) (S : ℕ) (hS : 0 < S)
    (b : ℕ+) {s : ℝ} (hs0 : 0 ≤ s) (hsS : s ≤ S) :
    V_b (binaryLiftTable T S) b s = V_b T b s :=
  binaryLift_V_b_eq_on_interval_core T S hS b hs0 hsS

/-- Exact Theorem Y (§19.1–19.2): binary lift pullback and rate/moment preservation. -/
theorem binary_lift_pullback_moment_ineq (T : LossTable) (S : ℕ) (d0 : ℚ)
    (hS : 0 < S) (hd0 : 0 < d0) (hSd0 : log2 (T.X : ℝ) ≤ (S : ℝ) * (d0 : ℝ)) :
    let T' := binaryLiftTable T S; let N := commonDenom T * 2 ^ S
    (∀ x q a, T'.c x q a = 0 ∨ T'.c x q a = 1) ∧
    (∀ (b : ℕ+) (l' : Word T'.X b.1 → ℝ), IsUpperVector T' b l' →
      ∀ s : ℝ, 0 < s → s ≤ S → IsUpperVector T b (fun x => -s⁻¹ * log2 (((1 / (N : ℝ)) ^ b.1) *
          ∑ u : Word N b.1, (2 : ℝ) ^ (-s * l' (fun i => finProdEquiv T.X N (x i, u i)))))) ∧
    (∀ (b : ℕ+) (s : ℝ), 0 ≤ s → V_b T b s ≤ V_b T' b s) ∧
    (∀ (b : ℕ+) (s : ℝ), 0 ≤ s → s ≤ S → V_b T' b s = V_b T b s) ∧
    (∀ (D : ℚ) (hDd0 : d0 ≤ D) (_ : D ≤ 1), let hD0 : 0 ≤ D := le_trans hd0.le hDd0
      (∀ b : ℕ+, R_b T' b D = R_b T b D) ∧
      R_J T' D hD0 = R_J T D hD0 ∧
      R_C T' D hD0 = R_C T D hD0 ∧
      R_L T' D hD0 = R_L T D hD0) :=
  binary_lift_pullback_moment_ineq_core T S d0 hS hd0 hSd0

/-- Every binary-loss table (`c ∈ {0, 1}`) with at most two actions is additive (`R_J = R_C`). -/
theorem two_action_binary_always_additive (T : LossTable) (hA : T.A ≤ 2)
    (hbin : ∀ x q a, T.c x q a = 0 ∨ T.c x q a = 1) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    R_J T D hD0 = R_C T D hD0 :=
  two_action_binary_always_additive_core T hA hbin D hD0 hD1

/-- Direct `100 × 30 × 3` binary gap witness (§19.5). -/
theorem witness_100x30x3_gap : (∀ x q a, table100.c x q a = 0 ∨ table100.c x q a = 1) ∧
    (∀ s : ℝ, 0 ≤ s → (2 : ℝ) ^ (s / 3) * V_b table100 1 s =
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3))))) ∧
    (∀ s : ℝ, 0 ≤ s → max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2) ≤
        ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b table100 2 s) ∧
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J table100 (1 / 3) h13 ≤ R_b table100 2 (1 / 3) / 2 ∧
     R_b table100 2 (1 / 3) / 2 < log2 (185 / 84) ∧ log2 (185 / 84) < R_C table100 (1 / 3) h13) ∧
    (∀ (D : ℚ) (hD_lo : 17 / 1000 ≤ D), D < 28 / 75 →
      let hD0 : 0 ≤ D := by linarith [hD_lo]
      R_J table100 D hD0 ≤ R_b table100 2 D / 2 ∧ R_b table100 2 D / 2 < R_C table100 D hD0) :=
  witness_100x30x3_gap_core

/-- Two-price `50 × 18 × 2` witness theorem (§19.6). -/
theorem witness_50x18x2_two_prices :
    (∀ x q a, table50.c x q a = 0 ∨ table50.c x q a = 1 / 2 ∨ table50.c x q a = 1) ∧
    (∀ s : ℝ, 0 ≤ s → (2 : ℝ) ^ (s / 3) * V_b table50 1 s =
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3))))) ∧
    (∀ s : ℝ, 0 ≤ s → V_b table50 1 s = V_b table100 1 s) ∧
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J table50 (1 / 3) h13 ≤ R_b table50 2 (1 / 3) / 2 ∧
     R_b table50 2 (1 / 3) / 2 < log2 (185 / 84) ∧ log2 (185 / 84) < R_C table50 (1 / 3) h13) ∧
    (∀ (D : ℚ) (hD_lo : 17 / 1000 ≤ D), D < 28 / 75 →
      let hD0 : 0 ≤ D := by linarith [hD_lo]
      R_J table50 D hD0 ≤ R_b table50 2 D / 2 ∧ R_b table50 2 D / 2 < R_C table50 D hD0) ∧
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J table50OnePrice (1 / 3) h13 = R_C table50OnePrice (1 / 3) h13 ∧
     R_C table50OnePrice (1 / 3) h13 = (1 / 3 : ℝ) * log2 24) :=
  witness_50x18x2_two_prices_core

/-- Restricted minimality (§19.6) of `50 × 18 × 2`. -/
theorem restricted_minimality_50x18x2 :
    let curveBmp : ℕ → ℕ → ℝ → ℝ := fun m p z =>
      (2 * (p : ℝ) * z + (5 * (m : ℝ) - 2 * (p : ℝ)) / z ^ 2) / (5 * (m : ℝ))
    (∀ z : ℝ, z ≠ 0 → 25 * z ^ 2 * (curveF z - curveA z ^ 2) = (z - 1) * (z - 11)) ∧
    (∀ (m p : ℕ) (z : ℝ), 0 < m → z ≠ 0 → 5 * (m : ℝ) * z ^ 2 * (curveBmp m p z - curveA z) =
        (z - 1) * (2 * (p : ℝ) * z ^ 2 + (2 * (p : ℝ) - 2 * (m : ℝ)) * z +
          (2 * (p : ℝ) - 5 * (m : ℝ)))) ∧
    (∀ m p : ℕ, 0 < m → (curveBmp m p 11 < curveA 11 ↔ 266 * p < 27 * m)) ∧
    (∀ (m p : ℕ) (z : ℝ), ((p = 1 ∧ 0 < m ∧ m ≤ 9) ∨ (p = 2 ∧ 0 < m ∧ m ≤ 19)) →
      11 ≤ z → curveF z ≤ max (curveA z ^ 2) (curveBmp m p z ^ 2)) ∧
    (∀ 𝒜 : Finset (Finset (Fin 4)), (∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ≠ T → ¬ S ⊆ T) → 𝒜.card ≤ 6 ∧ 6 < 10) :=
  restricted_minimality_50x18x2_core

/-- Unconditional `1/2` error threshold for the critical scale `sCrit` (§21.3). -/
theorem critical_scale_half_error_threshold :
    (∀ (L H : ℚ) (T : MetricLossTable), InMetricClassLH L H T → ∀ p : Fin T.X → ℝ, IsProbDist p →
      (L : ℝ) * (1 - finMax T.hX p) ≤ g T.toLossTable p ∧ g T.toLossTable p ≤ gHat T.toLossTable p ∧
      gHat T.toLossTable p ≤ (H : ℝ) * (1 - finMax T.hX p)) ∧
    (∀ (L H : ℚ) (T : MetricLossTable), InMetricClassLH L H T →
      ∀ (D : ℚ) (hD0 : 0 ≤ D), 0 < D → D ≤ 1 → (R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0 →
        (L : ℝ) / (H : ℝ) < sCrit T.toLossTable D hD0) ∧
      (R_J T.toLossTable D hD0 = R_C T.toLossTable D hD0 → sCrit T.toLossTable D hD0 = 0)) ∧
    (∀ (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D), 0 < D → D ≤ 1 →
      |sCrit T D hD0 - (1 / 2 : ℝ)| ≤ 1 / 2) ∧
    (∀ (D : ℚ) (hDp : 0 < D), D < 1 → ∀ (e : ℝ), 0 ≤ e → e < 1 / 2 →
      ∃ (L H : ℚ), 0 < L ∧ L < D ∧ D < H ∧ H ≤ 2 * L ∧ H ≤ 1 ∧ 2 * e < (L : ℝ) / (H : ℝ) ∧
        (let hD0 : 0 ≤ D := hDp.le; ∃ T_add T_sep : MetricLossTable,
           InMetricClassLH L H T_add ∧ InMetricClassLH L H T_sep ∧
           sCrit T_add.toLossTable D hD0 = 0 ∧ (L : ℝ) / (H : ℝ) < sCrit T_sep.toLossTable D hD0)) ∧
    (∀ (L H D : ℚ) (hD0 : 0 ≤ D), 0 < D → D ≤ 1 → ∀ (T : MetricLossTable), InMetricClassLH L H T →
      ∀ (y : ℝ) (e : ℝ), 0 ≤ e → 2 * e < (L : ℝ) / (H : ℝ) →
        |y - sCrit T.toLossTable D hD0| ≤ e →
        ((L : ℝ) / (2 * (H : ℝ)) < y ↔ R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0)) :=
  critical_scale_half_error_threshold_core

end UMT2
