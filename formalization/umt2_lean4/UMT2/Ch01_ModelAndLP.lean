/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import UMT2.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.Sion
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Field
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# UMT-2 Chapter 1: Model, Operational Rates, Minimax LP Duality, Concavity & Fekete Formulation

Unconditional formalization of the finite-alphabet worst-case rate-budget model (`J`, `C`, `L`):
1. `rowNormalize_bounds_and_zero_ch01` and positive-scaling invariance.
2. `trivial_exact_cover`: `1 ≤ K_T(n, D) ≤ |X|^n` for `T ∈ {J, C, L}`.
3. `K_submultiplicative`: concatenation submultiplicativity for `K_J`, `K_C`, `K_L`.
4. `rate_ordering_and_fekete`: `0 ≤ R_J ≤ R_C ≤ R_L ≤ log2 |X|` and Fekete's asymptotic limit.
5. `R_J_convex_and_nonincreasing` and rational time-sharing convexity `R_J_time_sharing_convex`.
6. `zero_rate_iff_one_letter_LP` (Theorem C, §8.1).
7. `budget_one_zero_rate` and `budget_zero_fractional_cover` (`R_J(0) = R_C(0) = R_L(0) =
    log2 t(F_0)`).
8. `operational_bridge_R_C_eq_R_L_eq_R_1` (`(8.2)` operational bridge via `(1.3)` duality,
   type covering, data-processing converse, and causal chain-rule converse).
9. `concave_g_implies_additivity` (§1.2, §8.4).
10. `posterior_risk_1_2` (`(1.2)` minimax exchange for `J` and `L`).
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 1: Normalization, Trivial Cover, Submultiplicativity & Fekete / Convexity -/

section BasicRateProperties

/-- Re-export of row-min normalization bounds and zero-loss row minimum property. -/
theorem rowNormalize_bounds_and_zero_ch01 (T : RawLossTable) (M : ℚ) (hM_pos : 0 < M)
    (hM_bound : ∀ x q a, T.c x q a - rowMin T x q ≤ M) :
    let T' := rowNormalize T M hM_pos hM_bound
    (∀ x q a, 0 ≤ T'.c x q a ∧ T'.c x q a ≤ 1) ∧ (∀ x q, ∃ a, T'.c x q a = 0) :=
  rowNormalize_bounds_and_zero T M hM_pos hM_bound

private lemma rowMin_scale (T : RawLossTable) (α : ℚ) (hα : 0 < α)
    (x : Fin T.X) (q : Fin T.Q) :
    let Tα : RawLossTable :=
      { X := T.X
        Q := T.Q
        A := T.A
        hX := T.hX
        hQ := T.hQ
        hA := T.hA
        c := fun x' q' a' => α * T.c x' q' a'
        h_nonneg := fun x' q' a' => mul_nonneg hα.le (T.h_nonneg x' q' a') }
    rowMin Tα x q = α * rowMin T x q := by
  intro Tα
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := exists_action_eq_rowMin T x q
    calc
      rowMin Tα x q ≤ Tα.c x q a := rowMin_le Tα x q a
      _ = α * rowMin T x q := by simp [Tα, ha]
  · refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
    exact mul_le_mul_of_nonneg_left (rowMin_le T x q a) hα.le

/-- Positive uniform scaling of raw costs and scale `M` leaves `rowNormalize` unchanged. -/
theorem rowNormalize_scale_invariant (T : RawLossTable) (M α : ℚ) (hM_pos : 0 < M)
    (hα : 0 < α) (hM_bound : ∀ x q a, T.c x q a - rowMin T x q ≤ M) :
    let Tα : RawLossTable :=
      { X := T.X
        Q := T.Q
        A := T.A
        hX := T.hX
        hQ := T.hQ
        hA := T.hA
        c := fun x q a => α * T.c x q a
        h_nonneg := fun x q a => mul_nonneg hα.le (T.h_nonneg x q a) }
    have hMα_bound : ∀ x q a, Tα.c x q a - rowMin Tα x q ≤ α * M := by
      intro x q a
      rw [rowMin_scale T α hα x q]
      dsimp [Tα]
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hM_bound x q a) hα.le
    (rowNormalize Tα (α * M) (mul_pos hα hM_pos) hMα_bound).c =
      (rowNormalize T M hM_pos hM_bound).c := by
  intro Tα hMα_bound
  funext x q a
  dsimp [rowNormalize]
  rw [rowMin_scale T α hα x q]
  dsimp [Tα]
  have hα0 : α ≠ 0 := hα.ne'
  have hM0 : M ≠ 0 := hM_pos.ne'
  field [hα0, hM0]

/-- Trivial exact transmission bounds `1 ≤ K_T(b, D) ≤ |X|^b` for `T ∈ {J, C, L}`. -/
theorem trivial_exact_cover (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    (1 ≤ K_J T b D hD ∧ K_J T b D hD ≤ T.X ^ b.1) ∧
    (1 ≤ K_C T b D hD ∧ K_C T b D hD ≤ T.X ^ b.1) ∧
    (1 ≤ K_L T b D hD ∧ K_L T b D hD ≤ T.X ^ b.1) := by
  have hL := K_L_le_pow T b D hD
  have hCL := K_C_le_K_L T b D hD
  have hJC := K_J_le_K_C T b D hD
  exact ⟨⟨K_J_ge_one T b D hD, le_trans hJC (le_trans hCL hL)⟩,
    ⟨K_C_ge_one T b D hD, le_trans hCL hL⟩, ⟨K_L_ge_one T b D hD, hL⟩⟩

private lemma pnat_add_val (a b : ℕ+) : (a + b).1 = a.1 + b.1 := rfl
private lemma pnat_mul_val (a b : ℕ+) : (a * b).1 = a.1 * b.1 := rfl
private lemma pnat_one_val : ((1 : ℕ+).1) = 1 := rfl
private lemma fin_pnat_one_eq_zero (i : Fin (1 : ℕ+).1) : i = ⟨0, (1 : ℕ+).2⟩ :=
  Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq i.2 pnat_one_val))

private lemma fin_pnat_add_sum (a b : ℕ+) (f : Fin (a + b).1 → ℝ) :
    ∑ i : Fin (a + b).1, f i =
      (∑ i : Fin a.1,
          f ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩) +
      (∑ j : Fin b.1, f ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩) := by
  let e : Fin (a.1 + b.1) ≃ Fin (a + b).1 :=
    { toFun := fun i => ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pnat_add_val a b).symm⟩
      invFun := fun i => ⟨i.1, Nat.lt_of_lt_of_eq i.2 (pnat_add_val a b)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl), Fin.sum_univ_add]
  rfl

private def wordPrefix {X : ℕ} (a b : ℕ+) (u : Word X (a + b).1) : Word X a.1 :=
  fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩

private def wordSuffix {X : ℕ} (a b : ℕ+) (u : Word X (a + b).1) : Word X b.1 :=
  fun j => u ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩

private lemma avg_budget_nonneg {a b : ℕ+} {D₁ D₂ : ℚ} (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) :
    0 ≤ ((a.1 : ℚ) * D₁ + (b.1 : ℚ) * D₂) / ((a + b).1 : ℚ) := by
  refine div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h1)
    (mul_nonneg (Nat.cast_nonneg _) h2)) (Nat.cast_nonneg _)

private lemma concat_budget_sum {a b : ℕ+} (D₁ D₂ : ℚ) :
    ((a + b).1 : ℝ) * ((((a.1 : ℚ) * D₁ + (b.1 : ℚ) * D₂) / ((a + b).1 : ℚ) : ℚ) : ℝ) =
      (a.1 : ℝ) * (D₁ : ℝ) + (b.1 : ℝ) * (D₂ : ℝ) := by
  have hpos : (0 : ℚ) < ((a + b).1 : ℚ) := Nat.cast_pos.mpr (a + b).2
  push_cast
  have hposR : ((a.1 : ℝ) + (b.1 : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (a.1 : ℝ) + (b.1 : ℝ) := by
      exact_mod_cast (by rw [← pnat_add_val]; exact (a + b).2)
    exact this.ne'
  rw [pnat_add_val]
  push_cast
  field_simp [hposR]

/-- Concatenation of two `J`-feasible covers with budgets `D₁`, `D₂`. -/
lemma hasJCoverSize_concat (T : LossTable) (a b : ℕ+) (D₁ D₂ : ℚ) {K₁ K₂ : ℕ}
    (h1 : HasJCoverSize T a D₁ K₁) (h2 : HasJCoverSize T b D₂ K₂) :
    HasJCoverSize T (a + b) (((a.1 : ℚ) * D₁ + (b.1 : ℚ) * D₂) / ((a + b).1 : ℚ)) (K₁ * K₂) := by
  classical
  rcases h1 with ⟨hK1, cov1, hcov1, hfeas1⟩
  rcases h2 with ⟨hK2, cov2, hcov2, hfeas2⟩
  let D' : ℚ := ((a.1 : ℚ) * D₁ + (b.1 : ℚ) * D₂) / ((a + b).1 : ℚ)
  refine ⟨Nat.mul_pos hK1 hK2, fun k =>
    let p := finProdFinEquiv.symm k
    Finset.univ.filter (fun u : Word T.X (a + b).1 =>
      wordPrefix a b u ∈ cov1 p.1 ∧ wordSuffix a b u ∈ cov2 p.2), ?_, ?_⟩
  · intro u
    obtain ⟨k1, hk1⟩ := hcov1 (wordPrefix a b u)
    obtain ⟨k2, hk2⟩ := hcov2 (wordSuffix a b u)
    refine ⟨finProdFinEquiv (k1, k2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [Equiv.symm_apply_apply] using And.intro hk1 hk2
  · intro k
    let p := finProdFinEquiv.symm k
    obtain ⟨dec1, hdec1⟩ := hfeas1 p.1
    obtain ⟨dec2, hdec2⟩ := hfeas2 p.2
    let dec : JDecoder T (a + b).1 := fun q i =>
      if hi : i.1 < a.1 then
        dec1 (fun t =>
            q ⟨t.1, Nat.lt_of_lt_of_le t.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
          ⟨i.1, hi⟩
      else
        dec2 (fun t => q ⟨a.1 + t.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left t.2 a.1⟩)
          ⟨i.1 - a.1, by
            have hi2 : i.1 < a.1 + b.1 := by rw [← pnat_add_val]; exact i.2
            omega⟩
    refine ⟨dec, fun u hu q => ?_⟩
    have hu' := (Finset.mem_filter.mp hu).2
    have h1_bound := hdec1 (wordPrefix a b u) hu'.1
      (fun t => q ⟨t.1, Nat.lt_of_lt_of_le t.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
    have h2_bound := hdec2 (wordSuffix a b u) hu'.2
      (fun t => q ⟨a.1 + t.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left t.2 a.1⟩)
    rw [fin_pnat_add_sum a b]
    have hleft :
        ∑ i : Fin a.1, ∑ act : Fin T.A,
          (dec q ⟨i.1,
              Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩).probs act
                  *
            (T.c (u ⟨i.1,
                Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
              (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
                  act : ℝ) =
        ∑ i : Fin a.1, ∑ act : Fin T.A,
          (dec1 (fun t =>
              q ⟨t.1, Nat.lt_of_lt_of_le t.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
                  i).probs act *
            (T.c (wordPrefix a b u i)
              (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
                  act : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : i.1 < a.1 := i.2
      simp only [dec, wordPrefix, hi, ↓reduceDIte]
    have hright :
        ∑ j : Fin b.1, ∑ act : Fin T.A,
          (dec q ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩).probs act *
            (T.c (u ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩)
              (q ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩) act : ℝ) =
        ∑ j : Fin b.1, ∑ act : Fin T.A,
          (dec2 (fun t =>
              q ⟨a.1 + t.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left t.2 a.1⟩) j).probs act *
            (T.c (wordSuffix a b u j)
              (q ⟨a.1 + j.1,
                  by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩) act : ℝ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnot : ¬ (a.1 + j.1 < a.1) := by omega
      simp only [dec, wordSuffix, hnot, ↓reduceDIte]
      have hidx : (⟨a.1 + j.1 - a.1, by
            have hi2 : a.1 + j.1 < a.1 + b.1 := Nat.add_lt_add_left j.2 a.1
            omega⟩ : Fin b.1) = j := Fin.ext (Nat.add_sub_cancel_left a.1 j.1)
      rw [hidx]
    rw [hleft, hright, concat_budget_sum]
    exact add_le_add h1_bound h2_bound

private lemma cdecoder_congr_idx {T : LossTable} {b : ℕ} (dec : CDecoder T b)
    {m : ℕ} (hm : m < b) (j : Fin b) (hmj : m = j.1)
    (f : Fin (m + 1) → Fin T.Q) (g : Fin (j.1 + 1) → Fin T.Q)
    (hfg : ∀ t (ht : t < m + 1), f ⟨t, ht⟩ = g ⟨t, hmj ▸ ht⟩) :
    dec ⟨m, hm⟩ f = dec j g := by
  have hj_eq : (⟨m, hm⟩ : Fin b) = j := Fin.ext hmj
  cases hj_eq
  congr 1
  funext t
  exact hfg t.1 t.2

/-- Concatenation of two `C`-feasible covers with budgets `D₁`, `D₂`. -/
lemma hasCCoverSize_concat (T : LossTable) (a b : ℕ+) (D₁ D₂ : ℚ) {K₁ K₂ : ℕ}
    (h1 : HasCCoverSize T a D₁ K₁) (h2 : HasCCoverSize T b D₂ K₂) :
    HasCCoverSize T (a + b) (((a.1 : ℚ) * D₁ + (b.1 : ℚ) * D₂) / ((a + b).1 : ℚ)) (K₁ * K₂) := by
  classical
  rcases h1 with ⟨hK1, cov1, hcov1, hfeas1⟩
  rcases h2 with ⟨hK2, cov2, hcov2, hfeas2⟩
  refine ⟨Nat.mul_pos hK1 hK2, fun k =>
    let p := finProdFinEquiv.symm k
    Finset.univ.filter (fun u : Word T.X (a + b).1 =>
      wordPrefix a b u ∈ cov1 p.1 ∧ wordSuffix a b u ∈ cov2 p.2), ?_, ?_⟩
  · intro u
    obtain ⟨k1, hk1⟩ := hcov1 (wordPrefix a b u)
    obtain ⟨k2, hk2⟩ := hcov2 (wordSuffix a b u)
    refine ⟨finProdFinEquiv (k1, k2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [Equiv.symm_apply_apply] using And.intro hk1 hk2
  · intro k
    let p := finProdFinEquiv.symm k
    obtain ⟨dec1, hdec1⟩ := hfeas1 p.1
    obtain ⟨dec2, hdec2⟩ := hfeas2 p.2
    let dec : CDecoder T (a + b).1 := fun i hist =>
      if hi : i.1 < a.1 then
        dec1 ⟨i.1, hi⟩ hist
      else
        dec2 ⟨i.1 - a.1, by
            have hi2 : i.1 < a.1 + b.1 := by rw [← pnat_add_val]; exact i.2
            omega⟩
          (fun t => hist ⟨a.1 + t.1, by have ht : t.1 < i.1 - a.1 + 1 := t.2; omega⟩)
    refine ⟨dec, fun u hu q => ?_⟩
    have hu' := (Finset.mem_filter.mp hu).2
    have h1_bound := hdec1 (wordPrefix a b u) hu'.1
      (fun t => q ⟨t.1, Nat.lt_of_lt_of_le t.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
    have h2_bound := hdec2 (wordSuffix a b u) hu'.2
      (fun t => q ⟨a.1 + t.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left t.2 a.1⟩)
    rw [fin_pnat_add_sum a b]
    have hleft :
        ∑ i : Fin a.1, ∑ act : Fin T.A,
          (dec ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩
            (fun t => q ⟨t.1, Nat.lt_of_lt_of_le t.2 (le_trans (Nat.succ_le_of_lt i.2)
              (by rw [pnat_add_val]; exact Nat.le_add_right _ _))⟩)).probs act *
            (T.c (u ⟨i.1,
                Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
              (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
                  act : ℝ) =
        ∑ i : Fin a.1, ∑ act : Fin T.A,
          (dec1 i (fun t => q ⟨t.1, Nat.lt_of_lt_of_le t.2 (le_trans (Nat.succ_le_of_lt i.2)
            (by rw [pnat_add_val]; exact Nat.le_add_right _ _))⟩)).probs act *
            (T.c (wordPrefix a b u i)
              (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
                  act : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : i.1 < a.1 := i.2
      simp only [dec, wordPrefix, hi, ↓reduceDIte]
    have hright :
        ∑ j : Fin b.1, ∑ act : Fin T.A,
          (dec ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩
            (fun t => q ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.succ_le_of_lt
              (Nat.lt_of_lt_of_eq (Nat.add_lt_add_left j.2 a.1)
                (pnat_add_val a b).symm))⟩)).probs act *
            (T.c (u ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩)
              (q ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩) act : ℝ) =
        ∑ j : Fin b.1, ∑ act : Fin T.A,
          (dec2 j (fun t => q ⟨a.1 + t.1, by
            rw [pnat_add_val]
            exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le t.2 j.2) a.1⟩)).probs act *
            (T.c (wordSuffix a b u j)
              (q ⟨a.1 + j.1,
                  by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩) act : ℝ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnot : ¬ (a.1 + j.1 < a.1) := by omega
      simp only [dec, wordSuffix, hnot, ↓reduceDIte]
      have hdec_eq := cdecoder_congr_idx dec2 (m := a.1 + j.1 - a.1)
        (by rw [Nat.add_sub_cancel_left]; exact j.2)
        j (Nat.add_sub_cancel_left a.1 j.1)
        (fun t => q ⟨a.1 + t.1, by
          have ht : t.1 ≤ j.1 := Nat.le_of_lt_succ
            (Nat.lt_of_lt_of_eq t.2 (congrArg (· + 1) (Nat.add_sub_cancel_left a.1 j.1)))
          exact Nat.lt_of_lt_of_eq (Nat.add_lt_add_left (lt_of_le_of_lt ht j.2) a.1)
            (pnat_add_val a b).symm⟩)
        (fun t =>
            q ⟨a.1 + t.1,
                by rw [pnat_add_val]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le t.2 j.2) a.1⟩)
        (fun t _ => rfl)
      rw [hdec_eq]
    rw [hleft, hright, concat_budget_sum]
    exact add_le_add h1_bound h2_bound

/-- Concatenation of two `L`-feasible covers with budgets `D₁`, `D₂`. -/
lemma hasLCoverSize_concat (T : LossTable) (a b : ℕ+) (D₁ D₂ : ℚ) {K₁ K₂ : ℕ}
    (h1 : HasLCoverSize T a D₁ K₁) (h2 : HasLCoverSize T b D₂ K₂) :
    HasLCoverSize T (a + b) (((a.1 : ℚ) * D₁ + (b.1 : ℚ) * D₂) / ((a + b).1 : ℚ)) (K₁ * K₂) := by
  classical
  rcases h1 with ⟨hK1, cov1, hcov1, hfeas1⟩
  rcases h2 with ⟨hK2, cov2, hcov2, hfeas2⟩
  refine ⟨Nat.mul_pos hK1 hK2, fun k =>
    let p := finProdFinEquiv.symm k
    Finset.univ.filter (fun u : Word T.X (a + b).1 =>
      wordPrefix a b u ∈ cov1 p.1 ∧ wordSuffix a b u ∈ cov2 p.2), ?_, ?_⟩
  · intro u
    obtain ⟨k1, hk1⟩ := hcov1 (wordPrefix a b u)
    obtain ⟨k2, hk2⟩ := hcov2 (wordSuffix a b u)
    refine ⟨finProdFinEquiv (k1, k2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [Equiv.symm_apply_apply] using And.intro hk1 hk2
  · intro k
    let p := finProdFinEquiv.symm k
    obtain ⟨dec1, hdec1⟩ := hfeas1 p.1
    obtain ⟨dec2, hdec2⟩ := hfeas2 p.2
    let dec : LDecoder T (a + b).1 := fun i qi =>
      if hi : i.1 < a.1 then dec1 ⟨i.1, hi⟩ qi
      else dec2 ⟨i.1 - a.1, by
        have hi2 : i.1 < a.1 + b.1 := by rw [← pnat_add_val]; exact i.2
        omega⟩ qi
    refine ⟨dec, fun u hu q => ?_⟩
    have hu' := (Finset.mem_filter.mp hu).2
    have h1_bound := hdec1 (wordPrefix a b u) hu'.1
      (fun t => q ⟨t.1, Nat.lt_of_lt_of_le t.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
    have h2_bound := hdec2 (wordSuffix a b u) hu'.2
      (fun t => q ⟨a.1 + t.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left t.2 a.1⟩)
    rw [fin_pnat_add_sum a b]
    have hleft :
        ∑ i : Fin a.1, ∑ act : Fin T.A,
          (dec ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩
            (q ⟨i.1, Nat.lt_of_lt_of_le i.2
                (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)).probs act *
            (T.c (u ⟨i.1,
                Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
              (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
                  act : ℝ) =
        ∑ i : Fin a.1, ∑ act : Fin T.A,
          (dec1 i (q ⟨i.1,
              Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)).probs
                  act *
            (T.c (wordPrefix a b u i)
              (q ⟨i.1, Nat.lt_of_lt_of_le i.2 (by rw [pnat_add_val]; exact Nat.le_add_right _ _)⟩)
                  act : ℝ) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : i.1 < a.1 := i.2
      simp only [dec, wordPrefix, hi, ↓reduceDIte]
    have hright :
        ∑ j : Fin b.1, ∑ act : Fin T.A,
          (dec ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩
            (q ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩)).probs act *
            (T.c (u ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩)
              (q ⟨a.1 + j.1, by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩) act : ℝ) =
        ∑ j : Fin b.1, ∑ act : Fin T.A,
          (dec2 j (q ⟨a.1 + j.1,
              by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩)).probs act *
            (T.c (wordSuffix a b u j)
              (q ⟨a.1 + j.1,
                  by rw [pnat_add_val]; exact Nat.add_lt_add_left j.2 a.1⟩) act : ℝ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hnot : ¬ (a.1 + j.1 < a.1) := by omega
      simp only [dec, wordSuffix, hnot, ↓reduceDIte]
      have hidx : (⟨a.1 + j.1 - a.1, by
            have hi2 : a.1 + j.1 < a.1 + b.1 := Nat.add_lt_add_left j.2 a.1
            omega⟩ : Fin b.1) = j := Fin.ext (Nat.add_sub_cancel_left a.1 j.1)
      rw [hidx]
    rw [hleft, hright, concat_budget_sum]
    exact add_le_add h1_bound h2_bound

private lemma avg_budget_same (a b : ℕ+) (D : ℚ) :
    ((a.1 : ℚ) * D + (b.1 : ℚ) * D) / ((a + b).1 : ℚ) = D := by
  have hpos : (0 : ℚ) < ((a + b).1 : ℚ) := Nat.cast_pos.mpr (a + b).2
  rw [← add_mul, pnat_add_val, Nat.cast_add, mul_div_cancel_left₀]
  have : ((a.1 : ℚ) + (b.1 : ℚ)) = ((a + b).1 : ℚ) := by rw [pnat_add_val, Nat.cast_add]
  rw [this]
  exact hpos.ne'

lemma K_J_submultiplicative (T : LossTable) (a b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_J T (a + b) D hD ≤ K_J T a D hD * K_J T b D hD := by
  classical
  have ha := K_J_spec T a D hD
  have hb := K_J_spec T b D hD
  have hpow : K_J T a D hD * K_J T b D hD ≤ T.X ^ (a + b).1 := by
    rw [pnat_add_val, pow_add]
    exact Nat.mul_le_mul ha.1 hb.1
  have hcov := hasJCoverSize_concat T a b D D ha.2 hb.2
  rw [avg_budget_same a b D] at hcov
  exact Nat.find_min' (exists_exact_J_cover T (a + b) D hD) ⟨hpow, hcov⟩

lemma K_C_submultiplicative (T : LossTable) (a b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_C T (a + b) D hD ≤ K_C T a D hD * K_C T b D hD := by
  classical
  have ha := K_C_spec T a D hD
  have hb := K_C_spec T b D hD
  have hpow : K_C T a D hD * K_C T b D hD ≤ T.X ^ (a + b).1 := by
    rw [pnat_add_val, pow_add]
    exact Nat.mul_le_mul ha.1 hb.1
  have hcov := hasCCoverSize_concat T a b D D ha.2 hb.2
  rw [avg_budget_same a b D] at hcov
  exact Nat.find_min' (exists_exact_C_cover T (a + b) D hD) ⟨hpow, hcov⟩

lemma K_L_submultiplicative (T : LossTable) (a b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_L T (a + b) D hD ≤ K_L T a D hD * K_L T b D hD := by
  classical
  have ha := K_L_spec T a D hD
  have hb := K_L_spec T b D hD
  have hpow : K_L T a D hD * K_L T b D hD ≤ T.X ^ (a + b).1 := by
    rw [pnat_add_val, pow_add]
    exact Nat.mul_le_mul ha.1 hb.1
  have hcov := hasLCoverSize_concat T a b D D ha.2 hb.2
  rw [avg_budget_same a b D] at hcov
  exact Nat.find_min' (exists_exact_L_cover T (a + b) D hD) ⟨hpow, hcov⟩

/-- Concatenation submultiplicativity for `J`, `C`, and `L`. -/
theorem K_submultiplicative (T : LossTable) (a b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_J T (a + b) D hD ≤ K_J T a D hD * K_J T b D hD ∧
    K_C T (a + b) D hD ≤ K_C T a D hD * K_C T b D hD ∧
    K_L T (a + b) D hD ≤ K_L T a D hD * K_L T b D hD :=
  ⟨K_J_submultiplicative T a b D hD,
   K_C_submultiplicative T a b D hD,
   K_L_submultiplicative T a b D hD⟩

private lemma R_J_le_R_C (T : LossTable) (D : ℚ) (hD : 0 ≤ D) :
    R_J T D hD ≤ R_C T D hD := by
  refine le_ciInf (fun b => ?_)
  have hle : log2 (K_J T b D hD : ℝ) / (b.1 : ℝ) ≤ log2 (K_C T b D hD : ℝ) / (b.1 : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine log2_le_log2 ?_ (by exact_mod_cast K_J_le_K_C T b D hD)
    exact_mod_cast K_J_ge_one T b D hD
  have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J T b' D hD : ℝ) / (b'.1 : ℝ))) :=
    ⟨0, by
      rintro _ ⟨b', rfl⟩
      have hk : (1 : ℝ) ≤ (K_J T b' D hD : ℝ) := by exact_mod_cast K_J_ge_one T b' D hD
      exact div_nonneg (log2_nonneg hk) (Nat.cast_nonneg _)⟩
  exact le_trans (ciInf_le hbdd b) hle

private lemma R_C_le_R_L (T : LossTable) (D : ℚ) (hD : 0 ≤ D) :
    R_C T D hD ≤ R_L T D hD := by
  refine le_ciInf (fun b => ?_)
  have hle : log2 (K_C T b D hD : ℝ) / (b.1 : ℝ) ≤ log2 (K_L T b D hD : ℝ) / (b.1 : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine log2_le_log2 ?_ (by exact_mod_cast K_C_le_K_L T b D hD)
    exact_mod_cast K_C_ge_one T b D hD
  have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_C T b' D hD : ℝ) / (b'.1 : ℝ))) :=
    ⟨0, by
      rintro _ ⟨b', rfl⟩
      have hk : (1 : ℝ) ≤ (K_C T b' D hD : ℝ) := by exact_mod_cast K_C_ge_one T b' D hD
      exact div_nonneg (log2_nonneg hk) (Nat.cast_nonneg _)⟩
  exact le_trans (ciInf_le hbdd b) hle

private lemma R_L_le_log2_X (T : LossTable) (D : ℚ) (hD : 0 ≤ D) :
    R_L T D hD ≤ log2 (T.X : ℝ) := by
  have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_L T b' D hD : ℝ) / (b'.1 : ℝ))) :=
    ⟨0, by
      rintro _ ⟨b', rfl⟩
      have hk : (1 : ℝ) ≤ (K_L T b' D hD : ℝ) := by exact_mod_cast K_L_ge_one T b' D hD
      exact div_nonneg (log2_nonneg hk) (Nat.cast_nonneg _)⟩
  have h1 := ciInf_le hbdd (1 : ℕ+)
  have hK1 : (K_L T 1 D hD : ℝ) ≤ (T.X : ℝ) := by
    have hpow := K_L_le_pow T 1 D hD
    simp only [pnat_one_val, pow_one] at hpow
    exact_mod_cast hpow
  have hlog : log2 (K_L T 1 D hD : ℝ) ≤ log2 (T.X : ℝ) :=
    log2_le_log2 (by exact_mod_cast K_L_ge_one T 1 D hD) hK1
  have hdiv : log2 (K_L T 1 D hD : ℝ) / ((1 : ℕ+).1 : ℝ) = log2 (K_L T 1 D hD : ℝ) := by
    simp [pnat_one_val]
  rw [hdiv] at h1
  exact le_trans h1 hlog

/-- Frozen signature: Ordering `0 ≤ R_J ≤ R_C ≤ R_L ≤ log2 |X|`. -/
theorem rate_ordering_and_fekete (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    0 ≤ R_J T D hD0 ∧ R_J T D hD0 ≤ R_C T D hD0 ∧
    R_C T D hD0 ≤ R_L T D hD0 ∧ R_L T D hD0 ≤ log2 (T.X : ℝ) := by
  let _ := hD1
  exact ⟨R_J_nonneg T D hD0, R_J_le_R_C T D hD0, R_C_le_R_L T D hD0, R_L_le_log2_X T D hD0⟩

private lemma fekete_subadditive_general (K : ℕ+ → ℕ)
    (hK1 : ∀ b, 1 ≤ K b) (hK_sub : ∀ a b, K (a + b) ≤ K a * K b) :
    let u : ℕ → ℝ := fun n => if hn : 0 < n then log2 (K ⟨n, hn⟩ : ℝ) else 0
    Subadditive u ∧
    Filter.Tendsto (fun n : ℕ => u n / (n : ℝ)) Filter.atTop
      (nhds (⨅ b : ℕ+, log2 (K b : ℝ) / (b.1 : ℝ))) := by
  intro u
  have hsub : Subadditive u := by
    intro m n
    by_cases hm : 0 < m
    · by_cases hn : 0 < n
      · have hmn : 0 < m + n := Nat.add_pos_left hm n
        dsimp [u]
        simp only [hm, hn, hmn, ↓reduceDIte]
        have hsum_pnat : (⟨m, hm⟩ + ⟨n, hn⟩ : ℕ+) = ⟨m + n, hmn⟩ := Subtype.ext rfl
        have hmul := hK_sub ⟨m, hm⟩ ⟨n, hn⟩
        rw [hsum_pnat] at hmul
        have hm_pos : (0 : ℝ) < (K ⟨m, hm⟩ : ℝ) := by exact_mod_cast hK1 ⟨m, hm⟩
        have hn_pos : (0 : ℝ) < (K ⟨n, hn⟩ : ℝ) := by exact_mod_cast hK1 ⟨n, hn⟩
        have hmn_pos : (0 : ℝ) < (K ⟨m + n, hmn⟩ : ℝ) := by exact_mod_cast hK1 ⟨m + n, hmn⟩
        calc
          log2 (K ⟨m + n, hmn⟩ : ℝ)
              ≤ log2 ((K ⟨m, hm⟩ : ℝ) * (K ⟨n, hn⟩ : ℝ)) :=
                log2_le_log2 hmn_pos (by exact_mod_cast hmul)
          _ = log2 (K ⟨m, hm⟩ : ℝ) + log2 (K ⟨n, hn⟩ : ℝ) := by
                unfold log2
                rw [Real.log_mul hm_pos.ne' hn_pos.ne', add_div]
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst hn0
        simp [u]
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      subst hm0
      simp [u]
  refine ⟨hsub, ?_⟩
  have hbdd : BddBelow (Set.range (fun n : ℕ => u n / (n : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : 0 < n
    · dsimp [u]
      simp only [hn, ↓reduceDIte]
      exact div_nonneg (log2_nonneg (by exact_mod_cast hK1 ⟨n, hn⟩)) (Nat.cast_nonneg _)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      simp
  have hlim_eq : hsub.lim = ⨅ b : ℕ+, log2 (K b : ℝ) / (b.1 : ℝ) := by
    rw [Subadditive.lim, iInf]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn' : 0 < n := hn
      refine ⟨⟨n, hn'⟩, ?_⟩
      dsimp [u]
      simp [hn']
    · rintro ⟨b, rfl⟩
      refine ⟨b.1, b.2, ?_⟩
      dsimp [u]
      simp only [b.2, ↓reduceDIte]
      rfl
  rw [← hlim_eq]
  exact hsub.tendsto_lim hbdd

/-- Fekete limit theorem for `R_J`, `R_C`, and `R_L`. -/
theorem fekete_rate_tendsto (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) :
    Filter.Tendsto (fun n : ℕ => if hn : 0 < n then log2 (K_J T ⟨n, hn⟩ D hD0 : ℝ) / (n : ℝ) else 0)
      Filter.atTop (nhds (R_J T D hD0)) ∧
    Filter.Tendsto (fun n : ℕ => if hn : 0 < n then log2 (K_C T ⟨n, hn⟩ D hD0 : ℝ) / (n : ℝ) else 0)
      Filter.atTop (nhds (R_C T D hD0)) ∧
    Filter.Tendsto (fun n : ℕ => if hn : 0 < n then log2 (K_L T ⟨n, hn⟩ D hD0 : ℝ) / (n : ℝ) else 0)
      Filter.atTop (nhds (R_L T D hD0)) := by
  have hJ := (fekete_subadditive_general (fun b => K_J T b D hD0)
    (fun b => K_J_ge_one T b D hD0) (fun a b => K_J_submultiplicative T a b D hD0)).2
  have hC := (fekete_subadditive_general (fun b => K_C T b D hD0)
    (fun b => K_C_ge_one T b D hD0) (fun a b => K_C_submultiplicative T a b D hD0)).2
  have hL := (fekete_subadditive_general (fun b => K_L T b D hD0)
    (fun b => K_L_ge_one T b D hD0) (fun a b => K_L_submultiplicative T a b D hD0)).2
  have hJ' : Filter.Tendsto (fun n : ℕ =>
      (if hn : 0 < n then log2 (K_J T ⟨n, hn⟩ D hD0 : ℝ) else 0) / (n : ℝ))
      Filter.atTop (nhds (R_J T D hD0)) := hJ
  have hC' : Filter.Tendsto (fun n : ℕ =>
      (if hn : 0 < n then log2 (K_C T ⟨n, hn⟩ D hD0 : ℝ) else 0) / (n : ℝ))
      Filter.atTop (nhds (R_C T D hD0)) := hC
  have hL' : Filter.Tendsto (fun n : ℕ =>
      (if hn : 0 < n then log2 (K_L T ⟨n, hn⟩ D hD0 : ℝ) else 0) / (n : ℝ))
      Filter.atTop (nhds (R_L T D hD0)) := hL
  refine ⟨hJ'.congr (fun n => by by_cases hn : 0 < n <;> simp [hn]),
          hC'.congr (fun n => by by_cases hn : 0 < n <;> simp [hn]),
          hL'.congr (fun n => by by_cases hn : 0 < n <;> simp [hn])⟩

private lemma K_J_monotone_budget (T : LossTable) (b : ℕ+) {D₁ D₂ : ℚ}
    (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (hle : D₁ ≤ D₂) :
    K_J T b D₂ h2 ≤ K_J T b D₁ h1 := by
  classical
  have hspec := K_J_spec T b D₁ h1
  rcases hspec.2 with ⟨hK, cov, hcov, hfeas⟩
  have hfeas2 : ∀ k, ∃ dec : JDecoder T b.1, IsJFeasible T b D₂ (cov k) dec := by
    intro k
    obtain ⟨dec, hdec⟩ := hfeas k
    refine ⟨dec, fun x hx q => ?_⟩
    exact le_trans (hdec x hx q)
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hle) (Nat.cast_nonneg _))
  exact Nat.find_min' (exists_exact_J_cover T b D₂ h2) ⟨hspec.1, hK, cov, hcov, hfeas2⟩

private lemma K_C_monotone_budget (T : LossTable) (b : ℕ+) {D₁ D₂ : ℚ}
    (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (hle : D₁ ≤ D₂) :
    K_C T b D₂ h2 ≤ K_C T b D₁ h1 := by
  classical
  have hspec := K_C_spec T b D₁ h1
  rcases hspec.2 with ⟨hK, cov, hcov, hfeas⟩
  have hfeas2 : ∀ k, ∃ dec : CDecoder T b.1, IsCFeasible T b D₂ (cov k) dec := by
    intro k
    obtain ⟨dec, hdec⟩ := hfeas k
    refine ⟨dec, fun x hx q => ?_⟩
    exact le_trans (hdec x hx q)
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hle) (Nat.cast_nonneg _))
  exact Nat.find_min' (exists_exact_C_cover T b D₂ h2) ⟨hspec.1, hK, cov, hcov, hfeas2⟩

private lemma K_L_monotone_budget (T : LossTable) (b : ℕ+) {D₁ D₂ : ℚ}
    (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (hle : D₁ ≤ D₂) :
    K_L T b D₂ h2 ≤ K_L T b D₁ h1 := by
  classical
  have hspec := K_L_spec T b D₁ h1
  rcases hspec.2 with ⟨hK, cov, hcov, hfeas⟩
  have hfeas2 : ∀ k, ∃ dec : LDecoder T b.1, IsLFeasible T b D₂ (cov k) dec := by
    intro k
    obtain ⟨dec, hdec⟩ := hfeas k
    refine ⟨dec, fun x hx q => ?_⟩
    exact le_trans (hdec x hx q)
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hle) (Nat.cast_nonneg _))
  exact Nat.find_min' (exists_exact_L_cover T b D₂ h2) ⟨hspec.1, hK, cov, hcov, hfeas2⟩

/-- Frozen signature: `R_J` is nonincreasing in the budget `D`. -/
theorem R_J_convex_and_nonincreasing (T : LossTable) (D₁ D₂ : ℚ) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂)
    (hle : D₁ ≤ D₂) :
    R_J T D₂ h2 ≤ R_J T D₁ h1 := by
  refine le_ciInf (fun b => ?_)
  have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J T b' D₂ h2 : ℝ) / (b'.1 : ℝ))) :=
    ⟨0, by
      rintro _ ⟨b', rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b' D₂ h2)) (Nat.cast_nonneg _)⟩
  refine le_trans (ciInf_le hbdd b) ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact log2_le_log2 (by exact_mod_cast K_J_ge_one T b D₂ h2)
    (by exact_mod_cast K_J_monotone_budget T b h1 h2 hle)

lemma R_C_nonincreasing (T : LossTable) (D₁ D₂ : ℚ) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂)
    (hle : D₁ ≤ D₂) : R_C T D₂ h2 ≤ R_C T D₁ h1 := by
  refine le_ciInf (fun b => ?_)
  have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_C T b' D₂ h2 : ℝ) / (b'.1 : ℝ))) :=
    ⟨0, by
      rintro _ ⟨b', rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_C_ge_one T b' D₂ h2)) (Nat.cast_nonneg _)⟩
  refine le_trans (ciInf_le hbdd b) ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact log2_le_log2 (by exact_mod_cast K_C_ge_one T b D₂ h2)
    (by exact_mod_cast K_C_monotone_budget T b h1 h2 hle)

lemma R_L_nonincreasing (T : LossTable) (D₁ D₂ : ℚ) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂)
    (hle : D₁ ≤ D₂) : R_L T D₂ h2 ≤ R_L T D₁ h1 := by
  refine le_ciInf (fun b => ?_)
  have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_L T b' D₂ h2 : ℝ) / (b'.1 : ℝ))) :=
    ⟨0, by
      rintro _ ⟨b', rfl⟩
      exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one T b' D₂ h2)) (Nat.cast_nonneg _)⟩
  refine le_trans (ciInf_le hbdd b) ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact log2_le_log2 (by exact_mod_cast K_L_ge_one T b D₂ h2)
    (by exact_mod_cast K_L_monotone_budget T b h1 h2 hle)

private lemma K_J_replicate_le (T : LossTable) (k b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_J T (k * b) D hD ≤ K_J T b D hD ^ k.1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero k.2.ne'
  have hk_eq : k = ⟨n + 1, Nat.succ_pos n⟩ := PNat.eq hn
  have h_aux : ∀ m : ℕ, K_J T (⟨m + 1, Nat.succ_pos m⟩ * b) D hD ≤ K_J T b D hD ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      have h1 : (⟨1, Nat.succ_pos 0⟩ * b : ℕ+) = b :=
        Subtype.ext (by change 1 * b.1 = b.1; simp)
      rw [h1, pow_one]
    | succ m ih =>
      have hsum : (⟨m + 2, Nat.succ_pos (m + 1)⟩ * b : ℕ+) =
          ⟨m + 1, Nat.succ_pos m⟩ * b + b := by
        apply Subtype.ext
        change (m + 2) * b.1 = (m + 1) * b.1 + b.1
        ring
      rw [hsum]
      calc
        K_J T (⟨m + 1, Nat.succ_pos m⟩ * b + b) D hD
            ≤ K_J T (⟨m + 1, Nat.succ_pos m⟩ * b) D hD * K_J T b D hD :=
              K_J_submultiplicative T (⟨m + 1, Nat.succ_pos m⟩ * b) b D hD
        _ ≤ K_J T b D hD ^ (m + 1) * K_J T b D hD := Nat.mul_le_mul_right _ ih
        _ = K_J T b D hD ^ (m + 2) := (pow_succ (K_J T b D hD) (m + 1)).symm
  rw [hk_eq]
  exact h_aux n

/-- Rational time-sharing convexity of `R_J` in the budget `D`. -/
theorem R_J_time_sharing_convex (T : LossTable) (D₁ D₂ lam : ℚ)
    (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    R_J T (lam * D₁ + (1 - lam) * D₂)
      (add_nonneg (mul_nonneg hlam0 h1) (mul_nonneg (sub_nonneg.mpr hlam1) h2)) ≤
    (lam : ℝ) * R_J T D₁ h1 + ((1 - lam : ℚ) : ℝ) * R_J T D₂ h2 := by
  classical
  let Dmix := lam * D₁ + (1 - lam) * D₂
  have hDmix : 0 ≤ Dmix :=
    add_nonneg (mul_nonneg hlam0 h1) (mul_nonneg (sub_nonneg.mpr hlam1) h2)
  by_cases h0 : lam = 0
  · subst h0
    simp
  by_cases h1_eq : lam = 1
  · subst h1_eq
    simp
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
  have hlam_lt : lam < 1 := lt_of_le_of_ne hlam1 h1_eq
  let q_nat : ℕ+ := ⟨lam.den, lam.pos⟩
  have hnum_pos : (0 : ℤ) < lam.num := Rat.num_pos.mpr hlam_pos
  let p_nat : ℕ+ := ⟨lam.num.toNat, by omega⟩
  have hp_lt_q : p_nat.1 < q_nat.1 := by
    have hnum_lt : lam.num < (lam.den : ℤ) := by
      have := hlam_lt
      rw [← Rat.num_div_den lam, div_lt_one (by exact_mod_cast lam.pos)] at this
      exact_mod_cast this
    dsimp [p_nat, q_nat]
    omega
  let r_nat : ℕ+ := ⟨q_nat.1 - p_nat.1, Nat.sub_pos_of_lt hp_lt_q⟩
  have hlam_eq : lam = (p_nat.1 : ℚ) / (q_nat.1 : ℚ) := by
    rw [← Rat.num_div_den lam]
    congr 1
    · dsimp [p_nat]
      exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
  have h1mlam_eq : 1 - lam = (r_nat.1 : ℚ) / (q_nat.1 : ℚ) := by
    rw [hlam_eq]
    have hq_pos : (q_nat.1 : ℚ) ≠ 0 := by exact_mod_cast q_nat.2.ne'
    dsimp [r_nat]
    have hle : p_nat.1 ≤ q_nat.1 := hp_lt_q.le
    rw [Nat.cast_sub hle]
    field_simp [hq_pos]
  -- Prove `R_J Dmix ≤ lam * (log2 K_J(b₁, D₁) / b₁) + (1 - lam) * (log2 K_J(b₂, D₂) / b₂)`
  -- for all `b₁ b₂ : ℕ+`.
  have hpair : ∀ b₁ b₂ : ℕ+,
      R_J T Dmix hDmix ≤
        (lam : ℝ) * (log2 (K_J T b₁ D₁ h1 : ℝ) / (b₁.1 : ℝ)) +
        ((1 - lam : ℚ) : ℝ) * (log2 (K_J T b₂ D₂ h2 : ℝ) / (b₂.1 : ℝ)) := by
    intro b₁ b₂
    let A : ℕ+ := p_nat * b₂ * b₁
    let B : ℕ+ := r_nat * b₁ * b₂
    have hK_A : K_J T A D₁ h1 ≤ K_J T b₁ D₁ h1 ^ (p_nat * b₂).1 :=
        K_J_replicate_le T (p_nat * b₂) b₁ D₁ h1
    have hK_B : K_J T B D₂ h2 ≤ K_J T b₂ D₂ h2 ^ (r_nat * b₁).1 :=
        K_J_replicate_le T (r_nat * b₁) b₂ D₂ h2
    have hcov_A := (K_J_spec T A D₁ h1).2
    have hcov_B := (K_J_spec T B D₂ h2).2
    have hcov_AB := hasJCoverSize_concat T A B D₁ D₂ hcov_A hcov_B
    have hAB_pow : K_J T A D₁ h1 * K_J T B D₂ h2 ≤ T.X ^ (A + B).1 := by
      rw [pnat_add_val, pow_add]
      exact Nat.mul_le_mul (K_J_spec T A D₁ h1).1 (K_J_spec T B D₂ h2).1
    have hAB_coe : ((A + B).1 : ℕ) = q_nat.1 * b₁.1 * b₂.1 := by
      rw [pnat_add_val]
      dsimp [A, B]
      simp only [pnat_mul_val]
      have hpr : p_nat.1 + r_nat.1 = q_nat.1 := Nat.add_sub_cancel' hp_lt_q.le
      calc
        p_nat.1 * b₂.1 * b₁.1 + r_nat.1 * b₁.1 * b₂.1
            = (p_nat.1 + r_nat.1) * b₁.1 * b₂.1 := by ring
        _ = q_nat.1 * b₁.1 * b₂.1 := by rw [hpr]
    have hD_eq : (((A.1 : ℚ) * D₁ + (B.1 : ℚ) * D₂) / ((A + B).1 : ℚ)) = Dmix := by
      have hq_ne : (q_nat.1 : ℚ) ≠ 0 := by exact_mod_cast q_nat.2.ne'
      have hb1_ne : (b₁.1 : ℚ) ≠ 0 := by exact_mod_cast b₁.2.ne'
      have hb2_ne : (b₂.1 : ℚ) ≠ 0 := by exact_mod_cast b₂.2.ne'
      dsimp [Dmix]
      rw [h1mlam_eq, hlam_eq, hAB_coe]
      dsimp [A, B]
      simp only [pnat_mul_val, Nat.cast_mul]
      field [hq_ne, hb1_ne, hb2_ne]
    rw [hD_eq] at hcov_AB
    have hK_AB : K_J T (A + B) Dmix hDmix ≤ K_J T A D₁ h1 * K_J T B D₂ h2 :=
      Nat.find_min' (exists_exact_J_cover T (A + B) Dmix hDmix) ⟨hAB_pow, hcov_AB⟩
    have hK_bound :
        (K_J T (A + B) Dmix hDmix : ℝ) ≤
          (K_J T b₁ D₁ h1 : ℝ) ^ (p_nat * b₂).1 * (K_J T b₂ D₂ h2 : ℝ) ^ (r_nat * b₁).1 := by
      exact_mod_cast le_trans hK_AB (Nat.mul_le_mul hK_A hK_B)
    have hK1_pos : (0 : ℝ) < (K_J T b₁ D₁ h1 : ℝ) := by exact_mod_cast K_J_ge_one T b₁ D₁ h1
    have hK2_pos : (0 : ℝ) < (K_J T b₂ D₂ h2 : ℝ) := by exact_mod_cast K_J_ge_one T b₂ D₂ h2
    have hKAB_pos : (0 : ℝ) < (K_J T (A + B) Dmix hDmix : ℝ) := by
      exact_mod_cast K_J_ge_one T (A + B) Dmix hDmix
    have hlog_bound :
        log2 (K_J T (A + B) Dmix hDmix : ℝ) ≤
          ((p_nat * b₂).1 : ℝ) * log2 (K_J T b₁ D₁ h1 : ℝ) +
          ((r_nat * b₁).1 : ℝ) * log2 (K_J T b₂ D₂ h2 : ℝ) := by
      have h1_le := log2_le_log2 hKAB_pos hK_bound
      have hmul_pos1 : (0 : ℝ) < (K_J T b₁ D₁ h1 : ℝ) ^ (p_nat * b₂).1 := pow_pos hK1_pos _
      have hmul_pos2 : (0 : ℝ) < (K_J T b₂ D₂ h2 : ℝ) ^ (r_nat * b₁).1 := pow_pos hK2_pos _
      have hsplit :
          log2 ((K_J T b₁ D₁ h1 : ℝ) ^ (p_nat * b₂).1 * (K_J T b₂ D₂ h2 : ℝ) ^ (r_nat * b₁).1) =
            ((p_nat * b₂).1 : ℝ) * log2 (K_J T b₁ D₁ h1 : ℝ) +
            ((r_nat * b₁).1 : ℝ) * log2 (K_J T b₂ D₂ h2 : ℝ) := by
        unfold log2
        rw [Real.log_mul hmul_pos1.ne' hmul_pos2.ne', Real.log_pow, Real.log_pow]
        ring
      exact le_trans h1_le (le_of_eq hsplit)
    have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J T b' Dmix hDmix : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b' Dmix hDmix))
            (Nat.cast_nonneg _)⟩
    have hRJ_le := ciInf_le hbdd (A + B)
    have hdiv_le :
        log2 (K_J T (A + B) Dmix hDmix : ℝ) / ((A + B).1 : ℝ) ≤
          (lam : ℝ) * (log2 (K_J T b₁ D₁ h1 : ℝ) / (b₁.1 : ℝ)) +
          ((1 - lam : ℚ) : ℝ) * (log2 (K_J T b₂ D₂ h2 : ℝ) / (b₂.1 : ℝ)) := by
      have hAB_pos : (0 : ℝ) < ((A + B).1 : ℝ) := Nat.cast_pos.mpr (A + B).2
      refine le_trans (div_le_div_of_nonneg_right hlog_bound hAB_pos.le) (le_of_eq ?_)
      rw [hAB_coe, h1mlam_eq, hlam_eq]
      simp only [pnat_mul_val, Nat.cast_mul, Rat.cast_div, Rat.cast_natCast]
      have hq_ne : (q_nat.1 : ℝ) ≠ 0 := by exact_mod_cast q_nat.2.ne'
      have hb1_ne : (b₁.1 : ℝ) ≠ 0 := by exact_mod_cast b₁.2.ne'
      have hb2_ne : (b₂.1 : ℝ) ≠ 0 := by exact_mod_cast b₂.2.ne'
      field [hq_ne, hb1_ne, hb2_ne]
    exact le_trans hRJ_le hdiv_le
  -- Now take infimum over `b₂`, then over `b₁`
  have hsingle1 : ∀ b₁ : ℕ+,
      R_J T Dmix hDmix ≤
        (lam : ℝ) * (log2 (K_J T b₁ D₁ h1 : ℝ) / (b₁.1 : ℝ)) +
        ((1 - lam : ℚ) : ℝ) * R_J T D₂ h2 := by
    intro b₁
    have h1mlam_nn : (0 : ℝ) ≤ ((1 - lam : ℚ) : ℝ) := by exact_mod_cast (sub_nonneg.mpr hlam1)
    by_cases h1mlam_z : ((1 - lam : ℚ) : ℝ) = 0
    · have h_alt := hpair b₁ 1
      rw [h1mlam_z, zero_mul, add_zero] at h_alt
      rw [h1mlam_z, zero_mul, add_zero]
      exact h_alt
    · have h1mlam_pos : 0 < ((1 - lam : ℚ) : ℝ) := lt_of_le_of_ne h1mlam_nn (Ne.symm h1mlam_z)
      have hdiv : (R_J T Dmix hDmix - (lam : ℝ) * (log2 (K_J T b₁ D₁ h1 : ℝ) / (b₁.1 : ℝ))) /
          ((1 - lam : ℚ) : ℝ) ≤ R_J T D₂ h2 := by
        refine le_ciInf (fun b₂ => ?_)
        rw [div_le_iff₀ h1mlam_pos]
        linarith [hpair b₁ b₂]
      rw [div_le_iff₀ h1mlam_pos] at hdiv
      linarith
  have hlam_nn : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam0
  have hlam_posR : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam_pos
  have hdiv1 : (R_J T Dmix hDmix - ((1 - lam : ℚ) : ℝ) * R_J T D₂ h2) / (lam : ℝ) ≤
      R_J T D₁ h1 := by
    refine le_ciInf (fun b₁ => ?_)
    rw [div_le_iff₀ hlam_posR]
    linarith [hsingle1 b₁]
  rw [div_le_iff₀ hlam_posR] at hdiv1
  linarith

end BasicRateProperties

/-! ## Section 2: Simplex Compactness, Carathéodory Reduction, `(1.2)` & `(1.3)` Minimax Duality -/

section MinimaxAndCaratheodory

private def probDistSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  { p | IsProbDist p }

private lemma probDistSet_nonempty {α : Type*} [Fintype α] [Nonempty α] :
    (probDistSet α).Nonempty := by
  classical
  let a0 : α := Classical.arbitrary α
  exact ⟨fun a => if a = a0 then 1 else 0, isProbDist_dirac a0⟩

private lemma probDistSet_convex {α : Type*} [Fintype α] :
    Convex ℝ (probDistSet α) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun x => add_nonneg (mul_nonneg ha (hp.1 x)) (mul_nonneg hb (hq.1 x)), ?_⟩
  change ∑ x : α, (a * p x + b * q x) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2]
  linarith

private lemma probDistSet_isClosed {α : Type*} [Fintype α] :
    IsClosed (probDistSet α) := by
  have h1 : IsClosed { p : α → ℝ | ∀ x : α, 0 ≤ p x } := by
    have heq : { p : α → ℝ | ∀ x : α, 0 ≤ p x } = ⋂ x : α, { p : α → ℝ | 0 ≤ p x } := by
      ext p
      simp
    rw [heq]
    exact isClosed_iInter (fun x => isClosed_le continuous_const (continuous_apply x))
  have h2 : IsClosed { p : α → ℝ | ∑ x : α, p x = 1 } :=
    isClosed_eq (continuous_finsetSum Finset.univ (fun x _ => continuous_apply x)) continuous_const
  exact h1.inter h2

private lemma probDistSet_isCompact {α : Type*} [Fintype α] :
    IsCompact (probDistSet α) := by
  have hsub : probDistSet α ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro p hp x _
    exact ⟨hp.1 x, isProbDist_le_one hp x⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc))
    probDistSet_isClosed hsub

private def probDistSubSet {α : Type*} [Fintype α] (B : Finset α) : Set (α → ℝ) :=
  { p | IsProbDist p ∧ ∀ u, u ∉ B → p u = 0 }

private lemma probDistSubSet_nonempty {α : Type*} [Fintype α] {B : Finset α} (hB : B.Nonempty) :
    (probDistSubSet B).Nonempty := by
  classical
  obtain ⟨u0, hu0⟩ := hB
  refine ⟨fun u => if u = u0 then 1 else 0, isProbDist_dirac u0, fun u hu => ?_⟩
  have hne : u ≠ u0 := fun heq => hu (heq ▸ hu0)
  simp [hne]

private lemma probDistSubSet_convex {α : Type*} [Fintype α] (B : Finset α) :
    Convex ℝ (probDistSubSet B) := by
  intro p hp q hq a b ha hb hab
  refine ⟨probDistSet_convex hp.1 hq.1 ha hb hab, fun u hu => ?_⟩
  change a * p u + b * q u = 0
  rw [hp.2 u hu, hq.2 u hu, mul_zero, mul_zero, add_zero]

private lemma probDistSubSet_isCompact {α : Type*} [Fintype α] (B : Finset α) :
    IsCompact (probDistSubSet B) := by
  have hclosed : IsClosed (probDistSubSet B) := by
    have h0 : IsClosed { p : α → ℝ | ∀ u, u ∉ B → p u = 0 } := by
      have heq : { p : α → ℝ | ∀ u, u ∉ B → p u = 0 } =
          ⋂ u : α, ⋂ _ : u ∉ B, { p : α → ℝ | p u = 0 } := by
        ext p
        simp
      rw [heq]
      exact isClosed_iInter (fun u => isClosed_iInter (fun _ =>
        isClosed_eq (continuous_apply u) continuous_const))
    exact probDistSet_isClosed.inter h0
  refine IsCompact.of_isClosed_subset probDistSet_isCompact hclosed (fun _ hp => hp.1)

/-- Carathéodory dimension reduction: any finite convex split of length `m ≥ 1` has value `≤
    gHat`. -/
theorem sum_mul_g_le_gHat (T : LossTable) {p : Fin T.X → ℝ} :
    ∀ (m : ℕ), 0 < m → ∀ (lam : Fin m → ℝ) (ps : Fin m → Fin T.X → ℝ),
      IsConcaveSplit T p lam ps → ∑ j : Fin m, lam j * g T (ps j) ≤ gHat T p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm lam ps hsplit
    by_cases hle : m ≤ T.X + 1
    · exact le_csSup (gHat_set_bddAbove T p) ⟨m, hm, hle, lam, ps, hsplit, rfl⟩
    · have hlt : T.X + 1 < m := lt_of_not_ge hle
      have hm2 : 2 ≤ m := by omega
      let m' := m - 1
      have hm' : 0 < m' := by omega
      have hm_eq : m' + 1 = m := by omega
      -- Helper to drop a zero-weight index `j0`
      have reduce_at : ∀ j0 : Fin m, lam j0 = 0 →
          ∑ j : Fin m, lam j * g T (ps j) ≤ gHat T p := by
        intro j0 hj0
        let skip : Fin m' → Fin m := fun j =>
          if hj : j.1 < j0.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
        have hskip_inj : Function.Injective skip := by
          intro a b hab
          dsimp [skip] at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (congrArg (Fin.val (n := m)) hab)
          · have : a.1 = b.1 + 1 := congrArg (Fin.val (n := m)) hab
            omega
          · have : a.1 + 1 = b.1 := congrArg (Fin.val (n := m)) hab
            omega
          · have : a.1 + 1 = b.1 + 1 := congrArg (Fin.val (n := m)) hab
            exact Fin.ext (by omega)
        have hskip_ne : ∀ j : Fin m', skip j ≠ j0 := by
          intro j heq
          have hval := congrArg (Fin.val (n := m)) heq
          by_cases hj : j.1 < j0.1 <;> simp [skip, hj] at hval <;> omega
        have hskip_surj : ∀ i : Fin m, i ≠ j0 → ∃ j : Fin m', skip j = i := by
          intro i hi
          have hne : i.1 ≠ j0.1 := fun h => hi (Fin.ext h)
          by_cases hlt_i : i.1 < j0.1
          · refine ⟨⟨i.1, by omega⟩, ?_⟩
            simp only [skip, hlt_i, ↓reduceDIte]
          · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
            have hnot : ¬ (i.1 - 1 < j0.1) := by omega
            simp only [skip, hnot, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
        have hsum_drop : ∀ (f : Fin m → ℝ), f j0 = 0 →
            ∑ j : Fin m', f (skip j) = ∑ i : Fin m, f i := by
          intro f hf0
          have heq1 : ∑ j : Fin m', f (skip j) = ∑ i ∈ Finset.univ.image skip, f i :=
            (Finset.sum_image (fun a _ b _ hab => hskip_inj hab)).symm
          have himg : Finset.univ.image skip = Finset.univ.erase j0 := by
            ext i
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
              and_true]
            constructor
            · rintro ⟨j, rfl⟩
              exact hskip_ne j
            · exact hskip_surj i
          rw [heq1, himg, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j0), hf0, zero_add]
        have hsplit' : IsConcaveSplit T p (fun j => lam (skip j)) (fun j => ps (skip j)) := by
          rcases hsplit with ⟨_, hlam, hps, hbar⟩
          refine ⟨hm', ⟨fun j => hlam.1 (skip j), ?_⟩, fun j => hps (skip j), fun x => ?_⟩
          · rw [hsum_drop lam hj0, hlam.2]
          · rw [hsum_drop (fun i => lam i * ps i x) (by rw [hj0, zero_mul]), hbar x]
        have hval_eq : ∑ j : Fin m', lam (skip j) * g T (ps (skip j)) =
            ∑ i : Fin m, lam i * g T (ps i) :=
          hsum_drop (fun i => lam i * g T (ps i)) (by rw [hj0, zero_mul])
        rw [← hval_eq]
        exact ih m' (by omega) hm' (fun j => lam (skip j)) (fun j => ps (skip j)) hsplit'
      by_cases hex0 : ∃ j0 : Fin m, lam j0 = 0
      · obtain ⟨j0, hj0⟩ := hex0
        exact reduce_at j0 hj0
      · push Not at hex0
        -- All `lam j > 0`. Construct linear dependence via rank-nullity.
        let L : (Fin m → ℝ) →ₗ[ℝ] (Fin T.X → ℝ) × ℝ :=
          { toFun := fun c => (fun x => ∑ j : Fin m, c j * ps j x, ∑ j : Fin m, c j)
            map_add' := fun c₁ c₂ => by
              refine Prod.ext (funext fun x => ?_) ?_
              · simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
              · simp only [Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
            map_smul' := fun r c => by
              refine Prod.ext (funext fun x => ?_) ?_
              · dsimp
                simp only [mul_assoc, ← Finset.mul_sum]
              · dsimp
                simp only [← Finset.mul_sum] }
        have hrange : Module.finrank ℝ (LinearMap.range L) ≤ T.X + 1 := by
          calc
            Module.finrank ℝ (LinearMap.range L)
                ≤ Module.finrank ℝ ((Fin T.X → ℝ) × ℝ) := Submodule.finrank_le _
            _ = Module.finrank ℝ (Fin T.X → ℝ) + Module.finrank ℝ ℝ := Module.finrank_prod
            _ = T.X + 1 := by rw [Module.finrank_fin_fun, Module.finrank_self]
        have hrn := L.finrank_range_add_finrank_ker
        rw [Module.finrank_fin_fun] at hrn
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
        obtain ⟨⟨c₀, hc₀_ker⟩, hc₀_ne⟩ :=
          (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := LinearMap.ker L)).mp hker_pos
        have hc₀_ne' : c₀ ≠ 0 := fun h => hc₀_ne (Subtype.ext h)
        have hc₀_bar : ∀ x : Fin T.X, ∑ j : Fin m, c₀ j * ps j x = 0 := fun x =>
          congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hc₀_ker)) x
        have hc₀_sum : ∑ j : Fin m, c₀ j = 0 :=
          congrArg Prod.snd (LinearMap.mem_ker.mp hc₀_ker)
        -- Orient `c` so `0 ≤ ∑ j, c j * g T (ps j)`
        let c : Fin m → ℝ := if 0 ≤ ∑ j : Fin m, c₀ j * g T (ps j) then c₀ else -c₀
        have hc_ne : c ≠ 0 := by
          dsimp [c]
          split_ifs with h
          · exact hc₀_ne'
          · exact neg_ne_zero.mpr hc₀_ne'
        have hc_bar : ∀ x : Fin T.X, ∑ j : Fin m, c j * ps j x = 0 := by
          intro x
          dsimp [c]
          split_ifs with h
          · exact hc₀_bar x
          · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hc₀_bar x, neg_zero]
        have hc_sum : ∑ j : Fin m, c j = 0 := by
          dsimp [c]
          split_ifs with h
          · exact hc₀_sum
          · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hc₀_sum, neg_zero]
        have hc_obj : 0 ≤ ∑ j : Fin m, c j * g T (ps j) := by
          dsimp [c]
          split_ifs with h
          · exact h
          · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_nonneg]
            exact le_of_not_ge h
        have hex_neg : ∃ j1 : Fin m, c j1 < 0 := by
          by_contra hno
          push Not at hno
          have hcz : ∀ j ∈ (Finset.univ : Finset (Fin m)), c j = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hno j)).mp hc_sum
          exact hc_ne (funext fun j => hcz j (Finset.mem_univ j))
        let S_neg : Finset (Fin m) := Finset.univ.filter (fun j => c j < 0)
        have hS_ne : S_neg.Nonempty := by
          obtain ⟨j1, hj1⟩ := hex_neg
          exact ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hj1⟩⟩
        obtain ⟨j0, hj0_mem, hj0_min⟩ :=
          Finset.exists_mem_eq_inf' hS_ne (fun j => lam j / (-c j))
        have hcj0_neg : c j0 < 0 := (Finset.mem_filter.mp hj0_mem).2
        have hlamj0_pos : 0 < lam j0 := lt_of_le_of_ne (hsplit.2.1.1 j0) (Ne.symm (hex0 j0))
        let t : ℝ := lam j0 / (-c j0)
        have ht_pos : 0 < t := div_pos hlamj0_pos (neg_pos.mpr hcj0_neg)
        let lam' : Fin m → ℝ := fun j => lam j + t * c j
        have hlam'_j0 : lam' j0 = 0 := by
          dsimp [lam', t]
          have hne : c j0 ≠ 0 := hcj0_neg.ne
          field [hne]
        have hlam'_nn : ∀ j : Fin m, 0 ≤ lam' j := by
          intro j
          by_cases hj : c j < 0
          · have hj_mem : j ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
            have hle_j := Finset.inf'_le (fun k => lam k / (-c k)) hj_mem
            rw [hj0_min] at hle_j
            have hneg_pos : 0 < -c j := neg_pos.mpr hj
            have hmul := mul_le_mul_of_nonneg_right hle_j hneg_pos.le
            have heq : (lam j / (-c j)) * (-c j) = lam j := div_mul_cancel₀ _ hneg_pos.ne'
            rw [heq] at hmul
            dsimp [lam']
            have ht_eq : t * (-c j) ≤ lam j := hmul
            have hneg_t : -(t * c j) = t * (-c j) := by ring
            linarith
          · have hc_nn : 0 ≤ c j := le_of_not_gt hj
            exact add_nonneg (hsplit.2.1.1 j) (mul_nonneg ht_pos.le hc_nn)
        have hlam'_split : IsConcaveSplit T p lam' ps := by
          rcases hsplit with ⟨_, hlam, hps, hbar⟩
          refine ⟨hm, ⟨hlam'_nn, ?_⟩, hps, fun x => ?_⟩
          · dsimp [lam']
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlam.2, hc_sum, mul_zero, add_zero]
          · dsimp [lam']
            calc
              ∑ j : Fin m, (lam j + t * c j) * ps j x
                  = ∑ j : Fin m, (lam j * ps j x + t * (c j * ps j x)) := by
                    refine Finset.sum_congr rfl (fun j _ => by ring)
              _ = (∑ j : Fin m, lam j * ps j x) + t * ∑ j : Fin m, c j * ps j x := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = p x := by rw [hbar x, hc_bar x, mul_zero, add_zero]
        have hobj_le : ∑ j : Fin m, lam j * g T (ps j) ≤ ∑ j : Fin m, lam' j * g T (ps j) := by
          have heq : ∑ j : Fin m, lam' j * g T (ps j) =
              (∑ j : Fin m, lam j * g T (ps j)) + t * ∑ j : Fin m, c j * g T (ps j) := by
            calc
              ∑ j : Fin m, (lam j + t * c j) * g T (ps j)
                  = ∑ j : Fin m, (lam j * g T (ps j) + t * (c j * g T (ps j))) := by
                    refine Finset.sum_congr rfl (fun j _ => by ring)
              _ = (∑ j : Fin m, lam j * g T (ps j)) + t * ∑ j : Fin m, c j * g T (ps j) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [heq]
          linarith [mul_nonneg ht_pos.le hc_obj]
        -- Apply induction via `reduce_at` on `lam'`? We have `hm` so let's invoke `ih` directly via
        -- `skip`!
        let skip : Fin m' → Fin m := fun j =>
          if hj : j.1 < j0.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
        have hskip_inj : Function.Injective skip := by
          intro a b hab
          dsimp [skip] at hab
          split_ifs at hab with ha hb hb
          · exact Fin.ext (congrArg (Fin.val (n := m)) hab)
          · have : a.1 = b.1 + 1 := congrArg (Fin.val (n := m)) hab
            omega
          · have : a.1 + 1 = b.1 := congrArg (Fin.val (n := m)) hab
            omega
          · have : a.1 + 1 = b.1 + 1 := congrArg (Fin.val (n := m)) hab
            exact Fin.ext (by omega)
        have hskip_ne : ∀ j : Fin m', skip j ≠ j0 := by
          intro j heq
          have hval := congrArg (Fin.val (n := m)) heq
          by_cases hj : j.1 < j0.1 <;> simp [skip, hj] at hval <;> omega
        have hskip_surj : ∀ i : Fin m, i ≠ j0 → ∃ j : Fin m', skip j = i := by
          intro i hi
          have hne : i.1 ≠ j0.1 := fun h => hi (Fin.ext h)
          by_cases hlt_i : i.1 < j0.1
          · refine ⟨⟨i.1, by omega⟩, ?_⟩
            simp only [skip, hlt_i, ↓reduceDIte]
          · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
            have hnot : ¬ (i.1 - 1 < j0.1) := by omega
            simp only [skip, hnot, ↓reduceDIte]
            exact Fin.ext (by dsimp; omega)
        have hsum_drop : ∀ (f : Fin m → ℝ), f j0 = 0 →
            ∑ j : Fin m', f (skip j) = ∑ i : Fin m, f i := by
          intro f hf0
          have heq1 : ∑ j : Fin m', f (skip j) = ∑ i ∈ Finset.univ.image skip, f i :=
            (Finset.sum_image (fun a _ b _ hab => hskip_inj hab)).symm
          have himg : Finset.univ.image skip = Finset.univ.erase j0 := by
            ext i
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
              and_true]
            constructor
            · rintro ⟨j, rfl⟩
              exact hskip_ne j
            · exact hskip_surj i
          rw [heq1, himg, ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ j0), hf0, zero_add]
        have hsplit'' : IsConcaveSplit T p (fun j => lam' (skip j)) (fun j => ps (skip j)) := by
          rcases hlam'_split with ⟨_, hlam', hps, hbar⟩
          refine ⟨hm', ⟨fun j => hlam'.1 (skip j), ?_⟩, fun j => hps (skip j), fun x => ?_⟩
          · rw [hsum_drop lam' hlam'_j0, hlam'.2]
          · rw [hsum_drop (fun i => lam' i * ps i x) (by rw [hlam'_j0, zero_mul]), hbar x]
        have hval_eq : ∑ j : Fin m', lam' (skip j) * g T (ps (skip j)) =
            ∑ i : Fin m, lam' i * g T (ps i) :=
          hsum_drop (fun i => lam' i * g T (ps i)) (by rw [hlam'_j0, zero_mul])
        exact le_trans hobj_le (hval_eq ▸ ih m' (by omega) hm'
          (fun j => lam' (skip j)) (fun j => ps (skip j)) hsplit'')

private lemma sum_mul_gHat_le_gHat (T : LossTable) {p : Fin T.X → ℝ}
    {m : ℕ} (hm : 0 < m) {lam : Fin m → ℝ} {ps : Fin m → Fin T.X → ℝ}
    (hsplit : IsConcaveSplit T p lam ps) :
    ∑ i : Fin m, lam i * gHat T (ps i) ≤ gHat T p := by
  classical
  have h_all_splits :
      ∀ (n : Fin m → ℕ) (_hn : ∀ i, 0 < n i)
        (μ : ∀ i, Fin (n i) → ℝ) (qs : ∀ i, Fin (n i) → Fin T.X → ℝ),
        (∀ i, IsConcaveSplit T (ps i) (μ i) (qs i)) →
        ∑ i : Fin m, lam i * (∑ j : Fin (n i), μ i j * g T (qs i j)) ≤ gHat T p := by
    intro n hn μ qs hμ_split
    let M : ℕ := Fintype.card (Σ i : Fin m, Fin (n i))
    have hM_pos : 0 < M := by
      have : Nonempty (Σ i : Fin m, Fin (n i)) :=
        ⟨⟨⟨0, hm⟩, ⟨0, hn ⟨0, hm⟩⟩⟩⟩
      exact Fintype.card_pos
    let e : (Σ i : Fin m, Fin (n i)) ≃ Fin M := Fintype.equivFin _
    let lam_flat : Fin M → ℝ := fun idx =>
      let p_idx := e.symm idx
      lam p_idx.1 * μ p_idx.1 p_idx.2
    let qs_flat : Fin M → Fin T.X → ℝ := fun idx =>
      let p_idx := e.symm idx
      qs p_idx.1 p_idx.2
    have hflat_split : IsConcaveSplit T p lam_flat qs_flat := by
      refine ⟨hM_pos, ⟨fun idx => ?_, ?_⟩, fun idx => ?_, fun x => ?_⟩
      · exact mul_nonneg (hsplit.2.1.1 _) ((hμ_split _).2.1.1 _)
      · calc
          ∑ idx : Fin M, lam_flat idx
              = ∑ p_idx : (Σ i : Fin m, Fin (n i)), lam p_idx.1 * μ p_idx.1 p_idx.2 :=
                Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
          _ = ∑ i : Fin m, ∑ j : Fin (n i), lam i * μ i j := Fintype.sum_sigma _
          _ = ∑ i : Fin m, lam i * ∑ j : Fin (n i), μ i j :=
                Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ i : Fin m, lam i * 1 :=
                Finset.sum_congr rfl (fun i _ => by rw [(hμ_split i).2.1.2])
          _ = 1 := by simpa using hsplit.2.1.2
      · exact (hμ_split _).2.2.1 _
      · calc
          ∑ idx : Fin M, lam_flat idx * qs_flat idx x
              = ∑ p_idx : (Σ i : Fin m, Fin (n i)),
                  (lam p_idx.1 * μ p_idx.1 p_idx.2) * qs p_idx.1 p_idx.2 x :=
                Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
          _ = ∑ i : Fin m, ∑ j : Fin (n i), (lam i * μ i j) * qs i j x := Fintype.sum_sigma _
          _ = ∑ i : Fin m, lam i * ∑ j : Fin (n i), μ i j * qs i j x := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = ∑ i : Fin m, lam i * ps i x :=
                Finset.sum_congr rfl (fun i _ => by rw [(hμ_split i).2.2.2 x])
          _ = p x := hsplit.2.2.2 x
    have hsum_eq :
        ∑ i : Fin m, lam i * (∑ j : Fin (n i), μ i j * g T (qs i j)) =
          ∑ idx : Fin M, lam_flat idx * g T (qs_flat idx) := by
      calc
        ∑ i : Fin m, lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))
            = ∑ i : Fin m, ∑ j : Fin (n i), (lam i * μ i j) * g T (qs i j) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ p_idx : (Σ i : Fin m, Fin (n i)),
              (lam p_idx.1 * μ p_idx.1 p_idx.2) * g T (qs p_idx.1 p_idx.2) :=
              (Fintype.sum_sigma' (fun i j => (lam i * μ i j) * g T (qs i j))).symm
        _ = ∑ idx : Fin M, lam_flat idx * g T (qs_flat idx) :=
              (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
    rw [hsum_eq]
    exact sum_mul_g_le_gHat T M hM_pos lam_flat qs_flat hflat_split
  -- Now promote `∑ j, μ i j * g T (qs i j)` to `gHat T (ps i)` for `i.1 < k`
  have h_step :
      ∀ (k : ℕ), k ≤ m →
        ∀ (n : Fin m → ℕ) (_hn : ∀ i, 0 < n i)
          (μ : ∀ i, Fin (n i) → ℝ) (qs : ∀ i, Fin (n i) → Fin T.X → ℝ),
          (∀ i, IsConcaveSplit T (ps i) (μ i) (qs i)) →
          (∑ i : Fin m,
            if i.1 < k then lam i * gHat T (ps i)
            else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) ≤ gHat T p := by
    intro k
    induction k with
    | zero =>
      intro _ n hn μ qs hμ_split
      have heq :
          (∑ i : Fin m,
            if i.1 < 0 then lam i * gHat T (ps i)
            else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) =
            ∑ i : Fin m, lam i * (∑ j : Fin (n i), μ i j * g T (qs i j)) :=
        Finset.sum_congr rfl (fun i _ => by simp)
      rw [heq]
      exact h_all_splits n hn μ qs hμ_split
    | succ k ih =>
      intro hk n hn μ qs hμ_split
      let i0 : Fin m := ⟨k, hk⟩
      have hrest : ∀ (v : ℝ),
          (∃ (n0 : ℕ) (_ : 0 < n0) (_ : n0 ≤ T.X + 1)
            (μ0 : Fin n0 → ℝ) (qs0 : Fin n0 → Fin T.X → ℝ),
            IsConcaveSplit T (ps i0) μ0 qs0 ∧ v = ∑ j : Fin n0, μ0 j * g T (qs0 j)) →
          lam i0 * v +
            (∑ i ∈ Finset.univ.erase i0,
              if i.1 < k then lam i * gHat T (ps i)
              else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) ≤ gHat T p := by
        rintro v ⟨n0, hn0, _hn0_le, μ0, qs0, hμ0_split, rfl⟩
        let n' : Fin m → ℕ := fun i => if i = i0 then n0 else n i
        have hn' : ∀ i, 0 < n' i := fun i => by
          dsimp [n']
          split_ifs with hi
          · exact hn0
          · exact hn i
        let μ' : ∀ i, Fin (n' i) → ℝ := fun i j =>
          if hi : i = i0 then μ0 ⟨j.1, by simpa [n', hi] using j.2⟩
          else μ i ⟨j.1, by simpa [n', hi] using j.2⟩
        let qs' : ∀ i, Fin (n' i) → Fin T.X → ℝ := fun i j =>
          if hi : i = i0 then qs0 ⟨j.1, by simpa [n', hi] using j.2⟩
          else qs i ⟨j.1, by simpa [n', hi] using j.2⟩
        have hμ'_split : ∀ i, IsConcaveSplit T (ps i) (μ' i) (qs' i) := by
          intro i
          by_cases hi : i = i0
          · subst hi
            rcases hμ0_split with ⟨_, h1, h2, h3⟩
            refine ⟨hn' i0, ⟨fun j => by simp [μ', h1.1], ?_⟩,
              fun j => by simp [qs', h2], fun x => ?_⟩
            · let e0 : Fin (n' i0) ≃ Fin n0 :=
                { toFun := fun j => ⟨j.1, by simpa [n'] using j.2⟩
                  invFun := fun j => ⟨j.1, by simp [n']⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Fintype.sum_equiv e0 (fun j => μ' i0 j) μ0 (fun j => by simp [μ', e0])]
              exact h1.2
            · let e0 : Fin (n' i0) ≃ Fin n0 :=
                { toFun := fun j => ⟨j.1, by simpa [n'] using j.2⟩
                  invFun := fun j => ⟨j.1, by simp [n']⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Fintype.sum_equiv e0 (fun j => μ' i0 j * qs' i0 j x)
                (fun j => μ0 j * qs0 j x) (fun j => by simp [μ', qs', e0])]
              exact h3 x
          · rcases hμ_split i with ⟨_, h1, h2, h3⟩
            refine ⟨hn' i, ⟨fun j => by simp [μ', hi, h1.1], ?_⟩,
              fun j => by simp [qs', hi, h2], fun x => ?_⟩
            · let ei : Fin (n' i) ≃ Fin (n i) :=
                { toFun := fun j => ⟨j.1, by simpa [n', hi] using j.2⟩
                  invFun := fun j => ⟨j.1, by simp [n', hi]⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Fintype.sum_equiv ei (fun j => μ' i j) (μ i) (fun j => by simp [μ', hi, ei])]
              exact h1.2
            · let ei : Fin (n' i) ≃ Fin (n i) :=
                { toFun := fun j => ⟨j.1, by simpa [n', hi] using j.2⟩
                  invFun := fun j => ⟨j.1, by simp [n', hi]⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [Fintype.sum_equiv ei (fun j => μ' i j * qs' i j x)
                (fun j => μ i j * qs i j x) (fun j => by simp [μ', qs', hi, ei])]
              exact h3 x
        have h_ih := ih (Nat.le_of_lt hk) n' hn' μ' qs' hμ'_split
        have hi0_val :
            (if i0.1 < k then lam i0 * gHat T (ps i0)
             else lam i0 * (∑ j : Fin (n' i0), μ' i0 j * g T (qs' i0 j))) =
              lam i0 * (∑ j : Fin n0, μ0 j * g T (qs0 j)) := by
          have hnot : ¬ (i0.1 < k) := by dsimp [i0]; omega
          simp only [hnot, ↓reduceIte]
          congr 1
          let e0 : Fin (n' i0) ≃ Fin n0 :=
            { toFun := fun j => ⟨j.1, by simpa [n'] using j.2⟩
              invFun := fun j => ⟨j.1, by simp [n']⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Fintype.sum_equiv e0 _ _ (fun j => by simp [μ', qs', e0])
        have h_other :
            (∑ i ∈ Finset.univ.erase i0,
              if i.1 < k then lam i * gHat T (ps i)
              else lam i * (∑ j : Fin (n' i), μ' i j * g T (qs' i j))) =
            (∑ i ∈ Finset.univ.erase i0,
              if i.1 < k then lam i * gHat T (ps i)
              else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) := by
          refine Finset.sum_congr rfl (fun i hi_mem => ?_)
          have hi : i ≠ i0 := (Finset.mem_erase.mp hi_mem).1
          by_cases hlt : i.1 < k
          · simp [hlt]
          · simp only [hlt, ↓reduceIte]
            congr 1
            let ei : Fin (n' i) ≃ Fin (n i) :=
              { toFun := fun j => ⟨j.1, by simpa [n', hi] using j.2⟩
                invFun := fun j => ⟨j.1, by simp [n', hi]⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact Fintype.sum_equiv ei _ _ (fun j => by simp [μ', qs', hi, ei])
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0), hi0_val, h_other] at h_ih
        exact h_ih
      have hsup : lam i0 * gHat T (ps i0) +
          (∑ i ∈ Finset.univ.erase i0,
            if i.1 < k then lam i * gHat T (ps i)
            else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) ≤ gHat T p := by
        by_cases hlam0 : lam i0 = 0
        · have h0 := hrest (g T (ps i0)) ⟨1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _),
            fun _ => 1, fun _ => ps i0,
            ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hsplit.2.2.1 i0,
              fun x => by simp⟩, by simp⟩
          rw [hlam0, zero_mul] at h0 ⊢
          exact h0
        · have hlam_pos : 0 < lam i0 := lt_of_le_of_ne (hsplit.2.1.1 i0) (Ne.symm hlam0)
          have hbound : gHat T (ps i0) ≤
              (gHat T p - ∑ i ∈ Finset.univ.erase i0,
                if i.1 < k then lam i * gHat T (ps i)
                else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) / lam i0 := by
            refine csSup_le (gHat_set_nonempty T (hsplit.2.2.1 i0)) (fun v hv => ?_)
            rw [le_div_iff₀ hlam_pos, mul_comm]
            linarith [hrest v hv]
          rw [le_div_iff₀ hlam_pos] at hbound
          linarith
      have hsplit_sum :
          (∑ i : Fin m,
            if i.1 < k + 1 then lam i * gHat T (ps i)
            else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) =
          lam i0 * gHat T (ps i0) +
            (∑ i ∈ Finset.univ.erase i0,
              if i.1 < k then lam i * gHat T (ps i)
              else lam i * (∑ j : Fin (n i), μ i j * g T (qs i j))) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        have hi0_lt : i0.1 < k + 1 := by dsimp [i0]; omega
        simp only [hi0_lt, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl (fun i hi_mem => ?_)
        have hi : i ≠ i0 := (Finset.mem_erase.mp hi_mem).1
        have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
        by_cases hlt : i.1 < k
        · have hlt1 : i.1 < k + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt1]
        · have hnot1 : ¬ (i.1 < k + 1) := by omega
          simp [hlt, hnot1]
      rw [hsplit_sum]
      exact hsup
  have hfinal := h_step m le_rfl (fun _ => 1) (fun _ => Nat.one_pos)
    (fun _ _ => 1) (fun i _ => ps i)
    (fun i => ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩,
      fun _ => hsplit.2.2.1 i, fun x => by simp⟩)
  have heq :
      (∑ i : Fin m,
        if i.1 < m then lam i * gHat T (ps i)
        else lam i * (∑ _j : Fin 1, (1 : ℝ) * g T (ps i))) =
      ∑ i : Fin m, lam i * gHat T (ps i) :=
    Finset.sum_congr rfl (fun i _ => by simp [i.2])
  rw [heq] at hfinal
  exact hfinal

theorem gHat_isConcave (T : LossTable) {p : Fin T.X → ℝ}
    {m : ℕ} (hm : 0 < m) {lam : Fin m → ℝ} {ps : Fin m → Fin T.X → ℝ}
    (hsplit : IsConcaveSplit T p lam ps) :
    ∑ i : Fin m, lam i * gHat T (ps i) ≤ gHat T p :=
  sum_mul_gHat_le_gHat T hm hsplit

/-- Weighted minimax duality `(1.3)` on a nonempty subset `B ⊆ Word T.X b.1` for `J`. -/
theorem weighted_J_minimax (T : LossTable) (b : ℕ+) (B : Finset (Word T.X b.1))
    (hB : B.Nonempty) (l : Word T.X b.1 → ℝ) :
    (∃ dec : JDecoder T b.1, ∀ u ∈ B, ∀ q : Fin b.1 → Fin T.Q,
      (∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ l u) ↔
    (∀ μ : Word T.X b.1 → ℝ, IsProbDist μ → (∀ u, u ∉ B → μ u = 0) →
      (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
        ∑ u : Word T.X b.1, μ u * l u) := by
  classical
  constructor
  · rintro ⟨dec, hdec⟩ μ hμ hsupp
    let μ_i : Fin b.1 → Fin T.X → ℝ := fun i x =>
      ∑ u : Word T.X b.1, if u i = x then μ u else 0
    have hq_ex : ∀ i : Fin b.1, ∃ qi : Fin T.Q, g T (μ_i i) = h_q T (μ_i i) qi := by
      intro i
      obtain ⟨qi, _, hqi⟩ :=
        Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ) (fun q' => h_q T (μ_i i) q')
      exact ⟨qi, hqi⟩
    let q : Fin b.1 → Fin T.Q := fun i => Classical.choose (hq_ex i)
    have hq_spec : ∀ i : Fin b.1, g T (μ_i i) = h_q T (μ_i i) (q i) :=
      fun i => Classical.choose_spec (hq_ex i)
    have hupper :
        ∑ u : Word T.X b.1, μ u * (∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤
        ∑ u : Word T.X b.1, μ u * l u := by
      refine Finset.sum_le_sum (fun u _ => ?_)
      by_cases hu : u ∈ B
      · exact mul_le_mul_of_nonneg_left (hdec u hu q) (hμ.1 u)
      · rw [hsupp u hu, zero_mul, zero_mul]
    have hswap :
        ∑ u : Word T.X b.1, μ u * (∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) =
        ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a *
          (∑ x : Fin T.X, μ_i i x * (T.c x (q i) a : ℝ)) := by
      calc
        ∑ u : Word T.X b.1, μ u * (∑ i : Fin b.1, ∑ a : Fin T.A,
            (dec q i).probs a * (T.c (u i) (q i) a : ℝ))
            = ∑ u : Word T.X b.1, ∑ i : Fin b.1, ∑ a : Fin T.A,
                μ u * ((dec q i).probs a * (T.c (u i) (q i) a : ℝ)) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
        _ = ∑ i : Fin b.1, ∑ u : Word T.X b.1, ∑ a : Fin T.A,
              μ u * ((dec q i).probs a * (T.c (u i) (q i) a : ℝ)) := Finset.sum_comm
        _ = ∑ i : Fin b.1, ∑ a : Fin T.A, ∑ u : Word T.X b.1,
              (dec q i).probs a * (μ u * (T.c (u i) (q i) a : ℝ)) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u _ => by ring))
        _ = ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a *
              (∑ x : Fin T.X, μ_i i x * (T.c x (q i) a : ℝ)) := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => ?_))
              rw [← Finset.mul_sum]
              congr 1
              calc
                ∑ u : Word T.X b.1, μ u * (T.c (u i) (q i) a : ℝ)
                    = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                        (if u i = x then μ u * (T.c x (q i) a : ℝ) else 0) :=
                      Finset.sum_congr rfl (fun u _ => by simp)
                _ = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                      (if u i = x then μ u * (T.c x (q i) a : ℝ) else 0) := Finset.sum_comm
                _ = ∑ x : Fin T.X, μ_i i x * (T.c x (q i) a : ℝ) := by
                      refine Finset.sum_congr rfl (fun x _ => ?_)
                      dsimp [μ_i]
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl (fun u _ => by by_cases h : u i = x <;> simp [h])
    have hlower :
        ∑ i : Fin b.1, g T (μ_i i) ≤
          ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a *
            (∑ x : Fin T.X, μ_i i x * (T.c x (q i) a : ℝ)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [hq_spec i]
      calc
        h_q T (μ_i i) (q i)
            = (∑ a : Fin T.A, (dec q i).probs a) * h_q T (μ_i i) (q i) := by
              rw [(dec q i).sum_one, one_mul]
        _ = ∑ a : Fin T.A, (dec q i).probs a * h_q T (μ_i i) (q i) := Finset.sum_mul _ _ _
        _ ≤ ∑ a : Fin T.A, (dec q i).probs a *
              (∑ x : Fin T.X, μ_i i x * (T.c x (q i) a : ℝ)) := by
            refine Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ?_ ((dec q i).nonneg a))
            exact Finset.inf'_le (fun a' => ∑ x : Fin T.X, μ_i i x * (T.c x (q i) a' : ℝ))
              (Finset.mem_univ a)
    exact le_trans hlower (hswap ▸ hupper)
  · intro hμ_ineq
    -- For each fixed `q`, find `d_q : Fin b.1 → Simplex T.A T.hA` via Sion's minimax theorem.
    have hex_for_q : ∀ q : Fin b.1 → Fin T.Q,
        ∃ d : Fin b.1 → Simplex T.A T.hA, ∀ u ∈ B,
          (∑ i : Fin b.1, ∑ a : Fin T.A, (d i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ l u := by
      intro q
      let X_set : Set (Fin b.1 → Fin T.A → ℝ) := { d | ∀ i, IsProbDist (d i) }
      let Y_set : Set (Word T.X b.1 → ℝ) := probDistSubSet B
      let a0 : Fin T.A := ⟨0, T.hA⟩
      have hX_ne : X_set.Nonempty :=
        ⟨fun _ a => if a = a0 then 1 else 0, fun _ => isProbDist_dirac a0⟩
      have hX_conv : Convex ℝ X_set := by
        intro d₁ hd₁ d₂ hd₂ c₁ c₂ hc₁ hc₂ hsum i
        exact probDistSet_convex (hd₁ i) (hd₂ i) hc₁ hc₂ hsum
      have hX_compact : IsCompact X_set := by
        have hclosed : IsClosed X_set := by
          have heq : X_set = ⋂ i : Fin b.1, { d : Fin b.1 → Fin T.A → ℝ | IsProbDist (d i) } := by
            ext d
            simp [X_set]
          rw [heq]
          refine isClosed_iInter (fun i => ?_)
          exact IsClosed.preimage (f := fun d : Fin b.1 → Fin T.A → ℝ => d i)
            (continuous_apply i) probDistSet_isClosed
        have hsub : X_set ⊆ Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) := by
          intro d hd i _ a _
          exact ⟨(hd i).1 a, isProbDist_le_one (hd i) a⟩
        exact IsCompact.of_isClosed_subset
          (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc)))
          hclosed hsub
      let Φ : (Fin b.1 → Fin T.A → ℝ) → (Word T.X b.1 → ℝ) → ℝ := fun d μ =>
        ∑ u : Word T.X b.1, μ u *
          ((∑ i : Fin b.1, ∑ a : Fin T.A, d i a * (T.c (u i) (q i) a : ℝ)) - l u)
      have hΦ_cont_left : ∀ μ, Continuous (fun d => Φ d μ) := by
        intro μ
        refine continuous_finsetSum Finset.univ (fun u _ => continuous_const.mul ?_)
        refine Continuous.sub ?_ continuous_const
        refine continuous_finsetSum Finset.univ (fun i _ =>
          continuous_finsetSum Finset.univ (fun a _ => ?_))
        exact ((continuous_apply (A := fun _ : Fin T.A => ℝ) a).comp
          (continuous_apply i)).mul continuous_const
      have hΦ_cont_right : ∀ d, Continuous (fun μ => Φ d μ) := by
        intro d
        refine continuous_finsetSum Finset.univ (fun u _ => ?_)
        exact (continuous_apply u).mul continuous_const
      have hΦ_qconv : ∀ μ ∈ Y_set, QuasiconvexOn ℝ X_set (fun d => Φ d μ) := by
        intro μ _
        refine ConvexOn.quasiconvexOn ⟨hX_conv, fun d₁ _ d₂ _ c₁ c₂ _ _ hsum => ?_⟩
        refine le_of_eq ?_
        have hlin : Φ (c₁ • d₁ + c₂ • d₂) μ = c₁ * Φ d₁ μ + c₂ * Φ d₂ μ := by
          dsimp [Φ]
          calc
            ∑ u : Word T.X b.1, μ u *
                ((∑ i : Fin b.1, ∑ a : Fin T.A, (c₁ * d₁ i a + c₂ * d₂ i a) *
                  (T.c (u i) (q i) a : ℝ)) - l u)
                = ∑ u : Word T.X b.1,
                    (c₁ * (μ u * ((∑ i : Fin b.1, ∑ a : Fin T.A, d₁ i a *
                      (T.c (u i) (q i) a : ℝ)) - l u)) +
                     c₂ * (μ u * ((∑ i : Fin b.1, ∑ a : Fin T.A, d₂ i a *
                      (T.c (u i) (q i) a : ℝ)) - l u))) := by
                  refine Finset.sum_congr rfl (fun u _ => ?_)
                  have heq_l : l u = c₁ * l u + c₂ * l u := by
                    calc l u = (c₁ + c₂) * l u := by rw [hsum, one_mul]
                      _ = c₁ * l u + c₂ * l u := add_mul _ _ _
                  have hsum_i :
                      ∑ i : Fin b.1, ∑ a : Fin T.A, (c₁ * d₁ i a + c₂ * d₂ i a) *
                        (T.c (u i) (q i) a : ℝ) =
                      c₁ * (∑ i : Fin b.1, ∑ a : Fin T.A, d₁ i a * (T.c (u i) (q i) a : ℝ)) +
                      c₂ * (∑ i : Fin b.1, ∑ a : Fin T.A, d₂ i a * (T.c (u i) (q i) a : ℝ)) := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl (fun i _ => ?_)
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl (fun a _ => by ring)
                  rw [hsum_i]
                  nth_rw 1 [heq_l]
                  ring
            _ = c₁ * Φ d₁ μ + c₂ * Φ d₂ μ := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simpa [smul_eq_mul] using hlin
      have hΦ_qconc : ∀ d ∈ X_set, QuasiconcaveOn ℝ Y_set (fun μ => Φ d μ) := by
        intro d _
        refine ConcaveOn.quasiconcaveOn ⟨probDistSubSet_convex B, fun μ₁ _ μ₂ _ c₁ c₂ _ _ hsum =>
            ?_⟩
        refine le_of_eq ?_
        have hlin : Φ d (c₁ • μ₁ + c₂ • μ₂) = c₁ * Φ d μ₁ + c₂ * Φ d μ₂ := by
          dsimp [Φ]
          calc
            ∑ u : Word T.X b.1, (c₁ * μ₁ u + c₂ * μ₂ u) *
                ((∑ i : Fin b.1, ∑ a : Fin T.A, d i a * (T.c (u i) (q i) a : ℝ)) - l u)
                = ∑ u : Word T.X b.1,
                    (c₁ * (μ₁ u * ((∑ i : Fin b.1, ∑ a : Fin T.A, d i a *
                      (T.c (u i) (q i) a : ℝ)) - l u)) +
                     c₂ * (μ₂ u * ((∑ i : Fin b.1, ∑ a : Fin T.A, d i a *
                      (T.c (u i) (q i) a : ℝ)) - l u))) := by
                  refine Finset.sum_congr rfl (fun u _ => by ring)
            _ = c₁ * Φ d μ₁ + c₂ * Φ d μ₂ := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simpa [smul_eq_mul] using hlin.symm
      obtain ⟨dStar, hdStar, μStar, hμStar, hsaddle⟩ :=
        Sion.exists_isSaddlePointOn hX_ne hX_conv hX_compact
          (fun μ _ => (hΦ_cont_left μ).continuousOn.lowerSemicontinuousOn) hΦ_qconv
          (probDistSubSet_convex B) (probDistSubSet_nonempty hB) (probDistSubSet_isCompact B)
          (fun d _ => (hΦ_cont_right d).continuousOn.upperSemicontinuousOn) hΦ_qconc
      -- Construct best response `d₀` to `μStar`
      let μStar_i : Fin b.1 → Fin T.X → ℝ := fun i x =>
        ∑ u : Word T.X b.1, if u i = x then μStar u else 0
      have ha_best : ∀ i : Fin b.1, ∃ a_i : Fin T.A,
          ∑ x : Fin T.X, μStar_i i x * (T.c x (q i) a_i : ℝ) = h_q T (μStar_i i) (q i) := by
        intro i
        obtain ⟨a_i, _, ha_i⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA)
          (fun a : Fin T.A => ∑ x : Fin T.X, μStar_i i x * (T.c x (q i) a : ℝ))
        exact ⟨a_i, ha_i.symm⟩
      let d₀ : Fin b.1 → Fin T.A → ℝ := fun i =>
        (diracSimplex T.hA (Classical.choose (ha_best i))).probs
      have hd₀ : d₀ ∈ X_set := fun i => isProbDist_of_simplex _
      have hΦ_d0 : Φ d₀ μStar ≤ 0 := by
        have hswap0 :
            Φ d₀ μStar = (∑ i : Fin b.1, h_q T (μStar_i i) (q i)) - ∑ u : Word T.X b.1,
                μStar u * l u := by
          dsimp [Φ]
          calc
            ∑ u : Word T.X b.1, μStar u *
                ((∑ i : Fin b.1, ∑ a : Fin T.A, d₀ i a * (T.c (u i) (q i) a : ℝ)) - l u)
                = (∑ u : Word T.X b.1, μStar u *
                    (∑ i : Fin b.1, ∑ a : Fin T.A, d₀ i a * (T.c (u i) (q i) a : ℝ))) -
                  ∑ u : Word T.X b.1, μStar u * l u := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl (fun u _ => by ring)
            _ = (∑ i : Fin b.1, ∑ a : Fin T.A, d₀ i a *
                  (∑ x : Fin T.X, μStar_i i x * (T.c x (q i) a : ℝ))) -
                ∑ u : Word T.X b.1, μStar u * l u := by
                  congr 1
                  calc
                    ∑ u : Word T.X b.1, μStar u *
                        (∑ i : Fin b.1, ∑ a : Fin T.A, d₀ i a * (T.c (u i) (q i) a : ℝ))
                        = ∑ i : Fin b.1, ∑ a : Fin T.A, d₀ i a *
                            (∑ u : Word T.X b.1, μStar u * (T.c (u i) (q i) a : ℝ)) := by
                          simp_rw [Finset.mul_sum]
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl (fun i _ => ?_)
                          rw [Finset.sum_comm]
                          refine Finset.sum_congr rfl (fun a _ => ?_)
                          refine Finset.sum_congr rfl (fun u _ => by ring)
                    _ = ∑ i : Fin b.1, ∑ a : Fin T.A, d₀ i a *
                          (∑ x : Fin T.X, μStar_i i x * (T.c x (q i) a : ℝ)) := by
                          refine Finset.sum_congr rfl (fun i _ =>
                              Finset.sum_congr rfl (fun a _ => ?_))
                          congr 1
                          calc
                            ∑ u : Word T.X b.1, μStar u * (T.c (u i) (q i) a : ℝ)
                                = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                                    (if u i = x then μStar u * (T.c x (q i) a : ℝ) else 0) :=
                                  Finset.sum_congr rfl (fun u _ => by simp)
                            _ = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                                  (if u i = x then μStar u * (T.c x (q i) a : ℝ) else 0) :=
                                      Finset.sum_comm
                            _ = ∑ x : Fin T.X, μStar_i i x * (T.c x (q i) a : ℝ) := by
                                  refine Finset.sum_congr rfl (fun x _ => ?_)
                                  dsimp [μStar_i]
                                  rw [Finset.sum_mul]
                                  refine Finset.sum_congr rfl (fun u _ => by by_cases h : u i =
                                      x <;> simp [h])
            _ = (∑ i : Fin b.1, h_q T (μStar_i i) (q i)) - ∑ u : Word T.X b.1, μStar u * l u := by
                  congr 1
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  have hspec := Classical.choose_spec (ha_best i)
                  dsimp [d₀, diracSimplex]
                  simp [hspec]
        rw [hswap0]
        have h_le_g : ∑ i : Fin b.1, h_q T (μStar_i i) (q i) ≤ ∑ i : Fin b.1, g T (μStar_i i) :=
          Finset.sum_le_sum (fun i _ =>
              Finset.le_sup' (fun q' => h_q T (μStar_i i) q') (Finset.mem_univ (q i)))
        linarith [hμ_ineq μStar hμStar.1 hμStar.2]
      refine ⟨fun i => ⟨dStar i, (hdStar i).1, (hdStar i).2⟩, fun u0 hu0 => ?_⟩
      let μu0 : Word T.X b.1 → ℝ := fun u => if u = u0 then 1 else 0
      have hμu0 : μu0 ∈ Y_set := ⟨isProbDist_dirac u0, fun u hu => by
        have hne : u ≠ u0 := fun heq => hu (heq ▸ hu0)
        simp [μu0, hne]⟩
      have hs := le_trans (hsaddle d₀ hd₀ μu0 hμu0) hΦ_d0
      dsimp [Φ, μu0] at hs
      simpa using hs
    exact ⟨fun q => Classical.choose (hex_for_q q), fun u hu q =>
        Classical.choose_spec (hex_for_q q) u hu⟩

/-- Upper-vector duality `(1.3)` characterization. -/
theorem upperVector_duality (T : LossTable) (b : ℕ+) (l : Word T.X b.1 → ℝ) :
    IsUpperVector T b l ↔
      (∀ u, 0 ≤ l u) ∧ (∀ u, l u ≤ (b.1 : ℝ)) ∧
      ∃ dec : JDecoder T b.1, ∀ u : Word T.X b.1, ∀ q : Fin b.1 → Fin T.Q,
        (∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ l u := by
  have hne : (Finset.univ : Finset (Word T.X b.1)).Nonempty :=
    ⟨(word_nonempty T b).some, Finset.mem_univ _⟩
  have heq := weighted_J_minimax T b Finset.univ hne l
  constructor
  · rintro ⟨h0, h1, hμ⟩
    obtain ⟨dec, hdec⟩ := heq.mpr (fun μ hμ_prob _ => hμ μ hμ_prob)
    exact ⟨h0, h1, dec, fun u q => hdec u (Finset.mem_univ u) q⟩
  · rintro ⟨h0, h1, dec, hdec⟩
    refine ⟨h0, h1, fun μ hμ => ?_⟩
    exact heq.mp ⟨dec, fun u _ q => hdec u q⟩ μ hμ (fun u hu => (hu (Finset.mem_univ u)).elim)

/-- `(1.2)` Minimax exchange for `J`. -/
theorem posterior_risk_1_2_J (T : LossTable) (b : ℕ+) (D : ℚ) (B : Finset (Word T.X b.1))
    (hB : B.Nonempty) :
    (∃ dec : JDecoder T b.1, IsJFeasible T b D B dec) ↔
    ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ → (∀ u, u ∉ B → μ u = 0) →
      (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
        (b.1 : ℝ) * (D : ℝ) := by
  have heq := weighted_J_minimax T b B hB (fun _ => (b.1 : ℝ) * (D : ℝ))
  constructor
  · intro h μ hμ hsupp
    have hle := heq.mp h μ hμ hsupp
    have hrhs : (∑ u : Word T.X b.1, μ u * ((b.1 : ℝ) * (D : ℝ))) = (b.1 : ℝ) * (D : ℝ) := by
      rw [← Finset.sum_mul, hμ.2, one_mul]
    linarith
  · intro h
    refine heq.mpr (fun μ hμ hsupp => ?_)
    have hrhs : (∑ u : Word T.X b.1, μ u * ((b.1 : ℝ) * (D : ℝ))) = (b.1 : ℝ) * (D : ℝ) := by
      rw [← Finset.sum_mul, hμ.2, one_mul]
    rw [hrhs]
    exact h μ hμ hsupp

private lemma sum_prod_single_coord {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (φ : ι → κ → ℝ) (hφ : ∀ j, ∑ y : κ, φ j y = 1) (i : ι) (ψ : κ → ℝ) :
    ∑ q : ι → κ, (∏ j : ι, φ j (q j)) * ψ (q i) = ∑ y : κ, φ i y * ψ y := by
  let φ' : ι → κ → ℝ := fun j y => if j = i then φ j y * ψ y else φ j y
  have hprod : ∀ q : ι → κ, (∏ j : ι, φ j (q j)) * ψ (q i) = ∏ j : ι, φ' j (q j) := by
    intro q
    rw [← Finset.mul_prod_erase Finset.univ (fun j => φ j (q j)) (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => φ' j (q j)) (Finset.mem_univ i)]
    have hi_eq : φ' i (q i) = φ i (q i) * ψ (q i) := by simp [φ']
    have hrest : ∏ j ∈ Finset.univ.erase i, φ' j (q j) = ∏ j ∈ Finset.univ.erase i, φ j (q j) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [φ', hne]
    rw [hi_eq, hrest]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum φ']
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ y : κ, φ' j y) (Finset.mem_univ i)]
  have hsum_i : ∑ y : κ, φ' i y = ∑ y : κ, φ i y * ψ y := by
    refine Finset.sum_congr rfl (fun y _ => by simp [φ'])
  have hsum_other : ∏ j ∈ Finset.univ.erase i, ∑ y : κ, φ' j y = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have heq : ∑ y : κ, φ' j y = ∑ y : κ, φ j y :=
      Finset.sum_congr rfl (fun y _ => by simp [φ', hne])
    rw [heq, hφ j]
  rw [hsum_i, hsum_other, mul_one]

/-- `(1.2)` Minimax exchange for `L`. -/
theorem posterior_risk_1_2_L (T : LossTable) (b : ℕ+) (D : ℚ) (B : Finset (Word T.X b.1))
    (hB : B.Nonempty) :
    (∃ dec : LDecoder T b.1, IsLFeasible T b D B dec) ↔
    ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ → (∀ u, u ∉ B → μ u = 0) →
      (∑ i : Fin b.1, gHat T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
        (b.1 : ℝ) * (D : ℝ) := by
  classical
  constructor
  · rintro ⟨dec, hdec⟩ μ hμ hsupp
    let μ_i : Fin b.1 → Fin T.X → ℝ := fun i x =>
      ∑ u : Word T.X b.1, if u i = x then μ u else 0
    -- For fixed arbitrary choices of finite concave splits of `μ_i i`, prove sum ≤ b * D.
    have hsplit_bound :
        ∀ (n : Fin b.1 → ℕ) (_hn : ∀ i, 0 < n i) (_hle : ∀ i, n i ≤ T.X + 1)
          (lam : ∀ i, Fin (n i) → ℝ) (ps : ∀ i, Fin (n i) → Fin T.X → ℝ),
          (∀ i, IsConcaveSplit T (μ_i i) (lam i) (ps i)) →
          ∑ i : Fin b.1, ∑ j : Fin (n i), lam i j * g T (ps i j) ≤ (b.1 : ℝ) * (D : ℝ) := by
      intro n _hn _hle lam ps hsplit
      have hq_ex : ∀ (i : Fin b.1) (j : Fin (n i)),
          ∃ qij : Fin T.Q, g T (ps i j) = h_q T (ps i j) qij := by
        intro i j
        obtain ⟨qij, _, hqij⟩ :=
          Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ) (fun q' => h_q T (ps i j) q')
        exact ⟨qij, hqij⟩
      let q_of : ∀ (i : Fin b.1), Fin (n i) → Fin T.Q :=
        fun i j => Classical.choose (hq_ex i j)
      have hq_spec : ∀ i j, g T (ps i j) = h_q T (ps i j) (q_of i j) :=
        fun i j => Classical.choose_spec (hq_ex i j)
      let q0 : Fin T.Q := ⟨0, T.hQ⟩
      let κ : Fin b.1 → Fin T.X → Fin T.Q → ℝ := fun i x qi =>
        if μ_i i x = 0 then (if qi = q0 then 1 else 0)
        else (∑ j : Fin (n i), if q_of i j = qi then lam i j * ps i j x else 0) / μ_i i x
      have hκ_prob : ∀ i x, IsProbDist (κ i x) := by
        intro i x
        by_cases hx : μ_i i x = 0
        · refine ⟨fun qi => by dsimp [κ]; simp only [hx, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
          have heq : ∑ qi : Fin T.Q, κ i x qi = ∑ qi : Fin T.Q, (if qi = q0 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun qi _ => by dsimp [κ]; simp only [hx, ↓reduceIte])
          rw [heq]
          simp
        · have hx_pos : 0 < μ_i i x :=
            lt_of_le_of_ne (marginal_isProbDist hμ i |>.1 x) (Ne.symm hx)
          refine ⟨fun qi => ?_, ?_⟩
          · dsimp [κ]
            simp only [hx, ↓reduceIte]
            refine div_nonneg (Finset.sum_nonneg (fun j _ => ?_)) hx_pos.le
            split_ifs
            · exact mul_nonneg ((hsplit i).2.1.1 j) ((hsplit i).2.2.1 j |>.1 x)
            · exact le_rfl
          · have heq :
                ∑ qi : Fin T.Q, κ i x qi =
                  (∑ qi : Fin T.Q, ∑ j : Fin (n i),
                    if q_of i j = qi then lam i j * ps i j x else 0) / μ_i i x := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun qi _ => by dsimp [κ]; simp only [hx, ↓reduceIte])
            rw [heq, Finset.sum_comm]
            have hinner :
                (∑ j : Fin (n i), ∑ qi : Fin T.Q,
                  if q_of i j = qi then lam i j * ps i j x else 0) = μ_i i x := by
              have hpt : ∀ j : Fin (n i),
                  (∑ qi : Fin T.Q, if q_of i j = qi then lam i j * ps i j x else 0) =
                    lam i j * ps i j x := fun j => by simp
              rw [Finset.sum_congr rfl (fun j _ => hpt j), (hsplit i).2.2.2 x]
            rw [hinner, div_self hx]
      -- Average `IsLFeasible` over `u` weighted by `μ u` and `q` weighted by `∏ i, κ i (u i) (q i)`
      have hfeas_avg :
          ∑ u : Word T.X b.1, μ u * ∑ q : Fin b.1 → Fin T.Q,
            (∏ i : Fin b.1, κ i (u i) (q i)) *
              (∑ i : Fin b.1, ∑ a : Fin T.A, (dec i (q i)).probs a * (T.c (u i) (q i) a : ℝ)) ≤
          (b.1 : ℝ) * (D : ℝ) := by
        have hstep1 :
            ∑ u : Word T.X b.1, μ u * ∑ q : Fin b.1 → Fin T.Q,
              (∏ i : Fin b.1, κ i (u i) (q i)) *
                (∑ i : Fin b.1, ∑ a : Fin T.A, (dec i (q i)).probs a * (T.c (u i) (q i) a : ℝ)) ≤
            ∑ u : Word T.X b.1, μ u * ∑ q : Fin b.1 → Fin T.Q,
              (∏ i : Fin b.1, κ i (u i) (q i)) * ((b.1 : ℝ) * (D : ℝ)) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          by_cases hu : u ∈ B
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun q _ => ?_)) (hμ.1 u)
            refine mul_le_mul_of_nonneg_left (hdec u hu q) ?_
            exact Finset.prod_nonneg (fun i _ => (hκ_prob i (u i)).1 (q i))
          · rw [hsupp u hu, zero_mul, zero_mul]
        have hrhs :
            ∑ u : Word T.X b.1, μ u * ∑ q : Fin b.1 → Fin T.Q,
              (∏ i : Fin b.1, κ i (u i) (q i)) * ((b.1 : ℝ) * (D : ℝ)) =
            (b.1 : ℝ) * (D : ℝ) := by
          have hq_one : ∀ u : Word T.X b.1,
              ∑ q : Fin b.1 → Fin T.Q,
                (∏ i : Fin b.1, κ i (u i) (q i)) * ((b.1 : ℝ) * (D : ℝ)) = (b.1 : ℝ) * (D : ℝ) := by
            intro u
            rw [← Finset.sum_mul, ← Fintype.prod_sum (fun i qi => κ i (u i) qi)]
            have hprod1 : ∏ i : Fin b.1, ∑ qi : Fin T.Q, κ i (u i) qi = 1 :=
              Finset.prod_eq_one (fun i _ => (hκ_prob i (u i)).2)
            rw [hprod1, one_mul]
          simp_rw [hq_one]
          rw [← Finset.sum_mul, hμ.2, one_mul]
        exact le_trans hstep1 (le_of_eq hrhs)
      have hlhs_eq :
          ∑ u : Word T.X b.1, μ u * ∑ q : Fin b.1 → Fin T.Q,
            (∏ i : Fin b.1, κ i (u i) (q i)) *
              (∑ i : Fin b.1, ∑ a : Fin T.A, (dec i (q i)).probs a * (T.c (u i) (q i) a : ℝ)) =
          ∑ i : Fin b.1, ∑ j : Fin (n i), lam i j *
            (∑ x : Fin T.X, ps i j x * ∑ a : Fin T.A,
              (dec i (q_of i j)).probs a * (T.c x (q_of i j) a : ℝ)) := by
        calc
          ∑ u : Word T.X b.1, μ u * ∑ q : Fin b.1 → Fin T.Q,
              (∏ j : Fin b.1, κ j (u j) (q j)) *
                (∑ i : Fin b.1, ∑ a : Fin T.A, (dec i (q i)).probs a * (T.c (u i) (q i) a : ℝ))
              = ∑ u : Word T.X b.1, ∑ i : Fin b.1, μ u *
                  ∑ q : Fin b.1 → Fin T.Q, (∏ j : Fin b.1, κ j (u j) (q j)) *
                    (∑ a : Fin T.A, (dec i (q i)).probs a * (T.c (u i) (q i) a : ℝ)) := by
                refine Finset.sum_congr rfl (fun u _ => ?_)
                have hswap_q :
                    ∑ q : Fin b.1 → Fin T.Q,
                      (∏ j : Fin b.1, κ j (u j) (q j)) *
                        (∑ i : Fin b.1, ∑ a : Fin T.A, (dec i (q i)).probs a *
                            (T.c (u i) (q i) a : ℝ)) =
                    ∑ i : Fin b.1, ∑ q : Fin b.1 → Fin T.Q,
                      (∏ j : Fin b.1, κ j (u j) (q j)) *
                        (∑ a : Fin T.A, (dec i (q i)).probs a * (T.c (u i) (q i) a : ℝ)) := by
                  simp_rw [Finset.mul_sum]
                  exact Finset.sum_comm
                rw [hswap_q, Finset.mul_sum]
          _ = ∑ i : Fin b.1, ∑ u : Word T.X b.1, μ u *
                ∑ qi : Fin T.Q, κ i (u i) qi *
                  (∑ a : Fin T.A, (dec i qi).probs a * (T.c (u i) qi a : ℝ)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ => ?_))
                congr 1
                exact sum_prod_single_coord (fun j qi => κ j (u j) qi)
                  (fun j => (hκ_prob j (u j)).2) i
                  (fun qi => ∑ a : Fin T.A, (dec i qi).probs a * (T.c (u i) qi a : ℝ))
          _ = ∑ i : Fin b.1, ∑ x : Fin T.X, μ_i i x *
                ∑ qi : Fin T.Q, κ i x qi *
                  (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                calc
                  ∑ u : Word T.X b.1, μ u *
                      ∑ qi : Fin T.Q, κ i (u i) qi *
                        (∑ a : Fin T.A, (dec i qi).probs a * (T.c (u i) qi a : ℝ))
                      = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                          if u i = x then μ u * ∑ qi : Fin T.Q, κ i x qi *
                            (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ))
                          else 0 := by
                        refine Finset.sum_congr rfl (fun u _ => ?_)
                        simp
                  _ = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                        if u i = x then μ u * ∑ qi : Fin T.Q, κ i x qi *
                          (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ))
                        else 0 := Finset.sum_comm
                  _ = ∑ x : Fin T.X, μ_i i x *
                        ∑ qi : Fin T.Q, κ i x qi *
                          (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ)) := by
                        refine Finset.sum_congr rfl (fun x _ => ?_)
                        dsimp [μ_i]
                        rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl (fun u _ => by by_cases h : u i =
                            x <;> simp [h])
          _ = ∑ i : Fin b.1, ∑ j : Fin (n i), lam i j *
                (∑ x : Fin T.X, ps i j x * ∑ a : Fin T.A,
                  (dec i (q_of i j)).probs a * (T.c x (q_of i j) a : ℝ)) := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                have h_x : ∀ x : Fin T.X,
                    μ_i i x * ∑ qi : Fin T.Q, κ i x qi *
                        (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ)) =
                      ∑ j : Fin (n i), lam i j * ps i j x *
                        (∑ a : Fin T.A, (dec i (q_of i j)).probs a * (T.c x (q_of i j) a : ℝ)) := by
                  intro x
                  by_cases hx : μ_i i x = 0
                  · have hps0 : ∀ j : Fin (n i), lam i j * ps i j x = 0 := by
                      have hsum_nn :
                          ∑ j : Fin (n i), lam i j * ps i j x = 0 := by
                        rw [(hsplit i).2.2.2 x, hx]
                      intro j
                      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
                        mul_nonneg ((hsplit i).2.1.1 j') ((hsplit i).2.2.1 j' |>.1 x))).mp
                        hsum_nn j (Finset.mem_univ j)
                    rw [hx, zero_mul]
                    symm
                    refine Finset.sum_eq_zero (fun j _ => by rw [hps0 j, zero_mul])
                  · rw [Finset.mul_sum]
                    have heq1 :
                        ∑ qi : Fin T.Q, μ_i i x * (κ i x qi *
                          (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ))) =
                        ∑ qi : Fin T.Q, ∑ j : Fin (n i),
                          if q_of i j = qi then
                            lam i j * ps i j x *
                              (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ))
                          else 0 := by
                      refine Finset.sum_congr rfl (fun qi _ => ?_)
                      dsimp [κ]
                      simp only [hx, ↓reduceIte]
                      have hmul :
                          μ_i i x * ((∑ j : Fin (n i),
                            if q_of i j = qi then lam i j * ps i j x else 0) / μ_i i x *
                              (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ))) =
                          (∑ j : Fin (n i), if q_of i j = qi then lam i j * ps i j x else 0) *
                            (∑ a : Fin T.A, (dec i qi).probs a * (T.c x qi a : ℝ)) := by
                        field_simp [hx]
                      rw [hmul, Finset.sum_mul]
                      refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
                    rw [heq1, Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun j _ => ?_)
                    simp
                simp_rw [h_x]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun x _ => by ring)
      have h_lower :
          ∑ i : Fin b.1, ∑ j : Fin (n i), lam i j * g T (ps i j) ≤
            ∑ i : Fin b.1, ∑ j : Fin (n i), lam i j *
              (∑ x : Fin T.X, ps i j x * ∑ a : Fin T.A,
                (dec i (q_of i j)).probs a * (T.c x (q_of i j) a : ℝ)) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        refine mul_le_mul_of_nonneg_left ?_ ((hsplit i).2.1.1 j)
        rw [hq_spec i j]
        have hswap_a :
            ∑ x : Fin T.X, ps i j x * ∑ a : Fin T.A,
                (dec i (q_of i j)).probs a * (T.c x (q_of i j) a : ℝ) =
              ∑ a : Fin T.A, (dec i (q_of i j)).probs a *
                ∑ x : Fin T.X, ps i j x * (T.c x (q_of i j) a : ℝ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => by ring))
        rw [hswap_a]
        calc
          h_q T (ps i j) (q_of i j)
              = ∑ a : Fin T.A, (dec i (q_of i j)).probs a * h_q T (ps i j) (q_of i j) := by
                rw [← Finset.sum_mul, (dec i (q_of i j)).sum_one, one_mul]
          _ ≤ ∑ a : Fin T.A, (dec i (q_of i j)).probs a *
                ∑ x : Fin T.X, ps i j x * (T.c x (q_of i j) a : ℝ) := by
              refine Finset.sum_le_sum (fun a _ =>
                mul_le_mul_of_nonneg_left ?_ ((dec i (q_of i j)).nonneg a))
              exact Finset.inf'_le (fun a' => ∑ x : Fin T.X, ps i j x * (T.c x (q_of i j) a' : ℝ))
                (Finset.mem_univ a)
      exact le_trans h_lower (hlhs_eq ▸ hfeas_avg)
    -- Promote `∑ j, lam i j * g T (ps i j)` to `gHat T (μ_i i)` coordinate by coordinate
    have h_step :
        ∀ (k : ℕ), k ≤ b.1 →
          ∀ (n : Fin b.1 → ℕ) (_hn : ∀ i, 0 < n i) (_hle : ∀ i, n i ≤ T.X + 1)
            (lam : ∀ i, Fin (n i) → ℝ) (ps : ∀ i, Fin (n i) → Fin T.X → ℝ),
            (∀ i, IsConcaveSplit T (μ_i i) (lam i) (ps i)) →
            (∑ i : Fin b.1,
              if i.1 < k then gHat T (μ_i i)
              else ∑ j : Fin (n i), lam i j * g T (ps i j)) ≤ (b.1 : ℝ) * (D : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _ n hn hle lam ps hsplit
        have heq :
            (∑ i : Fin b.1,
              if i.1 < 0 then gHat T (μ_i i)
              else ∑ j : Fin (n i), lam i j * g T (ps i j)) =
              ∑ i : Fin b.1, ∑ j : Fin (n i), lam i j * g T (ps i j) :=
          Finset.sum_congr rfl (fun i _ => by simp)
        rw [heq]
        exact hsplit_bound n hn hle lam ps hsplit
      | succ k ih =>
        intro hk n hn hle lam ps hsplit
        let i0 : Fin b.1 := ⟨k, hk⟩
        have hsup : gHat T (μ_i i0) +
            (∑ i ∈ Finset.univ.erase i0,
              if i.1 < k then gHat T (μ_i i)
              else ∑ j : Fin (n i), lam i j * g T (ps i j)) ≤ (b.1 : ℝ) * (D : ℝ) := by
          have hbound : gHat T (μ_i i0) ≤
              (b.1 : ℝ) * (D : ℝ) - ∑ i ∈ Finset.univ.erase i0,
                if i.1 < k then gHat T (μ_i i)
                else ∑ j : Fin (n i), lam i j * g T (ps i j) := by
            refine csSup_le (gHat_set_nonempty T (marginal_isProbDist hμ i0)) ?_
            rintro v ⟨n0, hn0, hn0_le, lam0, ps0, hsplit0, rfl⟩
            let n' : Fin b.1 → ℕ := fun i => if i = i0 then n0 else n i
            have hn' : ∀ i, 0 < n' i := fun i => by
              dsimp [n']; split_ifs <;> [exact hn0; exact hn i]
            have hle' : ∀ i, n' i ≤ T.X + 1 := fun i => by
              dsimp [n']; split_ifs <;> [exact hn0_le; exact hle i]
            let lam' : ∀ i, Fin (n' i) → ℝ := fun i j =>
              if hi : i = i0 then lam0 ⟨j.1, by simpa [n', hi] using j.2⟩
              else lam i ⟨j.1, by simpa [n', hi] using j.2⟩
            let ps' : ∀ i, Fin (n' i) → Fin T.X → ℝ := fun i j =>
              if hi : i = i0 then ps0 ⟨j.1, by simpa [n', hi] using j.2⟩
              else ps i ⟨j.1, by simpa [n', hi] using j.2⟩
            have hsplit' : ∀ i, IsConcaveSplit T (μ_i i) (lam' i) (ps' i) := by
              intro i
              by_cases hi : i = i0
              · subst hi
                rcases hsplit0 with ⟨_, h1, h2, h3⟩
                refine ⟨hn' i0, ⟨fun j => by simp [lam', h1.1], ?_⟩,
                  fun j => by simp [ps', h2], fun x => ?_⟩
                · let e0 : Fin (n' i0) ≃ Fin n0 :=
                    { toFun := fun j => ⟨j.1, by simpa [n'] using j.2⟩
                      invFun := fun j => ⟨j.1, by simp [n']⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  rw [Fintype.sum_equiv e0 (fun j => lam' i0 j) lam0 (fun j =>
                      by simp [lam', e0])]
                  exact h1.2
                · let e0 : Fin (n' i0) ≃ Fin n0 :=
                    { toFun := fun j => ⟨j.1, by simpa [n'] using j.2⟩
                      invFun := fun j => ⟨j.1, by simp [n']⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  rw [Fintype.sum_equiv e0 (fun j => lam' i0 j * ps' i0 j x)
                    (fun j => lam0 j * ps0 j x) (fun j => by simp [lam', ps', e0])]
                  exact h3 x
              · rcases hsplit i with ⟨_, h1, h2, h3⟩
                refine ⟨hn' i, ⟨fun j => by simp [lam', hi, h1.1], ?_⟩,
                  fun j => by simp [ps', hi, h2], fun x => ?_⟩
                · let ei : Fin (n' i) ≃ Fin (n i) :=
                    { toFun := fun j => ⟨j.1, by simpa [n', hi] using j.2⟩
                      invFun := fun j => ⟨j.1, by simp [n', hi]⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  rw [Fintype.sum_equiv ei (fun j => lam' i j) (lam i) (fun j =>
                      by simp [lam', hi, ei])]
                  exact h1.2
                · let ei : Fin (n' i) ≃ Fin (n i) :=
                    { toFun := fun j => ⟨j.1, by simpa [n', hi] using j.2⟩
                      invFun := fun j => ⟨j.1, by simp [n', hi]⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  rw [Fintype.sum_equiv ei (fun j => lam' i j * ps' i j x)
                    (fun j => lam i j * ps i j x) (fun j => by simp [lam', ps', hi, ei])]
                  exact h3 x
            have h_ih := ih (Nat.le_of_lt hk) n' hn' hle' lam' ps' hsplit'
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)] at h_ih
            have hnot : ¬ (i0.1 < k) := by dsimp [i0]; omega
            simp only [hnot, ↓reduceIte] at h_ih
            have hi0_eq :
                (∑ j : Fin (n' i0), lam' i0 j * g T (ps' i0 j)) =
                  ∑ j : Fin n0, lam0 j * g T (ps0 j) := by
              let e0 : Fin (n' i0) ≃ Fin n0 :=
                { toFun := fun j => ⟨j.1, by simpa [n'] using j.2⟩
                  invFun := fun j => ⟨j.1, by simp [n']⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              exact Fintype.sum_equiv e0 _ _ (fun j => by simp [lam', ps', e0])
            have hother :
                (∑ i ∈ Finset.univ.erase i0,
                  if i.1 < k then gHat T (μ_i i)
                  else ∑ j : Fin (n' i), lam' i j * g T (ps' i j)) =
                (∑ i ∈ Finset.univ.erase i0,
                  if i.1 < k then gHat T (μ_i i)
                  else ∑ j : Fin (n i), lam i j * g T (ps i j)) := by
              refine Finset.sum_congr rfl (fun i hi_mem => ?_)
              have hi : i ≠ i0 := (Finset.mem_erase.mp hi_mem).1
              by_cases hlt : i.1 < k
              · simp [hlt]
              · simp only [hlt, ↓reduceIte]
                let ei : Fin (n' i) ≃ Fin (n i) :=
                  { toFun := fun j => ⟨j.1, by simpa [n', hi] using j.2⟩
                    invFun := fun j => ⟨j.1, by simp [n', hi]⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
                exact Fintype.sum_equiv ei _ _ (fun j => by simp [lam', ps', hi, ei])
            rw [hi0_eq, hother] at h_ih
            linarith
          linarith
        have hsplit_sum :
            (∑ i : Fin b.1,
              if i.1 < k + 1 then gHat T (μ_i i)
              else ∑ j : Fin (n i), lam i j * g T (ps i j)) =
            gHat T (μ_i i0) +
              (∑ i ∈ Finset.univ.erase i0,
                if i.1 < k then gHat T (μ_i i)
                else ∑ j : Fin (n i), lam i j * g T (ps i j)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
          have hi0_lt : i0.1 < k + 1 := by dsimp [i0]; omega
          simp only [hi0_lt, ↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl (fun i hi_mem => ?_)
          have hi : i ≠ i0 := (Finset.mem_erase.mp hi_mem).1
          have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : i.1 < k
          · have hlt1 : i.1 < k + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1]
          · have hnot1 : ¬ (i.1 < k + 1) := by omega
            simp [hlt, hnot1]
        rw [hsplit_sum]
        exact hsup
    have hfinal := h_step b.1 le_rfl (fun _ => 1) (fun _ => Nat.one_pos)
      (fun _ => Nat.succ_le_succ (Nat.zero_le _)) (fun _ _ => 1) (fun i _ => μ_i i)
      (fun i => ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩,
        fun _ => marginal_isProbDist hμ i, fun x => by simp⟩)
    have heq :
        (∑ i : Fin b.1,
          if i.1 < b.1 then gHat T (μ_i i)
          else ∑ _j : Fin 1, (1 : ℝ) * g T (μ_i i)) =
        ∑ i : Fin b.1, gHat T (μ_i i) :=
      Finset.sum_congr rfl (fun i _ => by simp [i.2])
    rw [heq] at hfinal
    exact hfinal
  · -- Converse via Sion's minimax theorem on `(d, (μ, ν))`
    intro hμ_ineq
    let X_set : Set (Fin b.1 → Fin T.Q → Fin T.A → ℝ) :=
      { d | ∀ i q, IsProbDist (d i q) }
    let Y_set : Set ((Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ)) :=
      { p | IsProbDist p.1 ∧ (∀ u, u ∉ B → p.1 u = 0) ∧
            (∀ i u q, 0 ≤ p.2 i u q) ∧ (∀ i u, ∑ q : Fin T.Q, p.2 i u q = p.1 u) }
    let a0 : Fin T.A := ⟨0, T.hA⟩
    have hX_ne : X_set.Nonempty :=
      ⟨fun _ _ a => if a = a0 then 1 else 0, fun _ _ => isProbDist_dirac a0⟩
    have hX_conv : Convex ℝ X_set := by
      intro d₁ hd₁ d₂ hd₂ c₁ c₂ hc₁ hc₂ hsum i q
      exact probDistSet_convex (hd₁ i q) (hd₂ i q) hc₁ hc₂ hsum
    have hX_compact : IsCompact X_set := by
      have hclosed : IsClosed X_set := by
        have heq : X_set = ⋂ i : Fin b.1, ⋂ q : Fin T.Q,
            { d : Fin b.1 → Fin T.Q → Fin T.A → ℝ | IsProbDist (d i q) } := by
          ext d
          simp [X_set]
        rw [heq]
        refine isClosed_iInter (fun i => isClosed_iInter (fun q => ?_))
        exact IsClosed.preimage (f := fun d : Fin b.1 → Fin T.Q → Fin T.A → ℝ => d i q)
          ((continuous_apply (A := fun _ : Fin T.Q => Fin T.A → ℝ) q).comp
            (continuous_apply i)) probDistSet_isClosed
      have hsub : X_set ⊆ Set.univ.pi (fun _ => Set.univ.pi (fun _ =>
          Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1))) := by
        intro d hd i _ q _ a _
        exact ⟨(hd i q).1 a, isProbDist_le_one (hd i q) a⟩
      exact IsCompact.of_isClosed_subset
        (isCompact_univ_pi (fun _ =>
            isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))))
        hclosed hsub
    obtain ⟨u0, hu0⟩ := hB
    let q0 : Fin T.Q := ⟨0, T.hQ⟩
    have hY_ne : Y_set.Nonempty := by
      let μ0 : Word T.X b.1 → ℝ := fun u => if u = u0 then 1 else 0
      let ν0 : Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ := fun _ u q =>
        if u = u0 ∧ q = q0 then 1 else 0
      refine ⟨(μ0, ν0), isProbDist_dirac u0, fun u hu => ?_, fun i u q => ?_, fun i u => ?_⟩
      · have hne : u ≠ u0 := fun h => hu (h ▸ hu0)
        simp [μ0, hne]
      · dsimp [ν0]
        split_ifs <;> norm_num
      · dsimp [μ0, ν0]
        by_cases hu : u = u0
        · subst hu
          simp
        · simp [hu]
    have hY_conv : Convex ℝ Y_set := by
      rintro ⟨μ₁, ν₁⟩ ⟨h1, h2, h3, h4⟩ ⟨μ₂, ν₂⟩ ⟨h1', h2', h3', h4'⟩ c₁ c₂ hc₁ hc₂ hsum
      dsimp only at h1 h2 h3 h4 h1' h2' h3' h4'
      refine ⟨probDistSet_convex h1 h1' hc₁ hc₂ hsum, fun u hu => ?_, fun i u q => ?_, fun i u =>
          ?_⟩
      · change c₁ * μ₁ u + c₂ * μ₂ u = 0
        rw [h2 u hu, h2' u hu, mul_zero, mul_zero, add_zero]
      · change 0 ≤ c₁ * ν₁ i u q + c₂ * ν₂ i u q
        exact add_nonneg (mul_nonneg hc₁ (h3 i u q)) (mul_nonneg hc₂ (h3' i u q))
      · change ∑ q : Fin T.Q, (c₁ * ν₁ i u q + c₂ * ν₂ i u q) = c₁ * μ₁ u + c₂ * μ₂ u
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h4 i u, h4' i u]
    have hY_compact : IsCompact Y_set := by
      have hc_eval : ∀ i u q,
          Continuous (fun p : (Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ) =>
            p.2 i u q) := fun i u q =>
        ((continuous_apply (A := fun _ : Fin T.Q => ℝ) q).comp
          (continuous_apply (A := fun _ : Word T.X b.1 => Fin T.Q → ℝ) u)).comp
          ((continuous_apply i).comp continuous_snd)
      have hclosed : IsClosed Y_set := by
        have h1 : IsClosed { p : (Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ) |
            p.1 ∈ probDistSubSet B } := by
          have hc1 : IsClosed (probDistSubSet B) := (probDistSubSet_isCompact B).isClosed
          exact hc1.preimage continuous_fst
        have h2 : IsClosed { p : (Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ) |
            ∀ i u q, 0 ≤ p.2 i u q } := by
          have heq :
              { p : (Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ) |
                ∀ i u q, 0 ≤ p.2 i u q } =
              ⋂ i : Fin b.1, ⋂ u : Word T.X b.1, ⋂ q : Fin T.Q,
                { p | 0 ≤ p.2 i u q } := by
            ext p
            simp
          rw [heq]
          exact isClosed_iInter (fun i => isClosed_iInter (fun u => isClosed_iInter (fun q =>
            isClosed_le continuous_const (hc_eval i u q))))
        have h3 : IsClosed { p : (Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ) |
            ∀ i u, ∑ q : Fin T.Q, p.2 i u q = p.1 u } := by
          have heq :
              { p : (Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ) |
                ∀ i u, ∑ q : Fin T.Q, p.2 i u q = p.1 u } =
              ⋂ i : Fin b.1, ⋂ u : Word T.X b.1,
                { p | ∑ q : Fin T.Q, p.2 i u q = p.1 u } := by
            ext p
            simp
          rw [heq]
          refine isClosed_iInter (fun i => isClosed_iInter (fun u => ?_))
          exact isClosed_eq
            (continuous_finsetSum Finset.univ (fun q _ => hc_eval i u q))
            ((continuous_apply u).comp continuous_fst)
        have hY_eq :
            Y_set =
              { p | p.1 ∈ probDistSubSet B } ∩
              { p | ∀ i u q, 0 ≤ p.2 i u q } ∩
              { p | ∀ i u, ∑ q : Fin T.Q, p.2 i u q = p.1 u } := by
          ext ⟨μ, ν⟩
          simp only [Y_set, probDistSubSet, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
        rw [hY_eq]
        exact (h1.inter h2).inter h3
      have hsub : Y_set ⊆
          (Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) ×ˢ
          (Set.univ.pi (fun _ =>
              Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)))) := by
        rintro ⟨μ, ν⟩ ⟨hμ, _, hν_nn, hν_sum⟩
        refine ⟨fun u _ => ⟨hμ.1 u, isProbDist_le_one hμ u⟩, fun i _ u _ q _ => ?_⟩
        refine ⟨hν_nn i u q, ?_⟩
        have hle1 : ν i u q ≤ ∑ q' : Fin T.Q, ν i u q' :=
          Finset.single_le_sum (fun q' _ => hν_nn i u q') (Finset.mem_univ q)
        rw [hν_sum i u] at hle1
        exact le_trans hle1 (isProbDist_le_one hμ u)
      exact IsCompact.of_isClosed_subset
        ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod
          (isCompact_univ_pi (fun _ =>
              isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc)))))
        hclosed hsub
    let Φ : (Fin b.1 → Fin T.Q → Fin T.A → ℝ) →
        ((Word T.X b.1 → ℝ) × (Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ)) → ℝ :=
      fun d p =>
        ∑ i : Fin b.1, ∑ u : Word T.X b.1, ∑ q : Fin T.Q,
          p.2 i u q * (∑ a : Fin T.A, d i q a * (T.c (u i) q a : ℝ))
    have hΦ_cont_left : ∀ p, Continuous (fun d => Φ d p) := by
      intro p
      refine continuous_finsetSum Finset.univ (fun i _ =>
        continuous_finsetSum Finset.univ (fun u _ =>
          continuous_finsetSum Finset.univ (fun q _ => continuous_const.mul
            (continuous_finsetSum Finset.univ (fun a _ =>
              ((continuous_apply (A := fun _ : Fin T.A => ℝ) a).comp
                ((continuous_apply (A := fun _ : Fin T.Q => Fin T.A → ℝ) q).comp
                  (continuous_apply i))).mul continuous_const)))))
    have hΦ_cont_right : ∀ d, Continuous (fun p => Φ d p) := by
      intro d
      refine continuous_finsetSum Finset.univ (fun i _ =>
        continuous_finsetSum Finset.univ (fun u _ =>
          continuous_finsetSum Finset.univ (fun q _ =>
            (((continuous_apply (A := fun _ : Fin T.Q => ℝ) q).comp
              (continuous_apply (A := fun _ : Word T.X b.1 => Fin T.Q → ℝ) u)).comp
              ((continuous_apply i).comp continuous_snd)).mul continuous_const)))
    have hΦ_qconv : ∀ p ∈ Y_set, QuasiconvexOn ℝ X_set (fun d => Φ d p) := by
      intro p _
      refine ConvexOn.quasiconvexOn ⟨hX_conv, fun d₁ _ d₂ _ c₁ c₂ _ _ _ => le_of_eq ?_⟩
      dsimp [Φ]
      calc
        ∑ i : Fin b.1, ∑ u : Word T.X b.1, ∑ q : Fin T.Q,
            p.2 i u q * (∑ a : Fin T.A, (c₁ * d₁ i q a + c₂ * d₂ i q a) * (T.c (u i) q a : ℝ))
            = ∑ i : Fin b.1, ∑ u : Word T.X b.1, ∑ q : Fin T.Q,
                (c₁ * (p.2 i u q * (∑ a : Fin T.A, d₁ i q a * (T.c (u i) q a : ℝ))) +
                 c₂ * (p.2 i u q * (∑ a : Fin T.A, d₂ i q a * (T.c (u i) q a : ℝ)))) := by
              refine Finset.sum_congr rfl (fun i _ =>
                Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun q _ => ?_)))
              simp only [add_mul, mul_assoc, Finset.sum_add_distrib, mul_add]
              simp_rw [Finset.mul_sum]
              refine congrArg₂ (· + ·) ?_ ?_ <;>
                refine Finset.sum_congr rfl (fun a _ => by ring)
        _ = c₁ * Φ d₁ p + c₂ * Φ d₂ p := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              rfl
    have hΦ_qconc : ∀ d ∈ X_set, QuasiconcaveOn ℝ Y_set (fun p => Φ d p) := by
      intro d _
      refine ConcaveOn.quasiconcaveOn ⟨hY_conv, fun p₁ _ p₂ _ c₁ c₂ _ _ _ => le_of_eq ?_⟩
      dsimp [Φ]
      calc
        c₁ * Φ d p₁ + c₂ * Φ d p₂
            = ∑ i : Fin b.1, ∑ u : Word T.X b.1, ∑ q : Fin T.Q,
                (c₁ * (p₁.2 i u q * ∑ a : Fin T.A, d i q a * (T.c (u i) q a : ℝ)) +
                 c₂ * (p₂.2 i u q * ∑ a : Fin T.A, d i q a * (T.c (u i) q a : ℝ))) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ i : Fin b.1, ∑ u : Word T.X b.1, ∑ q : Fin T.Q,
              (c₁ * p₁.2 i u q + c₂ * p₂.2 i u q) *
                (∑ a : Fin T.A, d i q a * (T.c (u i) q a : ℝ)) :=
              Finset.sum_congr rfl (fun i _ =>
                Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun q _ => by ring)))
    obtain ⟨dStar, hdStar, ⟨μStar, νStar⟩, hμνStar, hsaddle⟩ :=
      Sion.exists_isSaddlePointOn hX_ne hX_conv hX_compact
        (fun p _ => (hΦ_cont_left p).continuousOn.lowerSemicontinuousOn) hΦ_qconv
        hY_conv hY_ne hY_compact
        (fun d _ => (hΦ_cont_right d).continuousOn.upperSemicontinuousOn) hΦ_qconc
    -- Construct best response `d₀` to `(μStar, νStar)`
    let μStar_i : Fin b.1 → Fin T.X → ℝ := fun i x =>
      ∑ u : Word T.X b.1, if u i = x then μStar u else 0
    let w : Fin b.1 → Fin T.Q → ℝ := fun i q => ∑ u : Word T.X b.1, νStar i u q
    let post : Fin b.1 → Fin T.Q → Fin T.X → ℝ := fun i q x =>
      if w i q = 0 then μStar_i i x
      else (∑ u : Word T.X b.1, if u i = x then νStar i u q else 0) / w i q
    have hw_prob : ∀ i, IsProbDist (w i) := by
      intro i
      refine ⟨fun q => Finset.sum_nonneg (fun u _ => hμνStar.2.2.1 i u q), ?_⟩
      dsimp [w]
      rw [Finset.sum_comm]
      have heq : ∑ u : Word T.X b.1, ∑ q : Fin T.Q, νStar i u q = ∑ u : Word T.X b.1, μStar u :=
        Finset.sum_congr rfl (fun u _ => hμνStar.2.2.2 i u)
      rw [heq, hμνStar.1.2]
    have hpost_prob : ∀ i q, IsProbDist (post i q) := by
      intro i q
      by_cases hwiq : w i q = 0
      · dsimp [post]
        simp only [hwiq, ↓reduceIte]
        exact marginal_isProbDist hμνStar.1 i
      · have hwiq_pos : 0 < w i q := lt_of_le_of_ne ((hw_prob i).1 q) (Ne.symm hwiq)
        dsimp [post]
        simp only [hwiq, ↓reduceIte]
        refine ⟨fun x => div_nonneg (Finset.sum_nonneg (fun u _ => by
          split_ifs
          · exact hμνStar.2.2.1 i u q
          · exact le_rfl)) hwiq_pos.le, ?_⟩
        rw [← Finset.sum_div, Finset.sum_comm]
        have hinner :
            (∑ u : Word T.X b.1, ∑ x : Fin T.X, if u i = x then νStar i u q else 0) = w i q :=
          Finset.sum_congr rfl (fun u _ => by simp)
        rw [hinner, div_self hwiq]
    have hsplit_i : ∀ i : Fin b.1, IsConcaveSplit T (μStar_i i) (w i) (post i) := by
      intro i
      refine ⟨T.hQ, hw_prob i, hpost_prob i, fun x => ?_⟩
      have heq_term : ∀ q : Fin T.Q,
          w i q * post i q x = ∑ u : Word T.X b.1, if u i = x then νStar i u q else 0 := by
        intro q
        by_cases hwiq : w i q = 0
        · have h0 : (∑ u : Word T.X b.1, if u i = x then νStar i u q else 0) = 0 := by
            have hle : (∑ u : Word T.X b.1, if u i = x then νStar i u q else 0) ≤ w i q :=
              Finset.sum_le_sum (fun u _ => by
                split_ifs
                · exact le_rfl
                · exact hμνStar.2.2.1 i u q)
            have hnn : 0 ≤ ∑ u : Word T.X b.1, if u i = x then νStar i u q else 0 :=
              Finset.sum_nonneg (fun u _ => by
                split_ifs
                · exact hμνStar.2.2.1 i u q
                · exact le_rfl)
            linarith
          rw [hwiq, zero_mul, h0]
        · dsimp [post]
          simp only [hwiq, ↓reduceIte]
          exact mul_div_cancel₀ _ hwiq
      simp_rw [heq_term]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : u i = x
      · simp [hu, hμνStar.2.2.2 i u]
      · simp [hu]
    have ha_best : ∀ i q, ∃ a_iq : Fin T.A,
        ∑ x : Fin T.X, post i q x * (T.c x q a_iq : ℝ) = h_q T (post i q) q := by
      intro i q
      obtain ⟨a_iq, _, ha_iq⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA)
        (fun a : Fin T.A => ∑ x : Fin T.X, post i q x * (T.c x q a : ℝ))
      exact ⟨a_iq, ha_iq.symm⟩
    let d₀ : Fin b.1 → Fin T.Q → Fin T.A → ℝ := fun i q =>
      (diracSimplex T.hA (Classical.choose (ha_best i q))).probs
    have hd₀ : d₀ ∈ X_set := fun i q => isProbDist_of_simplex _
    have hΦ_d0 : Φ d₀ (μStar, νStar) ≤ (b.1 : ℝ) * (D : ℝ) := by
      have h_eq :
          Φ d₀ (μStar, νStar) = ∑ i : Fin b.1, ∑ q : Fin T.Q, w i q * h_q T (post i q) q := by
        dsimp [Φ]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        have hspec := Classical.choose_spec (ha_best i q)
        by_cases hwiq : w i q = 0
        · have hν0 : ∀ u, νStar i u q = 0 := fun u =>
            (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ => hμνStar.2.2.1 i u' q)).mp
              hwiq u (Finset.mem_univ u)
          rw [hwiq, zero_mul]
          exact Finset.sum_eq_zero (fun u _ => by rw [hν0 u, zero_mul])
        · calc
            ∑ u : Word T.X b.1, νStar i u q *
                (∑ a : Fin T.A, d₀ i q a * (T.c (u i) q a : ℝ))
                = ∑ a : Fin T.A, d₀ i q a *
                    (∑ u : Word T.X b.1, νStar i u q * (T.c (u i) q a : ℝ)) := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun u _ => by ring))
            _ = ∑ a : Fin T.A, d₀ i q a *
                  (w i q * ∑ x : Fin T.X, post i q x * (T.c x q a : ℝ)) := by
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  congr 1
                  calc
                    ∑ u : Word T.X b.1, νStar i u q * (T.c (u i) q a : ℝ)
                        = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                            if u i = x then νStar i u q * (T.c x q a : ℝ) else 0 :=
                          Finset.sum_congr rfl (fun u _ => by simp)
                    _ = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                          if u i = x then νStar i u q * (T.c x q a : ℝ) else 0 := Finset.sum_comm
                    _ = w i q * ∑ x : Fin T.X, post i q x * (T.c x q a : ℝ) := by
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl (fun x _ => ?_)
                          dsimp [post]
                          simp only [hwiq, ↓reduceIte]
                          have hdiv :
                              w i q * ((∑ u : Word T.X b.1, if u i =
                                  x then νStar i u q else 0) / w i q *
                                  (T.c x q a : ℝ)) =
                                (∑ u : Word T.X b.1, if u i = x then νStar i u q else 0) *
                                    (T.c x q a : ℝ) := by
                            field_simp [hwiq]
                          rw [hdiv, Finset.sum_mul]
                          refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
            _ = w i q * ∑ a : Fin T.A, d₀ i q a * ∑ x : Fin T.X, post i q x * (T.c x q a : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun a _ => by ring)
            _ = w i q * h_q T (post i q) q := by
                  congr 1
                  dsimp [d₀, diracSimplex]
                  simp [hspec]
      rw [h_eq]
      calc
        ∑ i : Fin b.1, ∑ q : Fin T.Q, w i q * h_q T (post i q) q
            ≤ ∑ i : Fin b.1, ∑ q : Fin T.Q, w i q * g T (post i q) :=
              Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun q _ =>
                mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (fun q' => h_q T (post i q) q') (Finset.mem_univ q))
                  ((hw_prob i).1 q)))
        _ ≤ ∑ i : Fin b.1, gHat T (μStar_i i) :=
              Finset.sum_le_sum (fun i _ =>
                  sum_mul_g_le_gHat T T.Q T.hQ (w i) (post i) (hsplit_i i))
        _ ≤ (b.1 : ℝ) * (D : ℝ) := hμ_ineq μStar hμνStar.1 hμνStar.2.1
    refine ⟨fun i q => ⟨dStar i q, (hdStar i q).1, (hdStar i q).2⟩, fun u_in hu_in q_vec => ?_⟩
    let μu : Word T.X b.1 → ℝ := fun u => if u = u_in then 1 else 0
    let νu : Fin b.1 → Word T.X b.1 → Fin T.Q → ℝ := fun i u qi =>
      if u = u_in ∧ qi = q_vec i then 1 else 0
    have hμνu : (μu, νu) ∈ Y_set := by
      refine ⟨isProbDist_dirac u_in, fun u hu => ?_, fun i u qi => ?_, fun i u => ?_⟩
      · have hne : u ≠ u_in := fun h => hu (h ▸ hu_in)
        simp [μu, hne]
      · dsimp [νu]
        split_ifs <;> norm_num
      · dsimp [μu, νu]
        by_cases hu : u = u_in
        · subst hu; simp
        · simp [hu]
    have hs := le_trans (hsaddle d₀ hd₀ (μu, νu) hμνu) hΦ_d0
    have heq_eval :
        Φ dStar (μu, νu) =
          ∑ i : Fin b.1, ∑ a : Fin T.A, dStar i (q_vec i) a * (T.c (u_in i) (q_vec i) a : ℝ) := by
      dsimp [Φ, νu]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single u_in]
      · simp
      · intro u _ hu
        refine Finset.sum_eq_zero (fun qi _ => ?_)
        simp [hu]
      · intro hu
        exact (hu (Finset.mem_univ u_in)).elim
    rw [heq_eval] at hs
    exact hs

/-- `(1.2)` Combined minimax exchange characterization for `J` and `L`. -/
theorem posterior_risk_1_2 (T : LossTable) (b : ℕ+) (D : ℚ) (B : Finset (Word T.X b.1))
    (hB : B.Nonempty) :
    ((∃ dec : JDecoder T b.1, IsJFeasible T b D B dec) ↔
      ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ → (∀ u, u ∉ B → μ u = 0) →
        (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
          (b.1 : ℝ) * (D : ℝ)) ∧
    ((∃ dec : LDecoder T b.1, IsLFeasible T b D B dec) ↔
      ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ → (∀ u, u ∉ B → μ u = 0) →
        (∑ i : Fin b.1, gHat T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
          (b.1 : ℝ) * (D : ℝ)) :=
  ⟨posterior_risk_1_2_J T b D B hB, posterior_risk_1_2_L T b D B hB⟩

end MinimaxAndCaratheodory

/-! ## Section 3: Theorem C (`zero_rate_iff_one_letter_LP`), Budget 1, Greedy Cover & Budget 0 -/

section ZeroRateAndBudgetBoundaries

private lemma exp_le_one_add_two_sq {u : ℝ} (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1u_pos : 0 < 1 - u := by linarith
  have hadd : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hmul : (1 - u) * Real.exp u ≤ 1 := by
    calc
      (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_right hadd (Real.exp_pos u).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpoly : 1 ≤ (1 - u) * (1 + u + 2 * u ^ 2) := by
    have hdiff : (1 - u) * (1 + u + 2 * u ^ 2) - 1 = u ^ 2 * (1 - 2 * u) := by ring
    have hnn : 0 ≤ u ^ 2 * (1 - 2 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  have hprod : (1 - u) * Real.exp u ≤ (1 - u) * (1 + u + 2 * u ^ 2) := le_trans hmul hpoly
  exact le_of_mul_le_mul_left hprod h1u_pos

/-- Theorem C (§8.1): Zero asymptotic rate iff worst-case one-letter risk ≤ D iff `K_L(1, D) =
    1`. -/
theorem zero_rate_iff_one_letter_LP (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) :
    (R_J T D hD0 = 0 ↔ ∀ p : Fin T.X → ℝ, IsProbDist p → g T p ≤ (D : ℝ)) ∧
    ((∀ p : Fin T.X → ℝ, IsProbDist p → g T p ≤ (D : ℝ)) ↔ K_L T 1 D hD0 = 1) := by
  classical
  have h_KL1_iff_g : (∀ p : Fin T.X → ℝ, IsProbDist p → g T p ≤ (D : ℝ)) ↔ K_L T 1 D hD0 = 1 := by
    have h_univ_ne : (Finset.univ : Finset (Word T.X (1 : ℕ+).1)).Nonempty :=
      ⟨(word_nonempty T 1).some, Finset.mem_univ _⟩
    have h_KL_eq1 : K_L T 1 D hD0 = 1 ↔ HasLCoverSize T 1 D 1 := by
      constructor
      · intro h1
        have hspec := (K_L_spec T 1 D hD0).2
        rwa [h1] at hspec
      · intro hcov
        have hle : K_L T 1 D hD0 ≤ 1 := by
          refine Nat.find_min' (exists_exact_L_cover T 1 D hD0) ⟨?_, hcov⟩
          simp only [pnat_one_val, pow_one]
          exact T.hX
        exact le_antisymm hle (K_L_ge_one T 1 D hD0)
    have h_cov1_iff : HasLCoverSize T 1 D 1 ↔
        ∃ dec : LDecoder T (1 : ℕ+).1, IsLFeasible T 1 D Finset.univ dec := by
      constructor
      · rintro ⟨_, cov, hcov, hfeas⟩
        have hcov_univ : cov 0 = Finset.univ := by
          ext u
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨k, hk⟩ := hcov u
          have hk0 : k = 0 := Fin.ext (by omega)
          rwa [hk0] at hk
        obtain ⟨dec, hdec⟩ := hfeas 0
        rw [hcov_univ] at hdec
        exact ⟨dec, hdec⟩
      · rintro ⟨dec, hdec⟩
        refine ⟨le_rfl, fun _ => Finset.univ, fun u => ⟨0, Finset.mem_univ u⟩, fun _ => ⟨dec, hdec⟩⟩
    rw [h_KL_eq1, h_cov1_iff, posterior_risk_1_2_L T 1 D Finset.univ h_univ_ne]
    constructor
    · intro hg μ hμ _
      have hmarg : IsProbDist
          (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u ⟨0, (1 : ℕ+).2⟩ = x then μ u else 0) :=
        marginal_isProbDist hμ ⟨0, (1 : ℕ+).2⟩
      have hgHat :
          gHat T (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u ⟨0, (1 : ℕ+).2⟩ = x then μ u else 0) ≤
            (D : ℝ) := by
        refine csSup_le (gHat_set_nonempty T hmarg) ?_
        rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, _⟩, rfl⟩
        calc
          ∑ i : Fin n, lam i * g T (ps i)
              ≤ ∑ i : Fin n, lam i * (D : ℝ) :=
                Finset.sum_le_sum (fun i _ =>
                    mul_le_mul_of_nonneg_left (hg (ps i) (hps i)) (hlam.1 i))
          _ = (D : ℝ) := by rw [← Finset.sum_mul, hlam.2, one_mul]
      rw [Finset.sum_eq_single ⟨0, (1 : ℕ+).2⟩]
      · have h1_rhs : ((1 : ℕ+).1 : ℝ) * (D : ℝ) = (D : ℝ) := by
          rw [pnat_one_val, Nat.cast_one, one_mul]
        rw [h1_rhs]
        exact hgHat
      · intro i _ hi
        exact (hi (fin_pnat_one_eq_zero i)).elim
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro hμ p hp
      let μ : Word T.X (1 : ℕ+).1 → ℝ := fun u => p (u ⟨0, (1 : ℕ+).2⟩)
      have hμ_prob : IsProbDist μ := by
        let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
          { toFun := fun u => u ⟨0, (1 : ℕ+).2⟩
            invFun := fun x _ => x
            left_inv := fun u => funext (fun i => by rw [fin_pnat_one_eq_zero i])
            right_inv := fun _ => rfl }
        refine ⟨fun u => hp.1 _, ?_⟩
        rw [Fintype.sum_equiv e1 μ p (fun _ => rfl)]
        exact hp.2
      have hle := hμ μ hμ_prob (fun u hu => (hu (Finset.mem_univ u)).elim)
      have hsum_1 :
          (∑ i : Fin (1 : ℕ+).1,
            gHat T (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u i = x then μ u else 0)) =
          gHat T p := by
        have hmarg_eq :
            (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u ⟨0, (1 : ℕ+).2⟩ = x then μ u else 0) = p := by
          funext x
          let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
            { toFun := fun u => u ⟨0, (1 : ℕ+).2⟩
              invFun := fun y _ => y
              left_inv := fun u => funext (fun i => by rw [fin_pnat_one_eq_zero i])
              right_inv := fun _ => rfl }
          rw [Fintype.sum_equiv e1 (fun u => if u ⟨0, (1 : ℕ+).2⟩ = x then μ u else 0)
            (fun y => if y = x then p y else 0) (fun u => rfl)]
          simp
        rw [Finset.sum_eq_single ⟨0, (1 : ℕ+).2⟩]
        · rw [hmarg_eq]
        · intro i _ hi
          exact (hi (fin_pnat_one_eq_zero i)).elim
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hsum_1] at hle
      simp only [pnat_one_val, Nat.cast_one, one_mul] at hle
      exact le_trans (g_le_gHat T hp) hle
  refine ⟨?_, h_KL1_iff_g⟩
  constructor
  · intro hRJ
    by_contra hnot
    push Not at hnot
    obtain ⟨p, hp, hgt⟩ := hnot
    obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ) (fun q => h_q T p q)
    dsimp [g] at hgt
    rw [hq₀] at hgt
    let δ : ℝ := h_q T p q₀ - (D : ℝ)
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    have hδ_le1 : δ ≤ 1 := by
      have h1 := h_q_le_one T hp q₀
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Rat.cast_nonneg.mpr hD0
      dsimp [δ]
      linarith
    let s : ℝ := min (1 / 2 : ℝ) (δ / 4)
    have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_le_d4 : s ≤ δ / 4 := min_le_right _ _
    let γ : ℝ := 1 - s * δ / 2
    have hγ_pos : 0 < γ := by
      have hmul : s * δ / 2 ≤ 1 / 4 := by nlinarith
      dsimp [γ]
      linarith
    have hγ_lt1 : γ < 1 := by
      have hmul : 0 < s * δ / 2 := by positivity
      dsimp [γ]
      linarith
    -- For every action `a`, expected exponential excess loss < γ
    have hexp_a : ∀ a : Fin T.A,
        ∑ x : Fin T.X, p x * Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ))) ≤ γ := by
      intro a
      have hpt : ∀ x : Fin T.X,
          Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ))) ≤
            1 + s * ((D : ℝ) - (T.c x q₀ a : ℝ)) + 2 * s ^ 2 := by
        intro x
        have hc0 : (0 : ℝ) ≤ (T.c x q₀ a : ℝ) := Rat.cast_nonneg.mpr (T.h_bounds x q₀ a).1
        have hc1 : (T.c x q₀ a : ℝ) ≤ 1 := by exact_mod_cast (T.h_bounds x q₀ a).2
        have hD_le : (D : ℝ) < 1 := by
          have hq1 : h_q T p q₀ ≤ 1 := h_q_le_one T hp q₀
          linarith
        have hdiff_le1 : (D : ℝ) - (T.c x q₀ a : ℝ) ≤ 1 := by linarith
        have hdiff_ge : -1 ≤ (D : ℝ) - (T.c x q₀ a : ℝ) := by
          have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Rat.cast_nonneg.mpr hD0
          linarith
        have hu_le : s * ((D : ℝ) - (T.c x q₀ a : ℝ)) ≤ 1 / 2 := by nlinarith
        have hu_sq : (s * ((D : ℝ) - (T.c x q₀ a : ℝ))) ^ 2 ≤ s ^ 2 := by
          have hsq1 : ((D : ℝ) - (T.c x q₀ a : ℝ)) ^ 2 ≤ 1 := by nlinarith
          calc
            (s * ((D : ℝ) - (T.c x q₀ a : ℝ))) ^ 2 = s ^ 2 * ((D : ℝ) - (T.c x q₀ a : ℝ)) ^ 2 := by
              ring
            _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg s)
            _ = s ^ 2 := mul_one _
        linarith [exp_le_one_add_two_sq hu_le]
      calc
        ∑ x : Fin T.X, p x * Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ)))
            ≤ ∑ x : Fin T.X, p x * (1 + s * ((D : ℝ) - (T.c x q₀ a : ℝ)) + 2 * s ^ 2) :=
              Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hp.1 x))
        _ = (1 + 2 * s ^ 2) * (∑ x : Fin T.X, p x) +
              s * ((D : ℝ) * (∑ x : Fin T.X, p x) - ∑ x : Fin T.X, p x * (T.c x q₀ a : ℝ)) := by
              have heq_t : ∀ x : Fin T.X,
                  p x * (1 + s * ((D : ℝ) - (T.c x q₀ a : ℝ)) + 2 * s ^ 2) =
                    (1 + 2 * s ^ 2) * p x + s * ((D : ℝ) * p x - p x * (T.c x q₀ a : ℝ)) := by
                intro x; ring
              simp_rw [heq_t]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 1 + 2 * s ^ 2 + s * ((D : ℝ) - ∑ x : Fin T.X, p x * (T.c x q₀ a : ℝ)) := by
              rw [hp.2, mul_one, mul_one]
        _ ≤ 1 + 2 * s ^ 2 + s * (-δ) := by
              have hinf : h_q T p q₀ ≤ ∑ x : Fin T.X, p x * (T.c x q₀ a : ℝ) :=
                Finset.inf'_le (fun a' => ∑ x : Fin T.X,
                    p x * (T.c x q₀ a' : ℝ)) (Finset.mem_univ a)
              have hsub_le : (D : ℝ) - ∑ x : Fin T.X, p x * (T.c x q₀ a : ℝ) ≤ -δ := by
                dsimp [δ]; linarith
              linarith [mul_le_mul_of_nonneg_left hsub_le hs_pos.le]
        _ ≤ 1 - s * δ / 2 := by nlinarith
    -- For every `b : ℕ+`, any `J`-feasible set `B` has product mass `≤ γ ^ b.1`
    have hR_pos : ∀ b : ℕ+, log2 (1 / γ) ≤ log2 (K_J T b D hD0 : ℝ) / (b.1 : ℝ) := by
      intro b
      let μ : Word T.X b.1 → ℝ := fun u => ∏ i : Fin b.1, p (u i)
      have hμ_nn : ∀ u, 0 ≤ μ u := fun u => Finset.prod_nonneg (fun i _ => hp.1 (u i))
      have hμ_sum : ∑ u : Word T.X b.1, μ u = 1 := by
        dsimp [μ]
        rw [← Fintype.prod_sum (fun (_ : Fin b.1) x => p x)]
        exact Finset.prod_eq_one (fun _ _ => hp.2)
      obtain ⟨_, cov, hcov, hfeas⟩ := (K_J_spec T b D hD0).2
      have hcov_mass : ∀ k : Fin (K_J T b D hD0), ∑ u ∈ cov k, μ u ≤ γ ^ b.1 := by
        intro k
        obtain ⟨dec, hdec⟩ := hfeas k
        let q_const : Fin b.1 → Fin T.Q := fun _ => q₀
        have hpoint : ∀ u ∈ cov k,
            1 ≤ ∏ i : Fin b.1,
              ∑ a : Fin T.A, (dec q_const i).probs a *
                Real.exp (s * ((D : ℝ) - (T.c (u i) q₀ a : ℝ))) := by
          intro u hu
          have hloss := hdec u hu q_const
          have hsum_nn : 0 ≤ ∑ i : Fin b.1, s * ((D : ℝ) -
              ∑ a : Fin T.A, (dec q_const i).probs a * (T.c (u i) q₀ a : ℝ)) := by
            have heq :
                (∑ i : Fin b.1, s * ((D : ℝ) -
                    ∑ a : Fin T.A, (dec q_const i).probs a * (T.c (u i) q₀ a : ℝ))) =
                  s * ((b.1 : ℝ) * (D : ℝ) -
                    ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q_const i).probs a *
                        (T.c (u i) q₀ a : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib]
              simp [Finset.sum_const, nsmul_eq_mul]
            rw [heq]
            exact mul_nonneg hs_pos.le (sub_nonneg.mpr hloss)
          have h1_le_exp : 1 ≤ ∏ i : Fin b.1,
              Real.exp (s * ((D : ℝ) -
                ∑ a : Fin T.A, (dec q_const i).probs a * (T.c (u i) q₀ a : ℝ))) := by
            rw [← Real.exp_sum]
            exact Real.one_le_exp hsum_nn
          refine le_trans h1_le_exp (Finset.prod_le_prod₀ (fun i _ =>
              (Real.exp_pos _).le) (fun i _ => ?_))
          have harg_eq :
              s * ((D : ℝ) - ∑ a : Fin T.A, (dec q_const i).probs a * (T.c (u i) q₀ a : ℝ)) =
                ∑ a : Fin T.A, (dec q_const i).probs a *
                    (s * ((D : ℝ) - (T.c (u i) q₀ a : ℝ))) := by
            calc
              s * ((D : ℝ) - ∑ a : Fin T.A, (dec q_const i).probs a * (T.c (u i) q₀ a : ℝ))
                  = s * (∑ a : Fin T.A, (dec q_const i).probs a *
                      ((D : ℝ) - (T.c (u i) q₀ a : ℝ))) := by
                    congr 1
                    symm
                    simp_rw [mul_sub]
                    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, (dec q_const i).sum_one, one_mul]
              _ = ∑ a : Fin T.A, (dec q_const i).probs a *
                  (s * ((D : ℝ) - (T.c (u i) q₀ a : ℝ))) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun a _ => by ring)
          rw [harg_eq]
          simpa [smul_eq_mul] using
            convexOn_exp.map_sum_le (fun a _ => (dec q_const i).nonneg a)
              (dec q_const i).sum_one (fun _ _ => Set.mem_univ _)
        calc
          ∑ u ∈ cov k, μ u
              ≤ ∑ u ∈ cov k, μ u * ∏ i : Fin b.1,
                  ∑ a : Fin T.A, (dec q_const i).probs a *
                    Real.exp (s * ((D : ℝ) - (T.c (u i) q₀ a : ℝ))) := by
                refine Finset.sum_le_sum (fun u hu => ?_)
                exact le_mul_of_one_le_right (hμ_nn u) (hpoint u hu)
          _ ≤ ∑ u : Word T.X b.1, μ u * ∏ i : Fin b.1,
                ∑ a : Fin T.A, (dec q_const i).probs a *
                  Real.exp (s * ((D : ℝ) - (T.c (u i) q₀ a : ℝ))) := by
                refine Finset.sum_le_univ_sum_of_nonneg (fun u => ?_)
                exact mul_nonneg (hμ_nn u) (Finset.prod_nonneg (fun i _ =>
                  Finset.sum_nonneg (fun a _ =>
                    mul_nonneg ((dec q_const i).nonneg a) (Real.exp_pos _).le)))
          _ = ∏ i : Fin b.1, ∑ x : Fin T.X, p x *
                ∑ a : Fin T.A, (dec q_const i).probs a *
                  Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ))) := by
                have heq_prod : ∀ u : Word T.X b.1,
                    μ u * (∏ i : Fin b.1,
                      ∑ a : Fin T.A, (dec q_const i).probs a *
                        Real.exp (s * ((D : ℝ) - (T.c (u i) q₀ a : ℝ)))) =
                    ∏ i : Fin b.1, p (u i) *
                      ∑ a : Fin T.A, (dec q_const i).probs a *
                        Real.exp (s * ((D : ℝ) - (T.c (u i) q₀ a : ℝ))) := by
                  intro u
                  dsimp [μ]
                  rw [← Finset.prod_mul_distrib]
                simp_rw [heq_prod]
                exact (Fintype.prod_sum (fun (i : Fin b.1) (x : Fin T.X) => p x *
                  ∑ a : Fin T.A, (dec q_const i).probs a *
                    Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ))))).symm
          _ ≤ ∏ _i : Fin b.1, γ := by
                refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun x _ =>
                  mul_nonneg (hp.1 x) (Finset.sum_nonneg (fun a _ =>
                    mul_nonneg ((dec q_const i).nonneg a) (Real.exp_pos _).le)))) (fun i _ => ?_)
                have hswap :
                    ∑ x : Fin T.X, p x * ∑ a : Fin T.A, (dec q_const i).probs a *
                        Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ))) =
                    ∑ a : Fin T.A, (dec q_const i).probs a *
                      ∑ x : Fin T.X, p x * Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ))) := by
                  simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun x _ => by ring))
                rw [hswap]
                calc
                  ∑ a : Fin T.A, (dec q_const i).probs a *
                      ∑ x : Fin T.X, p x * Real.exp (s * ((D : ℝ) - (T.c x q₀ a : ℝ)))
                      ≤ ∑ a : Fin T.A, (dec q_const i).probs a * γ :=
                        Finset.sum_le_sum (fun a _ =>
                          mul_le_mul_of_nonneg_left (hexp_a a) ((dec q_const i).nonneg a))
                  _ = γ := by rw [← Finset.sum_mul, (dec q_const i).sum_one, one_mul]
          _ = γ ^ b.1 := by simp
      have htotal : 1 ≤ (K_J T b D hD0 : ℝ) * γ ^ b.1 := by
        calc
          (1 : ℝ) = ∑ u : Word T.X b.1, μ u := hμ_sum.symm
          _ ≤ ∑ k : Fin (K_J T b D hD0), ∑ u ∈ cov k, μ u := by
                have hpt : ∀ u : Word T.X b.1,
                    μ u ≤ ∑ k : Fin (K_J T b D hD0), if u ∈ cov k then μ u else 0 := by
                  intro u
                  obtain ⟨k0, hk0⟩ := hcov u
                  calc
                    μ u = if u ∈ cov k0 then μ u else 0 := by simp [hk0]
                    _ ≤ ∑ k : Fin (K_J T b D hD0), if u ∈ cov k then μ u else 0 :=
                      Finset.single_le_sum
                        (f := fun k => if u ∈ cov k then μ u else 0)
                        (fun k _ => by split_ifs <;> [exact hμ_nn u; exact le_rfl])
                        (Finset.mem_univ k0)
                refine le_trans (Finset.sum_le_sum (fun u _ => hpt u)) (le_of_eq ?_)
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                simp only [Finset.sum_ite_mem, Finset.univ_inter]
          _ ≤ ∑ _k : Fin (K_J T b D hD0), γ ^ b.1 := Finset.sum_le_sum (fun k _ => hcov_mass k)
          _ = (K_J T b D hD0 : ℝ) * γ ^ b.1 := by simp
      have hγb_pos : 0 < γ ^ b.1 := pow_pos hγ_pos b.1
      have hK_ge : (1 / γ) ^ b.1 ≤ (K_J T b D hD0 : ℝ) := by
        rw [div_pow, one_pow, div_le_iff₀ hγb_pos]
        linarith
      have hlog_ge : (b.1 : ℝ) * log2 (1 / γ) ≤ log2 (K_J T b D hD0 : ℝ) := by
        have hpos_1g : 0 < (1 / γ) ^ b.1 := pow_pos (div_pos one_pos hγ_pos) b.1
        have h1 := log2_le_log2 hpos_1g hK_ge
        have hsplit : log2 ((1 / γ) ^ b.1) = (b.1 : ℝ) * log2 (1 / γ) := by
          unfold log2
          rw [Real.log_pow, mul_div_assoc]
        rwa [hsplit] at h1
      have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
      rwa [le_div_iff₀ hb_pos, mul_comm]
    have hRJ_ge : log2 (1 / γ) ≤ R_J T D hD0 := le_ciInf hR_pos
    have h1g_gt1 : 1 < 1 / γ := (one_lt_div hγ_pos).mpr hγ_lt1
    have hlog_pos : 0 < log2 (1 / γ) := div_pos (Real.log_pos h1g_gt1) log_two_pos
    linarith
  · intro hg_all
    have hKL1 := h_KL1_iff_g.mp hg_all
    have hRL0 : R_L T D hD0 ≤ 0 := by
      have hbdd : BddBelow (Set.range (fun b' : ℕ+ => log2 (K_L T b' D hD0 : ℝ) / (b'.1 : ℝ))) :=
        ⟨0, by
          rintro _ ⟨b', rfl⟩
          exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one T b' D hD0))
              (Nat.cast_nonneg _)⟩
      have h1 := ciInf_le hbdd 1
      rw [hKL1] at h1
      simpa [R_L] using h1
    have hRJ_le := le_trans (R_J_le_R_C T D hD0) (R_C_le_R_L T D hD0)
    linarith [R_J_nonneg T D hD0, hRJ_le, hRL0]

/-- At unit budget `D = 1`, `R_J(T, 1) = 0` unconditionally. -/
theorem budget_one_zero_rate (T : LossTable) :
    R_J T 1 (zero_le_one) = 0 :=
  (zero_rate_iff_one_letter_LP T 1 zero_le_one).1.mpr (fun _ hp => by
    simpa using g_le_one T hp)

/-- Deterministic greedy set cover bound from a covering probability lower bound `p_min > 0`. -/
lemma exists_greedy_cover {U C : Type*} [Fintype C]
    (covers : C → U → Prop) [DecidableRel covers] (π : C → ℝ) (hπ : IsProbDist π)
    (S₀ : Finset U) (hS₀ : S₀.Nonempty) (p_min : ℝ) (hp0 : 0 < p_min) (_hp1 : p_min ≤ 1)
    (hcov_prob : ∀ u ∈ S₀, p_min ≤ ∑ c : C, if covers c u then π c else 0) :
    ∃ (K : ℕ) (_hK : 1 ≤ K) (_hK_le : K ≤ Nat.ceil ((Real.log (S₀.card : ℝ) + 1) / p_min)),
      ∃ cs : Fin K → C, ∀ u ∈ S₀, ∃ k : Fin K, covers (cs k) u := by
  classical
  have hC_ne : Nonempty C := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsum0 : ∑ c : C, π c = 0 := Fintype.sum_empty _
    linarith [hπ.2]
  let c_default : C := hC_ne.some
  have hstep : ∀ R : Finset U, R ⊆ S₀ → R.Nonempty →
      ∃ c : C, p_min * (R.card : ℝ) ≤ ((R.filter (covers c)).card : ℝ) := by
    intro R hRS _hRne
    have havg : p_min * (R.card : ℝ) ≤
        ∑ c : C, π c * ((R.filter (covers c)).card : ℝ) := by
      calc
        p_min * (R.card : ℝ) = ∑ _u ∈ R, p_min := by simp [mul_comm]
        _ ≤ ∑ u ∈ R, ∑ c : C, (if covers c u then π c else 0) :=
            Finset.sum_le_sum (fun u hu => hcov_prob u (hRS hu))
        _ = ∑ c : C, ∑ u ∈ R, (if covers c u then π c else 0) := Finset.sum_comm
        _ = ∑ c : C, π c * ((R.filter (covers c)).card : ℝ) := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
    by_contra hno
    push Not at hno
    have hlt : ∑ c : C, π c * ((R.filter (covers c)).card : ℝ) ≤
        ∑ c : C, π c * (p_min * (R.card : ℝ)) :=
      Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hno c).le (hπ.1 c))
    have heq_const : ∑ c : C, π c * (p_min * (R.card : ℝ)) = p_min * (R.card : ℝ) := by
      rw [← Finset.sum_mul, hπ.2, one_mul]
    -- At least one `c` with `π c > 0` must strictly beat `<`? Actually we want `<`!
    -- Since `hπ.2 = 1`, `∃ c, 0 < π c`, so strict inequality holds on `∑`.
    have hex_pos : ∃ c0 : C, 0 < π c0 := by
      by_contra h0
      push Not at h0
      have hsum0 : ∑ c : C, π c = 0 := Finset.sum_eq_zero (fun c _ => le_antisymm (h0 c) (hπ.1 c))
      linarith [hπ.2]
    obtain ⟨c0, hc0⟩ := hex_pos
    have hlt_strict : ∑ c : C, π c * ((R.filter (covers c)).card : ℝ) <
        ∑ c : C, π c * (p_min * (R.card : ℝ)) :=
      Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hno c).le (hπ.1 c))
        ⟨c0, Finset.mem_univ c0, mul_lt_mul_of_pos_left (hno c0) hc0⟩
    linarith
  let choose_next : Finset U → C := fun R =>
    if hR : R ⊆ S₀ ∧ R.Nonempty then Classical.choose (hstep R hR.1 hR.2) else c_default
  let rem : ℕ → Finset U :=
    Nat.rec S₀ (fun _ R => R \ R.filter (covers (choose_next R)))
  have hrem_sub : ∀ k, rem k ⊆ S₀ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact Finset.Subset.trans Finset.sdiff_subset ih
  have hrem_card : ∀ k : ℕ, ((rem k).card : ℝ) ≤ (1 - p_min) ^ k * (S₀.card : ℝ) := by
    intro k
    induction k with
    | zero => simp [rem]
    | succ k ih =>
      rcases Finset.eq_empty_or_nonempty (rem k) with h0 | hne
      · have h0' : rem (k + 1) = ∅ := by change rem k \ _ = ∅; rw [h0]; simp
        rw [h0', Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      · have hcond : rem k ⊆ S₀ ∧ (rem k).Nonempty := ⟨hrem_sub k, hne⟩
        have hspec : p_min * ((rem k).card : ℝ) ≤
            (((rem k).filter (covers (choose_next (rem k)))).card : ℝ) := by
          dsimp [choose_next]
          simp only [hcond]
          exact Classical.choose_spec (hstep (rem k) hcond.1 hcond.2)
        have hfilt_sub : (rem k).filter (covers (choose_next (rem k))) ⊆ rem k :=
            Finset.filter_subset _ _
        have hcard_split : (rem (k + 1)).card =
            (rem k).card - ((rem k).filter (covers (choose_next (rem k)))).card :=
          Finset.card_sdiff_of_subset hfilt_sub
        have hcard_le_nat : ((rem k).filter (covers (choose_next (rem k)))).card ≤ (rem k).card :=
          Finset.card_le_card hfilt_sub
        have hcard_R : ((rem (k + 1)).card : ℝ) =
            ((rem k).card : ℝ) - (((rem k).filter (covers (choose_next (rem k)))).card : ℝ) := by
          rw [hcard_split, Nat.cast_sub hcard_le_nat]
        have hstep_le : ((rem (k + 1)).card : ℝ) ≤ (1 - p_min) * ((rem k).card : ℝ) := by
          linarith
        have h1mp_nn : 0 ≤ 1 - p_min := by linarith
        calc
          ((rem (k + 1)).card : ℝ) ≤ (1 - p_min) * ((rem k).card : ℝ) := hstep_le
          _ ≤ (1 - p_min) * ((1 - p_min) ^ k * (S₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_left ih h1mp_nn
          _ = (1 - p_min) ^ (k + 1) * (S₀.card : ℝ) := by rw [pow_succ']; ring
  let K : ℕ := Nat.ceil ((Real.log (S₀.card : ℝ) + 1) / p_min)
  have hS0_pos : (1 : ℝ) ≤ (S₀.card : ℝ) := by exact_mod_cast hS₀.card_pos
  have hlog_nn : 0 ≤ Real.log (S₀.card : ℝ) := Real.log_nonneg hS0_pos
  have harg_pos : 0 < (Real.log (S₀.card : ℝ) + 1) / p_min := div_pos (by linarith) hp0
  have hK_ge1 : 1 ≤ K := Nat.ceil_pos.mpr harg_pos
  have hK_real : (Real.log (S₀.card : ℝ) + 1) / p_min ≤ (K : ℝ) := Nat.le_ceil _
  have hpK : Real.log (S₀.card : ℝ) + 1 ≤ p_min * (K : ℝ) := by
    rwa [div_le_iff₀ hp0, mul_comm] at hK_real
  have hremK_lt1 : ((rem K).card : ℝ) < 1 := by
    have h1mp_nn : 0 ≤ 1 - p_min := by linarith
    have h1mp_exp : 1 - p_min ≤ Real.exp (-p_min) := by
      linarith [Real.add_one_le_exp (-p_min)]
    have hpow_exp : (1 - p_min) ^ K ≤ Real.exp (-p_min * (K : ℝ)) := by
      calc
        (1 - p_min) ^ K ≤ (Real.exp (-p_min)) ^ K := pow_le_pow_left₀ h1mp_nn h1mp_exp K
        _ = Real.exp ((K : ℝ) * (-p_min)) := (Real.exp_nat_mul (-p_min) K).symm
        _ = Real.exp (-p_min * (K : ℝ)) := by ring_nf
    have hS0_real_pos : (0 : ℝ) < (S₀.card : ℝ) := by linarith
    have hexp_lt : Real.exp (-p_min * (K : ℝ)) * (S₀.card : ℝ) < 1 := by
      have heq_S0 : (S₀.card : ℝ) = Real.exp (Real.log (S₀.card : ℝ)) :=
          (Real.exp_log hS0_real_pos).symm
      rw [heq_S0, ← Real.exp_add]
      have hneg : -p_min * (K : ℝ) + Real.log (S₀.card : ℝ) < 0 := by linarith
      exact Real.exp_lt_one_iff.mpr hneg
    calc
      ((rem K).card : ℝ) ≤ (1 - p_min) ^ K * (S₀.card : ℝ) := hrem_card K
      _ ≤ Real.exp (-p_min * (K : ℝ)) * (S₀.card : ℝ) :=
          mul_le_mul_of_nonneg_right hpow_exp hS0_real_pos.le
      _ < 1 := hexp_lt
  have hremK_empty : rem K = ∅ := by
    have hlt_nat : (rem K).card < 1 := by exact_mod_cast hremK_lt1
    exact Finset.card_eq_zero.mp (by omega)
  refine ⟨K, hK_ge1, le_rfl, fun k => choose_next (rem k.1), fun u hu => ?_⟩
  by_contra hno
  push Not at hno
  have hin : ∀ m : ℕ, m ≤ K → u ∈ rem m := by
    intro m
    induction m with
    | zero => intro _; exact hu
    | succ m ih =>
      intro hm
      have hu_m := ih (Nat.le_of_lt hm)
      have hnot_cov : ¬ covers (choose_next (rem m)) u := hno ⟨m, hm⟩
      exact Finset.mem_sdiff.mpr ⟨hu_m, fun hfilt => hnot_cov (Finset.mem_filter.mp hfilt).2⟩
  have huK : u ∈ rem K := hin K le_rfl
  rw [hremK_empty] at huK
  exact Finset.notMem_empty u huK

/-- Hypergraph fractional covering dual: `∃ w ∈ Δ(X), ∀ F ∈ edges, w(F) ≤ 1 / t(H)`. -/
theorem fracCover_dual {X : ℕ} (hX : 0 < X) (H : Hypergraph X) :
    ∃ w : Fin X → ℝ, IsProbDist w ∧ ∀ F ∈ H.edges, ∑ x ∈ F, w x ≤ 1 / fracCover H := by
  classical
  have : Nonempty (Fin X) := ⟨⟨0, hX⟩⟩
  have hH_ne : H.edges.Nonempty := by
    obtain ⟨F, hF, _⟩ := H.covers_all ⟨0, hX⟩
    exact ⟨F, hF⟩
  let X_set : Set (Fin X → ℝ) := probDistSet (Fin X)
  let Y_set : Set (Finset (Fin X) → ℝ) :=
    { z | (∀ F, 0 ≤ z F) ∧ (∀ F, F ∉ H.edges → z F = 0) ∧ ∑ F ∈ H.edges, z F = 1 }
  obtain ⟨F0, hF0⟩ := hH_ne
  have hY_ne : Y_set.Nonempty := by
    refine ⟨fun F => if F = F0 then 1 else 0, fun F => by dsimp only; split_ifs <;> norm_num,
      fun F hF => by
        have hne : F ≠ F0 := fun h => hF (h ▸ hF0)
        simp [hne], ?_⟩
    simp [hF0]
  have hY_conv : Convex ℝ Y_set := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨fun F => add_nonneg (mul_nonneg ha (hz₁.1 F)) (mul_nonneg hb (hz₂.1 F)),
      fun F hF => by
        change a * z₁ F + b * z₂ F = 0
        rw [hz₁.2.1 F hF, hz₂.2.1 F hF, mul_zero, mul_zero, add_zero], ?_⟩
    change ∑ F ∈ H.edges, (a * z₁ F + b * z₂ F) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hz₁.2.2, hz₂.2.2]
    linarith
  have hY_compact : IsCompact Y_set := by
    have hclosed : IsClosed Y_set := by
      have h1 : IsClosed { z : Finset (Fin X) → ℝ | ∀ F, 0 ≤ z F } := by
        have heq : { z : Finset (Fin X) → ℝ | ∀ F, 0 ≤ z F } =
            ⋂ F : Finset (Fin X), { z | 0 ≤ z F } := by ext z; simp
        rw [heq]
        exact isClosed_iInter (fun F => isClosed_le continuous_const (continuous_apply F))
      have h2 : IsClosed { z : Finset (Fin X) → ℝ | ∀ F, F ∉ H.edges → z F = 0 } := by
        have heq : { z : Finset (Fin X) → ℝ | ∀ F, F ∉ H.edges → z F = 0 } =
            ⋂ F : Finset (Fin X), ⋂ _ : F ∉ H.edges, { z | z F = 0 } := by ext z; simp
        rw [heq]
        exact isClosed_iInter (fun F => isClosed_iInter (fun _ =>
          isClosed_eq (continuous_apply F) continuous_const))
      have h3 : IsClosed { z : Finset (Fin X) → ℝ | ∑ F ∈ H.edges, z F = 1 } :=
        isClosed_eq (continuous_finsetSum H.edges (fun F _ => continuous_apply F)) continuous_const
      have hY_eq :
          Y_set =
            { z | ∀ F, 0 ≤ z F } ∩
            { z | ∀ F, F ∉ H.edges → z F = 0 } ∩
            { z | ∑ F ∈ H.edges, z F = 1 } := by
        ext z
        simp [Y_set, and_assoc]
      rw [hY_eq]
      exact (h1.inter h2).inter h3
    have hsub : Y_set ⊆ Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
      intro z hz F _
      refine ⟨hz.1 F, ?_⟩
      by_cases hF : F ∈ H.edges
      · have hle := Finset.single_le_sum (fun F' _ => hz.1 F') hF
        linarith [hz.2.2]
      · rw [hz.2.1 F hF]
        norm_num
    exact IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc)) hclosed hsub
  let Φ : (Fin X → ℝ) → (Finset (Fin X) → ℝ) → ℝ := fun w z =>
    ∑ F ∈ H.edges, z F * (∑ x ∈ F, w x)
  have hΦ_cont_left : ∀ z, Continuous (fun w => Φ w z) := fun z =>
    continuous_finsetSum H.edges (fun F _ =>
      continuous_const.mul (continuous_finsetSum F (fun x _ => continuous_apply x)))
  have hΦ_cont_right : ∀ w, Continuous (fun z => Φ w z) := fun w =>
    continuous_finsetSum H.edges (fun F _ => (continuous_apply F).mul continuous_const)
  have hΦ_qconv : ∀ z ∈ Y_set, QuasiconvexOn ℝ X_set (fun w => Φ w z) := by
    intro z _
    refine ConvexOn.quasiconvexOn ⟨probDistSet_convex, fun w₁ _ w₂ _ a b _ _ _ => le_of_eq ?_⟩
    dsimp [Φ]
    calc
      ∑ F ∈ H.edges, z F * (∑ x ∈ F, (a * w₁ x + b * w₂ x))
          = ∑ F ∈ H.edges, (a * (z F * ∑ x ∈ F, w₁ x) + b * (z F * ∑ x ∈ F, w₂ x)) := by
            refine Finset.sum_congr rfl (fun F _ => ?_)
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            ring
      _ = a * Φ w₁ z + b * Φ w₂ z := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hΦ_qconc : ∀ w ∈ X_set, QuasiconcaveOn ℝ Y_set (fun z => Φ w z) := by
    intro w _
    refine ConcaveOn.quasiconcaveOn ⟨hY_conv, fun z₁ _ z₂ _ a b _ _ _ => le_of_eq ?_⟩
    dsimp [Φ]
    calc
      a * Φ w z₁ + b * Φ w z₂
          = ∑ F ∈ H.edges, (a * (z₁ F * ∑ x ∈ F, w x) + b * (z₂ F * ∑ x ∈ F, w x)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ F ∈ H.edges, (a * z₁ F + b * z₂ F) * (∑ x ∈ F, w x) := by
            refine Finset.sum_congr rfl (fun F _ => by ring)
  obtain ⟨wStar, hwStar, zStar, hzStar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn probDistSet_nonempty probDistSet_convex probDistSet_isCompact
      (fun z _ => (hΦ_cont_left z).continuousOn.lowerSemicontinuousOn) hΦ_qconv
      hY_conv hY_ne hY_compact
      (fun w _ => (hΦ_cont_right w).continuousOn.upperSemicontinuousOn) hΦ_qconc
  -- Upper bound `inf_{w ∈ X_set} Φ w zStar` by `1 / fracCover H`
  let cov_z : Fin X → ℝ := fun x => ∑ F ∈ H.edges, if x ∈ F then zStar F else 0
  obtain ⟨x_min, _, hx_min⟩ :=
    Finset.exists_mem_eq_inf' (fin_univ_nonempty hX) cov_z
  let m : ℝ := cov_z x_min
  have hm_le : m ≤ 1 / fracCover H := by
    by_cases hm_pos : 0 < m
    · let z_cov : Finset (Fin X) → ℝ := fun F => zStar F / m
      have hz_cov : IsFracCover H z_cov := by
        refine ⟨fun F => div_nonneg (hzStar.1 F) hm_pos.le,
          fun F hF => by simp [z_cov, hzStar.2.1 F hF], fun x => ?_⟩
        have hle_m : m ≤ cov_z x := by
          dsimp [m]
          rw [← hx_min]
          exact Finset.inf'_le cov_z (Finset.mem_univ x)
        calc
          (1 : ℝ) = m / m := (div_self hm_pos.ne').symm
          _ ≤ cov_z x / m := div_le_div_of_nonneg_right hle_m hm_pos.le
          _ = ∑ F ∈ H.edges, if x ∈ F then z_cov F else 0 := by
              dsimp [cov_z, z_cov]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl (fun F _ => by split_ifs <;> simp)
      have hfrac_le : fracCover H ≤ 1 / m := by
        refine le_trans (csInf_le (fracCover_set_bddBelow H) ⟨z_cov, hz_cov, rfl⟩) (le_of_eq ?_)
        dsimp [z_cov]
        rw [← Finset.sum_div, hzStar.2.2]
      have hfrac_pos : 0 < fracCover H := lt_of_lt_of_le zero_lt_one (fracCover_ge_one hX H)
      rw [le_one_div hm_pos hfrac_pos]
      exact hfrac_le
    · have ht_pos : 0 < fracCover H := lt_of_lt_of_le zero_lt_one (fracCover_ge_one hX H)
      exact le_trans (le_of_not_gt hm_pos) (div_nonneg zero_le_one ht_pos.le)
  let wx0 : Fin X → ℝ := fun x => if x = x_min then 1 else 0
  have hwx0 : wx0 ∈ X_set := isProbDist_dirac x_min
  have hΦ_x0 : Φ wx0 zStar = m := by
    dsimp [Φ, wx0, m, cov_z]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    by_cases hx : x_min ∈ F <;> simp [hx]
  refine ⟨wStar, hwStar, fun F hF => ?_⟩
  let zF : Finset (Fin X) → ℝ := fun F' => if F' = F then 1 else 0
  have hzF : zF ∈ Y_set := ⟨fun F' => by dsimp [zF]; split_ifs <;> norm_num,
    fun F' hF' => by
      have hne : F' ≠ F := fun h => hF' (h ▸ hF)
      simp [zF, hne],
    by simp [zF, hF]⟩
  have hs := hsaddle wx0 hwx0 zF hzF
  have hΦ_zF : Φ wStar zF = ∑ x ∈ F, wStar x := by
    dsimp [Φ, zF]
    rw [Finset.sum_eq_single F]
    · simp
    · intro F' _ hne
      simp [hne]
    · intro hmem
      exact (hmem hF).elim
  linarith [hΦ_x0, hΦ_zF]

private lemma D_zero_J_feasible_rect (T : LossTable) (b : ℕ+)
    (B : Finset (Word T.X b.1)) (dec : JDecoder T b.1) (hfeas : IsJFeasible T b 0 B dec) :
    ∃ F : Fin b.1 → Finset (Fin T.X),
      (∀ i, F i ∈ (zeroCoverHypergraph T 0).edges) ∧ ∀ u ∈ B, ∀ i, u i ∈ F i := by
  classical
  let F : Fin b.1 → Finset (Fin T.X) := fun i => Finset.univ.filter (fun x => ∃ u ∈ B, u i = x)
  refine ⟨F, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun qi => ?_⟩,
    fun u hu i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩⟩
  let q0 : Fin b.1 → Fin T.Q := fun j => if j = i then qi else ⟨0, T.hQ⟩
  refine ⟨dec q0 i, fun x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := (Finset.mem_filter.mp hx).2
  have hsum0 := hfeas u hu q0
  simp only [Rat.cast_zero, mul_zero] at hsum0
  have hnn : ∀ j : Fin b.1,
      0 ≤ ∑ a : Fin T.A, (dec q0 j).probs a * (T.c (u j) (q0 j) a : ℝ) := fun j =>
    Finset.sum_nonneg (fun a _ => mul_nonneg ((dec q0 j).nonneg a)
      (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1))
  have hle_i : ∑ a : Fin T.A, (dec q0 i).probs a * (T.c (u i) (q0 i) a : ℝ) ≤
      ∑ j : Fin b.1, ∑ a : Fin T.A, (dec q0 j).probs a * (T.c (u j) (q0 j) a : ℝ) :=
    Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hqi : q0 i = qi := by simp [q0]
  rw [← hqi]
  simp only [Rat.cast_zero, max_self]
  linarith [hnn i]

private lemma K_J_le_of_hasJCoverSize {T : LossTable} {b : ℕ+} {D : ℚ} {hD : 0 ≤ D} {K : ℕ}
    (h : HasJCoverSize T b D K) : K_J T b D hD ≤ K := by
  classical
  by_cases hle : K ≤ T.X ^ b.1
  · exact Nat.find_min' (exists_exact_J_cover T b D hD) ⟨hle, h⟩
  · exact le_trans (K_J_spec T b D hD).1 (le_of_not_ge hle)

private lemma K_C_le_of_hasCCoverSize {T : LossTable} {b : ℕ+} {D : ℚ} {hD : 0 ≤ D} {K : ℕ}
    (h : HasCCoverSize T b D K) : K_C T b D hD ≤ K := by
  classical
  by_cases hle : K ≤ T.X ^ b.1
  · exact Nat.find_min' (exists_exact_C_cover T b D hD) ⟨hle, h⟩
  · exact le_trans (K_C_spec T b D hD).1 (le_of_not_ge hle)

private lemma K_L_le_of_hasLCoverSize {T : LossTable} {b : ℕ+} {D : ℚ} {hD : 0 ≤ D} {K : ℕ}
    (h : HasLCoverSize T b D K) : K_L T b D hD ≤ K := by
  classical
  by_cases hle : K ≤ T.X ^ b.1
  · exact Nat.find_min' (exists_exact_L_cover T b D hD) ⟨hle, h⟩
  · exact le_trans (K_L_spec T b D hD).1 (le_of_not_ge hle)

private lemma exists_pnat_log2_linear_div_le (A B ε : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ n : ℕ+, log2 ((n.1 : ℝ) * A + B) / (n.1 : ℝ) ≤ ε := by
  let M : ℝ := 2 * (A + B) / (ε * Real.log 2)
  let n : ℕ := Nat.ceil (M ^ 2) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  refine ⟨⟨n, hn_pos⟩, ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hM_lt_sqrt : M < Real.sqrt (n : ℝ) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hceil : M ^ 2 ≤ (Nat.ceil (M ^ 2) : ℝ) := Nat.le_ceil _
    have hn_eq : (n : ℝ) = (Nat.ceil (M ^ 2) : ℝ) + 1 := by
      dsimp [n]
      push_cast
      rfl
    linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have harg_pos : 0 < (n : ℝ) * A + B := by linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) hA]
  have hlog_sqrt : Real.log ((n : ℝ) * A + B) ≤ 2 * Real.sqrt ((n : ℝ) * A + B) := by
    have hsq : Real.log ((n : ℝ) * A + B) = 2 * Real.log (Real.sqrt ((n : ℝ) * A + B)) := by
      conv_lhs => rw [← Real.mul_self_sqrt harg_pos.le]
      rw [Real.log_mul (Real.sqrt_pos.mpr harg_pos).ne' (Real.sqrt_pos.mpr harg_pos).ne']
      ring
    have hle : Real.log (Real.sqrt ((n : ℝ) * A + B)) ≤ Real.sqrt ((n : ℝ) * A + B) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr harg_pos)) (by linarith)
    linarith
  have hsqrt_bound : Real.sqrt ((n : ℝ) * A + B) ≤ Real.sqrt (n : ℝ) * (A + B) := by
    have h1 : (n : ℝ) * A + B ≤ (n : ℝ) * (A + B) ^ 2 := by
      have hB_le : B ≤ (n : ℝ) * B := le_mul_of_one_le_left (by linarith) hn_ge1
      have hsq : A + B ≤ (A + B) ^ 2 := by nlinarith
      calc
        (n : ℝ) * A + B ≤ (n : ℝ) * A + (n : ℝ) * B := by linarith
        _ = (n : ℝ) * (A + B) := by ring
        _ ≤ (n : ℝ) * (A + B) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
    calc
      Real.sqrt ((n : ℝ) * A + B) ≤ Real.sqrt ((n : ℝ) * (A + B) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (n : ℝ) * (A + B) := by
          rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)]
  have hdiv_sqrt : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
    have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    conv_lhs => arg 2; rw [hn_eq]
    field [hsqrt_pos.ne']
  have hlog_div : Real.log ((n : ℝ) * A + B) / (n : ℝ) ≤ ε * Real.log 2 := by
    calc
      Real.log ((n : ℝ) * A + B) / (n : ℝ)
          ≤ (2 * Real.sqrt ((n : ℝ) * A + B)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hlog_sqrt (by linarith)
      _ ≤ (2 * (Real.sqrt (n : ℝ) * (A + B))) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = 2 * (A + B) * (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
      _ = 2 * (A + B) / Real.sqrt (n : ℝ) := by rw [hdiv_sqrt]; ring
      _ ≤ 2 * (A + B) / M := by
            have hM_pos : 0 < M :=
                div_pos (mul_pos zero_lt_two (by linarith)) (mul_pos hε log_two_pos)
            exact div_le_div_of_nonneg_left (by linarith) hM_pos hM_lt_sqrt.le
      _ = ε * Real.log 2 := by
            have h2_ne : (ε * Real.log 2) ≠ 0 := (mul_pos hε log_two_pos).ne'
            have hAB_pos : 0 < A + B := by linarith
            dsimp [M]
            field_simp [h2_ne, hAB_pos.ne']
  unfold log2
  have hn_posR : (0 : ℝ) < (n : ℝ) := by linarith
  change Real.log ((n : ℝ) * A + B) / Real.log 2 / (n : ℝ) ≤ ε
  rw [div_div, div_le_iff₀ (mul_pos log_two_pos hn_posR)]
  rw [div_le_iff₀ hn_posR] at hlog_div
  linarith

/-- Full zero-budget fractional cover equality for `J`, `C`, and `L`. -/
theorem budget_zero_fractional_cover_all (T : LossTable) :
    R_J T 0 (le_refl 0) = log2 (fracCover (zeroCoverHypergraph T 0)) ∧
    R_C T 0 (le_refl 0) = log2 (fracCover (zeroCoverHypergraph T 0)) ∧
    R_L T 0 (le_refl 0) = log2 (fracCover (zeroCoverHypergraph T 0)) := by
  classical
  let H₀ := zeroCoverHypergraph T 0
  let t : ℝ := fracCover H₀
  have ht_ge1 : 1 ≤ t := fracCover_ge_one T.hX H₀
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  obtain ⟨w, hw, hw_bound⟩ := fracCover_dual T.hX H₀
  have hlower : log2 t ≤ R_J T 0 (le_refl 0) := by
    refine le_ciInf (fun b => ?_)
    let μ : Word T.X b.1 → ℝ := fun u => ∏ i : Fin b.1, w (u i)
    have hμ_nn : ∀ u, 0 ≤ μ u := fun u => Finset.prod_nonneg (fun i _ => hw.1 (u i))
    have hμ_sum : ∑ u : Word T.X b.1, μ u = 1 := by
      dsimp [μ]
      rw [← Fintype.prod_sum (fun (_ : Fin b.1) x => w x)]
      exact Finset.prod_eq_one (fun _ _ => hw.2)
    obtain ⟨_, cov, hcov, hfeas⟩ := (K_J_spec T b 0 (le_refl 0)).2
    have hcov_mass : ∀ k : Fin (K_J T b 0 (le_refl 0)), ∑ u ∈ cov k, μ u ≤ (1 / t) ^ b.1 := by
      intro k
      obtain ⟨dec, hdec⟩ := hfeas k
      obtain ⟨F, hF_edge, hF_mem⟩ := D_zero_J_feasible_rect T b (cov k) dec hdec
      calc
        ∑ u ∈ cov k, μ u
            ≤ ∑ u ∈ Finset.univ.filter (fun u : Word T.X b.1 => ∀ i, u i ∈ F i), μ u :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hF_mem u hu⟩)
                (fun u _ _ => hμ_nn u)
        _ = ∑ u : Word T.X b.1, ∏ i : Fin b.1, (if u i ∈ F i then w (u i) else 0) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl (fun u _ => ?_)
              by_cases hu : ∀ i, u i ∈ F i
              · have hite : (if ∀ i, u i ∈ F i then μ u else 0) = μ u :=
                  ite_eq_left_iff.mpr (fun h => (h hu).elim)
                rw [hite]
                exact Finset.prod_congr rfl (fun i _ => by simp [hu i])
              · have hite : (if ∀ i, u i ∈ F i then μ u else 0) = 0 :=
                  ite_eq_right_iff.mpr (fun h => (hu h).elim)
                rw [hite]
                push Not at hu
                obtain ⟨i0, hi0⟩ := hu
                symm
                exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        _ = ∏ i : Fin b.1, ∑ x : Fin T.X, (if x ∈ F i then w x else 0) :=
              (Fintype.prod_sum (fun i x => if x ∈ F i then w x else 0)).symm
        _ = ∏ i : Fin b.1, ∑ x ∈ F i, w x := by
              refine Finset.prod_congr rfl (fun i _ => ?_)
              simp only [Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ ∏ _i : Fin b.1, (1 / t) := by
              refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun x _ => hw.1 x))
                (fun i _ => hw_bound (F i) (hF_edge i))
        _ = (1 / t) ^ b.1 := by simp
    have htotal : 1 ≤ (K_J T b 0 (le_refl 0) : ℝ) * (1 / t) ^ b.1 := by
      calc
        (1 : ℝ) = ∑ u : Word T.X b.1, μ u := hμ_sum.symm
        _ ≤ ∑ k : Fin (K_J T b 0 (le_refl 0)), ∑ u ∈ cov k, μ u := by
              have hpt : ∀ u : Word T.X b.1,
                  μ u ≤ ∑ k : Fin (K_J T b 0 (le_refl 0)), if u ∈ cov k then μ u else 0 := by
                intro u
                obtain ⟨k0, hk0⟩ := hcov u
                have h1 : μ u = if u ∈ cov k0 then μ u else 0 := by simp [hk0]
                nth_rw 1 [h1]
                exact Finset.single_le_sum
                  (f := fun k => if u ∈ cov k then μ u else 0)
                  (fun k _ => by split_ifs <;> [exact hμ_nn u; exact le_rfl])
                  (Finset.mem_univ k0)
              refine le_trans (Finset.sum_le_sum (fun u _ => hpt u)) (le_of_eq ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun k _ => ?_)
              simp only [Finset.sum_ite_mem, Finset.univ_inter]
        _ ≤ ∑ _k : Fin (K_J T b 0 (le_refl 0)), (1 / t) ^ b.1 :=
              Finset.sum_le_sum (fun k _ => hcov_mass k)
        _ = (K_J T b 0 (le_refl 0) : ℝ) * (1 / t) ^ b.1 := by simp
    have htb : t ^ b.1 ≤ (K_J T b 0 (le_refl 0) : ℝ) := by
      have htb_pos : 0 < t ^ b.1 := pow_pos ht_pos b.1
      rw [one_div, inv_pow, ← div_eq_mul_inv] at htotal
      rwa [le_div_iff₀ htb_pos, one_mul] at htotal
    have hlog : (b.1 : ℝ) * log2 t ≤ log2 (K_J T b 0 (le_refl 0) : ℝ) := by
      have h1 := log2_le_log2 (pow_pos ht_pos b.1) htb
      have hsp : log2 (t ^ b.1) = (b.1 : ℝ) * log2 t := by
        unfold log2; rw [Real.log_pow, mul_div_assoc]
      rwa [hsp] at h1
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    rwa [le_div_iff₀ hb_pos, mul_comm]
  have hupper : R_L T 0 (le_refl 0) ≤ log2 t := by
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    let t' : ℝ := t * (2 : ℝ) ^ (ε / 2)
    have ht_lt_t' : t < t' := by
      have hpow : (1 : ℝ) < (2 : ℝ) ^ (ε / 2) :=
        Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
      dsimp [t']
      nlinarith
    obtain ⟨_, ⟨z, hz, rfl⟩, hz_lt⟩ := exists_lt_of_csInf_lt (fracCover_set_nonempty H₀) ht_lt_t'
    let S : ℝ := ∑ F ∈ H₀.edges, z F
    have hS_ge : t ≤ S := csInf_le (fracCover_set_bddBelow H₀) ⟨z, hz, rfl⟩
    have hS_pos : 0 < S := lt_of_lt_of_le ht_pos hS_ge
    let EdgeType := { F : Finset (Fin T.X) // F ∈ H₀.edges }
    let π : EdgeType → ℝ := fun F => z F.1 / S
    have hπ_prob : IsProbDist π := by
      refine ⟨fun F => div_nonneg (hz.1 F.1) hS_pos.le, ?_⟩
      dsimp [π]
      rw [← Finset.sum_div]
      have hsum : ∑ F : EdgeType, z F.1 = S :=
        Finset.sum_coe_sort H₀.edges (fun F => z F)
      rw [hsum, div_self hS_pos.ne']
    have hF_strat : ∀ F : EdgeType, ∀ q : Fin T.Q, ∃ a : Simplex T.A T.hA,
        ∀ x ∈ F.1, ∑ act : Fin T.A, a.probs act * (T.c x q act : ℝ) ≤ 0 := by
      intro F q
      have hmem := (Finset.mem_filter.mp F.2).2 q
      simpa using hmem
    have hlogX_nn : 0 ≤ Real.log (T.X : ℝ) := Real.log_nonneg (by exact_mod_cast T.hX)
    obtain ⟨b, hb_bound⟩ := exists_pnat_log2_linear_div_le (Real.log (T.X : ℝ)) 2 (ε / 2)
      hlogX_nn (by norm_num) (by linarith)
    let π_b : (Fin b.1 → EdgeType) → ℝ := fun Fvec => ∏ i : Fin b.1, π (Fvec i)
    have hπb_prob : IsProbDist π_b := by
      refine ⟨fun Fvec => Finset.prod_nonneg (fun i _ => hπ_prob.1 (Fvec i)), ?_⟩
      dsimp [π_b]
      rw [← Fintype.prod_sum (fun (_ : Fin b.1) (F : EdgeType) => π F)]
      exact Finset.prod_eq_one (fun _ _ => hπ_prob.2)
    let p_min : ℝ := (1 / S) ^ b.1
    have hS_ge1 : 1 ≤ S := le_trans ht_ge1 hS_ge
    have hp0 : 0 < p_min := pow_pos (div_pos one_pos hS_pos) b.1
    have hp1 : p_min ≤ 1 :=
        pow_le_one₀ (div_nonneg zero_le_one hS_pos.le) ((div_le_one hS_pos).mpr hS_ge1)
    let covers : (Fin b.1 → EdgeType) → Word T.X b.1 → Prop := fun Fvec u =>
      ∀ i : Fin b.1, u i ∈ (Fvec i).1
    have hcov_prob : ∀ u ∈ (Finset.univ : Finset (Word T.X b.1)),
        p_min ≤ ∑ Fvec : Fin b.1 → EdgeType, if covers Fvec u then π_b Fvec else 0 := by
      intro u _
      have heq_sum :
          (∑ Fvec : Fin b.1 → EdgeType, if covers Fvec u then π_b Fvec else 0) =
            ∏ i : Fin b.1, ∑ F : EdgeType, if u i ∈ F.1 then π F else 0 := by
        have hpt : ∀ Fvec : Fin b.1 → EdgeType,
            (if covers Fvec u then π_b Fvec else 0) =
              ∏ i : Fin b.1, (if u i ∈ (Fvec i).1 then π (Fvec i) else 0) := by
          intro Fvec
          by_cases hc : covers Fvec u
          · have hite : (if covers Fvec u then π_b Fvec else 0) = π_b Fvec :=
              ite_eq_left_iff.mpr (fun h => (h hc).elim)
            rw [hite]
            exact Finset.prod_congr rfl (fun i _ => by simp [hc i])
          · have hite : (if covers Fvec u then π_b Fvec else 0) = 0 :=
              ite_eq_right_iff.mpr (fun h => (hc h).elim)
            rw [hite]
            dsimp [covers] at hc
            push Not at hc
            obtain ⟨i0, hi0⟩ := hc
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
        simp_rw [hpt]
        exact (Fintype.prod_sum (fun i (F : EdgeType) => if u i ∈ F.1 then π F else 0)).symm
      have hp_eq : p_min = ∏ _i : Fin b.1, (1 / S) := by simp [p_min]
      rw [heq_sum, hp_eq]
      refine Finset.prod_le_prod₀ (fun _ _ => div_nonneg zero_le_one hS_pos.le) (fun i _ => ?_)
      have h1S : 1 / S ≤ ∑ F : EdgeType, if u i ∈ F.1 then π F else 0 := by
        have hz_cov := hz.2.2 (u i)
        have hdiv : 1 / S ≤ (∑ F ∈ H₀.edges, if u i ∈ F then z F else 0) / S :=
          div_le_div_of_nonneg_right hz_cov hS_pos.le
        refine le_trans hdiv (le_of_eq ?_)
        rw [Finset.sum_div]
        have hsort :
            (∑ F ∈ H₀.edges, (if u i ∈ F then z F else 0) / S) =
              ∑ F : EdgeType, (if u i ∈ F.1 then z F.1 else 0) / S :=
          (Finset.sum_coe_sort H₀.edges (fun F => (if u i ∈ F then z F else 0) / S)).symm
        rw [hsort]
        refine Finset.sum_congr rfl (fun F _ => ?_)
        split_ifs <;> simp [π]
      exact h1S
    have hS0_ne : (Finset.univ : Finset (Word T.X b.1)).Nonempty :=
      ⟨(word_nonempty T b).some, Finset.mem_univ _⟩
    obtain ⟨K, hK1, hK_le, cs, hcs⟩ := exists_greedy_cover covers π_b hπb_prob
      Finset.univ hS0_ne p_min hp0 hp1 hcov_prob
    have hLcov : HasLCoverSize T b 0 K := by
      refine ⟨hK1, fun k => Finset.univ.filter (fun u => covers (cs k) u),
        fun u => ?_, fun k => ?_⟩
      · obtain ⟨k, hk⟩ := hcs u (Finset.mem_univ u)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hk⟩⟩
      · let dec : LDecoder T b.1 := fun i qi => Classical.choose (hF_strat (cs k i) qi)
        refine ⟨dec, fun u hu q => ?_⟩
        have huc : covers (cs k) u := (Finset.mem_filter.mp hu).2
        simp only [Rat.cast_zero, mul_zero]
        refine Finset.sum_nonpos (fun i _ => ?_)
        exact Classical.choose_spec (hF_strat (cs k i) (q i)) (u i) (huc i)
    have hKL_le : (K_L T b 0 (le_refl 0) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast K_L_le_of_hasLCoverSize (hD := le_rfl) hLcov
    have hcard_univ : ((Finset.univ : Finset (Word T.X b.1)).card : ℝ) = (T.X : ℝ) ^ b.1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rfl
    have hK_real_le' : (K : ℝ) ≤ S ^ b.1 * ((b.1 : ℝ) * Real.log (T.X : ℝ) + 2) := by
      have hceil_lt : (K : ℝ) <
          (Real.log ((Finset.univ : Finset (Word T.X b.1)).card : ℝ) + 1) / p_min + 1 :=
        lt_of_le_of_lt (by exact_mod_cast hK_le) (Nat.ceil_lt_add_one (by
          have h1 : (1 : ℝ) ≤ ((Finset.univ : Finset (Word T.X b.1)).card : ℝ) := by
            exact_mod_cast hS0_ne.card_pos
          exact div_nonneg (by linarith [Real.log_nonneg h1]) hp0.le))
      rw [hcard_univ, Real.log_pow] at hceil_lt
      have hdiv_eq : ((b.1 : ℝ) * Real.log (T.X : ℝ) + 1) / p_min =
          S ^ b.1 * ((b.1 : ℝ) * Real.log (T.X : ℝ) + 1) := by
        dsimp [p_min]
        rw [one_div_pow, div_eq_mul_inv, one_div, inv_inv, mul_comm]
      have hSb_ge1 : 1 ≤ S ^ b.1 := one_le_pow₀ hS_ge1
      rw [hdiv_eq] at hceil_lt
      linarith
    have hRL_bdd : BddBelow (Set.range (fun b' : ℕ+ =>
        log2 (K_L T b' 0 (le_refl 0) : ℝ) / (b'.1 : ℝ))) :=
      ⟨0, by
        rintro _ ⟨b', rfl⟩
        exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one T b' 0 (le_refl 0)))
            (Nat.cast_nonneg _)⟩
    have hRL_le_b := ciInf_le hRL_bdd b
    have hKL_pos : (0 : ℝ) < (K_L T b 0 (le_refl 0) : ℝ) := by
      exact_mod_cast K_L_ge_one T b 0 (le_refl 0)
    have hSb_pos : 0 < S ^ b.1 := pow_pos hS_pos b.1
    have hlin_pos : 0 < (b.1 : ℝ) * Real.log (T.X : ℝ) + 2 := by
      linarith [mul_nonneg (Nat.cast_nonneg b.1) hlogX_nn]
    have hlog_le : log2 (K_L T b 0 (le_refl 0) : ℝ) ≤
        (b.1 : ℝ) * log2 S + log2 ((b.1 : ℝ) * Real.log (T.X : ℝ) + 2) := by
      have h1 := log2_le_log2 hKL_pos (le_trans hKL_le hK_real_le')
      have hsp : log2 (S ^ b.1 * ((b.1 : ℝ) * Real.log (T.X : ℝ) + 2)) =
          (b.1 : ℝ) * log2 S + log2 ((b.1 : ℝ) * Real.log (T.X : ℝ) + 2) := by
        unfold log2
        rw [Real.log_mul hSb_pos.ne' hlin_pos.ne', Real.log_pow]
        ring
      rwa [hsp] at h1
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hdiv_b : log2 (K_L T b 0 (le_refl 0) : ℝ) / (b.1 : ℝ) ≤
        log2 S + log2 ((b.1 : ℝ) * Real.log (T.X : ℝ) + 2) / (b.1 : ℝ) := by
      refine le_trans (div_le_div_of_nonneg_right hlog_le hb_pos.le) (le_of_eq ?_)
      rw [add_div, mul_div_cancel_left₀ _ hb_pos.ne']
    have hlogS_lt : log2 S ≤ log2 t + ε / 2 := by
      have h1 := log2_le_log2 hS_pos hz_lt.le
      have hsp : log2 t' = log2 t + ε / 2 := by
        dsimp [t']
        unfold log2
        rw [Real.log_mul ht_pos.ne' (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
        field [hl2]
      exact le_trans h1 (le_of_eq hsp)
    change R_L T 0 (le_refl 0) ≤ _ at hRL_le_b
    linarith [hRL_le_b, hdiv_b, hb_bound, hlogS_lt]
  have hord := rate_ordering_and_fekete T 0 (le_refl 0) zero_le_one
  have hRJ_eq : R_J T 0 (le_refl 0) = log2 t := by linarith [hord.2.1, hord.2.2.1]
  have hRC_eq : R_C T 0 (le_refl 0) = log2 t := by linarith [hord.2.1, hord.2.2.1]
  have hRL_eq : R_L T 0 (le_refl 0) = log2 t := by linarith [hord.2.1, hord.2.2.1]
  exact ⟨hRJ_eq, hRC_eq, hRL_eq⟩

/-- Frozen signature: Zero-budget rate equals `log2 t(F_0)` for `J` and `C`. -/
theorem budget_zero_fractional_cover (T : LossTable) :
    R_J T 0 (le_refl 0) = log2 (fracCover (zeroCoverHypergraph T 0)) ∧
    R_C T 0 (le_refl 0) = R_J T 0 (le_refl 0) := by
  have h := budget_zero_fractional_cover_all T
  exact ⟨h.1, h.2.1.trans h.1.symm⟩

end ZeroRateAndBudgetBoundaries

/-! ## Section 4: `V_b`, `C_b`, `R_b` Duality, Finite-Net Approximation & Converses -/

section ExponentialGameAndConverses

private lemma shannonEntropy_eq_neg_sum {α : Type*} [Fintype α] (p : α → ℝ) :
    shannonEntropy p = -∑ x : α, p x * log2 (p x) := by
  unfold shannonEntropy
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hpx : p x = 0
  · simp [hpx]
  · simp [hpx]

private lemma shannonEntropy_continuous {α : Type*} [Fintype α] :
    Continuous (fun p : α → ℝ => shannonEntropy p) := by
  have heq : (fun p : α → ℝ => shannonEntropy p) =
      fun p => -(∑ x : α, p x * Real.log (p x)) / Real.log 2 := by
    funext p
    rw [shannonEntropy_eq_neg_sum]
    unfold log2
    simp_rw [← mul_div_assoc, ← Finset.sum_div, neg_div]
  rw [heq]
  refine Continuous.div_const (Continuous.neg ?_) _
  exact continuous_finsetSum Finset.univ (fun x _ =>
      Real.continuous_mul_log.comp (continuous_apply x))

/-- Mutual information `I(X; Y)` in bits for prior `P` and channel `W`. -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β]
    (P : α → ℝ) (W : α → β → ℝ) : ℝ :=
  ∑ x : α, ∑ y : β, P x * W x y * log2 (W x y / (∑ x' : α, P x' * W x' y))

lemma mutualInfo_eq_sub {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} {W : α → β → ℝ} (hP : IsProbDist P) (hW : ∀ x, IsProbDist (W x)) :
    mutualInfo P W =
      shannonEntropy (fun y => ∑ x : α, P x * W x y) - ∑ x : α, P x * shannonEntropy (W x) := by
  let π : β → ℝ := fun y => ∑ x : α, P x * W x y
  have hterm : ∀ x : α, ∀ y : β,
      P x * W x y * log2 (W x y / π y) = P x * W x y * log2 (W x y) - P x * W x y * log2 (π y) := by
    intro x y
    by_cases hpx : P x = 0
    · simp [hpx]
    · by_cases hwxy : W x y = 0
      · simp [hwxy]
      · have hpx_pos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hpx)
        have hw_pos : 0 < W x y := lt_of_le_of_ne ((hW x).1 y) (Ne.symm hwxy)
        have hπ_pos : 0 < π y := by
          have hle : P x * W x y ≤ π y :=
            Finset.single_le_sum (fun x' _ =>
                mul_nonneg (hP.1 x') ((hW x').1 y)) (Finset.mem_univ x)
          exact lt_of_lt_of_le (mul_pos hpx_pos hw_pos) hle
        unfold log2
        rw [Real.log_div hw_pos.ne' hπ_pos.ne']
        ring
  calc
    mutualInfo P W
        = ∑ x : α, ∑ y : β, (P x * W x y * log2 (W x y) - P x * W x y * log2 (π y)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hterm x y))
    _ = (∑ x : α, ∑ y : β, P x * W x y * log2 (W x y)) -
          ∑ x : α, ∑ y : β, P x * W x y * log2 (π y) := by
          simp_rw [Finset.sum_sub_distrib]
    _ = (-∑ x : α, P x * shannonEntropy (W x)) - (-shannonEntropy π) := by
          congr 1
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [shannonEntropy_eq_neg_sum, mul_neg, neg_neg, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun y _ => by ring)
          · rw [shannonEntropy_eq_neg_sum, neg_neg, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            dsimp [π]
            rw [Finset.sum_mul]
    _ = shannonEntropy π - ∑ x : α, P x * shannonEntropy (W x) := by ring

private lemma mutualInfo_continuousOn {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} (hP : IsProbDist P) :
    ContinuousOn (fun W : α → β → ℝ => mutualInfo P W) { W | ∀ x, IsProbDist (W x) } := by
  have heq : Set.EqOn (fun W : α → β → ℝ => mutualInfo P W)
      (fun W => shannonEntropy (fun y => ∑ x : α, P x * W x y) -
        ∑ x : α, P x * shannonEntropy (W x))
      { W | ∀ x, IsProbDist (W x) } := fun _ hW => mutualInfo_eq_sub hP hW
  refine ContinuousOn.congr ?_ heq
  refine Continuous.continuousOn ?_
  refine Continuous.sub ?_ ?_
  · refine shannonEntropy_continuous.comp (continuous_pi (fun y =>
      continuous_finsetSum Finset.univ (fun x _ =>
        continuous_const.mul ((continuous_apply y).comp (continuous_apply x)))))
  · refine continuous_finsetSum Finset.univ (fun x _ =>
      continuous_const.mul (shannonEntropy_continuous.comp (continuous_apply x)))

private lemma mutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} {W : α → β → ℝ} (hP : IsProbDist P) (hW : ∀ x, IsProbDist (W x)) :
    0 ≤ mutualInfo P W := by
  let π : β → ℝ := fun y => ∑ x : α, P x * W x y
  have hπ : IsProbDist π := by
    refine ⟨fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (hP.1 x) ((hW x).1 y)), ?_⟩
    dsimp [π]
    rw [Finset.sum_comm]
    calc
      ∑ x : α, ∑ y : β, P x * W x y
          = ∑ x : α, P x * ∑ y : β, W x y :=
            Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ x : α, P x * 1 := Finset.sum_congr rfl (fun x _ => by rw [(hW x).2])
      _ = 1 := by simpa using hP.2
  have heq : mutualInfo P W = ∑ x : α, P x * klDiv (W x) π := by
    unfold mutualInfo klDiv
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hw : W x y = 0
    · simp [hw]
    · simp only [hw, ↓reduceIte]
      ring
  rw [heq]
  refine Finset.sum_nonneg (fun x _ => ?_)
  by_cases hpx : P x = 0
  · simp [hpx]
  · have hpx_pos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hpx)
    refine mul_nonneg (hP.1 x) (klDiv_nonneg (hW x) hπ (fun y hwy => ?_))
    have hwy_pos : 0 < W x y := lt_of_le_of_ne ((hW x).1 y) (Ne.symm hwy)
    have hle : P x * W x y ≤ π y :=
      Finset.single_le_sum (fun x' _ => mul_nonneg (hP.1 x') ((hW x').1 y)) (Finset.mem_univ x)
    exact lt_of_lt_of_le (mul_pos hpx_pos hwy_pos) hle

private lemma mutualInfo_le_shannonEntropy {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} {W : α → β → ℝ} (hP : IsProbDist P) (hW : ∀ x, IsProbDist (W x)) :
    mutualInfo P W ≤ shannonEntropy (fun y => ∑ x : α, P x * W x y) := by
  rw [mutualInfo_eq_sub hP hW]
  have hnn : 0 ≤ ∑ x : α, P x * shannonEntropy (W x) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hP.1 x) (shannonEntropy_nonneg (hW x)))
  linarith

private lemma log_sum_ineq_two {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h1 : b₁ = 0 → a₁ = 0) (h2 : b₂ = 0 → a₂ = 0) :
    (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) ≤
      a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
  by_cases hb1z : b₁ = 0
  · have ha1z := h1 hb1z
    simp [hb1z, ha1z]
  · by_cases hb2z : b₂ = 0
    · have ha2z := h2 hb2z
      simp [hb2z, ha2z]
    · have hb1_pos : 0 < b₁ := lt_of_le_of_ne hb₁ (Ne.symm hb1z)
      have hb2_pos : 0 < b₂ := lt_of_le_of_ne hb₂ (Ne.symm hb2z)
      let B : ℝ := b₁ + b₂
      have hB_pos : 0 < B := add_pos hb1_pos hb2_pos
      have hconv := Real.convexOn_mul_log.2
        (Set.mem_Ici.mpr (div_nonneg ha₁ hb1_pos.le))
        (Set.mem_Ici.mpr (div_nonneg ha₂ hb2_pos.le))
        (div_nonneg hb1_pos.le hB_pos.le) (div_nonneg hb2_pos.le hB_pos.le)
        (by dsimp [B]; field [hB_pos.ne'])
      have harg : (b₁ / B) • (a₁ / b₁) + (b₂ / B) • (a₂ / b₂) = (a₁ + a₂) / B := by
        simp only [smul_eq_mul]
        dsimp [B]
        field [hb1_pos.ne', hb2_pos.ne', hB_pos.ne']
      rw [harg] at hconv
      have hmul := mul_le_mul_of_nonneg_left hconv hB_pos.le
      have hlhs : B * (((a₁ + a₂) / B) * Real.log ((a₁ + a₂) / B)) =
          (a₁ + a₂) * Real.log ((a₁ + a₂) / (b₁ + b₂)) := by
        dsimp [B]
        field_simp [hB_pos.ne']
      have hrhs : B * ((b₁ / B) • ((a₁ / b₁) * Real.log (a₁ / b₁)) +
            (b₂ / B) • ((a₂ / b₂) * Real.log (a₂ / b₂))) =
          a₁ * Real.log (a₁ / b₁) + a₂ * Real.log (a₂ / b₂) := by
        simp only [smul_eq_mul]
        dsimp [B]
        field [hb1_pos.ne', hb2_pos.ne', hB_pos.ne']
      linarith

private lemma mutualInfo_convexOn {α β : Type*} [Fintype α] [Fintype β]
    {P : α → ℝ} (hP : IsProbDist P) :
    ConvexOn ℝ { W : α → β → ℝ | ∀ x, IsProbDist (W x) } (fun W => mutualInfo P W) := by
  have hconv : Convex ℝ { W : α → β → ℝ | ∀ x, IsProbDist (W x) } := by
    intro W₁ hW₁ W₂ hW₂ c₁ c₂ hc₁ hc₂ hsum x
    exact probDistSet_convex (hW₁ x) (hW₂ x) hc₁ hc₂ hsum
  refine ⟨hconv, fun W₁ hW₁ W₂ hW₂ c₁ c₂ hc₁ hc₂ _ => ?_⟩
  simp only [smul_eq_mul]
  let π₁ : β → ℝ := fun y => ∑ x' : α, P x' * W₁ x' y
  let π₂ : β → ℝ := fun y => ∑ x' : α, P x' * W₂ x' y
  let W := c₁ • W₁ + c₂ • W₂
  have hπ_eq : ∀ y : β, (∑ x' : α, P x' * W x' y) = c₁ * π₁ y + c₂ * π₂ y := by
    intro y
    dsimp [W, π₁, π₂]
    calc
      ∑ x' : α, P x' * (c₁ * W₁ x' y + c₂ * W₂ x' y)
          = ∑ x' : α, (c₁ * (P x' * W₁ x' y) + c₂ * (P x' * W₂ x' y)) :=
            Finset.sum_congr rfl (fun x' _ => by ring)
      _ = c₁ * (∑ x' : α, P x' * W₁ x' y) + c₂ * (∑ x' : α, P x' * W₂ x' y) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpt : ∀ x : α, ∀ y : β,
      P x * W x y * log2 (W x y / (c₁ * π₁ y + c₂ * π₂ y)) ≤
        c₁ * (P x * W₁ x y * log2 (W₁ x y / π₁ y)) +
        c₂ * (P x * W₂ x y * log2 (W₂ x y / π₂ y)) := by
    intro x y
    by_cases hpx : P x = 0
    · simp [hpx]
    · have hpx_pos : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm hpx)
      have ha₁ : 0 ≤ c₁ * W₁ x y := mul_nonneg hc₁ ((hW₁ x).1 y)
      have ha₂ : 0 ≤ c₂ * W₂ x y := mul_nonneg hc₂ ((hW₂ x).1 y)
      have hb₁ : 0 ≤ c₁ * π₁ y :=
          mul_nonneg hc₁ (Finset.sum_nonneg (fun x' _ => mul_nonneg (hP.1 x') ((hW₁ x').1 y)))
      have hb₂ : 0 ≤ c₂ * π₂ y :=
          mul_nonneg hc₂ (Finset.sum_nonneg (fun x' _ => mul_nonneg (hP.1 x') ((hW₂ x').1 y)))
      have h1 : c₁ * π₁ y = 0 → c₁ * W₁ x y = 0 := by
        intro hz
        rcases mul_eq_zero.mp hz with hc1z | hπ1z
        · simp [hc1z]
        · have hle : P x * W₁ x y ≤ π₁ y :=
            Finset.single_le_sum (fun x' _ =>
                mul_nonneg (hP.1 x') ((hW₁ x').1 y)) (Finset.mem_univ x)
          have hnn : 0 ≤ P x * W₁ x y := mul_nonneg hpx_pos.le ((hW₁ x).1 y)
          have hpw : P x * W₁ x y = 0 := by linarith
          have hwz : W₁ x y = 0 := (mul_eq_zero.mp hpw).resolve_left hpx
          simp [hwz]
      have h2 : c₂ * π₂ y = 0 → c₂ * W₂ x y = 0 := by
        intro hz
        rcases mul_eq_zero.mp hz with hc2z | hπ2z
        · simp [hc2z]
        · have hle : P x * W₂ x y ≤ π₂ y :=
            Finset.single_le_sum (fun x' _ =>
                mul_nonneg (hP.1 x') ((hW₂ x').1 y)) (Finset.mem_univ x)
          have hnn : 0 ≤ P x * W₂ x y := mul_nonneg hpx_pos.le ((hW₂ x).1 y)
          have hpw : P x * W₂ x y = 0 := by linarith
          have hwz : W₂ x y = 0 := (mul_eq_zero.mp hpw).resolve_left hpx
          simp [hwz]
      have hls := log_sum_ineq_two ha₁ ha₂ hb₁ hb₂ h1 h2
      have hdiv_ls :
          (c₁ * W₁ x y + c₂ * W₂ x y) *
              log2 ((c₁ * W₁ x y + c₂ * W₂ x y) / (c₁ * π₁ y + c₂ * π₂ y)) ≤
            c₁ * W₁ x y * log2 (W₁ x y / π₁ y) + c₂ * W₂ x y * log2 (W₂ x y / π₂ y) := by
        unfold log2
        have heq1 : c₁ * W₁ x y * (Real.log (c₁ * W₁ x y / (c₁ * π₁ y)) / Real.log 2) =
            c₁ * W₁ x y * (Real.log (W₁ x y / π₁ y) / Real.log 2) := by
          by_cases hc1z : c₁ = 0
          · simp [hc1z]
          · rw [mul_div_mul_left _ _ hc1z]
        have heq2 : c₂ * W₂ x y * (Real.log (c₂ * W₂ x y / (c₂ * π₂ y)) / Real.log 2) =
            c₂ * W₂ x y * (Real.log (W₂ x y / π₂ y) / Real.log 2) := by
          by_cases hc2z : c₂ = 0
          · simp [hc2z]
          · rw [mul_div_mul_left _ _ hc2z]
        rw [← heq1, ← heq2]
        simp_rw [← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right hls log_two_pos.le
      have hmul := mul_le_mul_of_nonneg_left hdiv_ls hpx_pos.le
      have hw_eq : W x y = c₁ * W₁ x y + c₂ * W₂ x y := rfl
      rw [hw_eq]
      linarith
  calc
    mutualInfo P W
        = ∑ x : α, ∑ y : β, P x * W x y * log2 (W x y / (c₁ * π₁ y + c₂ * π₂ y)) := by
          unfold mutualInfo
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by
            rw [hπ_eq y]))
    _ ≤ ∑ x : α, ∑ y : β,
          (c₁ * (P x * W₁ x y * log2 (W₁ x y / π₁ y)) +
           c₂ * (P x * W₂ x y * log2 (W₂ x y / π₂ y))) :=
          Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hpt x y))
    _ = c₁ * mutualInfo P W₁ + c₂ * mutualInfo P W₂ := by
          unfold mutualInfo
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl

private lemma upperVectorSet_nonempty (T : LossTable) (b : ℕ+) :
    ({ l : Word T.X b.1 → ℝ | IsUpperVector T b l }).Nonempty :=
  ⟨fun _ => (b.1 : ℝ), const_upperVector T b⟩

private lemma upperVectorSet_convex (T : LossTable) (b : ℕ+) :
    Convex ℝ { l : Word T.X b.1 → ℝ | IsUpperVector T b l } := by
  intro l₁ hl₁ l₂ hl₂ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨fun u => add_nonneg (mul_nonneg hc₁ (hl₁.1 u)) (mul_nonneg hc₂ (hl₂.1 u)),
    fun u => ?_, fun μ hμ => ?_⟩
  · change c₁ * l₁ u + c₂ * l₂ u ≤ (b.1 : ℝ)
    calc
      c₁ * l₁ u + c₂ * l₂ u ≤ c₁ * (b.1 : ℝ) + c₂ * (b.1 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hl₁.2.1 u) hc₁)
          (mul_le_mul_of_nonneg_left (hl₂.2.1 u) hc₂)
      _ = (b.1 : ℝ) := by rw [← add_mul, hsum, one_mul]
  · change (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
        ∑ u : Word T.X b.1, μ u * (c₁ * l₁ u + c₂ * l₂ u)
    have h1 := hl₁.2.2 μ hμ
    have h2 := hl₂.2.2 μ hμ
    have heq :
        ∑ u : Word T.X b.1, μ u * (c₁ * l₁ u + c₂ * l₂ u) =
          c₁ * (∑ u : Word T.X b.1, μ u * l₁ u) + c₂ * (∑ u : Word T.X b.1, μ u * l₂ u) := by
      calc
        ∑ u : Word T.X b.1, μ u * (c₁ * l₁ u + c₂ * l₂ u)
            = ∑ u : Word T.X b.1, (c₁ * (μ u * l₁ u) + c₂ * (μ u * l₂ u)) :=
              Finset.sum_congr rfl (fun u _ => by ring)
        _ = c₁ * (∑ u : Word T.X b.1, μ u * l₁ u) + c₂ * (∑ u : Word T.X b.1, μ u * l₂ u) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [heq]
    calc
      (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0))
          = c₁ * (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) +
            c₂ * (∑ i : Fin b.1,
                g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) := by
              rw [← add_mul, hsum, one_mul]
      _ ≤ c₁ * (∑ u : Word T.X b.1, μ u * l₁ u) + c₂ * (∑ u : Word T.X b.1, μ u * l₂ u) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hc₁) (mul_le_mul_of_nonneg_left h2 hc₂)

private lemma upperVectorSet_isCompact (T : LossTable) (b : ℕ+) :
    IsCompact { l : Word T.X b.1 → ℝ | IsUpperVector T b l } := by
  have hclosed : IsClosed { l : Word T.X b.1 → ℝ | IsUpperVector T b l } := by
    have h1 : IsClosed { l : Word T.X b.1 → ℝ | ∀ u, 0 ≤ l u } := by
      have heq : { l : Word T.X b.1 → ℝ | ∀ u, 0 ≤ l u } =
          ⋂ u : Word T.X b.1, { l | 0 ≤ l u } := by ext l; simp
      rw [heq]
      exact isClosed_iInter (fun u => isClosed_le continuous_const (continuous_apply u))
    have h2 : IsClosed { l : Word T.X b.1 → ℝ | ∀ u, l u ≤ (b.1 : ℝ) } := by
      have heq : { l : Word T.X b.1 → ℝ | ∀ u, l u ≤ (b.1 : ℝ) } =
          ⋂ u : Word T.X b.1, { l | l u ≤ (b.1 : ℝ) } := by ext l; simp
      rw [heq]
      exact isClosed_iInter (fun u => isClosed_le (continuous_apply u) continuous_const)
    have h3 : IsClosed { l : Word T.X b.1 → ℝ |
        ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ →
          (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
            ∑ u : Word T.X b.1, μ u * l u } := by
      have heq :
          { l : Word T.X b.1 → ℝ |
            ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ →
              (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
                ∑ u : Word T.X b.1, μ u * l u } =
          ⋂ μ : Word T.X b.1 → ℝ, ⋂ _ : IsProbDist μ,
            { l | (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
                ∑ u : Word T.X b.1, μ u * l u } := by
        ext l
        simp
      rw [heq]
      refine isClosed_iInter (fun μ => isClosed_iInter (fun _ => isClosed_le continuous_const ?_))
      exact continuous_finsetSum Finset.univ (fun u _ => continuous_const.mul (continuous_apply u))
    have heq_set : { l : Word T.X b.1 → ℝ | IsUpperVector T b l } =
        { l | ∀ u, 0 ≤ l u } ∩ ({ l | ∀ u, l u ≤ (b.1 : ℝ) } ∩
          { l | ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ →
            (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
              ∑ u : Word T.X b.1, μ u * l u }) := by
      ext l
      simp [IsUpperVector]
    rw [heq_set]
    exact h1.inter (h2.inter h3)
  have hsub : { l : Word T.X b.1 → ℝ | IsUpperVector T b l } ⊆
      Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (b.1 : ℝ)) := fun l hl u _ => ⟨hl.1 u, hl.2.1 u⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc)) hclosed hsub

private lemma inner_Vb_nonempty' (T : LossTable) (b : ℕ+) (s : ℝ) (P : Word T.X b.1 → ℝ) :
    { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
        IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) }.Nonempty :=
  ⟨∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * (b.1 : ℝ)), fun _ => (b.1 : ℝ),
    const_upperVector T b, rfl⟩

private lemma inner_Vb_bddAbove' (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s)
    {P : Word T.X b.1 → ℝ} (hP : IsProbDist P) :
    BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
        IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
  refine ⟨1, ?_⟩
  rintro w ⟨l, hl, rfl⟩
  calc
    ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u)
        ≤ ∑ u : Word T.X b.1, P u * 1 := by
          refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hP.1 u))
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))
    _ = 1 := by simpa using hP.2

/-- Existence of an optimal prior `P*` attaining `V_b(T, b, s)` for any `s ≥ 0`. -/
theorem exists_optimal_prior_V_b (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    ∃ PStar : Word T.X b.1 → ℝ, IsProbDist PStar ∧
      sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
        IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, PStar u * (2 : ℝ) ^ (-s * l u) } =
      V_b T b s := by
  classical
  have : Nonempty (Word T.X b.1) := word_nonempty T b
  let φ : (Word T.X b.1 → ℝ) → ℝ := fun P =>
    sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
      IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) }
  have hφ_cont : ContinuousOn φ (probDistSet (Word T.X b.1)) := by
    rw [Metric.continuousOn_iff]
    intro P₁ hP₁ ε hε
    let N : ℝ := (Fintype.card (Word T.X b.1) : ℝ)
    have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨ε / (N + 1), div_pos hε (by linarith), fun P₂ hP₂ hdist => ?_⟩
    have hdiff : ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l →
        |(∑ u : Word T.X b.1, P₁ u * (2 : ℝ) ^ (-s * l u)) -
          (∑ u : Word T.X b.1, P₂ u * (2 : ℝ) ^ (-s * l u))| ≤ N * (ε / (N + 1)) := by
      intro l hl
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ u : Word T.X b.1,
          |P₁ u * (2 : ℝ) ^ (-s * l u) - P₂ u * (2 : ℝ) ^ (-s * l u)| ≤ ε / (N + 1) := by
        intro u
        have heq : P₁ u * (2 : ℝ) ^ (-s * l u) - P₂ u * (2 : ℝ) ^ (-s * l u) =
            (P₁ u - P₂ u) * (2 : ℝ) ^ (-s * l u) := by ring
        rw [heq, abs_mul]
        have hpow_nn : 0 ≤ (2 : ℝ) ^ (-s * l u) := Real.rpow_nonneg (by norm_num) _
        have hpow_le1 : (2 : ℝ) ^ (-s * l u) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))
        rw [abs_of_nonneg hpow_nn]
        have hdu : |P₂ u - P₁ u| < ε / (N + 1) := by
          have h1 := dist_le_pi_dist P₂ P₁ u
          rw [Real.dist_eq] at h1
          exact lt_of_le_of_lt h1 hdist
        have hdu' : |P₁ u - P₂ u| < ε / (N + 1) := by rwa [abs_sub_comm] at hdu
        calc
          |P₁ u - P₂ u| * (2 : ℝ) ^ (-s * l u) ≤ |P₁ u - P₂ u| * 1 :=
            mul_le_mul_of_nonneg_left hpow_le1 (abs_nonneg _)
          _ = |P₁ u - P₂ u| := mul_one _
          _ ≤ ε / (N + 1) := hdu'.le
      calc
        |∑ u : Word T.X b.1, (P₁ u * (2 : ℝ) ^ (-s * l u) - P₂ u * (2 : ℝ) ^ (-s * l u))|
            ≤ ∑ u : Word T.X b.1, |P₁ u * (2 : ℝ) ^ (-s * l u) - P₂ u * (2 : ℝ) ^ (-s * l u)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Word T.X b.1, (ε / (N + 1)) := Finset.sum_le_sum (fun u _ => hterm u)
        _ = N * (ε / (N + 1)) := by simp [N]
    have h12 : φ P₁ ≤ φ P₂ + N * (ε / (N + 1)) := by
      refine csSup_le (inner_Vb_nonempty' T b s P₁) ?_
      rintro w ⟨l, hl, rfl⟩
      have hle2 : ∑ u : Word T.X b.1, P₂ u * (2 : ℝ) ^ (-s * l u) ≤ φ P₂ :=
        le_csSup (inner_Vb_bddAbove' T b hs hP₂) ⟨l, hl, rfl⟩
      have hd := (abs_sub_le_iff.mp (hdiff l hl)).1
      linarith
    have h21 : φ P₂ ≤ φ P₁ + N * (ε / (N + 1)) := by
      refine csSup_le (inner_Vb_nonempty' T b s P₂) ?_
      rintro w ⟨l, hl, rfl⟩
      have hle1 : ∑ u : Word T.X b.1, P₁ u * (2 : ℝ) ^ (-s * l u) ≤ φ P₁ :=
        le_csSup (inner_Vb_bddAbove' T b hs hP₁) ⟨l, hl, rfl⟩
      have hd := (abs_sub_le_iff.mp (hdiff l hl)).2
      linarith
    have hlt_eps : N * (ε / (N + 1)) < ε := by
      have h1 : N / (N + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc
        N * (ε / (N + 1)) = (N / (N + 1)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε
        _ = ε := one_mul ε
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  obtain ⟨PStar, hPStar, hmin⟩ :=
    probDistSet_isCompact.exists_isMinOn probDistSet_nonempty hφ_cont
  refine ⟨PStar, hPStar, le_antisymm ?_ ?_⟩
  · refine le_csInf ?_ ?_
    · exact ⟨φ PStar, PStar, hPStar, rfl⟩
    · rintro v ⟨P, hP, rfl⟩
      exact hmin hP
  · have hbdd : BddBelow { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧ v = φ P } :=
      ⟨0, by
        rintro v ⟨P, hP, rfl⟩
        exact le_csSup_of_le (inner_Vb_bddAbove' T b hs hP) ⟨fun _ => (b.1 : ℝ),
            const_upperVector T b, rfl⟩
          (Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))⟩
    exact csInf_le hbdd ⟨PStar, hPStar, rfl⟩

private lemma mutualInfo_add_s_mul_loss_lower {β : Type*} [Fintype β] [Nonempty β]
    (T : LossTable) (b : ℕ+) {P : Word T.X b.1 → ℝ} (hP : IsProbDist P)
    {W : Word T.X b.1 → β → ℝ} (hW : ∀ u, IsProbDist (W u))
    (l_y : β → Word T.X b.1 → ℝ) (hl : ∀ y, IsUpperVector T b (l_y y))
    {s : ℝ} (hs : 0 ≤ s) :
    -log2 (sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
        IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) }) ≤
      mutualInfo P W + s * ∑ u : Word T.X b.1, P u * ∑ y : β, W u y * l_y y u := by
  let π : β → ℝ := fun y => ∑ u : Word T.X b.1, P u * W u y
  have hπ_prob : IsProbDist π := by
    refine ⟨fun y => Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) ((hW u).1 y)), ?_⟩
    dsimp [π]
    rw [Finset.sum_comm]
    calc
      ∑ u : Word T.X b.1, ∑ y : β, P u * W u y
          = ∑ u : Word T.X b.1, P u * ∑ y : β, W u y :=
            Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ u : Word T.X b.1, P u * 1 := Finset.sum_congr rfl (fun u _ => by rw [(hW u).2])
      _ = 1 := by simpa using hP.2
  let Z : Word T.X b.1 → ℝ := fun u => ∑ y : β, π y * (2 : ℝ) ^ (-s * l_y y u)
  have hZ_pos : ∀ u, 0 < Z u := by
    intro u
    have hlow : (2 : ℝ) ^ (-s * (b.1 : ℝ)) ≤ Z u := by
      calc
        (2 : ℝ) ^ (-s * (b.1 : ℝ))
            = ∑ y : β, π y * (2 : ℝ) ^ (-s * (b.1 : ℝ)) := by
              rw [← Finset.sum_mul, hπ_prob.2, one_mul]
        _ ≤ Z u := by
            refine Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left ?_ (hπ_prob.1 y))
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonpos_left ((hl y).2.1 u) (neg_nonpos.mpr hs))
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlow
  have hrow : ∀ u : Word T.X b.1, P u ≠ 0 →
      -log2 (Z u) ≤
        (∑ y : β, W u y * log2 (W u y / π y)) + s * ∑ y : β, W u y * l_y y u := by
    intro u hpu
    have hpu_pos : 0 < P u := lt_of_le_of_ne (hP.1 u) (Ne.symm hpu)
    let Q : β → ℝ := fun y => π y * (2 : ℝ) ^ (-s * l_y y u) / Z u
    have hQ_prob : IsProbDist Q := by
      refine ⟨fun y => div_nonneg (mul_nonneg (hπ_prob.1 y) (Real.rpow_nonneg (by norm_num) _))
        (hZ_pos u).le, ?_⟩
      dsimp [Q]
      rw [← Finset.sum_div]
      exact div_self (hZ_pos u).ne'
    have hkl : 0 ≤ klDiv (W u) Q := by
      refine klDiv_nonneg (hW u) hQ_prob (fun y hwy => ?_)
      have hwy_pos : 0 < W u y := lt_of_le_of_ne ((hW u).1 y) (Ne.symm hwy)
      have hπy_pos : 0 < π y := lt_of_lt_of_le (mul_pos hpu_pos hwy_pos)
        (Finset.single_le_sum (fun u' _ => mul_nonneg (hP.1 u') ((hW u').1 y)) (Finset.mem_univ u))
      exact div_pos (mul_pos hπy_pos (Real.rpow_pos_of_pos (by norm_num) _)) (hZ_pos u)
    have hkl_eq :
        klDiv (W u) Q =
          (∑ y : β, W u y * log2 (W u y / π y)) + s * (∑ y : β, W u y * l_y y u) + log2 (Z u) := by
      unfold klDiv
      have hpt : ∀ y : β,
          (if W u y = 0 then 0 else W u y * log2 (W u y / Q y)) =
            W u y * log2 (W u y / π y) + s * (W u y * l_y y u) + W u y * log2 (Z u) := by
        intro y
        by_cases hwy : W u y = 0
        · simp [hwy]
        · simp only [hwy, ↓reduceIte]
          have hwy_pos : 0 < W u y := lt_of_le_of_ne ((hW u).1 y) (Ne.symm hwy)
          have hπy_pos : 0 < π y := lt_of_lt_of_le (mul_pos hpu_pos hwy_pos)
            (Finset.single_le_sum (fun u' _ =>
                mul_nonneg (hP.1 u') ((hW u').1 y)) (Finset.mem_univ u))
          have hpow_pos : 0 < (2 : ℝ) ^ (-s * l_y y u) := Real.rpow_pos_of_pos (by norm_num) _
          have hdiv_eq : W u y / Q y = (W u y / π y) * Z u / (2 : ℝ) ^ (-s * l_y y u) := by
            dsimp [Q]
            field_simp [hπy_pos.ne', hpow_pos.ne', (hZ_pos u).ne']
          rw [hdiv_eq]
          unfold log2
          rw [Real.log_div (mul_pos (div_pos hwy_pos hπy_pos) (hZ_pos u)).ne' hpow_pos.ne',
            Real.log_mul (div_pos hwy_pos hπy_pos).ne' (hZ_pos u).ne',
            Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
          have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
          field [hl2]
      calc
        ∑ y : β, (if W u y = 0 then 0 else W u y * log2 (W u y / Q y))
            = ∑ y : β, (W u y * log2 (W u y / π y) + s * (W u y * l_y y u) + W u y * log2 (Z u)) :=
              Finset.sum_congr rfl (fun y _ => hpt y)
        _ = (∑ y : β, W u y * log2 (W u y / π y)) +
            s * (∑ y : β, W u y * l_y y u) + (∑ y : β, W u y) * log2 (Z u) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ y : β, W u y * log2 (W u y / π y)) + s * (∑ y : β, W u y * l_y y u) +
            log2 (Z u) := by
              rw [(hW u).2, one_mul]
    linarith
  have hsum_row :
      ∑ u : Word T.X b.1, P u * (-log2 (Z u)) ≤
        mutualInfo P W + s * ∑ u : Word T.X b.1, P u * ∑ y : β, W u y * l_y y u := by
    calc
      ∑ u : Word T.X b.1, P u * (-log2 (Z u))
          ≤ ∑ u : Word T.X b.1,
              P u * ((∑ y : β, W u y * log2 (W u y / π y)) + s * ∑ y : β, W u y * l_y y u) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            by_cases hpu : P u = 0
            · simp [hpu]
            · exact mul_le_mul_of_nonneg_left (hrow u hpu) (hP.1 u)
      _ = (∑ u : Word T.X b.1, ∑ y : β, P u * W u y * log2 (W u y / π y)) +
            s * ∑ u : Word T.X b.1, P u * ∑ y : β, W u y * l_y y u := by
            have heq : ∀ u : Word T.X b.1,
                P u * ((∑ y : β, W u y * log2 (W u y / π y)) + s * ∑ y : β, W u y * l_y y u) =
                  (∑ y : β, P u * W u y * log2 (W u y / π y)) +
                    s * (P u * ∑ y : β, W u y * l_y y u) := by
              intro u
              rw [mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl (fun y _ => by ring)
              · ring
            simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = mutualInfo P W + s * ∑ u : Word T.X b.1, P u * ∑ y : β, W u y * l_y y u := rfl
  have hjensen :
      -log2 (∑ u : Word T.X b.1, P u * Z u) ≤ ∑ u : Word T.X b.1, P u * (-log2 (Z u)) := by
    have hconc := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun u _ => hP.1 u) hP.2 (fun u _ => Set.mem_Ioi.mpr (hZ_pos u))
    simp only [smul_eq_mul] at hconc
    have hdiv := div_le_div_of_nonneg_right hconc log_two_pos.le
    unfold log2
    rw [Finset.sum_div] at hdiv
    have heq_sum : ∑ u : Word T.X b.1, P u * Real.log (Z u) / Real.log 2 =
        ∑ u : Word T.X b.1, P u * (Real.log (Z u) / Real.log 2) :=
      Finset.sum_congr rfl (fun u _ => by ring)
    rw [heq_sum] at hdiv
    linarith [show ∑ u : Word T.X b.1, P u * (-(Real.log (Z u) / Real.log 2)) =
      -∑ u : Word T.X b.1, P u * (Real.log (Z u) / Real.log 2) by
      simp_rw [mul_neg, Finset.sum_neg_distrib]]
  have hZ_swap :
      ∑ u : Word T.X b.1, P u * Z u ≤
        sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } := by
    have heq : ∑ u : Word T.X b.1, P u * Z u =
        ∑ y : β, π y * (∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_y y u)) := by
      dsimp [Z]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      refine Finset.sum_congr rfl (fun u _ => by ring)
    rw [heq]
    calc
      ∑ y : β, π y * (∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_y y u))
          ≤ ∑ y : β, π y * sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } :=
            Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
              (le_csSup (inner_Vb_bddAbove' T b hs hP) ⟨l_y y, hl y, rfl⟩) (hπ_prob.1 y))
      _ = _ := by rw [← Finset.sum_mul, hπ_prob.2, one_mul]
  have hPZ_pos : 0 < ∑ u : Word T.X b.1, P u * Z u := by
    have hlow : (2 : ℝ) ^ (-s * (b.1 : ℝ)) ≤ ∑ u : Word T.X b.1, P u * Z u := by
      have hminZ : ∀ u, (2 : ℝ) ^ (-s * (b.1 : ℝ)) ≤ Z u := fun u => by
        calc
          (2 : ℝ) ^ (-s * (b.1 : ℝ))
              = ∑ y : β, π y * (2 : ℝ) ^ (-s * (b.1 : ℝ)) := by
                rw [← Finset.sum_mul, hπ_prob.2, one_mul]
          _ ≤ Z u := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonpos_left ((hl y).2.1 u) (neg_nonpos.mpr hs)))
              (hπ_prob.1 y))
      calc
        (2 : ℝ) ^ (-s * (b.1 : ℝ)) = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * (b.1 : ℝ)) := by
          rw [← Finset.sum_mul, hP.2, one_mul]
        _ ≤ ∑ u : Word T.X b.1, P u * Z u :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hminZ u) (hP.1 u))
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlow
  have hlog_antitone := log2_le_log2 hPZ_pos hZ_swap
  linarith

/-- Channel data-processing converse: `R_b(T, b, D) ≤ log2 K_J(T, b, D)`. -/
theorem R_b_le_log2_K_J (T : LossTable) (b : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    R_b T b D ≤ log2 (K_J T b D hD0 : ℝ) := by
  classical
  refine csSup_le (R_b_set_nonempty T b D) ?_
  rintro v ⟨s, hs, rfl⟩
  obtain ⟨PStar, hPStar, hPStar_eq⟩ := exists_optimal_prior_V_b T b hs
  obtain ⟨hK1, cov, hcov, hfeas⟩ := (K_J_spec T b D hD0).2
  have : Nonempty (Fin (K_J T b D hD0)) := ⟨⟨0, hK1⟩⟩
  let enc : Word T.X b.1 → Fin (K_J T b D hD0) := fun u => Classical.choose (hcov u)
  have henc_mem : ∀ u, u ∈ cov (enc u) := fun u => Classical.choose_spec (hcov u)
  -- For each label `k`, extract upper vector `l_k` from its `J`-decoder
  let l_k : Fin (K_J T b D hD0) → Word T.X b.1 → ℝ := fun k u =>
    let dec := Classical.choose (hfeas k)
    Finset.univ.sup' (⟨fun _ => ⟨0, T.hQ⟩, Finset.mem_univ _⟩ :
        (Finset.univ : Finset (Fin b.1 → Fin T.Q)).Nonempty)
      (fun q => ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ))
  have hl_k_upper : ∀ k, IsUpperVector T b (l_k k) := by
    intro k
    let dec := Classical.choose (hfeas k)
    rw [upperVector_duality]
    refine ⟨fun u => Finset.le_sup'_of_le _ (Finset.mem_univ (fun _ => ⟨0, T.hQ⟩))
        (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun a _ =>
          mul_nonneg ((dec _ i).nonneg a) (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)))),
      fun u => Finset.sup'_le _ _ (fun q _ => by
        calc
          ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (u i) (q i) a : ℝ)
              ≤ ∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * 1 :=
                Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ =>
                  mul_le_mul_of_nonneg_left (by exact_mod_cast (T.h_bounds _ _ _).2)
                    ((dec q i).nonneg a)))
          _ = ∑ i : Fin b.1, 1 := Finset.sum_congr rfl (fun i _ => by
                simp only [mul_one, (dec q i).sum_one])
          _ = (b.1 : ℝ) := by simp),
      dec, fun u q => Finset.le_sup' (fun q' => ∑ i : Fin b.1, ∑ a : Fin T.A,
        (dec q' i).probs a * (T.c (u i) (q' i) a : ℝ)) (Finset.mem_univ q)⟩
  have hl_k_feas : ∀ u : Word T.X b.1, l_k (enc u) u ≤ (b.1 : ℝ) * (D : ℝ) := by
    intro u
    dsimp [l_k]
    refine Finset.sup'_le _ _ (fun q _ => ?_)
    exact Classical.choose_spec (hfeas (enc u)) u (henc_mem u) q
  let W : Word T.X b.1 → Fin (K_J T b D hD0) → ℝ := fun u k => if k = enc u then 1 else 0
  have hW_prob : ∀ u, IsProbDist (W u) := fun u => isProbDist_dirac (enc u)
  have hlower := mutualInfo_add_s_mul_loss_lower T b hPStar hW_prob l_k hl_k_upper hs
  rw [hPStar_eq] at hlower
  have hC_eq : -log2 (V_b T b s) = C_b T b s := rfl
  rw [hC_eq] at hlower
  have hloss : ∑ u : Word T.X b.1, PStar u * ∑ k : Fin (K_J T b D hD0), W u k * l_k k u ≤
      (b.1 : ℝ) * (D : ℝ) := by
    calc
      ∑ u : Word T.X b.1, PStar u * ∑ k : Fin (K_J T b D hD0), W u k * l_k k u
          = ∑ u : Word T.X b.1, PStar u * l_k (enc u) u := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            congr 1
            dsimp [W]
            rw [Finset.sum_eq_single (enc u)]
            · simp
            · intro k _ hk; simp [hk]
            · intro hk; exact (hk (Finset.mem_univ _)).elim
      _ ≤ ∑ u : Word T.X b.1, PStar u * ((b.1 : ℝ) * (D : ℝ)) :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hl_k_feas u) (hPStar.1 u))
      _ = (b.1 : ℝ) * (D : ℝ) := by rw [← Finset.sum_mul, hPStar.2, one_mul]
  have hinfo : mutualInfo PStar W ≤ log2 (K_J T b D hD0 : ℝ) := by
    refine le_trans (mutualInfo_le_shannonEntropy hPStar hW_prob) ?_
    let π_out : Fin (K_J T b D hD0) → ℝ := fun k => ∑ u : Word T.X b.1, PStar u * W u k
    have hπ_prob : IsProbDist π_out := by
      refine ⟨fun k => Finset.sum_nonneg (fun u _ => mul_nonneg (hPStar.1 u) ((hW_prob u).1 k)), ?_⟩
      dsimp [π_out]
      rw [Finset.sum_comm]
      calc
        ∑ u : Word T.X b.1, ∑ k : Fin (K_J T b D hD0), PStar u * W u k
            = ∑ u : Word T.X b.1, PStar u * 1 :=
              Finset.sum_congr rfl (fun u _ => by rw [← Finset.mul_sum, (hW_prob u).2])
        _ = 1 := by simpa using hPStar.2
    have hcard := shannonEntropy_le_log2_card hπ_prob
    rwa [Fintype.card_fin] at hcard
  nlinarith [mul_le_mul_of_nonneg_left hloss hs]

private lemma isProbDist_prod_word {X : ℕ} (n : ℕ) {p : Fin X → ℝ} (hp : IsProbDist p) :
    IsProbDist (fun u : Word X n => ∏ i : Fin n, p (u i)) := by
  refine ⟨fun u => Finset.prod_nonneg (fun i _ => hp.1 (u i)), ?_⟩
  rw [← Fintype.prod_sum (fun (_ : Fin n) x => p x)]
  exact Finset.prod_eq_one (fun _ _ => hp.2)

private lemma prod_word_marginal_eq {X n : ℕ} {p : Fin X → ℝ} (hp : IsProbDist p)
    (i : Fin n) (x : Fin X) :
    ∑ u : Word X n, (if u i = x then ∏ j : Fin n, p (u j) else 0) = p x := by
  classical
  let φ : Fin n → Fin X → ℝ := fun j y => if j = i then (if y = x then p y else 0) else p y
  have hprod : ∀ u : Word X n,
      (if u i = x then ∏ j : Fin n, p (u j) else 0) = ∏ j : Fin n, φ j (u j) := by
    intro u
    rw [← Finset.mul_prod_erase Finset.univ (fun j => φ j (u j)) (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, φ j (u j) = ∏ j ∈ Finset.univ.erase i, p (u j) :=
      Finset.prod_congr rfl (fun j hj => by simp [φ, (Finset.mem_erase.mp hj).1])
    rw [hrest]
    by_cases hu : u i = x
    · simp only [hu, ↓reduceIte, φ]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => p (u j)) (Finset.mem_univ i), hu]
    · simp [hu, φ]
  simp_rw [hprod]
  rw [← Fintype.prod_sum φ]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ y : Fin X, φ j y) (Finset.mem_univ i)]
  have hi_sum : ∑ y : Fin X, φ i y = p x := by simp [φ]
  have hother : ∏ j ∈ Finset.univ.erase i, ∑ y : Fin X, φ j y = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have heq : ∑ y : Fin X, φ j y = ∑ y : Fin X, p y :=
      Finset.sum_congr rfl (fun y _ => by simp [φ, hne])
    rw [heq, hp.2]
  rw [hi_sum, hother, mul_one]

private def qPref (T : LossTable) (n : ℕ+)
    (q_step_best : (m : ℕ) → m < n.1 → (Fin m → Fin T.Q) → Fin T.X → Fin T.Q) :
    (m : ℕ) → m ≤ n.1 → (Fin m → Fin T.X) → Fin m → Fin T.Q
  | 0, _, _ => Fin.elim0
  | m + 1, hm, pref =>
    let prev := qPref T n q_step_best m (Nat.le_of_lt hm)
      (fun j => pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    let q_last := q_step_best m hm prev (pref ⟨m, Nat.lt_succ_self m⟩)
    fun j => if hj : j.1 < m then prev ⟨j.1, hj⟩ else q_last

/-- Causal chain-rule converse: `n * R_1(T, D) ≤ log2 K_C(T, n, D)`. -/
theorem mul_R_1_le_log2_K_C (T : LossTable) (n : ℕ+) (D : ℚ) (hD0 : 0 ≤ D) :
    (n.1 : ℝ) * R_b T 1 D ≤ log2 (K_C T n D hD0 : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
  rw [mul_comm, ← le_div_iff₀ hn_pos]
  refine csSup_le (R_b_set_nonempty T 1 D) ?_
  rintro v ⟨s, hs, rfl⟩
  rw [le_div_iff₀ hn_pos]
  obtain ⟨P1, hP1, hP1_eq⟩ := exists_optimal_prior_V_b T 1 hs
  let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
    { toFun := fun w => w ⟨0, (1 : ℕ+).2⟩
      invFun := fun x _ => x
      left_inv := fun w => funext (fun i => by rw [fin_pnat_one_eq_zero i])
      right_inv := fun _ => rfl }
  let P_x : Fin T.X → ℝ := fun x => P1 (fun _ => x)
  have hPx_prob : IsProbDist P_x := by
    refine ⟨fun x => hP1.1 _, ?_⟩
    rw [← Fintype.sum_equiv e1 P1 P_x (fun u =>
      congrArg P1 (funext fun i => by rw [fin_pnat_one_eq_zero i]; rfl))]
    exact hP1.2
  let P_prod : Word T.X n.1 → ℝ := fun u => ∏ i : Fin n.1, P_x (u i)
  have hPprod_prob : IsProbDist P_prod := isProbDist_prod_word n.1 hPx_prob
  obtain ⟨hK1, cov, hcov, hfeas⟩ := (K_C_spec T n D hD0).2
  have : Nonempty (Fin (K_C T n D hD0)) := ⟨⟨0, hK1⟩⟩
  let enc : Word T.X n.1 → Fin (K_C T n D hD0) := fun u => Classical.choose (hcov u)
  have henc_mem : ∀ u, u ∈ cov (enc u) := fun u => Classical.choose_spec (hcov u)
  let dec_of : Fin (K_C T n D hD0) → CDecoder T n.1 := fun k => Classical.choose (hfeas k)
  have hdec_feas : ∀ k, IsCFeasible T n D (cov k) (dec_of k) := fun k =>
      Classical.choose_spec (hfeas k)
  -- Define worst-case prefix-dependent query strategy recursively on `m ≤ n.1`
  let q_step_best : (k : Fin (K_C T n D hD0)) → (m : ℕ) → (hm : m < n.1) →
      (Fin m → Fin T.Q) → Fin T.X → Fin T.Q := fun k m hm hist_m x =>
    let dec_m : Fin T.Q → Simplex T.A T.hA := fun qi =>
      dec_of k ⟨m, hm⟩ (fun j => if hj : j.1 < m then hist_m ⟨j.1, hj⟩ else qi)
    Classical.choose (Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
      (fun qi => ∑ a : Fin T.A, (dec_m qi).probs a * (T.c x qi a : ℝ)))
  let q_pref : Fin (K_C T n D hD0) →
      (m : ℕ) → m ≤ n.1 → (Fin m → Fin T.X) → Fin m → Fin T.Q :=
    fun k => qPref T n (q_step_best k)
  have hq_pref_step : ∀ (k : Fin (K_C T n D hD0)) (m : ℕ) (hm : m < n.1)
      (pref : Fin (m + 1) → Fin T.X) (j : Fin m),
      q_pref k (m + 1) hm pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
        q_pref k m (Nat.le_of_lt hm) (fun t => pref ⟨t.1, Nat.lt_succ_of_lt t.2⟩) j := by
    intro k m hm pref j
    change qPref T n (q_step_best k) (m + 1) hm pref ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
      qPref T n (q_step_best k) m (Nat.le_of_lt hm) (fun t => pref ⟨t.1, Nat.lt_succ_of_lt t.2⟩) j
    rw [qPref]
    simp only [j.2, ↓reduceDIte]
  have hq_pref_last : ∀ (k : Fin (K_C T n D hD0)) (m : ℕ) (hm : m < n.1)
      (pref : Fin (m + 1) → Fin T.X),
      q_pref k (m + 1) hm pref ⟨m, Nat.lt_succ_self m⟩ =
        q_step_best k m hm (q_pref k m (Nat.le_of_lt hm)
          (fun t => pref ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) (pref ⟨m, Nat.lt_succ_self m⟩) := by
    intro k m hm pref
    change qPref T n (q_step_best k) (m + 1) hm pref ⟨m, Nat.lt_succ_self m⟩ =
      q_step_best k m hm (qPref T n (q_step_best k) m (Nat.le_of_lt hm)
        (fun t => pref ⟨t.1, Nat.lt_succ_of_lt t.2⟩)) (pref ⟨m, Nat.lt_succ_self m⟩)
    rw [qPref]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
  have hq_pref_prefix : ∀ (k : Fin (K_C T n D hD0)) (m : ℕ) (hm : m ≤ n.1)
      (u : Word T.X n.1) (j : Fin m),
      q_pref k m hm (fun t => u ⟨t.1, Nat.lt_of_lt_of_le t.2 hm⟩) j =
        q_pref k n.1 le_rfl u ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by
    intro k m hm u j
    -- Prove by reverse induction from `n.1` down or induction on `d = n.1 - m`
    have hgen : ∀ (d : ℕ) (m₁ m₂ : ℕ) (_hm₁ : m₁ ≤ n.1) (hm₂ : m₂ ≤ n.1),
        ∀ (hle : m₁ ≤ m₂), m₂ - m₁ = d →
        ∀ (j : Fin m₁),
          q_pref k m₁ _hm₁ (fun t => u ⟨t.1, Nat.lt_of_lt_of_le t.2 _hm₁⟩) j =
            q_pref k m₂ hm₂ (fun t => u ⟨t.1, Nat.lt_of_lt_of_le t.2 hm₂⟩)
              ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ := by
      intro d
      induction d with
      | zero =>
        intro m₁ m₂ hm₁ hm₂ hle hd j
        have heq : m₁ = m₂ := by omega
        subst heq
        rfl
      | succ d ih =>
        intro m₁ m₂ hm₁ hm₂ hle hd j
        have hm1_lt : m₁ < m₂ := by omega
        let m' := m₁ + 1
        have hm' : m' ≤ n.1 := by omega
        have hstep1 := hq_pref_step k m₁ (by omega)
          (fun t => u ⟨t.1, Nat.lt_of_lt_of_le t.2 hm'⟩) j
        have hstep2 := ih m' m₂ hm' hm₂ (by omega) (by omega) ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        exact hstep1.symm.trans hstep2
    exact hgen (n.1 - m) m n.1 hm le_rfl hm rfl j
  -- Define 1-letter upper vector `l_kv` for each `(k, prefix_i)`
  let Pref (i : Fin n.1) := Fin i.1 → Fin T.X
  let l_kv : ∀ (i : Fin n.1), (Fin (K_C T n D hD0) × Pref i) → Word T.X (1 : ℕ+).1 → ℝ :=
    fun i kv w =>
      let hist_i := q_pref kv.1 i.1 (Nat.le_of_lt i.2) kv.2
      let dec_m : Fin T.Q → Simplex T.A T.hA := fun qi =>
        dec_of kv.1 i (fun j => if hj : j.1 < i.1 then hist_i ⟨j.1, hj⟩ else qi)
      Finset.univ.sup' (fin_univ_nonempty T.hQ)
        (fun qi => ∑ a : Fin T.A, (dec_m qi).probs a * (T.c (w ⟨0, (1 : ℕ+).2⟩) qi a : ℝ))
  have hl_kv_upper : ∀ i kv, IsUpperVector T 1 (l_kv i kv) := by
    intro i kv
    let hist_i := q_pref kv.1 i.1 (Nat.le_of_lt i.2) kv.2
    let dec_m : Fin T.Q → Simplex T.A T.hA := fun qi =>
      dec_of kv.1 i (fun j => if hj : j.1 < i.1 then hist_i ⟨j.1, hj⟩ else qi)
    let dec1 : JDecoder T (1 : ℕ+).1 := fun q _ => dec_m (q ⟨0, (1 : ℕ+).2⟩)
    rw [upperVector_duality]
    refine ⟨fun w => Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, T.hQ⟩)
        (Finset.sum_nonneg (fun a _ => mul_nonneg ((dec_m _).nonneg a)
          (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1))),
      fun w => Finset.sup'_le _ _ (fun qi _ => by
        calc
          ∑ a : Fin T.A, (dec_m qi).probs a * (T.c (w ⟨0, (1 : ℕ+).2⟩) qi a : ℝ)
              ≤ ∑ a : Fin T.A, (dec_m qi).probs a * 1 :=
                Finset.sum_le_sum (fun a _ =>
                  mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (T.h_bounds (w ⟨0, (1 : ℕ+).2⟩) qi a).2)
                    ((dec_m qi).nonneg a))
          _ = 1 := by simp only [mul_one, (dec_m qi).sum_one]
          _ = ((1 : ℕ+).1 : ℝ) := by rw [pnat_one_val, Nat.cast_one]),
      dec1, fun w q => ?_⟩
    have hsum1 :
        ∑ j : Fin (1 : ℕ+).1, ∑ a : Fin T.A, (dec1 q j).probs a * (T.c (w j) (q j) a : ℝ) =
          ∑ a : Fin T.A, (dec_m (q ⟨0, (1 : ℕ+).2⟩)).probs a *
              (T.c (w ⟨0, (1 : ℕ+).2⟩) (q ⟨0, (1 : ℕ+).2⟩) a : ℝ) := by
      rw [Finset.sum_eq_single ⟨0, (1 : ℕ+).2⟩]
      · intro j _ hj; exact (hj (fin_pnat_one_eq_zero j)).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsum1]
    exact Finset.le_sup' (fun qi => ∑ a : Fin T.A, (dec_m qi).probs a *
        (T.c (w ⟨0, (1 : ℕ+).2⟩) qi a : ℝ))
      (Finset.mem_univ (q ⟨0, (1 : ℕ+).2⟩))
  -- Total path loss bound for any word `u` under `enc u`
  let proj : ∀ (i : Fin n.1), Word T.X n.1 → Pref i :=
    fun i u j => u ⟨j.1, Nat.lt_trans j.2 i.2⟩
  have hloss_word : ∀ u : Word T.X n.1,
      ∑ i : Fin n.1, l_kv i (enc u, proj i u) (fun _ => u i) ≤ (n.1 : ℝ) * (D : ℝ) := by
    intro u
    let q_u : Fin n.1 → Fin T.Q := q_pref (enc u) n.1 le_rfl u
    have hfeas_u := hdec_feas (enc u) u (henc_mem u) q_u
    have hterm_eq : ∀ i : Fin n.1,
        l_kv i (enc u, proj i u) (fun _ => u i) =
          ∑ a : Fin T.A,
            (dec_of (enc u) i (fun j => q_u ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
              (T.c (u i) (q_u i) a : ℝ) := by
      intro i
      let hist_i := q_pref (enc u) i.1 (Nat.le_of_lt i.2) (proj i u)
      let dec_m : Fin T.Q → Simplex T.A T.hA := fun qi =>
        dec_of (enc u) i (fun j => if hj : j.1 < i.1 then hist_i ⟨j.1, hj⟩ else qi)
      have hspec := Classical.choose_spec (Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
        (fun qi => ∑ a : Fin T.A, (dec_m qi).probs a * (T.c (u i) qi a : ℝ)))
      dsimp [l_kv]
      rw [hspec.2]
      have hqi_eq :
          Classical.choose (Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
            (fun qi => ∑ a : Fin T.A, (dec_m qi).probs a * (T.c (u i) qi a : ℝ))) = q_u i := by
        have hstep_eq := hq_pref_step (enc u) i.1 i.2
          (fun t => u ⟨t.1, Nat.lt_of_lt_of_le t.2 i.2⟩)
        have hlast := hq_pref_last (enc u) i.1 i.2
          (fun t => u ⟨t.1, Nat.lt_of_lt_of_le t.2 i.2⟩)
        have hpref_eq : q_pref (enc u) (i.1 + 1) i.2 (fun t => u ⟨t.1, Nat.lt_of_lt_of_le t.2 i.2⟩)
            ⟨i.1, Nat.lt_succ_self i.1⟩ = q_u i :=
          hq_pref_prefix (enc u) (i.1 + 1) i.2 u ⟨i.1, Nat.lt_succ_self i.1⟩
        rw [← hpref_eq, hlast]
      rw [hqi_eq]
      congr 1
      funext a
      congr 1
      dsimp [dec_m]
      refine congrArg (fun fn => (dec_of (enc u) i fn).probs a) (funext fun j => ?_)
      by_cases hj : j.1 < i.1
      · simp only [hj, ↓reduceDIte]
        exact hq_pref_prefix (enc u) i.1 (Nat.le_of_lt i.2) u ⟨j.1, hj⟩
      · have hji : j.1 = i.1 := by omega
        simp only [hj, ↓reduceDIte]
        exact congrArg q_u (Fin.ext hji.symm)
    simp_rw [hterm_eq]
    exact hfeas_u
  -- Define `i`-th conditional channel `W_i : Word T.X 1 → (Fin K × Pref i) → ℝ`
  let W_i : ∀ (i : Fin n.1), Word T.X (1 : ℕ+).1 → (Fin (K_C T n D hD0) × Pref i) → ℝ :=
    fun i w kv =>
      if P1 w = 0 then (if kv = (⟨0, hK1⟩, fun _ => ⟨0, T.hX⟩) then 1 else 0)
      else (∑ u : Word T.X n.1, if u i = w ⟨0, (1 : ℕ+).2⟩ ∧ enc u = kv.1 ∧ proj i u = kv.2
        then P_prod u else 0) / P1 w
  have hW_prob : ∀ i w, IsProbDist (W_i i w) := by
    intro i w
    by_cases hpw : P1 w = 0
    · refine ⟨fun kv => by dsimp [W_i]; simp only [hpw, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
      have heq : ∑ kv : Fin (K_C T n D hD0) × Pref i, W_i i w kv =
          ∑ kv : Fin (K_C T n D hD0) × Pref i,
            if kv = (⟨0, hK1⟩, fun _ => ⟨0, T.hX⟩) then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun kv _ => by dsimp [W_i]; simp only [hpw, ↓reduceIte])
      rw [heq]
      simp
    · have hpw_pos : 0 < P1 w := lt_of_le_of_ne (hP1.1 w) (Ne.symm hpw)
      refine ⟨fun kv => ?_, ?_⟩
      · dsimp [W_i]
        simp only [hpw, ↓reduceIte]
        refine div_nonneg (Finset.sum_nonneg (fun u _ => by
          split_ifs
          · exact hPprod_prob.1 u
          · exact le_rfl)) hpw_pos.le
      · have heq :
            ∑ kv : Fin (K_C T n D hD0) × Pref i, W_i i w kv =
              (∑ kv : Fin (K_C T n D hD0) × Pref i, ∑ u : Word T.X n.1,
                if u i = w ⟨0, (1 : ℕ+).2⟩ ∧ enc u = kv.1 ∧ proj i u = kv.2
                then P_prod u else 0) / P1 w := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun kv _ => by dsimp [W_i]; simp only [hpw, ↓reduceIte])
        rw [heq, Finset.sum_comm]
        have hinner :
            (∑ u : Word T.X n.1, ∑ kv : Fin (K_C T n D hD0) × Pref i,
              if u i = w ⟨0, (1 : ℕ+).2⟩ ∧ enc u = kv.1 ∧ proj i u = kv.2
              then P_prod u else 0) = P1 w := by
          have hpt : ∀ u : Word T.X n.1,
              (∑ kv : Fin (K_C T n D hD0) × Pref i,
                if u i = w ⟨0, (1 : ℕ+).2⟩ ∧ enc u = kv.1 ∧ proj i u = kv.2
                then P_prod u else 0) =
              if u i = w ⟨0, (1 : ℕ+).2⟩ then P_prod u else 0 := by
            intro u
            by_cases hui : u i = w ⟨0, (1 : ℕ+).2⟩
            · simp only [hui, true_and, ↓reduceIte]
              rw [Finset.sum_eq_single (enc u, proj i u)]
              · exact ite_eq_left_iff.mpr (fun h => (h ⟨rfl, rfl⟩).elim)
              · intro kv _ hne
                exact ite_eq_right_iff.mpr (fun h =>
                  (hne (Prod.ext h.1.symm h.2.symm)).elim)
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · simp only [hui, false_and, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hpt]
          have hm := prod_word_marginal_eq hPx_prob i (w ⟨0, (1 : ℕ+).2⟩)
          have hPx_w : P_x (w ⟨0, (1 : ℕ+).2⟩) = P1 w := by
            dsimp [P_x]
            congr 1
            funext t
            rw [fin_pnat_one_eq_zero t]
            rfl
          rwa [hPx_w] at hm
        rw [hinner, div_self hpw]
  -- Apply `mutualInfo_add_s_mul_loss_lower` at each `i`
  have hlower_i : ∀ i : Fin n.1,
      C_b T 1 s ≤ mutualInfo P1 (W_i i) +
        s * ∑ w : Word T.X (1 : ℕ+).1, P1 w * ∑ kv, W_i i w kv * l_kv i kv w := by
    intro i
    have : Nonempty (Fin (K_C T n D hD0) × Pref i) := ⟨(⟨0, hK1⟩, fun _ => ⟨0, T.hX⟩)⟩
    have hi := mutualInfo_add_s_mul_loss_lower T 1 hP1 (hW_prob i) (l_kv i) (hl_kv_upper i) hs
    rwa [hP1_eq] at hi
  -- Compute sum of expected losses across `i`
  have hPW_eq : ∀ (i : Fin n.1) (w : Word T.X (1 : ℕ+).1) (kv : Fin (K_C T n D hD0) × Pref i),
      P1 w * W_i i w kv =
        ∑ u : Word T.X n.1, if u i = w ⟨0, (1 : ℕ+).2⟩ ∧ enc u = kv.1 ∧ proj i u = kv.2
          then P_prod u else 0 := by
    intro i w kv
    by_cases hpw : P1 w = 0
    · rw [hpw, zero_mul]
      symm
      refine Finset.sum_eq_zero (fun u _ => ?_)
      split_ifs with hc
      · have hPx0 : P_x (u i) = 0 := by
          rw [hc.1]
          dsimp [P_x]
          have hw_eq : (fun _ : Fin (1 : ℕ+).1 => w ⟨0, (1 : ℕ+).2⟩) = w :=
            funext (fun t => congrArg w (fin_pnat_one_eq_zero t).symm)
          change P1 (fun _ => w ⟨0, (1 : ℕ+).2⟩) = 0
          rw [hw_eq]
          exact hpw
        dsimp [P_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hPx0
      · rfl
    · dsimp [W_i]
      simp only [hpw, ↓reduceIte]
      exact mul_div_cancel₀ _ hpw
  have hsum_loss :
      ∑ i : Fin n.1, ∑ w : Word T.X (1 : ℕ+).1, P1 w * ∑ kv, W_i i w kv * l_kv i kv w ≤
        (n.1 : ℝ) * (D : ℝ) := by
    have heq :
        ∑ i : Fin n.1, ∑ w : Word T.X (1 : ℕ+).1, P1 w * ∑ kv, W_i i w kv * l_kv i kv w =
          ∑ u : Word T.X n.1, P_prod u * ∑ i : Fin n.1,
              l_kv i (enc u, proj i u) (fun _ => u i) := by
      calc
        ∑ i : Fin n.1, ∑ w : Word T.X (1 : ℕ+).1, P1 w * ∑ kv, W_i i w kv * l_kv i kv w
            = ∑ i : Fin n.1, ∑ w : Word T.X (1 : ℕ+).1, ∑ kv,
                (P1 w * W_i i w kv) * l_kv i kv w := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun w _ => ?_))
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun kv _ => by ring)
        _ = ∑ i : Fin n.1, ∑ w : Word T.X (1 : ℕ+).1, ∑ kv, ∑ u : Word T.X n.1,
              (if u i = w ⟨0, (1 : ℕ+).2⟩ ∧ enc u = kv.1 ∧ proj i u = kv.2
               then P_prod u * l_kv i kv w else 0) := by
              refine Finset.sum_congr rfl (fun i _ =>
                Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun kv _ => ?_)))
              rw [hPW_eq, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
        _ = ∑ i : Fin n.1, ∑ u : Word T.X n.1, P_prod u *
            l_kv i (enc u, proj i u) (fun _ => u i) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.sum_eq_single (fun _ => u i)]
              · rw [Finset.sum_eq_single (enc u, proj i u)]
                · exact ite_eq_left_iff.mpr (fun h => (h ⟨rfl, rfl, rfl⟩).elim)
                · intro kv _ hne
                  exact ite_eq_right_iff.mpr (fun h =>
                    (hne (Prod.ext h.2.1.symm h.2.2.symm)).elim)
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
              · intro w _ hw
                refine Finset.sum_eq_zero (fun kv _ => ?_)
                exact ite_eq_right_iff.mpr (fun h =>
                  (hw (funext (fun t => by rw [fin_pnat_one_eq_zero t, h.1]))).elim)
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        _ = ∑ u : Word T.X n.1, P_prod u * ∑ i : Fin n.1,
            l_kv i (enc u, proj i u) (fun _ => u i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
    rw [heq]
    calc
      ∑ u : Word T.X n.1, P_prod u * ∑ i : Fin n.1, l_kv i (enc u, proj i u) (fun _ => u i)
          ≤ ∑ u : Word T.X n.1, P_prod u * ((n.1 : ℝ) * (D : ℝ)) :=
            Finset.sum_le_sum (fun u _ =>
                mul_le_mul_of_nonneg_left (hloss_word u) (hPprod_prob.1 u))
      _ = (n.1 : ℝ) * (D : ℝ) := by rw [← Finset.sum_mul, hPprod_prob.2, one_mul]
  -- Chain rule via telescoping product `M m u`
  let M : ℕ → Word T.X n.1 → ℝ := fun m u =>
    ∑ u' : Word T.X n.1,
      if enc u' = enc u ∧ ∀ j : Fin n.1, j.1 < m → u' j = u j then P_prod u' else 0
  let p_K : Fin (K_C T n D hD0) → ℝ := fun k =>
    ∑ u' : Word T.X n.1, if enc u' = k then P_prod u' else 0
  have hpK_prob : IsProbDist p_K := by
    refine ⟨fun k =>
        Finset.sum_nonneg (fun u' _ => by split_ifs <;> [exact hPprod_prob.1 u'; exact le_rfl]), ?_⟩
    dsimp [p_K]
    rw [Finset.sum_comm]
    calc
      ∑ u' : Word T.X n.1, ∑ k : Fin (K_C T n D hD0), (if enc u' = k then P_prod u' else 0)
          = ∑ u' : Word T.X n.1, P_prod u' := Finset.sum_congr rfl (fun u' _ => by simp)
      _ = 1 := hPprod_prob.2
  have hchain : ∑ i : Fin n.1, mutualInfo P1 (W_i i) = shannonEntropy p_K := by
    have hterm_i : ∀ i : Fin n.1,
        mutualInfo P1 (W_i i) =
          ∑ u : Word T.X n.1, P_prod u * log2 ((M (i.1 + 1) u / P_x (u i)) / M i.1 u) := by
      intro i
      have heq1 :
          mutualInfo P1 (W_i i) =
            ∑ u : Word T.X n.1, P_prod u *
              log2 (W_i i (fun _ => u i) (enc u, proj i u) /
                (∑ w' : Word T.X (1 : ℕ+).1, P1 w' * W_i i w' (enc u, proj i u))) := by
        unfold mutualInfo
        calc
          ∑ w : Word T.X (1 : ℕ+).1, ∑ kv, P1 w * W_i i w kv *
              log2 (W_i i w kv / ∑ w' : Word T.X (1 : ℕ+).1, P1 w' * W_i i w' kv)
              = ∑ w : Word T.X (1 : ℕ+).1, ∑ kv, ∑ u : Word T.X n.1,
                  (if u i = w ⟨0, (1 : ℕ+).2⟩ ∧ enc u = kv.1 ∧ proj i u = kv.2
                   then P_prod u * log2 (W_i i w kv /
                     ∑ w' : Word T.X (1 : ℕ+).1, P1 w' * W_i i w' kv) else 0) := by
                refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun kv _ => ?_))
                rw [hPW_eq, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
          _ = ∑ u : Word T.X n.1, P_prod u *
                log2 (W_i i (fun _ => u i) (enc u, proj i u) /
                  (∑ w' : Word T.X (1 : ℕ+).1, P1 w' * W_i i w' (enc u, proj i u))) := by
                conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [Finset.sum_eq_single (fun _ => u i)]
                · rw [Finset.sum_eq_single (enc u, proj i u)]
                  · exact ite_eq_left_iff.mpr (fun h => (h ⟨rfl, rfl, rfl⟩).elim)
                  · intro kv _ hne
                    exact ite_eq_right_iff.mpr (fun h =>
                      (hne (Prod.ext h.2.1.symm h.2.2.symm)).elim)
                  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
                · intro w _ hw
                  refine Finset.sum_eq_zero (fun kv _ => ?_)
                  exact ite_eq_right_iff.mpr (fun h =>
                    (hw (funext (fun t => by rw [fin_pnat_one_eq_zero t, h.1]))).elim)
                · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [heq1]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hpu : P_prod u = 0
      · simp [hpu]
      · have hpu_pos : 0 < P_prod u := lt_of_le_of_ne (hPprod_prob.1 u) (Ne.symm hpu)
        have hpx_ne : P_x (u i) ≠ 0 := by
          intro hz
          have : P_prod u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
          exact hpu this
        have hP1_ne : P1 (fun _ => u i) ≠ 0 := hpx_ne
        have hnum_eq :
            W_i i (fun _ => u i) (enc u, proj i u) = M (i.1 + 1) u / P_x (u i) := by
          dsimp [W_i]
          simp only [hP1_ne, ↓reduceIte]
          congr 1
          dsimp [M]
          refine Finset.sum_congr rfl (fun u' _ => ?_)
          have hcond : (u' i = u i ∧ enc u' = enc u ∧ proj i u' = proj i u) ↔
              (enc u' = enc u ∧ ∀ j : Fin n.1, j.1 < i.1 + 1 → u' j = u j) := by
            constructor
            · rintro ⟨hi_eq, he_eq, hp_eq⟩
              refine ⟨he_eq, fun j hj => ?_⟩
              by_cases hjlt : j.1 < i.1
              · exact congrFun hp_eq ⟨j.1, hjlt⟩
              · have hjeq : j = i := Fin.ext (by omega)
                rwa [hjeq]
            · rintro ⟨he_eq, hj_eq⟩
              refine ⟨hj_eq i (by omega), he_eq,
                  funext (fun t => hj_eq ⟨t.1, Nat.lt_trans t.2 i.2⟩ (Nat.lt_succ_of_lt t.2))⟩
          by_cases hc : u' i = u i ∧ enc u' = enc u ∧ proj i u' = proj i u
          · have hc' := hcond.mp hc
            rw [ite_eq_left_iff.mpr (fun h => (h hc).elim),
                ite_eq_left_iff.mpr (fun h => (h hc').elim)]
          · have hc' : ¬ (enc u' = enc u ∧ ∀ j : Fin n.1, j.1 < i.1 + 1 → u' j = u j) :=
              fun h => hc (hcond.mpr h)
            rw [ite_eq_right_iff.mpr (fun h => (hc h).elim),
                ite_eq_right_iff.mpr (fun h => (hc' h).elim)]
        have hden_eq :
            (∑ w' : Word T.X (1 : ℕ+).1, P1 w' * W_i i w' (enc u, proj i u)) = M i.1 u := by
          simp_rw [hPW_eq]
          rw [Finset.sum_comm]
          dsimp [M]
          refine Finset.sum_congr rfl (fun u' _ => ?_)
          by_cases hc : enc u' = enc u ∧ proj i u' = proj i u
          · have hc' : enc u' = enc u ∧ ∀ j : Fin n.1, j.1 < i.1 → u' j = u j :=
              ⟨hc.1, fun j hj => congrFun hc.2 ⟨j.1, hj⟩⟩
            rw [ite_eq_left_iff.mpr (fun h => (h hc').elim)]
            rw [Finset.sum_eq_single (fun _ => u' i)]
            · exact ite_eq_left_iff.mpr (fun h => (h ⟨rfl, hc.1, hc.2⟩).elim)
            · intro w' _ hw'
              exact ite_eq_right_iff.mpr (fun h =>
                (hw' (funext (fun t => by rw [fin_pnat_one_eq_zero t]; exact h.1.symm))).elim)
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
          · have hnot' : ¬ (enc u' = enc u ∧ ∀ j : Fin n.1, j.1 < i.1 → u' j = u j) := by
              rintro ⟨h1, h2⟩
              exact hc ⟨h1, funext (fun t => h2 ⟨t.1, Nat.lt_trans t.2 i.2⟩ t.2)⟩
            rw [ite_eq_right_iff.mpr (fun h => (hnot' h).elim)]
            refine Finset.sum_eq_zero (fun w' _ => ?_)
            exact ite_eq_right_iff.mpr (fun h => (hc ⟨h.2.1, h.2.2⟩).elim)
        rw [hnum_eq, hden_eq]
    simp_rw [hterm_i]
    rw [Finset.sum_comm]
    have htele : ∀ u : Word T.X n.1, P_prod u ≠ 0 →
        ∑ i : Fin n.1, log2 ((M (i.1 + 1) u / P_x (u i)) / M i.1 u) = -log2 (p_K (enc u)) := by
      intro u hpu
      have hpu_pos : 0 < P_prod u := lt_of_le_of_ne (hPprod_prob.1 u) (Ne.symm hpu)
      have hM_pos : ∀ m : ℕ, 0 < M m u := by
        intro m
        have hle : P_prod u ≤ M m u := by
          have hmem : enc u = enc u ∧ ∀ j : Fin n.1, j.1 < m → u j = u j := ⟨rfl, fun _ _ => rfl⟩
          calc
            P_prod u = if enc u = enc u ∧ ∀ j : Fin n.1, j.1 < m →
                u j = u j then P_prod u else 0 :=
              (ite_eq_left_iff.mpr (fun h => (h hmem).elim)).symm
            _ ≤ M m u := Finset.single_le_sum
                (f := fun u' =>
                  if enc u' = enc u ∧ ∀ j : Fin n.1, j.1 < m → u' j = u j then P_prod u' else 0)
                (fun u' _ => by
                  split_ifs <;> [exact hPprod_prob.1 u'; exact le_rfl])
                (Finset.mem_univ u)
        exact lt_of_lt_of_le hpu_pos hle
      have hsplit : ∀ i : Fin n.1,
          log2 ((M (i.1 + 1) u / P_x (u i)) / M i.1 u) =
            (log2 (M (i.1 + 1) u) - log2 (M i.1 u)) - log2 (P_x (u i)) := by
        intro i
        have hpx_pos : 0 < P_x (u i) := lt_of_le_of_ne (hPx_prob.1 (u i)) (fun hz =>
          hpu (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm))
        have heq_rat : (M (i.1 + 1) u / P_x (u i)) / M i.1 u =
            (M (i.1 + 1) u / M i.1 u) / P_x (u i) := by ring
        rw [heq_rat]
        unfold log2
        rw [Real.log_div (div_pos (hM_pos _) (hM_pos _)).ne' hpx_pos.ne',
          Real.log_div (hM_pos _).ne' (hM_pos _).ne']
        ring
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib]
      have hsum_M :
          ∑ i : Fin n.1, (log2 (M (i.1 + 1) u) - log2 (M i.1 u)) =
            log2 (M n.1 u) - log2 (M 0 u) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => log2 (M (k + 1) u) - log2 (M k u)) n.1]
        exact Finset.sum_range_sub (fun k => log2 (M k u)) n.1
      have hsum_Px : ∑ i : Fin n.1, log2 (P_x (u i)) = log2 (P_prod u) := by
        unfold log2
        rw [← Finset.sum_div]
        congr 1
        dsimp [P_prod]
        rw [Real.log_prod (fun i _ => (lt_of_le_of_ne (hPx_prob.1 (u i)) (fun hz =>
          hpu (Finset.prod_eq_zero (Finset.mem_univ i) hz.symm))).ne')]
      have hMn : M n.1 u = P_prod u := by
        dsimp [M]
        rw [Finset.sum_eq_single u]
        · exact ite_eq_left_iff.mpr (fun h => (h ⟨rfl, fun _ _ => rfl⟩).elim)
        · intro u' _ hne
          exact ite_eq_right_iff.mpr (fun h =>
            (hne (funext fun j => h.2 j j.2)).elim)
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      have hM0 : M 0 u = p_K (enc u) := by
        dsimp [M, p_K]
        refine Finset.sum_congr rfl (fun u' _ => by simp)
      rw [hsum_M, hsum_Px, hMn, hM0]
      ring
    have heq_u :
        ∑ u : Word T.X n.1, ∑ i : Fin n.1,
            P_prod u * log2 ((M (i.1 + 1) u / P_x (u i)) / M i.1 u) =
          ∑ u : Word T.X n.1, P_prod u * (-log2 (p_K (enc u))) := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.mul_sum]
      by_cases hpu : P_prod u = 0
      · simp [hpu]
      · rw [htele u hpu]
    rw [heq_u]
    calc
      ∑ u : Word T.X n.1, P_prod u * (-log2 (p_K (enc u)))
          = ∑ u : Word T.X n.1, ∑ k : Fin (K_C T n D hD0),
              if enc u = k then P_prod u * (-log2 (p_K k)) else 0 :=
            Finset.sum_congr rfl (fun u _ => by simp)
      _ = ∑ k : Fin (K_C T n D hD0), ∑ u : Word T.X n.1,
            if enc u = k then P_prod u * (-log2 (p_K k)) else 0 := Finset.sum_comm
      _ = ∑ k : Fin (K_C T n D hD0), p_K k * (-log2 (p_K k)) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            dsimp [p_K]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> simp)
      _ = shannonEntropy p_K := by
            rw [shannonEntropy_eq_neg_sum]
            simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hsum_lower := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlower_i i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lower
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hchain] at hsum_lower
  have hcard := shannonEntropy_le_log2_card hpK_prob
  rw [Fintype.card_fin] at hcard
  have h_prod_loss : s * ∑ i : Fin n.1, ∑ w : Word T.X (1 : ℕ+).1,
      P1 w * ∑ kv, W_i i w kv * l_kv i kv w ≤ s * ((n.1 : ℝ) * (D : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum_loss hs
  have h1R : ((1 : ℕ+).1 : ℝ) = 1 := by rw [pnat_one_val, Nat.cast_one]
  have hcb_eq :
      (C_b T 1 s - s * ((1 : ℕ+).1 : ℝ) * (D : ℝ)) * (n.1 : ℝ) =
        (n.1 : ℝ) * C_b T 1 s - s * ((n.1 : ℝ) * (D : ℝ)) := by
    rw [h1R]
    ring
  rw [hcb_eq]
  linarith

/-- Continuity bound of `R_b(T, b, ·)` on positive budgets. -/
lemma R_b_continuous_pos (T : LossTable) (b : ℕ+) {D₁ D₂ : ℚ}
    (h1 : 0 < D₁) (hle : D₁ ≤ D₂) :
    R_b T b D₁ ≤ R_b T b D₂ + ((b.1 : ℝ) * log2 (T.X : ℝ) / (D₁ : ℝ)) * ((D₂ : ℝ) - (D₁ : ℝ)) := by
  have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := Rat.cast_pos.mpr h1
  have hD2_nn : 0 ≤ D₂ := le_trans h1.le hle
  refine csSup_le (R_b_set_nonempty T b D₁) ?_
  rintro v ⟨s, hs, rfl⟩
  let S_cut : ℝ := log2 (T.X : ℝ) / (D₁ : ℝ)
  by_cases hs_le : s ≤ S_cut
  · have hmem : C_b T b s - s * (b.1 : ℝ) * (D₂ : ℝ) ≤ R_b T b D₂ :=
      le_csSup (R_b_set_bddAbove T b hD2_nn) ⟨s, hs, rfl⟩
    have hdiff_nn : (0 : ℝ) ≤ (D₂ : ℝ) - (D₁ : ℝ) := sub_nonneg.mpr (Rat.cast_le.mpr hle)
    have hmul : s * (b.1 : ℝ) * ((D₂ : ℝ) - (D₁ : ℝ)) ≤
        ((b.1 : ℝ) * log2 (T.X : ℝ) / (D₁ : ℝ)) * ((D₂ : ℝ) - (D₁ : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ hdiff_nn
      dsimp [S_cut] at hs_le
      calc
        s * (b.1 : ℝ) ≤ (log2 (T.X : ℝ) / (D₁ : ℝ)) * (b.1 : ℝ) :=
          mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg _)
        _ = (b.1 : ℝ) * log2 (T.X : ℝ) / (D₁ : ℝ) := by ring
    linarith
  · have hs_gt : S_cut < s := lt_of_not_ge hs_le
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hneg : C_b T b s - s * (b.1 : ℝ) * (D₁ : ℝ) < 0 := by
      have hC := C_b_le T b hs
      have hmul : (b.1 : ℝ) * log2 (T.X : ℝ) < s * (b.1 : ℝ) * (D₁ : ℝ) := by
        dsimp [S_cut] at hs_gt
        have h1' := mul_lt_mul_of_pos_right hs_gt (mul_pos hb_pos hD1_pos)
        have hdiv : (log2 (T.X : ℝ) / (D₁ : ℝ)) * ((b.1 : ℝ) * (D₁ : ℝ)) =
            (b.1 : ℝ) * log2 (T.X : ℝ) := by
          field_simp [hD1_pos.ne']
        rw [hdiv] at h1'
        linarith
      linarith
    have hR2_nn : 0 ≤ R_b T b D₂ := R_b_nonneg T b D₂ hD2_nn
    have hslack_nn : 0 ≤ ((b.1 : ℝ) * log2 (T.X : ℝ) / (D₁ : ℝ)) * ((D₂ : ℝ) - (D₁ : ℝ)) := by
      have hlogX_nn : 0 ≤ log2 (T.X : ℝ) := log2_nonneg (by exact_mod_cast T.hX)
      exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogX_nn) hD1_pos.le)
        (sub_nonneg.mpr (Rat.cast_le.mpr hle))
    linarith

/-- Finite `δ`-net inside `upperVectorSet T b` containing all spike vectors. -/
lemma exists_finite_upperVector_net (T : LossTable) (b : ℕ+) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (Word T.X b.1 → ℝ),
      (∀ l ∈ F, IsUpperVector T b l) ∧
      (∀ u : Word T.X b.1, (fun v => if v = u then (0 : ℝ) else (b.1 : ℝ)) ∈ F) ∧
      (∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l → ∃ l' ∈ F, ∀ u, l' u ≤ l u + δ) := by
  classical
  let U := { l : Word T.X b.1 → ℝ | IsUpperVector T b l }
  have hcov : U ⊆ ⋃ l ∈ U, Metric.ball l δ := fun l hl =>
    Set.mem_iUnion₂.mpr ⟨l, hl, Metric.mem_ball_self hδ⟩
  obtain ⟨F₀, hF₀_sub, hF₀_fin, hF₀_cov⟩ :=
    (upperVectorSet_isCompact T b).elim_finite_subcover_image (fun l _ => Metric.isOpen_ball) hcov
  let spikes : Finset (Word T.X b.1 → ℝ) :=
    Finset.univ.image (fun u v => if v = u then (0 : ℝ) else (b.1 : ℝ))
  let F : Finset (Word T.X b.1 → ℝ) := hF₀_fin.toFinset ∪ spikes
  refine ⟨F, fun l hl => ?_, fun u => ?_, fun l hl => ?_⟩
  · rcases Finset.mem_union.mp hl with hl0 | hls
    · exact hF₀_sub (hF₀_fin.mem_toFinset.mp hl0)
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hls
      exact spike_upperVector T b u
  · exact Finset.mem_union_right hF₀_fin.toFinset (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  · have hmem := hF₀_cov hl
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨l', hl'F₀, hball⟩ := hmem
    refine ⟨l', Finset.mem_union_left spikes (hF₀_fin.mem_toFinset.mpr hl'F₀), fun u => ?_⟩
    have hdist : dist l l' < δ := Metric.mem_ball.mp hball
    have hpt : |l' u - l u| < δ := by
      rw [← Real.dist_eq, dist_comm]
      exact lt_of_le_of_lt (dist_le_pi_dist l l' u) hdist
    linarith [(abs_lt.mp hpt).2]

/-- Single-letter vs `b`-letter `V_b` supermultiplicativity: `(V_b T 1 s) ^ b ≤ V_b T b s`. -/
theorem V_b_supermultiplicative (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    (V_b T 1 s) ^ b.1 ≤ V_b T b s := by
  classical
  have h1_pos : 0 < V_b T 1 s := V_b_pos T 1 hs
  by_cases hs0 : s = 0
  · subst hs0
    simp
  have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have happrox : ∀ δ : ℝ, 0 < δ → (2 : ℝ) ^ (-s * (b.1 : ℝ) * δ) * (V_b T 1 s) ^ b.1 ≤
      V_b T b s := by
    intro δ hδ
    obtain ⟨F, hF_up, hF_spike, hF_net⟩ := exists_finite_upperVector_net T 1 hδ
    let F_sub := { l : Word T.X (1 : ℕ+).1 → ℝ // l ∈ F }
    have hF_ne : Nonempty F_sub :=
      ⟨⟨fun v => if v = (fun _ => ⟨0, T.hX⟩) then (0 : ℝ) else ((1 : ℕ+).1 : ℝ),
        hF_spike (fun _ => ⟨0, T.hX⟩)⟩⟩
    have : Nonempty (Word T.X (1 : ℕ+).1) := word_nonempty T 1
    let X_set := probDistSet (Word T.X (1 : ℕ+).1)
    let Y_set := probDistSet F_sub
    let Θ : (Word T.X (1 : ℕ+).1 → ℝ) → (F_sub → ℝ) → ℝ := fun P1 π =>
      ∑ w : Word T.X (1 : ℕ+).1, ∑ y : F_sub, P1 w * π y * (2 : ℝ) ^ (-s * y.1 w)
    have hΘ_cont_l : ∀ π, Continuous (fun P1 => Θ P1 π) := fun π =>
      continuous_finsetSum Finset.univ (fun w _ =>
        continuous_finsetSum Finset.univ (fun y _ =>
          ((continuous_apply w).mul continuous_const).mul continuous_const))
    have hΘ_cont_r : ∀ P1, Continuous (fun π => Θ P1 π) := fun P1 =>
      continuous_finsetSum Finset.univ (fun w _ =>
        continuous_finsetSum Finset.univ (fun y _ =>
          (continuous_const.mul (continuous_apply y)).mul continuous_const))
    have hΘ_qconv : ∀ π ∈ Y_set, QuasiconvexOn ℝ X_set (fun P1 => Θ P1 π) := by
      intro π _
      refine ConvexOn.quasiconvexOn ⟨probDistSet_convex, fun P1 _ P2 _ c₁ c₂ _ _ _ => le_of_eq ?_⟩
      dsimp [Θ]
      calc
        ∑ w : Word T.X (1 : ℕ+).1, ∑ y : F_sub, (c₁ * P1 w + c₂ * P2 w) * π y *
            (2 : ℝ) ^ (-s * y.1 w)
            = ∑ w : Word T.X (1 : ℕ+).1, ∑ y : F_sub,
                (c₁ * (P1 w * π y * (2 : ℝ) ^ (-s * y.1 w)) +
                 c₂ * (P2 w * π y * (2 : ℝ) ^ (-s * y.1 w))) :=
              Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun y _ => by ring))
        _ = c₁ * Θ P1 π + c₂ * Θ P2 π := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              rfl
    have hΘ_qconc : ∀ P1 ∈ X_set, QuasiconcaveOn ℝ Y_set (fun π => Θ P1 π) := by
      intro P1 _
      refine ConcaveOn.quasiconcaveOn ⟨probDistSet_convex, fun π₁ _ π₂ _ c₁ c₂ _ _ _ => le_of_eq ?_⟩
      dsimp [Θ]
      calc
        c₁ * Θ P1 π₁ + c₂ * Θ P1 π₂
            = ∑ w : Word T.X (1 : ℕ+).1, ∑ y : F_sub,
                (c₁ * (P1 w * π₁ y * (2 : ℝ) ^ (-s * y.1 w)) +
                 c₂ * (P1 w * π₂ y * (2 : ℝ) ^ (-s * y.1 w))) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun w _ => ?_)
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ w : Word T.X (1 : ℕ+).1, ∑ y : F_sub,
              P1 w * (c₁ * π₁ y + c₂ * π₂ y) * (2 : ℝ) ^ (-s * y.1 w) :=
            Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun y _ => by ring))
    obtain ⟨P₀, hP₀, π₀, hπ₀, hsaddle⟩ :=
      Sion.exists_isSaddlePointOn probDistSet_nonempty probDistSet_convex probDistSet_isCompact
        (fun π _ => (hΘ_cont_l π).continuousOn.lowerSemicontinuousOn) hΘ_qconv
        probDistSet_convex probDistSet_nonempty probDistSet_isCompact
        (fun P1 _ => (hΘ_cont_r P1).continuousOn.upperSemicontinuousOn) hΘ_qconc
    -- Compare `(2 ^ (-s * δ)) * V_b T 1 s` with `Θ P₀ π₀`
    have hV1_net : (2 : ℝ) ^ (-s * δ) * V_b T 1 s ≤ Θ P₀ π₀ := by
      have hsup_le : sSup { v : ℝ | ∃ l : Word T.X (1 : ℕ+).1 → ℝ,
          IsUpperVector T 1 l ∧ v = ∑ w : Word T.X (1 : ℕ+).1, P₀ w * (2 : ℝ) ^ (-s * l w) } ≤
          (2 : ℝ) ^ (s * δ) * Θ P₀ π₀ := by
        refine csSup_le (inner_Vb_nonempty' T 1 s P₀) ?_
        rintro v ⟨l, hl, rfl⟩
        obtain ⟨y', hy'F, hy'_le⟩ := hF_net l hl
        let π_y : F_sub → ℝ := fun y => if y = ⟨y', hy'F⟩ then 1 else 0
        have hπy_mem : π_y ∈ Y_set := isProbDist_dirac (⟨y', hy'F⟩ : F_sub)
        have hs_le := hsaddle P₀ hP₀ π_y hπy_mem
        have hΘ_y : Θ P₀ π_y = ∑ w : Word T.X (1 : ℕ+).1, P₀ w * (2 : ℝ) ^ (-s * y' w) := by
          dsimp [Θ, π_y]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.sum_eq_single ⟨y', hy'F⟩]
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hΘ_y] at hs_le
        have hpt : ∀ w, (2 : ℝ) ^ (-s * l w) ≤ (2 : ℝ) ^ (s * δ) * (2 : ℝ) ^ (-s * y' w) := by
          intro w
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          linarith [mul_le_mul_of_nonneg_left (hy'_le w) hs]
        calc
          ∑ w : Word T.X (1 : ℕ+).1, P₀ w * (2 : ℝ) ^ (-s * l w)
              ≤ ∑ w : Word T.X (1 : ℕ+).1, P₀ w * ((2 : ℝ) ^ (s * δ) * (2 : ℝ) ^ (-s * y' w)) :=
                Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hP₀.1 w))
          _ = (2 : ℝ) ^ (s * δ) * ∑ w : Word T.X (1 : ℕ+).1, P₀ w * (2 : ℝ) ^ (-s * y' w) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun w _ => by ring)
          _ ≤ (2 : ℝ) ^ (s * δ) * Θ P₀ π₀ :=
                mul_le_mul_of_nonneg_left hs_le (Real.rpow_nonneg (by norm_num) _)
      have hV1_bdd : BddBelow { v : ℝ | ∃ P : Word T.X (1 : ℕ+).1 → ℝ, IsProbDist P ∧
          v = sSup { w | ∃ l, IsUpperVector T 1 l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } } :=
        ⟨0, by
          rintro v ⟨P, hP, rfl⟩
          exact le_csSup_of_le (inner_Vb_bddAbove' T 1 hs hP)
            ⟨fun _ => ((1 : ℕ+).1 : ℝ), const_upperVector T 1, rfl⟩
            (Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)))⟩
      have hV1_le : V_b T 1 s ≤ (2 : ℝ) ^ (s * δ) * Θ P₀ π₀ :=
        le_trans (csInf_le hV1_bdd ⟨P₀, hP₀, rfl⟩) hsup_le
      have hpow_mul : (2 : ℝ) ^ (-s * δ) * ((2 : ℝ) ^ (s * δ) * Θ P₀ π₀) = Θ P₀ π₀ := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_mul, neg_add_cancel,
          Real.rpow_zero, one_mul]
      calc
        (2 : ℝ) ^ (-s * δ) * V_b T 1 s
            ≤ (2 : ℝ) ^ (-s * δ) * ((2 : ℝ) ^ (s * δ) * Θ P₀ π₀) :=
              mul_le_mul_of_nonneg_left hV1_le (Real.rpow_nonneg (by norm_num) _)
        _ = Θ P₀ π₀ := hpow_mul
    have hmin_w : ∀ w : Word T.X (1 : ℕ+).1,
        (2 : ℝ) ^ (-s * δ) * V_b T 1 s ≤ ∑ y : F_sub, π₀ y * (2 : ℝ) ^ (-s * y.1 w) := by
      intro w
      let Pw : Word T.X (1 : ℕ+).1 → ℝ := fun w' => if w' = w then 1 else 0
      have hPw : Pw ∈ X_set := isProbDist_dirac w
      have hs_le := hsaddle Pw hPw π₀ hπ₀
      have hΘ_w : Θ Pw π₀ = ∑ y : F_sub, π₀ y * (2 : ℝ) ^ (-s * y.1 w) := by
        dsimp [Θ, Pw]
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [hw']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      linarith
    -- Now prove for EVERY `P ∈ Δ(Word T.X b.1)` that `sup_{l ∈ U_b} ... ≥ (2 ^ (-s * b * δ)) * (V_b
    -- T 1 s) ^ b`
    refine le_csInf (⟨_, _, isProbDist_dirac ((word_nonempty T b).some), rfl⟩ :
        { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
          v = sSup { w | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } }.Nonempty) ?_
    rintro v ⟨P, hP, rfl⟩
    let l_sum : (Fin b.1 → F_sub) → Word T.X b.1 → ℝ := fun yvec u =>
      ∑ i : Fin b.1, (yvec i).1 (fun _ => u i)
    have hl_sum_upper : ∀ yvec : Fin b.1 → F_sub, IsUpperVector T b (l_sum yvec) := by
      intro yvec
      refine ⟨fun u => Finset.sum_nonneg (fun i _ => (hF_up (yvec i).1 (yvec i).2).1 _),
        fun u => ?_, fun μ hμ => ?_⟩
      · calc
          ∑ i : Fin b.1, (yvec i).1 (fun _ => u i)
              ≤ ∑ _i : Fin b.1, ((1 : ℕ+).1 : ℝ) :=
                Finset.sum_le_sum (fun i _ => (hF_up (yvec i).1 (yvec i).2).2.1 _)
          _ = (b.1 : ℝ) := by simp [pnat_one_val]
      · have hterm_i : ∀ i : Fin b.1,
            g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) ≤
              ∑ u : Word T.X b.1, μ u * (yvec i).1 (fun _ => u i) := by
          intro i
          let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
            { toFun := fun w => w ⟨0, (1 : ℕ+).2⟩
              invFun := fun x _ => x
              left_inv := fun w => funext (fun t => by rw [fin_pnat_one_eq_zero t])
              right_inv := fun _ => rfl }
          let μ1 : Word T.X (1 : ℕ+).1 → ℝ := fun w =>
            ∑ u : Word T.X b.1, if u i = w ⟨0, (1 : ℕ+).2⟩ then μ u else 0
          have hμ1_prob : IsProbDist μ1 := by
            refine ⟨fun w =>
                Finset.sum_nonneg (fun u _ => by split_ifs <;> [exact hμ.1 u; exact le_rfl]), ?_⟩
            rw [Fintype.sum_equiv e1 μ1 (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
              (fun _ => rfl)]
            exact (marginal_isProbDist hμ i).2
          have hup := (hF_up (yvec i).1 (yvec i).2).2.2 μ1 hμ1_prob
          have hm1 :
              (∑ j : Fin (1 : ℕ+).1,
                  g T (fun x => ∑ w : Word T.X (1 : ℕ+).1, if w j = x then μ1 w else 0)) =
                g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) := by
            rw [Finset.sum_eq_single ⟨0, (1 : ℕ+).2⟩]
            · congr 1
              funext x
              dsimp [μ1]
              have he1_0 : ∀ w : Word T.X (1 : ℕ+).1, e1 w = w 0 :=
                fun w => congrArg w (fin_pnat_one_eq_zero 0).symm
              rw [Fintype.sum_equiv e1
                (fun w : Word T.X (1 : ℕ+).1 =>
                  if w 0 = x then ∑ u : Word T.X b.1, if u i = w 0 then μ u else 0 else 0)
                (fun y : Fin T.X =>
                  if y = x then ∑ u : Word T.X b.1, if u i = y then μ u else 0 else 0)
                (fun w => by rw [he1_0 w])]
              simp
            · intro j _ hj; exact (hj (fin_pnat_one_eq_zero j)).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hrhs1 :
              ∑ w : Word T.X (1 : ℕ+).1, μ1 w * (yvec i).1 w =
                ∑ u : Word T.X b.1, μ u * (yvec i).1 (fun _ => u i) := by
            calc
              ∑ w : Word T.X (1 : ℕ+).1, μ1 w * (yvec i).1 w
                  = ∑ w : Word T.X (1 : ℕ+).1, ∑ u : Word T.X b.1,
                      (if u i = w ⟨0, (1 : ℕ+).2⟩ then μ u * (yvec i).1 w else 0) := by
                    refine Finset.sum_congr rfl (fun w _ => ?_)
                    dsimp [μ1]
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
              _ = ∑ u : Word T.X b.1, ∑ w : Word T.X (1 : ℕ+).1,
                    (if u i = w ⟨0, (1 : ℕ+).2⟩ then μ u * (yvec i).1 w else 0) := Finset.sum_comm
              _ = ∑ u : Word T.X b.1, μ u * (yvec i).1 (fun _ => u i) := by
                    refine Finset.sum_congr rfl (fun u _ => ?_)
                    rw [Finset.sum_eq_single (fun _ => u i)]
                    · exact ite_eq_left_iff.mpr (fun h => (h rfl).elim)
                    · intro w _ hw
                      exact ite_eq_right_iff.mpr (fun h =>
                        (hw (funext (fun t => by rw [fin_pnat_one_eq_zero t]; exact h.symm))).elim)
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
          linarith
        calc
          ∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
              ≤ ∑ i : Fin b.1, ∑ u : Word T.X b.1, μ u * (yvec i).1 (fun _ => u i) :=
                Finset.sum_le_sum (fun i _ => hterm_i i)
          _ = ∑ u : Word T.X b.1, μ u * l_sum yvec u := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun u _ => (Finset.mul_sum _ _ _).symm)
    let π_b : (Fin b.1 → F_sub) → ℝ := fun yvec => ∏ i : Fin b.1, π₀ (yvec i)
    have hπb_prob : IsProbDist π_b := by
      refine ⟨fun yvec => Finset.prod_nonneg (fun i _ => hπ₀.1 (yvec i)), ?_⟩
      dsimp [π_b]
      rw [← Fintype.prod_sum (fun (_ : Fin b.1) (y : F_sub) => π₀ y)]
      exact Finset.prod_eq_one (fun _ _ => hπ₀.2)
    have havg_le :
        (2 : ℝ) ^ (-s * (b.1 : ℝ) * δ) * (V_b T 1 s) ^ b.1 ≤
          ∑ yvec : Fin b.1 → F_sub, π_b yvec *
            ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sum yvec u) := by
      have heq_swap :
          ∑ yvec : Fin b.1 → F_sub, π_b yvec *
              ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sum yvec u) =
            ∑ u : Word T.X b.1, P u *
              ∏ i : Fin b.1, ∑ y : F_sub, π₀ y * (2 : ℝ) ^ (-s * y.1 (fun _ => u i)) := by
        calc
          ∑ yvec : Fin b.1 → F_sub, π_b yvec *
              ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sum yvec u)
              = ∑ u : Word T.X b.1, P u * ∑ yvec : Fin b.1 → F_sub,
                  π_b yvec * (2 : ℝ) ^ (-s * l_sum yvec u) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun u _ =>
                    Finset.sum_congr rfl (fun yvec _ => by ring))
          _ = ∑ u : Word T.X b.1, P u *
                ∏ i : Fin b.1, ∑ y : F_sub, π₀ y * (2 : ℝ) ^ (-s * y.1 (fun _ => u i)) := by
                refine Finset.sum_congr rfl (fun u _ => ?_)
                congr 1
                have heq_prod : ∀ yvec : Fin b.1 → F_sub,
                    π_b yvec * (2 : ℝ) ^ (-s * l_sum yvec u) =
                      ∏ i : Fin b.1,
                          (π₀ (yvec i) * (2 : ℝ) ^ (-s * (yvec i).1 (fun _ => u i))) := by
                  intro yvec
                  dsimp [π_b, l_sum]
                  rw [Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
                  exact Finset.prod_mul_distrib.symm
                simp_rw [heq_prod]
                exact (Fintype.prod_sum (fun i (y : F_sub) =>
                    π₀ y * (2 : ℝ) ^ (-s * y.1 (fun _ => u i)))).symm
      rw [heq_swap]
      have hpow_eq : (2 : ℝ) ^ (-s * (b.1 : ℝ) * δ) * (V_b T 1 s) ^ b.1 =
          ((2 : ℝ) ^ (-s * δ) * V_b T 1 s) ^ b.1 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-s * δ)) b.1,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring_nf
      rw [hpow_eq]
      calc
        ((2 : ℝ) ^ (-s * δ) * V_b T 1 s) ^ b.1
            = ∑ u : Word T.X b.1, P u * ((2 : ℝ) ^ (-s * δ) * V_b T 1 s) ^ b.1 := by
              rw [← Finset.sum_mul, hP.2, one_mul]
        _ ≤ ∑ u : Word T.X b.1, P u *
              ∏ i : Fin b.1, ∑ y : F_sub, π₀ y * (2 : ℝ) ^ (-s * y.1 (fun _ => u i)) := by
              refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hP.1 u))
              have hle_prod := Finset.prod_le_prod₀
                (fun _ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) h1_pos.le)
                (fun i (_ : i ∈ Finset.univ) => hmin_w (fun _ => u i))
              simpa using hle_prod
    have hsup_ge :
        ∑ yvec : Fin b.1 → F_sub, π_b yvec *
            ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sum yvec u) ≤
          sSup { w | ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
      calc
        ∑ yvec : Fin b.1 → F_sub, π_b yvec *
            ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l_sum yvec u)
            ≤ ∑ yvec : Fin b.1 → F_sub, π_b yvec *
                sSup { w | ∃ l : Word T.X b.1 → ℝ,
                  IsUpperVector T b l ∧ w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } :=
              Finset.sum_le_sum (fun yvec _ => mul_le_mul_of_nonneg_left
                (le_csSup (inner_Vb_bddAbove' T b hs hP) ⟨l_sum yvec, hl_sum_upper yvec, rfl⟩)
                (hπb_prob.1 yvec))
        _ = _ := by rw [← Finset.sum_mul, hπb_prob.2, one_mul]
    exact le_trans havg_le hsup_ge
  have htend : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-s * (b.1 : ℝ) * (1 / ((n : ℝ) + 1))) *
      (V_b T 1 s) ^ b.1) Filter.atTop (nhds ((V_b T 1 s) ^ b.1)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => -s * (b.1 : ℝ) * (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have hdiv0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := -s * (b.1 : ℝ))).mul hdiv0
    have hpow0 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-s * (b.1 : ℝ) * (1 / ((n : ℝ) + 1))))
        Filter.atTop (nhds ((2 : ℝ) ^ (0 : ℝ))) :=
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.tendsto.comp h0
    simpa using hpow0.mul tendsto_const_nhds
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun n _ =>
    happrox (1 / ((n : ℝ) + 1)) (by positivity)⟩)

lemma R_b_le_mul_R_1 (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    R_b T b D ≤ (b.1 : ℝ) * R_b T 1 D := by
  refine csSup_le (R_b_set_nonempty T b D) ?_
  rintro v ⟨s, hs, rfl⟩
  have hVb := V_b_supermultiplicative T b hs
  have h1_pos : 0 < V_b T 1 s := V_b_pos T 1 hs
  have hCb : C_b T b s ≤ (b.1 : ℝ) * C_b T 1 s := by
    have hlog := log2_le_log2 (pow_pos h1_pos b.1) hVb
    have hsp : log2 ((V_b T 1 s) ^ b.1) = (b.1 : ℝ) * log2 (V_b T 1 s) := by
      unfold log2; rw [Real.log_pow, mul_div_assoc]
    rw [hsp] at hlog
    unfold C_b
    linarith
  have hR1 : C_b T 1 s - s * ((1 : ℕ+).1 : ℝ) * (D : ℝ) ≤ R_b T 1 D :=
    le_csSup (R_b_set_bddAbove T 1 hD) ⟨s, hs, rfl⟩
  simp only [pnat_one_val, Nat.cast_one, mul_one] at hR1
  nlinarith

/-- Existence of a finite-alphabet channel `W*` over a `(b * δ)`-net of `U_b` with
    expected cost `≤ b * D` and mutual information `≤ R_b(T, b, D - 2 * δ)`. -/
theorem exists_finite_channel_le_R_b (T : LossTable) (b : ℕ+) {D δ : ℚ}
    (_hD : 0 < D) (hδ : 0 < δ) (hδ3 : 3 * δ < D)
    (F : Finset (Word T.X b.1 → ℝ))
    (hF_up : ∀ l ∈ F, IsUpperVector T b l)
    (hF_spike : ∀ u : Word T.X b.1, (fun v => if v = u then (0 : ℝ) else (b.1 : ℝ)) ∈ F)
    (hF_net : ∀ l : Word T.X b.1 → ℝ, IsUpperVector T b l →
      ∃ l' ∈ F, ∀ u, l' u ≤ l u + (b.1 : ℝ) * (δ : ℝ))
    {P : Word T.X b.1 → ℝ} (hP : IsProbDist P) :
    let F_sub := { l : Word T.X b.1 → ℝ // l ∈ F }
    ∃ W : Word T.X b.1 → F_sub → ℝ,
      (∀ u, IsProbDist (W u)) ∧
      (∑ u : Word T.X b.1, P u * ∑ y : F_sub, W u y * y.1 u ≤ (b.1 : ℝ) * (D : ℝ)) ∧
      mutualInfo P W ≤ R_b T b (D - 2 * δ) := by
  classical
  intro F_sub
  let D' : ℚ := D - δ
  have hD'_pos : 0 < D' := by dsimp [D']; linarith
  have hD2_nn : 0 ≤ D - 2 * δ := by linarith
  let W_set : Set (Word T.X b.1 → F_sub → ℝ) := { W | ∀ u, IsProbDist (W u) }
  let u_any : Word T.X b.1 := (word_nonempty T b).some
  let y_any : F_sub := ⟨fun v => if v = u_any then 0 else (b.1 : ℝ), hF_spike u_any⟩
  have : Nonempty (Word T.X b.1) := word_nonempty T b
  have : Nonempty F_sub := ⟨y_any⟩
  have : Nonempty F_sub := ⟨y_any⟩
  have hW_ne : W_set.Nonempty :=
      ⟨fun _ y => if y = y_any then 1 else 0, fun _ => isProbDist_dirac y_any⟩
  have hW_conv : Convex ℝ W_set := by
    intro W₁ hW₁ W₂ hW₂ c₁ c₂ hc₁ hc₂ hsum u
    exact probDistSet_convex (hW₁ u) (hW₂ u) hc₁ hc₂ hsum
  have hW_compact : IsCompact W_set := by
    have hclosed : IsClosed W_set := by
      have heq : W_set = ⋂ u : Word T.X b.1,
          { W : Word T.X b.1 → F_sub → ℝ | IsProbDist (W u) } := by
        ext W; simp [W_set]
      rw [heq]
      exact isClosed_iInter (fun u =>
        IsClosed.preimage (f := fun W : Word T.X b.1 → F_sub → ℝ => W u)
          (continuous_apply u) probDistSet_isClosed)
    have hsub : W_set ⊆ Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) := by
      intro W hW u _ y _
      exact ⟨(hW u).1 y, isProbDist_le_one (hW u) y⟩
    exact IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))) hclosed hsub
  have hlogX_nn : 0 ≤ log2 (T.X : ℝ) := log2_nonneg (by exact_mod_cast T.hX)
  let S_max : ℝ := ((b.1 : ℝ) * log2 (T.X : ℝ) + 1) / ((b.1 : ℝ) * (δ : ℝ))
  have hS_pos : 0 < S_max := by
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
    exact div_pos (by linarith [mul_nonneg hb_pos.le hlogX_nn]) (mul_pos hb_pos hδ_pos)
  let S_set : Set ℝ := Set.Icc 0 S_max
  have hS_ne : S_set.Nonempty := ⟨0, le_rfl, hS_pos.le⟩
  have hS_conv : Convex ℝ S_set := convex_Icc 0 S_max
  have hS_compact : IsCompact S_set := isCompact_Icc
  let cost : (Word T.X b.1 → F_sub → ℝ) → ℝ := fun W =>
    ∑ u : Word T.X b.1, P u * ∑ y : F_sub, W u y * y.1 u
  let L : (Word T.X b.1 → F_sub → ℝ) → ℝ → ℝ := fun W s =>
    mutualInfo P W + s * (cost W - (b.1 : ℝ) * (D' : ℝ))
  have hL_lsc : ∀ s ∈ S_set, LowerSemicontinuousOn (fun W => L W s) W_set := by
    intro s _
    refine ContinuousOn.lowerSemicontinuousOn ?_
    refine ContinuousOn.add (mutualInfo_continuousOn hP) ?_
    refine Continuous.continuousOn (continuous_const.mul (Continuous.sub ?_ continuous_const))
    exact continuous_finsetSum Finset.univ (fun u _ => continuous_const.mul
      (continuous_finsetSum Finset.univ (fun y _ =>
        ((continuous_apply (A := fun _ : F_sub => ℝ) y).comp
          (continuous_apply u)).mul continuous_const)))
  have hL_qconv : ∀ s ∈ S_set, QuasiconvexOn ℝ W_set (fun W => L W s) := by
    intro s hs
    have hs_nn : 0 ≤ s := hs.1
    refine ConvexOn.quasiconvexOn ⟨hW_conv, fun W₁ hW₁ W₂ hW₂ c₁ c₂ hc₁ hc₂ hsum => ?_⟩
    have hI : mutualInfo P (c₁ • W₁ + c₂ • W₂) ≤ c₁ * mutualInfo P W₁ + c₂ * mutualInfo P W₂ :=
      (mutualInfo_convexOn hP).2 hW₁ hW₂ hc₁ hc₂ hsum
    have hcost_lin : cost (c₁ • W₁ + c₂ • W₂) = c₁ * cost W₁ + c₂ * cost W₂ := by
      dsimp [cost]
      calc
        ∑ u : Word T.X b.1, P u * ∑ y : F_sub, (c₁ * W₁ u y + c₂ * W₂ u y) * y.1 u
            = ∑ u : Word T.X b.1,
                (c₁ * (P u * ∑ y : F_sub, W₁ u y * y.1 u) +
                 c₂ * (P u * ∑ y : F_sub, W₂ u y * y.1 u)) := by
              refine Finset.sum_congr rfl (fun u _ => ?_)
              have hinner : ∑ y : F_sub, (c₁ * W₁ u y + c₂ * W₂ u y) * y.1 u =
                  c₁ * (∑ y : F_sub, W₁ u y * y.1 u) + c₂ * (∑ y : F_sub, W₂ u y * y.1 u) := by
                have heq : ∀ y : F_sub, (c₁ * W₁ u y + c₂ * W₂ u y) * y.1 u =
                    c₁ * (W₁ u y * y.1 u) + c₂ * (W₂ u y * y.1 u) := fun y => by ring
                simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [hinner]
              ring
        _ = c₁ * cost W₁ + c₂ * cost W₂ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change mutualInfo P (c₁ • W₁ + c₂ • W₂) +
        s * (cost (c₁ • W₁ + c₂ • W₂) - (b.1 : ℝ) * (D' : ℝ)) ≤
      c₁ * (mutualInfo P W₁ + s * (cost W₁ - (b.1 : ℝ) * (D' : ℝ))) +
        c₂ * (mutualInfo P W₂ + s * (cost W₂ - (b.1 : ℝ) * (D' : ℝ)))
    rw [hcost_lin]
    have hD_eq : (b.1 : ℝ) * (D' : ℝ) = c₁ * ((b.1 : ℝ) * (D' : ℝ)) + c₂ *
        ((b.1 : ℝ) * (D' : ℝ)) := by
      rw [← add_mul, hsum, one_mul]
    have hlin :
        s * (c₁ * cost W₁ + c₂ * cost W₂ - (b.1 : ℝ) * (D' : ℝ)) =
          c₁ * (s * (cost W₁ - (b.1 : ℝ) * (D' : ℝ))) +
            c₂ * (s * (cost W₂ - (b.1 : ℝ) * (D' : ℝ))) := by
      conv_lhs => rw [hD_eq]
      ring
    rw [hlin]
    linarith [hI]
  have hL_usc : ∀ W ∈ W_set, UpperSemicontinuousOn (fun s => L W s) S_set := fun W _ =>
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.upperSemicontinuousOn
  have hL_qconc : ∀ W ∈ W_set, QuasiconcaveOn ℝ S_set (fun s => L W s) := by
    intro W _
    refine ConcaveOn.quasiconcaveOn ⟨hS_conv, fun s₁ _ s₂ _ c₁ c₂ _ _ hsum => le_of_eq ?_⟩
    change c₁ * L W s₁ + c₂ * L W s₂ = L W (c₁ * s₁ + c₂ * s₂)
    dsimp [L]
    have hm_eq : mutualInfo P W = c₁ * mutualInfo P W + c₂ * mutualInfo P W := by
      rw [← add_mul, hsum, one_mul]
    conv_rhs => rw [hm_eq]
    ring
  obtain ⟨WStar, hWStar, sStar, hsStar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hW_ne hW_conv hW_compact hL_lsc hL_qconv
      hS_conv hS_ne hS_compact hL_usc hL_qconc
  -- Step 1: Bound `cost WStar ≤ b * D` using zero-cost channel `W₀` and `s = S_max`
  let W₀ : Word T.X b.1 → F_sub → ℝ := fun u y =>
    if y.1 = (fun v => if v = u then (0 : ℝ) else (b.1 : ℝ)) then 1 else 0
  have hW₀ : W₀ ∈ W_set := fun u => by
    have heq : W₀ u = fun y : F_sub =>
        if y = ⟨fun v => if v = u then (0 : ℝ) else (b.1 : ℝ), hF_spike u⟩ then 1 else 0 := by
      funext y
      dsimp [W₀]
      by_cases hy : y.1 = (fun v => if v = u then (0 : ℝ) else (b.1 : ℝ))
      · have hsub : y = ⟨fun v => if v = u then (0 : ℝ) else (b.1 : ℝ), hF_spike u⟩ :=
          Subtype.ext hy
        simp [hsub]
      · have hsub : y ≠ ⟨fun v => if v = u then (0 : ℝ) else (b.1 : ℝ), hF_spike u⟩ :=
          fun h => hy (congrArg Subtype.val h)
        simp [hy, hsub]
    rw [heq]
    exact isProbDist_dirac _
  have hcost_W₀ : cost W₀ = 0 := by
    dsimp [cost, W₀]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    have hsum0 : ∑ y : F_sub,
        (if y.1 = (fun v => if v = u then (0 : ℝ) else (b.1 : ℝ)) then (1 : ℝ) else 0) * y.1 u =
            0 := by
      rw [Finset.sum_eq_single ⟨fun v => if v = u then (0 : ℝ) else (b.1 : ℝ), hF_spike u⟩]
      · simp
      · intro y _ hy
        have hne : y.1 ≠ (fun v => if v = u then (0 : ℝ) else (b.1 : ℝ)) :=
          fun h => hy (Subtype.ext h)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hsum0, mul_zero]
  have hinfo_W₀ : mutualInfo P W₀ ≤ (b.1 : ℝ) * log2 (T.X : ℝ) := by
    refine le_trans (mutualInfo_le_shannonEntropy hP hW₀) ?_
    let π₀ : F_sub → ℝ := fun y => ∑ u : Word T.X b.1, P u * W₀ u y
    have hπ₀_prob : IsProbDist π₀ := by
      refine ⟨fun y => Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) ((hW₀ u).1 y)), ?_⟩
      dsimp [π₀]
      rw [Finset.sum_comm]
      calc
        ∑ u : Word T.X b.1, ∑ y : F_sub, P u * W₀ u y
            = ∑ u : Word T.X b.1, P u * 1 :=
              Finset.sum_congr rfl (fun u _ => by rw [← Finset.mul_sum, (hW₀ u).2])
        _ = 1 := by simpa using hP.2
    -- Note `π₀` is supported on the injective image of `spike` (`≤ |X|^b` elements)!
    -- Actually prove `shannonEntropy π₀ = shannonEntropy P ≤ log2 |Word| = b * log2 |X|`!
    let f_spike : Word T.X b.1 → F_sub := fun u =>
      ⟨fun v => if v = u then (0 : ℝ) else (b.1 : ℝ), hF_spike u⟩
    have hf_inj : Function.Injective f_spike := by
      intro u₁ u₂ heq
      have hval := congrArg (fun (y : F_sub) => y.1 u₁) heq
      dsimp [f_spike] at hval
      by_contra hne
      simp only [↓reduceIte, hne] at hval
      have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
      linarith
    have hπ₀_spike : ∀ u : Word T.X b.1, π₀ (f_spike u) = P u := by
      intro u
      dsimp [π₀]
      rw [Finset.sum_eq_single u]
      · simp [W₀, f_spike]
      · intro u' _ hu'
        have hne : (f_spike u).1 ≠ (fun v => if v = u' then (0 : ℝ) else (b.1 : ℝ)) := by
          intro h
          exact hu' (hf_inj (Subtype.ext h.symm))
        simp [W₀, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hπ₀_out : ∀ y : F_sub, y ∉ Finset.univ.image f_spike → π₀ y = 0 := by
      intro y hy
      dsimp [π₀]
      refine Finset.sum_eq_zero (fun u _ => ?_)
      have hne : y.1 ≠ (fun v => if v = u then (0 : ℝ) else (b.1 : ℝ)) := by
        intro h
        exact hy (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, Subtype.ext h.symm⟩)
      simp [W₀, hne]
    have hH_eq : shannonEntropy π₀ = shannonEntropy P := by
      rw [shannonEntropy_eq_neg_sum, shannonEntropy_eq_neg_sum]
      congr 1
      have hsub : ∑ y : F_sub, π₀ y * log2 (π₀ y) =
          ∑ y ∈ Finset.univ.image f_spike, π₀ y * log2 (π₀ y) := by
        refine (Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)).symm
        rw [hπ₀_out y hy, zero_mul]
      rw [hsub, Finset.sum_image (fun u₁ _ u₂ _ h => hf_inj h)]
      exact Finset.sum_congr rfl (fun u _ => by rw [hπ₀_spike u])
    rw [hH_eq]
    have hcard := shannonEntropy_le_log2_card hP
    have hcard_eq : log2 (Fintype.card (Word T.X b.1) : ℝ) = (b.1 : ℝ) * log2 (T.X : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      unfold log2
      rw [Real.log_pow, mul_div_assoc]
    rwa [hcard_eq] at hcard
  have hLW₀_bound : ∀ s ∈ S_set, L W₀ s ≤ (b.1 : ℝ) * log2 (T.X : ℝ) := by
    intro s hs
    dsimp [L]
    rw [hcost_W₀, zero_sub, mul_neg]
    have hsub_nn : 0 ≤ s * ((b.1 : ℝ) * (D' : ℝ)) :=
      mul_nonneg hs.1 (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr hD'_pos.le))
    linarith
  have hSmax_mem : S_max ∈ S_set := ⟨hS_pos.le, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ S_set := ⟨le_rfl, hS_pos.le⟩
  have hcost_WStar : cost WStar ≤ (b.1 : ℝ) * (D : ℝ) := by
    have hs1 := le_trans (hsaddle W₀ hW₀ S_max hSmax_mem) (hLW₀_bound sStar hsStar)
    dsimp [L] at hs1
    have hI_nn : 0 ≤ mutualInfo P WStar := mutualInfo_nonneg hP (hWStar)
    have hmul_le : S_max * (cost WStar - (b.1 : ℝ) * (D' : ℝ)) ≤ (b.1 : ℝ) * log2 (T.X : ℝ) := by
      linarith
    have hdiv_lt : ((b.1 : ℝ) * log2 (T.X : ℝ)) / S_max < (b.1 : ℝ) * (δ : ℝ) := by
      have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
      have hδ_pos : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
      rw [div_lt_iff₀ hS_pos]
      have heq : ((b.1 : ℝ) * (δ : ℝ)) * S_max = (b.1 : ℝ) * log2 (T.X : ℝ) + 1 := by
        dsimp [S_max]
        have hbd_ne : ((b.1 : ℝ) * (δ : ℝ)) ≠ 0 := (mul_pos hb_pos hδ_pos).ne'
        field_simp [hbd_ne]
      linarith
    have hdiff_le : cost WStar - (b.1 : ℝ) * (D' : ℝ) ≤ ((b.1 : ℝ) * log2 (T.X : ℝ)) / S_max :=
      (le_div_iff₀' hS_pos).mpr hmul_le
    have hD_split : (b.1 : ℝ) * (D' : ℝ) + (b.1 : ℝ) * (δ : ℝ) = (b.1 : ℝ) * (D : ℝ) := by
      dsimp [D']
      push_cast
      ring
    linarith
  -- Step 2: Bound `mutualInfo P WStar ≤ L WStar sStar ≤ inf_W (mutualInfo P W + sStar * cost W) -
  -- sStar * b * D'`
  have hL_ge_info : mutualInfo P WStar ≤ L WStar sStar := by
    have hs0 := hsaddle WStar hWStar 0 h0_mem
    dsimp [L] at hs0 ⊢
    linarith
  -- Step 3: Bilinear Sion minimax on `Δ(Word) × Δ(F_sub)` at slope `sStar`
  let Θ : (Word T.X b.1 → ℝ) → (F_sub → ℝ) → ℝ := fun P' π =>
    ∑ u : Word T.X b.1, ∑ y : F_sub, P' u * π y * (2 : ℝ) ^ (-sStar * y.1 u)
  have hΘ_cont_l : ∀ π, Continuous (fun P' => Θ P' π) := fun π =>
    continuous_finsetSum Finset.univ (fun u _ =>
      continuous_finsetSum Finset.univ (fun y _ =>
        ((continuous_apply u).mul continuous_const).mul continuous_const))
  have hΘ_cont_r : ∀ P', Continuous (fun π => Θ P' π) := fun P' =>
    continuous_finsetSum Finset.univ (fun u _ =>
      continuous_finsetSum Finset.univ (fun y _ =>
        (continuous_const.mul (continuous_apply y)).mul continuous_const))
  have hΘ_qconv : ∀ π ∈ probDistSet F_sub,
      QuasiconvexOn ℝ (probDistSet (Word T.X b.1)) (fun P' => Θ P' π) := by
    intro π _
    refine ConvexOn.quasiconvexOn ⟨probDistSet_convex, fun P₁ _ P₂ _ c₁ c₂ _ _ _ => le_of_eq ?_⟩
    dsimp [Θ]
    calc
      ∑ u : Word T.X b.1, ∑ y : F_sub, (c₁ * P₁ u + c₂ * P₂ u) * π y * (2 : ℝ) ^ (-sStar * y.1 u)
          = ∑ u : Word T.X b.1, ∑ y : F_sub,
              (c₁ * (P₁ u * π y * (2 : ℝ) ^ (-sStar * y.1 u)) +
               c₂ * (P₂ u * π y * (2 : ℝ) ^ (-sStar * y.1 u))) :=
            Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun y _ => by ring))
      _ = c₁ * Θ P₁ π + c₂ * Θ P₂ π := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            rfl
  have hΘ_qconc : ∀ P' ∈ probDistSet (Word T.X b.1),
      QuasiconcaveOn ℝ (probDistSet F_sub) (fun π => Θ P' π) := by
    intro P' _
    refine ConcaveOn.quasiconcaveOn ⟨probDistSet_convex, fun π₁ _ π₂ _ c₁ c₂ _ _ _ => le_of_eq ?_⟩
    dsimp [Θ]
    calc
      c₁ * Θ P' π₁ + c₂ * Θ P' π₂
          = ∑ u : Word T.X b.1, ∑ y : F_sub,
              (c₁ * (P' u * π₁ y * (2 : ℝ) ^ (-sStar * y.1 u)) +
               c₂ * (P' u * π₂ y * (2 : ℝ) ^ (-sStar * y.1 u))) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ u : Word T.X b.1, ∑ y : F_sub,
            P' u * (c₁ * π₁ y + c₂ * π₂ y) * (2 : ℝ) ^ (-sStar * y.1 u) :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun y _ => by ring))
  obtain ⟨P₀, hP₀, π₀, hπ₀, hsaddleΘ⟩ :=
    Sion.exists_isSaddlePointOn probDistSet_nonempty probDistSet_convex probDistSet_isCompact
      (fun π _ => (hΘ_cont_l π).continuousOn.lowerSemicontinuousOn) hΘ_qconv
      probDistSet_convex probDistSet_nonempty probDistSet_isCompact
      (fun P' _ => (hΘ_cont_r P').continuousOn.upperSemicontinuousOn) hΘ_qconc
  -- Gibbs channel `W_g` induced by `π₀`
  let Z_g : Word T.X b.1 → ℝ := fun u => ∑ y : F_sub, π₀ y * (2 : ℝ) ^ (-sStar * y.1 u)
  have hZg_pos : ∀ u, 0 < Z_g u := by
    intro u
    have hlow : (2 : ℝ) ^ (-sStar * (b.1 : ℝ)) ≤ Z_g u := by
      calc
        (2 : ℝ) ^ (-sStar * (b.1 : ℝ))
            = ∑ y : F_sub, π₀ y * (2 : ℝ) ^ (-sStar * (b.1 : ℝ)) := by
              rw [← Finset.sum_mul, hπ₀.2, one_mul]
        _ ≤ Z_g u := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonpos_left ((hF_up y.1 y.2).2.1 u) (neg_nonpos.mpr hsStar.1)))
            (hπ₀.1 y))
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlow
  let W_g : Word T.X b.1 → F_sub → ℝ := fun u y => π₀ y * (2 : ℝ) ^ (-sStar * y.1 u) / Z_g u
  have hW_g : W_g ∈ W_set := by
    intro u
    refine ⟨fun y => div_nonneg (mul_nonneg (hπ₀.1 y) (Real.rpow_nonneg (by norm_num) _))
      (hZg_pos u).le, ?_⟩
    dsimp [W_g]
    rw [← Finset.sum_div]
    exact div_self (hZg_pos u).ne'
  have hI_Wg : mutualInfo P W_g + sStar * cost W_g ≤ ∑ u : Word T.X b.1, P u * (-log2 (Z_g u)) := by
    let π_g : F_sub → ℝ := fun y => ∑ u : Word T.X b.1, P u * W_g u y
    have hπg_prob : IsProbDist π_g := by
      refine ⟨fun y => Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) ((hW_g u).1 y)), ?_⟩
      dsimp [π_g]
      rw [Finset.sum_comm]
      calc
        ∑ u : Word T.X b.1, ∑ y : F_sub, P u * W_g u y
            = ∑ u : Word T.X b.1, P u * 1 :=
              Finset.sum_congr rfl (fun u _ => by rw [← Finset.mul_sum, (hW_g u).2])
        _ = 1 := by simpa using hP.2
    have hkl_pi : 0 ≤ klDiv π_g π₀ := by
      refine klDiv_nonneg hπg_prob hπ₀ (fun y hy => ?_)
      by_contra h0
      have hπ0z : π₀ y = 0 := le_antisymm (le_of_not_gt h0) (hπ₀.1 y)
      have hπgz : π_g y = 0 := Finset.sum_eq_zero (fun u _ => by simp [W_g, hπ0z])
      exact hy hπgz
    have hdiff_eq :
        (∑ u : Word T.X b.1, P u * (-log2 (Z_g u))) - (mutualInfo P W_g + sStar * cost W_g) =
          klDiv π_g π₀ := by
      have hrow_g : ∀ u : Word T.X b.1,
          -log2 (Z_g u) - sStar * (∑ y : F_sub, W_g u y * y.1 u) =
            ∑ y : F_sub, W_g u y * log2 (W_g u y / π₀ y) := by
        intro u
        have hpt : ∀ y : F_sub,
            W_g u y * log2 (W_g u y / π₀ y) =
              -W_g u y * (sStar * y.1 u) - W_g u y * log2 (Z_g u) := by
          intro y
          by_cases hπ0y : π₀ y = 0
          · simp [W_g, hπ0y]
          · have hπ0y_pos : 0 < π₀ y := lt_of_le_of_ne (hπ₀.1 y) (Ne.symm hπ0y)
            have hdiv : W_g u y / π₀ y = (2 : ℝ) ^ (-sStar * y.1 u) / Z_g u := by
              dsimp [W_g]
              field_simp [hπ0y_pos.ne', (hZg_pos u).ne']
            rw [hdiv]
            unfold log2
            rw [Real.log_div (Real.rpow_pos_of_pos (by norm_num) _).ne' (hZg_pos u).ne',
              Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
            have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
            field [hl2]
        calc
          -log2 (Z_g u) - sStar * (∑ y : F_sub, W_g u y * y.1 u)
              = -(∑ y : F_sub, W_g u y) * log2 (Z_g u) -
                  ∑ y : F_sub, W_g u y * (sStar * y.1 u) := by
                rw [(hW_g u).2, neg_one_mul, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl (fun y _ => by ring)
          _ = ∑ y : F_sub, (-W_g u y * (sStar * y.1 u) - W_g u y * log2 (Z_g u)) := by
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun y _ => by ring)
          _ = ∑ y : F_sub, W_g u y * log2 (W_g u y / π₀ y) :=
                Finset.sum_congr rfl (fun y _ => (hpt y).symm)
      have hsub_u :
          (∑ u : Word T.X b.1, P u * (-log2 (Z_g u))) - sStar * cost W_g =
            ∑ u : Word T.X b.1, P u * ∑ y : F_sub, W_g u y * log2 (W_g u y / π₀ y) := by
        calc
          (∑ u : Word T.X b.1, P u * (-log2 (Z_g u))) - sStar * cost W_g
              = ∑ u : Word T.X b.1,
                  P u * (-log2 (Z_g u) - sStar * ∑ y : F_sub, W_g u y * y.1 u) := by
                dsimp [cost]
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun u _ => by ring)
          _ = ∑ u : Word T.X b.1, P u * ∑ y : F_sub, W_g u y * log2 (W_g u y / π₀ y) :=
                Finset.sum_congr rfl (fun u _ => by rw [hrow_g u])
      have hkl_diff :
          (∑ u : Word T.X b.1, P u * ∑ y : F_sub,
              W_g u y * log2 (W_g u y / π₀ y)) - mutualInfo P W_g =
            klDiv π_g π₀ := by
        unfold mutualInfo klDiv
        have hpt2 : ∀ u : Word T.X b.1, ∀ y : F_sub,
            P u * W_g u y * log2 (W_g u y / π₀ y) - P u * W_g u y * log2 (W_g u y / π_g y) =
              P u * W_g u y * log2 (π_g y / π₀ y) := by
          intro u y
          by_cases hpu : P u = 0
          · simp [hpu]
          · by_cases hwy : W_g u y = 0
            · simp [hwy]
            · have hpu_pos : 0 < P u := lt_of_le_of_ne (hP.1 u) (Ne.symm hpu)
              have hwy_pos : 0 < W_g u y := lt_of_le_of_ne ((hW_g u).1 y) (Ne.symm hwy)
              have hπgy_pos : 0 < π_g y := lt_of_lt_of_le (mul_pos hpu_pos hwy_pos)
                (Finset.single_le_sum (fun u' _ =>
                    mul_nonneg (hP.1 u') ((hW_g u').1 y)) (Finset.mem_univ u))
              have hπ0y_pos : 0 < π₀ y := by
                by_contra h0
                have hπ0z : π₀ y = 0 := le_antisymm (le_of_not_gt h0) (hπ₀.1 y)
                have hwz : W_g u y = 0 := by simp [W_g, hπ0z]
                exact hwy hwz
              unfold log2
              rw [Real.log_div hwy_pos.ne' hπ0y_pos.ne', Real.log_div hwy_pos.ne' hπgy_pos.ne',
                Real.log_div hπgy_pos.ne' hπ0y_pos.ne']
              ring
        calc
          (∑ u : Word T.X b.1, P u * ∑ y : F_sub, W_g u y * log2 (W_g u y / π₀ y)) -
              ∑ u : Word T.X b.1, ∑ y : F_sub, P u * W_g u y * log2 (W_g u y / π_g y)
              = ∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * W_g u y * log2 (W_g u y / π₀ y) -
                   P u * W_g u y * log2 (W_g u y / π_g y)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun u _ => ?_)
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun y _ => by ring)
          _ = ∑ u : Word T.X b.1, ∑ y : F_sub, P u * W_g u y * log2 (π_g y / π₀ y) :=
                Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun y _ => hpt2 u y))
          _ = ∑ y : F_sub, π_g y * log2 (π_g y / π₀ y) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun y _ => ?_)
                dsimp [π_g]
                rw [Finset.sum_mul]
          _ = ∑ y : F_sub, (if π_g y = 0 then 0 else π_g y * log2 (π_g y / π₀ y)) := by
                refine Finset.sum_congr rfl (fun y _ => ?_)
                by_cases hy : π_g y = 0 <;> simp [hy]
      linarith
    linarith
  -- Step 4: Bound `-log2 (Z_g u) ≤ -log2 (Θ P₀ π₀) ≤ C_b T b sStar + sStar * b * δ`
  have hΘ_pos : 0 < Θ P₀ π₀ := by
    have hlow : (2 : ℝ) ^ (-sStar * (b.1 : ℝ)) ≤ Θ P₀ π₀ := by
      calc
        (2 : ℝ) ^ (-sStar * (b.1 : ℝ))
            = ∑ u : Word T.X b.1, ∑ y : F_sub, P₀ u * π₀ y * (2 : ℝ) ^ (-sStar * (b.1 : ℝ)) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hπ₀.2, mul_one, hP₀.2, one_mul]
        _ ≤ Θ P₀ π₀ := Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun y _ =>
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (mul_le_mul_of_nonpos_left ((hF_up y.1 y.2).2.1 u) (neg_nonpos.mpr hsStar.1)))
                (mul_nonneg (hP₀.1 u) (hπ₀.1 y))))
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hlow
  have hZg_ge_Θ : ∀ u : Word T.X b.1, Θ P₀ π₀ ≤ Z_g u := by
    intro u
    let Pu : Word T.X b.1 → ℝ := fun u' => if u' = u then 1 else 0
    have hPu : Pu ∈ probDistSet (Word T.X b.1) := isProbDist_dirac u
    have hs := hsaddleΘ Pu hPu π₀ hπ₀
    have hΘ_u : Θ Pu π₀ = Z_g u := by
      dsimp [Θ, Pu, Z_g]
      rw [Finset.sum_eq_single u]
      · simp
      · intro u' _ hu'; simp [hu']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    linarith
  have hV_net : V_b T b sStar ≤ (2 : ℝ) ^ (sStar * (b.1 : ℝ) * (δ : ℝ)) * Θ P₀ π₀ := by
    have hV_bdd : BddBelow { v : ℝ | ∃ P' : Word T.X b.1 → ℝ, IsProbDist P' ∧
        v = sSup { w | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w = ∑ u, P' u * (2 : ℝ) ^ (-sStar * l u) } } :=
      ⟨0, by
        rintro v ⟨P', hP', rfl⟩
        exact le_csSup_of_le (inner_Vb_bddAbove' T b hsStar.1 hP')
          ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
          (Finset.sum_nonneg (fun u _ => mul_nonneg (hP'.1 u) (Real.rpow_nonneg (by norm_num) _)))⟩
    have h1 := csInf_le hV_bdd ⟨P₀, hP₀, rfl⟩
    have hsup_le : sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ,
        IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P₀ u * (2 : ℝ) ^ (-sStar * l u) } ≤
        (2 : ℝ) ^ (sStar * (b.1 : ℝ) * (δ : ℝ)) * Θ P₀ π₀ := by
      refine csSup_le (inner_Vb_nonempty' T b sStar P₀) ?_
      rintro w ⟨l, hl, rfl⟩
      obtain ⟨y', hy'F, hy'_le⟩ := hF_net l hl
      let π_y : F_sub → ℝ := fun y => if y = ⟨y', hy'F⟩ then 1 else 0
      have hπy : π_y ∈ probDistSet F_sub := isProbDist_dirac (⟨y', hy'F⟩ : F_sub)
      have hs := hsaddleΘ P₀ hP₀ π_y hπy
      have hΘ_y : Θ P₀ π_y = ∑ u : Word T.X b.1, P₀ u * (2 : ℝ) ^ (-sStar * y' u) := by
        dsimp [Θ, π_y]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_eq_single ⟨y', hy'F⟩]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hΘ_y] at hs
      have hpt : ∀ u, (2 : ℝ) ^ (-sStar * l u) ≤
          (2 : ℝ) ^ (sStar * (b.1 : ℝ) * (δ : ℝ)) * (2 : ℝ) ^ (-sStar * y' u) := by
        intro u
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hmul := mul_le_mul_of_nonneg_left (hy'_le u) hsStar.1
        linarith
      calc
        ∑ u : Word T.X b.1, P₀ u * (2 : ℝ) ^ (-sStar * l u)
            ≤ ∑ u : Word T.X b.1, P₀ u * ((2 : ℝ) ^ (sStar * (b.1 : ℝ) * (δ : ℝ)) *
                (2 : ℝ) ^ (-sStar * y' u)) :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hpt u) (hP₀.1 u))
        _ = (2 : ℝ) ^ (sStar * (b.1 : ℝ) * (δ : ℝ)) *
              ∑ u : Word T.X b.1, P₀ u * (2 : ℝ) ^ (-sStar * y' u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => by ring)
        _ ≤ (2 : ℝ) ^ (sStar * (b.1 : ℝ) * (δ : ℝ)) * Θ P₀ π₀ :=
            mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (by norm_num) _)
    exact le_trans h1 hsup_le
  have hlog_V : -log2 (Θ P₀ π₀) ≤ C_b T b sStar + sStar * (b.1 : ℝ) * (δ : ℝ) := by
    have hV_pos := V_b_pos T b hsStar.1
    have h1 := log2_le_log2 hV_pos hV_net
    have hsp : log2 ((2 : ℝ) ^ (sStar * (b.1 : ℝ) * (δ : ℝ)) * Θ P₀ π₀) =
        sStar * (b.1 : ℝ) * (δ : ℝ) + log2 (Θ P₀ π₀) := by
      unfold log2
      rw [Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' hΘ_pos.ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
      field [hl2]
    unfold C_b
    linarith
  have hL_Wg : L WStar sStar ≤ L W_g sStar := hsaddle W_g hW_g sStar hsStar
  have hsum_Zg : ∑ u : Word T.X b.1, P u * (-log2 (Z_g u)) ≤ -log2 (Θ P₀ π₀) := by
    calc
      ∑ u : Word T.X b.1, P u * (-log2 (Z_g u))
          ≤ ∑ u : Word T.X b.1, P u * (-log2 (Θ P₀ π₀)) := by
            refine Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left ?_ (hP.1 u))
            linarith [log2_le_log2 hΘ_pos (hZg_ge_Θ u)]
      _ = -log2 (Θ P₀ π₀) := by rw [← Finset.sum_mul, hP.2, one_mul]
  have hI_bound : mutualInfo P WStar ≤ R_b T b (D - 2 * δ) := by
    have h1 : L W_g sStar ≤ C_b T b sStar + sStar * (b.1 : ℝ) * (δ : ℝ) -
        sStar * ((b.1 : ℝ) * (D' : ℝ)) := by
      dsimp [L]
      linarith
    have h2 : C_b T b sStar + sStar * (b.1 : ℝ) * (δ : ℝ) - sStar * ((b.1 : ℝ) * (D' : ℝ)) =
        C_b T b sStar - sStar * (b.1 : ℝ) * ((D - 2 * δ : ℚ) : ℝ) := by
      dsimp [D']
      push_cast
      ring
    have h3 : C_b T b sStar - sStar * (b.1 : ℝ) * ((D - 2 * δ : ℚ) : ℝ) ≤ R_b T b (D - 2 * δ) :=
      le_csSup (R_b_set_bddAbove T b hD2_nn) ⟨sStar, hsStar.1, rfl⟩
    linarith
  exact ⟨WStar, hWStar, hcost_WStar, hI_bound⟩

end ExponentialGameAndConverses

/-! ## Section 5: Method of Types, Operational Bridge `(8.2)` & Concavity Additivity -/

section MethodOfTypesAndBridge

private def countCoord {N : ℕ} {α : Type*} [DecidableEq α] (z : Fin N → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => z j = a)).card

private lemma sum_countCoord {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (z : Fin N → α) :
    ∑ a : α, countCoord z a = N := by
  classical
  have hpart : ∀ j : Fin N, (∑ a : α, if z j = a then 1 else 0) = 1 := fun j => by simp
  calc
    ∑ a : α, countCoord z a
        = ∑ a : α, ∑ j : Fin N, (if z j = a then 1 else 0) :=
          Finset.sum_congr rfl (fun a _ => by rw [countCoord, Finset.card_filter])
    _ = ∑ j : Fin N, ∑ a : α, (if z j = a then 1 else 0) := Finset.sum_comm
    _ = ∑ _j : Fin N, 1 := Finset.sum_congr rfl (fun j _ => hpart j)
    _ = N := by simp

private lemma multinomial_rec {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (hc : 0 < ∑ a : α, c a) :
    Nat.multinomial Finset.univ c =
      ∑ a ∈ Finset.univ.filter (fun a => 0 < c a),
        Nat.multinomial Finset.univ (Function.update c a (c a - 1)) := by
  let P : ℕ := ∏ b : α, Nat.factorial (c b)
  have hP_pos : 0 < P := Finset.prod_pos (fun b _ => Nat.factorial_pos (c b))
  have h_mul : P * Nat.multinomial Finset.univ c =
      P * ∑ a ∈ Finset.univ.filter (fun a => 0 < c a),
        Nat.multinomial Finset.univ (Function.update c a (c a - 1)) := by
    rw [Nat.multinomial_spec, Finset.mul_sum]
    have hterm : ∀ a ∈ Finset.univ.filter (fun a => 0 < c a),
        P * Nat.multinomial Finset.univ (Function.update c a (c a - 1)) =
          c a * Nat.factorial (∑ b : α, c b - 1) := by
      intro a ha
      have ha_pos : 0 < c a := (Finset.mem_filter.mp ha).2
      have hP_split : P = c a * ∏ b : α, Nat.factorial (Function.update c a (c a - 1) b) := by
        dsimp [P]
        rw [← Finset.mul_prod_erase Finset.univ (fun b => Nat.factorial (c b)) (Finset.mem_univ a)]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun b => Nat.factorial (Function.update c a (c a - 1) b)) (Finset.mem_univ a)]
        have hfac : Nat.factorial (c a) = c a * Nat.factorial (c a - 1) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
          rw [hm, Nat.factorial_succ]
          simp
        have hrest : ∏ b ∈ Finset.univ.erase a, Nat.factorial (c b) =
            ∏ b ∈ Finset.univ.erase a, Nat.factorial (Function.update c a (c a - 1) b) :=
          Finset.prod_congr rfl (fun b hb => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hb).1 (c a - 1) c])
        rw [Function.update_self, hfac, hrest]
        ring
      have hsum_upd : ∑ b : α, Function.update c a (c a - 1) b = (∑ b : α, c b) - 1 := by
        rw [← Finset.add_sum_erase Finset.univ (Function.update c a (c a - 1)) (Finset.mem_univ a)]
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ a)]
        have hrest : ∑ b ∈ Finset.univ.erase a, Function.update c a (c a - 1) b =
            ∑ b ∈ Finset.univ.erase a, c b :=
          Finset.sum_congr rfl (fun b hb =>
            Function.update_of_ne (Finset.mem_erase.mp hb).1 (c a - 1) c)
        rw [Function.update_self, hrest]
        omega
      rw [hP_split, mul_assoc, Nat.multinomial_spec, hsum_upd]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_pos : ∑ a ∈ Finset.univ.filter (fun a => 0 < c a), c a = ∑ a : α, c a := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases h : 0 < c a
      · simp [h]
      · have h0 : c a = 0 := by omega
        simp [h0]
    rw [hsum_pos]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [hm, Nat.factorial_succ]
    simp
  exact Nat.eq_of_mul_eq_mul_left hP_pos h_mul

private lemma card_hasCount_eq_multinomial {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (hc : ∑ a : α, c a = N) :
    (Finset.univ.filter (fun z : Fin N → α => ∀ a : α, countCoord z a = c a)).card =
      Nat.multinomial Finset.univ c := by
  induction N generalizing c with
  | zero =>
    have hc0 : ∀ a : α, c a = 0 := fun a => by
      have hle : c a ≤ ∑ b : α, c b :=
          Finset.single_le_sum (fun b _ => Nat.zero_le _) (Finset.mem_univ a)
      omega
    have heq_f : Finset.univ.filter (fun z : Fin 0 → α => ∀ a : α, countCoord z a = c a) =
        {Fin.elim0} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        funext j
        exact j.elim0
      · intro hz a
        subst hz
        simp [countCoord, hc0 a]
    have hmult1 : Nat.multinomial Finset.univ c = 1 := by
      rw [Nat.multinomial, hc, Nat.factorial_zero]
      have hprod1 : ∏ a : α, Nat.factorial (c a) = 1 :=
        Finset.prod_eq_one (fun a _ => by rw [hc0 a]; rfl)
      rw [hprod1, Nat.div_one]
    rw [heq_f, Finset.card_singleton, hmult1]
  | succ N ih =>
    let S := Finset.univ.filter (fun z : Fin (N + 1) → α => ∀ a : α, countCoord z a = c a)
    let A_pos := Finset.univ.filter (fun a : α => 0 < c a)
    have hpart : S = A_pos.biUnion (fun a => S.filter (fun z => z (Fin.last N) = a)) := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, A_pos, S]
      constructor
      · intro hz
        refine ⟨z (Fin.last N), ?_, hz, rfl⟩
        rw [← hz (z (Fin.last N))]
        exact Finset.card_pos.mpr ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · rintro ⟨a, _, hz, _⟩
        exact hz
    have hdisj : (A_pos : Set α).PairwiseDisjoint
        (fun a => S.filter (fun z => z (Fin.last N) = a)) := by
      intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      exact hne (h1.symm.trans h2)
    have hcard_piece : ∀ a ∈ A_pos,
        (S.filter (fun z => z (Fin.last N) = a)).card =
          Nat.multinomial Finset.univ (Function.update c a (c a - 1)) := by
      intro a ha
      have ha_pos : 0 < c a := (Finset.mem_filter.mp ha).2
      have hsum_upd : ∑ b : α, Function.update c a (c a - 1) b = N := by
        rw [← Finset.add_sum_erase Finset.univ (Function.update c a (c a - 1)) (Finset.mem_univ a)]
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ a)] at hc
        have hrest : ∑ b ∈ Finset.univ.erase a, Function.update c a (c a - 1) b =
            ∑ b ∈ Finset.univ.erase a, c b :=
          Finset.sum_congr rfl (fun b hb =>
            Function.update_of_ne (Finset.mem_erase.mp hb).1 (c a - 1) c)
        rw [Function.update_self, hrest]
        omega
      rw [← ih (Function.update c a (c a - 1)) hsum_upd]
      refine Finset.card_bij (fun z _ => Fin.init z) ?_ ?_ ?_
      · intro z hz
        have hzS := (Finset.mem_filter.mp hz).1
        have hz_last : z (Fin.last N) = a := (Finset.mem_filter.mp hz).2
        have hz_cnt := (Finset.mem_filter.mp hzS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => ?_⟩
        have hsplit_cnt : countCoord z b = countCoord (Fin.init z) b +
            (if a = b then 1 else 0) := by
          dsimp [countCoord]
          have hset :
              Finset.univ.filter (fun j : Fin (N + 1) => z j = b) =
                (Finset.univ.filter (fun j : Fin N => Fin.init z j = b)).map Fin.castSuccEmb ∪
                (if a = b then {Fin.last N} else ∅) := by
            ext j
            simp only [Finset.mem_union, Finset.mem_map, Fin.coe_castSuccEmb]
            by_cases hj : j = Fin.last N
            · subst hj
              rw [Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, hz_last]
              constructor
              · intro hab
                right
                simp [hab]
              · rintro (⟨j', _, hj'⟩ | hjmem)
                · have hj'_lt := j'.2
                  exact absurd (congrArg Fin.val hj') (by simp; omega)
                · by_cases hab : a = b
                  · exact hab
                  · simp [hab] at hjmem
            · have hj_lt : j.1 < N :=
                Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hj (Fin.ext h))
              let j' : Fin N := ⟨j.1, hj_lt⟩
              have hj_eq : Fin.castSucc j' = j := Fin.ext rfl
              rw [← hj_eq, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              constructor
              · intro hj'
                left
                refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                rw [Fin.init_def]
                exact hj'
              · rintro (⟨k', hk', hjk⟩ | hjmem)
                · have : k' = j' := Fin.castSucc_injective N hjk
                  rw [← this]
                  have hk'' := (Finset.mem_filter.mp hk').2
                  rwa [Fin.init_def] at hk''
                · by_cases hab : a = b
                  · simp only [hab, ↓reduceIte, Finset.mem_singleton] at hjmem
                    have hj'_lt := j'.2
                    exact absurd (congrArg Fin.val hjmem) (by simp; omega)
                  · simp [hab] at hjmem
          rw [hset, Finset.card_union_of_disjoint]
          · rw [Finset.card_map]
            by_cases hab : a = b
            · simp [hab]
            · simp [hab]
          · rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj₁
            by_cases hab : a = b
            · simp only [hab, ↓reduceIte, Finset.mem_singleton] at hj₂
              have hj'_lt := j'.2
              exact absurd (congrArg Fin.val hj₂) (by simp; omega)
            · simp [hab] at hj₂
        rw [hz_cnt b] at hsplit_cnt
        by_cases hba : b = a
        · subst hba
          rw [Function.update_self]
          simp only [↓reduceIte] at hsplit_cnt
          omega
        · rw [Function.update_of_ne hba]
          have hab : a ≠ b := Ne.symm hba
          simp only [hab, ↓reduceIte, add_zero] at hsplit_cnt
          exact hsplit_cnt.symm
      · intro z₁ hz₁ z₂ hz₂ hinit
        have h1 := (Finset.mem_filter.mp hz₁).2
        have h2 := (Finset.mem_filter.mp hz₂).2
        funext j
        refine Fin.lastCases (motive := fun j => z₁ j = z₂ j) ?_ ?_ j
        · exact h1.trans h2.symm
        · intro j'
          exact congrFun hinit j'
      · intro z' hz'
        have hz'_cnt := (Finset.mem_filter.mp hz').2
        refine ⟨Fin.snoc (α := fun _ => α) z' a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun b => ?_⟩, by rw [Fin.snoc_last (α := fun _ => α)]⟩,
          by rw [Fin.init_snoc (α := fun _ => α)]⟩
        have hsplit_cnt : countCoord (Fin.snoc (α := fun _ => α) z' a) b =
            countCoord z' b + (if a = b then 1 else 0) := by
          dsimp [countCoord]
          have hset :
              Finset.univ.filter
                  (fun j : Fin (N + 1) => Fin.snoc (α := fun _ => α) z' a j = b) =
                (Finset.univ.filter (fun j : Fin N => z' j = b)).map Fin.castSuccEmb ∪
                (if a = b then {Fin.last N} else ∅) := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_map, Fin.coe_castSuccEmb]
            by_cases hj : j = Fin.last N
            · subst hj
              rw [Fin.snoc_last (α := fun _ => α)]
              constructor
              · intro hab; right; simp [hab]
              · rintro (⟨j', _, hj'⟩ | hjmem)
                · have hj'_lt := j'.2
                  exact absurd (congrArg Fin.val hj') (by simp; omega)
                · by_cases hab : a = b
                  · exact hab
                  · simp [hab] at hjmem
            · have hj_lt : j.1 < N :=
                Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hj (Fin.ext h))
              let j' : Fin N := ⟨j.1, hj_lt⟩
              have hj_eq : Fin.castSucc j' = j := Fin.ext rfl
              rw [← hj_eq, Fin.snoc_castSucc (α := fun _ => α)]
              constructor
              · intro hj'; left; exact ⟨j', hj', rfl⟩
              · rintro (⟨k', hk', hjk⟩ | hjmem)
                · have : k' = j' := Fin.castSucc_injective N hjk
                  rwa [← this]
                · by_cases hab : a = b
                  · simp only [hab, ↓reduceIte, Finset.mem_singleton] at hjmem
                    have hj'_lt := j'.2
                    exact absurd (congrArg Fin.val hjmem) (by simp; omega)
                  · simp [hab] at hjmem
          rw [hset, Finset.card_union_of_disjoint]
          · rw [Finset.card_map]
            by_cases hab : a = b <;> simp [hab]
          · rw [Finset.disjoint_left]
            intro j hj₁ hj₂
            obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj₁
            by_cases hab : a = b
            · simp only [hab, ↓reduceIte, Finset.mem_singleton] at hj₂
              have hj'_lt := j'.2
              exact absurd (congrArg Fin.val hj₂) (by simp; omega)
            · simp [hab] at hj₂
        rw [hsplit_cnt, hz'_cnt b]
        by_cases hba : b = a
        · subst hba; rw [Function.update_self]; simp; omega
        · rw [Function.update_of_ne hba]; simp [Ne.symm hba]
    change S.card = Nat.multinomial Finset.univ c
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_piece,
      ← multinomial_rec c (by rw [hc]; exact Nat.succ_pos N)]

private lemma multinomial_mode_max {α : Type*} [Fintype α] {N : ℕ}
    (c : α → ℕ) (hc : ∑ a : α, c a = N) :
    let q : α → ℝ := fun a => (c a : ℝ) / (N : ℝ)
    ∀ c' : α → ℕ, ∑ a : α, c' a = N →
      (Nat.multinomial Finset.univ c' : ℝ) * (∏ a : α, (q a) ^ (c' a)) ≤
        (Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a)) := by
  classical
  intro q c' hc'
  by_cases hN0 : N = 0
  · subst hN0
    have hc0 : ∀ a, c a = 0 := fun a => by
      have := Finset.single_le_sum (fun b _ => Nat.zero_le (c b)) (Finset.mem_univ a); omega
    have hc'0 : ∀ a, c' a = 0 := fun a => by
      have := Finset.single_le_sum (fun b _ => Nat.zero_le (c' b)) (Finset.mem_univ a); omega
    have heq : c' = c := funext fun a => (hc'0 a).trans (hc0 a).symm
    rw [heq]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have h_ind : ∀ (d : ℕ) (c' : α → ℕ), ∑ a : α, c' a = N →
      (∑ a : α, (c' a - c a)) = d →
      (Nat.multinomial Finset.univ c' : ℝ) * (∏ a : α, (q a) ^ (c' a)) ≤
        (Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a)) := by
    intro d
    induction d with
    | zero =>
      intro c' hc' hd
      have hle : ∀ a : α, c' a ≤ c a := by
        intro a
        have h0 : c' a - c a = 0 :=
          (Finset.sum_eq_zero_iff.mp hd a (Finset.mem_univ a))
        omega
      have heq : ∀ a : α, c' a = c a := by
        by_contra hne
        push Not at hne
        obtain ⟨a₀, ha₀⟩ := hne
        have hlt : c' a₀ < c a₀ := lt_of_le_of_ne (hle a₀) ha₀
        have hsum_lt : ∑ a : α, c' a < ∑ a : α, c a :=
          Finset.sum_lt_sum (fun a _ => hle a) ⟨a₀, Finset.mem_univ a₀, hlt⟩
        omega
      have heqf : c' = c := funext heq
      rw [heqf]
    | succ d ih =>
      intro c' hc' hd
      by_cases hex_zero : ∃ a : α, c a = 0 ∧ 0 < c' a
      · obtain ⟨a, hca, hc'a⟩ := hex_zero
        have hq0 : q a = 0 := by simp [q, hca]
        have hpow0 : (q a) ^ (c' a) = 0 := by rw [hq0, zero_pow hc'a.ne']
        have hprod0 : ∏ b : α, (q b) ^ (c' b) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) hpow0
        rw [hprod0, mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg (fun b _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le) _))
      · push Not at hex_zero
        have hex_gt : ∃ a : α, c a < c' a := by
          by_contra hno
          push Not at hno
          have hd0 : ∑ a : α, (c' a - c a) = 0 :=
            Finset.sum_eq_zero (fun a _ => Nat.sub_eq_zero_of_le (hno a))
          omega
        obtain ⟨a, ha_gt⟩ := hex_gt
        have hex_lt : ∃ b : α, c' b < c b := by
          by_contra hno
          push Not at hno
          have hsum_gt : ∑ x : α, c x < ∑ x : α, c' x :=
            Finset.sum_lt_sum (fun x _ => hno x) ⟨a, Finset.mem_univ a, ha_gt⟩
          omega
        obtain ⟨b, hb_lt⟩ := hex_lt
        have hab : a ≠ b := fun h => by subst h; omega
        have hca_pos : 0 < c a := by
          by_contra h0
          have hca0 : c a = 0 := by omega
          have := hex_zero a hca0
          omega
        let c'' : α → ℕ := Function.update (Function.update c' a (c' a - 1)) b (c' b + 1)
        have hc''_sum : ∑ x : α, c'' x = N := by
          rw [← hc']
          rw [← Finset.add_sum_erase Finset.univ c'' (Finset.mem_univ a)]
          rw [← Finset.add_sum_erase Finset.univ c' (Finset.mem_univ a)]
          have hca'' : c'' a = c' a - 1 := by
            dsimp [c'']
            rw [Function.update_of_ne hab, Function.update_self]
          have hb_mem : b ∈ Finset.univ.erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase a) c'' hb_mem]
          rw [← Finset.add_sum_erase (Finset.univ.erase a) c' hb_mem]
          have hcb'' : c'' b = c' b + 1 := by dsimp [c'']; rw [Function.update_self]
          have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, c'' x =
              ∑ x ∈ (Finset.univ.erase a).erase b, c' x :=
            Finset.sum_congr rfl (fun x hx => by
              have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
              have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              dsimp [c'']
              rw [Function.update_of_ne hxb, Function.update_of_ne hxa])
          rw [hca'', hcb'', hrest]
          omega
        have hc''_d : (∑ x : α, (c'' x - c x)) = d := by
          have hsplit : ∑ x : α, (c'' x - c x) + 1 = ∑ x : α, (c' x - c x) := by
            rw [← Finset.add_sum_erase Finset.univ (fun x => c'' x - c x) (Finset.mem_univ a)]
            rw [← Finset.add_sum_erase Finset.univ (fun x => c' x - c x) (Finset.mem_univ a)]
            have hb_mem : b ∈ Finset.univ.erase a :=
                Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun x => c'' x - c x) hb_mem]
            rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun x => c' x - c x) hb_mem]
            have hca'' : c'' a = c' a - 1 := by
              dsimp [c'']; rw [Function.update_of_ne hab, Function.update_self]
            have hcb'' : c'' b = c' b + 1 := by dsimp [c'']; rw [Function.update_self]
            have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, (c'' x - c x) =
                ∑ x ∈ (Finset.univ.erase a).erase b, (c' x - c x) :=
              Finset.sum_congr rfl (fun x hx => by
                have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
                have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                dsimp [c'']
                rw [Function.update_of_ne hxb, Function.update_of_ne hxa])
            rw [hca'', hcb'', hrest]
            omega
          omega
        have hstep_ih := ih c'' hc''_sum hc''_d
        -- Compare `term(c') ≤ term(c'')`
        have hmult_rel :
            Nat.multinomial Finset.univ c'' * (c' b + 1) =
              Nat.multinomial Finset.univ c' * (c' a) := by
          have hP''_pos : 0 < (∏ x : α, Nat.factorial (c'' x)) :=
            Finset.prod_pos (fun x _ => Nat.factorial_pos (c'' x))
          have hfac_rel :
              (∏ x : α, Nat.factorial (c'' x)) * (c' a) =
                (∏ x : α, Nat.factorial (c' x)) * (c' b + 1) := by
            rw [← Finset.mul_prod_erase Finset.univ
              (fun x => Nat.factorial (c'' x)) (Finset.mem_univ a)]
            rw [← Finset.mul_prod_erase Finset.univ
              (fun x => Nat.factorial (c' x)) (Finset.mem_univ a)]
            have hb_mem : b ∈ Finset.univ.erase a :=
                Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase a)
              (fun x => Nat.factorial (c'' x)) hb_mem]
            rw [← Finset.mul_prod_erase (Finset.univ.erase a)
              (fun x => Nat.factorial (c' x)) hb_mem]
            have hca'' : c'' a = c' a - 1 := by
              dsimp [c'']; rw [Function.update_of_ne hab, Function.update_self]
            have hcb'' : c'' b = c' b + 1 := by dsimp [c'']; rw [Function.update_self]
            have hfa : Nat.factorial (c' a) = c' a * Nat.factorial (c' a - 1) := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c' a ≠ 0)
              rw [hm, Nat.factorial_succ]; simp
            have hfb : Nat.factorial (c' b + 1) = (c' b + 1) * Nat.factorial (c' b) :=
              Nat.factorial_succ (c' b)
            have hrest : ∏ x ∈ (Finset.univ.erase a).erase b, Nat.factorial (c'' x) =
                ∏ x ∈ (Finset.univ.erase a).erase b, Nat.factorial (c' x) :=
              Finset.prod_congr rfl (fun x hx => by
                have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
                have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                dsimp [c'']
                rw [Function.update_of_ne hxb, Function.update_of_ne hxa])
            rw [hca'', hcb'', hfa, hfb, hrest]
            ring
          have hm1 := Nat.multinomial_spec Finset.univ c'
          have hm2 := Nat.multinomial_spec Finset.univ c''
          rw [hc'] at hm1
          rw [hc''_sum] at hm2
          have h_all :
              (∏ x : α, Nat.factorial (c'' x)) * (Nat.multinomial Finset.univ c'' * (c' b + 1)) =
              (∏ x : α, Nat.factorial (c'' x)) * (Nat.multinomial Finset.univ c' * (c' a)) := by
            calc
              (∏ x : α, Nat.factorial (c'' x)) * (Nat.multinomial Finset.univ c'' * (c' b + 1))
                  = ((∏ x : α, Nat.factorial (c'' x)) * Nat.multinomial Finset.univ c'') *
                      (c' b + 1) := by ring
              _ = Nat.factorial N * (c' b + 1) := by rw [hm2]
              _ = ((∏ x : α, Nat.factorial (c' x)) * Nat.multinomial Finset.univ c') *
                    (c' b + 1) := by rw [hm1]
              _ = ((∏ x : α, Nat.factorial (c' x)) * (c' b + 1)) *
                    Nat.multinomial Finset.univ c' := by ring
              _ = ((∏ x : α, Nat.factorial (c'' x)) * (c' a)) * Nat.multinomial Finset.univ c' := by
                rw [← hfac_rel]
              _ = (∏ x : α, Nat.factorial (c'' x)) *
                    (Nat.multinomial Finset.univ c' * (c' a)) := by ring
          exact Nat.eq_of_mul_eq_mul_left hP''_pos h_all
        have hqa_pos : 0 < q a := div_pos (Nat.cast_pos.mpr hca_pos) hN_pos
        have hprod_rel :
            (∏ x : α, (q x) ^ (c'' x)) * q a = (∏ x : α, (q x) ^ (c' x)) * q b := by
          rw [← Finset.mul_prod_erase Finset.univ (fun x => (q x) ^ (c'' x)) (Finset.mem_univ a)]
          rw [← Finset.mul_prod_erase Finset.univ (fun x => (q x) ^ (c' x)) (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a :=
              Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) (fun x => (q x) ^ (c'' x)) hb_mem]
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) (fun x => (q x) ^ (c' x)) hb_mem]
          have hca'' : c'' a = c' a - 1 := by
            dsimp [c'']; rw [Function.update_of_ne hab, Function.update_self]
          have hcb'' : c'' b = c' b + 1 := by dsimp [c'']; rw [Function.update_self]
          have hpa : (q a) ^ (c' a) = q a * (q a) ^ (c' a - 1) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c' a ≠ 0)
            rw [hm, pow_succ']; simp
          have hpb : (q b) ^ (c' b + 1) = q b * (q b) ^ (c' b) := pow_succ' (q b) (c' b)
          have hrest : ∏ x ∈ (Finset.univ.erase a).erase b, (q x) ^ (c'' x) =
              ∏ x ∈ (Finset.univ.erase a).erase b, (q x) ^ (c' x) :=
            Finset.prod_congr rfl (fun x hx => by
              have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
              have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              dsimp [c'']
              rw [Function.update_of_ne hxb, Function.update_of_ne hxa])
          rw [hca'', hcb'', hpa, hpb, hrest]
          ring
        have h_term_le :
            (Nat.multinomial Finset.univ c' : ℝ) * (∏ x : α, (q x) ^ (c' x)) ≤
              (Nat.multinomial Finset.univ c'' : ℝ) * (∏ x : α, (q x) ^ (c'' x)) := by
          have hmul_pos : 0 < ((c' b + 1 : ℕ) : ℝ) * q a :=
            mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hqa_pos
          have hmult_relR : (Nat.multinomial Finset.univ c'' : ℝ) * ((c' b + 1 : ℕ) : ℝ) =
              (Nat.multinomial Finset.univ c' : ℝ) * (c' a : ℝ) := by
            exact_mod_cast hmult_rel
          have hcoef_le : ((c' b + 1 : ℕ) : ℝ) * q a ≤ (c' a : ℝ) * q b := by
            have hnat0 : (c' b + 1) * c a ≤ c b * c' a := Nat.mul_le_mul hb_lt ha_gt.le
            have hnat : (c' b + 1) * c a ≤ c' a * c b := by linarith
            have hR : ((c' b + 1 : ℕ) : ℝ) * (c a : ℝ) ≤ (c' a : ℝ) * (c b : ℝ) := by
              exact_mod_cast hnat
            dsimp [q]
            rw [← mul_div_assoc, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right hR hN_pos.le
          have hprod_nn : 0 ≤ (Nat.multinomial Finset.univ c' : ℝ) * (∏ x : α, (q x) ^ (c' x)) :=
            mul_nonneg (Nat.cast_nonneg _)
              (Finset.prod_nonneg (fun x _ =>
                  pow_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le) _))
          have h_cross :
              ((Nat.multinomial Finset.univ c' : ℝ) * (∏ x : α, (q x) ^ (c' x))) *
                (((c' b + 1 : ℕ) : ℝ) * q a) ≤
              ((Nat.multinomial Finset.univ c'' : ℝ) * (∏ x : α, (q x) ^ (c'' x))) *
                (((c' b + 1 : ℕ) : ℝ) * q a) := by
            calc
              ((Nat.multinomial Finset.univ c' : ℝ) * (∏ x : α, (q x) ^ (c' x))) *
                  (((c' b + 1 : ℕ) : ℝ) * q a)
                  ≤ ((Nat.multinomial Finset.univ c' : ℝ) * (∏ x : α, (q x) ^ (c' x))) *
                      ((c' a : ℝ) * q b) := mul_le_mul_of_nonneg_left hcoef_le hprod_nn
              _ = ((Nat.multinomial Finset.univ c' : ℝ) * (c' a : ℝ)) *
                    ((∏ x : α, (q x) ^ (c' x)) * q b) := by ring
              _ = ((Nat.multinomial Finset.univ c'' : ℝ) * ((c' b + 1 : ℕ) : ℝ)) *
                    ((∏ x : α, (q x) ^ (c'' x)) * q a) := by rw [← hmult_relR, ← hprod_rel]
              _ = ((Nat.multinomial Finset.univ c'' : ℝ) * (∏ x : α, (q x) ^ (c'' x))) *
                    (((c' b + 1 : ℕ) : ℝ) * q a) := by ring
          exact le_of_mul_le_mul_right h_cross hmul_pos
        exact le_trans h_term_le hstep_ih
  exact h_ind (∑ a : α, (c' a - c a)) c' hc' rfl

private lemma prod_prob_pow_eq_rpow_entropy {α : Type*} [Fintype α] {N : ℕ} (hN : 0 < N)
    (c : α → ℕ) (_hc : ∑ a : α, c a = N) :
    let q : α → ℝ := fun a => (c a : ℝ) / (N : ℝ)
    ∏ a : α, (q a) ^ (c a) = (2 : ℝ) ^ (-(N : ℝ) * shannonEntropy q) := by
  intro q
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog : Real.log (∏ a : α, (q a) ^ (c a)) =
      -(N : ℝ) * shannonEntropy q * Real.log 2 := by
    have hnz : ∀ a ∈ (Finset.univ : Finset α), (q a) ^ (c a) ≠ 0 := fun a _ => by
      by_cases ha : c a = 0
      · simp [ha]
      · exact pow_ne_zero _ (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) hN_pos).ne'
    rw [Real.log_prod hnz]
    have hterm : ∀ a : α, Real.log ((q a) ^ (c a)) = (N : ℝ) * (q a * log2 (q a)) * Real.log 2 := by
      intro a
      by_cases ha : c a = 0
      · simp [q, ha]
      · rw [Real.log_pow]
        unfold log2
        have hNq : (N : ℝ) * q a = (c a : ℝ) := by
          dsimp [q]
          field_simp [hN_pos.ne']
        have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
        rw [← mul_assoc, hNq]
        field_simp [hl2]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, shannonEntropy_eq_neg_sum]
    ring
  have hprod_pos : 0 < ∏ a : α, (q a) ^ (c a) := by
    refine Finset.prod_pos (fun a _ => ?_)
    by_cases ha : c a = 0
    · simp [ha]
    · exact pow_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)) hN_pos) _
  rw [← Real.exp_log hprod_pos, hlog, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

private lemma prob_type_lower_bound {α : Type*} [Fintype α]
    {N : ℕ} (hN : 0 < N) (c : α → ℕ) (hc : ∑ a : α, c a = N) :
    let q : α → ℝ := fun a => (c a : ℝ) / (N : ℝ)
    ((N + 1 : ℝ) ^ Fintype.card α)⁻¹ ≤
      (Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a)) := by
  classical
  intro q
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_sum : ∑ a : α, q a = 1 := by
    dsimp [q]
    rw [← Finset.sum_div]
    have hcR : (∑ a : α, (c a : ℝ)) = (N : ℝ) := by exact_mod_cast hc
    rw [hcR, div_self hN_pos.ne']
  have h1 : (1 : ℝ) = ∑ c' ∈ Finset.univ.piAntidiag N,
      (Nat.multinomial Finset.univ c' : ℝ) * (∏ a : α, (q a) ^ (c' a)) := by
    have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset α) q N
    rw [hq_sum, one_pow] at hpow
    exact hpow
  have hmode : ∀ c' ∈ Finset.univ.piAntidiag N,
      (Nat.multinomial Finset.univ c' : ℝ) * (∏ a : α, (q a) ^ (c' a)) ≤
        (Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a)) := by
    intro c' hc'
    exact multinomial_mode_max c hc c' (Finset.mem_piAntidiag.mp hc').1
  have hsum_le : (1 : ℝ) ≤ (((Finset.univ : Finset α).piAntidiag N).card : ℝ) *
      ((Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a))) := by
    rw [h1]
    calc
      ∑ c' ∈ Finset.univ.piAntidiag N,
          (Nat.multinomial Finset.univ c' : ℝ) * (∏ a : α, (q a) ^ (c' a))
          ≤ ∑ _c' ∈ Finset.univ.piAntidiag N,
              ((Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a))) :=
            Finset.sum_le_sum hmode
      _ = ((Finset.univ.piAntidiag N).card : ℝ) *
            ((Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a))) := by
            simp [nsmul_eq_mul]
  have hcard_le : ((Finset.univ : Finset α).piAntidiag N).card ≤ (N + 1) ^ Fintype.card α := by
    have hsub : (Finset.univ : Finset α).piAntidiag N ⊆ Fintype.piFinset (fun _ : α =>
        Finset.range (N + 1)) := by
      intro c' hc'
      rw [Fintype.mem_piFinset]
      intro a
      rw [Finset.mem_range]
      have hsum : ∑ x : α, c' x = N := (Finset.mem_piAntidiag.mp hc').1
      have hle := Finset.single_le_sum (f := fun b => c' b)
        (fun b _ => Nat.zero_le (c' b)) (Finset.mem_univ a)
      exact Nat.lt_succ_of_le (hsum ▸ hle)
    have hcard_pi : (Fintype.piFinset (fun _ : α => Finset.range (N + 1))).card =
        (N + 1) ^ Fintype.card α := by
      rw [Fintype.card_piFinset]
      simp
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_pi)
  have hcard_R :
      (((Finset.univ : Finset α).piAntidiag N).card : ℝ) ≤ (N + 1 : ℝ) ^ Fintype.card α := by
    exact_mod_cast hcard_le
  have hprob_nn : 0 ≤ (Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg (fun a _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le) _))
  have h1_le : (1 : ℝ) ≤ ((N + 1 : ℝ) ^ Fintype.card α) *
      ((Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a))) :=
    le_trans hsum_le (mul_le_mul_of_nonneg_right hcard_R hprob_nn)
  have hpow_pos : (0 : ℝ) < (N + 1 : ℝ) ^ Fintype.card α := pow_pos (by linarith) _
  calc
    ((N + 1 : ℝ) ^ Fintype.card α)⁻¹
        = ((N + 1 : ℝ) ^ Fintype.card α)⁻¹ * 1 := (mul_one _).symm
    _ ≤ ((N + 1 : ℝ) ^ Fintype.card α)⁻¹ *
          (((N + 1 : ℝ) ^ Fintype.card α) *
            ((Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a)))) :=
          mul_le_mul_of_nonneg_left h1_le (inv_nonneg.mpr hpow_pos.le)
    _ = (Nat.multinomial Finset.univ c : ℝ) * (∏ a : α, (q a) ^ (c a)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpow_pos.ne', one_mul]

private lemma mul_log_diff_le {x y h : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hh0 : 0 ≤ h) (_hh1 : h ≤ 1) (hxy : |x - y| ≤ h) :
    |x * Real.log x - y * Real.log y| ≤ 2 * Real.sqrt h + h := by
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm] at hxy ⊢
    exact this hy0 hy1 hx0 hx1 hxy (le_of_not_ge hle)
  have hyx : y - x ≤ h := by
    have := abs_sub_le_iff.mp hxy
    linarith
  have hupper_neg : x * Real.log x - y * Real.log y ≤ 2 * Real.sqrt h := by
    by_cases hy0' : y = 0
    · have hx0' : x = 0 := by linarith
      simp [hx0', hy0', Real.sqrt_nonneg]
    · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy0')
      let d := y - x
      have hd0 : 0 ≤ d := sub_nonneg.mpr hle
      have hd_le_y : d ≤ y := by dsimp [d]; linarith
      have hconv1 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (le_refl 0))
        (Set.mem_Ici.mpr hy_pos.le)
        (div_nonneg hd0 hy_pos.le) (div_nonneg hx0 hy_pos.le)
        (by dsimp [d]; field [hy_pos.ne'])
      have hconv2 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (le_refl 0))
        (Set.mem_Ici.mpr hy_pos.le)
        (div_nonneg hx0 hy_pos.le) (div_nonneg hd0 hy_pos.le)
        (by dsimp [d]; field [hy_pos.ne'])
      have harg1 : (d / y) • (0 : ℝ) + (x / y) • y = x := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        field_simp [hy_pos.ne']
      have harg2 : (x / y) • (0 : ℝ) + (d / y) • y = d := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        field_simp [hy_pos.ne']
      rw [harg1] at hconv1
      rw [harg2] at hconv2
      have hsum_conv : x * Real.log x + d * Real.log d ≤ y * Real.log y := by
        simp only [smul_eq_mul, Real.log_zero, mul_zero, zero_add] at hconv1 hconv2
        have hsum_rhs : (x / y) * (y * Real.log y) + (d / y) * (y * Real.log y) =
            y * Real.log y := by
          dsimp [d]; field [hy_pos.ne']
        linarith
      have hd_bound : -d * Real.log d ≤ 2 * Real.sqrt h := by
        by_cases hd_z : d = 0
        · simp [hd_z, Real.sqrt_nonneg]
        · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_z)
          have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
          have hlog_inv : Real.log ((Real.sqrt d)⁻¹) ≤ (Real.sqrt d)⁻¹ :=
            le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left hlog_inv hsq_pos.le
          rw [mul_inv_cancel₀ hsq_pos.ne', Real.log_inv] at hmul
          have hlog_d : Real.log d = 2 * Real.log (Real.sqrt d) := by
            conv_lhs => rw [← Real.mul_self_sqrt hd0]
            rw [Real.log_mul hsq_pos.ne' hsq_pos.ne']
            ring
          have hneg : -d * Real.log d ≤ 2 * Real.sqrt d := by
            have heq : -d * Real.log d = 2 * Real.sqrt d *
                (Real.sqrt d * (-Real.log (Real.sqrt d))) := by
              nth_rw 1 [← Real.mul_self_sqrt hd0]
              rw [hlog_d]
              ring
            rw [heq]
            have h1 : Real.sqrt d * (-Real.log (Real.sqrt d)) ≤ 1 := by linarith
            calc
              2 * Real.sqrt d * (Real.sqrt d * (-Real.log (Real.sqrt d)))
                  ≤ 2 * Real.sqrt d * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 2 * Real.sqrt d := mul_one _
          exact le_trans hneg (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hyx) zero_le_two)
      linarith
  have hupper_pos : y * Real.log y - x * Real.log x ≤ h := by
    by_cases hx1' : x = 1
    · have hy1' : y = 1 := by linarith
      simp [hx1', hy1', hh0]
    · have h1mx_pos : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx1 hx1')
      let d := y - x
      have hd0 : 0 ≤ d := sub_nonneg.mpr hle
      have hd_le : d ≤ 1 - x := by dsimp [d]; linarith
      let α := d / (1 - x)
      have hα0 : 0 ≤ α := div_nonneg hd0 h1mx_pos.le
      have hα1 : α ≤ 1 := (div_le_one h1mx_pos).mpr hd_le
      have hconv1 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx0)
        (Set.mem_Ici.mpr zero_le_one) (sub_nonneg.mpr hα1) hα0 (by ring)
      have hconv2 := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr hx0)
        (Set.mem_Ici.mpr zero_le_one) hα0 (sub_nonneg.mpr hα1) (by ring)
      have harg1 : (1 - α) • x + α • (1 : ℝ) = y := by
        simp only [smul_eq_mul]
        dsimp [α, d]
        field [h1mx_pos.ne']
      have harg2 : α • x + (1 - α) • (1 : ℝ) = 1 - d := by
        simp only [smul_eq_mul]
        dsimp [α, d]
        field [h1mx_pos.ne']
      rw [harg1] at hconv1
      rw [harg2] at hconv2
      have hsum_conv : y * Real.log y + (1 - d) * Real.log (1 - d) ≤ x * Real.log x := by
        simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconv1 hconv2
        linarith
      have h1md_bound : -(1 - d) * Real.log (1 - d) ≤ d := by
        by_cases hd1' : d = 1
        · simp [hd1']
        · have hd_le1 : d ≤ 1 := by dsimp [d]; linarith
          have h1md_pos : 0 < 1 - d := sub_pos.mpr (lt_of_le_of_ne hd_le1 hd1')
          have hlog_inv : Real.log ((1 - d)⁻¹) ≤ (1 - d)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr h1md_pos)
          have hmul := mul_le_mul_of_nonneg_left hlog_inv h1md_pos.le
          rw [mul_sub, mul_one, mul_inv_cancel₀ h1md_pos.ne', Real.log_inv] at hmul
          linarith
      linarith
  rw [abs_le]
  exact ⟨by linarith [Real.sqrt_nonneg h, hh0], by linarith⟩

private lemma prod_apply_eq_prod_pow_countCoord {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (z : Fin N → α) (f : α → ℝ) :
    ∏ j : Fin N, f (z j) = ∏ a : α, (f a) ^ (countCoord z a) := by
  classical
  induction N with
  | zero =>
    have h0 : ∀ a : α, countCoord z a = 0 := fun a => by
      simp [countCoord]
    simp [h0]
  | succ N ih =>
    rw [Fin.prod_univ_castSucc]
    have hinit : ∏ j : Fin N, f (z (Fin.castSucc j)) =
        ∏ a : α, (f a) ^ (countCoord (Fin.init z) a) := ih (Fin.init z)
    rw [hinit]
    have hsplit : ∀ a : α,
        countCoord z a = countCoord (Fin.init z) a + (if z (Fin.last N) = a then 1 else 0) := by
      intro a
      dsimp [countCoord]
      have hset :
          Finset.univ.filter (fun j : Fin (N + 1) => z j = a) =
            (Finset.univ.filter (fun j : Fin N => Fin.init z j = a)).map Fin.castSuccEmb ∪
            (if z (Fin.last N) = a then {Fin.last N} else ∅) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_map, Fin.coe_castSuccEmb]
        by_cases hj : j = Fin.last N
        · subst hj
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          by_cases hz : z (Fin.last N) = a
          · simp [hz]
          · simp [hz]
        · have hj_lt : j.1 < N :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hj (Fin.ext h))
          let j' : Fin N := ⟨j.1, hj_lt⟩
          have hj_eq : Fin.castSucc j' = j := Fin.ext rfl
          rw [← hj_eq, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and]
          constructor
          · intro hj'
            left
            refine ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            rw [Fin.init_def]
            exact hj'
          · rintro (⟨k', hk', hjk⟩ | hjmem)
            · have : k' = j' := Fin.castSucc_injective N hjk
              rw [← this]
              have hk'' := (Finset.mem_filter.mp hk').2
              rwa [Fin.init_def] at hk''
            · by_cases hz : z (Fin.last N) = a
              · simp only [hz, ↓reduceIte, Finset.mem_singleton] at hjmem
                have hj'_lt := j'.2
                exact absurd (congrArg Fin.val hjmem) (by simp; omega)
              · simp [hz] at hjmem
      rw [hset, Finset.card_union_of_disjoint, Finset.card_map]
      · by_cases hz : z (Fin.last N) = a <;> simp [hz]
      · rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj₁
        by_cases hz : z (Fin.last N) = a
        · simp only [hz, ↓reduceIte, Finset.mem_singleton] at hj₂
          have hj'_lt := j'.2
          exact absurd (congrArg Fin.val hj₂) (by simp; omega)
        · simp [hz] at hj₂
    have hrhs : ∏ a : α, (f a) ^ (countCoord z a) =
        (∏ a : α, (f a) ^ (countCoord (Fin.init z) a)) * f (z (Fin.last N)) := by
      have hterm : ∀ a : α, (f a) ^ (countCoord z a) =
          (f a) ^ (countCoord (Fin.init z) a) * (if a = z (Fin.last N) then f a else 1) := by
        intro a
        rw [hsplit a, pow_add]
        by_cases ha : z (Fin.last N) = a
        · simp only [ha, ↓reduceIte, pow_one]
        · have ha' : a ≠ z (Fin.last N) := Ne.symm ha
          simp only [ha, ha', ↓reduceIte, pow_zero, mul_one]
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 1
      simp
    exact hrhs.symm

private lemma prod_const_inv_pow {α : Type*} [Fintype α] (x : ℝ) (m : ℕ) :
    ((x ^ (Fintype.card α * m))⁻¹ : ℝ) = ∏ _u : α, (x ^ m)⁻¹ := by
  conv_rhs => rw [Finset.prod_const, Finset.card_univ, ← inv_pow, ← pow_mul, mul_comm, inv_pow]

private lemma cov_prob_chain {pmin pow_inv p_pi p_W cov_c zm_c : ℝ}
    (hpW : 0 < p_W) (hppi : 0 ≤ p_pi)
    (hpmin_le : pmin ≤ pow_inv * (p_pi / p_W))
    (hcov_lo : pow_inv ≤ cov_c * p_W)
    (hz_hi : p_pi ≤ zm_c⁻¹) (hcov_nn : 0 ≤ cov_c) :
    pmin ≤ cov_c / zm_c := by
  calc
    pmin ≤ pow_inv * (p_pi / p_W) := hpmin_le
    _ ≤ (cov_c * p_W) * (zm_c⁻¹ / p_W) :=
      mul_le_mul hcov_lo (div_le_div_of_nonneg_right hz_hi hpW.le)
        (div_nonneg hppi hpW.le) (mul_nonneg hcov_nn hpW.le)
    _ = cov_c / zm_c := by
      rw [div_eq_mul_inv, mul_assoc, mul_left_comm p_W zm_c⁻¹ p_W⁻¹,
        mul_inv_cancel₀ hpW.ne', mul_one, ← div_eq_mul_inv]

private lemma div_pmin_eq (a b x : ℝ) :
    (a + 1) / (b⁻¹ * (2 : ℝ) ^ (-x)) = b * (2 : ℝ) ^ x * (a + 1) := by
  rw [div_eq_mul_inv, mul_inv, inv_inv, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
  ring

private lemma M_of_bound_step {M_n Tn_card kN : ℕ} {W_card S_pow : ℝ}
    (hTn_pos : 0 < Tn_card) (hTn_le : (Tn_card : ℝ) ≤ W_card ^ kN)
    (hk_nn : 0 ≤ (kN : ℝ)) (hS_ge1 : 1 ≤ S_pow)
    (hM_ceil : (M_n : ℝ) ≤
      (Nat.ceil (S_pow * (Real.log (Tn_card : ℝ) + 1)) : ℝ)) :
    (M_n : ℝ) ≤ S_pow * ((kN : ℝ) * (Real.log W_card + 2) + 2) := by
  have hS_nn : 0 ≤ S_pow := le_trans zero_le_one hS_ge1
  have hTn1 : (1 : ℝ) ≤ (Tn_card : ℝ) := by exact_mod_cast hTn_pos
  have hlog_Tn_nn : 0 ≤ Real.log (Tn_card : ℝ) + 1 :=
    add_nonneg (Real.log_nonneg hTn1) zero_le_one
  have hlog_Tn : Real.log (Tn_card : ℝ) + 1 ≤ (kN : ℝ) * Real.log W_card + 1 := by
    have hlog1 := Real.log_le_log (Nat.cast_pos.mpr hTn_pos) hTn_le
    rw [Real.log_pow] at hlog1
    exact add_le_add hlog1 (le_refl 1)
  have hceil_le :
      (Nat.ceil (S_pow * (Real.log (Tn_card : ℝ) + 1)) : ℝ) ≤
        S_pow * (Real.log (Tn_card : ℝ) + 1) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hS_nn hlog_Tn_nn)).le
  have hlogW_le : (kN : ℝ) * Real.log W_card + 2 ≤
      (kN : ℝ) * (Real.log W_card + 2) + 2 := by
    have hmul : (kN : ℝ) * Real.log W_card ≤ (kN : ℝ) * (Real.log W_card + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hk_nn
    linarith
  calc
    (M_n : ℝ) ≤ S_pow * (Real.log (Tn_card : ℝ) + 1) + 1 := le_trans hM_ceil hceil_le
    _ ≤ S_pow * ((kN : ℝ) * Real.log W_card + 1) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left hlog_Tn hS_nn) (le_refl 1)
    _ ≤ S_pow * ((kN : ℝ) * Real.log W_card + 1) + S_pow * 1 :=
      add_le_add (le_refl _) (by rw [mul_one]; exact hS_ge1)
    _ = S_pow * ((kN : ℝ) * Real.log W_card + 2) := by ring
    _ ≤ S_pow * ((kN : ℝ) * (Real.log W_card + 2) + 2) :=
      mul_le_mul_of_nonneg_left hlogW_le hS_nn

private lemma total_bound_step {Total : ℕ} {tcard : ℝ}
    {M_sum kR W_card two_pow : ℝ} {W_n F_n : ℕ}
    (hTot_eq : (Total : ℝ) = M_sum)
    (hM_sum_le : M_sum ≤
      tcard * ((kR + 1) ^ (W_n * F_n) * two_pow * (kR * (Real.log W_card + 2) + 2)))
    (htcard_le : tcard ≤ (kR + 1) ^ W_n)
    (hk_nn : 0 ≤ kR) (hW_ge1 : 1 ≤ W_card) (htwo_nn : 0 ≤ two_pow) :
    (Total : ℝ) ≤ (kR * (Real.log W_card + 2) + 2) ^ (W_n * (F_n + 1) + 1) * two_pow := by
  have hkp1_le : kR + 1 ≤ kR * (Real.log W_card + 2) + 2 := by
    have hmul : kR * 1 ≤ kR * (Real.log W_card + 2) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg hW_ge1]) hk_nn
    linarith
  have hkp1_nn : 0 ≤ kR + 1 := add_nonneg hk_nn zero_le_one
  have hbase_nn : 0 ≤ kR * (Real.log W_card + 2) + 2 := le_trans hkp1_nn hkp1_le
  have h_each_nn : 0 ≤ (kR + 1) ^ (W_n * F_n) * two_pow * (kR * (Real.log W_card + 2) + 2) :=
    mul_nonneg (mul_nonneg (pow_nonneg hkp1_nn _) htwo_nn) hbase_nn
  calc
    (Total : ℝ) = M_sum := hTot_eq
    _ ≤ tcard * ((kR + 1) ^ (W_n * F_n) * two_pow * (kR * (Real.log W_card + 2) + 2)) :=
      hM_sum_le
    _ ≤ (kR + 1) ^ W_n *
          ((kR + 1) ^ (W_n * F_n) * two_pow * (kR * (Real.log W_card + 2) + 2)) :=
      mul_le_mul_of_nonneg_right htcard_le h_each_nn
    _ = (kR + 1) ^ (W_n * (F_n + 1)) * (kR * (Real.log W_card + 2) + 2) * two_pow := by
      have hpow : (kR + 1) ^ W_n * (kR + 1) ^ (W_n * F_n) = (kR + 1) ^ (W_n * (F_n + 1)) := by
        rw [← pow_add, Nat.mul_add, Nat.mul_one, add_comm W_n]
      rw [← hpow]
      ring
    _ ≤ (kR * (Real.log W_card + 2) + 2) ^ (W_n * (F_n + 1)) *
          (kR * (Real.log W_card + 2) + 2) * two_pow :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hkp1_nn hkp1_le _) hbase_nn) htwo_nn
    _ = (kR * (Real.log W_card + 2) + 2) ^ (W_n * (F_n + 1) + 1) * two_pow := by
      rw [pow_succ]

private lemma sum_block_decoder_eq (T : LossTable) (kN bN kbN : ℕ)
    (e_kb : Fin kN × Fin bN ≃ Fin kbN)
    (dec_step : Fin kN → (Fin bN → Fin T.Q) → Fin bN → Simplex T.A T.hA)
    (u : Fin kbN → Fin T.X) (q : Fin kbN → Fin T.Q) :
    (∑ p : Fin kbN, ∑ a : Fin T.A,
      (let jp := e_kb.symm p; dec_step jp.1 (fun i' => q (e_kb (jp.1, i'))) jp.2).probs a *
        (T.c (u p) (q p) a : ℝ)) =
    ∑ j : Fin kN, ∑ i : Fin bN, ∑ a : Fin T.A,
      (dec_step j (fun i' => q (e_kb (j, i'))) i).probs a *
        (T.c (u (e_kb (j, i))) (q (e_kb (j, i))) a : ℝ) := by
  have h1 :
      (∑ p : Fin kbN, ∑ a : Fin T.A,
        (let jp := e_kb.symm p; dec_step jp.1 (fun i' => q (e_kb (jp.1, i'))) jp.2).probs a *
          (T.c (u p) (q p) a : ℝ)) =
      ∑ ji : Fin kN × Fin bN, ∑ a : Fin T.A,
        (dec_step ji.1 (fun i' => q (e_kb (ji.1, i'))) ji.2).probs a *
          (T.c (u (e_kb ji)) (q (e_kb ji)) a : ℝ) := by
    refine Fintype.sum_equiv e_kb.symm _ _ (fun p => ?_)
    dsimp only
    rw [e_kb.apply_symm_apply]
  rw [h1]
  exact Fintype.sum_prod_type _

private lemma hasLCoverSize_of_block_cover (T : LossTable) (b k : ℕ+) (D : ℚ)
    (hb1 : b = 1) {F_sub : Type*}
    (Types_ne : Finset (Word T.X b.1 → ℕ))
    (TypeSet : (Word T.X b.1 → ℕ) → Finset (Fin k.1 → Word T.X b.1))
    (hTypeSet : ∀ n x, x ∈ TypeSet n ↔ ∀ u, countCoord x u = n u)
    (hTypes_mem : ∀ x : Fin k.1 → Word T.X b.1,
      (fun w => countCoord x w) ∈ Types_ne)
    (M_of : { n // n ∈ Types_ne } → ℕ)
    (cs_of : ∀ n, Fin (M_of n) → (Fin k.1 → F_sub))
    (cost_of : F_sub → Word T.X b.1 → ℝ)
    (hcs_of : ∀ n (x : Fin k.1 → Word T.X b.1), x ∈ TypeSet n.1 →
      ∃ m : Fin (M_of n), ∑ j : Fin k.1, cost_of (cs_of n m j) (x j) ≤
        (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)))
    (dec_of : F_sub → JDecoder T b.1)
    (hdec_of : ∀ y u q,
      (∑ i : Fin b.1, ∑ a : Fin T.A,
        (dec_of y q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ cost_of y u)
    {Total : ℕ} (hTotal_pos : 1 ≤ Total)
    (e_cov : Fin Total ≃ Σ n : { n // n ∈ Types_ne }, Fin (M_of n)) :
    HasLCoverSize T k D Total := by
  classical
  have hb_eq1 : b.1 = 1 := by rw [hb1, pnat_one_val]
  refine ⟨hTotal_pos, ?_⟩
  let block1 : Word T.X k.1 → (Fin k.1 → Word T.X b.1) := fun u j _ => u j
  let coverL : Fin Total → Finset (Word T.X k.1) := fun idx =>
    Finset.univ.filter (fun u =>
      block1 u ∈ TypeSet (e_cov idx).1.1 ∧
      ∑ j : Fin k.1, cost_of (cs_of (e_cov idx).1 (e_cov idx).2 j) (block1 u j) ≤
        (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)))
  refine ⟨coverL, ?_, ?_⟩
  · intro u
    let x : Fin k.1 → Word T.X b.1 := block1 u
    let n_u : Word T.X b.1 → ℕ := fun w => countCoord x w
    have hx_in_Tn : x ∈ TypeSet n_u := (hTypeSet n_u x).mpr (fun _ => rfl)
    have hn_ne : n_u ∈ Types_ne := hTypes_mem x
    obtain ⟨m, hm⟩ := hcs_of ⟨n_u, hn_ne⟩ x hx_in_Tn
    refine ⟨e_cov.symm ⟨⟨n_u, hn_ne⟩, m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [e_cov.apply_symm_apply]
    exact ⟨hx_in_Tn, hm⟩
  · intro idx
    let n := (e_cov idx).1
    let m := (e_cov idx).2
    let decL : LDecoder T k.1 := fun j q0 =>
      dec_of (cs_of n m j) (fun _ => q0) ⟨0, b.2⟩
    refine ⟨decL, fun u hu q => ?_⟩
    have hu_cost : ∑ j : Fin k.1, cost_of (cs_of n m j) (block1 u j) ≤
        (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) :=
      (Finset.mem_filter.mp hu).2.2
    have hfin_b_eq : ∀ i : Fin b.1, i = ⟨0, b.2⟩ := fun i =>
      Fin.ext (by have hi : i.1 < 1 := hb_eq1 ▸ i.2; change i.1 = 0; omega)
    have hstep : ∀ j : Fin k.1,
        ∑ a : Fin T.A, (decL j (q j)).probs a * (T.c (u j) (q j) a : ℝ) ≤
          cost_of (cs_of n m j) (block1 u j) := by
      intro j
      have h1 := hdec_of (cs_of n m j) (block1 u j) (fun _ => q j)
      rw [Finset.sum_eq_single ⟨0, b.2⟩] at h1
      · exact h1
      · intro i _ hi; exact (hi (hfin_b_eq i)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    calc
      ∑ j : Fin k.1, ∑ a : Fin T.A, (decL j (q j)).probs a * (T.c (u j) (q j) a : ℝ)
          ≤ ∑ j : Fin k.1, cost_of (cs_of n m j) (block1 u j) :=
              Finset.sum_le_sum (fun j _ => hstep j)
      _ ≤ (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := hu_cost
      _ = (k.1 : ℝ) * (D : ℝ) := by rw [hb_eq1, Nat.cast_one, one_mul]

private lemma hasJCoverSize_of_block_cover (T : LossTable) (b k : ℕ+) (D : ℚ) {F_sub : Type*}
    (Types_ne : Finset (Word T.X b.1 → ℕ))
    (TypeSet : (Word T.X b.1 → ℕ) → Finset (Fin k.1 → Word T.X b.1))
    (hTypeSet : ∀ n x, x ∈ TypeSet n ↔ ∀ u, countCoord x u = n u)
    (hTypes_mem : ∀ x : Fin k.1 → Word T.X b.1,
      (fun w => countCoord x w) ∈ Types_ne)
    (M_of : { n // n ∈ Types_ne } → ℕ)
    (cs_of : ∀ n, Fin (M_of n) → (Fin k.1 → F_sub))
    (cost_of : F_sub → Word T.X b.1 → ℝ)
    (hcs_of : ∀ n (x : Fin k.1 → Word T.X b.1), x ∈ TypeSet n.1 →
      ∃ m : Fin (M_of n), ∑ j : Fin k.1, cost_of (cs_of n m j) (x j) ≤
        (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)))
    (dec_of : F_sub → JDecoder T b.1)
    (hdec_of : ∀ y u q,
      (∑ i : Fin b.1, ∑ a : Fin T.A,
        (dec_of y q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ cost_of y u)
    {Total : ℕ} (hTotal_pos : 1 ≤ Total)
    (e_cov : Fin Total ≃ Σ n : { n // n ∈ Types_ne }, Fin (M_of n)) :
    HasJCoverSize T (k * b) D Total := by
  classical
  refine ⟨hTotal_pos, ?_⟩
  let e_kb : Fin k.1 × Fin b.1 ≃ Fin (k * b).1 :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_prod, Fintype.card_fin, pnat_mul_val])
  let block : Word T.X (k * b).1 → (Fin k.1 → Word T.X b.1) :=
    fun u j i => u (e_kb (j, i))
  let cover : Fin Total → Finset (Word T.X (k * b).1) := fun idx =>
    Finset.univ.filter (fun u =>
      block u ∈ TypeSet (e_cov idx).1.1 ∧
      ∑ j : Fin k.1, cost_of (cs_of (e_cov idx).1 (e_cov idx).2 j) (block u j) ≤
        (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)))
  refine ⟨cover, ?_, ?_⟩
  · intro u
    let x : Fin k.1 → Word T.X b.1 := block u
    let n_u : Word T.X b.1 → ℕ := fun w => countCoord x w
    have hx_in_Tn : x ∈ TypeSet n_u := (hTypeSet n_u x).mpr (fun _ => rfl)
    have hn_ne : n_u ∈ Types_ne := hTypes_mem x
    obtain ⟨m, hm⟩ := hcs_of ⟨n_u, hn_ne⟩ x hx_in_Tn
    refine ⟨e_cov.symm ⟨⟨n_u, hn_ne⟩, m⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [e_cov.apply_symm_apply]
    exact ⟨hx_in_Tn, hm⟩
  · intro idx
    let n := (e_cov idx).1
    let m := (e_cov idx).2
    let dec : JDecoder T (k * b).1 := fun q p =>
      let jp := e_kb.symm p
      dec_of (cs_of n m jp.1) (fun i' => q (e_kb (jp.1, i'))) jp.2
    refine ⟨dec, fun u hu q => ?_⟩
    have hu_cost : ∑ j : Fin k.1, cost_of (cs_of n m j) (block u j) ≤
        (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) :=
      (Finset.mem_filter.mp hu).2.2
    have hsum_eq :
        ∑ p : Fin (k * b).1, ∑ a : Fin T.A, (dec q p).probs a * (T.c (u p) (q p) a : ℝ) =
          ∑ j : Fin k.1, ∑ i : Fin b.1, ∑ a : Fin T.A,
            (dec_of (cs_of n m j) (fun i' => q (e_kb (j, i'))) i).probs a *
              (T.c (block u j i) (q (e_kb (j, i))) a : ℝ) := by
      dsimp only [dec, block]
      exact sum_block_decoder_eq T k.1 b.1 (k * b).1 e_kb (fun j => dec_of (cs_of n m j)) u q
    rw [hsum_eq]
    calc
      ∑ j : Fin k.1, ∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec_of (cs_of n m j) (fun i' => q (e_kb (j, i'))) i).probs a *
            (T.c (block u j i) (q (e_kb (j, i))) a : ℝ)
          ≤ ∑ j : Fin k.1, cost_of (cs_of n m j) (block u j) :=
            Finset.sum_le_sum (fun j _ => hdec_of (cs_of n m j) (block u j) _)
      _ ≤ (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := hu_cost
      _ = ((k * b).1 : ℝ) * (D : ℝ) := by rw [pnat_mul_val, Nat.cast_mul]; ring

private lemma bddBelow_K_J_rate (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) :
    BddBelow (Set.range (fun b' : ℕ+ => log2 (K_J T b' D hD0 : ℝ) / (b'.1 : ℝ))) :=
  ⟨0, by
    rintro _ ⟨b', rfl⟩
    exact div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one T b' D hD0))
      (Nat.cast_nonneg _)⟩

private lemma bddBelow_K_L_rate (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) :
    BddBelow (Set.range (fun b' : ℕ+ => log2 (K_L T b' D hD0 : ℝ) / (b'.1 : ℝ))) :=
  ⟨0, by
    rintro _ ⟨b', rfl⟩
    exact div_nonneg (log2_nonneg (by exact_mod_cast K_L_ge_one T b' D hD0))
      (Nat.cast_nonneg _)⟩

private lemma final_J_rate_step (T : LossTable) (b k : ℕ+) (D : ℚ) (hD0 : 0 ≤ D)
    {Total : ℕ} {ε : ℝ} (hJ_cov : HasJCoverSize T (k * b) D Total)
    (hlogTotal_le : log2 (Total : ℝ) / ((k.1 : ℝ) * (b.1 : ℝ)) ≤ R_b T b D / (b.1 : ℝ) + ε) :
    R_J T D hD0 ≤ R_b T b D / (b.1 : ℝ) + ε := by
  have h1 := ciInf_le (bddBelow_K_J_rate T D hD0) (k * b)
  have hK_le : (K_J T (k * b) D hD0 : ℝ) ≤ (Total : ℝ) :=
    Nat.cast_le.mpr (K_J_le_of_hasJCoverSize hJ_cov)
  have hK_pos : (0 : ℝ) < (K_J T (k * b) D hD0 : ℝ) :=
    Nat.cast_pos.mpr (K_J_ge_one T (k * b) D hD0)
  have hlogK := div_le_div_of_nonneg_right (log2_le_log2 hK_pos hK_le)
    (Nat.cast_nonneg ((k * b).1))
  have hkbR : ((k * b).1 : ℝ) = (k.1 : ℝ) * (b.1 : ℝ) := by rw [pnat_mul_val, Nat.cast_mul]
  rw [hkbR] at h1 hlogK
  exact le_trans h1 (le_trans hlogK hlogTotal_le)

private lemma final_L_rate_step (T : LossTable) (b k : ℕ+) (D : ℚ) (hD0 : 0 ≤ D)
    (hb1 : b = 1) {Total : ℕ} {ε : ℝ} (hL_cov : HasLCoverSize T k D Total)
    (hlogTotal_le : log2 (Total : ℝ) / ((k.1 : ℝ) * (b.1 : ℝ)) ≤ R_b T b D / (b.1 : ℝ) + ε) :
    R_L T D hD0 ≤ R_b T 1 D + ε := by
  have h1 := ciInf_le (bddBelow_K_L_rate T D hD0) k
  have hK_le : (K_L T k D hD0 : ℝ) ≤ (Total : ℝ) :=
    Nat.cast_le.mpr (K_L_le_of_hasLCoverSize (hD := hD0) hL_cov)
  have hK_pos : (0 : ℝ) < (K_L T k D hD0 : ℝ) :=
    Nat.cast_pos.mpr (K_L_ge_one T k D hD0)
  have hlogK := div_le_div_of_nonneg_right (log2_le_log2 hK_pos hK_le) (Nat.cast_nonneg k.1)
  have hlogTotal_1 : log2 (Total : ℝ) / (k.1 : ℝ) ≤ R_b T 1 D + ε := by
    have hb_eq1 : b.1 = 1 := by rw [hb1, pnat_one_val]
    have hRb_eq : R_b T b D = R_b T 1 D := congrArg (fun x => R_b T x D) hb1
    rw [hb_eq1, Nat.cast_one, mul_one, div_one, hRb_eq] at hlogTotal_le
    exact hlogTotal_le
  exact le_trans h1 (le_trans hlogK hlogTotal_1)

/-- Method of types achievability for positive budgets:
    `R_J(T, D) ≤ R_b(T, b, D) / b` for every `b : ℕ+`, and `R_L(T, D) ≤ R_b(T, 1, D)`. -/
theorem method_of_types_achievability (T : LossTable) (b : ℕ+) (D : ℚ) (hD0 : 0 ≤ D)
    (hD_pos : 0 < D) :
    R_J T D hD0 ≤ R_b T b D / (b.1 : ℝ) ∧
    (b = 1 → R_L T D hD0 ≤ R_b T 1 D) := by
  classical
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have h_eps : ∀ ε : ℝ, 0 < ε →
      R_J T D hD0 ≤ R_b T b D / (b.1 : ℝ) + ε ∧
      (b = 1 → R_L T D hD0 ≤ R_b T 1 D + ε) := by
    intro ε hε
    -- Choose `δ > 0` with `3 * δ < D` so `R_b T b (D - 2*δ) ≤ R_b T b D + (b * ε) / 3`
    have hlogX_nn : 0 ≤ log2 (T.X : ℝ) := log2_nonneg (by exact_mod_cast T.hX)
    obtain ⟨δ, hδ_pos, hδ3, hR_cont⟩ : ∃ δ : ℚ,
        0 < δ ∧ 3 * δ < D ∧ R_b T b (D - 2 * δ) ≤ R_b T b D + ((b.1 : ℝ) * ε) / 3 := by
      let n_δ : ℕ := Nat.ceil (12 * (b.1 : ℝ) * log2 (T.X : ℝ) / ((b.1 : ℝ) * ε)) + 1
      let δ : ℚ := D / ((n_δ : ℚ) + 4)
      have hn_pos : (0 : ℚ) < (n_δ : ℚ) + 4 := by positivity
      have hδ_pos : 0 < δ := div_pos hD_pos hn_pos
      have hδ3 : 3 * δ < D := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ hn_pos]
        have h1 : (1 : ℚ) ≤ (n_δ : ℚ) := by exact_mod_cast Nat.succ_pos _
        nlinarith
      have hR_cont : R_b T b (D - 2 * δ) ≤ R_b T b D + ((b.1 : ℝ) * ε) / 3 := by
        have hD2_pos : 0 < D - 2 * δ := by linarith
        have h1 := R_b_continuous_pos T b (D₂ := D) hD2_pos (by linarith)
        have hD2_ge : (D : ℝ) / 2 ≤ ((D - 2 * δ : ℚ) : ℝ) := by
          dsimp [δ]
          push_cast
          have hn1 : (4 : ℝ) ≤ (n_δ : ℝ) + 4 := by linarith
          have hn_posR : 0 < (n_δ : ℝ) + 4 := by linarith
          have h2d : 2 * ((D : ℝ) / ((n_δ : ℝ) + 4)) ≤ (D : ℝ) / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ hn_posR (by norm_num)]
            calc
              2 * (D : ℝ) * 2 = (D : ℝ) * 4 := by ring
              _ ≤ (D : ℝ) * ((n_δ : ℝ) + 4) :=
                mul_le_mul_of_nonneg_left hn1 (Rat.cast_nonneg.mpr hD0)
          linarith
        have hdiff_eq : (D : ℝ) - ((D - 2 * δ : ℚ) : ℝ) = 2 * (δ : ℝ) := by push_cast; ring
        rw [hdiff_eq] at h1
        have hslack_le :
            ((b.1 : ℝ) * log2 (T.X : ℝ) / ((D - 2 * δ : ℚ) : ℝ)) * (2 * (δ : ℝ)) ≤
              ((b.1 : ℝ) * ε) / 3 := by
          have hD_posR : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD_pos
          have hD2_posR : (0 : ℝ) < ((D - 2 * δ : ℚ) : ℝ) := Rat.cast_pos.mpr hD2_pos
          have hinv_le : 1 / ((D - 2 * δ : ℚ) : ℝ) ≤ 2 / (D : ℝ) := by
            rw [div_le_div_iff₀ hD2_posR hD_posR]
            linarith
          have hnum_nn : 0 ≤ (b.1 : ℝ) * log2 (T.X : ℝ) * (2 * (δ : ℝ)) :=
            mul_nonneg (mul_nonneg hb_pos.le hlogX_nn)
                (mul_nonneg zero_le_two (Rat.cast_nonneg.mpr hδ_pos.le))
          calc
            ((b.1 : ℝ) * log2 (T.X : ℝ) / ((D - 2 * δ : ℚ) : ℝ)) * (2 * (δ : ℝ))
                = (b.1 : ℝ) * log2 (T.X : ℝ) * (2 * (δ : ℝ)) * (1 / ((D - 2 * δ : ℚ) : ℝ)) := by
                  ring
            _ ≤ (b.1 : ℝ) * log2 (T.X : ℝ) * (2 * (δ : ℝ)) * (2 / (D : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv_le hnum_nn
            _ = 4 * (b.1 : ℝ) * log2 (T.X : ℝ) / ((n_δ : ℝ) + 4) := by
                dsimp [δ]
                push_cast
                field [hD_posR.ne']
            _ ≤ ((b.1 : ℝ) * ε) / 3 := by
                have hbe_pos : 0 < (b.1 : ℝ) * ε := mul_pos hb_pos hε
                have hn_ge : 12 * (b.1 : ℝ) * log2 (T.X : ℝ) / ((b.1 : ℝ) * ε) ≤ (n_δ : ℝ) + 4 := by
                  have hc := Nat.le_ceil (12 * (b.1 : ℝ) * log2 (T.X : ℝ) / ((b.1 : ℝ) * ε))
                  have hn_eq : (n_δ : ℝ) =
                      (Nat.ceil (12 * (b.1 : ℝ) * log2 (T.X : ℝ) / ((b.1 : ℝ) * ε)) : ℝ) + 1 := by
                    dsimp [n_δ]; push_cast; rfl
                  linarith
                rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n_δ : ℝ) + 4) (by norm_num)]
                rw [div_le_iff₀ hbe_pos] at hn_ge
                linarith
        linarith
      exact ⟨δ, hδ_pos, hδ3, hR_cont⟩
    -- Finite net `F` of `upperVectorSet T b` at scale `b * δ`
    obtain ⟨F, hF_up, hF_spike, hF_net⟩ :=
      exists_finite_upperVector_net T b (mul_pos hb_pos (Rat.cast_pos.mpr hδ_pos))
    let F_sub := { l : Word T.X b.1 → ℝ // l ∈ F }
    let u0_word : Word T.X b.1 := (word_nonempty T b).some
    let y_default : F_sub := ⟨fun v => if v = u0_word then (0 : ℝ) else (b.1 : ℝ), hF_spike u0_word⟩
    have : Nonempty (Word T.X b.1) := word_nonempty T b
    have : Nonempty F_sub := ⟨y_default⟩
    let W_card : ℝ := (Fintype.card (Word T.X b.1) : ℝ)
    let F_card : ℝ := (Fintype.card F_sub : ℝ)
    have hW_pos : 0 < W_card := by
      have := word_nonempty T b
      exact Nat.cast_pos.mpr Fintype.card_pos
    -- Choose `k : ℕ+` large enough for rounding error and polynomial overhead
    let C_ent : ℝ := 2 * W_card * F_card / Real.log 2
    have hCent_pos : 0 < C_ent := div_pos (by positivity) log_two_pos
    -- Need `3 * C_ent * √(F_card / k) ≤ (b * ε) / 3` and `F_card / k ≤ 1`
    let k_round : ℕ := Nat.ceil (max F_card (81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2)) + 1
    let Exp_poly : ℕ := Fintype.card (Word T.X b.1) * (Fintype.card F_sub + 1) + 1
    let A_lin : ℝ := Real.log W_card + 2
    have hAlin_nn : 0 ≤ A_lin := by
      have h1 : 1 ≤ W_card := by
        dsimp [W_card]
        exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Word T.X b.1))
      linarith [Real.log_nonneg h1]
    obtain ⟨k, hk_posR, hFk_le1, hround_err, h_k_log_div⟩ :
        ∃ k : ℕ+,
          (0 : ℝ) < (k.1 : ℝ) ∧
          F_card / (k.1 : ℝ) ≤ 1 ∧
          3 * C_ent * Real.sqrt (F_card / (k.1 : ℝ)) ≤ ((b.1 : ℝ) * ε) / 3 ∧
          log2 ((k.1 : ℝ) * A_lin + 2) / (k.1 : ℝ) ≤ ((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ)) := by
      let M_lin : ℝ := 2 * (A_lin + 2) / ((((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ))) * Real.log 2)
      let k_nat : ℕ := max k_round (Nat.ceil (M_lin ^ 2) + 1)
      have hk_pos : 0 < k_nat := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
      let k : ℕ+ := ⟨k_nat, hk_pos⟩
      have hk_ge_round : (k_round : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast le_max_left _ _
      have h_k_log_div : log2 ((k.1 : ℝ) * A_lin + 2) / (k.1 : ℝ) ≤
          ((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ)) := by
        have hM_lt_sqrt : M_lin < Real.sqrt (k.1 : ℝ) := by
          refine Real.lt_sqrt_of_sq_lt ?_
          have h1 : (Nat.ceil (M_lin ^ 2) + 1 : ℕ) ≤ k.1 := le_max_right _ _
          have h1R : (Nat.ceil (M_lin ^ 2) : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast h1
          linarith [Nat.le_ceil (M_lin ^ 2)]
        have hn_ge1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk_pos
        have hsqrt_pos : 0 < Real.sqrt (k.1 : ℝ) := Real.sqrt_pos.mpr (by linarith)
        have harg_pos : 0 < (k.1 : ℝ) * A_lin + 2 := by
          linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k.1) hAlin_nn]
        have hlog_sqrt : Real.log ((k.1 : ℝ) * A_lin + 2) ≤
            2 * Real.sqrt ((k.1 : ℝ) * A_lin + 2) := by
          have hsq : Real.log ((k.1 : ℝ) * A_lin + 2) =
              2 * Real.log (Real.sqrt ((k.1 : ℝ) * A_lin + 2)) := by
            conv_lhs => rw [← Real.mul_self_sqrt harg_pos.le]
            rw [Real.log_mul (Real.sqrt_pos.mpr harg_pos).ne' (Real.sqrt_pos.mpr harg_pos).ne']
            ring
          have hle : Real.log (Real.sqrt ((k.1 : ℝ) * A_lin + 2)) ≤
              Real.sqrt ((k.1 : ℝ) * A_lin + 2) :=
            le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr harg_pos)) (by linarith)
          linarith
        have hsqrt_bound :
            Real.sqrt ((k.1 : ℝ) * A_lin + 2) ≤ Real.sqrt (k.1 : ℝ) * (A_lin + 2) := by
          have h1 : (k.1 : ℝ) * A_lin + 2 ≤ (k.1 : ℝ) * (A_lin + 2) ^ 2 := by
            have h2_le : (2 : ℝ) ≤ (k.1 : ℝ) * 2 := le_mul_of_one_le_left (by norm_num) hn_ge1
            have hsq : A_lin + 2 ≤ (A_lin + 2) ^ 2 := by nlinarith
            calc
              (k.1 : ℝ) * A_lin + 2 ≤ (k.1 : ℝ) * A_lin + (k.1 : ℝ) * 2 := by linarith
              _ = (k.1 : ℝ) * (A_lin + 2) := by ring
              _ ≤ (k.1 : ℝ) * (A_lin + 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
          calc
            Real.sqrt ((k.1 : ℝ) * A_lin + 2) ≤ Real.sqrt ((k.1 : ℝ) * (A_lin + 2) ^ 2) :=
              Real.sqrt_le_sqrt h1
            _ = Real.sqrt (k.1 : ℝ) * (A_lin + 2) := by
              rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)]
        have hdiv_sqrt : Real.sqrt (k.1 : ℝ) / (k.1 : ℝ) = 1 / Real.sqrt (k.1 : ℝ) := by
          have hk_eq : (k.1 : ℝ) = Real.sqrt (k.1 : ℝ) * Real.sqrt (k.1 : ℝ) :=
            (Real.mul_self_sqrt (by positivity)).symm
          conv_lhs => arg 2; rw [hk_eq]
          field [hsqrt_pos.ne']
        have hε3_pos : 0 < ((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ)) := by positivity
        have hM_pos : 0 < M_lin :=
            div_pos (mul_pos zero_lt_two (by linarith)) (mul_pos hε3_pos log_two_pos)
        have hlog_div : Real.log ((k.1 : ℝ) * A_lin + 2) / (k.1 : ℝ) ≤
            (((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ))) * Real.log 2 := by
          calc
            Real.log ((k.1 : ℝ) * A_lin + 2) / (k.1 : ℝ)
                ≤ (2 * Real.sqrt ((k.1 : ℝ) * A_lin + 2)) / (k.1 : ℝ) :=
                  div_le_div_of_nonneg_right hlog_sqrt (by linarith)
            _ ≤ (2 * (Real.sqrt (k.1 : ℝ) * (A_lin + 2))) / (k.1 : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith) (by linarith)
            _ = 2 * (A_lin + 2) / Real.sqrt (k.1 : ℝ) := by
                  have heq :
                      2 * (Real.sqrt (k.1 : ℝ) * (A_lin + 2)) / (k.1 : ℝ) =
                        2 * (A_lin + 2) * (Real.sqrt (k.1 : ℝ) / (k.1 : ℝ)) := by ring
                  rw [heq, hdiv_sqrt]
                  ring
            _ ≤ 2 * (A_lin + 2) / M_lin :=
                div_le_div_of_nonneg_left (by linarith) hM_pos hM_lt_sqrt.le
            _ = (((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ))) * Real.log 2 := by
                  dsimp [M_lin]
                  have hden_ne : ((((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ))) * Real.log 2) ≠ 0 :=
                    (mul_pos hε3_pos log_two_pos).ne'
                  have hA2_ne : A_lin + 2 ≠ 0 := by linarith
                  field_simp [hden_ne, hA2_ne]
        unfold log2
        rw [div_div, div_le_iff₀ (mul_pos log_two_pos (by linarith : (0 : ℝ) < k.1))]
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < k.1)] at hlog_div
        linarith
      have hk_posR : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr k.2
      have hFk_le1 : F_card / (k.1 : ℝ) ≤ 1 := by
        have hceil : F_card ≤ (k.1 : ℝ) := by
          have h1 : F_card ≤ max F_card (81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2) :=
              le_max_left _ _
          have h2 : max F_card (81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2) ≤ (k_round : ℝ) := by
            dsimp [k_round]
            push_cast
            linarith [Nat.le_ceil (max F_card (81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2))]
          linarith
        exact (div_le_one hk_posR).mpr hceil
      have hround_err : 3 * C_ent * Real.sqrt (F_card / (k.1 : ℝ)) ≤ ((b.1 : ℝ) * ε) / 3 := by
        have hceil : 81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2 ≤ (k.1 : ℝ) := by
          have h1 : 81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2 ≤
              max F_card (81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2) := le_max_right _ _
          have h2 : max F_card (81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2) ≤ (k_round : ℝ) := by
            dsimp [k_round]
            push_cast
            linarith [Nat.le_ceil (max F_card (81 * C_ent ^ 2 * F_card / ((b.1 : ℝ) * ε) ^ 2))]
          linarith
        have hbe_pos : 0 < (b.1 : ℝ) * ε := mul_pos hb_pos hε
        have hsq_le : F_card / (k.1 : ℝ) ≤ (((b.1 : ℝ) * ε) / (9 * C_ent)) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ hk_posR (by positivity)]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((b.1 : ℝ) * ε) ^ 2)] at hceil
          nlinarith
        have hsqrt_le := Real.sqrt_le_sqrt hsq_le
        rw [Real.sqrt_sq (by positivity)] at hsqrt_le
        have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 3 * C_ent)
        have heq : 3 * C_ent * (((b.1 : ℝ) * ε) / (9 * C_ent)) = ((b.1 : ℝ) * ε) / 3 := by
          field_simp [hCent_pos.ne']
          ring
        linarith
      exact ⟨k, hk_posR, hFk_le1, hround_err, h_k_log_div⟩
    -- For every input type `n` of length `k`, cover `TypeSet n`
    let Types := (Finset.univ : Finset (Word T.X b.1)).piAntidiag k.1
    let TypeSet : (Word T.X b.1 → ℕ) → Finset (Fin k.1 → Word T.X b.1) := fun n =>
      Finset.univ.filter (fun x => ∀ u : Word T.X b.1, countCoord x u = n u)
    have h_cover_type : ∀ n ∈ Types, (TypeSet n).Nonempty →
        ∃ (M : ℕ) (_hM1 : 1 ≤ M)
          (_hM_le : M ≤
              Nat.ceil (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub) *
            (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) *
            (Real.log ((TypeSet n).card : ℝ) + 1))),
          ∃ cs : Fin M → (Fin k.1 → F_sub),
            ∀ x ∈ TypeSet n, ∃ m : Fin M,
              ∑ j : Fin k.1, (cs m j).1 (x j) ≤ (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := by
      intro n hn hTn_ne
      have hn_sum : ∑ u : Word T.X b.1, n u = k.1 := (Finset.mem_piAntidiag.mp hn).1
      let P : Word T.X b.1 → ℝ := fun u => (n u : ℝ) / (k.1 : ℝ)
      have hP_prob : IsProbDist P := by
        refine ⟨fun u => div_nonneg (Nat.cast_nonneg _) hk_posR.le, ?_⟩
        dsimp [P]
        rw [← Finset.sum_div]
        have hsumR : (∑ u : Word T.X b.1, (n u : ℝ)) = (k.1 : ℝ) := by exact_mod_cast hn_sum
        rw [hsumR, div_self hk_posR.ne']
      obtain ⟨WStar, hWStar, hW_cost, hW_info⟩ :=
        exists_finite_channel_le_R_b T b hD_pos hδ_pos hδ3 F hF_up hF_spike hF_net hP_prob
      -- Round `n u * WStar u y` into integer matrix `c u y`
      have hex_round : ∀ u : Word T.X b.1, ∃ c_u : F_sub → ℕ,
          (∑ y : F_sub, c_u y = n u) ∧
          (∀ y : F_sub, |(c_u y : ℝ) - (n u : ℝ) * WStar u y| ≤ F_card) ∧
          (∑ y : F_sub, (c_u y : ℝ) * y.1 u ≤ (n u : ℝ) * ∑ y : F_sub, WStar u y * y.1 u) := by
        intro u
        let c₀ : F_sub → ℕ := fun y => Nat.floor ((n u : ℝ) * WStar u y)
        have hc0_le : ∀ y : F_sub, (c₀ y : ℝ) ≤ (n u : ℝ) * WStar u y := fun y =>
          Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ((hWStar u).1 y))
        have hsum_c0_le : ∑ y : F_sub, c₀ y ≤ n u := by
          have hR : (∑ y : F_sub, (c₀ y : ℝ)) ≤ (n u : ℝ) := by
            calc
              ∑ y : F_sub, (c₀ y : ℝ) ≤ ∑ y : F_sub, (n u : ℝ) * WStar u y :=
                Finset.sum_le_sum (fun y _ => hc0_le y)
              _ = (n u : ℝ) := by rw [← Finset.mul_sum, (hWStar u).2, mul_one]
          exact_mod_cast hR
        let rem : ℕ := n u - ∑ y : F_sub, c₀ y
        have hrem_le_F : (rem : ℝ) ≤ F_card := by
          have h1 : ∀ y : F_sub, (n u : ℝ) * WStar u y - (c₀ y : ℝ) ≤ 1 := fun y => by
            have := Nat.lt_floor_add_one ((n u : ℝ) * WStar u y)
            linarith
          have hsum_diff : (rem : ℝ) = ∑ y : F_sub, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) := by
            dsimp [rem]
            rw [Nat.cast_sub hsum_c0_le, Finset.sum_sub_distrib, ← Finset.mul_sum, (hWStar u).2,
                mul_one]
            simp
          rw [hsum_diff]
          calc
            ∑ y : F_sub, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) ≤ ∑ _y : F_sub, (1 : ℝ) :=
              Finset.sum_le_sum (fun y _ => h1 y)
            _ = F_card := by simp [F_card]
        by_cases hrem0 : rem = 0
        · refine ⟨c₀, by omega, fun y => ?_, ?_⟩
          · have hdiff_nn : 0 ≤ (n u : ℝ) * WStar u y - (c₀ y : ℝ) := sub_nonneg.mpr (hc0_le y)
            have hdiff_le1 : (n u : ℝ) * WStar u y - (c₀ y : ℝ) ≤ 1 := by
              linarith [Nat.lt_floor_add_one ((n u : ℝ) * WStar u y)]
            have h1_le_F : (1 : ℝ) ≤ F_card := by
              dsimp [F_card]
              exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := F_sub))
            rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
            exact le_trans hdiff_le1 h1_le_F
          · rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun y _ => ?_)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hc0_le y) ((hF_up y.1 y.2).1 u)
        · let S_pos : Finset F_sub :=
            Finset.univ.filter (fun y => (c₀ y : ℝ) < (n u : ℝ) * WStar u y)
          have hS_ne : S_pos.Nonempty := by
            by_contra hno
            rw [Finset.not_nonempty_iff_eq_empty] at hno
            have hall : ∀ y : F_sub, (n u : ℝ) * WStar u y ≤ (c₀ y : ℝ) := by
              intro y
              by_contra hlt
              push Not at hlt
              have hm : y ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩
              rw [hno] at hm
              exact Finset.notMem_empty y hm
            have hsum_ge : (n u : ℝ) ≤ ∑ y : F_sub, (c₀ y : ℝ) := by
              calc
                (n u : ℝ) = ∑ y : F_sub, (n u : ℝ) * WStar u y := by
                  rw [← Finset.mul_sum, (hWStar u).2, mul_one]
                _ ≤ ∑ y : F_sub, (c₀ y : ℝ) := Finset.sum_le_sum (fun y _ => hall y)
            have hsum_ge_nat : n u ≤ ∑ y : F_sub, c₀ y := by exact_mod_cast hsum_ge
            omega
          obtain ⟨y_min, _hymin_mem, hymin_eq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun y => y.1 u)
          let c_u : F_sub → ℕ := fun y => if y = y_min then c₀ y + rem else c₀ y
          refine ⟨c_u, ?_, ?_, ?_⟩
          · dsimp [c_u]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y_min)]
            have hsum_c0 := Finset.add_sum_erase Finset.univ c₀ (Finset.mem_univ y_min)
            have hrest : ∑ y ∈ Finset.univ.erase y_min, (if y = y_min then c₀ y + rem else c₀ y) =
                ∑ y ∈ Finset.univ.erase y_min, c₀ y :=
              Finset.sum_congr rfl (fun y hy => by simp [(Finset.mem_erase.mp hy).1])
            simp only [↓reduceIte, hrest]
            dsimp [rem]
            omega
          · intro y
            by_cases hy : y = y_min
            · rw [hy]
              dsimp [c_u]
              simp only [↓reduceIte, Nat.cast_add]
              have hdiff_lo : -F_card ≤ (c₀ y_min : ℝ) + (rem : ℝ) - (n u : ℝ) * WStar u y_min := by
                have h1 : (n u : ℝ) * WStar u y_min - (c₀ y_min : ℝ) ≤ 1 := by
                  linarith [Nat.lt_floor_add_one ((n u : ℝ) * WStar u y_min)]
                have h1_le_F : (1 : ℝ) ≤ F_card := by
                  dsimp [F_card]
                  exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := F_sub))
                linarith
              have hdiff_hi : (c₀ y_min : ℝ) + (rem : ℝ) - (n u : ℝ) * WStar u y_min ≤ F_card := by
                linarith [hc0_le y_min]
              exact abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩
            · dsimp [c_u]
              simp only [hy, ↓reduceIte]
              have hdiff_nn : 0 ≤ (n u : ℝ) * WStar u y - (c₀ y : ℝ) := sub_nonneg.mpr (hc0_le y)
              have hdiff_le1 : (n u : ℝ) * WStar u y - (c₀ y : ℝ) ≤ 1 := by
                linarith [Nat.lt_floor_add_one ((n u : ℝ) * WStar u y)]
              have h1_le_F : (1 : ℝ) ≤ F_card := by
                dsimp [F_card]
                exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := F_sub))
              rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
              exact le_trans hdiff_le1 h1_le_F
          · have hrem_cost :
                (rem : ℝ) * y_min.1 u ≤
                  ∑ y : F_sub, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) * y.1 u := by
              have hrem_eq : (rem : ℝ) = ∑ y ∈ S_pos, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) := by
                have hsum_all : (rem : ℝ) = ∑ y : F_sub, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) := by
                  dsimp [rem]
                  rw [Nat.cast_sub hsum_c0_le, Finset.sum_sub_distrib, ← Finset.mul_sum,
                      (hWStar u).2, mul_one]
                  simp
                rw [hsum_all]
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) (fun y _ hy => ?_)
                have hle : (n u : ℝ) * WStar u y ≤ (c₀ y : ℝ) := by
                  by_contra hlt
                  exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, not_le.mp hlt⟩)
                linarith [hc0_le y]
              rw [hrem_eq, Finset.sum_mul]
              calc
                ∑ y ∈ S_pos, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) * y_min.1 u
                    ≤ ∑ y ∈ S_pos, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) * y.1 u := by
                      refine Finset.sum_le_sum (fun y hy =>
                          mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hc0_le y)))
                      rw [← hymin_eq]
                      exact Finset.inf'_le (fun y' => y'.1 u) hy
                _ ≤ ∑ y : F_sub, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) * y.1 u := by
                      refine Finset.sum_le_univ_sum_of_nonneg (fun y => ?_)
                      exact mul_nonneg (sub_nonneg.mpr (hc0_le y)) ((hF_up y.1 y.2).1 u)
            calc
              ∑ y : F_sub, (c_u y : ℝ) * y.1 u
                  = (∑ y : F_sub, (c₀ y : ℝ) * y.1 u) + (rem : ℝ) * y_min.1 u := by
                    rw [← Finset.add_sum_erase Finset.univ (fun y =>
                        (c_u y : ℝ) * y.1 u) (Finset.mem_univ y_min)]
                    rw [← Finset.add_sum_erase Finset.univ (fun y =>
                        (c₀ y : ℝ) * y.1 u) (Finset.mem_univ y_min)]
                    have hrest : ∑ y ∈ Finset.univ.erase y_min, (c_u y : ℝ) * y.1 u =
                        ∑ y ∈ Finset.univ.erase y_min, (c₀ y : ℝ) * y.1 u :=
                      Finset.sum_congr rfl (fun y hy => by simp [c_u, (Finset.mem_erase.mp hy).1])
                    dsimp [c_u]
                    rw [hrest]
                    simp only [↓reduceIte, Nat.cast_add, add_mul]
                    ring
              _ ≤ (∑ y : F_sub, (c₀ y : ℝ) * y.1 u) +
                    ∑ y : F_sub, ((n u : ℝ) * WStar u y - (c₀ y : ℝ)) * y.1 u := by linarith
              _ = ∑ y : F_sub, ((n u : ℝ) * WStar u y) * y.1 u := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl (fun y _ => by ring)
              _ = (n u : ℝ) * ∑ y : F_sub, WStar u y * y.1 u := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun y _ => by ring)
      let c : Word T.X b.1 → F_sub → ℕ := fun u => Classical.choose (hex_round u)
      have hc_sum : ∀ u, ∑ y : F_sub, c u y = n u := fun u =>
          (Classical.choose_spec (hex_round u)).1
      have hc_diff : ∀ u y, |(c u y : ℝ) - (n u : ℝ) * WStar u y| ≤ F_card :=
        fun u => (Classical.choose_spec (hex_round u)).2.1
      have hc_cost : ∀ u, ∑ y : F_sub, (c u y : ℝ) * y.1 u ≤ (n u : ℝ) * ∑ y : F_sub, WStar u y *
          y.1 u :=
        fun u => (Classical.choose_spec (hex_round u)).2.2
      let m : F_sub → ℕ := fun y => ∑ u : Word T.X b.1, c u y
      have hm_sum : ∑ y : F_sub, m y = k.1 := by
        dsimp [m]
        rw [Finset.sum_comm]
        calc
          ∑ u : Word T.X b.1, ∑ y : F_sub, c u y = ∑ u : Word T.X b.1, n u :=
            Finset.sum_congr rfl (fun u _ => hc_sum u)
          _ = k.1 := hn_sum
      let W_round : Word T.X b.1 → F_sub → ℝ := fun u y =>
        if n u = 0 then (if y = y_default then 1 else 0) else (c u y : ℝ) / (n u : ℝ)
      have hWr_prob : ∀ u, IsProbDist (W_round u) := by
        intro u
        by_cases hnu : n u = 0
        · refine ⟨fun y => by dsimp [W_round]; simp only [hnu, ↓reduceIte]; split_ifs <;> norm_num,
            ?_⟩
          have heq : ∑ y : F_sub, W_round u y = ∑ y : F_sub,
              (if y = y_default then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun y _ => by dsimp [W_round]; simp only [hnu, ↓reduceIte])
          rw [heq]; simp
        · have hnu_pos : (0 : ℝ) < (n u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnu)
          refine ⟨fun y => by dsimp [W_round]; simp only [hnu, ↓reduceIte]; positivity, ?_⟩
          dsimp [W_round]
          simp only [hnu, ↓reduceIte]
          rw [← Finset.sum_div]
          have hsumR : (∑ y : F_sub, (c u y : ℝ)) = (n u : ℝ) := by exact_mod_cast hc_sum u
          rw [hsumR, div_self hnu_pos.ne']
      let π_r : F_sub → ℝ := fun y => ∑ u : Word T.X b.1, P u * W_round u y
      let π_s : F_sub → ℝ := fun y => ∑ u : Word T.X b.1, P u * WStar u y
      have hPW_eq : ∀ u y, P u * W_round u y = (c u y : ℝ) / (k.1 : ℝ) := by
        intro u y
        by_cases hnu : n u = 0
        · have hcu0 : c u y = 0 := by
            have hle := Finset.single_le_sum
              (f := fun y' => c u y') (fun y' _ => Nat.zero_le (c u y')) (Finset.mem_univ y)
            rw [hc_sum u, hnu] at hle
            omega
          simp [P, hnu, hcu0]
        · dsimp [P, W_round]
          simp only [hnu, ↓reduceIte]
          have hnu_ne : (n u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnu
          field_simp [hnu_ne]
      have hπ_r_eq : ∀ y : F_sub, π_r y = (m y : ℝ) / (k.1 : ℝ) := by
        intro y
        dsimp [π_r, m]
        calc
          ∑ u : Word T.X b.1, P u * W_round u y
              = ∑ u : Word T.X b.1, (c u y : ℝ) / (k.1 : ℝ) :=
                Finset.sum_congr rfl (fun u _ => hPW_eq u y)
          _ = (∑ u : Word T.X b.1, (c u y : ℝ)) / (k.1 : ℝ) := by rw [← Finset.sum_div]
          _ = (m y : ℝ) / (k.1 : ℝ) := by
                congr 1
                dsimp [m]
                push_cast
                rfl
      have hπ_r_prob : IsProbDist π_r := by
        refine ⟨fun y => Finset.sum_nonneg
          (fun u _ => mul_nonneg (hP_prob.1 u) ((hWr_prob u).1 y)), ?_⟩
        dsimp [π_r]
        rw [Finset.sum_comm]
        calc
          ∑ u : Word T.X b.1, ∑ y : F_sub, P u * W_round u y
              = ∑ u : Word T.X b.1, P u * 1 :=
                Finset.sum_congr rfl (fun u _ => by rw [← Finset.mul_sum, (hWr_prob u).2])
          _ = 1 := by simpa using hP_prob.2
      have hπ_s_prob : IsProbDist π_s := by
        refine ⟨fun y => Finset.sum_nonneg
          (fun u _ => mul_nonneg (hP_prob.1 u) ((hWStar u).1 y)), ?_⟩
        dsimp [π_s]
        rw [Finset.sum_comm]
        calc
          ∑ u : Word T.X b.1, ∑ y : F_sub, P u * WStar u y
              = ∑ u : Word T.X b.1, P u * 1 :=
                Finset.sum_congr rfl (fun u _ => by rw [← Finset.mul_sum, (hWStar u).2])
          _ = 1 := by simpa using hP_prob.2
      have hI_round_diff : mutualInfo P W_round ≤ mutualInfo P WStar + ((b.1 : ℝ) * ε) / 3 := by
        have hjoint_diff : ∀ u y, |P u * W_round u y - P u * WStar u y| ≤ F_card / (k.1 : ℝ) := by
          intro u y
          have hPS_eq : P u * WStar u y = ((n u : ℝ) * WStar u y) / (k.1 : ℝ) := by
            dsimp [P]; ring
          rw [hPW_eq u y, hPS_eq, ← sub_div, abs_div, abs_of_pos hk_posR]
          exact div_le_div_of_nonneg_right (hc_diff u y) hk_posR.le
        have hπ_diff : ∀ y, |π_r y - π_s y| ≤ W_card * (F_card / (k.1 : ℝ)) := by
          intro y
          dsimp [π_r, π_s]
          rw [← Finset.sum_sub_distrib]
          calc
            |∑ u : Word T.X b.1, (P u * W_round u y - P u * WStar u y)|
                ≤ ∑ u : Word T.X b.1, |P u * W_round u y - P u * WStar u y| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u : Word T.X b.1, (F_card / (k.1 : ℝ)) :=
                  Finset.sum_le_sum (fun u _ => hjoint_diff u y)
            _ = W_card * (F_card / (k.1 : ℝ)) := by simp [W_card]
        rw [mutualInfo_eq_sub hP_prob hWr_prob, mutualInfo_eq_sub hP_prob hWStar]
        have hI_joint_eq : ∀ (W : Word T.X b.1 → F_sub → ℝ), (∀ u, IsProbDist (W u)) →
            shannonEntropy (fun y => ∑ u, P u * W u y) - ∑ u, P u * shannonEntropy (W u) =
              shannonEntropy (fun y => ∑ u, P u * W u y) + shannonEntropy P -
                (-∑ u : Word T.X b.1, ∑ y : F_sub, (P u * W u y) * log2 (P u * W u y)) := by
          intro W hW
          have hsub_u : ∑ u : Word T.X b.1, P u * shannonEntropy (W u) =
              (-∑ u : Word T.X b.1, ∑ y : F_sub,
                (P u * W u y) * log2 (P u * W u y)) - shannonEntropy P := by
            have hpt_u : ∀ u : Word T.X b.1, P u * shannonEntropy (W u) =
                (-∑ y : F_sub, (P u * W u y) * log2 (P u * W u y)) + P u * log2 (P u) := by
              intro u
              by_cases hpu : P u = 0
              · simp [hpu]
              · have hpu_pos : 0 < P u := lt_of_le_of_ne (hP_prob.1 u) (Ne.symm hpu)
                rw [shannonEntropy_eq_neg_sum]
                have hinner : ∑ y : F_sub, (P u * W u y) * log2 (P u * W u y) =
                    P u * log2 (P u) + P u * ∑ y : F_sub, W u y * log2 (W u y) := by
                  have hterm : ∀ y : F_sub, (P u * W u y) * log2 (P u * W u y) =
                      (P u * log2 (P u)) * W u y + P u * (W u y * log2 (W u y)) := by
                    intro y
                    by_cases hwy : W u y = 0
                    · simp [hwy]
                    · have hwy_pos : 0 < W u y := lt_of_le_of_ne ((hW u).1 y) (Ne.symm hwy)
                      unfold log2
                      rw [Real.log_mul hpu_pos.ne' hwy_pos.ne']
                      ring
                  simp_rw [hterm]
                  rw [Finset.sum_add_distrib]
                  have hs1 : ∑ y : F_sub, (P u * log2 (P u)) * W u y = P u * log2 (P u) := by
                    rw [← Finset.mul_sum, (hW u).2, mul_one]
                  have hs2 : ∑ y : F_sub, P u * (W u y * log2 (W u y)) =
                      P u * ∑ y : F_sub, W u y * log2 (W u y) :=
                    (Finset.mul_sum _ _ _).symm
                  rw [hs1, hs2]
                linarith
            simp_rw [hpt_u]
            rw [Finset.sum_add_distrib, shannonEntropy_eq_neg_sum, Finset.sum_neg_distrib]
            ring
          rw [hsub_u]
          ring
        rw [hI_joint_eq W_round hWr_prob, hI_joint_eq WStar hWStar]
        have hW1 : 1 ≤ W_card := by
          dsimp [W_card]
          exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Word T.X b.1))
        have hsqrtW_le : Real.sqrt W_card ≤ W_card := by
          refine Real.sqrt_le_iff.mpr ⟨hW_pos.le, ?_⟩
          nlinarith
        have hπ_ent_diff :
            |shannonEntropy π_r - shannonEntropy π_s| ≤
              (3 * W_card * F_card / Real.log 2) * Real.sqrt (F_card / (k.1 : ℝ)) := by
          rw [shannonEntropy_eq_neg_sum, shannonEntropy_eq_neg_sum]
          let hπ_b : ℝ := min 1 (W_card * (F_card / (k.1 : ℝ)))
          have hhπ0 : 0 ≤ hπ_b := le_min zero_le_one (by positivity)
          have hhπ1 : hπ_b ≤ 1 := min_le_left _ _
          have hsqrt_b : hπ_b ≤ Real.sqrt hπ_b := by
            have hs : Real.sqrt hπ_b ≤ 1 := Real.sqrt_le_one.mpr hhπ1
            calc
              hπ_b = Real.sqrt hπ_b * Real.sqrt hπ_b := (Real.mul_self_sqrt hhπ0).symm
              _ ≤ 1 * Real.sqrt hπ_b := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
              _ = Real.sqrt hπ_b := one_mul _
          have hsqrt_b_le : Real.sqrt hπ_b ≤ W_card * Real.sqrt (F_card / (k.1 : ℝ)) := by
            calc
              Real.sqrt hπ_b ≤ Real.sqrt (W_card * (F_card / (k.1 : ℝ))) :=
                Real.sqrt_le_sqrt (min_le_right _ _)
              _ = Real.sqrt W_card * Real.sqrt (F_card / (k.1 : ℝ)) := Real.sqrt_mul hW_pos.le _
              _ ≤ W_card * Real.sqrt (F_card / (k.1 : ℝ)) :=
                mul_le_mul_of_nonneg_right hsqrtW_le (Real.sqrt_nonneg _)
          have hpt : ∀ y : F_sub,
              |π_r y * Real.log (π_r y) - π_s y * Real.log (π_s y)| ≤
                3 * W_card * Real.sqrt (F_card / (k.1 : ℝ)) := by
            intro y
            have hdiff_b : |π_r y - π_s y| ≤ hπ_b := by
              refine le_min ?_ (hπ_diff y)
              rw [abs_le]
              constructor <;> linarith [hπ_r_prob.1 y, isProbDist_le_one hπ_r_prob y,
                hπ_s_prob.1 y, isProbDist_le_one hπ_s_prob y]
            have hm := mul_log_diff_le (hπ_r_prob.1 y) (isProbDist_le_one hπ_r_prob y)
              (hπ_s_prob.1 y) (isProbDist_le_one hπ_s_prob y) hhπ0 hhπ1 hdiff_b
            linarith
          have hsum_eq : (-∑ y : F_sub, π_r y * log2 (π_r y)) -
              (-∑ y : F_sub, π_s y * log2 (π_s y)) =
              (∑ y : F_sub, (π_s y * Real.log (π_s y) - π_r y * Real.log (π_r y))) /
                Real.log 2 := by
            unfold log2
            simp_rw [← mul_div_assoc, ← Finset.sum_div]
            have h_sub :
                ∑ y : F_sub, (π_s y * Real.log (π_s y) - π_r y * Real.log (π_r y)) =
                  (∑ y : F_sub, π_s y * Real.log (π_s y)) -
                    (∑ y : F_sub, π_r y * Real.log (π_r y)) := by
              rw [Finset.sum_sub_distrib]
            rw [h_sub]
            ring
          rw [hsum_eq, abs_div, abs_of_pos log_two_pos, div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ log_two_pos.le
          calc
            |∑ y : F_sub, (π_s y * Real.log (π_s y) - π_r y * Real.log (π_r y))|
                ≤ ∑ y : F_sub, |π_s y * Real.log (π_s y) - π_r y * Real.log (π_r y)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ = ∑ y : F_sub, |π_r y * Real.log (π_r y) - π_s y * Real.log (π_s y)| :=
                  Finset.sum_congr rfl (fun y _ => abs_sub_comm _ _)
            _ ≤ ∑ _y : F_sub, (3 * W_card * Real.sqrt (F_card / (k.1 : ℝ))) :=
                  Finset.sum_le_sum (fun y _ => hpt y)
            _ = 3 * W_card * F_card * Real.sqrt (F_card / (k.1 : ℝ)) := by
                  simp [F_card]; ring
        have hjoint_ent_diff :
            |(-∑ u : Word T.X b.1, ∑ y : F_sub, (P u * W_round u y) * log2 (P u * W_round u y)) -
              (-∑ u : Word T.X b.1, ∑ y : F_sub, (P u * WStar u y) * log2 (P u * WStar u y))| ≤
              (3 * W_card * F_card / Real.log 2) * Real.sqrt (F_card / (k.1 : ℝ)) := by
          let hj_b : ℝ := F_card / (k.1 : ℝ)
          have hhj0 : 0 ≤ hj_b := by positivity
          have hsqrt_j : hj_b ≤ Real.sqrt hj_b := by
            have hs : Real.sqrt hj_b ≤ 1 := Real.sqrt_le_one.mpr hFk_le1
            calc
              hj_b = Real.sqrt hj_b * Real.sqrt hj_b := (Real.mul_self_sqrt hhj0).symm
              _ ≤ 1 * Real.sqrt hj_b := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
              _ = Real.sqrt hj_b := one_mul _
          have hpt : ∀ u : Word T.X b.1, ∀ y : F_sub,
              |(P u * W_round u y) * Real.log (P u * W_round u y) -
                (P u * WStar u y) * Real.log (P u * WStar u y)| ≤
                3 * Real.sqrt (F_card / (k.1 : ℝ)) := by
            intro u y
            have hm := mul_log_diff_le
              (mul_nonneg (hP_prob.1 u) ((hWr_prob u).1 y))
              (le_trans (mul_le_mul_of_nonneg_right (isProbDist_le_one hP_prob u)
                ((hWr_prob u).1 y)) (by linarith [isProbDist_le_one (hWr_prob u) y]))
              (mul_nonneg (hP_prob.1 u) ((hWStar u).1 y))
              (le_trans (mul_le_mul_of_nonneg_right (isProbDist_le_one hP_prob u)
                ((hWStar u).1 y)) (by linarith [isProbDist_le_one (hWStar u) y]))
              hhj0 hFk_le1 (hjoint_diff u y)
            linarith
          have hsum_eq :
              (-∑ u : Word T.X b.1, ∑ y : F_sub, (P u * W_round u y) * log2 (P u * W_round u y)) -
                (-∑ u : Word T.X b.1, ∑ y : F_sub, (P u * WStar u y) * log2 (P u * WStar u y)) =
              (∑ u : Word T.X b.1, ∑ y : F_sub,
                ((P u * WStar u y) * Real.log (P u * WStar u y) -
                  (P u * W_round u y) * Real.log (P u * W_round u y))) / Real.log 2 := by
            unfold log2
            simp_rw [← mul_div_assoc, ← Finset.sum_div]
            have h_sub :
                ∑ u : Word T.X b.1, ∑ y : F_sub,
                  ((P u * WStar u y) * Real.log (P u * WStar u y) -
                    (P u * W_round u y) * Real.log (P u * W_round u y)) =
                (∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * WStar u y) * Real.log (P u * WStar u y)) -
                (∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * W_round u y) * Real.log (P u * W_round u y)) := by
              simp_rw [Finset.sum_sub_distrib]
            rw [h_sub]
            ring
          rw [hsum_eq, abs_div, abs_of_pos log_two_pos, div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ log_two_pos.le
          calc
            |∑ u : Word T.X b.1, ∑ y : F_sub,
                ((P u * WStar u y) * Real.log (P u * WStar u y) -
                  (P u * W_round u y) * Real.log (P u * W_round u y))|
                ≤ ∑ u : Word T.X b.1, |∑ y : F_sub,
                    ((P u * WStar u y) * Real.log (P u * WStar u y) -
                      (P u * W_round u y) * Real.log (P u * W_round u y))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ u : Word T.X b.1, ∑ y : F_sub,
                    |(P u * WStar u y) * Real.log (P u * WStar u y) -
                      (P u * W_round u y) * Real.log (P u * W_round u y)| :=
                  Finset.sum_le_sum (fun u _ => Finset.abs_sum_le_sum_abs _ _)
            _ = ∑ u : Word T.X b.1, ∑ y : F_sub,
                    |(P u * W_round u y) * Real.log (P u * W_round u y) -
                      (P u * WStar u y) * Real.log (P u * WStar u y)| :=
                  Finset.sum_congr rfl (fun u _ =>
                    Finset.sum_congr rfl (fun y _ => abs_sub_comm _ _))
            _ ≤ ∑ _u : Word T.X b.1, ∑ _y : F_sub, (3 * Real.sqrt (F_card / (k.1 : ℝ))) :=
                  Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun y _ => hpt u y))
            _ = 3 * W_card * F_card * Real.sqrt (F_card / (k.1 : ℝ)) := by
                  simp [W_card, F_card]; ring
        have htot :
            |(shannonEntropy π_r + shannonEntropy P -
                (-∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * W_round u y) * log2 (P u * W_round u y))) -
             (shannonEntropy π_s + shannonEntropy P -
                (-∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * WStar u y) * log2 (P u * WStar u y)))| ≤
              3 * C_ent * Real.sqrt (F_card / (k.1 : ℝ)) := by
          have hsub :
              (shannonEntropy π_r + shannonEntropy P -
                (-∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * W_round u y) * log2 (P u * W_round u y))) -
              (shannonEntropy π_s + shannonEntropy P -
                (-∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * WStar u y) * log2 (P u * WStar u y))) =
              (shannonEntropy π_r - shannonEntropy π_s) -
              ((-∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * W_round u y) * log2 (P u * W_round u y)) -
               (-∑ u : Word T.X b.1, ∑ y : F_sub,
                  (P u * WStar u y) * log2 (P u * WStar u y))) := by ring
          rw [hsub]
          have htri := abs_sub
            (shannonEntropy π_r - shannonEntropy π_s)
            ((-∑ u : Word T.X b.1, ∑ y : F_sub, (P u * W_round u y) * log2 (P u * W_round u y)) -
             (-∑ u : Word T.X b.1, ∑ y : F_sub, (P u * WStar u y) * log2 (P u * WStar u y)))
          have hsum_c :
              (3 * W_card * F_card / Real.log 2) * Real.sqrt (F_card / (k.1 : ℝ)) +
              (3 * W_card * F_card / Real.log 2) * Real.sqrt (F_card / (k.1 : ℝ)) =
              3 * C_ent * Real.sqrt (F_card / (k.1 : ℝ)) := by
            dsimp [C_ent]; ring
          linarith [htri, hπ_ent_diff, hjoint_ent_diff]
        have hle_abs := le_trans (le_abs_self _) htot
        linarith [hle_abs, hround_err]
      have hI_wr_bound : mutualInfo P W_round ≤ R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3) := by
        linarith [hI_round_diff, hW_info, hR_cont]
      -- Now run greedy covering over type `Z_m`
      let Z_m : Finset (Fin k.1 → F_sub) :=
        Finset.univ.filter (fun z => ∀ y : F_sub, countCoord z y = m y)
      have hZm_card : Z_m.card = Nat.multinomial Finset.univ m :=
        card_hasCount_eq_multinomial m hm_sum
      have hZm_pos : 0 < Z_m.card := by
        rw [hZm_card]
        have hm := Nat.multinomial_spec Finset.univ m
        rw [hm_sum] at hm
        by_contra h0
        have hmult0 : Nat.multinomial Finset.univ m = 0 := by omega
        rw [hmult0, mul_zero] at hm
        exact absurd hm.symm (Nat.factorial_pos k.1).ne'
      let π : (Fin k.1 → F_sub) → ℝ := fun z => if z ∈ Z_m then (Z_m.card : ℝ)⁻¹ else 0
      have hπ : IsProbDist π := by
        refine ⟨fun z => by dsimp [π]; split_ifs <;> positivity, ?_⟩
        dsimp [π]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        have hZmR : (Z_m.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hZm_pos.ne'
        simp [hZmR]
      let covers : (Fin k.1 → F_sub) → (Fin k.1 → Word T.X b.1) → Prop := fun z x =>
        ∀ u : Word T.X b.1, ∀ y : F_sub, countCoord (fun j => (x j, z j)) (u, y) = c u y
      have h_cov_cost : ∀ z x, covers z x →
          ∑ j : Fin k.1, (z j).1 (x j) ≤ (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := by
        intro z x hcov
        have hsum_pair :
            ∑ j : Fin k.1, (z j).1 (x j) =
              ∑ p : Word T.X b.1 × F_sub, (countCoord (fun j => (x j, z j)) p : ℝ) * p.2.1 p.1 := by
          calc
            ∑ j : Fin k.1, (z j).1 (x j)
                = ∑ j : Fin k.1, ∑ p : Word T.X b.1 × F_sub,
                    (if (x j, z j) = p then p.2.1 p.1 else 0) := by
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  rw [Finset.sum_eq_single (x j, z j)]
                  · simp
                  · intro p _ hp
                    simp [hp.symm]
                  · intro hm
                    exact (hm (Finset.mem_univ _)).elim
            _ = ∑ p : Word T.X b.1 × F_sub, ∑ j : Fin k.1,
                    (if (x j, z j) = p then p.2.1 p.1 else 0) := Finset.sum_comm
            _ = ∑ p : Word T.X b.1 × F_sub,
                    (countCoord (fun j => (x j, z j)) p : ℝ) * p.2.1 p.1 := by
                  refine Finset.sum_congr rfl (fun p _ => ?_)
                  have hcnt : (countCoord (fun j => (x j, z j)) p : ℝ) =
                      ∑ j : Fin k.1, if (x j, z j) = p then (1 : ℝ) else 0 := by
                    rw [countCoord, Finset.card_filter, Nat.cast_sum]
                    refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
                  rw [hcnt, Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
        rw [hsum_pair, Fintype.sum_prod_type]
        calc
          ∑ u : Word T.X b.1, ∑ y : F_sub,
              (countCoord (fun j => (x j, z j)) (u, y) : ℝ) * y.1 u
              = ∑ u : Word T.X b.1, ∑ y : F_sub, (c u y : ℝ) * y.1 u := by
                refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun y _ => ?_))
                rw [hcov u y]
          _ ≤ ∑ u : Word T.X b.1, (n u : ℝ) * ∑ y : F_sub, WStar u y * y.1 u :=
                Finset.sum_le_sum (fun u _ => hc_cost u)
          _ = (k.1 : ℝ) * ∑ u : Word T.X b.1, P u * ∑ y : F_sub, WStar u y * y.1 u := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun u _ => ?_)
                dsimp [P]
                rw [← mul_assoc, mul_div_cancel₀ _ hk_posR.ne']
          _ ≤ (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := mul_le_mul_of_nonneg_left hW_cost hk_posR.le
      let p_min : ℝ :=
        (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub))⁻¹ *
          (2 : ℝ) ^ (-(k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3)))
      have hp_min_pos : 0 < p_min := by
        dsimp [p_min]
        exact mul_pos (inv_pos.mpr (pow_pos (by linarith) _)) (Real.rpow_pos_of_pos (by norm_num) _)
      have hp_min_le1 : p_min ≤ 1 := by
        have h1 : (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        have hexp_np : -(k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3)) ≤ 0 := by
          have hRnn : 0 ≤ R_b T b D := R_b_nonneg T b D hD0
          have hεnn : 0 ≤ 2 * (((b.1 : ℝ) * ε) / 3) := by positivity
          nlinarith
        have h2 : (2 : ℝ) ^ (-(k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) ≤ 1 := by
          have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_np
          simpa using hle
        exact le_trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num) _))
          (by linarith)
      have h_cov_prob : ∀ x ∈ TypeSet n, p_min ≤ ∑ z : Fin k.1 →
          F_sub, if covers z x then π z else 0 := by
        intro x hx
        have hx_cnt : ∀ u : Word T.X b.1, countCoord x u = n u := (Finset.mem_filter.mp hx).2
        let Cov_x : Finset (Fin k.1 → F_sub) := Finset.univ.filter (fun z => covers z x)
        have hcov_in_Zm : ∀ z, covers z x → z ∈ Z_m := by
          intro z hcov
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ?_⟩
          calc
            countCoord z y = ∑ j : Fin k.1, if z j = y then 1 else 0 := by
                  rw [countCoord, Finset.card_filter]
            _ = ∑ j : Fin k.1, ∑ u : Word T.X b.1, if (x j, z j) = (u, y) then 1 else 0 := by
                  refine Finset.sum_congr rfl (fun j _ => ?_)
                  by_cases hy : z j = y
                  · simp [hy]
                  · simp [hy]
            _ = ∑ u : Word T.X b.1, countCoord (fun j => (x j, z j)) (u, y) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun u _ => by rw [countCoord, Finset.card_filter])
            _ = ∑ u : Word T.X b.1, c u y := Finset.sum_congr rfl (fun u _ => hcov u y)
            _ = m y := rfl
        have hsum_cov_eq :
            (∑ z : Fin k.1 → F_sub, if covers z x then π z else 0) =
              (Cov_x.card : ℝ) / (Z_m.card : ℝ) := by
          have hsub :
              (∑ z : Fin k.1 → F_sub, if covers z x then π z else 0) =
                ∑ z ∈ Cov_x, (Z_m.card : ℝ)⁻¹ := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl (fun z hz => ?_)
            have hz_cov : covers z x := (Finset.mem_filter.mp hz).2
            simp [π, hcov_in_Zm z hz_cov]
          rw [hsub, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        have hCov_card : Cov_x.card = ∏ u : Word T.X b.1, Nat.multinomial Finset.univ (c u) := by
          let Fib (u : Word T.X b.1) := { j : Fin k.1 // x j = u }
          have hFib_card : ∀ u : Word T.X b.1, Fintype.card (Fib u) = n u := by
            intro u
            rw [Fintype.card_subtype]
            exact hx_cnt u
          let e_u : ∀ u : Word T.X b.1, Fin (n u) ≃ Fib u :=
            fun u => (Fintype.equivFinOfCardEq (hFib_card u)).symm
          let Type_u : ∀ u : Word T.X b.1, Finset (Fin (n u) → F_sub) := fun u =>
            Finset.univ.filter (fun z_u => ∀ y : F_sub, countCoord z_u y = c u y)
          have hbij : Cov_x.card = (Fintype.piFinset Type_u).card := by
            refine Finset.card_bij (fun z _ u i => z (e_u u i).1) ?_ ?_ ?_
            · intro z hz
              have hzcov : covers z x := (Finset.mem_filter.mp hz).2
              rw [Fintype.mem_piFinset]
              intro u
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y => ?_⟩
              have hcount_eq :
                  countCoord (fun i : Fin (n u) => z (e_u u i).1) y =
                    countCoord (fun j : Fin k.1 => (x j, z j)) (u, y) := by
                dsimp [countCoord]
                refine Finset.card_bij (fun i _ => (e_u u i).1) ?_ ?_ ?_
                · intro i hi
                  have hzi := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext (e_u u i).2 hzi⟩
                · intro i₁ _ i₂ _ heq
                  exact (e_u u).injective (Subtype.ext heq)
                · intro j hj
                  have hjp := (Finset.mem_filter.mp hj).2
                  have hjx : x j = u := congrArg Prod.fst hjp
                  have hjz : z j = y := congrArg Prod.snd hjp
                  refine ⟨(e_u u).symm ⟨j, hjx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · have hev : ((e_u u) ((e_u u).symm ⟨j, hjx⟩)).1 = j := by
                      rw [(e_u u).apply_symm_apply]
                    rw [hev, hjz]
                  · rw [(e_u u).apply_symm_apply]
              rw [hcount_eq, hzcov u y]
            · intro z₁ _ z₂ _ heq
              funext j
              let i := (e_u (x j)).symm ⟨j, rfl⟩
              have hij : (e_u (x j) i).1 = j := by dsimp [i]; rw [(e_u (x j)).apply_symm_apply]
              have hval := congrFun (congrFun heq (x j)) i
              simpa [hij] using hval
            · intro f hf
              rw [Fintype.mem_piFinset] at hf
              let z : Fin k.1 → F_sub := fun j => f (x j) ((e_u (x j)).symm ⟨j, rfl⟩)
              have hz_eval : ∀ u i, z (e_u u i).1 = f u i := by
                intro u i
                dsimp [z]
                generalize hj_eq : (e_u u i).1 = j
                have hxj : x j = u := hj_eq ▸ (e_u u i).2
                subst u
                have heq_fib : (⟨j, rfl⟩ : Fib (x j)) = e_u (x j) i := Subtype.ext hj_eq.symm
                rw [heq_fib, (e_u (x j)).symm_apply_apply]
              have hz_cov : covers z x := by
                intro u y
                have hcnt_f := (Finset.mem_filter.mp (hf u)).2 y
                have hcount_eq :
                    countCoord (fun j : Fin k.1 => (x j, z j)) (u, y) =
                      countCoord (f u) y := by
                  dsimp [countCoord]
                  symm
                  refine Finset.card_bij (fun i _ => (e_u u i).1) ?_ ?_ ?_
                  · intro i hi
                    have hfi := (Finset.mem_filter.mp hi).2
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rw [Prod.ext_iff]
                    exact ⟨(e_u u i).2, by rw [hz_eval u i]; exact hfi⟩
                  · intro i₁ _ i₂ _ heq
                    exact (e_u u).injective (Subtype.ext heq)
                  · intro j hj
                    have hjp := (Finset.mem_filter.mp hj).2
                    have hjx : x j = u := congrArg Prod.fst hjp
                    have hjz : z j = y := congrArg Prod.snd hjp
                    let i0 := (e_u u).symm ⟨j, hjx⟩
                    refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                    · have hev : (e_u u i0).1 = j := by dsimp [i0]; rw [(e_u u).apply_symm_apply]
                      rw [← hz_eval u i0, hev, hjz]
                    · dsimp [i0]; rw [(e_u u).apply_symm_apply]
                rw [hcount_eq, hcnt_f]
              exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_cov⟩,
                funext fun u => funext fun i => hz_eval u i⟩
          rw [hbij, Fintype.card_piFinset]
          refine Finset.prod_congr rfl (fun u _ => ?_)
          exact card_hasCount_eq_multinomial (c u) (hc_sum u)
        let p_W : ℝ := ∏ u : Word T.X b.1, ∏ y : F_sub, (W_round u y) ^ (c u y)
        let p_π : ℝ := ∏ y : F_sub, (π_r y) ^ (m y)
        have hp_π_eq : p_π = (2 : ℝ) ^ (-(k.1 : ℝ) * shannonEntropy π_r) := by
          have h1 := prod_prob_pow_eq_rpow_entropy k.2 m hm_sum
          have h2 : p_π = ∏ y : F_sub, ((m y : ℝ) / (k.1 : ℝ)) ^ (m y) :=
            Finset.prod_congr rfl (fun y _ => by rw [hπ_r_eq y])
          have h3 : (fun y : F_sub => (m y : ℝ) / (k.1 : ℝ)) = π_r :=
              funext (fun y => (hπ_r_eq y).symm)
          rw [h2, h1, h3]
        have hp_π_pos : 0 < p_π := by
          rw [hp_π_eq]
          exact Real.rpow_pos_of_pos (by norm_num) _
        have hp_W_eq : p_W =
            (2 : ℝ) ^ (-(k.1 : ℝ) * ∑ u : Word T.X b.1, P u * shannonEntropy (W_round u)) := by
          have hfactor : ∀ u : Word T.X b.1,
              (∏ y : F_sub, (W_round u y) ^ (c u y)) =
                (2 : ℝ) ^ (-(k.1 : ℝ) * (P u * shannonEntropy (W_round u))) := by
            intro u
            by_cases hnu : n u = 0
            · have hc0 : ∀ y, c u y = 0 := fun y => by
                have hle := Finset.single_le_sum
                  (f := fun y' => c u y') (fun y' _ => Nat.zero_le (c u y')) (Finset.mem_univ y)
                rw [hc_sum u, hnu] at hle; omega
              have hP0 : P u = 0 := by simp [P, hnu]
              simp [hc0, hP0]
            · have hnu_pos : 0 < n u := Nat.pos_of_ne_zero hnu
              have h1 := prod_prob_pow_eq_rpow_entropy hnu_pos (c u) (hc_sum u)
              have h2 : (fun y : F_sub => (c u y : ℝ) / (n u : ℝ)) = W_round u := by
                funext y
                dsimp [W_round]
                simp [hnu]
              rw [h2] at h1
              have hnu_eq : (n u : ℝ) = (k.1 : ℝ) * P u := by
                dsimp [P]; field_simp [hk_posR.ne']
              rw [h1, hnu_eq]
              congr 1
              ring
          have hprod_rpow : ∀ (s : Finset (Word T.X b.1)) (f : Word T.X b.1 → ℝ),
              (∏ u ∈ s, (2 : ℝ) ^ (f u)) = (2 : ℝ) ^ (∑ u ∈ s, f u) := by
            intro s f
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          calc
            p_W = ∏ u : Word T.X b.1, (2 : ℝ) ^ (-(k.1 : ℝ) * (P u * shannonEntropy (W_round u))) :=
                  Finset.prod_congr rfl (fun u _ => hfactor u)
            _ = (2 : ℝ) ^ (∑ u : Word T.X b.1, -(k.1 : ℝ) * (P u * shannonEntropy (W_round u))) :=
                  hprod_rpow Finset.univ _
            _ = (2 : ℝ) ^ (-(k.1 : ℝ) * ∑ u : Word T.X b.1, P u * shannonEntropy (W_round u)) := by
                  congr 1
                  rw [← Finset.mul_sum]
        have hp_W_pos : 0 < p_W := by
          rw [hp_W_eq]
          exact Real.rpow_pos_of_pos (by norm_num) _
        have hZm_bound : (Z_m.card : ℝ) * p_π ≤ 1 := by
          have hterm_eq : ∀ z ∈ Z_m, (∏ j : Fin k.1, π_r (z j)) = p_π := by
            intro z hz
            rw [prod_apply_eq_prod_pow_countCoord]
            refine Finset.prod_congr rfl (fun y _ => ?_)
            rw [(Finset.mem_filter.mp hz).2 y]
          calc
            (Z_m.card : ℝ) * p_π = ∑ z ∈ Z_m, (∏ j : Fin k.1, π_r (z j)) := by
                  rw [← nsmul_eq_mul, ← Finset.sum_const]
                  symm
                  exact Finset.sum_congr rfl hterm_eq
            _ ≤ ∑ z : Fin k.1 → F_sub, ∏ j : Fin k.1, π_r (z j) := by
                  refine Finset.sum_le_univ_sum_of_nonneg (fun z => ?_)
                  exact Finset.prod_nonneg (fun j _ => hπ_r_prob.1 (z j))
            _ = ∏ _j : Fin k.1, ∑ y : F_sub, π_r y := (Fintype.prod_sum (fun _j y => π_r y)).symm
            _ = 1 := by simp [hπ_r_prob.2]
        have hZinv_ge : p_π ≤ (Z_m.card : ℝ)⁻¹ := by
          have hZmR : (0 : ℝ) < (Z_m.card : ℝ) := Nat.cast_pos.mpr hZm_pos
          rw [← one_div, le_div_iff₀ hZmR, mul_comm]
          exact hZm_bound
        have hCov_lower :
            (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub))⁻¹ ≤
              (Cov_x.card : ℝ) * p_W := by
          have hsplit : (Cov_x.card : ℝ) * p_W =
              ∏ u : Word T.X b.1,
                ((Nat.multinomial Finset.univ (c u) : ℝ) * ∏ y : F_sub,
                    (W_round u y) ^ (c u y)) := by
            rw [hCov_card, Nat.cast_prod]
            dsimp [p_W]
            rw [← Finset.prod_mul_distrib]
          have hfactor_ge : ∀ u : Word T.X b.1,
              (((k.1 : ℝ) + 1) ^ Fintype.card F_sub)⁻¹ ≤
                (Nat.multinomial Finset.univ (c u) : ℝ) * ∏ y : F_sub, (W_round u y) ^ (c u y) := by
            intro u
            by_cases hnu : n u = 0
            · have hc0 : ∀ y, c u y = 0 := fun y => by
                have hle := Finset.single_le_sum
                  (f := fun y' => c u y') (fun y' _ => Nat.zero_le (c u y')) (Finset.mem_univ y)
                rw [hc_sum u, hnu] at hle; omega
              have hmult1 : Nat.multinomial Finset.univ (c u) = 1 := by
                rw [Nat.multinomial, hc_sum u, hnu, Nat.factorial_zero]
                have hprod1 : ∏ y : F_sub, Nat.factorial (c u y) = 1 :=
                  Finset.prod_eq_one (fun y _ => by rw [hc0 y]; rfl)
                rw [hprod1, Nat.div_one]
              rw [hmult1]
              have hpow1 : (∏ y : F_sub, (W_round u y) ^ (c u y)) = 1 :=
                Finset.prod_eq_one (fun y _ => by rw [hc0 y]; simp)
              rw [Nat.cast_one, hpow1, mul_one]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
            · have hnu_pos : 0 < n u := Nat.pos_of_ne_zero hnu
              have hlb := prob_type_lower_bound hnu_pos (c u) (hc_sum u)
              have hW_eq : (fun y : F_sub => (c u y : ℝ) / (n u : ℝ)) = W_round u := by
                funext y; dsimp [W_round]; simp [hnu]
              rw [hW_eq] at hlb
              have hnu_le_k : n u ≤ k.1 := by
                rw [← hn_sum]
                exact Finset.single_le_sum
                  (f := fun u' => n u') (fun u' _ => Nat.zero_le _) (Finset.mem_univ u)
              have hpow_le : ((n u : ℝ) + 1) ^ Fintype.card F_sub ≤
                  ((k.1 : ℝ) + 1) ^ Fintype.card F_sub := by
                refine pow_le_pow_left₀ (by positivity) ?_ _
                exact_mod_cast Nat.succ_le_succ hnu_le_k
              have hpow_pos : (0 : ℝ) < ((n u : ℝ) + 1) ^ Fintype.card F_sub := by positivity
              have hinv_le := inv_anti₀ hpow_pos hpow_le
              exact le_trans hinv_le hlb
          rw [hsplit]
          calc
            (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub))⁻¹
                = ∏ _u : Word T.X b.1, (((k.1 : ℝ) + 1) ^ Fintype.card F_sub)⁻¹ :=
                  prod_const_inv_pow ((k.1 : ℝ) + 1) (Fintype.card F_sub)
            _ ≤ ∏ u : Word T.X b.1,
                  ((Nat.multinomial Finset.univ (c u) : ℝ) * ∏ y : F_sub,
                      (W_round u y) ^ (c u y)) :=
                  Finset.prod_le_prod₀
                    (fun _ _ => inv_nonneg.mpr (pow_nonneg (add_nonneg hk_posR.le zero_le_one) _))
                    (fun u _ => hfactor_ge u)
        have hratio_ge :
            (2 : ℝ) ^ (-(k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) ≤ p_π / p_W := by
          have hrhs_eq : p_π / p_W = (2 : ℝ) ^ (-(k.1 : ℝ) * mutualInfo P W_round) := by
            rw [hp_π_eq, hp_W_eq, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
              mutualInfo_eq_sub hP_prob hWr_prob]
            congr 1
            ring
          rw [hrhs_eq]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          exact mul_le_mul_of_nonpos_left hI_wr_bound (neg_nonpos.mpr hk_posR.le)
        rw [hsum_cov_eq]
        have hpow_inv_nn :
            0 ≤ (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub))⁻¹ :=
          inv_nonneg.mpr (pow_nonneg (add_nonneg hk_posR.le zero_le_one) _)
        exact cov_prob_chain hp_W_pos hp_π_pos.le
          (mul_le_mul_of_nonneg_left hratio_ge hpow_inv_nn)
          hCov_lower hZinv_ge (Nat.cast_nonneg _)
      obtain ⟨M, hM1, hM_le, cs, hcs⟩ :=
        exists_greedy_cover covers π hπ (TypeSet n) hTn_ne p_min hp_min_pos hp_min_le1 h_cov_prob
      have hM_bound_eq :
          Nat.ceil ((Real.log ((TypeSet n).card : ℝ) + 1) / p_min) =
          Nat.ceil (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub) *
            (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) *
            (Real.log ((TypeSet n).card : ℝ) + 1)) := by
        congr 1
        dsimp [p_min]
        rw [neg_mul]
        exact div_pmin_eq _ _ _
      rw [hM_bound_eq] at hM_le
      refine ⟨M, hM1, hM_le, cs, fun x hx => ?_⟩
      obtain ⟨m, hm⟩ := hcs x hx
      exact ⟨m, h_cov_cost (cs m) x hm⟩
    -- Assemble all nonempty types into a global `JDecoder` (and `LDecoder` when `b = 1`)
    let Types_ne := Types.filter (fun n => (TypeSet n).Nonempty)
    have hTypes_ne : Types_ne.Nonempty := by
      let x_const : Fin k.1 → Word T.X b.1 := fun _ => u0_word
      let n_const : Word T.X b.1 → ℕ := fun u => countCoord x_const u
      have hn_mem : n_const ∈ Types :=
          Finset.mem_piAntidiag.mpr ⟨sum_countCoord x_const, fun u _ => Finset.mem_univ u⟩
      refine ⟨n_const,
          Finset.mem_filter.mpr ⟨hn_mem, x_const,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩⟩
    have h_type_choice : ∀ n : { n // n ∈ Types_ne },
        ∃ M : ℕ, 1 ≤ M ∧
          M ≤ Nat.ceil (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub) *
            (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) *
            (Real.log ((TypeSet n.1).card : ℝ) + 1)) ∧
          ∃ cs : Fin M → (Fin k.1 → F_sub),
            ∀ x ∈ TypeSet n.1, ∃ m : Fin M,
              ∑ j : Fin k.1, (cs m j).1 (x j) ≤ (k.1 : ℝ) * ((b.1 : ℝ) * (D : ℝ)) := by
      intro ⟨n, hn⟩
      have hn_mem := Finset.mem_filter.mp hn
      obtain ⟨M, hM1, hM_le, cs, hcs⟩ := h_cover_type n hn_mem.1 hn_mem.2
      exact ⟨M, hM1, hM_le, cs, hcs⟩
    let M_of : { n // n ∈ Types_ne } → ℕ := fun n => Classical.choose (h_type_choice n)
    have hM1_of : ∀ n, 1 ≤ M_of n := fun n => (Classical.choose_spec (h_type_choice n)).1
    have hM_le_of : ∀ n, M_of n ≤
        Nat.ceil (((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub) *
          (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) *
          (Real.log ((TypeSet n.1).card : ℝ) + 1)) :=
      fun n => (Classical.choose_spec (h_type_choice n)).2.1
    let cs_of : ∀ n, Fin (M_of n) → (Fin k.1 → F_sub) :=
      fun n => Classical.choose (Classical.choose_spec (h_type_choice n)).2.2
    have hcs_of : ∀ n (x : Fin k.1 → Word T.X b.1), x ∈ TypeSet n.1 →
        ∃ m : Fin (M_of n), ∑ j : Fin k.1, (cs_of n m j).1 (x j) ≤ (k.1 : ℝ) *
            ((b.1 : ℝ) * (D : ℝ)) :=
      fun n => Classical.choose_spec (Classical.choose_spec (h_type_choice n)).2.2
    have hdec_y_ex : ∀ y : F_sub, ∃ dec_y : JDecoder T b.1,
        ∀ u : Word T.X b.1, ∀ q : Fin b.1 → Fin T.Q,
          (∑ i : Fin b.1, ∑ a : Fin T.A, (dec_y q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤
              y.1 u := by
      intro y
      have hy_up := hF_up y.1 y.2
      have hminimax :
          ∀ μ : Word T.X b.1 → ℝ, IsProbDist μ →
              (∀ u, u ∉ (Finset.univ : Finset (Word T.X b.1)) → μ u = 0) →
            (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
              ∑ u : Word T.X b.1, μ u * y.1 u :=
        fun μ hμ _ => hy_up.2.2 μ hμ
      obtain ⟨dec_y, hdec⟩ :=
        (weighted_J_minimax T b Finset.univ Finset.univ_nonempty y.1).mpr hminimax
      exact ⟨dec_y, fun u => hdec u (Finset.mem_univ u)⟩
    let dec_of : F_sub → JDecoder T b.1 := fun y => Classical.choose (hdec_y_ex y)
    have hdec_of : ∀ y u q,
        (∑ i : Fin b.1, ∑ a : Fin T.A, (dec_of y q i).probs a * (T.c (u i) (q i) a : ℝ)) ≤ y.1 u :=
      fun y => Classical.choose_spec (hdec_y_ex y)
    let CovIdx := Σ n : { n // n ∈ Types_ne }, Fin (M_of n)
    let Total : ℕ := Fintype.card CovIdx
    have hTotal_pos : 1 ≤ Total := by
      obtain ⟨n₀, hn₀⟩ := hTypes_ne
      have hM0 : 0 < M_of ⟨n₀, hn₀⟩ := hM1_of ⟨n₀, hn₀⟩
      have : Nonempty CovIdx := ⟨⟨⟨n₀, hn₀⟩, ⟨0, hM0⟩⟩⟩
      exact Fintype.card_pos
    let e_cov : Fin Total ≃ CovIdx := (Fintype.equivFin CovIdx).symm
    let S_pow : ℝ :=
      ((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub) *
        (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3)))
    have hS_pow_ge1 : 1 ≤ S_pow := by
      have h1 : (1 : ℝ) ≤ ((k.1 : ℝ) + 1) ^ (Fintype.card (Word T.X b.1) * Fintype.card F_sub) :=
        one_le_pow₀ (le_add_of_nonneg_left hk_posR.le)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) := by
        have hexp_nn : 0 ≤ (k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3)) :=
          mul_nonneg hk_posR.le (add_nonneg (R_b_nonneg T b D hD0)
            (mul_nonneg zero_le_two (div_nonneg (mul_nonneg hb_pos.le hε.le) (by norm_num))))
        have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_nn
        rwa [Real.rpow_zero] at hle
      exact one_le_mul_of_one_le_of_one_le h1 h2
    have hTypes_card : (Types_ne.card : ℝ) ≤ ((k.1 : ℝ) + 1) ^ Fintype.card (Word T.X b.1) := by
      have hsub1 : Types_ne ⊆ Types := Finset.filter_subset _ _
      have hsub2 : Types ⊆ Fintype.piFinset (fun _ : Word T.X b.1 => Finset.range (k.1 + 1)) := by
        intro n hn
        rw [Fintype.mem_piFinset]
        intro u
        rw [Finset.mem_range]
        have hsum : ∑ u' : Word T.X b.1, n u' = k.1 := (Finset.mem_piAntidiag.mp hn).1
        have hle := Finset.single_le_sum
          (f := fun u' => n u') (fun u' _ => Nat.zero_le _) (Finset.mem_univ u)
        exact Nat.lt_succ_of_le (hsum ▸ hle)
      have hcard_le : Types_ne.card ≤ (k.1 + 1) ^ Fintype.card (Word T.X b.1) := by
        calc
          Types_ne.card ≤ Types.card := Finset.card_le_card hsub1
          _ ≤ (Fintype.piFinset (fun _ : Word T.X b.1 => Finset.range (k.1 + 1))).card :=
                Finset.card_le_card hsub2
          _ = (k.1 + 1) ^ Fintype.card (Word T.X b.1) := by
                rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Finset.card_range]
      exact_mod_cast hcard_le
    have hTotal_bound :
        (Total : ℝ) ≤
          ((k.1 : ℝ) * A_lin + 2) ^ Exp_poly *
            (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) := by
      have hW_ge1 : 1 ≤ W_card := by
        dsimp [W_card]
        exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := Word T.X b.1))
      have hM_each : ∀ n : { n // n ∈ Types_ne },
          (M_of n : ℝ) ≤ S_pow * ((k.1 : ℝ) * A_lin + 2) := by
        intro n
        have hcard_Tn_pos : 0 < (TypeSet n.1).card :=
          Finset.card_pos.mpr (Finset.mem_filter.mp n.2).2
        have hcard_Tn_le : ((TypeSet n.1).card : ℝ) ≤ W_card ^ k.1 := by
          have hle : (TypeSet n.1).card ≤ Fintype.card (Fin k.1 → Word T.X b.1) :=
            Finset.card_le_univ _
          calc
            ((TypeSet n.1).card : ℝ) ≤ (Fintype.card (Fin k.1 → Word T.X b.1) : ℝ) := by
              exact_mod_cast hle
            _ = W_card ^ k.1 := by
              rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        exact M_of_bound_step hcard_Tn_pos hcard_Tn_le hk_posR.le hS_pow_ge1
          (Nat.cast_le.mpr (hM_le_of n))
      have hTot_eq : (Total : ℝ) = ∑ n : { n // n ∈ Types_ne }, (M_of n : ℝ) := by
        dsimp [Total, CovIdx]
        rw [Fintype.card_sigma]
        simp only [Nat.cast_sum, Fintype.card_fin]
        rw [Finset.univ_eq_attach]
      have hM_sum_le :
          ∑ n : { n // n ∈ Types_ne }, (M_of n : ℝ) ≤
            (Types_ne.card : ℝ) * (S_pow * ((k.1 : ℝ) * A_lin + 2)) := by
        calc
          ∑ n : { n // n ∈ Types_ne }, (M_of n : ℝ)
              ≤ ∑ _n : { n // n ∈ Types_ne }, (S_pow * ((k.1 : ℝ) * A_lin + 2)) :=
                Finset.sum_le_sum (fun n _ => hM_each n)
          _ = (Types_ne.card : ℝ) * (S_pow * ((k.1 : ℝ) * A_lin + 2)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact total_bound_step hTot_eq hM_sum_le hTypes_card hk_posR.le hW_ge1
        (Real.rpow_nonneg (by norm_num) _)
    have hlogTotal_le :
        log2 (Total : ℝ) / ((k.1 : ℝ) * (b.1 : ℝ)) ≤ R_b T b D / (b.1 : ℝ) + ε := by
      have hTot_pos : (0 : ℝ) < (Total : ℝ) := Nat.cast_pos.mpr hTotal_pos
      have harg_pos : 0 < (k.1 : ℝ) * A_lin + 2 :=
        add_pos_of_nonneg_of_pos (mul_nonneg hk_posR.le hAlin_nn) (by norm_num)
      have hlog1 := log2_le_log2 hTot_pos hTotal_bound
      have hlog_rhs :
          log2 (((k.1 : ℝ) * A_lin + 2) ^ Exp_poly *
            (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3)))) =
          (Exp_poly : ℝ) * log2 ((k.1 : ℝ) * A_lin + 2) +
            (k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3)) := by
        have hpow_pos : 0 < ((k.1 : ℝ) * A_lin + 2) ^ Exp_poly := pow_pos harg_pos _
        have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3))) :=
          Real.rpow_pos_of_pos (by norm_num) _
        unfold log2
        rw [Real.log_mul hpow_pos.ne' h2_pos.ne', Real.log_pow,
          Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
        field [hl2]
      rw [hlog_rhs] at hlog1
      have hdiv := div_le_div_of_nonneg_right hlog1 (mul_pos hk_posR hb_pos).le
      have hterm1 : (Exp_poly : ℝ) * log2 ((k.1 : ℝ) * A_lin + 2) / ((k.1 : ℝ) * (b.1 : ℝ)) ≤
          ε / 3 := by
        have hExp_pos : (0 : ℝ) < (Exp_poly : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        calc
          (Exp_poly : ℝ) * log2 ((k.1 : ℝ) * A_lin + 2) / ((k.1 : ℝ) * (b.1 : ℝ))
              = ((Exp_poly : ℝ) / (b.1 : ℝ)) * (log2 ((k.1 : ℝ) * A_lin + 2) / (k.1 : ℝ)) := by ring
          _ ≤ ((Exp_poly : ℝ) / (b.1 : ℝ)) * (((b.1 : ℝ) * ε) / (3 * (Exp_poly : ℝ))) :=
                mul_le_mul_of_nonneg_left h_k_log_div (div_nonneg hExp_pos.le hb_pos.le)
          _ = ε / 3 := by
                field [hb_pos.ne', hExp_pos.ne']
      have hterm2 :
          (k.1 : ℝ) * (R_b T b D + 2 * (((b.1 : ℝ) * ε) / 3)) / ((k.1 : ℝ) * (b.1 : ℝ)) =
            R_b T b D / (b.1 : ℝ) + 2 * ε / 3 := by
        field [hk_posR.ne', hb_pos.ne']
      rw [add_div] at hdiv
      linarith only [hdiv, hterm1, hterm2]
    have hTypeSet_iff : ∀ n x, x ∈ TypeSet n ↔ ∀ u, countCoord x u = n u := fun _ _ =>
      ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have hTypes_mem : ∀ x : Fin k.1 → Word T.X b.1, (fun w => countCoord x w) ∈ Types_ne :=
      fun x => Finset.mem_filter.mpr
        ⟨Finset.mem_piAntidiag.mpr ⟨sum_countCoord x, fun u _ => Finset.mem_univ u⟩,
          x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
    have hJ_cov : HasJCoverSize T (k * b) D Total :=
      hasJCoverSize_of_block_cover T b k D Types_ne TypeSet hTypeSet_iff hTypes_mem
        M_of cs_of (fun y u => y.1 u) hcs_of dec_of hdec_of hTotal_pos e_cov
    have hRJ_eps : R_J T D hD0 ≤ R_b T b D / (b.1 : ℝ) + ε :=
      final_J_rate_step T b k D hD0 hJ_cov hlogTotal_le
    refine ⟨hRJ_eps, fun hb1 => ?_⟩
    have hL_cov : HasLCoverSize T k D Total :=
      hasLCoverSize_of_block_cover T b k D hb1 Types_ne TypeSet hTypeSet_iff hTypes_mem
        M_of cs_of (fun y u => y.1 u) hcs_of dec_of hdec_of hTotal_pos e_cov
    exact final_L_rate_step T b k D hD0 hb1 hL_cov hlogTotal_le
  refine ⟨le_of_forall_pos_lt_add (fun ε hε => ?_), fun hb1 =>
      le_of_forall_pos_lt_add (fun ε hε => ?_)⟩
  · linarith only [hε, (h_eps (ε / 2) (half_pos hε)).1]
  · linarith only [hε, (h_eps (ε / 2) (half_pos hε)).2 hb1]

private lemma mul_log2_fracCover_le_R_b_zero (T : LossTable) (b : ℕ+) :
    (b.1 : ℝ) * log2 (fracCover (zeroCoverHypergraph T 0)) ≤ R_b T b 0 := by
  classical
  let H₀ := zeroCoverHypergraph T 0
  let t : ℝ := fracCover H₀
  have ht_ge1 : 1 ≤ t := fracCover_ge_one T.hX H₀
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  obtain ⟨w, hw, hw_bound⟩ := fracCover_dual T.hX H₀
  let μ : Word T.X b.1 → ℝ := fun u => ∏ i : Fin b.1, w (u i)
  have hμ : IsProbDist μ := isProbDist_prod_word b.1 hw
  have hV_le_μ : ∀ n : ℕ, ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      (2 : ℝ) ^ (-R_b T b 0) ≤ ∑ u : Word T.X b.1, μ u * (2 : ℝ) ^ (-(n : ℝ) * l u) := by
    intro n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hC_le : C_b T b (n : ℝ) ≤ R_b T b 0 := by
      have h1 := le_csSup (R_b_set_bddAbove T b le_rfl) ⟨(n : ℝ), hn_nn, rfl⟩
      unfold R_b
      simpa only [Rat.cast_zero, mul_zero, sub_zero] using h1
    have hV_pos : 0 < V_b T b (n : ℝ) := V_b_pos T b hn_nn
    have h2_le_V : (2 : ℝ) ^ (-R_b T b 0) ≤ V_b T b (n : ℝ) := by
      have hlog : -R_b T b 0 ≤ log2 (V_b T b (n : ℝ)) := by
        unfold C_b at hC_le
        linarith
      unfold log2 at hlog
      rw [le_div_iff₀ log_two_pos] at hlog
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hV_pos]
      have hle_exp := Real.exp_le_exp.mpr hlog
      simpa [mul_comm] using hle_exp
    have hbdd_outer : BddBelow { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
        v = sSup { w_v : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w_v = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-(n : ℝ) * l u) } } := by
      refine ⟨0, ?_⟩
      rintro v ⟨P, hP, rfl⟩
      refine le_trans ?_ (le_csSup (inner_Vb_bddAbove' T b hn_nn hP)
        ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩)
      exact Finset.sum_nonneg (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))
    have hV_le_sup : V_b T b (n : ℝ) ≤
        sSup { w_v : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w_v = ∑ u : Word T.X b.1, μ u * (2 : ℝ) ^ (-(n : ℝ) * l u) } :=
      csInf_le hbdd_outer ⟨μ, hμ, rfl⟩
    let φ_n : (Word T.X b.1 → ℝ) → ℝ := fun l =>
      ∑ u : Word T.X b.1, μ u * (2 : ℝ) ^ (-(n : ℝ) * l u)
    have hφ_cont : Continuous φ_n := by
      refine continuous_finsetSum Finset.univ (fun u _ => continuous_const.mul ?_)
      exact (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp
        (continuous_const.mul (continuous_apply u))
    obtain ⟨l_n, hl_n, hmax_n⟩ := (upperVectorSet_isCompact T b).exists_isMaxOn
      ⟨fun _ => (b.1 : ℝ), const_upperVector T b⟩ hφ_cont.continuousOn
    have hsup_le :
        sSup { w_v : ℝ | ∃ l : Word T.X b.1 → ℝ,
          IsUpperVector T b l ∧ w_v = ∑ u : Word T.X b.1, μ u * (2 : ℝ) ^ (-(n : ℝ) * l u) } ≤
          φ_n l_n := by
      refine csSup_le (inner_Vb_nonempty' T b (n : ℝ) μ) ?_
      rintro w_v ⟨l', hl', rfl⟩
      exact hmax_n hl'
    exact ⟨l_n, hl_n, le_trans h2_le_V (le_trans hV_le_sup hsup_le)⟩
  let l_seq : ℕ → (Word T.X b.1 → ℝ) := fun n => Classical.choose (hV_le_μ n)
  have hl_upper : ∀ n, IsUpperVector T b (l_seq n) := fun n => (Classical.choose_spec (hV_le_μ n)).1
  have hl_ineq : ∀ n : ℕ, (2 : ℝ) ^ (-R_b T b 0) ≤
      ∑ u : Word T.X b.1, μ u * (2 : ℝ) ^ (-(n : ℝ) * l_seq n u) :=
    fun n => (Classical.choose_spec (hV_le_μ n)).2
  obtain ⟨l_inf, hl_inf, φ, hφ_mono, h_tend⟩ :=
    (upperVectorSet_isCompact T b).tendsto_subseq hl_upper
  let B₀ : Finset (Word T.X b.1) := Finset.univ.filter (fun u => l_inf u = 0)
  have hB0_mass : (2 : ℝ) ^ (-R_b T b 0) ≤ ∑ u ∈ B₀, μ u := by
    have hout_tend : Filter.Tendsto
        (fun m : ℕ => ∑ u ∈ Finset.univ.filter (fun u => u ∉ B₀),
          μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u))
        Filter.atTop (nhds 0) := by
      have heach : ∀ u : Word T.X b.1, u ∉ B₀ →
          Filter.Tendsto (fun m : ℕ => μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u))
            Filter.atTop (nhds 0) := by
        intro u hu
        have hlinf_pos : 0 < l_inf u := by
          have hne : l_inf u ≠ 0 := fun hz => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hz⟩)
          exact lt_of_le_of_ne (hl_inf.1 u) (Ne.symm hne)
        have ht_u : Filter.Tendsto (fun m : ℕ => l_seq (φ m) u) Filter.atTop (nhds (l_inf u)) :=
          (tendsto_pi_nhds.mp h_tend) u
        have hev : ∀ᶠ m in Filter.atTop, l_inf u / 2 ≤ l_seq (φ m) u :=
          ht_u.eventually (le_mem_nhds (by linarith))
        have h_exp_tend : Filter.Tendsto
            (fun m : ℕ => Real.exp (-(φ m : ℝ) * (l_inf u / 2) * Real.log 2))
            Filter.atTop (nhds 0) := by
          have hφ_atTop : Filter.Tendsto (fun m : ℕ => (φ m : ℝ)) Filter.atTop Filter.atTop :=
            tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
          have hc_pos : 0 < (l_inf u / 2) * Real.log 2 := mul_pos (half_pos hlinf_pos) log_two_pos
          have h_atBot : Filter.Tendsto
              (fun m : ℕ => -(φ m : ℝ) * (l_inf u / 2) * Real.log 2)
              Filter.atTop Filter.atBot := by
            have h1 : Filter.Tendsto (fun m : ℕ => (φ m : ℝ) * ((l_inf u / 2) * Real.log 2))
                Filter.atTop Filter.atTop :=
              Filter.Tendsto.atTop_mul_const hc_pos hφ_atTop
            have heq : (fun m : ℕ => -(φ m : ℝ) * (l_inf u / 2) * Real.log 2) =
                (fun m : ℕ => -((φ m : ℝ) * ((l_inf u / 2) * Real.log 2))) := by
              funext m; ring
            rw [heq]
            exact Filter.tendsto_neg_atTop_atBot.comp h1
          exact Real.tendsto_exp_atBot.comp h_atBot
        have h_rpow_tend : Filter.Tendsto
            (fun m : ℕ => (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u))
            Filter.atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_tend
            (Filter.Eventually.of_forall (fun m => Real.rpow_nonneg (by norm_num) _)) ?_
          filter_upwards [hev] with m hm
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          refine Real.exp_le_exp.mpr ?_
          have hmul : -(φ m : ℝ) * l_seq (φ m) u ≤ -(φ m : ℝ) * (l_inf u / 2) := by
            nlinarith [(Nat.cast_nonneg (φ m) : (0 : ℝ) ≤ (φ m : ℝ))]
          have hmul2 := mul_le_mul_of_nonneg_right hmul log_two_pos.le
          linarith
        simpa using (tendsto_const_nhds (x := μ u)).mul h_rpow_tend
      have hsum := tendsto_finsetSum (Finset.univ.filter (fun u => u ∉ B₀)) (fun u hu =>
        heach u (Finset.mem_filter.mp hu).2)
      simpa using hsum
    refine le_of_forall_pos_lt_add (fun ε hε => ?_)
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hout_tend) ε hε
    have hm_lt : ∑ u ∈ Finset.univ.filter (fun u => u ∉ B₀),
        μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u) < ε := by
      have h1 := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (hμ.1 u) (Real.rpow_nonneg (by norm_num) _)))] at h1
      exact h1
    have hsplit :
        ∑ u : Word T.X b.1, μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u) =
          (∑ u ∈ B₀, μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u)) +
          (∑ u ∈ Finset.univ.filter (fun u => u ∉ B₀),
            μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u)) := by
      have h_split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ B₀)
        (fun u => μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u))
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter] at h_split
      exact h_split.symm
    have hB0_le : ∑ u ∈ B₀, μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u) ≤ ∑ u ∈ B₀, μ u := by
      refine Finset.sum_le_sum (fun u _ => ?_)
      have hle1 : (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
            ((hl_upper (φ m)).1 u))
      calc
        μ u * (2 : ℝ) ^ (-(φ m : ℝ) * l_seq (φ m) u) ≤ μ u * 1 :=
          mul_le_mul_of_nonneg_left hle1 (hμ.1 u)
        _ = μ u := mul_one _
    linarith [hl_ineq (φ m)]
  have hB0_ne : B₀.Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    rw [hno, Finset.sum_empty] at hB0_mass
    have hpos : 0 < (2 : ℝ) ^ (-R_b T b 0) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hB0_feas : ∃ dec : JDecoder T b.1, IsJFeasible T b 0 B₀ dec := by
    rw [posterior_risk_1_2_J T b 0 B₀ hB0_ne]
    intro μ' hμ' hsupp
    have h1 := hl_inf.2.2 μ' hμ'
    have hsum0 : ∑ u : Word T.X b.1, μ' u * l_inf u = 0 := by
      refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hu : u ∈ B₀
      · have hz : l_inf u = 0 := (Finset.mem_filter.mp hu).2
        simp [hz]
      · simp [hsupp u hu]
    simp only [Rat.cast_zero, mul_zero]
    linarith
  obtain ⟨dec, hdec⟩ := hB0_feas
  obtain ⟨F, hF_edge, hF_mem⟩ := D_zero_J_feasible_rect T b B₀ dec hdec
  have hB0_upper : ∑ u ∈ B₀, μ u ≤ (1 / t) ^ b.1 := by
    calc
      ∑ u ∈ B₀, μ u
          ≤ ∑ u ∈ Finset.univ.filter (fun u : Word T.X b.1 => ∀ i, u i ∈ F i), μ u :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hF_mem u hu⟩)
              (fun u _ _ => hμ.1 u)
      _ = ∑ u : Word T.X b.1, ∏ i : Fin b.1, (if u i ∈ F i then w (u i) else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            by_cases hu : ∀ i, u i ∈ F i
            · have hite : (if ∀ i, u i ∈ F i then μ u else 0) = μ u :=
                ite_eq_left_iff.mpr (fun h => (h hu).elim)
              rw [hite]
              exact Finset.prod_congr rfl (fun i _ => by simp [hu i])
            · have hite : (if ∀ i, u i ∈ F i then μ u else 0) = 0 :=
                ite_eq_right_iff.mpr (fun h => (hu h).elim)
              rw [hite]
              push Not at hu
              obtain ⟨i0, hi0⟩ := hu
              symm
              exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])
      _ = ∏ i : Fin b.1, ∑ x : Fin T.X, (if x ∈ F i then w x else 0) :=
            (Fintype.prod_sum (fun i x => if x ∈ F i then w x else 0)).symm
      _ = ∏ i : Fin b.1, ∑ x ∈ F i, w x := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            simp only [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∏ _i : Fin b.1, (1 / t) :=
            Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun x _ => hw.1 x))
              (fun i _ => hw_bound (F i) (hF_edge i))
      _ = (1 / t) ^ b.1 := by simp
  have hrhs_eq : (1 / t) ^ b.1 = (2 : ℝ) ^ (-(b.1 : ℝ) * log2 t) := by
    have hlog_eq : (2 : ℝ) ^ (-log2 t) = 1 / t := by
      unfold log2
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hneg : -(Real.log t / Real.log 2) * Real.log 2 = -Real.log t := by
        have hl2 : Real.log 2 ≠ 0 := log_two_pos.ne'
        field [hl2]
      rw [mul_comm (Real.log 2), hneg, Real.exp_neg, Real.exp_log ht_pos, one_div]
    rw [← hlog_eq, ← Real.rpow_natCast ((2 : ℝ) ^ (-log2 t)) b.1,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have h2_le : (2 : ℝ) ^ (-R_b T b 0) ≤ (2 : ℝ) ^ (-(b.1 : ℝ) * log2 t) :=
    le_trans hB0_mass (hrhs_eq ▸ hB0_upper)
  have hexp_le : -R_b T b 0 ≤ -(b.1 : ℝ) * log2 t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.exp_le_exp] at h2_le
    exact le_of_mul_le_mul_left h2_le log_two_pos
  linarith

/-- Operational bridge `(8.2)`: `R_C = R_L = R_1` and `R_J = inf_b R_b / b`. -/
theorem operational_bridge_R_C_eq_R_L_eq_R_1 (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D)
    (hD1 : D ≤ 1) :
    R_C T D hD0 = R_L T D hD0 ∧
    R_L T D hD0 = R_b T 1 D ∧
    R_J T D hD0 = ⨅ b : ℕ+, R_b T b D / (b.1 : ℝ) := by
  let _ := hD1
  have hbdd_Rb : BddBelow (Set.range (fun b : ℕ+ => R_b T b D / (b.1 : ℝ))) :=
    ⟨0, by rintro _ ⟨b, rfl⟩; exact div_nonneg (R_b_nonneg T b D hD0) (Nat.cast_nonneg _)⟩
  have hinf_le_RJ : (⨅ b : ℕ+, R_b T b D / (b.1 : ℝ)) ≤ R_J T D hD0 := by
    refine le_ciInf (fun b => ?_)
    have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
    have h1 := div_le_div_of_nonneg_right (R_b_le_log2_K_J T b D hD0) hb_pos.le
    exact le_trans (ciInf_le hbdd_Rb b) h1
  have hR1_le_RC : R_b T 1 D ≤ R_C T D hD0 := by
    refine le_ciInf (fun n => ?_)
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := Nat.cast_pos.mpr n.2
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact mul_R_1_le_log2_K_C T n D hD0
  have hRC_le_RL : R_C T D hD0 ≤ R_L T D hD0 := R_C_le_R_L T D hD0
  by_cases hD_pos : 0 < D
  · have hRL_le_R1 : R_L T D hD0 ≤ R_b T 1 D :=
      (method_of_types_achievability T 1 D hD0 hD_pos).2 rfl
    have hRJ_le_inf : R_J T D hD0 ≤ ⨅ b : ℕ+, R_b T b D / (b.1 : ℝ) :=
      le_ciInf (fun b => (method_of_types_achievability T b D hD0 hD_pos).1)
    exact ⟨le_antisymm hRC_le_RL (le_trans hRL_le_R1 hR1_le_RC),
      le_antisymm hRL_le_R1 (le_trans hR1_le_RC hRC_le_RL),
      le_antisymm hRJ_le_inf hinf_le_RJ⟩
  · have hD_zero : D = 0 := le_antisymm (not_lt.mp hD_pos) hD0
    subst hD_zero
    obtain ⟨hRJ0, _hRC0, hRL0⟩ := budget_zero_fractional_cover_all T
    have hR1_ge : R_L T 0 (le_refl 0) ≤ R_b T 1 0 := by
      have h1 := mul_log2_fracCover_le_R_b_zero T 1
      simp only [pnat_one_val, Nat.cast_one, one_mul] at h1
      linarith [hRL0]
    have hRJ_le_inf : R_J T 0 (le_refl 0) ≤ ⨅ b : ℕ+, R_b T b 0 / (b.1 : ℝ) := by
      refine le_ciInf (fun b => ?_)
      have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
      have h1 := mul_log2_fracCover_le_R_b_zero T b
      rw [← le_div_iff₀' hb_pos] at h1
      linarith [hRJ0]
    exact ⟨le_antisymm hRC_le_RL (le_trans hR1_ge hR1_le_RC),
      le_antisymm hR1_ge (le_trans hR1_le_RC hRC_le_RL),
      le_antisymm hRJ_le_inf hinf_le_RJ⟩

/-- Concavity of `g` collapses the operational and single-letter hierarchy:
    `R_J = R_C` whenever `g(p) = gHat(p)` on the simplex. -/
theorem concave_g_implies_additivity (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hg : ∀ p, IsProbDist p → g T p = gHat T p) :
    R_J T D hD0 = R_C T D hD0 := by
  classical
  let _ := hD1
  have hK_eq : ∀ b : ℕ+, K_J T b D hD0 = K_L T b D hD0 := by
    intro b
    have hJ_feas_eq_L : ∀ B : Finset (Word T.X b.1),
        (∃ dec : JDecoder T b.1, IsJFeasible T b D B dec) ↔
        (∃ dec : LDecoder T b.1, IsLFeasible T b D B dec) := by
      intro B
      by_cases hB : B.Nonempty
      · rw [posterior_risk_1_2_J T b D B hB, posterior_risk_1_2_L T b D B hB]
        constructor
        · intro h μ hμ hsupp
          have h1 := h μ hμ hsupp
          have heq :
              (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) =
              (∑ i : Fin b.1, gHat T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) :=
            Finset.sum_congr rfl (fun i _ => hg _ (marginal_isProbDist hμ i))
          linarith
        · intro h μ hμ hsupp
          have h1 := h μ hμ hsupp
          have heq :
              (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) =
              (∑ i : Fin b.1, gHat T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) :=
            Finset.sum_congr rfl (fun i _ => hg _ (marginal_isProbDist hμ i))
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        subst hB
        constructor <;> intro _
        · refine ⟨fun _ _ => diracSimplex T.hA ⟨0, T.hA⟩, fun x hx =>
            (Finset.notMem_empty x hx).elim⟩
        · refine ⟨fun _ _ => diracSimplex T.hA ⟨0, T.hA⟩, fun x hx =>
            (Finset.notMem_empty x hx).elim⟩
    have hL_le_J : K_L T b D hD0 ≤ K_J T b D hD0 := by
      obtain ⟨_hKle, hK1, cov, hcov, hfeas⟩ := K_J_spec T b D hD0
      refine K_L_le_of_hasLCoverSize ⟨hK1, cov, hcov, fun k => (hJ_feas_eq_L (cov k)).mp (hfeas k)⟩
    exact le_antisymm (le_trans (K_J_le_K_C T b D hD0) (K_C_le_K_L T b D hD0)) hL_le_J
  have hRJ_eq_RL : R_J T D hD0 = R_L T D hD0 := by
    unfold R_J R_L
    congr 1
    ext v
    simp [hK_eq]
  have hRC_le_RL := R_C_le_R_L T D hD0
  have hRJ_le_RC := R_J_le_R_C T D hD0
  linarith

/-- Under `g = gHat`, the exponential-game rates `R_b / b` are also additive (`= R_1`). -/
theorem concave_g_implies_R_b_additive (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hg : ∀ p, IsProbDist p → g T p = gHat T p) :
    ∀ b : ℕ+, R_b T b D / (b.1 : ℝ) = R_b T 1 D := by
  intro b
  obtain ⟨hRC_RL, hRL_R1, hRJ_inf⟩ := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
  have hRJ_RC := concave_g_implies_additivity T D hD0 hD1 hg
  have hbdd : BddBelow (Set.range (fun b' : ℕ+ => R_b T b' D / (b'.1 : ℝ))) :=
    ⟨0, by rintro _ ⟨b', rfl⟩; exact div_nonneg (R_b_nonneg T b' D hD0) (Nat.cast_nonneg _)⟩
  have hR1_le : R_b T 1 D ≤ R_b T b D / (b.1 : ℝ) := by
    have h1 := ciInf_le hbdd b
    linarith [hRJ_RC, hRC_RL, hRL_R1, hRJ_inf]
  have hb_pos : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr b.2
  have hle_R1 : R_b T b D / (b.1 : ℝ) ≤ R_b T 1 D := by
    rw [div_le_iff₀ hb_pos, mul_comm]
    exact R_b_le_mul_R_1 T b D hD0
  exact le_antisymm hle_R1 hR1_le

end MethodOfTypesAndBridge

end UMT2
