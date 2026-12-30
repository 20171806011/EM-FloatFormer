/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module
public import UMT2.Basic
public import UMT2.Ch01_ModelAndLP
public import UMT2.Ch03_HypergraphAndNonAdditivity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field
/-!
# UMT-2 Chapter 5: Binary Lifts, Two-Price `50 × 18 × 2` Witness & Scaled Guard `T_s`
Formalizes:
1. Binary Lift Exact Transfer (Theorem Y, §19.1–19.2):
   `sharp_balanced_size_test` (`(19.2a)`), bipartite Hall coupling (`(19.1)–(19.2)`),
   and `binary_lift_pullback_moment_ineq` (`(19.3)` + `R_b(D)` preservation).
2. Two-Action Binary Additivity (`two_action_binary_always_additive`, §19.4) and the direct
   `100 × 30 × 3` binary gap witness (`witness_100x30x3_gap`, §19.5).
3. Two-Price `50 × 18 × 2` Witness (`witness_50x18x2_two_prices`, §19.6) with identical
   one-letter curve (`(19.4)`), separation across `[17/1000, 28/75)`, one-price control, and
   `restricted_minimality_50x18x2`.
4. Scaled Guard `T_s` (`scaled_guard_invariance`, §20.8), concrete three-threshold path on
   `table323` (`guard_path_three_thresholds`), and §21.3 unconditional `1/2` error threshold
   (`critical_scale_half_error_threshold`, without `S`).
-/
@[expose] public section
namespace UMT2
open scoped BigOperators
private lemma umt2_sum_div {ι K : Type*} [Field K] (s : Finset ι) (f : ι → K) (a : K) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
private lemma ch05_pnat_one_val : ((1 : ℕ+).1) = 1 := rfl
private lemma ch05_pnat_two_val : ((2 : ℕ+).1) = 2 := rfl
private lemma ch05_pnat_one_coe : (((1 : ℕ+) : ℕ) : ℝ) = 1 := by
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, Nat.cast_one]
private lemma ch05_pnat_two_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, Nat.cast_two]
private lemma sum_fin_eq_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ a : Fin n, f a) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl
private lemma sum_fin_eq_three {n : ℕ} (hn : n = 3) (f : Fin n → ℝ) :
    (∑ a : Fin n, f a) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_three, add_assoc]; rfl
private lemma sum_fin3_arc_third (v : ℤ) (hv : v = 0 ∨ v = 1 ∨ v = -1) :
    ((1 / 3 : ℝ) * ((if ((0 : ℤ) - v) % 3 = 0 then (1 : ℚ) else 0) : ℝ)) +
    ((1 / 3 : ℝ) * ((if ((1 : ℤ) - v) % 3 = 0 then (1 : ℚ) else 0) : ℝ)) +
    ((1 / 3 : ℝ) * ((if ((2 : ℤ) - v) % 3 = 0 then (1 : ℚ) else 0) : ℝ)) = 1 / 3 := by
  rcases hv with rfl | rfl | rfl <;> norm_num
private lemma ch05_fin_sum_pnat_one (f : Fin (1 : ℕ+).1 → ℝ) :
    (∑ i : Fin (1 : ℕ+).1, f i) = f 0 := by erw [Fin.sum_univ_one]
private lemma ch05_fin_sum_pnat_two (f : Fin (2 : ℕ+).1 → ℝ) :
    (∑ i : Fin (2 : ℕ+).1, f i) = f 0 + f 1 := by erw [Fin.sum_univ_two]
private lemma ch05_fin_sum_univ_six (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_five]; dsimp; ring
/-! ## Section 1: Sharp Balanced Size Test `(19.2a)` & Bipartite Coupling `(19.1)-(19.2)` -/
def word1Equiv (X : ℕ) : Word X 1 ≃ Fin X :=
  ⟨fun w => w 0, fun x _ => x, fun w => funext fun i => by rw [Fin.eq_zero i], fun _ => rfl⟩
def word2Equiv (X : ℕ) : Word X 2 ≃ Fin X × Fin X :=
  ⟨fun w => (w 0, w 1), fun p i => if i.1 = 0 then p.1 else p.2,
    fun w => funext fun i => by fin_cases i <;> rfl, fun _ => by ext <;> rfl⟩
private lemma sum_marginal_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (w : α → ℝ) (proj : α → β) (f : β → ℝ) :
    (∑ b : β, (∑ a : α, if proj a = b then w a else 0) * f b) = ∑ a : α, w a * f (proj a) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by
    simp_rw [show ∀ b, (if proj a = b then w a else 0) * f b =
      if proj a = b then w a * f (proj a) else 0 from
      fun b => by by_cases h : proj a = b <;> simp [h]]
    simp
lemma inner_Vb_bddAbove (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s)
    {P : Word T.X b.1 → ℝ} (hP : IsProbDist P) :
    BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } :=
  ⟨1, fun _ ⟨l, hl, hw⟩ => hw ▸ le_trans (Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith [hl.1 u, hs])) (hP.1 u))
    (by simp [hP.2])⟩
lemma outer_Vb_nonempty' (T : LossTable) (b : ℕ+) (s : ℝ) :
    { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
      v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } }.Nonempty := by
  let u0 : Word T.X b.1 := fun _ => ⟨0, T.hX⟩
  exact ⟨_, fun w => if w = u0 then 1 else 0, isProbDist_dirac u0, rfl⟩
lemma outer_Vb_bddBelow' (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    BddBelow { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
      v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } } :=
  ⟨0, fun _ ⟨P, hP, hv⟩ => hv ▸ le_trans (Finset.sum_nonneg fun u _ =>
    mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))
    (le_csSup (inner_Vb_bddAbove T b hs hP) ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩)⟩
section BinaryLiftCoupling
private lemma two_pow_pred_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ Nat.factorial j
  | 0, h => by omega
  | 1, _ => by decide
  | j + 2, _ => by
    have ih := two_pow_pred_le_factorial (j + 1) (by omega)
    have hmul : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    have hfac : Nat.factorial (j + 2) = (j + 2) * Nat.factorial (j + 1) :=
      Nat.factorial_succ (j + 1)
    have hle : 2 ≤ j + 2 := by omega
    calc
      2 ^ (j + 2 - 1) = 2 * 2 ^ j := hmul
      _ ≤ (j + 2) * Nat.factorial (j + 1) := Nat.mul_le_mul hle ih
      _ = Nat.factorial (j + 2) := hfac.symm
private lemma choose_mul_two_pow_pred_le_pow (K j : ℕ) (hj : 1 ≤ j) :
    Nat.choose K j * 2 ^ (j - 1) ≤ K ^ j := by
  have h1 : Nat.choose K j * 2 ^ (j - 1) ≤ Nat.choose K j * Nat.factorial j :=
    Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j hj)
  have h2 : Nat.choose K j * Nat.factorial j = K.descFactorial j := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  exact le_trans h1 (h2 ▸ Nat.descFactorial_le_pow K j)
private lemma sharp_size_two_pow_suff (K S : ℕ) (hK : 0 < K) (hS : 0 < S) :
    (K * 2 ^ S + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * 2 ^ S) ^ K := by
  have herase : (Finset.range (K + 1)).erase 0 = Finset.Ico 1 (K + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
  have h0 : 0 ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.succ_pos K); by_cases hS1 : S = 1
  · subst hS1
    rw [show (2 ^ 1 : ℕ) = 2 by norm_num, show (K * 2 + 2 - 1) ^ K = (2 * K + 1) ^ K by
      congr 1; omega, mul_comm K 2]
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 3 * 4 ^ K)
    have hsplit : (2 * K + 1) ^ K * (3 * 4 ^ K) = 3 * (4 ^ K * (2 * K) ^ K) +
        3 * ∑ j ∈ Finset.Ico 1 (K + 1), Nat.choose K j * (2 * K) ^ (K - j) * 4 ^ K := by
      rw [add_comm (2 * K) 1, add_pow 1 (2 * K) K, Finset.sum_mul, Finset.mul_sum,
        ← Finset.add_sum_erase (Finset.range (K + 1)) _ h0, herase]
      simp only [Nat.cast_id]
      rw [show 1 ^ 0 * (2 * K) ^ (K - 0) * Nat.choose K 0 * (3 * 4 ^ K) =
        3 * (4 ^ K * (2 * K) ^ K) by simp; ring]
      exact congrArg (3 * (4 ^ K * (2 * K) ^ K) + ·)
        (Finset.sum_congr rfl fun j _ => by simp only [one_pow, one_mul]; ring)
    have hterm_le : ∀ j ∈ Finset.Ico 1 (K + 1),
        Nat.choose K j * (2 * K) ^ (K - j) * 4 ^ K ≤ 2 * (2 * K) ^ K * 4 ^ (K - j) := fun j hj => by
      have hj1 := (Finset.mem_Ico.mp hj).1; have hjK := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hch := choose_mul_two_pow_pred_le_pow K j hj1
      have hmul_eq : Nat.choose K j * (2 * K) ^ (K - j) * 4 ^ K * 2 ^ (j - 1) =
          (Nat.choose K j * 2 ^ (j - 1)) * 2 ^ (K - j) * K ^ (K - j) * (2 ^ 2) ^ K := by
        rw [mul_pow]; ring
      have hpow_le : K ^ j * 2 ^ (K - j) * K ^ (K - j) * (2 ^ 2) ^ K =
          (2 * (2 * K) ^ K * 4 ^ (K - j)) * 2 ^ (j - 1) := by
        rw [← pow_mul, show (K ^ j * 2 ^ (K - j) * K ^ (K - j) * 2 ^ (2 * K)) =
          (K ^ j * K ^ (K - j)) * (2 ^ (K - j) * 2 ^ (2 * K)) by ring,
          ← pow_add, Nat.add_sub_of_le hjK, ← pow_add,
          show K - j + 2 * K = 1 + K + 2 * (K - j) + (j - 1) by omega,
          show 4 ^ (K - j) = 2 ^ (2 * (K - j)) by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul],
          mul_pow, pow_add, pow_add, pow_add, pow_one]; ring
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by positivity : 0 < 2) (j - 1))
      rw [hmul_eq, ← hpow_le]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch))
    have hgeom : 3 * ∑ j ∈ Finset.Ico 1 (K + 1), 4 ^ (K - j) ≤ 4 ^ K := by
      have hbij : ∑ j ∈ Finset.Ico 1 (K + 1), 4 ^ (K - j) = ∑ r ∈ Finset.range K, 4 ^ r :=
        Finset.sum_bij (fun j _ => K - j)
          (fun _ hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun _ ha _ hb hab => by
            have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
          (fun r hr => have hr' := Finset.mem_range.mp hr
            ⟨K - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ => rfl)
      have hgeo : ∀ n : ℕ, 3 * ∑ r ∈ Finset.range n, 4 ^ r + 1 = 4 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, mul_add, pow_succ]; linarith [ihm]
      rw [hbij]; have := hgeo K; omega
    have hsum_bound : 3 * ∑ j ∈ Finset.Ico 1 (K + 1), Nat.choose K j * (2 * K) ^ (K - j) * 4 ^ K ≤
        2 * (2 * K) ^ K * 4 ^ K :=
      calc 3 * ∑ j ∈ Finset.Ico 1 (K + 1), Nat.choose K j * (2 * K) ^ (K - j) * 4 ^ K
          ≤ 3 * ∑ j ∈ Finset.Ico 1 (K + 1), (2 * (2 * K) ^ K * 4 ^ (K - j)) :=
            Nat.mul_le_mul_left 3 (Finset.sum_le_sum hterm_le)
        _ = (2 * (2 * K) ^ K) * (3 * ∑ j ∈ Finset.Ico 1 (K + 1), 4 ^ (K - j)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ 2 * (2 * K) ^ K * 4 ^ K := Nat.mul_le_mul_left _ hgeom
    calc (2 * K + 1) ^ K * (3 * 4 ^ K)
        = 3 * (4 ^ K * (2 * K) ^ K) + 3 * ∑ j ∈ Finset.Ico 1 (K + 1),
            Nat.choose K j * (2 * K) ^ (K - j) * 4 ^ K := hsplit
      _ ≤ 3 * (4 ^ K * (2 * K) ^ K) + 2 * (2 * K) ^ K * 4 ^ K := Nat.add_le_add_left hsum_bound _
      _ ≤ 2 * (2 * K) ^ K * (3 * 4 ^ K) := by
          have h56 : 5 * ((2 * K) ^ K * 4 ^ K) ≤ 6 * ((2 * K) ^ K * 4 ^ K) :=
            Nat.mul_le_mul_right _ (by decide)
          linarith
  · have h4S : 4 ≤ 2 ^ S := by
      have : 2 ≤ S := by omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) this
    have hpow1 : (K * 2 ^ S + 2 ^ S - 1) ^ K ≤ ((K + 1) * 2 ^ S) ^ K :=
      Nat.pow_le_pow_left (by rw [Nat.add_mul, one_mul]; exact Nat.sub_le _ 1) K
    have hK1_le : (K + 1) ^ K ≤ 3 * K ^ K := by
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ K)
      rw [add_comm K 1, add_pow 1 K K, Finset.sum_mul,
        ← Finset.add_sum_erase (Finset.range (K + 1)) _ h0, herase]
      simp only [Nat.cast_id]
      rw [show 1 ^ 0 * K ^ (K - 0) * Nat.choose K 0 * 2 ^ K = K ^ K * 2 ^ K by simp]
      have hterm_le : ∀ j ∈ Finset.Ico 1 (K + 1),
          1 ^ j * K ^ (K - j) * Nat.choose K j * 2 ^ K ≤ K ^ K * 2 ^ (K + 1 - j) := fun j hj => by
        have hj1 := (Finset.mem_Ico.mp hj).1
        have hjK := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        have hch := choose_mul_two_pow_pred_le_pow K j hj1
        have h1 : 1 ^ j * K ^ (K - j) * Nat.choose K j * 2 ^ K * 2 ^ (j - 1) =
            K ^ (K - j) * (Nat.choose K j * 2 ^ (j - 1)) * 2 ^ K := by
          simp only [one_pow, one_mul]; ring
        have h2 : K ^ (K - j) * K ^ j * 2 ^ K = (K ^ K * 2 ^ (K + 1 - j)) * 2 ^ (j - 1) := by
          rw [show K ^ (K - j) * K ^ j * 2 ^ K = (K ^ (K - j) * K ^ j) * 2 ^ K by ring,
            ← pow_add, Nat.sub_add_cancel hjK]
          rw [show (K ^ K * 2 ^ (K + 1 - j)) * 2 ^ (j - 1) =
            K ^ K * (2 ^ (K + 1 - j) * 2 ^ (j - 1)) by ring, ← pow_add,
            show K + 1 - j + (j - 1) = K by omega]
        refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by positivity : 0 < 2) (j - 1))
        rw [h1, ← h2]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
      have hgeom : ∑ j ∈ Finset.Ico 1 (K + 1), 2 ^ (K + 1 - j) ≤ 2 * 2 ^ K := by
        have hbij : ∑ j ∈ Finset.Ico 1 (K + 1), 2 ^ (K + 1 - j) =
            ∑ r ∈ Finset.range K, 2 ^ (r + 1) := Finset.sum_bij (fun j _ => K - j)
          (fun _ hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
          (fun _ ha _ hb hab => by
            have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
          (fun r hr => have hr' := Finset.mem_range.mp hr
            ⟨K - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun _ hj => by have := (Finset.mem_Ico.mp hj).2; congr 1; omega)
        have hsum2 : ∀ n : ℕ, ∑ r ∈ Finset.range n, 2 ^ (r + 1) + 2 = 2 * 2 ^ n := fun n => by
          induction n with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, pow_succ]; linarith [ihm]
        rw [hbij]; have := hsum2 K; omega
      have hsum_tail :
          ∑ j ∈ Finset.Ico 1 (K + 1), 1 ^ j * K ^ (K - j) * Nat.choose K j * 2 ^ K ≤
            2 * K ^ K * 2 ^ K :=
        calc ∑ j ∈ Finset.Ico 1 (K + 1), 1 ^ j * K ^ (K - j) * Nat.choose K j * 2 ^ K
            ≤ ∑ j ∈ Finset.Ico 1 (K + 1), K ^ K * 2 ^ (K + 1 - j) := Finset.sum_le_sum hterm_le
          _ = K ^ K * ∑ j ∈ Finset.Ico 1 (K + 1), 2 ^ (K + 1 - j) := (Finset.mul_sum _ _ _).symm
          _ ≤ K ^ K * (2 * 2 ^ K) := Nat.mul_le_mul_left _ hgeom
          _ = 2 * K ^ K * 2 ^ K := by ring
      linarith
    calc (K * 2 ^ S + 2 ^ S - 1) ^ K ≤ ((K + 1) * 2 ^ S) ^ K := hpow1
      _ = (K + 1) ^ K * (2 ^ S) ^ K := mul_pow _ _ _
      _ ≤ (3 * K ^ K) * (2 ^ S) ^ K := Nat.mul_le_mul_right _ hK1_le
      _ ≤ (2 ^ S * K ^ K) * (2 ^ S) ^ K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2 ^ S * (K * 2 ^ S) ^ K := by rw [mul_pow]; ring
private lemma sharp_size_mono_L (K L₁ L₂ S : ℕ) (hK : 0 < K) (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂)
    (h1 : (K * L₁ + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L₁) ^ K) :
    (K * L₂ + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L₂) ^ K := by
  have h1S : 1 ≤ 2 ^ S := Nat.one_le_pow S 2 (by decide)
  have hKL1 : 0 < K * L₁ := Nat.mul_pos hK hL₁
  have hKL2 : 0 < K * L₂ := Nat.mul_pos hK (lt_of_lt_of_le hL₁ hL)
  have hcross : (K * L₂ + 2 ^ S - 1) * (K * L₁) ≤ (K * L₁ + 2 ^ S - 1) * (K * L₂) := by
    have hL12 : K * L₁ ≤ K * L₂ := Nat.mul_le_mul_left K hL
    have h1KL1 : 1 ≤ K * L₁ + 2 ^ S := by { omega }; have h1KL2 : 1 ≤ K * L₂ + 2 ^ S := by omega
    zify [h1KL1, h1KL2, hL12]
    nlinarith [show (K : ℤ) * (L₁ : ℤ) ≤ (K : ℤ) * (L₂ : ℤ) by exact_mod_cast hL12,
      show (1 : ℤ) ≤ (2 ^ S : ℕ) by exact_mod_cast h1S]
  have hpow : (K * L₂ + 2 ^ S - 1) ^ K * (K * L₁) ^ K ≤
      (K * L₁ + 2 ^ S - 1) ^ K * (K * L₂) ^ K := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hcross K
  have hmul : (K * L₂ + 2 ^ S - 1) ^ K * (K * L₁) ^ K ≤ 2 ^ S * (K * L₂) ^ K * (K * L₁) ^ K := by
    calc
      (K * L₂ + 2 ^ S - 1) ^ K * (K * L₁) ^ K
          ≤ (K * L₁ + 2 ^ S - 1) ^ K * (K * L₂) ^ K := hpow
      _ ≤ (2 ^ S * (K * L₁) ^ K) * (K * L₂) ^ K := Nat.mul_le_mul_right _ h1
      _ = 2 ^ S * (K * L₂) ^ K * (K * L₁) ^ K := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hKL1 K)
private lemma kl_subset_unif_id {N : ℕ} (hN : 0 < N) (S : ℕ) (C : Finset (Fin N)) :
    ∃ q : Fin N → ℝ, IsProbDist q ∧ (∀ u, 0 < q u) ∧
      ∀ {p : Fin N → ℝ}, IsProbDist p →
        klDiv p q = klDiv p (fun _ => 1 / (N : ℝ)) - (S : ℝ) * (∑ u ∈ C, p u) +
          log2 (1 + ((2 : ℝ) ^ S - 1) * ((C.card : ℝ) / (N : ℝ))) := by
  let m : ℕ := C.card; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_le : m ≤ N := le_trans (Finset.card_le_univ C) (by simp)
  let Z : ℝ := (m : ℝ) * (2 : ℝ) ^ S + ((N : ℝ) - (m : ℝ))
  have hZ_eq : Z = (N : ℝ) * (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ))) := by
    dsimp [Z]; field [hN_pos.ne']
  have hZ_pos : 0 < Z := by
    dsimp [Z]; have : (1 : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast Nat.one_le_pow S 2 (by decide)
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m,
      show (m : ℝ) ≤ (N : ℝ) by exact_mod_cast hm_le]
  let q : Fin N → ℝ := fun u => if u ∈ C then (2 : ℝ) ^ S / Z else 1 / Z
  have hq_pos : ∀ u, 0 < q u := fun u => by dsimp [q]; split_ifs <;> positivity
  have hq_sum : ∑ u : Fin N, q u = 1 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ C), add_comm]
    rw [Finset.sum_congr rfl (fun u hu => show q u = (2 : ℝ) ^ S / Z by simp [q, hu]),
      Finset.sum_congr rfl (fun u hu => show q u = 1 / Z by simp [q, (Finset.mem_sdiff.mp hu).2]),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
    change (m : ℝ) * ((2 : ℝ) ^ S / Z) + ((N - m : ℕ) : ℝ) * (1 / Z) = 1
    rw [Nat.cast_sub hm_le]; dsimp [Z]; field [hZ_pos.ne']
  refine ⟨q, ⟨fun u => (hq_pos u).le, hq_sum⟩, hq_pos, fun {p} hp => ?_⟩; unfold klDiv
  have hterm : ∀ u : Fin N,
      (if p u = 0 then (0 : ℝ) else p u * log2 (p u / q u)) =
        (if p u = 0 then 0 else p u * log2 (p u / (1 / (N : ℝ)))) -
          (if u ∈ C then (S : ℝ) * p u else 0) + p u * log2 (Z / (N : ℝ)) := fun u => by
    by_cases hpu : p u = 0
    · simp [hpu]
    · simp only [hpu, ↓reduceIte]
      have hpu_pos := lt_of_le_of_ne (hp.1 u) (Ne.symm hpu)
      have hA_pos : 0 < p u / (1 / (N : ℝ)) := div_pos hpu_pos (div_pos zero_lt_one hN_pos)
      have hB_pos : 0 < Z / (N : ℝ) := div_pos hZ_pos hN_pos; by_cases huC : u ∈ C
      · simp only [huC, ↓reduceIte]
        rw [show q u = (2 : ℝ) ^ S / Z by simp [q, huC],
          show p u / ((2 : ℝ) ^ S / Z) = (p u / (1 / (N : ℝ))) * (Z / (N : ℝ)) / (2 : ℝ) ^ S by
            field_simp [hN_pos.ne', hZ_pos.ne'],
          log2_div_sub (mul_pos hA_pos hB_pos) (by positivity), log2_mul_add hA_pos hB_pos,
          show log2 ((2 : ℝ) ^ S) = (S : ℝ) by rw [← Real.rpow_natCast, log2_two_rpow]]
        ring
      · simp only [huC, ↓reduceIte]
        rw [show q u = 1 / Z by simp [q, huC],
          show p u / (1 / Z) = (p u / (1 / (N : ℝ))) * (Z / (N : ℝ)) by
            field_simp [hN_pos.ne', hZ_pos.ne'], log2_mul_add hA_pos hB_pos]
        ring
  calc ∑ u : Fin N, (if p u = 0 then (0 : ℝ) else p u * log2 (p u / q u))
      = (∑ u : Fin N, if p u = 0 then 0 else p u * log2 (p u / (1 / (N : ℝ)))) -
          (∑ u : Fin N, if u ∈ C then (S : ℝ) * p u else 0) +
          (∑ u : Fin N, p u) * log2 (Z / (N : ℝ)) := by
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = _ := by
        rw [hp.2, one_mul, hZ_eq, mul_div_cancel_left₀ _ hN_pos.ne']
        congr 2; rw [← Finset.sum_filter, Finset.mul_sum]; congr 1; ext u; simp
private lemma kl_subset_sup_eq {N : ℕ} (hN : 0 < N) (S : ℕ) (_ : 0 < S)
    (C : Finset (Fin N)) {p : Fin N → ℝ} (hp : IsProbDist p) :
    (S : ℝ) * (∑ u ∈ C, p u) - klDiv p (fun _ => 1 / (N : ℝ)) ≤
      log2 (1 + ((2 : ℝ) ^ S - 1) * ((C.card : ℝ) / (N : ℝ))) := by
  obtain ⟨q, hq, hq_pos, hid⟩ := kl_subset_unif_id hN S C
  linarith [klDiv_nonneg hp hq (fun u _ => hq_pos u), hid hp]
private lemma kl_subset_sup_attained {N : ℕ} (hN : 0 < N) (S : ℕ) (_ : 0 < S)
    (C : Finset (Fin N)) :
    ∃ p : Fin N → ℝ, IsProbDist p ∧
      (S : ℝ) * (∑ u ∈ C, p u) - klDiv p (fun _ => 1 / (N : ℝ)) =
        log2 (1 + ((2 : ℝ) ^ S - 1) * ((C.card : ℝ) / (N : ℝ))) := by
  obtain ⟨q, hq, hq_pos, hid⟩ := kl_subset_unif_id hN S C
  have hkl0 : klDiv q q = 0 := Finset.sum_eq_zero fun u _ => by
    have hne := (hq_pos u).ne'; simp [hne]
  exact ⟨q, hq, by linarith [hid hq, hkl0]⟩
private lemma choose_ratio_eq_prod {N L m : ℕ} (hL : 0 < L) (hm : m ≤ N - L) (hLN : L ≤ N) :
    ((Nat.choose (N - m) L : ℝ) / (Nat.choose N L : ℝ)) =
      ∏ j ∈ Finset.range L, (((N - m : ℝ) - (j : ℝ)) / ((N : ℝ) - (j : ℝ))) := by
  have hnum_pos : (0 : ℝ) < (Nat.choose N L : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hLN)
  have hfacL : (0 : ℝ) < (Nat.factorial L : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
  have hdesc_fn : ∀ (M l : ℕ), l ≤ M →
      ∏ j ∈ Finset.range l, ((M : ℝ) - (j : ℝ)) = (Nat.factorial l : ℝ) * (Nat.choose M l : ℝ) :=
    fun M l hlM => by
      have hid : ∀ k, k ≤ M → ∏ j ∈ Finset.range k, ((M : ℝ) - (j : ℝ)) = (M.descFactorial k : ℝ) :=
        fun k => by
          induction k with
          | zero => intro _; simp
          | succ r ih =>
            intro hr1; have hr : r ≤ M := Nat.le_of_succ_le hr1
            rw [Finset.prod_range_succ, Nat.descFactorial_succ, Nat.cast_mul, ih hr,
              Nat.cast_sub hr]; ring
      have hfac : (M.descFactorial l : ℝ) = (Nat.factorial l : ℝ) * (Nat.choose M l : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M l
      rw [hid l hlM, hfac]
  have hprod_den := hdesc_fn N L hLN
  have hprod_num : ∏ j ∈ Finset.range L, ((N - m : ℝ) - (j : ℝ)) =
      (Nat.factorial L : ℝ) * (Nat.choose (N - m) L : ℝ) := by
    have hNm : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := by rw [Nat.cast_sub (by omega : m ≤ N)]
    simpa [hNm] using hdesc_fn (N - m) L (by omega)
  rw [Finset.prod_div_distrib, hprod_num, hprod_den]; field_simp [hfacL.ne', hnum_pos.ne']
private lemma hasDerivAt_secant_log_miss (N L : ℕ) (hL : 0 < L) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (u0 : ℝ) (hu0_lo : Real.log ((L : ℝ) / (N : ℝ)) ≤ u0) (hu0_hi : u0 ≤ 0) (hLN : L < N) :
    let f : ℝ → ℝ := fun u => ∑ j ∈ Finset.range L,
      Real.log (((N : ℝ) * Real.exp u - (j : ℝ)) / ((N : ℝ) - (j : ℝ)))
    let g : ℝ → ℝ := fun u => Real.log (-Real.log (1 - c * Real.exp u))
    let f' : ℝ → ℝ := fun u => ∑ j ∈ Finset.range L,
      ((N : ℝ) * Real.exp u) / ((N : ℝ) * Real.exp u - (j : ℝ))
    let g' : ℝ → ℝ := fun u =>
      (c * Real.exp u) / ((1 - c * Real.exp u) * (-Real.log (1 - c * Real.exp u)))
    HasDerivAt (fun u => g u - f u) (g' u0 - f' u0) u0 := by
  intro f g f' g'; have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans hL hLN)
  have hexp_ge : (L : ℝ) / (N : ℝ) ≤ Real.exp u0 := by
    calc
      (L : ℝ) / (N : ℝ) = Real.exp (Real.log ((L : ℝ) / (N : ℝ))) :=
          (Real.exp_log (div_pos hL_pos hN_pos)).symm
      _ ≤ Real.exp u0 := Real.exp_le_exp.mpr hu0_lo
  have hexp_le1 : Real.exp u0 ≤ 1 := Real.exp_le_one_iff.mpr hu0_hi
  have hexp_pos : 0 < Real.exp u0 := Real.exp_pos u0
  have hNe_ge : (L : ℝ) ≤ (N : ℝ) * Real.exp u0 := by
    have := mul_le_mul_of_nonneg_left hexp_ge hN_pos.le; rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
  have hf : HasDerivAt f (f' u0) u0 := by
    have hterm : ∀ j ∈ Finset.range L,
        HasDerivAt (fun u => Real.log (((N : ℝ) * Real.exp u - (j : ℝ)) / ((N : ℝ) - (j : ℝ))))
          (((N : ℝ) * Real.exp u0) / ((N : ℝ) * Real.exp u0 - (j : ℝ))) u0 := by
      intro j hj; have hjL : (j : ℝ) ≤ (L : ℝ) - 1 := by
        have := Finset.mem_range.mp hj
        linarith [show (j : ℝ) + 1 ≤ (L : ℝ) by exact_mod_cast (by omega : j + 1 ≤ L)]
      have hnum_pos : 0 < (N : ℝ) * Real.exp u0 - (j : ℝ) := by linarith
      have hden_pos : 0 < (N : ℝ) - (j : ℝ) := by
        have : (L : ℝ) < (N : ℝ) := by { exact_mod_cast hLN }; linarith
      have harg : HasDerivAt (fun u => ((N : ℝ) * Real.exp u - (j : ℝ)) / ((N : ℝ) - (j : ℝ)))
          (((N : ℝ) * Real.exp u0) / ((N : ℝ) - (j : ℝ))) u0 := by
        have h1 : HasDerivAt (fun u => (N : ℝ) * Real.exp u - (j : ℝ))
            ((N : ℝ) * Real.exp u0) u0 := by
          simpa using ((Real.hasDerivAt_exp u0).const_mul (N : ℝ)).sub_const (j : ℝ)
        exact h1.div_const ((N : ℝ) - (j : ℝ))
      have hlog := (Real.hasDerivAt_log (div_pos hnum_pos hden_pos).ne').comp u0 harg
      exact hlog.congr_deriv (by field_simp [hnum_pos.ne', hden_pos.ne'])
    exact HasDerivAt.fun_sum (fun j hj => hterm j hj)
  have hg : HasDerivAt g (g' u0) u0 := by
    have hv_pos : 0 < c * Real.exp u0 := mul_pos hc0 hexp_pos
    have hv_lt1 : c * Real.exp u0 < 1 := by nlinarith
    have h1mv_pos : 0 < 1 - c * Real.exp u0 := by linarith
    have h1mv_lt1 : 1 - c * Real.exp u0 < 1 := by linarith
    have hw_pos : 0 < -Real.log (1 - c * Real.exp u0) := by
      rw [neg_pos]; exact Real.log_neg h1mv_pos h1mv_lt1
    have h1 : HasDerivAt (fun u => 1 - c * Real.exp u) (-(c * Real.exp u0)) u0 :=
      ((Real.hasDerivAt_exp u0).const_mul c).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u => -Real.log (1 - c * Real.exp u))
        ((c * Real.exp u0) / (1 - c * Real.exp u0)) u0 :=
      (h1.log h1mv_pos.ne').fun_neg.congr_deriv (by field [h1mv_pos.ne'])
    exact (h2.log hw_pos.ne').congr_deriv
      (by dsimp [g']; field [h1mv_pos.ne', hw_pos.ne'])
  exact hg.sub hf
private lemma secant_deriv_mono (N L : ℕ) (hL : 0 < L) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (u₁ u₂ : ℝ) (hL_lo : Real.log ((L : ℝ) / (N : ℝ)) ≤ u₁) (h12 : u₁ ≤ u₂) (hu₂ : u₂ ≤ 0)
    (hLN : L < N) :
    let f' : ℝ → ℝ := fun u => ∑ j ∈ Finset.range L,
      ((N : ℝ) * Real.exp u) / ((N : ℝ) * Real.exp u - (j : ℝ))
    let g' : ℝ → ℝ := fun u =>
      (c * Real.exp u) / ((1 - c * Real.exp u) * (-Real.log (1 - c * Real.exp u)))
    g' u₁ - f' u₁ ≤ g' u₂ - f' u₂ := by
  intro f' g'; have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_trans hL hLN)
  have hexp1_ge : (L : ℝ) / (N : ℝ) ≤ Real.exp u₁ := by
    calc
      (L : ℝ) / (N : ℝ) = Real.exp (Real.log ((L : ℝ) / (N : ℝ))) :=
          (Real.exp_log (div_pos hL_pos hN_pos)).symm
      _ ≤ Real.exp u₁ := Real.exp_le_exp.mpr hL_lo
  have hexp1_pos : 0 < Real.exp u₁ := Real.exp_pos u₁
  have hexp1_le2 : Real.exp u₁ ≤ Real.exp u₂ := Real.exp_le_exp.mpr h12
  have hexp2_le1 : Real.exp u₂ ≤ 1 := Real.exp_le_one_iff.mpr hu₂
  have hNe1 : (L : ℝ) ≤ (N : ℝ) * Real.exp u₁ := by
    have := mul_le_mul_of_nonneg_left hexp1_ge hN_pos.le; rwa [mul_div_cancel₀ _ hN_pos.ne'] at this
  have hNe2 : (L : ℝ) ≤ (N : ℝ) * Real.exp u₂ := le_trans hNe1
    (mul_le_mul_of_nonneg_left hexp1_le2 hN_pos.le)
  have hf_anti : f' u₂ ≤ f' u₁ := by
    dsimp [f']; refine Finset.sum_le_sum (fun j hj => ?_); have hjL : (j : ℝ) ≤ (L : ℝ) - 1 := by
      have := Finset.mem_range.mp hj
      linarith [show (j : ℝ) + 1 ≤ (L : ℝ) by exact_mod_cast (by omega : j + 1 ≤ L)]
    have hd1 : 0 < (N : ℝ) * Real.exp u₁ - (j : ℝ) := by linarith
    have hd2 : 0 < (N : ℝ) * Real.exp u₂ - (j : ℝ) := by { linarith }; rw [div_le_div_iff₀ hd2 hd1]
    have hmul : (N : ℝ) * Real.exp u₁ ≤ (N : ℝ) * Real.exp u₂ :=
      mul_le_mul_of_nonneg_left hexp1_le2 hN_pos.le
    nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
  have hg_mono : g' u₁ ≤ g' u₂ := by
    dsimp [g']; let v1 := c * Real.exp u₁
    let v2 := c * Real.exp u₂; have hv1_pos : 0 < v1 := mul_pos hc0 hexp1_pos
    have hv1_le2 : v1 ≤ v2 := mul_le_mul_of_nonneg_left hexp1_le2 hc0.le
    have hv2_lt1 : v2 < 1 := by { nlinarith }; let t1 := -Real.log (1 - v1)
    let t2 := -Real.log (1 - v2); have h1mv1_pos : 0 < 1 - v1 := by linarith
    have h1mv2_pos : 0 < 1 - v2 := by linarith
    have ht1_pos : 0 < t1 := by dsimp [t1]; rw [neg_pos]; exact Real.log_neg h1mv1_pos (by linarith)
    have ht2_pos : 0 < t2 := by dsimp [t2]; rw [neg_pos]; exact Real.log_neg h1mv2_pos (by linarith)
    have ht12 : t1 ≤ t2 := by
      dsimp [t1, t2]; rw [neg_le_neg_iff]; exact Real.log_le_log h1mv2_pos (by linarith)
    have hexp_t1 : Real.exp t1 = 1 / (1 - v1) := by
      dsimp [t1]; rw [Real.exp_neg, Real.exp_log h1mv1_pos, one_div]
    have hexp_t2 : Real.exp t2 = 1 / (1 - v2) := by
      dsimp [t2]; rw [Real.exp_neg, Real.exp_log h1mv2_pos, one_div]
    have hg1_eq : v1 / ((1 - v1) * t1) = (Real.exp t1 - 1) / t1 := by
      rw [hexp_t1]; field [h1mv1_pos.ne', ht1_pos.ne']
    have hg2_eq : v2 / ((1 - v2) * t2) = (Real.exp t2 - 1) / t2 := by
      rw [hexp_t2]; field [h1mv2_pos.ne', ht2_pos.ne']
    change v1 / ((1 - v1) * t1) ≤ v2 / ((1 - v2) * t2); rw [hg1_eq, hg2_eq]; by_cases heq : t1 = t2
    · rw [heq]
    · have ht_lt : t1 < t2 := lt_of_le_of_ne ht12 heq
      let q : ℝ → ℝ := fun t => (Real.exp t - 1) / t
      let q' : ℝ → ℝ := fun t => ((t - 1) * Real.exp t + 1) / t ^ 2
      have hq_cont : ContinuousOn q (Set.Icc t1 t2) := by
        refine ContinuousOn.div ((Real.continuous_exp.sub continuous_const).continuousOn)
          continuousOn_id (fun t ht => ?_)
        linarith [ht.1]
      have hq_deriv : ∀ t ∈ Set.Ioo t1 t2, HasDerivAt q (q' t) t := by
        intro t ht; have ht_pos : 0 < t := lt_trans ht1_pos ht.1
        have hnum : HasDerivAt (fun x => Real.exp x - 1) (Real.exp t) t :=
          (Real.hasDerivAt_exp t).sub_const 1
        exact (hnum.fun_div (hasDerivAt_id t) ht_pos.ne').congr_deriv (by
          dsimp [q']; field [ht_pos.ne'])
      obtain ⟨xi, hxi, hslope⟩ := exists_hasDerivAt_eq_slope q q' ht_lt hq_cont hq_deriv
      have hxi_pos : 0 < xi := lt_trans ht1_pos hxi.1; have hq'_nn : 0 ≤ q' xi := by
        dsimp [q']; refine div_nonneg ?_ (sq_nonneg xi)
        have h1 : 1 - xi ≤ Real.exp (-xi) := by linarith [Real.add_one_le_exp (-xi)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos xi).le
        rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos xi).ne'] at h2; linarith
      have hdiff_nn : 0 ≤ (q t2 - q t1) / (t2 - t1) := hslope ▸ hq'_nn; have : 0 ≤ q t2 - q t1 := by
        have := mul_nonneg hdiff_nn (sub_nonneg.mpr ht_lt.le)
        rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_lt.ne')] at this
      exact sub_nonneg.mp this
  linarith
private lemma sharp_size_sufficient_all_m (K L S m : ℕ) (hK : 0 < K) (hL : 0 < L) (hS : 0 < S)
    (hm : m ≤ K * L) (hcrit : (K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K) :
    ((Nat.choose (K * L - m) L : ℝ) / (Nat.choose (K * L) L : ℝ)) ≤
      1 - log2 (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / ((K * L : ℕ) : ℝ))) / (S : ℝ) := by
  let N := K * L; have hN_pos : 0 < N := Nat.mul_pos hK hL
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hSR_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have h2S_gt1 : (1 : ℝ) < (2 : ℝ) ^ S := by
    have : 2 ≤ 2 ^ S := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
    exact_mod_cast this
  have hlog_ub : log2 (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ))) ≤ (S : ℝ) := by
    have hfrac_le1 : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNR_pos).mpr (by exact_mod_cast hm)
    have harg_le : 1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ)) ≤ (2 : ℝ) ^ S := by nlinarith
    have harg_pos : 0 < 1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ)) := by
      have : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNR_pos.le; nlinarith
    have hlog2S : log2 ((2 : ℝ) ^ S) = (S : ℝ) := by rw [← Real.rpow_natCast, log2_two_rpow]
    exact le_trans (log2_le_log2 harg_pos harg_le) hlog2S.le
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.sub_zero, Nat.cast_zero, zero_div, mul_zero, add_zero, log2_one, sub_zero]
    have hpos : (0 : ℝ) < (Nat.choose N L : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left L hK))
    rw [div_self hpos.ne']
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hm_big : N - m < L
    · rw [Nat.choose_eq_zero_of_lt hm_big, Nat.cast_zero, zero_div]
      linarith [(div_le_one hSR_pos).mpr hlog_ub]
    · have hm_le_sub : m ≤ N - L := by omega
      have hK_ge2 : 2 ≤ K := by
        by_contra hK1; have : K = 1 := by { omega }; subst this; dsimp [N] at hm_big hm_le_sub
        omega
      have hLN : L < N := by
        dsimp [N]
        calc L = 1 * L := (one_mul L).symm
          _ < K * L := Nat.mul_lt_mul_of_pos_right (by omega) hL
      have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have h1mK_pos : 0 < 1 - 1 / (K : ℝ) := by
        rw [sub_pos, div_lt_one hK_posR]; exact_mod_cast hK_ge2
      have h1_le_NL : 1 ≤ N - L := le_trans hm_pos hm_le_sub
      have hchoose_1 : ((Nat.choose (N - 1) L : ℝ) / (Nat.choose N L : ℝ)) = 1 - 1 / (K : ℝ) := by
        rw [choose_ratio_eq_prod hL h1_le_NL hLN.le]; norm_num only [Nat.cast_one]
        have hnum : ∏ j ∈ Finset.range L, (((N : ℝ) - 1) - (j : ℝ)) =
            ((N - L : ℕ) : ℝ) * ∏ j ∈ Finset.range (L - 1), (((N : ℝ) - 1) - (j : ℝ)) := by
          obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
          rw [Finset.prod_range_succ, Nat.succ_sub_one, mul_comm,
            show ((N : ℝ) - 1) - (L' : ℝ) = ((N - (L' + 1) : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega)]; push_cast; ring]
        have hden : ∏ j ∈ Finset.range L, ((N : ℝ) - (j : ℝ)) =
            (N : ℝ) * ∏ j ∈ Finset.range (L - 1), (((N : ℝ) - 1) - (j : ℝ)) := by
          obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
          rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, Nat.succ_sub_one,
            mul_comm _ (N : ℝ)]
          exact congrArg ((N : ℝ) * ·) (Finset.prod_congr rfl fun j _ => by push_cast; ring)
        have hprod_ne : ∏ j ∈ Finset.range (L - 1), (((N : ℝ) - 1) - (j : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj => by
            have hj_lt : (j : ℝ) + 1 < (N : ℝ) :=
              by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 1 < N)
            linarith
        rw [Finset.prod_div_distrib, hnum, hden, Nat.cast_sub hLN.le,
          mul_div_mul_right _ _ hprod_ne,
          show (N : ℝ) = (K : ℝ) * (L : ℝ) from by dsimp [N]; push_cast; rfl]
        field [hK_posR.ne', hL_posR.ne']
      have hpowR : (((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ)) ^ K ≤ (2 : ℝ) ^ S := by
        rw [div_pow, div_le_iff₀ (pow_pos hNR_pos K)]
        have h1S : (1 : ℕ) ≤ 2 ^ S := Nat.one_le_pow S 2 (by decide)
        have hcast : ((N + 2 ^ S - 1 : ℕ) : ℝ) = (N : ℝ) + (2 : ℝ) ^ S - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N + 2 ^ S)]; push_cast; rfl
        rw [← hcast]; exact_mod_cast hcrit
      by_cases hm1 : m = 1
      · subst hm1; rw [hchoose_1]
        have harg_eq : 1 + ((2 : ℝ) ^ S - 1) * ((1 : ℝ) / (N : ℝ)) =
            ((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ) := by field [hNR_pos.ne']
        have hlog_le : log2 (1 + ((2 : ℝ) ^ S - 1) * ((1 : ℝ) / (N : ℝ))) ≤ (S : ℝ) / (K : ℝ) := by
          rw [harg_eq]; have hdiv_pos : 0 < ((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ) :=
            div_pos (by linarith [h2S_gt1, hNR_pos]) hNR_pos
          have hlog_pow := log2_le_log2 (pow_pos hdiv_pos K) hpowR
          have hlog2S : log2 ((2 : ℝ) ^ S) = (S : ℝ) := by rw [← Real.rpow_natCast, log2_two_rpow]
          rw [log2_pow_eq hdiv_pos K, hlog2S] at hlog_pow; exact (le_div_iff₀' hK_posR).mpr hlog_pow
        have hdiv_S : log2 (1 + ((2 : ℝ) ^ S - 1) * ((1 : ℝ) / (N : ℝ))) / (S : ℝ) ≤
            1 / (K : ℝ) := by
          rw [div_le_iff₀ hSR_pos]; calc _ ≤ (S : ℝ) / (K : ℝ) := hlog_le
            _ = (1 / (K : ℝ)) * (S : ℝ) := by ring
        linarith
      · have hm2 : 2 ≤ m := by omega
        let c : ℝ := 1 - (2 : ℝ) ^ (-(S : ℤ)); have hc0 : 0 < c := by
          dsimp [c]; rw [sub_pos, zpow_neg, zpow_natCast, inv_lt_one_iff₀]; exact Or.inr h2S_gt1
        have hc1 : c < 1 := by
          dsimp [c]; have : (0 : ℝ) < (2 : ℝ) ^ (-(S : ℤ)) := by { positivity }; linarith
        let y1 : ℝ := 1 - (1 : ℝ) / (N : ℝ); let ym : ℝ := 1 - (m : ℝ) / (N : ℝ)
        have hy1_pos : 0 < y1 := by
          dsimp [y1]; have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
          rw [sub_pos, div_lt_one hNR_pos]; exact this
        have hym_ge : (L : ℝ) / (N : ℝ) ≤ ym := by
          dsimp [ym]; have : (m : ℝ) + (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : m + L ≤ N)
          rw [div_le_iff₀ hNR_pos, sub_mul, div_mul_cancel₀ _ hNR_pos.ne']; linarith
        have hym_pos : 0 < ym := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hL) hNR_pos) hym_ge
        have hym_lt_y1 : ym < y1 := by
          dsimp [ym, y1]; have : (1 : ℝ) < (m : ℝ) := by { exact_mod_cast hm2 }; gcongr
        have hy1_lt1 : y1 < 1 := by dsimp [y1]; linarith [div_pos zero_lt_one hNR_pos]
        let u1 : ℝ := Real.log y1; let um : ℝ := Real.log ym
        have hum_lt_u1 : um < u1 := Real.log_lt_log hym_pos hym_lt_y1
        have hu1_lt0 : u1 < 0 := Real.log_neg hy1_pos hy1_lt1
        have hum_ge_L : Real.log ((L : ℝ) / (N : ℝ)) ≤ um :=
          Real.log_le_log (div_pos (Nat.cast_pos.mpr hL) hNR_pos) hym_ge
        let f : ℝ → ℝ := fun u => ∑ j ∈ Finset.range L,
          Real.log (((N : ℝ) * Real.exp u - (j : ℝ)) / ((N : ℝ) - (j : ℝ)))
        let g : ℝ → ℝ := fun u => Real.log (-Real.log (1 - c * Real.exp u))
        let f' : ℝ → ℝ := fun u => ∑ j ∈ Finset.range L,
          ((N : ℝ) * Real.exp u) / ((N : ℝ) * Real.exp u - (j : ℝ))
        let g' : ℝ → ℝ := fun u =>
          (c * Real.exp u) / ((1 - c * Real.exp u) * (-Real.log (1 - c * Real.exp u)))
        let h : ℝ → ℝ := fun u => g u - f u
        have h_deriv : ∀ u ∈ Set.Icc um 0, HasDerivAt h (g' u - f' u) u := fun u hu =>
          hasDerivAt_secant_log_miss N L hL c hc0 hc1 u (le_trans hum_ge_L hu.1) hu.2 hLN
        have hh_cont : ContinuousOn h (Set.Icc um 0) :=
          fun u hu => (h_deriv u hu).continuousAt.continuousWithinAt
        have hmvt1 : ∃ xi1 ∈ Set.Ioo um u1, g' xi1 - f' xi1 = (h u1 - h um) / (u1 - um) :=
          exists_hasDerivAt_eq_slope h (fun u => g' u - f' u) hum_lt_u1
            (hh_cont.mono (Set.Icc_subset_Icc le_rfl hu1_lt0.le))
            (fun u hu => h_deriv u ⟨hu.1.le, le_trans hu.2.le hu1_lt0.le⟩)
        have hmvt2 : ∃ xi2 ∈ Set.Ioo u1 0, g' xi2 - f' xi2 = (h 0 - h u1) / (0 - u1) :=
          exists_hasDerivAt_eq_slope h (fun u => g' u - f' u) hu1_lt0
            (hh_cont.mono (Set.Icc_subset_Icc hum_lt_u1.le le_rfl))
            (fun u hu => h_deriv u ⟨le_trans hum_lt_u1.le hu.1.le, hu.2.le⟩)
        obtain ⟨xi1, hxi1, hslope1⟩ := hmvt1; obtain ⟨xi2, hxi2, hslope2⟩ := hmvt2
        have hmono_xi : g' xi1 - f' xi1 ≤ g' xi2 - f' xi2 :=
          secant_deriv_mono N L hL c hc0 hc1 xi1 xi2 (le_trans hum_ge_L hxi1.1.le)
            (le_trans hxi1.2.le hxi2.1.le) hxi2.2.le hLN
        have h0_eq : h 0 = Real.log ((S : ℝ) * Real.log 2) := by
          have hf0 : f 0 = 0 := by
            dsimp [f]; refine Finset.sum_eq_zero (fun j hj => ?_)
            simp only [Real.exp_zero, mul_one]; have hj_lt : (j : ℝ) < (N : ℝ) := by
              have : j < L := Finset.mem_range.mp hj; exact_mod_cast (lt_trans this hLN)
            rw [div_self (by linarith), Real.log_one]
          have hg0 : g 0 = Real.log ((S : ℝ) * Real.log 2) := by
            dsimp [g, c]; simp only [Real.exp_zero, mul_one, sub_sub_cancel]
            rw [zpow_neg, zpow_natCast, Real.log_inv, Real.log_pow, neg_neg]
          dsimp [h]; rw [hf0, hg0, sub_zero]
        have hu1_ge : Real.log ((S : ℝ) * Real.log 2) ≤ h u1 := by
          have hf_u1 : f u1 = Real.log (1 - 1 / (K : ℝ)) := by
            have hprod_exp : ∏ j ∈ Finset.range L,
                (((N : ℝ) * Real.exp u1 - (j : ℝ)) / ((N : ℝ) - (j : ℝ))) = 1 - 1 / (K : ℝ) := by
              rw [← hchoose_1, choose_ratio_eq_prod hL h1_le_NL hLN.le]
              refine Finset.prod_congr rfl fun j _ => ?_
              dsimp [u1]; rw [Real.exp_log hy1_pos, Nat.cast_one]
              dsimp [y1]; field_simp [hNR_pos.ne']
            have hlog_sum : f u1 = Real.log (∏ j ∈ Finset.range L,
                (((N : ℝ) * Real.exp u1 - (j : ℝ)) / ((N : ℝ) - (j : ℝ)))) := by
              dsimp [f]; rw [Real.log_prod]; intro j hj
              rw [Real.exp_log hy1_pos, show (N : ℝ) * y1 = (N : ℝ) - 1 by
                dsimp [y1]; field_simp [hNR_pos.ne']]
              have hj_lt1 : (j : ℝ) + 1 < (N : ℝ) :=
                by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 1 < N)
              have hj_lt0 : (j : ℝ) < (N : ℝ) :=
                by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < N)
              exact (div_pos (by linarith) (by linarith)).ne'
            rw [hlog_sum, hprod_exp]
          have hg_u1 : Real.log ((1 - 1 / (K : ℝ)) * ((S : ℝ) * Real.log 2)) ≤ g u1 := by
            have h1mc_eq : 1 - c * Real.exp u1 =
                (2 : ℝ) ^ (-(S : ℤ)) * (((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ)) := by
              dsimp [c, u1]; rw [Real.exp_log hy1_pos]; dsimp [y1]
              rw [zpow_neg, zpow_natCast]; field [hNR_pos.ne']
            have hdiv_pos : 0 < ((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ) :=
              div_pos (by linarith [h2S_gt1, hNR_pos]) hNR_pos
            have hlog_div : Real.log (((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ)) ≤
                (S : ℝ) * Real.log 2 / (K : ℝ) := by
              rw [le_div_iff₀' hK_posR]; have hl := Real.log_le_log (pow_pos hdiv_pos K) hpowR
              rwa [Real.log_pow, Real.log_pow] at hl
            have hneg_log : (1 - 1 / (K : ℝ)) * ((S : ℝ) * Real.log 2) ≤
                -Real.log (1 - c * Real.exp u1) := by
              rw [h1mc_eq, Real.log_mul (by positivity) hdiv_pos.ne',
                zpow_neg, zpow_natCast, Real.log_inv, Real.log_pow]
              have hmul_eq : (1 - 1 / (K : ℝ)) * ((S : ℝ) * Real.log 2) =
                  (S : ℝ) * Real.log 2 - (S : ℝ) * Real.log 2 / (K : ℝ) := by ring
              linarith
            exact Real.log_le_log (mul_pos h1mK_pos (mul_pos hSR_pos log_two_pos)) hneg_log
          dsimp [h]; have hlog_mul := Real.log_mul h1mK_pos.ne' (mul_pos hSR_pos log_two_pos).ne'
          linarith
        have hslope_le0 : (h 0 - h u1) / (0 - u1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hum_ge : h u1 ≤ h um := by
          have h1 : (h u1 - h um) / (u1 - um) ≤ 0 := by linarith
          have h2 := mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.mpr hum_lt_u1.le)
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hum_lt_u1.ne')] at h2; linarith
        have hum_lb : Real.log ((S : ℝ) * Real.log 2) ≤ h um := le_trans hu1_ge hum_ge
        have hNy : (N : ℝ) * ym = (N : ℝ) - (m : ℝ) := by dsimp [ym]; field_simp [hNR_pos.ne']
        have hf_um : f um = Real.log ((Nat.choose (N - m) L : ℝ) / (Nat.choose N L : ℝ)) := by
          rw [choose_ratio_eq_prod hL hm_le_sub hLN.le]
          have hsum_log : f um = Real.log (∏ j ∈ Finset.range L,
              (((N : ℝ) * Real.exp um - (j : ℝ)) / ((N : ℝ) - (j : ℝ)))) := by
            dsimp [f]; rw [Real.log_prod]; intro j hj; rw [Real.exp_log hym_pos, hNy]
            have hj_m : (m : ℝ) + (j : ℝ) < (N : ℝ) :=
              by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : m + j < N)
            have hj_n : (j : ℝ) < (N : ℝ) :=
              by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < N)
            exact (div_pos (by linarith) (by linarith)).ne'
          rw [hsum_log]; congr 1; refine Finset.prod_congr rfl fun j _ => ?_
          rw [Real.exp_log hym_pos, hNy]
        have harg_pos : 0 < 1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ)) := by
          have : (0 : ℝ) ≤ (m : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNR_pos.le; nlinarith
        have h1mc : 1 - c * Real.exp um =
            (2 : ℝ) ^ (-(S : ℤ)) * (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ))) := by
          dsimp [c, um]; rw [Real.exp_log hym_pos]; dsimp [ym]
          rw [zpow_neg, zpow_natCast]; field [hNR_pos.ne']
        have hg_um : g um = Real.log ((S : ℝ) * Real.log 2 -
            Real.log (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ)))) := by
          dsimp [g]; rw [h1mc, Real.log_mul (by positivity) harg_pos.ne',
            zpow_neg, zpow_natCast, Real.log_inv, Real.log_pow]
          congr 1; ring
        have hLHS_pos : 0 < ((Nat.choose (N - m) L : ℝ) / (Nat.choose N L : ℝ)) := by
          rw [choose_ratio_eq_prod hL hm_le_sub hLN.le]; exact Finset.prod_pos fun j hj => div_pos
            (by rw [← Nat.cast_sub (by omega : m ≤ N), sub_pos]
                exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < N - m))
            (by rw [sub_pos]; exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j < N))
        have hw_pos : 0 < -Real.log (1 - c * Real.exp um) := by
          rw [neg_pos]; exact Real.log_neg (by rw [h1mc]; exact mul_pos (by positivity) harg_pos)
            (by have hc_pos : 0 < c := by positivity
                linarith [mul_pos hc_pos (Real.exp_pos um)])
        rw [h1mc, Real.log_mul (by positivity) harg_pos.ne',
          zpow_neg, zpow_natCast, Real.log_inv, Real.log_pow] at hw_pos
        have hRHS_pos : 0 < (S : ℝ) * Real.log 2 -
            Real.log (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ))) := by linarith
        have hlog_cmp : Real.log ((Nat.choose (N - m) L : ℝ) / (Nat.choose N L : ℝ)) ≤
            Real.log ((S : ℝ) * Real.log 2 -
              Real.log (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ)))) -
            Real.log ((S : ℝ) * Real.log 2) := by
          dsimp [h] at hum_lb; rw [hf_um, hg_um] at hum_lb; linarith
        have hsl_pos : 0 < (S : ℝ) * Real.log 2 := mul_pos hSR_pos log_two_pos
        have heq_1m : 1 - log2 (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ))) / (S : ℝ) =
            ((S : ℝ) * Real.log 2 - Real.log (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ)))) /
              ((S : ℝ) * Real.log 2) := by
          unfold log2; field [hSR_pos.ne', log_two_pos.ne']
        rw [← Real.log_div hRHS_pos.ne' hsl_pos.ne', ← heq_1m] at hlog_cmp
        exact (Real.log_le_log_iff hLHS_pos (by rw [heq_1m]; exact div_pos hRHS_pos hsl_pos)).mp
          hlog_cmp

/-- Sharp balanced size test `(19.2a)` (§19.1):
    `(1)` `L ≥ 2^S` (specifically `L = 2^S`) gives `(K * L + 2^S - 1)^K ≤ 2^S * (K * L)^K`.
    `(2)` `(K * L + 2^S - 1)^K ≤ 2^S * (K * L)^K` holds iff the Hall-KL discrepancy bound holds
    for all subsets `C ⊆ Fin (K * L)` and all probability distributions `p` on `Fin (K * L)`. -/
theorem sharp_balanced_size_test (K L S : ℕ) (hK : 0 < K) (hL : 0 < L) (hS : 0 < S) :
    (2 ^ S ≤ L → (K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K) ∧
    (((K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K) ↔ ∀ (m : ℕ), m ≤ K * L →
        ∀ (p : Fin (K * L) → ℝ), IsProbDist p → ∀ (C : Finset (Fin (K * L))), C.card = m →
            (∑ u ∈ C, p u) - 1 + ((Nat.choose (K * L - m) L : ℝ) / (Nat.choose (K * L) L : ℝ)) ≤
              klDiv p (fun _ => 1 / ((K * L : ℕ) : ℝ)) / (S : ℝ)) := by
  let N := K * L; have hN_pos : 0 < N := Nat.mul_pos hK hL
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hSR_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  refine ⟨fun h2SL => ?_, ⟨fun hcrit m hm p hp C hC => ?_, fun hhall => ?_⟩⟩
  · exact sharp_size_mono_L K (2 ^ S) L S hK (by positivity) h2SL
      (sharp_size_two_pow_suff K S hK hS)
  · have hkl := kl_subset_sup_eq hN_pos S hS C hp
    have hmiss := sharp_size_sufficient_all_m K L S m hK hL hS hm hcrit; rw [hC] at hkl
    have h1 : (∑ u ∈ C, p u) ≤
        klDiv p (fun _ => 1 / (N : ℝ)) / (S : ℝ) +
          log2 (1 + ((2 : ℝ) ^ S - 1) * ((m : ℝ) / (N : ℝ))) / (S : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hkl hSR_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hSR_pos.ne'] at hdiv; linarith
    linarith
  · have hN_ge1 : 1 ≤ N := hN_pos
    obtain ⟨p0, hp0, hp0_eq⟩ := kl_subset_sup_attained hN_pos S hS ({⟨0, hN_pos⟩} : Finset (Fin N))
    have hspec := hhall 1 hN_ge1 p0 hp0 ({⟨0, hN_pos⟩} : Finset (Fin N)) (Finset.card_singleton _)
    have hmiss1 : ((Nat.choose (N - 1) L : ℝ) / (Nat.choose N L : ℝ)) = 1 - 1 / (K : ℝ) := by
      have hLN : L ≤ N := Nat.le_mul_of_pos_left L hK; have hm1 : 1 ≤ N - L ∨ N - 1 < L := by omega
      rcases hm1 with h1 | h1
      · rw [choose_ratio_eq_prod hL h1 hLN]; norm_num only [Nat.cast_one]
        have hnum : ∏ j ∈ Finset.range L, (((N : ℝ) - 1) - (j : ℝ)) =
            ((N - L : ℕ) : ℝ) * ∏ j ∈ Finset.range (L - 1), (((N : ℝ) - 1) - (j : ℝ)) := by
          obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
          rw [Finset.prod_range_succ, Nat.succ_sub_one, mul_comm,
            show ((N : ℝ) - 1) - (L' : ℝ) = ((N - (L' + 1) : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega)]; push_cast; ring]
        have hden : ∏ j ∈ Finset.range L, ((N : ℝ) - (j : ℝ)) =
            (N : ℝ) * ∏ j ∈ Finset.range (L - 1), (((N : ℝ) - 1) - (j : ℝ)) := by
          obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
          rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, Nat.succ_sub_one,
            mul_comm _ (N : ℝ)]
          congr 1; refine Finset.prod_congr rfl (fun j _ => by push_cast; ring)
        have hprod_ne : ∏ j ∈ Finset.range (L - 1), (((N : ℝ) - 1) - (j : ℝ)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
          have hj_lt : j < L - 1 := Finset.mem_range.mp hj
          have : (j : ℝ) + 1 < (N : ℝ) := by { exact_mod_cast (by omega : j + 1 < N) }; linarith
        rw [Finset.prod_div_distrib, hnum, hden, Nat.cast_sub hLN, mul_div_mul_right _ _ hprod_ne]
        have hKL_eq : (N : ℝ) = (K : ℝ) * (L : ℝ) := by dsimp [N]; push_cast; rfl
        have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
        have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        rw [hKL_eq]; field [hK_posR.ne', hL_posR.ne']
      · have hK1 : K = 1 := by
          by_contra hne; have : 2 ≤ K := by omega
          have : L ≤ K * L - 1 := by
            calc L ≤ 2 * L - 1 := by omega
              _ ≤ K * L - 1 := Nat.sub_le_sub_right (Nat.mul_le_mul_right L this) 1
          omega
        rw [Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, zero_div, hK1]; norm_num
    rw [Finset.card_singleton, Nat.cast_one] at hp0_eq
    have hlog_le : log2 (1 + ((2 : ℝ) ^ S - 1) * (1 / (N : ℝ))) ≤ (S : ℝ) / (K : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right (le_of_eq hp0_eq.symm) hSR_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hSR_pos.ne'] at hdiv
      have hsub : (∑ u ∈ ({⟨0, hN_pos⟩} : Finset (Fin N)), p0 u) -
          klDiv p0 (fun _ => 1 / (N : ℝ)) / (S : ℝ) ≤ 1 / (K : ℝ) := by linarith
      calc log2 (1 + ((2 : ℝ) ^ S - 1) * (1 / (N : ℝ)))
          ≤ 1 / (K : ℝ) * (S : ℝ) := (div_le_iff₀ hSR_pos).mp (le_trans hdiv hsub)
        _ = (S : ℝ) / (K : ℝ) := by ring
    have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have harg_eq : 1 + ((2 : ℝ) ^ S - 1) * (1 / (N : ℝ)) =
        ((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ) := by
      field [hNR_pos.ne']
    rw [harg_eq] at hlog_le; have h2S_gt1 : (1 : ℝ) < (2 : ℝ) ^ S := by
      exact_mod_cast (show 2 ≤ 2 ^ S from
        le_trans (by decide) (Nat.pow_le_pow_right (by decide) hS))
    have hdiv_pos : 0 < ((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ) :=
      div_pos (by linarith [h2S_gt1, hNR_pos]) hNR_pos
    have hlogK : log2 ((((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ)) ^ K) ≤ log2 ((2 : ℝ) ^ S) := by
      have hlog2S : log2 ((2 : ℝ) ^ S) = (S : ℝ) := by rw [← Real.rpow_natCast, log2_two_rpow]
      rw [log2_pow_eq hdiv_pos K, hlog2S]; exact (le_div_iff₀' hK_posR).mp hlog_le
    have hpow_le : ((((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ)) ^ K) ≤ (2 : ℝ) ^ S := by
      by_contra hgt
      have hgt' : (2 : ℝ) ^ S < (((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ)) ^ K := lt_of_not_ge hgt
      have hlog_lt : log2 ((2 : ℝ) ^ S) < log2 ((((N : ℝ) + (2 : ℝ) ^ S - 1) / (N : ℝ)) ^ K) := by
        unfold log2
        exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hgt') log_two_pos
      linarith
    rw [div_pow, div_le_iff₀ (pow_pos hNR_pos K)] at hpow_le
    have h1S : (1 : ℕ) ≤ 2 ^ S := Nat.one_le_pow S 2 (by decide)
    have hcast : ((N + 2 ^ S - 1 : ℕ) : ℝ) = (N : ℝ) + (2 : ℝ) ^ S - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N + 2 ^ S)]; push_cast; rfl
    rw [← hcast] at hpow_le; exact_mod_cast hpow_le
private lemma threshold_sum_integral {α : Type*}
    (v : α → ℝ) (_hv0 : ∀ a, 0 ≤ v a) (_hv1 : ∀ a, v a ≤ 1)
    (Tlist : List ℝ) (hT_pair : List.Pairwise (· ≤ ·) Tlist) (hT_head : ∀ t ∈ Tlist, 0 ≤ t ∧ t ≤ 1)
    (hT_0 : (0 : ℝ) ∈ Tlist) (hT_1 : (1 : ℝ) ∈ Tlist) (hT_mem : ∀ a, v a ∈ Tlist) :
    ∀ a : α, v a = ∑ k ∈ Finset.range (Tlist.length - 1),
      (Tlist.getD (k + 1) 1 - Tlist.getD k 0) * (if Tlist.getD (k + 1) 1 ≤ v a then 1 else 0) := by
  intro a
  have hlen2 : 2 ≤ Tlist.length := by
    have hne : (0 : ℝ) ≠ 1 := by norm_num
    obtain ⟨i0, hi0_lt, hi0_eq⟩ := List.mem_iff_getElem.mp hT_0
    obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hT_1
    have hne_idx : i0 ≠ i1 := fun heq => by subst heq; linarith
    omega
  have hgetD_eq : ∀ i (hi : i < Tlist.length) (d : ℝ), Tlist.getD i d = Tlist[i] := by
    intro i hi d; simp [List.getD_eq_getElem?_getD, hi]
  have hmono : ∀ i j (hi : i < Tlist.length) (hj : j < Tlist.length), i ≤ j → Tlist[i] ≤ Tlist[j] :=
    fun i j hi hj hij => by
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hT_pair i j hi hj hlt
  have hT_0_eq : Tlist[0]'(by omega) = 0 := by
    apply le_antisymm
    · obtain ⟨i0, hi0_lt, hi0_eq⟩ := List.mem_iff_getElem.mp hT_0
      have := hmono 0 i0 (by omega) hi0_lt (Nat.zero_le _); linarith
    · exact (hT_head _ (List.getElem_mem (by omega))).1
  have hT_last_eq : Tlist[Tlist.length - 1]'(by omega) = 1 := by
    apply le_antisymm
    · exact (hT_head _ (List.getElem_mem (by omega))).2
    · obtain ⟨i1, hi1_lt, hi1_eq⟩ := List.mem_iff_getElem.mp hT_1
      have := hmono i1 (Tlist.length - 1) hi1_lt (by omega) (by omega); linarith
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.mem_iff_getElem.mp (hT_mem a)
  have hterm : ∀ k ∈ Finset.range (Tlist.length - 1),
      (Tlist.getD (k + 1) 1 - Tlist.getD k 0) * (if Tlist.getD (k + 1) 1 ≤ v a then 1 else 0) =
      if k < ia then Tlist.getD (k + 1) 1 - Tlist.getD k 0 else 0 := by
    intro k hk; have hk_lt : k < Tlist.length - 1 := Finset.mem_range.mp hk
    rw [hgetD_eq (k + 1) (by omega), hgetD_eq k (by omega)]; by_cases hkia : k < ia
    · have hle : Tlist[k + 1] ≤ v a := by
        rw [← hia_eq]; exact hmono (k + 1) ia (by omega) hia_lt (by omega)
      simp only [hkia, ↓reduceIte, hle, mul_one]
    · have hk_ge : ia ≤ k := by omega
      have hv_le : v a ≤ Tlist[k] := by rw [← hia_eq]; exact hmono ia k hia_lt (by omega) hk_ge
      have hkp1_ge : Tlist[k] ≤ Tlist[k + 1] := hmono k (k + 1) (by omega) (by omega) (by omega)
      by_cases heq : Tlist[k + 1] ≤ v a
      · have heq' : Tlist[k + 1] = Tlist[k] := le_antisymm (le_trans heq hv_le) hkp1_ge
        rw [heq', sub_self, zero_mul]; simp [hkia]
      · simp [hkia, heq]
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.range ia ⊆ Finset.range (Tlist.length - 1) := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · have hsum_range : ∀ m (hm : m < Tlist.length),
        (∑ k ∈ Finset.range m, if k < ia then Tlist.getD (k + 1) 1 - Tlist.getD k 0 else 0) =
        if m ≤ ia then Tlist[m]'hm - Tlist[0]'(by omega) else
          Tlist[ia]'hia_lt - Tlist[0]'(by omega) := by
      intro m
      induction m with
      | zero => intro hm; simp
      | succ m ih =>
        intro hm; rw [Finset.sum_range_succ, ih (by omega)]; by_cases hmia : m < ia
        · have hm1 : m + 1 ≤ ia := by omega
          have hm0 : m ≤ ia := by omega
          simp only [hm0, hmia, hm1, ↓reduceIte, hgetD_eq (m + 1) hm, hgetD_eq m (by omega)]; ring
        · have hm1 : ¬ (m + 1 ≤ ia) := by omega
          simp only [hmia, hm1, ↓reduceIte, add_zero]; by_cases hm_eq : m ≤ ia
          · have : m = ia := by omega
            subst this; simp
          · simp [hm_eq]
    rw [hsum_range ia hia_lt]; simp only [le_rfl, ↓reduceIte, hT_0_eq, sub_zero, hia_eq]
  · intro k hk hnot; have hkia : ¬ k < ia := fun h => hnot (Finset.mem_range.mpr h); simp [hkia]
private lemma bipartite_thresh_sum {γ : Type*} [Fintype γ]
    (Tlist : List ℝ) (hT_pair : Tlist.Pairwise (· ≤ ·))
    (hT_head : ∀ t ∈ Tlist, 0 ≤ t ∧ t ≤ 1) (hT_0 : (0 : ℝ) ∈ Tlist)
    (hT_1 : (1 : ℝ) ∈ Tlist) (f w : γ → ℝ) (hf0 : ∀ g, 0 ≤ f g)
    (hf1 : ∀ g, f g ≤ 1) (hfT : ∀ g, f g ∈ Tlist) :
    ∑ g, f g * w g = ∑ k ∈ Finset.range (Tlist.length - 1),
      (Tlist.getD (k + 1) 1 - Tlist.getD k 0) *
        ∑ g ∈ Finset.univ.filter (fun g => Tlist.getD (k + 1) 1 ≤ f g), w g := by
  have heq := threshold_sum_integral f hf0 hf1 Tlist hT_pair hT_head hT_0 hT_1 hfT
  calc ∑ g, f g * w g = ∑ g, (∑ k ∈ Finset.range (Tlist.length - 1),
        (Tlist.getD (k + 1) 1 - Tlist.getD k 0) *
          (if Tlist.getD (k + 1) 1 ≤ f g then 1 else 0)) * w g :=
        Finset.sum_congr rfl fun g _ => by rw [← heq g]
    _ = ∑ k ∈ Finset.range (Tlist.length - 1), (Tlist.getD (k + 1) 1 - Tlist.getD k 0) *
          ∑ g : γ, (if Tlist.getD (k + 1) 1 ≤ f g then w g else 0) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
    _ = _ := Finset.sum_congr rfl fun _ _ => by congr 1; rw [← Finset.sum_filter]

/-- Exact finite bipartite Hall discrepancy coupling `(19.2)` via Sion's minimax theorem. -/
theorem bipartite_hall_coupling {α β : Type*} [Fintype α] [Fintype β]
    (E : α → β → Bool) (p : α → ℝ) (q : β → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q) (ε : ℝ)
    (hhall : ∀ C : Finset α,
      (∑ u ∈ C, p u) - (∑ r ∈ Finset.univ.filter (fun r => ∃ u ∈ C, E u r = true), q r) ≤ ε) :
    ∃ W : α → β → ℝ, (∀ u r, 0 ≤ W u r) ∧ (∀ u, ∑ r, W u r = p u) ∧ (∀ r, ∑ u, W u r = q r) ∧
      (∑ u : α, ∑ r : β, (if E u r = true then 0 else W u r)) ≤ ε := by
  classical
  let X_set : Set (α → β → ℝ) := { W | ∀ u r, 0 ≤ W u r ∧ W u r ≤ 2 ∧ (E u r = false → W u r = 0) }
  let Y_set : Set ((α → ℝ) × (β → ℝ)) :=
    { lm | (∀ u, 0 ≤ lm.1 u ∧ lm.1 u ≤ 1) ∧ (∀ r, 0 ≤ lm.2 r ∧ lm.2 r ≤ 1) }
  have hX_ne : X_set.Nonempty := ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, by norm_num, fun _ => rfl⟩⟩
  have hX_conv : Convex ℝ X_set := by
    intro W₁ hW₁ W₂ hW₂ c₁ c₂ hc₁ hc₂ hsum u r
    refine ⟨add_nonneg (mul_nonneg hc₁ (hW₁ u r).1) (mul_nonneg hc₂ (hW₂ u r).1), ?_, ?_⟩
    · have h1 := (hW₁ u r).2.1
      have h2 := (hW₂ u r).2.1; change c₁ * W₁ u r + c₂ * W₂ u r ≤ 2; nlinarith
    · intro hE
      change c₁ * W₁ u r + c₂ * W₂ u r = 0
      rw [(hW₁ u r).2.2 hE, (hW₂ u r).2.2 hE, mul_zero, mul_zero, add_zero]
  have hX_compact : IsCompact X_set := by
    have hclosed : IsClosed X_set := by
      have heq : X_set = ⋂ u : α, ⋂ r : β,
          { W : α → β → ℝ | 0 ≤ W u r ∧ W u r ≤ 2 ∧ (E u r = false → W u r = 0) } := by
        ext W; simp [X_set]
      rw [heq]; refine isClosed_iInter (fun u => isClosed_iInter (fun r => ?_))
      have h1 : IsClosed { W : α → β → ℝ | 0 ≤ W u r } :=
        isClosed_le continuous_const ((continuous_apply r).comp (continuous_apply u))
      have h2 : IsClosed { W : α → β → ℝ | W u r ≤ 2 } :=
        isClosed_le ((continuous_apply r).comp (continuous_apply u)) continuous_const
      have h3 : IsClosed { W : α → β → ℝ | E u r = false → W u r = 0 } := by
        by_cases hE : E u r = false
        · simp only [hE, true_implies]
          exact isClosed_eq ((continuous_apply r).comp (continuous_apply u)) continuous_const
        · rw [show { W : α → β → ℝ | E u r = false → W u r = 0 } = Set.univ from by
            ext; simp [hE]]
          exact isClosed_univ
      exact h1.inter (h2.inter h3)
    have hsub : X_set ⊆ Set.univ.pi (fun _ => Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 2)) :=
      fun W hW u _ r _ => ⟨(hW u r).1, (hW u r).2.1⟩
    exact IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))) hclosed hsub
  have hY_ne : Y_set.Nonempty :=
    ⟨(fun _ => 0, fun _ => 0), fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩⟩
  have hY_conv : Convex ℝ Y_set := by
    rintro ⟨l₁, m₁⟩ ⟨hl₁, hm₁⟩ ⟨l₂, m₂⟩ ⟨hl₂, hm₂⟩ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨fun u => ⟨add_nonneg (mul_nonneg hc₁ (hl₁ u).1) (mul_nonneg hc₂ (hl₂ u).1), ?_⟩,
      fun r => ⟨add_nonneg (mul_nonneg hc₁ (hm₁ r).1) (mul_nonneg hc₂ (hm₂ r).1), ?_⟩⟩
    · change c₁ * l₁ u + c₂ * l₂ u ≤ 1; nlinarith [(hl₁ u).2, (hl₂ u).2]
    · change c₁ * m₁ r + c₂ * m₂ r ≤ 1; nlinarith [(hm₁ r).2, (hm₂ r).2]
  have hY_compact : IsCompact Y_set := by
    have hclosed : IsClosed Y_set := by
      have h1 : IsClosed { lm : (α → ℝ) × (β → ℝ) | ∀ u, 0 ≤ lm.1 u ∧ lm.1 u ≤ 1 } := by
        have heq : { lm : (α → ℝ) × (β → ℝ) | ∀ u, 0 ≤ lm.1 u ∧ lm.1 u ≤ 1 } =
            ⋂ u : α, ({ lm | 0 ≤ lm.1 u } ∩ { lm | lm.1 u ≤ 1 }) := by
          ext lm; simp
        rw [heq]; exact isClosed_iInter (fun u =>
          (isClosed_le continuous_const ((continuous_apply u).comp continuous_fst)).inter
            (isClosed_le ((continuous_apply u).comp continuous_fst) continuous_const))
      have h2 : IsClosed { lm : (α → ℝ) × (β → ℝ) | ∀ r, 0 ≤ lm.2 r ∧ lm.2 r ≤ 1 } := by
        have heq : { lm : (α → ℝ) × (β → ℝ) | ∀ r, 0 ≤ lm.2 r ∧ lm.2 r ≤ 1 } =
            ⋂ r : β, ({ lm | 0 ≤ lm.2 r } ∩ { lm | lm.2 r ≤ 1 }) := by
          ext lm; simp
        rw [heq]; exact isClosed_iInter (fun r =>
          (isClosed_le continuous_const ((continuous_apply r).comp continuous_snd)).inter
            (isClosed_le ((continuous_apply r).comp continuous_snd) continuous_const))
      exact h1.inter h2
    have hsub : Y_set ⊆
        (Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) ×ˢ (Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)) :=
      fun ⟨l, m⟩ ⟨hl, hm⟩ => ⟨fun u _ => hl u, fun r _ => hm r⟩
    exact IsCompact.of_isClosed_subset
      ((isCompact_univ_pi (fun _ => isCompact_Icc)).prod
        (isCompact_univ_pi (fun _ => isCompact_Icc))) hclosed hsub
  let Φ : (α → β → ℝ) → ((α → ℝ) × (β → ℝ)) → ℝ := fun W lm =>
    (∑ u : α, ∑ r : β, W u r * (1 - lm.1 u - lm.2 r)) +
      (∑ u : α, lm.1 u * p u) + (∑ r : β, lm.2 r * q r)
  have hΦ_cont_l : ∀ lm, Continuous (fun W => Φ W lm) := fun lm => by
    dsimp [Φ]; refine Continuous.add (Continuous.add ?_ continuous_const) continuous_const
    exact continuous_finsetSum Finset.univ (fun u _ =>
      continuous_finsetSum Finset.univ (fun r _ =>
        Continuous.mul ((continuous_apply r).comp
          (@continuous_apply α (fun _ => β → ℝ) _ u)) continuous_const))
  have hΦ_cont_r : ∀ W, Continuous (fun lm => Φ W lm) := fun W => by
    dsimp [Φ]; refine Continuous.add (Continuous.add ?_ ?_) ?_
    · exact continuous_finsetSum Finset.univ (fun u _ =>
        continuous_finsetSum Finset.univ (fun r _ => continuous_const.mul ((continuous_const.sub
            ((continuous_apply u).comp continuous_fst)).sub
            ((continuous_apply r).comp continuous_snd))))
    · exact continuous_finsetSum Finset.univ (fun u _ =>
        ((continuous_apply u).comp continuous_fst).mul continuous_const)
    · exact continuous_finsetSum Finset.univ (fun r _ =>
        ((continuous_apply r).comp continuous_snd).mul continuous_const)
  have hΦ_qconc : ∀ lm ∈ Y_set, QuasiconcaveOn ℝ X_set (fun W => Φ W lm) := by
    intro lm _
    refine ConcaveOn.quasiconcaveOn ⟨hX_conv, fun W₁ _ W₂ _ c₁ c₂ _ _ hsum => le_of_eq ?_⟩
    dsimp [Φ]
    have hsum1 : ∑ u, lm.1 u * p u = c₁ * (∑ u, lm.1 u * p u) + c₂ * (∑ u, lm.1 u * p u) := by
      rw [← add_mul, hsum, one_mul]
    have hsum2 : ∑ r, lm.2 r * q r = c₁ * (∑ r, lm.2 r * q r) + c₂ * (∑ r, lm.2 r * q r) := by
      rw [← add_mul, hsum, one_mul]
    have hmain : ∑ u : α, ∑ r : β, (c₁ * W₁ u r + c₂ * W₂ u r) * (1 - lm.1 u - lm.2 r) =
        c₁ * (∑ u, ∑ r, W₁ u r * (1 - lm.1 u - lm.2 r)) +
        c₂ * (∑ u, ∑ r, W₂ u r * (1 - lm.1 u - lm.2 r)) := by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc c₁ • ((∑ u, ∑ r, W₁ u r * (1 - lm.1 u - lm.2 r)) + (∑ u, lm.1 u * p u) +
            (∑ r, lm.2 r * q r)) +
          c₂ • ((∑ u, ∑ r, W₂ u r * (1 - lm.1 u - lm.2 r)) + (∑ u, lm.1 u * p u) +
            (∑ r, lm.2 r * q r))
        = (c₁ * (∑ u, ∑ r, W₁ u r * (1 - lm.1 u - lm.2 r)) +
            c₂ * (∑ u, ∑ r, W₂ u r * (1 - lm.1 u - lm.2 r))) +
          (c₁ * (∑ u, lm.1 u * p u) + c₂ * (∑ u, lm.1 u * p u)) +
          (c₁ * (∑ r, lm.2 r * q r) + c₂ * (∑ r, lm.2 r * q r)) := by
            simp only [smul_eq_mul]; ring
      _ = _ := by rw [← hmain, ← hsum1, ← hsum2]
  have hΦ_qconv : ∀ W ∈ X_set, QuasiconvexOn ℝ Y_set (fun lm => Φ W lm) := by
    intro W _
    refine ConvexOn.quasiconvexOn ⟨hY_conv, fun lm₁ _ lm₂ _ c₁ c₂ _ _ hsum => le_of_eq ?_⟩
    dsimp [Φ]; have h1 : ∀ u r, 1 - (c₁ * lm₁.1 u + c₂ * lm₂.1 u) - (c₁ * lm₁.2 r + c₂ * lm₂.2 r) =
        c₁ * (1 - lm₁.1 u - lm₁.2 r) + c₂ * (1 - lm₂.1 u - lm₂.2 r) := fun u r => by
      linear_combination hsum.symm
    simp_rw [h1, mul_add, Finset.sum_add_distrib]
    have hw1 : ∑ u : α, ∑ r : β, W u r * (c₁ * (1 - lm₁.1 u - lm₁.2 r)) =
        c₁ * ∑ u, ∑ r, W u r * (1 - lm₁.1 u - lm₁.2 r) := by
      simp_rw [← mul_assoc, mul_comm _ c₁, mul_assoc, ← Finset.mul_sum]
    have hw2 : ∑ u : α, ∑ r : β, W u r * (c₂ * (1 - lm₂.1 u - lm₂.2 r)) =
        c₂ * ∑ u, ∑ r, W u r * (1 - lm₂.1 u - lm₂.2 r) := by
      simp_rw [← mul_assoc, mul_comm _ c₂, mul_assoc, ← Finset.mul_sum]
    have h4 : ∑ u : α, (c₁ * lm₁.1 u * p u + c₂ * lm₂.1 u * p u) =
        c₁ * ∑ u, lm₁.1 u * p u + c₂ * ∑ u, lm₂.1 u * p u := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
        (Finset.sum_congr rfl fun _ _ => by ring)
    have h5 : ∑ r : β, (c₁ * lm₁.2 r * q r + c₂ * lm₂.2 r * q r) =
        c₁ * ∑ r, lm₁.2 r * q r + c₂ * ∑ r, lm₂.2 r * q r := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
        (Finset.sum_congr rfl fun _ _ => by ring)
    simp_rw [add_mul]; rw [hw1, hw2, h4, h5]; ring
  obtain ⟨⟨lStar, mStar⟩, hlmStar, WStar, hWStar, hsaddle⟩ :=
    Sion.exists_isSaddlePointOn hY_ne hY_conv hY_compact
      (fun W _ => (hΦ_cont_r W).continuousOn.lowerSemicontinuousOn)
      (fun W hW => hΦ_qconv W hW) hX_conv hX_ne hX_compact
      (fun lm _ => (hΦ_cont_l lm).continuousOn.upperSemicontinuousOn)
      (fun lm hlm => hΦ_qconc lm hlm)
  have hmax : ∀ W ∈ X_set, Φ W (lStar, mStar) ≤ Φ WStar (lStar, mStar) :=
    fun W hW => hsaddle (lStar, mStar) hlmStar W hW
  have hmin : ∀ lm ∈ Y_set, Φ WStar (lStar, mStar) ≤ Φ WStar lm :=
    fun lm hlm => hsaddle lm hlm WStar hWStar
  have hW_upd : ∀ (u0 : α) (r0 : β) (c : ℝ),
      let W' : α → β → ℝ := fun u' r' => if u' = u0 ∧ r' = r0 then c else WStar u' r'
      Φ W' (lStar, mStar) - Φ WStar (lStar, mStar) =
        (c - WStar u0 r0) * (1 - lStar u0 - mStar r0) := by
    intro u0 r0 c W'; dsimp [Φ]; have h1 : (∑ u', ∑ r', W' u' r' * (1 - lStar u' - mStar r')) -
        (∑ u', ∑ r', WStar u' r' * (1 - lStar u' - mStar r')) =
        (c - WStar u0 r0) * (1 - lStar u0 - mStar r0) := by
      rw [← Finset.sum_sub_distrib]
      have hsub_u : ∀ u', (∑ r', W' u' r' * (1 - lStar u' - mStar r')) -
          (∑ r', WStar u' r' * (1 - lStar u' - mStar r')) =
          if u' = u0 then (c - WStar u0 r0) * (1 - lStar u0 - mStar r0) else 0 := fun u' => by
        by_cases hu' : u' = u0
        · rw [hu']; simp only [↓reduceIte]; rw [← Finset.sum_sub_distrib]
          have hsub_r : ∀ r', W' u0 r' * (1 - lStar u0 - mStar r') -
              WStar u0 r' * (1 - lStar u0 - mStar r') =
              if r' = r0 then (c - WStar u0 r0) * (1 - lStar u0 - mStar r0) else 0 := fun r' => by
            by_cases hr' : r' = r0
            · rw [hr']; dsimp [W']; simp; ring
            · dsimp [W']; simp [hr']
          simp only [hsub_r, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [hu', ↓reduceIte]; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun r' _ => by simp [W', hu']
      simp only [hsub_u, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hl_upd : ∀ (u0 : α) (c : ℝ), let l' : α → ℝ := fun u' => if u' = u0 then c else lStar u'
      Φ WStar (l', mStar) - Φ WStar (lStar, mStar) =
        (c - lStar u0) * (p u0 - ∑ r', WStar u0 r') := by
    intro u0 c l'; dsimp [Φ]; have h1 : (∑ u', ∑ r', WStar u' r' * (1 - l' u' - mStar r')) -
        (∑ u', ∑ r', WStar u' r' * (1 - lStar u' - mStar r')) =
        -(c - lStar u0) * ∑ r', WStar u0 r' := by
      rw [← Finset.sum_sub_distrib]
      have hsub_u : ∀ u', (∑ r', WStar u' r' * (1 - l' u' - mStar r')) -
          (∑ r', WStar u' r' * (1 - lStar u' - mStar r')) =
          if u' = u0 then -(c - lStar u0) * ∑ r', WStar u0 r' else 0 := fun u' => by
        by_cases hu' : u' = u0
        · rw [hu']; dsimp [l']; simp only [↓reduceIte]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r' _ => by ring
        · dsimp [l']; simp [hu']
      simp only [hsub_u, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ u', l' u' * p u') - (∑ u', lStar u' * p u') = (c - lStar u0) * p u0 := by
      rw [← Finset.sum_sub_distrib]; have hsub_u : ∀ u', l' u' * p u' - lStar u' * p u' =
          if u' = u0 then (c - lStar u0) * p u0 else 0 := fun u' => by
        by_cases hu' : u' = u0
        · rw [hu']; dsimp [l']; simp; ring
        · dsimp [l']; simp [hu']
      simp only [hsub_u, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hm_upd : ∀ (r0 : β) (c : ℝ), let m' : β → ℝ := fun r' => if r' = r0 then c else mStar r'
      Φ WStar (lStar, m') - Φ WStar (lStar, mStar) =
        (c - mStar r0) * (q r0 - ∑ u', WStar u' r0) := by
    intro r0 c m'; dsimp [Φ]; have h1 : (∑ u', ∑ r', WStar u' r' * (1 - lStar u' - m' r')) -
        (∑ u', ∑ r', WStar u' r' * (1 - lStar u' - mStar r')) =
        -(c - mStar r0) * ∑ u', WStar u' r0 := by
      rw [← Finset.sum_sub_distrib]
      have hsub_u : ∀ u', (∑ r', WStar u' r' * (1 - lStar u' - m' r')) -
          (∑ r', WStar u' r' * (1 - lStar u' - mStar r')) = -(c - mStar r0) * WStar u' r0 := by
        intro u'; rw [← Finset.sum_sub_distrib]
        have hsub_r : ∀ r', WStar u' r' * (1 - lStar u' - m' r') -
            WStar u' r' * (1 - lStar u' - mStar r') =
            if r' = r0 then -(c - mStar r0) * WStar u' r0 else 0 := fun r' => by
          by_cases hr' : r' = r0
          · rw [hr']; dsimp [m']; simp; ring
          · dsimp [m']; simp [hr']
        simp only [hsub_r, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hsub_u, ← Finset.mul_sum]
    have h2 : (∑ r', m' r' * q r') - (∑ r', mStar r' * q r') = (c - mStar r0) * q r0 := by
      rw [← Finset.sum_sub_distrib]; have hsub_r : ∀ r', m' r' * q r' - mStar r' * q r' =
          if r' = r0 then (c - mStar r0) * q r0 else 0 := fun r' => by
        by_cases hr' : r' = r0
        · rw [hr']; dsimp [m']; simp; ring
        · dsimp [m']; simp [hr']
      simp only [hsub_r, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have hW_lt2 : ∀ u r, WStar u r < 2 := by
    intro u r; by_contra hge
    have heq2 : WStar u r = 2 := le_antisymm (hWStar u r).2.1 (le_of_not_gt hge)
    have hrow_gt : p u < ∑ r', WStar u r' := by
      have h1 : (2 : ℝ) ≤ ∑ r', WStar u r' := heq2 ▸
        Finset.single_le_sum (fun r' _ => (hWStar u r').1) (Finset.mem_univ r)
      linarith [isProbDist_le_one hp u]
    have hcol_gt : q r < ∑ u', WStar u' r := by
      have h1 : (2 : ℝ) ≤ ∑ u', WStar u' r := heq2 ▸
        Finset.single_le_sum (fun u' _ => (hWStar u' r).1) (Finset.mem_univ u)
      linarith [isProbDist_le_one hq r]
    have hl1 : lStar u = 1 := by
      apply le_antisymm (hlmStar.1 u).2; by_contra hlt
      let l' : α → ℝ := fun u' => if u' = u then 1 else lStar u'
      have hlm' : (l', mStar) ∈ Y_set := ⟨fun u' => by
        dsimp [l']; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact hlmStar.1 u'], hlmStar.2⟩
      have hcmp := hmin (l', mStar) hlm'; have hdiff := hl_upd u 1
      have hneg : (1 - lStar u) * (p u - ∑ r', WStar u r') < 0 :=
        mul_neg_of_pos_of_neg (by linarith [lt_of_not_ge hlt]) (by linarith)
      linarith
    have hm1 : mStar r = 1 := by
      apply le_antisymm (hlmStar.2 r).2; by_contra hlt
      let m' : β → ℝ := fun r' => if r' = r then 1 else mStar r'
      have hlm' : (lStar, m') ∈ Y_set := ⟨hlmStar.1, fun r' => by
        dsimp [m']; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact hlmStar.2 r']⟩
      have hcmp := hmin (lStar, m') hlm'; have hdiff := hm_upd r 1
      have hneg : (1 - mStar r) * (q r - ∑ u', WStar u' r) < 0 :=
        mul_neg_of_pos_of_neg (by linarith [lt_of_not_ge hlt]) (by linarith)
      linarith
    let W' : α → β → ℝ := fun u' r' => if u' = u ∧ r' = r then 0 else WStar u' r'
    have hW' : W' ∈ X_set := fun u' r' => by
      dsimp [W']; split_ifs <;> [exact ⟨le_rfl, by norm_num, fun _ => rfl⟩; exact hWStar u' r']
    have hcmp := hmax W' hW'; have hdiff := hW_upd u r 0
    have hpos : 0 < (0 - WStar u r) * (1 - lStar u - mStar r) := by rw [heq2, hl1, hm1]; norm_num
    linarith
  have hcover : ∀ u r, E u r = true → 1 ≤ lStar u + mStar r := by
    intro u r hE; by_contra hlt; have hlt' : lStar u + mStar r < 1 := lt_of_not_ge hlt
    let W' : α → β → ℝ := fun u' r' => if u' = u ∧ r' = r then 2 else WStar u' r'
    have hW' : W' ∈ X_set := fun u' r' => by
      dsimp [W']; split_ifs with hpair
      · refine ⟨by norm_num, le_rfl, fun hEf => ?_⟩
        rw [hpair.1, hpair.2, hE] at hEf; exact Bool.noConfusion hEf
      · exact hWStar u' r'
    have hcmp := hmax W' hW'; have hdiff := hW_upd u r 2
    have hpos : 0 < (2 - WStar u r) * (1 - lStar u - mStar r) :=
      mul_pos (sub_pos.mpr (hW_lt2 u r)) (by linarith)
    linarith
  have hcomp_slack : ∀ u r, WStar u r * (1 - lStar u - mStar r) = 0 := by
    intro u r; by_cases hW0 : WStar u r = 0
    · simp [hW0]
    · have hW_pos : 0 < WStar u r := lt_of_le_of_ne (hWStar u r).1 (Ne.symm hW0)
      have hE : E u r = true := by
        by_contra hEf; exact hW0 ((hWStar u r).2.2 (Bool.eq_false_iff.mpr hEf))
      have hge1 := hcover u r hE; have hle1 : lStar u + mStar r ≤ 1 := by
        by_contra hgt1; have hgt1' : 1 < lStar u + mStar r := lt_of_not_ge hgt1
        let W' : α → β → ℝ := fun u' r' => if u' = u ∧ r' = r then 0 else WStar u' r'
        have hW' : W' ∈ X_set := fun u' r' => by
          dsimp [W']; split_ifs <;> [exact ⟨le_rfl, by norm_num, fun _ => rfl⟩; exact hWStar u' r']
        have hcmp := hmax W' hW'; have hdiff := hW_upd u r 0
        have hpos : 0 < (0 - WStar u r) * (1 - lStar u - mStar r) := by
          have : 0 < -(1 - lStar u - mStar r) := by { linarith }; nlinarith
        linarith
      rw [show 1 - lStar u - mStar r = 0 by linarith, mul_zero]
  have hl_pos_row : ∀ u, 0 < lStar u → p u ≤ ∑ r, WStar u r := fun u hlu => by
    by_contra hlt; let l' : α → ℝ := fun u' => if u' = u then 0 else lStar u'
    have hcmp := hmin (l', mStar) ⟨fun u' => by
      dsimp [l']; split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hlmStar.1 u'], hlmStar.2⟩
    have hdiff := hl_upd u 0; have hneg : (0 - lStar u) * (p u - ∑ r', WStar u r') < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith [lt_of_not_ge hlt])
    linarith
  have hm_pos_col : ∀ r, 0 < mStar r → q r ≤ ∑ u, WStar u r := fun r hmr => by
    by_contra hlt; let m' : β → ℝ := fun r' => if r' = r then 0 else mStar r'
    have hcmp := hmin (lStar, m') ⟨hlmStar.1, fun r' => by
      dsimp [m']; split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hlmStar.2 r']⟩
    have hdiff := hm_upd r 0; have hneg : (0 - mStar r) * (q r - ∑ u', WStar u' r) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith [lt_of_not_ge hlt])
    linarith
  have hrow_eq_if_col : ∀ u r, 0 < WStar u r → 0 < lStar u → ∑ u', WStar u' r ≤ q r := by
    intro u r hW_pos hlu; have hm_lt1 : mStar r < 1 := by
      rcases mul_eq_zero.mp (hcomp_slack u r) with h0 | h0 <;> linarith
    by_contra hgt; let m' : β → ℝ := fun r' => if r' = r then 1 else mStar r'
    have hcmp := hmin (lStar, m') ⟨hlmStar.1, fun r' => by
      dsimp [m']; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact hlmStar.2 r']⟩
    have hdiff := hm_upd r 1; have hneg : (1 - mStar r) * (q r - ∑ u', WStar u' r) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith [lt_of_not_ge hgt])
    linarith
  have hcol_eq_if_row : ∀ u r, 0 < WStar u r → 0 < mStar r → ∑ r', WStar u r' ≤ p u := by
    intro u r hW_pos hmr; have hl_lt1 : lStar u < 1 := by
      rcases mul_eq_zero.mp (hcomp_slack u r) with h0 | h0 <;> linarith
    by_contra hgt; let l' : α → ℝ := fun u' => if u' = u then 1 else lStar u'
    have hcmp := hmin (l', mStar) ⟨fun u' => by
      dsimp [l']; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact hlmStar.1 u'], hlmStar.2⟩
    have hdiff := hl_upd u 1; have hneg : (1 - lStar u) * (p u - ∑ r', WStar u r') < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith [lt_of_not_ge hgt])
    linarith
  let α_u : α → ℝ := fun u => if ∑ r', WStar u r' = 0 then 1 else min 1 (p u / ∑ r', WStar u r')
  let β_r : β → ℝ := fun r => if ∑ u', WStar u' r = 0 then 1 else min 1 (q r / ∑ u', WStar u' r)
  have hscale_bd : ∀ (S a : ℝ), 0 ≤ S → 0 ≤ a →
      0 ≤ (if S = 0 then 1 else min 1 (a / S)) ∧
        (if S = 0 then 1 else min 1 (a / S)) ≤ 1 := fun S a hS ha => by
    split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩;
      exact ⟨le_min zero_le_one (div_nonneg ha hS), min_le_left _ _⟩]
  have hα_nn : ∀ u, 0 ≤ α_u u := fun u =>
    (hscale_bd _ (p u) (Finset.sum_nonneg fun r' _ => (hWStar u r').1) (hp.1 u)).1
  have hα_le1 : ∀ u, α_u u ≤ 1 := fun u =>
    (hscale_bd _ (p u) (Finset.sum_nonneg fun r' _ => (hWStar u r').1) (hp.1 u)).2
  have hβ_nn : ∀ r, 0 ≤ β_r r := fun r =>
    (hscale_bd _ (q r) (Finset.sum_nonneg fun u' _ => (hWStar u' r).1) (hq.1 r)).1
  have hβ_le1 : ∀ r, β_r r ≤ 1 := fun r =>
    (hscale_bd _ (q r) (Finset.sum_nonneg fun u' _ => (hWStar u' r).1) (hq.1 r)).2
  let Wtilde : α → β → ℝ := fun u r => WStar u r * α_u u * β_r r
  have hWt_nn : ∀ u r, 0 ≤ Wtilde u r := fun u r =>
    mul_nonneg (mul_nonneg (hWStar u r).1 (hα_nn u)) (hβ_nn r)
  have hWt_zero : ∀ u r, E u r = false → Wtilde u r = 0 := fun u r hE => by
    dsimp [Wtilde]; rw [(hWStar u r).2.2 hE, zero_mul, zero_mul]
  have hcap : ∀ (S a : ℝ), 0 ≤ S → 0 ≤ a → S * (if S = 0 then 1 else min 1 (a / S)) ≤ a :=
    fun S a hS ha => by
      split_ifs with h0
      · simp [h0, ha]
      · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hS) (mul_div_cancel₀ _ h0).le
  have hWt_row_le : ∀ u, ∑ r, Wtilde u r ≤ p u := fun u => le_trans (by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun r _ =>
      (mul_le_mul_of_nonneg_left (hβ_le1 r) (mul_nonneg (hWStar u r).1 (hα_nn u))).trans_eq
        (mul_one _))
    (hcap _ _ (Finset.sum_nonneg fun r _ => (hWStar u r).1) (hp.1 u))
  have hWt_col_le : ∀ r, ∑ u, Wtilde u r ≤ q r := fun r => le_trans (by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun u _ => by
      have h1 := mul_le_mul_of_nonneg_left (hα_le1 u) (hWStar u r).1
      rw [mul_one] at h1; exact mul_le_mul_of_nonneg_right h1 (hβ_nn r))
    (hcap _ _ (Finset.sum_nonneg fun u _ => (hWStar u r).1) (hq.1 r))
  have hsat : ∀ (S a : ℝ), 0 ≤ S → 0 ≤ a → a ≤ S →
      S * (if S = 0 then 1 else min 1 (a / S)) = a := fun S a hS ha haS => by
    by_cases ha0 : a = 0
    · subst ha0; split_ifs with h0 <;> simp [h0]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS (fun h0 => ha0 (le_antisymm (by linarith) ha))
      simp only [hS_pos.ne', ↓reduceIte]
      rw [min_eq_right ((div_le_one hS_pos).mpr haS), mul_div_cancel₀ _ hS_pos.ne']
  have hWt_row_eq : ∀ u, 0 < lStar u → ∑ r, Wtilde u r = p u := fun u hlu => by
    have hsum_eq : ∑ r, Wtilde u r = (∑ r, WStar u r) * α_u u := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_; by_cases hW0 : WStar u r = 0
      · simp [Wtilde, hW0]
      · have hWr : 0 < WStar u r := lt_of_le_of_ne (hWStar u r).1 (Ne.symm hW0)
        have hcol_pos : 0 < ∑ u', WStar u' r := lt_of_lt_of_le hWr
          (Finset.single_le_sum (fun u' _ => (hWStar u' r).1) (Finset.mem_univ u))
        have hβ1 : β_r r = 1 := by
          dsimp [β_r]; simp only [hcol_pos.ne', ↓reduceIte]
          exact min_eq_left ((le_div_iff₀ hcol_pos).mpr (by linarith [hrow_eq_if_col u r hWr hlu]))
        simp [Wtilde, hβ1]
    rw [hsum_eq]; exact hsat _ _ (Finset.sum_nonneg fun r _ => (hWStar u r).1) (hp.1 u)
      (hl_pos_row u hlu)
  have hWt_col_eq : ∀ r, 0 < mStar r → ∑ u, Wtilde u r = q r := fun r hmr => by
    have hsum_eq : ∑ u, Wtilde u r = (∑ u, WStar u r) * β_r r := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_; by_cases hW0 : WStar u r = 0
      · simp [Wtilde, hW0]
      · have hWr : 0 < WStar u r := lt_of_le_of_ne (hWStar u r).1 (Ne.symm hW0)
        have hrow_pos : 0 < ∑ r', WStar u r' := lt_of_lt_of_le hWr
          (Finset.single_le_sum (fun r' _ => (hWStar u r').1) (Finset.mem_univ r))
        have hα1 : α_u u = 1 := by
          dsimp [α_u]; simp only [hrow_pos.ne', ↓reduceIte]
          exact min_eq_left ((le_div_iff₀ hrow_pos).mpr (by linarith [hcol_eq_if_row u r hWr hmr]))
        simp [Wtilde, hα1]
    rw [hsum_eq]; exact hsat _ _ (Finset.sum_nonneg fun u _ => (hWStar u r).1) (hq.1 r)
      (hm_pos_col r hmr)
  have hWt_sum_eq : ∑ u, ∑ r, Wtilde u r = (∑ u, lStar u * p u) + ∑ r, mStar r * q r := by
    have h1 : ∀ u r, Wtilde u r = Wtilde u r * (lStar u + mStar r) := fun u r => by
      by_cases hW0 : WStar u r = 0
      · simp [Wtilde, hW0]
      · rcases mul_eq_zero.mp (hcomp_slack u r) with h0 | h0
        · exact False.elim (hW0 h0)
        · rw [show lStar u + mStar r = 1 by linarith, mul_one]
    calc ∑ u, ∑ r, Wtilde u r = ∑ u, ∑ r, Wtilde u r * (lStar u + mStar r) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => h1 u r
      _ = (∑ u, lStar u * ∑ r, Wtilde u r) + (∑ r, mStar r * ∑ u, Wtilde u r) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun u _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring) ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = (∑ u, lStar u * p u) + (∑ r, mStar r * q r) := by
          refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun u _ => ?_)
            (Finset.sum_congr rfl fun r _ => ?_)
          · by_cases hl0 : lStar u = 0
            · simp [hl0]
            · rw [hWt_row_eq u (lt_of_le_of_ne (hlmStar.1 u).1 (Ne.symm hl0))]
          · by_cases hm0 : mStar r = 0
            · simp [hm0]
            · rw [hWt_col_eq r (lt_of_le_of_ne (hlmStar.2 r).1 (Ne.symm hm0))]
  let pts : Finset ℝ := ({0, 1} : Finset ℝ) ∪
    Finset.univ.image (fun u : α => 1 - lStar u) ∪ Finset.univ.image mStar
  let Tlist : List ℝ := pts.sort (· ≤ ·)
  have hT_0 : (0 : ℝ) ∈ Tlist := (Finset.mem_sort _).mpr (by simp [pts])
  have hT_1 : (1 : ℝ) ∈ Tlist := (Finset.mem_sort _).mpr (by simp [pts])
  have hT_head : ∀ t ∈ Tlist, 0 ≤ t ∧ t ≤ 1 := fun t ht => by
    rw [Finset.mem_sort] at ht
    simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at ht
    rcases ht with ((rfl | rfl) | ⟨u, rfl⟩) | ⟨r, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by linarith [(hlmStar.1 u).2], by linarith [(hlmStar.1 u).1]⟩
    · exact hlmStar.2 r
  have hT_l : ∀ u, 1 - lStar u ∈ Tlist := fun u => (Finset.mem_sort _).mpr
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
  have hT_m : ∀ r, mStar r ∈ Tlist := fun r => (Finset.mem_sort _).mpr
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  have hT_pair : Tlist.Pairwise (· ≤ ·) := Finset.pairwise_sort pts (· ≤ ·)
  have h_one_sub_l := bipartite_thresh_sum Tlist hT_pair hT_head hT_0 hT_1 (fun u => 1 - lStar u) p
    (fun u => by linarith [(hlmStar.1 u).2]) (fun u => by linarith [(hlmStar.1 u).1]) hT_l
  have h_m := bipartite_thresh_sum Tlist hT_pair hT_head hT_0 hT_1 mStar q
    (fun r => (hlmStar.2 r).1) (fun r => (hlmStar.2 r).2) hT_m
  have hlen2 : 2 ≤ Tlist.length := by
    obtain ⟨i0, hi0_lt, hi0⟩ := List.mem_iff_getElem.mp hT_0
    obtain ⟨i1, hi1_lt, hi1⟩ := List.mem_iff_getElem.mp hT_1
    have : i0 ≠ i1 := fun heq => by subst heq; linarith
    omega
  have hT_tot : ∑ k ∈ Finset.range (Tlist.length - 1),
      (Tlist.getD (k + 1) 1 - Tlist.getD k 0) = 1 := by
    have ht := threshold_sum_integral (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one)
      (fun _ => le_rfl) Tlist hT_pair hT_head hT_0 hT_1 (fun _ => hT_1) ()
    calc ∑ k ∈ Finset.range (Tlist.length - 1), (Tlist.getD (k + 1) 1 - Tlist.getD k 0)
        = ∑ k ∈ Finset.range (Tlist.length - 1), (Tlist.getD (k + 1) 1 - Tlist.getD k 0) *
            (if Tlist.getD (k + 1) 1 ≤ (1 : ℝ) then 1 else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk_lt : k < Tlist.length - 1 := Finset.mem_range.mp hk
          have hk1_lt : k + 1 < Tlist.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1_lt]
          simp [(hT_head Tlist[k + 1] (List.getElem_mem hk1_lt)).2]
      _ = 1 := ht.symm
  have hdiff_le_eps : 1 - ((∑ u, lStar u * p u) + (∑ r, mStar r * q r)) ≤ ε := by
    have h1eq : 1 - ∑ u, lStar u * p u = ∑ u, (1 - lStar u) * p u := by
      calc 1 - ∑ u, lStar u * p u = (∑ u, p u) - ∑ u, lStar u * p u := by rw [hp.2]
        _ = ∑ u, (p u - lStar u * p u) := (Finset.sum_sub_distrib _ _).symm
        _ = ∑ u, (1 - lStar u) * p u := Finset.sum_congr rfl fun u _ => by ring
    have hcomb : 1 - ((∑ u, lStar u * p u) + (∑ r, mStar r * q r)) =
        ∑ k ∈ Finset.range (Tlist.length - 1), (Tlist.getD (k + 1) 1 - Tlist.getD k 0) *
          ((∑ u ∈ Finset.univ.filter (fun u => Tlist.getD (k + 1) 1 ≤ 1 - lStar u), p u) -
           (∑ r ∈ Finset.univ.filter (fun r => Tlist.getD (k + 1) 1 ≤ mStar r), q r)) := by
      rw [show 1 - ((∑ u, lStar u * p u) + ∑ r, mStar r * q r) =
        (∑ u, (1 - lStar u) * p u) - ∑ r, mStar r * q r by linarith,
        h_one_sub_l, h_m, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hcomb]; refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (by rw [← Finset.sum_mul, hT_tot, one_mul])
    have hk_lt : k < Tlist.length - 1 := Finset.mem_range.mp hk
    have hstep_nn : 0 ≤ Tlist.getD (k + 1) 1 - Tlist.getD k 0 := by
      have hk1_lt : k + 1 < Tlist.length := by omega
      have hk_lt' : k < Tlist.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk1_lt, List.getElem?_eq_getElem hk_lt']
      have hpair_k : Tlist[k] ≤ Tlist[k + 1] :=
        List.pairwise_iff_getElem.mp hT_pair k (k + 1) hk_lt' hk1_lt (Nat.lt_succ_self k)
      dsimp; linarith
    let Ck := Finset.univ.filter (fun u => Tlist.getD (k + 1) 1 ≤ 1 - lStar u)
    have hsubN : Finset.univ.filter (fun r => ∃ u ∈ Ck, E u r = true) ⊆
        Finset.univ.filter (fun r => Tlist.getD (k + 1) 1 ≤ mStar r) := fun r hr => by
      rcases (Finset.mem_filter.mp hr).2 with ⟨u, huC, hE⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,
        by linarith [(Finset.mem_filter.mp huC).2, hcover u r hE]⟩
    have hq_le := Finset.sum_le_sum_of_subset_of_nonneg hsubN fun r _ _ => hq.1 r
    exact mul_le_mul_of_nonneg_left (le_trans (by linarith) (hhall Ck)) hstep_nn
  let p' : α → ℝ := fun u => p u - ∑ r, Wtilde u r; let q' : β → ℝ := fun r => q r - ∑ u, Wtilde u r
  let Δ : ℝ := 1 - ∑ u, ∑ r, Wtilde u r
  have hp'_nn : ∀ u, 0 ≤ p' u := fun u => sub_nonneg.mpr (hWt_row_le u)
  have hq'_nn : ∀ r, 0 ≤ q' r := fun r => sub_nonneg.mpr (hWt_col_le r)
  have hp'_sum : ∑ u, p' u = Δ := by dsimp [p', Δ]; rw [Finset.sum_sub_distrib, hp.2]
  have hq'_sum : ∑ r, q' r = Δ := by
    dsimp [q', Δ]; rw [Finset.sum_sub_distrib, hq.2, Finset.sum_comm]
  have hΔ_le : Δ ≤ ε := by dsimp [Δ]; linarith
  by_cases hΔ0 : Δ = 0
  · refine ⟨Wtilde, hWt_nn, fun u => ?_, fun r => ?_, ?_⟩
    · have hp'0 : p' u ≤ 0 := by
        simpa [hp'_sum, hΔ0] using Finset.single_le_sum (fun u' _ => hp'_nn u') (Finset.mem_univ u)
      dsimp [p'] at hp'0; linarith [hp'_nn u]
    · have hq'0 : q' r ≤ 0 := by
        simpa [hq'_sum, hΔ0] using Finset.single_le_sum (fun r' _ => hq'_nn r') (Finset.mem_univ r)
      dsimp [q'] at hq'0; linarith [hq'_nn r]
    · have hzero : (∑ u : α, ∑ r : β, (if E u r = true then 0 else Wtilde u r)) = 0 :=
        Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun r _ => by
          by_cases hE : E u r = true <;> simp [hE, hWt_zero u r]))
      linarith
  · have hΔ_nn : 0 ≤ Δ := by rw [← hp'_sum]; exact Finset.sum_nonneg (fun u _ => hp'_nn u)
    have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
    let Wfull : α → β → ℝ := fun u r => Wtilde u r + p' u * q' r / Δ
    refine ⟨Wfull, fun u r => add_nonneg (hWt_nn u r) (div_nonneg (mul_nonneg (hp'_nn u) (hq'_nn r))
      hΔ_pos.le), fun u => ?_, fun r => ?_, ?_⟩
    · calc ∑ r, (Wtilde u r + p' u * q' r / Δ)
          = (∑ r, Wtilde u r) + p' u * (∑ r, q' r) / Δ := by
            rw [Finset.sum_add_distrib, ← umt2_sum_div, ← Finset.mul_sum]
        _ = (∑ r, Wtilde u r) + p' u := by
            rw [hq'_sum, mul_div_assoc, div_self hΔ_pos.ne', mul_one]
        _ = p u := by dsimp [p']; ring
    · calc ∑ u, (Wtilde u r + p' u * q' r / Δ)
          = (∑ u, Wtilde u r) + (∑ u, p' u) * q' r / Δ := by
            rw [Finset.sum_add_distrib, ← umt2_sum_div, ← Finset.sum_mul]
        _ = (∑ u, Wtilde u r) + q' r := by
            rw [hp'_sum, mul_comm Δ, mul_div_assoc, div_self hΔ_pos.ne', mul_one]
        _ = q r := by dsimp [q']; ring
    · calc ∑ u : α, ∑ r : β, (if E u r = true then 0 else Wfull u r)
          = ∑ u : α, ∑ r : β, (if E u r = true then 0 else p' u * q' r / Δ) := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun r _ => ?_))
            by_cases hE : E u r = true
            · simp [hE]
            · simp only [hE, Wfull]
              rw [hWt_zero u r (Bool.eq_false_iff.mpr hE), zero_add]
        _ ≤ ∑ u : α, ∑ r : β, p' u * q' r / Δ := by
            refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun r _ => ?_)); split_ifs
            · exact div_nonneg (mul_nonneg (hp'_nn u) (hq'_nn r)) hΔ_pos.le
            · exact le_rfl
        _ = (∑ u, p' u) * (∑ r, q' r) / Δ := by
            simp_rw [← umt2_sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = Δ := by rw [hp'_sum, hq'_sum, mul_div_assoc, div_self hΔ_pos.ne', mul_one]
        _ ≤ ε := hΔ_le

/-- Type of balanced partitions `f : Fin (K * L) → Fin K` with every fiber of size `L`. -/
abbrev BalMap (K L : ℕ) : Type :=
  { f : Fin (K * L) → Fin K //
    ∀ j : Fin K, (Finset.univ.filter (fun u : Fin (K * L) => f u = j)).card = L }
instance instFintypeBalMap (K L : ℕ) : Fintype (BalMap K L) :=
  inferInstanceAs (Fintype { f : Fin (K * L) → Fin K //
    ∀ j : Fin K, (Finset.univ.filter (fun u : Fin (K * L) => f u = j)).card = L })
instance instDecidableEqBalMap (K L : ℕ) : DecidableEq (BalMap K L) :=
  inferInstanceAs (DecidableEq { f : Fin (K * L) → Fin K //
    ∀ j : Fin K, (Finset.univ.filter (fun u : Fin (K * L) => f u = j)).card = L })
lemma balMap_nonempty (K L : ℕ) (_hK : 0 < K) (hL : 0 < L) : Nonempty (BalMap K L) := by
  refine ⟨⟨fun u => ⟨u.1 / L, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩,
    fun j => ?_⟩⟩
  have hbij : Finset.univ.filter (fun u : Fin (K * L) =>
      (⟨u.1 / L, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩ : Fin K) = j) =
      Finset.univ.image (fun r : Fin L => (⟨j.1 * L + r.1, by
          have : j.1 * L + r.1 < (j.1 + 1) * L := by
            rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.2 _
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right L j.2)⟩ : Fin (K * L))) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Finset.mem_image]
    constructor
    · intro hu; refine ⟨⟨u.1 % L, Nat.mod_lt u.1 hL⟩, ?_⟩
      dsimp at hu ⊢; rw [← hu, mul_comm _ L, Nat.div_add_mod]
    · rintro ⟨r, hr⟩; rw [← hr, Nat.add_comm, Nat.add_mul_div_right _ _ hL,
        Nat.div_eq_of_lt r.2, zero_add]
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => by
    have : j.1 * L + a.1 = j.1 * L + b.1 := Fin.ext_iff.mp hab
    exact Fin.ext (by omega)), Finset.card_fin]
private lemma balMap_fiber_count (K L : ℕ) (_hK : 0 < K) (_hL : 0 < L)
    (C : Finset (Fin (K * L))) :
    (Finset.univ.filter (fun fj : BalMap K L × Fin K =>
      ∀ u ∈ C, fj.1.1 u ≠ fj.2)).card * Nat.choose (K * L) L =
      (Fintype.card (BalMap K L) * K) * Nat.choose (K * L - C.card) L := by
  let N := K * L; let G := Equiv.Perm (Fin N)
  let act : G → BalMap K L → BalMap K L := fun π f =>
    ⟨fun u => f.1 (π.symm u), fun j => by
      have hbij : Finset.univ.filter (fun u => f.1 (π.symm u) = j) =
          (Finset.univ.filter (fun u => f.1 u = j)).map π.toEmbedding := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.toEmbedding_apply]; constructor
        · intro hu; exact ⟨π.symm u, hu, π.apply_symm_apply u⟩
        · rintro ⟨v, hv, rfl⟩; simpa using hv
      rw [hbij, Finset.card_map, f.2 j]⟩
  have hact_bij : ∀ π : G, Function.Bijective (act π) := fun π =>
    ⟨fun a b hab => Subtype.ext (funext (fun u => by
      have hval := congrFun (congrArg Subtype.val hab) (π u)
      dsimp only [act] at hval; rw [π.symm_apply_apply] at hval; exact hval)),
     fun b => ⟨act π.symm b, Subtype.ext (funext (fun u => by simp [act]))⟩⟩
  let S_miss := Finset.univ.filter (fun fj : BalMap K L × Fin K => ∀ u ∈ C, fj.1.1 u ≠ fj.2)
  have hLHS : Fintype.card G * S_miss.card =
      ∑ fj : BalMap K L × Fin K, (Finset.univ.filter (fun π : G =>
        ∀ u ∈ C, fj.1.1 (π.symm u) ≠ fj.2)).card := by
    calc
      Fintype.card G * S_miss.card
          = ∑ π : G, S_miss.card := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ π : G, (Finset.univ.filter (fun fj : BalMap K L × Fin K =>
            ∀ u ∈ C, (act π fj.1).1 u ≠ fj.2)).card := by
          refine Finset.sum_congr rfl (fun π _ => ?_)
          let eπ : BalMap K L × Fin K ≃ BalMap K L × Fin K :=
            ⟨fun fj => (act π.symm fj.1, fj.2), fun fj => (act π fj.1, fj.2),
             fun fj => Prod.ext (Subtype.ext (funext fun u => by simp [act])) rfl,
             fun fj => Prod.ext (Subtype.ext (funext fun u => by simp [act])) rfl⟩
          rw [← Finset.card_map eπ.toEmbedding]; congr 1; ext ⟨f, j⟩
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply, S_miss]
          constructor
          · rintro ⟨⟨f0, j0⟩, h0, heq⟩
            obtain ⟨hf0, hj0⟩ := Prod.ext_iff.mp heq; dsimp [eπ] at hf0 hj0; subst hj0
            intro u hu; rw [← hf0]; simpa [act] using h0 u hu
          · intro hfj; refine ⟨(act π f, j), fun u hu => hfj u hu, ?_⟩
            exact Prod.ext (Subtype.ext (funext fun u => by simp [eπ, act])) rfl
      _ = ∑ π : G, ∑ fj : BalMap K L × Fin K,
            (if ∀ u ∈ C, fj.1.1 (π.symm u) ≠ fj.2 then 1 else 0) := by
          refine Finset.sum_congr rfl (fun π _ => ?_); rw [Finset.card_filter]
      _ = ∑ fj : BalMap K L × Fin K, ∑ π : G,
            (if ∀ u ∈ C, fj.1.1 (π.symm u) ≠ fj.2 then 1 else 0) := Finset.sum_comm
      _ = _ := by refine Finset.sum_congr rfl (fun fj _ => ?_); rw [Finset.card_filter]
  have hperm_fiber : ∀ (F S₁ S₂ : Finset (Fin N)), F.card = L → S₁.card = L → S₂.card = L →
      (Finset.univ.filter (fun π : G => F.image π = S₁)).card =
      (Finset.univ.filter (fun π : G => F.image π = S₂)).card := by
    intro F S₁ S₂ _ hS₁ hS₂
    have hcomp_card : (Finset.univ \ S₁).card = (Finset.univ \ S₂).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁),
        Finset.card_sdiff_of_subset (Finset.subset_univ S₂),
        Finset.card_univ, Fintype.card_fin, hS₁, hS₂]
    let eS : S₁ ≃ S₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS₁, hS₂])
    let eSc : (Finset.univ \ S₁ : Finset (Fin N)) ≃ (Finset.univ \ S₂ : Finset (Fin N)) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card])
    let σ : G :=
      { toFun := fun x => if hx : x ∈ S₁ then (eS ⟨x, hx⟩).1 else
          (eSc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
        invFun := fun y => if hy : y ∈ S₂ then (eS.symm ⟨y, hy⟩).1 else
          (eSc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ S₁
          · have hmem : (eS ⟨x, hx⟩).1 ∈ S₂ := (eS ⟨x, hx⟩).2; simp [hx, hmem]
          · have hmem : (eSc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 ∉ S₂ :=
              (Finset.mem_sdiff.mp (eSc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
            simp [hx, hmem]
        right_inv := fun y => by
          by_cases hy : y ∈ S₂
          · have hmem : (eS.symm ⟨y, hy⟩).1 ∈ S₁ := (eS.symm ⟨y, hy⟩).2; simp [hy, hmem]
          · have hmem : (eSc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 ∉ S₁ :=
              (Finset.mem_sdiff.mp (eSc.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
            simp [hy, hmem] }
    have hσ_img : S₁.image σ = S₂ := by
      ext y; simp only [Finset.mem_image]; constructor
      · rintro ⟨x, hx, rfl⟩
        change (if hx' : x ∈ S₁ then (eS ⟨x, hx'⟩).1 else _) ∈ S₂
        simp only [hx, ↓reduceDIte]; exact (eS ⟨x, hx⟩).2
      · intro hy; refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
        change (if hy' : y ∈ S₂ then (eS.symm ⟨y, hy'⟩).1 else _) ∈ S₁
        simp only [hy, ↓reduceDIte]; exact (eS.symm ⟨y, hy⟩).2
    let mulσ : G ≃ G := Equiv.mulLeft σ; rw [← Finset.card_map mulσ.toEmbedding]; congr 1; ext π
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    have hmul_eq : ∀ a : G, mulσ a = σ * a := fun _ => rfl; simp_rw [hmul_eq]
    constructor
    · rintro ⟨π₀, hπ₀, rfl⟩; rw [← hσ_img, ← hπ₀]; ext y; simp [G]
    · intro hπ
      refine ⟨σ⁻¹ * π, ?_, by simp⟩
      have heq : (F.image π).image σ.symm = S₂.image σ.symm := by rw [hπ]
      have h1 : (F.image π).image σ.symm = F.image (σ⁻¹ * π) := by
        ext y; simp only [Finset.mem_image, G, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        constructor
        · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b, hb, rfl⟩
        · rintro ⟨b, hb, rfl⟩; exact ⟨π b, ⟨b, hb, rfl⟩, rfl⟩
      have h2 : S₂.image σ.symm = S₁ := by
        rw [← hσ_img]; ext x; simp only [Finset.mem_image]; constructor
        · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩; simpa [G] using ha
        · intro hx; exact ⟨σ x, ⟨x, hx, rfl⟩, σ.symm_apply_apply x⟩
      rwa [h1, h2] at heq
  have hfixed_fj : ∀ fj : BalMap K L × Fin K,
      (Finset.univ.filter (fun π : G => ∀ u ∈ C, fj.1.1 (π.symm u) ≠ fj.2)).card *
        Nat.choose N L = Fintype.card G * Nat.choose (N - C.card) L := by
    intro ⟨f, j⟩; let F := Finset.univ.filter (fun u : Fin N => f.1 u = j)
    have hF_card : F.card = L := f.2 j; let P_all := (Finset.univ : Finset (Fin N)).powersetCard L
    let P_miss := (Finset.univ \ C).powersetCard L
    have hP_all_card : P_all.card = Nat.choose N L := by
      simp [P_all, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hP_miss_card : P_miss.card = Nat.choose (N - C.card) L := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ C),
        Finset.card_univ, Fintype.card_fin]
    have hdisj : ∀ (π : G), (∀ u ∈ C, f.1 (π.symm u) ≠ j) ↔ F.image π ∈ P_miss := by
      intro π
      simp only [P_miss, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_image, F, Finset.mem_filter]
      refine ⟨fun h => ⟨?_, by rw [Finset.card_image_of_injective _ π.injective, hF_card]⟩,
        fun ⟨hsub, _⟩ u hu heq => ?_⟩
      · rintro y ⟨x, hx, rfl⟩; intro hyC; exact h (π x) hyC (by rw [π.symm_apply_apply]; exact hx)
      · exact hsub ⟨π.symm u, heq, π.apply_symm_apply u⟩ hu
    have hpart_all : Finset.univ = P_all.biUnion (fun S => Finset.univ.filter (fun π : G =>
        F.image π = S)) := by
      ext π
      simp only [Finset.mem_univ, Finset.mem_biUnion, P_all, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, Finset.mem_filter, true_iff]
      exact ⟨F.image π, by rw [Finset.card_image_of_injective _ π.injective, hF_card], rfl⟩
    have hpart_miss : Finset.univ.filter (fun π : G => ∀ u ∈ C, f.1 (π.symm u) ≠ j) =
        P_miss.biUnion (fun S => Finset.univ.filter (fun π : G => F.image π = S)) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h; exact ⟨F.image π, (hdisj π).mp h, rfl⟩
      · rintro ⟨S, hS, rfl⟩; exact (hdisj π).mpr hS
    have hdisj_bi : ∀ S₁ ∈ P_all, ∀ S₂ ∈ P_all, S₁ ≠ S₂ →
        Disjoint (Finset.univ.filter (fun π : G => F.image π = S₁))
          (Finset.univ.filter (fun π : G => F.image π = S₂)) := by
      intro S₁ _ S₂ _ hne; rw [Finset.disjoint_left]
      intro π h1 h2; have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      exact hne this
    have hG_eq : Fintype.card G = ∑ S ∈ P_all,
        (Finset.univ.filter (fun π : G => F.image π = S)).card := by
      (conv_lhs => rw [← Finset.card_univ, hpart_all]); exact Finset.card_biUnion hdisj_bi
    have hM_eq : (Finset.univ.filter (fun π : G => ∀ u ∈ C, f.1 (π.symm u) ≠ j)).card =
        ∑ S ∈ P_miss, (Finset.univ.filter (fun π : G => F.image π = S)).card := by
      rw [hpart_miss]; exact Finset.card_biUnion (fun S₁ h1 S₂ h2 => hdisj_bi S₁
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp h1).2⟩)
        S₂ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp h2).2⟩))
    have hS0 : ∃ S₀ ∈ P_all, True := by
      have hsub : F ∈ P_all := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF_card⟩
      exact ⟨F, hsub, trivial⟩
    obtain ⟨S₀, hS0_mem, _⟩ := hS0
    have hS0_card : S₀.card = L := (Finset.mem_powersetCard.mp hS0_mem).2
    let c₀ := (Finset.univ.filter (fun π : G => F.image π = S₀)).card
    have hG_c : Fintype.card G = Nat.choose N L * c₀ := by
      calc Fintype.card G
          = ∑ S ∈ P_all, (Finset.univ.filter (fun π : G => F.image π = S)).card := hG_eq
        _ = ∑ _S ∈ P_all, c₀ := Finset.sum_congr rfl fun S hS =>
            hperm_fiber F S S₀ hF_card (Finset.mem_powersetCard.mp hS).2 hS0_card
        _ = Nat.choose N L * c₀ := by rw [Finset.sum_const, smul_eq_mul, hP_all_card]
    have hM_c : (Finset.univ.filter (fun π : G => ∀ u ∈ C, f.1 (π.symm u) ≠ j)).card =
        Nat.choose (N - C.card) L * c₀ := by
      calc (Finset.univ.filter (fun π : G => ∀ u ∈ C, f.1 (π.symm u) ≠ j)).card
          = ∑ S ∈ P_miss, (Finset.univ.filter (fun π : G => F.image π = S)).card := hM_eq
        _ = ∑ _S ∈ P_miss, c₀ := Finset.sum_congr rfl fun S hS =>
            hperm_fiber F S S₀ hF_card (Finset.mem_powersetCard.mp hS).2 hS0_card
        _ = Nat.choose (N - C.card) L * c₀ := by rw [Finset.sum_const, smul_eq_mul, hP_miss_card]
    rw [hG_c, hM_c]; ring
  have hG_pos : 0 < Fintype.card G := by have : Nonempty G := ⟨1⟩; exact Fintype.card_pos
  have hmul_G : Fintype.card G * (S_miss.card * Nat.choose N L) =
      Fintype.card G * ((Fintype.card (BalMap K L) * K) * Nat.choose (N - C.card) L) := by
    calc
      Fintype.card G * (S_miss.card * Nat.choose N L)
          = (Fintype.card G * S_miss.card) * Nat.choose N L := by ring
      _ = (∑ fj : BalMap K L × Fin K, (Finset.univ.filter (fun π : G =>
            ∀ u ∈ C, fj.1.1 (π.symm u) ≠ fj.2)).card) * Nat.choose N L := by rw [hLHS]
      _ = ∑ fj : BalMap K L × Fin K, (Finset.univ.filter (fun π : G =>
            ∀ u ∈ C, fj.1.1 (π.symm u) ≠ fj.2)).card * Nat.choose N L := Finset.sum_mul _ _ _
      _ = ∑ _fj : BalMap K L × Fin K, (Fintype.card G * Nat.choose (N - C.card) L) :=
          Finset.sum_congr rfl (fun fj _ => hfixed_fj fj)
      _ = (Fintype.card (BalMap K L) * K) * (Fintype.card G * Nat.choose (N - C.card) L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      _ = Fintype.card G * ((Fintype.card (BalMap K L) * K) * Nat.choose (N - C.card) L) := by ring
  exact Nat.eq_of_mul_eq_mul_left hG_pos hmul_G

/-- Exact `(19.1)` balanced partition coupling: for any distribution `p` on `Fin (K * L)` and
    `(K, L, S)` passing `(19.2a)`, there is a coupling `(u, (f, j))` with marginals `p` and uniform
    `(f, j)` whose miss probability `Pr(f(u) ≠ j)` is at most `KL(p ‖ U_N) / S`. -/
theorem balanced_partition_coupling (K L S : ℕ) (hK : 0 < K) (hL : 0 < L) (hS : 0 < S)
    (hcrit : (K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K)
    (p : Fin (K * L) → ℝ) (hp : IsProbDist p) :
    ∃ W : Fin (K * L) → BalMap K L × Fin K → ℝ, (∀ u r, 0 ≤ W u r) ∧ (∀ u, ∑ r, W u r = p u) ∧
      (∀ r, ∑ u, W u r = 1 / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ)) ∧
      (∑ u : Fin (K * L), ∑ r : BalMap K L × Fin K, (if r.1.1 u = r.2 then 0 else W u r)) ≤
        klDiv p (fun _ => 1 / ((K * L : ℕ) : ℝ)) / (S : ℝ) := by
  classical
  have hBal_ne : Nonempty (BalMap K L) := balMap_nonempty K L hK hL
  have hBal_pos : 0 < Fintype.card (BalMap K L) := @Fintype.card_pos _ _ hBal_ne
  have hBK_pos : 0 < Fintype.card (BalMap K L) * K := Nat.mul_pos hBal_pos hK
  have hBK_posR : (0 : ℝ) < ((Fintype.card (BalMap K L) * K : ℕ) : ℝ) := Nat.cast_pos.mpr hBK_pos
  let qUnif : BalMap K L × Fin K → ℝ := fun _ => 1 / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ)
  have hq : IsProbDist qUnif := by
    refine ⟨fun _ => div_nonneg zero_le_one hBK_posR.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ 1 hBK_posR.ne'
  let E : Fin (K * L) → BalMap K L × Fin K → Bool := fun u r => decide (r.1.1 u = r.2)
  let ε : ℝ := klDiv p (fun _ => 1 / ((K * L : ℕ) : ℝ)) / (S : ℝ)
  have hhall : ∀ C : Finset (Fin (K * L)),
      (∑ u ∈ C, p u) -
        (∑ r ∈ Finset.univ.filter (fun r => ∃ u ∈ C, E u r = true), qUnif r) ≤ ε := by
    intro C
    let S_miss := Finset.univ.filter (fun fj : BalMap K L × Fin K => ∀ u ∈ C, fj.1.1 u ≠ fj.2)
    let S_hit := Finset.univ.filter (fun r : BalMap K L × Fin K => ∃ u ∈ C, E u r = true)
    have hdisj : Disjoint S_miss S_hit := by
      rw [Finset.disjoint_left]; intro fj h1 h2
      have ha := (Finset.mem_filter.mp h1).2; rcases (Finset.mem_filter.mp h2).2 with ⟨u, hu, hE⟩
      exact ha u hu (decide_eq_true_iff.mp hE)
    have hunion : S_miss ∪ S_hit = Finset.univ := by
      ext fj
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        S_miss, S_hit, E]
      by_cases h : ∀ u ∈ C, fj.1.1 u ≠ fj.2
      · exact Or.inl h
      · refine Or.inr ?_
        have ⟨u, hu⟩ : ∃ u ∈ C, fj.1.1 u = fj.2 := by
          by_contra hno; exact h (fun u hu => fun heq => hno ⟨u, hu, heq⟩)
        exact ⟨u, hu.1, decide_eq_true_iff.mpr hu.2⟩
    have hcard_sum : S_miss.card + S_hit.card = Fintype.card (BalMap K L) * K := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin]
    have hN_pos : 0 < K * L := Nat.mul_pos hK hL
    have hLN : L ≤ K * L := Nat.le_mul_of_pos_left L hK
    have hch_pos : 0 < Nat.choose (K * L) L := Nat.choose_pos hLN
    have hfib := balMap_fiber_count K L hK hL C
    have hmiss_frac : (S_miss.card : ℝ) / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ) =
        (Nat.choose (K * L - C.card) L : ℝ) / (Nat.choose (K * L) L : ℝ) := by
      have hfibR : (S_miss.card : ℝ) * (Nat.choose (K * L) L : ℝ) =
          ((Fintype.card (BalMap K L) * K : ℕ) : ℝ) * (Nat.choose (K * L - C.card) L : ℝ) := by
        exact_mod_cast hfib
      rw [div_eq_div_iff hBK_posR.ne' (Nat.cast_pos.mpr hch_pos).ne', hfibR, mul_comm]
    have hhit_eq : (∑ r ∈ S_hit, qUnif r) =
        1 - (Nat.choose (K * L - C.card) L : ℝ) / (Nat.choose (K * L) L : ℝ) := by
      have hsum_q : (∑ r ∈ S_hit, qUnif r) =
          (S_hit.card : ℝ) / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ) := by
        dsimp [qUnif]; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hcards : (S_miss.card : ℝ) + (S_hit.card : ℝ) =
          ((Fintype.card (BalMap K L) * K : ℕ) : ℝ) := by
        exact_mod_cast hcard_sum
      rw [hsum_q, ← hmiss_frac]; field_simp [hBK_posR.ne']; linarith
    rw [show Finset.univ.filter (fun r => ∃ u ∈ C, E u r = true) = S_hit from rfl, hhit_eq]
    have hC_le : C.card ≤ K * L := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ C
    have htest := ((sharp_balanced_size_test K L S hK hL hS).2.mp hcrit) C.card hC_le p hp C rfl
    linarith
  obtain ⟨W, hW_nn, hW_row, hW_col, hW_miss⟩ :=
    bipartite_hall_coupling E p qUnif hp hq ε (fun C => by convert hhall C)
  refine ⟨W, hW_nn, hW_row, hW_col, ?_⟩; refine le_trans (le_of_eq ?_) hW_miss
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun r _ => ?_))
  by_cases h : r.1.1 u = r.2
  · simp [E, h]
  · simp [E, h]
end BinaryLiftCoupling
/-! ## Section 2: Binary Lift Table Construction & Exact Transfer (Theorem Y, §19.1–19.2) -/
section BinaryLiftTransfer

/-- Explicit bijection `Fin m × Fin n ≃ Fin (m * n)`. -/
def finProdEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.1 * n + p.2.1, by
    have h1 : p.1.1 * n + p.2.1 < (p.1.1 + 1) * n := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left p.2.2 _
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right n p.1.2)⟩
  invFun u :=
    (⟨u.1 / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.2 (Nat.mul_comm _ _))⟩,
     ⟨u.1 % n, Nat.mod_lt u.1 (Nat.pos_of_ne_zero (fun h0 => by
       subst h0; exact (Nat.not_lt_zero _ u.2)))⟩)
  left_inv p := by
    have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h0 => by
      subst h0; exact (Nat.not_lt_zero _ p.2.2))
    ext
    · dsimp; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv u := by ext; dsimp; rw [Nat.mul_comm, Nat.div_add_mod]

/-- Product of all denominators in a rational `LossTable`, serving as a positive common
    denominator `K`. -/
def commonDenom (T : LossTable) : ℕ := ∏ x : Fin T.X, ∏ q : Fin T.Q, ∏ a : Fin T.A, (T.c x q a).den
lemma commonDenom_pos (T : LossTable) : 0 < commonDenom T := by
  dsimp [commonDenom]
  refine Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => Finset.prod_pos (fun _ _ => ?_)))
  exact Rat.den_pos _
lemma loss_den_dvd_commonDenom (T : LossTable) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    (T.c x q a).den ∣ commonDenom T := by
  dsimp [commonDenom]
  refine dvd_trans (Finset.dvd_prod_of_mem (fun a => (T.c x q a).den) (Finset.mem_univ a)) ?_
  refine dvd_trans (Finset.dvd_prod_of_mem
    (fun q => ∏ a : Fin T.A, (T.c x q a).den) (Finset.mem_univ q)) ?_
  exact Finset.dvd_prod_of_mem
    (fun x => ∏ q : Fin T.Q, ∏ a : Fin T.A, (T.c x q a).den) (Finset.mem_univ x)

/-- Integer numerator `k_{xqa} ∈ [0, K]` such that `T.c x q a = k_{xqa} / K`. -/
def lossNum (T : LossTable) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) : ℕ :=
  (T.c x q a).num.natAbs * (commonDenom T / (T.c x q a).den)
lemma lossNum_div_commonDenom (T : LossTable) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    (T.c x q a : ℚ) = (lossNum T x q a : ℚ) / (commonDenom T : ℚ) := by
  have hdvd := loss_den_dvd_commonDenom T x q a
  have hden_pos : (0 : ℚ) < ((T.c x q a).den : ℚ) := Nat.cast_pos.mpr (Rat.den_pos _)
  have hK_pos : (0 : ℚ) < (commonDenom T : ℚ) := Nat.cast_pos.mpr (commonDenom_pos T)
  have hnum_nn : 0 ≤ (T.c x q a).num := by
    have h0 := (T.h_bounds x q a).1; rw [← Rat.num_div_den (T.c x q a)] at h0
    exact_mod_cast (div_nonneg_iff.mp h0).elim (fun h => h.1) (fun h => by exfalso; linarith)
  have hnum_abs : ((T.c x q a).num.natAbs : ℚ) = ((T.c x q a).num : ℚ) := by
    have hZ : ((T.c x q a).num.natAbs : ℤ) = (T.c x q a).num := Int.natAbs_of_nonneg hnum_nn
    rw [← Int.cast_natCast (R := ℚ), hZ]
  have hK_eq : (commonDenom T : ℚ) =
      ((T.c x q a).den : ℚ) * ((commonDenom T / (T.c x q a).den : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  dsimp [lossNum]; push_cast; rw [hnum_abs, hK_eq]
  calc
    T.c x q a = ((T.c x q a).num : ℚ) / ((T.c x q a).den : ℚ) := (Rat.num_div_den _).symm
    _ = ((T.c x q a).num : ℚ) * ((commonDenom T / (T.c x q a).den : ℕ) : ℚ) /
        (((T.c x q a).den : ℚ) * ((commonDenom T / (T.c x q a).den : ℕ) : ℚ)) := by
        have hq0 : ((commonDenom T / (T.c x q a).den : ℕ) : ℚ) ≠ 0 := by
          have : 0 < commonDenom T / (T.c x q a).den :=
            Nat.div_pos (Nat.le_of_dvd (commonDenom_pos T) hdvd) (Rat.den_pos _)
          exact (Nat.cast_pos.mpr this).ne'
        field_simp [hden_pos.ne', hq0]
lemma lossNum_le_commonDenom (T : LossTable) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    lossNum T x q a ≤ commonDenom T := by
  have hle1 : (T.c x q a : ℚ) ≤ 1 := (T.h_bounds x q a).2; rw [lossNum_div_commonDenom] at hle1
  have hK_pos : (0 : ℚ) < (commonDenom T : ℚ) := Nat.cast_pos.mpr (commonDenom_pos T)
  rw [div_le_one hK_pos] at hle1; exact_mod_cast hle1
lemma lossNum_eq_zero_iff (T : LossTable) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    lossNum T x q a = 0 ↔ T.c x q a = 0 := by
  have hK_pos : (0 : ℚ) < (commonDenom T : ℚ) := Nat.cast_pos.mpr (commonDenom_pos T)
  rw [lossNum_div_commonDenom]; constructor
  · intro h; rw [h, Nat.cast_zero, zero_div]
  · intro h
    have h0 : (lossNum T x q a : ℚ) / (commonDenom T : ℚ) = 0 := h; rw [div_eq_zero_iff] at h0
    rcases h0 with h1 | h2
    · exact_mod_cast h1
    · exfalso; linarith

/-- Explicit finite binary-loss lift table `T'` of §19.2 at slope parameter `S`
    (`K = commonDenom T`, `L = 2^S`, `N = K * L`). -/
noncomputable def binaryLiftTable (T : LossTable) (S : ℕ) : LossTable := by
  classical
  let K := commonDenom T; let L := 2 ^ S; let N := K * L
  have hK : 0 < K := commonDenom_pos T
  have hL : 0 < L := Nat.pow_pos (n := S) (by decide : 0 < 2)
  have hBal_ne : Nonempty (BalMap K L) := balMap_nonempty K L hK hL
  let eBal : Fin (Fintype.card (BalMap K L)) ≃ BalMap K L := (Fintype.equivFin (BalMap K L)).symm
  exact
    { X := T.X * N, Q := T.Q * Fintype.card (BalMap K L), A := T.A * K
      hX := Nat.mul_pos T.hX (Nat.mul_pos hK hL)
      hQ := Nat.mul_pos T.hQ (@Fintype.card_pos _ _ hBal_ne), hA := Nat.mul_pos T.hA hK
      c := fun x' q' a' =>
        let xu := (finProdEquiv T.X N).symm x'
        let qf := (finProdEquiv T.Q (Fintype.card (BalMap K L))).symm q'
        let az := (finProdEquiv T.A K).symm a'; let f := eBal qf.2
        if ((f.1 xu.2).1 + az.2.1) % K < lossNum T xu.1 qf.1 az.1 then 1 else 0
      h_bounds := fun _ _ _ => by dsimp only; split_ifs <;> norm_num
      h_row_min := fun x' q' => by
        let xu := (finProdEquiv T.X N).symm x'
        let qf := (finProdEquiv T.Q (Fintype.card (BalMap K L))).symm q'
        obtain ⟨a0, ha0⟩ := T.h_row_min xu.1 qf.1; refine ⟨finProdEquiv T.A K (a0, ⟨0, hK⟩), ?_⟩
        dsimp; rw [(finProdEquiv T.A K).symm_apply_apply]
        have hk0 : lossNum T xu.1 qf.1 a0 = 0 := (lossNum_eq_zero_iff T xu.1 qf.1 a0).mpr ha0
        rw [hk0]; simp }
private def blX (T : LossTable) (S : ℕ) :
    Fin T.X × Fin (commonDenom T * 2 ^ S) ≃ Fin (binaryLiftTable T S).X :=
  finProdEquiv T.X (commonDenom T * 2 ^ S)
private noncomputable def blQ (T : LossTable) (S : ℕ) :
    Fin T.Q × Fin (Fintype.card (BalMap (commonDenom T) (2 ^ S))) ≃ Fin (binaryLiftTable T S).Q :=
  finProdEquiv T.Q (Fintype.card (BalMap (commonDenom T) (2 ^ S)))
private def blA (T : LossTable) (S : ℕ) :
    Fin T.A × Fin (commonDenom T) ≃ Fin (binaryLiftTable T S).A :=
  finProdEquiv T.A (commonDenom T)
lemma binaryLiftTable_is_binary (T : LossTable) (S : ℕ) :
    ∀ x q a, (binaryLiftTable T S).c x q a = 0 ∨ (binaryLiftTable T S).c x q a = 1 := by
  intro x q a; dsimp [binaryLiftTable]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
private lemma mod_add_shift_count (K : ℕ) (hK : 0 < K) (v : Fin K) (k : ℕ) (hk : k ≤ K) :
    (Finset.univ.filter (fun z : Fin K => (v.1 + z.1) % K < k)).card = k := by
  let shift : Fin K → Fin K := fun z => ⟨(v.1 + z.1) % K, Nat.mod_lt _ hK⟩
  have hbij : Function.Bijective shift := by
    have hinj : Function.Injective shift := by
      intro z1 z2 h; have heq : (v.1 + z1.1) % K = (v.1 + z2.1) % K := Fin.ext_iff.mp h
      have hsub : v.1 + z1.1 ≡ v.1 + z2.1 [MOD K] := heq
      have hz : z1.1 ≡ z2.1 [MOD K] := Nat.ModEq.add_left_cancel' v.1 hsub
      exact Fin.ext (by
        have h1 : z1.1 % K = z1.1 := Nat.mod_eq_of_lt z1.2
        have h2 : z2.1 % K = z2.1 := Nat.mod_eq_of_lt z2.2; rw [← h1, ← h2]; exact hz)
    exact (Fintype.bijective_iff_injective_and_card shift).mpr ⟨hinj, rfl⟩
  let e : Fin K ≃ Fin K := Equiv.ofBijective shift hbij
  have himg : Finset.univ.filter (fun z : Fin K => (v.1 + z.1) % K < k) =
      (Finset.univ.filter (fun r : Fin K => r.1 < k)).map e.symm.toEmbedding := by
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hz; refine ⟨e z, hz, e.symm_apply_apply z⟩
    · rintro ⟨r, hr, rfl⟩; rwa [Fin.ext_iff.mp (e.apply_symm_apply r)]
  rw [himg, Finset.card_map]; have hlt : Finset.univ.filter (fun r : Fin K => r.1 < k) =
      (Finset.range k).attach.map ⟨fun i => ⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hk⟩,
        fun a b h => Subtype.ext (Fin.ext_iff.mp h)⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hr; exact ⟨r.1, hr, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  rw [hlt, Finset.card_map, Finset.card_attach, Finset.card_range]
private lemma lift_one_letter_g_le (T : LossTable) (S : ℕ) (p' : Fin (binaryLiftTable T S).X → ℝ)
    (hp' : IsProbDist p') :
    let K := commonDenom T; let N := K * 2 ^ S
    let p : Fin T.X → ℝ := fun x => ∑ u : Fin N, p' (blX T S (x, u))
    g (binaryLiftTable T S) p' ≤ g T p := by
  classical
  intro K N p
  have hK : 0 < K := commonDenom_pos T; have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine Finset.sup'_le (fin_univ_nonempty (binaryLiftTable T S).hQ) _ (fun q' _ => ?_)
  let qf := (blQ T S).symm q'
  have hp_prob : IsProbDist p := by
    refine ⟨fun x => Finset.sum_nonneg (fun u _ => hp'.1 _), ?_⟩; dsimp [p]
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv (blX T S) _ p' (fun _ => rfl)]; exact hp'.2
  have hq_le : h_q T p qf.1 ≤ g T p := Finset.le_sup' (fun q => h_q T p q) (Finset.mem_univ qf.1)
  refine le_trans ?_ hq_le; refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a0 _ => ?_)
  have havg : h_q (binaryLiftTable T S) p' q' ≤
      ∑ z : Fin K, (1 / (K : ℝ)) *
        (∑ x' : Fin (binaryLiftTable T S).X,
          p' x' * ((binaryLiftTable T S).c x' q' (blA T S (a0, z)) : ℝ)) := by
    calc
      h_q (binaryLiftTable T S) p' q'
          = ∑ z : Fin K, (1 / (K : ℝ)) * h_q (binaryLiftTable T S) p' q' := by
            rw [← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              mul_one_div_cancel hKR.ne', one_mul]
      _ ≤ ∑ z : Fin K, (1 / (K : ℝ)) *
            (∑ x' : Fin (binaryLiftTable T S).X,
              p' x' * ((binaryLiftTable T S).c x' q' (blA T S (a0, z)) : ℝ)) := by
            refine Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
            exact Finset.inf'_le _ (Finset.mem_univ (blA T S (a0, z)))
  refine le_trans havg (le_of_eq ?_); simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  calc
    ∑ x' : Fin (binaryLiftTable T S).X,
        ∑ z : Fin K, (1 / (K : ℝ)) *
          (p' x' * ((binaryLiftTable T S).c x' q' (blA T S (a0, z)) : ℝ))
        = ∑ xu : Fin T.X × Fin N,
            ∑ z : Fin K, (1 / (K : ℝ)) *
              (p' (blX T S xu) *
                ((binaryLiftTable T S).c (blX T S xu) q' (blA T S (a0, z)) : ℝ)) := by
          exact (Fintype.sum_equiv (blX T S) _ _ (fun _ => rfl)).symm
    _ = ∑ x : Fin T.X, ∑ u : Fin N, p' (blX T S (x, u)) *
          (∑ z : Fin K, (1 / (K : ℝ)) *
            ((binaryLiftTable T S).c (blX T S (x, u)) q' (blA T S (a0, z)) : ℝ)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun u _ => ?_))
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => by ring)
    _ = ∑ x : Fin T.X, p x * (T.c x qf.1 a0 : ℝ) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hinner : ∀ u : Fin N,
              (∑ z : Fin K, (1 / (K : ℝ)) *
                ((binaryLiftTable T S).c (blX T S (x, u)) q' (blA T S (a0, z)) : ℝ)) =
                (T.c x qf.1 a0 : ℝ) := by
            intro u; let eBal := (Fintype.equivFin (BalMap K (2 ^ S))).symm; let f := eBal qf.2
            have hc_eq : ∀ z : Fin K,
                ((binaryLiftTable T S).c (blX T S (x, u)) q' (blA T S (a0, z)) : ℝ) =
                  (if ((f.1 u).1 + z.1) % K < lossNum T x qf.1 a0 then 1 else 0) := by
              intro z
              have hxu : (finProdEquiv T.X (K * 2 ^ S)).symm (blX T S (x, u)) = (x, u) :=
                (finProdEquiv T.X (K * 2 ^ S)).symm_apply_apply (x, u)
              have haz : (finProdEquiv T.A K).symm (blA T S (a0, z)) = (a0, z) :=
                (finProdEquiv T.A K).symm_apply_apply (a0, z)
              dsimp [binaryLiftTable]; rw [hxu, haz]; dsimp only; split_ifs <;> norm_num
            simp_rw [hc_eq, ← Finset.mul_sum]; have hsum_ind :
                (∑ z : Fin K, (if ((f.1 u).1 + z.1) % K < lossNum T x qf.1 a0
                  then (1 : ℝ) else 0)) = (lossNum T x qf.1 a0 : ℝ) := by
              have hcard := mod_add_shift_count K hK (f.1 u) (lossNum T x qf.1 a0)
                (lossNum_le_commonDenom T x qf.1 a0)
              rw [← Nat.cast_inj (R := ℝ)] at hcard; simpa [Finset.sum_boole] using hcard
            rw [hsum_ind, one_div_mul_eq_div]; have hrat := lossNum_div_commonDenom T x qf.1 a0
            simpa [K] using (congrArg (Rat.cast (K := ℝ)) hrat).symm
          simp_rw [hinner, ← Finset.sum_mul]; rfl

/-- Lifting any base `b`-letter upper vector `l` to `binaryLiftTable T S` preserves upper-vector
    validity `(1.3)`, giving `V_b T b s ≤ V_b (binaryLiftTable T S) b s` for all `s ≥ 0`. -/
theorem binaryLift_isUpperVector_lift (T : LossTable) (S : ℕ) (b : ℕ+)
    (l : Word T.X b.1 → ℝ) (hl : IsUpperVector T b l) :
    let N := commonDenom T * 2 ^ S
    IsUpperVector (binaryLiftTable T S) b
      (fun w => l (fun i => ((finProdEquiv T.X N).symm (w i)).1)) := by
  intro N
  let proj : Word (binaryLiftTable T S).X b.1 → Word T.X b.1 :=
    fun w i => ((blX T S).symm (w i)).1
  refine ⟨fun w => hl.1 (proj w), fun w => hl.2.1 (proj w), fun μ' hμ' => ?_⟩
  let μ : Word T.X b.1 → ℝ :=
    fun x => ∑ w : Word (binaryLiftTable T S).X b.1, if proj w = x then μ' w else 0
  have hμ : IsProbDist μ := by
    refine ⟨fun x => Finset.sum_nonneg (fun w _ => by
      by_cases h : proj w = x <;> simp [h, hμ'.1 w]), ?_⟩
    dsimp [μ]; rw [Finset.sum_comm]
    calc
      ∑ w, ∑ x, (if proj w = x then μ' w else 0) = ∑ w, μ' w :=
        Finset.sum_congr rfl (fun w _ => by simp)
      _ = 1 := hμ'.2
  have hmarg : ∀ i : Fin b.1,
      (fun x : Fin T.X => ∑ u : Fin N, (∑ w : Word (binaryLiftTable T S).X b.1,
          if w i = blX T S (x, u) then μ' w else 0)) =
        (fun x : Fin T.X => ∑ v : Word T.X b.1, if v i = x then μ v else 0) := by
    intro i; ext x; dsimp [μ]; rw [Finset.sum_comm]
    calc
      ∑ w, ∑ u : Fin N, (if w i = blX T S (x, u) then μ' w else 0)
          = ∑ w, (if (proj w) i = x then μ' w else 0) := by
            refine Finset.sum_congr rfl (fun w _ => ?_); by_cases h : (proj w) i = x
            · let u0 := ((blX T S).symm (w i)).2
              have hw : ∀ u : Fin N, (w i = blX T S (x, u)) ↔ u = u0 := by
                intro u; constructor
                · intro h1
                  have := congrArg (blX T S).symm h1
                  rw [(blX T S).symm_apply_apply] at this; exact (Prod.ext_iff.mp this).2.symm
                · intro h1
                  subst h1; have hx0 : ((blX T S).symm (w i)).1 = x := h
                  have hp : (x, u0) = (blX T S).symm (w i) := Prod.ext hx0.symm rfl
                  rw [hp, (blX T S).apply_symm_apply]
              simp only [h, ↓reduceIte]; trans ∑ u : Fin N, if u = u0 then μ' w else 0
              · refine Finset.sum_congr rfl (fun u _ => by
                  by_cases hu : u = u0
                  · simp only [hu, (hw u).mpr hu, ↓reduceIte]
                  · by_cases hc : w i = blX T S (x, u)
                    · exact absurd ((hw u).mp hc) hu
                    · simp only [hu, hc, ↓reduceIte])
              · simp
            · simp only [h, ↓reduceIte]
              refine Finset.sum_eq_zero (fun u _ => ?_)
              by_cases hc : w i = blX T S (x, u)
              · exfalso; apply h; dsimp [proj]; rw [hc, (blX T S).symm_apply_apply]
              · simp only [hc, ↓reduceIte]
      _ = ∑ v : Word T.X b.1, ∑ w, (if v i = x then (if proj w = v then μ' w else 0) else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun w _ => ?_)
            by_cases h : (proj w) i = x
            · simp only [h, ↓reduceIte]
              rw [Finset.sum_eq_single (proj w)]
              · simp [h]
              · intro v _ hv; have hne : proj w ≠ v := hv.symm; simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp only [h, ↓reduceIte]
              refine (Finset.sum_eq_zero (fun v _ => ?_)).symm; by_cases hv : v i = x
              · simp only [hv, ↓reduceIte]
                have hne : proj w ≠ v := fun heq => h (heq ▸ hv); simp [hne]
              · simp [hv]
      _ = ∑ v : Word T.X b.1, if v i = x then ∑ w, (if proj w = v then μ' w else 0) else 0 := by
            refine Finset.sum_congr rfl (fun v _ => ?_); by_cases hv : v i = x <;> simp [hv]
  have hstep : ∑ i : Fin b.1,
      g (binaryLiftTable T S) (fun w0 => ∑ w, if w i = w0 then μ' w else 0) ≤
      ∑ i : Fin b.1, g T (fun x => ∑ v : Word T.X b.1, if v i = x then μ v else 0) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 := lift_one_letter_g_le T S (fun w0 => ∑ w, if w i = w0 then μ' w else 0)
      (marginal_isProbDist hμ' i)
    dsimp only at h1; rw [hmarg i] at h1; exact h1
  have hrhs : ∑ v : Word T.X b.1, μ v * l v =
      ∑ w : Word (binaryLiftTable T S).X b.1, μ' w * l (proj w) := by
    dsimp [μ]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun w _ => ?_)
    have : ∀ v, (if proj w = v then μ' w else 0) * l v =
        if proj w = v then μ' w * l (proj w) else 0 := by
      intro v; by_cases hv : proj w = v <;> simp [hv]
    simp_rw [this]; simp
  have hl_ineq := hl.2.2 μ hμ
  change ∑ i : Fin b.1, g T (fun x => ∑ v : Word T.X b.1, if v i = x then μ v else 0) ≤
    ∑ v : Word T.X b.1, μ v * l v at hl_ineq
  have hproj_eq : (fun w => l (fun i => ((finProdEquiv T.X N).symm (w i)).1)) =
      fun w => l (proj w) := rfl
  rw [hproj_eq]; linarith [hstep, hl_ineq, hrhs]
theorem binaryLift_V_b_lift_ge (T : LossTable) (S : ℕ) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    V_b T b s ≤ V_b (binaryLiftTable T S) b s := by
  let N := commonDenom T * 2 ^ S
  let proj : Word (binaryLiftTable T S).X b.1 → Word T.X b.1 :=
    fun w i => ((blX T S).symm (w i)).1
  have hS_ne : { v : ℝ | ∃ P' : Word (binaryLiftTable T S).X b.1 → ℝ, IsProbDist P' ∧
      v = sSup { w : ℝ | ∃ l' : Word (binaryLiftTable T S).X b.1 → ℝ,
        IsUpperVector (binaryLiftTable T S) b l' ∧
        w = ∑ u, P' u * (2 : ℝ) ^ (-s * l' u) } }.Nonempty := by
    obtain ⟨P0, hP0⟩ := exists_optimal_prior_V_b (binaryLiftTable T S) b hs
    exact ⟨_, P0, hP0.1, rfl⟩
  refine le_csInf hS_ne ?_; rintro v ⟨P', hP', rfl⟩
  let P : Word T.X b.1 → ℝ := fun x => ∑ w, if proj w = x then P' w else 0
  have hP : IsProbDist P := by
    refine ⟨fun x => Finset.sum_nonneg (fun w _ => by
      by_cases h : proj w = x <;> simp [h, hP'.1 w]), ?_⟩
    dsimp [P]; rw [Finset.sum_comm]
    calc ∑ w, ∑ x, (if proj w = x then P' w else 0) = ∑ w, P' w :=
          Finset.sum_congr rfl (fun w _ => by simp)
      _ = 1 := hP'.2
  have hinner_bdd : BddAbove { w : ℝ | ∃ l' : Word (binaryLiftTable T S).X b.1 → ℝ,
      IsUpperVector (binaryLiftTable T S) b l' ∧ w = ∑ u, P' u * (2 : ℝ) ^ (-s * l' u) } := by
    refine ⟨1, ?_⟩; rintro w ⟨l', hl', rfl⟩
    calc ∑ u, P' u * (2 : ℝ) ^ (-s * l' u)
        ≤ ∑ u, P' u * 1 := Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl'.1 u))) (hP'.1 u))
      _ = 1 := by simp [hP'.2]
  have hT_bdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ x, P x * (2 : ℝ) ^ (-s * l x) } := by
    refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
    calc ∑ x, P x * (2 : ℝ) ^ (-s * l x)
        ≤ ∑ x, P x * 1 := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 x))) (hP.1 x))
      _ = 1 := by simp [hP.2]
  have hT_ne : { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ x, P x * (2 : ℝ) ^ (-s * l x) }.Nonempty :=
    ⟨_, fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩
  have hVb_le : V_b T b s ≤ sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ x, P x * (2 : ℝ) ^ (-s * l x) } := by
    unfold V_b; exact csInf_le (outer_Vb_bddBelow' T b hs) ⟨P, hP, rfl⟩
  refine le_trans hVb_le (csSup_le hT_ne ?_); rintro w ⟨l, hl, rfl⟩
  have hl_lift := binaryLift_isUpperVector_lift T S b l hl
  have heq : ∑ x, P x * (2 : ℝ) ^ (-s * l x) = ∑ u, P' u * (2 : ℝ) ^ (-s * l (proj u)) := by
    dsimp [P]; simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun u _ => ?_)
    have : ∀ x, (if proj u = x then P' u else 0) * (2 : ℝ) ^ (-s * l x) =
        if proj u = x then P' u * (2 : ℝ) ^ (-s * l (proj u)) else 0 := by
      intro x; by_cases hx : proj u = x <;> simp [hx]
    simp_rw [this]; simp
  rw [heq]; exact le_csSup hinner_bdd ⟨fun w => l (proj w), hl_lift, rfl⟩

/-- Explicit splitting equivalence `(α × (Fin b → α)) ≃ (Fin (b + 1) → α)`. -/
def wordSuccEquiv (α : Type*) (b : ℕ) : α × (Fin b → α) ≃ (Fin (b + 1) → α) where
  toFun p := Fin.cons p.1 p.2; invFun w := (w 0, fun i => w i.succ)
  left_inv p := by
    ext
    · rfl
    · simp
  right_inv w := by ext i; refine Fin.cases rfl (fun j => rfl) i
private lemma klDiv_chain_unif (N : ℕ) (hN : 0 < N) (b : ℕ)
    (p : Word N (b + 1) → ℝ) (hp : IsProbDist p) :
    let p0 : Fin N → ℝ := fun u0 => ∑ ut : Word N b, p (wordSuccEquiv (Fin N) b (u0, ut))
    let pTail : Fin N → Word N b → ℝ := fun u0 ut =>
      if p0 u0 = 0 then (if ut = (fun _ => ⟨0, hN⟩) then 1 else 0)
      else p (wordSuccEquiv (Fin N) b (u0, ut)) / p0 u0
    klDiv p (fun _ => (1 / (N : ℝ)) ^ (b + 1)) =
      klDiv p0 (fun _ => 1 / (N : ℝ)) +
        ∑ u0 : Fin N, p0 u0 * klDiv (pTail u0) (fun _ => (1 / (N : ℝ)) ^ b) := by
  intro p0 pTail; have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have h1Nb_pos : (0 : ℝ) < (1 / (N : ℝ)) ^ b := pow_pos h1N_pos b
  have h1Nb1_pos : (0 : ℝ) < (1 / (N : ℝ)) ^ (b + 1) := pow_pos h1N_pos (b + 1)
  have hp0_nn : ∀ u0, 0 ≤ p0 u0 := fun u0 => Finset.sum_nonneg (fun ut _ => hp.1 _); dsimp [klDiv]
  rw [← Fintype.sum_equiv (wordSuccEquiv (Fin N) b) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hrhs_split :
      (∑ u0 : Fin N, (if p0 u0 = 0 then 0 else p0 u0 * log2 (p0 u0 / (1 / (N : ℝ)))) +
        ∑ u0 : Fin N, p0 u0 * ∑ ut : Word N b,
          (if pTail u0 ut = 0 then 0 else pTail u0 ut * log2 (pTail u0 ut / (1 / (N : ℝ)) ^ b))) =
      ∑ u0 : Fin N, ∑ ut : Word N b,
        (if p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 then 0
         else p (wordSuccEquiv (Fin N) b (u0, ut)) *
           log2 (p (wordSuccEquiv (Fin N) b (u0, ut)) / (1 / (N : ℝ)) ^ (b + 1))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun u0 _ => ?_)
    by_cases h0 : p0 u0 = 0
    · have hp_zero : ∀ ut : Word N b, p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 := by
        intro ut; apply le_antisymm _ (hp.1 _)
        have hle : p (wordSuccEquiv (Fin N) b (u0, ut)) ≤ p0 u0 :=
          Finset.single_le_sum (fun ut' _ => hp.1 (wordSuccEquiv (Fin N) b (u0, ut')))
            (Finset.mem_univ ut)
        linarith
      simp only [h0, ↓reduceIte, zero_mul, add_zero]
      exact (Finset.sum_eq_zero (fun ut _ => by simp [hp_zero ut])).symm
    · have hp0_pos : 0 < p0 u0 := lt_of_le_of_ne (hp0_nn u0) (Ne.symm h0)
      have hpTail_eq : ∀ ut, pTail u0 ut = p (wordSuccEquiv (Fin N) b (u0, ut)) / p0 u0 :=
        fun ut => by simp [pTail, h0]
      simp only [h0, ↓reduceIte]; simp_rw [hpTail_eq, Finset.mul_sum]
      have hterm1 : p0 u0 * log2 (p0 u0 / (1 / (N : ℝ))) =
          ∑ ut : Word N b, (if p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 then 0
            else p (wordSuccEquiv (Fin N) b (u0, ut)) * log2 (p0 u0 / (1 / (N : ℝ)))) := by
        have hsplit : p0 u0 = ∑ ut : Word N b,
            (if p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 then 0
             else p (wordSuccEquiv (Fin N) b (u0, ut))) := by
          dsimp [p0]; refine Finset.sum_congr rfl (fun ut _ => ?_)
          by_cases hpu : p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 <;> simp [hpu]
        calc p0 u0 * log2 (p0 u0 / (1 / (N : ℝ)))
            = (∑ ut, if p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 then 0
                else p (wordSuccEquiv (Fin N) b (u0, ut))) * log2 (p0 u0 / (1 / (N : ℝ))) := by
                rw [← hsplit]
          _ = ∑ ut, (if p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 then 0
                else p (wordSuccEquiv (Fin N) b (u0, ut)) * log2 (p0 u0 / (1 / (N : ℝ)))) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun ut _ => ?_)
                by_cases hpu : p (wordSuccEquiv (Fin N) b (u0, ut)) = 0 <;> simp [hpu]
      rw [hterm1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun ut _ => ?_)
      by_cases hpu : p (wordSuccEquiv (Fin N) b (u0, ut)) = 0
      · simp [hpu]
      · have hdiv_ne : p (wordSuccEquiv (Fin N) b (u0, ut)) / p0 u0 ≠ 0 :=
          div_ne_zero hpu h0
        have hpu_pos : 0 < p (wordSuccEquiv (Fin N) b (u0, ut)) :=
          lt_of_le_of_ne (hp.1 _) (Ne.symm hpu)
        simp only [hpu, ↓reduceIte, hdiv_ne]
        have hr1 : p0 u0 * (p (wordSuccEquiv (Fin N) b (u0, ut)) / p0 u0 *
            log2 (p (wordSuccEquiv (Fin N) b (u0, ut)) / p0 u0 / (1 / (N : ℝ)) ^ b)) =
            p (wordSuccEquiv (Fin N) b (u0, ut)) *
              log2 (p (wordSuccEquiv (Fin N) b (u0, ut)) / p0 u0 / (1 / (N : ℝ)) ^ b) := by
          field_simp [h0]
        rw [hr1, ← mul_add]; congr 1; have hmul_eq : (p0 u0 / (1 / (N : ℝ))) *
            (p (wordSuccEquiv (Fin N) b (u0, ut)) / p0 u0 / (1 / (N : ℝ)) ^ b) =
            p (wordSuccEquiv (Fin N) b (u0, ut)) / (1 / (N : ℝ)) ^ (b + 1) := by
          rw [pow_succ']; field_simp [h0, h1N_pos.ne', h1Nb_pos.ne']
        rw [← log2_mul_add (div_pos hp0_pos h1N_pos)
          (div_pos (div_pos hpu_pos hp0_pos) h1Nb_pos), hmul_eq]
  exact hrhs_split.symm
private lemma wordCoupling_exists (K L S : ℕ) (hK : 0 < K) (hL : 0 < L) (hS : 0 < S)
    (hcrit : (K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K) :
    ∀ (b : ℕ) (p : Word (K * L) b → ℝ), IsProbDist p →
      ∃ Q : Word (K * L) b → (Fin b → BalMap K L × Fin K) → ℝ, (∀ u fj, 0 ≤ Q u fj) ∧
        (∀ u, ∑ fj, Q u fj = p u) ∧
        (∀ fj, ∑ u, Q u fj = (1 / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ)) ^ b) ∧
        (∑ i : Fin b, ∑ u : Word (K * L) b, ∑ fj : Fin b → BalMap K L × Fin K,
          (if (fj i).1.1 (u i) = (fj i).2 then 0 else Q u fj)) ≤
          klDiv p (fun _ => (1 / ((K * L : ℕ) : ℝ)) ^ b) / (S : ℝ)
  | 0, p, hp => by
    let u0 : Word (K * L) 0 := Fin.elim0; have hp_one : p u0 = 1 := by
      have h1 : ∑ u : Word (K * L) 0, p u = p u0 := by
        rw [Finset.sum_eq_single u0 (fun v _ hv => (hv (Subsingleton.elim v u0)).elim)
          (fun h => (h (Finset.mem_univ _)).elim)]
      linarith [hp.2]
    refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun u => by
      have hu : u = u0 := Subsingleton.elim u u0
      subst hu; simp [hp_one], fun fj => by simp, ?_⟩
    have hkl0 : klDiv p (fun _ => (1 / ((K * L : ℕ) : ℝ)) ^ 0) = 0 := by
      dsimp [klDiv]
      rw [Finset.sum_eq_single u0 (fun v _ hv => (hv (Subsingleton.elim v u0)).elim)
        (fun h => (h (Finset.mem_univ _)).elim)]
      simp [hp_one]
    simp only [pow_zero] at hkl0; simp [hkl0]
  | b + 1, p, hp => by
    let N := K * L; have hN : 0 < N := Nat.mul_pos hK hL
    let eU := wordSuccEquiv (Fin N) b; let eR := wordSuccEquiv (BalMap K L × Fin K) b
    let p0 : Fin N → ℝ := fun u0 => ∑ ut : Word N b, p (eU (u0, ut)); have hp0 : IsProbDist p0 := by
      refine ⟨fun u0 => Finset.sum_nonneg (fun ut _ => hp.1 _), ?_⟩; dsimp [p0]
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv eU _ p (fun _ => rfl)]; exact hp.2
    let pTail : Fin N → Word N b → ℝ := fun u0 ut =>
      if p0 u0 = 0 then (if ut = (fun _ => ⟨0, hN⟩) then 1 else 0) else p (eU (u0, ut)) / p0 u0
    have hpTail : ∀ u0, IsProbDist (pTail u0) := by
      intro u0; by_cases h0 : p0 u0 = 0
      · simp only [pTail, h0, ↓reduceIte]; exact isProbDist_dirac (α := Word N b) (fun _ => ⟨0, hN⟩)
      · have hp0_pos : 0 < p0 u0 := lt_of_le_of_ne (hp0.1 u0) (Ne.symm h0)
        refine ⟨fun ut => by
          simp only [pTail, h0, ↓reduceIte]; exact div_nonneg (hp.1 _) hp0_pos.le, ?_⟩
        simp only [pTail, h0, ↓reduceIte, ← umt2_sum_div]; exact div_self h0
    obtain ⟨W0, hW0_nn, hW0_row, hW0_col, hW0_miss⟩ :=
      balanced_partition_coupling K L S hK hL hS hcrit p0 hp0
    have hIH : ∀ u0 : Fin N, ∃ Q_t : Word N b → (Fin b → BalMap K L × Fin K) → ℝ,
        (∀ ut rt, 0 ≤ Q_t ut rt) ∧
        (∀ ut, ∑ rt, Q_t ut rt = pTail u0 ut) ∧
        (∀ rt, ∑ ut, Q_t ut rt = (1 / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ)) ^ b) ∧
        (∑ i : Fin b, ∑ ut : Word N b, ∑ rt : Fin b → BalMap K L × Fin K,
          (if (rt i).1.1 (ut i) = (rt i).2 then 0 else Q_t ut rt)) ≤
          klDiv (pTail u0) (fun _ => (1 / (N : ℝ)) ^ b) / (S : ℝ) :=
      fun u0 => wordCoupling_exists K L S hK hL hS hcrit b (pTail u0) (hpTail u0)
    let Q_t (u0 : Fin N) := Classical.choose (hIH u0)
    have hQ_t : ∀ u0, _ := fun u0 => Classical.choose_spec (hIH u0)
    let Q : Word N (b + 1) → (Fin (b + 1) → BalMap K L × Fin K) → ℝ := fun u fj =>
      let (u0, ut) := eU.symm u; let (r0, rt) := eR.symm fj; W0 u0 r0 * Q_t u0 ut rt
    refine ⟨Q, fun u fj => mul_nonneg (hW0_nn _ _) ((hQ_t _).1 _ _), fun u => ?_, fun fj => ?_, ?_⟩
    · obtain ⟨⟨u0, ut⟩, rfl⟩ := eU.surjective u
      have hQ_eq : ∀ fj, Q (eU (u0, ut)) fj = W0 u0 (eR.symm fj).1 * Q_t u0 ut (eR.symm fj).2 := by
        intro fj; dsimp [Q]; rw [eU.symm_apply_apply]
      simp_rw [hQ_eq]
      rw [Fintype.sum_equiv eR.symm _ (fun p => W0 u0 p.1 * Q_t u0 ut p.2) (fun _ => rfl),
        Fintype.sum_prod_type]
      have hsum_q : ∀ p1, ∑ p2, W0 u0 p1 * Q_t u0 ut p2 = W0 u0 p1 * pTail u0 ut :=
        fun p1 => by rw [← Finset.mul_sum, (hQ_t u0).2.1 ut]
      simp_rw [hsum_q]; rw [← Finset.sum_mul]; erw [hW0_row u0]
      by_cases h0 : p0 u0 = 0
      · have hp_zero : p (eU (u0, ut)) = 0 := by
          apply le_antisymm _ (hp.1 _)
          have hle : p (eU (u0, ut)) ≤ p0 u0 :=
            Finset.single_le_sum (f := fun ut' => p (eU (u0, ut')))
              (fun ut' _ => hp.1 _) (Finset.mem_univ ut)
          linarith
        rw [h0, zero_mul, hp_zero]
      · simp only [pTail, h0, ↓reduceIte]; field_simp [h0]
    · obtain ⟨⟨r0, rt⟩, rfl⟩ := eR.surjective fj
      have hQ_eq : ∀ u, Q u (eR (r0, rt)) =
          W0 (eU.symm u).1 r0 * Q_t (eU.symm u).1 (eU.symm u).2 rt := by
        intro u; dsimp [Q]; rw [eR.symm_apply_apply]
      simp_rw [hQ_eq]
      rw [Fintype.sum_equiv eU.symm _ (fun p => W0 p.1 r0 * Q_t p.1 p.2 rt) (fun _ => rfl),
        Fintype.sum_prod_type]
      have hsum_in : ∀ u0, ∑ ut, W0 u0 r0 * Q_t u0 ut rt =
          W0 u0 r0 * (1 / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ)) ^ b := by
        intro u0; rw [← Finset.mul_sum, (hQ_t u0).2.2.1 rt]
      simp_rw [hsum_in, ← Finset.sum_mul]; erw [hW0_col r0]; rw [pow_succ']
    · rw [Fin.sum_univ_succ]
      have hhead :
          ∑ u : Word N (b + 1), ∑ fj : Fin (b + 1) → BalMap K L × Fin K,
            (if (fj 0).1.1 (u 0) = (fj 0).2 then 0 else Q u fj) ≤
            klDiv p0 (fun _ => 1 / (N : ℝ)) / (S : ℝ) := by
        rw [← Fintype.sum_equiv eU _ _ (fun _ => rfl), Fintype.sum_prod_type]; have hstep : ∀ u0 ut,
            (∑ fj : Fin (b + 1) → BalMap K L × Fin K,
              (if (fj 0).1.1 ((eU (u0, ut)) 0) = (fj 0).2 then 0 else Q (eU (u0, ut)) fj)) =
            ∑ r0 : BalMap K L × Fin K,
              (if r0.1.1 u0 = r0.2 then 0 else W0 u0 r0) * pTail u0 ut := by
          intro u0 ut; rw [← Fintype.sum_equiv eR _ _ (fun _ => rfl), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun r0 _ => ?_)
          have hzero_f : ∀ rt, (eR (r0, rt)) 0 = r0 := fun rt => rfl
          have hzero_u : (eU (u0, ut)) 0 = u0 := rfl
          have hQ_s : ∀ rt, Q (eU (u0, ut)) (eR (r0, rt)) = W0 u0 r0 * Q_t u0 ut rt := by
            intro rt; dsimp [Q]; rw [eU.symm_apply_apply, eR.symm_apply_apply]
          simp_rw [hzero_f, hzero_u, hQ_s]; by_cases he : r0.1.1 u0 = r0.2
          · simp [he]
          · simp only [he, ↓reduceIte]; rw [← Finset.mul_sum, (hQ_t u0).2.1 ut]
        simp_rw [hstep]
        have hsum_ut : ∀ u0, ∑ ut, ∑ r0, (if r0.1.1 u0 = r0.2 then 0 else W0 u0 r0) * pTail u0 ut =
            ∑ r0, (if r0.1.1 u0 = r0.2 then 0 else W0 u0 r0) := by
          intro u0; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r0 _ => ?_)
          rw [← Finset.mul_sum, (hpTail u0).2, mul_one]
        simp_rw [hsum_ut]; exact hW0_miss
      have htail :
          ∑ i : Fin b, ∑ u : Word N (b + 1), ∑ fj : Fin (b + 1) → BalMap K L × Fin K,
            (if (fj i.succ).1.1 (u i.succ) = (fj i.succ).2 then 0 else Q u fj) ≤
            (∑ u0 : Fin N, p0 u0 * klDiv (pTail u0) (fun _ => (1 / (N : ℝ)) ^ b)) / (S : ℝ) := by
        have hswap :
            ∑ i : Fin b, ∑ u : Word N (b + 1), ∑ fj : Fin (b + 1) → BalMap K L × Fin K,
              (if (fj i.succ).1.1 (u i.succ) = (fj i.succ).2 then 0 else Q u fj) =
            ∑ u0 : Fin N, p0 u0 *
              (∑ i : Fin b, ∑ ut : Word N b, ∑ rt : Fin b → BalMap K L × Fin K,
                (if (rt i).1.1 (ut i) = (rt i).2 then 0 else Q_t u0 ut rt)) := by
          have h1 : ∀ i : Fin b,
              (∑ u : Word N (b + 1), ∑ fj : Fin (b + 1) → BalMap K L × Fin K,
                (if (fj i.succ).1.1 (u i.succ) = (fj i.succ).2 then 0 else Q u fj)) =
              ∑ u0 : Fin N, p0 u0 *
                (∑ ut : Word N b, ∑ rt : Fin b → BalMap K L × Fin K,
                  (if (rt i).1.1 (ut i) = (rt i).2 then 0 else Q_t u0 ut rt)) := by
            intro i; rw [← Fintype.sum_equiv eU _ _ (fun _ => rfl), Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun u0 _ => ?_)
            have h2 : ∀ ut,
                (∑ fj : Fin (b + 1) → BalMap K L × Fin K,
                  (if (fj i.succ).1.1 ((eU (u0, ut)) i.succ) = (fj i.succ).2 then 0
                   else Q (eU (u0, ut)) fj)) =
                p0 u0 * ∑ rt : Fin b → BalMap K L × Fin K,
                  (if (rt i).1.1 (ut i) = (rt i).2 then 0 else Q_t u0 ut rt) := by
              intro ut
              rw [← Fintype.sum_equiv eR _ _ (fun _ => rfl), Fintype.sum_prod_type,
                Finset.sum_comm]
              have hsucc_f : ∀ r0 rt, (eR (r0, rt)) i.succ = rt i := fun r0 rt => rfl
              have hsucc_u : (eU (u0, ut)) i.succ = ut i := rfl
              have hQ_s : ∀ r0 rt, Q (eU (u0, ut)) (eR (r0, rt)) = W0 u0 r0 * Q_t u0 ut rt := by
                intro r0 rt; dsimp [Q]; rw [eU.symm_apply_apply, eR.symm_apply_apply]
              simp_rw [hsucc_f, hsucc_u, hQ_s]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun rt _ => ?_)
              by_cases he : (rt i).1.1 (ut i) = (rt i).2
              · simp [he]
              · simp only [he, ↓reduceIte, ← Finset.sum_mul, hW0_row u0]
            simp_rw [h2, ← Finset.mul_sum]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u0 _ => by rw [← Finset.mul_sum])
        rw [hswap, umt2_sum_div]; refine Finset.sum_le_sum (fun u0 _ => ?_)
        rw [← mul_div_assoc']; exact mul_le_mul_of_nonneg_left ((hQ_t u0).2.2.2) (hp0.1 u0)
      have hchain := klDiv_chain_unif N hN b p hp; dsimp at hchain
      have hchain_eq : klDiv p (fun _ => (1 / (N : ℝ)) ^ (b + 1)) / (S : ℝ) =
          klDiv p0 (fun _ => 1 / (N : ℝ)) / (S : ℝ) +
          (∑ u0 : Fin N, p0 u0 * klDiv (pTail u0) (fun _ => (1 / (N : ℝ)) ^ b)) / (S : ℝ) := by
        rw [← add_div]; exact congrArg (· / (S : ℝ)) hchain
      linarith

/-- Pullback `(19.3)` of any new `b`-letter upper vector `l'` at slope `0 < s ≤ S`:
    `l_s(x) = -s⁻¹ log₂ E_{u ~ U_N^b}[2^{-s l'(x, u)}]` is a valid base upper vector for `T`. -/
theorem binaryLift_pullback_isUpperVector (T : LossTable) (S : ℕ) (hS : 0 < S)
    (b : ℕ+) (l' : Word (binaryLiftTable T S).X b.1 → ℝ)
    (hl' : IsUpperVector (binaryLiftTable T S) b l') (s : ℝ) (hs0 : 0 < s) (hsS : s ≤ S) :
    let K := commonDenom T
    let L := 2 ^ S
    let N := K * L
    let l_s : Word T.X b.1 → ℝ := fun x =>
      -s⁻¹ * log2 (((1 / (N : ℝ)) ^ b.1) *
        ∑ u : Word N b.1, (2 : ℝ) ^ (-s * l' (fun i => finProdEquiv T.X N (x i, u i))))
    IsUpperVector T b l_s := by
  classical
  intro K L N l_s; have hK : 0 < K := commonDenom_pos T
  have hL : 0 < L := Nat.pow_pos (n := S) (by decide : 0 < 2)
  have hN : 0 < N := Nat.mul_pos hK hL; have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have h1Nb_pos : (0 : ℝ) < (1 / (N : ℝ)) ^ b.1 := pow_pos h1N_pos b.1
  have hSR_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hcrit : (K * L + 2 ^ S - 1) ^ K ≤ 2 ^ S * (K * L) ^ K :=
    (sharp_balanced_size_test K L S hK hL hS).1 le_rfl
  let combine : Word T.X b.1 → Word N b.1 → Word (binaryLiftTable T S).X b.1 :=
    fun x u i => finProdEquiv T.X N (x i, u i)
  let Z : Word T.X b.1 → ℝ := fun x => ∑ u : Word N b.1, (2 : ℝ) ^ (-s * l' (combine x u))
  have hZ_pos : ∀ x, 0 < Z x := fun x =>
    Finset.sum_pos (fun _ _ => by positivity) ⟨fun _ => ⟨0, hN⟩, Finset.mem_univ _⟩
  have hZ_bounds : ∀ x, (N : ℝ) ^ b.1 * (2 : ℝ) ^ (-s * (b.1 : ℝ)) ≤ Z x ∧ Z x ≤ (N : ℝ) ^ b.1 := by
    intro x; have hcard : (Fintype.card (Word N b.1) : ℝ) = (N : ℝ) ^ b.1 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    refine ⟨?_, ?_⟩
    · calc (N : ℝ) ^ b.1 * (2 : ℝ) ^ (-s * (b.1 : ℝ))
          = ∑ _u : Word N b.1, (2 : ℝ) ^ (-s * (b.1 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        _ ≤ Z x := Finset.sum_le_sum (fun u _ => Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (mul_le_mul_of_nonpos_left (hl'.2.1 _) (neg_nonpos.mpr hs0.le)))
    · calc Z x ≤ ∑ _u : Word N b.1, (1 : ℝ) := Finset.sum_le_sum (fun u _ =>
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0.le) (hl'.1 _)))
        _ = (N : ℝ) ^ b.1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
  have hls_bounds : ∀ x, 0 ≤ l_s x ∧ l_s x ≤ (b.1 : ℝ) := by
    intro x; have havg_le1 : ((1 / (N : ℝ)) ^ b.1) * Z x ≤ 1 := by
      calc ((1 / (N : ℝ)) ^ b.1) * Z x
          ≤ ((1 / (N : ℝ)) ^ b.1) * (N : ℝ) ^ b.1 :=
            mul_le_mul_of_nonneg_left (hZ_bounds x).2 h1Nb_pos.le
        _ = 1 := by rw [← mul_pow, one_div_mul_cancel hNR.ne', one_pow]
    have havg_ge : (2 : ℝ) ^ (-s * (b.1 : ℝ)) ≤ ((1 / (N : ℝ)) ^ b.1) * Z x := by
      calc (2 : ℝ) ^ (-s * (b.1 : ℝ))
          = ((1 / (N : ℝ)) ^ b.1) * ((N : ℝ) ^ b.1 * (2 : ℝ) ^ (-s * (b.1 : ℝ))) := by
            rw [← mul_assoc, ← mul_pow, one_div_mul_cancel hNR.ne', one_pow, one_mul]
        _ ≤ ((1 / (N : ℝ)) ^ b.1) * Z x := mul_le_mul_of_nonneg_left (hZ_bounds x).1 h1Nb_pos.le
    refine ⟨?_, ?_⟩
    · have hlog_np : log2 (((1 / (N : ℝ)) ^ b.1) * Z x) ≤ 0 :=
        log2_nonpos (mul_nonneg h1Nb_pos.le (hZ_pos x).le) havg_le1
      dsimp [l_s]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hs0.le)) hlog_np
    · have hlog_ge : -s * (b.1 : ℝ) ≤ log2 (((1 / (N : ℝ)) ^ b.1) * Z x) := by
        calc -s * (b.1 : ℝ) = log2 ((2 : ℝ) ^ (-s * (b.1 : ℝ))) := (log2_two_rpow _).symm
          _ ≤ log2 (((1 / (N : ℝ)) ^ b.1) * Z x) := log2_le_log2 (by positivity) havg_ge
      dsimp [l_s]
      have hmul : -s⁻¹ * log2 (((1 / (N : ℝ)) ^ b.1) * Z x) ≤ -s⁻¹ * (-s * (b.1 : ℝ)) :=
        mul_le_mul_of_nonpos_left hlog_ge (neg_nonpos.mpr (inv_nonneg.mpr hs0.le))
      have hsimp : -s⁻¹ * (-s * (b.1 : ℝ)) = (b.1 : ℝ) := by { field_simp [hs0.ne'] }; linarith
  refine ⟨fun x => (hls_bounds x).1, fun x => (hls_bounds x).2, fun ν hν => ?_⟩
  let px : Word T.X b.1 → Word N b.1 → ℝ := fun x u => (2 : ℝ) ^ (-s * l' (combine x u)) / Z x
  have hpx_prob : ∀ x, IsProbDist (px x) := fun x =>
    ⟨fun u => div_nonneg (by positivity) (hZ_pos x).le, by
      dsimp [px]; rw [← umt2_sum_div, div_self (hZ_pos x).ne']⟩
  have hgibbs : ∀ x, l_s x =
      (∑ u : Word N b.1, px x u * l' (combine x u)) +
        s⁻¹ * klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) := by
    intro x; have hkl : klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) =
        ∑ u : Word N b.1, px x u *
          (-s * l' (combine x u) - log2 (((1 / (N : ℝ)) ^ b.1) * Z x)) := by
      dsimp [klDiv]; refine Finset.sum_congr rfl (fun u _ => ?_)
      have hpu_pos : 0 < px x u := div_pos (by positivity) (hZ_pos x)
      simp only [hpu_pos.ne', ↓reduceIte]; congr 1; have harg : px x u / (1 / (N : ℝ)) ^ b.1 =
          (2 : ℝ) ^ (-s * l' (combine x u)) / (((1 / (N : ℝ)) ^ b.1) * Z x) := by
        dsimp [px]; ring
      rw [harg, log2_div_sub (by positivity) (mul_pos h1Nb_pos (hZ_pos x)), log2_two_rpow]
    rw [hkl]
    have hsub : ∑ u : Word N b.1, px x u * ((-s * l' (combine x u)) -
        log2 (((1 / (N : ℝ)) ^ b.1) * Z x)) =
        (∑ u, px x u * (-s * l' (combine x u))) - log2 (((1 / (N : ℝ)) ^ b.1) * Z x) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [← Finset.sum_mul, (hpx_prob x).2, one_mul]
    rw [hsub]
    have hsum1 : ∑ u, px x u * (-s * l' (combine x u)) = -s * ∑ u, px x u * l' (combine x u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
    have hinv_c : s⁻¹ * (-s * ∑ u, px x u * l' (combine x u)) =
        -(∑ u, px x u * l' (combine x u)) := by
      rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hs0.ne', neg_one_mul]
    rw [hsum1]; dsimp [l_s]; linarith [hinv_c]
  have hQ_all : ∀ x : Word T.X b.1, ∃ Q : Word N b.1 → (Fin b.1 → BalMap K L × Fin K) → ℝ,
      (∀ u fj, 0 ≤ Q u fj) ∧
      (∀ u, ∑ fj, Q u fj = px x u) ∧
      (∀ fj, ∑ u, Q u fj = (1 / ((Fintype.card (BalMap K L) * K : ℕ) : ℝ)) ^ b.1) ∧
      (∑ i : Fin b.1, ∑ u : Word N b.1, ∑ fj : Fin b.1 → BalMap K L × Fin K,
        (if (fj i).1.1 (u i) = (fj i).2 then 0 else Q u fj)) ≤
        klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) / (S : ℝ) :=
    fun x => wordCoupling_exists K L S hK hL hS hcrit b.1 (px x) (hpx_prob x)
  let Qx (x : Word T.X b.1) := Classical.choose (hQ_all x)
  have hQx : ∀ x, _ := fun x => Classical.choose_spec (hQ_all x)
  let M_f := Fintype.card (BalMap K L)
  have hBal_ne : Nonempty (BalMap K L) := balMap_nonempty K L hK hL
  have hM_pos : 0 < M_f := @Fintype.card_pos _ _ hBal_ne
  let eBal : BalMap K L ≃ Fin M_f := Fintype.equivFin (BalMap K L)
  let splitFJ : (Fin b.1 → BalMap K L × Fin K) ≃
      (Fin b.1 → BalMap K L) × (Fin b.1 → Fin K) :=
    { toFun := fun fj => (fun i => (fj i).1, fun i => (fj i).2),
      invFun := fun p i => (p.1 i, p.2 i),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let q_opt : Fin b.1 → Fin T.Q := fun i =>
    Classical.choose (Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
      (fun q => h_q T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0) q))
  have hq_opt : ∀ i : Fin b.1,
      g T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0) =
        h_q T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0) (q_opt i) := fun i =>
    (Classical.choose_spec (Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hQ)
      (fun q => h_q T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0) q))).2
  let Uf : ℝ := (1 / (M_f : ℝ)) ^ b.1; let Uk : ℝ := (1 / (K : ℝ)) ^ b.1
  have hUf_pos : 0 < Uf := pow_pos (div_pos one_pos (Nat.cast_pos.mpr hM_pos)) b.1
  have hUk_pos : 0 < Uk := pow_pos (div_pos one_pos hKR) b.1
  have hUK_sum : ∑ _j : Fin b.1 → Fin K, Uk = 1 := by
    have hc : (Fintype.card (Fin b.1 → Fin K) : ℝ) = (K : ℝ) ^ b.1 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    dsimp [Uk]; rw [← mul_pow, mul_one_div_cancel hKR.ne', one_pow]
  have hUF_sum : ∑ _f : Fin b.1 → BalMap K L, Uf = 1 := by
    have hc : (Fintype.card (Fin b.1 → BalMap K L) : ℝ) = (M_f : ℝ) ^ b.1 := by
      have hcard : Fintype.card (BalMap K L) = M_f := rfl
      rw [Fintype.card_fun, hcard, Fintype.card_fin, Nat.cast_pow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    dsimp [Uf]; rw [← mul_pow, mul_one_div_cancel (Nat.cast_pos.mpr hM_pos).ne', one_pow]
  have hUfUk : Uf * Uk = (1 / ((M_f * K : ℕ) : ℝ)) ^ b.1 := by
    dsimp [Uf, Uk]; rw [← mul_pow]; congr 1; push_cast; ring
  let wordEquiv : Word T.X b.1 × Word N b.1 ≃ Word (binaryLiftTable T S).X b.1 :=
    { toFun := fun p => combine p.1 p.2, invFun := fun w =>
        (fun i => ((blX T S).symm (w i)).1, fun i => ((blX T S).symm (w i)).2)
      left_inv := fun p => by
        ext i <;> [exact congrArg Fin.val
            (Prod.ext_iff.mp ((blX T S).symm_apply_apply (p.1 i, p.2 i))).1;
          exact congrArg Fin.val
            (Prod.ext_iff.mp ((blX T S).symm_apply_apply (p.1 i, p.2 i))).2]
      right_inv := fun w => by
        ext i; dsimp [combine]; exact congrArg Fin.val ((blX T S).apply_symm_apply (w i)) }
  have hper_f : ∀ f : Fin b.1 → BalMap K L,
      Uf * (∑ i : Fin b.1, g T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0)) -
      (∑ i : Fin b.1, ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
        (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))) ≤
      ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
        Qx x u (splitFJ.symm (f, j)) * l' (combine x u) := by
    intro f; let μ_f : Word (binaryLiftTable T S).X b.1 → ℝ := fun w =>
      let (x, u) := wordEquiv.symm w
      (ν x * ∑ j : Fin b.1 → Fin K, Qx x u (splitFJ.symm (f, j))) / Uf
    have hμ_f : IsProbDist μ_f := by
      refine ⟨fun w => div_nonneg (mul_nonneg (hν.1 _) (Finset.sum_nonneg (fun j _ =>
        (hQx _).1 _ _))) hUf_pos.le, ?_⟩
      rw [← Fintype.sum_equiv wordEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hsub : ∀ x u, μ_f (wordEquiv (x, u)) =
          (ν x * ∑ j : Fin b.1 → Fin K, Qx x u (splitFJ.symm (f, j))) / Uf := by
        intro x u; dsimp [μ_f]; rw [wordEquiv.symm_apply_apply]
      simp_rw [hsub, ← umt2_sum_div, ← Finset.mul_sum]
      have hsum_x : ∀ x, ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
          Qx x u (splitFJ.symm (f, j)) = Uf := by
        intro x; rw [Finset.sum_comm]
        have h1 : ∀ j, ∑ u : Word N b.1, Qx x u (splitFJ.symm (f, j)) = Uf * Uk := by
          intro j; rw [(hQx x).2.2.1 (splitFJ.symm (f, j)), hUfUk]
        have hcK : (Fintype.card (Fin b.1 → Fin K) : ℝ) = (K : ℝ) ^ b.1 := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcK]
        have hpow_eq : ((K : ℝ) ^ b.1) * (Uf * Uk) = Uf * ((K : ℝ) ^ b.1 * Uk) := by ring
        rw [hpow_eq]; have hK_cancel : (K : ℝ) ^ b.1 * Uk = 1 := by
          dsimp [Uk]; rw [← mul_pow, mul_one_div_cancel hKR.ne', one_pow]
        rw [hK_cancel, mul_one]
      simp_rw [hsum_x, ← Finset.sum_mul, hν.2, one_mul, div_self hUf_pos.ne']
    have hupper := hl'.2.2 μ_f hμ_f
    have hcoord_lb : ∀ i : Fin b.1, g T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0) -
        (∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
          (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))) / Uf ≤
        g (binaryLiftTable T S) (fun w0 => ∑ w, if w i = w0 then μ_f w else 0) := by
      intro i; let q_i : Fin (binaryLiftTable T S).Q := (blQ T S) (q_opt i, eBal (f i))
      let m_f : Fin (binaryLiftTable T S).X → ℝ := fun w0 => ∑ w, if w i = w0 then μ_f w else 0
      have hhq_le : h_q (binaryLiftTable T S) m_f q_i ≤ g (binaryLiftTable T S) m_f :=
        Finset.le_sup' (fun q' : Fin (binaryLiftTable T S).Q => h_q (binaryLiftTable T S) m_f q')
          (Finset.mem_univ q_i)
      refine le_trans ?_ hhq_le
      refine Finset.le_inf' (fin_univ_nonempty (binaryLiftTable T S).hA) _ (fun a' _ => ?_)
      let az := (blA T S).symm a'; have hexp_eq :
          (∑ w0 : Fin (binaryLiftTable T S).X,
            (∑ w, if w i = w0 then μ_f w else 0) * ((binaryLiftTable T S).c w0 q_i a' : ℝ)) =
          (∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
            Qx x u (splitFJ.symm (f, j)) *
              ((binaryLiftTable T S).c (combine x u i) q_i a' : ℝ)) / Uf := by
        rw [umt2_sum_div]; have hswap1 :
            ∑ w0, (∑ w, if w i = w0 then μ_f w else 0) * ((binaryLiftTable T S).c w0 q_i a' : ℝ) =
            ∑ w, μ_f w * ((binaryLiftTable T S).c (w i) q_i a' : ℝ) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          have : ∀ w0, (if w i = w0 then μ_f w else 0) * ((binaryLiftTable T S).c w0 q_i a' : ℝ) =
              if w i = w0 then μ_f w * ((binaryLiftTable T S).c (w i) q_i a' : ℝ) else 0 := by
            intro w0; by_cases hw : w i = w0 <;> simp [hw]
          simp_rw [this]; simp
        rw [hswap1, ← Fintype.sum_equiv wordEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.mul_sum, umt2_sum_div]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hμ_val : μ_f (combine x u) =
            (ν x * ∑ j : Fin b.1 → Fin K, Qx x u (splitFJ.symm (f, j))) / Uf := by
          have hwe : wordEquiv.symm (combine x u) = (x, u) := wordEquiv.symm_apply_apply (x, u)
          dsimp [μ_f]; rw [hwe]
        rw [hμ_val, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by dsimp [combine]; ring)
      rw [hexp_eq]; let c_res : Fin T.X → Fin K → ℝ := fun x0 r0 =>
        if (r0.1 + az.2.1) % K < lossNum T x0 (q_opt i) az.1 then 1 else 0
      have hc_diff : ∀ (x : Word T.X b.1) (u : Word N b.1) (j : Fin b.1 → Fin K),
          c_res (x i) (j i) - (if (f i).1 (u i) = j i then 0 else 1) ≤
            ((binaryLiftTable T S).c (combine x u i) q_i a' : ℝ) := by
        intro x u j; have hc_val : ((binaryLiftTable T S).c (combine x u i) q_i a' : ℝ) =
            c_res (x i) ((f i).1 (u i)) := by
          dsimp [binaryLiftTable, combine, blX, blQ, blA, q_i, c_res, az]
          rw [(finProdEquiv T.X N).symm_apply_apply, (finProdEquiv T.Q M_f).symm_apply_apply,
            eBal.symm_apply_apply]
          split_ifs <;> norm_num
        rw [hc_val]; by_cases he : (f i).1 (u i) = j i
        · rw [he]; simp
        · simp only [he, ↓reduceIte]
          have h0 : 0 ≤ c_res (x i) ((f i).1 (u i)) := by dsimp [c_res]; split_ifs <;> norm_num
          have h1 : c_res (x i) (j i) ≤ 1 := by { dsimp [c_res]; split_ifs <;> norm_num }; linarith
      have hsum_cmp :
          (∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
            Qx x u (splitFJ.symm (f, j)) * c_res (x i) (j i)) -
          (∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
            (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))) ≤
          ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
            Qx x u (splitFJ.symm (f, j)) *
              ((binaryLiftTable T S).c (combine x u i) q_i a' : ℝ) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum (fun x _ => ?_)
        rw [← Finset.mul_sum]; have hinner_diff :
            (∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
              Qx x u (splitFJ.symm (f, j)) * c_res (x i) (j i)) -
            (∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
              (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))) ≤
            ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
              Qx x u (splitFJ.symm (f, j)) *
                ((binaryLiftTable T S).c (combine x u i) q_i a' : ℝ) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum (fun u _ => ?_)
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum (fun j _ => ?_)
          have hnn := (hQx x).1 u (splitFJ.symm (f, j))
          have hmul := mul_le_mul_of_nonneg_left (hc_diff x u j) hnn
          by_cases he : (f i).1 (u i) = j i
          · simp only [he, ↓reduceIte, sub_zero] at hmul ⊢; exact hmul
          · simp only [he, ↓reduceIte] at hmul ⊢; linarith
        exact mul_le_mul_of_nonneg_left hinner_diff (hν.1 x)
      have hreplace_eq :
          (∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
            Qx x u (splitFJ.symm (f, j)) * c_res (x i) (j i)) / Uf =
          ∑ x0 : Fin T.X, (∑ x : Word T.X b.1, if x i = x0 then ν x else 0) *
            (T.c x0 (q_opt i) az.1 : ℝ) := by
        have hstep_x : ∀ x : Word T.X b.1,
            (∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
              Qx x u (splitFJ.symm (f, j)) * c_res (x i) (j i)) / Uf =
            (T.c (x i) (q_opt i) az.1 : ℝ) := by
          intro x; rw [Finset.sum_comm]; have hsum_j : ∀ j : Fin b.1 → Fin K,
              (∑ u : Word N b.1, Qx x u (splitFJ.symm (f, j)) * c_res (x i) (j i)) =
              (Uf * Uk) * c_res (x i) (j i) := by
            intro j; rw [← Finset.sum_mul, (hQx x).2.2.1 (splitFJ.symm (f, j)), hUfUk]
          simp_rw [hsum_j, ← Finset.mul_sum]
          have hsum_c : ∑ j : Fin b.1 → Fin K, c_res (x i) (j i) =
              (K : ℝ) ^ (b.1 - 1) * (lossNum T (x i) (q_opt i) az.1 : ℝ) := by
            let eJ : (Fin b.1 → Fin K) ≃ Fin K × (Fin (b.1 - 1) → Fin K) :=
              { toFun := fun j => (j i, fun m => j ⟨if m.1 < i.1 then m.1 else m.1 + 1, by
                  have hb : 1 ≤ b.1 := b.2; omega⟩),
                invFun := fun p t => if ht : t = i then p.1 else
                  p.2 ⟨if t.1 < i.1 then t.1 else t.1 - 1, by
                    have hne : t.1 ≠ i.1 := fun h => ht (Fin.ext h); omega⟩
                left_inv := fun j => by
                  ext t; by_cases ht : t = i
                  · subst ht; simp
                  · simp only [ht, ↓reduceDIte]; have hne : t.1 ≠ i.1 := fun h => ht (Fin.ext h)
                    by_cases hlt : t.1 < i.1
                    · simp [hlt]
                    · have : t.1 - 1 < i.1 ↔ False := by omega
                      simp [hlt, this, Nat.sub_add_cancel (by omega : 1 ≤ t.1)]
                right_inv := fun p => by
                  ext
                  · simp
                  · simp only [Fin.ext_iff]; rename_i m; by_cases hm : m.1 < i.1
                    · have hne : (⟨if m.1 < i.1 then m.1 else m.1 + 1,
                        by have hb := b.2; omega⟩ : Fin b.1) ≠ i := by
                        intro h; simp [Fin.ext_iff, hm] at h; omega
                      simp [hne, hm]
                    · have hne : (⟨if m.1 < i.1 then m.1 else m.1 + 1,
                        by have hb := b.2; omega⟩ : Fin b.1) ≠ i := by
                        intro h; simp [Fin.ext_iff, hm] at h; omega
                      have hlt2 : ¬ m.1 + 1 < i.1 := by omega
                      simp [hne, hm, hlt2] }
            rw [← Fintype.sum_equiv eJ _ _ (fun j => rfl), Fintype.sum_prod_type]
            have hconst_r : ∀ r : Fin K,
                ∑ _jt : Fin (b.1 - 1) → Fin K, c_res (x i) r =
                  (K : ℝ) ^ (b.1 - 1) * c_res (x i) r := by
              intro r
              have hcK : (Fintype.card (Fin (b.1 - 1) → Fin K) : ℝ) = (K : ℝ) ^ (b.1 - 1) := by
                rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcK]
            simp_rw [hconst_r, ← Finset.mul_sum]; congr 1
            have hcnt := mod_add_shift_count K hK az.2 (lossNum T (x i) (q_opt i) az.1)
              (lossNum_le_commonDenom T (x i) (q_opt i) az.1)
            have hcard : (Finset.univ.filter (fun r : Fin K =>
                (r.1 + az.2.1) % K < lossNum T (x i) (q_opt i) az.1)).card =
                lossNum T (x i) (q_opt i) az.1 := by
              rw [← hcnt]; congr 1; ext r; simp [add_comm]
            have hcardR : ((Finset.univ.filter (fun r : Fin K =>
                (r.1 + az.2.1) % K < lossNum T (x i) (q_opt i) az.1)).card : ℝ) =
                (lossNum T (x i) (q_opt i) az.1 : ℝ) := by exact_mod_cast hcard
            rw [← hcardR]; dsimp [c_res]; simp [Finset.sum_boole]
          rw [hsum_c]; have hUk_cancel : Uk * (K : ℝ) ^ (b.1 - 1) = 1 / (K : ℝ) := by
            dsimp [Uk]; obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero b.2.ne'
            rw [hb', Nat.add_sub_cancel, pow_succ']; field_simp [hKR.ne']
          rw [show (Uf * (Uk * ((K : ℝ) ^ (b.1 - 1) * (lossNum T (x i) (q_opt i) az.1 : ℝ)))) / Uf =
              (lossNum T (x i) (q_opt i) az.1 : ℝ) / (K : ℝ) by
            calc _ = Uk * (K : ℝ) ^ (b.1 - 1) * (lossNum T (x i) (q_opt i) az.1 : ℝ) := by
                  field_simp [hUf_pos.ne']
              _ = _ := by rw [hUk_cancel]; ring]
          exact_mod_cast (lossNum_div_commonDenom T (x i) (q_opt i) az.1).symm
        calc (∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
              Qx x u (splitFJ.symm (f, j)) * c_res (x i) (j i)) / Uf
            = ∑ x : Word T.X b.1, ν x * (T.c (x i) (q_opt i) az.1 : ℝ) := by
              rw [umt2_sum_div]; refine Finset.sum_congr rfl fun x _ => ?_; rw [← hstep_x x]; ring
          _ = ∑ x0 : Fin T.X, (∑ x : Word T.X b.1, if x i = x0 then ν x else 0) *
                (T.c x0 (q_opt i) az.1 : ℝ) :=
              (sum_marginal_mul ν (fun x => x i) (fun x0 => (T.c x0 (q_opt i) az.1 : ℝ))).symm
      have hhqT_le : g T (fun x0 => ∑ x : Word T.X b.1, if x i = x0 then ν x else 0) ≤
          ∑ x0 : Fin T.X, (∑ x : Word T.X b.1, if x i = x0 then ν x else 0) *
            (T.c x0 (q_opt i) az.1 : ℝ) := by
        rw [hq_opt i]; exact Finset.inf'_le _ (Finset.mem_univ az.1)
      have hdiv_cmp := div_le_div_of_nonneg_right hsum_cmp hUf_pos.le
      rw [sub_div] at hdiv_cmp; linarith
    let lhs_i : Fin b.1 → ℝ := fun i =>
      g T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0)
    let miss_i : Fin b.1 → ℝ := fun i =>
      ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
        (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))
    let rhs_i : Fin b.1 → ℝ := fun i =>
      g (binaryLiftTable T S) (fun w0 => ∑ w, if w i = w0 then μ_f w else 0)
    have hcoord_lb' : ∀ i : Fin b.1, lhs_i i - miss_i i / Uf ≤ rhs_i i := hcoord_lb
    have hsum_coords : (∑ i : Fin b.1, lhs_i i) - (∑ i : Fin b.1, miss_i i) / Uf ≤
        ∑ i : Fin b.1, rhs_i i := by
      have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord_lb' i
      rw [Finset.sum_sub_distrib, ← umt2_sum_div] at hs; exact hs
    have hrhs_eq : ∑ i : Fin b.1, rhs_i i ≤
        (∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
          Qx x u (splitFJ.symm (f, j)) * l' (combine x u)) / Uf := by
      refine le_trans hupper (le_of_eq ?_)
      rw [← Fintype.sum_equiv wordEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type, umt2_sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, umt2_sum_div]; refine Finset.sum_congr rfl fun u _ => ?_
      have hμ_val : μ_f (combine x u) =
          (ν x * ∑ j : Fin b.1 → Fin K, Qx x u (splitFJ.symm (f, j))) / Uf := by
        have hwe : wordEquiv.symm (combine x u) = (x, u) := wordEquiv.symm_apply_apply (x, u)
        dsimp [μ_f]; rw [hwe]
      rw [hμ_val, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]; congr 1; rw [Finset.mul_sum]
    have hmul_Uf := mul_le_mul_of_nonneg_left (le_trans hsum_coords hrhs_eq) hUf_pos.le
    rw [mul_sub, mul_div_cancel₀ _ hUf_pos.ne', mul_div_cancel₀ _ hUf_pos.ne'] at hmul_Uf
    exact hmul_Uf
  have havg_f := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => hper_f f
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hUF_sum, one_mul] at havg_f; have hmiss_bound :
      (∑ f : Fin b.1 → BalMap K L, ∑ i : Fin b.1, ∑ x : Word T.X b.1, ν x *
        ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
          (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))) ≤
      ∑ x : Word T.X b.1, ν x * (klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) / (S : ℝ)) := by
    have hreord : ∀ i : Fin b.1,
        (∑ f, ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ j : Fin b.1 → Fin K,
          (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))) =
        ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, ∑ fj : Fin b.1 → BalMap K L × Fin K,
          (if (fj i).1.1 (u i) = (fj i).2 then 0 else Qx x u fj) := fun i => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum]; conv_rhs => rw [← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Fintype.sum_equiv splitFJ.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          by_cases he : (f i).1 (u i) = j i <;> simp [he, splitFJ]
    rw [Finset.sum_comm]; simp_rw [hreord]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ((hQx x).2.2.2) (hν.1 x)
  have hl'_avg :
      (∑ f : Fin b.1 → BalMap K L, ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1,
        ∑ j : Fin b.1 → Fin K, Qx x u (splitFJ.symm (f, j)) * l' (combine x u)) =
      ∑ x : Word T.X b.1, ν x * ∑ u : Word N b.1, px x u * l' (combine x u) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun u _ => ?_)
    have hsplit_sum :
        (∑ f : Fin b.1 → BalMap K L, ∑ j : Fin b.1 → Fin K,
          Qx x u (splitFJ.symm (f, j)) * l' (combine x u)) =
        (∑ fj : Fin b.1 → BalMap K L × Fin K, Qx x u fj) * l' (combine x u) := by
      rw [← Fintype.sum_equiv splitFJ.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul]
    rw [hsplit_sum, (hQx x).2.1 u]
  have hS_inv : ∀ x, klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) / (S : ℝ) ≤
      s⁻¹ * klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) := fun x => by
    have hkl_nn : 0 ≤ klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) :=
      klDiv_nonneg (hpx_prob x) ⟨fun _ => h1Nb_pos.le, by
        have hcN : (Fintype.card (Word N b.1) : ℝ) = (N : ℝ) ^ b.1 := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcN, ← mul_pow,
          mul_one_div_cancel hNR.ne', one_pow]⟩ (fun _ _ => h1Nb_pos)
    rw [div_eq_mul_inv, mul_comm _ (S : ℝ)⁻¹, mul_comm s⁻¹ _]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hs0 hsS) hkl_nn
  calc
    ∑ i : Fin b.1, g T (fun x => ∑ v : Word T.X b.1, if v i = x then ν v else 0)
        ≤ (∑ f, ∑ x, ν x * ∑ u, ∑ j, Qx x u (splitFJ.symm (f, j)) * l' (combine x u)) +
          (∑ f, ∑ i, ∑ x, ν x * ∑ u, ∑ j,
            (if (f i).1 (u i) = j i then 0 else Qx x u (splitFJ.symm (f, j)))) := by linarith
    _ ≤ (∑ x, ν x * ∑ u, px x u * l' (combine x u)) +
          (∑ x, ν x * (klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1) / (S : ℝ))) :=
        add_le_add (le_of_eq hl'_avg) hmiss_bound
    _ ≤ ∑ x, ν x * ((∑ u, px x u * l' (combine x u)) +
          s⁻¹ * klDiv (px x) (fun _ => (1 / (N : ℝ)) ^ b.1)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum (fun x _ => ?_)
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hS_inv x)) (hν.1 x)
    _ = ∑ x, ν x * l_s x := Finset.sum_congr rfl (fun x _ => by rw [hgibbs x])
theorem binaryLift_V_b_eq_on_interval (T : LossTable) (S : ℕ) (hS : 0 < S)
    (b : ℕ+) {s : ℝ} (hs0 : 0 ≤ s) (hsS : s ≤ S) :
    V_b (binaryLiftTable T S) b s = V_b T b s := by
  by_cases hs_zero : s = 0
  · subst hs_zero; rw [V_b_zero, V_b_zero]
  have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
  apply le_antisymm _ (binaryLift_V_b_lift_ge T S b hs0); let N := commonDenom T * 2 ^ S
  have hK : 0 < commonDenom T := commonDenom_pos T
  have hL : 0 < 2 ^ S := Nat.pow_pos (n := S) (by decide : 0 < 2)
  have hN : 0 < N := Nat.mul_pos hK hL
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have h1Nb_pos : (0 : ℝ) < (1 / (N : ℝ)) ^ b.1 := pow_pos h1N_pos b.1
  obtain ⟨PStar, hPStar_prob, hPStar_sup⟩ := exists_optimal_prior_V_b T b hs0
  let unifN : Word N b.1 → ℝ := fun _ => (1 / (N : ℝ)) ^ b.1
  let combine : Word T.X b.1 → Word N b.1 → Word (binaryLiftTable T S).X b.1 :=
    fun x u i => blX T S (x i, u i)
  let wordEquiv : Word T.X b.1 × Word N b.1 ≃ Word (binaryLiftTable T S).X b.1 :=
    { toFun := fun p => combine p.1 p.2, invFun := fun w =>
        (fun i => ((blX T S).symm (w i)).1, fun i => ((blX T S).symm (w i)).2)
      left_inv := fun p => by
        ext i <;> [exact congrArg Fin.val
            (Prod.ext_iff.mp ((blX T S).symm_apply_apply (p.1 i, p.2 i))).1;
          exact congrArg Fin.val
            (Prod.ext_iff.mp ((blX T S).symm_apply_apply (p.1 i, p.2 i))).2]
      right_inv := fun w => by
        ext i; dsimp [combine]; exact congrArg Fin.val ((blX T S).apply_symm_apply (w i)) }
  let P' : Word (binaryLiftTable T S).X b.1 → ℝ := fun w =>
    let (x, _) := wordEquiv.symm w; PStar x * (1 / (N : ℝ)) ^ b.1
  have hP'_prob : IsProbDist P' := by
    refine ⟨fun w => mul_nonneg (hPStar_prob.1 _) h1Nb_pos.le, ?_⟩
    rw [← Fintype.sum_equiv wordEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hP_eq : ∀ x u, P' (wordEquiv (x, u)) = PStar x * (1 / (N : ℝ)) ^ b.1 := by
      intro x u; dsimp [P']; rw [wordEquiv.symm_apply_apply]
    simp_rw [hP_eq, ← Finset.mul_sum]; have hU : ∑ _u : Word N b.1, (1 / (N : ℝ)) ^ b.1 = 1 := by
      have hcN : (Fintype.card (Word N b.1) : ℝ) = (N : ℝ) ^ b.1 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcN, ← mul_pow,
        mul_one_div_cancel (Nat.cast_pos.mpr hN).ne', one_pow]
    simp_rw [hU, mul_one, hPStar_prob.2]
  have hVb_le : V_b (binaryLiftTable T S) b s ≤
      sSup { w : ℝ | ∃ l' : Word (binaryLiftTable T S).X b.1 → ℝ,
        IsUpperVector (binaryLiftTable T S) b l' ∧ w = ∑ u, P' u * (2 : ℝ) ^ (-s * l' u) } :=
    csInf_le (outer_Vb_bddBelow' (binaryLiftTable T S) b hs0) ⟨P', hP'_prob, rfl⟩
  have hT_bdd := inner_Vb_bddAbove T b hs0 hPStar_prob
  have hne_inner : { w : ℝ | ∃ l' : Word (binaryLiftTable T S).X b.1 → ℝ,
      IsUpperVector (binaryLiftTable T S) b l' ∧
      w = ∑ u, P' u * (2 : ℝ) ^ (-s * l' u) }.Nonempty :=
    ⟨_, fun _ => (b.1 : ℝ), const_upperVector _ b, rfl⟩
  refine le_trans hVb_le (csSup_le hne_inner ?_); rintro w ⟨l', hl', rfl⟩
  let l_s : Word T.X b.1 → ℝ := fun x =>
    -s⁻¹ * log2 (((1 / (N : ℝ)) ^ b.1) * ∑ u : Word N b.1, (2 : ℝ) ^ (-s * l' (combine x u)))
  have hls : IsUpperVector T b l_s := binaryLift_pullback_isUpperVector T S hS b l' hl' s hs_pos hsS
  have heq_moment : ∑ u, P' u * (2 : ℝ) ^ (-s * l' u) =
      ∑ x : Word T.X b.1, PStar x * (2 : ℝ) ^ (-s * l_s x) := by
    rw [← Fintype.sum_equiv wordEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h1 : ∀ u, P' (wordEquiv (x, u)) = PStar x * (1 / (N : ℝ)) ^ b.1 := by
      intro u; dsimp [P']; rw [wordEquiv.symm_apply_apply]
    simp_rw [h1, mul_assoc, ← Finset.mul_sum]; congr 1; have hpow : (2 : ℝ) ^ (-s * l_s x) =
        ((1 / (N : ℝ)) ^ b.1) * ∑ u : Word N b.1, (2 : ℝ) ^ (-s * l' (combine x u)) := by
      have harg_pos : 0 < ((1 / (N : ℝ)) ^ b.1) *
          ∑ u : Word N b.1, (2 : ℝ) ^ (-s * l' (combine x u)) :=
        mul_pos h1Nb_pos (Finset.sum_pos (fun _ _ => by positivity)
          ⟨fun _ => ⟨0, hN⟩, Finset.mem_univ _⟩)
      have hexp : -s * l_s x =
          log2 (((1 / (N : ℝ)) ^ b.1) * ∑ u : Word N b.1, (2 : ℝ) ^ (-s * l' (combine x u))) := by
        dsimp [l_s]; field_simp [hs_pos.ne']
      rw [hexp]; unfold log2
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
        Real.exp_log harg_pos]
    exact hpow.symm
  rw [heq_moment, ← hPStar_sup]; exact le_csSup hT_bdd ⟨l_s, hls, rfl⟩
private lemma C_b_le_mul_log2_X (T : LossTable) (b : ℕ+) {s : ℝ} (hs0 : 0 ≤ s) :
    C_b T b s ≤ (b.1 : ℝ) * log2 (T.X : ℝ) := by
  have hV_lb : (1 / (T.X : ℝ)) ^ b.1 ≤ V_b T b s := by
    unfold V_b
    have hne : { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
        v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
          w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } }.Nonempty := by
      obtain ⟨P0, hP0⟩ := exists_optimal_prior_V_b T b hs0; exact ⟨_, P0, hP0.1, rfl⟩
    refine le_csInf hne ?_; rintro v ⟨P, hP, rfl⟩
    obtain ⟨uStar, _, huStar_max⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Word T.X b.1)) P ⟨fun _ => ⟨0, T.hX⟩, Finset.mem_univ _⟩
    have hmax_ge : (1 / (T.X : ℝ)) ^ b.1 ≤ P uStar := by
      have hsum : 1 ≤ ∑ _u : Word T.X b.1, P uStar := by
        calc (1 : ℝ) = ∑ u, P u := hP.2.symm
          _ ≤ ∑ _u, P uStar := Finset.sum_le_sum (fun u _ => huStar_max u (Finset.mem_univ u))
      have hcardX : (Fintype.card (Word T.X b.1) : ℝ) = (T.X : ℝ) ^ b.1 := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX] at hsum
      have hX_pos : (0 : ℝ) < (T.X : ℝ) := Nat.cast_pos.mpr T.hX
      rw [one_div_pow, one_div, inv_le_iff_one_le_mul₀ (pow_pos hX_pos b.1), mul_comm]; exact hsum
    have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
      refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
      calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
            Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs0) (hl.1 u))) (hP.1 u))
        _ = 1 := by simp [hP.2]
    let lStar : Word T.X b.1 → ℝ := fun u => if u = uStar then 0 else (b.1 : ℝ)
    have hlStar := spike_upperVector T b uStar
    have hterm : (1 / (T.X : ℝ)) ^ b.1 ≤ ∑ u, P u * (2 : ℝ) ^ (-s * lStar u) := by
      have hsingle : P uStar * (2 : ℝ) ^ (-s * lStar uStar) ≤ ∑ u, P u * (2 : ℝ) ^ (-s * lStar u) :=
        Finset.single_le_sum (f := fun u => P u * (2 : ℝ) ^ (-s * lStar u))
          (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _)) (Finset.mem_univ _)
      have h0 : P uStar * (2 : ℝ) ^ (-s * lStar uStar) = P uStar := by { simp [lStar] }; linarith
    exact le_trans hterm (le_csSup hbdd ⟨lStar, hlStar, rfl⟩)
  have hV_pos := V_b_pos T b hs0; have hX_pos : (0 : ℝ) < (T.X : ℝ) := Nat.cast_pos.mpr T.hX
  have hlog := log2_le_log2 (pow_pos (div_pos one_pos hX_pos) b.1) hV_lb
  rw [log2_pow_eq (div_pos one_pos hX_pos) b.1, log2_div_sub one_pos hX_pos, log2_one,
    zero_sub] at hlog
  unfold C_b; linarith
private lemma R_b_obj_bddAbove (T : LossTable) (b : ℕ+) {D : ℚ} (hD0 : 0 ≤ D) :
    BddAbove { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) } := by
  refine ⟨(b.1 : ℝ) * log2 (T.X : ℝ), ?_⟩; rintro v ⟨s, hs0, rfl⟩
  have h1 := C_b_le_mul_log2_X T b hs0; have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Rat.cast_nonneg.mpr hD0
  have hsD : 0 ≤ s * (b.1 : ℝ) * (D : ℝ) := by { positivity }; linarith

/-- `R_b` cutoff at the unscaled slope `log2 |X| / D` (independent of `b`). -/
private lemma R_b_eq_sSup_unscaled_cutoff (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 < D) :
    R_b T b D = sSup { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ log2 (T.X : ℝ) / (D : ℝ) ∧
      v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) } := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD
  have hne_sub : { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ log2 (T.X : ℝ) / (D : ℝ) ∧
      v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) }.Nonempty := by
    refine ⟨0, 0, le_rfl, div_nonneg (log2_nonneg (by exact_mod_cast T.hX)) hD_pos.le, ?_⟩
    unfold C_b; simp [V_b_zero]
  have hbdd_sub : BddAbove { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ log2 (T.X : ℝ) / (D : ℝ) ∧
      v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) } := by
    refine ⟨(b.1 : ℝ) * log2 (T.X : ℝ), ?_⟩; rintro v ⟨s, hs0, _, rfl⟩
    have h1 := C_b_le_mul_log2_X T b hs0; have hsD : 0 ≤ s * (b.1 : ℝ) * (D : ℝ) := by positivity
    linarith
  have hbdd_full := R_b_obj_bddAbove T b hD.le; apply le_antisymm
  · refine csSup_le ⟨0, 0, le_rfl, by unfold C_b; simp [V_b_zero]⟩ ?_
    rintro v ⟨s, hs0, rfl⟩; by_cases hcut : s ≤ log2 (T.X : ℝ) / (D : ℝ)
    · exact le_csSup hbdd_sub ⟨s, hs0, hcut, rfl⟩
    · have hgt : log2 (T.X : ℝ) / (D : ℝ) < s := lt_of_not_ge hcut
      have hprod : log2 (T.X : ℝ) < s * (D : ℝ) := (div_lt_iff₀ hD_pos).mp hgt
      have hneg : C_b T b s - s * (b.1 : ℝ) * (D : ℝ) ≤ 0 := by
        have h1 := C_b_le_mul_log2_X T b hs0
        have h2 : (b.1 : ℝ) * log2 (T.X : ℝ) ≤ (b.1 : ℝ) * (s * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod.le (Nat.cast_nonneg _)
        linarith
      exact le_trans hneg (le_csSup hbdd_sub ⟨0, le_rfl,
        div_nonneg (log2_nonneg (by exact_mod_cast T.hX)) hD_pos.le,
        by unfold C_b; simp [V_b_zero]⟩)
  · exact csSup_le_csSup hbdd_full hne_sub (fun v ⟨s, hs0, _, h⟩ => ⟨s, hs0, h⟩)

/-- Exact Theorem Y (§19.1–19.2): for any finite rational `LossTable` `T`, `S > 0`, and
    `d0 > 0` with `log2 |X| ≤ S * d0`, the explicit binary table `T' = binaryLiftTable T S`
    pulls back every `b`-letter upper vector at slope `0 < s ≤ S` via `(19.3)`, preserves
    `V'_b(s) = V_b(s)` on `0 ≤ s ≤ S` (and `V'_b(s) ≥ V_b(s)` for all `s ≥ 0`), and
    preserves `R_b(D)`, `R_J(D)`, `R_C(D)`, and `R_L(D)` for every rational `d0 ≤ D ≤ 1`. -/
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
      R_L T' D hD0 = R_L T D hD0) := by
  intro T' N
  refine ⟨binaryLiftTable_is_binary T S, fun b l' hl' s hs0 hsS =>
    binaryLift_pullback_isUpperVector T S hS b l' hl' s hs0 hsS,
    fun b s hs0 => binaryLift_V_b_lift_ge T S b hs0,
    fun b s hs0 hsS => binaryLift_V_b_eq_on_interval T S hS b hs0 hsS, ?_⟩
  intro D hDd0 hD1 hD0; have hD_pos : 0 < D := lt_of_lt_of_le hd0 hDd0
  have hD_posR : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hD_pos
  have hcut_le_S : log2 (T.X : ℝ) / (D : ℝ) ≤ (S : ℝ) := by
    rw [div_le_iff₀ hD_posR]; have hd0_le_D : (d0 : ℝ) ≤ (D : ℝ) := Rat.cast_le.mpr hDd0
    exact le_trans hSd0 (mul_le_mul_of_nonneg_left hd0_le_D (Nat.cast_nonneg S))
  have hRb_eq : ∀ b : ℕ+, R_b T' b D = R_b T b D := by
    intro b; have hCb_ge : ∀ s : ℝ, 0 ≤ s → C_b T' b s ≤ C_b T b s := by
      intro s hs0; unfold C_b
      exact neg_le_neg (log2_le_log2 (V_b_pos T b hs0) (binaryLift_V_b_lift_ge T S b hs0))
    have hCb_eq : ∀ s : ℝ, 0 ≤ s → s ≤ S → C_b T' b s = C_b T b s := by
      intro s hs0 hsS; unfold C_b; rw [binaryLift_V_b_eq_on_interval T S hS b hs0 hsS]
    have hT_cut := R_b_eq_sSup_unscaled_cutoff T b hD_pos; have hbdd_T := R_b_obj_bddAbove T b hD0
    have hbdd_T' := R_b_obj_bddAbove T' b hD0
    have hne_sub : { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ log2 (T.X : ℝ) / (D : ℝ) ∧
        v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) }.Nonempty := by
      refine ⟨0, 0, le_rfl, div_nonneg (log2_nonneg (by exact_mod_cast T.hX)) hD_posR.le, ?_⟩
      unfold C_b; simp [V_b_zero]
    have hbdd_sub : BddAbove { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ log2 (T.X : ℝ) / (D : ℝ) ∧
        v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) } := by
      refine ⟨(b.1 : ℝ) * log2 (T.X : ℝ), ?_⟩; rintro v ⟨s, hs0, _, rfl⟩
      have h1 := C_b_le_mul_log2_X T b hs0; have hsD : 0 ≤ s * (b.1 : ℝ) * (D : ℝ) := by positivity
      linarith
    apply le_antisymm
    · refine csSup_le ⟨0, 0, le_rfl, by unfold C_b; simp [V_b_zero]⟩ ?_
      rintro v ⟨s, hs0, rfl⟩; by_cases hs_cut : s ≤ log2 (T.X : ℝ) / (D : ℝ)
      · rw [hCb_eq s hs0 (le_trans hs_cut hcut_le_S), hT_cut]
        exact le_csSup hbdd_sub ⟨s, hs0, hs_cut, rfl⟩
      · have hgt : log2 (T.X : ℝ) / (D : ℝ) < s := lt_of_not_ge hs_cut
        have hprod : log2 (T.X : ℝ) < s * (D : ℝ) := (div_lt_iff₀ hD_posR).mp hgt
        have hneg : C_b T' b s - s * (b.1 : ℝ) * (D : ℝ) ≤ 0 := by
          have h1 := le_trans (hCb_ge s hs0) (C_b_le_mul_log2_X T b hs0)
          have h2 : (b.1 : ℝ) * log2 (T.X : ℝ) ≤ (b.1 : ℝ) * (s * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod.le (Nat.cast_nonneg _)
          linarith
        have h0_le : 0 ≤ R_b T b D := le_csSup hbdd_T ⟨0, le_rfl, by unfold C_b; simp [V_b_zero]⟩
        exact le_trans hneg h0_le
    · rw [hT_cut]
      refine csSup_le hne_sub ?_; rintro v ⟨s, hs0, hs_cut, rfl⟩
      rw [← hCb_eq s hs0 (le_trans hs_cut hcut_le_S)]; exact le_csSup hbdd_T' ⟨s, hs0, rfl⟩
  have hbridgeT := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
  have hbridgeT' := operational_bridge_R_C_eq_R_L_eq_R_1 T' D hD0 hD1; refine ⟨hRb_eq, ?_, ?_, ?_⟩
  · rw [hbridgeT'.2.2, hbridgeT.2.2]; congr 1; funext b; rw [hRb_eq b]
  · rw [hbridgeT'.1, hbridgeT'.2.1, hbridgeT.1, hbridgeT.2.1, hRb_eq 1]
  · rw [hbridgeT'.2.1, hbridgeT.2.1, hRb_eq 1]
end BinaryLiftTransfer
/-! ## Section 3: Two-Action Binary Additivity (§19.4) & `100 × 30 × 3` Gap (§19.5) -/
section TwoActionAnd100x30x3

/-- Every binary-loss table (`c ∈ {0, 1}`) with at most two actions is additive (`R_J = R_C`)
    by Theorem G (`Ch03`). This does NOT assert additivity or decidability at 3 actions. -/
theorem two_action_binary_always_additive (T : LossTable) (hA : T.A ≤ 2)
    (hbin : ∀ x q a, T.c x q a = 0 ∨ T.c x q a = 1) (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    R_J T D hD0 = R_C T D hD0 := by
  by_cases hA1 : T.A = 1
  · have hg0 : ∀ p, IsProbDist p → g T p = 0 := by
      intro p hp; apply le_antisymm _ (g_nonneg T hp.1)
      refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      obtain ⟨a0, ha0⟩ := T.h_row_min ⟨0, T.hX⟩ q
      have hall0 : ∀ x : Fin T.X, T.c x q a0 = 0 := by
        intro x; obtain ⟨ax, hax⟩ := T.h_row_min x q
        have hax_eq : ax = a0 := Fin.ext (by omega); rwa [← hax_eq]
      have hinf := Finset.inf'_le (fun a : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q a : ℝ))
        (Finset.mem_univ a0)
      have hzero : (∑ x : Fin T.X, p x * (T.c x q a0 : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun x _ => by simp [hall0 x])
      have hq_le : h_q T p q ≤ ∑ x : Fin T.X, p x * (T.c x q a0 : ℝ) := hinf; linarith
    refine concave_g_implies_additivity T D hD0 hD1 (fun p hp => ?_); rw [hg0 p hp]
    symm; apply le_antisymm
    · refine csSup_le (by
        refine ⟨0, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
          ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, ?_⟩
        simp [hg0 p hp]) ?_
      rintro v ⟨n, hn, _, lam, ps, ⟨_, _, hps, _⟩, rfl⟩
      exact le_of_eq (Finset.sum_eq_zero (fun i _ => by rw [hg0 (ps i) (hps i), mul_zero]))
    · exact gHat_nonneg T hp
  · have hA2 : T.A = 2 := by have := T.hA; omega
    let edge : Fin T.X → Fin T.X → Bool := fun x1 x2 =>
      decide (x1 ≠ x2 ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A, (1 : ℝ) ≤ (T.c x1 q a : ℝ) + (T.c x2 q a : ℝ))
    have hsymm : ∀ i j, edge i j = edge j i := by
      intro i j; dsimp [edge]
      by_cases h1 : i ≠ j ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A,
          (1 : ℝ) ≤ (T.c i q a : ℝ) + (T.c j q a : ℝ)
      · have h2 : j ≠ i ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A,
            (1 : ℝ) ≤ (T.c j q a : ℝ) + (T.c i q a : ℝ) :=
          ⟨h1.1.symm, let ⟨q, hq⟩ := h1.2; ⟨q, fun a => by linarith [hq a]⟩⟩
        simp [h1, h2]
      · have h2 : ¬ (j ≠ i ∧ ∃ q : Fin T.Q, ∀ a : Fin T.A,
            (1 : ℝ) ≤ (T.c j q a : ℝ) + (T.c i q a : ℝ)) := fun h =>
          h1 ⟨h.1.symm, let ⟨q, hq⟩ := h.2; ⟨q, fun a => by linarith [hq a]⟩⟩
        simp [h1, h2]
    have hirrefl : ∀ i, edge i i = false := fun i => by simp [edge]
    by_cases hedge : ∃ x1 x2 : Fin T.X, edge x1 x2 = true
    · obtain ⟨e1, e2, he12⟩ := hedge
      have he_prop := decide_eq_true_iff.mp he12; let H := indepHypergraph edge hirrefl
      let t := fracCover H; have ht_ge2 : 2 ≤ t := by
        refine le_csInf ⟨(H.edges.card : ℝ), by
          refine ⟨fun F => if F ∈ H.edges then 1 else 0,
            ⟨fun F => by dsimp; split_ifs <;> norm_num, fun F hF => by simp [hF], fun x => ?_⟩,
            by simp⟩
          obtain ⟨F0, hF0, hx0⟩ := H.covers_all x
          have h1 : (1 : ℝ) ≤ if x ∈ F0 then (if F0 ∈ H.edges then 1 else 0) else 0 := by
            simp [hF0, hx0]
          have h2 : (if x ∈ F0 then (if F0 ∈ H.edges then (1 : ℝ) else 0) else 0) ≤
              ∑ F ∈ H.edges, if x ∈ F then (if F ∈ H.edges then 1 else 0) else 0 :=
            Finset.single_le_sum (f := fun F => if x ∈ F then (if F ∈ H.edges then (1 : ℝ) else 0)
              else 0) (fun F _ => by split_ifs <;> norm_num) hF0
          exact le_trans h1 h2⟩ ?_
        rintro v ⟨z, hz, rfl⟩
        have hdisj : Disjoint (H.edges.filter (fun F => e1 ∈ F))
            (H.edges.filter (fun F => e2 ∈ F)) := by
          rw [Finset.disjoint_left]; intro F hF1 hF2
          have hmem1 := Finset.mem_filter.mp hF1; have hmem2 := Finset.mem_filter.mp hF2
          have his : ∀ i ∈ F, ∀ j ∈ F, edge i j = false := (Finset.mem_filter.mp hmem1.1).2
          have := his e1 hmem1.2 e2 hmem2.2; rw [he12] at this; exact Bool.noConfusion this
        have hsub : H.edges.filter (fun F => e1 ∈ F) ∪ H.edges.filter (fun F => e2 ∈ F) ⊆
            H.edges := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have h1 : 1 ≤ ∑ F ∈ H.edges.filter (fun F => e1 ∈ F), z F := by
          rw [Finset.sum_filter]; exact hz.2.2 e1
        have h2 : 1 ≤ ∑ F ∈ H.edges.filter (fun F => e2 ∈ F), z F := by
          rw [Finset.sum_filter]; exact hz.2.2 e2
        have hsum := Finset.sum_union hdisj (f := z)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun F _ _ => hz.1 F); linarith
      have hspec : SinglePriceConflictSpec T 1 t :=
        { edge := edge, hsymm := hsymm, hirrefl := hirrefl, ht_eq := rfl,
          ht_ge2 := ht_ge2, hpair := fun x1 x2 h12 => (decide_eq_true_iff.mp h12).2,
          his_zero := fun S hS q => by
            let a0 : Fin T.A := ⟨0, by omega⟩; let a1 : Fin T.A := ⟨1, by omega⟩
            by_cases h0 : ∀ x ∈ S, T.c x q a0 = 0
            · exact ⟨a0, fun x hx => by simp [h0 x hx], fun x => by
                exact_mod_cast (T.h_bounds x q a0).2⟩
            · by_cases h1 : ∀ x ∈ S, T.c x q a1 = 0
              · exact ⟨a1, fun x hx => by simp [h1 x hx], fun x => by
                  exact_mod_cast (T.h_bounds x q a1).2⟩
              · exfalso
                have hx1_ex : ∃ x1 ∈ S, T.c x1 q a0 ≠ 0 := by
                  by_contra hno; exact h0 (fun x hx => by by_contra hnz; exact hno ⟨x, hx, hnz⟩)
                have hx2_ex : ∃ x2 ∈ S, T.c x2 q a1 ≠ 0 := by
                  by_contra hno; exact h1 (fun x hx => by by_contra hnz; exact hno ⟨x, hx, hnz⟩)
                obtain ⟨x1, hx1S, hx1_nz⟩ := hx1_ex; obtain ⟨x2, hx2S, hx2_nz⟩ := hx2_ex
                have hx1_c0 : T.c x1 q a0 = 1 := (hbin x1 q a0).elim (fun h => (hx1_nz h).elim) id
                have hx2_c1 : T.c x2 q a1 = 1 := (hbin x2 q a1).elim (fun h => (hx2_nz h).elim) id
                have hne : x1 ≠ x2 := by
                  intro heq; subst heq; obtain ⟨ax, hax⟩ := T.h_row_min x1 q
                  have hax_cases : ax = a0 ∨ ax = a1 := by
                    rcases eq_or_ne ax.1 0 with h | h
                    · exact Or.inl (Fin.ext h)
                    · exact Or.inr (Fin.ext (by
                        dsimp [a1]; have h1 := hA2; have h2 := ax.2; omega))
                  rcases hax_cases with rfl | rfl <;> [exact hx1_nz hax; exact hx2_nz hax]
                have hpair_q : ∀ a : Fin T.A, (1 : ℝ) ≤ (T.c x1 q a : ℝ) + (T.c x2 q a : ℝ) := by
                  intro a; have ha_cases : a = a0 ∨ a = a1 := by
                    rcases eq_or_ne a.1 0 with h | h
                    · exact Or.inl (Fin.ext h)
                    · exact Or.inr (Fin.ext (by
                        dsimp [a1]; have h1 := hA2; have h2 := a.2; omega))
                  rcases ha_cases with rfl | rfl
                  · have hnn := (T.h_bounds x2 q a0).1; rw [hx1_c0]; norm_num; exact_mod_cast hnn
                  · have hnn := (T.h_bounds x1 q a1).1; rw [hx2_c1]; norm_num; exact_mod_cast hnn
                have hedge12 : edge x1 x2 = true := decide_eq_true_iff.mpr ⟨hne, q, hpair_q⟩
                have hfalse := hS x1 hx1S x2 hx2S; rw [hedge12] at hfalse
                exact Bool.noConfusion hfalse
          hunif_half := fun q => by
            refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, ?_⟩, fun x => ?_⟩
            · rw [Finset.sum_const, Finset.card_fin, hA2]; norm_num
            · obtain ⟨ax, hax⟩ := T.h_row_min x q; let a0 : Fin T.A := ⟨0, by omega⟩
              let a1 : Fin T.A := ⟨1, by omega⟩
              have hsum2 : ∑ a : Fin T.A, (1 / 2 : ℝ) * (T.c x q a : ℝ) =
                  (1 / 2 : ℝ) * (T.c x q a0 : ℝ) + (1 / 2 : ℝ) * (T.c x q a1 : ℝ) := by
                have hbij : (Finset.univ : Finset (Fin T.A)) = {a0, a1} := by
                  ext a
                  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                  rcases eq_or_ne a.1 0 with h | h
                  · exact Or.inl (Fin.ext h)
                  · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := a.2; omega))
                rw [hbij, Finset.sum_pair (by
                  intro h; have := congrArg Fin.val h; simp [a0, a1] at this)]
              have ha_cases : ax = a0 ∨ ax = a1 := by
                rcases eq_or_ne ax.1 0 with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := ax.2; omega))
              rcases ha_cases with rfl | rfl
              · have h1 : (T.c x q a1 : ℝ) ≤ 1 := by exact_mod_cast (T.h_bounds x q a1).2
                dsimp only; rw [hsum2, hax]; norm_num; linarith
              · have h0 : (T.c x q a0 : ℝ) ≤ 1 := by exact_mod_cast (T.h_bounds x q a0).2
                dsimp only; rw [hsum2, hax]; norm_num; linarith }
      exact (theorem_G_exact_formula T 1 zero_lt_one t hspec D hD0 hD1).1
    · have hg0 : ∀ p, IsProbDist p → g T p = 0 := by
        intro p hp; apply le_antisymm _ (g_nonneg T hp.1)
        refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
        let a0 : Fin T.A := ⟨0, by omega⟩; let a1 : Fin T.A := ⟨1, by omega⟩
        have hcommon : ∃ a : Fin T.A, ∀ x : Fin T.X, T.c x q a = 0 := by
          by_contra hno
          have h0 : ∃ x1, T.c x1 q a0 ≠ 0 := by
            by_contra h; exact hno ⟨a0, fun x => by by_contra hx; exact h ⟨x, hx⟩⟩
          have h1 : ∃ x2, T.c x2 q a1 ≠ 0 := by
            by_contra h; exact hno ⟨a1, fun x => by by_contra hx; exact h ⟨x, hx⟩⟩
          obtain ⟨x1, hx1_nz⟩ := h0; obtain ⟨x2, hx2_nz⟩ := h1
          have hx1_c0 : T.c x1 q a0 = 1 := (hbin x1 q a0).elim (fun h => (hx1_nz h).elim) id
          have hx2_c1 : T.c x2 q a1 = 1 := (hbin x2 q a1).elim (fun h => (hx2_nz h).elim) id
          have hne : x1 ≠ x2 := by
            intro heq; subst heq; obtain ⟨ax, hax⟩ := T.h_row_min x1 q
            have ha_cases : ax = a0 ∨ ax = a1 := by
              rcases eq_or_ne ax.1 0 with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := ax.2; omega))
            rcases ha_cases with rfl | rfl <;> [exact hx1_nz hax; exact hx2_nz hax]
          have hpair_q : ∀ a : Fin T.A, (1 : ℝ) ≤ (T.c x1 q a : ℝ) + (T.c x2 q a : ℝ) := by
            intro a; have ha_cases : a = a0 ∨ a = a1 := by
              rcases eq_or_ne a.1 0 with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext (by dsimp [a1]; have h1 := hA2; have h2 := a.2; omega))
            rcases ha_cases with rfl | rfl
            · have hnn := (T.h_bounds x2 q a0).1; rw [hx1_c0]; norm_num; exact_mod_cast hnn
            · have hnn := (T.h_bounds x1 q a1).1; rw [hx2_c1]; norm_num; exact_mod_cast hnn
          exact hedge ⟨x1, x2, decide_eq_true_iff.mpr ⟨hne, q, hpair_q⟩⟩
        obtain ⟨ac, hac⟩ := hcommon
        have hinf := Finset.inf'_le (fun a : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q a : ℝ))
          (Finset.mem_univ ac)
        have hzero : (∑ x : Fin T.X, p x * (T.c x q ac : ℝ)) = 0 :=
          Finset.sum_eq_zero (fun x _ => by simp [hac x])
        have hq_le : h_q T p q ≤ ∑ x : Fin T.X, p x * (T.c x q ac : ℝ) := hinf; linarith
      refine concave_g_implies_additivity T D hD0 hD1 (fun p hp => ?_); rw [hg0 p hp]
      symm; apply le_antisymm
      · refine csSup_le (by
          refine ⟨0, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
            ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, ?_⟩
          simp [hg0 p hp]) ?_
        rintro v ⟨n, hn, _, lam, ps, ⟨_, _, hps, _⟩, rfl⟩
        exact le_of_eq (Finset.sum_eq_zero (fun i _ => by rw [hg0 (ps i) (hps i), mul_zero]))
      · exact gHat_nonneg T hp

/-- Shared §19.5–19.6 algebraic one-letter and two-letter curves `A`, `B`, `F`. -/
noncomputable def curveA (z : ℝ) : ℝ := (2 + 3 / z) / 5
noncomputable def curveB (z : ℝ) : ℝ := (4 * z + 96 / z ^ 2) / 100
noncomputable def curveF (z : ℝ) : ℝ := (1 + 4 / z ^ 2) / 5
noncomputable def curveB0 (z : ℝ) : ℝ := (z + 9 / z ^ 2) / 10
private lemma rpow_affine_le_endpoints {z : ℝ} (hz : 1 ≤ z) (a k t0 t1 t : ℝ)
    (ht0 : t0 ≤ t) (ht1 : t ≤ t1) (h01 : t0 < t1) :
    z ^ (a + k * t) ≤ ((t1 - t) / (t1 - t0)) * z ^ (a + k * t0) +
      ((t - t0) / (t1 - t0)) * z ^ (a + k * t1) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hden_pos : 0 < t1 - t0 := sub_pos.mpr h01; let lam0 : ℝ := (t1 - t) / (t1 - t0)
  let lam1 : ℝ := (t - t0) / (t1 - t0)
  have hlam0 : 0 ≤ lam0 := div_nonneg (sub_nonneg.mpr ht1) hden_pos.le
  have hlam1 : 0 ≤ lam1 := div_nonneg (sub_nonneg.mpr ht0) hden_pos.le
  have hsum : lam0 + lam1 = 1 := by
    dsimp [lam0, lam1]; rw [← add_div, sub_add_sub_cancel, div_self hden_pos.ne']
  have hlin : a + k * t = lam0 * (a + k * t0) + lam1 * (a + k * t1) := by
    dsimp [lam0, lam1]; field [hden_pos.ne']
  have hconv := convexOn_exp.2 (Set.mem_univ ((a + k * t0) * Real.log z))
    (Set.mem_univ ((a + k * t1) * Real.log z)) hlam0 hlam1 hsum
  simp_rw [Real.rpow_def_of_pos hz_pos, mul_comm (Real.log z)]
  have heq : (a + k * t) * Real.log z =
      lam0 • ((a + k * t0) * Real.log z) + lam1 • ((a + k * t1) * Real.log z) := by
    rw [hlin, smul_eq_mul, smul_eq_mul]; ring
  rw [heq]; simpa [smul_eq_mul] using hconv

/-- Shared 5-cycle upper bound covering BOTH `table100` (§19.5) and `table50` (§19.6):
    for any `z ≥ 1`, if group bounds `f i` satisfy edge constraints `u i + u (i + 1) ≥ 1`,
    linear convex bound `(1 - 3 u) * max 1 (curveB0 z) + 3 u` on `[0, 1/3]`, and
    `z ^ (1 - 3 u)` on `[1/3, 1]`, then `(∑ i, f i) / 5 ≤ max (z^(-1/2)) (max A B)`. -/
private lemma five_cycle_rpow_pair_half (z x : ℝ) (hz : 1 ≤ z) (hx_def : x = z ^ (-(1 / 2 : ℝ)))
    (hx_sq : x ^ 2 = 1 / z) (a b : ℝ) (ha : 1 / 3 ≤ a) (ha_half : a ≤ 1 / 2) (hab : 1 ≤ a + b) :
    z ^ (1 - 3 * a) + z ^ (1 - 3 * b) ≤ 1 + x ^ 2 := by
  have h1 : z ^ (1 - 3 * a) ≤ (3 - 6 * a) * 1 + (6 * a - 2) * x := by
    have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 3) (1 / 2) a ha ha_half (by norm_num)
    rw [show z ^ (1 + (-3 : ℝ) * (1 / 3)) = 1 by norm_num,
      show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by rw [hx_def]; congr 1; norm_num,
      show ((1 / 2 : ℝ) - a) / ((1 / 2 : ℝ) - 1 / 3) = 3 - 6 * a by ring,
      show (a - 1 / 3) / ((1 / 2 : ℝ) - 1 / 3) = 6 * a - 2 by ring] at hlin
    simpa [sub_eq_add_neg, neg_mul] using hlin
  have h2 : z ^ (1 - 3 * b) ≤ (3 - 6 * a) * x ^ 2 + (6 * a - 2) * x := by
    have hmono : z ^ (1 - 3 * b) ≤ z ^ (1 + (-3 : ℝ) * (1 - a)) :=
      Real.rpow_le_rpow_of_exponent_le hz (by linarith)
    have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 2) (2 / 3) (1 - a)
      (by linarith) (by linarith) (by norm_num)
    rw [show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by rw [hx_def]; congr 1; norm_num,
      show z ^ (1 + (-3 : ℝ) * (2 / 3)) = x ^ 2 by
        rw [hx_sq, show 1 + (-3 : ℝ) * (2 / 3) = -1 by norm_num, Real.rpow_neg_one, one_div],
      show ((2 / 3 : ℝ) - (1 - a)) / ((2 / 3 : ℝ) - 1 / 2) = 6 * a - 2 by ring,
      show ((1 - a) - 1 / 2) / ((2 / 3 : ℝ) - 1 / 2) = 3 - 6 * a by ring] at hlin
    linarith
  have h2x : 2 * x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (1 - x)]
  nlinarith [show 0 ≤ 3 - 6 * a by linarith, show 0 ≤ 6 * a - 2 by linarith]
private lemma five_cycle_rpow_pair (z x : ℝ) (hz : 1 ≤ z) (hx_def : x = z ^ (-(1 / 2 : ℝ)))
    (hx_sq : x ^ 2 = 1 / z) (a b : ℝ) (ha : 1 / 3 ≤ a) (hb : 1 / 3 ≤ b) (hab : 1 ≤ a + b) :
    z ^ (1 - 3 * a) + z ^ (1 - 3 * b) ≤ 1 + x ^ 2 := by
  by_cases ha_half : a ≤ 1 / 2
  · exact five_cycle_rpow_pair_half z x hz hx_def hx_sq a b ha ha_half hab
  · by_cases hb_half : b ≤ 1 / 2
    · rw [add_comm]
      exact five_cycle_rpow_pair_half z x hz hx_def hx_sq b a hb hb_half (by linarith)
    · have ha_gt : 1 / 2 ≤ a := le_of_not_ge ha_half; have hb_gt : 1 / 2 ≤ b := le_of_not_ge hb_half
      have h1 : z ^ (1 - 3 * a) ≤ x := by
        rw [hx_def]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      have h2 : z ^ (1 - 3 * b) ≤ x := by
        rw [hx_def]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      have h2x : 2 * x ≤ 1 + x ^ 2 := by { nlinarith [sq_nonneg (1 - x)] }; linarith
private lemma five_cycle_comb_bound (A B M0 x2 x4 : ℝ) (hA_eq : A = (2 + 3 * x2) / 5)
    (hB_eq : (2 * M0 + 3 * x4) / 5 ≤ max A B) (hC_bound : (M0 + 1 + x2 + 2 * x4) / 5 ≤ max A B)
    (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a * (M0 + 2 * x4 - 1 - 2 * x2) + b * (M0 + x4 - 1 - x2) + (2 + 3 * x2)) / 5 ≤ max A B := by
  let c1 := M0 + 2 * x4 - 1 - 2 * x2; let c2 := M0 + x4 - 1 - x2
  have hcorner : b * c2 + (a * c1 + (2 + 3 * x2)) ≤
      max (a * c1 + (2 + 3 * x2)) (a * (c1 + c2) + (2 + 3 * x2)) := by
    by_cases hsign : 0 ≤ c2
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hc1_end : (a * c1 + (2 + 3 * x2)) / 5 ≤ max A B := by
    by_cases hsign : 0 ≤ c1
    · have hle := mul_le_of_le_one_left hsign ha1
      have hc1' : c1 + (2 + 3 * x2) = M0 + 1 + x2 + 2 * x4 := by dsimp [c1]; ring
      exact le_trans (by linarith) hC_bound
    · have hle := mul_nonpos_of_nonneg_of_nonpos ha0 (le_of_not_ge hsign)
      exact le_trans (show (a * c1 + (2 + 3 * x2)) / 5 ≤ A by rw [hA_eq]; linarith)
        (le_max_left _ _)
  have hc2_end : (a * (c1 + c2) + (2 + 3 * x2)) / 5 ≤ max A B := by
    rw [show c1 + c2 = 2 * M0 + 3 * x4 - 2 - 3 * x2 by dsimp [c1, c2]; ring]
    by_cases hsign : 0 ≤ 2 * M0 + 3 * x4 - 2 - 3 * x2
    · have hle := mul_le_of_le_one_left hsign ha1
      exact le_trans (by linarith) hB_eq
    · have hle := mul_nonpos_of_nonneg_of_nonpos ha0 (le_of_not_ge hsign)
      exact le_trans (show (a * (2 * M0 + 3 * x4 - 2 - 3 * x2) + (2 + 3 * x2)) / 5 ≤ A by
        rw [hA_eq]; linarith) (le_max_left _ _)
  rw [show a * (M0 + 2 * x4 - 1 - 2 * x2) + b * (M0 + x4 - 1 - x2) + (2 + 3 * x2) =
    b * c2 + (a * c1 + (2 + 3 * x2)) by ring]
  have hmax : max (a * c1 + (2 + 3 * x2)) (a * (c1 + c2) + (2 + 3 * x2)) / 5 ≤ max A B := by
    rw [show max (a * c1 + (2 + 3 * x2)) (a * (c1 + c2) + (2 + 3 * x2)) / 5 =
      max ((a * c1 + (2 + 3 * x2)) / 5) ((a * (c1 + c2) + (2 + 3 * x2)) / 5) by
        simp only [div_eq_mul_inv]; exact max_mul_of_nonneg _ _ (by norm_num)]
    exact max_le hc1_end hc2_end
  exact le_trans (div_le_div_of_nonneg_right hcorner (by norm_num)) hmax
private lemma five_cycle_half_comb (A x x2 s0 s1 : ℝ)
    (hA : A = (2 + 3 * x2) / 5) (hxsq : x2 = x ^ 2)
    (hs00 : 0 ≤ s0) (hs01 : s0 ≤ 1) (_hs10 : 0 ≤ s1) (hs1s0 : s1 ≤ s0) :
    (5 * x + s0 * (1 + 2 * x2 - 3 * x) + s1 * (1 + x2 - 2 * x)) / 5 ≤ max x A := by
  have ht2_nn : 0 ≤ 1 + x2 - 2 * x := by rw [hxsq]; nlinarith [sq_nonneg (1 - x)]
  have hstep : 5 * x + s0 * (1 + 2 * x2 - 3 * x) + s1 * (1 + x2 - 2 * x) ≤
      (1 - s0) * (5 * x) + s0 * (2 + 3 * x2) := by
    have h1 : s1 * (1 + x2 - 2 * x) ≤ s0 * (1 + x2 - 2 * x) :=
      mul_le_mul_of_nonneg_right hs1s0 ht2_nn
    linarith
  have hm1 : 5 * x ≤ 5 * max x A := by linarith [le_max_left x A]
  have hm2 : 2 + 3 * x2 ≤ 5 * max x A := by linarith [hA, le_max_right x A]
  nlinarith
private lemma five_cycle_piecewise_max_bound (z : ℝ) (hz : 1 ≤ z)
    (u : Fin 5 → ℝ) (hu0 : ∀ i, 0 ≤ u i) (_hu1 : ∀ i, u i ≤ 1)
    (hedge : ∀ i : Fin 5, 1 ≤ u i + u ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) (f : Fin 5 → ℝ)
    (hf_low : ∀ i, u i ≤ 1 / 3 → f i ≤ (1 - 3 * u i) * max 1 (curveB0 z) + 3 * u i)
    (hf_high : ∀ i, 1 / 3 ≤ u i → f i ≤ z ^ (1 - 3 * u i)) :
    (∑ i : Fin 5, f i) / 5 ≤ max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; let x : ℝ := z ^ (-(1 / 2 : ℝ))
  have hx_pos : 0 < x := by positivity
  have hx_le1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hz (by norm_num)
  have hx_sq : x ^ 2 = 1 / z := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
    norm_num [Real.rpow_neg hz_pos.le, one_div]
  have hpow4 : x ^ 4 = 1 / z ^ 2 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by { ring }; rw [this, hx_sq, one_div_pow]
  have hA_eq : curveA z = (2 + 3 * x ^ 2) / 5 := by dsimp [curveA]; rw [hx_sq]; ring
  let M0 := max 1 (curveB0 z); have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  have hB_eq : (2 * M0 + 3 * x ^ 4) / 5 ≤ max (curveA z) (curveB z) := by
    rw [hpow4]; by_cases hb : curveB0 z ≤ 1
    · have hM0 : M0 = 1 := max_eq_left hb
      rw [hM0]; refine le_trans ?_ (le_max_left _ _); dsimp [curveA]
      have hz_inv : 1 / z ^ 2 ≤ 1 / z := div_le_div_of_nonneg_left zero_le_one hz_pos (by nlinarith)
      calc (2 * 1 + 3 * (1 / z ^ 2)) / 5 ≤ (2 + 3 * (1 / z)) / 5 := by linarith
        _ = (2 + 3 / z) / 5 := by ring
    · have hM0 : M0 = curveB0 z := max_eq_right (le_of_not_ge hb)
      rw [hM0]; refine le_trans (le_of_eq ?_) (le_max_right _ _); dsimp [curveB0, curveB]; ring
  have hrpow_pair : ∀ a b : ℝ, 1 / 3 ≤ a → 1 / 3 ≤ b → 1 ≤ a + b →
      z ^ (1 - 3 * a) + z ^ (1 - 3 * b) ≤ 1 + x ^ 2 :=
    five_cycle_rpow_pair z x hz rfl hx_sq
  have hlow_edge : ∀ i : Fin 5, u i ≤ 1 / 3 → f i ≤ (1 - 3 * u i) * M0 + 3 * u i := hf_low
  have hnei_bound : ∀ i : Fin 5, ∀ m : ℝ, 0 ≤ m → m ≤ 1 / 3 → 1 - m ≤ u i →
      f i ≤ (1 - 3 * m) * x ^ 4 + (3 * m) * x ^ 2 := by
    intro i m hm0 hm1 hge; have hi_ge : 1 / 3 ≤ u i := by linarith
    refine le_trans (hf_high i hi_ge) ?_
    have hmono : z ^ (1 - 3 * u i) ≤ z ^ (1 + (-3 : ℝ) * (1 - m)) :=
      Real.rpow_le_rpow_of_exponent_le hz (by linarith)
    have hlin := rpow_affine_le_endpoints hz 1 (-3) (2 / 3) 1 (1 - m)
      (by linarith) (by linarith) (by norm_num)
    have hl1 : z ^ (1 + (-3 : ℝ) * (2 / 3)) = x ^ 2 := by
      rw [hx_sq]; rw [show (1 + (-3 : ℝ) * (2 / 3)) = -1 by norm_num, Real.rpow_neg_one, one_div]
    have hl2 : z ^ (1 + (-3 : ℝ) * 1) = x ^ 4 := by
      rw [hpow4]; rw [show (1 + (-3 : ℝ) * 1) = -2 by norm_num, Real.rpow_neg hz_pos.le]; norm_num
    rw [hl1, hl2] at hlin; have heq1 : (1 - (1 - m)) / (1 - 2 / 3) = 3 * m := by ring
    have heq2 : ((1 - m) - 2 / 3) / (1 - 2 / 3) = 1 - 3 * m := by { ring }; rw [heq1, heq2] at hlin
    linarith
  have hadj_ne : ∀ i j : Fin 5, (i.1 + 1) % 5 = j.1 → u i < 1 / 3 → 1 / 3 ≤ u j := by
    intro i j hij hi; have h1 := hedge i
    have hj_eq : (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = j := Fin.ext hij
    rw [hj_eq] at h1; linarith
  have h5_unpack : ∀ k : Fin 5,
      (∑ j : Fin 5, f j = f k + f ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ +
        f ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ + f ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩ +
        f ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      (1 - u k ≤ u ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      (1 - u k ≤ u ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩) ∧
      (1 ≤ u ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩ +
        u ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩) := fun k => by
    let k1 : Fin 5 := ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let k2 : Fin 5 := ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
    let k3 : Fin 5 := ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
    let k4 : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
    have hk1 : 1 - u k ≤ u k1 := by have := hedge k; dsimp [k1] at *; linarith
    have hk4 : 1 - u k ≤ u k4 := by
      have := hedge k4; have hm : (⟨(k4.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k :=
        Fin.ext (by fin_cases k <;> simp [k4])
      rw [hm] at this; linarith
    have hk23 : 1 ≤ u k2 + u k3 := by
      have := hedge k2; have hm : (⟨(k2.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k3 :=
        Fin.ext (by fin_cases k <;> simp [k2, k3])
      rwa [hm] at this
    exact ⟨by fin_cases k <;> simp [Fin.sum_univ_five] <;> ring, hk1, hk4, hk23⟩
  have hsum_step : ∀ k : Fin 5,
      u k < 1 / 3 → (∑ j : Fin 5, f j) / 5 ≤ max x (max (curveA z) (curveB z)) := fun k hk => by
    let k1 : Fin 5 := ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let k2 : Fin 5 := ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
    let k3 : Fin 5 := ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
    let k4 : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
    obtain ⟨hsum5, hk1_ge, hk4_ge, hk23_edge⟩ := h5_unpack k; have hfk := hlow_edge k hk.le
    have hfk1 := hnei_bound k1 (u k) (hu0 k) hk.le hk1_ge
    have hfk4 := hnei_bound k4 (u k) (hu0 k) hk.le hk4_ge; let t0 := 1 - 3 * u k
    have ht0_0 : 0 ≤ t0 := by dsimp [t0]; linarith
    have ht0_1 : t0 ≤ 1 := by dsimp [t0]; linarith [hu0 k]
    have hC_bound : (M0 + 1 + x ^ 2 + 2 * x ^ 4) / 5 ≤ max (curveA z) (curveB z) := by
      have hdiff : x ^ 4 ≤ x ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hx_pos.le hx_le1 (n := 2)) (sq_nonneg x)]
      have havg : (M0 + 1 + x ^ 2 + 2 * x ^ 4) / 5 ≤
          ((2 + 3 * x ^ 2) / 5 + (2 * M0 + 3 * x ^ 4) / 5) / 2 := by linarith
      rw [← hA_eq] at havg
      exact le_trans havg (by have := le_max_left (curveA z) (curveB z); linarith [hB_eq])
    have hcomb_fn : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ a →
        (a * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) +
          b * (M0 + x ^ 4 - 1 - x ^ 2) + (2 + 3 * x ^ 2)) / 5 ≤
          max (curveA z) (curveB z) :=
      five_cycle_comb_bound (curveA z) (curveB z) M0 (x ^ 2) (x ^ 4) hA_eq hB_eq hC_bound
    have hsym_mid : ∀ (a b d e : Fin 5), u a < 1 / 3 → 1 - u a ≤ u b →
        1 - u a ≤ u d → 1 - u k ≤ u d →
        1 - u k ≤ u e → f k + f k1 + f k2 + f k3 + f k4 = f k + f d + f a + f b + f e →
        (∑ j : Fin 5, f j) / 5 ≤ max x (max (curveA z) (curveB z)) :=
      fun a b d e ha hab had hkd hke hperm => by
      have hfa := hlow_edge a ha.le; have hfb := hnei_bound b (u a) (hu0 a) ha.le hab
      have hfd := hnei_bound d (min (u k) (u a)) (le_min (hu0 k) (hu0 a))
        (le_trans (min_le_left _ _) hk.le)
        (by rcases le_total (u k) (u a) with h | h <;> simp [h, had, hkd])
      have hfe := hnei_bound e (u k) (hu0 k) hk.le hke; let ta := 1 - 3 * u a
      have hta0 : 0 ≤ ta := by dsimp [ta]; linarith
      have hta1 : ta ≤ 1 := by dsimp [ta]; linarith [hu0 a]
      rw [hsum5, hperm]; rcases le_total (u k) (u a) with hle | hle
      · rw [min_eq_left hle] at hfd
        exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
          (t0 * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) + ta * (M0 + x ^ 4 - 1 - x ^ 2) +
            (2 + 3 * x ^ 2)) / 5 by dsimp [t0, ta]; linarith)
          (le_trans (hcomb_fn t0 ta ht0_0 ht0_1 hta0 (by dsimp [t0, ta]; linarith))
            (le_max_right x (max (curveA z) (curveB z))))
      · rw [min_eq_right hle] at hfd
        exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
          (ta * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) + t0 * (M0 + x ^ 4 - 1 - x ^ 2) +
            (2 + 3 * x ^ 2)) / 5 by dsimp [t0, ta]; linarith)
          (le_trans (hcomb_fn ta t0 hta0 hta1 ht0_0 (by dsimp [t0, ta]; linarith))
            (le_max_right x (max (curveA z) (curveB z))))
    by_cases hk2 : u k2 < 1 / 3
    · have hk1_ge2 : 1 - u k2 ≤ u k1 := by
        have := hedge k1; have hm : (⟨(k1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k2 :=
          Fin.ext (by fin_cases k <;> simp [k1, k2])
        rw [hm] at this; linarith
      exact hsym_mid k2 k3 k1 k4 hk2 (by linarith) hk1_ge2 hk1_ge hk4_ge (by ring)
    · have hk2_ge : 1 / 3 ≤ u k2 := le_of_not_gt hk2
      by_cases hk3 : u k3 < 1 / 3
      · have hk4_ge3 : 1 - u k3 ≤ u k4 := by
          have := hedge k3; have hm : (⟨(k3.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k4 :=
            Fin.ext (by fin_cases k <;> simp [k3, k4])
          rw [hm] at this; linarith
        exact hsym_mid k3 k2 k4 k1 hk3 (by linarith) hk4_ge3 hk4_ge hk1_ge (by ring)
      · have hk3_ge : 1 / 3 ≤ u k3 := le_of_not_gt hk3
        have hfk23 : f k2 + f k3 ≤ 1 + x ^ 2 := by
          linarith [hrpow_pair (u k2) (u k3) hk2_ge hk3_ge hk23_edge,
            hf_high k2 hk2_ge, hf_high k3 hk3_ge]
        rw [hsum5]
        exact le_trans (show (f k + f k1 + f k2 + f k3 + f k4) / 5 ≤
          (t0 * (M0 + 2 * x ^ 4 - 1 - 2 * x ^ 2) + 0 * (M0 + x ^ 4 - 1 - x ^ 2) +
            (2 + 3 * x ^ 2)) / 5 by dsimp [t0]; linarith)
          (le_trans (hcomb_fn t0 0 ht0_0 ht0_1 le_rfl ht0_0)
            (le_max_right x (max (curveA z) (curveB z))))
  by_cases hlt : ∃ i : Fin 5, u i < 1 / 3
  · obtain ⟨k, hk⟩ := hlt; exact hsum_step k hk
  · have hall_ge : ∀ i : Fin 5, 1 / 3 ≤ u i := fun i => le_of_not_gt (fun h => hlt ⟨i, h⟩)
    have hlow_half : ∀ i : Fin 5, u i ≤ 1 / 2 →
        f i ≤ (3 - 6 * u i) * 1 + (6 * u i - 2) * x := fun i hi => by
      have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 3) (1 / 2) (u i) (hall_ge i) hi
        (by norm_num)
      rw [show z ^ (1 + (-3 : ℝ) * (1 / 3)) = 1 by norm_num,
        show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by dsimp [x]; congr 1; norm_num,
        show ((1 / 2 : ℝ) - u i) / ((1 / 2 : ℝ) - 1 / 3) = 3 - 6 * u i by ring,
        show (u i - 1 / 3) / ((1 / 2 : ℝ) - 1 / 3) = 6 * u i - 2 by ring] at hlin
      exact le_trans (hf_high i (hall_ge i)) (by simpa [sub_eq_add_neg, neg_mul] using hlin)
    have hnei_half : ∀ i : Fin 5, ∀ m : ℝ, 1 / 3 ≤ m → m ≤ 1 / 2 → 1 - m ≤ u i →
        f i ≤ (3 - 6 * m) * x ^ 2 + (6 * m - 2) * x := fun i m hm1 hm2 hge => by
      have hmono : z ^ (1 - 3 * u i) ≤ z ^ (1 + (-3 : ℝ) * (1 - m)) :=
        Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      have hlin := rpow_affine_le_endpoints hz 1 (-3) (1 / 2) (2 / 3) (1 - m)
        (by linarith) (by linarith) (by norm_num)
      rw [show z ^ (1 + (-3 : ℝ) * (1 / 2)) = x by dsimp [x]; congr 1; norm_num,
        show z ^ (1 + (-3 : ℝ) * (2 / 3)) = x ^ 2 by
          rw [hx_sq, show 1 + (-3 : ℝ) * (2 / 3) = -1 by norm_num, Real.rpow_neg_one, one_div],
        show ((2 / 3 : ℝ) - (1 - m)) / ((2 / 3 : ℝ) - 1 / 2) = 6 * m - 2 by ring,
        show ((1 - m) - 1 / 2) / ((2 / 3 : ℝ) - 1 / 2) = 3 - 6 * m by ring] at hlin
      linarith [hf_high i (hall_ge i)]
    have hsum_all_half : ∀ k : Fin 5, u k < 1 / 2 →
        (∑ j : Fin 5, f j) / 5 ≤ max x (max (curveA z) (curveB z)) := fun k hk => by
      let k1 : Fin 5 := ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
      let k2 : Fin 5 := ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
      let k3 : Fin 5 := ⟨(k.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
      let k4 : Fin 5 := ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      obtain ⟨hsum5, hk1_ge, hk4_ge, hk23_edge⟩ := h5_unpack k; have hfk := hlow_half k hk.le
      have hfk1 := hnei_half k1 (u k) (hall_ge k) hk.le hk1_ge
      have hfk4 := hnei_half k4 (u k) (hall_ge k) hk.le hk4_ge; rw [hsum5]
      let t0 := 3 - 6 * u k; have ht0_0 : 0 ≤ t0 := by dsimp [t0]; linarith
      have ht0_1 : t0 ≤ 1 := by dsimp [t0]; linarith [hall_ge k]
      have hwrap : ∀ s0 s1 : ℝ, 0 ≤ s0 → s0 ≤ 1 → 0 ≤ s1 → s1 ≤ s0 →
          (5 * x + s0 * (1 + 2 * x ^ 2 - 3 * x) + s1 * (1 + x ^ 2 - 2 * x)) / 5 ≤
            max x (max (curveA z) (curveB z)) := fun s0 s1 hs00 hs01 hs10 hs1s0 =>
        le_trans (five_cycle_half_comb (curveA z) x (x ^ 2) s0 s1 hA_eq rfl hs00 hs01 hs10 hs1s0)
          (max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      have hsym_half : ∀ a b d e : Fin 5, 1 / 3 ≤ u a → u a < 1 / 2 →
          1 - u a ≤ u b → 1 - u a ≤ u d → 1 - u k ≤ u d → 1 - u k ≤ u e →
          f k + f k1 + f k2 + f k3 + f k4 = f k + f d + f a + f b + f e →
          (f k + f k1 + f k2 + f k3 + f k4) / 5 ≤ max x (max (curveA z) (curveB z)) :=
        fun a b d e ha1 ha2 hab had hkd hke hperm => by
        have hfa := hlow_half a ha2.le; have hfb := hnei_half b (u a) ha1 ha2.le hab
        have hfd := hnei_half d (min (u k) (u a)) (le_min (hall_ge k) ha1)
          (le_trans (min_le_left _ _) hk.le)
          (by rcases le_total (u k) (u a) with h | h <;> simp [h, had, hkd])
        have hfe := hnei_half e (u k) (hall_ge k) hk.le hke; let ta := 3 - 6 * u a
        have hta0 : 0 ≤ ta := by dsimp [ta]; linarith
        have hta1 : ta ≤ 1 := by dsimp [ta]; linarith
        rw [hperm]; rcases le_total (u k) (u a) with hle | hle
        · rw [min_eq_left hle] at hfd
          exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
            (5 * x + t0 * (1 + 2 * x ^ 2 - 3 * x) + ta * (1 + x ^ 2 - 2 * x)) / 5 by
            dsimp [t0, ta]; linarith) (hwrap t0 ta ht0_0 ht0_1 hta0 (by dsimp [t0, ta]; linarith))
        · rw [min_eq_right hle] at hfd
          exact le_trans (show (f k + f d + f a + f b + f e) / 5 ≤
            (5 * x + ta * (1 + 2 * x ^ 2 - 3 * x) + t0 * (1 + x ^ 2 - 2 * x)) / 5 by
            dsimp [t0, ta]; linarith) (hwrap ta t0 hta0 hta1 ht0_0 (by dsimp [t0, ta]; linarith))
      by_cases hk2 : u k2 < 1 / 2
      · have hk1_ge2 : 1 - u k2 ≤ u k1 := by
          have := hedge k1; have hm : (⟨(k1.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k2 :=
            Fin.ext (by fin_cases k <;> simp [k1, k2])
          rw [hm] at this; linarith
        exact hsym_half k2 k3 k1 k4 (hall_ge k2) hk2 (by linarith) hk1_ge2 hk1_ge hk4_ge (by ring)
      · have hk2_ge : 1 / 2 ≤ u k2 := le_of_not_gt hk2
        by_cases hk3 : u k3 < 1 / 2
        · have hk4_ge3 : 1 - u k3 ≤ u k4 := by
            have := hedge k3; have hm : (⟨(k3.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = k4 :=
              Fin.ext (by fin_cases k <;> simp [k3, k4])
            rw [hm] at this; linarith
          exact hsym_half k3 k2 k4 k1 (hall_ge k3) hk3 (by linarith) hk4_ge3 hk4_ge hk1_ge (by ring)
        · have hk3_ge : 1 / 2 ≤ u k3 := le_of_not_gt hk3
          have hfk2_le : f k2 ≤ x := le_trans (hf_high k2 (hall_ge k2))
            (by dsimp [x]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith))
          have hfk3_le : f k3 ≤ x := le_trans (hf_high k3 (hall_ge k3))
            (by dsimp [x]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith))
          exact le_trans (show (f k + f k1 + f k2 + f k3 + f k4) / 5 ≤
            (5 * x + t0 * (1 + 2 * x ^ 2 - 3 * x) + 0 * (1 + x ^ 2 - 2 * x)) / 5 by
            dsimp [t0]; linarith) (hwrap t0 0 ht0_0 ht0_1 le_rfl ht0_0)
    by_cases hlh : ∃ i : Fin 5, u i < 1 / 2
    · obtain ⟨k, hk⟩ := hlh; exact hsum_all_half k hk
    · have hall_half : ∀ i : Fin 5, 1 / 2 ≤ u i := fun i => le_of_not_gt (fun h => hlh ⟨i, h⟩)
      have hsum_le : ∑ i : Fin 5, f i ≤ 5 * x := by
        calc ∑ i : Fin 5, f i ≤ ∑ _i : Fin 5, x := Finset.sum_le_sum fun i _ =>
              le_trans (hf_high i (hall_ge i)) (by
                dsimp [x]; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith [hall_half i]))
          _ = 5 * x := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      have h5 : (∑ i : Fin 5, f i) / 5 ≤ x := by linarith
      exact le_trans h5 (le_max_left x (max (curveA z) (curveB z)))
section Witness100x30x3

/-- Arc sign function on `ℤ/20` for §19.5: `0` at `0, 10`, `1` on `11..19`, `-1` on `1..9`. -/
def arc100 (u : ℕ) : ℤ := if u % 10 = 0 then 0 else if 10 < u % 20 then 1 else -1
lemma arc100_mod20 (u : ℕ) : arc100 (u % 20) = arc100 u := by
  dsimp [arc100]; have h1 : (u % 20) % 10 = u % 10 := by omega
  have h2 : (u % 20) % 20 = u % 20 := Nat.mod_mod _ 20; rw [h1, h2]
lemma arc100_range (u : ℕ) : arc100 u = 0 ∨ arc100 u = 1 ∨ arc100 u = -1 := by
  dsimp [arc100]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

/-- Direct `100 × 30 × 3` binary witness table of §19.5 (`(ℤ/5) × (ℤ/20)`). -/
def table100 : LossTable where
  X := 100; Q := 30; A := 3; hX := by decide
  hQ := by decide
  hA := by decide
  c x' q' a' :=
    let iu := (finProdEquiv 5 20).symm x'; let jr := (finProdEquiv 5 6).symm q'
    let i := iu.1.1; let u := iu.2.1; let j := jr.1.1; let rIdx := jr.2.1
    if rIdx = 0 then if (i = j ∧ a'.1 ≠ 1) ∨ (i = (j + 1) % 5 ∧ a'.1 ≠ 0) then 1 else 0
    else
      let r := 2 * (rIdx - 1)
      if i = j then if ((a'.1 : ℤ) - arc100 ((u + 20 - r) % 20)) % 3 = 0 then 1 else 0
      else if i = (j + 1) % 5 then
        if ((a'.1 : ℤ) - arc100 ((u + 20 - (r + 1)) % 20)) % 3 = 0 then 1 else 0
      else 0
  h_bounds := fun _ _ _ => by dsimp; split_ifs <;> norm_num
  h_row_min := fun x' q' => by
    let iu := (finProdEquiv 5 20).symm x'; let jr := (finProdEquiv 5 6).symm q'
    by_cases hr : jr.2.1 = 0
    · by_cases hij : iu.1.1 = jr.1.1
      · refine ⟨⟨1, by decide⟩, ?_⟩
        have hne : iu.1.1 ≠ (jr.1.1 + 1) % 5 := by have := jr.1.2; omega
        dsimp [iu, jr] at hr hne; dsimp; simp [hr, hne]
      · refine ⟨⟨0, by decide⟩, ?_⟩
        dsimp [iu, jr] at hr hij; dsimp; simp [hr, hij]
    · have ha_ex : ∀ v : ℤ, ∃ a : Fin 3, ((a.1 : ℤ) - v) % 3 ≠ 0 := by
        intro v; by_cases h0 : ((0 : ℤ) - v) % 3 ≠ 0
        · exact ⟨⟨0, by decide⟩, h0⟩
        · refine ⟨⟨1, by decide⟩, ?_⟩; have h0e : (-v) % 3 = 0 := by simpa using h0
          dsimp; omega
      by_cases hij : iu.1.1 = jr.1.1
      · obtain ⟨a, ha⟩ := ha_ex (arc100 ((iu.2.1 + 20 - 2 * (jr.2.1 - 1)) % 20))
        refine ⟨a, ?_⟩; dsimp [iu, jr] at hr hij ha
        dsimp; simp only [hr, hij, ↓reduceIte, ha]
      · by_cases hij1 : iu.1.1 = (jr.1.1 + 1) % 5
        · obtain ⟨a, ha⟩ := ha_ex (arc100 ((iu.2.1 + 20 - (2 * (jr.2.1 - 1) + 1)) % 20))
          refine ⟨a, ?_⟩; dsimp [iu, jr] at hr hij hij1 ha
          dsimp; simp only [hr, hij, hij1, ↓reduceIte, ha]
        · refine ⟨⟨0, by decide⟩, ?_⟩
          dsimp [iu, jr] at hr hij hij1; dsimp; simp [hr, hij, hij1]
lemma table100_edge_charge (i : Fin 5) (u : Fin 20) (j : Fin 5) (a : Fin 3) :
    table100.c (finProdEquiv 5 20 (i, u)) (finProdEquiv 5 6 (j, 0)) a =
      if (i.1 = j.1 ∧ a.1 ≠ 1) ∨ (i.1 = (j.1 + 1) % 5 ∧ a.1 ≠ 0) then 1 else 0 := by
  dsimp [table100]
  rw [(finProdEquiv 5 20).symm_apply_apply, (finProdEquiv 5 6).symm_apply_apply]; simp
private lemma table100_mark_sep_residue (u v w : ℕ) (hu : u < 20) (hv : v < 20) (hw : w < 20)
    (huv : u < v) (hvw : v < w) :
    ∃ x ∈ ({u, v, w} : Finset ℕ), ∃ y z : ℕ, {x, y, z} = ({u, v, w} : Finset ℕ) ∧
      (y + 20 - x) % 20 ≤ 9 ∧ 11 ≤ (z + 20 - x) % 20 ∧ (z + 20 - x) % 20 ≤ 19 ∧
      (1 ≤ (y + 20 - x) % 20) := by
  let d1 := v - u; let d2 := w - v
  let d3 := 20 + u - w; have hd_sum : d1 + d2 + d3 = 20 := by dsimp [d1, d2, d3]; omega
  by_cases h1 : d1 ≤ 9 ∧ d3 ≤ 9
  · refine ⟨u, by simp, v, w, by simp, by dsimp [d1] at h1; omega,
      by dsimp [d3] at h1; omega, by dsimp [d3] at h1; omega, by dsimp [d1] at h1; omega⟩
  · by_cases h2 : d1 ≤ 9 ∧ d2 ≤ 9
    · have hset2 : ({v, w, u} : Finset ℕ) = {u, v, w} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨v, by simp, w, u, hset2, by dsimp [d2] at h2; omega,
        by dsimp [d1] at h2; omega, by dsimp [d1] at h2; omega, by dsimp [d2] at h2; omega⟩
    · have h3 : d2 ≤ 9 ∧ d3 ≤ 9 := by dsimp [d1, d2, d3] at *; omega
      have hset3 : ({w, u, v} : Finset ℕ) = {u, v, w} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      refine ⟨w, by simp, u, v, hset3, by dsimp [d3] at h3; omega,
        by dsimp [d2] at h3; omega, by dsimp [d2] at h3; omega, by dsimp [d3] at h3; omega⟩
private lemma arc100_cut_distinct (k : ℕ) (hk : k < 10) (x y z : ℕ)
    (hx : x < 20) (hy : y < 20) (hz : z < 20) (hxk : x % 10 = k)
    (hy_lo : 1 ≤ (y + 20 - x) % 20) (hy_hi : (y + 20 - x) % 20 ≤ 9)
    (hz_lo : 11 ≤ (z + 20 - x) % 20) (_hz_hi : (z + 20 - x) % 20 ≤ 19) :
    arc100 ((x + 20 - k) % 20) ≠ arc100 ((y + 20 - k) % 20) ∧
    arc100 ((x + 20 - k) % 20) ≠ arc100 ((z + 20 - k) % 20) ∧
    arc100 ((y + 20 - k) % 20) ≠ arc100 ((z + 20 - k) % 20) := by
  have hx0 : ((x + 20 - k) % 20) % 10 = 0 := by omega
  have ha_x : arc100 ((x + 20 - k) % 20) = 0 := by dsimp [arc100]; simp [hx0]
  have hy_cases : x < 10 ∨ 10 ≤ x := by { omega }; rcases hy_cases with hx10 | hx10
  · have hxk_eq : k = x := by omega
    have hy10 : 1 ≤ (y + 20 - k) % 20 ∧ (y + 20 - k) % 20 ≤ 9 := by omega
    have hz10 : 11 ≤ (z + 20 - k) % 20 ∧ (z + 20 - k) % 20 ≤ 19 := by omega
    have ha_y : arc100 ((y + 20 - k) % 20) = -1 := by
      dsimp [arc100]; have h1 : (y + 20 - k) % 10 ≠ 0 := by omega
      have h2 : ¬ 10 < (y + 20 - k) % 20 := by { omega }; simp [h1, h2]
    have ha_z : arc100 ((z + 20 - k) % 20) = 1 := by
      dsimp [arc100]; have h1 : (z + 20 - k) % 10 ≠ 0 := by omega
      have h2 : 10 < (z + 20 - k) % 20 := by { omega }; simp [h1, h2]
    rw [ha_x, ha_y, ha_z]; norm_num
  · have hxk_eq : k + 10 = x := by omega
    have hy10 : 11 ≤ (y + 20 - k) % 20 ∧ (y + 20 - k) % 20 ≤ 19 := by omega
    have hz10 : 1 ≤ (z + 20 - k) % 20 ∧ (z + 20 - k) % 20 ≤ 9 := by omega
    have ha_y : arc100 ((y + 20 - k) % 20) = 1 := by
      dsimp [arc100]; have h1 : (y + 20 - k) % 10 ≠ 0 := by omega
      have h2 : 10 < (y + 20 - k) % 20 := by { omega }; simp [h1, h2]
    have ha_z : arc100 ((z + 20 - k) % 20) = -1 := by
      dsimp [arc100]; have h1 : (z + 20 - k) % 10 ≠ 0 := by omega
      have h2 : ¬ 10 < (z + 20 - k) % 20 := by { omega }; simp [h1, h2]
    rw [ha_x, ha_y, ha_z]; norm_num
private lemma one_letter_two_point_lb (T : LossTable) (w1 w2 : Fin T.X) (hne : w1 ≠ w2)
    (c1 c2 rhs : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hcs : c1 + c2 = 1)
    (q : Fin T.Q) (l : Word T.X (1 : ℕ+).1 → ℝ) (hl : IsUpperVector T 1 l)
    (hact : ∀ a : Fin T.A, rhs ≤ c1 * (T.c w1 q a : ℝ) + c2 * (T.c w2 q a : ℝ)) :
    rhs ≤ c1 * l (fun _ => w1) + c2 * l (fun _ => w2) := by
  classical
  let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
    fun w => funext fun t => congrArg w (word_pnat1_eq0 w t), fun _ => rfl⟩
  let m0 : Fin T.X → ℝ := fun x => if x = w1 then c1 else if x = w2 then c2 else 0
  let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => m0 (w 0)
  have hμ : IsProbDist μ := ⟨fun w => by dsimp [μ, m0]; split_ifs <;> linarith, by
    refine (Fintype.sum_equiv e1 _ m0 (fun _ => rfl)).trans ?_
    calc ∑ x : Fin T.X, m0 x = ∑ x : Fin T.X, ((if x = w1 then c1 else 0) +
          if x = w2 then c2 else 0) := Finset.sum_congr rfl fun x _ => by
            dsimp [m0]; by_cases h1 : x = w1
            · subst h1; simp [hne]
            · by_cases h2 : x = w2 <;> simp [h1, h2]
      _ = c1 + c2 := by rw [Finset.sum_add_distrib]; simp
      _ = 1 := hcs⟩
  have hupp := hl.2.2 μ hμ; rw [ch05_fin_sum_pnat_one] at hupp
  have hm_eq : (fun x0 : Fin T.X => ∑ w : Word T.X (1 : ℕ+).1, if w 0 = x0 then μ w else 0) =
      m0 := by
    ext x0; exact (Fintype.sum_equiv e1 _ (fun x => if x = x0 then m0 x else 0)
      (fun _ => rfl)).trans (by simp)
  have hg_le : rhs ≤ g T (fun x0 => ∑ w, if w 0 = x0 then μ w else 0) := by
    rw [hm_eq]; refine le_trans ?_ (Finset.le_sup' (fun q' => h_q T _ q') (Finset.mem_univ q))
    refine Finset.le_inf' (fin_univ_nonempty T.hA) _ fun a _ => ?_
    have hsum : ∑ x : Fin T.X, m0 x * (T.c x q a : ℝ) =
        c1 * (T.c w1 q a : ℝ) + c2 * (T.c w2 q a : ℝ) := by
      calc ∑ x : Fin T.X, m0 x * (T.c x q a : ℝ) =
            ∑ x : Fin T.X, ((if x = w1 then c1 * (T.c w1 q a : ℝ) else 0) +
              if x = w2 then c2 * (T.c w2 q a : ℝ) else 0) := Finset.sum_congr rfl fun x _ => by
            dsimp [m0]; by_cases h1 : x = w1
            · subst h1; simp [hne]
            · by_cases h2 : x = w2 <;> simp [h1, h2]
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [hsum]; exact hact a
  have hrhs : ∑ w : Word T.X (1 : ℕ+).1, μ w * l w =
      c1 * l (fun _ => w1) + c2 * l (fun _ => w2) := by
    refine (Fintype.sum_equiv e1 _ (fun x => m0 x * l (fun _ => x)) (fun w => by
      dsimp [μ, e1]; congr 2; funext t; rw [word_pnat1_eq0 w t])).trans ?_
    calc ∑ x : Fin T.X, m0 x * l (fun _ => x) =
          ∑ x : Fin T.X, ((if x = w1 then c1 * l (fun _ => w1) else 0) +
            if x = w2 then c2 * l (fun _ => w2) else 0) := Finset.sum_congr rfl fun x _ => by
          dsimp [m0]; by_cases h1 : x = w1
          · subst h1; simp [hne]
          · by_cases h2 : x = w2 <;> simp [h1, h2]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  linarith
private lemma one_letter_three_point_lb (T : LossTable) (w1 w2 w3 : Fin T.X)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3) (q : Fin T.Q)
    (l : Word T.X (1 : ℕ+).1 → ℝ) (hl : IsUpperVector T 1 l)
    (hact : ∀ a : Fin T.A, 1 ≤ (T.c w1 q a : ℝ) + (T.c w2 q a : ℝ) + (T.c w3 q a : ℝ)) :
    1 ≤ l (fun _ => w1) + l (fun _ => w2) + l (fun _ => w3) := by
  classical
  let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
    fun w => funext fun t => congrArg w (word_pnat1_eq0 w t), fun _ => rfl⟩
  let m0 : Fin T.X → ℝ := fun x =>
    (if x = w1 then 1 / 3 else 0) + (if x = w2 then 1 / 3 else 0) + (if x = w3 then 1 / 3 else 0)
  let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => m0 (w 0)
  have hm0_nn : ∀ x, 0 ≤ m0 x := fun x => by dsimp [m0]; split_ifs <;> norm_num
  have hμ : IsProbDist μ := ⟨fun w => hm0_nn (w 0),
    (Fintype.sum_equiv e1 _ m0 (fun _ => rfl)).trans (by
      dsimp [m0]; simp_rw [Finset.sum_add_distrib]; simp; norm_num)⟩
  have hupp := hl.2.2 μ hμ; rw [ch05_fin_sum_pnat_one] at hupp
  have hm_eq : (fun x0 : Fin T.X => ∑ w : Word T.X (1 : ℕ+).1, if w 0 = x0 then μ w else 0) =
      m0 := by
    ext x0; exact (Fintype.sum_equiv e1 _ (fun x => if x = x0 then m0 x else 0)
      (fun _ => rfl)).trans (by simp)
  have hg_le : (1 / 3 : ℝ) ≤ g T (fun x0 => ∑ w, if w 0 = x0 then μ w else 0) := by
    rw [hm_eq]; refine le_trans ?_ (Finset.le_sup' (fun q' => h_q T _ q') (Finset.mem_univ q))
    refine Finset.le_inf' (fin_univ_nonempty T.hA) _ fun a _ => ?_
    have hsum : ∑ x : Fin T.X, m0 x * (T.c x q a : ℝ) =
        (1 / 3 : ℝ) * ((T.c w1 q a : ℝ) + (T.c w2 q a : ℝ) + (T.c w3 q a : ℝ)) := by
      dsimp [m0]; simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]; simp; ring
    rw [hsum]; linarith [hact a]
  have hrhs : ∑ w : Word T.X (1 : ℕ+).1, μ w * l w =
      (1 / 3 : ℝ) * (l (fun _ => w1) + l (fun _ => w2) + l (fun _ => w3)) := by
    refine (Fintype.sum_equiv e1 _ (fun x => m0 x * l (fun _ => x)) (fun w => by
      dsimp [μ, e1]; congr 2; funext t; rw [word_pnat1_eq0 w t])).trans ?_
    dsimp [m0]; simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]; simp; ring
  linarith
private lemma fin3_arc100_cover (a : Fin 3) (v1 v2 v3 : ℤ)
    (hv1 : v1 = 0 ∨ v1 = 1 ∨ v1 = -1) (hv2 : v2 = 0 ∨ v2 = 1 ∨ v2 = -1)
    (hv3 : v3 = 0 ∨ v3 = 1 ∨ v3 = -1) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3) :
    (1 : ℝ) ≤ (if ((a.1 : ℤ) - v1) % 3 = 0 then 1 else 0) +
      (if ((a.1 : ℤ) - v2) % 3 = 0 then 1 else 0) +
      (if ((a.1 : ℤ) - v3) % 3 = 0 then 1 else 0) := by
  rcases hv1 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 | h2 <;>
    rcases hv3 with h3 | h3 | h3
  all_goals first
    | exact absurd (h1.trans h2.symm) h12 | exact absurd (h1.trans h3.symm) h13
    | exact absurd (h2.trans h3.symm) h23 | (fin_cases a <;> simp [h1, h2, h3] <;> norm_num)
private lemma table100_three_mark_sep (i : Fin 5) (a b c : Fin 20)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (l : Fin 100 → ℝ) (hl : IsUpperVector table100 1 (fun w => l ⟨(w 0).1, (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 20 (i, a)) + l (finProdEquiv 5 20 (i, b)) +
      l (finProdEquiv 5 20 (i, c)) := by
  classical
  let S3 : Finset ℕ := {a.1, b.1, c.1}
  have hS3_card : S3.card = 3 := by
    have h1 : a.1 ≠ b.1 := fun h => hab (Fin.ext h); have h2 : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
    have h3 : a.1 ≠ c.1 := fun h => hac (Fin.ext h); simp [S3, h1, h2, h3]
  let sorted := S3.sort (· ≤ ·)
  have hlen : sorted.length = 3 := by rw [Finset.length_sort, hS3_card]
  let s0 := sorted[0]'(by omega); let s1 := sorted[1]'(by omega); let s2 := sorted[2]'(by omega)
  have hmem : ∀ s ∈ sorted, s ∈ S3 := fun s hs => (Finset.mem_sort _).mp hs
  have hmem_lt : ∀ t ∈ S3, t < 20 := fun t ht => by
    simp only [S3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> [exact a.2; exact b.2; exact c.2]
  have hs0_lt : s0 < 20 := hmem_lt s0 (hmem _ (List.getElem_mem _))
  have hs1_lt : s1 < 20 := hmem_lt s1 (hmem _ (List.getElem_mem _))
  have hs2_lt : s2 < 20 := hmem_lt s2 (hmem _ (List.getElem_mem _))
  have hnd : sorted.Nodup := Finset.sort_nodup S3 (· ≤ ·)
  have hlenS : (S3.sort (· ≤ ·)).length = 3 := hlen
  have hle01 : s0 ≤ s1 := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S3 (· ≤ ·))
    0 1 (by omega) (by omega) (by omega)
  have hle12 : s1 ≤ s2 := List.pairwise_iff_getElem.mp (Finset.pairwise_sort S3 (· ≤ ·))
    1 2 (by omega) (by omega) (by omega)
  have hne01 : s0 ≠ s1 := (List.nodup_iff_injective_getElem.mp hnd).ne
    (mt (congrArg Fin.val) (by norm_num) : (⟨0, by omega⟩ : Fin sorted.length) ≠ ⟨1, by omega⟩)
  have hne12 : s1 ≠ s2 := (List.nodup_iff_injective_getElem.mp hnd).ne
    (mt (congrArg Fin.val) (by norm_num) : (⟨1, by omega⟩ : Fin sorted.length) ≠ ⟨2, by omega⟩)
  obtain ⟨x, hx_m, y, z, hxyz, hy1, hz1, hz2, hy0⟩ :=
    table100_mark_sep_residue s0 s1 s2 hs0_lt hs1_lt hs2_lt (lt_of_le_of_ne hle01 hne01)
      (lt_of_le_of_ne hle12 hne12)
  have hset_eq : ({s0, s1, s2} : Finset ℕ) = S3 := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact hmem _ (List.getElem_mem _)
    · rw [hS3_card]; simp [hne01, hne12, show s0 ≠ s2 from fun h => by omega]
  rw [hset_eq] at hxyz; have hx_lt : x < 20 := hmem_lt x (by rw [← hxyz]; simp)
  have hy_lt : y < 20 := hmem_lt y (by rw [← hxyz]; simp)
  have hz_lt : z < 20 := hmem_lt z (by rw [← hxyz]; simp); let k := x % 10
  have hk : k < 10 := Nat.mod_lt x (by decide)
  obtain ⟨hxy, hxz, hyz⟩ := arc100_cut_distinct k hk x y z hx_lt hy_lt hz_lt rfl hy0 hy1 hz1 hz2
  have hq_ex : ∃ q : Fin table100.Q, ∀ u : Fin 20,
      (fun a' : Fin table100.A => (table100.c (finProdEquiv 5 20 (i, u)) q a' : ℝ)) =
      fun a' : Fin table100.A =>
        if ((a'.1 : ℤ) - arc100 ((u.1 + 20 - k) % 20)) % 3 = 0 then 1 else 0 := by
    by_cases heven : k % 2 = 0
    · let rIdx : Fin 6 := ⟨k / 2 + 1, by omega⟩
      refine ⟨finProdEquiv 5 6 (i, rIdx), fun u => ?_⟩; ext a'; dsimp [table100]
      rw [(finProdEquiv 5 20).symm_apply_apply, (finProdEquiv 5 6).symm_apply_apply]
      have hne0 : rIdx.1 ≠ 0 := by dsimp [rIdx]; omega
      have h2k : 2 * (rIdx.1 - 1) = k := by dsimp [rIdx]; omega
      simp [hne0, h2k]; split_ifs <;> norm_num
    · let j : Fin 5 := ⟨(i.1 + 4) % 5, Nat.mod_lt _ (by decide)⟩
      let rIdx : Fin 6 := ⟨(k - 1) / 2 + 1, by omega⟩
      refine ⟨finProdEquiv 5 6 (j, rIdx), fun u => ?_⟩; ext a'; dsimp [table100]
      rw [(finProdEquiv 5 20).symm_apply_apply, (finProdEquiv 5 6).symm_apply_apply]
      have hne0 : rIdx.1 ≠ 0 := by dsimp [rIdx]; omega
      have hne_jj1 : (j.1 + 1) % 5 ≠ j.1 := by have := j.2; omega
      have heq_ij1 : i.1 = (j.1 + 1) % 5 := by dsimp [j]; omega
      have h2k1 : 2 * (rIdx.1 - 1) + 1 = k := by dsimp [rIdx]; omega
      simp [hne0, hne_jj1, heq_ij1, h2k1]; split_ifs <;> norm_num
  obtain ⟨q, hq_eq⟩ := hq_ex; let xF : Fin 20 := ⟨x, hx_lt⟩
  let yF : Fin 20 := ⟨y, hy_lt⟩; let zF : Fin 20 := ⟨z, hz_lt⟩
  have hxy_F : xF ≠ yF := fun h => hxy (Fin.ext_iff.mp h)
  have hxz_F : xF ≠ zF := fun h => hxz (Fin.ext_iff.mp h)
  have hyz_F : yF ≠ zF := fun h => hyz (Fin.ext_iff.mp h)
  let px : Fin table100.X := finProdEquiv 5 20 (i, xF)
  let py : Fin table100.X := finProdEquiv 5 20 (i, yF)
  let pz : Fin table100.X := finProdEquiv 5 20 (i, zF)
  have hx1 : px ≠ py := fun h => hxy_F (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).2
  have hx2 : px ≠ pz := fun h => hxz_F (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).2
  have hx3 : py ≠ pz := fun h => hyz_F (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).2
  have hsum_xyz := one_letter_three_point_lb table100 px py pz hx1 hx2 hx3 q _ hl fun a' => by
    have hqa := congrFun (hq_eq xF) a'; have hqb := congrFun (hq_eq yF) a'
    have hqc := congrFun (hq_eq zF) a'
    change (table100.c px q a' : ℝ) = _ at hqa; change (table100.c py q a' : ℝ) = _ at hqb
    change (table100.c pz q a' : ℝ) = _ at hqc
    rw [hqa, hqb, hqc]; dsimp [xF, yF, zF] at hqa hqb hqc
    exact fin3_arc100_cover ⟨a'.1, a'.2⟩ _ _ _ (arc100_range _) (arc100_range _)
      (arc100_range _) hxy hxz hyz
  have hfinset : ({xF, yF, zF} : Finset (Fin 20)) = {a, b, c} := by
    ext t; have ht : t.1 ∈ ({x, y, z} : Finset ℕ) ↔ t.1 ∈ ({a.1, b.1, c.1} : Finset ℕ) := by
      rw [hxyz]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ht ⊢; exact ht
  have hs1 : ∑ t ∈ ({xF, yF, zF} : Finset (Fin 20)), l (finProdEquiv 5 20 (i, t)) =
      l (finProdEquiv 5 20 (i, xF)) + l (finProdEquiv 5 20 (i, yF)) +
        l (finProdEquiv 5 20 (i, zF)) := by
    rw [Finset.sum_insert (by simp [hxy_F, hxz_F]), Finset.sum_insert (by simp [hyz_F]),
      Finset.sum_singleton]; ring
  have hs2 : ∑ t ∈ ({a, b, c} : Finset (Fin 20)), l (finProdEquiv 5 20 (i, t)) =
      l (finProdEquiv 5 20 (i, a)) + l (finProdEquiv 5 20 (i, b)) +
        l (finProdEquiv 5 20 (i, c)) := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]; ring
  have hset_abc : l (finProdEquiv 5 20 (i, xF)) + l (finProdEquiv 5 20 (i, yF)) +
      l (finProdEquiv 5 20 (i, zF)) =
      l (finProdEquiv 5 20 (i, a)) + l (finProdEquiv 5 20 (i, b)) +
        l (finProdEquiv 5 20 (i, c)) := by
    rw [← hs1, ← hs2, hfinset]
  dsimp [px, py, pz] at hsum_xyz; linarith
private lemma table100_edge_sep (i : Fin 5) (a : Fin 20) (b : Fin 20)
    (l : Fin 100 → ℝ) (hl : IsUpperVector table100 1 (fun w => l ⟨(w 0).1, (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 20 (i, a)) +
      l (finProdEquiv 5 20 (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, b)) := by
  let i1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
  let wa : Fin table100.X := finProdEquiv 5 20 (i, a)
  let wb : Fin table100.X := finProdEquiv 5 20 (i1, b)
  have hne_i : i ≠ i1 := fun h => by have := Fin.ext_iff.mp h; dsimp [i1] at this; omega
  have hne_w : wa ≠ wb := fun h => hne_i (Prod.ext_iff.mp
    ((finProdEquiv 5 20).injective (Fin.ext (congrArg Fin.val h)))).1
  let q : Fin table100.Q := finProdEquiv 5 6 (i, 0)
  have hlb := one_letter_two_point_lb table100 wa wb hne_w (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) q _ hl fun act => by
    have ha_c := table100_edge_charge i a i act; have hb_c := table100_edge_charge i1 b i act
    change table100.c wa q act = _ at ha_c; change table100.c wb q act = _ at hb_c
    rw [ha_c, hb_c]; have hi1_ne : i1.1 ≠ i.1 := fun h => hne_i (Fin.ext h.symm)
    have hi_ne : i.1 ≠ (i.1 + 1) % 5 := by have := i.2; omega
    simp only [show i1.1 = (i.1 + 1) % 5 from rfl, hi_ne, hi_ne.symm]; fin_cases act <;> norm_num
  dsimp [wa, wb] at hlb; linarith
private lemma V_b_ge_avg_of_upperVectors (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s)
    {m : ℕ} (hm : 0 < m) (ls : Fin m → Word T.X b.1 → ℝ) (hls : ∀ k, IsUpperVector T b (ls k))
    (c : ℝ) (hc : ∀ u : Word T.X b.1, c ≤ (∑ k : Fin m, (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ)) :
    c ≤ V_b T b s := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hne : { v : ℝ | ∃ P : Word T.X b.1 → ℝ, IsProbDist P ∧
      v = sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } }.Nonempty := by
    obtain ⟨P0, hP0⟩ := exists_optimal_prior_V_b T b hs; exact ⟨_, P0, hP0.1, rfl⟩
  unfold V_b; refine le_csInf hne ?_; rintro v ⟨P, hP, rfl⟩
  have hbdd : BddAbove { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
      w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
    refine ⟨1, ?_⟩; rintro w ⟨l, hl, rfl⟩
    calc ∑ u, P u * (2 : ℝ) ^ (-s * l u) ≤ ∑ u, P u * 1 :=
          Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u))) (hP.1 u))
      _ = 1 := by simp [hP.2]
  have havg_le : (∑ k : Fin m, ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ) ≤
      sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
        w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } := by
    rw [div_le_iff₀ hmR]
    calc ∑ k : Fin m, ∑ u, P u * (2 : ℝ) ^ (-s * ls k u)
        ≤ ∑ _k : Fin m, sSup { w : ℝ | ∃ l : Word T.X b.1 → ℝ, IsUpperVector T b l ∧
            w = ∑ u, P u * (2 : ℝ) ^ (-s * l u) } :=
          Finset.sum_le_sum (fun k _ => le_csSup hbdd ⟨ls k, hls k, rfl⟩)
      _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  refine le_trans ?_ havg_le; rw [Finset.sum_comm, umt2_sum_div]
  calc c = ∑ u : Word T.X b.1, P u * c := by rw [← Finset.sum_mul, hP.2, one_mul]
    _ ≤ ∑ u : Word T.X b.1, P u * ((∑ k : Fin m, (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ)) :=
        Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hc u) (hP.1 u))
    _ = ∑ u : Word T.X b.1, (∑ k : Fin m, P u * (2 : ℝ) ^ (-s * ls k u)) / (m : ℝ) := by
        refine Finset.sum_congr rfl (fun u _ => ?_); rw [mul_div_assoc', Finset.mul_sum]
private lemma two_rpow_mul_z (b : ℕ) (s t : ℝ) :
    ((2 : ℝ) ^ (s / 3)) ^ (b : ℝ) * (2 : ℝ) ^ (-s * t) =
      ((2 : ℝ) ^ (s / 3)) ^ ((b : ℝ) - 3 * t) := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1; ring
private lemma z_mul_neg_s_half (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s * (1 / 2 : ℝ)) = ((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)) := by
  have h := two_rpow_mul_z 1 s (1 / 2); simp only [Nat.cast_one, Real.rpow_one] at h
  rw [h, show (1 : ℝ) - 3 * (1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
private lemma z_mul_neg_s_13 (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) = 1 := by
  have h := two_rpow_mul_z 1 s (1 / 3); simp only [Nat.cast_one, Real.rpow_one] at h
  rw [h, show (1 : ℝ) - 3 * (1 / 3 : ℝ) = 0 by norm_num, Real.rpow_zero]
private lemma z_mul_neg_s_23 (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) = 1 / (2 : ℝ) ^ (s / 3) := by
  have h := two_rpow_mul_z 1 s (2 / 3); simp only [Nat.cast_one, Real.rpow_one] at h
  rw [h, show (1 : ℝ) - 3 * (2 / 3 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
private lemma z_mul_neg_s (s : ℝ) :
    (2 : ℝ) ^ (s / 3) * (2 : ℝ) ^ (-s) = 1 / ((2 : ℝ) ^ (s / 3)) ^ 2 := by
  have h := two_rpow_mul_z 1 s 1; simp only [Nat.cast_one, Real.rpow_one, mul_one] at h
  rw [h, show (1 : ℝ) - 3 = -2 by norm_num, Real.rpow_neg (by positivity), inv_eq_one_div,
    show ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) = ((2 : ℝ) ^ (s / 3)) ^ 2 by norm_cast]
private lemma z2_mul_neg_s_23 (s : ℝ) :
    ((2 : ℝ) ^ (s / 3)) ^ 2 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) = 1 := by
  have h := two_rpow_mul_z 2 s (2 / 3); simp only [Nat.cast_ofNat] at h
  rw [show ((2 : ℝ) ^ (s / 3)) ^ 2 = ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) by norm_cast, h,
    show (2 : ℝ) - 3 * (2 / 3 : ℝ) = 0 by norm_num, Real.rpow_zero]
private lemma z2_mul_neg_s_43 (s : ℝ) :
    ((2 : ℝ) ^ (s / 3)) ^ 2 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)) = 1 / ((2 : ℝ) ^ (s / 3)) ^ 2 := by
  have h := two_rpow_mul_z 2 s (4 / 3); simp only [Nat.cast_ofNat] at h
  rw [show ((2 : ℝ) ^ (s / 3)) ^ 2 = ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) by norm_cast, h,
    show (2 : ℝ) - 3 * (4 / 3 : ℝ) = -2 by norm_num, Real.rpow_neg (by positivity),
    inv_eq_one_div, show ((2 : ℝ) ^ (s / 3)) ^ (2 : ℝ) = ((2 : ℝ) ^ (s / 3)) ^ 2 by norm_cast]
private lemma fin5_gap2_filter_card (x : Fin 5) :
    (Finset.univ.filter (fun k : Fin 5 => x.1 = k.1 ∨ x.1 = (k.1 + 2) % 5)).card = 2 := by
  fin_cases x <;> decide
private lemma curveB_sq_le_Vb2 (T : LossTable) (s : ℝ) (hs : 0 ≤ s)
    (hB : curveB ((2 : ℝ) ^ (s / 3)) ≤ (2 : ℝ) ^ (s / 3) * V_b T 1 s) :
    curveB ((2 : ℝ) ^ (s / 3)) ^ 2 ≤ ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s := by
  have hsup := V_b_supermultiplicative T 2 hs
  have hsq : curveB ((2 : ℝ) ^ (s / 3)) ^ 2 ≤ ((2 : ℝ) ^ (s / 3) * V_b T 1 s) ^ 2 :=
    pow_le_pow_left₀ (by dsimp [curveB]; positivity) hB 2
  have hV2 : ((2 : ℝ) ^ (s / 3) * V_b T 1 s) ^ 2 ≤ ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s := by
    calc ((2 : ℝ) ^ (s / 3) * V_b T 1 s) ^ 2 = ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 1 s ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s :=
          mul_le_mul_of_nonneg_left (by simpa [ch05_pnat_two_val] using hsup) (by positivity)
  exact le_trans hsq hV2
private lemma two_rpow_log2 {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ log2 x = x := by
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', Real.exp_log hx]
private lemma curveB0_poly_bound {z : ℝ} (hz : 1 ≤ z) :
    (z + 19 * z ^ (-(1 / 2 : ℝ))) / 20 ≤ max 1 (curveB0 z) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; let r := z ^ (1 / 2 : ℝ)
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow hz (by norm_num)
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hr2 : r ^ 2 = z := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
  have hr_inv : z ^ (-(1 / 2 : ℝ)) = 1 / r := by
    dsimp [r]; rw [Real.rpow_neg hz_pos.le, inv_eq_one_div]
  by_cases hz9 : z ≤ 9
  · refine le_trans ?_ (le_max_left _ _)
    have hr3 : r ≤ 3 := by { nlinarith }; have hpoly : r ^ 3 - 20 * r + 19 ≤ 0 := by
      have hfac : r ^ 3 - 20 * r + 19 = (r - 1) * (r ^ 2 + r - 19) := by { ring }; rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    rw [hr_inv, ← hr2]; have hmul : (r ^ 2 + 19 * (1 / r)) * r = r ^ 3 + 19 := by field [hr_pos.ne']
    have hdiv : r ^ 2 + 19 * (1 / r) ≤ 20 := by rw [← mul_le_mul_iff_left₀ hr_pos, hmul]; linarith
    linarith
  · have hz_gt9 : 9 ≤ z := le_of_not_ge hz9
    refine le_trans ?_ (le_max_right _ _); have hr3 : 3 ≤ r := by nlinarith
    have hr3_ge27 : 27 ≤ r ^ 3 := by nlinarith
    have hr6 : r ^ 6 = z ^ 3 := by have : r ^ 6 = (r ^ 2) ^ 3 := by { ring }; rw [this, hr2]
    have hpoly : 0 ≤ r ^ 6 - 19 * r ^ 3 + 18 := by
      have hfac : r ^ 6 - 19 * r ^ 3 + 18 = (r ^ 3 - 1) * (r ^ 3 - 18) := by { ring }; rw [hfac]
      exact mul_nonneg (by linarith) (by linarith)
    rw [hr_inv]; dsimp [curveB0]; have h_eq : (z + 9 / z ^ 2) / 10 - (z + 19 * (1 / r)) / 20 =
        (r ^ 6 - 19 * r ^ 3 + 18) / (20 * r ^ 4) := by
      have h4 : r ^ 4 = z ^ 2 := by have : r ^ 4 = (r ^ 2) ^ 2 := by { ring }; rw [this, hr2]
      rw [← h4, ← hr2]; field [hr_pos.ne']
    have hnn : 0 ≤ (r ^ 6 - 19 * r ^ 3 + 18) / (20 * r ^ 4) := div_nonneg hpoly (by positivity)
    linarith
private lemma rpow_curveB0_le {z t : ℝ} (hz : 1 ≤ z) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 3) :
    (z ^ (1 - 3 * t) + 9 * z ^ (-2 + 6 * t)) / 10 ≤ (1 - 3 * t) * curveB0 z + 3 * t := by
  have hz_pos : 0 < z := by linarith
  have hc1 := rpow_affine_le_endpoints hz 1 (-3) 0 (1 / 3) t ht0 ht1 (by norm_num)
  have hc2 := rpow_affine_le_endpoints hz (-2) 6 0 (1 / 3) t ht0 ht1 (by norm_num)
  rw [show ((1 / 3 : ℝ) - t) / (1 / 3 - 0) = 1 - 3 * t by ring,
    show (t - 0) / (1 / 3 - 0) = 3 * t by ring] at hc1 hc2
  rw [show 1 + (-3 : ℝ) * 0 = 1 by norm_num, show 1 + (-3 : ℝ) * (1 / 3) = 0 by norm_num] at hc1
  rw [show (-2 : ℝ) + 6 * 0 = -2 by norm_num, show (-2 : ℝ) + 6 * (1 / 3) = 0 by norm_num] at hc2
  simp only [Real.rpow_one, Real.rpow_zero] at hc1 hc2
  have hz_inv2 : z ^ (-2 : ℝ) = 1 / z ^ 2 := by rw [Real.rpow_neg hz_pos.le, one_div]; norm_num
  rw [hz_inv2] at hc2
  have hc1' : z ^ (1 - 3 * t) ≤ (1 - 3 * t) * z + 3 * t := by
    simpa [sub_eq_add_neg, neg_mul] using hc1
  have hc2' : z ^ (-2 + 6 * t) ≤ (1 - 3 * t) * (1 / z ^ 2) + 3 * t := by
    simpa [sub_eq_add_neg, neg_mul] using hc2
  have h_eval : ((1 - 3 * t) * z + 3 * t + 9 * ((1 - 3 * t) * (1 / z ^ 2) + 3 * t)) / 10 =
      (1 - 3 * t) * curveB0 z + 3 * t := by dsimp [curveB0]; ring
  linarith
private lemma sum_rpow_two_step {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (s : ℝ) (k n : ℕ) (hP : (Finset.univ.filter P).card = k) (hn : k + n = Fintype.card α) :
    ∑ x : α, (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) =
      (k : ℝ) + (n : ℝ) * (2 : ℝ) ^ (-s) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have h1 : (Finset.univ.filter (fun x => ¬ P x)).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    rw [Finset.card_univ, hP] at this; omega
  have ha : ∑ x ∈ Finset.univ.filter P, (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) = k := by
    have hha : ∑ x ∈ Finset.univ.filter P, (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) =
        ∑ _x ∈ Finset.univ.filter P, (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hha, Finset.sum_const, hP, nsmul_eq_mul, mul_one]
  have hb : ∑ x ∈ Finset.univ.filter (fun x => ¬ P x),
      (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) = (n : ℝ) * (2 : ℝ) ^ (-s) := by
    have hhb : ∑ x ∈ Finset.univ.filter (fun x => ¬ P x),
        (2 : ℝ) ^ (-s * (if P x then (0 : ℝ) else 1)) =
        ∑ _x ∈ Finset.univ.filter (fun x => ¬ P x), (2 : ℝ) ^ (-s) :=
      Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2]
    rw [hhb, Finset.sum_const, h1, nsmul_eq_mul]
  rw [ha, hb]
private lemma five_cycle_unif_split (M : ℕ) (hM : 0 < M) {s : ℝ} (hs : 0 ≤ s)
    (l : Word (5 * M) 1 → ℝ) (hl0 : ∀ w, 0 ≤ l w) (hl1 : ∀ w, l w ≤ 1)
    (hedge : ∀ (i : Fin 5) (a b : Fin M), 1 ≤ l (fun _ => finProdEquiv 5 M (i, a)) +
        l (fun _ => finProdEquiv 5 M (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, b)))
    (hlow_grp : ∀ (i : Fin 5),
      let uMin := Finset.univ.inf' (fin_univ_nonempty hM)
        (fun u : Fin M => l (fun _ => finProdEquiv 5 M (i, u)))
      uMin ≤ 1 / 3 →
        (∑ u : Fin M, ((2 : ℝ) ^ (s / 3)) ^ (1 - 3 * l (fun _ => finProdEquiv 5 M (i, u)))) /
          (M : ℝ) ≤ (1 - 3 * uMin) * max 1 (curveB0 ((2 : ℝ) ^ (s / 3))) + 3 * uMin) :
    (2 : ℝ) ^ (s / 3) * (∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l u)) ≤
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) := by
  let z := (2 : ℝ) ^ (s / 3); have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let l0 : Fin (5 * M) → ℝ := fun x0 => l (fun _ => x0)
  have hrew : z * (∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l u)) =
      (∑ i : Fin 5, (∑ u : Fin M, z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u)))) / M) / 5 := by
    have h1 : ∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l u) =
        (1 / ((5 * M : ℕ) : ℝ)) * ∑ x0 : Fin (5 * M), (2 : ℝ) ^ (-s * l0 x0) := by
      rw [← Finset.mul_sum]; congr 1
      exact Fintype.sum_equiv (word1Equiv (5 * M)) _ (fun x0 => (2 : ℝ) ^ (-s * l0 x0))
        (fun w => by
          dsimp [l0]; exact congrArg (fun a => (2 : ℝ) ^ (-s * l a))
            (funext fun t => by rw [Fin.eq_zero t]; rfl))
    rw [h1, ← Fintype.sum_equiv (finProdEquiv 5 M) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hz_term : ∀ i u, z * (2 : ℝ) ^ (-s * l0 (finProdEquiv 5 M (i, u))) =
        z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u))) := fun i u => by
      simpa [z] using two_rpow_mul_z 1 s (l0 (finProdEquiv 5 M (i, u)))
    have hdist : z * ((1 / ((5 * M : ℕ) : ℝ)) * ∑ i : Fin 5, ∑ u : Fin M,
        (2 : ℝ) ^ (-s * l0 (finProdEquiv 5 M (i, u)))) =
        (∑ i : Fin 5, (∑ u : Fin M,
          z * (2 : ℝ) ^ (-s * l0 (finProdEquiv 5 M (i, u)))) / M) / 5 := by
      simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]; push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hdist]; exact congrArg (· / 5) (Finset.sum_congr rfl fun i _ =>
      congrArg (· / (M : ℝ)) (Finset.sum_congr rfl fun u _ => hz_term i u))
  rw [hrew]
  let uMin : Fin 5 → ℝ := fun i =>
    Finset.univ.inf' (fin_univ_nonempty hM) (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
  have hu0 : ∀ i, 0 ≤ uMin i := fun i => by
    obtain ⟨u0, _, hu0⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hM)
      (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
    dsimp [uMin]; rw [hu0]; exact hl0 _
  have hu1 : ∀ i, uMin i ≤ 1 := fun i =>
    le_trans (Finset.inf'_le (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
      (Finset.mem_univ ⟨0, hM⟩)) (hl1 _)
  have hedge' : ∀ i : Fin 5, 1 ≤ uMin i + uMin ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ :=
    fun i => by
    let i1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hM)
      (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty hM)
      (fun u : Fin M => l0 (finProdEquiv 5 M (i1, u)))
    dsimp [uMin]; rw [ha, hb]; exact hedge i a b
  refine five_cycle_piecewise_max_bound z hz uMin hu0 hu1 hedge'
    (fun i => (∑ u : Fin M, z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u)))) / M) hlow_grp ?_
  intro i _
  have hterm : ∀ u : Fin M, z ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u))) ≤ z ^ (1 - 3 * uMin i) :=
    fun u => Real.rpow_le_rpow_of_exponent_le hz (by
      have hle := Finset.inf'_le (fun u' : Fin M => l0 (finProdEquiv 5 M (i, u')))
        (Finset.mem_univ u); linarith)
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hterm u
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  exact div_le_div_of_nonneg_right hsum (by positivity) |> le_trans <|
    le_of_eq (by field_simp [hM_ne])
private lemma word_pnat1_eq0 {X : ℕ} (w : Word X (1 : ℕ+).1) (t : Fin (1 : ℕ+).1) :
    w t = w 0 := by
  have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp (show t.1 < 1 from t.2)); rw [ht]
private lemma five_cycle_unif_sum_bridge {X M : ℕ} (hX : X = 5 * M) (s : ℝ)
    (unif : Word X (1 : ℕ+).1 → ℝ) (hunif : ∀ u, unif u = 1 / (X : ℝ))
    (l : Word X (1 : ℕ+).1 → ℝ) (l0 : Fin (5 * M) → ℝ)
    (hl0 : ∀ x : Fin (5 * M), l0 x = l (fun _ => ⟨x.1, hX ▸ x.2⟩)) :
    (∑ u : Word X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u)) * (2 : ℝ) ^ (s / 3) =
      (2 : ℝ) ^ (s / 3) * ∑ u : Word (5 * M) 1,
        (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l0 (u 0)) := by
  rw [mul_comm]; congr 1
  let eW : Word X (1 : ℕ+).1 ≃ Fin (5 * M) :=
    { toFun := fun w => ⟨(w 0).1, hX ▸ (w 0).2⟩
      invFun := fun x _ => ⟨x.1, hX ▸ x.2⟩
      left_inv := fun w => funext fun t => by rw [word_pnat1_eq0 w t]
      right_inv := fun _ => Fin.ext rfl }
  have hL : ∑ u : Word X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u) =
      (1 / (X : ℝ)) * ∑ x0 : Fin (5 * M), (2 : ℝ) ^ (-s * l0 x0) := by
    simp_rw [hunif, ← Finset.mul_sum]; congr 1
    exact Fintype.sum_equiv eW _ (fun x0 => (2 : ℝ) ^ (-s * l0 x0)) fun w => by
      rw [hl0 (eW w)]; congr 3; funext t; dsimp [eW]
      exact Fin.ext (congrArg Fin.val (word_pnat1_eq0 w t))
  have hR : ∑ u : Word (5 * M) 1, (1 / ((5 * M : ℕ) : ℝ)) * (2 : ℝ) ^ (-s * l0 (u 0)) =
      (1 / (X : ℝ)) * ∑ x0 : Fin (5 * M), (2 : ℝ) ^ (-s * l0 x0) := by
    rw [show (1 / ((5 * M : ℕ) : ℝ)) = 1 / (X : ℝ) by rw [hX], ← Finset.mul_sum]; congr 1
    exact Fintype.sum_equiv (word1Equiv (5 * M)) _ (fun x0 => (2 : ℝ) ^ (-s * l0 x0)) fun _ => rfl
  exact hL.trans hR.symm
private lemma five_cycle_Vb1_le_of_group (T : LossTable) (M : ℕ) (hM : 0 < M) (hX : T.X = 5 * M)
    {s : ℝ} (hs : 0 ≤ s)
    (hsep : ∀ (i : Fin 5) (a b : Fin M) (l0 : Fin (5 * M) → ℝ),
      IsUpperVector T 1 (fun w => l0 ⟨(w 0).1, hX ▸ (w 0).2⟩) →
      1 ≤ l0 (finProdEquiv 5 M (i, a)) +
        l0 (finProdEquiv 5 M (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, b)))
    (hgrp : ∀ (l0 : Fin (5 * M) → ℝ), (∀ x0, 0 ≤ l0 x0) →
      IsUpperVector T 1 (fun w => l0 ⟨(w 0).1, hX ▸ (w 0).2⟩) →
      ∀ (i : Fin 5),
        let uMin := Finset.univ.inf' (fin_univ_nonempty hM)
          (fun u : Fin M => l0 (finProdEquiv 5 M (i, u)))
        uMin ≤ 1 / 3 →
          (∑ u : Fin M, ((2 : ℝ) ^ (s / 3)) ^ (1 - 3 * l0 (finProdEquiv 5 M (i, u)))) /
            (M : ℝ) ≤ (1 - 3 * uMin) * max 1 (curveB0 ((2 : ℝ) ^ (s / 3))) + 3 * uMin) :
    let z := (2 : ℝ) ^ (s / 3)
    z * V_b T 1 s ≤ max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  have hz_pos : 0 < (2 : ℝ) ^ (s / 3) := by positivity
  let unif : Word T.X (1 : ℕ+).1 → ℝ := fun _ => 1 / (T.X : ℝ)
  have hunif : IsProbDist unif := by
    refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩
    have hXpos : (0 : ℝ) < T.X := by exact_mod_cast (show 0 < T.X by rw [hX]; positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ch05_pnat_one_val, pow_one, nsmul_eq_mul, mul_one_div_cancel hXpos.ne']
  have hV_le : V_b T 1 s ≤ sSup { w : ℝ | ∃ l : Word T.X (1 : ℕ+).1 → ℝ,
      IsUpperVector T 1 l ∧ w = ∑ u : Word T.X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u) } :=
    csInf_le (outer_Vb_bddBelow' T 1 hs) ⟨unif, hunif, rfl⟩
  have hsup_le : sSup { w : ℝ | ∃ l : Word T.X (1 : ℕ+).1 → ℝ,
      IsUpperVector T 1 l ∧ w = ∑ u : Word T.X (1 : ℕ+).1, unif u * (2 : ℝ) ^ (-s * l u) } ≤
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) / (2 : ℝ) ^ (s / 3) := by
    refine csSup_le ⟨_, fun _ => (1 : ℝ), by
      rw [show (1 : ℝ) = ((1 : ℕ+).1 : ℝ) by simp [ch05_pnat_one_val]]
      exact const_upperVector _ 1, rfl⟩ ?_
    rintro w ⟨l, hl, rfl⟩; rw [le_div_iff₀ hz_pos, mul_comm]
    let l0 : Fin (5 * M) → ℝ := fun x0 => l (fun _ => Fin.cast hX.symm x0)
    let lW : Word (5 * M) 1 → ℝ := fun w => l0 (w 0)
    have hlW0 : ∀ w, 0 ≤ lW w := fun w => hl.1 _; have hlW1 : ∀ w, lW w ≤ 1 := fun w =>
      le_trans (hl.2.1 (fun _ => Fin.cast hX.symm (w 0))) (by rw [ch05_pnat_one_coe])
    have hl0 : IsUpperVector T 1 (fun w => l0 ⟨(w 0).1, hX ▸ (w 0).2⟩) := by
      have heq : ∀ w : Word T.X (1 : ℕ+).1, l0 ⟨(w 0).1, hX ▸ (w 0).2⟩ = l w := fun w => by
        dsimp [l0]; congr 1; funext t; exact Fin.ext (congrArg Fin.val (word_pnat1_eq0 w t).symm)
      exact ⟨fun w => by dsimp only; rw [heq w]; exact hl.1 w,
        fun w => by dsimp only; rw [heq w]; exact hl.2.1 w,
        fun μ hμ => by dsimp only; simp_rw [heq]; exact hl.2.2 μ hμ⟩
    have hsum_eq := five_cycle_unif_sum_bridge hX s unif (fun _ => rfl) l l0 (fun _ => rfl)
    refine le_trans (le_of_eq ((mul_comm _ _).trans hsum_eq))
      (five_cycle_unif_split M hM hs lW hlW0 hlW1 (fun i a b => hsep i a b l0 hl0) ?_)
    intro i hi; exact hgrp l0 (fun _ => hl.1 _) hl0 i hi
  exact (le_div_iff₀ hz_pos).mp (le_trans hV_le hsup_le) |> le_trans (le_of_eq (mul_comm _ _))
private lemma five_cycle_edge_simplex_le (u j : Fin 5) (c : Bool) :
    (if c then (2 / 3 : ℝ) else 1 / 3) * (if u.1 = j.1 then 1 else 0) +
    (if c then (1 / 3 : ℝ) else 2 / 3) * (if u.1 = (j.1 + 1) % 5 then 1 else 0) ≤
      if u.1 = j.1 ∨ u.1 = (j.1 + 1) % 5 then
        if (u.1 = (j.1 + 1) % 5) ↔ c = true then (1 / 3 : ℝ) else 2 / 3 else 0 := by
  have hne : j.1 ≠ (j.1 + 1) % 5 := by have := j.2; omega
  by_cases h0 : u.1 = j.1
  · have h1 : u.1 ≠ (j.1 + 1) % 5 := h0.symm ▸ hne
    cases c <;> simp [h0, h1]
  · by_cases h1 : u.1 = (j.1 + 1) % 5 <;> cases c <;> simp [h0, h1]
private lemma sum_t100_A (f : Fin table100.A → ℝ) : (∑ a : Fin table100.A, f a) =
    f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  sum_fin_eq_three (rfl : table100.A = 3) f
private lemma table100_nonedge_third (w0 : Fin table100.X) (q0 : Fin table100.Q)
    (hr : ¬ ((finProdEquiv 5 6).symm q0).2.1 = 0) :
    ∑ a : Fin table100.A, (1 / 3 : ℝ) * (table100.c w0 q0 a : ℝ) =
      if ((finProdEquiv 5 20).symm w0).1.1 = ((finProdEquiv 5 6).symm q0).1.1 ∨
         ((finProdEquiv 5 20).symm w0).1.1 =
           (((finProdEquiv 5 6).symm q0).1.1 + 1) % 5 then 1 / 3 else 0 := by
  let jr := (finProdEquiv 5 6).symm q0; let iu := (finProdEquiv 5 20).symm w0
  rw [sum_t100_A]; have h0 : (⟨0, by decide⟩ : Fin table100.A).1 = 0 := rfl
  have h1v : (⟨1, by decide⟩ : Fin table100.A).1 = 1 := rfl
  have h2v : (⟨2, by decide⟩ : Fin table100.A).1 = 2 := rfl
  dsimp [table100]; simp only [jr, iu, hr, ↓reduceIte]
  by_cases hij : iu.1.1 = jr.1.1
  · simp only [iu, jr, hij, true_or, ↓reduceIte]
    have hv := sum_fin3_arc_third (arc100 ((iu.2.1 + 20 - 2 * (jr.2.1 - 1)) % 20))
      (arc100_range _)
    rw [h0, h1v, h2v]; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; exact hv
  · by_cases hij1 : iu.1.1 = (jr.1.1 + 1) % 5
    · simp only [iu, jr, hij, hij1, or_true, ↓reduceIte]
      have hv := sum_fin3_arc_third
        (arc100 ((iu.2.1 + 20 - (2 * (jr.2.1 - 1) + 1)) % 20)) (arc100_range _)
      rw [h0, h1v, h2v]; simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; exact hv
    · simp [iu, jr, hij, hij1]
lemma table100_S1_eq (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    z * V_b table100 1 s = max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; apply le_antisymm
  · refine five_cycle_Vb1_le_of_group table100 20 (by decide) rfl hs
      (fun i a b l0 hl0 => table100_edge_sep i a b l0 hl0) ?_
    intro l0 hl0_nn hl0 i hi; dsimp only
    let uMin := Finset.univ.inf' (fin_univ_nonempty (by decide : 0 < 20))
      (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u)))
    obtain ⟨u0, _, hu0_eq⟩ := Finset.exists_mem_eq_inf'
      (fin_univ_nonempty (by decide : 0 < 20)) (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u)))
    have hu0_m : l0 (finProdEquiv 5 20 (i, u0)) = uMin := hu0_eq.symm
    have hu0_nn : 0 ≤ uMin := by rw [← hu0_m]; exact hl0_nn _
    let S_er := (Finset.univ : Finset (Fin 20)).erase u0; have hS_ne : S_er.Nonempty := by
      let u1 : Fin 20 := if u0 = 0 then 1 else 0
      refine ⟨u1, Finset.mem_erase.mpr ⟨by
        dsimp [u1]; split_ifs with h0
        · subst h0; decide
        · exact Ne.symm h0, Finset.mem_univ _⟩⟩
    obtain ⟨u1, hu1_m, hu1_eq⟩ := Finset.exists_mem_eq_inf' hS_ne
      (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u)))
    have hu1_ne : u1 ≠ u0 := (Finset.mem_erase.mp hu1_m).1
    let w := l0 (finProdEquiv 5 20 (i, u1)); have hm_le_w : uMin ≤ w := by
      rw [← hu0_m]; exact Finset.inf'_le (fun u : Fin 20 => l0 (finProdEquiv 5 20 (i, u)))
        (Finset.mem_univ u1) |> le_of_eq_of_le (hu0_m.trans hu0_eq)
    have hgroup_le : (∑ u : Fin 20, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u)))) / 20 ≤
        max ((2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20)
            ((z ^ (1 - 3 * uMin) + 19 * z ^ ((-1 + 3 * uMin) / 2)) / 20) := by
      by_cases hw : (1 - uMin) / 2 ≤ w
      · refine le_trans ?_ (le_max_right _ _)
        have hsum_er : ∑ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
            19 * z ^ ((-1 + 3 * uMin) / 2) := by
          have hterm : ∀ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
              z ^ ((-1 + 3 * uMin) / 2) := fun u hu => by
            have hw_le : w ≤ l0 (finProdEquiv 5 20 (i, u)) := by
              rw [hu1_eq]; exact Finset.inf'_le _ hu
            exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
          have hcard_er : S_er.card = 19 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_fin]
          simpa [Finset.sum_const, hcard_er, nsmul_eq_mul] using Finset.sum_le_sum hterm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0), hu0_m]
        exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      · have hw_lt : w < (1 - uMin) / 2 := lt_of_not_ge hw
        let S_er2 := S_er.erase u1; have hcard_er2 : S_er2.card = 18 := by
          rw [Finset.card_erase_of_mem hu1_m, Finset.card_erase_of_mem (Finset.mem_univ u0),
            Finset.card_fin]
        have hsum_er2 : ∑ u ∈ S_er2, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
            18 * z ^ (-2 + 3 * uMin + 3 * w) := by
          have hterm : ∀ u ∈ S_er2, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
              z ^ (-2 + 3 * uMin + 3 * w) := fun u hu => by
            have hu_ne1 : u ≠ u1 := (Finset.mem_erase.mp hu).1
            have hu_ne0 : u ≠ u0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            have hsep := table100_three_mark_sep i u0 u1 u hu1_ne.symm hu_ne1.symm hu_ne0.symm
              l0 hl0
            rw [hu0_m] at hsep; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
          simpa [Finset.sum_const, hcard_er2, nsmul_eq_mul] using Finset.sum_le_sum hterm
        have hconv_w : z ^ (1 - 3 * w) + 18 * z ^ (-2 + 3 * uMin + 3 * w) ≤
            max (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
                (19 * z ^ ((-1 + 3 * uMin) / 2)) := by
          have hc1 := rpow_affine_le_endpoints hz 1 (-3) uMin ((1 - uMin) / 2) w
            hm_le_w hw_lt.le (by linarith)
          have hc2 := rpow_affine_le_endpoints hz (-2 + 3 * uMin) 3 uMin
            ((1 - uMin) / 2) w hm_le_w hw_lt.le (by linarith)
          rw [show 1 + (-3 : ℝ) * w = 1 - 3 * w by ring,
            show 1 + (-3 : ℝ) * uMin = 1 - 3 * uMin by ring,
            show 1 + (-3 : ℝ) * ((1 - uMin) / 2) = (-1 + 3 * uMin) / 2 by ring] at hc1
          rw [show (-2 + 3 * uMin) + (3 : ℝ) * w = -2 + 3 * uMin + 3 * w by ring,
            show (-2 + 3 * uMin) + (3 : ℝ) * uMin = -2 + 6 * uMin by ring,
            show (-2 + 3 * uMin) + (3 : ℝ) * ((1 - uMin) / 2) =
              (-1 + 3 * uMin) / 2 by ring] at hc2
          let l0w := ((1 - uMin) / 2 - w) / ((1 - uMin) / 2 - uMin)
          let l1w := (w - uMin) / ((1 - uMin) / 2 - uMin)
          have hl0w : 0 ≤ l0w := div_nonneg (by linarith) (by linarith)
          have hl1w : 0 ≤ l1w := div_nonneg (by linarith) (by linarith)
          have hls : l0w + l1w = 1 := by
            dsimp [l0w, l1w]; rw [← add_div, sub_add_sub_cancel, div_self (by linarith)]
          have hm1 := le_max_left (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
            (19 * z ^ ((-1 + 3 * uMin) / 2))
          have hm2 := le_max_right (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
            (19 * z ^ ((-1 + 3 * uMin) / 2))
          have hcomb : z ^ (1 - 3 * w) + 18 * z ^ (-2 + 3 * uMin + 3 * w) ≤
              l0w * (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) +
                l1w * (19 * z ^ ((-1 + 3 * uMin) / 2)) := by
            have h1' := mul_le_mul_of_nonneg_left hc1 hl0w
            have h2' := mul_le_mul_of_nonneg_left hc2 hl1w
            have h18' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc2 hl0w)
              (by norm_num : (0 : ℝ) ≤ 18)
            linarith [hls, hc1, hc2, h1', h2', h18']
          have hfin_m : l0w * (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) +
              l1w * (19 * z ^ ((-1 + 3 * uMin) / 2)) ≤
              max (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
                (19 * z ^ ((-1 + 3 * uMin) / 2)) := by
            calc l0w * _ + l1w * _
                ≤ l0w * max _ _ + l1w * max _ _ :=
                  add_le_add (mul_le_mul_of_nonneg_left hm1 hl0w)
                    (mul_le_mul_of_nonneg_left hm2 hl1w)
              _ = max _ _ := by rw [← add_mul, hls, one_mul]
          exact le_trans hcomb hfin_m
        have htot : ∑ u : Fin 20, z ^ (1 - 3 * l0 (finProdEquiv 5 20 (i, u))) ≤
            z ^ (1 - 3 * uMin) + (z ^ (1 - 3 * w) + 18 * z ^ (-2 + 3 * uMin + 3 * w)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0),
            ← Finset.add_sum_erase S_er _ hu1_m, hu0_m]
          linarith
        have hmax_split : (z ^ (1 - 3 * uMin) +
            max (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
                (19 * z ^ ((-1 + 3 * uMin) / 2))) / 20 ≤
            max ((2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20)
                ((z ^ (1 - 3 * uMin) + 19 * z ^ ((-1 + 3 * uMin) / 2)) / 20) := by
          rcases max_choice (z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin))
              (19 * z ^ ((-1 + 3 * uMin) / 2)) with h | h <;> rw [h]
          · exact le_trans (le_of_eq (by ring)) (le_max_left _ _)
          · exact le_max_right _ _
        exact le_trans (div_le_div_of_nonneg_right (by linarith) (by norm_num)) hmax_split
    have hlin_b1 : (2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20 ≤
        (1 - 3 * uMin) * max 1 (curveB0 z) + 3 * uMin := by
      have hb0 := rpow_curveB0_le hz hu0_nn hi
      have hB0_le : curveB0 z ≤ max 1 (curveB0 z) := le_max_right _ _
      have h1m : 0 ≤ 1 - 3 * uMin := by linarith
      nlinarith [show (2 * z ^ (1 - 3 * uMin) + 18 * z ^ (-2 + 6 * uMin)) / 20 =
        (z ^ (1 - 3 * uMin) + 9 * z ^ (-2 + 6 * uMin)) / 10 by ring]
    have hlin_b2 : (z ^ (1 - 3 * uMin) + 19 * z ^ ((-1 + 3 * uMin) / 2)) / 20 ≤
        (1 - 3 * uMin) * max 1 (curveB0 z) + 3 * uMin := by
      have hc1 := rpow_affine_le_endpoints hz 1 (-3) 0 (1 / 3) uMin hu0_nn hi (by norm_num)
      have hc2 := rpow_affine_le_endpoints hz (-1 / 2) (3 / 2) 0 (1 / 3) uMin
        hu0_nn hi (by norm_num)
      rw [show ((1 / 3 : ℝ) - uMin) / (1 / 3 - 0) = 1 - 3 * uMin by ring,
        show (uMin - 0) / (1 / 3 - 0) = 3 * uMin by ring,
        show 1 + (-3 : ℝ) * 0 = 1 by norm_num, show 1 + (-3 : ℝ) * (1 / 3) = 0 by norm_num,
        show (-1 / 2 : ℝ) + 3 / 2 * 0 = -(1 / 2 : ℝ) by ring,
        show (-1 / 2 : ℝ) + 3 / 2 * (1 / 3) = 0 by norm_num] at hc1 hc2
      simp only [Real.rpow_one, Real.rpow_zero] at hc1 hc2
      have hc2' : z ^ ((-1 + 3 * uMin) / 2) ≤
          (1 - 3 * uMin) * z ^ (-(1 / 2 : ℝ)) + 3 * uMin := by
        rwa [show (-1 + 3 * uMin) / 2 = -1 / 2 + 3 / 2 * uMin by ring]
      have h0_bd := curveB0_poly_bound hz; have h1m : 0 ≤ 1 - 3 * uMin := by linarith
      nlinarith [show z ^ (1 - 3 * uMin) ≤ (1 - 3 * uMin) * z + 3 * uMin by
        simpa [sub_eq_add_neg, neg_mul] using hc1]
    exact le_trans hgroup_le (max_le hlin_b1 hlin_b2)
  · -- Lower bounds via explicit 1-letter upper vector families
    have hV_half : z ^ (-(1 / 2 : ℝ)) ≤ z * V_b table100 1 s := by
      let lHalf : Fin 1 → Word table100.X (1 : ℕ+).1 → ℝ := fun _ _ => 1 / 2
      have hlHalf : IsUpperVector table100 1 (lHalf 0) := by
        refine (upperVector_duality table100 1 (lHalf 0)).mpr
          ⟨fun _ => by norm_num, fun _ => by norm_num [ch05_pnat_one_val], ?_⟩
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · by_cases hr : ((finProdEquiv 5 6).symm (q 0)).2.1 = 0
          · exact ⟨fun a => if a.1 = 0 ∨ a.1 = 1 then 1 / 2 else 0,
              fun a => by split_ifs <;> norm_num, by rw [sum_t100_A]; norm_num⟩
          · exact ⟨fun _ => 1 / 3, fun _ => by norm_num, by rw [sum_t100_A]; norm_num⟩
        · rw [ch05_fin_sum_pnat_one]
          let jr := (finProdEquiv 5 6).symm (q 0); let iu := (finProdEquiv 5 20).symm (w 0)
          dsimp [lHalf]; by_cases hr : jr.2.1 = 0
          · rw [sum_t100_A]
            have h0 : (⟨0, by decide⟩ : Fin table100.A).1 = 0 := rfl
            have h1v : (⟨1, by decide⟩ : Fin table100.A).1 = 1 := rfl
            have h2v : (⟨2, by decide⟩ : Fin table100.A).1 = 2 := rfl
            simp only [hr, ↓reduceIte]; dsimp [table100]
            simp only [jr, iu, hr, ↓reduceIte, h0, h1v, h2v]
            have hne : jr.1.1 ≠ (jr.1.1 + 1) % 5 := by have := jr.1.2; omega
            by_cases h1 : iu.1.1 = jr.1.1
            · have h2 : iu.1.1 ≠ (jr.1.1 + 1) % 5 := h1.symm ▸ hne
              simp [iu, jr, h1, h2]; norm_num
            · by_cases h2 : iu.1.1 = (jr.1.1 + 1) % 5
              · simp [iu, jr, h1, h2]; norm_num
              · simp [iu, jr, h1, h2]; norm_num
          · simp only [hr, ↓reduceIte]; rw [table100_nonedge_third (w 0) (q 0) hr]
            split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table100 1 hs Nat.one_pos lHalf
        (fun _ => hlHalf) ((2 : ℝ) ^ (-s * (1 / 2 : ℝ))) (fun _ => by simp [lHalf])
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      exact le_trans (le_of_eq (z_mul_neg_s_half s).symm) hmul
    have hV_A : curveA z ≤ z * V_b table100 1 s := by
      let lA : Fin 5 → Word table100.X (1 : ℕ+).1 → ℝ := fun k w =>
        let i := ((finProdEquiv 5 20).symm (w 0)).1.1
        if i = k.1 ∨ i = (k.1 + 2) % 5 then 1 / 3 else 2 / 3
      have hlA : ∀ k, IsUpperVector table100 1 (lA k) := by
        intro k; refine (upperVector_duality table100 1 (lA k)).mpr
          ⟨fun _ => by dsimp [lA]; split_ifs <;> norm_num,
           fun _ => by dsimp [lA]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · let jr := (finProdEquiv 5 6).symm (q 0)
          by_cases hr : jr.2.1 = 0
          · by_cases h1 : (jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5
            · exact ⟨fun a => if a.1 = 0 then 2 / 3 else if a.1 = 1 then 1 / 3 else 0,
                fun a => by fin_cases a <;> norm_num, by rw [sum_t100_A]; norm_num⟩
            · exact ⟨fun a => if a.1 = 0 then 1 / 3 else if a.1 = 1 then 2 / 3 else 0,
                fun a => by fin_cases a <;> norm_num, by rw [sum_t100_A]; norm_num⟩
          · exact ⟨fun _ => 1 / 3, fun _ => by norm_num, by rw [sum_t100_A]; norm_num⟩
        · rw [ch05_fin_sum_pnat_one]
          let jr := (finProdEquiv 5 6).symm (q 0); let iu := (finProdEquiv 5 20).symm (w 0)
          dsimp [lA]; by_cases hr : jr.2.1 = 0
          · rw [sum_t100_A]
            have h0 : (⟨0, by decide⟩ : Fin table100.A).1 = 0 := rfl
            have h1v : (⟨1, by decide⟩ : Fin table100.A).1 = 1 := rfl
            have h2v : (⟨2, by decide⟩ : Fin table100.A).1 = 2 := rfl
            simp only [hr, ↓reduceIte]; dsimp [table100]
            simp only [jr, iu, hr, ↓reduceIte, h0, h1v, h2v]
            have hne_pair : ¬ (jr.1.1 = k.1 ∨ jr.1.1 = (k.1 + 2) % 5) ∨
                ¬ ((jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5) := by
              have hk5 := k.2; have hj5 := jr.1.2; omega
            have hne_j : jr.1.1 ≠ (jr.1.1 + 1) % 5 := by have := jr.1.2; omega
            by_cases hj0 : iu.1.1 = jr.1.1
            · have hj1 : iu.1.1 ≠ (jr.1.1 + 1) % 5 := hj0.symm ▸ hne_j
              by_cases hc : (jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5
              · simp [iu, jr, hj0, hj1, hc]; norm_num
              · simp [iu, jr, hj0, hj1, hc]; norm_num
            · by_cases hj1 : iu.1.1 = (jr.1.1 + 1) % 5
              · by_cases hc : (jr.1.1 + 1) % 5 = k.1 ∨ (jr.1.1 + 1) % 5 = (k.1 + 2) % 5
                · simp [iu, jr, hj0, hj1, hc]; norm_num
                · simp [iu, jr, hj0, hj1, hc]; norm_num
              · simp [iu, jr, hj0, hj1]; split_ifs <;> norm_num
          · simp only [hr, ↓reduceIte]; rw [table100_nonedge_third (w 0) (q 0) hr]
            split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table100 1 hs (by decide) lA hlA
        ((2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ))) / 5) (fun w => by
          obtain ⟨i, hi⟩ : ∃ i : Fin 5, ((finProdEquiv 5 20).symm (w 0)).1 = i := ⟨_, rfl⟩
          have hfin : ∑ k : Fin 5, (2 : ℝ) ^ (-s * lA k w) =
              2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) := by
            dsimp [lA]; rw [hi]; fin_cases i <;> simp [Fin.sum_univ_five] <;> ring
          rw [hfin]; norm_num)
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      rw [show z * ((2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ))) / 5) =
        (2 * (z * (2 : ℝ) ^ (-s * (1 / 3 : ℝ))) +
          3 * (z * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)))) / 5 by ring,
        z_mul_neg_s_13 s, z_mul_neg_s_23 s] at hmul
      refine le_trans (le_of_eq ?_) hmul; dsimp [curveA]; ring
    have hV_B : curveB z ≤ z * V_b table100 1 s := by
      let lB : Fin 100 → Word table100.X (1 : ℕ+).1 → ℝ := fun ku w =>
        let pku := (finProdEquiv 5 20).symm ku; let k := pku.1.1
        let u0 := pku.2.1; let iu := (finProdEquiv 5 20).symm (w 0)
        if (iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧
           (iu.2.1 = u0 ∨ iu.2.1 = (u0 + 1) % 20) then 0 else 1
      have hlB : ∀ ku, IsUpperVector table100 1 (lB ku) := by
        intro ku; refine (upperVector_duality table100 1 (lB ku)).mpr
          ⟨fun _ => by dsimp [lB]; split_ifs <;> norm_num,
           fun _ => by dsimp [lB]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        let pku := (finProdEquiv 5 20).symm ku; let k := pku.1.1; let u0 := pku.2.1
        have havoid2 : ∀ (v1 v2 : Fin 3), ∃ a : Fin 3, a ≠ v1 ∧ a ≠ v2 := fun v1 v2 => by
          fin_cases v1 <;> fin_cases v2 <;>
            first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
              exact ⟨2, by decide, by decide⟩
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · let jr := (finProdEquiv 5 6).symm (q 0)
          by_cases hr : jr.2.1 = 0
          · by_cases h1 : (jr.1.1 + 1) % 5 = k ∨ (jr.1.1 + 1) % 5 = (k + 2) % 5
            · exact diracSimplex table100.hA ⟨0, by decide⟩
            · exact diracSimplex table100.hA ⟨1, by decide⟩
          · let r := 2 * (jr.2.1 - 1)
            let sh : ℕ := if jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5 then r else r + 1
            let m1 : ℤ := arc100 ((u0 + 20 - sh) % 20)
            let m2 : ℤ := arc100 (((u0 + 1) % 20 + 20 - sh) % 20)
            let f3 : ℤ → Fin 3 := fun m => if m = 0 then 0 else if m = 1 then 1 else 2
            let a0 := Classical.choose (havoid2 (f3 m1) (f3 m2)); exact diracSimplex table100.hA a0
        · rw [ch05_fin_sum_pnat_one]
          let jr := (finProdEquiv 5 6).symm (q 0); let iu := (finProdEquiv 5 20).symm (w 0)
          dsimp [lB]
          by_cases hprot : (iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧
              (iu.2.1 = u0 ∨ iu.2.1 = (u0 + 1) % 20)
          · have hprot' := hprot; dsimp [iu] at hprot'; simp only [hprot', ↓reduceIte]
            by_cases hr : jr.2.1 = 0
            · simp only [hr, ↓reduceDIte]
              dsimp [table100]; have hne_pair : ¬ (jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5) ∨
                  ¬ ((jr.1.1 + 1) % 5 = k ∨ (jr.1.1 + 1) % 5 = (k + 2) % 5) := by
                have hk5 := pku.1.2; have hj5 := jr.1.2; omega
              by_cases h1 : (jr.1.1 + 1) % 5 = k ∨ (jr.1.1 + 1) % 5 = (k + 2) % 5
              · simp only [h1, ↓reduceDIte, diracSimplex]
                have hne_j : jr.1.1 ≠ iu.1.1 := fun h => by
                  rcases hne_pair with hn | hn
                  · exact hn (h ▸ hprot.1)
                  · exact hn h1
                have hne_j1 : (jr.1.1 + 1) % 5 = iu.1.1 ∨ (jr.1.1 + 1) % 5 ≠ iu.1.1 := eq_or_ne _ _
                simp [hr, hne_j.symm]
              · simp only [h1, ↓reduceDIte, diracSimplex]
                have hne_j1 : iu.1.1 ≠ (jr.1.1 + 1) % 5 := fun h => h1 (h ▸ hprot.1)
                simp [hr, hne_j1]
            · simp only [hr, ↓reduceDIte]
              let r := 2 * (jr.2.1 - 1)
              let sh : ℕ := if jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5 then r else r + 1
              let m1 : ℤ := arc100 ((u0 + 20 - sh) % 20)
              let m2 : ℤ := arc100 (((u0 + 1) % 20 + 20 - sh) % 20)
              let f3 : ℤ → Fin 3 := fun m => if m = 0 then 0 else if m = 1 then 1 else 2
              have ha0 := havoid2 (f3 m1) (f3 m2); let a0 := Classical.choose ha0
              have ha0_spec := Classical.choose_spec ha0
              have hmod_ne : ∀ (m : ℤ) (a : Fin 3), (m = 0 ∨ m = 1 ∨ m = -1) → a ≠ f3 m →
                  ((a.1 : ℤ) - m) % 3 ≠ 0 := by
                intro m a hm hne
                fin_cases a <;> rcases hm with rfl | rfl | rfl <;> simp [f3] at hne ⊢ <;> omega
              simp only [diracSimplex]; have hsum_dir : ∀ g : Fin 3 → ℝ,
                  (∑ a : Fin 3, (if a = a0 then (1 : ℝ) else 0) * g a) = g a0 := by
                intro g; simp
              rw [hsum_dir]; dsimp [table100]
              simp only [hr, ↓reduceIte]; by_cases hij : iu.1.1 = jr.1.1
              · have hsh : sh = r := by
                  dsimp [sh]; simp [hij ▸ hprot.1]
                have hne_mod : ((a0.1 : ℤ) - arc100 ((iu.2.1 + 20 - r) % 20)) % 3 ≠ 0 := by
                  rcases hprot.2 with hu | hu
                  · rw [hu, ← hsh]; exact hmod_ne m1 a0 (arc100_range _) ha0_spec.1
                  · rw [hu, ← hsh]; exact hmod_ne m2 a0 (arc100_range _) ha0_spec.2
                simp [hij, hne_mod]
              · by_cases hij1 : iu.1.1 = (jr.1.1 + 1) % 5
                · have hne_j : ¬ (jr.1.1 = k ∨ jr.1.1 = (k + 2) % 5) := by
                    have hk5 := pku.1.2; have hj5 := jr.1.2; have hi5 := iu.1.2
                    have := hprot.1; omega
                  have hsh : sh = r + 1 := by dsimp [sh]; simp [hne_j]
                  have hne_mod : ((a0.1 : ℤ) - arc100 ((iu.2.1 + 20 - (r + 1)) % 20)) % 3 ≠ 0 := by
                    rcases hprot.2 with hu | hu
                    · rw [hu, ← hsh]; exact hmod_ne m1 a0 (arc100_range _) ha0_spec.1
                    · rw [hu, ← hsh]; exact hmod_ne m2 a0 (arc100_range _) ha0_spec.2
                  simp [hij, hij1, hne_mod]
                · simp [hij, hij1]
          · have hprot' := hprot; dsimp [iu] at hprot'; simp only [hprot', ↓reduceIte]
            calc ∑ a : Fin 3, _ ≤ ∑ a : Fin 3, _ * (1 : ℝ) :=
                  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (table100.h_bounds _ _ a).2) (by split_ifs <;> norm_num))
              _ = 1 := by simp [diracSimplex]
      have hVb := V_b_ge_avg_of_upperVectors table100 1 hs (by decide : 0 < 100) lB hlB
        ((4 * (1 : ℝ) + 96 * (2 : ℝ) ^ (-s)) / 100) (fun w => by
          let iu := (finProdEquiv 5 20).symm (w 0)
          have hcard_prot : (Finset.univ.filter (fun ku : Fin 100 =>
              let pku := (finProdEquiv 5 20).symm ku
              (iu.1.1 = pku.1.1 ∨ iu.1.1 = (pku.1.1 + 2) % 5) ∧
              (iu.2.1 = pku.2.1 ∨ iu.2.1 = (pku.2.1 + 1) % 20))).card = 4 := by
            let eP : Fin 100 ≃ Fin 5 × Fin 20 := (finProdEquiv 5 20).symm
            have hbi : (Finset.univ.filter (fun ku : Fin 100 =>
                (iu.1.1 = (eP ku).1.1 ∨ iu.1.1 = ((eP ku).1.1 + 2) % 5) ∧
                (iu.2.1 = (eP ku).2.1 ∨ iu.2.1 = ((eP ku).2.1 + 1) % 20))).card =
                (Finset.univ.filter (fun k : Fin 5 => iu.1.1 = k.1 ∨ iu.1.1 = (k.1 + 2) % 5)).card *
                (Finset.univ.filter (fun u0 : Fin 20 =>
                  iu.2.1 = u0.1 ∨ iu.2.1 = (u0.1 + 1) % 20)).card := by
              rw [← Finset.card_product]
              refine Finset.card_bij (fun ku _ => ((eP ku).1, (eP ku).2))
                (fun ku hku => ?_) (fun a b _ _ hab => ?_) (fun p hp => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_product] at hku ⊢; exact hku
              · exact eP.injective (Prod.ext (Prod.ext_iff.mp hab).1 (Prod.ext_iff.mp hab).2)
              · refine ⟨eP.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  simpa [eP] using hp
                · ext <;> simp [eP]
            have hc20 : (Finset.univ.filter (fun u0 : Fin 20 =>
                iu.2.1 = u0.1 ∨ iu.2.1 = (u0.1 + 1) % 20)).card = 2 := by
              have hpair : Finset.univ.filter (fun u0 : Fin 20 =>
                  iu.2.1 = u0.1 ∨ iu.2.1 = (u0.1 + 1) % 20) =
                  {iu.2, ⟨(iu.2.1 + 19) % 20, Nat.mod_lt _ (by decide)⟩} := by
                ext u0; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]; have := iu.2.2; have := u0.2; omega
              rw [hpair, Finset.card_pair (by
                intro h; have h' := congrArg Fin.val h; dsimp at h'; have := iu.2.2; omega)]
            rw [hbi, fin5_gap2_filter_card iu.1, hc20]
          have hsum_eq : ∑ ku : Fin 100, (2 : ℝ) ^ (-s * lB ku w) =
              4 * (1 : ℝ) + 96 * (2 : ℝ) ^ (-s) := by
            let P_f : Fin 100 → Prop := fun ku => (iu.1.1 = ((finProdEquiv 5 20).symm ku).1.1 ∨
                iu.1.1 = (((finProdEquiv 5 20).symm ku).1.1 + 2) % 5) ∧
              (iu.2.1 = ((finProdEquiv 5 20).symm ku).2.1 ∨
                iu.2.1 = (((finProdEquiv 5 20).symm ku).2.1 + 1) % 20)
            simpa [lB, P_f] using sum_rpow_two_step P_f s 4 96 hcard_prot (by decide)
          rw [hsum_eq]; norm_num)
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      rw [show z * ((4 * (1 : ℝ) + 96 * (2 : ℝ) ^ (-s)) / 100) =
        (4 * z + 96 * (z * (2 : ℝ) ^ (-s))) / 100 by ring, z_mul_neg_s s] at hmul
      refine le_trans (le_of_eq ?_) hmul; dsimp [curveB]; ring
    exact max_le hV_half (max_le hV_A hV_B)
private def lFStep0Num (k j0 j1 u0 : Fin 5) (r0 : Bool) : ℕ :=
  if u0.1 = j0.1 ∨ u0.1 = (j0.1 + 1) % 5 then
    if r0 then
      if (u0.1 = (j0.1 + 1) % 5) ↔
         ((2 * ((j0.1 + 1) % 5) + k.1) % 5 = j1.1 ∨
          (2 * ((j0.1 + 1) % 5) + k.1) % 5 = (j1.1 + 1) % 5)
      then 1 else 2
    else 1
  else 0
private def lFStep1Num (k j0 j1 u1 : Fin 5) (r1 : Bool) : ℕ :=
  if u1.1 = j1.1 ∨ u1.1 = (j1.1 + 1) % 5 then
    if r1 then
      if (u1.1 = (j1.1 + 1) % 5) ↔
         ((j1.1 + 1) % 5 = (2 * j0.1 + k.1) % 5 ∨
          (j1.1 + 1) % 5 = (2 * ((j0.1 + 1) % 5) + k.1) % 5)
      then 1 else 2
    else 1
  else 0
private def lFTargetNum (k u0 u1 : Fin 5) : ℕ := if u1.1 = (2 * u0.1 + k.1) % 5 then 2 else 4
private lemma lF_num_le (k j0 j1 u0 u1 : Fin 5) (r0 r1 : Bool) :
    lFStep0Num k j0 j1 u0 r0 + lFStep1Num k j0 j1 u1 r1 ≤ lFTargetNum k u0 u1 := by
  revert k j0 j1 u0 u1 r0 r1; decide
private lemma lF_five_cycle_step_le (k j0 j1 u0 u1 : Fin 5) (r0 r1 : Bool) :
    (if u0.1 = j0.1 ∨ u0.1 = (j0.1 + 1) % 5 then
      if r0 then
        if (u0.1 = (j0.1 + 1) % 5) ↔
           ((2 * ((j0.1 + 1) % 5) + k.1) % 5 = j1.1 ∨
            (2 * ((j0.1 + 1) % 5) + k.1) % 5 = (j1.1 + 1) % 5)
        then (1 / 3 : ℝ) else (2 / 3 : ℝ)
      else 1 / 3
    else 0) +
    (if u1.1 = j1.1 ∨ u1.1 = (j1.1 + 1) % 5 then
      if r1 then
        if (u1.1 = (j1.1 + 1) % 5) ↔
           ((j1.1 + 1) % 5 = (2 * j0.1 + k.1) % 5 ∨
            (j1.1 + 1) % 5 = (2 * ((j0.1 + 1) % 5) + k.1) % 5)
        then (1 / 3 : ℝ) else (2 / 3 : ℝ)
      else 1 / 3
    else 0) ≤
    (if u1.1 = (2 * u0.1 + k.1) % 5 then (2 / 3 : ℝ) else (4 / 3 : ℝ)) := by
  have h0 : (if u0.1 = j0.1 ∨ u0.1 = (j0.1 + 1) % 5 then
        if r0 then
          if (u0.1 = (j0.1 + 1) % 5) ↔
             ((2 * ((j0.1 + 1) % 5) + k.1) % 5 = j1.1 ∨
              (2 * ((j0.1 + 1) % 5) + k.1) % 5 = (j1.1 + 1) % 5)
          then (1 / 3 : ℝ) else (2 / 3 : ℝ)
        else 1 / 3
      else 0) = (lFStep0Num k j0 j1 u0 r0 : ℝ) / 3 := by
    dsimp [lFStep0Num]; split_ifs <;> norm_num
  have h1 : (if u1.1 = j1.1 ∨ u1.1 = (j1.1 + 1) % 5 then
        if r1 then
          if (u1.1 = (j1.1 + 1) % 5) ↔
             ((j1.1 + 1) % 5 = (2 * j0.1 + k.1) % 5 ∨
              (j1.1 + 1) % 5 = (2 * ((j0.1 + 1) % 5) + k.1) % 5)
          then (1 / 3 : ℝ) else (2 / 3 : ℝ)
        else 1 / 3
      else 0) = (lFStep1Num k j0 j1 u1 r1 : ℝ) / 3 := by
    dsimp [lFStep1Num]; split_ifs <;> norm_num
  have hT : (if u1.1 = (2 * u0.1 + k.1) % 5 then (2 / 3 : ℝ) else (4 / 3 : ℝ)) =
      (lFTargetNum k u0 u1 : ℝ) / 3 := by
    dsimp [lFTargetNum]; split_ifs <;> norm_num
  rw [h0, h1, hT, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast lF_num_le k j0 j1 u0 u1 r0 r1) (by norm_num)
lemma table100_S2_ge (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    max (curveF z) (curveB z ^ 2) ≤ z ^ 2 * V_b table100 2 s := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; refine max_le ?_ ?_
  · let lF : Fin 5 → Word table100.X (2 : ℕ+).1 → ℝ := fun k w =>
      let i0 := ((finProdEquiv 5 20).symm (w 0)).1.1; let i1 := ((finProdEquiv 5 20).symm (w 1)).1.1
      if i1 = (2 * i0 + k.1) % 5 then 2 / 3 else 4 / 3
    have hlF : ∀ k, IsUpperVector table100 2 (lF k) := by
      have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [ch05_pnat_two_val, Nat.cast_two]
      intro k; refine (upperVector_duality table100 2 (lF k)).mpr
        ⟨fun _ => by dsimp [lF]; split_ifs <;> norm_num,
         fun _ => by dsimp [lF]; split_ifs <;> norm_num [h2_eq], ?_⟩
      let s23 : Simplex table100.A table100.hA :=
        ⟨fun a => if a.1 = 0 then 2 / 3 else if a.1 = 1 then 1 / 3 else 0,
        fun a => by fin_cases a <;> norm_num, by erw [Fin.sum_univ_three]; norm_num⟩
      let s13 : Simplex table100.A table100.hA :=
        ⟨fun a => if a.1 = 0 then 1 / 3 else if a.1 = 1 then 2 / 3 else 0,
        fun a => by fin_cases a <;> norm_num, by erw [Fin.sum_univ_three]; norm_num⟩
      let sU : Simplex table100.A table100.hA :=
        ⟨fun _ => 1 / 3, fun _ => by norm_num, by erw [Fin.sum_univ_three]; norm_num⟩
      let dec : JDecoder table100 2 := fun q coord =>
        let jr0 := (finProdEquiv 5 6).symm (q 0); let jr1 := (finProdEquiv 5 6).symm (q 1)
        let j0 := jr0.1.1; let j1 := jr1.1.1
        if coord.1 = 0 then
          if jr0.2.1 = 0 then
            if (2 * ((j0 + 1) % 5) + k.1) % 5 = j1 ∨
               (2 * ((j0 + 1) % 5) + k.1) % 5 = (j1 + 1) % 5 then s23 else s13
          else sU
        else
          if jr1.2.1 = 0 then
            if (j1 + 1) % 5 = (2 * j0 + k.1) % 5 ∨
               (j1 + 1) % 5 = (2 * ((j0 + 1) % 5) + k.1) % 5 then s23 else s13
          else sU
      refine ⟨dec, fun u q => ?_⟩; rw [ch05_fin_sum_pnat_two]
      let jr0 := (finProdEquiv 5 6).symm (q 0); let jr1 := (finProdEquiv 5 6).symm (q 1)
      let iu0 := (finProdEquiv 5 20).symm (u 0); let iu1 := (finProdEquiv 5 20).symm (u 1)
      have hstep0 : ∑ a : Fin 3, (dec q 0).probs a * (table100.c (u 0) (q 0) a : ℝ) ≤
          if iu0.1.1 = jr0.1.1 ∨ iu0.1.1 = (jr0.1.1 + 1) % 5 then
            if jr0.2.1 = 0 then
              if (iu0.1.1 = (jr0.1.1 + 1) % 5) ↔
                 ((2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = jr1.1.1 ∨
                  (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = (jr1.1.1 + 1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        dsimp [dec, s23, s13, sU]; by_cases hr : jr0.2.1 = 0
        · dsimp [table100]; rw [Fin.sum_univ_three]
          by_cases hc : (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = jr1.1.1 ∨
              (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5 = (jr1.1.1 + 1) % 5
          · have he := five_cycle_edge_simplex_le iu0.1 jr0.1 true
            dsimp only [jr0, jr1, iu0] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu0.1 jr0.1 false
            dsimp only [jr0, jr1, iu0] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
        · simp only [jr0, iu0, hr, ↓reduceIte]
          change ∑ a : Fin table100.A, (1 / 3 : ℝ) * (table100.c (u 0) (q 0) a : ℝ) ≤ _
          rw [table100_nonedge_third (u 0) (q 0) hr]
      have hstep1 : ∑ a : Fin 3, (dec q 1).probs a * (table100.c (u 1) (q 1) a : ℝ) ≤
          if iu1.1.1 = jr1.1.1 ∨ iu1.1.1 = (jr1.1.1 + 1) % 5 then
            if jr1.2.1 = 0 then
              if (iu1.1.1 = (jr1.1.1 + 1) % 5) ↔
                 ((jr1.1.1 + 1) % 5 = (2 * jr0.1.1 + k.1) % 5 ∨
                  (jr1.1.1 + 1) % 5 = (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        dsimp [dec, s23, s13, sU]; by_cases hr : jr1.2.1 = 0
        · dsimp [table100]; rw [Fin.sum_univ_three]
          by_cases hc : (jr1.1.1 + 1) % 5 = (2 * jr0.1.1 + k.1) % 5 ∨
              (jr1.1.1 + 1) % 5 = (2 * ((jr0.1.1 + 1) % 5) + k.1) % 5
          · have he := five_cycle_edge_simplex_le iu1.1 jr1.1 true
            dsimp only [jr0, jr1, iu1] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu1.1 jr1.1 false
            dsimp only [jr0, jr1, iu1] at hc hr he ⊢
            simpa [hr, hc, apply_ite (Rat.cast (K := ℝ))] using he
        · simp only [jr1, iu1, hr, ↓reduceIte]
          change ∑ a : Fin table100.A, (1 / 3 : ℝ) * (table100.c (u 1) (q 1) a : ℝ) ≤ _
          rw [table100_nonedge_third (u 1) (q 1) hr]
      dsimp [lF]; refine le_trans (add_le_add hstep0 hstep1) ?_
      simpa [decide_eq_true_eq] using lF_five_cycle_step_le k jr0.1 jr1.1 iu0.1 iu1.1
        (decide (jr0.2.1 = 0)) (decide (jr1.2.1 = 0))
    have hVb := V_b_ge_avg_of_upperVectors table100 2 hs (by decide : 0 < 5) lF hlF
      (((2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ))) / 5) (fun u => by
        obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 5, ((finProdEquiv 5 20).symm (u 0)).1 = i0 := ⟨_, rfl⟩
        obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 5, ((finProdEquiv 5 20).symm (u 1)).1 = i1 := ⟨_, rfl⟩
        have hsum : ∑ k : Fin 5, (2 : ℝ) ^ (-s * lF k u) =
            (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)) := by
          dsimp [lF]; rw [hi0, hi1]; fin_cases i0 <;> fin_cases i1 <;>
            simp [Fin.sum_univ_five] <;> ring
        rw [hsum]; norm_num)
    have hmul := mul_le_mul_of_nonneg_left hVb (sq_nonneg z)
    rw [show z ^ 2 * (((2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ))) / 5) =
      (z ^ 2 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) +
        4 * (z ^ 2 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)))) / 5 by ring,
      z2_mul_neg_s_23 s, z2_mul_neg_s_43 s] at hmul
    refine le_trans (le_of_eq ?_) hmul; dsimp [curveF]; ring
  · have hB := table100_S1_eq s hs; dsimp at hB
    exact curveB_sq_le_Vb2 table100 s hs
      (by rw [hB]; exact le_trans (le_max_right _ _) (le_max_right _ _))

/-- Shared §19.5–19.6 rate-separation derivation from the exact `S_1` equality and `S_2` lower
    bounds: yields BOTH the sharp `D = 1/3` chain `R_J ≤ R_2/2 < log2 (185/84) < R_C` AND
    strict separation `R_J ≤ R_2/2 < R_C` on the entire interval `[17/1000, 28/75)`. -/
private lemma separation_100_50_from_curves (T : LossTable)
    (hS1 : ∀ s : ℝ, 0 ≤ s → (2 : ℝ) ^ (s / 3) * V_b T 1 s =
      max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))))
    (hS2 : ∀ s : ℝ, 0 ≤ s → max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2) ≤
        ((2 : ℝ) ^ (s / 3)) ^ 2 * V_b T 2 s) :
    (let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
     R_J T (1 / 3) h13 ≤ R_b T 2 (1 / 3) / 2 ∧
     R_b T 2 (1 / 3) / 2 < log2 (185 / 84) ∧ log2 (185 / 84) < R_C T (1 / 3) h13) ∧
    (∀ (D : ℚ) (hD_lo : 17 / 1000 ≤ D), D < 28 / 75 →
      let hD0 : 0 ≤ D := by linarith [hD_lo]
      R_J T D hD0 ≤ R_b T 2 D / 2 ∧ R_b T 2 D / 2 < R_C T D hD0) := by
  have hCb1_rew : ∀ s : ℝ, 0 ≤ s → C_b T 1 s =
      s / 3 - log2 (max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3))))) := by
    intro s hs; have hz_pos : 0 < (2 : ℝ) ^ (s / 3) := by positivity
    have hV_pos := V_b_pos T 1 hs; have heq := hS1 s hs
    have hM_pos : 0 < max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) := by positivity
    unfold C_b; have hV_eq : V_b T 1 s = max (((2 : ℝ) ^ (s / 3)) ^ (-(1 / 2 : ℝ)))
        (max (curveA ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)))) / (2 : ℝ) ^ (s / 3) := by
      field_simp [hz_pos.ne']; linarith [heq]
    rw [hV_eq, log2_div_sub hM_pos hz_pos, log2_two_rpow]; ring
  have hCb2_rew : ∀ s : ℝ, 0 ≤ s → C_b T 2 s ≤
      2 * (s / 3) - log2 (max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2)) := by
    intro s hs; have hz_pos : 0 < (2 : ℝ) ^ (s / 3) := by positivity
    have hV_pos := V_b_pos T 2 hs; have hle := hS2 s hs
    have hM_pos : 0 < max (curveF ((2 : ℝ) ^ (s / 3))) (curveB ((2 : ℝ) ^ (s / 3)) ^ 2) := by
      dsimp [curveF]; positivity
    have hlog := log2_le_log2 hM_pos hle
    rw [log2_mul_add (pow_pos hz_pos 2) hV_pos, log2_pow_eq hz_pos 2, log2_two_rpow] at hlog
    unfold C_b; linarith
  have hR1_eq_RC : ∀ (D : ℚ) (hD0 : 0 ≤ D) (hD1 : D ≤ 1), R_b T 1 D = R_C T D hD0 := by
    intro D hD0 hD1; have := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
    linarith [this.1, this.2.1]
  have h_13 : let h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
      R_J T (1 / 3) h13 ≤ R_b T 2 (1 / 3) / 2 ∧
      R_b T 2 (1 / 3) / 2 < log2 (185 / 84) ∧
      log2 (185 / 84) < R_C T (1 / 3) h13 := by
    intro h13
    have hRJ_le : R_J T (1 / 3) h13 ≤ R_b T 2 (1 / 3) / 2 := R_J_le_R_b_div T 2 (by norm_num)
    have hRC_gt : log2 (185 / 84) < R_C T (1 / 3) h13 := by
      rw [← hR1_eq_RC (1 / 3) h13 (by norm_num)]; let s1 : ℝ := 3 * log2 (1111 / 100)
      have hs1_nn : 0 ≤ s1 := mul_nonneg (by norm_num) (log2_nonneg (by norm_num))
      have hz1 : (2 : ℝ) ^ (s1 / 3) = 1111 / 100 := by
        dsimp [s1]; rw [show 3 * log2 (1111 / 100) / 3 = log2 (1111 / 100) by ring]
        exact two_rpow_log2 (by norm_num)
      have hmax1 : max (((1111 / 100 : ℝ)) ^ (-(1 / 2 : ℝ)))
          (max (curveA (1111 / 100)) (curveB (1111 / 100))) = curveA (1111 / 100) := by
        have hB1 : curveB (1111 / 100) ≤ curveA (1111 / 100) := by dsimp [curveA, curveB]; norm_num
        have hh1 : (1111 / 100 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ curveA (1111 / 100) := by
          have hA_ge : (2 / 5 : ℝ) ≤ curveA (1111 / 100) := by dsimp [curveA]; norm_num
          have hsq_r : ((1111 / 100 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1111 / 100 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hle_r : (5 / 2 : ℝ) ≤ (1111 / 100 : ℝ) ^ (1 / 2 : ℝ) := by
            have : (0 : ℝ) ≤ (1111 / 100 : ℝ) ^ (1 / 2 : ℝ) := by positivity
            nlinarith [show (5 / 2 : ℝ) ^ 2 ≤ 1111 / 100 by norm_num]
          rw [Real.rpow_neg (by norm_num)]
          exact le_trans (inv_le_of_inv_le₀ (by norm_num) (by linarith)) hA_ge
        rw [max_eq_left hB1, max_eq_right hh1]
      have hobj1_gt : log2 (185 / 84) < C_b T 1 s1 - s1 * ((1 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ) := by
        rw [hCb1_rew s1 hs1_nn, hz1, hmax1]; have hsimp : s1 / 3 - log2 (curveA (1111 / 100)) -
            s1 * (((1 : ℕ+) : ℕ) : ℝ) * ((1 / 3 : ℚ) : ℝ) = -log2 (curveA (1111 / 100)) := by
          rw [ch05_pnat_one_coe]; push_cast; ring
        rw [hsimp]; have hA_pos : 0 < curveA (1111 / 100) := by dsimp [curveA]; norm_num
        have hstrict : log2 (curveA (1111 / 100)) < log2 (84 / 185) := by
          unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log hA_pos
            (by dsimp [curveA]; norm_num)) log_two_pos
        have hlog_inv : -log2 (84 / 185) = log2 (185 / 84) := by
          rw [log2_div_sub (by norm_num) (by norm_num), log2_div_sub (by norm_num) (by norm_num)]
          ring
        linarith
      exact lt_of_lt_of_le hobj1_gt (le_csSup (R_b_obj_bddAbove T 1 h13) ⟨s1, hs1_nn, rfl⟩)
    have hR2_lt : R_b T 2 (1 / 3) / 2 < log2 (185 / 84) := by
      have hu : curveF (45 / 4) > (84 / 185 : ℝ) ^ 2 ∧ curveB (45 / 4) > 84 / 185 := by
        dsimp [curveF, curveB]; constructor <;> norm_num
      have hobj2_le : ∀ s : ℝ, 0 ≤ s →
          (C_b T 2 s - s * ((2 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ)) / 2 ≤
            -(1 / 2 : ℝ) * log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) := by
        intro s hs; let z := (2 : ℝ) ^ (s / 3)
        have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
        have hM : min (curveF (45 / 4)) (curveB (45 / 4) ^ 2) ≤ max (curveF z) (curveB z ^ 2) := by
          by_cases hzu : z ≤ 45 / 4
          · refine le_trans (min_le_left _ _) (le_trans ?_ (le_max_left _ _))
            dsimp [curveF]; have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz; gcongr
          · have huz : 45 / 4 ≤ z := le_of_not_ge hzu
            refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_right _ _))
            refine pow_le_pow_left₀ (by dsimp [curveB]; positivity) ?_ 2; dsimp [curveB]
            have hdiff : (4 * z + 96 / z ^ 2) / 100 - (4 * (45 / 4) + 96 / (45 / 4) ^ 2) / 100 =
                (z - 45 / 4) * (4 * (45 / 4) ^ 2 * z ^ 2 - 96 * (z + 45 / 4)) /
                  (100 * (45 / 4) ^ 2 * z ^ 2) := by
              field [show (45 / 4 : ℝ) ≠ 0 by norm_num, (lt_of_lt_of_le zero_lt_one hz).ne']
            have hpoly : 0 ≤ 4 * (45 / 4 : ℝ) ^ 2 * z ^ 2 - 96 * (z + 45 / 4) := by nlinarith
            have hnn : 0 ≤ (z - 45 / 4) * (4 * (45 / 4) ^ 2 * z ^ 2 - 96 * (z + 45 / 4)) /
                (100 * (45 / 4) ^ 2 * z ^ 2) :=
              div_nonneg (mul_nonneg (sub_nonneg.mpr huz) hpoly) (by positivity)
            linarith
        have hM_pos : 0 < min (curveF (45 / 4)) (curveB (45 / 4) ^ 2) := by
          dsimp [curveF, curveB]; positivity
        have hlog := log2_le_log2 hM_pos hM; have h2c := hCb2_rew s hs
        have hcancel : (2 * (s / 3) - s * (((2 : ℕ+) : ℕ) : ℝ) * ((1 / 3 : ℚ) : ℝ)) = 0 := by
          rw [ch05_pnat_two_coe]; push_cast; ring
        linarith
      have hR2_le : R_b T 2 (1 / 3) / 2 ≤
          -(1 / 2 : ℝ) * log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) := by
        rw [div_le_iff₀ (by norm_num)]
        refine csSup_le ⟨0, 0, le_rfl, by unfold C_b; simp [V_b_zero]⟩ ?_
        rintro v ⟨s, hs, rfl⟩
        have h2s := hobj2_le s hs
        have h2s' : C_b T 2 s - s * ((2 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ) =
            C_b T 2 s - s * (2 : ℕ+).1 * ((1 / 3 : ℚ) : ℝ) := by
          rw [ch05_pnat_two_coe, ch05_pnat_two_val, Nat.cast_two]
        linarith [h2s, h2s']
      have hstrict : -(1 / 2 : ℝ) * log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) <
          log2 (185 / 84) := by
        have hgt_sq : (84 / 185 : ℝ) ^ 2 < min (curveF (45 / 4)) (curveB (45 / 4) ^ 2) :=
          lt_min hu.1 (pow_lt_pow_left₀ hu.2 (by norm_num) (by decide : 2 ≠ 0))
        have hlog_lt : log2 ((84 / 185 : ℝ) ^ 2) <
            log2 (min (curveF (45 / 4)) (curveB (45 / 4) ^ 2)) := by
          unfold log2
          exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) hgt_sq) log_two_pos
        rw [log2_pow_eq (by norm_num) 2] at hlog_lt
        have hlog_inv : -log2 (84 / 185) = log2 (185 / 84) := by
          rw [log2_div_sub (by norm_num) (by norm_num), log2_div_sub (by norm_num) (by norm_num)]
          ring
        linarith
      exact lt_of_le_of_lt hR2_le hstrict
    exact ⟨hRJ_le, hR2_lt, hRC_gt⟩
  refine ⟨h_13, ?_⟩; intro D hD_lo hD_hi hD0
  have hD_pos : 0 < D := by { linarith }; have hD_le1 : D ≤ 1 := by linarith
  refine ⟨R_J_le_R_b_div T 2 hD_pos, ?_⟩; rw [← hR1_eq_RC D hD0 hD_le1]
  let DR := (D : ℝ)
  have hDR_lo : (17 / 1000 : ℝ) ≤ DR := by simpa [DR] using (Rat.cast_le (K := ℝ)).mpr hD_lo
  have hDR_hi : DR < (28 / 75 : ℝ) := by simpa [DR] using (Rat.cast_lt (K := ℝ)).mpr hD_hi
  let z0 : ℝ := min (1101 / 100) (11 + (28 - 75 * DR) / 2)
  let z0' : ℝ := min (1102 / 100) (11 + 3 * (28 - 75 * DR) / 4)
  have hz0_gt11 : 11 < z0 := lt_min (by norm_num) (by linarith); have hz0'_gt_z0 : z0 < z0' := by
    dsimp [z0, z0']; exact lt_min (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hz0'_le_u : z0' ≤ 1102 / 100 := min_le_left _ _; let u0 : ℝ := 2789 / 250
  let u : ℝ := 279 / 25; have hz0'_lt_u0 : z0' < u0 := lt_of_le_of_lt hz0'_le_u (by norm_num [u0])
  have hu0_lt_u : u0 < u := by norm_num [u0, u]
  let Φ1 : ℝ → ℝ := fun z =>
    (1 - 3 * DR) * log2 z - log2 (max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)))
  let Φ2 : ℝ → ℝ := fun z =>
    (1 - 3 * DR) * log2 z - (1 / 2 : ℝ) * log2 (max (curveF z) (curveB z ^ 2))
  have hObj1 : ∀ s : ℝ, 0 ≤ s → C_b T 1 s - s * ((1 : ℕ+) : ℕ) * DR = Φ1 ((2 : ℝ) ^ (s / 3)) := by
    intro s hs; dsimp [Φ1]; rw [hCb1_rew s hs, log2_two_rpow, ch05_pnat_one_coe]; ring
  have hObj2 : ∀ s : ℝ, 0 ≤ s →
      (C_b T 2 s - s * ((2 : ℕ+) : ℕ) * DR) / 2 ≤ Φ2 ((2 : ℝ) ^ (s / 3)) := by
    intro s hs; dsimp [Φ2]; have := hCb2_rew s hs; rw [log2_two_rpow, ch05_pnat_two_coe] at *
    linarith
  have hObj2_le_Phi1 : ∀ s : ℝ, 0 ≤ s →
      (C_b T 2 s - s * ((2 : ℕ+) : ℕ) * DR) / 2 ≤ Φ1 ((2 : ℝ) ^ (s / 3)) := by
    intro s hs; have hsup := V_b_supermultiplicative T 2 hs; have hV1_pos := V_b_pos T 1 hs
    have hlog : log2 (V_b T 1 s ^ 2) ≤ log2 (V_b T 2 s) :=
      log2_le_log2 (pow_pos hV1_pos 2) (by simpa [ch05_pnat_two_val] using hsup)
    rw [log2_pow_eq hV1_pos 2] at hlog
    have hC2 : C_b T 2 s ≤ 2 * C_b T 1 s := by unfold C_b; linarith
    have h1 := hObj1 s hs; rw [ch05_pnat_one_coe] at h1; rw [ch05_pnat_two_coe]; linarith
  have hA_half_diff : ∀ z : ℝ, 0 < z → let r := z ^ (1 / 2 : ℝ)
      (2 + 3 / z) / 5 - 1 / r = (r - 1) * (2 * r - 3) / (5 * r ^ 2) ∧ r ^ 2 = z := by
    intro z hz_pos r; have hr2 : r ^ 2 = z := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]; norm_num
    refine ⟨?_, hr2⟩; rw [← hr2]; field [(by positivity : 0 < r).ne']
  have hA_ge_half : ∀ z : ℝ, 9 / 4 ≤ z → z ^ (-(1 / 2 : ℝ)) ≤ curveA z := fun z hz => by
    have hz_pos : 0 < z := by linarith
    obtain ⟨hdiff, _⟩ := hA_half_diff z hz_pos; dsimp at hdiff
    have hr_ge : (3 / 2 : ℝ) ≤ z ^ (1 / 2 : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ z ^ (1 / 2 : ℝ) by positivity]
    rw [Real.rpow_neg hz_pos.le, one_div]; dsimp [curveA]
    have : 0 ≤ (z ^ (1 / 2 : ℝ) - 1) * (2 * z ^ (1 / 2 : ℝ) - 3) / (5 * (z ^ (1 / 2 : ℝ)) ^ 2) := by
      positivity
    linarith
  have hA_le_half : ∀ z : ℝ, 1 ≤ z → z ≤ 9 / 4 → curveA z ≤ z ^ (-(1 / 2 : ℝ)) :=
    fun z hz1 hz2 => by
    have hz_pos : 0 < z := by linarith
    obtain ⟨hdiff, _⟩ := hA_half_diff z hz_pos; dsimp at hdiff
    have hr1 : 1 ≤ z ^ (1 / 2 : ℝ) := Real.one_le_rpow hz1 (by norm_num)
    have hr_le : z ^ (1 / 2 : ℝ) ≤ 3 / 2 := by nlinarith
    rw [Real.rpow_neg hz_pos.le, one_div]; dsimp [curveA]
    have : (z ^ (1 / 2 : ℝ) - 1) * (2 * z ^ (1 / 2 : ℝ) - 3) / (5 * (z ^ (1 / 2 : ℝ)) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (by positivity)
    linarith
  have hAB_diff : ∀ z : ℝ, z ≠ 0 → curveA z - curveB z =
      4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) := fun z hz => by
    dsimp [curveA, curveB]; field [hz]
  have hB_lt_A : ∀ z : ℝ, 1 ≤ z → z ≤ 1102 / 100 → curveB z < curveA z := fun z hz1 hz2 => by
    have hdiff := hAB_diff z (by linarith); have h9z : 0 < 9 * z - z ^ 2 + 24 := by
      have : (z - 9 / 2) ^ 2 ≤ (1102 / 100 - 9 / 2 : ℝ) ^ 2 := by { nlinarith }; linarith
    by_cases hz_eq : z = 1
    · subst hz_eq; dsimp [curveA, curveB]; norm_num
    · have : 0 < 4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) :=
        div_pos (mul_pos (mul_pos (by norm_num) (lt_of_le_of_ne (sub_nonneg.mpr hz1)
          (fun h => hz_eq (by linarith)))) h9z) (by positivity)
      linarith
  have hA_lt_B : ∀ z : ℝ, u0 ≤ z → curveA z < curveB z := fun z hz => by
    have hdiff := hAB_diff z (by dsimp [u0] at hz; linarith)
    have hquad : 0 < z ^ 2 - 9 * z - 24 := by
      have : (z - 9 / 2) ^ 2 ≥ (u0 - 9 / 2) ^ 2 := by dsimp [u0] at hz ⊢; nlinarith
      dsimp [u0] at this; linarith
    have : 4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) < 0 := by
      dsimp [u0] at hz; have hpos : 0 < 4 * (z - 1) * (z ^ 2 - 9 * z - 24) / (100 * z ^ 2) :=
        div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) hquad) (by positivity)
      linarith [show 4 * (z - 1) * (9 * z - z ^ 2 + 24) / (100 * z ^ 2) =
        -(4 * (z - 1) * (z ^ 2 - 9 * z - 24) / (100 * z ^ 2)) by ring]
    linarith
  have hPhi1_left_mono : ∀ z1 z2 : ℝ, 1 ≤ z1 → z1 ≤ z2 → z2 ≤ z0' →
      Φ1 z1 ≤ Φ1 z2 ∧ (z1 < z2 → Φ1 z1 < Φ1 z2) := by
    let gL : ℝ → ℝ := fun z => (3 / 2 - 3 * DR) * log2 z
    let gR : ℝ → ℝ := fun z => (2 - 3 * DR) * log2 z - log2 (2 * z + 3) + log2 5
    have hgL_eq : ∀ z : ℝ, 1 ≤ z → z ≤ 9 / 4 → Φ1 z = gL z := by
      intro z hz1 hz2
      have hmax : max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) = z ^ (-(1 / 2 : ℝ)) := by
        have hBA : curveB z ≤ curveA z := (hB_lt_A z hz1 (by linarith)).le
        rw [max_eq_left hBA, max_eq_left (hA_le_half z hz1 hz2)]
      dsimp [Φ1, gL]; rw [hmax]; have hz_pos : 0 < z := by { linarith }; unfold log2
      rw [Real.log_rpow hz_pos]; ring
    have hgR_eq : ∀ z : ℝ, 9 / 4 ≤ z → z ≤ z0' → Φ1 z = gR z := by
      intro z hz1 hz2; have hle_u : z ≤ 1102 / 100 := le_trans hz2 hz0'_le_u
      have hz_1 : 1 ≤ z := by linarith
      have hmax : max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) = curveA z := by
        have hBA : curveB z ≤ curveA z := (hB_lt_A z hz_1 hle_u).le
        rw [max_eq_left hBA, max_eq_right (hA_ge_half z hz1)]
      dsimp [Φ1, gR, curveA]; rw [hmax]; have hz_pos : 0 < z := by linarith
      have hA_eq : (2 + 3 / z) / 5 = (2 * z + 3) / (5 * z) := by field_simp [hz_pos.ne']
      rw [hA_eq, log2_div_sub (by linarith) (by linarith), log2_mul_add (by norm_num) hz_pos]; ring
    have hgL_strict : ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 9 / 4 → gL a < gL b := by
      intro a b ha1 hab hb2; dsimp [gL]; have hcoef : 0 < 3 / 2 - 3 * DR := by linarith
      have hlog_lt : log2 a < log2 b := by
        unfold log2; exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hab) log_two_pos
      exact mul_lt_mul_of_pos_left hlog_lt hcoef
    have hgR_strict : ∀ a b : ℝ, 9 / 4 ≤ a → a < b → b ≤ z0' → gR a < gR b :=
      fun a b ha1 hab hb2 => by
      let fR : ℝ → ℝ := fun z => (2 - 3 * DR) * Real.log z - Real.log (2 * z + 3)
      have hderiv : ∀ z ∈ Set.Icc a b, HasDerivAt fR ((2 - 3 * DR) / z - 2 / (2 * z + 3)) z :=
        fun z hz => by
        have hz_pos : 0 < z := by linarith [hz.1]
        have h1 := (Real.hasDerivAt_log hz_pos.ne').const_mul (2 - 3 * DR)
        have h2 := (Real.hasDerivAt_log (by linarith : (0 : ℝ) < 2 * z + 3).ne').comp z
          (by simpa using ((hasDerivAt_id z).const_mul 2).add_const 3 :
            HasDerivAt (fun t : ℝ => 2 * t + 3) 2 z)
        exact (h1.fun_sub h2).congr_deriv (by ring)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope fR _ hab
        (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
        fun z hz => hderiv z (Set.Ioo_subset_Icc_self hz)
      have hc_pos : 0 < c := by linarith [hc_mem.1]
      have hnum_pos : 0 < (2 - 6 * DR) * c + (6 - 9 * DR) := by
        rw [show (2 - 6 * DR) * c + (6 - 9 * DR) = (28 - 75 * DR) + (2 - 6 * DR) * (c - 11) by ring]
        by_cases h26 : 0 ≤ 2 - 6 * DR
        · by_cases hc11 : 11 ≤ c
          · nlinarith
          · have := mul_le_mul_of_nonneg_left (by linarith [hc_mem.1] : 9 / 4 - 11 ≤ c - 11) h26
            linarith
        · have hc_ub : c - 11 ≤ 3 * (28 - 75 * DR) / 4 := by
            have := le_trans (le_trans hc_mem.2.le hb2) (min_le_right _ _); linarith
          by_cases hc11 : 11 ≤ c
          · have := mul_le_mul (by linarith : 6 * DR - 2 ≤ 6 / 25) hc_ub (by linarith) (by norm_num)
            linarith
          · linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : 2 - 6 * DR ≤ 0)
              (by linarith : c - 11 ≤ 0)]
      have hd_pos : 0 < (2 - 3 * DR) / c - 2 / (2 * c + 3) := by
        rw [show (2 - 3 * DR) / c - 2 / (2 * c + 3) =
          ((2 - 6 * DR) * c + (6 - 9 * DR)) / (c * (2 * c + 3)) by
          field [hc_pos.ne', (by linarith : (0 : ℝ) < 2 * c + 3).ne']]
        exact div_pos hnum_pos (mul_pos hc_pos (by linarith))
      have hf_lt : fR a < fR b := by
        rcases div_pos_iff.mp (hc_eq ▸ hd_pos) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
      dsimp [gR, fR] at hf_lt ⊢; unfold log2; have hdiv := div_lt_div_of_pos_right hf_lt log_two_pos
      dsimp [fR] at hdiv; linarith
    intro z1 z2 hz1 hz12 hz2; by_cases h1 : z2 ≤ 9 / 4
    · rw [hgL_eq z1 hz1 (le_trans hz12 h1), hgL_eq z2 (le_trans hz1 hz12) h1]
      exact ⟨hz12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hgL_strict z1 z2 hz1 h h1).le,
        fun h => hgL_strict z1 z2 hz1 h h1⟩
    · have hz2_gt : 9 / 4 ≤ z2 := le_of_not_ge h1
      by_cases h2 : 9 / 4 ≤ z1
      · rw [hgR_eq z1 h2 (le_trans hz12 hz2), hgR_eq z2 hz2_gt hz2]
        exact ⟨hz12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hgR_strict z1 z2 h2 h hz2).le,
          fun h => hgR_strict z1 z2 h2 h hz2⟩
      · have hz1_lt : z1 ≤ 9 / 4 := le_of_not_ge h2
        have h94_le_z0' : (9 / 4 : ℝ) ≤ z0' :=
          (le_trans (by norm_num) hz0_gt11.le).trans hz0'_gt_z0.le
        rw [hgL_eq z1 hz1 hz1_lt, hgR_eq z2 hz2_gt hz2]
        have h1_le : gL z1 ≤ gL (9 / 4) := hz1_lt.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h =>
          (hgL_strict z1 (9 / 4) hz1 h le_rfl).le
        have heq94 : gL (9 / 4) = gR (9 / 4) := by
          rw [← hgL_eq (9 / 4) (by norm_num) le_rfl, ← hgR_eq (9 / 4) le_rfl h94_le_z0']
        have h2_le := hgR_strict (9 / 4) z2 le_rfl (by linarith) hz2
        exact ⟨by linarith, fun _ => by linarith⟩
  have hPhi1_right_anti : ∀ z1 z2 : ℝ, u0 ≤ z1 → z1 ≤ z2 →
      Φ1 z2 ≤ Φ1 z1 ∧ (z1 < z2 → Φ1 z2 < Φ1 z1) := by
    let gB : ℝ → ℝ := fun z => (3 - 3 * DR) * log2 z - log2 (4 * z ^ 3 + 96) + log2 100
    have hgB_eq : ∀ z : ℝ, u0 ≤ z → Φ1 z = gB z := fun z hz => by
      have hz_pos : 0 < z := by { dsimp [u0] at hz; linarith }; have hA_B := (hA_lt_B z hz).le
      have hmax : max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) = curveB z := by
        rw [max_eq_right hA_B,
          max_eq_right (le_trans (hA_ge_half z (by dsimp [u0] at hz; linarith)) hA_B)]
      dsimp [Φ1, gB, curveB]; rw [hmax]
      rw [show (4 * z + 96 / z ^ 2) / 100 = (4 * z ^ 3 + 96) / (100 * z ^ 2) by
        field_simp [hz_pos.ne'], log2_div_sub (by positivity) (by positivity),
        log2_mul_add (by norm_num) (pow_pos hz_pos 2), log2_pow_eq hz_pos 2]; ring
    have hgB_strict : ∀ a b : ℝ, u0 ≤ a → a < b → gB b < gB a := fun a b ha hab => by
      let fB : ℝ → ℝ := fun z => (3 - 3 * DR) * Real.log z - Real.log (4 * z ^ 3 + 96)
      have hderiv : ∀ z ∈ Set.Icc a b,
          HasDerivAt fB ((3 - 3 * DR) / z - 12 * z ^ 2 / (4 * z ^ 3 + 96)) z := fun z hz => by
        have hz_pos : 0 < z := by dsimp [u0] at ha; linarith [hz.1]
        have hpow : HasDerivAt (fun t : ℝ => 4 * t ^ 3 + 96) (12 * z ^ 2) z :=
          (((hasDerivAt_pow 3 z).const_mul 4).add_const 96).congr_deriv (by ring)
        exact (((Real.hasDerivAt_log hz_pos.ne').const_mul (3 - 3 * DR)).fun_sub
          ((Real.hasDerivAt_log (by positivity : (0 : ℝ) < 4 * z ^ 3 + 96).ne').comp z
            hpow)).congr_deriv (by ring)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope fB _ hab
        (fun z hz => (hderiv z hz).continuousAt.continuousWithinAt)
        fun z hz => hderiv z (Set.Ioo_subset_Icc_self hz)
      have hc_ge : u0 ≤ c := le_trans ha hc_mem.1.le
      have hc_pos : 0 < c := by dsimp [u0] at hc_ge; linarith
      have hc3 : u0 ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by dsimp [u0]; norm_num) hc_ge 3
      have hnum_neg : 24 - DR * (c ^ 3 + 24) < 0 := by
        have h1 : (17 / 1000 : ℝ) * (u0 ^ 3 + 24) ≤ DR * (c ^ 3 + 24) :=
          mul_le_mul hDR_lo (by linarith) (by positivity) (by linarith)
        have h2 : 24 < (17 / 1000 : ℝ) * (u0 ^ 3 + 24) := by { dsimp [u0]; norm_num }; linarith
      have hd_neg : (3 - 3 * DR) / c - 12 * c ^ 2 / (4 * c ^ 3 + 96) < 0 := by
        rw [show (3 - 3 * DR) / c - 12 * c ^ 2 / (4 * c ^ 3 + 96) =
          3 * (24 - DR * (c ^ 3 + 24)) / (c * (c ^ 3 + 24)) by
          field [hc_pos.ne', (by positivity : (0 : ℝ) < 4 * c ^ 3 + 96).ne']]
        exact div_neg_of_neg_of_pos (by linarith) (mul_pos hc_pos (by positivity))
      have hf_lt : fB b < fB a := by
        rcases div_neg_iff.mp (hc_eq ▸ hd_neg) with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      dsimp [gB, fB] at *; unfold log2; have hdiv := div_lt_div_of_pos_right hf_lt log_two_pos
      dsimp [fB] at hdiv; linarith
    intro z1 z2 hz1 hz12; rw [hgB_eq z1 hz1, hgB_eq z2 (le_trans hz1 hz12)]
    exact ⟨hz12.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hgB_strict z1 z2 hz1 h).le,
      fun hlt => hgB_strict z1 z2 hz1 hlt⟩
  let Φ2_ub : ℝ → ℝ := fun z =>
    (1 - 3 * DR) * log2 z - (1 / 2 : ℝ) * log2 (max (curveF z) (curveB z ^ 2))
  have hPhi2_ub_cont : ContinuousOn Φ2_ub (Set.Icc z0 u) := by
    have hz_pos : ∀ z ∈ Set.Icc z0 u, z ≠ 0 := fun z hz => by linarith [hz.1, hz0_gt11]
    have hmax_pos : ∀ z ∈ Set.Icc z0 u, max (curveF z) (curveB z ^ 2) ≠ 0 := fun z _ =>
      ne_of_gt (lt_of_lt_of_le (by dsimp [curveF]; positivity) (le_max_left _ _))
    refine ContinuousOn.sub (continuousOn_const.mul (ContinuousOn.div (continuousOn_id.log hz_pos)
      continuousOn_const fun _ _ => log_two_pos.ne')) (continuousOn_const.mul (ContinuousOn.div
      (ContinuousOn.log (ContinuousOn.max
        (by
          dsimp [curveF]; exact ((continuousOn_const.add (continuousOn_const.div
            (continuousOn_id.pow 2) fun z hz => pow_ne_zero 2 (hz_pos z hz))).div
            continuousOn_const fun _ _ => by norm_num))
        (ContinuousOn.pow
          (by
            dsimp [curveB]; exact (((continuousOn_const.mul continuousOn_id).add
              (continuousOn_const.div (continuousOn_id.pow 2)
                fun z hz => pow_ne_zero 2 (hz_pos z hz))).div
              continuousOn_const fun _ _ => by norm_num)) 2)) hmax_pos)
      continuousOn_const fun _ _ => log_two_pos.ne'))
  obtain ⟨zm, hzm_mem, hzm_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨u, (by linarith : z0 ≤ u), le_rfl⟩ hPhi2_ub_cont
  have hΦ1_le_R1 : ∀ z : ℝ, 1 ≤ z → Φ1 z ≤ R_b T 1 D := fun z hz => by
    let s := 3 * log2 z; have hs_nn : 0 ≤ s := mul_nonneg (by norm_num) (log2_nonneg hz)
    have hz_eq : (2 : ℝ) ^ (s / 3) = z := by
      dsimp [s]; rw [show 3 * log2 z / 3 = log2 z by ring]
      exact two_rpow_log2 (lt_of_lt_of_le zero_lt_one hz)
    have hmem := le_csSup (R_b_obj_bddAbove T 1 hD0) ⟨s, hs_nn, rfl⟩
    rw [hObj1 s hs_nn, hz_eq] at hmem; exact hmem
  have hzm_lt_Phi1 : Φ2_ub zm < Φ1 zm := by
    have hzm_gt11 : 11 < zm := lt_of_lt_of_le hz0_gt11 hzm_mem.1
    have hzm_pos : 0 < zm := by { linarith }; have hF_gt_A2 : curveA zm ^ 2 < curveF zm := by
      dsimp [curveA, curveF]; have hdiff : (1 + 4 / zm ^ 2) / 5 - ((2 + 3 / zm) / 5) ^ 2 =
          (zm - 1) * (zm - 11) / (25 * zm ^ 2) := by field [hzm_pos.ne']
      have : 0 < (zm - 1) * (zm - 11) / (25 * zm ^ 2) :=
        div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      linarith
    have hF_gt_B2 : curveB zm ^ 2 < curveF zm := by
      have hF_ge : curveF u ≤ curveF zm := by dsimp [curveF]; gcongr
      have hB_le : curveB zm ≤ curveB u := by
        dsimp [curveB]; have hdiff : (4 * u + 96 / u ^ 2) / 100 - (4 * zm + 96 / zm ^ 2) / 100 =
            (u - zm) * (4 * u ^ 2 * zm ^ 2 - 96 * (u + zm)) / (100 * u ^ 2 * zm ^ 2) := by
          field [hzm_pos.ne', (by dsimp [u]; norm_num : u ≠ 0)]
        have hpoly : 0 ≤ 4 * u ^ 2 * zm ^ 2 - 96 * (u + zm) := by dsimp [u] at *; nlinarith
        have hnn : 0 ≤ (u - zm) * (4 * u ^ 2 * zm ^ 2 - 96 * (u + zm)) / (100 * u ^ 2 * zm ^ 2) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hzm_mem.2) hpoly) (by positivity)
        linarith
      have hB2_le := pow_le_pow_left₀ (by dsimp [curveB]; positivity) hB_le 2
      have hFu : curveB u ^ 2 < curveF u := by { dsimp [curveB, curveF, u]; norm_num }; linarith
    have hF_gt_half2 : (zm ^ (-(1 / 2 : ℝ))) ^ 2 < curveF zm :=
      lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (hA_ge_half zm (by linarith)) 2) hF_gt_A2
    have hS1_pos : 0 < max (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) := by
      dsimp [curveA]; positivity
    have hS1_sq_lt : max (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) ^ 2 <
        max (curveF zm) (curveB zm ^ 2) := by
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rcases max_choice (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) with h1 | h1 <;> rw [h1]
      · exact hF_gt_half2
      · rcases max_choice (curveA zm) (curveB zm) with h2 | h2 <;> rw [h2]
        · exact hF_gt_A2
        · exact hF_gt_B2
    have hlog_lt : log2 (max (zm ^ (-(1 / 2 : ℝ))) (max (curveA zm) (curveB zm)) ^ 2) <
        log2 (max (curveF zm) (curveB zm ^ 2)) := by
      unfold log2
      exact div_lt_div_of_pos_right (Real.log_lt_log (pow_pos hS1_pos 2) hS1_sq_lt) log_two_pos
    rw [log2_pow_eq hS1_pos 2] at hlog_lt; dsimp [Φ2_ub, Φ1]; linarith
  let M_cap := max (Φ1 z0) (max (Φ2_ub zm) (Φ1 u))
  have hM_lt : M_cap < R_b T 1 D := by
    refine max_lt ?_ (max_lt ?_ ?_)
    · exact lt_of_lt_of_le
        ((hPhi1_left_mono z0 z0' (by linarith) hz0'_gt_z0.le le_rfl).2 hz0'_gt_z0)
        (hΦ1_le_R1 z0' (by linarith))
    · exact lt_of_lt_of_le hzm_lt_Phi1 (hΦ1_le_R1 zm (by linarith [hzm_mem.1]))
    · exact lt_of_lt_of_le ((hPhi1_right_anti u0 u le_rfl hu0_lt_u.le).2 hu0_lt_u)
        (hΦ1_le_R1 u0 (by dsimp [u0]; norm_num))
  have hR2_le_M : R_b T 2 D / 2 ≤ M_cap := by
    rw [div_le_iff₀ (by norm_num)]
    refine csSup_le ⟨0, 0, le_rfl, by unfold C_b; simp [V_b_zero]⟩ ?_; rintro v ⟨s, hs, rfl⟩
    let z := (2 : ℝ) ^ (s / 3); have hz1 : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
    have hstep1 : (C_b T 2 s - s * ((2 : ℕ+) : ℕ) * DR) / 2 ≤ M_cap := by
      by_cases h1 : z ≤ z0
      · have hPhi := (hPhi1_left_mono z z0 hz1 h1 hz0'_gt_z0.le).1
        have := hObj2_le_Phi1 s hs; exact le_trans (le_trans this hPhi) (le_max_left _ _)
      · have hz_gt_z0 : z0 ≤ z := le_of_not_ge h1
        by_cases h2 : z ≤ u
        · have h2ub : (C_b T 2 s - s * ((2 : ℕ+) : ℕ) * DR) / 2 ≤ Φ2_ub z := by
            dsimp [Φ2_ub, z]; have := hCb2_rew s hs; rw [log2_two_rpow, ch05_pnat_two_coe] at *
            linarith
          have hm := hzm_max ⟨hz_gt_z0, h2⟩
          exact le_trans (le_trans h2ub hm) (le_trans (le_max_left _ _) (le_max_right _ _))
        · have hz_ge_u : u ≤ z := le_of_not_ge h2
          have hPhi := (hPhi1_right_anti u z hu0_lt_u.le hz_ge_u).1; have := hObj2_le_Phi1 s hs
          exact le_trans (le_trans this hPhi) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  exact lt_of_le_of_lt hR2_le_M hM_lt

/-- Direct `100 × 30 × 3` binary gap witness (§19.5):
    exact curves `S_1(z) = max(z^(-1/2), A(z), B(z))`, `S_2(z) ≥ max(F(z), B(z)^2)`, and strict
    separation `R_J ≤ R_2/2 < log2 (185/84) < R_C` at `D = 1/3` (plus across `[17/1000, 28/75)`). -/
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
      R_J table100 D hD0 ≤ R_b table100 2 D / 2 ∧ R_b table100 2 D / 2 < R_C table100 D hD0) := by
  have hbin : ∀ x q a, table100.c x q a = 0 ∨ table100.c x q a = 1 := by
    intro x q a; dsimp [table100]; split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  obtain ⟨h1, h2⟩ := separation_100_50_from_curves table100 table100_S1_eq table100_S2_ge
  exact ⟨hbin, table100_S1_eq, table100_S2_ge, h1, h2⟩
end Witness100x30x3
end TwoActionAnd100x30x3
/-! ## Section 4: Two-Price `50 × 18 × 2` Witness & Restricted Minimality (§19.6) -/
section Witness50x18x2

/-- Canonical encoding of the 10 two-element subsets of `Fin 5` (`0..9`). -/
def mark5Pair (u : Fin 10) : Fin 5 × Fin 5 :=
  match u.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (1, 4) | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)
def mark5HasBit (u : Fin 10) (b : Fin 5) : Bool :=
  decide (b = (mark5Pair u).1 ∨ b = (mark5Pair u).2)
private lemma mark5HasBit_sep (u1 u2 : Fin 10) (hne : u1 ≠ u2) :
    ∃ b : Fin 5, mark5HasBit u1 b = true ∧ mark5HasBit u2 b = false := by
  fin_cases u1 <;> fin_cases u2 <;>
    first | exact absurd rfl hne |
      exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩

/-- Question descriptor for the 13 mark questions (`0..12` corresponding to `q = 5..17`). -/
def markQSpec (k : Fin 13) : (Fin 5 × Fin 5) × Option (Fin 5 × Fin 5) :=
  match k.1 with
  | 0 => ((0, 0), some (1, 2)) | 1 => ((0, 1), some (1, 3)) | 2 => ((1, 0), some (2, 2))
  | 3 => ((1, 1), some (2, 3)) | 4 => ((2, 0), some (3, 2)) | 5 => ((2, 1), some (3, 3))
  | 6 => ((3, 0), some (4, 2)) | 7 => ((3, 1), some (4, 3)) | 8 => ((4, 0), some (0, 2))
  | 9 => ((4, 1), some (0, 3)) | 10 => ((0, 4), some (1, 4)) | 11 => ((2, 4), some (3, 4))
  | _ => ((4, 4), none)
private lemma markQSpec_covers (i : Fin 5) (b : Fin 5) :
    ∃ k : Fin 13, (markQSpec k).1 = (i, b) ∨ (markQSpec k).2 = some (i, b) := by
  fin_cases i <;> fin_cases b <;>
    first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ |
      exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ |
      exact ⟨6, by decide⟩ | exact ⟨7, by decide⟩ | exact ⟨8, by decide⟩ |
      exact ⟨9, by decide⟩ | exact ⟨10, by decide⟩ | exact ⟨11, by decide⟩ | exact ⟨12, by decide⟩
private lemma markQSpec_support (k : Fin 13) (i b : Fin 5)
    (h : (markQSpec k).1 = (i, b) ∨ (markQSpec k).2 = some (i, b)) :
    (markQSpec k).1.1 = i ∨
      ∃ j : Fin 5, (markQSpec k).1.1 = j ∧ (markQSpec k).2 = some (i, b) ∧ i.1 = (j.1 + 1) % 5 := by
  fin_cases k <;> fin_cases i <;> fin_cases b <;> simp_all [markQSpec]
private lemma markQSpec_adj_pair (k : Fin 13) :
    ∃ j : Fin 5, ((markQSpec k).1.1 = j) ∧
      (∀ p, (markQSpec k).2 = some p → p.1 = ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by
  fin_cases k <;> simp [markQSpec]
private lemma markQSpec_distinct_groups (k : Fin 13) :
    ∀ p, (markQSpec k).2 = some p → (markQSpec k).1.1 ≠ p.1 := by
  fin_cases k <;> simp [markQSpec]

/-- Two-price `{1/2, 1}` witness table `50 × 18 × 2` of §19.6. -/
def table50 : LossTable where
  X := 50; Q := 18; A := 2; hX := by decide
  hQ := by decide
  hA := by decide
  c x' q' a' :=
    let iu := (finProdEquiv 5 10).symm x'; let i := iu.1; let u := iu.2
    if hq : q'.1 < 5 then
      if (i.1 = q'.1 ∧ a'.1 = 0) ∨ (i.1 = (q'.1 + 1) % 5 ∧ a'.1 = 1) then 1 else 0
    else
      let k : Fin 13 := ⟨q'.1 - 5, by have := q'.2; omega⟩; let sp := markQSpec k
      let bitOpt : Option (Fin 5) :=
        if sp.1.1 = i then some sp.1.2
        else match sp.2 with
          | some p => if p.1 = i then some p.2 else none
          | none => none
      match bitOpt with
      | none => 0
      | some b =>
        if mark5HasBit u b then (if a'.1 = 0 then 1 else 0) else (if a'.1 = 1 then 1 / 2 else 0)
  h_bounds := fun x' q' a' => by
    dsimp; by_cases hq : q'.1 < 5
    · simp only [hq, ↓reduceDIte]; split_ifs <;> norm_num
    · simp only [hq, ↓reduceDIte]; split <;> [norm_num; (split_ifs <;> norm_num)]
  h_row_min := fun x' q' => by
    let iu := (finProdEquiv 5 10).symm x'; let i := iu.1; let u := iu.2; by_cases hq : q'.1 < 5
    · by_cases hij : i.1 = q'.1
      · refine ⟨⟨1, by decide⟩, ?_⟩
        have hne : i.1 ≠ (q'.1 + 1) % 5 := by omega
        dsimp [iu, i] at hne; dsimp; simp [hq, hne]
      · refine ⟨⟨0, by decide⟩, ?_⟩
        dsimp [iu, i] at hij; dsimp; simp [hq, hij]
    · let k : Fin 13 := ⟨q'.1 - 5, by have := q'.2; omega⟩
      let sp := markQSpec k; let bitOpt : Option (Fin 5) :=
        if sp.1.1 = i then some sp.1.2
        else match sp.2 with
          | some p => if p.1 = i then some p.2 else none
          | none => none
      have hbo_eq : (if sp.1.1 = i then some sp.1.2 else match sp.2 with
          | some p => if p.1 = i then some p.2 else none | none => none) = bitOpt := rfl
      cases hopt : bitOpt with
      | none => refine ⟨⟨0, by decide⟩, ?_⟩; dsimp; simp only [hq, ↓reduceDIte, hbo_eq, hopt]
      | some b => by_cases hb : mark5HasBit u b = true
        · refine ⟨⟨1, by decide⟩, ?_⟩; dsimp; simp only [hq, ↓reduceDIte, hbo_eq, hopt]
          dsimp [iu, u] at hb; simp [hb]
        · refine ⟨⟨0, by decide⟩, ?_⟩; dsimp; simp only [hq, ↓reduceDIte, hbo_eq, hopt]
          dsimp [iu, u] at hb; simp [hb]

/-- One-price `{0, 1}` control obtained from `table50` by replacing `1/2 ↦ 1`. -/
private lemma sum_t50_A (f : Fin table50.A → ℝ) :
    (∑ a : Fin table50.A, f a) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  sum_fin_eq_two (rfl : table50.A = 2) f
def table50OnePrice : LossTable where
  X := 50; Q := 18; A := 2; hX := by decide
  hQ := by decide
  hA := by decide
  c x q a := if table50.c x q a = 0 then 0 else 1
  h_bounds := fun _ _ _ => by split_ifs <;> norm_num
  h_row_min := fun x q => by obtain ⟨a, ha⟩ := table50.h_row_min x q; exact ⟨a, by simp [ha]⟩
private lemma table50_mark_row_val (k : Fin 13) (i : Fin 5) (u : Fin 10) (a : Fin 2) :
    let q' : Fin 18 := ⟨k.1 + 5, by omega⟩; let sp := markQSpec k
    table50.c (finProdEquiv 5 10 (i, u)) q' a =
      if sp.1.1 = i then if mark5HasBit u sp.1.2 then (if a.1 = 0 then 1 else 0)
        else (if a.1 = 1 then 1 / 2 else 0)
      else match sp.2 with
        | some p =>
          if p.1 = i then if mark5HasBit u p.2 then (if a.1 = 0 then 1 else 0)
            else (if a.1 = 1 then 1 / 2 else 0)
          else 0
        | none => 0 := by
  intro q' sp; dsimp [table50]
  rw [(finProdEquiv 5 10).symm_apply_apply]; have hnq : ¬ q'.1 < 5 := by dsimp [q']; omega
  have hk_eq : (⟨q'.1 - 5, by have := q'.2; omega⟩ : Fin 13) = k := by ext; dsimp [q']; omega
  simp only [hnq, ↓reduceDIte, hk_eq]; dsimp [sp]; by_cases h1 : (markQSpec k).1.1 = i
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases h2 : (markQSpec k).2 with
    | none => simp
    | some p => by_cases hp : p.1 = i <;> simp [hp]
private lemma table50_edge_sep (i : Fin 5) (u1 u2 : Fin 10)
    (l : Fin 50 → ℝ) (hl : IsUpperVector table50 1 (fun w => l ⟨(w 0).1, (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 10 (i, u1)) +
      l (finProdEquiv 5 10 (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩, u2)) := by
  let i1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩
  let wa : Fin table50.X := finProdEquiv 5 10 (i, u1)
  let wb : Fin table50.X := finProdEquiv 5 10 (i1, u2)
  have hne_i : i ≠ i1 := fun h => by have := Fin.ext_iff.mp h; dsimp [i1] at this; omega
  have hne_w : wa ≠ wb := fun h =>
    hne_i (Prod.ext_iff.mp ((finProdEquiv 5 10).injective (Fin.ext (congrArg Fin.val h)))).1
  let q : Fin table50.Q := ⟨i.1, by have hQ50 : table50.Q = 18 := rfl; rw [hQ50]; omega⟩
  have hlb := one_letter_two_point_lb table50 wa wb hne_w (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) q _ hl fun act => by
    have hq5 : q.1 < 5 := i.2; have hnq : q.1 ≠ (q.1 + 1) % 5 := by dsimp [q]; omega
    have hca : table50.c wa q act = if act.1 = 0 then 1 else 0 := by
      change table50.c (finProdEquiv 5 10 (i, u1)) q act = _
      dsimp [table50]; rw [(finProdEquiv 5 10).symm_apply_apply]
      simp [hq5, show i.1 = q.1 from rfl, hnq.symm]
    have hcb : table50.c wb q act = if act.1 = 1 then 1 else 0 := by
      change table50.c (finProdEquiv 5 10 (i1, u2)) q act = _
      dsimp [table50]; rw [(finProdEquiv 5 10).symm_apply_apply]
      simp [hq5, show i1.1 = (q.1 + 1) % 5 from rfl, hnq.symm]
    rw [hca, hcb]; fin_cases act <;> norm_num
  dsimp [wa, wb] at hlb; linarith
private lemma table50_mark_sep (i : Fin 5) (u1 u2 : Fin 10) (hne : u1 ≠ u2)
    (l : Fin 50 → ℝ) (hl : IsUpperVector table50 1 (fun w => l ⟨(w 0).1, (w 0).2⟩)) :
    1 ≤ l (finProdEquiv 5 10 (i, u1)) + 2 * l (finProdEquiv 5 10 (i, u2)) := by
  obtain ⟨b, hb1, hb2⟩ := mark5HasBit_sep u1 u2 hne; obtain ⟨k, hk⟩ := markQSpec_covers i b
  let q : Fin 18 := ⟨k.1 + 5, by omega⟩
  let qT : Fin table50.Q := ⟨k.1 + 5, by have hQ50 : table50.Q = 18 := rfl; rw [hQ50]; omega⟩
  let wa : Fin table50.X := finProdEquiv 5 10 (i, u1)
  let wb : Fin table50.X := finProdEquiv 5 10 (i, u2)
  have hne_w : wa ≠ wb := fun h =>
    hne (Prod.ext_iff.mp ((finProdEquiv 5 10).injective (Fin.ext (congrArg Fin.val h)))).2
  have hca : ∀ a : Fin table50.A, table50.c wa qT a = if a.1 = 0 then 1 else 0 := fun a => by
    let a2 : Fin 2 := ⟨a.1, a.2⟩
    change table50.c (finProdEquiv 5 10 (i, u1)) q a2 = if a2.1 = 0 then 1 else 0
    rw [table50_mark_row_val]; rcases hk with hk1 | hk2
    · simp [congrArg Prod.fst hk1, congrArg Prod.snd hk1, hb1]
    · have hne1 : (markQSpec k).1.1 ≠ i := fun h =>
        markQSpec_distinct_groups k (i, b) hk2 (by rw [h])
      simp [hne1, hk2, hb1]
  have hcb : ∀ a : Fin table50.A, table50.c wb qT a = if a.1 = 1 then 1 / 2 else 0 := fun a => by
    let a2 : Fin 2 := ⟨a.1, a.2⟩
    change table50.c (finProdEquiv 5 10 (i, u2)) q a2 = if a2.1 = 1 then 1 / 2 else 0
    rw [table50_mark_row_val]; rcases hk with hk1 | hk2
    · simp [congrArg Prod.fst hk1, congrArg Prod.snd hk1, hb2]
    · have hne1 : (markQSpec k).1.1 ≠ i := fun h =>
        markQSpec_distinct_groups k (i, b) hk2 (by rw [h])
      simp [hne1, hk2, hb2]
  have hlb := one_letter_two_point_lb table50 wa wb hne_w (1 / 3) (2 / 3) (1 / 3)
    (by norm_num) (by norm_num) (by norm_num) qT _ hl fun act => by
    rw [hca act, hcb act]; fin_cases act <;> norm_num
  dsimp [wa, wb] at hlb; linarith
private def table50_q_supp (q : Fin 18) : Fin 5 × Option Fin 5 :=
  if hq : q.1 < 5 then (⟨q.1, hq⟩, some ⟨(q.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩)
  else let km : Fin 13 := ⟨q.1 - 5, by have := q.2; omega⟩
       ((markQSpec km).1.1, ((markQSpec km).2).map Prod.fst)
private lemma table50_mark_s13_ub (q' : Fin table50.Q) (u' : Fin table50.X)
    (hnq : ¬ q'.1 < 5) :
    let iu := (finProdEquiv 5 10).symm u'; let jq := (table50_q_supp q').1.1
    ∑ a : Fin table50.A, (if a.1 = 0 then (1 / 3 : ℝ) else 2 / 3) * (table50.c u' q' a : ℝ) ≤
      if iu.1.1 = jq ∨ iu.1.1 = (jq + 1) % 5 then (1 / 3 : ℝ) else 0 := by
  let iu := (finProdEquiv 5 10).symm u'; have hq18 : q'.1 < 18 := q'.2
  let km : Fin 13 := ⟨q'.1 - 5, by omega⟩
  have hq_eq : (⟨q'.1, hq18⟩ : Fin 18) = ⟨km.1 + 5, by omega⟩ := by ext; dsimp [km]; omega
  have hj : (table50_q_supp q').1 = (markQSpec km).1.1 ∧
      ∀ p, (markQSpec km).2 = some p → p.1.1 = ((table50_q_supp q').1.1 + 1) % 5 := by
    dsimp [table50_q_supp]; simp only [hnq, ↓reduceDIte]
    obtain ⟨j, hj1, hj2⟩ := markQSpec_adj_pair km
    exact ⟨rfl, fun p hp => by rw [hj1]; exact congrArg Fin.val (hj2 p hp)⟩
  have hrow : ∀ a : Fin 2, table50.c u' q' ⟨a.1, a.2⟩ =
      table50.c (finProdEquiv 5 10 iu) ⟨km.1 + 5, by omega⟩ a := fun a => by
    change table50.c u' (⟨q'.1, hq18⟩ : Fin 18) a = _
    rw [hq_eq]; congr 1; exact ((finProdEquiv 5 10).apply_symm_apply u').symm
  rw [sum_t50_A]; have hrow0 := hrow ⟨0, by decide⟩; have hrow1 := hrow ⟨1, by decide⟩
  rw [table50_mark_row_val] at hrow0 hrow1
  change (1 / 3 : ℝ) * (table50.c u' q' ⟨0, _⟩ : ℝ) +
    (2 / 3 : ℝ) * (table50.c u' q' ⟨1, _⟩ : ℝ) ≤ _
  rw [hrow0, hrow1]
  by_cases h1 : (markQSpec km).1.1 = iu.1
  · have hi_eq : iu.1.1 = (table50_q_supp q').1.1 := by rw [← h1, hj.1]
    by_cases hb : mark5HasBit iu.2 (markQSpec km).1.2 = true <;>
      simp [h1, hi_eq, hb] <;> norm_num
  · cases h2 : (markQSpec km).2 with
    | none => simp [h1, h2]; split_ifs <;> norm_num
    | some p => by_cases hp : p.1 = iu.1
      · have hi_eq : iu.1.1 = ((table50_q_supp q').1.1 + 1) % 5 := by rw [← hp]; exact hj.2 p h2
        by_cases hb : mark5HasBit iu.2 p.2 = true <;>
          simp [h1, h2, hp, hi_eq, hb] <;> norm_num
      · simp [h1, h2, hp]; split_ifs <;> norm_num
lemma table50_S1_eq (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    z * V_b table50 1 s = max (z ^ (-(1 / 2 : ℝ))) (max (curveA z) (curveB z)) := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith)
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz; apply le_antisymm
  · refine five_cycle_Vb1_le_of_group table50 10 (by decide) rfl hs
      (fun i a b l0 hl0 => table50_edge_sep i a b l0 hl0) ?_
    intro l0 hl0_nn hl0 i hi; dsimp only
    let uMin := Finset.univ.inf' (fin_univ_nonempty (by decide : 0 < 10))
      (fun u : Fin 10 => l0 (finProdEquiv 5 10 (i, u)))
    have hmin_le : uMin ≤ 1 / 3 := hi
    obtain ⟨u0, _, hu0_eq⟩ := Finset.exists_mem_eq_inf'
      (fin_univ_nonempty (by decide : 0 < 10)) (fun u : Fin 10 => l0 (finProdEquiv 5 10 (i, u)))
    have hu0_m : l0 (finProdEquiv 5 10 (i, u0)) = uMin := hu0_eq.symm
    have hu0_nn : 0 ≤ uMin := by rw [← hu0_m]; exact hl0_nn _
    let S_er := (Finset.univ : Finset (Fin 10)).erase u0; have hcard_er : S_er.card = 9 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_fin]
    have hsum_er : ∑ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 10 (i, u))) ≤
        9 * z ^ (-2 + 6 * uMin) := by
      have hterm : ∀ u ∈ S_er, z ^ (1 - 3 * l0 (finProdEquiv 5 10 (i, u))) ≤
          z ^ (-2 + 6 * uMin) := fun u hu => by
        have hsep := table50_mark_sep i u u0 (Finset.mem_erase.mp hu).1 l0 hl0
        rw [hu0_m] at hsep; exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)
      simpa [Finset.sum_const, hcard_er, nsmul_eq_mul] using Finset.sum_le_sum hterm
    have hgrp : (∑ u : Fin 10, z ^ (1 - 3 * l0 (finProdEquiv 5 10 (i, u)))) / 10 ≤
        (z ^ (1 - 3 * uMin) + 9 * z ^ (-2 + 6 * uMin)) / 10 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0), hu0_m]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hb0 := rpow_curveB0_le hz hu0_nn hmin_le
    have hB0_le : curveB0 z ≤ max 1 (curveB0 z) := le_max_right _ _
    have h1m : 0 ≤ 1 - 3 * uMin := by linarith
    nlinarith
  · -- Lower bounds via explicit 1-letter upper vector families for `table50`
    have hV_half : z ^ (-(1 / 2 : ℝ)) ≤ z * V_b table50 1 s := by
      let lHalf : Fin 1 → Word table50.X (1 : ℕ+).1 → ℝ := fun _ _ => 1 / 2
      have hlHalf : IsUpperVector table50 1 (lHalf 0) := by
        refine (upperVector_duality table50 1 (lHalf 0)).mpr
          ⟨fun _ => by norm_num, fun _ => by norm_num [ch05_pnat_one_val], ?_⟩
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · by_cases hq : (q 0).1 < 5
          · exact ⟨fun _ => 1 / 2, fun _ => by norm_num, by rw [sum_t50_A]; norm_num⟩
          · exact ⟨fun a => if a.1 = 0 then 1 / 3 else 2 / 3,
              fun a => by fin_cases a <;> norm_num, by rw [sum_t50_A]; norm_num⟩
        · rw [ch05_fin_sum_pnat_one]
          let iu := (finProdEquiv 5 10).symm (w 0); dsimp [lHalf]
          have hQ50 : table50.Q = 18 := rfl
          have hq18 : (q 0).1 < 18 := by rw [← hQ50]; exact (q 0).2
          by_cases hq : (q 0).1 < 5
          · simp only [hq, ↓reduceDIte]; rw [sum_t50_A]
            dsimp [table50]; simp only [hq, ↓reduceDIte]
            have h0v : (⟨0, by decide⟩ : Fin table50.A).1 = 0 := rfl
            have h1v : (⟨1, by decide⟩ : Fin table50.A).1 = 1 := rfl
            have hne : (q 0).1 ≠ ((q 0).1 + 1) % 5 := by omega
            dsimp [iu]; simp only [h0v, h1v]
            by_cases h1 : ((finProdEquiv 5 10).symm (w 0)).1.1 = (q 0).1
            · have h2 : ((finProdEquiv 5 10).symm (w 0)).1.1 ≠ ((q 0).1 + 1) % 5 :=
                h1.symm ▸ hne
              simp [h1, h2]; norm_num
            · by_cases h2 : ((finProdEquiv 5 10).symm (w 0)).1.1 = ((q 0).1 + 1) % 5
              · simp [h1, h2]; norm_num
              · simp [h1, h2]
          · simp only [hq, ↓reduceDIte]
            refine le_trans (table50_mark_s13_ub (q 0) (w 0) hq) ?_; split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table50 1 hs Nat.one_pos lHalf
        (fun _ => hlHalf) ((2 : ℝ) ^ (-s * (1 / 2 : ℝ))) (fun _ => by simp [lHalf])
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      exact le_trans (le_of_eq (z_mul_neg_s_half s).symm) hmul
    have hV_A : curveA z ≤ z * V_b table50 1 s := by
      let lA : Fin 5 → Word table50.X (1 : ℕ+).1 → ℝ := fun k w =>
        let i := ((finProdEquiv 5 10).symm (w 0)).1.1
        if i = k.1 ∨ i = (k.1 + 2) % 5 then 1 / 3 else 2 / 3
      have hlA : ∀ k, IsUpperVector table50 1 (lA k) := by
        intro k; refine (upperVector_duality table50 1 (lA k)).mpr
          ⟨fun _ => by dsimp [lA]; split_ifs <;> norm_num,
           fun _ => by dsimp [lA]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · by_cases hq : (q 0).1 < 5
          · by_cases h1 : ((q 0).1 + 1) % 5 = k.1 ∨ ((q 0).1 + 1) % 5 = (k.1 + 2) % 5
            · exact ⟨fun a => if a.1 = 0 then 2 / 3 else 1 / 3,
                fun a => by fin_cases a <;> norm_num, by rw [sum_t50_A]; norm_num⟩
            · exact ⟨fun a => if a.1 = 0 then 1 / 3 else 2 / 3,
                fun a => by fin_cases a <;> norm_num, by rw [sum_t50_A]; norm_num⟩
          · exact ⟨fun a => if a.1 = 0 then 1 / 3 else 2 / 3,
              fun a => by fin_cases a <;> norm_num, by rw [sum_t50_A]; norm_num⟩
        · rw [ch05_fin_sum_pnat_one]
          let iu := (finProdEquiv 5 10).symm (w 0); dsimp [lA]
          have hQ50 : table50.Q = 18 := rfl
          have hq18 : (q 0).1 < 18 := by rw [← hQ50]; exact (q 0).2
          by_cases hq : (q 0).1 < 5
          · simp only [hq, ↓reduceDIte]; rw [sum_t50_A]
            dsimp [table50]; simp only [hq, ↓reduceDIte]
            have h0v : (⟨0, by decide⟩ : Fin table50.A).1 = 0 := rfl
            have h1v : (⟨1, by decide⟩ : Fin table50.A).1 = 1 := rfl
            have hne_q : (q 0).1 ≠ ((q 0).1 + 1) % 5 := by omega
            simp only [h0v, h1v]
            by_cases hj0 : iu.1.1 = (q 0).1
            · have hj1 : iu.1.1 ≠ ((q 0).1 + 1) % 5 := hj0.symm ▸ hne_q
              dsimp [iu] at hj0 hj1
              by_cases hc : ((q 0).1 + 1) % 5 = k.1 ∨ ((q 0).1 + 1) % 5 = (k.1 + 2) % 5
              · simp [iu, hj0, hj1, hc]; norm_num
              · simp [iu, hj0, hj1, hc]; norm_num
            · by_cases hj1 : iu.1.1 = ((q 0).1 + 1) % 5
              · dsimp [iu] at hj0 hj1
                by_cases hc : ((q 0).1 + 1) % 5 = k.1 ∨ ((q 0).1 + 1) % 5 = (k.1 + 2) % 5
                · simp [iu, hj0, hj1, hc]; norm_num
                · simp [iu, hj0, hj1, hc]; norm_num
              · dsimp [iu] at hj0 hj1; simp [iu, hj0, hj1]
          · simp only [hq, ↓reduceDIte]
            refine le_trans (table50_mark_s13_ub (q 0) (w 0) hq) ?_; split_ifs <;> norm_num
      have hVb := V_b_ge_avg_of_upperVectors table50 1 hs (by decide) lA hlA
        ((2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ))) / 5) (fun w => by
          obtain ⟨i, hi⟩ : ∃ i : Fin 5, ((finProdEquiv 5 10).symm (w 0)).1 = i := ⟨_, rfl⟩
          have hfin : ∑ k : Fin 5, (2 : ℝ) ^ (-s * lA k w) =
              2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) := by
            dsimp [lA]; rw [hi]; fin_cases i <;> simp [Fin.sum_univ_five] <;> ring
          rw [hfin]; norm_num)
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      rw [show z * ((2 * (2 : ℝ) ^ (-s * (1 / 3 : ℝ)) + 3 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ))) / 5) =
        (2 * (z * (2 : ℝ) ^ (-s * (1 / 3 : ℝ))) +
          3 * (z * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)))) / 5 by ring,
        z_mul_neg_s_13 s, z_mul_neg_s_23 s] at hmul
      refine le_trans (le_of_eq ?_) hmul; dsimp [curveA]; ring
    have hV_B : curveB z ≤ z * V_b table50 1 s := by
      let lB : Fin 50 → Word table50.X (1 : ℕ+).1 → ℝ := fun ku w =>
        let pku := (finProdEquiv 5 10).symm ku; let iu := (finProdEquiv 5 10).symm (w 0)
        if (iu.1.1 = pku.1.1 ∨ iu.1.1 = (pku.1.1 + 2) % 5) ∧ iu.2 = pku.2 then 0 else 1
      have hlB : ∀ ku, IsUpperVector table50 1 (lB ku) := by
        intro ku; refine (upperVector_duality table50 1 (lB ku)).mpr
          ⟨fun _ => by dsimp [lB]; split_ifs <;> norm_num,
           fun _ => by dsimp [lB]; split_ifs <;> norm_num [ch05_pnat_one_val], ?_⟩
        let pku := (finProdEquiv 5 10).symm ku; let k := pku.1.1
        let u0 := pku.2; refine ⟨fun q _ => ?_, fun w q => ?_⟩
        · by_cases hq : (q 0).1 < 5
          · by_cases h1 : ((q 0).1 + 1) % 5 = k ∨ ((q 0).1 + 1) % 5 = (k + 2) % 5
            · exact diracSimplex table50.hA ⟨0, by decide⟩
            · exact diracSimplex table50.hA ⟨1, by decide⟩
          · have hQ50 : table50.Q = 18 := rfl
            let km : Fin 13 := ⟨(q 0).1 - 5, by rw [← hQ50]; have := (q 0).2; omega⟩
            let sp := markQSpec km
            let bit : Fin 5 := if sp.1.1.1 = k ∨ sp.1.1.1 = (k + 2) % 5 then sp.1.2
              else match sp.2 with | some p => p.2 | none => 0
            if mark5HasBit u0 bit then exact diracSimplex table50.hA ⟨1, by decide⟩
            else exact diracSimplex table50.hA ⟨0, by decide⟩
        · rw [ch05_fin_sum_pnat_one]
          let iu := (finProdEquiv 5 10).symm (w 0); dsimp [lB]
          have hQ50 : table50.Q = 18 := rfl
          have hq18 : (q 0).1 < 18 := by rw [← hQ50]; exact (q 0).2
          by_cases hprot : (iu.1.1 = k ∨ iu.1.1 = (k + 2) % 5) ∧ iu.2 = u0
          · have hprot' := hprot; dsimp [iu] at hprot'; simp only [hprot', ↓reduceIte]
            by_cases hq : (q 0).1 < 5
            · simp only [hq, ↓reduceDIte]
              dsimp [table50]; simp only [hq, ↓reduceDIte]; have hk5 := pku.1.2
              have hq5 : (q 0).1 < 5 := hq
              have hne_pair : ¬ ((q 0).1 = k ∨ (q 0).1 = (k + 2) % 5) ∨
                  ¬ (((q 0).1 + 1) % 5 = k ∨ ((q 0).1 + 1) % 5 = (k + 2) % 5) := by omega
              by_cases h1 : ((q 0).1 + 1) % 5 = k ∨ ((q 0).1 + 1) % 5 = (k + 2) % 5
              · simp only [h1, ↓reduceDIte, diracSimplex]
                have hne_j : iu.1.1 ≠ (q 0).1 := fun h => by
                  rcases hne_pair with hn | hn
                  · exact hn (h ▸ hprot.1)
                  · exact hn h1
                dsimp [iu] at hne_j; simp [hne_j]
              · simp only [h1, ↓reduceDIte, diracSimplex]
                have hne_j1 : iu.1.1 ≠ ((q 0).1 + 1) % 5 := fun h => h1 (h ▸ hprot.1)
                dsimp [iu] at hne_j1; simp [hne_j1]
            · simp only [hq, ↓reduceDIte]; rw [sum_t50_A]
              let km : Fin 13 := ⟨(q 0).1 - 5, by omega⟩; let sp := markQSpec km
              let bit : Fin 5 := if sp.1.1.1 = k ∨ sp.1.1.1 = (k + 2) % 5 then sp.1.2
                else match sp.2 with | some p => p.2 | none => 0
              have hq_eq : (⟨(q 0).1, hq18⟩ : Fin 18) = ⟨km.1 + 5, by omega⟩ := by
                ext; dsimp [km]; omega
              have hrow : ∀ a : Fin 2, table50.c (w 0) (q 0) ⟨a.1, a.2⟩ =
                  table50.c (finProdEquiv 5 10 iu) ⟨km.1 + 5, by omega⟩ a := fun a => by
                change table50.c (w 0) (⟨(q 0).1, hq18⟩ : Fin 18) a = _
                rw [hq_eq]; congr 1; exact ((finProdEquiv 5 10).apply_symm_apply (w 0)).symm
              have hrow0 := hrow ⟨0, by decide⟩; have hrow1 := hrow ⟨1, by decide⟩
              rw [table50_mark_row_val] at hrow0 hrow1; have h_zero : ∀ b0 : Fin 5, (bit = b0) →
                  (if mark5HasBit u0 bit then diracSimplex table50.hA ⟨1, by decide⟩
                    else diracSimplex table50.hA ⟨0, by decide⟩).probs ⟨0, by rw [hA50]; omega⟩ *
                    ((if mark5HasBit iu.2 b0 then (1 : ℚ) else 0) : ℝ) +
                  (if mark5HasBit u0 bit then diracSimplex table50.hA ⟨1, by decide⟩
                    else diracSimplex table50.hA ⟨0, by decide⟩).probs ⟨1, by rw [hA50]; omega⟩ *
                    ((if mark5HasBit iu.2 b0 then (0 : ℚ) else 1 / 2) : ℝ) = 0 := by
                intro b0 hb0; rw [← hb0, hprot.2]
                by_cases hm : mark5HasBit u0 bit = true <;> simp [hm, diracSimplex]
              change _ * (table50.c (w 0) (q 0) ⟨0, _⟩ : ℝ) +
                _ * (table50.c (w 0) (q 0) ⟨1, _⟩ : ℝ) ≤ _
              rw [hrow0, hrow1]
              by_cases h1 : (markQSpec km).1.1 = iu.1
              · have hsp1 : sp.1.1.1 = k ∨ sp.1.1.1 = (k + 2) % 5 := by
                  dsimp [sp]; rw [h1]; exact hprot.1
                have hbit_eq : bit = (markQSpec km).1.2 := by dsimp [bit, sp]; simp [hsp1]
                simp only [h1, ↓reduceIte]; exact h_zero _ hbit_eq
              · simp only [h1, ↓reduceIte]
                cases h2 : (markQSpec km).2 with
                | none => simp
                | some p => by_cases hp : p.1 = iu.1
                  · simp only [hp, ↓reduceIte]
                    have hnot1 : ¬ (sp.1.1.1 = k ∨ sp.1.1.1 = (k + 2) % 5) := by
                      obtain ⟨j, hj1, hj2⟩ := markQSpec_adj_pair km
                      have hp1 : p.1 = ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := hj2 p h2
                      have hk5 := pku.1.2; have hj5 := j.2
                      have hi_eq : iu.1.1 = (j.1 + 1) % 5 := by
                        rw [← hp]; exact congrArg Fin.val hp1
                      have hsp_eq : sp.1.1.1 = j.1 := hj1
                      rw [hsp_eq]; have := hprot.1; rw [hi_eq] at this; omega
                    have hbit_eq : bit = p.2 := by dsimp [bit, sp]; simp [hnot1, h2]
                    exact h_zero _ hbit_eq
                  · simp [hp]
          · have hprot' := hprot; dsimp [iu] at hprot'; simp only [hprot', ↓reduceIte]
            calc ∑ a : Fin 2, _ ≤ ∑ a : Fin 2, _ * (1 : ℝ) :=
                  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                    (by exact_mod_cast (table50.h_bounds _ _ a).2)
                    (by
                      by_cases h : (q 0).1 < 5
                      · simp only [h, ↓reduceDIte]; split_ifs <;> simp [diracSimplex]
                      · simp only [h, ↓reduceDIte]; split_ifs <;> simp [diracSimplex]))
              _ = 1 := by
                  by_cases h : (q 0).1 < 5
                  · simp only [h, ↓reduceDIte]; split_ifs <;> simp [diracSimplex]
                  · simp only [h, ↓reduceDIte]; split_ifs <;> simp [diracSimplex]
      have hVb := V_b_ge_avg_of_upperVectors table50 1 hs (by decide : 0 < 50) lB hlB
        ((2 * (1 : ℝ) + 48 * (2 : ℝ) ^ (-s)) / 50) (fun w => by
          let iu := (finProdEquiv 5 10).symm (w 0)
          have hcard_prot : (Finset.univ.filter (fun ku : Fin 50 =>
              let pku := (finProdEquiv 5 10).symm ku
              (iu.1.1 = pku.1.1 ∨ iu.1.1 = (pku.1.1 + 2) % 5) ∧ iu.2 = pku.2)).card = 2 := by
            let eP := (finProdEquiv 5 10).symm
            have hbi : (Finset.univ.filter (fun ku : Fin 50 =>
                (iu.1.1 = (eP ku).1.1 ∨ iu.1.1 = ((eP ku).1.1 + 2) % 5) ∧ iu.2 = (eP ku).2)).card =
                (Finset.univ.filter (fun k : Fin 5 =>
                  iu.1.1 = k.1 ∨ iu.1.1 = (k.1 + 2) % 5)).card := by
              refine Finset.card_bij (fun ku _ => (eP ku).1) (fun ku hku => ?_)
                (fun a b ha hb hab => ?_) (fun k hk => ?_)
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hku ⊢; exact hku.1
              · have ha' := (Finset.mem_filter.mp ha).2.2
                have hb' := (Finset.mem_filter.mp hb).2.2
                exact eP.injective (Prod.ext hab (ha'.symm.trans hb'))
              · refine ⟨eP.symm (k, iu.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                  simpa [eP] using ⟨hk, rfl⟩
                · simp [eP]
            rw [hbi, fin5_gap2_filter_card iu.1]
          have hsum_eq : ∑ ku : Fin 50, (2 : ℝ) ^ (-s * lB ku w) =
              2 * (1 : ℝ) + 48 * (2 : ℝ) ^ (-s) := by
            let P_f : Fin 50 → Prop := fun ku => (iu.1.1 = ((finProdEquiv 5 10).symm ku).1.1 ∨
                iu.1.1 = (((finProdEquiv 5 10).symm ku).1.1 + 2) % 5) ∧
              iu.2 = ((finProdEquiv 5 10).symm ku).2
            simpa [lB, P_f] using sum_rpow_two_step P_f s 2 48 hcard_prot (by decide)
          rw [hsum_eq]; norm_num)
      have hmul := mul_le_mul_of_nonneg_left hVb hz_pos.le
      rw [show z * ((2 * (1 : ℝ) + 48 * (2 : ℝ) ^ (-s)) / 50) =
        (2 * z + 48 * (z * (2 : ℝ) ^ (-s))) / 50 by ring, z_mul_neg_s s] at hmul
      refine le_trans (le_of_eq ?_) hmul; dsimp [curveB]; ring
    exact max_le hV_half (max_le hV_A hV_B)
lemma table50_S2_ge (s : ℝ) (hs : 0 ≤ s) : let z := (2 : ℝ) ^ (s / 3)
    max (curveF z) (curveB z ^ 2) ≤ z ^ 2 * V_b table50 2 s := by
  intro z; have hz : 1 ≤ z := Real.one_le_rpow (by norm_num) (by linarith); refine max_le ?_ ?_
  · let lF : Fin 5 → Word table50.X (2 : ℕ+).1 → ℝ := fun k w =>
      let i0 := ((finProdEquiv 5 10).symm (w 0)).1.1; let i1 := ((finProdEquiv 5 10).symm (w 1)).1.1
      if i1 = (2 * i0 + k.1) % 5 then 2 / 3 else 4 / 3
    have hlF : ∀ k, IsUpperVector table50 2 (lF k) := by
      have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [ch05_pnat_two_val, Nat.cast_two]
      intro k; refine (upperVector_duality table50 2 (lF k)).mpr
        ⟨fun _ => by dsimp [lF]; split_ifs <;> norm_num,
         fun _ => by dsimp [lF]; split_ifs <;> norm_num [h2_eq], ?_⟩
      let s13 : Simplex table50.A table50.hA :=
        ⟨fun a => if a.1 = 0 then 1 / 3 else 2 / 3,
        fun a => by fin_cases a <;> norm_num, by rw [sum_t50_A]; norm_num⟩
      let s23 : Simplex table50.A table50.hA :=
        ⟨fun a => if a.1 = 0 then 2 / 3 else 1 / 3,
        fun a => by fin_cases a <;> norm_num, by rw [sum_t50_A]; norm_num⟩
      let dec : JDecoder table50 2 := fun q coord =>
        let j0 := (table50_q_supp (q 0)).1.1; let j1 := (table50_q_supp (q 1)).1.1
        if coord.1 = 0 then
          if (q 0).1 < 5 then
            if (2 * ((j0 + 1) % 5) + k.1) % 5 = j1 ∨
               (2 * ((j0 + 1) % 5) + k.1) % 5 = (j1 + 1) % 5 then s23 else s13
          else s13
        else
          if (q 1).1 < 5 then
            if (j1 + 1) % 5 = (2 * j0 + k.1) % 5 ∨
               (j1 + 1) % 5 = (2 * ((j0 + 1) % 5) + k.1) % 5 then s23 else s13
          else s13
      refine ⟨dec, fun u q => ?_⟩; rw [ch05_fin_sum_pnat_two]
      let iu0 := (finProdEquiv 5 10).symm (u 0); let iu1 := (finProdEquiv 5 10).symm (u 1)
      have hstep0 : ∑ a : Fin 2, (dec q 0).probs a * (table50.c (u 0) (q 0) a : ℝ) ≤
          let j0 := (table50_q_supp (q 0)).1.1; let j1 := (table50_q_supp (q 1)).1.1
          if iu0.1.1 = j0 ∨ iu0.1.1 = (j0 + 1) % 5 then
            if (q 0).1 < 5 then
              if (iu0.1.1 = (j0 + 1) % 5) ↔
                 ((2 * ((j0 + 1) % 5) + k.1) % 5 = j1 ∨
                  (2 * ((j0 + 1) % 5) + k.1) % 5 = (j1 + 1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        by_cases hq : (q 0).1 < 5
        · dsimp [dec, s13, s23, table50]; simp only [hq, ↓reduceIte, ↓reduceDIte]
          have hq_j0 : (table50_q_supp (q 0)).1.1 = (q 0).1 := by
            dsimp [table50_q_supp]; simp [hq]
          rw [hq_j0, Fin.sum_univ_two]
          by_cases hc : (2 * (((q 0).1 + 1) % 5) + k.1) % 5 = (table50_q_supp (q 1)).1.1 ∨
              (2 * (((q 0).1 + 1) % 5) + k.1) % 5 = ((table50_q_supp (q 1)).1.1 + 1) % 5
          · have he := five_cycle_edge_simplex_le iu0.1 ⟨(q 0).1, hq⟩ true
            dsimp only [iu0] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu0.1 ⟨(q 0).1, hq⟩ false
            dsimp only [iu0] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
        · dsimp [dec, s13]; simp only [hq, ↓reduceIte]
          change ∑ a : Fin table50.A, (if a.1 = 0 then (1 / 3 : ℝ) else 2 / 3) *
            (table50.c (u 0) (q 0) a : ℝ) ≤ _
          exact table50_mark_s13_ub (q 0) (u 0) hq
      have hstep1 : ∑ a : Fin 2, (dec q 1).probs a * (table50.c (u 1) (q 1) a : ℝ) ≤
          let j0 := (table50_q_supp (q 0)).1.1; let j1 := (table50_q_supp (q 1)).1.1
          if iu1.1.1 = j1 ∨ iu1.1.1 = (j1 + 1) % 5 then
            if (q 1).1 < 5 then
              if (iu1.1.1 = (j1 + 1) % 5) ↔
                 ((j1 + 1) % 5 = (2 * j0 + k.1) % 5 ∨ (j1 + 1) % 5 = (2 * ((j0 + 1) % 5) + k.1) % 5)
              then (1 / 3 : ℝ) else (2 / 3 : ℝ)
            else 1 / 3
          else 0 := by
        by_cases hq : (q 1).1 < 5
        · dsimp [dec, s13, s23, table50]; simp only [hq, ↓reduceIte, ↓reduceDIte]
          have hq_j1 : (table50_q_supp (q 1)).1.1 = (q 1).1 := by
            dsimp [table50_q_supp]; simp [hq]
          rw [hq_j1, Fin.sum_univ_two]
          by_cases hc : ((q 1).1 + 1) % 5 = (2 * (table50_q_supp (q 0)).1.1 + k.1) % 5 ∨
              ((q 1).1 + 1) % 5 = (2 * (((q 0).1 + 1) % 5) + k.1) % 5
          · have he := five_cycle_edge_simplex_le iu1.1 ⟨(q 1).1, hq⟩ true
            dsimp only [iu1] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
          · have he := five_cycle_edge_simplex_le iu1.1 ⟨(q 1).1, hq⟩ false
            dsimp only [iu1] at he ⊢; simpa [hc, apply_ite (Rat.cast (K := ℝ))] using he
        · dsimp [dec, s13]; simp only [hq, ↓reduceIte]
          change ∑ a : Fin table50.A, (if a.1 = 0 then (1 / 3 : ℝ) else 2 / 3) *
            (table50.c (u 1) (q 1) a : ℝ) ≤ _
          exact table50_mark_s13_ub (q 1) (u 1) hq
      dsimp [lF]; refine le_trans (add_le_add hstep0 hstep1) ?_
      simpa [iu0, iu1, decide_eq_true_eq] using lF_five_cycle_step_le k (table50_q_supp (q 0)).1
        (table50_q_supp (q 1)).1 iu0.1 iu1.1 (decide ((q 0).1 < 5)) (decide ((q 1).1 < 5))
    have hVb := V_b_ge_avg_of_upperVectors table50 2 hs (by decide : 0 < 5) lF hlF
      (((2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ))) / 5) (fun u => by
        obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 5, ((finProdEquiv 5 10).symm (u 0)).1 = i0 := ⟨_, rfl⟩
        obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 5, ((finProdEquiv 5 10).symm (u 1)).1 = i1 := ⟨_, rfl⟩
        have hsum : ∑ k : Fin 5, (2 : ℝ) ^ (-s * lF k u) =
            (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)) := by
          dsimp [lF]; rw [hi0, hi1]; fin_cases i0 <;> fin_cases i1 <;>
            simp [Fin.sum_univ_five] <;> ring
        rw [hsum]; norm_num)
    have hmul := mul_le_mul_of_nonneg_left hVb (sq_nonneg z)
    rw [show z ^ 2 * (((2 : ℝ) ^ (-s * (2 / 3 : ℝ)) + 4 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ))) / 5) =
      (z ^ 2 * (2 : ℝ) ^ (-s * (2 / 3 : ℝ)) +
        4 * (z ^ 2 * (2 : ℝ) ^ (-s * (4 / 3 : ℝ)))) / 5 by ring,
      z2_mul_neg_s_23 s, z2_mul_neg_s_43 s] at hmul
    refine le_trans (le_of_eq ?_) hmul; dsimp [curveF]; ring
  · have hB := table50_S1_eq s hs; dsimp at hB
    exact curveB_sq_le_Vb2 table50 s hs
      (by rw [hB]; exact le_trans (le_max_right _ _) (le_max_right _ _))
private lemma table50OnePrice_spec :
    let edge : Fin 50 → Fin 50 → Bool := fun x1 x2 =>
      let i1 := ((finProdEquiv 5 10).symm x1).1.1; let i2 := ((finProdEquiv 5 10).symm x2).1.1
      decide (x1 ≠ x2 ∧ (i1 = i2 ∨ (i1 + 1) % 5 = i2 ∨ (i2 + 1) % 5 = i1))
    ∃ hspec : SinglePriceConflictSpec table50OnePrice 1 25, hspec.edge = edge := by
  intro edge
  have hsymm : ∀ x1 x2, edge x1 x2 = edge x2 x1 := fun x1 x2 => by
    dsimp [edge]; by_cases h1 : x1 = x2
    · simp [h1]
    · simp [h1, Ne.symm h1, or_assoc, or_comm]
  have hirrefl : ∀ x, edge x x = false := fun x => by simp [edge]
  let H := indepHypergraph edge hirrefl
  have hfrac_25 : fracCover H = 25 := by
    let zCov : Finset (Fin 50) → ℝ := fun F =>
      if hF : F.card = 2 ∧ ∃ a b : Fin 50, F = {a, b} ∧ edge a b = false then 1 / 20 else 0
    let Sx : Fin 50 → Finset (Fin 50) := fun x =>
      let iu := (finProdEquiv 5 10).symm x
      (Finset.univ : Finset (Fin 50)).filter (fun y => let iy := (finProdEquiv 5 10).symm y
        iy.1.1 = (iu.1.1 + 2) % 5 ∨ iy.1.1 = (iu.1.1 + 3) % 5)
    have hSx_card : ∀ x : Fin 50, (Sx x).card = 20 := fun x => by
      let iu := (finProdEquiv 5 10).symm x; let e2 : { y : Fin 50 // y ∈ Sx x } ≃ (Bool × Fin 10) :=
        { toFun := fun y => let iy := (finProdEquiv 5 10).symm y.1
            (decide (iy.1.1 = (iu.1.1 + 2) % 5), iy.2), invFun := fun p =>
            let i : Fin 5 := if p.1 then ⟨(iu.1.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩
              else ⟨(iu.1.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩
            ⟨finProdEquiv 5 10 (i, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [(finProdEquiv 5 10).symm_apply_apply]; by_cases hp : p.1 <;> simp [i, hp]⟩⟩
          left_inv := fun y => by
            ext; dsimp; have hy := (Finset.mem_filter.mp y.2).2
            by_cases h2 : ((finProdEquiv 5 10).symm y.1).1.1 = (iu.1.1 + 2) % 5
            · simp only [h2, decide_true, ↓reduceIte]
              have heq : (⟨(iu.1.1 + 2) % 5, Nat.mod_lt _ (by decide)⟩,
                  ((finProdEquiv 5 10).symm y.1).2) = (finProdEquiv 5 10).symm y.1 := by
                ext <;> [exact h2.symm; rfl]
              rw [heq, (finProdEquiv 5 10).apply_symm_apply]
            · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
              have h3 : ((finProdEquiv 5 10).symm y.1).1.1 = (iu.1.1 + 3) % 5 :=
                hy.elim (fun h => absurd h h2) id
              have heq : (⟨(iu.1.1 + 3) % 5, Nat.mod_lt _ (by decide)⟩,
                  ((finProdEquiv 5 10).symm y.1).2) = (finProdEquiv 5 10).symm y.1 := by
                ext <;> [exact h3.symm; rfl]
              rw [heq, (finProdEquiv 5 10).apply_symm_apply]
          right_inv := fun p => by
            ext
            · dsimp; rw [(finProdEquiv 5 10).symm_apply_apply]
              by_cases hp : p.1 <;> simp [hp]; have := iu.1.2; omega
            · dsimp; rw [(finProdEquiv 5 10).symm_apply_apply]; split_ifs <;> rfl }
      simpa [Fintype.card_coe] using Fintype.card_congr e2
    have hxy_edge : ∀ x y : Fin 50, y ∈ Sx x → x ≠ y ∧ edge x y = false := fun x y hy => by
      let iu := (finProdEquiv 5 10).symm x; have hy_p := (Finset.mem_filter.mp hy).2
      have hne : x ≠ y := fun h => by subst h; have := iu.1.2; dsimp [iu] at hy_p; omega
      have he : edge x y = false := by
        dsimp [edge]; have := iu.1.2; simp only [decide_eq_false_iff_not, not_and]
        intro _; dsimp [iu] at hy_p; omega
      exact ⟨hne, he⟩
    have hpairs_inj : ∀ x : Fin 50, Set.InjOn (fun y => ({x, y} : Finset (Fin 50))) (Sx x) := by
      intro x y1 hy1 y2 hy2 heq; have hne1 := (hxy_edge x y1 hy1).1
      have hmem : y1 ∈ ({x, y2} : Finset (Fin 50)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.elim (fun h => absurd h.symm hne1) id
    have hsum_pairs : ∀ x : Fin 50,
        ∑ F ∈ (Sx x).image (fun y => ({x, y} : Finset (Fin 50))), zCov F = 1 := by
      intro x
      have hall : ∀ F ∈ (Sx x).image (fun y => ({x, y} : Finset (Fin 50))), zCov F = 1 / 20 := by
        intro F hF; rcases Finset.mem_image.mp hF with ⟨y, hy, rfl⟩
        obtain ⟨hne, he⟩ := hxy_edge x y hy; dsimp [zCov]
        simp [Finset.card_pair hne, show ∃ a b : Fin 50,
          ({x, y} : Finset (Fin 50)) = {a, b} ∧ edge a b = false from ⟨x, y, rfl, he⟩]
      rw [Finset.sum_congr rfl hall, Finset.sum_const,
        Finset.card_image_of_injOn (hpairs_inj x), hSx_card x, nsmul_eq_mul]; norm_num
    apply le_antisymm; have hpair_edge : ∀ x y : Fin 50, edge x y = false →
        ({x, y} : Finset (Fin 50)) ∈ H.edges := fun x y hab =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu v hv => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact hirrefl _ | exact hab | exact (hsymm _ _).trans hab⟩
    · have hzCov : IsFracCover H zCov := by
        refine ⟨fun F => by dsimp [zCov]; split_ifs <;> norm_num, fun F hF => by
          dsimp [zCov]; split_ifs with h
          · exact absurd (h.2.choose_spec.choose_spec.1 ▸
              hpair_edge _ _ h.2.choose_spec.choose_spec.2) hF
          · rfl, fun x => ?_⟩
        have hpairs_sub : (Sx x).image (fun y => ({x, y} : Finset (Fin 50))) ⊆
            H.edges.filter (fun F => x ∈ F) := fun F hF => by
          rcases Finset.mem_image.mp hF with ⟨y, hy, rfl⟩
          exact Finset.mem_filter.mpr ⟨hpair_edge x y (hxy_edge x y hy).2, by simp⟩
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hpairs_sub fun _ _ _ => by
          dsimp [zCov]; split_ifs <;> norm_num
        rw [Finset.sum_filter] at hle; exact le_trans (le_of_eq (hsum_pairs x).symm) hle
      have htot_eq : ∑ F ∈ H.edges, zCov F = 25 := by
        let G2 := H.edges.filter (fun F => F.card = 2)
        have hsum_G2 : (∑ F ∈ G2, zCov F) * 2 = ∑ x : Fin 50, ∑ F ∈ G2,
            (if x ∈ F then zCov F else 0) := by
          rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun F hF => ?_
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
            (Finset.mem_filter.mp hF).2, nsmul_eq_mul, mul_comm]
        have hx_sum : ∀ x : Fin 50, ∑ F ∈ G2, (if x ∈ F then zCov F else 0) = 1 := fun x => by
          let iu := (finProdEquiv 5 10).symm x; have hfilt_eq : G2.filter (fun F => x ∈ F) =
              (Sx x).image (fun y => ({x, y} : Finset (Fin 50))) := by
            ext F; simp only [Finset.mem_filter, G2, Finset.mem_image, Sx]; constructor
            · rintro ⟨⟨hF_edge, hF2⟩, hxF⟩
              obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hF2
              have he_ab := (Finset.mem_filter.mp hF_edge).2
                a (by simp) b (by simp)
              dsimp [edge] at he_ab; simp only [decide_eq_false_iff_not, not_and] at he_ab
              have h2 := he_ab hab; have hi := iu.1.2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hxF; rcases hxF with rfl | rfl
              · refine ⟨b, ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                have := ((finProdEquiv 5 10).symm b).1.2; dsimp [iu]; omega
              · refine ⟨a, ⟨Finset.mem_univ _, ?_⟩, Finset.pair_comm a b⟩
                have := ((finProdEquiv 5 10).symm a).1.2; dsimp [iu]; omega
            · rintro ⟨y, hy, rfl⟩; obtain ⟨hne, he⟩ := hxy_edge x y hy
              exact ⟨⟨hpair_edge x y he, Finset.card_pair hne⟩, by simp⟩
          rw [← Finset.sum_filter, hfilt_eq, hsum_pairs x]
        have hG2_eq : ∑ F ∈ G2, zCov F = ∑ F ∈ H.edges, zCov F := by
          rw [← Finset.sum_filter_add_sum_filter_not H.edges (fun F => F.card = 2) zCov,
            Finset.sum_eq_zero (fun F hF => by dsimp [zCov]; simp [(Finset.mem_filter.mp hF).2]),
            add_zero]
        simp_rw [hx_sum] at hsum_G2
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hsum_G2; linarith
      exact le_trans (csInf_le (fracCover_set_bddBelow H) ⟨zCov, hzCov, rfl⟩) (le_of_eq htot_eq)
    · refine le_csInf (fracCover_set_nonempty H) ?_
      rintro v ⟨z, hz, rfl⟩
      have hIS_le2 : ∀ F ∈ H.edges, F.card ≤ 2 := fun F hF => by
        have his := (Finset.mem_filter.mp hF).2; by_contra hgt
        obtain ⟨T3, hT3_sub, hT3_card⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_ge hgt)
        obtain ⟨a, S2, ha_nmem, hT3_eq, hS2_card⟩ := Finset.card_eq_succ.mp hT3_card
        obtain ⟨b, S3, hb_nmem, hS2_eq, hS3_card⟩ := Finset.card_eq_succ.mp hS2_card
        obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hS3_card
        have haF : a ∈ F := hT3_sub (hT3_eq ▸ Finset.mem_insert_self a S2)
        have hbF : b ∈ F := hT3_sub (hT3_eq ▸ Finset.mem_insert_of_mem
          (hS2_eq ▸ Finset.mem_insert_self b _))
        have hcF : c ∈ F := hT3_sub (hT3_eq ▸ Finset.mem_insert_of_mem
          (hS2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)))
        have hab : a ≠ b := fun h => ha_nmem (h ▸ hS2_eq ▸ Finset.mem_insert_self b _)
        have hac : a ≠ c := fun h => ha_nmem (h ▸ hS2_eq ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self c))
        have hbc : b ≠ c := fun h => hb_nmem (h ▸ Finset.mem_singleton_self c)
        have e_ab := his a haF b hbF; have e_ac := his a haF c hcF; have e_bc := his b hbF c hcF
        dsimp [edge] at e_ab e_ac e_bc
        simp only [decide_eq_false_iff_not, not_and] at e_ab e_ac e_bc
        have ia := ((finProdEquiv 5 10).symm a).1; have ib := ((finProdEquiv 5 10).symm b).1
        have ic := ((finProdEquiv 5 10).symm c).1; have h1 := e_ab hab
        have h2 := e_ac hac; have h3 := e_bc hbc
        fin_cases ia <;> fin_cases ib <;> fin_cases ic <;> simp_all [not_or] <;> omega
      have hsum_w : 50 ≤ 2 * ∑ F ∈ H.edges, z F := by
        calc (50 : ℝ) = ∑ _x : Fin 50, (1 : ℝ) := by simp
          _ ≤ ∑ x : Fin 50, ∑ F ∈ H.edges, (if x ∈ F then z F else 0) :=
              Finset.sum_le_sum (fun x _ => hz.2.2 x)
          _ = ∑ F ∈ H.edges, ∑ x : Fin 50, (if x ∈ F then z F else 0) := Finset.sum_comm
          _ = ∑ F ∈ H.edges, (F.card : ℝ) * z F := by
              refine Finset.sum_congr rfl (fun F _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter,
                Finset.univ_inter, nsmul_eq_mul]
          _ ≤ ∑ F ∈ H.edges, 2 * z F :=
              Finset.sum_le_sum (fun F hF => mul_le_mul_of_nonneg_right
                (by exact_mod_cast hIS_le2 F hF) (hz.1 F))
          _ = 2 * ∑ F ∈ H.edges, z F := (Finset.mul_sum _ _ _).symm
      linarith
  refine ⟨⟨edge, hsymm, hirrefl, hfrac_25.symm, by norm_num, ?_, ?_, ?_⟩, rfl⟩
  · intro x1 x2 h12
    have hne := (decide_eq_true_iff.mp h12).1; have hgrp := (decide_eq_true_iff.mp h12).2
    let iu1 := (finProdEquiv 5 10).symm x1; let iu2 := (finProdEquiv 5 10).symm x2
    have hgrp' : iu1.1.1 = iu2.1.1 ∨ (iu1.1.1 + 1) % 5 = iu2.1.1 ∨
        (iu2.1.1 + 1) % 5 = iu1.1.1 := hgrp
    rcases hgrp' with h | h | h
    · have hu_ne : iu1.2 ≠ iu2.2 := fun hu => hne (by
        have hp : iu1 = iu2 := Prod.ext (Fin.ext h) hu
        exact ((finProdEquiv 5 10).symm).injective hp)
      obtain ⟨b, hb1, hb2⟩ := mark5HasBit_sep iu1.2 iu2.2 hu_ne
      obtain ⟨k, hk⟩ := markQSpec_covers iu1.1 b; let q' : Fin 18 := ⟨k.1 + 5, by omega⟩
      refine ⟨q', fun a => ?_⟩
      have h_pair : ∀ (x : Fin 50) (iu : Fin 5 × Fin 10), x = finProdEquiv 5 10 iu →
          ∀ (bit : Fin 5) (val : Bool),
          (markQSpec k).1 = (iu.1, bit) ∨ (markQSpec k).2 = some (iu.1, bit) →
          mark5HasBit iu.2 bit = val →
          ∀ a : Fin 2, table50OnePrice.c x q' a =
            if a.1 = (if val then 0 else 1) then 1 else 0 := by
        intro x iu hx bit val hk_eq hb_val a; dsimp [table50OnePrice]
        rw [show table50.c x q' a = table50.c (finProdEquiv 5 10 iu) q' a from by rw [hx],
          table50_mark_row_val]
        rcases hk_eq with hk1 | hk2
        · have hi1 := congrArg Prod.fst hk1; have hb_eq := congrArg Prod.snd hk1
          simp [hi1, hb_eq, hb_val]; cases val <;> fin_cases a <;> simp <;> norm_num
        · have hne1 : (markQSpec k).1.1 ≠ iu.1 := fun hh =>
            markQSpec_distinct_groups k (iu.1, bit) hk2 (by rw [hh])
          simp [hne1, hk2, hb_val]; cases val <;> fin_cases a <;> simp <;> norm_num
      have hc1 : ∀ a, table50OnePrice.c x1 q' a = if a.1 = 0 then 1 else 0 :=
        h_pair x1 iu1 ((finProdEquiv 5 10).apply_symm_apply x1).symm b true hk hb1
      have hc2 : ∀ a, table50OnePrice.c x2 q' a = if a.1 = 1 then 1 else 0 :=
        h_pair x2 iu2 ((finProdEquiv 5 10).apply_symm_apply x2).symm b false
          (by rw [show iu2.1 = iu1.1 from Fin.ext h.symm]; exact hk) hb2
      rw [hc1 a, hc2 a]; fin_cases a <;> norm_num
    · have hcyc : ∀ (xa xb : Fin 50) (iua iub : Fin 5 × Fin 10),
          xa = finProdEquiv 5 10 iua → xb = finProdEquiv 5 10 iub →
          iua.1.1 = (iub.1.1 + 1) % 5 → ∃ q' : Fin 18, ∀ a : Fin 2,
          table50OnePrice.c xa q' a + table50OnePrice.c xb q' a = 1 := by
        intro xa xb iua iub hxa hxb hcyc; refine ⟨⟨iub.1.1, by omega⟩, fun a => ?_⟩
        dsimp [table50OnePrice]
        rw [show table50.c xa ⟨iub.1.1, by omega⟩ a = if a.1 = 1 then 1 else 0 by
          rw [hxa]; dsimp [table50]; rw [(finProdEquiv 5 10).symm_apply_apply]
          simp [iub.1.2, show iua.1.1 ≠ iub.1.1 by omega, hcyc]]
        rw [show table50.c xb ⟨iub.1.1, by omega⟩ a = if a.1 = 0 then 1 else 0 by
          rw [hxb]; dsimp [table50]; rw [(finProdEquiv 5 10).symm_apply_apply]
          simp [iub.1.2, show iub.1.1 ≠ (iub.1.1 + 1) % 5 by omega]]
        fin_cases a <;> norm_num
      obtain ⟨q', hq'⟩ := hcyc x2 x1 iu2 iu1 ((finProdEquiv 5 10).apply_symm_apply x2).symm
        ((finProdEquiv 5 10).apply_symm_apply x1).symm h.symm
      exact ⟨q', fun a => by rw [add_comm]; exact hq' a⟩
    · refine ⟨⟨iu2.1.1, by omega⟩, fun a => ?_⟩
      dsimp [table50OnePrice]
      rw [show table50.c x1 ⟨iu2.1.1, by omega⟩ a = if a.1 = 1 then 1 else 0 by
        rw [((finProdEquiv 5 10).apply_symm_apply x1).symm]; dsimp [table50]
        rw [(finProdEquiv 5 10).symm_apply_apply]
        simp [iu2.1.2, show iu1.1.1 ≠ iu2.1.1 by omega, h.symm]]
      rw [show table50.c x2 ⟨iu2.1.1, by omega⟩ a = if a.1 = 0 then 1 else 0 by
        rw [((finProdEquiv 5 10).apply_symm_apply x2).symm]; dsimp [table50]
        rw [(finProdEquiv 5 10).symm_apply_apply]
        simp [iu2.1.2, show iu2.1.1 ≠ (iu2.1.1 + 1) % 5 by omega]]
      fin_cases a <;> norm_num
  · intro S hS q
    have hbin : ∀ x a, table50OnePrice.c x q a = 0 ∨ table50OnePrice.c x q a = 1 := fun x a => by
      dsimp [table50OnePrice]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    by_cases h0 : ∀ x ∈ S, table50OnePrice.c x q ⟨0, by decide⟩ = 0
    · exact ⟨⟨0, by decide⟩, fun x hx => by simp [h0 x hx], fun x => by
        exact_mod_cast (table50OnePrice.h_bounds x q ⟨0, by decide⟩).2⟩
    · by_cases h1 : ∀ x ∈ S, table50OnePrice.c x q ⟨1, by decide⟩ = 0
      · exact ⟨⟨1, by decide⟩, fun x hx => by simp [h1 x hx], fun x => by
          exact_mod_cast (table50OnePrice.h_bounds x q ⟨1, by decide⟩).2⟩
      · exfalso
        have hx1_ex : ∃ x1 ∈ S, table50OnePrice.c x1 q ⟨0, by decide⟩ ≠ 0 := by
          by_contra hn; exact h0 (fun x hx => by by_contra hnz; exact hn ⟨x, hx, hnz⟩)
        have hx2_ex : ∃ x2 ∈ S, table50OnePrice.c x2 q ⟨1, by decide⟩ ≠ 0 := by
          by_contra hn; exact h1 (fun x hx => by by_contra hnz; exact hn ⟨x, hx, hnz⟩)
        obtain ⟨x1, hx1, hnz1⟩ := hx1_ex; obtain ⟨x2, hx2, hnz2⟩ := hx2_ex
        have hc1 : table50OnePrice.c x1 q ⟨0, by decide⟩ = 1 :=
          (hbin x1 ⟨0, by decide⟩).elim (fun h => absurd h hnz1) id
        have hc2 : table50OnePrice.c x2 q ⟨1, by decide⟩ = 1 :=
          (hbin x2 ⟨1, by decide⟩).elim (fun h => absurd h hnz2) id
        have hne : x1 ≠ x2 := by
          intro heq; subst heq; obtain ⟨a, ha⟩ := table50OnePrice.h_row_min x1 q
          fin_cases a <;> [exact hnz1 ha; exact hnz2 ha]
        have hc1_1 : table50OnePrice.c x1 q ⟨1, by decide⟩ = 0 := by
          obtain ⟨a, ha⟩ := table50OnePrice.h_row_min x1 q
          fin_cases a <;> [exact absurd ha hnz1; exact ha]
        have hc2_0 : table50OnePrice.c x2 q ⟨0, by decide⟩ = 0 := by
          obtain ⟨a, ha⟩ := table50OnePrice.h_row_min x2 q
          fin_cases a <;> [exact ha; exact absurd ha hnz2]
        have h00_x1 : table50.c x1 q ⟨0, by decide⟩ ≠ 0 := fun h => by
          dsimp [table50OnePrice] at hc1; simp [h] at hc1
        have h00_x2 : table50.c x2 q ⟨1, by decide⟩ ≠ 0 := fun h => by
          dsimp [table50OnePrice] at hc2; simp [h] at hc2
        have h_edge : edge x1 x2 = true := by
          dsimp [edge]; refine decide_eq_true_iff.mpr ⟨hne, ?_⟩
          let iu1 := (finProdEquiv 5 10).symm x1; let iu2 := (finProdEquiv 5 10).symm x2
          by_cases hq5 : q.1 < 5
          · dsimp [table50] at h00_x1 h00_x2
            have hx1' : x1 = finProdEquiv 5 10 iu1 := ((finProdEquiv 5 10).apply_symm_apply x1).symm
            have hx2' : x2 = finProdEquiv 5 10 iu2 := ((finProdEquiv 5 10).apply_symm_apply x2).symm
            simp only [hq5, ↓reduceDIte] at h00_x1 h00_x2
            have h1' : iu1.1.1 = q.1 := by by_contra hn; simp [hn] at h00_x1
            have h2' : iu2.1.1 = (q.1 + 1) % 5 := by by_contra hn; simp [hn] at h00_x2
            right; left; rw [h1', h2']
          · let km : Fin 13 := ⟨q.1 - 5, by have := q.2; omega⟩
            have hq_eq : q = ⟨km.1 + 5, by omega⟩ := by ext; dsimp [km]; omega
            have hmk : ∀ (x : Fin 50) (a : Fin 2), table50.c x q a ≠ 0 →
                let iu := (finProdEquiv 5 10).symm x
                iu.1.1 = (markQSpec km).1.1 ∨ iu.1.1 = ((markQSpec km).1.1 + 1) % 5 :=
              fun x a hx0 => by
              let iu := (finProdEquiv 5 10).symm x; have hrow : table50.c x q a =
                  table50.c (finProdEquiv 5 10 iu) ⟨km.1 + 5, by omega⟩ a := by
                rw [← hq_eq]; congr 1; exact ((finProdEquiv 5 10).apply_symm_apply x).symm
              rw [hrow, table50_mark_row_val] at hx0; obtain ⟨j, hj1, hj2⟩ := markQSpec_adj_pair km
              by_cases hc : (markQSpec km).1.1 = iu.1
              · left; rw [← hc]
              · right; cases h2 : (markQSpec km).2 with
                | none => simp [hc, h2] at hx0
                | some p => by_cases hp : p.1 = iu.1
                  · rw [← hj1, ← hp]; exact congrArg Fin.val (hj2 p h2)
                  · simp [hc, h2, hp] at hx0
            have hi1 := hmk ⟨x1.1, x1.2⟩ ⟨0, by decide⟩ h00_x1
            have hi2 := hmk ⟨x2.1, x2.2⟩ ⟨1, by decide⟩ h00_x2
            rcases hi1 with ha | ha <;> rcases hi2 with hb | hb <;>
              first | (left; rw [ha, hb]) | (right; left; rw [ha, hb]) | (right; right; rw [ha, hb])
        have hfalse := hS x1 hx1 x2 hx2; rw [h_edge] at hfalse; exact Bool.noConfusion hfalse
  · intro q
    refine ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num,
      by erw [Fin.sum_univ_two]; norm_num⟩, fun x => ?_⟩
    obtain ⟨a0, ha0⟩ := table50OnePrice.h_row_min x q; erw [Fin.sum_univ_two]
    have hb0 := (table50OnePrice.h_bounds x q ⟨0, by decide⟩).2
    have hb1 := (table50OnePrice.h_bounds x q ⟨1, by decide⟩).2
    fin_cases a0 <;> simp [ha0] <;>
      [exact_mod_cast (by linarith : (table50OnePrice.c x q 1 : ℚ) / 2 ≤ 1 / 2);
      exact_mod_cast (by linarith : (table50OnePrice.c x q 0 : ℚ) / 2 ≤ 1 / 2)]

/-- Two-price `50 × 18 × 2` witness theorem (§19.6):
    identical one-letter curve `(19.4)`, separation across `[17/1000, 28/75)`, and 1-price control
    with fractional chromatic number `25` and additive rate `(1/3) * log2 24`. -/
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
     R_C table50OnePrice (1 / 3) h13 = (1 / 3 : ℝ) * log2 24) := by
  have hprices : ∀ x q a, table50.c x q a = 0 ∨ table50.c x q a = 1 / 2 ∨ table50.c x q a = 1 := by
    intro x q a; dsimp [table50]; by_cases hq : q.1 < 5
    · simp only [hq, ↓reduceDIte]; split_ifs <;>
        [exact Or.inr (Or.inr rfl); exact Or.inl rfl]
    · simp only [hq, ↓reduceDIte]; split <;> [exact Or.inl rfl; (split_ifs <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))]
  have hV_eq : ∀ s : ℝ, 0 ≤ s → V_b table50 1 s = V_b table100 1 s := by
    intro s hs; have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (s / 3) := by positivity
    have h1 := table50_S1_eq s hs; have h2 := table100_S1_eq s hs
    dsimp at h1 h2; exact mul_left_cancel₀ hz_pos.ne' (h1.trans h2.symm)
  obtain ⟨h1, h2⟩ := separation_100_50_from_curves table50 table50_S1_eq table50_S2_ge
  obtain ⟨hspec, _⟩ := table50OnePrice_spec
  have hctrl := theorem_G_exact_formula table50OnePrice 1 zero_lt_one 25 hspec (1 / 3)
    (by norm_num) (by norm_num)
  have hFt : F_t 25 (((1 / 3 : ℚ) : ℝ) / 1) = (1 / 3 : ℝ) * log2 24 := by
    dsimp [F_t]; have h1n : ¬ (((1 / 3 : ℚ) : ℝ) / 1 ≤ 0) := by norm_num
    have h2n : ¬ (((1 / 3 : ℚ) : ℝ) / 1 ≤ 1 / 25) := by norm_num
    have h3p : ((1 / 3 : ℚ) : ℝ) / 1 ≤ 1 / 2 := by norm_num
    simp only [h1n, ↓reduceIte, h2n, h3p]; norm_num
  refine ⟨hprices, table50_S1_eq, hV_eq, h1, h2, hctrl.1, ?_⟩; rw [hctrl.2, hFt]

/-- Restricted minimality (§19.6): polynomial identities `(z-1)(z-11)` and `5 m z^2 (B_{m,p} - A)`,
    minimality of `m = 10` (`p = 1`) and `m = 20` (`p = 2`), and 5 mark bits (`6 < 10`). -/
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
    (∀ 𝒜 : Finset (Finset (Fin 4)), (∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ≠ T → ¬ S ⊆ T) → 𝒜.card ≤ 6 ∧ 6 < 10) := by
  intro curveBmp; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; dsimp [curveF, curveA]; field [hz]
  · intro m p z hm hz
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
    dsimp [curveBmp, curveA]; field [hm_ne, hz]
  · intro m p hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm; dsimp [curveBmp, curveA]
    have hdiff : curveA 11 - (2 * (p : ℝ) * 11 + (5 * (m : ℝ) - 2 * (p : ℝ)) / 11 ^ 2) /
        (5 * (m : ℝ)) = ((27 : ℝ) * (m : ℝ) - 266 * (p : ℝ)) / (605 * (m : ℝ)) := by
      dsimp [curveA]; field [hm_pos.ne']
    constructor
    · intro hlt
      have hpos : 0 < ((27 : ℝ) * (m : ℝ) - 266 * (p : ℝ)) / (605 * (m : ℝ)) := by linarith
      have hnum : 0 < (27 : ℝ) * (m : ℝ) - 266 * (p : ℝ) :=
        (div_pos_iff_of_pos_right (by positivity)).mp hpos
      exact_mod_cast (show ((266 * p : ℕ) : ℝ) < ((27 * m : ℕ) : ℝ) by push_cast; linarith)
    · intro hlt
      have hnum : 0 < (27 : ℝ) * (m : ℝ) - 266 * (p : ℝ) := by
        have : ((266 * p : ℕ) : ℝ) < ((27 * m : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this; linarith
      have hpos : 0 < ((27 : ℝ) * (m : ℝ) - 266 * (p : ℝ)) / (605 * (m : ℝ)) :=
        div_pos hnum (by positivity)
      linarith
  · intro m p z hmp hz
    have hm_pos : 0 < m := hmp.elim (fun h => h.2.1) (fun h => h.2.1)
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos; have hz_pos : 0 < z := by linarith
    have hA_le_B11 : curveA 11 ≤ curveBmp m p 11 := by
      have hm27 : 27 * m ≤ 266 * p := by rcases hmp with ⟨rfl, _, hm9⟩ | ⟨rfl, _, hm19⟩ <;> omega
      have h11 : (5 * (m : ℝ) * 11 ^ 2) * (curveBmp m p 11 - curveA 11) =
          10 * (266 * (p : ℝ) - 27 * (m : ℝ)) := by
        dsimp [curveBmp, curveA]; field [hmR.ne']
      have hnn : 0 ≤ 10 * (266 * (p : ℝ) - 27 * (m : ℝ)) := by
        have : ((27 * m : ℕ) : ℝ) ≤ ((266 * p : ℕ) : ℝ) := by exact_mod_cast hm27
        push_cast at this; linarith
      have hmul := h11 ▸ hnn
      have : 0 ≤ curveBmp m p 11 - curveA 11 := (mul_nonneg_iff_of_pos_left (by positivity)).mp hmul
      linarith
    have hB_inc : curveBmp m p 11 ≤ curveBmp m p z := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by rcases hmp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      have hdiff : curveBmp m p z - curveBmp m p 11 =
          (z - 11) * (2 * (p : ℝ) * 11 ^ 2 * z ^ 2 - (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11)) /
            (5 * (m : ℝ) * 11 ^ 2 * z ^ 2) := by
        dsimp [curveBmp]; field [hmR.ne', hz_pos.ne']
      have hnum : 0 ≤ 2 * (p : ℝ) * 11 ^ 2 * z ^ 2 - (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11) := by
        have hmp' : (m : ℝ) ≤ 10 * (p : ℝ) := by
          rcases hmp with ⟨rfl, _, hm9⟩ | ⟨rfl, _, hm19⟩ <;> norm_cast <;> omega
        have h1 : 5 * (m : ℝ) - 2 * (p : ℝ) ≤ 48 * (p : ℝ) := by linarith
        have h2 : (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11) ≤ 48 * (p : ℝ) * (2 * z) := by
          have : z + 11 ≤ 2 * z := by { linarith }; have hpos_z : 0 ≤ z + 11 := by linarith
          have hp_nn : 0 ≤ 48 * (p : ℝ) := by { positivity }; nlinarith
        have h3 : 48 * (p : ℝ) * (2 * z) ≤ 2 * (p : ℝ) * 11 ^ 2 * z ^ 2 := by
          have : 96 * z ≤ 242 * z ^ 2 := by { nlinarith }; nlinarith
        linarith
      have hpos_d : 0 ≤ (z - 11) * (2 * (p : ℝ) * 11 ^ 2 * z ^ 2 -
          (5 * (m : ℝ) - 2 * (p : ℝ)) * (z + 11)) / (5 * (m : ℝ) * 11 ^ 2 * z ^ 2) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hz) hnum) (by positivity)
      linarith
    have hF_dec : curveF z ≤ curveF 11 := by dsimp [curveF]; gcongr
    have hF11 : curveF 11 = curveA 11 ^ 2 := by dsimp [curveF, curveA]; norm_num
    have hB_nn : 0 ≤ curveBmp m p 11 := by
      have hA11 : 0 ≤ curveA 11 := by { dsimp [curveA]; norm_num }; linarith
    have hBsq : curveA 11 ^ 2 ≤ curveBmp m p z ^ 2 := by
      have := le_trans hA_le_B11 hB_inc; exact pow_le_pow_left₀ (by dsimp [curveA]; norm_num) this 2
    exact le_trans (le_trans hF_dec (le_of_eq hF11)) (le_trans hBsq (le_max_right _ _))
  · intro 𝒜 hanti
    refine ⟨?_, by decide⟩; let G := Equiv.Perm (Fin 4)
    let pref (π : G) (d : ℕ) : Finset (Fin 4) := Finset.univ.filter (fun x => (π.symm x).1 < d)
    have hdisj : ∀ (π : G) (S1 S2 : Finset (Fin 4)), S1 ∈ 𝒜 → S2 ∈ 𝒜 →
        S1 = pref π S1.card → S2 = pref π S2.card → S1 = S2 := fun π S1 S2 h1 h2 hs1 hs2 => by
      have hsub_eq : ∀ {A B : Finset (Fin 4)}, A ∈ 𝒜 → B ∈ 𝒜 → A = pref π A.card →
          B = pref π B.card → A.card ≤ B.card → A = B := fun hA hB hsA hsB hle => by
        by_contra hne
        exact hanti _ hA _ hB hne fun x hx => by
          rw [hsA] at hx; rw [hsB]; exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hle⟩
      rcases le_total S1.card S2.card with hle | hle
      · exact hsub_eq h1 h2 hs1 hs2 hle
      · exact (hsub_eq h2 h1 hs2 hs1 hle).symm
    have hsum_le : ∑ S ∈ 𝒜, (Finset.univ.filter (fun π : G => S = pref π S.card)).card ≤
        Fintype.card G := by
      have hcard_bi : (𝒜.biUnion (fun S =>
          Finset.univ.filter (fun π : G => S = pref π S.card))).card =
          ∑ S ∈ 𝒜, (Finset.univ.filter (fun π : G => S = pref π S.card)).card :=
        Finset.card_biUnion fun S1 h1 S2 h2 hne => Finset.disjoint_left.mpr fun π h1p h2p =>
          hne (hdisj π S1 S2 h1 h2 (Finset.mem_filter.mp h1p).2 (Finset.mem_filter.mp h2p).2)
      rw [← hcard_bi]; exact Finset.card_le_univ _
    have hG_card : Fintype.card G = 24 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
    have hS_lb : ∀ S : Finset (Fin 4),
        4 ≤ (Finset.univ.filter (fun π : G => S = pref π S.card)).card := fun S => by
      let d := S.card; have hd4 : d ≤ 4 := by simpa [d] using Finset.card_le_univ S
      have hcomp_card : (Finset.univ \ S).card = 4 - d := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      let eS : S ≃ Fin d := Fintype.equivFinOfCardEq (by simp [d])
      let eSc : (Finset.univ \ S : Finset (Fin 4)) ≃ Fin (4 - d) :=
        Fintype.equivFinOfCardEq (by simp [hcomp_card])
      have hge_of : ∀ (π : { π : G // S = pref π d }) (x : Fin 4),
          x ∉ S → d ≤ (π.1.symm x).1 := fun π x hx => by
        by_contra hlt; exact (by rw [← π.2] at hx; exact hx : x ∉ pref π.1 d)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩)
      let eFib : (Equiv.Perm (Fin d) × Equiv.Perm (Fin (4 - d))) ≃
          { π : G // S = pref π d } :=
        { toFun := fun pq => let π_symm : Fin 4 → Fin 4 := fun x =>
              if hx : x ∈ S then ⟨(pq.1 (eS ⟨x, hx⟩)).1, by omega⟩
              else ⟨d + (pq.2 (eSc ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)).1, by omega⟩
            have hinj : Function.Injective π_symm := fun x1 x2 heq => by
              by_cases h1 : x1 ∈ S <;> by_cases h2 : x2 ∈ S <;>
                simp only [π_symm, h1, h2, ↓reduceDIte, Fin.ext_iff] at heq
              · exact Subtype.ext_iff.mp (eS.injective (pq.1.injective (Fin.ext heq)))
              · have := (pq.1 (eS ⟨x1, h1⟩)).2; omega
              · have := (pq.1 (eS ⟨x2, h2⟩)).2; omega
              · exact Subtype.ext_iff.mp (eSc.injective (pq.2.injective (Fin.ext (by omega))))
            let π0 : G := (Equiv.ofBijective π_symm
              ((Fintype.bijective_iff_injective_and_card π_symm).mpr ⟨hinj, rfl⟩)).symm
            ⟨π0, by
              ext x; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [show π0.symm x = π_symm x from by
                dsimp [π0]; rw [Equiv.symm_symm, Equiv.ofBijective_apply]]; by_cases hx : x ∈ S
              · simp [hx, π_symm, (pq.1 (eS ⟨x, hx⟩)).2]
              · simp [hx, π_symm]⟩, invFun := fun π =>
            (Equiv.ofBijective (fun i : Fin d => ⟨(π.1.symm (eS.symm i).1).1,
                (Finset.mem_filter.mp (by rw [← π.2]; exact (eS.symm i).2 :
                  (eS.symm i).1 ∈ pref π.1 d)).2⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab =>
                eS.symm.injective (Subtype.ext (π.1.symm.injective (Fin.ext (Fin.ext_iff.mp hab)))),
                rfl⟩), Equiv.ofBijective (fun j : Fin (4 - d) =>
                ⟨(π.1.symm (eSc.symm j).1).1 - d, by have := (π.1.symm (eSc.symm j).1).2; omega⟩)
              ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => by
                have ha := hge_of π _ (Finset.mem_sdiff.mp (eSc.symm a).2).2
                have hb := hge_of π _ (Finset.mem_sdiff.mp (eSc.symm b).2).2
                have := Fin.ext_iff.mp hab
                exact eSc.symm.injective (Subtype.ext (π.1.symm.injective
                  (Fin.ext (by dsimp at this; omega)))), rfl⟩))
          left_inv := fun pq => Prod.ext
            (Equiv.ext fun i => Fin.ext (by simp [Equiv.ofBijective_apply]))
            (Equiv.ext fun i => Fin.ext (by simp [Equiv.ofBijective_apply]; omega))
          right_inv := fun π => by
            refine Subtype.ext (Equiv.symm_bijective.injective (Equiv.ext fun x => ?_))
            dsimp; rw [Equiv.symm_symm, Equiv.ofBijective_apply]; by_cases hx : x ∈ S
            · simp [hx, Equiv.ofBijective_apply, eS.symm_apply_apply ⟨x, hx⟩]
            · simp only [hx, ↓reduceDIte, Fin.ext_iff, Equiv.ofBijective_apply,
                eSc.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩]
              have := hge_of π x hx; omega }
      have hcard_eq : (Finset.univ.filter (fun π : G => S = pref π d)).card =
          Nat.factorial d * Nat.factorial (4 - d) := by
        rw [Fintype.card_subtype, ← Fintype.card_congr eFib, Fintype.card_prod,
          Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
      rw [hcard_eq]; interval_cases d <;> decide
    have h4mul : 4 * 𝒜.card ≤ 24 := by
      calc 4 * 𝒜.card = ∑ _S ∈ 𝒜, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ S ∈ 𝒜, (Finset.univ.filter (fun π : G => S = pref π S.card)).card :=
            Finset.sum_le_sum (fun S _ => hS_lb S)
        _ ≤ Fintype.card G := hsum_le
        _ = 24 := hG_card
    omega
end Witness50x18x2
/-! ## Section 5: Scaled Guard `T_s` (§20.8), `guard_path` & §21.3 Threshold -/
section ScaledGuardAndMetric

/-- Bounded polytope `P_UV(T)` of `1`-letter upper vectors paired with per-question action laws. -/
def uvPolyRow (T : LossTable) :
    Fin (2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q) → Fin (T.X + T.Q * T.A) → ℚ := fun i j =>
  let d := T.X + T.Q * T.A; if h1 : i.1 < T.X then if j.1 = i.1 then -1 else 0
  else if h2 : i.1 < 2 * T.X then if j.1 = i.1 - T.X then 1 else 0
  else if h3 : i.1 < 2 * T.X + T.Q * T.A then if j.1 = T.X + (i.1 - 2 * T.X) then -1 else 0
  else if h4 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q then
    let idx := i.1 - (2 * T.X + T.Q * T.A); let x := idx / T.Q
    let q := idx % T.Q; if j.1 = x then -1
    else if hj : T.X ≤ j.1 then
      let qa := j.1 - T.X
      if qa / T.A = q then
        let a := qa % T.A
        if hx : x < T.X then
          if hq : q < T.Q then if ha : a < T.A then T.c ⟨x, hx⟩ ⟨q, hq⟩ ⟨a, ha⟩ else 0 else 0
        else 0
      else 0
    else 0
  else if h5 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q then
    let q := i.1 - (2 * T.X + T.Q * T.A + T.X * T.Q)
    if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q then 1 else 0
  else
    let q := i.1 - (2 * T.X + T.Q * T.A + T.X * T.Q + T.Q)
    if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q then -1 else 0
def uvPolyRhs (T : LossTable) : Fin (2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q) → ℚ := fun i =>
  if i.1 < T.X then 0 else if i.1 < 2 * T.X then 1
  else if i.1 < 2 * T.X + T.Q * T.A then 0 else if i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q then 0
  else if i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q then 1 else -1
private lemma qaIdx_lt (T : LossTable) (q : Fin T.Q) (a : Fin T.A) :
    T.X + q.1 * T.A + a.1 < T.X + T.Q * T.A := by
  have : q.1 * T.A + a.1 < T.Q * T.A := by
    calc q.1 * T.A + a.1 < q.1 * T.A + T.A := Nat.add_lt_add_left a.2 _
      _ = (q.1 + 1) * T.A := by ring
      _ ≤ T.Q * T.A := Nat.mul_le_mul_right T.A q.2
  omega
private lemma qaIdx_div (T : LossTable) (q : Fin T.Q) (a : Fin T.A) :
    (T.X + q.1 * T.A + a.1 - T.X) / T.A = q.1 := by
  have h : T.X + q.1 * T.A + a.1 - T.X = q.1 * T.A + a.1 := by omega
  rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ T.hA, Nat.div_eq_of_lt a.2, zero_add]
private lemma qaIdx_mod (T : LossTable) (q : Fin T.Q) (a : Fin T.A) :
    (T.X + q.1 * T.A + a.1 - T.X) % T.A = a.1 := by
  have h : T.X + q.1 * T.A + a.1 - T.X = q.1 * T.A + a.1 := by omega
  rw [h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
private lemma xqIdx_lt (T : LossTable) (x : Fin T.X) (q : Fin T.Q) :
    x.1 * T.Q + q.1 < T.X * T.Q := by
  calc x.1 * T.Q + q.1 < x.1 * T.Q + T.Q := Nat.add_lt_add_left q.2 _
    _ = (x.1 + 1) * T.Q := by ring
    _ ≤ T.X * T.Q := Nat.mul_le_mul_right T.Q x.2
private lemma uvPoly_feasible_iff (T : LossTable) (v : Fin (T.X + T.Q * T.A) → ℝ) :
    (∀ i : Fin (2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q),
      ∑ j : Fin (T.X + T.Q * T.A), (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ)) ↔
      (∀ x : Fin T.X, 0 ≤ v ⟨x.1, by omega⟩ ∧ v ⟨x.1, by omega⟩ ≤ 1) ∧
      (∀ (q : Fin T.Q) (a : Fin T.A), 0 ≤ v ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩) ∧
      (∀ q : Fin T.Q, ∑ a : Fin T.A, v ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩ = 1) ∧
      (∀ (x : Fin T.X) (q : Fin T.Q),
        ∑ a : Fin T.A, v ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩ * (T.c x q a : ℝ) ≤
          v ⟨x.1, by omega⟩) := by
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  let qaIdx : Fin T.Q → Fin T.A → Fin d := fun q a => ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩
  have hsingle : ∀ (k : Fin d) (c : ℝ),
      (∑ j : Fin d, (if j.1 = k.1 then c else 0) * v j) = c * v k := fun k c => by
    rw [Finset.sum_eq_single k (fun j _ hj => by
      have hne : j.1 ≠ k.1 := fun h => hj (Fin.ext h); simp [hne])
      (fun h => (h (Finset.mem_univ k)).elim)]
    simp
  have hqa_sum : ∀ (q : Fin T.Q) (f : Fin T.A → ℝ),
      (∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then
        f ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ else 0) * v j) =
      ∑ a : Fin T.A, f a * v (qaIdx q a) := by
    intro q f; have hfilt : (Finset.univ : Finset (Fin d)).filter
        (fun j : Fin d => T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1) =
        Finset.univ.image (fun a : Fin T.A => qaIdx q a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, qaIdx, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩, ?_⟩
        dsimp; rw [add_assoc, ← h2, Nat.mul_comm _ T.A, Nat.div_add_mod]; omega
      · rintro ⟨a, ha⟩
        exact ⟨by omega, by have : j.1 - T.X = q.1 * T.A + a.1 := by omega
          rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ T.hA, Nat.div_eq_of_lt a.2, zero_add]⟩
    have hinj : Function.Injective (fun a : Fin T.A => qaIdx q a) := fun a b hab => by
      have := Fin.ext_iff.mp hab; dsimp [qaIdx] at this; exact Fin.ext (by omega)
    have hlhs : (∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then
        f ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ else 0) * v j) =
        ∑ j ∈ (Finset.univ : Finset (Fin d)).filter
          (fun j : Fin d => T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1),
          f ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ * v j := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
    rw [hlhs, hfilt, Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hmod' : ((qaIdx q a).1 - T.X) % T.A = a.1 := qaIdx_mod T q a; congr 2; exact Fin.ext hmod'
  have hrow0 : ∀ x : Fin T.X, ∑ j : Fin d,
      (uvPolyRow T ⟨x.1, by omega⟩ j : ℝ) * v j = -v ⟨x.1, by omega⟩ := fun x => by
    have heq : (∑ j : Fin d, (uvPolyRow T ⟨x.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if j.1 = x.1 then (-1 : ℝ) else 0) * v j := Finset.sum_congr rfl fun j _ => by
      dsimp [uvPolyRow]; simp only [x.2, ↓reduceDIte]; split_ifs <;> simp
    rw [heq, show (-v ⟨x.1, by omega⟩) = (-1 : ℝ) * v ⟨x.1, by omega⟩ by ring]
    exact hsingle ⟨x.1, by omega⟩ (-1)
  have hrow1 : ∀ x : Fin T.X, ∑ j : Fin d,
      (uvPolyRow T ⟨T.X + x.1, by omega⟩ j : ℝ) * v j = v ⟨x.1, by omega⟩ := fun x => by
    have heq : (∑ j : Fin d, (uvPolyRow T ⟨T.X + x.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if j.1 = x.1 then (1 : ℝ) else 0) * v j := Finset.sum_congr rfl fun j _ => by
      dsimp [uvPolyRow]
      simp only [show ¬ T.X + x.1 < T.X by omega, ↓reduceDIte, show T.X + x.1 < 2 * T.X by omega,
        Nat.add_sub_cancel_left]
      split_ifs <;> simp
    rw [heq, show v ⟨x.1, by omega⟩ = (1 : ℝ) * v ⟨x.1, by omega⟩ by ring]
    exact hsingle ⟨x.1, by omega⟩ 1
  have hrow2 : ∀ (q : Fin T.Q) (a : Fin T.A), ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + (q.1 * T.A + a.1), by
        have := qaIdx_lt T q a; omega⟩ j : ℝ) * v j = -v (qaIdx q a) := fun q a => by
    have hltqa := qaIdx_lt T q a
    have heq : (∑ j : Fin d, (uvPolyRow T ⟨2 * T.X + (q.1 * T.A + a.1), by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if j.1 = (qaIdx q a).1 then (-1 : ℝ) else 0) * v j :=
      Finset.sum_congr rfl fun j _ => by
        dsimp [uvPolyRow, qaIdx]; simp only [show ¬ 2 * T.X + (q.1 * T.A + a.1) < T.X by omega,
          show ¬ 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X by omega, ↓reduceDIte,
          show 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X + T.Q * T.A by omega,
          Nat.add_sub_cancel_left, show T.X + (q.1 * T.A + a.1) = T.X + q.1 * T.A + a.1 by ring]
        split_ifs <;> simp
    rw [heq, show (-v (qaIdx q a)) = (-1 : ℝ) * v (qaIdx q a) by ring]
    exact hsingle (qaIdx q a) (-1)
  have hrow3 : ∀ (x : Fin T.X) (q : Fin T.Q), ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by
        have := xqIdx_lt T x q; omega⟩ j : ℝ) * v j =
      (-v ⟨x.1, by omega⟩) + ∑ a : Fin T.A, (T.c x q a : ℝ) * v (qaIdx q a) := fun x q => by
    have hltxq : x.1 * T.Q + q.1 < T.X * T.Q := xqIdx_lt T x q
    have hn1 : ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < T.X := by omega
    have hn2 : ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X := by omega
    have hn3 : ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X + T.Q * T.A := by omega
    have hlt4 : 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) <
        2 * T.X + T.Q * T.A + T.X * T.Q := by omega
    have hdiv_x : (x.1 * T.Q + q.1) / T.Q = x.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ T.hQ, Nat.div_eq_of_lt q.2, zero_add]
    have hmod_q : (x.1 * T.Q + q.1) % T.Q = q.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.2]
    have hsplit : ∀ j : Fin d,
        (uvPolyRow T ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by omega⟩ j : ℝ) * v j =
        (if j.1 = x.1 then (-1 : ℝ) else 0) * v j +
        (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then
          (T.c x q ⟨(j.1 - T.X) % T.A, Nat.mod_lt _ T.hA⟩ : ℝ) else 0) * v j := by
      intro j; dsimp [uvPolyRow]
      simp only [hn1, hn2, hn3, ↓reduceDIte, hlt4, Nat.add_sub_cancel_left, hdiv_x, hmod_q]
      by_cases hjx : j.1 = x.1
      · have hnj : ¬ T.X ≤ j.1 := by omega
        simp [hjx, hnj]
      · by_cases hTX : T.X ≤ j.1 <;> by_cases hqeq : (j.1 - T.X) / T.A = q.1
        · simp [hjx, hTX, hqeq, x.2, q.2, Nat.mod_lt _ T.hA]; congr 2
        · simp [hjx, hTX, hqeq]
        · simp [hjx, hTX]
        · simp [hjx, hTX]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, hqa_sum]
    have hm1 := hsingle ⟨x.1, by omega⟩ (-1); linarith
  have hrow4 : ∀ q : Fin T.Q, ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩ j : ℝ) * v j =
      ∑ a : Fin T.A, v (qaIdx q a) := fun q => by
    have hn1 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < T.X := by omega
    have hn2 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X := by omega
    have hn3 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A := by omega
    have hn4 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q := by omega
    have hlt5 : 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q + T.Q := by omega
    have heq : (∑ j : Fin d,
        (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then (1 : ℝ) else 0) * v j := by
      refine Finset.sum_congr rfl (fun j _ => ?_); dsimp [uvPolyRow]
      simp only [hn1, hn2, hn3, hn4, ↓reduceDIte, hlt5, Nat.add_sub_cancel_left]
      by_cases hTX : T.X ≤ j.1 <;> by_cases hqeq : (j.1 - T.X) / T.A = q.1 <;> simp [hTX, hqeq]
    rw [heq, hqa_sum q (fun _ => 1)]; simp
  have hrow5 : ∀ q : Fin T.Q, ∑ j : Fin d,
      (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩ j : ℝ) * v j =
      -(∑ a : Fin T.A, v (qaIdx q a)) := fun q => by
    have hm1 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < T.X := by omega
    have hm2 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X := by omega
    have hm3 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X + T.Q * T.A := by omega
    have hm4 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q := by omega
    have hm5 : ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q + T.Q := by omega
    have heq : (∑ j : Fin d,
        (uvPolyRow T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩ j : ℝ) * v j) =
        ∑ j : Fin d, (if T.X ≤ j.1 ∧ (j.1 - T.X) / T.A = q.1 then (-1 : ℝ) else 0) * v j := by
      refine Finset.sum_congr rfl (fun j _ => ?_); dsimp [uvPolyRow]
      simp only [hm1, hm2, hm3, hm4, hm5, ↓reduceDIte, Nat.add_sub_cancel_left]
      by_cases hTX : T.X ≤ j.1 <;> by_cases hqeq : (j.1 - T.X) / T.A = q.1 <;> simp [hTX, hqeq]
    rw [heq, hqa_sum q (fun _ => -1)]; simp [Finset.sum_neg_distrib]
  have hrhs0 : ∀ x : Fin T.X, (uvPolyRhs T ⟨x.1, by omega⟩ : ℝ) = 0 := fun x => by
    dsimp [uvPolyRhs]; simp [x.2]
  have hrhs1 : ∀ x : Fin T.X, (uvPolyRhs T ⟨T.X + x.1, by omega⟩ : ℝ) = 1 := fun x => by
    dsimp [uvPolyRhs]; simp [show ¬ T.X + x.1 < T.X by omega, show T.X + x.1 < 2 * T.X by omega]
  have hrhs2 : ∀ (q : Fin T.Q) (a : Fin T.A), (uvPolyRhs T
      ⟨2 * T.X + (q.1 * T.A + a.1), by have := qaIdx_lt T q a; omega⟩ : ℝ) = 0 := fun q a => by
    have := qaIdx_lt T q a; dsimp [uvPolyRhs]
    simp [show ¬ 2 * T.X + (q.1 * T.A + a.1) < T.X by omega,
      show ¬ 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X by omega,
      show 2 * T.X + (q.1 * T.A + a.1) < 2 * T.X + T.Q * T.A by omega]
  have hrhs3 : ∀ (x : Fin T.X) (q : Fin T.Q), (uvPolyRhs T
      ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by
        have := xqIdx_lt T x q; omega⟩ : ℝ) = 0 := fun x q => by
    have := xqIdx_lt T x q; dsimp [uvPolyRhs]
    simp [show ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X + T.Q * T.A by omega,
      show 2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1) < 2 * T.X + T.Q * T.A + T.X * T.Q by omega]
  have hrhs4 : ∀ q : Fin T.Q,
      (uvPolyRhs T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩ : ℝ) = 1 := fun q => by
    dsimp [uvPolyRhs]; simp [show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q by omega,
      show 2 * T.X + T.Q * T.A + T.X * T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q by omega]
  have hrhs5 : ∀ q : Fin T.Q,
      (uvPolyRhs T ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩ : ℝ) = -1 :=
      fun q => by
    dsimp [uvPolyRhs]; simp [show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X + T.Q * T.A by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 < 2 * T.X + T.Q * T.A + T.X * T.Q by omega,
      show ¬ 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1 <
        2 * T.X + T.Q * T.A + T.X * T.Q + T.Q by omega]
  constructor
  · intro h
    refine ⟨fun x => ⟨?_, ?_⟩, fun q a => ?_, fun q => ?_, fun x q => ?_⟩
    · have hi := h ⟨x.1, by omega⟩; rw [hrow0 x, hrhs0 x] at hi; linarith
    · have hi := h ⟨T.X + x.1, by omega⟩; rw [hrow1 x, hrhs1 x] at hi; linarith
    · have := qaIdx_lt T q a; have hi := h ⟨2 * T.X + (q.1 * T.A + a.1), by omega⟩
      rw [hrow2 q a, hrhs2 q a] at hi; linarith
    · have hi1 := h ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by omega⟩
      have hi2 := h ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by omega⟩
      rw [hrow4 q, hrhs4 q] at hi1; rw [hrow5 q, hrhs5 q] at hi2; linarith
    · have := xqIdx_lt T x q; have hi := h ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by omega⟩
      rw [hrow3 x q, hrhs3 x q] at hi
      rw [show (∑ a : Fin T.A, v (qaIdx q a) * (T.c x q a : ℝ)) =
        ∑ a : Fin T.A, (T.c x q a : ℝ) * v (qaIdx q a) from
        Finset.sum_congr rfl fun _ _ => mul_comm _ _]; linarith
  · rintro ⟨hl, hμ_nn, hμ_sum, hcov⟩ i
    by_cases h1 : i.1 < T.X
    · rw [show i = ⟨(⟨i.1, h1⟩ : Fin T.X).1, by omega⟩ from Fin.ext rfl,
        hrow0 ⟨i.1, h1⟩, hrhs0 ⟨i.1, h1⟩]; linarith [(hl ⟨i.1, h1⟩).1]
    · by_cases h2 : i.1 < 2 * T.X
      · let x : Fin T.X := ⟨i.1 - T.X, by omega⟩
        rw [show i = ⟨T.X + x.1, by omega⟩ from Fin.ext (by dsimp [x]; omega), hrow1 x, hrhs1 x]
        exact (hl x).2
      · by_cases h3 : i.1 < 2 * T.X + T.Q * T.A
        · let qa := i.1 - 2 * T.X
          let q : Fin T.Q := ⟨qa / T.A, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
          let a : Fin T.A := ⟨qa % T.A, Nat.mod_lt _ T.hA⟩; have := qaIdx_lt T q a
          rw [show i = ⟨2 * T.X + (q.1 * T.A + a.1), by
            have : q.1 * T.A + a.1 = qa := by dsimp [q, a]; rw [mul_comm, Nat.div_add_mod]
            dsimp [qa] at *; omega⟩ from Fin.ext (by
              have : q.1 * T.A + a.1 = qa := by dsimp [q, a]; rw [mul_comm, Nat.div_add_mod]
              dsimp [qa] at *; omega), hrow2 q a, hrhs2 q a]
          linarith [hμ_nn q a]
        · by_cases h4 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q
          · let idx := i.1 - (2 * T.X + T.Q * T.A)
            let x : Fin T.X := ⟨idx / T.Q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
            let q : Fin T.Q := ⟨idx % T.Q, Nat.mod_lt _ T.hQ⟩; have := xqIdx_lt T x q
            rw [show i = ⟨2 * T.X + T.Q * T.A + (x.1 * T.Q + q.1), by
              have : x.1 * T.Q + q.1 = idx := by dsimp [x, q]; rw [mul_comm, Nat.div_add_mod]
              dsimp [idx] at *; omega⟩ from Fin.ext (by
                have : x.1 * T.Q + q.1 = idx := by dsimp [x, q]; rw [mul_comm, Nat.div_add_mod]
                dsimp [idx] at *; omega), hrow3 x q, hrhs3 x q,
              show (∑ a : Fin T.A, (T.c x q a : ℝ) * v (qaIdx q a)) =
                ∑ a : Fin T.A, v (qaIdx q a) * (T.c x q a : ℝ) from
                Finset.sum_congr rfl fun _ _ => mul_comm _ _]
            linarith [hcov x q]
          · let q : Fin T.Q := ⟨i.1 - (2 * T.X + T.Q * T.A + T.X * T.Q +
              if i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q then 0 else T.Q), by
                split_ifs <;> omega⟩
            by_cases h5 : i.1 < 2 * T.X + T.Q * T.A + T.X * T.Q + T.Q
            · rw [show i = ⟨2 * T.X + T.Q * T.A + T.X * T.Q + q.1, by simp [q, h5]; omega⟩ from
                Fin.ext (by simp [q, h5]; omega), hrow4 q, hrhs4 q]
              exact (hμ_sum q).le
            · rw [show i = ⟨2 * T.X + T.Q * T.A + T.X * T.Q + T.Q + q.1, by
                simp [q, h5]; omega⟩ from Fin.ext (by simp [q, h5]; omega), hrow5 q, hrhs5 q]
              linarith [hμ_sum q]

/-- Finite rational vertex columns of the `1`-letter upper polytope `P_UV(T)`. -/
def guardCols (T : LossTable) : Finset (Fin T.X → ℚ) :=
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  let cand : Finset (Fin m) → Fin T.X → ℚ := fun S =>
    if hS : S.card = d then
      let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
      let M : Matrix (Fin d) (Fin d) ℚ := fun i j => uvPolyRow T (eS i).1 j
      let r : Fin d → ℚ := fun i => uvPolyRhs T (eS i).1
      if M.det ≠ 0 then
        let v := (M.det)⁻¹ • (M.adjugate *ᵥ r)
        if ∀ i : Fin m, ∑ j : Fin d, uvPolyRow T i j * v j ≤ uvPolyRhs T i then
          fun x => v ⟨x.1, by omega⟩
        else fun _ => 1
      else fun _ => 1
    else fun _ => 1
  insert (fun _ => 1) ((Finset.univ.filter (fun S : Finset (Fin m) => S.card = d)).image cand)
lemma guardCols_nonempty (T : LossTable) : (guardCols T).Nonempty :=
  ⟨fun _ => 1, Finset.mem_insert_self _ _⟩
lemma guardCols_isUpperVector (T : LossTable) (l : Fin T.X → ℚ) (hl : l ∈ guardCols T) :
    (∀ x, 0 ≤ l x ∧ l x ≤ 1) ∧ IsUpperVector T 1 (fun w => (l (w 0) : ℝ)) := by
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  have hv_to_uv : ∀ v : Fin d → ℝ,
      (∀ i : Fin m, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ)) →
      (∀ x : Fin T.X, 0 ≤ v ⟨x.1, by omega⟩ ∧ v ⟨x.1, by omega⟩ ≤ 1) ∧
      IsUpperVector T 1 (fun w => v ⟨(w 0).1, by omega⟩) := by
    intro v hv; obtain ⟨hlb, hμ_nn, hμ_sum, hcov⟩ := (uvPoly_feasible_iff T v).mp hv
    refine ⟨hlb, (upperVector_duality T 1 (fun w => v ⟨(w 0).1, by omega⟩)).mpr ?_⟩
    refine ⟨fun w => (hlb (w 0)).1, fun w => by simpa using (hlb (w 0)).2, ?_⟩
    let dec : JDecoder T 1 := fun q _ =>
      ⟨fun a => v ⟨T.X + (q 0).1 * T.A + a.1, by
        have : (q 0).1 * T.A + a.1 < T.Q * T.A := by
          calc (q 0).1 * T.A + a.1 < (q 0).1 * T.A + T.A := Nat.add_lt_add_left a.2 _
            _ = ((q 0).1 + 1) * T.A := by ring
            _ ≤ T.Q * T.A := Nat.mul_le_mul_right T.A (q 0).2
        omega⟩, fun a => hμ_nn (q 0) a, hμ_sum (q 0)⟩
    refine ⟨dec, fun u q => ?_⟩; rw [ch05_fin_sum_pnat_one]; exact hcov (u 0) (q 0)
  dsimp [guardCols] at hl; rcases Finset.mem_insert.mp hl with rfl | himg
  · refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩; simpa using const_upperVector T 1
  · rcases Finset.mem_image.mp himg with ⟨S, _, rfl⟩
    by_cases hS : S.card = d
    · simp only [hS, ↓reduceDIte]
      let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
      let M : Matrix (Fin d) (Fin d) ℚ := fun i j => uvPolyRow T (eS i).1 j
      let r : Fin d → ℚ := fun i => uvPolyRhs T (eS i).1; by_cases hdet : M.det ≠ 0
      · simp only [hdet, ↓reduceIte]
        let v := (M.det)⁻¹ • (M.adjugate *ᵥ r)
        by_cases hfeas : ∀ i : Fin m, ∑ j : Fin d, uvPolyRow T i j * v j ≤ uvPolyRhs T i
        · simp only [hfeas, ↓reduceIte]
          have hfeasR : ∀ i : Fin m, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * (v j : ℝ) ≤
              (uvPolyRhs T i : ℝ) := fun i => by exact_mod_cast hfeas i
          have h1 := hv_to_uv (fun j => (v j : ℝ)) hfeasR
          refine ⟨fun x => by
            have := h1.1 x; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩, ?_⟩
          exact h1.2
        · simp only [hfeas, ↓reduceIte]
          exact ⟨fun _ => ⟨zero_le_one, le_rfl⟩, by simpa using const_upperVector T 1⟩
      · simp only [hdet, ↓reduceIte]
        exact ⟨fun _ => ⟨zero_le_one, le_rfl⟩, by simpa using const_upperVector T 1⟩
    · simp only [hS, ↓reduceDIte]
      exact ⟨fun _ => ⟨zero_le_one, le_rfl⟩, by simpa using const_upperVector T 1⟩
private lemma exists_guardCol_le_upperVector (T : LossTable) (p : Fin T.X → ℝ)
    (hp : IsProbDist p) (l0 : Word T.X 1 → ℝ) (hl0 : IsUpperVector T 1 l0) :
    ∃ l ∈ guardCols T, ∑ x : Fin T.X, p x * (l x : ℝ) ≤ ∑ x : Fin T.X, p x * l0 (fun _ => x) := by
  classical
  let d := T.X + T.Q * T.A; let m := 2 * T.X + T.Q * T.A + T.X * T.Q + 2 * T.Q
  let P_poly : Set (Fin d → ℝ) :=
    { v | ∀ i : Fin m, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ) }
  obtain ⟨_, _, dec, hdec⟩ := (upperVector_duality T 1 l0).mp hl0
  let v0 : Fin d → ℝ := fun j =>
    if hj : j.1 < T.X then l0 (fun _ => ⟨j.1, hj⟩)
    else
      let qa := j.1 - T.X
      let q : Fin T.Q := ⟨qa / T.A, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
      let a : Fin T.A := ⟨qa % T.A, Nat.mod_lt _ T.hA⟩; (dec (fun _ => q) 0).probs a
  have hv0_mem : v0 ∈ P_poly := by
    refine (uvPoly_feasible_iff T v0).mpr ⟨fun x => ?_, fun q a => ?_, fun q => ?_, fun x q => ?_⟩
    · have hx : (⟨x.1, by omega⟩ : Fin d).1 < T.X := x.2
      dsimp [v0]; simp only [hx, ↓reduceDIte]; exact ⟨hl0.1 _, by simpa using hl0.2.1 _⟩
    · have hge : ¬ (T.X + q.1 * T.A + a.1 < T.X) := by omega
      dsimp [v0]; simp only [hge, ↓reduceDIte]
      rw [show (⟨(T.X + q.1 * T.A + a.1 - T.X) / T.A, _⟩ : Fin T.Q) = q from
          Fin.ext (qaIdx_div T q a),
        show (⟨(T.X + q.1 * T.A + a.1 - T.X) % T.A, _⟩ : Fin T.A) = a from
          Fin.ext (qaIdx_mod T q a)]
      exact (dec (fun _ => q) 0).nonneg a
    · have h_term : ∀ a : Fin T.A, v0 ⟨T.X + q.1 * T.A + a.1,
          qaIdx_lt T q a⟩ = (dec (fun _ => q) 0).probs a := fun a => by
        have hge : ¬ (T.X + q.1 * T.A + a.1 < T.X) := by omega
        dsimp [v0]; simp only [hge, ↓reduceDIte]
        rw [show (⟨(T.X + q.1 * T.A + a.1 - T.X) / T.A, _⟩ : Fin T.Q) = q from
            Fin.ext (qaIdx_div T q a),
          show (⟨(T.X + q.1 * T.A + a.1 - T.X) % T.A, _⟩ : Fin T.A) = a from
            Fin.ext (qaIdx_mod T q a)]
      simp_rw [h_term]; exact (dec (fun _ => q) 0).sum_one
    · simp_rw [show ∀ a : Fin T.A, v0 ⟨T.X + q.1 * T.A + a.1, qaIdx_lt T q a⟩ =
          (dec (fun _ => q) 0).probs a from fun a => by
        dsimp [v0]; simp only [show ¬ (T.X + q.1 * T.A + a.1 < T.X) by omega, ↓reduceDIte]
        rw [show (⟨(T.X + q.1 * T.A + a.1 - T.X) / T.A, _⟩ : Fin T.Q) = q from
            Fin.ext (qaIdx_div T q a),
          show (⟨(T.X + q.1 * T.A + a.1 - T.X) % T.A, _⟩ : Fin T.A) = a from
            Fin.ext (qaIdx_mod T q a)]]
      have hx : (⟨x.1, by omega⟩ : Fin d).1 < T.X := x.2; dsimp [v0]; simp only [hx, ↓reduceDIte]
      have h1 := hdec (fun _ => x) (fun _ => q); rw [ch05_fin_sum_pnat_one] at h1; exact h1
  let tight : (Fin d → ℝ) → Finset (Fin m) := fun v =>
    Finset.univ.filter (fun i : Fin m =>
      ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j = (uvPolyRhs T i : ℝ))
  let obj : (Fin d → ℝ) → ℝ := fun v => ∑ x : Fin T.X, p x * v ⟨x.1, by omega⟩
  have hP_sub_box : P_poly ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    intro v hv j _; obtain ⟨hlb, hμ_nn, hμ_sum, _⟩ := (uvPoly_feasible_iff T v).mp hv
    by_cases hj : j.1 < T.X
    · simpa using hlb ⟨j.1, hj⟩
    · let qa := j.1 - T.X
      let q : Fin T.Q := ⟨qa / T.A, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩
      let a : Fin T.A := ⟨qa % T.A, Nat.mod_lt _ T.hA⟩
      have hqa_eq : j = ⟨T.X + q.1 * T.A + a.1,
          qaIdx_lt T q a⟩ := by
        ext; dsimp [q, a, qa]; rw [add_assoc, Nat.mul_comm _ T.A, Nat.div_add_mod]; omega
      rw [hqa_eq]; refine ⟨hμ_nn q a, ?_⟩
      calc v ⟨T.X + q.1 * T.A + a.1, _⟩
          ≤ ∑ a' : Fin T.A, v ⟨T.X + q.1 * T.A + a'.1, _⟩ :=
            Finset.single_le_sum (fun a' _ => hμ_nn q a') (Finset.mem_univ a)
        _ = 1 := hμ_sum q
  have hP_closed : IsClosed P_poly := by
    have heq : P_poly = ⋂ i : Fin m,
        { v : Fin d → ℝ | ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j ≤ (uvPolyRhs T i : ℝ) } := by
      ext v; simp [P_poly]
    rw [heq]; refine isClosed_iInter (fun i => isClosed_le ?_ continuous_const)
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have hP_compact : IsCompact P_poly :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hP_closed hP_sub_box
  have htight_step : ∀ (k : ℕ) (v : Fin d → ℝ), v ∈ P_poly → m - (tight v).card ≤ k →
      ∃ vStar ∈ P_poly, obj vStar ≤ obj v ∧
        ∃ S : Finset (Fin m), S ⊆ tight vStar ∧ S.card = d ∧
          LinearIndependent ℝ (fun i : S => fun j : Fin d => (uvPolyRow T i.1 j : ℝ)) := by
    intro k
    induction k with
    | zero =>
      intro v hv hk; have hcard_m : (tight v).card = m := by
        have := Finset.card_le_univ (tight v); rw [Finset.card_fin] at this; omega
      exfalso
      have hmem0 : (⟨0, by omega⟩ : Fin m) ∈ tight v := by
        have heq : tight v = Finset.univ :=
          Finset.eq_univ_of_card (tight v) (by rw [hcard_m, Finset.card_fin])
        rw [heq]; exact Finset.mem_univ _
      have hmemX : (⟨T.X, by omega⟩ : Fin m) ∈ tight v := by
        have heq : tight v = Finset.univ :=
          Finset.eq_univ_of_card (tight v) (by rw [hcard_m, Finset.card_fin])
        rw [heq]; exact Finset.mem_univ _
      have h0 := (Finset.mem_filter.mp hmem0).2; have hX := (Finset.mem_filter.mp hmemX).2
      have h0_eq : ∑ j : Fin d, (uvPolyRow T ⟨0, by omega⟩ j : ℝ) * v j = -v ⟨0, by omega⟩ := by
        dsimp [uvPolyRow]; have hlt : 0 < T.X := T.hX; simp only [hlt, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by
          have : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [this])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      have hX_eq : ∑ j : Fin d, (uvPolyRow T ⟨T.X, by omega⟩ j : ℝ) * v j = v ⟨0, by omega⟩ := by
        dsimp [uvPolyRow]; have hlt1 : ¬ T.X < T.X := by omega
        have hlt2 : T.X < 2 * T.X := by { omega }; simp only [hlt1, ↓reduceDIte, hlt2, Nat.sub_self]
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by
          have : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [this])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      have hr0 : (uvPolyRhs T ⟨0, by omega⟩ : ℝ) = 0 := by dsimp [uvPolyRhs]; simp [T.hX]
      have hrX : (uvPolyRhs T ⟨T.X, by omega⟩ : ℝ) = 1 := by
        dsimp [uvPolyRhs]; have : ¬ T.X < T.X := by { omega }; have hlt2 : T.X < 2 * T.X := by omega
        simp [this, hlt2]
      rw [h0_eq, hr0] at h0; rw [hX_eq, hrX] at hX; linarith
    | succ k ih =>
      intro v hv hk
      let indSets := (tight v).powerset.filter (fun S =>
        LinearIndependent ℝ (fun i : S => fun j : Fin d => (uvPolyRow T i.1 j : ℝ)))
      have hind_ne : indSets.Nonempty := ⟨∅, Finset.mem_filter.mpr
        ⟨Finset.empty_mem_powerset _, linearIndependent_empty_type⟩⟩
      obtain ⟨B, hB_mem, hB_max⟩ := Finset.exists_max_image indSets Finset.card hind_ne
      have hB_sub : B ⊆ tight v := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
      have hB_ind : LinearIndependent ℝ (fun i : B => fun j : Fin d => (uvPolyRow T i.1 j : ℝ)) :=
        (Finset.mem_filter.mp hB_mem).2
      have hB_le_d : B.card ≤ d := by
        have := hB_ind.fintype_card_le_finrank
        simpa [Module.finrank_pi_fintype, Fintype.card_coe] using this
      by_cases hB_eq : B.card = d
      · exact ⟨v, hv, le_rfl, B, hB_sub, hB_eq, hB_ind⟩
      · have hB_lt : B.card < d := lt_of_le_of_ne hB_le_d hB_eq
        let eB : B ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
        let Mpad : Matrix (Fin d) (Fin d) ℝ := fun r j =>
          if hr : r.1 < B.card then (uvPolyRow T (eB.symm ⟨r.1, hr⟩).1 j : ℝ) else 0
        have hM_det0 : Mpad.det = 0 :=
          Matrix.det_eq_zero_of_row_eq_zero ⟨B.card, hB_lt⟩ (fun j => by dsimp [Mpad]; simp)
        obtain ⟨u0, hu0_ne, hu0_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hM_det0
        let u : Fin d → ℝ := if 0 ≤ obj u0 then -u0 else u0; have hu_ne : u ≠ 0 := by
          dsimp [u]; split_ifs with h
          · exact neg_ne_zero.mpr hu0_ne
          · exact hu0_ne
        have hu_obj : obj u ≤ 0 := by
          dsimp [u]; split_ifs with h
          · dsimp [obj]
            have heq : ∑ x : Fin T.X, p x * (-u0 ⟨x.1, by omega⟩) = -obj u0 := by
              dsimp [obj]; rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl (fun x _ => by ring)
            rw [heq]; linarith
          · exact (le_of_not_ge h)
        have hu_B : ∀ i ∈ B, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j = 0 := by
          intro i hi; let r0 := eB ⟨i, hi⟩; have hr_lt : r0.1 < B.card := r0.2
          have hrow := congrFun hu0_mul ⟨r0.1, lt_trans hr_lt hB_lt⟩
          have hrow' : ∑ j : Fin d, Mpad ⟨r0.1, lt_trans hr_lt hB_lt⟩ j * u0 j = 0 := by
            simpa [Matrix.mulVec, dotProduct] using hrow
          have hM_eq : ∀ j : Fin d, Mpad ⟨r0.1, lt_trans hr_lt hB_lt⟩ j =
              (uvPolyRow T i j : ℝ) := by
            intro j; dsimp [Mpad]; simp only [hr_lt, ↓reduceDIte]
            have he : (eB.symm ⟨r0.1, hr_lt⟩).1 = i := by
              have : eB.symm r0 = ⟨i, hi⟩ := eB.symm_apply_apply ⟨i, hi⟩
              exact congrArg Subtype.val this
            rw [he]
          simp_rw [hM_eq] at hrow'; dsimp [u]; split_ifs
          · have : ∑ j : Fin d, (uvPolyRow T i j : ℝ) * (-u0 j) =
                -(∑ j : Fin d, (uvPolyRow T i j : ℝ) * u0 j) := by
              rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun j _ => by ring)
            rw [this, hrow', neg_zero]
          · exact hrow'
        have hu_tight : ∀ i ∈ tight v, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j = 0 := by
          intro i hi; by_cases hiB : i ∈ B
          · exact hu_B i hiB
          · let B' := insert i B
            have hB'_sub : B' ⊆ tight v := Finset.insert_subset_iff.mpr ⟨hi, hB_sub⟩
            have hdep : ¬ LinearIndependent ℝ (fun r : B' =>
                fun j : Fin d => (uvPolyRow T r.1 j : ℝ)) := by
              intro hind'; have hmem' : B' ∈ indSets :=
                Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'_sub, hind'⟩
              have hcard_le := hB_max B' hmem'; rw [Finset.card_insert_of_notMem hiB] at hcard_le
              omega
            have hmem_span : (fun j : Fin d => (uvPolyRow T i j : ℝ)) ∈
                Submodule.span ℝ (Set.range (fun r : B =>
                  fun j : Fin d => (uvPolyRow T r.1 j : ℝ))) := by
              by_contra hnot; apply hdep
              let eIns : B' ≃ Option B :=
                { toFun := fun r => if hr : r.1 = i then none else some ⟨r.1, by
                    have := Finset.mem_insert.mp r.2; exact this.elim (fun h => absurd h hr) id⟩
                  invFun := fun o => match o with
                    | none => ⟨i, Finset.mem_insert_self i B⟩
                    | some r => ⟨r.1, Finset.mem_insert_of_mem r.2⟩
                  left_inv := fun r => by
                    by_cases hr : r.1 = i
                    · simp only [hr, ↓reduceDIte]; exact Subtype.ext hr.symm
                    · simp [hr], right_inv := fun o => match o with
                    | none => by simp
                    | some r => by
                      have hne : r.1 ≠ i := fun h => hiB (h ▸ r.2); simp [hne] }
              rw [linearIndependent_equiv eIns.symm]
              refine linearIndependent_option.mpr ⟨hB_ind, ?_⟩; simpa [eIns] using hnot
            obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_span
            have heq : (fun j : Fin d => (uvPolyRow T i j : ℝ)) =
                ∑ r ∈ c.support, c r • (fun j : Fin d => (uvPolyRow T r.1 j : ℝ)) := by
              simpa [Finsupp.sum] using hc.symm
            have hcalc : ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j =
                ∑ r ∈ c.support, c r * (∑ j : Fin d, (uvPolyRow T r.1 j : ℝ) * u j) := by
              calc ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j
                  = ∑ j : Fin d, (∑ r ∈ c.support, c r * (uvPolyRow T r.1 j : ℝ)) * u j := by
                    refine Finset.sum_congr rfl (fun j _ => ?_); have hj := congrFun heq j
                    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (· * u j) hj
                _ = ∑ r ∈ c.support, c r * (∑ j : Fin d, (uvPolyRow T r.1 j : ℝ) * u j) := by
                    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun r _ =>
                      Finset.sum_congr rfl (fun j _ => by ring))
            rw [hcalc]; exact Finset.sum_eq_zero (fun r _ => by rw [hu_B r.1 r.2, mul_zero])
        let C_hit := Finset.univ.filter fun i : Fin m =>
          0 < ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j
        have hC_ne : C_hit.Nonempty := by
          by_contra hno
          have hall_le : ∀ i : Fin m, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j ≤ 0 := fun i => by
            by_contra hgt
            exact hno ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩⟩
          exact hu_ne (funext fun j => by
            by_contra hnj; obtain ⟨n, hn⟩ := exists_nat_gt (2 / |u j|)
            have hvn : (fun k => v k + (n : ℝ) * u k) ∈ P_poly := fun i => by
              have hdot : ∑ k : Fin d, (uvPolyRow T i k : ℝ) * (v k + (n : ℝ) * u k) =
                  (∑ k, (uvPolyRow T i k : ℝ) * v k) +
                  (n : ℝ) * ∑ k, (uvPolyRow T i k : ℝ) * u k := by
                simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum]
              linarith [hv i, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (hall_le i)]
            have habs : |(n : ℝ) * u j| ≤ 1 := abs_le.mpr
              ⟨by linarith [(hP_sub_box hvn j (Set.mem_univ j)).1,
                (hP_sub_box hv j (Set.mem_univ j)).2],
               by linarith [(hP_sub_box hvn j (Set.mem_univ j)).2,
                (hP_sub_box hv j (Set.mem_univ j)).1]⟩
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at habs
            have h1 := mul_lt_mul_of_pos_right hn (abs_pos.mpr hnj)
            rw [div_mul_cancel₀ _ (abs_pos.mpr hnj)] at h1; linarith)
        let stepVal : Fin m → ℝ := fun i =>
          ((uvPolyRhs T i : ℝ) - ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j) /
            (∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j)
        obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image C_hit stepVal hC_ne
        let tStar := stepVal iStar
        have hiStar_pos : 0 < ∑ j : Fin d, (uvPolyRow T iStar j : ℝ) * u j :=
          (Finset.mem_filter.mp hiStar_mem).2
        have hiStar_ntight : iStar ∉ tight v := fun h => by linarith [hu_tight iStar h]
        have hiStar_gap : 0 < (uvPolyRhs T iStar : ℝ) -
            ∑ j : Fin d, (uvPolyRow T iStar j : ℝ) * v j :=
          lt_of_le_of_ne (sub_nonneg.mpr (hv iStar)) fun h => hiStar_ntight
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
        have htStar_pos : 0 < tStar := div_pos hiStar_gap hiStar_pos
        let v' : Fin d → ℝ := fun j => v j + tStar * u j
        have hdot_row : ∀ i, ∑ j : Fin d, (uvPolyRow T i j : ℝ) * v' j =
            (∑ j : Fin d, (uvPolyRow T i j : ℝ) * v j) +
            tStar * (∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j) := fun i => by
          dsimp [v']; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        have hv'_mem : v' ∈ P_poly := fun i => by
          rw [hdot_row i]; by_cases hi : i ∈ C_hit
          · have hi_pos := (Finset.mem_filter.mp hi).2
            have hmul := mul_le_mul_of_nonneg_right (hiStar_min i hi) hi_pos.le
            change tStar * (∑ j, (uvPolyRow T i j : ℝ) * u j) ≤
              stepVal i * (∑ j, (uvPolyRow T i j : ℝ) * u j) at hmul
            dsimp [stepVal] at hmul; rw [div_mul_cancel₀ _ hi_pos.ne'] at hmul; linarith
          · have hi_np : ∑ j : Fin d, (uvPolyRow T i j : ℝ) * u j ≤ 0 := by
              by_contra hgt; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
            linarith [hv i, mul_nonpos_of_nonneg_of_nonpos htStar_pos.le hi_np]
        have hv'_obj : obj v' ≤ obj v := by
          have hdot : obj v' = obj v + tStar * obj u := by
            dsimp [obj, v']; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun x _ => by ring
          rw [hdot]; nlinarith [htStar_pos.le, hu_obj]
        have htight_sub : tight v ⊆ tight v' := fun i hi => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hdot_row i, hu_tight i hi, mul_zero, add_zero]; exact
            (Finset.mem_filter.mp hi).2⟩
        have hiStar_tight' : iStar ∈ tight v' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hdot_row iStar]; change _ + stepVal iStar * _ = _
          dsimp [stepVal]; rw [div_mul_cancel₀ _ hiStar_pos.ne']; ring⟩
        have hcard_lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨htight_sub, fun h => hiStar_ntight (h ▸ hiStar_tight')⟩)
        obtain ⟨vStar, hvStar_mem, hvStar_obj, S, hS_sub, hS_card, hS_ind⟩ :=
          ih v' hv'_mem (by omega)
        exact ⟨vStar, hvStar_mem, le_trans hvStar_obj hv'_obj, S, hS_sub, hS_card, hS_ind⟩
  obtain ⟨vStar, hvStar_mem, hvStar_obj, S, hS_sub, hS_card, hS_ind⟩ :=
    htight_step m v0 hv0_mem (Nat.sub_le m _)
  have hdet_of_eqv : ∀ e : Fin d ≃ S,
      (fun i j : Fin d => uvPolyRow T (e i).1 j).det ≠ 0 := fun e h0 => by
    let M0 : Matrix (Fin d) (Fin d) ℝ := (fun i j : Fin d => uvPolyRow T (e i).1 j).map
      (Rat.castHom ℝ)
    have hM0_det : M0.det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    rw [← Matrix.det_transpose] at hM0_det
    obtain ⟨w, hw_ne, hw_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hM0_det
    have hind' := (linearIndependent_equiv e.symm).mpr hS_ind
    have hsum_w : ∑ i : Fin d, w i • (fun j : Fin d => (uvPolyRow T (e i).1 j : ℝ)) = 0 := by
      ext j; have hj := congrFun hw_mul j
      simpa [Matrix.mulVec, dotProduct, M0, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hj
    exact hw_ne (funext ((Fintype.linearIndependent_iff.mp hind') w hsum_w))
  let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
  let M_Q : Matrix (Fin d) (Fin d) ℚ := fun i j => uvPolyRow T (eS i).1 j
  let r_Q : Fin d → ℚ := fun i => uvPolyRhs T (eS i).1
  let M_R : Matrix (Fin d) (Fin d) ℝ := M_Q.map (Rat.castHom ℝ)
  have hM_Q_det : M_Q.det ≠ 0 := hdet_of_eqv eS; have hM_R_det : M_R.det ≠ 0 := by
    have heq : M_R.det = ((Rat.castHom ℝ) M_Q.det) := (RingHom.map_det (Rat.castHom ℝ) M_Q).symm
    rw [heq]; exact_mod_cast hM_Q_det
  let v_Q : Fin d → ℚ := (M_Q.det)⁻¹ • (M_Q.adjugate *ᵥ r_Q)
  have hv_Q_eq : (fun j : Fin d => (v_Q j : ℝ)) = vStar := by
    have hMul_Q : M_Q *ᵥ v_Q = r_Q := by
      dsimp [v_Q]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hM_Q_det, one_smul]
    have hMul_R : M_R *ᵥ (fun j => (v_Q j : ℝ)) = (fun i => (r_Q i : ℝ)) := by
      ext i; simpa [Matrix.mulVec, dotProduct, M_R] using
        congrArg (Rat.castHom ℝ) (congrFun hMul_Q i)
    have hvStar_eq : M_R *ᵥ vStar = (fun i => (r_Q i : ℝ)) := by
      ext i; simpa [Matrix.mulVec, dotProduct, M_R, M_Q, r_Q] using
        (Finset.mem_filter.mp (hS_sub (eS i).2)).2
    have hdiff : M_R *ᵥ ((fun j => (v_Q j : ℝ)) - vStar) = 0 := by
      rw [Matrix.mulVec_sub, hMul_R, hvStar_eq, sub_self]
    have hadj := congrArg (M_R.adjugate *ᵥ ·) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    ext j; have hj := congrFun hadj j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hj
    linarith [hj.resolve_left hM_R_det]
  have hv_Q_feas : ∀ i : Fin m, ∑ j : Fin d, uvPolyRow T i j * v_Q j ≤ uvPolyRhs T i :=
    fun i => by have hR := hvStar_mem i; rw [← hv_Q_eq] at hR; exact_mod_cast hR
  let l_cand : Fin T.X → ℚ := fun x => v_Q ⟨x.1, by omega⟩
  have hl_mem : l_cand ∈ guardCols T := by
    dsimp [guardCols]; refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card⟩, ?_⟩)
    simp only [hS_card, ↓reduceDIte]
    change (if M_Q.det ≠ 0 then if ∀ i, ∑ j, uvPolyRow T i j * v_Q j ≤ uvPolyRhs T i then
      fun x => v_Q ⟨x.1, by omega⟩ else fun _ => 1 else fun _ => 1) = l_cand
    simp only [hM_Q_det, ↓reduceIte, hv_Q_feas]
  refine ⟨l_cand, hl_mem, ?_⟩
  have hobj_eq : ∑ x : Fin T.X, p x * (l_cand x : ℝ) = obj vStar := by
    dsimp [l_cand, obj]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [← hv_Q_eq]
  have hv0_obj : obj v0 = ∑ x : Fin T.X, p x * l0 (fun _ => x) := by
    dsimp [obj, v0]; refine Finset.sum_congr rfl (fun x _ => ?_)
    have hx : (⟨x.1, by omega⟩ : Fin d).1 < T.X := x.2; simp [hx]
  linarith
private lemma isProbDist_convex (n : ℕ) : Convex ℝ { q : Fin n → ℝ | IsProbDist q } :=
  fun a ha b hb c1 c2 hc1 hc2 hsum =>
  ⟨fun i => add_nonneg (mul_nonneg hc1 (ha.1 i)) (mul_nonneg hc2 (hb.1 i)), by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ha.2, hb.2]; linarith⟩
private lemma isProbDist_isCompact (n : ℕ) : IsCompact { q : Fin n → ℝ | IsProbDist q } :=
  (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset
    ((isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
     (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const))
    (fun q hq i _ => ⟨hq.1 i, isProbDist_le_one hq i⟩)
private lemma polytope_dominates_of_dual_min {X A : ℕ} (hX : 0 < X) (hA : 0 < A)
    (v : Fin A → Fin X → ℝ) (y : Fin X → ℝ)
    (hdual : ∀ r : Fin X → ℝ, IsProbDist r → ∃ a : Fin A, ∑ x, r x * v a x ≤ ∑ x, r x * y x) :
    ∃ μ : Fin A → ℝ, IsProbDist μ ∧ ∀ x : Fin X, ∑ a : Fin A, μ a * v a x ≤ y x := by
  let Xs : Set (Fin A → ℝ) := { μ | IsProbDist μ }; let Ys : Set (Fin X → ℝ) := { r | IsProbDist r }
  let Φ : (Fin A → ℝ) → (Fin X → ℝ) → ℝ := fun μ r =>
    ∑ x : Fin X, r x * ((∑ a : Fin A, μ a * v a x) - y x)
  have hXne : Xs.Nonempty := ⟨fun a => if a.1 = 0 then 1 else 0,
    fun a => by split_ifs <;> norm_num, by simp [Finset.sum_ite_eq']⟩
  have hYne : Ys.Nonempty := ⟨fun x => if x.1 = 0 then 1 else 0,
    fun x => by split_ifs <;> norm_num, by simp [Finset.sum_ite_eq']⟩
  have hcont_r : ∀ r, Continuous (fun μ => Φ μ r) := fun r => continuous_finsetSum _ (fun x _ =>
    continuous_const.mul ((continuous_finsetSum _ (fun a _ =>
      (continuous_apply a).mul continuous_const)).sub continuous_const))
  have hcont_μ : ∀ μ, Continuous (fun r => Φ μ r) := fun μ =>
    continuous_finsetSum _ (fun x _ => (continuous_apply x).mul continuous_const)
  have hlin_μ : ∀ r, QuasiconvexOn ℝ Xs (fun μ => Φ μ r) := fun r =>
    (ConvexOn.quasiconvexOn ⟨isProbDist_convex A, fun μ1 _ μ2 _ c1 c2 _ _ hsum => le_of_eq (by
      dsimp [Φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ht : ∀ x : Fin X, r x * ((∑ a : Fin A, (c1 * μ1 a + c2 * μ2 a) * v a x) - y x) =
          c1 * (r x * ((∑ a : Fin A, μ1 a * v a x) - y x)) +
          c2 * (r x * ((∑ a : Fin A, μ2 a * v a x) - y x)) := fun x => by
        have h1 : y x = (c1 + c2) * y x := by rw [hsum, one_mul]
        have h2 : ∑ a : Fin A, (c1 * μ1 a + c2 * μ2 a) * v a x =
            c1 * (∑ a, μ1 a * v a x) + c2 * (∑ a, μ2 a * v a x) := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [h2]; (conv_lhs => rw [h1]); ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum])⟩)
  have hlin_r : ∀ μ, QuasiconcaveOn ℝ Ys (fun r => Φ μ r) := fun μ =>
    (ConcaveOn.quasiconcaveOn ⟨isProbDist_convex X, fun r1 _ r2 _ c1 c2 _ _ _ => le_of_eq (by
      dsimp [Φ]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum])⟩)
  obtain ⟨μS, hμS, rS, hrS, hsad⟩ := Sion.exists_isSaddlePointOn hXne (isProbDist_convex A)
    (isProbDist_isCompact A) (fun r _ => (hcont_r r).continuousOn.lowerSemicontinuousOn)
    (fun r _ => hlin_μ r) (isProbDist_convex X) hYne (isProbDist_isCompact X)
    (fun μ _ => (hcont_μ μ).continuousOn.upperSemicontinuousOn) (fun μ _ => hlin_r μ)
  obtain ⟨x0, _, hx0⟩ := Finset.exists_max_image Finset.univ
    (fun x : Fin X => (∑ a : Fin A, μS a * v a x) - y x) (fin_univ_nonempty hX)
  let rx0 : Fin X → ℝ := fun x => if x = x0 then 1 else 0
  have hrx0 : rx0 ∈ Ys := ⟨fun x => by dsimp [rx0]; split_ifs <;> norm_num, by simp [rx0]⟩
  obtain ⟨a0, ha0⟩ := hdual rS hrS; let μ0 : Fin A → ℝ := fun a => if a = a0 then 1 else 0
  have hμ0 : μ0 ∈ Xs := ⟨fun a => by dsimp [μ0]; split_ifs <;> norm_num, by simp [μ0]⟩
  have hΦ_le : Φ μ0 rS ≤ 0 := by
    dsimp [Φ, μ0]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have heq : (∑ x, rS x * ∑ a, (if a = a0 then (1 : ℝ) else 0) * v a x) =
        ∑ x, rS x * v a0 x := Finset.sum_congr rfl (fun x _ => by simp)
    rw [heq]; linarith
  have hmax_le0 : Φ μS rx0 ≤ 0 :=
    le_trans (hsad μS hμS rx0 hrx0) (le_trans (hsad μ0 hμ0 rS hrS) hΦ_le)
  have hrx0_eq : Φ μS rx0 = (∑ a : Fin A, μS a * v a x0) - y x0 := by dsimp [Φ, rx0]; simp
  exact ⟨μS, hμS, fun x => by have := hx0 x (Finset.mem_univ x); linarith⟩
lemma gHat_eq_inf_guardCols (T : LossTable) (p : Fin T.X → ℝ) (hp : IsProbDist p) :
    gHat T p = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨fun _ => 1, guardCols_nonempty T⟩⟩)
      (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ)) := by
  classical
  let G_set : Finset (guardCols T) := Finset.univ
  have hG_ne : G_set.Nonempty := ⟨⟨fun _ => 1, guardCols_nonempty T⟩, Finset.mem_univ _⟩
  let m0 := G_set.inf' hG_ne (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
  apply le_antisymm
  · obtain ⟨lStar, _, hlStar⟩ := Finset.exists_mem_eq_inf' hG_ne
      (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
    rw [← hlStar]; have huv := (guardCols_isUpperVector T lStar.1 lStar.2).2
    refine csSup_le (by
      refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
        ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, ?_⟩; simp) ?_
    rintro v ⟨n, hn, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
    let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X :=
      { toFun := fun w => w 0, invFun := fun x _ => x,
        left_inv := fun w => funext fun t => by rw [word_pnat1_eq0 w t],
        right_inv := fun _ => rfl }
    have hstep : ∀ i : Fin n, g T (ps i) ≤ ∑ x : Fin T.X, ps i x * (lStar.1 x : ℝ) := fun i => by
      let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => ps i (w 0)
      have hμ : IsProbDist μ := ⟨fun w => (hps i).1 (w 0),
        (Fintype.sum_equiv e1 _ (ps i) (fun _ => rfl)).trans (hps i).2⟩
      have hupp := huv.2.2 μ hμ; rw [ch05_fin_sum_pnat_one] at hupp
      have hmarg : (fun x => ∑ w : Word T.X (1 : ℕ+).1, if w 0 = x then μ w else 0) = ps i := by
        ext x; let wx : Word T.X (1 : ℕ+).1 := fun _ => x
        rw [Finset.sum_eq_single wx (fun w _ hw => by
          simp [show w 0 ≠ x from fun h =>
            hw (funext fun t => (congrArg w (word_pnat1_eq0 w t)).trans h)])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp [μ, wx]
      rw [hmarg] at hupp
      exact le_trans hupp (le_of_eq (Fintype.sum_equiv e1 (fun w => μ w * (lStar.1 (w 0) : ℝ))
        (fun x => ps i x * (lStar.1 x : ℝ)) (fun _ => rfl)))
    calc ∑ i : Fin n, lam i * g T (ps i)
        ≤ ∑ i : Fin n, lam i * ∑ x : Fin T.X, ps i x * (lStar.1 x : ℝ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hlam.1 i))
      _ = ∑ x : Fin T.X, (∑ i : Fin n, lam i * ps i x) * (lStar.1 x : ℝ) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ x : Fin T.X, p x * (lStar.1 x : ℝ) := by
          refine Finset.sum_congr rfl (fun x _ => by rw [hsplit x])
  · by_contra hlt
    have hm0_gt : gHat T p < m0 := lt_of_not_ge hlt; let E := (Fin T.X → ℝ) × ℝ
    let K : Set E := { pt | IsProbDist pt.1 ∧ 0 ≤ pt.2 ∧ pt.2 ≤ gHat T pt.1 }; let nK := T.X + 1
    let D_box : Set ((Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) :=
      { tr | (∀ i, 0 ≤ tr.1 i ∧ tr.1 i ≤ 1) ∧ ∑ i, tr.1 i = 1 ∧
        (∀ i x, 0 ≤ tr.2.1 i x ∧ tr.2.1 i x ≤ 1) ∧ (∀ i, ∑ x, tr.2.1 i x = 1) ∧
        0 ≤ tr.2.2 ∧ tr.2.2 ≤ ∑ i, tr.1 i * g T (tr.2.1 i) }
    have hg_cont : Continuous (g T) := by
      unfold g h_q; refine Continuous.finset_sup'_apply _ (fun q _ => ?_)
      refine Continuous.finset_inf'_apply _ (fun a _ => ?_)
      exact continuous_finsetSum _ (fun x _ => (continuous_apply x).mul continuous_const)
    have hD_closed : IsClosed D_box := by
      let c1 := fun (i : Fin nK) (tr : (Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) => tr.1 i
      let c2 := fun (i : Fin nK) (tr : (Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) => tr.2.1 i
      have hc1 : ∀ i, Continuous (c1 i) := fun i => (continuous_apply i).comp continuous_fst
      have hc2 : ∀ i, Continuous (c2 i) := fun i =>
        (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      refine (isClosed_iInter fun i => (isClosed_le continuous_const (hc1 i)).inter
        (isClosed_le (hc1 i) continuous_const)).inter <|
        (isClosed_eq (continuous_finsetSum _ fun i _ => hc1 i) continuous_const).inter <|
        (isClosed_iInter fun i => isClosed_iInter fun x =>
          (isClosed_le continuous_const ((continuous_apply x).comp (hc2 i))).inter
          (isClosed_le ((continuous_apply x).comp (hc2 i)) continuous_const)).inter <|
        (isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun x _ =>
          (continuous_apply x).comp (hc2 i)) continuous_const).inter <|
        (isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
        (isClosed_le (continuous_snd.comp continuous_snd)
          (continuous_finsetSum _ fun i _ => (hc1 i).mul (hg_cont.comp (hc2 i))))
    have hD_compact : IsCompact D_box :=
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod
        ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
          isCompact_Icc)).of_isClosed_subset hD_closed fun tr htr =>
        ⟨fun i _ => htr.1 i, ⟨fun i _ x _ => htr.2.2.1 i x, htr.2.2.2.2.1, le_trans htr.2.2.2.2.2
          (le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (g_le_one T ⟨fun x => (htr.2.2.1 i x).1, htr.2.2.2.1 i⟩) (htr.1 i).1)
            (by simp [htr.2.1]))⟩⟩
    have hproj1_cont : Continuous
        (fun tr : (Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ =>
          fun x => ∑ i : Fin nK, tr.1 i * tr.2.1 i x) :=
      continuous_pi fun x => continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul
          ((continuous_apply x).comp ((continuous_apply i).comp
            (continuous_fst.comp continuous_snd)))
    let projE : ((Fin nK → ℝ) × (Fin nK → Fin T.X → ℝ) × ℝ) → E :=
      fun tr => (fun x => ∑ i : Fin nK, tr.1 i * tr.2.1 i x, tr.2.2)
    have hproj_cont : Continuous projE := hproj1_cont.prodMk (continuous_snd.comp continuous_snd)
    have hK_eq_img : K = projE '' D_box := by
      ext pt; constructor
      · rintro ⟨hpt1, hpt2_0, hpt2_le⟩
        let D_p := D_box ∩ { tr | (fun x => ∑ i : Fin nK, tr.1 i * tr.2.1 i x) = pt.1 }
        have hDp_comp : IsCompact D_p :=
          hD_compact.of_isClosed_subset
            (hD_compact.isClosed.inter (isClosed_eq hproj1_cont continuous_const))
            Set.inter_subset_left
        have hDp_ne : D_p.Nonempty := by
          refine ⟨(fun i => if i.1 = 0 then 1 else 0, fun _ => pt.1, 0),
            ⟨fun i => by split_ifs <;> norm_num, by simp, fun _ x => ⟨hpt1.1 x,
              isProbDist_le_one hpt1 x⟩, fun _ => hpt1.2, le_rfl, by
              simp [g_nonneg T hpt1.1]⟩, funext fun x => by simp⟩
        obtain ⟨tr_m, htr_m_mem, htr_m_max⟩ := hDp_comp.exists_isMaxOn hDp_ne
          (continuous_snd.comp continuous_snd).continuousOn
        have hsup_eq : gHat T pt.1 ≤ ∑ i : Fin nK, tr_m.1 i * g T (tr_m.2.1 i) := by
          refine csSup_le (by
            refine ⟨g T pt.1, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1,
              fun _ => pt.1, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hpt1,
                fun _ => by simp⟩, by simp⟩) ?_
          rintro v ⟨n, hn, hn_le, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
          let lam' : Fin nK → ℝ := fun i => if h : i.1 < n then lam ⟨i.1, h⟩ else 0
          let ps' : Fin nK → Fin T.X → ℝ := fun i => if h : i.1 < n then ps ⟨i.1, h⟩ else pt.1
          have hpad_sum : ∀ (fK : Fin nK → ℝ) (fn : Fin n → ℝ),
              (∀ (i : Fin nK) (h : i.1 < n), fK i = fn ⟨i.1, h⟩) →
              (∀ i : Fin nK, ¬ i.1 < n → fK i = 0) → ∑ i : Fin nK, fK i = ∑ i : Fin n, fn i :=
            fun fK fn h1 h0 => by
            rw [← Finset.sum_filter_of_ne (p := fun i : Fin nK => i.1 < n)
              (fun i _ hi hnz => hi (by simp [h0 i hi] at hnz))]
            exact (Finset.sum_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ => (h1 ⟨i.1, lt_of_lt_of_le i.2 hn_le⟩ i.2).symm)).symm
          let v0 := ∑ i : Fin nK, lam' i * g T (ps' i)
          have htr_cand : (lam', ps', v0) ∈ D_p := ⟨⟨fun i => by
              by_cases h : i.1 < n <;> simp [lam', h, hlam.1, hlam.2],
            by rw [hpad_sum lam' lam (fun i h => by simp [lam', h])
              (fun i h => by simp [lam', h]), hlam.2],
            fun i x => by by_cases h : i.1 < n <;>
              simp [ps', h, (hps _).1 x, isProbDist_le_one, hpt1.1 x],
            fun i => by by_cases h : i.1 < n <;> simp [ps', h, (hps _).2, hpt1.2],
            Finset.sum_nonneg fun i _ => mul_nonneg
              (by by_cases h : i.1 < n <;> simp [lam', h, hlam.1])
              (g_nonneg T fun x => by
                by_cases h : i.1 < n <;> simp [ps', h, (hps _).1 x, hpt1.1 x]), le_rfl⟩,
            ext fun x => by
              rw [hpad_sum (fun i => lam' i * ps' i x) (fun i => lam i * ps i x)
                (fun i h => by simp [lam', ps', h]) (fun i h => by simp [lam', h]), hsplit x]⟩
          have hv0_eq := hpad_sum (fun i => lam' i * g T (ps' i)) (fun i => lam i * g T (ps i))
            (fun i h => by simp [lam', ps', h]) (fun i h => by simp [lam', h])
          linarith [hv0_eq, htr_m_max htr_cand, htr_m_mem.1.2.2.2.2.2]
        refine ⟨(tr_m.1, tr_m.2.1, pt.2),
          ⟨htr_m_mem.1.1, htr_m_mem.1.2.1, htr_m_mem.1.2.2.1, htr_m_mem.1.2.2.2.1,
            hpt2_0, le_trans hpt2_le hsup_eq⟩, ?_⟩
        ext <;> [exact congrFun htr_m_mem.2 _; rfl]
      · rintro ⟨tr, htr, rfl⟩
        refine ⟨⟨fun x => Finset.sum_nonneg (fun i _ => mul_nonneg (htr.1 i).1
          (htr.2.2.1 i x).1), ?_⟩, htr.2.2.2.2.1, ?_⟩
        · dsimp [projE]; rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, htr.2.2.2.1, mul_one, htr.2.1]
        · have hsplit : IsConcaveSplit T (fun x => ∑ i, tr.1 i * tr.2.1 i x) tr.1 tr.2.1 :=
            ⟨Nat.succ_pos T.X, ⟨fun i => (htr.1 i).1, htr.2.1⟩,
              fun i => ⟨fun x => (htr.2.2.1 i x).1, htr.2.2.2.1 i⟩, fun _ => rfl⟩
          exact le_trans htr.2.2.2.2.2
            (sum_mul_g_le_gHat T nK (Nat.succ_pos T.X) tr.1 tr.2.1 hsplit)
    have hK_closed : IsClosed K := by rw [hK_eq_img]; exact (hD_compact.image hproj_cont).isClosed
    have hK_conv : Convex ℝ K := by
      rintro ⟨p1, t1⟩ ⟨hp1, ht1_0, ht1_le⟩ ⟨p2, t2⟩ ⟨hp2, ht2_0, ht2_le⟩ c1 c2 hc1 hc2 hsum
      have hp_comb : IsProbDist (c1 • p1 + c2 • p2) := by
        refine ⟨fun x => add_nonneg (mul_nonneg hc1 (hp1.1 x)) (mul_nonneg hc2 (hp2.1 x)), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hp1.2, hp2.2]; linarith
      refine ⟨hp_comb, add_nonneg (mul_nonneg hc1 ht1_0) (mul_nonneg hc2 ht2_0), ?_⟩
      let lam2 : Fin 2 → ℝ := ![c1, c2]; let ps2 : Fin 2 → Fin T.X → ℝ := ![p1, p2]
      have hsplit2 : IsConcaveSplit T (c1 • p1 + c2 • p2) lam2 ps2 := by
        refine ⟨by decide, ⟨fun i => by fin_cases i <;> [exact hc1; exact hc2], by
          rw [Fin.sum_univ_two]; exact hsum⟩, fun i => by fin_cases i <;> [exact hp1; exact hp2],
          fun x => by rw [Fin.sum_univ_two]; rfl⟩
      have hconc := gHat_isConcave T (by decide : 0 < 2) hsplit2; rw [Fin.sum_univ_two] at hconc
      dsimp [lam2, ps2] at hconc
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left ht1_le hc1)
        (mul_le_mul_of_nonneg_left ht2_le hc2)) hconc
    have hnot_mem : (p, m0) ∉ K := fun h => by linarith [h.2.2]
    obtain ⟨f, u_sep, hsep_p, hsep_K⟩ :=
      geometric_hahn_banach_point_closed hK_conv hK_closed hnot_mem
    have hf_p : (p, gHat T p) ∈ K := ⟨hp, gHat_nonneg T hp, le_rfl⟩
    have hf_eq : ∀ q t, f (q, t) = (∑ x : Fin T.X, q x * f (Pi.single x 1, 0)) + t * f (0, 1) := by
      intro q t; have hdec : (q, t) = (∑ x : Fin T.X, q x • (Pi.single x 1, (0 : ℝ))) +
          t • ((0 : Fin T.X → ℝ), (1 : ℝ)) := by
        ext x
        · simp [Finset.sum_apply]
        · simp
      conv_lhs => rw [hdec]; rw [map_add, map_sum, map_smul]
      congr 1; refine Finset.sum_congr rfl (fun x _ => by rw [map_smul, smul_eq_mul])
    have hneg_alpha : 0 < -f (0, 1) := by
      have h1 := hsep_p; have h2 := hsep_K (p, gHat T p) hf_p
      rw [hf_eq p m0] at h1; rw [hf_eq p (gHat T p)] at h2; nlinarith [hm0_gt]
    let α := -f (0, 1); let l0 : Fin T.X → ℝ := fun x => (f (Pi.single x 1, 0) - u_sep) / α
    have hl0_nn : ∀ x, 0 ≤ l0 x := by
      intro x; have hxK : (Pi.single x 1, (0 : ℝ)) ∈ K :=
        ⟨fun y => by by_cases h : y = x <;> simp [h], by simp, le_rfl,
          gHat_nonneg T ⟨fun y => by by_cases h : y = x <;> simp [h], by simp⟩⟩
      have hx_sep := hsep_K _ hxK; rw [hf_eq] at hx_sep
      have hsum_single : ∑ y : Fin T.X, (Pi.single x (1 : ℝ) y) * f (Pi.single y 1, 0) =
          f (Pi.single x 1, 0) := by
        rw [Finset.sum_eq_single x (fun y _ hy => by simp [Pi.single_eq_of_ne hy])
          (fun h => (h (Finset.mem_univ _)).elim)]
        simp
      rw [hsum_single, zero_mul, add_zero] at hx_sep
      dsimp [l0]; exact div_nonneg (sub_nonneg.mpr hx_sep.le) hneg_alpha.le
    have hrhs_eq : ∀ q : Fin T.X → ℝ, IsProbDist q →
        (∑ x : Fin T.X, q x * f (Pi.single x 1, 0)) - u_sep = α * ∑ x : Fin T.X, q x * l0 x :=
      fun q hq => by
      dsimp [l0]; rw [Finset.mul_sum]
      calc (∑ x, q x * f (Pi.single x 1, 0)) - u_sep
          = ∑ x, (q x * f (Pi.single x 1, 0) - q x * u_sep) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
        _ = ∑ x, α * (q x * ((f (Pi.single x 1, 0) - u_sep) / α)) :=
            Finset.sum_congr rfl (fun x _ => by field [hneg_alpha.ne'])
    have hl0_dom : ∀ q : Fin T.X → ℝ, IsProbDist q → g T q ≤ ∑ x : Fin T.X, q x * l0 x :=
      fun q hq => by
      have hq_sep := hsep_K _ ⟨hq, gHat_nonneg T hq, le_rfl⟩; rw [hf_eq] at hq_sep
      have hle_sum : gHat T q * α < α * ∑ x : Fin T.X, q x * l0 x := by
        rw [← hrhs_eq q hq]; dsimp [α]; linarith
      exact le_trans (g_le_gHat T hq) (by nlinarith [hneg_alpha] : gHat T q ≤ _)
    have hl0_at_p : ∑ x : Fin T.X, p x * l0 x < m0 := by
      have hp_sep := hsep_p; rw [hf_eq] at hp_sep
      have hmul : α * ∑ x : Fin T.X, p x * l0 x < α * m0 := by
        rw [← hrhs_eq p hp]; dsimp [α]; linarith
      nlinarith [hneg_alpha]
    let l1 : Fin T.X → ℝ := fun x => min 1 (l0 x)
    have hl1_uv : IsUpperVector T 1 (fun w => l1 (w 0)) := by
      refine (upperVector_duality T 1 (fun w => l1 (w 0))).mpr
        ⟨fun w => le_min zero_le_one (hl0_nn (w 0)), fun w => min_le_left 1 _, ?_⟩
      have h_for_q : ∀ q : Fin T.Q, ∃ μ : Simplex T.A T.hA,
          ∀ x : Fin T.X, ∑ a : Fin T.A, μ.probs a * (T.c x q a : ℝ) ≤ l1 x := fun q => by
        obtain ⟨μS, hμS, hle⟩ := polytope_dominates_of_dual_min T.hX T.hA
          (fun a x => (T.c x q a : ℝ)) l0 (fun r hr => by
            have hg_r := hl0_dom r hr
            have hhq := Finset.le_sup' (fun q' => h_q T r q') (Finset.mem_univ q)
            obtain ⟨a0, _, ha0⟩ := Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA)
              (fun a : Fin T.A => ∑ x : Fin T.X, r x * (T.c x q a : ℝ)); exact ⟨a0, by linarith⟩)
        exact ⟨⟨μS, hμS.1, hμS.2⟩, fun x => le_min (by
          calc ∑ a : Fin T.A, μS a * (T.c x q a : ℝ) ≤ ∑ a : Fin T.A, μS a * 1 :=
                Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
                  (by exact_mod_cast (T.h_bounds x q a).2) (hμS.1 a))
            _ = 1 := by simp [hμS.2]) (hle x)⟩
      refine ⟨fun q _ => Classical.choose (h_for_q (q 0)), fun u q => ?_⟩
      rw [ch05_fin_sum_pnat_one]; exact Classical.choose_spec (h_for_q (q 0)) (u 0)
    obtain ⟨l_cand, hl_cand_mem, hl_cand_le⟩ := exists_guardCol_le_upperVector T p hp _ hl1_uv
    have hm0_le_cand : m0 ≤ ∑ x : Fin T.X, p x * (l_cand x : ℝ) :=
      Finset.inf'_le (fun l : guardCols T => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
        (Finset.mem_univ (⟨l_cand, hl_cand_mem⟩ : guardCols T))
    have hl1_le_l0 : ∑ x : Fin T.X, p x * l1 x ≤ ∑ x : Fin T.X, p x * l0 x :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (min_le_right 1 _) (hp.1 x))
    have hcand : ∑ x : Fin T.X, p x * (l_cand x : ℝ) ≤ ∑ x : Fin T.X, p x * l0 x := by
      simpa using le_trans hl_cand_le hl1_le_l0
    have hm0_lt_m0 : m0 < m0 := lt_of_le_of_lt (le_trans hm0_le_cand hcand) hl0_at_p
    exact lt_irrefl m0 hm0_lt_m0
lemma gHat_dirac_zero (T : LossTable) (x0 : Fin T.X) :
    gHat T (fun x => if x = x0 then 1 else 0) = 0 := by
  let dx : Fin T.X → ℝ := fun x => if x = x0 then 1 else 0
  have hdx : IsProbDist dx := isProbDist_dirac x0; apply le_antisymm _ (gHat_nonneg T hdx)
  refine csSup_le (by
    refine ⟨0, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => dx,
      ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hdx, fun _ => by simp⟩, ?_⟩; simp) ?_
  rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
  refine le_of_eq (Finset.sum_eq_zero (fun i _ => ?_)); by_cases hi : lam i = 0
  · rw [hi, zero_mul]
  · have hlam_pos : 0 < lam i := lt_of_le_of_ne (hlam.1 i) (Ne.symm hi)
    have hps_eq : ps i = dx := by
      ext x; by_cases hx : x = x0
      · subst hx
        have hsum_le : ∑ j : Fin n, lam j * ps j x = 1 := by simpa [dx] using hsplit x
        by_contra hne; have hlt : ps i x < 1 := lt_of_le_of_ne (isProbDist_le_one (hps i) x) hne
        have hle1 : ∀ j, lam j * ps j x ≤ lam j := fun j =>
          mul_le_of_le_one_right (hlam.1 j) (isProbDist_le_one (hps j) x)
        have hlt_i : lam i * ps i x < lam i := mul_lt_of_lt_one_right hlam_pos hlt
        have hsum_lt : ∑ j : Fin n, lam j * ps j x < ∑ j : Fin n, lam j :=
          Finset.sum_lt_sum (fun j _ => hle1 j) ⟨i, Finset.mem_univ _, hlt_i⟩
        linarith [hlam.2]
      · have hsum_0 : ∑ j : Fin n, lam j * ps j x = 0 := by simpa [dx, hx] using hsplit x
        have hnn : ∀ j, 0 ≤ lam j * ps j x := fun j => mul_nonneg (hlam.1 j) ((hps j).1 x)
        have hi0 : lam i * ps i x = 0 := by
          apply le_antisymm _ (hnn i)
          calc lam i * ps i x ≤ ∑ j : Fin n, lam j * ps j x :=
                Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
            _ = 0 := hsum_0
        have hps0 : ps i x = 0 := (mul_eq_zero.mp hi0).resolve_left hi; simp [dx, hx, hps0]
    rw [hps_eq]; have hg0 : g T dx = 0 := by
      apply le_antisymm _ (g_nonneg T hdx.1)
      refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      obtain ⟨a0, ha0⟩ := T.h_row_min x0 q
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ a0)) ?_; simp [dx, ha0]
    rw [hg0, mul_zero]

/-- Explicit scaled guard table `T_s` (§20.8): appends one guard question `G` whose columns
    are the finite rational vertices `guardCols T` scaled by `s ∈ [0, 1]`. -/
noncomputable def scaledGuardTable (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    LossTable :=
  let cols := guardCols T
  have hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
  let eCols : Fin cols.card ≃ cols := (Fintype.equivFin cols).symm
  { X := T.X Q := T.Q + 1 A := max T.A cols.card hX := T.hX
    hQ := Nat.succ_pos T.Q hA := lt_of_lt_of_le T.hA (le_max_left _ _)
    c := fun x q a => if hq : q.1 < T.Q then T.c x ⟨q.1, hq⟩ ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩ else
        s * (eCols ⟨a.1 % cols.card, Nat.mod_lt _ hcols_pos⟩).1 x
    h_bounds := fun x q a => by
      dsimp; split_ifs with hq
      · exact T.h_bounds x ⟨q.1, hq⟩ ⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩
      · have hb := (guardCols_isUpperVector T _ (eCols _).2).1 x
        exact ⟨mul_nonneg hs0 hb.1, by nlinarith⟩
    h_row_min := fun x q => by
      by_cases hq : q.1 < T.Q
      · obtain ⟨a0, ha0⟩ := T.h_row_min x ⟨q.1, hq⟩
        refine ⟨⟨a0.1, lt_of_lt_of_le a0.2 (le_max_left _ _)⟩, ?_⟩
        dsimp; simp only [hq, ↓reduceDIte]
        have hmod : (⟨a0.1 % T.A, Nat.mod_lt _ T.hA⟩ : Fin T.A) = a0 := by
          ext; exact Nat.mod_eq_of_lt a0.2
        rw [hmod, ha0]
      · have hdx := gHat_eq_inf_guardCols T (fun y => if y = x then 1 else 0) (isProbDist_dirac x)
        rw [gHat_dirac_zero] at hdx; have hG_ne : (Finset.univ : Finset (guardCols T)).Nonempty :=
          ⟨⟨fun _ => 1, guardCols_nonempty T⟩, Finset.mem_univ _⟩
        obtain ⟨l0, _, hl0⟩ := Finset.exists_mem_eq_inf' hG_ne
          (fun l : guardCols T => ∑ y : Fin T.X, (if y = x then (1 : ℝ) else 0) * (l.1 y : ℝ))
        have hl0_R : (l0.1 x : ℝ) = 0 := by simpa using hl0.trans hdx.symm
        have hl0_Q : l0.1 x = 0 := by { exact_mod_cast hl0_R }; let a0 := (Fintype.equivFin cols) l0
        refine ⟨⟨a0.1, lt_of_lt_of_le a0.2 (le_max_right _ _)⟩, ?_⟩
        dsimp; simp only [hq, ↓reduceDIte]
        have hmod : (⟨a0.1 % cols.card, Nat.mod_lt _ hcols_pos⟩ : Fin cols.card) = a0 := by
          ext; exact Nat.mod_eq_of_lt a0.2
        rw [hmod]; have heq : eCols a0 = l0 := by dsimp [eCols, a0]; simp
        rw [heq, hl0_Q, mul_zero] }
private lemma scaledGuard_g_formula (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (p : Fin T.X → ℝ) (hp : IsProbDist p) :
    g (scaledGuardTable T s hs0 hs1) p = max (g T p) ((s : ℝ) * gHat T p) := by
  let Ts := scaledGuardTable T s hs0 hs1; let cols := guardCols T
  have hTsQ : Ts.Q = T.Q + 1 := rfl
  have hcols_pos : 0 < cols.card := Finset.card_pos.mpr (guardCols_nonempty T)
  let eCols : Fin cols.card ≃ cols := (Fintype.equivFin cols).symm
  have hq_old : ∀ q : Fin T.Q, h_q Ts p ⟨q.1, by rw [hTsQ]; omega⟩ = h_q T p q := by
    intro q; apply le_antisymm
    · refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
      let a' : Fin Ts.A := ⟨a.1, lt_of_lt_of_le a.2 (le_max_left _ _)⟩; have hle := Finset.inf'_le
        (fun act : Fin Ts.A => ∑ x : Fin T.X, p x * (Ts.c x ⟨q.1, by omega⟩ act : ℝ))
        (Finset.mem_univ a')
      have heq : (∑ x : Fin T.X, p x * (Ts.c x ⟨q.1, by rw [hTsQ]; omega⟩ a' : ℝ)) =
          ∑ x : Fin T.X, p x * (T.c x q a : ℝ) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp [Ts, scaledGuardTable, a']; simp only [q.2, ↓reduceDIte]
        have hmod : (⟨a.1 % T.A, Nat.mod_lt _ T.hA⟩ : Fin T.A) = a := by
          ext; exact Nat.mod_eq_of_lt a.2
        rw [hmod]
      linarith
    · refine Finset.le_inf' (fin_univ_nonempty Ts.hA) _ (fun a' _ => ?_)
      let a : Fin T.A := ⟨a'.1 % T.A, Nat.mod_lt _ T.hA⟩
      have hle := Finset.inf'_le (fun act : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q act : ℝ))
        (Finset.mem_univ a)
      have heq : (∑ x : Fin T.X, p x * (Ts.c x ⟨q.1, by rw [hTsQ]; omega⟩ a' : ℝ)) =
          ∑ x : Fin T.X, p x * (T.c x q a : ℝ) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        dsimp [Ts, scaledGuardTable]; simp only [q.2, ↓reduceDIte]; rfl
      linarith
  have hq_guard : h_q Ts p ⟨T.Q, by rw [hTsQ]; omega⟩ = (s : ℝ) * gHat T p := by
    rw [gHat_eq_inf_guardCols T p hp]; have hG_ne : (Finset.univ : Finset cols).Nonempty :=
      ⟨⟨fun _ => 1, guardCols_nonempty T⟩, Finset.mem_univ _⟩
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Rat.cast_nonneg.mpr hs0
    have hval_a : ∀ (a' : Fin Ts.A) (l : cols),
        (Fintype.equivFin cols).symm ⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩ = l →
        (∑ x : Fin T.X, p x * (Ts.c x ⟨T.Q, by rw [hTsQ]; omega⟩ a' : ℝ)) =
          (s : ℝ) * ∑ x : Fin T.X, p x * (l.1 x : ℝ) := fun a' l hl => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp [Ts, scaledGuardTable]; simp only [Nat.lt_irrefl T.Q, ↓reduceDIte]
      change p x * ((s * ((Fintype.equivFin cols).symm
        ⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩).1 x : ℚ) : ℝ) = _
      rw [hl]; push_cast; ring
    apply le_antisymm
    · obtain ⟨l, _, hl_min⟩ := Finset.exists_mem_eq_inf' hG_ne
        (fun l : cols => ∑ x : Fin T.X, p x * (l.1 x : ℝ))
      rw [hl_min]; let k := (Fintype.equivFin cols) l
      let a' : Fin Ts.A := ⟨k.1, lt_of_lt_of_le k.2 (le_max_right _ _)⟩; have hle := Finset.inf'_le
        (fun act : Fin Ts.A => ∑ x : Fin T.X, p x * (Ts.c x ⟨T.Q, by rw [hTsQ]; omega⟩ act : ℝ))
        (Finset.mem_univ a')
      have heq := hval_a a' l (by
        have hmod : (⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩ : Fin cols.card) = k := by
          ext; exact Nat.mod_eq_of_lt k.2
        rw [hmod]; exact (Fintype.equivFin cols).symm_apply_apply l)
      linarith
    · refine Finset.le_inf' (fin_univ_nonempty Ts.hA) _ (fun a' _ => ?_)
      let l := (Fintype.equivFin cols).symm ⟨a'.1 % cols.card, Nat.mod_lt _ hcols_pos⟩
      have hle := Finset.inf'_le (fun l' : cols => ∑ x : Fin T.X, p x * (l'.1 x : ℝ))
        (Finset.mem_univ l)
      have hmul := mul_le_mul_of_nonneg_left hle hs_nn; linarith [hval_a a' l rfl]
  apply le_antisymm
  · refine Finset.sup'_le (fin_univ_nonempty Ts.hQ) _ (fun q' _ => ?_)
    by_cases hlt : q'.1 < T.Q
    · have hq_eq : q' = ⟨q'.1, by rw [hTsQ]; omega⟩ := Fin.ext rfl
      rw [hq_eq, hq_old ⟨q'.1, hlt⟩]
      exact le_trans (Finset.le_sup' (fun q : Fin T.Q => h_q T p q) (Finset.mem_univ ⟨q'.1, hlt⟩))
        (le_max_left _ _)
    · have hq_eq : q' = ⟨T.Q, by rw [hTsQ]; omega⟩ := Fin.ext (by
        have hltQ : q'.1 < T.Q + 1 := by rw [← hTsQ]; exact q'.2
        omega)
      rw [hq_eq, hq_guard]; exact le_max_right _ _
  · refine max_le ?_ ?_
    · refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      rw [← hq_old q]; exact Finset.le_sup' (fun q' : Fin Ts.Q => h_q Ts p q')
        (Finset.mem_univ ⟨q.1, by rw [hTsQ]; omega⟩)
    · rw [← hq_guard]
      exact Finset.le_sup' (fun q' : Fin Ts.Q => h_q Ts p q')
        (Finset.mem_univ ⟨T.Q, by rw [hTsQ]; omega⟩)

/-- Exact `(20.5)` invariance and rate transitions of the scaled guard table `T_s` (§20.8). -/
theorem scaled_guard_invariance (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let Ts := scaledGuardTable T s hs0 hs1
    (∀ p, IsProbDist p → g Ts p = max (g T p) ((s : ℝ) * gHat T p) ∧
      g T p ≤ gHat T p ∧ gHat T p ≤ (T.Q : ℝ) * g T p ∧ gHat Ts p = gHat T p) ∧
    ((s : ℝ) ≤ 1 / (T.Q : ℝ) → (∀ p, IsProbDist p → g Ts p = g T p) ∧
      ∀ (D : ℚ) (hD0 : 0 ≤ D) (_ : D ≤ 1), (∀ b : ℕ+, V_b Ts b = V_b T b ∧ R_b Ts b D = R_b T b D) ∧
        R_J Ts D hD0 = R_J T D hD0 ∧ R_C Ts D hD0 = R_C T D hD0 ∧ R_L Ts D hD0 = R_L T D hD0) ∧
    (s = 1 → (∀ p, IsProbDist p → g Ts p = gHat T p ∧ gHat Ts p = g Ts p) ∧
      ∀ (D : ℚ) (hD0 : 0 ≤ D) (_ : D ≤ 1),
        R_J Ts D hD0 = R_C Ts D hD0 ∧ R_C Ts D hD0 = R_C T D hD0) := by
  intro Ts; have hQ_pos : (0 : ℝ) < (T.Q : ℝ) := Nat.cast_pos.mpr T.hQ
  have hg_props : ∀ p, IsProbDist p → g Ts p = max (g T p) ((s : ℝ) * gHat T p) ∧
      g T p ≤ gHat T p ∧ gHat T p ≤ (T.Q : ℝ) * g T p ∧
      gHat Ts p = gHat T p := by
    intro p hp; have hgs := scaledGuard_g_formula T s hs0 hs1 p hp; have hle := g_le_gHat T hp
    have hQ_bound : gHat T p ≤ (T.Q : ℝ) * g T p := by
      refine csSup_le (by
        refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
          ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
            fun _ => by simp⟩, by simp⟩) ?_
      rintro v ⟨n, hn, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
      have hhq_conc : ∀ q : Fin T.Q, ∑ i : Fin n, lam i * h_q T (ps i) q ≤ h_q T p q := by
        intro q; refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
        calc ∑ i : Fin n, lam i * h_q T (ps i) q
            ≤ ∑ i : Fin n, lam i * ∑ x : Fin T.X, ps i x * (T.c x q a : ℝ) :=
              Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
                (Finset.inf'_le _ (Finset.mem_univ a)) (hlam.1 i))
          _ = ∑ x : Fin T.X, (∑ i : Fin n, lam i * ps i x) * (T.c x q a : ℝ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun i _ => by ring)
          _ = ∑ x : Fin T.X, p x * (T.c x q a : ℝ) := by
              refine Finset.sum_congr rfl (fun x _ => by rw [hsplit x])
      calc ∑ i : Fin n, lam i * g T (ps i)
          ≤ ∑ i : Fin n, lam i * ∑ q : Fin T.Q, h_q T (ps i) q := by
            refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (hlam.1 i))
            refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
            exact Finset.single_le_sum (fun q' _ => h_q_nonneg T (hps i).1 q') (Finset.mem_univ q)
        _ = ∑ q : Fin T.Q, ∑ i : Fin n, lam i * h_q T (ps i) q := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ q : Fin T.Q, h_q T p q := Finset.sum_le_sum (fun q _ => hhq_conc q)
        _ ≤ ∑ _q : Fin T.Q, g T p := Finset.sum_le_sum (fun q _ =>
            Finset.le_sup' (fun q' => h_q T p q') (Finset.mem_univ q))
        _ = (T.Q : ℝ) * g T p := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hhat_eq : gHat Ts p = gHat T p := by
      apply le_antisymm
      · refine csSup_le (by
          refine ⟨g Ts p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1,
            fun _ => p, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
              fun _ => by simp⟩, by simp⟩) ?_
        rintro v ⟨n, hn, hn_le, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
        have hstep : ∀ i, g Ts (ps i) ≤ gHat T (ps i) := fun i => by
          rw [scaledGuard_g_formula T s hs0 hs1 (ps i) (hps i)]
          refine max_le (g_le_gHat T (hps i)) ?_
          exact mul_le_of_le_one_left (gHat_nonneg T (hps i)) (Rat.cast_le.mpr hs1)
        have hconc := gHat_isConcave T hn ⟨hn, hlam, hps, hsplit⟩
        exact le_trans (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i)
          (hlam.1 i))) hconc
      · refine csSup_le (by
          refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1,
            fun _ => p, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
              fun _ => by simp⟩, by simp⟩) ?_
        rintro v ⟨n, hn, hn_le, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
        have hstep : ∀ i, g T (ps i) ≤ g Ts (ps i) := fun i => by
          rw [scaledGuard_g_formula T s hs0 hs1 (ps i) (hps i)]; exact le_max_left _ _
        have hle_sum : ∑ i : Fin n, lam i * g T (ps i) ≤ ∑ i : Fin n, lam i * g Ts (ps i) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hlam.1 i))
        exact le_trans hle_sum (sum_mul_g_le_gHat Ts n hn lam ps ⟨hn, hlam, hps, hsplit⟩)
    exact ⟨hgs, hle, hQ_bound, hhat_eq⟩
  have hUV_eq_1 : ∀ l, IsUpperVector Ts 1 l ↔ IsUpperVector T 1 l := fun l => by
    have hhat_g : ∀ (l' : Word T.X (1 : ℕ+).1 → ℝ),
        (∀ μ : Word T.X (1 : ℕ+).1 → ℝ, IsProbDist μ →
          g T (fun x => ∑ u, if u 0 = x then μ u else 0) ≤ ∑ u, μ u * l' u) →
        ∀ p, IsProbDist p → gHat T p ≤ ∑ x, p x * l' (fun _ => x) := by
      intro l' hμ p hp
      refine csSup_le (by
        refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _), fun _ => 1, fun _ => p,
          ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
            fun _ => by simp⟩, by simp⟩) ?_
      rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
      have hstep : ∀ i, g T (ps i) ≤ ∑ x, ps i x * l' (fun _ => x) := fun i => by
        let μ : Word T.X (1 : ℕ+).1 → ℝ := fun w => ps i (w 0)
        let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
          fun w => funext fun t => by rw [word_pnat1_eq0 w t], fun _ => rfl⟩
        have hμi : IsProbDist μ := ⟨fun w => (hps i).1 (w 0),
          (Fintype.sum_equiv e1 _ (ps i) (fun _ => rfl)).trans (hps i).2⟩
        have h1 := hμ μ hμi
        have hmarg : (fun x => ∑ u : Word T.X (1 : ℕ+).1, if u 0 = x then μ u else 0) =
            ps i := by
          ext x; let wx : Word T.X (1 : ℕ+).1 := fun _ => x
          rw [Finset.sum_eq_single wx (fun w _ hw => by
            have : w 0 ≠ x := fun h => hw (funext fun t => by rw [word_pnat1_eq0 w t]; exact h)
            simp [this]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp [μ, wx]
        rw [hmarg] at h1
        have hrhs : ∑ u : Word T.X (1 : ℕ+).1, μ u * l' u = ∑ x, ps i x * l' (fun _ => x) :=
          Fintype.sum_equiv e1 _ _ (fun u => by congr 1; funext t; rw [word_pnat1_eq0 u t])
        linarith
      calc ∑ i, lam i * g T (ps i) ≤ ∑ i, lam i * ∑ x, ps i x * l' (fun _ => x) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hstep i) (hlam.1 i))
        _ = ∑ x, (∑ i, lam i * ps i x) * l' (fun _ => x) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = ∑ x, p x * l' (fun _ => x) := Finset.sum_congr rfl (fun x _ => by rw [hsplit x])
    constructor
    · rintro ⟨h0, h1, hμ⟩
      refine ⟨h0, h1, fun μ hμ_prob => ?_⟩; rw [ch05_fin_sum_pnat_one] at hμ ⊢
      have hm := marginal_isProbDist hμ_prob 0
      exact le_trans (by rw [(hg_props _ hm).1]; exact le_max_left _ _) (hμ μ hμ_prob)
    · rintro ⟨h0, h1, hμ⟩
      refine ⟨h0, h1, fun μ hμ_prob => ?_⟩; rw [ch05_fin_sum_pnat_one]
      have hm := marginal_isProbDist hμ_prob 0; rw [(hg_props _ hm).1]
      have hT_m := fun μ' hμ' => by
        have := hμ μ' hμ'; rw [ch05_fin_sum_pnat_one] at this; exact this
      have hhat := hhat_g l hT_m _ hm; have hrhs_eq :
          ∑ x : Fin T.X, (∑ u : Word T.X (1 : ℕ+).1, if u 0 = x then μ u else 0) *
            l (fun _ => x) = ∑ u : Word T.X (1 : ℕ+).1, μ u * l u := by
        let e1 : Word T.X (1 : ℕ+).1 ≃ Fin T.X := ⟨fun w => w 0, fun x _ => x,
          fun w => funext fun t => by rw [word_pnat1_eq0 w t], fun _ => rfl⟩
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
          ((Fintype.sum_equiv e1.symm _ _ (fun _ => rfl)).symm)
        let wx : Word T.X (1 : ℕ+).1 := fun _ => x
        rw [Finset.sum_eq_single wx (fun w _ hw => by
          have : w 0 ≠ x := fun h => hw (funext fun t => by rw [word_pnat1_eq0 w t]; exact h)
          simp [this]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp [e1, wx]
      refine max_le (hT_m μ hμ_prob) ?_
      exact le_trans (mul_le_of_le_one_left (gHat_nonneg T hm) (Rat.cast_le.mpr hs1))
        (by linarith [hhat, hrhs_eq])
  refine ⟨hg_props, ?_, ?_⟩
  · intro hsQ
    have hg_eq : ∀ p, IsProbDist p → g Ts p = g T p := fun p hp => by
      have ⟨h1, _, hQ_b, _⟩ := hg_props p hp; rw [h1, max_eq_left]; have hnn := gHat_nonneg T hp
      have hprod : (s : ℝ) * gHat T p ≤ (1 / (T.Q : ℝ)) * ((T.Q : ℝ) * g T p) :=
        mul_le_mul hsQ hQ_b hnn (div_nonneg zero_le_one hQ_pos.le)
      have hcancel : (1 / (T.Q : ℝ)) * ((T.Q : ℝ) * g T p) = g T p := by field_simp [hQ_pos.ne']
      linarith
    have hUV_eq : ∀ (b : ℕ+) (l : Word T.X b.1 → ℝ), IsUpperVector Ts b l ↔ IsUpperVector T b l :=
      fun b l => by
      constructor <;> rintro ⟨h0, h1, hμ⟩ <;> refine ⟨h0, h1, fun μ hμ_prob => ?_⟩
      · have := hμ μ hμ_prob
        have heq : ∑ i : Fin b.1, g Ts (fun x => ∑ u, if u i = x then μ u else 0) =
            ∑ i : Fin b.1, g T (fun x => ∑ u, if u i = x then μ u else 0) :=
          Finset.sum_congr rfl (fun i _ => hg_eq _ (marginal_isProbDist hμ_prob i))
        linarith
      · have := hμ μ hμ_prob
        have heq : ∑ i : Fin b.1, g Ts (fun x => ∑ u, if u i = x then μ u else 0) =
            ∑ i : Fin b.1, g T (fun x => ∑ u, if u i = x then μ u else 0) :=
          Finset.sum_congr rfl (fun i _ => hg_eq _ (marginal_isProbDist hμ_prob i))
        linarith
    have hRb_eq : ∀ (b : ℕ+) (D : ℚ), R_b Ts b D = R_b T b D ∧ V_b Ts b = V_b T b :=
      fun b D => by
      have hVb : V_b Ts b = V_b T b := by
        funext r; unfold V_b; congr 1; ext v; simp only [Set.mem_ofPred_eq, hUV_eq]
      have hCb : ∀ r, C_b Ts b r = C_b T b r := fun r => by unfold C_b; rw [hVb]
      exact ⟨by unfold R_b; simp_rw [hCb], hVb⟩
    refine ⟨hg_eq, fun D hD0 hD1 => ⟨fun b => ⟨(hRb_eq b D).2, (hRb_eq b D).1⟩, ?_, ?_, ?_⟩⟩
    · have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
      have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1; rw [hbs.2.2, hb.2.2]
      exact congrArg iInf (funext fun b => by rw [(hRb_eq b D).1])
    · have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
      have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
      rw [hbs.1, hbs.2.1, hb.1, hb.2.1, (hRb_eq 1 D).1]
    · have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
      have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
      rw [hbs.2.1, hb.2.1, (hRb_eq 1 D).1]
  · rintro rfl
    have hg1 : ∀ p, IsProbDist p → g Ts p = gHat T p ∧ gHat Ts p = g Ts p := fun p hp => by
      have ⟨h1, h2, _, h4⟩ := hg_props p hp
      have hs1' : g Ts p = gHat T p := by rw [h1]; push_cast; rw [one_mul, max_eq_right h2]
      exact ⟨hs1', h4.trans hs1'.symm⟩
    refine ⟨hg1, fun D hD0 hD1 => ?_⟩
    have hadd := concave_g_implies_additivity Ts D hD0 hD1 (fun p hp => (hg1 p hp).2.symm)
    have hVb1 : V_b Ts 1 = V_b T 1 := by
      funext r; unfold V_b; congr 1; ext v; simp only [Set.mem_ofPred_eq, hUV_eq_1]
    have hRb1 : R_b Ts 1 D = R_b T 1 D := by
      unfold R_b; simp_rw [show ∀ r, C_b Ts 1 r = C_b T 1 r from fun r => by unfold C_b; rw [hVb1]]
    have hb := operational_bridge_R_C_eq_R_L_eq_R_1 T D hD0 hD1
    have hbs := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
    exact ⟨hadd, by rw [hbs.1, hbs.2.1, hb.1, hb.2.1, hRb1]⟩
end ScaledGuardAndMetric
section GuardPathAndThresholds
private lemma one_sub_pow_le_mul' {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (n : ℕ) :
    1 - z ^ n ≤ (n : ℝ) * (1 - z) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : z ^ k ≤ 1 := pow_le_one₀ hz0 hz1; have hpow : z ^ (k + 1) = z * z ^ k := by ring
    push_cast; nlinarith
private lemma scaledGuard_c_bounds (T : LossTable) {s1 s2 : ℚ} (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1)
    (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) (hs12 : s1 ≤ s2)
    (x : Fin T.X) (q : Fin (T.Q + 1)) (a : Fin (max T.A (guardCols T).card)) :
    ((scaledGuardTable T s1 hs10 hs11).c x q a : ℝ) ≤
      ((scaledGuardTable T s2 hs20 hs21).c x q a : ℝ) ∧
    ((scaledGuardTable T s2 hs20 hs21).c x q a : ℝ) ≤
      ((scaledGuardTable T s1 hs10 hs11).c x q a : ℝ) + ((s2 - s1 : ℚ) : ℝ) := by
  dsimp [scaledGuardTable]; by_cases hq : q.1 < T.Q
  · simp only [hq, ↓reduceDIte]
    exact ⟨le_rfl, le_add_of_nonneg_right (Rat.cast_nonneg.mpr (sub_nonneg.mpr hs12))⟩
  · simp only [hq, ↓reduceDIte]
    have hcols_pos : 0 < (guardCols T).card := Finset.card_pos.mpr (guardCols_nonempty T)
    let e := (Fintype.equivFin (guardCols T)).symm
      ⟨a.1 % (guardCols T).card, Nat.mod_lt _ hcols_pos⟩
    have hb := (guardCols_isUpperVector T e.1 e.2).1 x
    have hb0 : (0 : ℝ) ≤ (e.1 x : ℝ) := Rat.cast_nonneg.mpr hb.1
    have hb1 : (e.1 x : ℝ) ≤ 1 := Rat.cast_le.mpr hb.2
    have hs12R : (s1 : ℝ) ≤ (s2 : ℝ) := Rat.cast_le.mpr hs12
    push_cast; exact ⟨mul_le_mul_of_nonneg_right hs12R hb0, by nlinarith⟩
lemma R_J_scaledGuard_le_log2 (T : LossTable) (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (D : ℚ) (hD0 : 0 ≤ D) :
    R_J (scaledGuardTable T s hs0 hs1) D hD0 ≤ log2 (T.X : ℝ) := by
  let Ts := scaledGuardTable T s hs0 hs1
  have hle : R_J Ts D hD0 ≤ log2 (K_J Ts 1 D hD0 : ℝ) / ((1 : ℕ+) : ℝ) :=
    ciInf_le ⟨0, fun b => div_nonneg (log2_nonneg (by exact_mod_cast K_J_ge_one Ts b D hD0))
      (Nat.cast_nonneg _)⟩ 1
  have hk_ge : (1 : ℝ) ≤ (K_J Ts 1 D hD0 : ℝ) := by exact_mod_cast K_J_ge_one Ts 1 D hD0
  have hk_le : (K_J Ts 1 D hD0 : ℝ) ≤ (T.X : ℝ) := by
    have hsp := (K_J_spec Ts 1 D hD0).1; have hx : Ts.X = T.X := rfl
    rw [hx] at hsp; exact_mod_cast by simpa using hsp
  simpa using le_trans hle (log2_le_log2 (by positivity) hk_le)
private lemma scaledGuard_R_J_mono_and_step (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {s1 s2 : ℚ} (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1)
    (hs12 : s1 ≤ s2) (hstep : s2 - s1 ≤ D) :
    R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤ R_J (scaledGuardTable T s2 hs20 hs21) D hD0 ∧
    R_J (scaledGuardTable T s2 hs20 hs21) D hD0 - R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤
      (log2 (T.X : ℝ) / (D : ℝ)) * ((s2 - s1 : ℚ) : ℝ) := by
  let Ts1 := scaledGuardTable T s1 hs10 hs11; let Ts2 := scaledGuardTable T s2 hs20 hs21
  have hmono : R_J Ts1 D hD0 ≤ R_J Ts2 D hD0 := by
    refine le_ciInf fun b => ?_
    have hK_le : K_J Ts1 b D hD0 ≤ K_J Ts2 b D hD0 := Nat.find_le <| by
      obtain ⟨h1K, cover, hcov, hdec⟩ := (K_J_spec Ts2 b D hD0).2
      refine ⟨h1K, cover, hcov, fun k => ?_⟩; obtain ⟨dec, hfeas⟩ := hdec k
      refine ⟨dec, fun x hx q => le_trans (Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          (scaledGuard_c_bounds T hs10 hs11 hs20 hs21 hs12 (x i) (q i) a).1
          ((dec q i).nonneg a)) (hfeas x hx q)⟩
    refine le_trans (ciInf_le ⟨0, fun b' => div_nonneg
      (log2_nonneg (by exact_mod_cast K_J_ge_one Ts1 b' D hD0)) (Nat.cast_nonneg _)⟩ b) ?_
    exact div_le_div_of_nonneg_right (log2_le_log2 (by exact_mod_cast K_J_ge_one Ts1 b D hD0)
      (by exact_mod_cast hK_le)) (Nat.cast_nonneg _)
  let δ : ℚ := s2 - s1; let D1 : ℚ := D - δ; have hD1 : 0 ≤ D1 := sub_nonneg.mpr hstep
  have hRJ_step : R_J Ts2 D hD0 ≤ R_J Ts1 D1 hD1 := by
    refine le_ciInf fun b => ?_
    have hK_le : K_J Ts2 b D hD0 ≤ K_J Ts1 b D1 hD1 := Nat.find_le <| by
      obtain ⟨h1K, cover, hcov, hdec⟩ := (K_J_spec Ts1 b D1 hD1).2
      refine ⟨h1K, cover, hcov, fun k => ?_⟩; obtain ⟨dec, hfeas⟩ := hdec k
      refine ⟨dec, fun x hx q => ?_⟩
      have hterm : ∀ i : Fin b.1, ∑ a : Fin Ts2.A, (dec q i).probs a * (Ts2.c (x i) (q i) a : ℝ) ≤
          (∑ a : Fin Ts1.A, (dec q i).probs a * (Ts1.c (x i) (q i) a : ℝ)) + (δ : ℝ) := fun i =>
        calc ∑ a, (dec q i).probs a * (Ts2.c (x i) (q i) a : ℝ)
            ≤ ∑ a, (dec q i).probs a * ((Ts1.c (x i) (q i) a : ℝ) + (δ : ℝ)) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (scaledGuard_c_bounds T hs10 hs11 hs20 hs21 hs12 (x i) (q i) a).2
                ((dec q i).nonneg a)
          _ = _ := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                (dec q i).sum_one, one_mul]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      have h1 := hfeas x hx q
      have hD_eq : (D1 : ℝ) + (δ : ℝ) = (D : ℝ) := by { dsimp [D1]; push_cast; ring }; nlinarith
    refine le_trans (ciInf_le ⟨0, fun b' => div_nonneg
      (log2_nonneg (by exact_mod_cast K_J_ge_one Ts2 b' D hD0)) (Nat.cast_nonneg _)⟩ b) ?_
    exact div_le_div_of_nonneg_right (log2_le_log2 (by exact_mod_cast K_J_ge_one Ts2 b D hD0)
      (by exact_mod_cast hK_le)) (Nat.cast_nonneg _)
  let lam : ℚ := (D - δ) / D; have hlam0 : 0 ≤ lam := div_nonneg hD1 hD_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hD_pos).mpr (sub_le_self _ (sub_nonneg.mpr hs12))
  have hconv := R_J_time_sharing_convex Ts1 D 0 lam hD0 le_rfl hlam0 hlam1
  have hEq : ∀ {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b), a = b → R_J Ts1 a ha = R_J Ts1 b hb := by
    rintro a _ ha hb rfl; rfl
  rw [hEq _ hD1 (by dsimp [lam, D1]; field_simp [hD_pos.ne'])] at hconv
  have h0_ub := R_J_scaledGuard_le_log2 T s1 hs10 hs11 0 le_rfl
  have hlam_R : (lam : ℝ) * R_J Ts1 D hD0 ≤ R_J Ts1 D hD0 :=
    mul_le_of_le_one_left (R_J_nonneg Ts1 D hD0) (Rat.cast_le.mpr hlam1)
  have h1lam_nn : (0 : ℝ) ≤ ((1 - lam : ℚ) : ℝ) := Rat.cast_nonneg.mpr (sub_nonneg.mpr hlam1)
  have h1lam_eq : ((1 - lam : ℚ) : ℝ) = (δ : ℝ) / (D : ℝ) := by
    dsimp [lam]; push_cast; field [(Rat.cast_pos.mpr hD_pos).ne']
  have hcomb : R_J Ts2 D hD0 ≤ R_J Ts1 D hD0 + ((δ : ℝ) / (D : ℝ)) * log2 (T.X : ℝ) := by
    calc R_J Ts2 D hD0 ≤ R_J Ts1 D1 hD1 := hRJ_step
      _ ≤ (lam : ℝ) * R_J Ts1 D hD0 + ((1 - lam : ℚ) : ℝ) * R_J Ts1 0 le_rfl := hconv
      _ ≤ R_J Ts1 D hD0 + ((1 - lam : ℚ) : ℝ) * log2 (T.X : ℝ) :=
          add_le_add hlam_R (mul_le_mul_of_nonneg_left h0_ub h1lam_nn)
      _ = _ := by rw [h1lam_eq]
  exact ⟨hmono, by dsimp [δ] at hcomb; linarith⟩
lemma scaledGuard_R_J_lipschitz (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {s1 s2 : ℚ} (hs10 : 0 ≤ s1) (hs11 : s1 ≤ 1) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) (hs12 : s1 ≤ s2) :
    R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤ R_J (scaledGuardTable T s2 hs20 hs21) D hD0 ∧
    R_J (scaledGuardTable T s2 hs20 hs21) D hD0 - R_J (scaledGuardTable T s1 hs10 hs11) D hD0 ≤
      (log2 (T.X : ℝ) / (D : ℝ)) * ((s2 - s1 : ℚ) : ℝ) := by
  let n : ℕ := Nat.ceil ((s2 - s1) / D) + 1; have hn_pos : (0 : ℚ) < n := by positivity
  let sk : ℕ → ℚ := fun k => s1 + ((k : ℚ) / (n : ℚ)) * (s2 - s1)
  have hsk_bounds : ∀ k ≤ n, 0 ≤ sk k ∧ sk k ≤ 1 := fun k hk => by
    have hk0 : (0 : ℚ) ≤ (k : ℚ) / (n : ℚ) := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have hk1 : (k : ℚ) / (n : ℚ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
    dsimp [sk]; exact ⟨add_nonneg hs10 (mul_nonneg hk0 (sub_nonneg.mpr hs12)), by nlinarith⟩
  have hstep_le : (s2 - s1) / (n : ℚ) ≤ D := by
    have hdiv_le : (s2 - s1) / D ≤ (n : ℚ) :=
      le_trans (Nat.le_ceil _) (by dsimp [n]; push_cast; linarith)
    rw [div_le_iff₀ hn_pos]; rw [div_le_iff₀ hD_pos] at hdiv_le; linarith
  have hind : ∀ k (hk : k ≤ n),
      R_J (scaledGuardTable T (sk 0) (hsk_bounds 0 (Nat.zero_le n)).1
        (hsk_bounds 0 (Nat.zero_le n)).2) D hD0 ≤
        R_J (scaledGuardTable T (sk k) (hsk_bounds k hk).1 (hsk_bounds k hk).2) D hD0 ∧
      R_J (scaledGuardTable T (sk k) (hsk_bounds k hk).1 (hsk_bounds k hk).2) D hD0 -
        R_J (scaledGuardTable T (sk 0) (hsk_bounds 0 (Nat.zero_le n)).1
          (hsk_bounds 0 (Nat.zero_le n)).2) D hD0 ≤
        (log2 (T.X : ℝ) / (D : ℝ)) * ((sk k - sk 0 : ℚ) : ℝ) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm; have hm_le : m ≤ n := Nat.le_of_succ_le hm; obtain ⟨ih1, ih2⟩ := ih hm_le
      have hdiff : sk (m + 1) - sk m = (s2 - s1) / (n : ℚ) := by
        dsimp [sk]; push_cast; field [hn_pos.ne']
      have hst := scaledGuard_R_J_mono_and_step T hD0 hD_pos (hsk_bounds m hm_le).1
        (hsk_bounds m hm_le).2 (hsk_bounds (m + 1) hm).1 (hsk_bounds (m + 1) hm).2
        (by rw [← sub_nonneg, hdiff]; exact div_nonneg (sub_nonneg.mpr hs12) hn_pos.le)
        (by rw [hdiff]; exact hstep_le)
      have hadd : ((sk (m + 1) - sk 0 : ℚ) : ℝ) =
          ((sk (m + 1) - sk m : ℚ) : ℝ) + ((sk m - sk 0 : ℚ) : ℝ) := by push_cast; ring
      rw [hadd, mul_add]; exact ⟨le_trans ih1 hst.1, by linarith [ih2, hst.2]⟩
  obtain ⟨h0, h1⟩ := hind n le_rfl; have hsk0 : sk 0 = s1 := by dsimp [sk]; simp
  have hskn : sk n = s2 := by dsimp [sk]; field [hn_pos.ne']
  have heq : ∀ (a b : ℚ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1), a = b →
      R_J (scaledGuardTable T a ha0 ha1) D hD0 = R_J (scaledGuardTable T b hb0 hb1) D hD0 := by
    rintro a _ ha0 ha1 hb0 hb1 rfl; rfl
  rw [heq (sk 0) s1 _ _ hs10 hs11 hsk0, heq (sk n) s2 _ _ hs20 hs21 hskn, hsk0, hskn] at h0 h1
  exact ⟨h0, h1⟩
noncomputable def R_J_guard (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (t : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
    (s : ℝ) ≤ t ∧ r = R_J (scaledGuardTable T s hs0 hs1) D hD0 }
lemma R_J_guard_eq_rat (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {s : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    R_J_guard T D hD0 (s : ℝ) = R_J (scaledGuardTable T s hs0 hs1) D hD0 :=
  le_antisymm (csSup_le ⟨_, s, hs0, hs1, le_rfl, rfl⟩ fun _ ⟨s', hs'0, hs'1, hs'le, hr⟩ =>
    hr ▸ (scaledGuard_R_J_lipschitz T hD0 hD_pos hs'0 hs'1 hs0 hs1 (Rat.cast_le.mp hs'le)).1)
    (le_csSup ⟨log2 (T.X : ℝ), fun _ ⟨s', hs'0, hs'1, _, hr⟩ =>
      hr ▸ R_J_scaledGuard_le_log2 T s' hs'0 hs'1 D hD0⟩ ⟨s, hs0, hs1, le_rfl, rfl⟩)
lemma R_J_guard_mono_and_lip (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D)
    {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht12 : t1 ≤ t2) (ht2 : t2 ≤ 1) :
    R_J_guard T D hD0 t1 ≤ R_J_guard T D hD0 t2 ∧
    R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 ≤ (log2 (T.X : ℝ) / (D : ℝ)) * (t2 - t1) := by
  have hne : ∀ t, 0 ≤ t → { r : ℝ | ∃ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
      (s : ℝ) ≤ t ∧ r = R_J (scaledGuardTable T s hs0 hs1) D hD0 }.Nonempty := fun t ht =>
    ⟨_, 0, le_rfl, zero_le_one, by simpa using ht, rfl⟩
  have hbdd : ∀ t, BddAbove { r : ℝ | ∃ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
      (s : ℝ) ≤ t ∧ r = R_J (scaledGuardTable T s hs0 hs1) D hD0 } := fun _ =>
    ⟨log2 (T.X : ℝ), fun _ ⟨s', hs'0, hs'1, _, hr⟩ =>
      hr ▸ R_J_scaledGuard_le_log2 T s' hs'0 hs'1 D hD0⟩
  have hmono : R_J_guard T D hD0 t1 ≤ R_J_guard T D hD0 t2 :=
    csSup_le (hne t1 ht1) fun r ⟨s, hs0, hs1, hle, hr⟩ =>
      le_csSup (hbdd t2) ⟨s, hs0, hs1, le_trans hle ht12, hr⟩
  let L : ℝ := log2 (T.X : ℝ) / (D : ℝ)
  have hL_nn : 0 ≤ L := div_nonneg (log2_nonneg (by exact_mod_cast T.hX)) (Rat.cast_nonneg.mpr hD0)
  have hlip : R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 ≤ L * (t2 - t1) := by
    by_contra hgt
    have hgt' : L * (t2 - t1) < R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 := lt_of_not_ge hgt
    let ε : ℝ := (R_J_guard T D hD0 t2 - R_J_guard T D hD0 t1 - L * (t2 - t1)) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hub : R_J_guard T D hD0 t2 ≤ R_J_guard T D hD0 t1 + L * (t2 - t1) + ε := by
      refine csSup_le (hne t2 (le_trans ht1 ht12)) ?_; rintro _ ⟨s2, hs20, hs21, hs2_le, rfl⟩
      by_cases hs2_t1 : (s2 : ℝ) ≤ t1
      · have hmem := le_csSup (hbdd t1) ⟨s2, hs20, hs21, hs2_t1, rfl⟩
        have h1 : 0 ≤ L * (t2 - t1) := mul_nonneg hL_nn (sub_nonneg.mpr ht12); linarith
      · have ht1_lt : t1 < (s2 : ℝ) := lt_of_not_ge hs2_t1
        obtain ⟨s1, hs10, hs11, hs1_le, hs1_diff⟩ :
            ∃ s1 : ℚ, 0 ≤ s1 ∧ s1 ≤ 1 ∧ (s1 : ℝ) ≤ t1 ∧
              L * ((s2 : ℝ) - (s1 : ℝ)) ≤ L * (t2 - t1) + ε := by
          by_cases ht10 : t1 = 0
          · refine ⟨0, le_rfl, zero_le_one, by linarith, ?_⟩
            rw [ht10]; simp only [Rat.cast_zero, sub_zero]
            exact le_trans (mul_le_mul_of_nonneg_left hs2_le hL_nn) (by linarith)
          · let δ := min t1 (ε / (L + 1))
            have hδ_pos : 0 < δ := lt_min (lt_of_le_of_ne ht1 (Ne.symm ht10))
              (div_pos hε_pos (by linarith))
            obtain ⟨s1, hs1_lo, hs1_hi⟩ := exists_rat_btwn (sub_lt_self t1 hδ_pos)
            refine ⟨s1, Rat.cast_nonneg.mp (le_trans (sub_nonneg.mpr (min_le_left _ _))
              hs1_lo.le), Rat.cast_le.mp (le_trans hs1_hi.le (le_trans ht12 ht2)), hs1_hi.le, ?_⟩
            have hdiff_le : (s2 : ℝ) - (s1 : ℝ) ≤ (t2 - t1) + ε / (L + 1) := by
              have : δ ≤ ε / (L + 1) := min_le_right _ _; linarith
            calc L * ((s2 : ℝ) - (s1 : ℝ)) ≤ L * ((t2 - t1) + ε / (L + 1)) :=
                  mul_le_mul_of_nonneg_left hdiff_le hL_nn
              _ = L * (t2 - t1) + (L / (L + 1)) * ε := by ring
              _ ≤ L * (t2 - t1) + 1 * ε := by gcongr; rw [div_le_one (by linarith)]; linarith
              _ = L * (t2 - t1) + ε := by ring
        have hstep := (scaledGuard_R_J_lipschitz T hD0 hD_pos hs10 hs11 hs20 hs21
          (Rat.cast_le.mp (le_trans hs1_le ht1_lt.le))).2
        have hmem := le_csSup (hbdd t1) ⟨s1, hs10, hs11, hs1_le, rfl⟩; push_cast at hstep; linarith
    dsimp [ε] at hub; linarith
  exact ⟨hmono, hlip⟩
noncomputable def sCrit (T : LossTable) (D : ℚ) (hD0 : 0 ≤ D) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ R_J_guard T D hD0 t = R_C T D hD0 }
lemma sCrit_spec (T : LossTable) {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D) (hD1 : D ≤ 1) :
    (0 ≤ sCrit T D hD0 ∧ sCrit T D hD0 ≤ 1) ∧
    (R_J T D hD0 = R_C T D hD0 → sCrit T D hD0 = 0) ∧
    (R_J T D hD0 < R_C T D hD0 → R_J_guard T D hD0 (sCrit T D hD0) = R_C T D hD0 ∧
      ∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
        R_J (scaledGuardTable T s hs0 hs1) D hD0 < R_C T D hD0 → (s : ℝ) < sCrit T D hD0) := by
  let S := { t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ R_J_guard T D hD0 t = R_C T D hD0 }
  have h1_mem : (1 : ℝ) ∈ S := by
    refine ⟨zero_le_one, le_rfl, ?_⟩
    rw [show (1 : ℝ) = ((1 : ℚ) : ℝ) by norm_num,
      R_J_guard_eq_rat T D hD0 hD_pos zero_le_one le_rfl]
    have hinv := (scaled_guard_invariance T 1 zero_le_one le_rfl).2.2 rfl D hD0 hD1
    linarith [hinv.1, hinv.2]
  have hbdd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  have h01 : 0 ≤ sCrit T D hD0 ∧ sCrit T D hD0 ≤ 1 :=
    ⟨le_csInf ⟨1, h1_mem⟩ fun _ ht => ht.1, csInf_le hbdd h1_mem⟩
  have heq_add : R_J T D hD0 = R_C T D hD0 → sCrit T D hD0 = 0 := fun heq => by
    have h0_mem : (0 : ℝ) ∈ S := by
      refine ⟨le_rfl, zero_le_one, ?_⟩
      rw [show (0 : ℝ) = ((0 : ℚ) : ℝ) by norm_num,
        R_J_guard_eq_rat T D hD0 hD_pos le_rfl zero_le_one]
      have hinv := ((scaled_guard_invariance T 0 le_rfl zero_le_one).2.1
        (by positivity : ((0 : ℚ) : ℝ) ≤ 1 / (T.Q : ℝ))).2 D hD0 hD1
      linarith [hinv.1, heq]
    exact le_antisymm (csInf_le hbdd h0_mem) h01.1
  have hstrict : R_J T D hD0 < R_C T D hD0 → R_J_guard T D hD0 (sCrit T D hD0) = R_C T D hD0 ∧
      ∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
        R_J (scaledGuardTable T s hs0 hs1) D hD0 < R_C T D hD0 →
          (s : ℝ) < sCrit T D hD0 := fun _ => by
    have ha_le_RC : R_J_guard T D hD0 (sCrit T D hD0) ≤ R_C T D hD0 := by
      have hm := (R_J_guard_mono_and_lip T hD0 hD_pos h01.1 h01.2 le_rfl).1; linarith [h1_mem.2.2]
    have ha_eq_RC : R_J_guard T D hD0 (sCrit T D hD0) = R_C T D hD0 := by
      by_contra hne; have ha_lt := lt_of_le_of_ne ha_le_RC hne
      let L : ℝ := log2 (T.X : ℝ) / (D : ℝ)
      have hL_nn : 0 ≤ L := div_nonneg (log2_nonneg (by exact_mod_cast T.hX))
        (Rat.cast_nonneg.mpr hD0)
      have ha_lt1 : sCrit T D hD0 < 1 := by
        by_contra hge
        rw [le_antisymm h01.2 (le_of_not_ge hge), h1_mem.2.2] at ha_lt; exact lt_irrefl _ ha_lt
      let δ := min ((1 - sCrit T D hD0) / 2)
        ((R_C T D hD0 - R_J_guard T D hD0 (sCrit T D hD0)) / (2 * (L + 1)))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
      have hlb : sCrit T D hD0 + δ ≤ sCrit T D hD0 := by
        refine le_csInf ⟨1, h1_mem⟩ fun t ht => ?_; by_contra htl
        have htl' : t < sCrit T D hD0 + δ := lt_of_not_ge htl
        have hlip := (R_J_guard_mono_and_lip T hD0 hD_pos h01.1 (csInf_le hbdd ht) ht.2.1).2
        have hL_mul : L * (t - sCrit T D hD0) ≤
            (R_C T D hD0 - R_J_guard T D hD0 (sCrit T D hD0)) / 2 := by
          calc L * (t - sCrit T D hD0) ≤ L * δ := mul_le_mul_of_nonneg_left (by linarith) hL_nn
            _ ≤ (L + 1) * ((R_C T D hD0 - R_J_guard T D hD0 (sCrit T D hD0)) /
                (2 * (L + 1))) := mul_le_mul (by linarith) (min_le_right _ _) hδ_pos.le
                (by linarith)
            _ = _ := by field [show L + 1 ≠ 0 by linarith]
        rw [ht.2.2] at hlip; linarith
      linarith
    refine ⟨ha_eq_RC, fun s hs0 hs1 hs_lt => ?_⟩; by_contra hle
    have hm := (R_J_guard_mono_and_lip T hD0 hD_pos h01.1 (le_of_not_ge hle)
      (Rat.cast_le.mpr hs1)).1
    rw [ha_eq_RC, R_J_guard_eq_rat T D hD0 hD_pos hs0 hs1] at hm; linarith
  exact ⟨h01, heq_add, hstrict⟩
def v323Cols : Fin 6 → Fin 3 → ℚ :=
  ![![0, (H323 : ℚ), (H323 : ℚ)], ![9 * ((H323 : ℚ) - 10) / (H323 : ℚ), 10, 10],
    ![9 * ((H323 : ℚ) - 9) / (H323 : ℚ), 12, 9],
    ![9 * ((H323 : ℚ) - 12) / ((H323 : ℚ) - 6), 6 * (H323 : ℚ) / ((H323 : ℚ) - 6),
      (12 * (H323 : ℚ) - 90) / ((H323 : ℚ) - 6)], ![9, (H323 : ℚ), 0], ![18, 0, 15]]
lemma v323Cols_bounds (k : Fin 6) (x : Fin 3) : 0 ≤ v323Cols k x ∧ v323Cols k x ≤ H323 := by
  fin_cases k <;> fin_cases x <;> norm_num [v323Cols, H323]
def guardPath323 (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : LossTable where
  X := 3; Q := 3; A := 6; hX := by decide
  hQ := by decide
  hA := by decide
  c x q a :=
    if hq : q.1 < 2 then table323.c x ⟨q.1, hq⟩ ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩
    else s * (v323Cols a x / H323)
  h_bounds x q a := by
    dsimp; split_ifs with hq
    · exact table323.h_bounds x ⟨q.1, hq⟩ ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩
    · have hb := v323Cols_bounds a x; have hH : (0 : ℚ) < H323 := by norm_num [H323]
      exact ⟨mul_nonneg hs0 (div_nonneg hb.1 hH.le),
        mul_le_one₀ hs1 (div_nonneg hb.1 hH.le) ((div_le_one hH).mpr hb.2)⟩
  h_row_min x q := by
    by_cases hq : q.1 < 2
    · obtain ⟨a0, ha0⟩ := table323.h_row_min x ⟨q.1, hq⟩
      refine ⟨⟨a0.1, by omega⟩, ?_⟩; dsimp; simp only [hq, ↓reduceDIte]
      have hmod : (⟨a0.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = a0 := by
        ext; exact Nat.mod_eq_of_lt a0.2
      rw [hmod, ha0]
    · fin_cases x <;> [exact ⟨0, by dsimp; simp [hq, v323Cols]⟩;
        exact ⟨5, by dsimp; simp [hq, v323Cols]⟩; exact ⟨4, by dsimp; simp [hq, v323Cols]⟩]
def P323 (l : Fin 3 → ℝ) : Prop :=
  (∀ x, 0 ≤ l x) ∧
  9 * (H323 : ℝ) ≤ (H323 : ℝ) * l 0 + 9 * l 1 ∧
  9 * (H323 : ℝ) ≤ (H323 : ℝ) * l 0 + 9 * l 2 ∧
  36 ≤ 2 * l 0 + 3 * l 1 ∧
  30 ≤ l 1 + 2 * l 2 ∧
  9 * (H323 : ℝ) ≤ 9 * l 1 + ((H323 : ℝ) - 12) * l 2
def sL323 : ℚ := (67 * (H323 : ℚ) - 252) / (105 * (H323 : ℚ) - 810)
private lemma table323_uv_in_P323 (l : Word table323.X 1 → ℝ) (hl : IsUpperVector table323 1 l) :
    P323 (fun x => (H323 : ℝ) * l (fun _ => x)) := by
  have hm := (isUpperVector_one_iff table323 l).mp hl
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hH_gt : (12 : ℝ) < H323 := by norm_num [H323]
  have hHp9 : (0 : ℝ) < (H323 : ℝ) + 9 := by positivity
  have hHm3 : (0 : ℝ) < (H323 : ℝ) - 3 := by linarith
  have htest : ∀ (p : Fin 3 → ℝ) (q : Fin 2) (b sc : ℝ), 0 ≤ sc → IsProbDist p →
      (∀ a : Fin 3, b ≤ ∑ x : Fin 3, p x * (table323.c x q a : ℝ)) →
      sc * b ≤ ∑ x : Fin 3, (sc * p x) * l (fun _ => x) := fun p q b sc hsc hp ha => by
    have hle := le_trans (le_trans (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ =>
      ha a) (Finset.le_sup' (fun q' => h_q table323 p q') (Finset.mem_univ q))) (hm.2 p hp)
    have hmul := mul_le_mul_of_nonneg_left hle hsc; rw [Finset.mul_sum] at hmul
    exact le_trans hmul (le_of_eq (Finset.sum_congr rfl fun x _ => by ring))
  refine ⟨fun x => mul_nonneg hH_pos.le (hm.1 x).1, ?_, ?_, ?_, ?_, ?_⟩
  · have h := htest ![(H323 : ℝ) / ((H323 : ℝ) + 9), 9 / ((H323 : ℝ) + 9), 0] 0
      (9 / ((H323 : ℝ) + 9)) ((H323 : ℝ) * ((H323 : ℝ) + 9)) (by positivity)
      ⟨fun x => by fin_cases x <;> positivity, by
        rw [Fin.sum_univ_three]; field [hHp9.ne']⟩ fun a => by
      fin_cases a; all_goals simp [Fin.sum_univ_three, table323, rawLoss323]
      all_goals field_simp [hH_pos.ne', hHp9.ne']; all_goals linarith
    rw [Fin.sum_univ_three] at h; dsimp at h; field_simp [hHp9.ne'] at h; linarith
  · have h := htest ![(H323 : ℝ) / ((H323 : ℝ) + 9), 0, 9 / ((H323 : ℝ) + 9)] 0
      (9 / ((H323 : ℝ) + 9)) ((H323 : ℝ) * ((H323 : ℝ) + 9)) (by positivity)
      ⟨fun x => by fin_cases x <;> positivity, by
        rw [Fin.sum_univ_three]; field [hHp9.ne']⟩ fun a => by
      fin_cases a; all_goals simp [Fin.sum_univ_three, table323, rawLoss323]
      all_goals field_simp [hH_pos.ne', hHp9.ne']; all_goals linarith
    rw [Fin.sum_univ_three] at h; dsimp at h; field_simp [hHp9.ne'] at h; linarith
  · have h := htest ![2 / 5, 3 / 5, 0] 1 (36 / (5 * (H323 : ℝ))) (5 * (H323 : ℝ)) (by positivity)
      ⟨fun x => by fin_cases x <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩ fun a => by
      fin_cases a; all_goals simp [Fin.sum_univ_three, table323, rawLoss323]
      all_goals field_simp [hH_pos.ne']; all_goals nlinarith
    rw [Fin.sum_univ_three] at h; dsimp at h; field_simp [hH_pos.ne'] at h; linarith
  · have h := htest ![0, 1 / 3, 2 / 3] 1 (10 / (H323 : ℝ)) (3 * (H323 : ℝ)) (by positivity)
      ⟨fun x => by fin_cases x <;> norm_num, by rw [Fin.sum_univ_three]; norm_num⟩ fun a => by
      fin_cases a; all_goals simp [Fin.sum_univ_three, table323, rawLoss323]
      all_goals field_simp [hH_pos.ne']; all_goals nlinarith
    rw [Fin.sum_univ_three] at h; dsimp at h; field_simp [hH_pos.ne'] at h; linarith
  · have h := htest ![0, 9 / ((H323 : ℝ) - 3), ((H323 : ℝ) - 12) / ((H323 : ℝ) - 3)] 1
      (9 / ((H323 : ℝ) - 3)) ((H323 : ℝ) * ((H323 : ℝ) - 3)) (by positivity)
      ⟨fun x => by fin_cases x <;> positivity, by
        rw [Fin.sum_univ_three]; field [hHm3.ne']⟩ fun a => by
      fin_cases a; all_goals simp [Fin.sum_univ_three, table323, rawLoss323]
      all_goals field_simp [hH_pos.ne', hHm3.ne']; all_goals nlinarith
    rw [Fin.sum_univ_three] at h; dsimp at h; field_simp [hHm3.ne'] at h; linarith
private lemma v323Cols_uv (k : Fin 6) :
    IsUpperVector table323 1 (fun w => (v323Cols k (w 0) : ℝ) / H323) := by
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hH_m6 : (0 : ℝ) < (H323 : ℝ) - 6 := by norm_num [H323]
  refine (isUpperVector_one_iff table323 _).mpr ⟨fun x => ⟨div_nonneg (Rat.cast_nonneg.mpr
    (v323Cols_bounds k x).1) hH_pos.le, (div_le_one hH_pos).mpr (Rat.cast_le.mpr
    (v323Cols_bounds k x).2)⟩, fun p hp => Finset.sup'_le (fin_univ_nonempty table323.hQ) _
    fun q _ => ?_⟩
  have h_of_mix : ∀ (μ : Fin 3 → ℝ), IsProbDist μ →
      (∀ x : Fin 3, ∑ a : Fin 3, μ a * (table323.c x q a : ℝ) ≤ (v323Cols k x : ℝ) / H323) →
      h_q table323 p q ≤ ∑ x : Fin 3, p x * ((v323Cols k x : ℝ) / H323) := fun μ hμ hrow => by
    let S : ℝ := ∑ x : Fin 3, p x * ∑ a : Fin 3, μ a * (table323.c x q a : ℝ)
    have hswap : S = ∑ a : Fin 3, μ a * ∑ x : Fin 3, p x * (table323.c x q a : ℝ) := by
      dsimp [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
    have hle_S : h_q table323 p q ≤ S := by
      rw [hswap]
      calc ∑ a, μ a * ∑ x, p x * (table323.c x q a : ℝ)
          ≥ ∑ a, μ a * h_q table323 p q := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ a)) (hμ.1 a)
        _ = h_q table323 p q := by rw [← Finset.sum_mul, hμ.2, one_mul]
    exact le_trans hle_S (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hp.1 x))
  fin_cases q
  · let lam0 : ℝ := match k.1 with
      | 0 => 0 | 1 => 1 - 10 / (H323 : ℝ) | 2 => 1 - 9 / (H323 : ℝ)
      | 3 => 1 - 6 / ((H323 : ℝ) - 6) | _ => 1
    refine h_of_mix ![lam0, 1 - lam0, 0] ⟨fun a => by
      fin_cases k <;> fin_cases a <;> simp [lam0] <;> norm_num [H323],
      by rw [Fin.sum_univ_three]; simp⟩ fun x => by
      fin_cases k <;> fin_cases x
      all_goals simp [Fin.sum_univ_three, lam0, v323Cols, table323, rawLoss323]
      all_goals field_simp [hH_pos.ne', hH_m6.ne']; all_goals norm_num [H323]
  · let w : Fin 3 → ℝ := match k.1 with
      | 1 => ![1 / 6, 5 / 6, 0]
      | 3 => ![((H323 : ℝ) - 12) / (2 * ((H323 : ℝ) - 6)), (H323 : ℝ) / (2 * ((H323 : ℝ) - 6)), 0]
      | 4 => ![0, 0, 1] | 5 => ![1, 0, 0] | _ => ![0, 1, 0]
    refine h_of_mix w ⟨fun a => by
      fin_cases k <;> fin_cases a <;> dsimp [w] <;> norm_num [H323],
      by fin_cases k <;> rw [Fin.sum_univ_three] <;> dsimp [w] <;>
        field [hH_m6.ne']⟩ fun x => by
      fin_cases k <;> fin_cases x
      all_goals simp [Fin.sum_univ_three, w, v323Cols, table323, rawLoss323]
      all_goals field_simp [hH_pos.ne', hH_m6.ne']; all_goals norm_num [H323]
private lemma P323_dominates (l : Fin 3 → ℝ) (hl : P323 l) :
    ∃ μ : Fin 6 → ℝ, IsProbDist μ ∧ ∀ x : Fin 3, ∑ k : Fin 6, μ k * (v323Cols k x : ℝ) ≤ l x := by
  refine polytope_dominates_of_dual_min (by decide) (by decide) (fun k x => (v323Cols k x : ℝ)) l
    fun p hp => ?_
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ _⟩
    (fun j : Fin 6 => ∑ x : Fin 3, p x * (v323Cols j x : ℝ))
  refine ⟨k, ?_⟩; have hmin : ∀ j : Fin 6, ∑ x : Fin 3, p x * (v323Cols k x : ℝ) ≤
      ∑ x : Fin 3, p x * (v323Cols j x : ℝ) := fun j =>
    hk.symm ▸ Finset.inf'_le (fun m : Fin 6 => ∑ x : Fin 3, p x * (v323Cols m x : ℝ))
      (Finset.mem_univ j)
  let H : ℝ := H323; have hH_gt : 30 < H := by dsimp [H]; norm_num [H323]
  have hp0 := hp.1 0; have hp1 := hp.1 1; have hp2 := hp.1 2
  have hl0 := hl.1 0; have hl1 := hl.1 1; have hl2 := hl.1 2
  have hC0 : 0 ≤ H * l 0 + 9 * l 1 - 9 * H := sub_nonneg.mpr hl.2.1
  have hC1 : 0 ≤ H * l 0 + 9 * l 2 - 9 * H := sub_nonneg.mpr hl.2.2.1
  have hC2 : 0 ≤ 2 * l 0 + 3 * l 1 - 36 := sub_nonneg.mpr hl.2.2.2.1
  have hC3 : 0 ≤ l 1 + 2 * l 2 - 30 := sub_nonneg.mpr hl.2.2.2.2.1
  have hC4 : 0 ≤ 9 * l 1 + (H - 12) * l 2 - 9 * H := sub_nonneg.mpr hl.2.2.2.2.2
  let D := fun j : Fin 6 => ∑ x : Fin 3, p x * (v323Cols j x : ℝ)
  have hd : ∀ j : Fin 6, 0 ≤ D j - D k := fun j => sub_nonneg.mpr (hmin j)
  fin_cases k <;> change D _ ≤ ∑ x, p x * l x <;> rw [← sub_nonneg]
  · have hid : (∑ x, p x * l x) - D 0 = (H / (9 * (H - 10)) * (D 1 - D 0)) * l 0 +
        (p 1 / 9) * (H * l 0 + 9 * l 1 - 9 * H) + (p 2 / 9) * (H * l 0 + 9 * l 2 - 9 * H) := by
      simp only [Fin.sum_univ_three, D, v323Cols]; push_cast
      field [show H ≠ 0 by linarith, show H - 10 ≠ 0 by linarith]
    rw [hid]; have := hd 1; positivity
  · have hid : (∑ x, p x * l x) - D 1 = (1 / 27 * (D 2 - D 1)) * (H * l 0 + 9 * l 1 - 9 * H) +
        (H * (H - 6) / (54 * (H - 15)) * (D 3 - D 1)) * (H * l 0 + 9 * l 2 - 9 * H) +
        (1 / (3 * (H - 10)) * (D 0 - D 1)) * (l 1 + 2 * l 2 - 30) := by
      simp only [Fin.sum_univ_three, D, v323Cols]; push_cast
      field [show H ≠ 0 by linarith, show H - 6 ≠ 0 by linarith,
        show H - 10 ≠ 0 by linarith, show H - 15 ≠ 0 by linarith]
    rw [hid]; have := hd 0; have := hd 2; have := hd 3; positivity
  · have hid : (∑ x, p x * l x) - D 2 = (p 0 / H) * (H * l 0 + 9 * l 2 - 9 * H) +
        (1 / (H - 30) * (D 4 - D 2)) * (l 1 + 2 * l 2 - 30) +
        (1 / (H - 30) * (D 1 - D 2)) * (9 * l 1 + (H - 12) * l 2 - 9 * H) := by
      simp only [Fin.sum_univ_three, D, v323Cols]; push_cast
      field [show H ≠ 0 by linarith, show H - 30 ≠ 0 by linarith]
    rw [hid]; have := hd 1; have := hd 4; positivity
  · have hid : (∑ x, p x * l x) - D 3 = (1 / (9 * H) * (D 5 - D 3)) * (H * l 0 + 9 * l 1 - 9 * H) +
        (H / (12 * (H - 15)) * (D 1 - D 3)) * (2 * l 0 + 3 * l 1 - 36) +
        (p 2 / 2) * (l 1 + 2 * l 2 - 30) := by
      simp only [Fin.sum_univ_three, D, v323Cols]; push_cast
      field [show H ≠ 0 by linarith, show H - 6 ≠ 0 by linarith, show H - 15 ≠ 0 by linarith]
    rw [hid]; have := hd 1; have := hd 5; positivity
  · have hid : (∑ x, p x * l x) - D 4 = (1 / 9 * (D 2 - D 4)) * l 2 +
        (p 0 / H) * (H * l 0 + 9 * l 2 - 9 * H) +
        (p 1 / 9) * (9 * l 1 + (H - 12) * l 2 - 9 * H) := by
      simp only [Fin.sum_univ_three, D, v323Cols]; push_cast; field [show H ≠ 0 by linarith]
    rw [hid]; have := hd 2; positivity
  · have hid : (∑ x, p x * l x) - D 5 = ((H - 6) / (6 * H) * (D 3 - D 5)) * l 1 +
        (p 0 / 2) * (2 * l 0 + 3 * l 1 - 36) + (p 2 / 2) * (l 1 + 2 * l 2 - 30) := by
      simp only [Fin.sum_univ_three, D, v323Cols]; push_cast
      field [show H ≠ 0 by linarith, show H - 6 ≠ 0 by linarith]
    rw [hid]; have := hd 3; positivity
private lemma table323_gHat_le_uv1 {l : Fin 3 → ℝ}
    (hl : IsUpperVector table323 1 (fun w => l (w 0)))
    {p : Fin 3 → ℝ} (hp : IsProbDist p) : gHat table323 p ≤ ∑ x : Fin 3, p x * l x := by
  refine csSup_le ⟨g table323 p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _),
    fun _ => 1, fun _ => p, ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp,
      fun _ => by simp⟩, by simp⟩ ?_
  rintro _ ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
  have hm := ((isUpperVector_one_iff table323 _).mp hl).2
  calc ∑ i, lam i * g table323 (ps i)
      ≤ ∑ i, lam i * ∑ x, ps i x * l x := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hm (ps i) (hps i)) (hlam.1 i)
    _ = ∑ x, (∑ i, lam i * ps i x) * l x := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ x, p x * l x := Finset.sum_congr rfl fun x _ => by rw [hsplit x]
private lemma guardPath323_eq_scaledGuard (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ p, IsProbDist p → g (guardPath323 s hs0 hs1) p = g (scaledGuardTable table323 s hs0 hs1) p) ∧
    (∀ b : ℕ+, V_b (guardPath323 s hs0 hs1) b = V_b (scaledGuardTable table323 s hs0 hs1) b ∧
      R_b (guardPath323 s hs0 hs1) b D323 = R_b (scaledGuardTable table323 s hs0 hs1) b D323) ∧
    (∀ (D : ℚ) (hD0 : 0 ≤ D) (_ : D ≤ 1),
      R_J (guardPath323 s hs0 hs1) D hD0 = R_J (scaledGuardTable table323 s hs0 hs1) D hD0 ∧
      R_C (guardPath323 s hs0 hs1) D hD0 = R_C (scaledGuardTable table323 s hs0 hs1) D hD0) := by
  let G := guardPath323 s hs0 hs1; let Ts := scaledGuardTable table323 s hs0 hs1
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hg_eq : ∀ p, IsProbDist p → g G p = g Ts p := fun p hp => by
    rw [scaledGuard_g_formula table323 s hs0 hs1 p hp]
    have hq_old : ∀ q : Fin 2, h_q G p ⟨q.1, by omega⟩ = h_q table323 p q := fun q =>
      le_antisymm (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ =>
        le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨a.1, by omega⟩)) (le_of_eq <|
          Finset.sum_congr rfl fun x _ => by
            dsimp [G, guardPath323]; simp only [q.2, ↓reduceDIte]
            rw [show (⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = a from
              Fin.ext (Nat.mod_eq_of_lt a.2)]))
        (Finset.le_inf' (fin_univ_nonempty G.hA) _ fun a _ =>
          le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨a.1 % 3, Nat.mod_lt _ (by decide)⟩))
            (le_of_eq <| Finset.sum_congr rfl fun x _ => by
              dsimp [G, guardPath323]; simp only [q.2, ↓reduceDIte]; rfl))
    have hq2 : h_q G p ⟨2, by decide⟩ = (s : ℝ) * gHat table323 p := by
      rw [gHat_eq_inf_guardCols table323 p hp]
      have hG_ne : (Finset.univ : Finset (guardCols table323)).Nonempty :=
        ⟨⟨fun _ => 1, guardCols_nonempty table323⟩, Finset.mem_univ _⟩
      have hval : ∀ a : Fin 6, (∑ x : Fin 3, p x * (G.c x ⟨2, by decide⟩ a : ℝ)) =
          (s : ℝ) * ∑ x : Fin 3, p x * ((v323Cols a x : ℝ) / H323) := fun a => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [G, guardPath323]; simp only [Nat.lt_irrefl 2, ↓reduceDIte]; push_cast; ring
      apply le_antisymm
      · obtain ⟨c, _, hc_min⟩ := Finset.exists_mem_eq_inf' hG_ne
          (fun c : guardCols table323 => ∑ x : Fin 3, p x * (c.1 x : ℝ))
        rw [hc_min]; obtain ⟨μ, hμ, hdom⟩ := P323_dominates (fun x => (H323 : ℝ) * (c.1 x : ℝ))
          (table323_uv_in_P323 (fun w => (c.1 (w 0) : ℝ))
            (guardCols_isUpperVector table323 c.1 c.2).2)
        have hdot_le : ∑ a : Fin 6, μ a * ∑ x : Fin 3, p x * ((v323Cols a x : ℝ) / H323) ≤
            ∑ x : Fin 3, p x * (c.1 x : ℝ) := by
          calc ∑ a, μ a * ∑ x, p x * ((v323Cols a x : ℝ) / H323)
              = ∑ x, p x * ((∑ a, μ a * (v323Cols a x : ℝ)) / H323) := by
                simp_rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                ((div_le_iff₀ hH_pos).mpr (by linarith [hdom x])) (hp.1 x)
        calc h_q G p ⟨2, by decide⟩ = ∑ a : Fin 6, μ a * h_q G p ⟨2, by decide⟩ := by
              rw [← Finset.sum_mul, hμ.2, one_mul]
          _ ≤ ∑ a : Fin 6, μ a * ∑ x : Fin 3, p x * (G.c x ⟨2, by decide⟩ a : ℝ) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (Finset.inf'_le _ (Finset.mem_univ a)) (hμ.1 a)
          _ = (s : ℝ) * ∑ a : Fin 6, μ a * ∑ x : Fin 3, p x * ((v323Cols a x : ℝ) / H323) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hval a]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdot_le (Rat.cast_nonneg.mpr hs0)
      · refine Finset.le_inf' (fin_univ_nonempty G.hA) _ fun a _ => ?_
        rw [hval a, ← gHat_eq_inf_guardCols table323 p hp]
        exact mul_le_mul_of_nonneg_left (table323_gHat_le_uv1 (v323Cols_uv a) hp)
          (Rat.cast_nonneg.mpr hs0)
    refine le_antisymm (Finset.sup'_le (fin_univ_nonempty G.hQ) _ fun q _ => ?_)
      (max_le (Finset.sup'_le (fin_univ_nonempty table323.hQ) _ fun q _ => by
        rw [← hq_old q]; exact Finset.le_sup' (fun q' : Fin G.Q => h_q G p q') (Finset.mem_univ _))
      (by rw [← hq2]; exact Finset.le_sup' (fun q' : Fin G.Q => h_q G p q') (Finset.mem_univ _)))
    fin_cases q
    · exact le_trans (by rw [hq_old 0]; exact Finset.le_sup' _ (Finset.mem_univ 0))
        (le_max_left _ _)
    · exact le_trans (by rw [hq_old 1]; exact Finset.le_sup' _ (Finset.mem_univ 1))
        (le_max_left _ _)
    · exact le_trans (le_of_eq hq2) (le_max_right _ _)
  have hUV_eq : ∀ (b : ℕ+) (l : Word 3 b.1 → ℝ), IsUpperVector G b l ↔ IsUpperVector Ts b l :=
    fun b l => by
    constructor <;> rintro ⟨h0, h1, hμ⟩ <;> refine ⟨h0, h1, fun μ hμ_p => ?_⟩ <;>
      have := Finset.sum_congr rfl (fun (i : Fin b.1) _ =>
        hg_eq _ (marginal_isProbDist hμ_p i)) <;> linarith [hμ μ hμ_p]
  have hRb : ∀ (D : ℚ) (b : ℕ+), V_b G b = V_b Ts b ∧ R_b G b D = R_b Ts b D := fun D b => by
    have hV : V_b G b = V_b Ts b := by
      funext r; unfold V_b; congr 1; ext v; simp only [Set.mem_ofPred_eq, hUV_eq]
    exact ⟨hV, by unfold R_b; simp_rw [show ∀ r, C_b G b r = C_b Ts b r from fun r => by
      unfold C_b; rw [hV]]⟩
  refine ⟨hg_eq, fun b => hRb D323 b, fun D hD0 hD1 => ?_⟩
  have hbG := operational_bridge_R_C_eq_R_L_eq_R_1 G D hD0 hD1
  have hbT := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
  exact ⟨by rw [hbG.2.2, hbT.2.2]; exact congrArg iInf (funext fun b => (hRb D b).2),
    by rw [hbG.1, hbG.2.1, hbT.1, hbT.2.1, (hRb D 1).2]⟩
private lemma table323_uv1_to_guard {s : ℚ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {l : Word 3 (1 : ℕ+).1 → ℝ}
    (hl : IsUpperVector table323 1 l) : IsUpperVector (guardPath323 s hs0 hs1) 1 l := by
  have hmT := (isUpperVector_one_iff table323 l).mp hl
  refine (isUpperVector_one_iff (guardPath323 s hs0 hs1) l).mpr ⟨hmT.1, fun p hp => ?_⟩
  rw [(guardPath323_eq_scaledGuard s hs0 hs1).1 p hp, scaledGuard_g_formula table323 s hs0 hs1 p hp]
  exact max_le (hmT.2 p hp)
    (mul_le_of_le_one_left (table323_gHat_le_uv1 hl hp) (Rat.cast_le.mpr hs1))
def L323Mat (i j : Fin 3) : ℕ :=
  match i.1, j.1 with
  | 0, 0 => 21 | 0, 1 => 13 | 0, 2 => 22
  | 1, 0 => 13 | 1, 1 => 24 | 1, 2 => 21
  | 2, 0 => 22 | 2, 1 => 21 | _, _ => 18
private lemma L323Mat_le_24 (a b : Fin 3) : L323Mat a b ≤ 24 := by
  fin_cases a <;> fin_cases b <;> decide
private lemma cap_pair_le_L323Mat (sL t : ℝ) (hsL0 : 0 ≤ sL) (hsL1 : sL ≤ 13 / 20)
    (ht0 : 7 / 20 ≤ t) (ht1 : t ≤ 11 / 25) (q0 q1 u0 u1 : Fin 3) :
    let cap : Fin 3 → Fin 3 → Fin 3 → ℝ := fun qme qoth x =>
      if qme.1 = 0 then if x.1 = 0 then 9 else 0
      else if qme.1 = 1 then
        if qoth.1 = 0 then (![12, 4, 13] x) else if qoth.1 = 1 then (![0, 12, 9] x)
        else (![18 * t, 12 * (1 - t), 15 * t + 9 * (1 - t)] x)
      else if qoth.1 = 0 then sL * (![12, 4, 13] x)
      else if qoth.1 = 1 then (![1 + 12 * t, 13 - 18 * t, 9 - 6 * t] x)
      else sL * (![9, 6, 12] x)
    cap q0 q1 u0 + cap q1 q0 u1 ≤ (L323Mat u0 u1 : ℝ) := by
  dsimp only; fin_cases q0 <;> fin_cases q1 <;> fin_cases u0 <;> fin_cases u1
  all_goals simp [L323Mat]; all_goals linarith
private lemma guardPath323_L323_iff (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsUpperVector (guardPath323 s hs0 hs1) 2 (fun u => (L323Mat (u 0) (u 1) : ℝ) / H323) ↔
      s ≤ sL323 := by
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hsL_bounds : 0 ≤ sL323 ∧ sL323 ≤ 1 := by norm_num [sL323, H323]
  constructor
  · rintro ⟨_, _, hμ⟩
    let den : ℝ := 11 * (H323 : ℝ) - 36; have hden_pos : 0 < den := by dsimp [den]; norm_num [H323]
    let fPair : Fin 3 × Fin 3 → ℝ := fun p =>
      if p.1.1 = 0 ∧ p.2.1 = 1 then 5 * (H323 : ℝ) / den
      else if p.1.1 = 1 ∧ p.2.1 = 0 then (2 * (H323 : ℝ) + 18) / den
      else if p.1.1 = 2 ∧ p.2.1 = 2 then (4 * (H323 : ℝ) - 54) / den else 0
    let μ : Word 3 2 → ℝ := fun u => fPair (word2Equiv 3 u)
    have hμ_prob : IsProbDist μ := ⟨fun u => by
      dsimp [μ, fPair, word2Equiv]; have h100 : (100 : ℝ) ≤ H323 := by norm_num [H323]
      split_ifs <;> [exact div_nonneg (by positivity) hden_pos.le;
        exact div_nonneg (by positivity) hden_pos.le;
        exact div_nonneg (by linarith) hden_pos.le; exact le_rfl], by
      rw [Fintype.sum_equiv (word2Equiv 3) _ fPair (fun _ => rfl), Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, fPair, Fin.isValue]; dsimp [den]; field [hden_pos.ne']⟩
    have hL_ineq := hμ μ hμ_prob; rw [ch05_fin_sum_pnat_two] at hL_ineq
    let m0 := fun x => ∑ u : Word 3 2, if u 0 = x then μ u else 0
    let m1 := fun x => ∑ u : Word 3 2, if u 1 = x then μ u else 0
    have hL_ineq' : g (guardPath323 s hs0 hs1) m0 + g (guardPath323 s hs0 hs1) m1 ≤
        ∑ u : Word 3 2, μ u * ((L323Mat (u 0) (u 1) : ℝ) / H323) := hL_ineq
    have hm0_val : m0 = ![5 * (H323 : ℝ) / den, (2 * (H323 : ℝ) + 18) / den,
        (4 * (H323 : ℝ) - 54) / den] := by
      ext x; dsimp [m0, μ]
      rw [Fintype.sum_equiv (word2Equiv 3) _ (fun p => if p.1 = x then fPair p else 0)
        (fun _ => rfl), Fintype.sum_prod_type]
      fin_cases x <;> simp [Fin.sum_univ_three, fPair]
    have hm1_val : m1 = ![(2 * (H323 : ℝ) + 18) / den, 5 * (H323 : ℝ) / den,
        (4 * (H323 : ℝ) - 54) / den] := by
      ext x; dsimp [m1, μ]
      rw [Fintype.sum_equiv (word2Equiv 3) _ (fun p => if p.2 = x then fPair p else 0)
        (fun _ => rfl), Fintype.sum_prod_type]
      fin_cases x <;> simp [Fin.sum_univ_three, fPair]
    have hq2_lb : (s : ℝ) * (105 * (H323 : ℝ) - 810) / ((H323 : ℝ) * den) ≤
        g (guardPath323 s hs0 hs1) m0 :=
      le_trans (Finset.le_inf' (fin_univ_nonempty (guardPath323 s hs0 hs1).hA) _ fun a _ => by
        erw [Fin.sum_univ_three]; rw [hm0_val]; fin_cases a; all_goals simp [guardPath323, v323Cols]
        all_goals field_simp [hH_pos.ne', hden_pos.ne', show (H323 : ℝ) - 6 ≠ 0 by norm_num [H323]]
        all_goals nlinarith [Rat.cast_nonneg.mpr hs0,
          show (10 : ℝ) ^ 15 ≤ (H323 : ℝ) by norm_num [H323]])
        (Finset.le_sup' (fun q' => h_q (guardPath323 s hs0 hs1) m0 q')
          (Finset.mem_univ ⟨2, by decide⟩))
    have hq1_lb : (96 * (H323 : ℝ) - 486) / ((H323 : ℝ) * den) ≤ g (guardPath323 s hs0 hs1) m1 :=
      le_trans (Finset.le_inf' (fin_univ_nonempty (guardPath323 s hs0 hs1).hA) _ fun a _ => by
        erw [Fin.sum_univ_three]; rw [hm1_val]
        fin_cases a; all_goals simp [guardPath323, table323, rawLoss323]
        all_goals field_simp [hH_pos.ne', hden_pos.ne']
        all_goals nlinarith [show (10 : ℝ) ^ 15 ≤ (H323 : ℝ) by norm_num [H323]])
        (Finset.le_sup' (fun q' => h_q (guardPath323 s hs0 hs1) m1 q')
          (Finset.mem_univ ⟨1, by decide⟩))
    have hrhs_eq : ∑ u : Word 3 2, μ u * ((L323Mat (u 0) (u 1) : ℝ) / H323) =
        (163 * (H323 : ℝ) - 738) / ((H323 : ℝ) * den) := by
      rw [Fintype.sum_equiv (word2Equiv 3) _ (fun p => fPair p * ((L323Mat p.1 p.2 : ℝ) / H323))
        (fun _ => rfl), Fintype.sum_prod_type]
      simp [Fin.sum_univ_three, fPair, L323Mat]; field [hH_pos.ne', hden_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hq2_lb, hq1_lb, hL_ineq', hrhs_eq])
      (by positivity : 0 ≤ (H323 : ℝ) * den)
    field_simp [hH_pos.ne', hden_pos.ne'] at hmul
    exact Rat.cast_le.mp (by
      dsimp [sL323]; push_cast; rw [le_div_iff₀ (by norm_num [H323])]; linarith)
  · intro hs_le
    have hG_sL : IsUpperVector (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2) 2
        (fun u => (L323Mat (u 0) (u 1) : ℝ) / H323) := by
      let t : ℝ := 31 / 30 - (sL323 : ℝ)
      have ht_bounds : 0 ≤ t ∧ t ≤ 1 := by dsimp [t, sL323]; norm_num [H323]
      have hsL_posR : (0 : ℝ) < (sL323 : ℝ) := by dsimp [sL323]; norm_num [H323]
      let tgt : Fin 3 → Fin 3 → ℝ := ![ ![12, 4, 13],
        ![(1 + 12 * t) / (sL323 : ℝ), (13 - 18 * t) / (sL323 : ℝ), (9 - 6 * t) / (sL323 : ℝ)],
        ![9, 6, 12]]
      have hP_tgt : ∀ j : Fin 3, P323 (tgt j) := fun j => by
        fin_cases j <;> refine ⟨fun x => by fin_cases x <;> dsimp [tgt, t, sL323] <;>
          norm_num [H323], ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [tgt, t, sL323] <;> norm_num [H323]
      let μG : Fin 3 → Simplex 6 (by decide) := fun j =>
        let h := P323_dominates (tgt j) (hP_tgt j); ⟨h.choose, h.choose_spec.1.1, h.choose_spec.1.2⟩
      have hdomG : ∀ (j x : Fin 3), ∑ a : Fin 6, (μG j).probs a * (v323Cols a x : ℝ) ≤
          tgt j x := fun j x => (P323_dominates (tgt j) (hP_tgt j)).choose_spec.2 x
      let s_q0 : Simplex 6 (by decide) := ⟨fun a => if a.1 = 0 then 1 else 0,
        fun a => by split_ifs <;> norm_num, by simp⟩
      let s_q1_0 : Simplex 6 (by decide) :=
        ⟨fun a => if a.1 = 0 then 2 / 3 else if a.1 = 1 then 1 / 3 else 0,
          fun a => by fin_cases a <;> norm_num, by rw [ch05_fin_sum_univ_six]; norm_num⟩
      let s_q1_1 : Simplex 6 (by decide) := ⟨fun a => if a.1 = 1 then 1 else 0,
        fun a => by split_ifs <;> norm_num, by simp⟩
      let s_q1_2 : Simplex 6 (by decide) :=
        ⟨fun a => if a.1 = 0 then t else if a.1 = 1 then 1 - t else 0,
          fun a => by fin_cases a <;> simp [ht_bounds.1, ht_bounds.2],
          by rw [ch05_fin_sum_univ_six]; ring⟩
      let strat : Fin 3 → Fin 3 → Simplex 6 (by decide) := fun qme qoth =>
        if qme.1 = 0 then s_q0
        else if qme.1 = 1 then if qoth.1 = 0 then s_q1_0 else if qoth.1 = 1 then s_q1_1 else s_q1_2
        else μG qoth
      let cap : Fin 3 → Fin 3 → Fin 3 → ℝ := fun qme qoth x =>
        if qme.1 = 0 then if x.1 = 0 then 9 else 0
        else if qme.1 = 1 then
          if qoth.1 = 0 then (![12, 4, 13] x) else if qoth.1 = 1 then (![0, 12, 9] x)
          else (![18 * t, 12 * (1 - t), 15 * t + 9 * (1 - t)] x)
        else (sL323 : ℝ) * tgt qoth x
      have hpos_cap : ∀ qme qoth x : Fin 3,
          ∑ a : Fin 6, (strat qme qoth).probs a *
            ((guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).c x qme a : ℝ) ≤
          cap qme qoth x / H323 := fun qme qoth x => by
        fin_cases qme
        · fin_cases x <;> simp [strat, s_q0, cap, guardPath323, table323, rawLoss323]
        · refine le_of_eq ?_
          fin_cases qoth <;> fin_cases x <;>
            simp [strat, s_q1_0, s_q1_1, s_q1_2, cap, guardPath323, table323, rawLoss323,
              ch05_fin_sum_univ_six]
          all_goals field [hH_pos.ne']
        · have hrow : ∀ a : Fin 6,
              ((guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).c x ⟨2, by decide⟩ a : ℝ) =
              (sL323 : ℝ) * (v323Cols a x : ℝ) / H323 := fun a => by
            dsimp [guardPath323]; push_cast; ring
          simp_rw [hrow, ← mul_div_assoc, ← umt2_sum_div, Finset.mul_sum]
          refine div_le_div_of_nonneg_right ?_ hH_pos.le
          calc ∑ a : Fin 6, (strat 2 qoth).probs a * ((sL323 : ℝ) * (v323Cols a x : ℝ))
              = (sL323 : ℝ) * ∑ a : Fin 6, (μG qoth).probs a * (v323Cols a x : ℝ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by dsimp [strat]; ring
            _ ≤ (sL323 : ℝ) * tgt qoth x := mul_le_mul_of_nonneg_left (hdomG qoth x) hsL_posR.le
            _ = cap 2 qoth x := by simp [cap]
      let liftS6 : Simplex 6 (by decide) →
          Simplex (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).A
            (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).hA := fun σ =>
        ⟨fun a => σ.probs ⟨a.1, a.2⟩, fun a => σ.nonneg _, by
          have hs := σ.sum_one; rw [ch05_fin_sum_univ_six] at hs
          erw [ch05_fin_sum_univ_six]; exact hs⟩
      have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [ch05_pnat_two_val, Nat.cast_two]
      refine (upperVector_duality (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2) 2 _).mpr
        ⟨fun _ => by positivity, fun u => by
          have h24 : L323Mat (u 0) (u 1) ≤ 24 := L323Mat_le_24 (u 0) (u 1)
          rw [div_le_iff₀ hH_pos, h2_eq]
          linarith [show (L323Mat (u 0) (u 1) : ℝ) ≤ 24 by exact_mod_cast h24,
            show (24 : ℝ) ≤ 2 * (H323 : ℝ) by norm_num [H323]],
          fun q pos => liftS6 (strat ⟨(q pos).1, (q pos).2⟩ ⟨(q (1 - pos)).1, (q (1 - pos)).2⟩),
          fun u q => ?_⟩
      have hcap_sum : cap (q 0) (q 1) (u 0) + cap (q 1) (q 0) (u 1) ≤
          (L323Mat (u 0) (u 1) : ℝ) := by
        have hsL_lo : (3 / 5 : ℝ) ≤ (sL323 : ℝ) := by dsimp [sL323]; norm_num [H323]
        have hsL_hi : (sL323 : ℝ) ≤ 13 / 20 := by dsimp [sL323]; norm_num [H323]
        have ht_lo : 7 / 20 ≤ t := by dsimp [t]; linarith
        have ht_hi : t ≤ 11 / 25 := by dsimp [t]; linarith
        have hcap_eq : ∀ qme qoth x : Fin 3, cap qme qoth x =
            (if qme.1 = 0 then if x.1 = 0 then 9 else 0
             else if qme.1 = 1 then
               if qoth.1 = 0 then (![12, 4, 13] x) else if qoth.1 = 1 then (![0, 12, 9] x)
               else (![18 * t, 12 * (1 - t), 15 * t + 9 * (1 - t)] x)
             else if qoth.1 = 0 then (sL323 : ℝ) * (![12, 4, 13] x)
             else if qoth.1 = 1 then (![1 + 12 * t, 13 - 18 * t, 9 - 6 * t] x)
             else (sL323 : ℝ) * (![9, 6, 12] x)) := fun qme qoth x => by
          fin_cases qme <;> fin_cases qoth <;> fin_cases x <;> dsimp [cap, tgt]
          all_goals field [hsL_posR.ne']
        rw [hcap_eq (q 0) (q 1) (u 0), hcap_eq (q 1) (q 0) (u 1)]
        exact cap_pair_le_L323Mat (sL323 : ℝ) t hsL_posR.le hsL_hi ht_lo ht_hi
          (q 0) (q 1) (u 0) (u 1)
      rw [ch05_fin_sum_pnat_two, show (1 - (0 : Fin (2 : ℕ+).1)) = 1 from by decide,
        show (1 - (1 : Fin (2 : ℕ+).1)) = 0 from by decide]
      have hsum_eq := add_le_add (hpos_cap ⟨(q 0).1, (q 0).2⟩ ⟨(q 1).1, (q 1).2⟩ (u 0))
        (hpos_cap ⟨(q 1).1, (q 1).2⟩ ⟨(q 0).1, (q 0).2⟩ (u 1))
      rw [← add_div] at hsum_eq
      exact le_trans hsum_eq (div_le_div_of_nonneg_right hcap_sum hH_pos.le)
    rcases hG_sL with ⟨h0, h1, hμ⟩
    refine ⟨h0, h1, fun μ hμ_p => le_trans (Finset.sum_le_sum fun i _ => ?_) (hμ μ hμ_p)⟩
    refine Finset.sup'_le (fin_univ_nonempty (guardPath323 s hs0 hs1).hQ) _ fun q _ =>
      le_trans (Finset.le_inf' (fin_univ_nonempty (guardPath323 sL323 hsL_bounds.1
        hsL_bounds.2).hA) _ fun a _ => le_trans (Finset.inf'_le _ (Finset.mem_univ a))
        (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          dsimp [guardPath323]; split_ifs with hq
          · exact le_rfl
          · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hs_le)
              (Rat.cast_nonneg.mpr (v323Cols_bounds a x).1)) hH_pos.le)
          (Finset.sum_nonneg fun u _ => by split_ifs <;> simp [hμ_p.1])))
        (Finset.le_sup' (fun q' : Fin (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2).Q =>
          h_q (guardPath323 sL323 hsL_bounds.1 hsL_bounds.2)
            (fun x => ∑ u, if u i = x then μ u else 0) q') (Finset.mem_univ ⟨q.1, q.2⟩))
private noncomputable def v323Fn (t : ℝ) : ℝ :=
  let z := t⁻¹; let p := z ^ 3; p ^ 3 - p ^ 6 * (1 - p) / (1 + 2 * p ^ 3)
private noncomputable def w323P (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹
  ![(1 - z ^ 6) / (2 * z ^ 9 + 1), z ^ 9 / (2 * z ^ 9 + 1), z ^ 6 * (1 + z ^ 3) / (2 * z ^ 9 + 1)]
private noncomputable def M323G (z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![z ^ 18, z ^ 9, z ^ 9], ![1, z ^ 6, z ^ 12], ![z ^ 15, z ^ 12, z ^ 9]]
private noncomputable def adjM323G (z : ℝ) (k i : Fin 3) : ℝ :=
  let a : Fin 3 := ⟨(k.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let b : Fin 3 := ⟨(k.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  let r : Fin 3 := ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  let s : Fin 3 := ⟨(i.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  M323G z r a * M323G z s b - M323G z r b * M323G z s a
private noncomputable def detM323G (z : ℝ) : ℝ :=
  -z ^ 18 * (z - 1) ^ 2 * (z ^ 2 + z + 1) ^ 2 * (z ^ 6 + z ^ 3 + 1) * (z ^ 12 + z ^ 9 + 1)
private noncomputable def theta323P (t : ℝ) : Fin 3 → ℝ :=
  let z := t⁻¹; let d := (2 * z ^ 9 + 1) * (z ^ 6 + z ^ 3 + 1)
  ![z ^ 9 / d, z ^ 15 / d, (z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1) / d]
private lemma v323Fn_ge_quarter {t : ℝ} (ht1 : 1 ≤ t) (ht_hi : t ≤ 41 / 40) :
    (1 / 4 : ℝ) ≤ v323Fn t := by
  have ht_pos : 0 < t := by { linarith }; let z := t⁻¹
  have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos]; exact ht_hi
  have hz_le1 : z ≤ 1 := by dsimp [z]; exact inv_le_one_of_one_le₀ ht1
  have h2z9 : 0 < 2 * z ^ 9 + 1 := by positivity
  have hv_rew : v323Fn t = z ^ 9 * (z ^ 12 + z ^ 9 + 1) / (2 * z ^ 9 + 1) := by
    dsimp [v323Fn, z]; field [h2z9.ne']
  rw [hv_rew, le_div_iff₀ h2z9]
  have hz9 : (3 / 4 : ℝ) ≤ z ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hz_lo 9)
  have hz9_1 : z ^ 9 ≤ 1 := pow_le_one₀ (by positivity) hz_le1
  nlinarith [show (0 : ℝ) ≤ z ^ 12 by positivity]
private lemma table323_V1_ub_via_P323 {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    V_b table323 1 ((H323 : ℝ) * log2 t) ≤ v323Fn t + 90 / (H323 : ℝ) := by
  have ht_pos : 0 < t := by { linarith }; have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  let z := t⁻¹; have hz_pos : 0 < z := inv_pos.mpr ht_pos
  have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos]; exact ht_hi
  have hz_hi : z ≤ 250 / 251 := by dsimp [z]; rw [inv_le_comm₀ ht_pos (by norm_num)]; exact ht_lo
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz_hi (by norm_num)
  have h2z9 : 0 < 2 * z ^ 9 + 1 := by positivity
  have hw_prob : IsProbDist (w323P t) := ⟨fun x => by
    fin_cases x <;> dsimp [w323P] <;> [exact div_nonneg (sub_nonneg.mpr
      (pow_le_one₀ hz_pos.le hz_lt1.le)) h2z9.le; positivity; positivity],
    by rw [Fin.sum_univ_three]; dsimp [w323P]; field [h2z9.ne']⟩
  let P : Word table323.X (1 : ℕ+).1 → ℝ := fun w0 => w323P t (w0 0)
  let e1 : Word table323.X (1 : ℕ+).1 ≃ Fin 3 :=
    ⟨fun w => w 0, fun x _ => x, fun w => funext fun i => by rw [word_pnat1_eq0 w i], fun _ => rfl⟩
  have hP_prob : IsProbDist P := ⟨fun w0 => hw_prob.1 (w0 0),
    (Fintype.sum_equiv e1 _ (w323P t) (fun _ => rfl)).trans hw_prob.2⟩
  let u := (H323 : ℝ) * log2 t
  have hu_nn : 0 ≤ u := mul_nonneg hH_pos.le (log2_nonneg (by linarith))
  refine le_trans (csInf_le (outer_Vb_bddBelow' table323 1 hu_nn) ⟨P, hP_prob, rfl⟩)
    (csSup_le ⟨_, fun _ => 1, by
      rw [show (1 : ℝ) = ((1 : ℕ+).1 : ℝ) by simp [ch05_pnat_one_val]]
      exact const_upperVector table323 1, rfl⟩ ?_)
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨μ, hμ, hdom⟩ := P323_dominates (fun x => (H323 : ℝ) * l (fun _ => x))
    (table323_uv_in_P323 l hl)
  have hrpow_t : ∀ r : ℝ, (2 : ℝ) ^ (-u * r) = t ^ (-(H323 : ℝ) * r) := fun r => by
    dsimp [u]; rw [show -((H323 : ℝ) * log2 t) * r = log2 t * (-(H323 : ℝ) * r) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_log2 ht_pos]
  have hconv : ∀ x : Fin 3, t ^ (-(H323 : ℝ) * l (fun _ => x)) ≤
      ∑ k : Fin 6, μ k * t ^ (-(v323Cols k x : ℝ)) := fun x => by
    have hmono := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ t)
      (by linarith [hdom x] : -(H323 : ℝ) * l (fun _ => x) ≤ -∑ k : Fin 6, μ k * (v323Cols k x : ℝ))
    have hj := (convexOn_rpow_left ht_pos).map_sum_le (fun k _ => hμ.1 k) hμ.2
      (f := fun y : ℝ => t ^ y) (fun k _ => Set.mem_univ (-(v323Cols k x : ℝ)))
    simp only [smul_eq_mul] at hj
    rw [show ∑ k : Fin 6, μ k * (-(v323Cols k x : ℝ)) = -∑ k : Fin 6, μ k * (v323Cols k x : ℝ)
      by rw [← Finset.sum_neg_distrib]; congr; ext k; ring] at hj
    exact le_trans hmono hj
  have ht90 : t ^ (90 / (H323 : ℝ)) ≤ 1 + 10 / (H323 : ℝ) := by
    let r : ℝ := t ^ (90 / (H323 : ℝ)); have hrH : r ^ H323 = t ^ 90 := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
        show 90 / (H323 : ℝ) * (H323 : ℝ) = 90 by field_simp [hH_pos.ne'], Real.rpow_natCast]
    have hbern := one_add_mul_le_pow (by linarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ t)
      (by positivity : (0 : ℝ) ≤ 90 / H323)] : (-1 : ℝ) ≤ r - 1) H323
    have ht90_ub : t ^ 90 ≤ 10 := by
      have sq_u : ∀ {n : ℕ} {a b : ℝ}, 0 ≤ a → (41 / 40 : ℝ) ^ n ≤ a → a ^ 2 ≤ b →
          (41 / 40 : ℝ) ^ (2 * n) ≤ b := fun {n a b} ha h1 h2 => by
        rw [mul_comm, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) h1 2) h2
      have hp2 : (41 / 40 : ℝ) ^ 2 ≤ 1051 / 1000 := by norm_num
      have hp4 := sq_u (by norm_num) hp2 (by norm_num : (1051 / 1000 : ℝ) ^ 2 ≤ 1105 / 1000)
      have hp8 := sq_u (by norm_num) hp4 (by norm_num : (1105 / 1000 : ℝ) ^ 2 ≤ 1222 / 1000)
      have hp16 := sq_u (by norm_num) hp8 (by norm_num : (1222 / 1000 : ℝ) ^ 2 ≤ 1494 / 1000)
      have hp32 := sq_u (by norm_num) hp16 (by norm_num : (1494 / 1000 : ℝ) ^ 2 ≤ 2233 / 1000)
      have hp64 := sq_u (by norm_num) hp32 (by norm_num : (2233 / 1000 : ℝ) ^ 2 ≤ 4987 / 1000)
      have h90 : (41 / 40 : ℝ) ^ 90 ≤ 10 := by
        rw [show (41 / 40 : ℝ) ^ 90 = (41 / 40 : ℝ) ^ 64 * (41 / 40 : ℝ) ^ 16 *
          (41 / 40 : ℝ) ^ 8 * (41 / 40 : ℝ) ^ 2 by ring]
        nlinarith [by positivity : (0 : ℝ) ≤ (41 / 40 : ℝ) ^ 64]
      exact le_trans (pow_le_pow_left₀ ht_pos.le ht_hi 90) h90
    have hmul : (H323 : ℝ) * (r - 1) ≤ 10 := by linarith
    rw [← div_le_iff₀ hH_pos] at hmul; linarith
  have ht_nat : ∀ n : ℕ, t ^ (-(n : ℝ)) = z ^ n := fun n => by
    dsimp [z]; rw [Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  have ht_shift : ∀ (n : ℕ) {a : ℝ}, (n : ℝ) - 90 / (H323 : ℝ) ≤ a →
      t ^ (-a) ≤ z ^ n + 10 / (H323 : ℝ) := fun n {a} ha => by
    have hm := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith :
      -a ≤ -(n : ℝ) + 90 / (H323 : ℝ))
    rw [Real.rpow_add ht_pos, ht_nat n] at hm; have hz1 := pow_le_one₀ hz_pos.le hz_lt1.le (n := n)
    have : z ^ n * t ^ (90 / (H323 : ℝ)) ≤ z ^ n * (1 + 10 / (H323 : ℝ)) :=
      mul_le_mul_of_nonneg_left ht90 (by positivity)
    nlinarith
  have hzH : z ^ H323 ≤ 250 / (H323 : ℝ) := by
    have ht_bern := one_add_mul_le_pow (by norm_num : (-1 : ℝ) ≤ 1 / 250) H323
    have hpow := pow_le_pow_left₀ (by norm_num) ht_lo H323
    rw [show (1 + 1 / 250 : ℝ) = 251 / 250 by norm_num] at ht_bern
    rw [show z ^ H323 = (t ^ H323)⁻¹ from by dsimp [z]; rw [inv_pow],
      inv_le_iff₀ (pow_pos ht_pos _)]
    have hpos : (H323 : ℝ) / 250 ≤ t ^ H323 := by linarith
    calc 1 = (250 / (H323 : ℝ)) * ((H323 : ℝ) / 250) := by field_simp [hH_pos.ne']
      _ ≤ (250 / (H323 : ℝ)) * t ^ H323 := mul_le_mul_of_nonneg_left hpos (by positivity)
  have hv_exact : w323P t 0 * z ^ 9 + w323P t 1 * z ^ 12 + w323P t 2 * z ^ 9 = v323Fn t ∧
      w323P t 0 * z ^ 9 + w323P t 1 * z ^ 6 + w323P t 2 * z ^ 12 = v323Fn t ∧
      w323P t 0 * z ^ 18 + w323P t 1 * 1 + w323P t 2 * z ^ 15 = v323Fn t := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [w323P, v323Fn] <;> field [h2z9.ne']
  have hw_sum : w323P t 0 + w323P t 1 + w323P t 2 = 1 := by
    simpa [Fin.sum_univ_three] using hw_prob.2
  have hcol_le : ∀ k : Fin 6, ∑ x : Fin 3, w323P t x * t ^ (-(v323Cols k x : ℝ)) ≤
      v323Fn t + 90 / (H323 : ℝ) := fun k => by
    have hH6 : (0 : ℝ) < (H323 : ℝ) - 6 := by { norm_num [H323] }; rw [Fin.sum_univ_three]
    fin_cases k <;> simp only [v323Cols, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue] <;> push_cast
    · rw [show t ^ (-(0 : ℝ)) = 1 by simp, show t ^ (-(H323 : ℝ)) = z ^ H323 from ht_nat H323]
      have hw0_le : w323P t 0 ≤ 1 - (40 / 41 : ℝ) ^ 6 := by
        dsimp [w323P]; have h1 : (40 / 41 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz_lo 6
        exact le_trans (div_le_self (sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le))
          (by positivity)) (by linarith)
      have hv_ge := v323Fn_ge_quarter (by linarith : 1 ≤ t) ht_hi
      nlinarith [hw_prob.1 0, hw_prob.1 1, hw_prob.1 2,
        show (1 - (40 / 41 : ℝ) ^ 6) + 250 / (H323 : ℝ) ≤ 1 / 4 by norm_num [H323]]
    · have ht0_arg : (9 : ℝ) - 90 / H323 ≤ 9 * ((H323 : ℝ) - 10) / H323 := by
        field_simp [hH_pos.ne']; linarith
      have ht0 := ht_shift 9 ht0_arg; rw [show t ^ (-(10 : ℝ)) = z ^ 10 from ht_nat 10]
      have hid : v323Fn t - (w323P t 0 * z ^ 9 + w323P t 1 * z ^ 10 + w323P t 2 * z ^ 10) =
          z ^ 15 * (1 - z) ^ 2 * (1 + z) * (z ^ 3 + z ^ 2 + 1) / (2 * z ^ 9 + 1) := by
        dsimp [v323Fn, w323P]; field [h2z9.ne']
      have hnn : 0 ≤ v323Fn t - (w323P t 0 * z ^ 9 + w323P t 1 * z ^ 10 + w323P t 2 * z ^ 10) := by
        rw [hid]; positivity
      nlinarith [hw_prob.1 0, hw_prob.1 1, hw_prob.1 2]
    · have ht0_arg : (9 : ℝ) - 90 / H323 ≤ 9 * ((H323 : ℝ) - 9) / H323 := by
        field_simp [hH_pos.ne']; linarith
      have ht0 := ht_shift 9 ht0_arg
      rw [show t ^ (-(12 : ℝ)) = z ^ 12 from ht_nat 12, show t ^ (-(9 : ℝ)) = z ^ 9 from ht_nat 9]
      nlinarith [hw_prob.1 0, hw_prob.1 1, hw_prob.1 2, hv_exact.1]
    · have h100 : (100 : ℝ) ≤ H323 := by norm_num [H323]
      have ht0 := ht_shift 9 (by rw [le_div_iff₀ hH6]; field_simp [hH_pos.ne']; nlinarith)
      have ht1 : t ^ (-(6 * (H323 : ℝ) / ((H323 : ℝ) - 6))) ≤ z ^ 6 := by
        simpa [ht_nat 6] using Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by rw [neg_le_neg_iff, le_div_iff₀ hH6]; linarith)
      have ht2 := ht_shift 12 (by rw [le_div_iff₀ hH6]; field_simp [hH_pos.ne']; nlinarith)
      nlinarith [hw_prob.1 0, hw_prob.1 1, hw_prob.1 2, hv_exact.2.1]
    · rw [show t ^ (-(9 : ℝ)) = z ^ 9 from ht_nat 9, show t ^ (-(0 : ℝ)) = 1 by simp,
        show t ^ (-(H323 : ℝ)) = z ^ H323 from ht_nat H323]
      have hdiff : v323Fn t - (w323P t 0 * z ^ 9 + w323P t 2) =
          z ^ 6 * (z ^ 15 + z ^ 12 + z ^ 9 - z ^ 3 - 1) / (2 * z ^ 9 + 1) := by
        dsimp [v323Fn, w323P]; field [h2z9.ne']
      have hzp : ∀ n : ℕ, ∀ c : ℝ, c ≤ (40 / 41 : ℝ) ^ n → c ≤ z ^ n := fun n c hc =>
        le_trans hc (pow_le_pow_left₀ (by norm_num) hz_lo n)
      have hpoly : 1 / 5 ≤ z ^ 15 + z ^ 12 + z ^ 9 - z ^ 3 - 1 := by
        have h1 := hzp 15 (69 / 100) (by norm_num); have h2 := hzp 12 (74 / 100) (by norm_num)
        have h3 := hzp 9 (79 / 100) (by norm_num)
        linarith [pow_le_one₀ hz_pos.le hz_lt1.le (n := 3)]
      have hgap : (1 / 20 : ℝ) ≤ v323Fn t - (w323P t 0 * z ^ 9 + w323P t 2) := by
        rw [hdiff, le_div_iff₀ h2z9]; have hz6 := hzp 6 (4 / 5) (by norm_num)
        nlinarith [pow_le_one₀ hz_pos.le hz_lt1.le (n := 9)]
      nlinarith [hw_prob.1 0, hw_prob.1 1, hw_prob.1 2,
        show 250 / (H323 : ℝ) ≤ (1 / 20 : ℝ) + 90 / (H323 : ℝ) by norm_num [H323]]
    · rw [show t ^ (-(18 : ℝ)) = z ^ 18 from ht_nat 18, show t ^ (-(0 : ℝ)) = 1 by simp,
        show t ^ (-(15 : ℝ)) = z ^ 15 from ht_nat 15]
      linarith [hv_exact.2.2, show (0 : ℝ) ≤ 90 / (H323 : ℝ) by positivity]
  calc ∑ w0 : Word table323.X (1 : ℕ+).1, P w0 * (2 : ℝ) ^ (-u * l w0)
      = ∑ x : Fin 3, w323P t x * t ^ (-(H323 : ℝ) * l (fun _ => x)) :=
        Fintype.sum_equiv e1 _ (fun x => w323P t x *
          t ^ (-(H323 : ℝ) * l (fun _ => x))) fun w0 => by
            dsimp [P, e1]; rw [hrpow_t (l w0)]; congr 2; ext i; rw [word_pnat1_eq0 w0 i]
    _ ≤ ∑ x : Fin 3, w323P t x * ∑ k : Fin 6, μ k * t ^ (-(v323Cols k x : ℝ)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hconv x) (hw_prob.1 x)
    _ = ∑ k : Fin 6, μ k * ∑ x : Fin 3, w323P t x * t ^ (-(v323Cols k x : ℝ)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ∑ k : Fin 6, μ k * (v323Fn t + 90 / (H323 : ℝ)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcol_le k) (hμ.1 k)
    _ = v323Fn t + 90 / (H323 : ℝ) := by rw [← Finset.sum_mul, hμ.2, one_mul]
private lemma uv1_add_uv1_is_uv2 (T : LossTable) {f1 f2 : Fin T.X → ℝ}
    (hf1 : IsUpperVector T 1 (fun w => f1 (w 0))) (hf2 : IsUpperVector T 1 (fun w => f2 (w 0))) :
    IsUpperVector T 2 (fun w => f1 (w 0) + f2 (w 1)) := by
  have h1 := (isUpperVector_one_iff T _).mp hf1; have h2 := (isUpperVector_one_iff T _).mp hf2
  refine ⟨fun w => add_nonneg (h1.1 (w 0)).1 (h2.1 (w 1)).1,
    fun w => by rw [ch05_pnat_two_coe]; linarith [(h1.1 (w 0)).2, (h2.1 (w 1)).2], fun μ hμ => ?_⟩
  rw [ch05_fin_sum_pnat_two]; simp_rw [mul_add, Finset.sum_add_distrib]
  linarith [h1.2 _ (marginal_isProbDist hμ 0), h2.2 _ (marginal_isProbDist hμ 1),
    sum_marginal_mul μ (fun w : Word T.X (2 : ℕ+).1 => w 0) f1,
    sum_marginal_mul μ (fun w : Word T.X (2 : ℕ+).1 => w 1) f2]
private lemma M323G_adj_id (z : ℝ) (i k : Fin 3) :
    ∑ j : Fin 3, M323G z i j * adjM323G z k j = if i = k then detM323G z else 0 := by
  rw [Fin.sum_univ_three]; fin_cases i <;> fin_cases k <;> simp [M323G, adjM323G, detM323G] <;> ring
private lemma guardPath_V2_gt {t : ℝ} (ht_lo : 251 / 250 ≤ t) (ht_hi : t ≤ 41 / 40) :
    let hsL : 0 ≤ sL323 ∧ sL323 ≤ 1 := by norm_num [sL323, H323]
    let G := guardPath323 sL323 hsL.1 hsL.2
    v323Fn t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) ≤ V_b G 2 ((H323 : ℝ) * log2 t) ∧
    V_b table323 1 ((H323 : ℝ) * log2 t) ^ 2 < V_b G 2 ((H323 : ℝ) * log2 t) := by
  intro hsL G; have ht_pos : 0 < t := by linarith
  have hH_pos : (0 : ℝ) < H323 := by { norm_num [H323] }; let z := t⁻¹
  have hz_pos : 0 < z := inv_pos.mpr ht_pos; have hz_lo : (40 / 41 : ℝ) ≤ z := by
    dsimp [z]; rw [le_inv_comm₀ (by norm_num) ht_pos]; exact ht_hi
  have hz_hi : z ≤ 250 / 251 := by dsimp [z]; rw [inv_le_comm₀ ht_pos (by norm_num)]; exact ht_lo
  have hz_lt1 : z < 1 := lt_of_le_of_lt hz_hi (by norm_num)
  have h1mz : (1 / 251 : ℝ) ≤ 1 - z := by linarith
  have h2z9 : (0 : ℝ) < 2 * z ^ 9 + 1 := by positivity
  have hdet_ne : detM323G z ≠ 0 := by
    dsimp [detM323G]; have h1 : z ≠ 0 := hz_pos.ne'; have h2 : z - 1 ≠ 0 := by linarith
    have h3 : (0 : ℝ) < z ^ 2 + z + 1 := by positivity
    have h4 : (0 : ℝ) < z ^ 6 + z ^ 3 + 1 := by positivity
    have h5 : (0 : ℝ) < z ^ 12 + z ^ 9 + 1 := by { positivity }; positivity
  have hpow_diff : ∀ {m n : ℕ}, m ≤ n → |z ^ m - z ^ n| ≤ ((n - m : ℕ) : ℝ) * (1 - z) := by
    intro m n hmn
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one hz_pos.le hz_lt1.le hmn)),
      show z ^ m - z ^ n = z ^ m * (1 - z ^ (n - m)) by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hmn]]
    have hb := one_sub_pow_le_mul' hz_pos.le hz_lt1.le (n - m)
    have hzm : z ^ m ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
    have h1m : 0 ≤ 1 - z ^ (n - m) := sub_nonneg.mpr (pow_le_one₀ hz_pos.le hz_lt1.le)
    nlinarith [sub_nonneg.mpr hz_lt1.le]
  have hadj_ub : ∀ a i : Fin 3, |adjM323G z a i| ≤ 21 * (1 - z) := fun a i => by
    have hsub : ∀ {u v : ℕ}, (u ≤ v ∧ v - u ≤ 21 ∨ v ≤ u ∧ u - v ≤ 21) →
        |z ^ u - z ^ v| ≤ 21 * (1 - z) := fun huv => by
      rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_trans (hpow_diff h1) (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
          (by linarith))
      · rw [abs_sub_comm]
        exact le_trans (hpow_diff h1) (mul_le_mul_of_nonneg_right (by exact_mod_cast h2)
          (by linarith))
    fin_cases a <;> fin_cases i <;>
      simp only [adjM323G, M323G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.isValue] <;>
      simp only [← pow_add] <;>
      first
        | exact hsub (Or.inl ⟨by decide, by decide⟩)
        | exact hsub (Or.inr ⟨by decide, by decide⟩)
  have hdet_lb : 35 * (1 - z) ^ 2 ≤ |detM323G z| := by
    have hz18 : (64 / 100 : ℝ) ≤ z ^ 18 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hz_lo 18)
    have hz2p : (29 / 10 : ℝ) ≤ z ^ 2 + z + 1 := by
      have : (40 / 41 : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by norm_num) hz_lo 2; linarith
    have hz6p : (27 / 10 : ℝ) ≤ z ^ 6 + z ^ 3 + 1 := by
      have h1 : (40 / 41 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz_lo 6
      have h2 : (40 / 41 : ℝ) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ (by norm_num) hz_lo 3; linarith
    have hz12p : (25 / 10 : ℝ) ≤ z ^ 12 + z ^ 9 + 1 := by
      have h1 : (40 / 41 : ℝ) ^ 12 ≤ z ^ 12 := pow_le_pow_left₀ (by norm_num) hz_lo 12
      have h2 : (40 / 41 : ℝ) ^ 9 ≤ z ^ 9 := pow_le_pow_left₀ (by norm_num) hz_lo 9; linarith
    have hneg : detM323G z ≤ -(35 * (1 - z) ^ 2) := by
      dsimp [detM323G]; rw [show (z - 1) ^ 2 = (1 - z) ^ 2 by ring]
      have hprod : 35 ≤ z ^ 18 * (z ^ 2 + z + 1) ^ 2 * (z ^ 6 + z ^ 3 + 1) *
          (z ^ 12 + z ^ 9 + 1) := by nlinarith
      nlinarith [sq_nonneg (1 - z)]
    rw [abs_of_nonpos (by linarith [sq_nonneg (1 - z)])]; linarith
  let Minv : Fin 3 → Fin 3 → ℝ := fun a i => adjM323G z a i / detM323G z
  have hMinv_ub : ∀ a i : Fin 3, |Minv a i| ≤ (3 / 5 : ℝ) / (1 - z) := fun a i => by
    dsimp [Minv]; rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hdet_ne) (by linarith)]
    calc |adjM323G z a i| * (1 - z) ≤ 21 * (1 - z) * (1 - z) :=
          mul_le_mul_of_nonneg_right (hadj_ub a i) (by linarith)
      _ = (3 / 5 : ℝ) * (35 * (1 - z) ^ 2) := by ring
      _ ≤ (3 / 5 : ℝ) * |detM323G z| := mul_le_mul_of_nonneg_left hdet_lb (by norm_num)
  let gamma : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ i : Fin 3, ∑ j : Fin 3, Minv a i * Minv b j * z ^ (L323Mat i j)
  let Cvec : Fin 3 → ℕ := ![12, 9, 9]
  let R : Fin 3 → Fin 3 → ℝ := fun i j => z ^ (L323Mat i j) - z ^ (Cvec i + Cvec j)
  have hgamma_eq : ∀ a b : Fin 3, gamma a b =
      ∑ i : Fin 3, ∑ j : Fin 3, Minv a i * Minv b j * R i j := fun a b => by
    have hvan : ∀ x : Fin 3, ∑ i : Fin 3, Minv x i * z ^ (Cvec i) = 0 := fun x => by
      dsimp [Minv]; rw [← umt2_sum_div]
      have hnum : ∑ i : Fin 3, adjM323G z x i * z ^ (Cvec i) = 0 := by
        rw [Fin.sum_univ_three]; fin_cases x <;> simp [adjM323G, M323G, Cvec] <;> ring
      rw [hnum, zero_div]
    calc gamma a b = ∑ i, ∑ j, Minv a i * Minv b j * (R i j + z ^ (Cvec i) * z ^ (Cvec j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            dsimp [R]; rw [← pow_add]; ring
      _ = (∑ i, ∑ j, Minv a i * Minv b j * R i j) +
          (∑ i, Minv a i * z ^ (Cvec i)) * (∑ j, Minv b j * z ^ (Cvec j)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hvan a, zero_mul, add_zero]
  have hR_sum : ∑ i : Fin 3, ∑ j : Fin 3, |R i j| ≤ 33 * (1 - z) := by
    have h1 : ∀ i j : Fin 3, |R i j| ≤ ![3, 8, 1, 8, 6, 3, 1, 3, 0] (3 * i.1 + j.1) * (1 - z) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [R, L323Mat, Cvec, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
      all_goals try norm_num
      · simpa using hpow_diff (by decide : 21 ≤ 24)
      · simpa using hpow_diff (by decide : 13 ≤ 21)
      · simpa using hpow_diff (by decide : 21 ≤ 22)
      · simpa using hpow_diff (by decide : 13 ≤ 21)
      · rw [abs_sub_comm]; simpa using hpow_diff (by decide : 18 ≤ 24)
      · rw [abs_sub_comm]; simpa using hpow_diff (by decide : 18 ≤ 21)
      · simpa using hpow_diff (by decide : 21 ≤ 22)
      · rw [abs_sub_comm]; simpa using hpow_diff (by decide : 18 ≤ 21)
    calc ∑ i : Fin 3, ∑ j : Fin 3, |R i j|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (![3, 8, 1, 8, 6, 3, 1, 3, 0] (3 * i.1 + j.1) : ℝ) * (1 - z) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
      _ = 33 * (1 - z) := by rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num; ring
  have hgamma_ub : ∀ a b : Fin 3, |gamma a b| ≤ 3000 := fun a b => by
    rw [hgamma_eq a b]; have hrem : |∑ i, ∑ j, Minv a i * Minv b j * R i j| ≤
        ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (33 * (1 - z)) := by
      calc |∑ i, ∑ j, Minv a i * Minv b j * R i j|
          ≤ ∑ i, ∑ j, |Minv a i * Minv b j * R i j| :=
            le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, ((3 / 5 : ℝ) / (1 - z)) ^ 2 * |R i j| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right
                (by
                  rw [sq]; exact mul_le_mul (hMinv_ub a i) (hMinv_ub b j)
                    (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = ((3 / 5 : ℝ) / (1 - z)) ^ 2 * ∑ i, ∑ j, |R i j| := by simp_rw [← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hR_sum (by positivity)
    have hinv_z : (1 - z)⁻¹ ≤ 251 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsimp : ((3 / 5 : ℝ) / (1 - z)) ^ 2 * (33 * (1 - z)) = 297 / 25 * (1 - z)⁻¹ := by
      field [show (1 - z) ≠ 0 by linarith]
    rw [hsimp] at hrem; nlinarith
  have hth : IsProbDist (theta323P t) ∧ ∀ i : Fin 3, (3 / 40 : ℝ) < theta323P t i := by
    let d : ℝ := (2 * z ^ 9 + 1) * (z ^ 6 + z ^ 3 + 1); have hd_pos : 0 < d := by positivity
    have hd_le : d ≤ 9 := by
      have hz9 : z ^ 9 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
      have hz6 : z ^ 6 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
      have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le; dsimp [d]; nlinarith
    have hz15 : (68 / 100 : ℝ) ≤ z ^ 15 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hz_lo 15)
    refine ⟨⟨fun i => by fin_cases i <;> dsimp [theta323P] <;> positivity, by
      rw [Fin.sum_univ_three]; dsimp [theta323P]; change _ / d + _ / d + _ / d = 1
      dsimp [d]; field [hd_pos.ne']⟩, fun i => ?_⟩
    fin_cases i <;> dsimp [theta323P] <;> change (3 / 40 : ℝ) < _ / d <;> rw [lt_div_iff₀ hd_pos]
    · have hz9 : (68 / 100 : ℝ) ≤ z ^ 9 := le_trans hz15
        (pow_le_pow_of_le_one hz_pos.le hz_lt1.le (by decide))
      nlinarith
    · nlinarith
    · have : (1 : ℝ) ≤ z ^ 15 + 2 * z ^ 12 + z ^ 9 + z ^ 6 + z ^ 3 + 1 := by positivity
      nlinarith
  let eta : ℝ := 18 / 10000000
  let wt : Fin 3 → Fin 3 → ℝ := fun a b => theta323P t a * theta323P t b - eta * gamma a b
  have hwt_nn : ∀ a b : Fin 3, 0 ≤ wt a b := fun a b => by
    have ha := hth.2 a; have hb := hth.2 b
    have hprod : (9 / 1600 : ℝ) ≤ theta323P t a * theta323P t b := by nlinarith
    have hgam : eta * gamma a b ≤ eta * 3000 := mul_le_mul_of_nonneg_left
      (le_trans (le_abs_self _) (hgamma_ub a b)) (by dsimp [eta]; positivity)
    dsimp [wt]; linarith
  let tot : ℝ := (∑ a : Fin 3, ∑ b : Fin 3, wt a b) + eta
  have hrow_sum : ∀ u0 u1 : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3, wt a b * (M323G z u0 a * M323G z u1 b)) +
        eta * z ^ (L323Mat u0 u1) = v323Fn t ^ 2 := fun u0 u1 => by
    have hinv_T : ∑ a : Fin 3, ∑ b : Fin 3, gamma a b * (M323G z u0 a * M323G z u1 b) =
        z ^ (L323Mat u0 u1) := by
      have hfactor : ∑ a, ∑ b, gamma a b * (M323G z u0 a * M323G z u1 b) =
          ∑ i : Fin 3, ∑ j : Fin 3, (∑ a : Fin 3, M323G z u0 a * Minv a i) *
            (∑ b : Fin 3, M323G z u1 b * Minv b j) * z ^ (L323Mat i j) := by
        simp_rw [gamma, Finset.sum_mul]; rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
      have hdelta : ∀ u k : Fin 3, ∑ a : Fin 3, M323G z u a * Minv a k =
          if u = k then 1 else 0 := fun u k => by
        dsimp [Minv]; rw [← umt2_sum_div, M323G_adj_id z u k]
        split_ifs with h <;> [exact div_self hdet_ne; exact zero_div _]
      rw [hfactor]; simp_rw [hdelta, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hM_row : ∀ u : Fin 3, ∑ a : Fin 3, theta323P t a * M323G z u a = v323Fn t := fun u => by
      rw [Fin.sum_univ_three]; fin_cases u <;> simp [theta323P, M323G, v323Fn] <;>
        field [h2z9.ne', show z ^ 6 + z ^ 3 + 1 ≠ 0 by positivity]
    have hprod_row : ∑ a : Fin 3, ∑ b : Fin 3,
        (theta323P t a * theta323P t b) * (M323G z u0 a * M323G z u1 b) = v323Fn t ^ 2 := by
      calc ∑ a, ∑ b, (theta323P t a * theta323P t b) * (M323G z u0 a * M323G z u1 b)
          = (∑ a, theta323P t a * M323G z u0 a) * (∑ b, theta323P t b * M323G z u1 b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
        _ = v323Fn t ^ 2 := by rw [hM_row u0, hM_row u1, sq]
    simp_rw [wt, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith [hprod_row, hinv_T]
  have hw_prob : IsProbDist (w323P t) := ⟨fun x => by
    fin_cases x <;> dsimp [w323P] <;> [exact div_nonneg (sub_nonneg.mpr
      (pow_le_one₀ hz_pos.le hz_lt1.le)) h2z9.le; positivity; positivity],
    by rw [Fin.sum_univ_three]; dsimp [w323P]; field [h2z9.ne']⟩
  have hgain_eq : (∑ i : Fin 3, ∑ j : Fin 3, w323P t i * w323P t j * z ^ (L323Mat i j)) -
      v323Fn t ^ 2 = z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) /
        (2 * z ^ 9 + 1) ^ 2 * (2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 -
          z ^ 3 - 2 * z ^ 2 - z - 1) := by
    simp only [Fin.sum_univ_three, L323Mat, Fin.isValue]; dsimp [w323P, v323Fn]; field [h2z9.ne']
  have hgain_lb : (1 / (16 * 10 ^ 6 : ℝ)) <
      (∑ i : Fin 3, ∑ j : Fin 3, w323P t i * w323P t j * z ^ (L323Mat i j)) - v323Fn t ^ 2 := by
    rw [hgain_eq]; have hzp : ∀ n : ℕ, ∀ c : ℝ, c ≤ (40 / 41 : ℝ) ^ n → c ≤ z ^ n := fun n c hc =>
      le_trans hc (pow_le_pow_left₀ (by norm_num) hz_lo n)
    have hz18 := hzp 18 (64 / 100) (by norm_num); have hz10 := hzp 10 (78 / 100) (by norm_num)
    have hz8 := hzp 8 (82 / 100) (by norm_num); have hz7 := hzp 7 (84 / 100) (by norm_num)
    have hz6 := hzp 6 (86 / 100) (by norm_num); have hz5 := hzp 5 (88 / 100) (by norm_num)
    have hz2 := pow_le_one₀ hz_pos.le hz_lt1.le (n := 2)
    have hz3 := pow_le_one₀ hz_pos.le hz_lt1.le (n := 3)
    have hpoly : (15 / 10 : ℝ) ≤ 2 * z ^ 10 + 2 * z ^ 8 + 2 * z ^ 7 + z ^ 6 + z ^ 5 -
        z ^ 3 - 2 * z ^ 2 - z - 1 := by linarith
    have h1mz3 : (1 / 251 : ℝ) ^ 3 ≤ (1 - z) ^ 3 := pow_le_pow_left₀ (by positivity) h1mz 3
    have hp1z2 : (38 / 10 : ℝ) ≤ (1 + z) ^ 2 := by nlinarith
    have hz2_lo := hzp 2 (95 / 100) (by norm_num)
    have hq1 : (9 / 10 : ℝ) ≤ z ^ 2 - z + 1 := by linarith
    have hq2 : (29 / 10 : ℝ) ≤ z ^ 2 + z + 1 := by linarith
    have hden : (2 * z ^ 9 + 1) ^ 2 ≤ 9 := by
      have := pow_le_one₀ hz_pos.le hz_lt1.le (n := 9); nlinarith
    have hdiv : (1 / 251 : ℝ) ^ 3 ≤ z ^ 18 * (1 - z) ^ 3 * (1 + z) ^ 2 *
        (z ^ 2 - z + 1) * (z ^ 2 + z + 1) / (2 * z ^ 9 + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : 9 ≤ z ^ 18 * (1 + z) ^ 2 * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) := by nlinarith
      nlinarith
    have hmul := mul_le_mul hdiv hpoly (by norm_num) (by positivity)
    linarith [show (1 / (16 * 10 ^ 6 : ℝ)) < (1 / 251 : ℝ) ^ 3 * (15 / 10) by norm_num]
  have hv_pos : 0 < v323Fn t := by
    have hv_rew : v323Fn t = z ^ 9 * (z ^ 12 + z ^ 9 + 1) / (2 * z ^ 9 + 1) := by
      dsimp [v323Fn]; field [h2z9.ne']
    rw [hv_rew]; positivity
  have hv_le1 : v323Fn t ≤ 1 := by
    dsimp [v323Fn]; have hz3_1 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
    have h1 : (z ^ 3) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hz3_1
    have h2 : 0 ≤ (z ^ 3) ^ 6 * (1 - z ^ 3) / (1 + 2 * (z ^ 3) ^ 3) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz3_1)) (by positivity)
    linarith
  have htot_lt : tot < 1 - (10 : ℝ) ^ (-13 : ℤ) := by
    have hsum_w : ∑ i : Fin 3, ∑ j : Fin 3, w323P t i * w323P t j *
        ((∑ a, ∑ b, wt a b * (M323G z i a * M323G z j b)) + eta * z ^ (L323Mat i j)) =
        tot * v323Fn t ^ 2 := by
      have hw_M : ∀ a : Fin 3, ∑ i : Fin 3, w323P t i * M323G z i a = v323Fn t := fun a => by
        rw [Fin.sum_univ_three]; fin_cases a <;> simp [w323P, M323G, v323Fn] <;>
          field [h2z9.ne']
      have hLHS' : ∑ i, ∑ j, w323P t i * w323P t j *
          ((∑ a, ∑ b, wt a b * (M323G z i a * M323G z j b)) + eta * z ^ (L323Mat i j)) =
          v323Fn t ^ 2 := by
        simp_rw [hrow_sum, ← Finset.mul_sum, ← Finset.sum_mul, hw_prob.2, one_mul, mul_one]
      have hRHS_M : ∑ i, ∑ j, w323P t i * w323P t j *
          ∑ a, ∑ b, wt a b * (M323G z i a * M323G z j b) = (∑ a, ∑ b, wt a b) * v323Fn t ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        calc _ = ∑ a, ∑ b, wt a b * ((∑ i, w323P t i * M323G z i a) *
              (∑ j, w323P t j * M323G z j b)) := Finset.sum_congr rfl fun a _ => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ a, ∑ b, wt a b) * v323Fn t ^ 2 := by simp_rw [hw_M, ← sq, ← Finset.sum_mul]
      simp_rw [mul_add, Finset.sum_add_distrib] at hLHS'
      have h1 : ∑ i, ∑ j, w323P t i * w323P t j * (eta * z ^ (L323Mat i j)) =
          eta * ∑ i, ∑ j, w323P t i * w323P t j * z ^ (L323Mat i j) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      dsimp [tot]; linarith [hLHS', hRHS_M, h1]
    have h1 : (10 : ℝ) ^ (-13 : ℤ) < eta *
        ((∑ i, ∑ j, w323P t i * w323P t j * z ^ (L323Mat i j)) - v323Fn t ^ 2) := by
      have : eta * (1 / (16 * 10 ^ 6 : ℝ)) = 9 / 8 * (10 : ℝ) ^ (-13 : ℤ) := by
        dsimp [eta]; norm_num
      nlinarith [show 0 < eta by dsimp [eta]; norm_num]
    have h2 : tot * v323Fn t ^ 2 < v323Fn t ^ 2 - (10 : ℝ) ^ (-13 : ℤ) := by linarith
    have hv2_pos : 0 < v323Fn t ^ 2 := sq_pos_of_pos hv_pos
    have h3 : (10 : ℝ) ^ (-13 : ℤ) ≤ (10 : ℝ) ^ (-13 : ℤ) / v323Fn t ^ 2 := by
      rw [le_div_iff₀ hv2_pos]; nlinarith [pow_le_one₀ hv_pos.le hv_le1,
        show (0 : ℝ) ≤ (10 : ℝ) ^ (-13 : ℤ) by positivity]
    rw [← lt_div_iff₀ hv2_pos] at h2
    have h4 : (v323Fn t ^ 2 - (10 : ℝ) ^ (-13 : ℤ)) / v323Fn t ^ 2 =
        1 - (10 : ℝ) ^ (-13 : ℤ) / v323Fn t ^ 2 := by field_simp [hv2_pos.ne']
    linarith
  have htot_pos : 0 < tot := by
    have hsum_nn : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 3, wt a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hwt_nn a b
    dsimp [tot, eta]; linarith
  have hs_nn : 0 ≤ (H323 : ℝ) * log2 t := mul_nonneg hH_pos.le (log2_nonneg (by linarith))
  have hV2_lb : v323Fn t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) ≤ V_b G 2 ((H323 : ℝ) * log2 t) := by
    let u := (H323 : ℝ) * log2 t; refine le_csInf (outer_Vb_nonempty' G 2 u) ?_
    rintro _ ⟨P, hP, rfl⟩; have hbdd := inner_Vb_bddAbove G 2 hs_nn hP
    have hlB_T : IsUpperVector table323 1 (fun w => (if (w 0).1 = 0 then (9 : ℝ) / H323
        else if (w 0).1 = 1 then 6 / H323 else 12 / H323)) := by
      obtain ⟨μ, hμ, hdom⟩ := P323_dominates ![9, 6, 12] ⟨fun x => by fin_cases x <;> norm_num,
        by norm_num [H323], by norm_num [H323], by norm_num, by norm_num, by norm_num [H323]⟩
      refine (isUpperVector_one_iff table323 _).mpr ⟨fun x => by fin_cases x <;>
        simp <;> norm_num [H323], fun p hp => ?_⟩
      refine le_trans ?_ (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hH_pos).mpr (hdom x)) (hp.1 x))
      calc g table323 p = ∑ k : Fin 6, μ k * g table323 p := by rw [← Finset.sum_mul, hμ.2, one_mul]
        _ ≤ ∑ k : Fin 6, μ k * ∑ x : Fin 3, p x * ((v323Cols k x : ℝ) / H323) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (((isUpperVector_one_iff table323 _).mp (v323Cols_uv k)).2 p hp) (hμ.1 k)
        _ = _ := by
            simp_rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
    have hlC_T : IsUpperVector table323 1 (fun w => (if (w 0).1 = 0 then (9 : ℝ) / H323
        else if (w 0).1 = 1 then 12 / H323 else 9 / H323)) := by
      have hm := (isUpperVector_one_iff table323 _).mp (v323Cols_uv 2)
      refine (isUpperVector_one_iff table323 _).mpr ⟨fun x => by fin_cases x <;>
        simp <;> norm_num [H323], fun p hp => le_trans (hm.2 p hp) (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (by fin_cases x <;> simp [v323Cols] <;> norm_num [H323])
          (hp.1 x))⟩
    let l1 : Fin 3 → Fin 3 → ℝ := fun a x =>
      if a.1 = 0 then (v323Cols 5 x : ℝ) / H323
      else if a.1 = 1 then (if x.1 = 0 then 9 / H323 else if x.1 = 1 then 6 / H323 else 12 / H323)
      else (if x.1 = 0 then 9 / H323 else if x.1 = 1 then 12 / H323 else 9 / H323)
    have hl1_G : ∀ a : Fin 3, IsUpperVector G 1 (fun w => l1 a (w 0)) := fun a => by
      refine table323_uv1_to_guard hsL.1 hsL.2 ?_
      fin_cases a <;> [exact v323Cols_uv 5; exact hlB_T; exact hlC_T]
    let lprod : Fin 3 → Fin 3 → Word G.X (2 : ℕ+).1 → ℝ := fun a b w => l1 a (w 0) + l1 b (w 1)
    have hlprod_uv : ∀ a b : Fin 3, IsUpperVector G 2 (lprod a b) :=
      fun a b => uv1_add_uv1_is_uv2 G (hl1_G a) (hl1_G b)
    let S := sSup { w : ℝ | ∃ l : Word G.X (2 : ℕ+).1 → ℝ, IsUpperVector G 2 l ∧
      w = ∑ x, P x * (2 : ℝ) ^ (-u * l x) }
    have hprod_le : ∀ a b : Fin 3, ∑ x, P x * (2 : ℝ) ^ (-u * lprod a b x) ≤ S := fun a b =>
      le_csSup hbdd ⟨lprod a b, hlprod_uv a b, rfl⟩
    have hJ_le : ∑ x, P x * (2 : ℝ) ^ (-u * ((L323Mat (x 0) (x 1) : ℝ) / H323)) ≤ S :=
      le_csSup hbdd ⟨_, (guardPath323_L323_iff sL323 hsL.1 hsL.2).mpr le_rfl, rfl⟩
    have hrpow_z : ∀ n : ℕ, (2 : ℝ) ^ (-u * ((n : ℝ) / H323)) = z ^ n := fun n => by
      dsimp [u, z]; rw [show -((H323 : ℝ) * log2 t) * ((n : ℝ) / H323) = log2 t * (-(n : ℝ)) by
        field [hH_pos.ne'], Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        two_rpow_log2 ht_pos, Real.rpow_neg ht_pos.le, Real.rpow_natCast, inv_pow]
    have hM_val : ∀ (a x : Fin 3), (2 : ℝ) ^ (-u * l1 a x) = M323G z x a := fun a x => by
      fin_cases a <;> fin_cases x <;>
        simp [l1, v323Cols, M323G, show (0 : ℝ) / H323 = 0 by ring,
          hrpow_z 6, hrpow_z 9, hrpow_z 12, hrpow_z 15, hrpow_z 18]
    have hmix_eq : (∑ a : Fin 3, ∑ b : Fin 3, wt a b * ∑ x, P x * (2 : ℝ) ^ (-u * lprod a b x)) +
        eta * ∑ x, P x * (2 : ℝ) ^ (-u * ((L323Mat (x 0) (x 1) : ℝ) / H323)) = v323Fn t ^ 2 := by
      have hprod_term : ∀ a b x, (2 : ℝ) ^ (-u * lprod a b x) =
          M323G z (x 0) a * M323G z (x 1) b := fun a b x => by
        dsimp [lprod]; rw [mul_add, neg_add, ← neg_mul, ← neg_mul,
          Real.rpow_add (by norm_num), hM_val a (x 0), hM_val b (x 1)]
      calc _ = ∑ x, P x * ((∑ a, ∑ b, wt a b * (M323G z (x 0) a * M323G z (x 1) b)) +
            eta * z ^ (L323Mat (x 0) (x 1))) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            have hsw : ∑ a, ∑ b, ∑ x, wt a b * (P x * (2 : ℝ) ^ (-u * lprod a b x)) =
                ∑ x, P x * ∑ a, ∑ b, wt a b * (M323G z (x 0) a * M323G z (x 1) b) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun x _ => by rw [hprod_term]; ring
            rw [← hsw]; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · exact Finset.sum_congr rfl fun x _ => by rw [hrpow_z (L323Mat (x 0) (x 1))]; ring
        _ = ∑ x, P x * v323Fn t ^ 2 := Finset.sum_congr rfl fun x _ => by rw [hrow_sum (x 0) (x 1)]
        _ = v323Fn t ^ 2 := by rw [← Finset.sum_mul, hP.2, one_mul]
    have htot_S : v323Fn t ^ 2 ≤ tot * S := by
      rw [← hmix_eq]; have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum
        fun b (_ : b ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hprod_le a b) (hwt_nn a b)
      have h2 := mul_le_mul_of_nonneg_left hJ_le (by dsimp [eta]; norm_num)
      dsimp [tot]; simp_rw [← Finset.sum_mul] at h1; linarith
    exact le_trans (div_le_div_of_nonneg_left (sq_nonneg _) htot_pos htot_lt.le)
      ((div_le_iff₀ htot_pos).mpr (by linarith))
  have hV1 := table323_V1_ub_via_P323 ht_lo ht_hi
  have hv_ge := v323Fn_ge_quarter (by linarith : 1 ≤ t) ht_hi
  have hsq1 : V_b table323 1 ((H323 : ℝ) * log2 t) ^ 2 ≤ (v323Fn t + 90 / (H323 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (V_b_pos table323 1 hs_nn).le hV1 2
  have hgap_sq : (v323Fn t + 90 / (H323 : ℝ)) ^ 2 < v323Fn t ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - (10 : ℝ) ^ (-13 : ℤ))]
    nlinarith [show (10 : ℝ) ^ 16 = (H323 : ℝ) by norm_num [H323]]
  exact ⟨hV2_lb, lt_of_le_of_lt hsq1 (lt_of_lt_of_le hgap_sq hV2_lb)⟩
private lemma v323Fn_100_ineqs : let high : ℝ := 41 / 40
    let mid : ℝ := 253 / 250; let low : ℝ := 251 / 250; 1 < v323Fn high ^ 100 * high ^ 991 ∧
    (v323Fn mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 < 1 := by
  intro high mid low
  have sq_l : ∀ {x a b : ℝ}, 0 ≤ b → b ≤ a ^ 2 → a ≤ x → b ≤ x ^ 2 :=
    fun hb hba hax => le_trans hba (pow_le_pow_left₀ (by positivity) hax 2)
  have sq_u : ∀ {x a b : ℝ}, 0 ≤ x → x ≤ a → a ^ 2 ≤ b → x ^ 2 ≤ b :=
    fun hx hxa hab => le_trans (pow_le_pow_left₀ hx hxa 2) hab
  have h1 : 1 < v323Fn high ^ 100 * high ^ 991 := by
    have hr : (489 / 500 : ℝ) ≤ v323Fn high * high ^ 9 := by dsimp [v323Fn, high]; norm_num
    have hx2 : (2989 / 3125 : ℝ) ≤ (489 / 500 : ℝ) ^ 2 := by norm_num
    have hx4 : (18297 / 20000 : ℝ) ≤ (489 / 500 : ℝ) ^ 4 := sq_l (by norm_num) (by norm_num) hx2
    have hx8 : (16739 / 20000 : ℝ) ≤ (489 / 500 : ℝ) ^ 8 := sq_l (by norm_num) (by norm_num) hx4
    have hx16 : (2189 / 3125 : ℝ) ≤ (489 / 500 : ℝ) ^ 16 := sq_l (by norm_num) (by norm_num) hx8
    have hx32 : (49067 / 100000 : ℝ) ≤ (489 / 500 : ℝ) ^ 32 := sq_l (by norm_num) (by norm_num) hx16
    have hx64 : (963 / 4000 : ℝ) ≤ (489 / 500 : ℝ) ^ 64 := sq_l (by norm_num) (by norm_num) hx32
    have hx100 : (10807 / 100000 : ℝ) ≤ (489 / 500 : ℝ) ^ 100 := by
      rw [show (489 / 500 : ℝ) ^ 100 =
        (489 / 500 : ℝ) ^ 64 * (489 / 500 : ℝ) ^ 32 * (489 / 500 : ℝ) ^ 4 by ring]
      nlinarith [mul_le_mul (mul_le_mul hx64 hx32 (by norm_num) (by positivity)) hx4
        (by norm_num) (by positivity)]
    have hy2 : (52531 / 50000 : ℝ) ≤ high ^ 2 := by dsimp [high]; norm_num
    have hy4 : (5519 / 5000 : ℝ) ≤ high ^ 4 := sq_l (by norm_num) (by norm_num) hy2
    have hy8 : (121837 / 100000 : ℝ) ≤ high ^ 8 := sq_l (by norm_num) (by norm_num) hy4
    have hy16 : (74221 / 50000 : ℝ) ≤ high ^ 16 := sq_l (by norm_num) (by norm_num) hy8
    have hy32 : (4407 / 2000 : ℝ) ≤ high ^ 32 := sq_l (by norm_num) (by norm_num) hy16
    have hy64 : (485541 / 100000 : ℝ) ≤ high ^ 64 := sq_l (by norm_num) (by norm_num) hy32
    have hy91 : (236413 / 25000 : ℝ) ≤ high ^ 91 := by
      rw [show high ^ 91 = high ^ 64 * high ^ 16 * high ^ 8 * high ^ 2 * high by ring]
      have ha := mul_le_mul (mul_le_mul hy64 hy16 (by norm_num) (by positivity)) hy8
        (by norm_num) (by positivity)
      have hb := mul_le_mul (mul_le_mul ha hy2 (by norm_num) (by positivity))
        (le_rfl : high ≤ high) (by dsimp [high]; positivity) (by positivity)
      linarith [show (236413 / 25000 : ℝ) ≤ (485541 / 100000) * (74221 / 50000) *
        (121837 / 100000) * (52531 / 50000) * high by dsimp [high]; norm_num]
    rw [show v323Fn high ^ 100 * high ^ 991 = (v323Fn high * high ^ 9) ^ 100 * high ^ 91 by ring]
    have hmul := mul_le_mul (pow_le_pow_left₀ (by norm_num) hr 100) hy91
      (by norm_num) (by positivity)
    linarith [show (1 : ℝ) < (10807 / 100000) * (236413 / 25000) by norm_num]
  have h2 : (v323Fn mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 < 1 := by
    have hr : (v323Fn mid + 90 / (H323 : ℝ)) * mid ^ 9 ≤ 618 / 625 := by
      dsimp [v323Fn, mid]; norm_num [H323]
    have hm2 : (618 / 625 : ℝ) ^ 2 ≤ 97773 / 100000 := by norm_num
    have hm4 : (618 / 625 : ℝ) ^ 4 ≤ 23899 / 25000 := sq_u (by positivity) hm2 (by norm_num)
    have hm8 : (618 / 625 : ℝ) ^ 8 ≤ 45693 / 50000 := sq_u (by positivity) hm4 (by norm_num)
    have hm16 : (618 / 625 : ℝ) ^ 16 ≤ 16703 / 20000 := sq_u (by positivity) hm8 (by norm_num)
    have hm32 : (618 / 625 : ℝ) ^ 32 ≤ 17437 / 25000 := sq_u (by positivity) hm16 (by norm_num)
    have hm64 : (618 / 625 : ℝ) ^ 64 ≤ 6081 / 12500 := sq_u (by positivity) hm32 (by norm_num)
    have hm100 : (618 / 625 : ℝ) ^ 100 ≤ 32437 / 100000 := by
      rw [show (618 / 625 : ℝ) ^ 100 =
        (618 / 625 : ℝ) ^ 64 * (618 / 625 : ℝ) ^ 32 * (618 / 625 : ℝ) ^ 4 by ring]
      nlinarith [mul_le_mul (mul_le_mul hm64 hm32 (by positivity) (by norm_num)) hm4
        (by positivity) (by norm_num)]
    have hz2 : mid ^ 2 ≤ 20483 / 20000 := by dsimp [mid]; norm_num
    have hz4 : mid ^ 4 ≤ 104889 / 100000 := sq_u (by dsimp [mid]; positivity) hz2 (by norm_num)
    have hz8 : mid ^ 8 ≤ 55009 / 50000 := sq_u (by dsimp [mid]; positivity) hz4 (by norm_num)
    have hz16 : mid ^ 16 ≤ 1513 / 1250 := sq_u (by dsimp [mid]; positivity) hz8 (by norm_num)
    have hz32 : mid ^ 32 ≤ 146507 / 100000 := sq_u (by dsimp [mid]; positivity) hz16 (by norm_num)
    have hz64 : mid ^ 64 ≤ 53661 / 25000 := sq_u (by dsimp [mid]; positivity) hz32 (by norm_num)
    have hz91 : mid ^ 91 ≤ 296249 / 100000 := by
      rw [show mid ^ 91 = mid ^ 64 * mid ^ 16 * mid ^ 8 * mid ^ 2 * mid by ring]
      have ha := mul_le_mul (mul_le_mul hz64 hz16 (by dsimp [mid]; positivity) (by norm_num)) hz8
        (by dsimp [mid]; positivity) (by norm_num)
      have hb := mul_le_mul (mul_le_mul ha hz2 (by dsimp [mid]; positivity) (by norm_num))
        (le_rfl : mid ≤ mid) (by dsimp [mid]; positivity) (by norm_num)
      linarith [show (53661 / 25000 : ℝ) * (1513 / 1250) * (55009 / 50000) *
        (20483 / 20000) * mid ≤ 296249 / 100000 by dsimp [mid]; norm_num]
    have hw9 : low ^ 9 ≤ 103661 / 100000 := by dsimp [low]; norm_num
    have hnn : 0 ≤ v323Fn mid + 90 / (H323 : ℝ) := by dsimp [v323Fn, mid]; norm_num [H323]
    rw [show (v323Fn mid + 90 / (H323 : ℝ)) ^ 100 * mid ^ 991 * low ^ 9 =
      ((v323Fn mid + 90 / (H323 : ℝ)) * mid ^ 9) ^ 100 * mid ^ 91 * low ^ 9 by ring]
    have h12 := mul_le_mul (le_trans (pow_le_pow_left₀ hnn hr 100) hm100) hz91
      (by dsimp [mid]; positivity) (by norm_num)
    have h123 := mul_le_mul h12 hw9 (by dsimp [low]; positivity) (by norm_num)
    linarith [show (32437 / 100000 : ℝ) * (296249 / 100000) * (103661 / 100000) < 1 by norm_num]
  exact ⟨h1, h2⟩
private lemma guardPath_hi_nonpos {u : ℝ} (hu_ge : (H323 : ℝ) * log2 (41 / 40) ≤ u) :
    let hsL : 0 ≤ sL323 ∧ sL323 ≤ 1 := by norm_num [sL323, H323]
    C_b (guardPath323 sL323 hsL.1 hsL.2) 2 u - u * ((2 : ℕ+) : ℕ) * (D323 : ℝ) ≤ 0 := by
  intro hsL; let G := guardPath323 sL323 hsL.1 hsL.2
  let high : ℝ := 41 / 40; let sp : ℝ := (H323 : ℝ) * log2 high
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have hsp_pos : 0 < sp := mul_pos hH_pos (by
    unfold log2; exact div_pos (Real.log_pos (by norm_num [high])) log_two_pos)
  have hV2_sp : v323Fn high ^ 2 ≤ V_b G 2 sp := by
    have hv2 := (guardPath_V2_gt (by norm_num [high] : 251 / 250 ≤ high) le_rfl).1
    have h1 : v323Fn high ^ 2 ≤ v323Fn high ^ 2 / (1 - (10 : ℝ) ^ (-13 : ℤ)) := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg (v323Fn high)]
    exact le_trans h1 hv2
  have hobj_sp : C_b G 2 sp - sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ) < 0 := by
    have hv_pos : 0 < v323Fn high := by dsimp [v323Fn, high]; norm_num
    have hC2_sp : C_b G 2 sp ≤ 2 * (-log2 (v323Fn high)) := by
      unfold C_b; have hlog := log2_le_log2 (pow_pos hv_pos 2) hV2_sp
      rw [log2_pow_eq hv_pos 2] at hlog; linarith
    have hlog2_pos : 0 < log2 (v323Fn high ^ 100 * high ^ 991) := by
      unfold log2; exact div_pos (Real.log_pos v323Fn_100_ineqs.1) log_two_pos
    rw [log2_mul_add (pow_pos hv_pos 100) (by norm_num [high]),
      log2_pow_eq hv_pos 100, log2_pow_eq (by norm_num [high]) 991] at hlog2_pos
    have hD_eq : (D323 : ℝ) = 991 / (100 * (H323 : ℝ)) := by dsimp [D323, d323]; push_cast; ring
    rw [hD_eq]; dsimp [sp]; rw [ch05_pnat_two_coe]
    have hcancel : (H323 : ℝ) * log2 high * 2 * (991 / (100 * (H323 : ℝ))) =
        2 * (991 * log2 high / 100) := by field [hH_pos.ne']
    rw [hcancel]; linarith
  have hr1 : 1 ≤ u / sp := (one_le_div hsp_pos).mpr hu_ge
  have hu_nn : 0 ≤ u := le_trans hsp_pos.le hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le hsp_pos hu_ge
  have hV2_rpow : V_b G 2 sp ^ (u / sp) ≤ V_b G 2 u := by
    refine le_csInf (outer_Vb_nonempty' G 2 u) ?_; rintro _ ⟨P, hP, rfl⟩
    have hbdd_u := inner_Vb_bddAbove G 2 hu_nn hP
    have hbdd_sp := inner_Vb_bddAbove G 2 hsp_pos.le hP
    have hV_sp_le := csInf_le (outer_Vb_bddBelow' G 2 hsp_pos.le) ⟨P, hP, rfl⟩
    let Su := sSup { w : ℝ | ∃ l : Word G.X (2 : ℕ+).1 → ℝ, IsUpperVector G 2 l ∧
      w = ∑ x, P x * (2 : ℝ) ^ (-u * l x) }
    have hSu_nn : 0 ≤ Su := le_trans (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hP.1 x) (Real.rpow_nonneg (by norm_num) _))
      (le_csSup hbdd_u ⟨fun _ => 2, by
        rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
        exact const_upperVector G 2, rfl⟩)
    have hinv_r : sSup { w : ℝ | ∃ l : Word G.X (2 : ℕ+).1 → ℝ, IsUpperVector G 2 l ∧
        w = ∑ x, P x * (2 : ℝ) ^ (-sp * l x) } ≤ Su ^ (sp / u) := by
      refine csSup_le ⟨_, fun _ => 2, by
        rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
        exact const_upperVector G 2, rfl⟩ ?_
      rintro _ ⟨l, hl, rfl⟩
      have hj := (convexOn_rpow hr1).map_sum_le (fun x _ => hP.1 x) hP.2
        (fun x _ => Real.rpow_nonneg (by norm_num) _)
      simp only [smul_eq_mul] at hj; rw [show (∑ x, P x * ((2 : ℝ) ^ (-sp * l x)) ^ (u / sp)) =
          ∑ x, P x * (2 : ℝ) ^ (-u * l x) from Finset.sum_congr rfl fun x _ => by
        rw [← Real.rpow_mul (by norm_num)]; congr 2; field_simp [hsp_pos.ne']] at hj
      have h1 := le_trans hj (le_csSup hbdd_u ⟨l, hl, rfl⟩)
      have hsum_nn : 0 ≤ ∑ x, P x * (2 : ℝ) ^ (-sp * l x) := Finset.sum_nonneg fun x _ =>
        mul_nonneg (hP.1 x) (Real.rpow_nonneg (by norm_num) _)
      calc ∑ x, P x * (2 : ℝ) ^ (-sp * l x)
          = ((∑ x, P x * (2 : ℝ) ^ (-sp * l x)) ^ (u / sp)) ^ (sp / u) := by
            rw [← Real.rpow_mul hsum_nn, show u / sp * (sp / u) = 1 by
              field_simp [hsp_pos.ne', hu_pos.ne'], Real.rpow_one]
        _ ≤ Su ^ (sp / u) := Real.rpow_le_rpow (by positivity) h1 (div_pos hsp_pos hu_pos).le
    have h2 := Real.rpow_le_rpow (le_trans (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hP.1 x) (Real.rpow_nonneg (by norm_num) _))
      (le_csSup hbdd_sp ⟨fun _ => 2, by
        rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
        exact const_upperVector G 2, rfl⟩))
        hinv_r (by positivity)
    rw [← Real.rpow_mul hSu_nn, show sp / u * (u / sp) = 1 by
      field_simp [hsp_pos.ne', hu_pos.ne'], Real.rpow_one] at h2
    exact le_trans (Real.rpow_le_rpow (V_b_pos G 2 hsp_pos.le).le hV_sp_le (by positivity)) h2
  have hC2_le : C_b G 2 u ≤ (u / sp) * C_b G 2 sp := by
    unfold C_b; have hlog := log2_le_log2 (Real.rpow_pos_of_pos (V_b_pos G 2 hsp_pos.le) _) hV2_rpow
    rw [log2_rpow_eq (V_b_pos G 2 hsp_pos.le)] at hlog; linarith
  have hcancel : (u / sp) * (sp * ((2 : ℕ+) : ℕ) * (D323 : ℝ)) =
      u * ((2 : ℕ+) : ℕ) * (D323 : ℝ) := by field [hsp_pos.ne']
  nlinarith [show 0 ≤ u / sp by positivity]

/-- Scaled guard three-threshold separation (§20.8 on §11.5):
for `table323` (`H = 10^16`, `d = 991/100`), gives the 6 exact vertices of `guard_path`,
the 5 non-box LP constraints `P323`, and strict separation `1/2 < s_L < a ≤ 1`. -/
theorem guard_path_three_thresholds : let D : ℚ := D323
    let hD0 : 0 ≤ D := by { norm_num [D, D323, d323, H323] }; let a := sCrit table323 D hD0
    (∀ k : Fin 6, IsUpperVector table323 1 (fun w => (v323Cols k (w 0) : ℝ) / H323)) ∧
    (∀ l : Word table323.X 1 → ℝ, IsUpperVector table323 1 l →
      P323 (fun x => (H323 : ℝ) * l (fun _ => x))) ∧
    (∀ l : Fin 3 → ℝ, P323 l → ∃ μ : Fin 6 → ℝ, IsProbDist μ ∧
        ∀ x : Fin 3, ∑ k : Fin 6, μ k * (v323Cols k x : ℝ) ≤ l x) ∧
    (R_J (guardPath323 (1 / 2) (by norm_num) (by norm_num)) D hD0 = R_J table323 D hD0 ∧
     ∃ p : Fin 3 → ℝ, IsProbDist p ∧ (∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1), 1 / 2 < s →
         g table323 p < g (guardPath323 s hs0 hs1) p)) ∧
    (∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1), IsUpperVector (guardPath323 s hs0 hs1) 2
        (fun u => (L323Mat (u 0) (u 1) : ℝ) / H323) ↔ s ≤ sL323) ∧
    ((1 / 2 : ℝ) < (sL323 : ℝ) ∧ (sL323 : ℝ) < a ∧ a ≤ 1 ∧
     R_J_guard table323 D hD0 a = R_C table323 D hD0) := by
  intro D hD0 a; have hD_pos : 0 < D := by norm_num [D, D323, d323, H323]
  have hD1 : D ≤ 1 := by norm_num [D, D323, d323, H323]
  have hH_pos : (0 : ℝ) < H323 := by norm_num [H323]
  have h12_eq : R_J (guardPath323 (1 / 2) (by norm_num) (by norm_num)) D hD0 =
      R_J table323 D hD0 := by
    rw [((guardPath323_eq_scaledGuard (1 / 2) (by norm_num) (by norm_num)).2.2 D hD0 hD1).1]
    exact (((scaled_guard_invariance table323 (1 / 2) (by norm_num) (by norm_num)).2.1
      (by simp [table323])).2 D hD0 hD1).1
  have hjump : ∃ p : Fin 3 → ℝ, IsProbDist p ∧
      (∀ (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1), 1 / 2 < s →
        g table323 p < g (guardPath323 s hs0 hs1) p) := by
    let den : ℝ := 3 * (H323 : ℝ) - 3; have hden_pos : 0 < den := by dsimp [den]; norm_num [H323]
    let p : Fin 3 → ℝ := ![(H323 : ℝ) / den, 9 / den, (2 * (H323 : ℝ) - 12) / den]
    have hp : IsProbDist p := ⟨fun x => by fin_cases x <;> dsimp [p, den] <;> norm_num [H323],
      by rw [Fin.sum_univ_three]; dsimp [p, den]; field [hden_pos.ne']⟩
    have h100 : (100 : ℝ) ≤ H323 := by { norm_num [H323] }; have hg_p : g table323 p = 9 / den := by
      have hq_eq : ∀ q : Fin table323.Q, h_q table323 p q = 9 / den := fun q => le_antisymm
        (le_trans (Finset.inf'_le _ (Finset.mem_univ
          (if q.1 = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩))) (le_of_eq <| by
            erw [Fin.sum_univ_three]; fin_cases q <;> simp [p, table323, rawLoss323] <;>
              field [hH_pos.ne', hden_pos.ne']))
        (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ => by
          erw [Fin.sum_univ_three]; fin_cases q <;> fin_cases a
          all_goals simp [p, table323, rawLoss323]
          all_goals field_simp [hH_pos.ne', hden_pos.ne']; all_goals linarith [h100])
      exact le_antisymm (Finset.sup'_le (fin_univ_nonempty table323.hQ) _ fun q _ => (hq_eq q).le)
        (hq_eq 0 ▸ Finset.le_sup' (fun q' => h_q table323 p q') (Finset.mem_univ 0))
    have hhat_ge : 18 / den ≤ gHat table323 p := by
      let u : Fin 3 → ℝ := ![(H323 : ℝ) / ((H323 : ℝ) + 9), 0, 9 / ((H323 : ℝ) + 9)]
      let w : Fin 3 → ℝ := ![0, 9 / (2 * (H323 : ℝ) - 12),
        (2 * (H323 : ℝ) - 21) / (2 * (H323 : ℝ) - 12)]
      have hHp9 : (0 : ℝ) < (H323 : ℝ) + 9 := by positivity
      have h2Hm : (0 : ℝ) < 2 * (H323 : ℝ) - 12 := by norm_num [H323]
      have hu : IsProbDist u := ⟨fun x => by fin_cases x <;> dsimp [u] <;> norm_num [H323],
        by rw [Fin.sum_univ_three]; dsimp [u]; field [hHp9.ne']⟩
      have hw : IsProbDist w := ⟨fun x => by fin_cases x <;> dsimp [w] <;> norm_num [H323],
        by rw [Fin.sum_univ_three]; dsimp [w]; field [h2Hm.ne']⟩
      let lam : Fin 2 → ℝ := ![((H323 : ℝ) + 9) / den, (2 * (H323 : ℝ) - 12) / den]
      have hsplit : IsConcaveSplit table323 p lam ![u, w] := ⟨by decide,
        ⟨fun i => by fin_cases i <;> dsimp [lam, den] <;> norm_num [H323],
          by rw [Fin.sum_univ_two]; dsimp [lam, den]; field [hden_pos.ne']⟩,
        fun i => by fin_cases i <;> [exact hu; exact hw],
        fun x => by fin_cases x <;> rw [Fin.sum_univ_two] <;> dsimp [lam, u, w, p, den] <;>
          field [hden_pos.ne', hHp9.ne', h2Hm.ne']⟩
      have hgu : 9 / ((H323 : ℝ) + 9) ≤ g table323 u :=
        le_trans (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ => by
          erw [Fin.sum_univ_three]; fin_cases a; all_goals simp [u, table323, rawLoss323]
          all_goals field_simp [hH_pos.ne', hHp9.ne']; all_goals linarith)
          (Finset.le_sup' (fun q' => h_q table323 u q') (Finset.mem_univ 0))
      have hgw : 9 / (2 * (H323 : ℝ) - 12) ≤ g table323 w :=
        le_trans (Finset.le_inf' (fin_univ_nonempty table323.hA) _ fun a _ => by
          erw [Fin.sum_univ_three]; fin_cases a; all_goals simp [w, table323, rawLoss323]
          all_goals field_simp [hH_pos.ne', h2Hm.ne']; all_goals nlinarith)
          (Finset.le_sup' (fun q' => h_q table323 w q') (Finset.mem_univ 1))
      have hsum := sum_mul_g_le_gHat table323 2 (by decide) lam ![u, w] hsplit
      rw [Fin.sum_univ_two] at hsum
      have hid : lam 0 * (9 / ((H323 : ℝ) + 9)) + lam 1 * (9 / (2 * (H323 : ℝ) - 12)) =
          18 / den := by dsimp [lam]; field [hden_pos.ne', hHp9.ne', h2Hm.ne']
      have hl0 : 0 ≤ lam 0 := by dsimp [lam, den]; norm_num [H323]
      have hl1 : 0 ≤ lam 1 := by { dsimp [lam, den]; norm_num [H323] }; nlinarith
    refine ⟨p, hp, fun s hs0 hs1 hs_gt => ?_⟩
    rw [(guardPath323_eq_scaledGuard s hs0 hs1).1 p hp,
      scaledGuard_g_formula table323 s hs0 hs1 p hp]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have hsR : (1 / 2 : ℝ) < (s : ℝ) := by { exact_mod_cast hs_gt }; rw [hg_p]
    calc (9 : ℝ) / den = (1 / 2 : ℝ) * (18 / den) := by ring
      _ < (s : ℝ) * (18 / den) := mul_lt_mul_of_pos_right hsR (by positivity)
      _ ≤ (s : ℝ) * gHat table323 p := mul_le_mul_of_nonneg_left hhat_ge
          (Rat.cast_nonneg.mpr hs0)
  have hsL_bounds : 0 ≤ sL323 ∧ sL323 ≤ 1 := by norm_num [sL323, H323]
  have hsL_gt : (1 / 2 : ℝ) < (sL323 : ℝ) := by dsimp [sL323]; norm_num [H323]
  have hRC_gt : R_J table323 D hD0 < R_C table323 D hD0 := by
    have := witness_3x2x3_minimal_question; linarith [this.2.2.1, this.2.2.2.1, this.2.2.2.2]
  have hsL_lt_a : (sL323 : ℝ) < a := by
    let G := guardPath323 sL323 hsL_bounds.1 hsL_bounds.2
    let Ts := scaledGuardTable table323 sL323 hsL_bounds.1 hsL_bounds.2
    let high : ℝ := 41 / 40; let mid : ℝ := 253 / 250; let low : ℝ := 251 / 250
    have hlow_pos : 0 < log2 low := by
      unfold log2; exact div_pos (Real.log_pos (by norm_num [low])) log_two_pos
    have hR1_gt : (9 / 100 : ℝ) * log2 low < R_b table323 1 D := by
      let sm : ℝ := (H323 : ℝ) * log2 mid
      have hsm_nn : 0 ≤ sm := mul_nonneg hH_pos.le (log2_nonneg (by norm_num [mid]))
      have hV1_ub := table323_V1_ub_via_P323 (by norm_num [mid] : 251 / 250 ≤ mid)
        (by norm_num [mid] : mid ≤ 41 / 40)
      have hV1_pos := V_b_pos table323 1 hsm_nn
      have hpow_neg : V_b table323 1 sm ^ 100 * mid ^ 991 * low ^ 9 < 1 :=
        lt_of_le_of_lt (by gcongr; exact hV1_ub) v323Fn_100_ineqs.2
      have hlog_lt : log2 (V_b table323 1 sm ^ 100 * mid ^ 991 * low ^ 9) < 0 := by
        unfold log2; exact div_neg_of_neg_of_pos (Real.log_neg (by positivity) hpow_neg) log_two_pos
      rw [log2_mul_add (by positivity) (by norm_num [low]),
        log2_mul_add (pow_pos hV1_pos 100) (by norm_num [mid]),
        log2_pow_eq hV1_pos 100, log2_pow_eq (by norm_num [mid]) 991,
        log2_pow_eq (by norm_num [low]) 9] at hlog_lt
      have hD_eq : (D : ℝ) = 991 / (100 * (H323 : ℝ)) := by dsimp [D, D323, d323]; push_cast; ring
      have hobj_gt :
          (9 / 100 : ℝ) * log2 low < C_b table323 1 sm - sm * ((1 : ℕ+) : ℕ) * (D : ℝ) := by
        unfold C_b; rw [hD_eq]; dsimp [sm]; rw [ch05_pnat_one_coe, mul_one]
        have hcancel :
            (H323 : ℝ) * log2 mid * (991 / (100 * (H323 : ℝ))) = 991 * log2 mid / 100 := by
          field_simp [hH_pos.ne']
        rw [hcancel]; linarith
      exact lt_of_lt_of_le hobj_gt (le_csSup (R_b_set_bddAbove table323 1 hD0) ⟨sm, hsm_nn, rfl⟩)
    have hobj2_lo : ∀ {u : ℝ}, 0 ≤ u → u ≤ (H323 : ℝ) * log2 low →
        (C_b G 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ)) / 2 ≤ (9 / 100 : ℝ) * log2 low := by
      intro u hu hu_le
      let lmid1 : Word 3 (1 : ℕ+).1 → ℝ := fun w => if (w 0).1 = 0 then 9 / H323 else 10 / H323
      have hlmid1_T : IsUpperVector table323 1 lmid1 := by
        have hm1 := (isUpperVector_one_iff table323 _).mp (v323Cols_uv 1)
        refine (isUpperVector_one_iff table323 lmid1).mpr ⟨fun x => by
          fin_cases x <;> dsimp [lmid1] <;> norm_num [H323], fun p hp =>
          le_trans (hm1.2 p hp) (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            fin_cases x <;> simp [lmid1, v323Cols] <;> norm_num [H323]) (hp.1 x))⟩
      have hlmid1_G := table323_uv1_to_guard hsL_bounds.1 hsL_bounds.2 hlmid1_T
      let lmid2 : Word G.X (2 : ℕ+).1 → ℝ := fun w => lmid1 (fun _ => w 0) + lmid1 (fun _ => w 1)
      have hlmid2_G : IsUpperVector G 2 lmid2 := uv1_add_uv1_is_uv2 G hlmid1_G hlmid1_G
      have hmax2 : ∀ w : Word G.X (2 : ℕ+).1, lmid2 w ≤ 20 / (H323 : ℝ) := fun w => by
        dsimp [lmid2, lmid1]
        have h0 : (if (w 0).1 = 0 then (9 : ℝ) / H323 else 10 / H323) ≤ 10 / H323 := by
          split_ifs <;> [exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le; exact le_rfl]
        have h1 : (if (w 1).1 = 0 then (9 : ℝ) / H323 else 10 / H323) ≤ 10 / H323 := by
          split_ifs <;> [exact div_le_div_of_nonneg_right (by norm_num) hH_pos.le; exact le_rfl]
        linarith
      have hV2_lb : (2 : ℝ) ^ (-u * (20 / (H323 : ℝ))) ≤ V_b G 2 u := by
        refine le_csInf (outer_Vb_nonempty' G 2 u) ?_; rintro _ ⟨P, hP, rfl⟩
        calc (2 : ℝ) ^ (-u * (20 / (H323 : ℝ)))
            = ∑ x, P x * (2 : ℝ) ^ (-u * (20 / (H323 : ℝ))) := by
              rw [← Finset.sum_mul, hP.2, one_mul]
          _ ≤ ∑ x, P x * (2 : ℝ) ^ (-u * lmid2 x) := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by nlinarith [hmax2 x, hu])) (hP.1 x)
          _ ≤ _ := le_csSup (inner_Vb_bddAbove G 2 hu hP) ⟨lmid2, hlmid2_G, rfl⟩
      have hC2_ub : C_b G 2 u ≤ u * (20 / (H323 : ℝ)) := by
        unfold C_b; have hlog := log2_le_log2 (by positivity) hV2_lb; rw [log2_two_rpow] at hlog
        linarith
      have hD_eq : (D : ℝ) = 991 / (100 * (H323 : ℝ)) := by dsimp [D, D323, d323]; push_cast; ring
      have hle_u : u * (9 / (100 * (H323 : ℝ))) ≤ (9 / 100 : ℝ) * log2 low :=
        calc u * (9 / (100 * (H323 : ℝ))) ≤ ((H323 : ℝ) * log2 low) * (9 / (100 * (H323 : ℝ))) :=
              mul_le_mul_of_nonneg_right hu_le (by positivity)
          _ = _ := by field_simp [hH_pos.ne']
      rw [hD_eq, ch05_pnat_two_coe]; linarith
    have hobj2_mid : ∃ M2 : ℝ, M2 < R_b table323 1 D ∧
        ∀ u ∈ Set.Icc ((H323 : ℝ) * log2 low) ((H323 : ℝ) * log2 high),
          (C_b G 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ)) / 2 ≤ M2 := by
      let ulo := (H323 : ℝ) * log2 low; let uhi := (H323 : ℝ) * log2 high
      let f : ℝ → ℝ := fun u => (C_b G 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ)) / 2
      have hcont : ContinuousOn f (Set.Icc ulo uhi) := by
        rw [Metric.continuousOn_iff]; intro u hu ε hε
        refine ⟨ε / (1 + (D : ℝ)), div_pos hε (by positivity), fun v hv hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hu0 : 0 ≤ u := (mul_nonneg hH_pos.le hlow_pos.le).trans hu.1
        have hv0 : 0 ≤ v := (mul_nonneg hH_pos.le hlow_pos.le).trans hv.1
        have hdiff : |C_b G 2 v - C_b G 2 u| ≤ 2 * |v - u| := by
          rcases le_total u v with huv | hvu
          · have hc := C_b_mono_and_lipschitz G 2 hu0 huv
            rw [abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr huv)]; simpa using hc.2
          · have hc := C_b_mono_and_lipschitz G 2 hv0 hvu
            rw [abs_sub_comm (C_b G 2 v), abs_of_nonneg hc.1, abs_sub_comm v u,
              abs_of_nonneg (sub_nonneg.mpr hvu)]; simpa using hc.2
        calc |f v - f u| = |(C_b G 2 v - C_b G 2 u) / 2 - (D : ℝ) * (v - u)| := by
              congr 1; dsimp [f]; rw [ch05_pnat_two_coe]; ring
          _ ≤ |C_b G 2 v - C_b G 2 u| / 2 + (D : ℝ) * |v - u| := by
              calc _ ≤ |(C_b G 2 v - C_b G 2 u) / 2| + |(D : ℝ) * (v - u)| := abs_sub _ _
                _ = _ := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
                    abs_of_nonneg (Rat.cast_nonneg.mpr hD0)]
          _ ≤ (1 + (D : ℝ)) * |v - u| := by linarith
          _ < _ := by calc (1 + (D : ℝ)) * |v - u| < (1 + (D : ℝ)) * (ε / (1 + (D : ℝ))) :=
              mul_lt_mul_of_pos_left hdist (by positivity)
              _ = ε := mul_div_cancel₀ _ (by positivity)
      obtain ⟨um, hum_mem, hum_max⟩ := isCompact_Icc.exists_isMaxOn ⟨ulo, le_rfl,
        mul_le_mul_of_nonneg_left (log2_le_log2 (by norm_num [low]) (by norm_num [low, high]))
          hH_pos.le⟩ hcont
      let tm : ℝ := (2 : ℝ) ^ (um / (H323 : ℝ)); have htm_lo : low ≤ tm := by
        calc low = (2 : ℝ) ^ log2 low := (two_rpow_log2 (by norm_num [low])).symm
          _ ≤ tm := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((le_div_iff₀ hH_pos).mpr (by linarith [hum_mem.1]))
      have htm_hi : tm ≤ high := by
        calc tm ≤ (2 : ℝ) ^ log2 high := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_iff₀ hH_pos).mpr (by linarith [hum_mem.2]))
          _ = high := two_rpow_log2 (by norm_num [high])
      have hum_eq : um = (H323 : ℝ) * log2 tm := by
        have hlog := log2_rpow_eq (by norm_num : (0 : ℝ) < 2) (um / (H323 : ℝ))
        rw [log2_two, mul_one] at hlog
        change log2 tm = um / (H323 : ℝ) at hlog; rw [hlog]; field_simp [hH_pos.ne']
      have hV_gt := (guardPath_V2_gt htm_lo htm_hi).2; rw [← hum_eq] at hV_gt
      have hum_nn : 0 ≤ um := (mul_nonneg hH_pos.le hlow_pos.le).trans hum_mem.1
      have hC_lt : C_b G 2 um / 2 < C_b table323 1 um := by
        unfold C_b; have hlog := div_lt_div_of_pos_right
          (Real.log_lt_log (pow_pos (V_b_pos table323 1 hum_nn) 2) hV_gt) log_two_pos
        change log2 (V_b table323 1 um ^ 2) < log2 (V_b G 2 um) at hlog
        rw [log2_pow_eq (V_b_pos table323 1 hum_nn) 2] at hlog; linarith
      have hfm_lt : f um < R_b table323 1 D := by
        have hobj1 := le_csSup (R_b_set_bddAbove table323 1 hD0) ⟨um, hum_nn, rfl⟩
        have hfeq : f um = C_b G 2 um / 2 - um * (D : ℝ) := by
          dsimp [f]; rw [ch05_pnat_two_coe]; ring
        rw [ch05_pnat_one_coe, mul_one] at hobj1; linarith
      exact ⟨f um, hfm_lt, fun u hu => hum_max hu⟩
    obtain ⟨M2, hM2_lt, hM2_ub⟩ := hobj2_mid; let cap := max ((9 / 100 : ℝ) * log2 low) M2
    have hR2_le : R_b G 2 D / 2 ≤ cap := by
      rw [div_le_iff₀ (by norm_num)]
      refine csSup_le (R_b_set_nonempty G 2 D) ?_; rintro _ ⟨u, hu, rfl⟩
      by_cases h1 : u ≤ (H323 : ℝ) * log2 low
      · linarith [hobj2_lo hu h1, le_max_left ((9 / 100 : ℝ) * log2 low) M2]
      · by_cases h2 : u ≤ (H323 : ℝ) * log2 high
        · linarith [hM2_ub u ⟨le_of_not_ge h1, h2⟩, le_max_right ((9 / 100 : ℝ) * log2 low) M2]
        · linarith [guardPath_hi_nonpos (le_of_not_ge h2),
            show 0 ≤ cap from le_trans (mul_nonneg (by norm_num) hlow_pos.le) (le_max_left _ _)]
    have hRJ_lt : R_J Ts D hD0 < R_C table323 D hD0 := by
      rw [← ((guardPath323_eq_scaledGuard sL323 hsL_bounds.1 hsL_bounds.2).2.2 D hD0 hD1).1]
      have hcap_lt : cap < R_b table323 1 D := max_lt hR1_gt hM2_lt
      have hb := operational_bridge_R_C_eq_R_L_eq_R_1 table323 D hD0 hD1
      linarith [R_J_le_R_b_div G 2 hD_pos, hb.1, hb.2.1]
    exact ((sCrit_spec table323 hD0 hD_pos hD1).2.2 hRC_gt).2 sL323 hsL_bounds.1 hsL_bounds.2 hRJ_lt
  have ha_spec := sCrit_spec table323 hD0 hD_pos hD1
  exact ⟨v323Cols_uv, table323_uv_in_P323, P323_dominates, ⟨h12_eq, hjump⟩,
    fun s hs0 hs1 => guardPath323_L323_iff s hs0 hs1,
    ⟨hsL_gt, hsL_lt_a, ha_spec.1.2, (ha_spec.2.2 hRC_gt).1⟩⟩
end GuardPathAndThresholds
section MetricCriticalScale
noncomputable def finMax {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty hn) p
private lemma sum_ite_eq_zero_mul {n : ℕ} (x0 : Fin n) (c : ℝ) {p : Fin n → ℝ}
    (hp : ∑ x, p x = 1) :
    ∑ x : Fin n, (if x = x0 then (0 : ℝ) else c * p x) = c * (1 - p x0) := by
  have h0 : ∑ x ∈ Finset.univ.erase x0, (if x = x0 then (0 : ℝ) else c * p x) =
      ∑ x ∈ Finset.univ.erase x0, c * p x :=
    Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]; simp only [↓reduceIte, zero_add]
  rw [h0, Finset.sum_erase_eq_sub (Finset.mem_univ x0), ← Finset.mul_sum, hp]; ring
lemma metric_g_bounds {L H : ℚ} (T : MetricLossTable) (hLH : InMetricClassLH L H T)
    {p : Fin T.X → ℝ} (hp : IsProbDist p) :
    (L : ℝ) * (1 - finMax T.hX p) ≤ g T.toLossTable p ∧
    g T.toLossTable p ≤ gHat T.toLossTable p ∧
    gHat T.toLossTable p ≤ (H : ℝ) * (1 - finMax T.hX p) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hLH.1
  have hLH_lt : (L : ℝ) < (H : ℝ) := Rat.cast_lt.mpr hLH.2.1
  obtain ⟨xMax, _, hxMax⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hX) p
  have hg_lb : (L : ℝ) * (1 - finMax T.hX p) ≤ g T.toLossTable p := by
    let q0 : Fin T.Q := ⟨0, T.hQ⟩
    refine le_trans ?_ (Finset.le_sup' (fun q => h_q T.toLossTable p q) (Finset.mem_univ q0))
    refine Finset.le_inf' (fin_univ_nonempty T.hA) _ fun a _ => ?_
    let xa : Fin T.X := ⟨a.1, T.eq_dim ▸ a.2⟩
    have hxa_le : p xa ≤ finMax T.hX p := Finset.le_sup' p (Finset.mem_univ xa)
    have hterm : ∀ x : Fin T.X,
        (if x = xa then (0 : ℝ) else (L : ℝ) * p x) ≤ p x * (T.c x q0 a : ℝ) := fun x => by
      by_cases hx : x = xa
      · subst hx; simp only [↓reduceIte]
        exact mul_nonneg (hp.1 _) (Rat.cast_nonneg.mpr (T.h_bounds _ _ _).1)
      · simp only [hx, ↓reduceIte]
        have hc := hLH.2.2.2 x xa q0 fun h => hx (Fin.ext h)
        rw [show (⟨xa.1, Nat.lt_of_lt_of_eq xa.2 T.eq_dim.symm⟩ : Fin T.A) = a from
          Fin.ext rfl] at hc
        have hLc : (L : ℝ) ≤ (T.c x q0 a : ℝ) := by
          rcases hc with h | h <;> rw [h] <;> [exact le_rfl; exact hLH_lt.le]
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hLc (hp.1 x)
    calc (L : ℝ) * (1 - finMax T.hX p) ≤ (L : ℝ) * (1 - p xa) := by nlinarith
      _ = ∑ x : Fin T.X, (if x = xa then (0 : ℝ) else (L : ℝ) * p x) :=
          (sum_ite_eq_zero_mul xa (L : ℝ) hp.2).symm
      _ ≤ ∑ x : Fin T.X, p x * (T.c x q0 a : ℝ) := Finset.sum_le_sum fun x _ => hterm x
  have hg_ub : ∀ {r : Fin T.X → ℝ}, IsProbDist r →
      g T.toLossTable r ≤ (H : ℝ) * (1 - finMax T.hX r) := fun {r} hr => by
    obtain ⟨xr, _, hxr⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty T.hX) r
    let ar : Fin T.A := ⟨xr.1, T.eq_dim.symm ▸ xr.2⟩
    refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ fun q _ =>
      le_trans (Finset.inf'_le _ (Finset.mem_univ ar)) ?_
    have hterm : ∀ x : Fin T.X,
        r x * (T.c x q ar : ℝ) ≤ if x = xr then (0 : ℝ) else (H : ℝ) * r x := fun x => by
      by_cases hx : x = xr
      · subst hx; simp only [↓reduceIte]
        rw [show ar = ⟨x.1, T.eq_dim ▸ x.2⟩ from Fin.ext rfl, T.diag_zero x q]; simp
      · simp only [hx, ↓reduceIte]
        have hc := hLH.2.2.2 x xr q fun h => hx (Fin.ext h)
        rw [show (⟨xr.1, Nat.lt_of_lt_of_eq xr.2 T.eq_dim.symm⟩ : Fin T.A) = ar from
          Fin.ext rfl] at hc
        have hcH : (T.c x q ar : ℝ) ≤ (H : ℝ) := by
          rcases hc with h | h <;> rw [h] <;> [exact hLH_lt.le; exact le_rfl]
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcH (hr.1 x)
    have hs := sum_ite_eq_zero_mul xr (H : ℝ) hr.2; rw [← hxr] at hs
    exact le_trans (Finset.sum_le_sum fun x _ => hterm x) (le_of_eq hs)
  have hgHat_ub : gHat T.toLossTable p ≤ (H : ℝ) * (1 - finMax T.hX p) := by
    refine csSup_le ⟨g T.toLossTable p, 1, Nat.one_pos, le_rfl, fun _ => 1, fun _ => p,
      ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, fun _ => by simp⟩, by simp⟩ ?_
    rintro _ ⟨n, _, _, lam, ps, ⟨_, hlam, hps, hsplit⟩, rfl⟩
    have hmax_conv : finMax T.hX p ≤ ∑ i : Fin n, lam i * finMax T.hX (ps i) := by
      calc finMax T.hX p = p xMax := hxMax
        _ = ∑ i : Fin n, lam i * ps i xMax := (hsplit xMax).symm
        _ ≤ ∑ i : Fin n, lam i * finMax T.hX (ps i) := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Finset.le_sup' (ps i) (Finset.mem_univ xMax)) (hlam.1 i)
    calc ∑ i : Fin n, lam i * g T.toLossTable (ps i)
        ≤ ∑ i : Fin n, lam i * ((H : ℝ) * (1 - finMax T.hX (ps i))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_ub (hps i)) (hlam.1 i)
      _ = (H : ℝ) * (1 - ∑ i : Fin n, lam i * finMax T.hX (ps i)) := by
          simp_rw [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_mul,
            hlam.2, one_mul]
      _ ≤ (H : ℝ) * (1 - finMax T.hX p) := by nlinarith
  exact ⟨hg_lb, g_le_gHat T.toLossTable hp, hgHat_ub⟩
lemma metric_sCrit_dichotomy {L H : ℚ} (T : MetricLossTable) (hLH : InMetricClassLH L H T)
    {D : ℚ} (hD0 : 0 ≤ D) (hD_pos : 0 < D) (hD1 : D ≤ 1) :
    (R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0 →
      (L : ℝ) / (H : ℝ) < sCrit T.toLossTable D hD0) ∧
    (R_J T.toLossTable D hD0 = R_C T.toLossTable D hD0 → sCrit T.toLossTable D hD0 = 0) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hLH.1
  have hH_pos : (0 : ℝ) < (H : ℝ) := lt_trans hL_pos (Rat.cast_lt.mpr hLH.2.1)
  have hs0 : 0 ≤ L / H := div_nonneg hLH.1.le (lt_trans hLH.1 hLH.2.1).le
  have hs1 : L / H ≤ 1 := (div_le_one (lt_trans hLH.1 hLH.2.1)).mpr hLH.2.1.le
  let Ts := scaledGuardTable T.toLossTable (L / H) hs0 hs1
  have hg_inv : ∀ p, IsProbDist p → g Ts p = g T.toLossTable p := fun p hp => by
    rw [scaledGuard_g_formula T.toLossTable (L / H) hs0 hs1 p hp, max_eq_left]
    have hmb := metric_g_bounds T hLH hp
    calc ((L / H : ℚ) : ℝ) * gHat T.toLossTable p
        ≤ ((L : ℝ) / (H : ℝ)) * ((H : ℝ) * (1 - finMax T.hX p)) := by
          push_cast; exact mul_le_mul_of_nonneg_left hmb.2.2 (by positivity)
      _ = (L : ℝ) * (1 - finMax T.hX p) := by field_simp [hH_pos.ne']
      _ ≤ g T.toLossTable p := hmb.1
  have hRJ_eq : R_J Ts D hD0 = R_J T.toLossTable D hD0 := by
    have hUV : ∀ (b : ℕ+) (l : Word T.X b.1 → ℝ), IsUpperVector Ts b l ↔
        IsUpperVector T.toLossTable b l := fun b l => by
      constructor <;> rintro ⟨h0, h1, hμ⟩ <;> refine ⟨h0, h1, fun μ hμ_p => ?_⟩ <;>
        have heq := Finset.sum_congr rfl fun (i : Fin b.1) _ =>
          hg_inv _ (marginal_isProbDist hμ_p i) <;> linarith [hμ μ hμ_p]
    have hRb : ∀ b : ℕ+, R_b Ts b D = R_b T.toLossTable b D := fun b => by
      have hV : V_b Ts b = V_b T.toLossTable b := by
        funext r; unfold V_b; congr 1; ext v; simp only [Set.mem_ofPred_eq, hUV]
      unfold R_b; simp_rw [show ∀ r, C_b Ts b r = C_b T.toLossTable b r from fun r => by
        unfold C_b; rw [hV]]
    have hb1 := operational_bridge_R_C_eq_R_L_eq_R_1 T.toLossTable D hD0 hD1
    have hb2 := operational_bridge_R_C_eq_R_L_eq_R_1 Ts D hD0 hD1
    rw [hb2.2.2, hb1.2.2]; exact congrArg iInf (funext fun b => by rw [hRb b])
  have hsp := sCrit_spec T.toLossTable hD0 hD_pos hD1; refine ⟨fun hlt => ?_, hsp.2.1⟩
  have h1 := (hsp.2.2 hlt).2 (L / H) hs0 hs1 (by rwa [hRJ_eq]); push_cast at h1; exact h1
def padLive (N : ℕ) (hN : 0 < N) (x : Fin 100) (i : Fin N) : Fin (100 * N + 3) :=
  ⟨x.1 * N + i.1, by have hx := x.2; have hi := i.2; nlinarith⟩
def padAux (N : ℕ) (a : Fin 3) : Fin (100 * N + 3) := ⟨100 * N + a.1, by omega⟩
def metricPadCost (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (u : Fin (100 * N + 3)) (q : Fin 30) (v : Fin (100 * N + 3)) : ℚ :=
  if hu : u.1 < 100 * N then if hv : v.1 < 100 * N then if u = v then 0 else H
    else L + (H - L) * table100.c ⟨u.1 / N, Nat.div_lt_of_lt_mul hu⟩ q ⟨v.1 - 100 * N, by omega⟩
  else
    if hv : v.1 < 100 * N then
      L + (H - L) * table100.c ⟨v.1 / N, Nat.div_lt_of_lt_mul hv⟩ q ⟨u.1 - 100 * N, by omega⟩
    else if u = v then 0 else L
def metricPaddingTable (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1) : MetricLossTable where
  X := 100 * N + 3; Q := 30; A := 100 * N + 3; hX := by omega; hQ := by decide; hA := by omega
  c := metricPadCost L H N hN
  h_bounds u q v := by
    dsimp [metricPadCost]; split_ifs with hu hv huv
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_trans hL0.le hLH.le, hH1⟩
    · have hc := table100.h_bounds ⟨u.1 / N, Nat.div_lt_of_lt_mul hu⟩ q ⟨v.1 - 100 * N, by omega⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · have hc := table100.h_bounds ⟨v.1 / N, Nat.div_lt_of_lt_mul hv⟩ q ⟨u.1 - 100 * N, by omega⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨hL0.le, le_trans hLH.le hH1⟩
  h_row_min u q := ⟨u, by dsimp [metricPadCost]; split_ifs <;> simp⟩
  eq_dim := rfl; diag_zero u q := by dsimp [metricPadCost]; split_ifs <;> simp
  symm u v q := by
    dsimp [metricPadCost]; split_ifs with hu hv huv hvu <;>
      first | rfl | exact absurd huv.symm hvu | exact absurd hvu.symm huv
  tri u v w q := by
    by_cases huw : u = w
    · subst huw; dsimp [metricPadCost]; split_ifs <;>
        first | (simp; done) | exact add_nonneg (by nlinarith [(table100.h_bounds _ _ _).1])
          (by nlinarith [(table100.h_bounds _ _ _).1])
    · by_cases huv : u = v
      · subst huv; dsimp [metricPadCost]; split_ifs <;> simp
      · by_cases hvw : v = w
        · subst hvw; dsimp [metricPadCost]; split_ifs <;> simp
        · have hlb : ∀ a b, a ≠ b → L ≤ metricPadCost L H N hN a q b := fun a b hab => by
            dsimp [metricPadCost]; split_ifs with ha hb
            · exact absurd hab ‹_›
            · exact hLH.le
            · nlinarith [(table100.h_bounds _ _ _).1]
            · nlinarith [(table100.h_bounds _ _ _).1]
            · exact absurd hab ‹_›
            · exact le_rfl
          have hub : ∀ a b, metricPadCost L H N hN a q b ≤ H := fun a b => by
            dsimp [metricPadCost]; split_ifs <;> first | exact hL0.le.trans hLH.le | exact le_rfl |
              exact hLH.le | nlinarith [(table100.h_bounds _ _ _).2]
          linarith [hub u w, hlb u v huv, hlb v w hvw]
private lemma metricPadding_isTwoPrice (L H : ℚ) (N : ℕ) (hN : 0 < N)
    (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L) (hH1 : H ≤ 1) :
    InMetricClassLH L H (metricPaddingTable L H N hN hL0 hLH hH2L hH1) := by
  refine ⟨hL0, hLH, hH2L, fun u v q huv => ?_⟩
  have hne : u ≠ v := fun h => huv (congrArg Fin.val h)
  dsimp [metricPaddingTable, metricPadCost]; split_ifs with hu hv
  · exact Or.inr rfl
  · rcases witness_100x30x3_gap.1 ⟨u.1 / N, Nat.div_lt_of_lt_mul hu⟩ q
        ⟨v.1 - 100 * N, by omega⟩ with h0 | h1 <;> [left; right] <;> [rw [h0]; rw [h1]] <;> ring
  · rcases witness_100x30x3_gap.1 ⟨v.1 / N, Nat.div_lt_of_lt_mul hv⟩ q
        ⟨u.1 - 100 * N, by omega⟩ with h0 | h1 <;> [left; right] <;> [rw [h0]; rw [h1]] <;> ring
  · exact Or.inl rfl
private lemma padLive_inj {N : ℕ} (hN : 0 < N) :
    Function.Injective (fun p : Fin 100 × Fin N => padLive N hN p.1 p.2) := fun p1 p2 hp => by
  have hv := congrArg Fin.val hp; dsimp [padLive] at hv
  have hd := congrArg (· / N) hv; have hm := congrArg (· % N) hv
  rw [mul_comm p1.1.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p1.2.2, add_zero,
    mul_comm p2.1.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p2.2.2, add_zero] at hd
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p1.2.2, Nat.mod_eq_of_lt p2.2.2] at hm
  exact Prod.ext (Fin.ext hd) (Fin.ext hm)
private lemma sum_padAux_eq (N : ℕ) (f : Fin (100 * N + 3) → ℝ) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin (100 * N + 3) => ¬ u.1 < 100 * N), f u =
      ∑ a : Fin 3, f (padAux N a) :=
  Finset.sum_bij (fun u hu => ⟨u.1 - 100 * N, by
    have := u.2; have := (Finset.mem_filter.mp hu).2; omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun u1 u2 h1 h2 heq => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2
      ext; have := congrArg Fin.val heq; dsimp at this; omega)
    (fun a _ => ⟨padAux N a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [padAux]; omega⟩,
      by ext; simp [padAux]⟩)
    fun u hu => by have := (Finset.mem_filter.mp hu).2; congr 1; ext; dsimp [padAux]; omega
private lemma sum_padLive_eq (N : ℕ) (hN : 0 < N) (f : Word (100 * N + 3) (1 : ℕ+).1 → ℝ) :
    ∑ w ∈ Finset.univ.filter (fun w : Word (100 * N + 3) (1 : ℕ+).1 => (w 0).1 < 100 * N),
        f w = ∑ p : Fin N × Fin 100, f (fun _ => padLive N hN p.2 p.1) :=
  Finset.sum_bij (fun w hw => (⟨(w 0).1 % N, Nat.mod_lt _ hN⟩,
      ⟨(w 0).1 / N, Nat.div_lt_of_lt_mul (Finset.mem_filter.mp hw).2⟩))
    (fun _ _ => Finset.mem_univ _)
    (fun w1 w2 _ _ h => by
      ext i; rw [word_pnat1_eq0 w1 i, word_pnat1_eq0 w2 i]
      have h1 := congrArg Fin.val (Prod.ext_iff.mp h).1
      have h2 := congrArg Fin.val (Prod.ext_iff.mp h).2; dsimp at h1 h2
      exact Fin.ext (by rw [← Nat.div_add_mod (w1 0).1 N, ← Nat.div_add_mod (w2 0).1 N, h2, h1]))
    (fun p _ => ⟨fun _ => padLive N hN p.2 p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp [padLive]; have := p.2.2; have := p.1.2; nlinarith⟩, by
      ext <;> dsimp [padLive]
      · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.2]
      · rw [mul_comm p.2.1 N, Nat.mul_add_div hN, Nat.div_eq_of_lt p.1.2, add_zero]⟩)
    fun w _ => by
      congr 1; ext i; rw [word_pnat1_eq0 w i]; ext; dsimp [padLive]
      rw [Nat.mul_comm, Nat.div_add_mod]
private lemma sum_tail_eq {n : ℕ} (N : ℕ) (hN : n = 100 * N + 3) (f : Fin n → ℝ)
    (h0 : ∀ a : Fin n, a.1 < 100 * N → f a = 0) :
    ∑ a : Fin n, f a = ∑ b : Fin 3, f ⟨100 * N + b.1, by omega⟩ := by
  subst hN
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin (100 * N + 3) =>
    ¬ a.1 < 100 * N)]
  rw [Finset.sum_eq_zero (fun a ha => h0 a (by simpa using (Finset.mem_filter.mp ha).2)),
    add_zero, sum_padAux_eq N]
  rfl
private lemma metricPadding_strict_gap {L H : ℚ} (hL0 : 0 < L) (hLH : L < H) (hH2L : H ≤ 2 * L)
    (hH1 : H ≤ 1) :
    let D : ℚ := L + (H - L) * (1 / 3); let hD0 : 0 ≤ D := by positivity
    ∃ (N : ℕ+) (T : MetricLossTable), T = metricPaddingTable L H N.1 N.2 hL0 hLH hH2L hH1 ∧
      R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0 := by
  intro D hD0; have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hD_le1 : D ≤ 1 := by dsimp [D]; nlinarith
  have hHL_pos : (0 : ℝ) < ((H - L : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hLH)
  have h13 : (0 : ℚ) ≤ 1 / 3 := by norm_num
  have hR2_lt : R_b table100 2 (1 / 3) / 2 < log2 (185 / 84) := witness_100x30x3_gap.2.2.2.2.1
  have hR1_gt : log2 (185 / 84) < R_b table100 1 (1 / 3) := by
    have hb := operational_bridge_R_C_eq_R_L_eq_R_1 table100 (1 / 3) h13 (by norm_num)
    linarith [witness_100x30x3_gap.2.2.2.2.2, hb.1, hb.2.1]
  obtain ⟨_, ⟨s1, hs1_nn, rfl⟩, hs1_gt⟩ := exists_lt_of_lt_csSup
    (R_b_set_nonempty table100 1 (1 / 3)) hR1_gt
  let gap : ℝ := (C_b table100 1 s1 - s1 * ((1 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ)) - log2 (185 / 84)
  have hgap_pos : 0 < gap := sub_pos.mpr hs1_gt; let u1 : ℝ := s1 / ((H - L : ℚ) : ℝ)
  have hu1_nn : 0 ≤ u1 := div_nonneg hs1_nn hHL_pos.le
  obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt (show (0 : ℝ) < gap / (3 * (u1 * (H : ℝ) + 1)) by
    have : 0 ≤ u1 * (H : ℝ) := mul_nonneg hu1_nn (by positivity); positivity)
  let M : ℕ+ := ⟨M0 + 1, Nat.succ_pos M0⟩
  have hM_eps : u1 * (H : ℝ) / (M : ℝ) < gap / 3 := by
    have h1 : (1 : ℝ) / (M : ℝ) < gap / (3 * (u1 * (H : ℝ) + 1)) := by simpa [M] using hM0
    have hden : 0 < u1 * (H : ℝ) + 1 := by
      have : 0 ≤ u1 * (H : ℝ) := mul_nonneg hu1_nn (by positivity); linarith
    have h2 : (u1 * (H : ℝ) + 1) * (1 / (M : ℝ)) < gap / 3 := by
      calc (u1 * (H : ℝ) + 1) * (1 / (M : ℝ))
          < (u1 * (H : ℝ) + 1) * (gap / (3 * (u1 * (H : ℝ) + 1))) := mul_lt_mul_of_pos_left h1 hden
        _ = gap / 3 := by field_simp [hden.ne']
    nlinarith [show 0 ≤ (1 : ℝ) / (M : ℝ) by positivity,
      show u1 * (H : ℝ) / (M : ℝ) = u1 * (H : ℝ) * (1 / (M : ℝ)) by ring]
  have hV1_pos : 0 < V_b table100 1 s1 := V_b_pos table100 1 hs1_nn
  let base_term : ℝ := (2 : ℝ) ^ (-u1 * (L : ℝ)) * V_b table100 1 s1
  have hbase_pos : 0 < base_term := by positivity
  have h2gap_pos : 0 < (2 : ℝ) ^ (gap / 3) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (gap / 3) := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt (show (0 : ℝ) <
      base_term * ((2 : ℝ) ^ (gap / 3) - 1) / (30 * (M : ℝ)) by positivity)
  let N : ℕ+ := ⟨N0 + 1, Nat.succ_pos N0⟩; let T := metricPaddingTable L H N.1 N.2 hL0 hLH hH2L hH1
  refine ⟨N, T, rfl, ?_⟩
  have hN_err : 30 * (M : ℝ) / (N : ℝ) < base_term * ((2 : ℝ) ^ (gap / 3) - 1) := by
    have h1 : (1 : ℝ) / (N : ℝ) < base_term * ((2 : ℝ) ^ (gap / 3) - 1) / (30 * (M : ℝ)) := by
      simpa [N] using hN0
    calc 30 * (M : ℝ) / (N : ℝ) = (30 * (M : ℝ)) * (1 / (N : ℝ)) := by ring
      _ < _ := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = _ := by field_simp [show (30 : ℝ) * (M : ℝ) ≠ 0 by positivity]
  have hD_eq : (D : ℝ) = (L : ℝ) + ((H - L : ℚ) : ℝ) * ((1 / 3 : ℚ) : ℝ) := by
    dsimp [D]; push_cast; ring
  have hR2_le : R_b T.toLossTable 2 D ≤ R_b table100 2 (1 / 3) := by
    refine csSup_le (R_b_set_nonempty T.toLossTable 2 D) ?_; rintro _ ⟨u, hu, rfl⟩
    let s : ℝ := ((H - L : ℚ) : ℝ) * u; have hs : 0 ≤ s := mul_nonneg hHL_pos.le hu
    let proj : Fin T.X → Fin table100.X := fun w =>
      if hw : w.1 < 100 * N.1 then ⟨w.1 / N.1, by
        show w.1 / N.1 < 100; exact Nat.div_lt_of_lt_mul hw⟩ else ⟨0, table100.hX⟩
    have hV2_lb : (2 : ℝ) ^ (-(2 * u * (L : ℝ))) * V_b table100 2 s ≤ V_b T.toLossTable 2 u := by
      refine le_csInf (outer_Vb_nonempty' T.toLossTable 2 u) ?_; rintro _ ⟨Pplus, hPplus, rfl⟩
      let P : Word table100.X (2 : ℕ+).1 → ℝ := fun v =>
        ∑ w ∈ Finset.univ.filter (fun w : Word T.X (2 : ℕ+).1 =>
          (fun i => proj (w i)) = v), Pplus w
      have hP_prob : IsProbDist P := ⟨fun v => Finset.sum_nonneg fun w _ => hPplus.1 w, by
        rw [← Finset.sum_fiberwise_of_maps_to
          (t := (Finset.univ : Finset (Word table100.X (2 : ℕ+).1)))
          (fun w _ => Finset.mem_univ (fun i => proj (w i))) Pplus]; exact hPplus.2⟩
      have hV_le_P : V_b table100 2 s ≤ sSup { r : ℝ | ∃ l : Word table100.X (2 : ℕ+).1 → ℝ,
          IsUpperVector table100 2 l ∧ r = ∑ v, P v * (2 : ℝ) ^ (-s * l v) } :=
        csInf_le (outer_Vb_bddBelow' table100 2 hs) ⟨P, hP_prob, rfl⟩
      have hpos_f : 0 < (2 : ℝ) ^ (-(2 * u * (L : ℝ))) := by positivity
      refine le_trans (mul_le_mul_of_nonneg_left hV_le_P hpos_f.le) ?_; rw [← div_le_iff₀' hpos_f]
      refine csSup_le ⟨_, fun _ => 2, by
        rw [show (2 : ℝ) = ((2 : ℕ+).1 : ℝ) by simp [ch05_pnat_two_val]]
        exact const_upperVector table100 2, rfl⟩ ?_
      rintro _ ⟨l, hl, rfl⟩
      rw [div_le_iff₀' hpos_f]
      obtain ⟨hl0, hl2, dec, hdec⟩ := (upperVector_duality table100 2 l).mp hl
      let lplus : Word T.X (2 : ℕ+).1 → ℝ := fun w =>
        2 * (L : ℝ) + ((H - L : ℚ) : ℝ) * l (fun i => proj (w i))
      let liftS : Simplex table100.A table100.hA → Simplex T.A T.hA := fun σ =>
        ⟨fun a => if ha : 100 * N.1 ≤ a.1 then σ.probs ⟨a.1 - 100 * N.1, by
          have hA3 : table100.A = 3 := rfl; omega⟩ else 0,
        fun a => by split_ifs <;> [exact σ.nonneg _; exact le_rfl], by
          rw [sum_tail_eq N.1 rfl _ fun a ha => by
            simp only [show ¬ 100 * N.1 ≤ a.1 by omega, ↓reduceDIte]]
          simp only [show ∀ b : Fin 3, 100 * N.1 ≤ 100 * N.1 + b.1 from fun _ => by omega,
            ↓reduceDIte]; rw [← σ.sum_one]
          exact Finset.sum_bij (fun b _ => ⟨b.1, by have hA : table100.A = 3 := rfl; omega⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg Fin.val h))
            (fun a _ => ⟨⟨a.1, by have hA : table100.A = 3 := rfl; omega⟩,
              Finset.mem_univ _, Fin.ext rfl⟩)
            (fun b _ => congrArg σ.probs (Fin.ext (by simp)))⟩
      have hlplus_uv : IsUpperVector T.toLossTable 2 lplus := by
        have h2_eq : ((2 : ℕ+).1 : ℝ) = 2 := by erw [ch05_pnat_two_val, Nat.cast_two]
        refine (upperVector_duality T.toLossTable 2 lplus).mpr
          ⟨fun w => by dsimp [lplus]; nlinarith [hl0 (fun i => proj (w i)),
            show (0 : ℝ) < (L : ℝ) by positivity],
          fun w => by
            have h2H : (H : ℝ) ≤ 1 := Rat.cast_le.mpr hH1
            have : 2 * (L : ℝ) + ((H - L : ℚ) : ℝ) * l (fun i => proj (w i)) ≤
                2 * (L : ℝ) + ((H - L : ℚ) : ℝ) * 2 := by nlinarith [hl2 (fun i => proj (w i))]
            dsimp [lplus]; rw [h2_eq]; push_cast at this ⊢; linarith,
          fun q pos => liftS (dec q pos), fun w q => ?_⟩
        have hpos_le : ∀ pos : Fin (2 : ℕ+).1, ∑ a : Fin T.A, (liftS (dec q pos)).probs a *
            (T.c (w pos) (q pos) a : ℝ) ≤ (L : ℝ) + ((H - L : ℚ) : ℝ) * ∑ b : Fin table100.A,
              (dec q pos).probs b * (table100.c (proj (w pos)) (q pos) b : ℝ) := fun pos => by
          rw [sum_tail_eq N.1 rfl _ fun a ha => by simp [liftS, show ¬ 100 * N.1 ≤ a.1 by omega]]
          have hterm_le : ∀ b : Fin 3, (liftS (dec q pos)).probs ⟨100 * N.1 + b.1, by
                dsimp [T, metricPaddingTable]; omega⟩ * (T.c (w pos) (q pos)
                  ⟨100 * N.1 + b.1, by dsimp [T, metricPaddingTable]; omega⟩ : ℝ) ≤
              (dec q pos).probs ⟨b.1, by decide⟩ * ((L : ℝ) + ((H - L : ℚ) : ℝ) *
                (table100.c (proj (w pos)) (q pos) ⟨b.1, by decide⟩ : ℝ)) := fun b => by
            dsimp [liftS]; simp only [show 100 * N.1 ≤ 100 * N.1 + b.1 by omega, ↓reduceDIte]
            rw [show (⟨100 * N.1 + b.1 - 100 * N.1, by decide⟩ : Fin table100.A) =
              ⟨b.1, by decide⟩ from Fin.ext (by simp)]
            refine mul_le_mul_of_nonneg_left ?_ ((dec q pos).nonneg _)
            dsimp [T, metricPaddingTable, metricPadCost, proj]
            have hnb : ¬ 100 * N.1 + b.1 < 100 * N.1 := by omega
            have hbeq : (⟨100 * N.1 + b.1 - 100 * N.1, by omega⟩ : Fin 3) = b := Fin.ext (by simp)
            by_cases hw : (w pos).1 < 100 * N.1
            · simp only [hw, hnb, ↓reduceDIte, hbeq]; push_cast; rfl
            · simp only [hw, hnb, ↓reduceDIte, hbeq]
              have hc0 := (table100.h_bounds 0 (q pos) ⟨b.1, by decide⟩).1
              split_ifs <;> push_cast <;> nlinarith
          refine le_trans (Finset.sum_le_sum fun b _ => hterm_le b) (le_of_eq ?_)
          rw [sum_t100_A, Fin.sum_univ_three]
          have hds := (dec q pos).sum_one; rw [sum_t100_A] at hds
          have h012 : (⟨0, by decide⟩ : Fin 3) = 0 ∧ (⟨1, by decide⟩ : Fin 3) = 1 ∧
            (⟨2, by decide⟩ : Fin 3) = 2 := ⟨rfl, rfl, rfl⟩
          rw [show (L : ℝ) = (L : ℝ) * 1 by ring, ← hds, h012.1, h012.2.1, h012.2.2]; ring
        rw [ch05_fin_sum_pnat_two]; have hd := hdec (fun i => proj (w i)) q
        rw [ch05_fin_sum_pnat_two] at hd
        have := add_le_add (hpos_le 0) (hpos_le 1); dsimp [lplus]; linarith
      have heq_sum : (2 : ℝ) ^ (-(2 * u * (L : ℝ))) * ∑ v, P v * (2 : ℝ) ^ (-s * l v) =
          ∑ w, Pplus w * (2 : ℝ) ^ (-u * lplus w) := by
        have hP_exp : ∑ v, P v * (2 : ℝ) ^ (-s * l v) =
            ∑ w, Pplus w * (2 : ℝ) ^ (-s * l (fun i => proj (w i))) := by
          dsimp [P]; simp_rw [Finset.sum_mul]
          exact (Finset.sum_fiberwise_of_maps_to
            (t := (Finset.univ : Finset (Word table100.X (2 : ℕ+).1)))
            (fun w _ => Finset.mem_univ (fun i => proj (w i)))
            (fun w => Pplus w * (2 : ℝ) ^ (-s * l (fun i => proj (w i))))).symm ▸
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w hw => by
              rw [(Finset.mem_filter.mp hw).2]
        rw [hP_exp, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [show (2 : ℝ) ^ (-u * lplus w) = (2 : ℝ) ^ (-(2 * u * (L : ℝ))) *
          (2 : ℝ) ^ (-s * l (fun i => proj (w i))) from by
          dsimp [lplus, s]; rw [← Real.rpow_add (by norm_num)]; congr 1; ring]
        ring
      rw [heq_sum]
      exact le_csSup (inner_Vb_bddAbove T.toLossTable 2 hu hPplus) ⟨lplus, hlplus_uv, rfl⟩
    have hC2_le : C_b T.toLossTable 2 u ≤ 2 * u * (L : ℝ) + C_b table100 2 s := by
      unfold C_b; have hV2_pos := V_b_pos table100 2 hs
      have hlog := log2_le_log2 (mul_pos (by positivity) hV2_pos) hV2_lb
      rw [log2_mul_add (by positivity) hV2_pos, log2_two_rpow] at hlog; linarith
    have hobj : C_b T.toLossTable 2 u - u * ((2 : ℕ+) : ℕ) * (D : ℝ) ≤
        C_b table100 2 s - s * ((2 : ℕ+) : ℕ) * ((1 / 3 : ℚ) : ℝ) := by
      rw [hD_eq]; rw [ch05_pnat_two_coe] at *; dsimp [s]; linarith
    exact le_trans hobj (le_csSup (R_b_set_bddAbove table100 2 (1 / 3)) ⟨s, hs, rfl⟩)
  have hR1_gt : log2 (185 / 84) < R_b T.toLossTable 1 D := by
    obtain ⟨Popt, hPopt, hPopt_sup⟩ := exists_optimal_prior_V_b table100 1 s1 hs1_nn
    let eW100 : Fin 100 ≃ Word table100.X (1 : ℕ+).1 :=
      { toFun := fun x _ => ⟨x.1, by change x.1 < 100; exact x.2⟩
        invFun := fun w => ⟨(w 0).1, by change (w 0).1 < 100; exact (w 0).2⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun w => funext fun t => by
          have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp (show t.1 < 1 from t.2))
          rw [ht]; rfl }
    let Pplus : Word T.X (1 : ℕ+).1 → ℝ := fun w =>
      if h : (w 0).1 < 100 * N.1 then
        Popt (fun _ => ⟨(w 0).1 / N.1, Nat.div_lt_of_lt_mul h⟩) / (N.1 : ℝ) else 0
    have hPopt_sum : ∑ x : Fin 100, Popt (fun _ => x) = 1 :=
      (Fintype.sum_equiv eW100 _ Popt fun _ => rfl).trans hPopt.2
    have hPplus_sum : ∑ w : Word T.X (1 : ℕ+).1, Pplus w * 1 = 1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Word T.X (1 : ℕ+).1 =>
        (w 0).1 < 100 * N.1),
        Finset.sum_eq_zero (fun w hw => by simp [Pplus, (Finset.mem_filter.mp hw).2]), add_zero]
      change (∑ w ∈ Finset.univ.filter (fun w : Word (100 * N.1 + 3) (1 : ℕ+).1 =>
        (w 0).1 < 100 * N.1), Pplus w * 1) = 1
      rw [sum_padLive_eq N.1 N.2, Fintype.sum_prod_type]
      simp_rw [Pplus, padLive, show ∀ (i : Fin N.1) (x : Fin 100), x.1 * N.1 + i.1 < 100 * N.1 from
        fun i x => by have := x.2; have := i.2; nlinarith, ↓reduceDIte,
        show ∀ (i : Fin N.1) (x : Fin 100), (x.1 * N.1 + i.1) / N.1 = x.1 from fun i x => by
          rw [mul_comm x.1 N.1, Nat.mul_add_div N.2, Nat.div_eq_of_lt i.2, add_zero], mul_one]
      rw [Finset.sum_comm]; simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (show (N.1 : ℝ) ≠ 0 by positivity)]; exact hPopt_sum
    have hPplus_prob : IsProbDist Pplus := ⟨fun w => by
      dsimp [Pplus]; split_ifs <;> [exact div_nonneg (hPopt.1 _) (by positivity); exact le_rfl],
      by simpa using hPplus_sum⟩
    have hV1_ub : V_b T.toLossTable 1 u1 ≤
        base_term * (2 : ℝ) ^ (gap / 3) + 30 * (M : ℝ) / (N : ℝ) := by
      refine csInf_le (outer_Vb_bddBelow' T.toLossTable 1 hu1_nn) ⟨Pplus, hPplus_prob, ?_⟩
      symm; refine csSup_le ⟨_, fun _ => 1, by
        rw [show (1 : ℝ) = ((1 : ℕ+).1 : ℝ) by simp [ch05_pnat_one_val]]
        exact const_upperVector T.toLossTable 1, rfl⟩ ?_
      rintro _ ⟨lplus, hlplus, rfl⟩
      obtain ⟨hl0, _, decplus, hdecplus⟩ := (upperVector_duality T.toLossTable 1 lplus).mp hlplus
      let μq : Fin 30 → Simplex T.A T.hA := fun q => decplus (fun _ => q) 0
      let Bad : Finset (Fin N.1) := Finset.univ.filter fun i =>
        ∃ q : Fin 30, 1 / (M : ℝ) < ∑ x : Fin 100, (μq q).probs (padLive N.1 N.2 x i)
      have hBad_card : (Bad.card : ℝ) ≤ 30 * (M : ℝ) := by
        have hsum_bad : (Bad.card : ℝ) * (1 / (M : ℝ)) ≤
            ∑ i : Fin N.1, ∑ q : Fin 30, ∑ x : Fin 100, (μq q).probs (padLive N.1 N.2 x i) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact le_trans (Finset.sum_le_sum fun i hi => by
            obtain ⟨q0, hq0⟩ := (Finset.mem_filter.mp hi).2
            exact le_trans hq0.le (Finset.single_le_sum (fun q _ => Finset.sum_nonneg
              fun x _ => (μq q).nonneg _) (Finset.mem_univ q0)))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (μq _).nonneg _)
        have hsum_le30 : (∑ i : Fin N.1, ∑ q : Fin 30, ∑ x : Fin 100,
            (μq q).probs (padLive N.1 N.2 x i)) ≤ 30 := by
          rw [Finset.sum_comm]; refine le_trans (Finset.sum_le_sum fun q _ => ?_) (by simp)
          rw [Finset.sum_comm, ← Fintype.sum_prod_type',
            ← Finset.sum_image (f := (μq q).probs) (fun _ _ _ _ h => padLive_inj N.2 h)]
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => (μq q).nonneg _) (le_of_eq (μq q).sum_one)
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < M)] at hsum_bad; linarith
      let projA : Fin table100.Q → Simplex table100.A table100.hA := fun q =>
        ⟨fun a => if a.1 = 0 then (μq ⟨q.1, q.2⟩).probs (padAux N.1 0) +
            ∑ u ∈ Finset.univ.filter (fun u : Fin T.X => u.1 < 100 * N.1), (μq ⟨q.1, q.2⟩).probs u
          else (μq ⟨q.1, q.2⟩).probs (padAux N.1 ⟨a.1, a.2⟩),
        fun a => by
          split_ifs <;> [exact add_nonneg ((μq ⟨q.1, q.2⟩).nonneg _)
            (Finset.sum_nonneg fun _ _ => (μq ⟨q.1, q.2⟩).nonneg _);
            exact (μq ⟨q.1, q.2⟩).nonneg _],
        by
          let mq := μq ⟨q.1, q.2⟩; rw [sum_t100_A]
          have haux_b := (sum_padAux_eq N.1 (fun u => mq.probs u)).symm
          rw [Fin.sum_univ_three] at haux_b
          have hsum_all := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun u : Fin T.X => u.1 < 100 * N.1) (fun u => mq.probs u)
          rw [mq.sum_one] at hsum_all
          have hp012 : (⟨0, by decide⟩ : Fin table100.A).1 = 0 ∧
              (⟨(⟨1, by decide⟩ : Fin table100.A).1, by omega⟩ : Fin 3) = 1 ∧
              (⟨(⟨2, by decide⟩ : Fin table100.A).1, by omega⟩ : Fin 3) = 2 := ⟨rfl, rfl, rfl⟩
          dsimp; rw [hp012.1, hp012.2.1, hp012.2.2]; simp only [Fin.isValue] at *; linarith⟩
      let lrho : Word table100.X (1 : ℕ+).1 → ℝ := fun w =>
        Finset.univ.sup' (fin_univ_nonempty table100.hQ) fun q : Fin table100.Q =>
          ∑ a : Fin table100.A, (projA q).probs a * (table100.c (w 0) q a : ℝ)
      have hlrho_uv : IsUpperVector table100 1 lrho :=
        (upperVector_duality table100 1 lrho).mpr ⟨fun w => Finset.le_sup'_of_le _
          (Finset.mem_univ 0) (Finset.sum_nonneg fun a _ => mul_nonneg ((projA 0).nonneg a)
            (Rat.cast_nonneg.mpr (table100.h_bounds _ _ _).1)),
          fun w => Finset.sup'_le (fin_univ_nonempty table100.hQ) _ fun q _ =>
            le_trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
              (Rat.cast_le.mpr (table100.h_bounds (w 0) q a).2) ((projA q).nonneg a))
              (by simp [(projA q).sum_one]),
          fun q _ => projA (q 0), fun w q => by
            rw [ch05_fin_sum_pnat_one]; exact Finset.le_sup' _ (Finset.mem_univ (q 0))⟩
      have hgood_lb : ∀ (i : Fin N.1), i ∉ Bad → ∀ (x : Fin 100),
          (L : ℝ) + ((H - L : ℚ) : ℝ) * lrho (fun _ => x) - (H : ℝ) / (M : ℝ) ≤
            lplus (fun _ => padLive N.1 N.2 x i) := fun i hi x => by
        obtain ⟨qMax, _, hqMax⟩ := Finset.exists_mem_eq_sup' (fin_univ_nonempty table100.hQ)
          fun q : Fin table100.Q => ∑ a : Fin table100.A, (projA q).probs a *
            (table100.c x q a : ℝ)
        let qMax30 : Fin 30 := ⟨qMax.1, qMax.2⟩
        have hq_le : ∑ u : Fin T.X, (μq qMax30).probs u *
            (T.c (padLive N.1 N.2 x i) qMax30 u : ℝ) ≤ lplus (fun _ => padLive N.1 N.2 x i) := by
          simpa [ch05_fin_sum_pnat_one] using
            hdecplus (fun _ => padLive N.1 N.2 x i) (fun _ => qMax30)
        have hi_mass : ∑ x' : Fin 100, (μq qMax30).probs (padLive N.1 N.2 x' i) ≤ 1 / (M : ℝ) := by
          by_contra hgt
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, qMax30, lt_of_not_ge hgt⟩)
        let c0 : ℝ := (L : ℝ) + ((H - L : ℚ) : ℝ) * (table100.c x qMax 0 : ℝ)
        have hc0_leH : c0 ≤ (H : ℝ) := by
          have hc := (table100.h_bounds x qMax 0).2
          dsimp [c0]; push_cast at hc ⊢; nlinarith [show (0 : ℝ) < (H - L : ℝ) by linarith]
        have hlive_sum : ∑ u ∈ Finset.univ.filter (fun u : Fin T.X => u.1 < 100 * N.1),
            (μq qMax30).probs u * c0 ≤
            (∑ u ∈ Finset.univ.filter (fun u : Fin T.X => u.1 < 100 * N.1),
              (μq qMax30).probs u * (T.c (padLive N.1 N.2 x i) qMax30 u : ℝ)) +
            (H : ℝ) / (M : ℝ) := by
          have hs := Finset.sum_le_sum fun u hu => show (μq qMax30).probs u * c0 ≤
              (μq qMax30).probs u * (T.c (padLive N.1 N.2 x i) qMax30 u : ℝ) +
                if u.1 % N.1 = i.1 then (μq qMax30).probs u * (H : ℝ) else 0 from by
            have hu_lt := (Finset.mem_filter.mp hu).2; have hp_nn := (μq qMax30).nonneg u
            by_cases hmod : u.1 % N.1 = i.1
            · simp only [hmod, ↓reduceIte]
              nlinarith [Rat.cast_nonneg.mpr (T.h_bounds (padLive N.1 N.2 x i) qMax30 u).1]
            · simp only [hmod, ↓reduceIte, add_zero]
              have hne : padLive N.1 N.2 x i ≠ u := fun h => hmod (by
                rw [← h]; dsimp [padLive]; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2])
              have hT_eq : (T.c (padLive N.1 N.2 x i) qMax30 u : ℝ) = (H : ℝ) := by
                dsimp [T, metricPaddingTable, metricPadCost, padLive]
                simp only [show x.1 * N.1 + i.1 < 100 * N.1 from by
                  have := x.2; have := i.2; nlinarith, hu_lt, ↓reduceDIte, hne, ↓reduceIte]
              rw [hT_eq]; exact mul_le_mul_of_nonneg_left hc0_leH hp_nn
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter_of_ne
            (p := fun u : Fin T.X => u.1 % N.1 = i.1) (fun _ _ hu hnz => hnz (by simp [hu])),
            Finset.sum_mul] at hs
          have hbij : ∑ u ∈ (Finset.univ.filter (fun u : Fin T.X => u.1 < 100 * N.1)).filter
              (fun u : Fin T.X => u.1 % N.1 = i.1), (μq qMax30).probs u =
              ∑ x' : Fin 100, (μq qMax30).probs (padLive N.1 N.2 x' i) :=
            Finset.sum_bij (fun u hu => ⟨u.1 / N.1, Nat.div_lt_of_lt_mul
                (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a b ha hb h => Fin.ext (by
                have := congrArg Fin.val h; dsimp at this
                rw [← Nat.div_add_mod a.1 N.1, ← Nat.div_add_mod b.1 N.1,
                  (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, this]))
              (fun x' _ => ⟨padLive N.1 N.2 x' i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp [padLive]; have := x'.2; have := i.2; nlinarith⟩, by
                dsimp [padLive]; simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.2]⟩,
                Fin.ext (by
                  dsimp [padLive]
                  rw [mul_comm x'.1 N.1, Nat.mul_add_div N.2, Nat.div_eq_of_lt i.2, add_zero])⟩)
              fun u hu => congrArg (μq qMax30).probs (Fin.ext (by
                dsimp [padLive]; rw [← (Finset.mem_filter.mp hu).2, Nat.mul_comm, Nat.div_add_mod]))
          have hH_mul : (∑ x' : Fin 100, (μq qMax30).probs (padLive N.1 N.2 x' i)) * (H : ℝ) ≤
              (H : ℝ) / (M : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right hi_mass (by positivity)) (by ring_nf; exact le_rfl)
          linarith [hs, hbij, hH_mul]
        have haux_eq : ∑ u ∈ Finset.univ.filter (fun u : Fin T.X => ¬ u.1 < 100 * N.1),
            (μq qMax30).probs u * (T.c (padLive N.1 N.2 x i) qMax30 u : ℝ) =
            ∑ a : Fin 3, (μq qMax30).probs (padAux N.1 a) *
              ((L : ℝ) + ((H - L : ℚ) : ℝ) * (table100.c x qMax a : ℝ)) := by
          rw [sum_padAux_eq N.1]; refine Finset.sum_congr rfl fun a _ => ?_
          congr 1; dsimp [T, metricPaddingTable, metricPadCost, padLive, padAux]
          have hlt1 : x.1 * N.1 + i.1 < 100 * N.1 := by have := x.2; have := i.2; nlinarith
          simp only [hlt1, show ¬ 100 * N.1 + a.1 < 100 * N.1 by omega, ↓reduceDIte]
          rw [show (⟨(x.1 * N.1 + i.1) / N.1, Nat.div_lt_of_lt_mul hlt1⟩ : Fin 100) = x from
            Fin.ext (by
              dsimp; rw [mul_comm x.1 N.1, Nat.mul_add_div N.2, Nat.div_eq_of_lt i.2, add_zero]),
            show (⟨100 * N.1 + a.1 - 100 * N.1, by omega⟩ : Fin 3) = a from Fin.ext (by simp)]
          push_cast; ring
        have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : Fin T.X => u.1 < 100 * N.1)
          (fun u => (μq qMax30).probs u * (T.c (padLive N.1 N.2 x i) qMax30 u : ℝ))
        have hproj_sum : (L : ℝ) + ((H - L : ℚ) : ℝ) *
            ∑ a : Fin table100.A, (projA qMax).probs a * (table100.c x qMax a : ℝ) =
            (∑ u ∈ Finset.univ.filter (fun u : Fin T.X => u.1 < 100 * N.1),
              (μq qMax30).probs u) * c0 +
            ∑ a : Fin 3, (μq qMax30).probs (padAux N.1 a) *
              ((L : ℝ) + ((H - L : ℚ) : ℝ) * (table100.c x qMax a : ℝ)) := by
          rw [sum_t100_A, Fin.sum_univ_three]; dsimp [projA]
          have hc : table100.c x qMax ⟨0, by decide⟩ = table100.c x qMax (0 : Fin 3) ∧
              table100.c x qMax ⟨1, by decide⟩ = table100.c x qMax (1 : Fin 3) ∧
              table100.c x qMax ⟨2, by decide⟩ = table100.c x qMax (2 : Fin 3) := ⟨rfl, rfl, rfl⟩
          have hp : (⟨0, by decide⟩ : Fin table100.A).1 = 0 ∧
              (⟨(⟨1, by decide⟩ : Fin table100.A).1, by omega⟩ : Fin 3) = 1 ∧
              (⟨(⟨2, by decide⟩ : Fin table100.A).1, by omega⟩ : Fin 3) = 2 := ⟨rfl, rfl, rfl⟩
          have hc0d : c0 = (L : ℝ) + ((H - L : ℚ) : ℝ) * (table100.c x qMax (0 : Fin 3) : ℝ) := rfl
          have h1 := (μq qMax30).sum_one
          have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun u : Fin T.X => u.1 < 100 * N.1) (fun u => (μq qMax30).probs u)
          have haux_b := (sum_padAux_eq N.1 (fun u => (μq qMax30).probs u)).symm
          rw [Fin.sum_univ_three] at haux_b
          have hS : (∑ u ∈ Finset.univ.filter (fun u : Fin T.X => u.1 < 100 * N.1),
              (μq qMax30).probs u) + ((μq qMax30).probs (padAux N.1 0) +
              (μq qMax30).probs (padAux N.1 1) + (μq qMax30).probs (padAux N.1 2)) = 1 := by
            simp only [Fin.isValue] at haux_b; linarith
          rw [hc.1, hc.2.1, hc.2.2, hp.1, hp.2.1, hp.2.2, hc0d]; simp only [Fin.isValue]
          rw [show (L : ℝ) = (L : ℝ) * 1 by ring, ← hS]; ring
        change _ ≤ lrho (fun _ => x) at hqMax; dsimp [lrho] at hqMax; rw [← hqMax]
        linarith [hq_le, htot, hlive_sum, haux_eq, hproj_sum]
      have hsum_split : ∑ w : Word T.X (1 : ℕ+).1, Pplus w * (2 : ℝ) ^ (-u1 * lplus w) =
          ∑ i : Fin N.1, ∑ x : Fin 100, (Popt (fun _ => x) / (N.1 : ℝ)) *
            (2 : ℝ) ^ (-u1 * lplus (fun _ => padLive N.1 N.2 x i)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Word T.X (1 : ℕ+).1 =>
          (w 0).1 < 100 * N.1),
          Finset.sum_eq_zero (fun w hw => by simp [Pplus, (Finset.mem_filter.mp hw).2]), add_zero]
        change (∑ w ∈ Finset.univ.filter (fun w : Word (100 * N.1 + 3) (1 : ℕ+).1 =>
          (w 0).1 < 100 * N.1), Pplus w * (2 : ℝ) ^ (-u1 * lplus w)) = _
        rw [sum_padLive_eq N.1 N.2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
        have hlt : (padLive N.1 N.2 x i).1 < 100 * N.1 := by
          dsimp [padLive]; have := x.2; have := i.2; nlinarith
        simp only [Pplus, hlt, ↓reduceDIte]
        rw [show (⟨(padLive N.1 N.2 x i).1 / N.1, Nat.div_lt_of_lt_mul hlt⟩ : Fin 100) = x from
          Fin.ext (by
            dsimp [padLive]
            rw [mul_comm x.1 N.1, Nat.mul_add_div N.2, Nat.div_eq_of_lt i.2, add_zero])]
      rw [hsum_split,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N.1 => i ∈ Bad)]
      have hbad_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N.1 => i ∈ Bad),
          ∑ x : Fin 100, (Popt (fun _ => x) / (N.1 : ℝ)) *
            (2 : ℝ) ^ (-u1 * lplus (fun _ => padLive N.1 N.2 x i)) ≤ 30 * (M : ℝ) / (N : ℝ) := by
        have hterm_i : ∀ i : Fin N.1, ∑ x : Fin 100, (Popt (fun _ => x) / (N.1 : ℝ)) *
            (2 : ℝ) ^ (-u1 * lplus (fun _ => padLive N.1 N.2 x i)) ≤ 1 / (N.1 : ℝ) := fun i =>
          le_trans (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu1_nn) (hl0 _)))
            (div_nonneg (hPopt.1 _) (by positivity)))
            (le_of_eq (by simp only [mul_one, ← umt2_sum_div, hPopt_sum]))
        refine le_trans (Finset.sum_le_sum fun i _ => hterm_i i) ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        simpa [Finset.filter_mem_eq_inter, Finset.univ_inter] using
          div_le_div_of_nonneg_right hBad_card (by positivity : (0 : ℝ) ≤ (N : ℝ))
      have hgood_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin N.1 => ¬ i ∈ Bad),
          ∑ x : Fin 100, (Popt (fun _ => x) / (N.1 : ℝ)) *
            (2 : ℝ) ^ (-u1 * lplus (fun _ => padLive N.1 N.2 x i)) ≤
          base_term * (2 : ℝ) ^ (gap / 3) := by
        have hP_lrho : ∑ x : Fin 100, Popt (fun _ => x) * (2 : ℝ) ^ (-s1 * lrho (fun _ => x)) ≤
            V_b table100 1 s1 :=
          le_trans (le_of_eq (Fintype.sum_equiv eW100 _
            (fun w => Popt w * (2 : ℝ) ^ (-s1 * lrho w)) (fun x => by congr 2)))
            (hPopt_sup _ hlrho_uv)
        have hterm_g : ∀ i ∈ Finset.univ.filter (fun i : Fin N.1 => ¬ i ∈ Bad),
            ∑ x : Fin 100, (Popt (fun _ => x) / (N.1 : ℝ)) *
              (2 : ℝ) ^ (-u1 * lplus (fun _ => padLive N.1 N.2 x i)) ≤
            (base_term * (2 : ℝ) ^ (gap / 3)) / (N.1 : ℝ) := fun i hi => by
          have hexp_le : ∀ x : Fin 100, (2 : ℝ) ^ (-u1 * lplus (fun _ => padLive N.1 N.2 x i)) ≤
              (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) *
                (2 : ℝ) ^ (-s1 * lrho (fun _ => x)) := fun x =>
            le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (mul_le_mul_of_nonpos_left (hgood_lb i (Finset.mem_filter.mp hi).2 x)
                (neg_nonpos.mpr hu1_nn)))
              (le_of_eq <| by
                rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [u1]; field [hHL_pos.ne'])
          have h1 : ∑ x : Fin 100, (Popt (fun _ => x) / (N.1 : ℝ)) *
                (2 : ℝ) ^ (-u1 * lplus (fun _ => padLive N.1 N.2 x i)) ≤
              (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) / (N.1 : ℝ) *
                ∑ x : Fin 100, Popt (fun _ => x) * (2 : ℝ) ^ (-s1 * lrho (fun _ => x)) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ => ?_
            have hx := mul_le_mul_of_nonneg_left (hexp_le x)
              (div_nonneg (hPopt.1 _) (by positivity))
            exact le_trans hx (le_of_eq (by ring))
          have hpos_m : 0 ≤ (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) / (N.1 : ℝ) := by
            positivity
          have h2 := mul_le_mul_of_nonneg_left hP_lrho hpos_m
          have h3 : (2 : ℝ) ^ (-u1 * (L : ℝ) + u1 * (H : ℝ) / (M : ℝ)) / (N.1 : ℝ) *
              V_b table100 1 s1 ≤ (base_term * (2 : ℝ) ^ (gap / 3)) / (N.1 : ℝ) := by
            rw [show base_term * (2 : ℝ) ^ (gap / 3) =
              (2 : ℝ) ^ (-u1 * (L : ℝ)) * (2 : ℝ) ^ (gap / 3) * V_b table100 1 s1 by
                dsimp [base_term]; ring, ← Real.rpow_add (by norm_num), mul_div_right_comm]
            gcongr; linarith
          exact le_trans (le_trans h1 h2) h3
        refine le_trans (Finset.sum_le_sum hterm_g) (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity) (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      linarith
    have hV1_lt : V_b T.toLossTable 1 u1 < base_term * (2 : ℝ) ^ (2 * gap / 3) := by
      have hpow_eq : (2 : ℝ) ^ (2 * gap / 3) = (2 : ℝ) ^ (gap / 3) * (2 : ℝ) ^ (gap / 3) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hge1 : 1 ≤ (2 : ℝ) ^ (gap / 3) := Real.one_le_rpow (by norm_num) (by positivity)
      have hgap_mul : base_term * ((2 : ℝ) ^ (gap / 3) - 1) ≤
          base_term * (2 : ℝ) ^ (gap / 3) * ((2 : ℝ) ^ (gap / 3) - 1) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hbase_pos.le hge1) h2gap_pos.le
      rw [hpow_eq] at *; linarith
    have hC1_gt : log2 (185 / 84) < C_b T.toLossTable 1 u1 - u1 * ((1 : ℕ+) : ℕ) * (D : ℝ) := by
      have hlog := div_lt_div_of_pos_right (Real.log_lt_log (V_b_pos T.toLossTable 1 hu1_nn) hV1_lt)
        log_two_pos
      change log2 (V_b T.toLossTable 1 u1) < log2 (base_term * (2 : ℝ) ^ (2 * gap / 3)) at hlog
      rw [log2_mul_add hbase_pos (by positivity), log2_two_rpow] at hlog
      dsimp [base_term] at hlog; rw [log2_mul_add (by positivity) hV1_pos, log2_two_rpow] at hlog
      have hC_lt : -log2 (V_b table100 1 s1) = C_b table100 1 s1 := rfl
      have hC_T : -log2 (V_b T.toLossTable 1 u1) = C_b T.toLossTable 1 u1 := rfl
      rw [hD_eq]; rw [ch05_pnat_one_coe, mul_one] at *
      have hs1_eq : ((H - L : ℚ) : ℝ) * u1 = s1 := by dsimp [u1]; field_simp [hHL_pos.ne']
      dsimp [gap] at hlog; linarith
    exact lt_of_lt_of_le hC1_gt (le_csSup (R_b_set_bddAbove T.toLossTable 1 hD0) ⟨u1, hu1_nn, rfl⟩)
  have hbT := operational_bridge_R_C_eq_R_L_eq_R_1 T.toLossTable D hD0 hD_le1
  linarith [hbT.1, hbT.2.1, hR2_le, hR2_lt, hR1_gt, R_J_le_R_b_div T.toLossTable 2 hD_pos]
def twoPtMetric (L : ℚ) (hL0 : 0 < L) (hL1 : L ≤ 1) : MetricLossTable where
  X := 2; Q := 1; A := 2; hX := by decide; hQ := by decide; hA := by decide
  c x _ a := if x = a then 0 else L
  h_bounds x _ a := by split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact ⟨hL0.le, hL1⟩]
  h_row_min x _ := ⟨x, by simp⟩; eq_dim := rfl; diag_zero x _ := by simp
  symm x y _ := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  tri x y z _ := by fin_cases x <;> fin_cases y <;> fin_cases z <;> simp <;> linarith

/-- Critical-scale `1/2` uniform absolute-error threshold (§21.3, unconditional on `S`):
1. `L(1 - max p) ≤ g(p) ≤ gHat(p) ≤ H(1 - max p)` on `InMetricClassLH L H`,
2. `a > L/H` on strict advantage (`R_J < R_C`) and `a = 0` on additivity (`R_J = R_C`),
3. Constant `1/2` achieves uniform error `≤ 1/2`, whereas for every interior `0 < D < 1` and
   `0 ≤ e < 1/2` there exist rational `0 < L < D < H ≤ 2*L` (`L/H > 2*e`) and both an additive
   metric (`a = 0`) and a separated metric (`a > L/H > 2*e`) — forcing any computable
   `e`-approximator of `a` to decide any family distinguishing additivity vs strict separation
   without `S`. -/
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
        ((L : ℝ) / (2 * (H : ℝ)) < y ↔ R_J T.toLossTable D hD0 < R_C T.toLossTable D hD0)) := by
  refine ⟨fun L H T hLH p hp => metric_g_bounds T hLH hp,
    fun L H T hLH D hD0 hDp hD1 => metric_sCrit_dichotomy T hLH hD0 hDp hD1,
    fun T D hD0 hDp hD1 => ?_, fun D hDp hD1 e he0 he1 => ?_,
    fun L H D hD0 hDp hD1 T hLH y e he0 he_lt happ => ?_⟩
  · have h01 := (sCrit_spec T hD0 hDp hD1).1; rw [abs_le]; constructor <;> linarith
  · obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (show (0 : ℝ) <
        min ((1 - (D : ℝ)) / 2) ((D : ℝ) * (1 - 2 * e) / 4) by
      have hDpR : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hDp
      have hD1R : (D : ℝ) < 1 := Rat.cast_lt.mpr hD1; exact lt_min (by linarith) (by nlinarith))
    let δ : ℚ := 1 / ((k0 + 1 : ℕ) : ℚ)
    have hδR : (δ : ℝ) < min ((1 - (D : ℝ)) / 2) ((D : ℝ) * (1 - 2 * e) / 4) := by
      dsimp [δ]; push_cast; simpa using hk0
    have hδ_lt1 : (δ : ℝ) < (1 - (D : ℝ)) / 2 := lt_of_lt_of_le hδR (min_le_left _ _)
    have hδ_lt2 : (δ : ℝ) < (D : ℝ) * (1 - 2 * e) / 4 := lt_of_lt_of_le hδR (min_le_right _ _)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let L : ℚ := D - δ / 3; let H : ℚ := D + 2 * δ / 3; have hL0 : 0 < L := by
      have hδD : δ < D := Rat.cast_lt.mp (by nlinarith [show (0 : ℝ) < 1 - 2 * e by linarith])
      dsimp [L]; linarith
    have hLD : L < D := by { dsimp [L]; linarith }; have hDH : D < H := by dsimp [H]; linarith
    have hLH : L < H := lt_trans hLD hDH; have hH2L : H ≤ 2 * L := by
      have h2 : δ ≤ 3 / 4 * D := Rat.cast_le.mp (by nlinarith); dsimp [L, H]; linarith
    have hH1 : H ≤ 1 := Rat.cast_le.mp (by dsimp [H]; push_cast; linarith)
    have hLH_gt : 2 * e < (L : ℝ) / (H : ℝ) := by
      rw [lt_div_iff₀ (Rat.cast_pos.mpr (lt_trans hL0 hLH))]
      dsimp [L, H]; push_cast; have : (0 : ℝ) < (D : ℝ) := Rat.cast_pos.mpr hDp; nlinarith
    have hD_eq : D = L + (H - L) * (1 / 3) := by { dsimp [L, H]; ring }; have hD0 : 0 ≤ D := hDp.le
    obtain ⟨N, T_sep, rfl, _⟩ := metricPadding_strict_gap hL0 hLH hH2L hH1
    have hT_sep_met := metricPadding_isTwoPrice L H N.1 N.2 hL0 hLH hH2L hH1
    have hT_sep_crit := (metric_sCrit_dichotomy T_sep hT_sep_met hD0 hDp hD1).1 (by rwa [← hD_eq])
    let T_add := twoPtMetric L hL0 (le_trans hLH.le hH1)
    have hT_add_met : InMetricClassLH L H T_add := by
      refine ⟨hL0, hLH, hH2L, fun x y q hne => Or.inl ?_⟩; dsimp [T_add, twoPtMetric]
      simp [show x ≠ ⟨y.1, Nat.lt_of_lt_of_eq y.2 T_add.eq_dim.symm⟩ from
        fun h => hne (congrArg Fin.val h)]
    have hT_add_crit : sCrit T_add.toLossTable D hD0 = 0 :=
      (metric_sCrit_dichotomy T_add hT_add_met hD0 hDp hD1).2
        (single_question_g_concave T_add.toLossTable rfl D hD0 hD1).2.symm
    exact ⟨L, H, hL0, hLD, hDH, hH2L, hH1, hLH_gt, T_add, T_sep, hT_add_met, hT_sep_met,
      hT_add_crit, by rwa [← hD_eq]⟩
  · have hdic := metric_sCrit_dichotomy T hLH hD0 hDp hD1
    have hRJ_le_RC : R_J T.toLossTable D hD0 ≤ R_C T.toLossTable D hD0 := by
      refine le_ciInf fun b => ?_
      have hK : K_J T.toLossTable b D hD0 ≤ K_C T.toLossTable b D hD0 :=
        Nat.find_le (hasJCoverSize_of_hasCCoverSize (K_C_spec T.toLossTable b D hD0).2)
      refine le_trans (ciInf_le ⟨0, fun b' => div_nonneg
        (log2_nonneg (by exact_mod_cast K_J_ge_one T.toLossTable b' D hD0))
        (Nat.cast_nonneg _)⟩ b) ?_
      exact div_le_div_of_nonneg_right (log2_le_log2
        (by exact_mod_cast K_J_ge_one T.toLossTable b D hD0) (by exact_mod_cast hK))
        (Nat.cast_nonneg _)
    rw [abs_le] at happ; constructor
    · intro hlt; by_contra hge
      have ha0 := hdic.2 (le_antisymm hRJ_le_RC (le_of_not_gt hge)); linarith [happ.2, he_lt]
    · intro hlt; linarith [hdic.1 hlt, happ.1, he_lt]
end MetricCriticalScale
end UMT2
