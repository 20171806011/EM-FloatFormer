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
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic.Field
/-!
# UMT-2 Chapter 5 (Part 1): Balanced Partition Coupling & Binary Lift Transfer
-/
@[expose] public section
namespace UMT2
open scoped BigOperators
lemma umt2_sum_div {ι K : Type*} [Field K] (s : Finset ι) (f : ι → K) (a : K) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]
lemma ch05_pnat_one_val : ((1 : ℕ+).1) = 1 := rfl
lemma ch05_pnat_two_val : ((2 : ℕ+).1) = 2 := rfl
lemma ch05_pnat_one_coe : (((1 : ℕ+) : ℕ) : ℝ) = 1 := by
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl, Nat.cast_one]
lemma ch05_pnat_two_coe : (((2 : ℕ+) : ℕ) : ℝ) = 2 := by
  rw [show ((2 : ℕ+) : ℕ) = 2 from rfl, Nat.cast_two]
lemma sum_fin_eq_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ a : Fin n, f a) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl
lemma sum_fin_eq_three {n : ℕ} (hn : n = 3) (f : Fin n → ℝ) :
    (∑ a : Fin n, f a) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_three]; rfl
lemma sum_fin3_arc_third (v : ℤ) (hv : v = 0 ∨ v = 1 ∨ v = -1) :
    ((1 / 3 : ℝ) * ((if ((0 : ℤ) - v) % 3 = 0 then (1 : ℚ) else 0) : ℝ)) +
    ((1 / 3 : ℝ) * ((if ((1 : ℤ) - v) % 3 = 0 then (1 : ℚ) else 0) : ℝ)) +
    ((1 / 3 : ℝ) * ((if ((2 : ℤ) - v) % 3 = 0 then (1 : ℚ) else 0) : ℝ)) = 1 / 3 := by
  rcases hv with rfl | rfl | rfl <;> norm_num
lemma ch05_fin_sum_pnat_one (f : Fin (1 : ℕ+).1 → ℝ) :
    (∑ i : Fin (1 : ℕ+).1, f i) = f 0 := by erw [Fin.sum_univ_one]
lemma ch05_fin_sum_pnat_two (f : Fin (2 : ℕ+).1 → ℝ) :
    (∑ i : Fin (2 : ℕ+).1, f i) = f 0 + f 1 := by erw [Fin.sum_univ_two]
lemma ch05_fin_sum_univ_six (f : Fin 6 → ℝ) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_five]; dsimp; ring
lemma word_pnat1_eq0 {X : ℕ} (w : Word X (1 : ℕ+).1) (t : Fin (1 : ℕ+).1) :
    w t = w 0 := by
  have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp (show t.1 < 1 from t.2)); rw [ht]
/-! ## Section 1: Sharp Balanced Size Test `(19.2a)` & Bipartite Coupling `(19.1)-(19.2)` -/
def word1Equiv (X : ℕ) : Word X 1 ≃ Fin X :=
  ⟨fun w => w 0, fun x _ => x, fun w => funext fun i => by rw [Fin.eq_zero i], fun _ => rfl⟩
def word2Equiv (X : ℕ) : Word X 2 ≃ Fin X × Fin X :=
  ⟨fun w => (w 0, w 1), fun p i => if i.1 = 0 then p.1 else p.2,
    fun w => funext fun i => by fin_cases i <;> rfl, fun _ => by ext <;> rfl⟩
lemma sum_marginal_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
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
theorem sharp_balanced_size_test_core (K L S : ℕ) (hK : 0 < K) (hL : 0 < L) (hS : 0 < S) :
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
theorem bipartite_hall_coupling_core {α β : Type*} [Fintype α] [Fintype β]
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
            rw [Finset.sum_add_distrib, ← umt2_sum_div]
            congr 2; exact (Finset.sum_mul _ _ _).symm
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
    have htest :=
      ((sharp_balanced_size_test_core K L S hK hL hS).2.mp hcrit) C.card hC_le p hp C rfl
    linarith
  obtain ⟨W, hW_nn, hW_row, hW_col, hW_miss⟩ :=
    bipartite_hall_coupling_core E p qUnif hp hq ε (fun C => by convert hhall C)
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
lemma binaryLiftTable_X (T : LossTable) (S : ℕ) :
    (binaryLiftTable T S).X = T.X * (commonDenom T * 2 ^ S) := rfl
lemma binaryLiftTable_Q (T : LossTable) (S : ℕ) :
    (binaryLiftTable T S).Q = T.Q * Fintype.card (BalMap (commonDenom T) (2 ^ S)) := rfl
lemma binaryLiftTable_A (T : LossTable) (S : ℕ) :
    (binaryLiftTable T S).A = T.A * commonDenom T := rfl
lemma binaryLiftTable_c_apply (T : LossTable) (S : ℕ)
    (x' : Fin (binaryLiftTable T S).X) (q' : Fin (binaryLiftTable T S).Q)
    (a' : Fin (binaryLiftTable T S).A) :
    (binaryLiftTable T S).c x' q' a' =
      let K := commonDenom T
      let L := 2 ^ S
      let N := K * L
      let xu := (finProdEquiv T.X N).symm (Fin.cast (binaryLiftTable_X T S) x')
      let qf := (finProdEquiv T.Q (Fintype.card (BalMap K L))).symm
        (Fin.cast (binaryLiftTable_Q T S) q')
      let az := (finProdEquiv T.A K).symm (Fin.cast (binaryLiftTable_A T S) a')
      let f := (Fintype.equivFin (BalMap K L)).symm qf.2
      if ((f.1 xu.2).1 + az.2.1) % K < lossNum T xu.1 qf.1 az.1 then 1 else 0 := by
  unfold binaryLiftTable; rfl
private def blX (T : LossTable) (S : ℕ) :
    Fin T.X × Fin (commonDenom T * 2 ^ S) ≃ Fin (binaryLiftTable T S).X :=
  finProdEquiv T.X (commonDenom T * 2 ^ S)
private lemma blX_cast (T : LossTable) (S : ℕ)
    (p : Fin T.X × Fin (commonDenom T * 2 ^ S)) :
    Fin.cast (binaryLiftTable_X T S) (blX T S p) =
      finProdEquiv T.X (commonDenom T * 2 ^ S) p := rfl
private noncomputable def blQ (T : LossTable) (S : ℕ) :
    Fin T.Q × Fin (Fintype.card (BalMap (commonDenom T) (2 ^ S))) ≃ Fin (binaryLiftTable T S).Q :=
  finProdEquiv T.Q (Fintype.card (BalMap (commonDenom T) (2 ^ S)))
private lemma blQ_cast (T : LossTable) (S : ℕ)
    (p : Fin T.Q × Fin (Fintype.card (BalMap (commonDenom T) (2 ^ S)))) :
    Fin.cast (binaryLiftTable_Q T S) (blQ T S p) =
      finProdEquiv T.Q (Fintype.card (BalMap (commonDenom T) (2 ^ S))) p := rfl
private def blA (T : LossTable) (S : ℕ) :
    Fin T.A × Fin (commonDenom T) ≃ Fin (binaryLiftTable T S).A :=
  finProdEquiv T.A (commonDenom T)
private lemma blA_cast (T : LossTable) (S : ℕ) (p : Fin T.A × Fin (commonDenom T)) :
    Fin.cast (binaryLiftTable_A T S) (blA T S p) =
      finProdEquiv T.A (commonDenom T) p := rfl
lemma binaryLiftTable_is_binary (T : LossTable) (S : ℕ) :
    ∀ x q a, (binaryLiftTable T S).c x q a = 0 ∨ (binaryLiftTable T S).c x q a = 1 := by
  intro x q a; rw [binaryLiftTable_c_apply]; dsimp only
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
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
    · rintro ⟨r, hr, rfl⟩
      have h := Fin.ext_iff.mp (e.apply_symm_apply r)
      dsimp [e, shift] at h; rwa [h]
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
              have hxu : (finProdEquiv T.X (K * 2 ^ S)).symm
                  (Fin.cast (binaryLiftTable_X T S) (blX T S (x, u))) = (x, u) := by
                rw [blX_cast]; exact (finProdEquiv T.X (K * 2 ^ S)).symm_apply_apply (x, u)
              have hq_eq : (finProdEquiv T.Q (Fintype.card (BalMap K (2 ^ S)))).symm
                  (Fin.cast (binaryLiftTable_Q T S) q') = qf := rfl
              have haz : (finProdEquiv T.A K).symm
                  (Fin.cast (binaryLiftTable_A T S) (blA T S (a0, z))) = (a0, z) := by
                rw [blA_cast]; exact (finProdEquiv T.A K).symm_apply_apply (a0, z)
              have hf_eq : (Fintype.equivFin (BalMap K (2 ^ S))).symm qf.2 = f := rfl
              rw [binaryLiftTable_c_apply]; dsimp only
              rw [hxu, hq_eq, haz, hf_eq]; dsimp only
              split_ifs <;> norm_num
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
    (sharp_balanced_size_test_core K L S hK hL hS).1 le_rfl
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
        have hμ_val : μ_f (wordEquiv (x, u)) =
            (ν x * ∑ j : Fin b.1 → Fin K, Qx x u (splitFJ.symm (f, j))) / Uf := by
          dsimp only [μ_f]; rw [wordEquiv.symm_apply_apply]
        have hcomb_eq : wordEquiv (x, u) = combine x u := rfl
        rw [hμ_val, hcomb_eq, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]; congr 1
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [hexp_eq]; let c_res : Fin T.X → Fin K → ℝ := fun x0 r0 =>
        if (r0.1 + az.2.1) % K < lossNum T x0 (q_opt i) az.1 then 1 else 0
      have hc_diff : ∀ (x : Word T.X b.1) (u : Word N b.1) (j : Fin b.1 → Fin K),
          c_res (x i) (j i) - (if (f i).1 (u i) = j i then 0 else 1) ≤
            ((binaryLiftTable T S).c (combine x u i) q_i a' : ℝ) := by
        intro x u j; have hc_val : ((binaryLiftTable T S).c (combine x u i) q_i a' : ℝ) =
            c_res (x i) ((f i).1 (u i)) := by
          have hx_cast : Fin.cast (binaryLiftTable_X T S) (combine x u i) =
              finProdEquiv T.X (commonDenom T * 2 ^ S) (x i, u i) := rfl
          have hx_eq : (finProdEquiv T.X (commonDenom T * 2 ^ S)).symm
              (Fin.cast (binaryLiftTable_X T S) (combine x u i)) = (x i, u i) := by
            rw [hx_cast]; exact (finProdEquiv T.X _).symm_apply_apply (x i, u i)
          have hq_cast : Fin.cast (binaryLiftTable_Q T S) q_i =
              finProdEquiv T.Q (Fintype.card (BalMap (commonDenom T) (2 ^ S)))
                (q_opt i, eBal (f i)) := rfl
          have hq_eq : (finProdEquiv T.Q (Fintype.card (BalMap (commonDenom T) (2 ^ S)))).symm
              (Fin.cast (binaryLiftTable_Q T S) q_i) = (q_opt i, eBal (f i)) := by
            rw [hq_cast]; exact (finProdEquiv T.Q
              (Fintype.card (BalMap (commonDenom T) (2 ^ S)))).symm_apply_apply _
          have ha_eq : (finProdEquiv T.A (commonDenom T)).symm
              (Fin.cast (binaryLiftTable_A T S) a') = az := rfl
          rw [binaryLiftTable_c_apply]; dsimp only
          rw [hx_eq, hq_eq, ha_eq]; dsimp only
          have hf_eq : (Fintype.equivFin (BalMap K (2 ^ S))).symm (eBal (f i)) = f i :=
            eBal.symm_apply_apply (f i)
          rw [hf_eq]; dsimp only [c_res]; split_ifs <;> norm_num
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
        rw [← mul_sub]; have hinner_diff :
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
                  have hb : 1 ≤ b.1 := b.2; have hm : m.1 < b.1 - 1 := m.2
                  have hi : i.1 < b.1 := i.2; split_ifs <;> omega⟩),
                invFun := fun p t => if ht : t = i then p.1 else
                  p.2 ⟨if t.1 < i.1 then t.1 else t.1 - 1, by
                    have hne : t.1 ≠ i.1 := fun h => ht (Fin.ext h)
                    have ht_lt : t.1 < b.1 := t.2; have hi_lt : i.1 < b.1 := i.2
                    split_ifs <;> omega⟩
                left_inv := fun j => by
                  ext t; by_cases ht : t = i
                  · subst ht; simp
                  · simp only [ht, ↓reduceDIte]
                    have hne : t.1 ≠ i.1 := fun h => ht (Fin.ext h)
                    have ht_lt : t.1 < b.1 := t.2; have hi_lt : i.1 < b.1 := i.2
                    by_cases hlt : t.1 < i.1
                    · simp [hlt]
                    · have hlt2 : ¬ (t.1 - 1 < i.1) := by omega
                      have h1 : 1 ≤ t.1 := by omega
                      simp [hlt, hlt2, Nat.sub_add_cancel h1]
                right_inv := fun p => by
                  ext
                  · simp
                  · simp only [Fin.ext_iff]; rename_i m
                    have hi_lt : i.1 < b.1 := i.2; have hm_lt : m.1 < b.1 - 1 := m.2
                    by_cases hm : m.1 < i.1
                    · split_ifs with h_eq
                      · exfalso; have hv := Fin.ext_iff.mp h_eq
                        simp only [hm, ↓reduceIte] at hv; omega
                      · simp only [hm, ↓reduceIte]; rfl
                    · split_ifs with h_eq
                      · exfalso; have hv := Fin.ext_iff.mp h_eq
                        simp only [hm, ↓reduceIte] at hv; omega
                      · have hlt2 : ¬ m.1 + 1 < i.1 := by omega
                        simp only [hm, ↓reduceIte, hlt2]
                        exact Nat.add_sub_cancel m.1 1 }
            trans ∑ p : Fin K × (Fin (b.1 - 1) → Fin K), c_res (x i) p.1
            · exact Fintype.sum_equiv eJ (fun j => c_res (x i) (j i))
                (fun p => c_res (x i) p.1) (fun _ => rfl)
            trans ∑ r : Fin K, ∑ _jt : Fin (b.1 - 1) → Fin K, c_res (x i) r
            · exact Fintype.sum_prod_type _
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
            rw [hb', Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ', mul_assoc,
              one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hKR.ne'), mul_one]
          have hnum_eq : ((Uf * Uk) * ((K : ℝ) ^ (b.1 - 1) *
              (lossNum T (x i) (q_opt i) az.1 : ℝ))) / Uf =
              (lossNum T (x i) (q_opt i) az.1 : ℝ) / (K : ℝ) := by
            calc _ = Uk * (K : ℝ) ^ (b.1 - 1) * (lossNum T (x i) (q_opt i) az.1 : ℝ) := by
                  field_simp [hUf_pos.ne']
              _ = _ := by rw [hUk_cancel]; ring
          rw [hnum_eq]; dsimp only [K]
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
      have hμ_val : μ_f (wordEquiv (x, u)) =
          (ν x * ∑ j : Fin b.1 → Fin K, Qx x u (splitFJ.symm (f, j))) / Uf := by
        dsimp only [μ_f]; rw [wordEquiv.symm_apply_apply]
      have hcomb_eq : wordEquiv (x, u) = combine x u := rfl
      rw [hμ_val, hcomb_eq, div_mul_eq_mul_div, Finset.mul_sum, Finset.sum_mul]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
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
      rw [← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Fintype.sum_equiv splitFJ.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => rfl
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
    rw [div_eq_mul_inv, mul_comm s⁻¹ _]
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
theorem binaryLift_V_b_eq_on_interval_core (T : LossTable) (S : ℕ) (hS : 0 < S)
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
lemma R_b_obj_bddAbove (T : LossTable) (b : ℕ+) {D : ℚ} (hD0 : 0 ≤ D) :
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
theorem binary_lift_pullback_moment_ineq_core (T : LossTable) (S : ℕ) (d0 : ℚ)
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
    fun b s hs0 hsS => binaryLift_V_b_eq_on_interval_core T S hS b hs0 hsS, ?_⟩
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
      intro s hs0 hsS; unfold C_b; rw [binaryLift_V_b_eq_on_interval_core T S hS b hs0 hsS]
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
end UMT2
