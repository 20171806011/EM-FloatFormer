/-
Copyright (c) 2026 UMT-2 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-2 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# UMT-2 Shared Mathematical Core (`UMT2/Basic.lean`)

Foundational types, domain guards, information-theoretic quantities, operational rate
definitions (`J`, `C`, `L`), exponential game values (`V_b`, `C_b`, `R_b`), metric
predicates, finite permutation tests, concrete computability model anchored to
Mathlib's `Nat.Partrec.Code` / `ComputablePred.halting_problem`, Gödel encodings via
`Nat.pair`, arithmetical hierarchy classes (`Sigma01`..`Sigma03`), and the explicit
uniform-gap promise structure `BCVIIPromise`.
-/

@[expose] public section

namespace UMT2

open scoped BigOperators

/-! ## Section 1: Finite Helpers & Loss Table Normalization -/

section LossTables

lemma fin_univ_nonempty {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Raw finite loss table with nonnegative rational losses. -/
structure RawLossTable where
  X : ℕ
  Q : ℕ
  A : ℕ
  hX : 0 < X
  hQ : 0 < Q
  hA : 0 < A
  c : Fin X → Fin Q → Fin A → ℚ
  h_nonneg : ∀ x q a, 0 ≤ c x q a

/-- Normalized finite loss table with entries in `[0, 1]` and a zero-loss action per `(x, q)`. -/
structure LossTable where
  X : ℕ
  Q : ℕ
  A : ℕ
  hX : 0 < X
  hQ : 0 < Q
  hA : 0 < A
  c : Fin X → Fin Q → Fin A → ℚ
  h_bounds : ∀ x q a, 0 ≤ c x q a ∧ c x q a ≤ 1
  h_row_min : ∀ x q, ∃ a, c x q a = 0

/-- Minimum loss in row `(x, q)` of a `RawLossTable`. -/
def rowMin (T : RawLossTable) (x : Fin T.X) (q : Fin T.Q) : ℚ :=
  Finset.univ.inf' (fin_univ_nonempty T.hA) (fun a => T.c x q a)

lemma rowMin_le (T : RawLossTable) (x : Fin T.X) (q : Fin T.Q) (a : Fin T.A) :
    rowMin T x q ≤ T.c x q a :=
  Finset.inf'_le (fun a' => T.c x q a') (Finset.mem_univ a)

lemma exists_action_eq_rowMin (T : RawLossTable) (x : Fin T.X) (q : Fin T.Q) :
    ∃ a : Fin T.A, T.c x q a = rowMin T x q := by
  obtain ⟨a, _, ha⟩ :=
    Finset.exists_mem_eq_inf' (fin_univ_nonempty T.hA) (fun a' => T.c x q a')
  exact ⟨a, ha.symm⟩

/-- Row-minimum normalization of a `RawLossTable` scaled by `M ≥ max_excess`. -/
def rowNormalize (T : RawLossTable) (M : ℚ) (hM_pos : 0 < M)
    (hM_bound : ∀ x q a, T.c x q a - rowMin T x q ≤ M) : LossTable where
  X := T.X
  Q := T.Q
  A := T.A
  hX := T.hX
  hQ := T.hQ
  hA := T.hA
  c := fun x q a => (T.c x q a - rowMin T x q) / M
  h_bounds := by
    intro x q a
    refine ⟨?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr (rowMin_le T x q a)) hM_pos.le
    · rw [div_le_iff₀ hM_pos, one_mul]
      exact hM_bound x q a
  h_row_min := by
    intro x q
    obtain ⟨a, ha⟩ := exists_action_eq_rowMin T x q
    exact ⟨a, by rw [ha, sub_self, zero_div]⟩

/-- Row-min normalization yields valid `[0, 1]` bounds and a zero entry in every `(x, q)` row. -/
theorem rowNormalize_bounds_and_zero (T : RawLossTable) (M : ℚ) (hM_pos : 0 < M)
    (hM_bound : ∀ x q a, T.c x q a - rowMin T x q ≤ M) :
    let T' := rowNormalize T M hM_pos hM_bound
    (∀ x q a, 0 ≤ T'.c x q a ∧ T'.c x q a ≤ 1) ∧
      (∀ x q, ∃ a, T'.c x q a = 0) :=
  ⟨(rowNormalize T M hM_pos hM_bound).h_bounds,
    (rowNormalize T M hM_pos hM_bound).h_row_min⟩

end LossTables

/-! ## Section 2: Probability Simplex, Bayes Risks, and Information Measures -/

section ProbabilityAndEntropy

/-- Predicate asserting `p` is a finite probability distribution on `α`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1

/-- Bundled finite probability simplex element on `Fin n`. -/
structure Simplex (n : ℕ) (hn : 0 < n) where
  probs : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ probs i
  sum_one : ∑ i : Fin n, probs i = 1

lemma isProbDist_of_simplex {n : ℕ} {hn : 0 < n} (s : Simplex n hn) : IsProbDist s.probs :=
  ⟨s.nonneg, s.sum_one⟩

/-- Deterministic (Dirac) simplex element concentrated at `i₀`. -/
noncomputable def diracSimplex {n : ℕ} (hn : 0 < n) (i₀ : Fin n) : Simplex n hn where
  probs := fun i => if i = i₀ then 1 else 0
  nonneg := fun i => by by_cases h : i = i₀ <;> simp [h]
  sum_one := by simp

lemma isProbDist_dirac {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) :
    IsProbDist (fun x : α => if x = x₀ then (1 : ℝ) else 0) :=
  ⟨fun x => by by_cases h : x = x₀ <;> simp [h], by simp⟩

lemma isProbDist_le_one {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) (x : α) :
    p x ≤ 1 := by
  have h1 : p x ≤ ∑ y : α, p y := Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
  linarith [hp.2]

/-- Question-specific Bayes risk `h_q(T, p, q)`. -/
noncomputable def h_q (T : LossTable) (p : Fin T.X → ℝ) (q : Fin T.Q) : ℝ :=
  Finset.univ.inf' (fin_univ_nonempty T.hA)
    (fun a : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q a : ℝ))

/-- Worst-case one-letter Bayes risk `g(T, p)`. -/
noncomputable def g (T : LossTable) (p : Fin T.X → ℝ) : ℝ :=
  Finset.univ.sup' (fin_univ_nonempty T.hQ) (fun q : Fin T.Q => h_q T p q)

lemma h_q_nonneg (T : LossTable) {p : Fin T.X → ℝ} (hp : ∀ x, 0 ≤ p x) (q : Fin T.Q) :
    0 ≤ h_q T p q := by
  refine Finset.le_inf' (fin_univ_nonempty T.hA) _ (fun a _ => ?_)
  refine Finset.sum_nonneg (fun x _ => mul_nonneg (hp x) ?_)
  exact Rat.cast_nonneg.mpr (T.h_bounds x q a).1

lemma h_q_le_one (T : LossTable) {p : Fin T.X → ℝ} (hp : IsProbDist p) (q : Fin T.Q) :
    h_q T p q ≤ 1 := by
  let a0 : Fin T.A := ⟨0, T.hA⟩
  have hle : h_q T p q ≤ ∑ x : Fin T.X, p x * (T.c x q a0 : ℝ) :=
    Finset.inf'_le (fun a : Fin T.A => ∑ x : Fin T.X, p x * (T.c x q a : ℝ)) (Finset.mem_univ a0)
  have hsum : ∑ x : Fin T.X, p x * (T.c x q a0 : ℝ) ≤ 1 := by
    calc
      ∑ x : Fin T.X, p x * (T.c x q a0 : ℝ)
          ≤ ∑ x : Fin T.X, p x * (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
              (by exact_mod_cast (T.h_bounds x q a0).2) (hp.1 x))
      _ = ∑ x : Fin T.X, p x := by simp
      _ = 1 := hp.2
  exact le_trans hle hsum

lemma g_nonneg (T : LossTable) {p : Fin T.X → ℝ} (hp : ∀ x, 0 ≤ p x) : 0 ≤ g T p := by
  let q0 : Fin T.Q := ⟨0, T.hQ⟩
  have h0 : 0 ≤ h_q T p q0 := h_q_nonneg T hp q0
  have hle : h_q T p q0 ≤ g T p :=
    Finset.le_sup' (fun q : Fin T.Q => h_q T p q) (Finset.mem_univ q0)
  exact le_trans h0 hle

lemma g_le_one (T : LossTable) {p : Fin T.X → ℝ} (hp : IsProbDist p) : g T p ≤ 1 := by
  refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => h_q_le_one T hp q)

/-- Valid finite convex mixture splitting `p = ∑ i, lam i * ps i`. -/
def IsConcaveSplit {n : ℕ} (T : LossTable) (p : Fin T.X → ℝ) (lam : Fin n → ℝ)
    (ps : Fin n → Fin T.X → ℝ) : Prop :=
  0 < n ∧ IsProbDist lam ∧ (∀ i, IsProbDist (ps i)) ∧
    ∀ x, ∑ i : Fin n, lam i * ps i x = p x

/-- Concave envelope `gHat(T, p)` over Carathéodory-bounded splits (`n ≤ |X| + 1`). -/
noncomputable def gHat (T : LossTable) (p : Fin T.X → ℝ) : ℝ :=
  sSup
    { v : ℝ |
      ∃ (n : ℕ) (_ : 0 < n) (_ : n ≤ T.X + 1)
        (lam : Fin n → ℝ) (ps : Fin n → Fin T.X → ℝ),
        IsConcaveSplit T p lam ps ∧ v = ∑ i : Fin n, lam i * g T (ps i) }

lemma gHat_set_nonempty (T : LossTable) {p : Fin T.X → ℝ} (hp : IsProbDist p) :
    { v : ℝ |
      ∃ (n : ℕ) (_ : 0 < n) (_ : n ≤ T.X + 1)
        (lam : Fin n → ℝ) (ps : Fin n → Fin T.X → ℝ),
        IsConcaveSplit T p lam ps ∧ v = ∑ i : Fin n, lam i * g T (ps i) }.Nonempty := by
  refine ⟨g T p, 1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _),
    fun _ => 1, fun _ => p, ⟨Nat.one_pos, ?_, fun _ => hp, ?_⟩, ?_⟩
  · exact ⟨fun _ => zero_le_one, by simp⟩
  · intro x
    simp
  · simp

lemma gHat_set_bddAbove (T : LossTable) (p : Fin T.X → ℝ) :
    BddAbove
      { v : ℝ |
        ∃ (n : ℕ) (_ : 0 < n) (_ : n ≤ T.X + 1)
          (lam : Fin n → ℝ) (ps : Fin n → Fin T.X → ℝ),
          IsConcaveSplit T p lam ps ∧ v = ∑ i : Fin n, lam i * g T (ps i) } := by
  refine ⟨1, ?_⟩
  rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, _⟩, rfl⟩
  calc
    ∑ i : Fin n, lam i * g T (ps i)
        ≤ ∑ i : Fin n, lam i * 1 :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (g_le_one T (hps i)) (hlam.1 i))
    _ = ∑ i : Fin n, lam i := by simp
    _ = 1 := hlam.2

/-- Concave envelope upper bounds `g`: `g T p ≤ gHat T p`. -/
theorem g_le_gHat (T : LossTable) {p : Fin T.X → ℝ} (hp : IsProbDist p) : g T p ≤ gHat T p := by
  refine le_csSup (gHat_set_bddAbove T p) ?_
  refine ⟨1, Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _),
    fun _ => 1, fun _ => p,
    ⟨Nat.one_pos, ⟨fun _ => zero_le_one, by simp⟩, fun _ => hp, ?_⟩, ?_⟩
  · intro x
    simp
  · simp

/-- `gHat T p ≤ 1` for every probability distribution `p`. -/
theorem gHat_le_one (T : LossTable) {p : Fin T.X → ℝ} (hp : IsProbDist p) : gHat T p ≤ 1 := by
  refine csSup_le (gHat_set_nonempty T hp) ?_
  rintro v ⟨n, _, _, lam, ps, ⟨_, hlam, hps, _⟩, rfl⟩
  calc
    ∑ i : Fin n, lam i * g T (ps i)
        ≤ ∑ i : Fin n, lam i * 1 :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left (g_le_one T (hps i)) (hlam.1 i))
    _ = 1 := by simpa using hlam.2

lemma gHat_nonneg (T : LossTable) {p : Fin T.X → ℝ} (hp : IsProbDist p) : 0 ≤ gHat T p :=
  le_trans (g_nonneg T hp.1) (g_le_gHat T hp)

/-- Base-2 logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num : (1 : ℝ) < 2)

@[simp]
lemma log2_one : log2 1 = 0 := by
  simp [log2]

@[simp]
lemma log2_two : log2 2 = 1 := by
  unfold log2
  exact div_self log_two_pos.ne'

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

lemma log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x :=
  div_nonneg (Real.log_nonneg hx) log_two_pos.le

lemma log2_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : log2 x ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx0 hx1) log_two_pos.le

/-- Shannon entropy (in bits) of a finite probability distribution. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x : α, if p x = 0 then 0 else p x * log2 (p x)

/-- Binary entropy function `h₂(δ)`. -/
noncomputable def binEntropy (δ : ℝ) : ℝ :=
  shannonEntropy (fun b : Bool => if b then δ else 1 - δ)

/-- Kullback–Leibler divergence `D(p ‖ q)` in bits. -/
noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, if p x = 0 then 0 else p x * log2 (p x / q x)

/-- Gibbs' inequality: KL divergence is nonnegative under absolute continuity. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hac : ∀ x, p x ≠ 0 → 0 < q x) :
    0 ≤ klDiv p q := by
  have hpoint : ∀ x : α, p x - q x ≤ (if p x = 0 then 0 else p x * Real.log (p x / q x)) := by
    intro x
    by_cases hpx : p x = 0
    · simp only [hpx, ↓reduceIte, zero_sub]
      exact neg_nonpos.mpr (hq.1 x)
    · simp only [hpx, ↓reduceIte]
      have hqx_pos : 0 < q x := hac x hpx
      have hratio_nn : 0 ≤ p x / q x := div_nonneg (hp.1 x) hqx_pos.le
      have hineq : p x / q x - 1 ≤ (p x / q x) * Real.log (p x / q x) :=
        Real.self_sub_one_le_mul_log hratio_nn
      have hmul := mul_le_mul_of_nonneg_right hineq hqx_pos.le
      have hleft : (p x / q x - 1) * q x = p x - q x := by
        field_simp [hqx_pos.ne']
      have hright : (p x / q x) * Real.log (p x / q x) * q x = p x * Real.log (p x / q x) := by
        field_simp [hqx_pos.ne']
      linarith
  have hsum_nat : 0 ≤ ∑ x : α, (if p x = 0 then 0 else p x * Real.log (p x / q x)) := by
    have h0 : ∑ x : α, (p x - q x) = 0 := by
      rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpoint x)
    linarith
  have hkl_eq : klDiv p q =
      (∑ x : α, (if p x = 0 then 0 else p x * Real.log (p x / q x))) / Real.log 2 := by
    unfold klDiv log2
    have hterm : ∀ x : α,
        (if p x = 0 then 0 else p x * (Real.log (p x / q x) / Real.log 2)) =
          (if p x = 0 then 0 else p x * Real.log (p x / q x)) * (Real.log 2)⁻¹ := by
      intro x
      by_cases hpx : p x = 0
      · simp [hpx]
      · simp only [hpx, ↓reduceIte, div_eq_mul_inv, mul_assoc]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_mul, ← div_eq_mul_inv]
  rw [hkl_eq]
  exact div_nonneg hsum_nat log_two_pos.le

lemma shannonEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos (fun x _ => ?_)
  by_cases hpx : p x = 0
  · simp [hpx]
  · simp only [hpx, ↓reduceIte]
    exact mul_nonpos_of_nonneg_of_nonpos (hp.1 x) (log2_nonpos (hp.1 x) (isProbDist_le_one hp x))

lemma shannonEntropy_le_log2_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hp : IsProbDist p) :
    shannonEntropy p ≤ log2 (Fintype.card α : ℝ) := by
  let N : ℝ := Fintype.card α
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let u : α → ℝ := fun _ => 1 / N
  have hu : IsProbDist u := by
    refine ⟨fun _ => div_nonneg zero_le_one hN_pos.le, ?_⟩
    change ∑ _x : α, (1 / N) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hN_pos.ne']
  have hkl : 0 ≤ klDiv p u := klDiv_nonneg hp hu (fun _ _ => div_pos zero_lt_one hN_pos)
  have hdecomp : klDiv p u = log2 N - shannonEntropy p := by
    unfold klDiv shannonEntropy
    have hterm : ∀ x : α,
        (if p x = 0 then (0 : ℝ) else p x * log2 (p x / u x)) =
          (if p x = 0 then 0 else p x * log2 (p x)) + p x * log2 N := by
      intro x
      by_cases hpx : p x = 0
      · simp [hpx]
      · simp only [hpx, ↓reduceIte]
        have hdiv : p x / u x = p x * N := by
          dsimp [u]
          field_simp [hN_pos.ne']
        rw [hdiv]
        unfold log2
        rw [Real.log_mul hpx hN_pos.ne']
        ring
    calc
      ∑ x : α, (if p x = 0 then (0 : ℝ) else p x * log2 (p x / u x))
          = ∑ x : α, ((if p x = 0 then 0 else p x * log2 (p x)) + p x * log2 N) :=
            Finset.sum_congr rfl (fun x _ => hterm x)
      _ = (∑ x : α, if p x = 0 then 0 else p x * log2 (p x)) + ∑ x : α, p x * log2 N :=
            Finset.sum_add_distrib
      _ = -(-∑ x : α, if p x = 0 then 0 else p x * log2 (p x)) + (∑ x : α, p x) * log2 N := by
            rw [neg_neg, Finset.sum_mul]
      _ = log2 N - (-∑ x : α, if p x = 0 then 0 else p x * log2 (p x)) := by
            rw [hp.2, one_mul]
            ring
  linarith

lemma binEntropy_isProbDist {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    IsProbDist (fun b : Bool => if b then δ else 1 - δ) := by
  refine ⟨fun b => by cases b <;> simp <;> linarith, ?_⟩
  rw [Fintype.sum_bool]
  simp

/-- Binary entropy satisfies `0 ≤ binEntropy δ ≤ 1` for `δ ∈ [0, 1]`. -/
theorem binEntropy_bounds {δ : ℝ} (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    0 ≤ binEntropy δ ∧ binEntropy δ ≤ 1 := by
  have hp := binEntropy_isProbDist hδ
  refine ⟨shannonEntropy_nonneg hp, ?_⟩
  have hle : binEntropy δ ≤ log2 (Fintype.card Bool : ℝ) := shannonEntropy_le_log2_card hp
  rwa [Fintype.card_bool, Nat.cast_two, log2_two] at hle

end ProbabilityAndEntropy

/-! ## Section 3: Hypergraphs, Operational Codes (`J`, `C`, `L`), Exponential Game & Rates -/

section OperationalAndRates

/-- Length-`b` word over input alphabet `Fin X`. -/
abbrev Word (X b : ℕ) := Fin b → Fin X

/-- Finite hypergraph covering every element of `Fin X`. -/
structure Hypergraph (X : ℕ) where
  edges : Finset (Finset (Fin X))
  covers_all : ∀ x : Fin X, ∃ F ∈ edges, x ∈ F

/-- Valid fractional cover weights `z` on a hypergraph `H`. -/
def IsFracCover {X : ℕ} (H : Hypergraph X) (z : Finset (Fin X) → ℝ) : Prop :=
  (∀ F, 0 ≤ z F) ∧
  (∀ F, F ∉ H.edges → z F = 0) ∧
  ∀ x : Fin X, 1 ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0

/-- Fractional covering number `t(H)`. -/
noncomputable def fracCover {X : ℕ} (H : Hypergraph X) : ℝ :=
  sInf { v : ℝ | ∃ z, IsFracCover H z ∧ v = ∑ F ∈ H.edges, z F }

lemma fracCover_set_nonempty {X : ℕ} (H : Hypergraph X) :
    { v : ℝ | ∃ z, IsFracCover H z ∧ v = ∑ F ∈ H.edges, z F }.Nonempty := by
  let z : Finset (Fin X) → ℝ := fun F => if F ∈ H.edges then 1 else 0
  refine ⟨∑ F ∈ H.edges, z F, z, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro F
    by_cases hF : F ∈ H.edges <;> simp [z, hF]
  · intro F hF
    simp [z, hF]
  · intro x
    obtain ⟨F0, hF0, hx0⟩ := H.covers_all x
    have h1 : (1 : ℝ) ≤ if x ∈ F0 then z F0 else 0 := by
      simp [z, hF0, hx0]
    have h2 : (if x ∈ F0 then z F0 else 0) ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0 :=
      Finset.single_le_sum
        (f := fun F => if x ∈ F then z F else 0)
        (fun F hF => by by_cases hx : x ∈ F <;> simp [z, hF, hx])
        hF0
    exact le_trans h1 h2

lemma fracCover_set_bddBelow {X : ℕ} (H : Hypergraph X) :
    BddBelow { v : ℝ | ∃ z, IsFracCover H z ∧ v = ∑ F ∈ H.edges, z F } := by
  refine ⟨0, ?_⟩
  rintro v ⟨z, hz, rfl⟩
  exact Finset.sum_nonneg (fun F _ => hz.1 F)

/-- For any nonempty ground set (`0 < X`), `1 ≤ fracCover H`. -/
theorem fracCover_ge_one {X : ℕ} (hX : 0 < X) (H : Hypergraph X) : 1 ≤ fracCover H := by
  refine le_csInf (fracCover_set_nonempty H) ?_
  rintro v ⟨z, hz, rfl⟩
  let x0 : Fin X := ⟨0, hX⟩
  have hx0 : 1 ≤ ∑ F ∈ H.edges, if x0 ∈ F then z F else 0 := hz.2.2 x0
  have hle : (∑ F ∈ H.edges, if x0 ∈ F then z F else 0) ≤ ∑ F ∈ H.edges, z F := by
    refine Finset.sum_le_sum (fun F _ => ?_)
    by_cases hmem : x0 ∈ F
    · simp [hmem]
    · simp [hmem, hz.1 F]
  exact le_trans hx0 hle

lemma fracCover_le_edges_card {X : ℕ} (H : Hypergraph X) :
    fracCover H ≤ (H.edges.card : ℝ) := by
  let z : Finset (Fin X) → ℝ := fun F => if F ∈ H.edges then 1 else 0
  have hz : IsFracCover H z := by
    refine ⟨fun F => by by_cases hF : F ∈ H.edges <;> simp [z, hF],
      fun F hF => by simp [z, hF], fun x => ?_⟩
    obtain ⟨F0, hF0, hx0⟩ := H.covers_all x
    have h1 : (1 : ℝ) ≤ if x ∈ F0 then z F0 else 0 := by simp [z, hF0, hx0]
    have h2 : (if x ∈ F0 then z F0 else 0) ≤ ∑ F ∈ H.edges, if x ∈ F then z F else 0 :=
      Finset.single_le_sum
        (f := fun F => if x ∈ F then z F else 0)
        (fun F hF => by by_cases hx : x ∈ F <;> simp [z, hF, hx])
        hF0
    exact le_trans h1 h2
  have hle := csInf_le (fracCover_set_bddBelow H) ⟨z, hz, rfl⟩
  have hsum : (∑ F ∈ H.edges, z F) = (H.edges.card : ℝ) := by
    calc
      ∑ F ∈ H.edges, z F = ∑ _F ∈ H.edges, (1 : ℝ) :=
        Finset.sum_congr rfl (fun F hF => by simp [z, hF])
      _ = (H.edges.card : ℝ) := by simp
  rw [hsum] at hle
  exact hle

/-- Hypergraph `F_D` of subsets admitting a common single-letter strategy. -/
noncomputable def zeroCoverHypergraph (T : LossTable) (D : ℚ) : Hypergraph T.X := by
  classical
  exact
    { edges := Finset.univ.filter (fun F : Finset (Fin T.X) =>
        ∀ q : Fin T.Q, ∃ a : Simplex T.A T.hA,
          ∀ x ∈ F, ∑ act : Fin T.A, a.probs act * (T.c x q act : ℝ) ≤ max (D : ℝ) 0)
      covers_all := by
        intro x
        refine ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q => ?_⟩,
          Finset.mem_singleton_self x⟩
        obtain ⟨a0, ha0⟩ := T.h_row_min x q
        refine ⟨diracSimplex T.hA a0, fun x' hx' => ?_⟩
        rw [Finset.mem_singleton.mp hx']
        have hsum0 :
            (∑ act : Fin T.A, (diracSimplex T.hA a0).probs act * (T.c x q act : ℝ)) = 0 := by
          simp [diracSimplex, ha0]
        rw [hsum0]
        exact le_max_right _ _ }

/-- Whole-string `J` decoder. -/
abbrev JDecoder (T : LossTable) (b : ℕ) :=
  (Fin b → Fin T.Q) → Fin b → Simplex T.A T.hA

/-- Causal `C` decoder. -/
abbrev CDecoder (T : LossTable) (b : ℕ) :=
  (i : Fin b) → (Fin (i.1 + 1) → Fin T.Q) → Simplex T.A T.hA

/-- Positional/local `L` decoder. -/
abbrev LDecoder (T : LossTable) (b : ℕ) :=
  Fin b → Fin T.Q → Simplex T.A T.hA

/-- Operational feasibility `(1.1)` of family `B` for a `J`-decoder at budget `D`. -/
def IsJFeasible (T : LossTable) (b : ℕ+) (D : ℚ) (B : Finset (Word T.X b.1))
    (dec : JDecoder T b.1) : Prop :=
  ∀ x ∈ B, ∀ q : Fin b.1 → Fin T.Q,
    (∑ i : Fin b.1, ∑ a : Fin T.A, (dec q i).probs a * (T.c (x i) (q i) a : ℝ)) ≤
      (b.1 : ℝ) * (D : ℝ)

/-- Operational feasibility `(1.1)` of family `B` for a causal `C`-decoder at budget `D`. -/
def IsCFeasible (T : LossTable) (b : ℕ+) (D : ℚ) (B : Finset (Word T.X b.1))
    (dec : CDecoder T b.1) : Prop :=
  ∀ x ∈ B, ∀ q : Fin b.1 → Fin T.Q,
    (∑ i : Fin b.1, ∑ a : Fin T.A,
      (dec i (fun j : Fin (i.1 + 1) => q ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩)).probs a *
        (T.c (x i) (q i) a : ℝ)) ≤
      (b.1 : ℝ) * (D : ℝ)

/-- Operational feasibility `(1.1)` of family `B` for a positional `L`-decoder at budget `D`. -/
def IsLFeasible (T : LossTable) (b : ℕ+) (D : ℚ) (B : Finset (Word T.X b.1))
    (dec : LDecoder T b.1) : Prop :=
  ∀ x ∈ B, ∀ q : Fin b.1 → Fin T.Q,
    (∑ i : Fin b.1, ∑ a : Fin T.A, (dec i (q i)).probs a * (T.c (x i) (q i) a : ℝ)) ≤
      (b.1 : ℝ) * (D : ℝ)

/-- Existence of a `K`-label `J`-feasible covering of `Word T.X b.1`. -/
def HasJCoverSize (T : LossTable) (b : ℕ+) (D : ℚ) (K : ℕ) : Prop :=
  1 ≤ K ∧ ∃ cover : Fin K → Finset (Word T.X b.1),
    (∀ u : Word T.X b.1, ∃ k, u ∈ cover k) ∧
    ∀ k, ∃ dec : JDecoder T b.1, IsJFeasible T b D (cover k) dec

/-- Existence of a `K`-label `C`-feasible covering of `Word T.X b.1`. -/
def HasCCoverSize (T : LossTable) (b : ℕ+) (D : ℚ) (K : ℕ) : Prop :=
  1 ≤ K ∧ ∃ cover : Fin K → Finset (Word T.X b.1),
    (∀ u : Word T.X b.1, ∃ k, u ∈ cover k) ∧
    ∀ k, ∃ dec : CDecoder T b.1, IsCFeasible T b D (cover k) dec

/-- Existence of a `K`-label `L`-feasible covering of `Word T.X b.1`. -/
def HasLCoverSize (T : LossTable) (b : ℕ+) (D : ℚ) (K : ℕ) : Prop :=
  1 ≤ K ∧ ∃ cover : Fin K → Finset (Word T.X b.1),
    (∀ u : Word T.X b.1, ∃ k, u ∈ cover k) ∧
    ∀ k, ∃ dec : LDecoder T b.1, IsLFeasible T b D (cover k) dec

lemma hasCCoverSize_of_hasLCoverSize {T : LossTable} {b : ℕ+} {D : ℚ} {K : ℕ}
    (h : HasLCoverSize T b D K) : HasCCoverSize T b D K := by
  rcases h with ⟨hK, cover, hcov, hfeas⟩
  refine ⟨hK, cover, hcov, fun k => ?_⟩
  obtain ⟨dec, hdec⟩ := hfeas k
  refine ⟨fun i hist => dec i (hist ⟨i.1, Nat.lt_succ_self i.1⟩), ?_⟩
  intro x hx q
  exact hdec x hx q

lemma hasJCoverSize_of_hasCCoverSize {T : LossTable} {b : ℕ+} {D : ℚ} {K : ℕ}
    (h : HasCCoverSize T b D K) : HasJCoverSize T b D K := by
  rcases h with ⟨hK, cover, hcov, hfeas⟩
  refine ⟨hK, cover, hcov, fun k => ?_⟩
  obtain ⟨dec, hdec⟩ := hfeas k
  refine ⟨fun q i => dec i (fun j => q ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩), ?_⟩
  intro x hx q
  exact hdec x hx q

/-- Exact singleton zero-loss `L`-covering of size `|X|^b`. -/
theorem exists_exact_L_cover (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    ∃ K : ℕ, K ≤ T.X ^ b.1 ∧ HasLCoverSize T b D K := by
  classical
  have hcard : Fintype.card (Word T.X b.1) = T.X ^ b.1 := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  let e0 : Word T.X b.1 ≃ Fin (Fintype.card (Word T.X b.1)) :=
    Fintype.equivFin (Word T.X b.1)
  let e : Word T.X b.1 ≃ Fin (T.X ^ b.1) :=
    { toFun := fun w => Fin.cast hcard (e0 w)
      invFun := fun k => e0.symm (Fin.cast hcard.symm k)
      left_inv := fun w => by simp
      right_inv := fun k => by ext; simp }
  refine ⟨T.X ^ b.1, le_rfl, Nat.one_le_pow b.1 T.X T.hX, fun k => {e.symm k}, ?_, ?_⟩
  · intro u
    exact ⟨e u, by simp⟩
  · intro k
    let x0 : Word T.X b.1 := e.symm k
    let dec : LDecoder T b.1 := fun i qi =>
      diracSimplex T.hA (Classical.choose (T.h_row_min (x0 i) qi))
    refine ⟨dec, fun x hx q => ?_⟩
    rw [Finset.mem_singleton.mp hx]
    have hsum0 :
        (∑ i : Fin b.1, ∑ a : Fin T.A,
          (dec i (q i)).probs a * (T.c (x0 i) (q i) a : ℝ)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hmin :
          T.c (x0 i) (q i) (Classical.choose (T.h_row_min (x0 i) (q i))) = 0 :=
        Classical.choose_spec (T.h_row_min (x0 i) (q i))
      simp [dec, diracSimplex, hmin]
    rw [hsum0]
    exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr hD)

/-- Exact `C`-feasible covering existence witness. -/
theorem exists_exact_C_cover (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    ∃ K : ℕ, K ≤ T.X ^ b.1 ∧ HasCCoverSize T b D K := by
  obtain ⟨K, hKle, hL⟩ := exists_exact_L_cover T b D hD
  exact ⟨K, hKle, hasCCoverSize_of_hasLCoverSize hL⟩

/-- Exact `J`-feasible covering existence witness. -/
theorem exists_exact_J_cover (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    ∃ K : ℕ, K ≤ T.X ^ b.1 ∧ HasJCoverSize T b D K := by
  obtain ⟨K, hKle, hC⟩ := exists_exact_C_cover T b D hD
  exact ⟨K, hKle, hasJCoverSize_of_hasCCoverSize hC⟩

/-- Minimum `J`-cover size `K_J(T, b, D)`. -/
noncomputable def K_J (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) : ℕ := by
  classical
  exact Nat.find (exists_exact_J_cover T b D hD)

/-- Minimum `C`-cover size `K_C(T, b, D)`. -/
noncomputable def K_C (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) : ℕ := by
  classical
  exact Nat.find (exists_exact_C_cover T b D hD)

/-- Minimum `L`-cover size `K_L(T, b, D)`. -/
noncomputable def K_L (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) : ℕ := by
  classical
  exact Nat.find (exists_exact_L_cover T b D hD)

lemma K_J_spec (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_J T b D hD ≤ T.X ^ b.1 ∧ HasJCoverSize T b D (K_J T b D hD) := by
  classical
  exact Nat.find_spec (exists_exact_J_cover T b D hD)

lemma K_C_spec (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_C T b D hD ≤ T.X ^ b.1 ∧ HasCCoverSize T b D (K_C T b D hD) := by
  classical
  exact Nat.find_spec (exists_exact_C_cover T b D hD)

lemma K_L_spec (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_L T b D hD ≤ T.X ^ b.1 ∧ HasLCoverSize T b D (K_L T b D hD) := by
  classical
  exact Nat.find_spec (exists_exact_L_cover T b D hD)

lemma K_J_ge_one (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) : 1 ≤ K_J T b D hD :=
  (K_J_spec T b D hD).2.1

lemma K_C_ge_one (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) : 1 ≤ K_C T b D hD :=
  (K_C_spec T b D hD).2.1

lemma K_L_ge_one (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) : 1 ≤ K_L T b D hD :=
  (K_L_spec T b D hD).2.1

theorem K_J_le_K_C (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_J T b D hD ≤ K_C T b D hD := by
  classical
  have hC := K_C_spec T b D hD
  exact Nat.find_min' (exists_exact_J_cover T b D hD) ⟨hC.1, hasJCoverSize_of_hasCCoverSize hC.2⟩

theorem K_C_le_K_L (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_C T b D hD ≤ K_L T b D hD := by
  classical
  have hL := K_L_spec T b D hD
  exact Nat.find_min' (exists_exact_C_cover T b D hD) ⟨hL.1, hasCCoverSize_of_hasLCoverSize hL.2⟩

lemma K_L_le_pow (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) :
    K_L T b D hD ≤ T.X ^ b.1 :=
  (K_L_spec T b D hD).1

/-- Upper-vector characterization `(1.3)` of blocklength-`b` risk profiles. -/
def IsUpperVector (T : LossTable) (b : ℕ+) (l : Word T.X b.1 → ℝ) : Prop :=
  (∀ u, 0 ≤ l u) ∧
  (∀ u, l u ≤ (b.1 : ℝ)) ∧
  ∀ (μ : Word T.X b.1 → ℝ), IsProbDist μ →
    (∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)) ≤
      ∑ u : Word T.X b.1, μ u * l u

lemma word_nonempty (T : LossTable) (b : ℕ+) : Nonempty (Word T.X b.1) :=
  ⟨fun _ => ⟨0, T.hX⟩⟩

lemma marginal_isProbDist {X b : ℕ} {μ : Word X b → ℝ} (hμ : IsProbDist μ) (i : Fin b) :
    IsProbDist (fun x : Fin X => ∑ u : Word X b, if u i = x then μ u else 0) := by
  refine ⟨fun x => Finset.sum_nonneg (fun u _ => by by_cases h : u i = x <;> simp [h, hμ.1 u]), ?_⟩
  calc
    ∑ x : Fin X, ∑ u : Word X b, (if u i = x then μ u else 0)
        = ∑ u : Word X b, ∑ x : Fin X, (if u i = x then μ u else 0) := Finset.sum_comm
    _ = ∑ u : Word X b, μ u := Finset.sum_congr rfl (fun u _ => by simp)
    _ = 1 := hμ.2

lemma const_upperVector (T : LossTable) (b : ℕ+) :
    IsUpperVector T b (fun _ => (b.1 : ℝ)) := by
  refine ⟨fun _ => Nat.cast_nonneg _, fun _ => le_rfl, fun μ hμ => ?_⟩
  calc
    ∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
        ≤ ∑ _i : Fin b.1, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => g_le_one T (marginal_isProbDist hμ i))
    _ = (b.1 : ℝ) := by simp
    _ = (∑ u : Word T.X b.1, μ u) * (b.1 : ℝ) := by rw [hμ.2, one_mul]
    _ = ∑ u : Word T.X b.1, μ u * (b.1 : ℝ) := Finset.sum_mul _ _ _

lemma spike_upperVector (T : LossTable) (b : ℕ+) (uStar : Word T.X b.1) :
    IsUpperVector T b (fun u => if u = uStar then 0 else (b.1 : ℝ)) := by
  classical
  refine ⟨fun u => by by_cases h : u = uStar <;> simp [h], ?_, ?_⟩
  · intro u
    by_cases h : u = uStar
    · simp [h]
    · simp [h]
  · intro μ hμ
    have hg_bound : ∀ i : Fin b.1,
        g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) ≤ 1 - μ uStar := by
      intro i
      refine Finset.sup'_le (fin_univ_nonempty T.hQ) _ (fun q _ => ?_)
      obtain ⟨a0, ha0⟩ := T.h_row_min (uStar i) q
      have hinf : h_q T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0) q ≤
          ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) * (T.c x q a0 : ℝ) :=
        Finset.inf'_le
          (fun a : Fin T.A =>
            ∑ x : Fin T.X, (∑ u : Word T.X b.1, if u i = x then μ u else 0) * (T.c x q a : ℝ))
          (Finset.mem_univ a0)
      have hswap :
          ∑ x : Fin T.X,
            (∑ u : Word T.X b.1, if u i = x then μ u else 0) * (T.c x q a0 : ℝ) =
              ∑ u : Word T.X b.1, μ u * (T.c (u i) q a0 : ℝ) := by
        calc
          ∑ x : Fin T.X,
            (∑ u : Word T.X b.1, if u i = x then μ u else 0) * (T.c x q a0 : ℝ)
              = ∑ x : Fin T.X, ∑ u : Word T.X b.1,
                  (if u i = x then μ u * (T.c x q a0 : ℝ) else 0) := by
                refine Finset.sum_congr rfl (fun x _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun u _ => ?_)
                by_cases hu : u i = x <;> simp [hu]
          _ = ∑ u : Word T.X b.1, ∑ x : Fin T.X,
                (if u i = x then μ u * (T.c x q a0 : ℝ) else 0) := Finset.sum_comm
          _ = ∑ u : Word T.X b.1, μ u * (T.c (u i) q a0 : ℝ) :=
                Finset.sum_congr rfl (fun u _ => by simp)
      have hle_ind :
          ∑ u : Word T.X b.1, μ u * (T.c (u i) q a0 : ℝ) ≤
            ∑ u : Word T.X b.1, if u = uStar then 0 else μ u := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        by_cases hu : u = uStar
        · simp [hu, ha0]
        · simp only [hu, ↓reduceIte]
          calc
            μ u * (T.c (u i) q a0 : ℝ) ≤ μ u * 1 :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast (T.h_bounds (u i) q a0).2) (hμ.1 u)
            _ = μ u := mul_one _
      have hind_eq : (∑ u : Word T.X b.1, if u = uStar then 0 else μ u) = 1 - μ uStar := by
        have hsplit :
            ∑ u : Word T.X b.1, ((if u = uStar then (0 : ℝ) else μ u) +
              (if u = uStar then μ u else 0)) = ∑ u : Word T.X b.1, μ u :=
          Finset.sum_congr rfl (fun u _ => by by_cases hu : u = uStar <;> simp [hu])
        rw [Finset.sum_add_distrib, hμ.2] at hsplit
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsplit
        linarith
      linarith
    calc
      ∑ i : Fin b.1, g T (fun x => ∑ u : Word T.X b.1, if u i = x then μ u else 0)
          ≤ ∑ _i : Fin b.1, (1 - μ uStar) := Finset.sum_le_sum (fun i _ => hg_bound i)
      _ = (b.1 : ℝ) * (1 - μ uStar) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∑ u : Word T.X b.1, μ u * (if u = uStar then 0 else (b.1 : ℝ)) := by
          have hsum_rhs :
              ∑ u : Word T.X b.1, μ u * (if u = uStar then 0 else (b.1 : ℝ)) =
                (∑ u : Word T.X b.1, (if u = uStar then 0 else μ u)) * (b.1 : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            by_cases hu : u = uStar <;> simp [hu]
          have hind_eq :
              (∑ u : Word T.X b.1, if u = uStar then 0 else μ u) = 1 - μ uStar := by
            have hsplit :
                ∑ u : Word T.X b.1, ((if u = uStar then (0 : ℝ) else μ u) +
                  (if u = uStar then μ u else 0)) = ∑ u : Word T.X b.1, μ u :=
              Finset.sum_congr rfl (fun u _ => by by_cases hu : u = uStar <;> simp [hu])
            rw [Finset.sum_add_distrib, hμ.2] at hsplit
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsplit
            linarith
          rw [hsum_rhs, hind_eq, mul_comm]

/-- Exponential game value `V_b(T, b, s)` (`(8.1)`). -/
noncomputable def V_b (T : LossTable) (b : ℕ+) (s : ℝ) : ℝ :=
  sInf
    { v : ℝ |
      ∃ P : Word T.X b.1 → ℝ,
        IsProbDist P ∧
        v = sSup
          { w : ℝ |
            ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } }

private lemma inner_Vb_nonempty (T : LossTable) (b : ℕ+) (s : ℝ) (P : Word T.X b.1 → ℝ) :
    { w : ℝ |
      ∃ l : Word T.X b.1 → ℝ,
        IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) }.Nonempty :=
  ⟨∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * (b.1 : ℝ)), fun _ => (b.1 : ℝ),
    const_upperVector T b, rfl⟩

private lemma inner_Vb_bddAbove (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s)
    {P : Word T.X b.1 → ℝ} (hP : IsProbDist P) :
    BddAbove
      { w : ℝ |
        ∃ l : Word T.X b.1 → ℝ,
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

private lemma outer_Vb_nonempty (T : LossTable) (b : ℕ+) (s : ℝ) :
    { v : ℝ |
      ∃ P : Word T.X b.1 → ℝ,
        IsProbDist P ∧
        v = sSup
          { w : ℝ |
            ∃ l : Word T.X b.1 → ℝ,
              IsUpperVector T b l ∧
                w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } }.Nonempty := by
  classical
  let u0 : Word T.X b.1 := (word_nonempty T b).some
  let P0 : Word T.X b.1 → ℝ := fun u => if u = u0 then 1 else 0
  exact ⟨_, P0, isProbDist_dirac u0, rfl⟩

lemma pow_neg_le_V_b (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    (2 : ℝ) ^ (-s * (b.1 : ℝ)) ≤ V_b T b s := by
  refine le_csInf (outer_Vb_nonempty T b s) ?_
  rintro v ⟨P, hP, rfl⟩
  have h1 :
      (2 : ℝ) ^ (-s * (b.1 : ℝ)) =
        ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * (b.1 : ℝ)) := by
    rw [← Finset.sum_mul, hP.2, one_mul]
  rw [h1]
  exact le_csSup (inner_Vb_bddAbove T b hs hP) ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩

/-- Lower bound `|X|^{-b} ≤ V_b(T, b, s)` for all `s ≥ 0`. -/
theorem zpow_neg_le_V_b (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    (T.X : ℝ) ^ (-(b.1 : ℤ)) ≤ V_b T b s := by
  have : Nonempty (Word T.X b.1) := word_nonempty T b
  have hcard_eq : Fintype.card (Word T.X b.1) = T.X ^ b.1 := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  have hN_pos : (0 : ℝ) < (T.X ^ b.1 : ℕ) := Nat.cast_pos.mpr (pow_pos T.hX b.1)
  have hinv_eq : (T.X : ℝ) ^ (-(b.1 : ℤ)) = 1 / (T.X ^ b.1 : ℕ) := by
    rw [zpow_neg, zpow_natCast, ← Nat.cast_pow, one_div]
  rw [hinv_eq]
  refine le_csInf (outer_Vb_nonempty T b s) ?_
  rintro v ⟨P, hP, rfl⟩
  have hex : ∃ uStar : Word T.X b.1, 1 / (T.X ^ b.1 : ℕ) ≤ P uStar := by
    by_contra h
    push Not at h
    have hlt :
        ∑ u : Word T.X b.1, P u <
          ∑ _u : Word T.X b.1, (1 / (T.X ^ b.1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => h u)
    have hsum_const :
        (∑ _u : Word T.X b.1, (1 / (T.X ^ b.1 : ℕ) : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul, mul_one_div,
        div_self hN_pos.ne']
    linarith [hP.2]
  obtain ⟨uStar, huStar⟩ := hex
  let l : Word T.X b.1 → ℝ := fun u => if u = uStar then 0 else (b.1 : ℝ)
  have hl : IsUpperVector T b l := spike_upperVector T b uStar
  have hmem :
      (∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u)) ∈
        { w : ℝ |
          ∃ l' : Word T.X b.1 → ℝ,
            IsUpperVector T b l' ∧ w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l' u) } :=
    ⟨l, hl, rfl⟩
  have hterm : P uStar ≤ ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) := by
    have hsingle :
        P uStar * (2 : ℝ) ^ (-s * l uStar) ≤
          ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) :=
      Finset.single_le_sum
        (f := fun u => P u * (2 : ℝ) ^ (-s * l u))
        (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))
        (Finset.mem_univ uStar)
    have hu0 : l uStar = 0 := by simp [l]
    rw [hu0, mul_zero, Real.rpow_zero, mul_one] at hsingle
    exact hsingle
  exact le_trans huStar (le_trans hterm (le_csSup (inner_Vb_bddAbove T b hs hP) hmem))

/-- `0 < V_b(T, b, s)` for all `s ≥ 0`. -/
theorem V_b_pos (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) : 0 < V_b T b s :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _) (pow_neg_le_V_b T b hs)

/-- `V_b(T, b, s) ≤ 1` for all `s ≥ 0`. -/
theorem V_b_le_one (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) : V_b T b s ≤ 1 := by
  classical
  let u0 : Word T.X b.1 := (word_nonempty T b).some
  let P0 : Word T.X b.1 → ℝ := fun u => if u = u0 then 1 else 0
  have hP0 : IsProbDist P0 := isProbDist_dirac u0
  have hbdd :
      BddBelow
        { v : ℝ |
          ∃ P : Word T.X b.1 → ℝ,
            IsProbDist P ∧
            v = sSup
              { w : ℝ |
                ∃ l : Word T.X b.1 → ℝ,
                  IsUpperVector T b l ∧
                    w = ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * l u) } } :=
    ⟨0, by
      rintro v ⟨P, hP, rfl⟩
      have h0 :
          (0 : ℝ) ≤ ∑ u : Word T.X b.1, P u * (2 : ℝ) ^ (-s * (b.1 : ℝ)) :=
        Finset.sum_nonneg
          (fun u _ => mul_nonneg (hP.1 u) (Real.rpow_nonneg (by norm_num) _))
      exact le_csSup_of_le (inner_Vb_bddAbove T b hs hP)
        ⟨fun _ => (b.1 : ℝ), const_upperVector T b, rfl⟩ h0⟩
  have hinf := csInf_le hbdd ⟨P0, hP0, rfl⟩
  have hsup :
      sSup
        { w : ℝ |
          ∃ l : Word T.X b.1 → ℝ,
            IsUpperVector T b l ∧ w = ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^ (-s * l u) } ≤ 1 :=
    csSup_le (inner_Vb_nonempty T b s P0) (by
      rintro w ⟨l, hl, rfl⟩
      calc
        ∑ u : Word T.X b.1, P0 u * (2 : ℝ) ^ (-s * l u)
            ≤ ∑ u : Word T.X b.1, P0 u * 1 :=
              Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
                  (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl.1 u)))
                (hP0.1 u))
        _ = 1 := by simpa using hP0.2)
  exact le_trans hinf hsup

@[simp]
lemma V_b_zero (T : LossTable) (b : ℕ+) : V_b T b 0 = 1 := by
  refine le_antisymm (V_b_le_one T b le_rfl) ?_
  have h := pow_neg_le_V_b T b le_rfl
  simpa using h

/-- Cumulant exponent `C_b(T, b, s) = -log₂ V_b(T, b, s)`. -/
noncomputable def C_b (T : LossTable) (b : ℕ+) (s : ℝ) : ℝ :=
  -log2 (V_b T b s)

@[simp]
lemma C_b_zero (T : LossTable) (b : ℕ+) : C_b T b 0 = 0 := by
  simp [C_b]

lemma C_b_nonneg (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ C_b T b s := by
  unfold C_b
  rw [neg_nonneg]
  exact log2_nonpos (V_b_pos T b hs).le (V_b_le_one T b hs)

lemma C_b_le (T : LossTable) (b : ℕ+) {s : ℝ} (hs : 0 ≤ s) :
    C_b T b s ≤ (b.1 : ℝ) * log2 (T.X : ℝ) := by
  have hX_pos : (0 : ℝ) < (T.X : ℝ) := Nat.cast_pos.mpr T.hX
  have hz_pos : 0 < (T.X : ℝ) ^ (-(b.1 : ℤ)) := zpow_pos hX_pos _
  have hlog : Real.log ((T.X : ℝ) ^ (-(b.1 : ℤ))) ≤ Real.log (V_b T b s) :=
    Real.log_le_log hz_pos (zpow_neg_le_V_b T b hs)
  rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, neg_mul] at hlog
  unfold C_b log2
  simp only [neg_le_iff_add_nonneg]
  have hsub : 0 ≤ (Real.log (V_b T b s) + (b.1 : ℝ) * Real.log (T.X : ℝ)) / Real.log 2 :=
    div_nonneg (by linarith) log_two_pos.le
  have heq :
      Real.log (V_b T b s) / Real.log 2 + (b.1 : ℝ) * (Real.log (T.X : ℝ) / Real.log 2) =
        (Real.log (V_b T b s) + (b.1 : ℝ) * Real.log (T.X : ℝ)) / Real.log 2 := by
    ring
  linarith [hsub, heq]

/-- Exponential-game Legendre rate `R_b(T, b, D)`. -/
noncomputable def R_b (T : LossTable) (b : ℕ+) (D : ℚ) : ℝ :=
  sSup { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) }

lemma R_b_set_nonempty (T : LossTable) (b : ℕ+) (D : ℚ) :
    { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) }.Nonempty :=
  ⟨0, 0, le_rfl, by simp⟩

lemma R_b_set_bddAbove (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 ≤ D) :
    BddAbove { v : ℝ | ∃ s : ℝ, 0 ≤ s ∧ v = C_b T b s - s * (b.1 : ℝ) * (D : ℝ) } := by
  refine ⟨(b.1 : ℝ) * log2 (T.X : ℝ), ?_⟩
  rintro v ⟨s, hs, rfl⟩
  have hC := C_b_le T b hs
  have hsub : 0 ≤ s * (b.1 : ℝ) * (D : ℝ) :=
    mul_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) (Rat.cast_nonneg.mpr hD)
  linarith

lemma R_b_nonneg (T : LossTable) (b : ℕ+) (D : ℚ) (hD : 0 ≤ D) : 0 ≤ R_b T b D :=
  le_csSup (R_b_set_bddAbove T b hD) ⟨0, le_rfl, by simp⟩

lemma R_b_le (T : LossTable) (b : ℕ+) {D : ℚ} (hD : 0 ≤ D) :
    R_b T b D ≤ (b.1 : ℝ) * log2 (T.X : ℝ) :=
  csSup_le (R_b_set_nonempty T b D) (by
    rintro v ⟨s, hs, rfl⟩
    have hC := C_b_le T b hs
    have hsub : 0 ≤ s * (b.1 : ℝ) * (D : ℝ) :=
      mul_nonneg (mul_nonneg hs (Nat.cast_nonneg _)) (Rat.cast_nonneg.mpr hD)
    linarith)

/-- Operational whole-string rate `R_J(T, D)`. -/
noncomputable def R_J (T : LossTable) (D : ℚ) (hD : 0 ≤ D) : ℝ :=
  ⨅ b : ℕ+, log2 (K_J T b D hD : ℝ) / (b.1 : ℝ)

/-- Operational causal rate `R_C(T, D)`. -/
noncomputable def R_C (T : LossTable) (D : ℚ) (hD : 0 ≤ D) : ℝ :=
  ⨅ b : ℕ+, log2 (K_C T b D hD : ℝ) / (b.1 : ℝ)

/-- Operational positional/local rate `R_L(T, D)`. -/
noncomputable def R_L (T : LossTable) (D : ℚ) (hD : 0 ≤ D) : ℝ :=
  ⨅ b : ℕ+, log2 (K_L T b D hD : ℝ) / (b.1 : ℝ)

lemma R_J_nonneg (T : LossTable) (D : ℚ) (hD : 0 ≤ D) : 0 ≤ R_J T D hD := by
  refine le_ciInf (fun b => ?_)
  have hk : (1 : ℝ) ≤ (K_J T b D hD : ℝ) := by exact_mod_cast K_J_ge_one T b D hD
  exact div_nonneg (log2_nonneg hk) (Nat.cast_nonneg _)

lemma R_C_nonneg (T : LossTable) (D : ℚ) (hD : 0 ≤ D) : 0 ≤ R_C T D hD := by
  refine le_ciInf (fun b => ?_)
  have hk : (1 : ℝ) ≤ (K_C T b D hD : ℝ) := by exact_mod_cast K_C_ge_one T b D hD
  exact div_nonneg (log2_nonneg hk) (Nat.cast_nonneg _)

lemma R_L_nonneg (T : LossTable) (D : ℚ) (hD : 0 ≤ D) : 0 ≤ R_L T D hD := by
  refine le_ciInf (fun b => ?_)
  have hk : (1 : ℝ) ≤ (K_L T b D hD : ℝ) := by exact_mod_cast K_L_ge_one T b D hD
  exact div_nonneg (log2_nonneg hk) (Nat.cast_nonneg _)

end OperationalAndRates

/-! ## Section 4: Metric Loss Tables & Two-Price Metric Class -/

section Metrics

/-- Loss table satisfying metric axioms per question. -/
structure MetricLossTable extends LossTable where
  eq_dim : A = X
  diag_zero : ∀ (x : Fin X) (q : Fin Q), c x q ⟨x.1, eq_dim ▸ x.2⟩ = 0
  symm : ∀ (x y : Fin X) (q : Fin Q),
    c x q ⟨y.1, eq_dim ▸ y.2⟩ = c y q ⟨x.1, eq_dim ▸ x.2⟩
  tri : ∀ (x y z : Fin X) (q : Fin Q),
    c x q ⟨z.1, eq_dim ▸ z.2⟩ ≤
      c x q ⟨y.1, eq_dim ▸ y.2⟩ + c y q ⟨z.1, eq_dim ▸ z.2⟩

/-- Two-price metric predicate with `0 < L < H ≤ 2L` and off-diagonal prices in `{L, H}`. -/
def IsTwoPriceMetric (L H : ℚ) (T : MetricLossTable) : Prop :=
  0 < L ∧ L < H ∧ H ≤ 2 * L ∧
    ∀ (x y : Fin T.X) (q : Fin T.Q), x.1 ≠ y.1 →
      (T.c x q ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ = L ∨
        T.c x q ⟨y.1, Nat.lt_of_lt_of_eq y.2 T.eq_dim.symm⟩ = H)

/-- Membership in the metric class `M_{L,H}^{metr}`. -/
def InMetricClassLH (L H : ℚ) (T : MetricLossTable) : Prop :=
  IsTwoPriceMetric L H T

end Metrics

/-! ## Section 5: Permutation Tests, Concrete Computability, Encodings & `BCVIIPromise` -/

section ComputabilityAndPromise

/-- Finite permutation test specification. -/
structure PermTest where
  numGens : ℕ
  words : List (List ℤ)
  accept : List Bool → Bool

/-- Finite permutation model of a `PermTest`. -/
structure FinitePermModel (T : PermTest) where
  size : ℕ
  hSize : 0 < size
  gens : Fin T.numGens → Equiv.Perm (Fin size)

/-- Evaluation of a single signed generator letter `z : ℤ`. -/
def evalLetter {size nGens : ℕ} (gens : Fin nGens → Equiv.Perm (Fin size)) (z : ℤ) :
    Equiv.Perm (Fin size) :=
  if hz : z = 0 then 1
  else if h : z.natAbs ≤ nGens then
    have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
    have hidx : z.natAbs - 1 < nGens := Nat.lt_of_lt_of_le (Nat.sub_lt hpos zero_lt_one) h
    if 0 < z then gens ⟨z.natAbs - 1, hidx⟩
    else (gens ⟨z.natAbs - 1, hidx⟩).symm
  else 1

/-- Rightmost-first evaluation of a generator word `w : List ℤ`. -/
def evalWord {size nGens : ℕ} (gens : Fin nGens → Equiv.Perm (Fin size))
    (w : List ℤ) : Equiv.Perm (Fin size) :=
  w.foldr (fun z acc => evalLetter gens z * acc) 1

/-- Acceptance check at a vertex `v : Fin M.size`. -/
def vertexPasses (T : PermTest) (M : FinitePermModel T) (v : Fin M.size) : Bool :=
  T.accept (T.words.map (fun w => decide (evalWord M.gens w v = v)))

/-- Rational fraction of passing vertices in a finite model `M`. -/
def acceptanceFrac (T : PermTest) (M : FinitePermModel T) : ℚ :=
  ((Finset.univ.filter (fun v : Fin M.size => vertexPasses T M v = true)).card : ℚ) /
    (M.size : ℚ)

lemma acceptanceFrac_nonneg (T : PermTest) (M : FinitePermModel T) :
    0 ≤ acceptanceFrac T M :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma acceptanceFrac_le_one (T : PermTest) (M : FinitePermModel T) :
    acceptanceFrac T M ≤ 1 := by
  have hM : (0 : ℚ) < (M.size : ℚ) := Nat.cast_pos.mpr M.hSize
  rw [acceptanceFrac, div_le_one hM]
  have hcard :
      (Finset.univ.filter (fun v : Fin M.size => vertexPasses T M v = true)).card ≤
        M.size := by
    calc
      (Finset.univ.filter (fun v : Fin M.size => vertexPasses T M v = true)).card
          ≤ (Finset.univ : Finset (Fin M.size)).card := Finset.card_filter_le _ _
      _ = M.size := Finset.card_fin M.size
  exact_mod_cast hcard

/-- Supremum value `testValue T` over all nonempty finite permutation models. -/
noncomputable def testValue (T : PermTest) : ℝ :=
  sSup { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) }

/-- `0 ≤ testValue T ≤ 1` for every permutation test `T`. -/
theorem testValue_bounds (T : PermTest) : 0 ≤ testValue T ∧ testValue T ≤ 1 := by
  let M1 : FinitePermModel T := ⟨1, Nat.one_pos, fun _ => 1⟩
  have hne :
      { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) }.Nonempty :=
    ⟨(acceptanceFrac T M1 : ℝ), M1, rfl⟩
  have hbdd :
      BddAbove { v : ℝ | ∃ M : FinitePermModel T, v = (acceptanceFrac T M : ℝ) } :=
    ⟨1, by rintro v ⟨M, rfl⟩; exact_mod_cast acceptanceFrac_le_one T M⟩
  refine ⟨?_, ?_⟩
  · refine le_csSup_of_le hbdd ⟨M1, rfl⟩ ?_
    exact Rat.cast_nonneg.mpr (acceptanceFrac_nonneg T M1)
  · refine csSup_le hne ?_
    rintro v ⟨M, rfl⟩
    exact_mod_cast acceptanceFrac_le_one T M

/-- Concrete Gödel encoding of `ℤ` via `Nat.pair`. -/
def encodeInt (z : ℤ) : ℕ :=
  match z with
  | Int.ofNat n => Nat.pair 0 n
  | Int.negSucc n => Nat.pair 1 n

/-- Concrete Gödel encoding of `ℚ` via `Nat.pair`. -/
def encodeRat (q : ℚ) : ℕ :=
  Nat.pair (encodeInt q.num) q.den

/-- Concrete Gödel encoding of `List ℕ` via `Nat.pair`. -/
def encodeNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (encodeNatList xs) + 1

/-- Concrete Gödel encoding of `LossTable` via `Nat.pair`. -/
def encodeLossTable (T : LossTable) : ℕ :=
  let entries : List ℕ :=
    ((List.finRange T.X).map fun x =>
      ((List.finRange T.Q).map fun q =>
        (List.finRange T.A).map fun a =>
          encodeRat (T.c x q a)).foldr (· ++ ·) []).foldr (· ++ ·) []
  Nat.pair T.X (Nat.pair T.Q (Nat.pair T.A (encodeNatList entries)))

/-- Concrete Gödel encoding of `MetricLossTable`. -/
def encodeMetricTable (T : MetricLossTable) : ℕ :=
  encodeLossTable T.toLossTable

/-- Extract `n` bits of a natural number mask `m` as a `List Bool`. -/
def maskToBoolList : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, m => decide (m % 2 = 1) :: maskToBoolList n (m / 2)

/-- Concrete Gödel encoding of `PermTest` via `Nat.pair`. -/
def encodePermTest (T : PermTest) : ℕ :=
  let encWords : ℕ :=
    encodeNatList (T.words.map (fun w => encodeNatList (w.map encodeInt)))
  let truthTable : List ℕ :=
    (List.range (2 ^ T.words.length)).map
      (fun m => if T.accept (maskToBoolList T.words.length m) then 1 else 0)
  Nat.pair T.numGens (Nat.pair encWords (encodeNatList truthTable))

/-- Abstract computability model with closure properties and halting undecidability. -/
structure ComputableModel where
  Halts : ℕ → Prop
  ComputableFn : (ℕ → ℕ) → Prop
  ComputableFn2 : (ℕ → ℕ → ℕ) → Prop
  ComputablePred1 : (ℕ → Bool) → Prop
  ComputablePred2 : (ℕ → ℕ → Bool) → Prop
  ComputablePred3 : (ℕ → ℕ → ℕ → Bool) → Prop
  ComputablePred4 : (ℕ → ℕ → ℕ → ℕ → Bool) → Prop
  ComputableEncodePermTest : (ℕ → PermTest) → Prop
  comp_id : ComputableFn id
  comp_const : ∀ c : ℕ, ComputableFn (fun _ => c)
  comp_comp : ∀ {f g}, ComputableFn f → ComputableFn g → ComputableFn (fun x => f (g x))
  comp_pred1_of_fn : ∀ {f} {p : ℕ → Bool}, ComputableFn f → ComputablePred1 p →
    ComputablePred1 (fun x => p (f x))
  halts_re : ∃ R : ℕ → ℕ → Bool, ComputablePred2 R ∧ ∀ e, Halts e ↔ ∃ k, R e k = true
  halts_undecidable : ¬ ∃ p : ℕ → Bool, ComputablePred1 p ∧ ∀ e, p e = true ↔ Halts e

/-- Canonical step-indexed evaluator `evalStep e input k` via `Nat.Partrec.Code.evaln`. -/
def evalStep (e input k : ℕ) : Option ℕ :=
  Nat.Partrec.Code.evaln k (Denumerable.ofNat Nat.Partrec.Code e) input

lemma evalStep_primrec :
    Primrec (fun a : (ℕ × ℕ) × ℕ => evalStep a.1.1 a.1.2 a.2) := by
  have h1 :
      Primrec (fun a : (ℕ × ℕ) × ℕ =>
        (a.2, Denumerable.ofNat Nat.Partrec.Code a.1.1)) :=
    Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.fst))
  have h2 : Primrec (fun a : (ℕ × ℕ) × ℕ => a.1.2) :=
    Primrec.snd.comp Primrec.fst
  exact Nat.Partrec.Code.primrec_evaln.comp (h1.pair h2)

/-- Concrete `ComputableModel` instantiated from Mathlib's `Nat.Partrec.Code`. -/
def mathlibComputableModel : ComputableModel where
  Halts := fun e => (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0).Dom
  ComputableFn := fun f => Computable f
  ComputableFn2 := fun f => Computable (fun p : ℕ × ℕ => f p.1 p.2)
  ComputablePred1 := fun p => Computable p
  ComputablePred2 := fun p => Computable (fun p2 : ℕ × ℕ => p p2.1 p2.2)
  ComputablePred3 := fun p => Computable (fun p3 : ℕ × ℕ × ℕ => p p3.1 p3.2.1 p3.2.2)
  ComputablePred4 := fun p =>
    Computable (fun p4 : ℕ × ℕ × ℕ × ℕ => p p4.1 p4.2.1 p4.2.2.1 p4.2.2.2)
  ComputableEncodePermTest := fun compile => Computable (fun e => encodePermTest (compile e))
  comp_id := Computable.id
  comp_const := fun c => Computable.const c
  comp_comp := fun hf hg => hf.comp hg
  comp_pred1_of_fn := fun hf hp => hp.comp hf
  halts_re := by
    let R : ℕ → ℕ → Bool := fun e k => (evalStep e 0 k).isSome
    refine ⟨R, ?_, ?_⟩
    · have hstep :
          Primrec (fun p2 : ℕ × ℕ => evalStep p2.1 0 p2.2) :=
        evalStep_primrec.comp ((Primrec.fst.pair (Primrec.const 0)).pair Primrec.snd)
      exact (Primrec.option_isSome.comp hstep).to_comp
    · intro e
      constructor
      · intro hdom
        obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
        obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
        refine ⟨k, ?_⟩
        dsimp [R, evalStep]
        rw [Option.isSome_iff_exists]
        exact ⟨x, hk⟩
      · rintro ⟨k, hk⟩
        simp only [R, evalStep, Option.isSome_iff_exists] at hk
        obtain ⟨x, hx⟩ := hk
        have hmem : x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0 :=
          Nat.Partrec.Code.evaln_sound hx
        exact Part.dom_iff_mem.mpr ⟨x, hmem⟩
  halts_undecidable := by
    rintro ⟨p, hp_comp, hp_spec⟩
    have hpred :
        ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) := by
      refine ComputablePred.computable_iff.mpr ⟨fun c => p (Encodable.encode c), ?_, ?_⟩
      · exact hp_comp.comp Computable.encode
      · funext c
        apply propext
        have hspec := hp_spec (Encodable.encode c)
        simpa [Denumerable.ofNat_encode] using hspec.symm
    exact ComputablePred.halting_problem 0 hpred

/-- Diagonal halting problem for `mathlibComputableModel` is undecidable via Mathlib. -/
theorem diagonal_halting_undecidable :
    ¬ ∃ p : ℕ → Bool,
      mathlibComputableModel.ComputablePred1 p ∧
      ∀ e, p e = true ↔ mathlibComputableModel.Halts e :=
  mathlibComputableModel.halts_undecidable

/-- Many-one reducibility in a `ComputableModel`. -/
def ManyOneReducible (C : ComputableModel) (L₁ L₂ : ℕ → Prop) : Prop :=
  ∃ f : ℕ → ℕ, C.ComputableFn f ∧ ∀ x, L₁ x ↔ L₂ (f x)

/-- `Σ⁰₁` arithmetical hierarchy predicate class. -/
def Sigma01 (C : ComputableModel) (L : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → Bool, C.ComputablePred2 R ∧ ∀ x, L x ↔ ∃ k, R x k = true

/-- `Π⁰₁` arithmetical hierarchy predicate class. -/
def Pi01 (C : ComputableModel) (L : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → Bool, C.ComputablePred2 R ∧ ∀ x, L x ↔ ∀ k, R x k = true

/-- `Π⁰₂` arithmetical hierarchy predicate class. -/
def Pi02 (C : ComputableModel) (L : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → ℕ → Bool, C.ComputablePred3 R ∧ ∀ x, L x ↔ ∀ i, ∃ j, R x i j = true

/-- `Σ⁰₂` arithmetical hierarchy predicate class. -/
def Sigma02 (C : ComputableModel) (L : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → ℕ → Bool, C.ComputablePred3 R ∧ ∀ x, L x ↔ ∃ i, ∀ j, R x i j = true

/-- `Σ⁰₃` arithmetical hierarchy predicate class. -/
def Sigma03 (C : ComputableModel) (L : ℕ → Prop) : Prop :=
  ∃ R : ℕ → ℕ → ℕ → ℕ → Bool, C.ComputablePred4 R ∧
    ∀ x, L x ↔ ∃ i, ∀ j, ∃ k, R x i j k = true

/-- Computable decider on encoded `LossTable`s. -/
def ComputableOnLossTable (C : ComputableModel) (P : LossTable → Prop) : Prop :=
  ∃ dec : ℕ → Bool, C.ComputablePred1 dec ∧
    ∀ T : LossTable, dec (encodeLossTable T) = true ↔ P T

/-- Computable decider on encoded `MetricLossTable`s. -/
def ComputableOnMetricTable (C : ComputableModel) (P : MetricLossTable → Prop) : Prop :=
  ∃ dec : ℕ → Bool, C.ComputablePred1 dec ∧
    ∀ T : MetricLossTable, dec (encodeMetricTable T) = true ↔ P T

/-- External premise `S` (Bowen–Chapman–Vidick II, Thm 2.31) with uniform gap `gap : ℚ`. -/
structure BCVIIPromise (C : ComputableModel) where
  compile : ℕ → PermTest
  compile_comp : C.ComputableEncodePermTest compile
  gap : ℚ
  gap_bounds : 0 < gap ∧ gap ≤ 1
  yes_perfect :
    ∀ e, C.Halts e → ∃ M : FinitePermModel (compile e), acceptanceFrac (compile e) M = 1
  no_sound : ∀ e, ¬ C.Halts e → testValue (compile e) ≤ 1 - (gap : ℝ)

end ComputabilityAndPromise

end UMT2
