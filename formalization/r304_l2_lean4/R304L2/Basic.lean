/-
Copyright (c) 2026 R304-L2 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R304-L2 Formalization Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Shared Mathematical Foundation (`R304L2/Basic.lean`)

Core primitives, information-theoretic inequalities, dual-bank crossover parameter
existence and verified rational enclosures, 4-KL slack archive identities, adaptive
query tree depth/cost primitives, and interval arithmetic boxes for the Lean 4.36.0 +
Mathlib4 formalization of the `R304-L2` monograph (Rev 6).

All theorems depend solely on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`
(or empty set), with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.
-/

@[expose] public section

namespace R304L2.Basic

open scoped BigOperators

/-! ## Section 1: Binary Information, Finite Probability & Hamming Primitives -/

/-- Natural-log binary entropy `h(x) = -x ln x - (1 - x) ln(1 - x)`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Natural-log binary cross-entropy `CE(p || a) = -p ln a - (1 - p) ln(1 - a)`. -/
noncomputable def binCrossEnt (p a : ℝ) : ℝ :=
  -p * Real.log a - (1 - p) * Real.log (1 - a)

/-- Derivative of binary entropy `h'(a) = ln((1 - a) / a)`. -/
noncomputable def binEntDeriv (a : ℝ) : ℝ :=
  Real.log ((1 - a) / a)

/-- Binary Kullback-Leibler divergence `D(p || q) = p ln(p/q) + (1-p) ln((1-p)/(1-q))`. -/
noncomputable def binKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- Scalar logarithmic Bregman divergence `d(u, v) = u ln(u / v) - u + v`. -/
noncomputable def bregmanDiv (u v : ℝ) : ℝ :=
  u * Real.log (u / v) - u + v

/-- Positive part `x_+ = max 0 x`. -/
def posPart (x : ℝ) : ℝ :=
  max 0 x

/-- Positive-part logarithm `ln_+ x = max 0 (ln x)`. -/
noncomputable def posLog (x : ℝ) : ℝ :=
  max 0 (Real.log x)

/-- Finite discrete KL divergence `∑ i ∈ S, p i * ln(p i / q i)`. -/
noncomputable def finiteKL {ι : Type*} (S : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ i ∈ S, p i * Real.log (p i / q i)

/-- Finite probability distribution on a finite type `α`. -/
structure FinDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  sum_one : ∑ x : α, prob x = 1

/-- Finite expectation `E_μ[f] = ∑ x, μ(x) f(x)`. -/
def finExpect {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, μ.prob x * f x

/-- Finite variance `Var_μ(f) = ∑ x, μ(x) (f(x) - E_μ[f])^2`. -/
def finVar {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, μ.prob x * (f x - finExpect μ f) ^ 2

theorem finVar_nonneg {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) :
    0 ≤ finVar μ f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (μ.nonneg x) (sq_nonneg _))

theorem finVar_eq_half_replica_diff {α : Type*} [Fintype α] (μ : FinDist α) (f : α → ℝ) :
    finVar μ f = (1 / 2 : ℝ) * ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (f x - f y) ^ 2 := by
  set m : ℝ := finExpect μ f
  have hzero : ∑ z : α, μ.prob z * (f z - m) = 0 := by
    have h1 : ∀ z : α, μ.prob z * (f z - m) = μ.prob z * f z - μ.prob z * m := by
      intro z; ring
    rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_sub_distrib, ← Finset.sum_mul,
      μ.sum_one, one_mul]
    change finExpect μ f - m = 0
    ring
  have hdouble :
      ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (f x - f y) ^ 2 = 2 * finVar μ f := by
    have hterm : ∀ x y : α,
        μ.prob x * μ.prob y * (f x - f y) ^ 2 =
          μ.prob y * (μ.prob x * (f x - m) ^ 2) +
            μ.prob x * (μ.prob y * (f y - m) ^ 2) -
            2 * (μ.prob x * (f x - m)) * (μ.prob y * (f y - m)) := by
      intro x y; ring
    have hinner : ∀ x : α,
        (∑ y : α, μ.prob x * μ.prob y * (f x - f y) ^ 2) =
          μ.prob x * (f x - m) ^ 2 + μ.prob x * finVar μ f := by
      intro x
      calc
        ∑ y : α, μ.prob x * μ.prob y * (f x - f y) ^ 2
            = ∑ y : α,
                (μ.prob y * (μ.prob x * (f x - m) ^ 2) +
                  μ.prob x * (μ.prob y * (f y - m) ^ 2) -
                  2 * (μ.prob x * (f x - m)) * (μ.prob y * (f y - m))) :=
              Finset.sum_congr rfl (fun y _ => hterm x y)
        _ = (∑ y : α, μ.prob y * (μ.prob x * (f x - m) ^ 2)) +
              (∑ y : α, μ.prob x * (μ.prob y * (f y - m) ^ 2)) -
              (∑ y : α, 2 * (μ.prob x * (f x - m)) * (μ.prob y * (f y - m))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (∑ y : α, μ.prob y) * (μ.prob x * (f x - m) ^ 2) +
              μ.prob x * finVar μ f -
              2 * (μ.prob x * (f x - m)) * (∑ y : α, μ.prob y * (f y - m)) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            have hmul3 :
                (∑ y : α, 2 * (μ.prob x * (f x - m)) * (μ.prob y * (f y - m))) =
                  2 * (μ.prob x * (f x - m)) * (∑ y : α, μ.prob y * (f y - m)) := by
              rw [← Finset.mul_sum]
            rw [hmul3]
            rfl
        _ = μ.prob x * (f x - m) ^ 2 + μ.prob x * finVar μ f := by
            rw [μ.sum_one, one_mul, hzero, mul_zero, sub_zero]
    calc
      ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (f x - f y) ^ 2
          = ∑ x : α, (μ.prob x * (f x - m) ^ 2 + μ.prob x * finVar μ f) :=
            Finset.sum_congr rfl (fun x _ => hinner x)
      _ = (∑ x : α, μ.prob x * (f x - m) ^ 2) + ∑ x : α, μ.prob x * finVar μ f :=
            Finset.sum_add_distrib
      _ = finVar μ f + (∑ x : α, μ.prob x) * finVar μ f := by
            rw [← Finset.sum_mul]
            rfl
      _ = 2 * finVar μ f := by
            rw [μ.sum_one, one_mul]
            ring
  rw [hdouble]
  ring

/-- Real-valued `{0, 1}` indicator of a decidable proposition. -/
def boolIndicator (P : Prop) [Decidable P] : ℝ :=
  if P then 1 else 0

/-- Single-coordinate flip on `Fin n → Bool`. -/
def bitFlip {n : ℕ} (x : Fin n → Bool) (e : Fin n) : Fin n → Bool :=
  fun i => if i = e then !(x i) else x i

/-- Hamming distance between two binary words of length `n`. -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

/-- Self-contained recursive Pascal binomial coefficient. -/
def natChoose : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

lemma natChoose_zero_right (n : ℕ) : natChoose n 0 = 1 := by
  cases n <;> rfl

lemma natChoose_zero_succ (k : ℕ) : natChoose 0 (k + 1) = 0 :=
  rfl

lemma natChoose_succ_succ (n k : ℕ) :
    natChoose (n + 1) (k + 1) = natChoose n k + natChoose n (k + 1) :=
  rfl

lemma natChoose_one_right (n : ℕ) : natChoose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natChoose_succ_succ, natChoose_zero_right, ih]
    omega

lemma natChoose_eq_zero_of_lt {n k : ℕ} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
    rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [natChoose_succ_succ, ih (by omega), ih (by omega)]

lemma natChoose_self (n : ℕ) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [natChoose_succ_succ, ih, natChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

lemma natChoose_succ_ge (m k : ℕ) : natChoose m k ≤ natChoose (m + 1) k := by
  cases k with
  | zero => rw [natChoose_zero_right, natChoose_zero_right]
  | succ k =>
    rw [natChoose_succ_succ]
    exact Nat.le_add_left _ _

lemma natChoose_le_mono_left {m n k : ℕ} (h : m ≤ n) : natChoose m k ≤ natChoose n k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (natChoose_succ_ge _ k)

lemma natChoose_mul_succ (n k : ℕ) :
    (k + 1) * natChoose (n + 1) (k + 1) = (n + 1) * natChoose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [natChoose_succ_succ, natChoose_zero_succ, natChoose_zero_succ]
      ring
  | succ n ih =>
    cases k with
    | zero =>
      rw [natChoose_one_right, natChoose_zero_right]
      ring
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [natChoose_succ_succ (n + 1) (k + 1)]
      calc
        (k + 1 + 1) * (natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 2))
            = (k + 1) * natChoose (n + 1) (k + 1) + natChoose (n + 1) (k + 1) +
                (k + 2) * natChoose (n + 1) (k + 2) := by ring
        _ = (n + 1) * natChoose n k + natChoose (n + 1) (k + 1) +
              (n + 1) * natChoose n (k + 1) := by rw [h1, h2]
        _ = (n + 1) * (natChoose n k + natChoose n (k + 1)) + natChoose (n + 1) (k + 1) := by
            ring
        _ = (n + 1 + 1) * natChoose (n + 1) (k + 1) := by
            rw [← natChoose_succ_succ n k]
            ring

theorem natChoose_pos {n k : ℕ} (h : k ≤ n) : 0 < natChoose n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [natChoose_zero_right]
    exact Nat.one_pos
  | succ n ih =>
    cases k with
    | zero =>
      rw [natChoose_zero_right]
      exact Nat.one_pos
    | succ k =>
      rw [natChoose_succ_succ]
      exact Nat.add_pos_left (ih (Nat.le_of_succ_le_succ h)) _

theorem natChoose_symm {n k : ℕ} (h : k ≤ n) : natChoose n (n - k) = natChoose n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rfl
  | succ n ih =>
    cases k with
    | zero => rw [Nat.sub_zero, natChoose_self, natChoose_zero_right]
    | succ k =>
      rcases eq_or_lt_of_le h with h_eq | h_lt
      · obtain rfl : k = n := Nat.succ.inj h_eq
        rw [Nat.sub_self, natChoose_zero_right, natChoose_self]
      · have hkn : k + 1 ≤ n := Nat.le_of_lt_succ h_lt
        have hsub1 : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1, hsub2, natChoose_succ_succ, ← hsub2,
          ih (Nat.le_trans (Nat.le_succ k) hkn), ih hkn, natChoose_succ_succ, Nat.add_comm]

theorem natChoose_le_two_pow (n k : ℕ) : natChoose n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ _ =>
      rw [natChoose_zero_succ]
      exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero =>
      rw [natChoose_zero_right]
      exact Nat.one_le_two_pow
    | succ k =>
      rw [natChoose_succ_succ, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih k) (ih (k + 1))

theorem pow_le_natChoose (r : ℕ) : 16 ^ r ≤ natChoose (16 * r) r := by
  induction r with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_zero, natChoose_zero_right]
  | succ r ih =>
    have hmul := natChoose_mul_succ (16 * r + 15) r
    have h16 : 16 * r + 15 + 1 = 16 * (r + 1) := by ring
    rw [h16] at hmul
    have hmono : natChoose (16 * r) r ≤ natChoose (16 * r + 15) r :=
      natChoose_le_mono_left (by omega)
    have hstep : (r + 1) * 16 ^ (r + 1) ≤ (r + 1) * natChoose (16 * (r + 1)) (r + 1) := by
      calc
        (r + 1) * 16 ^ (r + 1) = (r + 1) * 16 * 16 ^ r := by
          rw [Nat.pow_succ]
          ring
        _ ≤ (r + 1) * 16 * natChoose (16 * r) r :=
          Nat.mul_le_mul_left _ ih
        _ ≤ (r + 1) * 16 * natChoose (16 * r + 15) r :=
          Nat.mul_le_mul_left _ hmono
        _ = (16 * (r + 1)) * natChoose (16 * r + 15) r := by ring
        _ = (r + 1) * natChoose (16 * (r + 1)) (r + 1) := hmul.symm
    exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos r)

/-- Self-contained complex pair `(re, im)` for discrete phase-oscillatory bounds (`Ch09 KCO`). -/
structure ComplexPair where
  re : ℝ
  im : ℝ

def ComplexPair.add (z w : ComplexPair) : ComplexPair :=
  ⟨z.re + w.re, z.im + w.im⟩

def ComplexPair.mul (z w : ComplexPair) : ComplexPair :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def ComplexPair.conj (z : ComplexPair) : ComplexPair :=
  ⟨z.re, -z.im⟩

def ComplexPair.normSq (z : ComplexPair) : ℝ :=
  z.re ^ 2 + z.im ^ 2

theorem ComplexPair.normSq_mul (z w : ComplexPair) :
    (z.mul w).normSq = z.normSq * w.normSq := by
  unfold ComplexPair.mul ComplexPair.normSq
  ring

/-! ## Section 2: Core Analytic & Information-Theoretic Lemmas -/

theorem binCrossEnt_affine (p a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    binCrossEnt p a = binEnt a + binEntDeriv a * (p - a) := by
  unfold binCrossEnt binEnt binEntDeriv
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  rw [Real.log_div h1a.ne' ha0.ne']
  ring

theorem binEntDeriv_nonneg_of_le_half (a : ℝ) (ha0 : 0 < a) (ha_half : a ≤ 1 / 2) :
    0 ≤ binEntDeriv a := by
  unfold binEntDeriv
  apply Real.log_nonneg
  rw [one_le_div ha0]
  linarith

theorem pointwise_gibbs_sub (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p - q ≤ p * Real.log (p / q) := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · rw [zero_sub, zero_mul]
    linarith
  · have hq_ne : q ≠ 0 := fun h0 => absurd (hac h0) hp_pos.ne'
    have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq_ne)
    have hratio : 0 < q / p := div_pos hq_pos hp_pos
    have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos hratio
    have hmul : p * Real.log (q / p) ≤ p * (q / p - 1) :=
      mul_le_mul_of_nonneg_left hlog hp
    have hsimp : p * (q / p - 1) = q - p := by
      field_simp [hp_pos.ne']
    have hinv : Real.log (q / p) = -Real.log (p / q) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hmul
    linarith

theorem bregmanDiv_nonneg (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hac : v = 0 → u = 0) :
    0 ≤ bregmanDiv u v := by
  unfold bregmanDiv
  linarith [pointwise_gibbs_sub u v hu hv hac]

theorem binKL_nonneg (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ binKL p q := by
  unfold binKL
  have h1 : p - q ≤ p * Real.log (p / q) :=
    pointwise_gibbs_sub p q hp0 hq0.le (fun h => absurd h hq0.ne')
  have h2 : (1 - p) - (1 - q) ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) :=
    pointwise_gibbs_sub (1 - p) (1 - q) (sub_nonneg.mpr hp1) (sub_pos.mpr hq1).le
      (fun h => absurd h (sub_pos.mpr hq1).ne')
  linarith

lemma hellinger_sq_le_bregmanDiv (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ bregmanDiv u v := by
  unfold bregmanDiv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hv.le, zero_div, Real.log_zero,
      mul_zero, sub_zero, zero_add]
  · have ht : 0 < Real.sqrt (v / u) := Real.sqrt_pos.mpr (div_pos hv hu_pos)
    have hlog_t : Real.log (Real.sqrt (v / u)) ≤ Real.sqrt (v / u) - 1 :=
      Real.log_le_sub_one_of_pos ht
    have hlog_sq : Real.log (v / u) = 2 * Real.log (Real.sqrt (v / u)) := by
      rw [Real.log_sqrt (div_pos hv hu_pos).le]
      ring
    have hlog_inv : Real.log (u / v) = -Real.log (v / u) := by
      rw [← Real.log_inv, inv_div]
    have hmul_sqrt : u * Real.sqrt (v / u) = Real.sqrt u * Real.sqrt v := by
      have h2 : u ^ 2 * (v / u) = u * v := by field_simp [hu_pos.ne']
      calc
        u * Real.sqrt (v / u) = Real.sqrt (u ^ 2) * Real.sqrt (v / u) := by
          rw [Real.sqrt_sq hu]
        _ = Real.sqrt (u ^ 2 * (v / u)) := (Real.sqrt_mul (sq_nonneg u) (v / u)).symm
        _ = Real.sqrt (u * v) := by rw [h2]
        _ = Real.sqrt u * Real.sqrt v := Real.sqrt_mul hu v
    have hkl_ge : 2 * u - 2 * (Real.sqrt u * Real.sqrt v) ≤ u * Real.log (u / v) := by
      have h3 : 2 * (1 - Real.sqrt (v / u)) ≤ Real.log (u / v) := by
        rw [hlog_inv, hlog_sq]
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hu
      linarith [hmul_sqrt]
    have hsq_eq : (Real.sqrt u - Real.sqrt v) ^ 2 = u + v - 2 * (Real.sqrt u * Real.sqrt v) := by
      have hsq1 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
      have hsq2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
      nlinarith [hsq1, hsq2]
    linarith

theorem hellinger_sq_le_binKL (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (Real.sqrt p - Real.sqrt q) ^ 2 + (Real.sqrt (1 - p) - Real.sqrt (1 - q)) ^ 2 ≤ binKL p q := by
  have h1 := hellinger_sq_le_bregmanDiv p q hp0 hq0
  have h2 := hellinger_sq_le_bregmanDiv (1 - p) (1 - q) (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  unfold bregmanDiv at h1 h2
  unfold binKL
  linarith

lemma bregmanDiv_le_chi2 (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    bregmanDiv u v ≤ (u - v) ^ 2 / v := by
  unfold bregmanDiv
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_div, Real.log_zero, mul_zero, sub_zero, zero_add, zero_sub, neg_sq]
    rw [le_div_iff₀ hv]
    nlinarith
  · have hlog : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv)
    have hmul : u * Real.log (u / v) ≤ u * (u / v - 1) := mul_le_mul_of_nonneg_left hlog hu
    have hring : u * (u / v - 1) - u + v = (u - v) ^ 2 / v := by
      field_simp [hv.ne']
      ring
    linarith

theorem binKL_le_chi2 (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  have h1 := bregmanDiv_le_chi2 p q hp0 hq0
  have h2 := bregmanDiv_le_chi2 (1 - p) (1 - q) (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  unfold bregmanDiv at h1 h2
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hsum : (p - q) ^ 2 / q + ((1 - p) - (1 - q)) ^ 2 / (1 - q) =
      (p - q) ^ 2 / (q * (1 - q)) := by
    field_simp [hq0.ne', h1q.ne']
    ring
  unfold binKL
  linarith

theorem kl_nonneg_finite {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (hac : ∀ i ∈ S, q i = 0 → p i = 0)
    (hmass : ∑ i ∈ S, p i = ∑ i ∈ S, q i) :
    0 ≤ finiteKL S p q := by
  unfold finiteKL
  have hterm : ∀ i ∈ S, p i - q i ≤ p i * Real.log (p i / q i) :=
    fun i hi => pointwise_gibbs_sub (p i) (q i) (hp i hi) (hq i hi) (hac i hi)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, hmass, sub_self] at hsum
  exact hsum

theorem data_processing_ineq_finite {Z W : Type*} [DecidableEq W]
    (S : Finset Z) (T : Finset W) (phi : Z → W)
    (hmap : ∀ z ∈ S, phi z ∈ T)
    (p q : Z → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z)
    (hq : ∀ z ∈ S, 0 ≤ q z)
    (hac : ∀ z ∈ S, q z = 0 → p z = 0) :
    let p' := fun w : W => ∑ z ∈ S with phi z = w, p z
    let q' := fun w : W => ∑ z ∈ S with phi z = w, q z
    finiteKL T p' q' ≤ finiteKL S p q := by
  dsimp only
  classical
  unfold finiteKL
  set p' := fun w : W => ∑ z ∈ S with phi z = w, p z
  set q' := fun w : W => ∑ z ∈ S with phi z = w, q z
  have hp'_nonneg : ∀ w, 0 ≤ p' w := fun w =>
    Finset.sum_nonneg (fun z hz => hp z (Finset.mem_filter.mp hz).1)
  have hq'_nonneg : ∀ w, 0 ≤ q' w := fun w =>
    Finset.sum_nonneg (fun z hz => hq z (Finset.mem_filter.mp hz).1)
  have hfiber : ∀ w ∈ T,
      p' w * Real.log (p' w / q' w) ≤
        ∑ z ∈ S with phi z = w, p z * Real.log (p z / q z) := by
    intro w _hw
    rcases eq_or_lt_of_le (hp'_nonneg w) with hp0 | hp_pos
    · have hp_zero : ∀ z ∈ S.filter (fun z => phi z = w), p z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun z hz => hp z (Finset.mem_filter.mp hz).1)).mp hp0.symm
      have hrhs : ∑ z ∈ S with phi z = w, p z * Real.log (p z / q z) = 0 :=
        Finset.sum_eq_zero (fun z hz => by rw [hp_zero z hz, zero_mul])
      rw [← hp0, zero_mul, hrhs]
    · have hq_pos : 0 < q' w := by
        by_contra hle
        have hq0 : q' w = 0 := le_antisymm (le_of_not_gt hle) (hq'_nonneg w)
        have hq_zero : ∀ z ∈ S.filter (fun z => phi z = w), q z = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun z hz => hq z (Finset.mem_filter.mp hz).1)).mp hq0
        have hp_zero : p' w = 0 := Finset.sum_eq_zero (fun z hz =>
          hac z (Finset.mem_filter.mp hz).1 (hq_zero z hz))
        linarith
      have hterm : ∀ z ∈ S.filter (fun z => phi z = w),
          p z * Real.log (p' w / q' w) + (p z - (p' w / q' w) * q z) ≤
            p z * Real.log (p z / q z) := by
        intro z hz
        have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
        have hpz : 0 ≤ p z := hp z hzS
        have hqz : 0 ≤ q z := hq z hzS
        rcases eq_or_lt_of_le hpz with hpz0 | hpz_pos
        · rw [← hpz0, zero_mul, zero_mul, zero_sub]
          have hnonneg : 0 ≤ (p' w / q' w) * q z :=
            mul_nonneg (div_nonneg hp_pos.le hq_pos.le) hqz
          linarith
        · have hqz_ne : q z ≠ 0 := fun h0 => absurd (hac z hzS h0) hpz_pos.ne'
          have hqz_pos : 0 < q z := lt_of_le_of_ne hqz (Ne.symm hqz_ne)
          have hscaled := pointwise_gibbs_sub (p z) (q z * (p' w / q' w)) hpz
            (mul_nonneg hqz (div_nonneg hp_pos.le hq_pos.le))
            (fun h => by
              rcases mul_eq_zero.mp h with hq0 | hratio0
              · exact hac z hzS hq0
              · have : p' w = 0 := (div_eq_zero_iff.mp hratio0).resolve_right hq_pos.ne'
                linarith)
          have hlog_eq : Real.log (p z / (q z * (p' w / q' w))) =
              Real.log (p z / q z) - Real.log (p' w / q' w) := by
            have hid : p z / (q z * (p' w / q' w)) = (p z / q z) / (p' w / q' w) := by
              field_simp [hqz_pos.ne', hq_pos.ne', hp_pos.ne']
            rw [hid, Real.log_div (div_pos hpz_pos hqz_pos).ne' (div_pos hp_pos hq_pos).ne']
          rw [hlog_eq, mul_sub] at hscaled
          linarith
      have hsum_terms := Finset.sum_le_sum hterm
      have hsum_left1 :
          ∑ z ∈ S with phi z = w, p z * Real.log (p' w / q' w) = p' w * Real.log (p' w / q' w) := by
        rw [← Finset.sum_mul]
      have hsum_left2 :
          ∑ z ∈ S with phi z = w, (p z - (p' w / q' w) * q z) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        change p' w - (p' w / q' w) * q' w = 0
        rw [div_mul_cancel₀ _ hq_pos.ne', sub_self]
      rw [Finset.sum_add_distrib, hsum_left1, hsum_left2, add_zero] at hsum_terms
      exact hsum_terms
  calc
    ∑ w ∈ T, p' w * Real.log (p' w / q' w)
        ≤ ∑ w ∈ T, ∑ z ∈ S with phi z = w, p z * Real.log (p z / q z) :=
          Finset.sum_le_sum hfiber
    _ = ∑ z ∈ S, p z * Real.log (p z / q z) :=
          Finset.sum_fiberwise_of_maps_to (fun z hz => hmap z hz)
            (fun z => p z * Real.log (p z / q z))

theorem donsker_varadhan_finite {ι : Type*} (S : Finset ι) (p q f : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i)
    (hq : ∀ i ∈ S, 0 ≤ q i)
    (hac : ∀ i ∈ S, q i = 0 → p i = 0)
    (hp_sum : ∑ i ∈ S, p i = 1)
    (hZ_pos : 0 < ∑ i ∈ S, q i * Real.exp (f i)) :
    ∑ i ∈ S, p i * f i ≤
      finiteKL S p q + Real.log (∑ i ∈ S, q i * Real.exp (f i)) := by
  unfold finiteKL
  set Z := ∑ i ∈ S, q i * Real.exp (f i)
  let qTilt : ι → ℝ := fun i => q i * Real.exp (f i) / Z
  have hqTilt_nonneg : ∀ i ∈ S, 0 ≤ qTilt i := fun i hi =>
    div_nonneg (mul_nonneg (hq i hi) (Real.exp_nonneg _)) hZ_pos.le
  have hqTilt_ac : ∀ i ∈ S, qTilt i = 0 → p i = 0 := by
    intro i hi h0
    have hnum : q i * Real.exp (f i) = 0 := (div_eq_zero_iff.mp h0).resolve_right hZ_pos.ne'
    have hqi : q i = 0 := (mul_eq_zero.mp hnum).resolve_right (Real.exp_pos (f i)).ne'
    exact hac i hi hqi
  have hqTilt_mass : ∑ i ∈ S, p i = ∑ i ∈ S, qTilt i := by
    rw [hp_sum]
    dsimp [qTilt]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self hZ_pos.ne']
  have hkl_nn : 0 ≤ finiteKL S p qTilt :=
    kl_nonneg_finite S p qTilt hp hqTilt_nonneg hqTilt_ac hqTilt_mass
  unfold finiteKL at hkl_nn
  have hident : ∑ i ∈ S, p i * Real.log (p i / qTilt i) =
      (∑ i ∈ S, p i * Real.log (p i / q i)) + Real.log Z - ∑ i ∈ S, p i * f i := by
    have hterm : ∀ i ∈ S,
        p i * Real.log (p i / qTilt i) =
          p i * Real.log (p i / q i) + p i * Real.log Z - p i * f i := by
      intro i hi
      rcases eq_or_lt_of_le (hp i hi) with hp0 | hp_pos
      · rw [← hp0]
        simp only [zero_mul, add_zero, sub_zero]
      · have hqi_ne : q i ≠ 0 := fun h0 => absurd (hac i hi h0) hp_pos.ne'
        have hqi_pos : 0 < q i := lt_of_le_of_ne (hq i hi) (Ne.symm hqi_ne)
        have hratio : p i / qTilt i = (p i / q i) * Z / Real.exp (f i) := by
          dsimp [qTilt]
          field_simp [hqi_pos.ne', hZ_pos.ne', (Real.exp_pos (f i)).ne']
        rw [hratio,
          Real.log_div (mul_pos (div_pos hp_pos hqi_pos) hZ_pos).ne' (Real.exp_pos (f i)).ne',
          Real.log_mul (div_pos hp_pos hqi_pos).ne' hZ_pos.ne', Real.log_exp]
        ring
    calc
      ∑ i ∈ S, p i * Real.log (p i / qTilt i)
          = ∑ i ∈ S, (p i * Real.log (p i / q i) + p i * Real.log Z - p i * f i) :=
            Finset.sum_congr rfl hterm
      _ = (∑ i ∈ S, p i * Real.log (p i / q i)) + (∑ i ∈ S, p i * Real.log Z) -
            (∑ i ∈ S, p i * f i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ S, p i * Real.log (p i / q i)) + Real.log Z - ∑ i ∈ S, p i * f i := by
          rw [← Finset.sum_mul, hp_sum, one_mul]
  linarith

/-! ## Section 3: Verified Rational Bounds for `Real.log 2` and `DualBankParams` -/

lemma sum_range_7_div_factorial (u : ℝ) :
    (∑ m ∈ Finset.range 7, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6]
  norm_num

lemma sum_range_8_div_factorial (u : ℝ) :
    (∑ m ∈ Finset.range 8, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 5040 := by
  rw [Finset.sum_range_succ, sum_range_7_div_factorial]
  have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hf7 : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, hf6]
  rw [hf7]
  norm_num

lemma exp_bounds_8 {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 5040) -
        |u| ^ 8 * ((9 : ℝ) / 322560) ≤ Real.exp u ∧
      Real.exp u ≤
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 5040) +
          |u| ^ 8 * ((9 : ℝ) / 322560) := by
  have hb := Real.exp_bound hu (by decide : 0 < 8)
  rw [sum_range_8_div_factorial] at hb
  have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hf7 : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, hf6]
  have hf8 : Nat.factorial 8 = 40320 := by rw [Nat.factorial_succ, hf7]
  have hsucc8 : Nat.succ 8 = 9 := rfl
  rw [hsucc8, hf8] at hb
  have hnum : ((9 : ℕ) : ℝ) / (((40320 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) = (9 : ℝ) / 322560 := by
    norm_num
  rw [hnum] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

lemma exp_bounds_7 {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) -
        |u| ^ 7 * ((8 : ℝ) / 35280) ≤ Real.exp u ∧
      Real.exp u ≤
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720) +
          |u| ^ 7 * ((8 : ℝ) / 35280) := by
  have hb := Real.exp_bound hu (by decide : 0 < 7)
  rw [sum_range_7_div_factorial] at hb
  have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hf7 : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, hf6]
  have hsucc7 : Nat.succ 7 = 8 := rfl
  rw [hsucc7, hf7] at hb
  have hnum : ((8 : ℕ) : ℝ) / (((5040 : ℕ) : ℝ) * ((7 : ℕ) : ℝ)) = (8 : ℝ) / 35280 := by
    norm_num
  rw [hnum] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

/-- High-precision enclosure `0.693147180 < ln 2 < 0.693147181`
from `Real.exp_bound` + `exp(x/16)^16`. -/
theorem ln2_bounds_fine :
    ((693147180 : ℝ) / 1000000000 < Real.log 2) ∧ (Real.log 2 < (693147181 : ℝ) / 1000000000) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlo : (693147180 : ℝ) / 1000000000 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt h2pos]
    set u : ℝ := (693147180 : ℝ) / 16000000000
    have hu_abs : |u| ≤ 1 := by
      dsimp [u]
      norm_num
    have hexp_u : Real.exp u < (326335557 : ℝ) / 312500000 := by
      have hub := (exp_bounds_8 hu_abs).2
      have hrat :
          (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
            u ^ 7 / 5040) + |u| ^ 8 * ((9 : ℝ) / 322560) < (326335557 : ℝ) / 312500000 := by
        dsimp [u]
        norm_num
      linarith
    have hpow2 : Real.exp u ^ 2 < (109050773261 : ℝ) / 100000000000 := by
      have h1 : Real.exp u ^ 2 < ((326335557 : ℝ) / 312500000) ^ 2 :=
        pow_lt_pow_left₀ hexp_u (Real.exp_pos u).le two_ne_zero
      have h2 : ((326335557 : ℝ) / 312500000) ^ 2 < (109050773261 : ℝ) / 100000000000 := by
        norm_num
      exact lt_trans h1 h2
    have hpow4 : (Real.exp u ^ 2) ^ 2 < (118920711489 : ℝ) / 100000000000 := by
      have h1 : (Real.exp u ^ 2) ^ 2 < ((109050773261 : ℝ) / 100000000000) ^ 2 :=
        pow_lt_pow_left₀ hpow2 (sq_nonneg (Real.exp u)) two_ne_zero
      have h2 : ((109050773261 : ℝ) / 100000000000) ^ 2 < (118920711489 : ℝ) / 100000000000 := by
        norm_num
      exact lt_trans h1 h2
    have hpow8 : ((Real.exp u ^ 2) ^ 2) ^ 2 < (141421356211 : ℝ) / 100000000000 := by
      have h1 : ((Real.exp u ^ 2) ^ 2) ^ 2 < ((118920711489 : ℝ) / 100000000000) ^ 2 :=
        pow_lt_pow_left₀ hpow4 (sq_nonneg (Real.exp u ^ 2)) two_ne_zero
      have h2 : ((118920711489 : ℝ) / 100000000000) ^ 2 < (141421356211 : ℝ) / 100000000000 := by
        norm_num
      exact lt_trans h1 h2
    have hpow16 : (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 < 2 := by
      have h1 : (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 < ((141421356211 : ℝ) / 100000000000) ^ 2 :=
        pow_lt_pow_left₀ hpow8 (sq_nonneg ((Real.exp u ^ 2) ^ 2)) two_ne_zero
      have h2 : ((141421356211 : ℝ) / 100000000000) ^ 2 < (2 : ℝ) := by norm_num
      exact lt_trans h1 h2
    have hexp_mul : Real.exp ((693147180 : ℝ) / 1000000000) = (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 := by
      have hmul : (693147180 : ℝ) / 1000000000 = ((16 : ℕ) : ℝ) * u := by
        dsimp [u]
        norm_num
      rw [hmul, Real.exp_nat_mul]
      ring
    rw [hexp_mul]
    exact hpow16
  have hhi : Real.log 2 < (693147181 : ℝ) / 1000000000 := by
    rw [Real.log_lt_iff_lt_exp h2pos]
    set v : ℝ := (693147181 : ℝ) / 16000000000
    have hv_abs : |v| ≤ 1 := by
      dsimp [v]
      norm_num
    have hexp_v : (20885475649 : ℝ) / 20000000000 < Real.exp v := by
      have hlb := (exp_bounds_8 hv_abs).1
      have hrat :
          (20885475649 : ℝ) / 20000000000 <
            (1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 +
              v ^ 7 / 5040) - |v| ^ 8 * ((9 : ℝ) / 322560) := by
        dsimp [v]
        norm_num
      linarith
    have hpow2 : (109050773271 : ℝ) / 100000000000 < Real.exp v ^ 2 := by
      have h1 : ((20885475649 : ℝ) / 20000000000) ^ 2 < Real.exp v ^ 2 :=
        pow_lt_pow_left₀ hexp_v (by norm_num) two_ne_zero
      have h2 : (109050773271 : ℝ) / 100000000000 < ((20885475649 : ℝ) / 20000000000) ^ 2 := by
        norm_num
      exact lt_trans h2 h1
    have hpow4 : (11892071151 : ℝ) / 10000000000 < (Real.exp v ^ 2) ^ 2 := by
      have h1 : ((109050773271 : ℝ) / 100000000000) ^ 2 < (Real.exp v ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hpow2 (by norm_num) two_ne_zero
      have h2 : (11892071151 : ℝ) / 10000000000 < ((109050773271 : ℝ) / 100000000000) ^ 2 := by
        norm_num
      exact lt_trans h2 h1
    have hpow8 : (7071067813 : ℝ) / 5000000000 < ((Real.exp v ^ 2) ^ 2) ^ 2 := by
      have h1 : ((11892071151 : ℝ) / 10000000000) ^ 2 < ((Real.exp v ^ 2) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hpow4 (by norm_num) two_ne_zero
      have h2 : (7071067813 : ℝ) / 5000000000 < ((11892071151 : ℝ) / 10000000000) ^ 2 := by
        norm_num
      exact lt_trans h2 h1
    have hpow16 : (2 : ℝ) < (((Real.exp v ^ 2) ^ 2) ^ 2) ^ 2 := by
      have h1 : ((7071067813 : ℝ) / 5000000000) ^ 2 < (((Real.exp v ^ 2) ^ 2) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hpow8 (by norm_num) two_ne_zero
      have h2 : (2 : ℝ) < ((7071067813 : ℝ) / 5000000000) ^ 2 := by norm_num
      exact lt_trans h2 h1
    have hexp_mul : Real.exp ((693147181 : ℝ) / 1000000000) = (((Real.exp v ^ 2) ^ 2) ^ 2) ^ 2 := by
      have hmul : (693147181 : ℝ) / 1000000000 = ((16 : ℕ) : ℝ) * v := by
        dsimp [v]
        norm_num
      rw [hmul, Real.exp_nat_mul]
      ring
    rw [hexp_mul]
    exact hpow16
  exact ⟨hlo, hhi⟩

/-- Standard 7-digit enclosure `0.6931471 < Real.log 2 < 0.6931472`. -/
theorem ln2_bounds :
    ((6931471 : ℝ) / 10000000 < Real.log 2) ∧ (Real.log 2 < (6931472 : ℝ) / 10000000) := by
  obtain ⟨h1, h2⟩ := ln2_bounds_fine
  exact ⟨by linarith, by linarith⟩

lemma log_bounds_of_exp_approx7 (r lo hi : ℝ) (hr : 0 < r)
    (hlo_abs : |lo| ≤ 1) (hhi_abs : |hi| ≤ 1)
    (hlo_lt : (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6 + lo ^ 4 / 24 + lo ^ 5 / 120 + lo ^ 6 / 720) +
      |lo| ^ 7 * ((8 : ℝ) / 35280) < r)
    (hhi_gt : r < (1 + hi + hi ^ 2 / 2 + hi ^ 3 / 6 + hi ^ 4 / 24 + hi ^ 5 / 120 + hi ^ 6 / 720) -
      |hi| ^ 7 * ((8 : ℝ) / 35280)) :
    lo < Real.log r ∧ Real.log r < hi := by
  have hlo_exp : Real.exp lo < r := lt_of_le_of_lt (exp_bounds_7 hlo_abs).2 hlo_lt
  have hhi_exp : r < Real.exp hi := lt_of_lt_of_le hhi_gt (exp_bounds_7 hhi_abs).1
  exact ⟨(Real.lt_log_iff_exp_lt hr).mpr hlo_exp, (Real.log_lt_iff_lt_exp hr).mpr hhi_exp⟩

lemma binEnt_bounds_of_scaled (x : ℝ) (k : ℕ) (hx0 : 0 < x) (hx1 : x < 1)
    (s1_lo s1_hi s2_lo s2_hi lo hi : ℝ)
    (hs1 : s1_lo < Real.log (x * (2 : ℝ) ^ k) ∧ Real.log (x * (2 : ℝ) ^ k) < s1_hi)
    (hs2 : s2_lo < Real.log (1 - x) ∧ Real.log (1 - x) < s2_hi)
    (hlo : lo ≤ -x * (s1_hi - (k : ℝ) * ((6931471 : ℝ) / 10000000)) - (1 - x) * s2_hi)
    (hhi : -x * (s1_lo - (k : ℝ) * ((6931472 : ℝ) / 10000000)) - (1 - x) * s2_lo ≤ hi) :
    lo < binEnt x ∧ binEnt x < hi := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog_x : Real.log x = Real.log (x * (2 : ℝ) ^ k) - (k : ℝ) * Real.log 2 := by
    rw [Real.log_mul hx0.ne' hpow_pos.ne', Real.log_pow]
    ring
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlogx_lo : s1_lo - (k : ℝ) * ((6931472 : ℝ) / 10000000) < Real.log x := by
    rw [hlog_x]
    nlinarith [hs1.1, hln2_hi, hk_nn]
  have hlogx_hi : Real.log x < s1_hi - (k : ℝ) * ((6931471 : ℝ) / 10000000) := by
    rw [hlog_x]
    nlinarith [hs1.2, hln2_lo, hk_nn]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  unfold binEnt
  have hent_gt : -x * (s1_hi - (k : ℝ) * ((6931471 : ℝ) / 10000000)) - (1 - x) * s2_hi <
      -x * Real.log x - (1 - x) * Real.log (1 - x) := by
    nlinarith [hx0, h1x, hlogx_hi, hs2.2]
  have hent_lt : -x * Real.log x - (1 - x) * Real.log (1 - x) <
      -x * (s1_lo - (k : ℝ) * ((6931472 : ℝ) / 10000000)) - (1 - x) * s2_lo := by
    nlinarith [hx0, h1x, hlogx_lo, hs2.1]
  exact ⟨lt_of_le_of_lt hlo hent_gt, lt_of_lt_of_le hent_lt hhi⟩

lemma binEnt_d_lo_lt : binEnt ((110025 : ℝ) / 1000000) < (1 / 2 : ℝ) * Real.log 2 := by
  have hb := binEnt_bounds_of_scaled ((110025 : ℝ) / 1000000) 3 (by norm_num) (by norm_num)
    (-15951 / 125000) (-25521 / 200000) (-116563 / 1000000) (-1457 / 12500)
    (346565 / 1000000) (346569 / 1000000)
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hln2 := ln2_bounds.1
  linarith [hb.2]

lemma binEnt_d_hi_gt : (1 / 2 : ℝ) * Real.log 2 < binEnt ((110030 : ℝ) / 1000000) := by
  have hb := binEnt_bounds_of_scaled ((110030 : ℝ) / 1000000) 3 (by norm_num) (by norm_num)
    (-63781 / 500000) (-127559 / 1000000) (-116569 / 1000000) (-58283 / 500000)
    (3465764 / 10000000) (346580 / 1000000)
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hln2 := ln2_bounds.2
  linarith [hb.1]

lemma binEnt_ab_lo_lt :
    binEnt ((172406 : ℝ) / 1000000) + binEnt ((62376 : ℝ) / 1000000) < Real.log 2 := by
  have ha := binEnt_bounds_of_scaled ((172406 : ℝ) / 1000000) 3 (by norm_num) (by norm_num)
    (321537 / 1000000) (16077 / 50000) (-94617 / 500000) (-189231 / 1000000)
    (459679 / 1000000) (459683 / 1000000)
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hb := binEnt_bounds_of_scaled ((62376 : ℝ) / 1000000) 4 (by norm_num) (by norm_num)
    (-1987 / 1000000) (-31 / 15625) (-8051 / 125000) (-12881 / 200000)
    (233454 / 1000000) (233458 / 1000000)
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hln2 := ln2_bounds.1
  linarith [ha.2, hb.2]

lemma binEnt_ab_hi_gt :
    Real.log 2 < binEnt ((172409 : ℝ) / 1000000) + binEnt ((62384 : ℝ) / 1000000) := by
  have ha := binEnt_bounds_of_scaled ((172409 : ℝ) / 1000000) 3 (by norm_num) (by norm_num)
    (160777 / 500000) (321557 / 1000000) (-94619 / 500000) (-37847 / 200000)
    (459684 / 1000000) (459688 / 1000000)
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hb := binEnt_bounds_of_scaled ((62384 : ℝ) / 1000000) 4 (by norm_num) (by norm_num)
    (-1859 / 1000000) (-29 / 15625) (-2013 / 31250) (-64413 / 1000000)
    (233475 / 1000000) (233479 / 1000000)
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (log_bounds_of_exp_approx7 _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have hln2 := ln2_bounds.2
  linarith [ha.1, hb.1]

lemma continuousOn_binEnt_Icc {x y : ℝ} (hx : 0 < x) (hy : y < 1) :
    ContinuousOn binEnt (Set.Icc x y) := by
  unfold binEnt
  have h1 : ContinuousOn (fun t : ℝ => -t * Real.log t) (Set.Icc x y) := by
    refine ContinuousOn.mul continuousOn_id.neg ?_
    exact Real.continuousOn_log.mono (fun t ht => (lt_of_lt_of_le hx ht.1).ne')
  have h2 : ContinuousOn (fun t : ℝ => (1 - t) * Real.log (1 - t)) (Set.Icc x y) := by
    refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_
    exact (continuousOn_const.sub continuousOn_id).log
      (fun t ht => (sub_pos.mpr (lt_of_le_of_lt ht.2 hy)).ne')
  exact h1.sub h2

lemma binEnt_lt_binEnt_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1 / 2) :
    binEnt x < binEnt y := by
  have hy0 : 0 < y := lt_trans hx hxy
  have hy1 : y < 1 := lt_of_le_of_lt hy (by norm_num)
  have hx1 : x < 1 := lt_trans hxy hy1
  have hid : binCrossEnt x y = binEnt x + binKL x y := by
    unfold binCrossEnt binEnt binKL
    rw [Real.log_div hx.ne' hy0.ne', Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hy1).ne']
    ring
  have haff := binCrossEnt_affine x y hy0 hy1
  have hderiv : 0 ≤ binEntDeriv y := binEntDeriv_nonneg_of_le_half y hy0 hy
  have hhell := hellinger_sq_le_binKL x y hx.le hx1.le hy0 hy1
  have hsq_pos : 0 < (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have hne : Real.sqrt x - Real.sqrt y ≠ 0 := by
      intro h0
      have hsqeq : Real.sqrt x ^ 2 = Real.sqrt y ^ 2 := by
        have heq : Real.sqrt x = Real.sqrt y := sub_eq_zero.mp h0
        rw [heq]
      rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy0.le] at hsqeq
      linarith
    exact sq_pos_of_ne_zero hne
  have hkl_pos : 0 < binKL x y := by
    have hnn : 0 ≤ (Real.sqrt (1 - x) - Real.sqrt (1 - y)) ^ 2 := sq_nonneg _
    linarith
  have hdiff_eq : binEnt y - binEnt x = binKL x y + binEntDeriv y * (y - x) := by linarith
  have hmul_nn : 0 ≤ binEntDeriv y * (y - x) := mul_nonneg hderiv (sub_nonneg.mpr hxy.le)
  linarith

lemma binEnt_le_binEnt_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (binEnt_lt_binEnt_of_lt hx hlt hy).le

/-! ## Section 4: Dual-Bank Crossover Parameters (`DualBankParams`) -/

/-- Canonical R304-L2 dual-bank crossover parameters `(a, b, d)` satisfying `a = b + d`,
`h(d) = (1/2) ln 2`, `h(a) + h(b) = ln 2`, and `0 < b < d < a < 1/2`. -/
structure DualBankParams where
  a : ℝ
  b : ℝ
  d : ℝ
  hb_pos : 0 < b
  hb_lt_d : b < d
  hd_lt_a : d < a
  ha_lt_half : a < 1 / 2
  ha_eq : a = b + d
  hd_ent : binEnt d = (1 / 2) * Real.log 2
  hab_ent : binEnt a + binEnt b = Real.log 2

/-- Slope `A = h'(a) = ln((1 - a) / a)`. -/
noncomputable def A (p : DualBankParams) : ℝ :=
  binEntDeriv p.a

/-- Slope `B = h'(b) = ln((1 - b) / b)`. -/
noncomputable def B (p : DualBankParams) : ℝ :=
  binEntDeriv p.b

/-- Combined slope `Λ = A + B`. -/
noncomputable def Lambda (p : DualBankParams) : ℝ :=
  A p + B p

/-- Contraction span `c_b = 1 - 2 b`. -/
def c_b (p : DualBankParams) : ℝ :=
  1 - 2 * p.b

/-- Calibration ratio `θ = (a - b) / c_b`. -/
noncomputable def theta (p : DualBankParams) : ℝ :=
  (p.a - p.b) / c_b p

/-- Canonical 1-read baseline error `e_* = 2 b (1 - a)`. -/
def eStar (p : DualBankParams) : ℝ :=
  2 * p.b * (1 - p.a)

/-- Strict 1-read gap `δ_* = e_* - b = b (1 - 2 a)`. -/
def deltaStar (p : DualBankParams) : ℝ :=
  eStar p - p.b

/-- Leading-order cost denominator `z_τ = A ε + B min(ε, τ)`. -/
noncomputable def zTau (p : DualBankParams) (eps tau : ℝ) : ℝ :=
  A p * eps + B p * min eps tau

/-- Contraction constant `R = c_b^2 θ (1 - θ) / (a (1 - a))`. -/
noncomputable def contractionR (p : DualBankParams) : ℝ :=
  (c_b p) ^ 2 * theta p * (1 - theta p) / (p.a * (1 - p.a))

theorem exists_dualBankParams : Nonempty DualBankParams := by
  have hd_le : (110025 : ℝ) / 1000000 ≤ (110030 : ℝ) / 1000000 := by norm_num
  have hd_cont : ContinuousOn binEnt
      (Set.Icc ((110025 : ℝ) / 1000000) ((110030 : ℝ) / 1000000)) :=
    continuousOn_binEnt_Icc (by norm_num) (by norm_num)
  have hd_mem : (1 / 2 : ℝ) * Real.log 2 ∈
      Set.Icc (binEnt ((110025 : ℝ) / 1000000)) (binEnt ((110030 : ℝ) / 1000000)) :=
    ⟨binEnt_d_lo_lt.le, binEnt_d_hi_gt.le⟩
  obtain ⟨d, hd_icc, hd_eq⟩ := intermediate_value_Icc hd_le hd_cont hd_mem
  have hd_ge : (110025 : ℝ) / 1000000 ≤ d := hd_icc.1
  have hd_le_hi : d ≤ (110030 : ℝ) / 1000000 := hd_icc.2
  have hb_le : (62376 : ℝ) / 1000000 ≤ (62384 : ℝ) / 1000000 := by norm_num
  let f : ℝ → ℝ := fun t => binEnt (t + d) + binEnt t
  have hf_cont : ContinuousOn f
      (Set.Icc ((62376 : ℝ) / 1000000) ((62384 : ℝ) / 1000000)) := by
    have hOuter : ContinuousOn binEnt
        (Set.Icc ((172401 : ℝ) / 1000000) ((172414 : ℝ) / 1000000)) :=
      continuousOn_binEnt_Icc (by norm_num) (by norm_num)
    have hshift : ContinuousOn (fun t : ℝ => binEnt (t + d))
        (Set.Icc ((62376 : ℝ) / 1000000) ((62384 : ℝ) / 1000000)) :=
      ContinuousOn.comp' hOuter (continuousOn_id.add continuousOn_const)
        (fun t ht => ⟨by linarith [ht.1, hd_ge], by linarith [ht.2, hd_le_hi]⟩)
    have hbase : ContinuousOn binEnt
        (Set.Icc ((62376 : ℝ) / 1000000) ((62384 : ℝ) / 1000000)) :=
      continuousOn_binEnt_Icc (by norm_num) (by norm_num)
    exact hshift.add hbase
  have hf_lo : f ((62376 : ℝ) / 1000000) ≤ Real.log 2 := by
    dsimp [f]
    have hle1 : binEnt ((62376 : ℝ) / 1000000 + d) ≤ binEnt ((172406 : ℝ) / 1000000) :=
      binEnt_le_binEnt_of_le (by linarith [hd_ge]) (by linarith [hd_le_hi]) (by norm_num)
    linarith [hle1, binEnt_ab_lo_lt]
  have hf_hi : Real.log 2 ≤ f ((62384 : ℝ) / 1000000) := by
    dsimp [f]
    have hle1 : binEnt ((172409 : ℝ) / 1000000) ≤ binEnt ((62384 : ℝ) / 1000000 + d) :=
      binEnt_le_binEnt_of_le (by norm_num) (by linarith [hd_ge]) (by linarith [hd_le_hi])
    linarith [hle1, binEnt_ab_hi_gt]
  obtain ⟨b, hb_icc, hb_eq⟩ := intermediate_value_Icc hb_le hf_cont ⟨hf_lo, hf_hi⟩
  have hb_pos : 0 < b := by linarith [hb_icc.1]
  have hb_lt_d : b < d := by linarith [hb_icc.2, hd_ge]
  have hd_lt_a : d < b + d := by linarith
  have ha_lt_half : b + d < 1 / 2 := by linarith [hb_icc.2, hd_le_hi]
  exact ⟨{
    a := b + d
    b := b
    d := d
    hb_pos := hb_pos
    hb_lt_d := hb_lt_d
    hd_lt_a := hd_lt_a
    ha_lt_half := ha_lt_half
    ha_eq := rfl
    hd_ent := hd_eq
    hab_ent := hb_eq
  }⟩

theorem dualBankParams_enclosure (p : DualBankParams) :
    (0.17240 : ℝ) < p.a ∧ p.a < (0.17242 : ℝ) ∧
      (0.06237 : ℝ) < p.b ∧ p.b < (0.06239 : ℝ) := by
  have hd_pos : 0 < p.d := lt_trans p.hb_pos p.hb_lt_d
  have hd_half : p.d ≤ 1 / 2 := (lt_trans p.hd_lt_a p.ha_lt_half).le
  have ha_pos : 0 < p.a := lt_trans hd_pos p.hd_lt_a
  have ha_half : p.a ≤ 1 / 2 := p.ha_lt_half.le
  have hb_half : p.b ≤ 1 / 2 := (lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)).le
  have hd_lo : (110025 : ℝ) / 1000000 < p.d := by
    by_contra hle
    have h1 := binEnt_le_binEnt_of_le hd_pos (not_lt.mp hle) (by norm_num)
    have h2 := binEnt_d_lo_lt
    linarith [p.hd_ent]
  have hd_hi : p.d < (110030 : ℝ) / 1000000 := by
    by_contra hle
    have h1 := binEnt_le_binEnt_of_le (by norm_num) (not_lt.mp hle) hd_half
    have h2 := binEnt_d_hi_gt
    linarith [p.hd_ent]
  have hb_lo : (62376 : ℝ) / 1000000 < p.b := by
    by_contra hle
    have hble : p.b ≤ (62376 : ℝ) / 1000000 := not_lt.mp hle
    have hale : p.a ≤ (172406 : ℝ) / 1000000 := by linarith [p.ha_eq, hd_hi]
    have h1 := binEnt_le_binEnt_of_le p.hb_pos hble (by norm_num)
    have h2 := binEnt_le_binEnt_of_le ha_pos hale (by norm_num)
    have h3 := binEnt_ab_lo_lt
    linarith [p.hab_ent]
  have hb_hi : p.b < (62384 : ℝ) / 1000000 := by
    by_contra hle
    have hbge : (62384 : ℝ) / 1000000 ≤ p.b := not_lt.mp hle
    have hage : (172409 : ℝ) / 1000000 ≤ p.a := by linarith [p.ha_eq, hd_lo]
    have h1 := binEnt_le_binEnt_of_le (by norm_num) hbge hb_half
    have h2 := binEnt_le_binEnt_of_le (by norm_num) hage ha_half
    have h3 := binEnt_ab_hi_gt
    linarith [p.hab_ent]
  refine ⟨by linarith [p.ha_eq], by linarith [p.ha_eq], by linarith, by linarith⟩

theorem deltaStar_eq (p : DualBankParams) : deltaStar p = p.b * (1 - 2 * p.a) := by
  unfold deltaStar eStar
  ring

theorem deltaStar_pos (p : DualBankParams) : 0 < deltaStar p := by
  rw [deltaStar_eq]
  exact mul_pos p.hb_pos (by linarith [p.ha_lt_half])

theorem A_pos (p : DualBankParams) : 0 < A p := by
  unfold A binEntDeriv
  apply Real.log_pos
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  rw [one_lt_div ha_pos]
  linarith [p.ha_lt_half]

theorem B_pos (p : DualBankParams) : 0 < B p := by
  unfold B binEntDeriv
  apply Real.log_pos
  rw [one_lt_div p.hb_pos]
  have hb_half : p.b < 1 / 2 := lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)
  linarith

theorem A_lt_B (p : DualBankParams) : A p < B p := by
  unfold A B binEntDeriv
  have ha_pos : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have hb_lt_a : p.b < p.a := lt_trans p.hb_lt_d p.hd_lt_a
  have h1a : 0 < (1 - p.a) / p.a := div_pos (by linarith [p.ha_lt_half]) ha_pos
  refine Real.log_lt_log h1a ?_
  rw [div_lt_div_iff₀ ha_pos p.hb_pos]
  nlinarith [hb_lt_a]

theorem Lambda_pos (p : DualBankParams) : 0 < Lambda p := by
  unfold Lambda
  linarith [A_pos p, B_pos p]

theorem c_b_pos (p : DualBankParams) : 0 < c_b p := by
  unfold c_b
  have hb_half : p.b < 1 / 2 := lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)
  linarith

theorem theta_mem_Ioo (p : DualBankParams) : 0 < theta p ∧ theta p < 1 / 2 := by
  unfold theta
  have hcb : 0 < c_b p := c_b_pos p
  have hb_lt_a : p.b < p.a := lt_trans p.hb_lt_d p.hd_lt_a
  refine ⟨div_pos (sub_pos.mpr hb_lt_a) hcb, ?_⟩
  rw [div_lt_iff₀ hcb]
  unfold c_b
  linarith [p.ha_lt_half]

theorem contractionR_eq_one_sub (p : DualBankParams) :
    contractionR p = 1 - p.b * (1 - p.b) / (p.a * (1 - p.a)) := by
  unfold contractionR theta c_b
  have hcb : 1 - 2 * p.b ≠ 0 := (c_b_pos p).ne'
  have ha0 : p.a ≠ 0 := (lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a).ne'
  have h1a : 1 - p.a ≠ 0 := (by linarith [p.ha_lt_half] : 0 < 1 - p.a).ne'
  field_simp [hcb, ha0, h1a]
  ring

theorem contractionR_lt_one (p : DualBankParams) : contractionR p < 1 := by
  rw [contractionR_eq_one_sub]
  have ha0 : 0 < p.a := lt_trans (lt_trans p.hb_pos p.hb_lt_d) p.hd_lt_a
  have h1a : 0 < 1 - p.a := by linarith [p.ha_lt_half]
  have hb1 : 0 < 1 - p.b := by linarith [p.hb_lt_d, p.hd_lt_a, p.ha_lt_half]
  have hpos : 0 < p.b * (1 - p.b) / (p.a * (1 - p.a)) :=
    div_pos (mul_pos p.hb_pos hb1) (mul_pos ha0 h1a)
  linarith

/-! ## Section 5: 4-KL Slack Identity & `DualBankArchive` -/

theorem l2_four_kl_slack_identity
    (a b n D0U D0V DnU DnV HU HV HU_given_V HV_given_U HUV : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hroot : binEnt a + binEnt b = Real.log 2)
    (hchain1 : HU + HV_given_U = HUV)
    (hchain2 : HV + HU_given_V = HUV) :
    let A_val := binEntDeriv a
    let B_val := binEntDeriv b
    let D0 := (D0U + D0V) / 2
    let Dn := (DnU + DnV) / 2
    let ΔH := HUV - n * Real.log 2
    (n * binCrossEnt D0U a - HU) +
      (n * binCrossEnt D0V a - HV) +
      (n * binCrossEnt DnU b - HU_given_V) +
      (n * binCrossEnt DnV b - HV_given_U) =
    2 * n * (A_val * (D0 - a) + B_val * (Dn - b)) - 2 * ΔH := by
  dsimp only
  rw [binCrossEnt_affine D0U a ha0 ha1, binCrossEnt_affine D0V a ha0 ha1,
    binCrossEnt_affine DnU b hb0 hb1, binCrossEnt_affine DnV b hb0 hb1]
  have hid :
      (n * (binEnt a + binEntDeriv a * (D0U - a)) - HU) +
        (n * (binEnt a + binEntDeriv a * (D0V - a)) - HV) +
        (n * (binEnt b + binEntDeriv b * (DnU - b)) - HU_given_V) +
        (n * (binEnt b + binEntDeriv b * (DnV - b)) - HV_given_U) =
      2 * n * (binEnt a + binEnt b) +
        2 * n * (binEntDeriv a * ((D0U + D0V) / 2 - a) +
          binEntDeriv b * ((DnU + DnV) / 2 - b)) -
        ((HU + HV_given_U) + (HV + HU_given_V)) := by
    ring
  rw [hid, hroot, hchain1, hchain2]
  ring

theorem l2_four_kl_slack_le_max
    (a b n D0U D0V DnU DnV HU HV HU_given_V HV_given_U HUV : ℝ)
    (hn : 0 ≤ n)
    (ha0 : 0 < a) (ha_half : a ≤ 1 / 2)
    (hb0 : 0 < b) (hb_half : b ≤ 1 / 2)
    (hroot : binEnt a + binEnt b = Real.log 2)
    (hchain1 : HU + HV_given_U = HUV)
    (hchain2 : HV + HU_given_V = HUV) :
    let A_val := binEntDeriv a
    let B_val := binEntDeriv b
    let D0 := (D0U + D0V) / 2
    let Dn := (DnU + DnV) / 2
    let eps := max (D0 - a) (Dn - b)
    let ΔH := HUV - n * Real.log 2
    (n * binCrossEnt D0U a - HU) +
      (n * binCrossEnt D0V a - HV) +
      (n * binCrossEnt DnU b - HU_given_V) +
      (n * binCrossEnt DnV b - HV_given_U) ≤
    2 * n * (A_val + B_val) * eps - 2 * ΔH := by
  dsimp only
  have ha1 : a < 1 := by linarith
  have hb1 : b < 1 := by linarith
  have hid := l2_four_kl_slack_identity a b n D0U D0V DnU DnV HU HV HU_given_V HV_given_U HUV
    ha0 ha1 hb0 hb1 hroot hchain1 hchain2
  dsimp only at hid
  rw [hid]
  have hA : 0 ≤ binEntDeriv a := binEntDeriv_nonneg_of_le_half a ha0 ha_half
  have hB : 0 ≤ binEntDeriv b := binEntDeriv_nonneg_of_le_half b hb0 hb_half
  have h1 : binEntDeriv a * ((D0U + D0V) / 2 - a) ≤
      binEntDeriv a * max ((D0U + D0V) / 2 - a) ((DnU + DnV) / 2 - b) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hA
  have h2 : binEntDeriv b * ((DnU + DnV) / 2 - b) ≤
      binEntDeriv b * max ((D0U + D0V) / 2 - a) ((DnU + DnV) / 2 - b) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hB
  nlinarith

/-- Dual-bank archive model capturing 0-read / full-read directional error rates and chain rules. -/
structure DualBankArchive where
  params : DualBankParams
  n : ℝ
  hn_pos : 0 < n
  D0U : ℝ
  D0V : ℝ
  DnU : ℝ
  DnV : ℝ
  HU : ℝ
  HV : ℝ
  HU_given_V : ℝ
  HV_given_U : ℝ
  HUV : ℝ
  hchain1 : HU + HV_given_U = HUV
  hchain2 : HV + HU_given_V = HUV
  hHUV : n * Real.log 2 ≤ HUV

noncomputable def DualBankArchive.D0 (arch : DualBankArchive) : ℝ :=
  (arch.D0U + arch.D0V) / 2

noncomputable def DualBankArchive.Dn (arch : DualBankArchive) : ℝ :=
  (arch.DnU + arch.DnV) / 2

noncomputable def DualBankArchive.g_n (arch : DualBankArchive) : ℝ :=
  max (arch.D0 - arch.params.a) (arch.Dn - arch.params.b)

noncomputable def DualBankArchive.fourKLSum (arch : DualBankArchive) : ℝ :=
  (arch.n * binCrossEnt arch.D0U arch.params.a - arch.HU) +
    (arch.n * binCrossEnt arch.D0V arch.params.a - arch.HV) +
    (arch.n * binCrossEnt arch.DnU arch.params.b - arch.HU_given_V) +
    (arch.n * binCrossEnt arch.DnV arch.params.b - arch.HV_given_U)

theorem g_n_pos_of_strict_kl (arch : DualBankArchive) (hkl : 0 < arch.fourKLSum) :
    0 < arch.g_n := by
  have ha0 : 0 < arch.params.a :=
    lt_trans (lt_trans arch.params.hb_pos arch.params.hb_lt_d) arch.params.hd_lt_a
  have hle := l2_four_kl_slack_le_max arch.params.a arch.params.b arch.n
    arch.D0U arch.D0V arch.DnU arch.DnV arch.HU arch.HV arch.HU_given_V arch.HV_given_U arch.HUV
    arch.hn_pos.le ha0 arch.params.ha_lt_half.le arch.params.hb_pos
    (lt_trans arch.params.hb_lt_d (lt_trans arch.params.hd_lt_a arch.params.ha_lt_half)).le
    arch.params.hab_ent arch.hchain1 arch.hchain2
  dsimp only at hle
  have h4 : arch.fourKLSum ≤
      2 * arch.n * Lambda arch.params * arch.g_n - 2 * (arch.HUV - arch.n * Real.log 2) := by
    unfold DualBankArchive.fourKLSum Lambda A B DualBankArchive.g_n
      DualBankArchive.D0 DualBankArchive.Dn
    exact hle
  have hΔH : 0 ≤ arch.HUV - arch.n * Real.log 2 := sub_nonneg.mpr arch.hHUV
  have hprod_pos : 0 < 2 * arch.n * Lambda arch.params * arch.g_n := by linarith
  have hcoeff_pos : 0 < 2 * arch.n * Lambda arch.params :=
    mul_pos (mul_pos (by norm_num) arch.hn_pos) (Lambda_pos arch.params)
  nlinarith

/-! ## Section 6: Adaptive Query Tree Model (`AdaptiveQueryTree`) -/

/-- Adaptive causal decision tree querying `Idx`, receiving `Obs`, and outputting `Out`. -/
inductive AdaptiveQueryTree (Idx Obs Out : Type*) : Type _
  | leaf (out : Out) : AdaptiveQueryTree Idx Obs Out
  | branch (coord : Idx) (next : Obs → AdaptiveQueryTree Idx Obs Out) :
      AdaptiveQueryTree Idx Obs Out

/-- Evaluate an adaptive query tree along an observation oracle `o : Idx → Obs`. -/
def AdaptiveQueryTree.eval {Idx Obs Out : Type*} :
    AdaptiveQueryTree Idx Obs Out → (Idx → Obs) → Out
  | .leaf y, _ => y
  | .branch idx next, o => (next (o idx)).eval o

/-- Sequence of queried coordinates along a realized observation stream `ω : ℕ → Obs`. -/
def AdaptiveQueryTree.traceCoords {Idx Obs Out : Type*} :
    AdaptiveQueryTree Idx Obs Out → (ℕ → Obs) → List Idx
  | .leaf _, _ => []
  | .branch idx next, ω => idx :: (next (ω 0)).traceCoords (fun n => ω (n + 1))

/-- Worst-case depth of an adaptive query tree over a finite nonempty observation alphabet. -/
def AdaptiveQueryTree.depth {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs] :
    AdaptiveQueryTree Idx Obs Out → ℕ
  | .leaf _ => 0
  | .branch _ next => 1 + Finset.univ.sup (fun o : Obs => (next o).depth)

theorem traceCoords_length_le_depth {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs] :
    ∀ (t : AdaptiveQueryTree Idx Obs Out) (ω : ℕ → Obs), (t.traceCoords ω).length ≤ t.depth
  | .leaf _, _ => by simp [AdaptiveQueryTree.traceCoords, AdaptiveQueryTree.depth]
  | .branch _ next, ω => by
      simp only [AdaptiveQueryTree.traceCoords, AdaptiveQueryTree.depth, List.length_cons]
      have hsub := traceCoords_length_le_depth (next (ω 0)) (fun n => ω (n + 1))
      have hsup : (next (ω 0)).depth ≤ Finset.univ.sup (fun o : Obs => (next o).depth) :=
        Finset.le_sup (f := fun o : Obs => (next o).depth) (Finset.mem_univ (ω 0))
      omega

theorem query_tree_depth_cost_monotone {Idx Obs Out : Type*} [Fintype Obs] [Nonempty Obs]
    (t : AdaptiveQueryTree Idx Obs Out) (ω : ℕ → Obs) (c : ℝ) (hc : 0 ≤ c) :
    ((t.traceCoords ω).length ≤ t.depth) ∧
    (c * ((t.traceCoords ω).length : ℝ) ≤ c * (t.depth : ℝ)) ∧
    (∀ d₁ d₂ : ℕ, d₁ ≤ d₂ → t.depth ≤ d₁ → t.depth ≤ d₂) := by
  have hlen_t : (t.traceCoords ω).length ≤ t.depth := traceCoords_length_le_depth t ω
  have hlen_real : ((t.traceCoords ω).length : ℝ) ≤ (t.depth : ℝ) := by exact_mod_cast hlen_t
  refine ⟨hlen_t, mul_le_mul_of_nonneg_left hlen_real hc, ?_⟩
  intro d₁ d₂ h12 htd
  exact le_trans htd h12

/-! ## Section 7: Interval Arithmetic Boxes & Certified Enclosures -/

/-- Closed real interval `[lo, hi]` with verified lower-upper ordering `lo ≤ hi`. -/
structure IntervalBox where
  lo : ℝ
  hi : ℝ
  le : lo ≤ hi

def IntervalBox.contains (b : IntervalBox) (x : ℝ) : Prop :=
  b.lo ≤ x ∧ x ≤ b.hi

def IntervalBox.width (b : IntervalBox) : ℝ :=
  b.hi - b.lo

def IntervalBox.add (b1 b2 : IntervalBox) : IntervalBox :=
  ⟨b1.lo + b2.lo, b1.hi + b2.hi, add_le_add b1.le b2.le⟩

def IntervalBox.neg (b : IntervalBox) : IntervalBox :=
  ⟨-b.hi, -b.lo, neg_le_neg b.le⟩

def IntervalBox.sub (b1 b2 : IntervalBox) : IntervalBox :=
  b1.add b2.neg

def IntervalBox.scaleNonneg (c : ℝ) (hc : 0 ≤ c) (b : IntervalBox) : IntervalBox :=
  ⟨c * b.lo, c * b.hi, mul_le_mul_of_nonneg_left b.le hc⟩

theorem IntervalBox.contains_add {b1 b2 : IntervalBox} {x y : ℝ}
    (hx : b1.contains x) (hy : b2.contains y) : (b1.add b2).contains (x + y) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem IntervalBox.contains_neg {b : IntervalBox} {x : ℝ}
    (hx : b.contains x) : b.neg.contains (-x) :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem IntervalBox.contains_sub {b1 b2 : IntervalBox} {x y : ℝ}
    (hx : b1.contains x) (hy : b2.contains y) : (b1.sub b2).contains (x - y) :=
  ⟨by unfold IntervalBox.sub IntervalBox.add IntervalBox.neg; linarith [hx.1, hy.2],
   by unfold IntervalBox.sub IntervalBox.add IntervalBox.neg; linarith [hx.2, hy.1]⟩

theorem IntervalBox.contains_scaleNonneg {b : IntervalBox} {c x : ℝ} (hc : 0 ≤ c)
    (hx : b.contains x) : (b.scaleNonneg c hc).contains (c * x) :=
  ⟨mul_le_mul_of_nonneg_left hx.1 hc, mul_le_mul_of_nonneg_left hx.2 hc⟩

/-- Certified enclosure for `K_* = 2 ln 2 / (2 ln 2 - 1) ∈ (3.588699, 3.588700)`. -/
theorem kStar_ln2_bounds :
    (3.588699 : ℝ) < (2 * Real.log 2) / (2 * Real.log 2 - 1) ∧
      (2 * Real.log 2) / (2 * Real.log 2 - 1) < (3.588700 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := ln2_bounds_fine
  have hden : 0 < 2 * Real.log 2 - 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    linarith
  · rw [div_lt_iff₀ hden]
    linarith

/-- Certified enclosure for `δ_* = b (1 - 2 a) ∈ (0.04086, 0.04089)` on any `DualBankParams`. -/
theorem deltaStar_enclosure (p : DualBankParams) :
    (0.04086 : ℝ) < deltaStar p ∧ deltaStar p < (0.04089 : ℝ) := by
  rw [deltaStar_eq]
  obtain ⟨ha1, ha2, hb1, hb2⟩ := dualBankParams_enclosure p
  have h1a_lo : (0.65516 : ℝ) < 1 - 2 * p.a := by linarith
  have h1a_hi : 1 - 2 * p.a < (0.65520 : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · have hmul : (0.06237 : ℝ) * (0.65516 : ℝ) < p.b * (1 - 2 * p.a) := by nlinarith
    linarith
  · have hmul : p.b * (1 - 2 * p.a) < (0.06239 : ℝ) * (0.65520 : ℝ) := by nlinarith
    linarith

/-- Certified enclosure for `R = 1 - b(1-b)/(a(1-a)) ∈ (0.58, 0.60)` on any `DualBankParams`. -/
theorem contractionR_enclosure (p : DualBankParams) :
    (0.58 : ℝ) < contractionR p ∧ contractionR p < (0.60 : ℝ) := by
  rw [contractionR_eq_one_sub]
  obtain ⟨ha1, ha2, hb1, hb2⟩ := dualBankParams_enclosure p
  have h1b_lo : (0.93761 : ℝ) < 1 - p.b := by linarith
  have h1b_hi : 1 - p.b < (0.93763 : ℝ) := by linarith
  have h1a_lo : (0.82758 : ℝ) < 1 - p.a := by linarith
  have h1a_hi : 1 - p.a < (0.82760 : ℝ) := by linarith
  have hden_pos : 0 < p.a * (1 - p.a) := by nlinarith
  have hnum_lo : (0.06237 : ℝ) * (0.93761 : ℝ) < p.b * (1 - p.b) := by
    nlinarith [hb1, h1b_lo]
  have hnum_hi : p.b * (1 - p.b) < (0.06239 : ℝ) * (0.93763 : ℝ) := by
    nlinarith [hb1, hb2, h1b_hi]
  have hden_lo : (0.17240 : ℝ) * (0.82758 : ℝ) < p.a * (1 - p.a) := by
    nlinarith [ha1, h1a_lo]
  have hden_hi : p.a * (1 - p.a) < (0.17242 : ℝ) * (0.82760 : ℝ) := by
    nlinarith [ha1, ha2, h1a_hi]
  refine ⟨?_, ?_⟩
  · have hfrac : p.b * (1 - p.b) / (p.a * (1 - p.a)) < (0.42 : ℝ) := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith [hnum_hi, hden_lo]
    linarith
  · have hfrac : (0.40 : ℝ) < p.b * (1 - p.b) / (p.a * (1 - p.a)) := by
      rw [lt_div_iff₀ hden_pos]
      nlinarith [hnum_lo, hden_hi]
    linarith

/-- Uniform all-`n` finite-length remainder envelope `[-9, 2.7]`. -/
def finiteRemainderWideBox : IntervalBox :=
  ⟨-9, 2.7, by norm_num⟩

/-- Tightened asymptotic remainder interval `[-2.1477265, -1.4963138436]` (`KLO5` / `KCO`). -/
def asymptoticRemainderBox : IntervalBox :=
  ⟨-2.1477265, -1.4963138436, by norm_num⟩

theorem asymptoticRemainderBox_width :
    asymptoticRemainderBox.width = 0.6514126564 := by
  unfold IntervalBox.width asymptoticRemainderBox
  norm_num

/-! ## Section 8: Stage-0 Standalone Axiom Audit (`#print axioms`) -/

#print axioms finVar_nonneg
#print axioms finVar_eq_half_replica_diff
#print axioms natChoose_pos
#print axioms natChoose_symm
#print axioms natChoose_le_two_pow
#print axioms pow_le_natChoose
#print axioms ComplexPair.normSq_mul
#print axioms binCrossEnt_affine
#print axioms binEntDeriv_nonneg_of_le_half
#print axioms pointwise_gibbs_sub
#print axioms bregmanDiv_nonneg
#print axioms binKL_nonneg
#print axioms hellinger_sq_le_binKL
#print axioms binKL_le_chi2
#print axioms kl_nonneg_finite
#print axioms data_processing_ineq_finite
#print axioms donsker_varadhan_finite
#print axioms ln2_bounds_fine
#print axioms ln2_bounds
#print axioms exists_dualBankParams
#print axioms dualBankParams_enclosure
#print axioms deltaStar_eq
#print axioms deltaStar_pos
#print axioms A_pos
#print axioms B_pos
#print axioms A_lt_B
#print axioms Lambda_pos
#print axioms c_b_pos
#print axioms theta_mem_Ioo
#print axioms contractionR_eq_one_sub
#print axioms contractionR_lt_one
#print axioms l2_four_kl_slack_identity
#print axioms l2_four_kl_slack_le_max
#print axioms g_n_pos_of_strict_kl
#print axioms traceCoords_length_le_depth
#print axioms query_tree_depth_cost_monotone
#print axioms IntervalBox.contains_add
#print axioms IntervalBox.contains_neg
#print axioms IntervalBox.contains_sub
#print axioms IntervalBox.contains_scaleNonneg
#print axioms kStar_ln2_bounds
#print axioms deltaStar_enclosure
#print axioms contractionR_enclosure
#print axioms asymptoticRemainderBox_width

end R304L2.Basic
