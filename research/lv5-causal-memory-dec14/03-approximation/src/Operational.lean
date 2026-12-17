import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Binary testing of finite causal residuals, indexed by remaining horizon.
No strategy is enumerated: gain is an action/summation recursion. -/
noncomputable section

namespace JointTest
open Finset

inductive Plant (A O Q Y : Type) : ℕ → Type where
  | stop (p : Q → Y → ℝ) : Plant A O Q Y 0
  | step {n : ℕ} (p : A → O → ℝ) (f : A → O → Plant A O Q Y n) :
      Plant A O Q Y (n+1)

inductive Test (A O Q Y : Type) : ℕ → Type where
  | ask (q : Q) (mark : Y → Bool) : Test A O Q Y 0
  | read {n : ℕ} (a : A) (next : O → Test A O Q Y n) : Test A O Q Y (n+1)

variable {A O Q Y : Type} [Fintype A] [Nonempty A] [Fintype O]
  [Fintype Q] [Nonempty Q] [Fintype Y]

def score : {n : ℕ} → Plant A O Q Y n → Test A O Q Y n → ℝ
  | 0, .stop p, .ask q b => ∑ y, if b y then p q y else 0
  | _+1, .step p f, .read a k => ∑ x, p a x * score (f a x) (k x)

def gain : {n : ℕ} → Plant A O Q Y n → Plant A O Q Y n → ℝ → ℝ → ℝ
  | 0, .stop p, .stop q, u, v =>
    univ.sup' univ_nonempty (fun j => ∑ y, max (u*p j y - v*q j y) 0)
  | _+1, .step p f, .step q g, u, v =>
    univ.sup' univ_nonempty (fun a => ∑ x, gain (f a x) (g a x) (u*p a x) (v*q a x))

omit [Fintype A] [Nonempty A] [Fintype Q] [Nonempty Q] in
theorem score_leaf (p q : Q → Y → ℝ) (b : Y → Bool) (j : Q) (u v : ℝ) :
    u*score (Plant.stop p : Plant A O Q Y 0) (.ask j b) -
      v*score (Plant.stop q : Plant A O Q Y 0) (.ask j b) =
      ∑ y, if b y then u*p j y-v*q j y else 0 := by
  simp only [score,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  cases b y <;> simp

omit [Fintype A] [Nonempty A] [Fintype Q] [Nonempty Q] in
theorem score_step {n : ℕ} (p q : A → O → ℝ) (f g : A → O → Plant A O Q Y n)
    (a : A) (k : O → Test A O Q Y n) (u v : ℝ) :
    u * score (.step p f) (.read a k) - v * score (.step q g) (.read a k) =
      ∑ x, (u*p a x*score (f a x) (k x) - v*q a x*score (g a x) (k x)) := by
  simp only [score,mul_sum,←sum_sub_distrib,mul_assoc]

theorem dominates {n : ℕ} (P R : Plant A O Q Y n) (T : Test A O Q Y n) (u v : ℝ) :
    u*score P T - v*score R T ≤ gain P R u v := by
  induction n generalizing u v with
  | zero =>
    cases P with | stop p =>
      cases R with | stop q =>
        cases T with | ask j b =>
          rw [score_leaf,gain]
          apply le_trans _ (le_sup' _ (mem_univ j))
          apply sum_le_sum
          intro y _
          split
          · exact le_max_left _ _
          · exact le_max_right _ _
  | succ n ih =>
    cases P with | step p f =>
      cases R with | step q g =>
        cases T with | read a k =>
          rw [score_step,gain]
          apply le_trans _ (le_sup' _ (mem_univ a))
          exact sum_le_sum fun x _ => ih _ _ _ _ _

theorem attained {n : ℕ} (P R : Plant A O Q Y n) (u v : ℝ) :
    ∃ T : Test A O Q Y n, u*score P T - v*score R T = gain P R u v := by
  classical
  induction n generalizing u v with
  | zero =>
    cases P with | stop p =>
      cases R with | stop q =>
        obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty
          (fun j => ∑ y, max (u*p j y-v*q j y) 0)
        refine ⟨.ask j (fun y => decide (0 ≤ u*p j y-v*q j y)),?_⟩
        rw [score_leaf,gain,hj]
        apply sum_congr rfl
        intro y _
        simp only [decide_eq_true_eq]
        split
        · exact (max_eq_left ‹_›).symm
        · exact (max_eq_right (le_of_not_ge ‹_›)).symm
  | succ n ih =>
    cases P with | step p f =>
      cases R with | step q g =>
        obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' univ_nonempty
          (fun a => ∑ x, gain (f a x) (g a x) (u*p a x) (v*q a x))
        choose k hk using fun x => ih (f a x) (g a x) (u*p a x) (v*q a x)
        exact ⟨.read a k,by rw [score_step,gain,ha]; exact sum_congr rfl (fun x _ => hk x)⟩

theorem triangle {n : ℕ} (P Q' R : Plant A O Q Y n) (u w v : ℝ) :
    gain P R u v ≤ gain P Q' u w + gain Q' R w v := by
  obtain ⟨t,h⟩ := attained P R u v
  rw [←h]
  linarith only [dominates P Q' t u w,dominates Q' R t w v]

/- A mass lower bound at a node times a common continuation-overlap bound.
The first argument of each root is the probability vector of that action. -/
def rowOK {I : Type} [Fintype I] (p q : I → ℝ) (k : ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧ (∑ x, p x) = 1 ∧
    (∑ x, q x) = 1 ∧ k ≤ ∑ x, min (p x) (q x)

inductive Overlap : {n : ℕ} → Plant A O Q Y n → Plant A O Q Y n → ℝ → Prop where
  | stop {p q k} (rows : ∀ j, rowOK (p j) (q j) k) : Overlap (.stop p) (.stop q) k
  | step {n : ℕ} {p q} {f g : A → O → Plant A O Q Y n} {k l}
     (rows : ∀ a, rowOK (p a) (q a) k) (tail : 0 ≤ l)
     (kids : ∀ a x, Overlap (f a x) (g a x) l) :
     Overlap (.step p f) (.step q g) (k*l)

theorem row_overlap {I : Type} [Fintype I] {p q : I → ℝ} {u v k : ℝ}
    (rows : rowOK p q k) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min u v * k ≤ ∑ x, min (u*p x) (v*q x) := by
  apply le_trans (mul_le_mul_of_nonneg_left rows.2.2.2.2 (le_min hu hv))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have hp := rows.1 x
  have hq := rows.2.1 x
  exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hp hq) hu)
    (mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hp hq) hv)

theorem envelope {n : ℕ} {P R : Plant A O Q Y n} {k : ℝ}
    (h : Overlap P R k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gain P R u v ≤ u - min u v * k := by
  induction h generalizing u v with
  | @stop p q k rows =>
    rw [gain]
    apply sup'_le
    intro j _
    have hs := row_overlap (rows j) hu hv
    calc
      _ = ∑ y, (u*p j y - min (u*p j y) (v*q j y)) := by
        apply sum_congr rfl
        intro y _
        rcases le_total (u*p j y) (v*q j y) with ha | ha
        · rw [max_eq_right (sub_nonpos.mpr ha),min_eq_left ha,sub_self]
        · rw [max_eq_left (sub_nonneg.mpr ha),min_eq_right ha]
      _ ≤ _ := by
        rw [sum_sub_distrib,←mul_sum,(rows j).2.2.1,mul_one]
        exact sub_le_sub_left hs _
  | @step n p q f g k l rows tail kids ih =>
    rw [gain]
    apply sup'_le
    intro a _
    have hs := mul_le_mul_of_nonneg_right (row_overlap (rows a) hu hv) tail
    calc
      _ ≤ ∑ x, (u*p a x - min (u*p a x) (v*q a x)*l) :=
        sum_le_sum fun x _ => ih a x (mul_nonneg hu ((rows a).1 x))
          (mul_nonneg hv ((rows a).2.1 x))
      _ ≤ _ := by
        rw [sum_sub_distrib,←mul_sum,(rows a).2.2.1,mul_one,←sum_mul,←mul_assoc]
        exact sub_le_sub_left hs _


def negate : {n : ℕ} → Test A O Q Y n → Test A O Q Y n
  | 0, .ask q b => .ask q (fun y => !(b y))
  | _+1, .read a k => .read a (fun x => negate (k x))

omit [Fintype A] [Nonempty A] [Fintype Q] [Nonempty Q] in
theorem complement {n : ℕ} {P R : Plant A O Q Y n} {d : ℝ}
    (h : Overlap P R d) (t : Test A O Q Y n) :
    score P t + score P (negate t) = 1 ∧ score R t + score R (negate t) = 1 := by
  induction h with
  | @stop p q d rows =>
    cases t with | ask j b =>
      simp only [score,negate,←sum_add_distrib]
      constructor
      · refine Eq.trans ?_ (rows j).2.2.1
        apply sum_congr rfl
        intro y _
        cases b y <;> simp
      · refine Eq.trans ?_ (rows j).2.2.2.1
        apply sum_congr rfl
        intro y _
        cases b y <;> simp
  | @step n p q f g k l rows _ _ ih =>
    cases t with | read a z =>
      simp only [score,negate,←sum_add_distrib]
      constructor
      · refine Eq.trans ?_ (rows a).2.2.1
        apply sum_congr rfl
        intro x _
        rw [←mul_add,(ih a x (z x)).1,mul_one]
      · refine Eq.trans ?_ (rows a).2.2.2.1
        apply sum_congr rfl
        intro x _
        rw [←mul_add,(ih a x (z x)).2,mul_one]

theorem weighted_swap {n : ℕ} {P R : Plant A O Q Y n} {d : ℝ}
    (h : Overlap P R d) (u v : ℝ) : gain P R u v = gain R P v u + (u-v) := by
  apply le_antisymm
  · obtain ⟨t,ht⟩ := attained P R u v
    obtain ⟨hp,hr⟩ := complement h t
    have hh := dominates R P (negate t) v u
    rw [←ht]
    linarith only [hh,congrArg (fun x => u*x) hp,congrArg (fun x => v*x) hr]
  · obtain ⟨t,ht⟩ := attained R P v u
    obtain ⟨hp,hr⟩ := complement h t
    have hh := dominates P R (negate t) u v
    rw [←ht]
    linarith only [hh,congrArg (fun x => u*x) hp,congrArg (fun x => v*x) hr]

theorem self_zero {n : ℕ} (P : Plant A O Q Y n) (u : ℝ) : gain P P u u = 0 := by
  obtain ⟨t,h⟩ := attained P P u u
  rw [←h,sub_self]

theorem symmetric {n : ℕ} {P R : Plant A O Q Y n} {d : ℝ}
    (h : Overlap P R d) : gain P R 1 1 = gain R P 1 1 := by
  rw [weighted_swap h 1 1,sub_self,add_zero]

theorem nonnegative {n : ℕ} {P R : Plant A O Q Y n} {d : ℝ}
    (h : Overlap P R d) : 0 ≤ gain P R 1 1 := by
  have hh := triangle P R P 1 1 1
  rw [self_zero,←symmetric h] at hh
  linarith only [hh]


theorem transfer {n : ℕ} {P R : Plant A O Q Y n} {d : ℝ}
    (h : Overlap P R d) (C F : Test A O Q Y n) :
    score P F - score P C ≤ score R F - score R C + 2*gain P R 1 1 := by
  have hc := dominates R P C 1 1
  rw [←symmetric h] at hc
  linarith only [hc,dominates P R F 1 1]

end JointTest
