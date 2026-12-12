import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
noncomputable section
namespace Drift

abbrev Site := Fin 3
abbrev Class := Option Site
abbrev Leaf := Bool × Bool
abbrev Law := Class → Leaf → ℝ

/-- Background is one class; its row may itself aggregate many physical states. -/
structure Valid (p : Law) : Prop where
  nn : ∀ i z, 0 ≤ p i z
  norm : ∀ i, ∑ z, p i z = 1

def score (p : Law) (d : Leaf → Class) (i : Class) : ℝ :=
  ∑ z, if d z = i then p i z else 0

def branch (p : Law) (i : Class) (b : Bool) :=
  p i (b,false) + p i (b,true)

def total (p : Law) (d : Leaf → Class) (a : ℝ) :=
  score p d none + a * ∑ i : Site, score p d (some i)

def Balanced (A : Class → Bool) : Prop :=
  ∀ b, #{i | A i = b} ≤ 2

theorem score_le_one (p : Law) (hp : Valid p) (d : Leaf → Class) (i : Class) :
    score p d i ≤ 1 := by
  rw [← hp.norm i]
  apply sum_le_sum
  intro z _
  split
  · exact le_rfl
  · exact hp.nn i z

theorem missing_class (p : Law) (hp : Valid p) (d : Leaf → Class)
    (miss : ¬ Function.Surjective d) (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    total p d a ≤ 1 + 2 * a := by
  obtain ⟨j,hj⟩ := not_forall.mp miss
  have zero : score p d j = 0 := by
    apply sum_eq_zero
    intro z _
    exact ite_eq_right (fun h => hj ⟨z,h⟩)
  unfold total
  cases j with
  | none =>
    have h : (∑ i : Site, score p d (some i)) ≤ 3 := by
      apply le_trans (b := ∑ _i : Site, (1 : ℝ))
      · exact sum_le_sum fun i _ => score_le_one p hp d _
      · simp [Site]
    linarith [mul_le_mul_of_nonneg_left h ha]
  | some j =>
    have h : (∑ i : Site, score p d (some i)) ≤ 2 := by
      rw [← sum_erase_add _ _ (mem_univ j),zero,add_zero]
      apply le_trans (b := ∑ _i ∈ (univ : Finset Site).erase j, (1 : ℝ))
      · exact sum_le_sum fun i _ => score_le_one p hp d _
      · simp [Site,card_erase_of_mem]
    linarith [score_le_one p hp d none,mul_le_mul_of_nonneg_left h ha]

theorem four_branches (p : Law) (hp : Valid p) (d : Leaf → Class)
    (full : Function.Surjective d) :
    ∃ A : Class → Bool, Balanced A ∧ ∀ i, score p d i ≤ branch p i (A i) := by
  have inj := ((Fintype.bijective_iff_surjective_and_card d).mpr
    ⟨full,by simp [Class,Site,Leaf]⟩).1
  choose f hf using full
  refine ⟨fun i => (f i).1,?_,?_⟩
  · intro b
    apply le_trans _ (show #(univ : Finset Bool) ≤ 2 by simp)
    apply card_le_card_of_injOn (fun i => (f i).2)
    · intro i _
      exact mem_univ _
    · intro i hi j hj he
      have h : f i = f j := Prod.ext
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) he
      exact (hf i).symm.trans ((congrArg d h).trans (hf j))
  · intro i
    unfold score
    rw [sum_eq_single_of_mem (f i) (mem_univ _) (fun z _ hz =>
      ite_eq_right (fun h => hz (inj (h.trans (hf i).symm)))),ite_eq_left (hf i)]
    change p i (f i) ≤ branch p i (f i).1
    rcases f i with ⟨b,c⟩
    cases c
    · exact le_add_of_nonneg_right (hp.nn _ _)
    · exact le_add_of_nonneg_left (hp.nn _ _)

/-- b is the probability of a correct first read. A is the first bit routing
each unique decoded class. If all active labels match, the background's branch
has weighted error increased by at least (2b−1)k. -/
structure Split (p : Law) (b k : ℝ) : Prop where
  bg : ∀ z, branch p none z ≤ b
  active : ∃ f : Site → Bool,
    (∀ i z, branch p (some i) z ≤ if f i = z then b else 1-b) ∧
    ∀ A, Balanced A → (∀ i, A (some i) = f i) →
      branch p none (A none) ≤ b - (2*b-1)*k

theorem split_bound (p : Law) (hp : Valid p) (d : Leaf → Class)
    (a b k : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (hk : k ≤ a)
    (hb : 1 ≤ 2*b) (hs : Split p b k) :
    total p d a ≤ max (1 + 2*a) ((1 + 3*a)*b - (2*b-1)*k) := by
  by_cases hd : Function.Surjective d
  · apply le_max_of_le_right
    obtain ⟨A,hA,hsc⟩ := four_branches p hp d hd
    obtain ⟨f,hf,hm⟩ := hs.active
    have h (i : Site) : score p d (some i) ≤ b := by
      apply le_trans (hsc _) ((hf i _).trans _)
      split <;> linarith
    unfold total
    by_cases align : ∀ i, A (some i) = f i
    · have hsum : (∑ i : Site, score p d (some i)) ≤ 3*b := by
        exact (sum_le_sum (s := univ) (fun i _ => h i)).trans (by simp [Site])
      linarith [(hsc none).trans (hm A hA align),mul_le_mul_of_nonneg_left hsum ha]
    · obtain ⟨j,hj⟩ := not_forall.mp align
      have hj' : score p d (some j) ≤ 1-b :=
        (hsc _).trans ((hf j _).trans (by rw [ite_eq_right (Ne.symm hj)]))
      have hsum : (∑ i : Site, score p d (some i)) ≤ 2*b + (1-b) := by
        rw [← sum_erase_add _ _ (mem_univ j)]
        apply add_le_add _ hj'
        exact (sum_le_sum (s := univ.erase j) (fun i _ => h i)).trans
          (by simp [Site,card_erase_of_mem])
      linarith [(hsc none).trans (hs.bg _),mul_le_mul_of_nonneg_left hsum ha,
        mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ 2*b-1)]
  · exact le_max_of_le_left (missing_class p hp d hd a ha hu)

/-- Local first read: a singleton test. No response on the other side
can select three different labels with one remaining binary read. -/
theorem local_bound (p : Law) (hp : Valid p) (d : Leaf → Class)
    (a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) (hs : Split p 1 a) :
    total p d a ≤ 1 + 2*a := by
  have h := split_bound p hp d a 1 a ha hu le_rfl (by norm_num) hs
  exact h.trans (max_le le_rfl (by linarith))

variable {O : Type} [Fintype O]

def likely (b : ℝ) (pred z : Bool) := if pred = z then b else 1-b

def load (ν : O → ℝ) (g : O → Bool) (z : Bool) :=
  ∑ o, if g o = z then (0 : ℝ) else ν o

theorem weighted_branch (ν : O → ℝ) (hn : ∑ o, ν o = 1)
    (g : O → Bool) (b : ℝ) (z : Bool) :
    (∑ o, ν o * likely b (g o) z) = b - (2*b-1)*load ν g z := by
  conv_rhs => lhs; rw [← mul_one b,← hn]
  unfold load
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro o _
  unfold likely
  split <;> ring

theorem physical_split (p : Law) (ν : O → ℝ) (hn : ∑ o, ν o = 1)
    (nn : ∀ o, 0 ≤ ν o) (g : O → Bool) (f : Site → Bool)
    (b k : ℝ) (hb : 1 ≤ 2*b)
    (act : ∀ i z, branch p (some i) z = likely b (f i) z)
    (bg : ∀ z, branch p none z = ∑ o, ν o * likely b (g o) z)
    (dual : ∀ A, Balanced A → (∀ i, A (some i) = f i) → k ≤ load ν g (A none)) :
    Split p b k := by
  have h := sub_nonneg.mpr hb
  refine ⟨?_,f,fun i z => (act i z).le,?_⟩
  · intro z
    rw [bg,weighted_branch ν hn]
    apply sub_le_self _ (mul_nonneg h _)
    apply sum_nonneg
    intro o _
    split
    · exact le_rfl
    · exact nn _
  · intro A ha hf
    rw [bg,weighted_branch ν hn]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (dual A ha hf) h) _

end Drift
#print axioms Drift.score_le_one
#print axioms Drift.missing_class
#print axioms Drift.four_branches
#print axioms Drift.split_bound
#print axioms Drift.local_bound
#print axioms Drift.weighted_branch
#print axioms Drift.physical_split
