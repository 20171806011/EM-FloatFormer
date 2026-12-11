import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Exact finite-batch revision strata; no independence assumption. -/
namespace EditAudit
open Finset

/-- Each coordinate is a cell's positive count; balances are row/column sums. -/
def balanced {E V : Type*} [Fintype E] (inc : V → E → ℤ) (x : E → ℤ) :=
  fun v => ∑ e : E, inc v e * x e

theorem invisible_shift {E V : Type*} [Fintype E] (inc : V → E → ℤ)
    (x d : E → ℤ) (hd : ∀ v, balanced inc d v = 0) :
    ∀ v, balanced inc (fun e => x e + d e) v = balanced inc x v := by
  intro v
  simpa [balanced, mul_add, Finset.sum_add_distrib] using
    congrArg (fun k : ℤ => balanced inc x v + k) (hd v)

theorem shift_keeps_box (l x u d : ℤ) (hl : l < x) (hu : x < u)
    (hd : -1 ≤ d ∧ d ≤ 1) : l ≤ x+d ∧ x+d ≤ u := by omega

theorem query_transcript_same {E : Type*} (x d : E → ℤ) (A : Set E)
    (hd : ∀ e ∈ A, d e = 0) : ∀ e ∈ A, (x e + d e) = x e := by
  intro e he
  rw [hd e he, add_zero]

def gain (up : Bool) (m x : ℤ) : ℤ := if up then 2*x-m else m-2*x

theorem centered_opposite (up : Bool) (m x d : ℤ) (h : m = 2*x)
    (w : d = 1 ∨ d = -1) :
    (gain up m (x+d) < 0 ∧ 0 < gain up m (x-d)) ∨
    (gain up m (x-d) < 0 ∧ 0 < gain up m (x+d)) := by
  cases up <;> rcases w with rfl | rfl <;> simp [gain] <;> omega

/-- A single edge deletion reduces cycle rank by at most one: scalar form
    of |E|-|V|+c, hypotheses supplied by the written graph argument. -/
theorem rank_loss (e v c c' : ℤ) (hc : c' = c ∨ c' = c+1) :
    0 ≤ (e-v+c)-((e-1)-v+c') ∧ (e-v+c)-((e-1)-v+c') ≤ 1 := by omega

theorem budget_lower (before after untouched k : ℤ)
    (loss : before-after ≤ k) (subset : after ≤ untouched) :
    before-untouched ≤ k := by omega

/-- Universal score-pair label proportions for the exact 90% fixture. -/
def feasible (a b c d : ℤ) : Prop :=
   0 ≤ a ∧ a ≤ 10 ∧ 0 ≤ b ∧ b ≤ 10 ∧ 0 ≤ c ∧ c ≤ 10 ∧ 0 ≤ d ∧ d ≤ 10 ∧
   a+b=8 ∧ c+d=12 ∧ a+c=8 ∧ b+d=12

theorem exact_fiber (a b c d : ℤ) :
    feasible a b c d ↔ 2 ≤ b ∧ b ≤ 8 ∧ a=8-b ∧ c=b ∧ d=12-b := by
  unfold feasible; omega

theorem sharp_partial (lo hi k : ℤ) :
    (∃ a b c d : ℤ, feasible a b c d ∧ lo ≤ b ∧ b ≤ hi ∧ c=k)
    ↔ max 2 lo ≤ k ∧ k ≤ min 8 hi := by
  constructor
  · rintro ⟨a,b,c,d,h,h₁,h₂,h₃⟩
    rw [exact_fiber] at h; simp only [max_le_iff, le_min_iff]; omega
  · intro h; simp only [max_le_iff, le_min_iff] at h
    refine ⟨8-k,k,k,12-k,?_,by omega,by omega,rfl⟩
    rw [exact_fiber]; omega

theorem equal_90pct (a b c d : ℤ) (h : feasible a b c d) :
    120+(10-a)+(10-b)+c+d=144 ∧ 120+(10-a)+b+(10-c)+d=144 := by
  rw [exact_fiber] at h; omega

theorem opposed_gains (a b c d : ℤ) (h : feasible a b c d) :
    gain true 10 b = -gain false 10 c := by
  rw [exact_fiber] at h; simp [gain]; omega

theorem joint_gain_zero (a b c d : ℤ) (h : feasible a b c d) :
    gain true 10 b + gain false 10 c = 0 := by
  have := opposed_gains a b c d h; omega

theorem one_partial_certifies_both (a b c d : ℤ) (h : feasible a b c d) (six : 6 ≤ b) :
    gain true 10 b ≥ 2 ∧ gain false 10 c ≤ -2 := by
  rw [exact_fiber] at h; simp [gain]; omega

#print axioms invisible_shift
#print axioms shift_keeps_box
#print axioms query_transcript_same
#print axioms centered_opposite
#print axioms rank_loss
#print axioms budget_lower
#print axioms exact_fiber
#print axioms sharp_partial
#print axioms equal_90pct
#print axioms opposed_gains
#print axioms joint_gain_zero
#print axioms one_partial_certifies_both
end EditAudit
