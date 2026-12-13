import CarryCover

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {n : ℕ} {c : ℝ} {p r : Law J}

/-- Apply one common post-processing to both rows. Its extra random draw
is independent of the input object given that this draw is used. -/
def shade (a : 0 ≤ c) (b : ∀ i, c*p.p i ≤ r.p i) : Channel J J :=
  fun i => {
    p j := (if j = i then c else 0) + (r.p j - c*p.p j)
    nn j := add_nonneg (by split; exact a; exact le_rfl) (sub_nonneg.mpr (b j))
    total := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,p.total,r.total]
      simp }

theorem shade_mix (a : 0 ≤ c) (b : ∀ i, c*p.p i ≤ r.p i) (q : Law J) (j : J) :
    (mix q (shade a b)).p j = c*q.p j + (r.p j - c*p.p j) := by
  simp [mix,shade,mul_add,sum_add_distrib,← sum_mul,q.total,mul_ite,mul_comm c (q.p j)]

def Retain (c : ℝ) (p q : Law J) : Prop :=
  (∀ i, c*p.p i ≤ q.p i) ∧ (∀ i, p.p i = 0 → q.p i = 0)

structure Reduced (A B : Pair J) (n : ℕ) : Prop where
  good : Certified B A
  cells : Counts (slots J n) B.left
  first : Retain (keep J n) A.left B.left
  second : Retain (keep J n) A.right B.right

theorem preserve_support (a : 0 < c) (h : Retain c p r) (j : J) :
    0 < r.p j ↔ 0 < p.p j := by
  constructor
  · intro b
    exact (p.nn j).lt_of_ne fun e => b.ne' (h.2 j e.symm)
  · intro b
    exact (mul_pos a b).trans_le (h.1 j)

theorem reduce_row {A : Pair J} (s : Shared A) (h : 0 < n) :
    ∃ B, Reduced A B n := by
  obtain ⟨p,t,b,d⟩ := cover A.left h
  have a := (keep_pos J h).le
  let B := post A (shade a b)
  have l : B.left = p := by
    apply law_ext
    intro j
    change (mix A.left (shade a b)).p j = p.p j
    rw [shade_mix]
    ring
  refine ⟨B,⟨post_shared s _,post_weaker _ _⟩,l.symm ▸ t,?_,?_⟩
  · rw [l]
    exact ⟨b,d⟩
  · have k (j) : B.right.p j =
        keep J n * A.right.p j + (p.p j - keep J n * A.left.p j) := shade_mix a b _ _
    refine ⟨fun j => ?_,fun j e => ?_⟩
    · rw [k]
      linarith [b j]
    · have u : A.left.p j = 0 := le_antisymm (le_of_not_gt fun v => (s j v).ne' e)
        (A.left.nn j)
      rw [k,e,u,d j u]
      ring

end Carry

#print axioms Carry.shade_mix
#print axioms Carry.preserve_support
#print axioms Carry.reduce_row
