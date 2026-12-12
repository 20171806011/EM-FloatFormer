import Cube
namespace Revise
open Finset

def hidden (a b : Row) :=
  univ.filter fun y => near y 0=false ∧ near y a=false ∧ near y b=false

/- After translating one center to 0 there are 16² cases, with repeats
allowed. The opposite part has either at least four compulsory vertices,
or exactly three which leave an uncovered point on the original side. -/
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
theorem holes : ∀ a b, 3 < (hidden a b).card ∨
    ((hidden a b).card=3 ∧ ∃ z : Row, z≠0 ∧ z≠a ∧ z≠b ∧
      ∀ y∈hidden a b, near z y=false) := by decide +kernel

def reaches (A B : Finset Row) :=
  ∀ x : Row, x∈A ∨ ∃ y∈B, near x y=true

theorem opposite_blocked (a b : Row) (B : Finset Row) (le : B.card≤3)
    (ab : reaches {0,a,b} B) (ba : reaches B {0,a,b}) : False := by
  have sub : hidden a b⊆B := by
    intro y ey
    obtain ⟨_,h,g,t⟩ := mem_filter.mp ey
    rcases ba y with p | ⟨z,hz,k⟩
    · exact p
    · simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> simp_all
  have size := (card_le_card sub).trans le
  rcases holes a b with big | ⟨three,z,p,q,s,e⟩
  · omega
  have eq := eq_of_subset_of_card_le sub (show B.card≤(hidden a b).card from three.symm ▸ le)
  rcases ab z with hz | ⟨w,g,r⟩
  · simp [p,q,s] at hz
  · rw [←eq] at g
    rw [e w g] at r
    contradiction

#print axioms holes
#print axioms opposite_blocked
end Revise
