import Shape
namespace Reveal
open Finset

abbrev Three := Fin 3
def atom (i : Three) : Truth Three := fun j => decide (j=i)
def smallSet := trio (atom 0) (atom 1) (atom 2)
def small : Process (univ : Book Three) (Actual (univ : Book Three)) (Option (Truth Three)) :=
  hint univ smallSet

theorem atom_out (a b c : Three) (h : a≠b) (g : a≠c) :
    ¬Between (atom b) (atom c) (atom a) := by
  intro yes
  have k := yes a (by simp [atom,h,g])
  simp [atom,h] at k

theorem three_changes : moves (atom 0) (atom 1) (atom 2)=3 := by decide +kernel

theorem small_cost (T : ℕ) :
    (Feasible small T 0 ↔ 6≤T) ∧ (Feasible small T 1 ↔ 5≤T) := by
  have m (i : Three) : atom i∈(univ : Book Three) := mem_univ _
  unfold small smallSet
  rw [strict_price (m 0) (m 1) (m 2),
      one_price (m 0) (m 1) (m 2) (atom_out _ _ _ (by decide) (by decide))
        (atom_out _ _ _ (by decide) (by decide)) (atom_out _ _ _ (by decide) (by decide)),
      three_changes]
  simp [Three]

theorem small_terminal (T : ℕ) :
    (∃ Q, Terminal small T Q) ↔ 5≤T := by
  constructor
  · rintro ⟨Q,h⟩
    let a : Actual (univ : Book Three) := ⟨atom 0,mem_univ _⟩
    let b : Actual (univ : Book Three) := ⟨atom 1,mem_univ _⟩
    have equal : same small (Fintype.card Three) a b :=
      alike (S:=smallSet) (by simp [a,smallSet,trio]) (by simp [b,smallSet,trio])
    have g := common_bound h (write_floor h a) equal
    have eq : dist (ideal (small.goal a)) (ideal (small.goal b))=4 := by decide +kernel
    rw [eq] at g
    simp only [Three,Fintype.card_fin] at g
    omega
  · intro g
    obtain ⟨Q,m,_⟩ := (small_cost T).2.mpr g
    exact ⟨Q,m⟩

#print axioms atom_out
#print axioms three_changes
#print axioms small_cost
#print axioms small_terminal
end Reveal
