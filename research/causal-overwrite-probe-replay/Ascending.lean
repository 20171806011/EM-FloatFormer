import FreshPrefix
namespace Revise.Replay
open Finset
noncomputable section
variable {d t r h n W : ℕ} {U : Type}
  {F : Table d U} {q : U → Tree d} {p : State d U}
  {u : U} {X : Bits d}

/-- If the support and one actual guard do not fill the array, some 0-to-1
write must change the label, even without any order on names. -/
theorem change_available (ok : solves F q p) (cap : outside F p h) (b : budget q r)
    (a : Reach F p u X) (room : X.card*(h+1)+r<d) :
    ∃ i, i∉X ∧ result (F u i true) X≠u := by
  obtain ⟨B,c,no⟩ := guard ok cap b a
  have small : (X∪B).card<(univ : Bits d).card := by
    rw [card_fin]
    rw [Nat.mul_succ] at room
    have u₁ := card_union_le X B
    omega
  obtain ⟨i,_,e⟩ := exists_mem_notMem_of_card_lt_card small
  have x : i∉X := fun h => e (mem_union_left _ h)
  have y : i∉B := fun h => e (mem_union_right _ h)
  refine ⟨i,x,fun eq => no {i} (by simp) (by simpa using x) (by simpa using y) ?_⟩
  have up := a.step i true
  rw [eq] at up
  simpa [write] using up

/-- One summary cannot distinguish an unprobed singleton from the empty vector. -/
theorem no_storage [Fintype U] (ok : solves F q p) (b : budget q r)
    (single : Fintype.card U≤1) : d≤r := by
  by_contra! miss
  have unrestricted : outside F p d := by
    intro u X _ i _
    simpa using card_le_univ (touches (F u i false) X \ X)
  obtain ⟨z,g⟩ := init_zero F p
  obtain ⟨i,_,ne⟩ := change_available ok unrestricted b g (by simpa using miss)
  exact ne (Fintype.card_le_one_iff.mp single ..)

variable [PartialOrder U]

theorem rise_route (ok : solves F q p) (cap : outside F p h) (b : budget q r)
    (up : rising F p) (room : ∀ j<n, j*(h+1)+r<d) :
    ∃ (u : U) (X : Bits d) (K : Finset U), Reach F p u X ∧ X.card=n ∧
      K.card=n ∧ ∀ v∈K, v<u := by
  classical
  induction n with
  | zero =>
    obtain ⟨z,g⟩ := init_zero F p
    exact ⟨z,∅,∅,g,by simp⟩
  | succ m ih =>
    obtain ⟨u,X,K,a,s,c,l⟩ := ih (fun j v => room j (by omega))
    obtain ⟨i,x,diff⟩ := change_available ok cap b a (by rw [s];exact room _ (by omega))
    have strict : u<result (F u i true) X := lt_of_le_of_ne (up u X a i x) (Ne.symm diff)
    have free : u∉K := fun e => lt_irrefl _ (l _ e)
    refine ⟨_,insert i X,insert u K,a.step i true,by rw [card_insert_of_notMem x,s],
      by rw [card_insert_of_notMem free,c],?_⟩
    intro v g
    rcases mem_insert.mp g with rfl|e
    · exact strict
    · exact lt_trans (l v e) strict

theorem rising_limit [Fintype U] (ok : solves F q p) (cap : outside F p h)
    (b : budget q r) (up : rising F p) : d-r≤(Fintype.card U-1)*(h+1) := by
  classical
  by_contra! large
  have room : ∀ j<Fintype.card U, j*(h+1)+r<d := by
    intro j v
    have l := Nat.mul_le_mul_right (h+1) (show j≤Fintype.card U-1 by omega)
    omega
  obtain ⟨u,_,K,_,_,c,l⟩ := rise_route ok cap b up room
  have free : u∉K := fun e => lt_irrefl _ (l _ e)
  have bound := card_le_univ (insert u K)
  rw [card_insert_of_notMem free,c] at bound
  omega

theorem rising_free [Fintype U] (ok : solves F q p) (cap : paid F p t)
    (b : budget q r) (up : rising F p) : d-r≤(Fintype.card U-1)*(t+1) :=
  rising_limit ok (raw_bound cap) b up

theorem rising_own [Fintype U] (ok : solves F q p) (cap : paid F p t)
    (b : budget q r) (up : rising F p) (own : ownOnClear F p) (pos : 0<t) :
    d-r≤(Fintype.card U-1)*t := by
  simpa [Nat.sub_add_cancel pos] using rising_limit ok (own_bound cap own) b up

#print axioms change_available
#print axioms no_storage
#print axioms rise_route
#print axioms rising_limit
#print axioms rising_free
#print axioms rising_own
end
end Revise.Replay
