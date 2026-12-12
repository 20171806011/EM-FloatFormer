import Locality
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {H : Book J} {b : ℕ}
open scoped Classical

/-- At equality, two private rows per word would make a deletion fail too. -/
theorem one_private (batch : 2≤b) (crit : Critical H b) (eq : H.card=b+2) :
    ∃ u∈H, (fresh H u).card=1 := by
  by_contra! h
  obtain ⟨u,m⟩ := crit.1.1
  have n : (H.erase u).card=b+1 := by rw [card_erase_of_mem m,eq];omega
  have double (w : Truth J) (g : w∈H.erase u) : 2≤(fresh H w).card := by
    have z := (mem_erase.mp g).2
    have f := essential crit z
    have t := h _ z
    omega
  obtain ⟨Q,pk⟩ := commit (erase_subset u H) double
  apply crit.2 _ (erase_ssubset m)
  apply whole_tick (Q:=Q) (by omega) (erase_live crit.1 u)
  intro w g
  have e := packed_cost pk w g
  rw [n] at e
  omega

theorem deletion_round (batch : 2≤b) (crit : Critical H b) (eq : H.card=b+2)
    {u : Truth J} (m : u∈H) : ∃ R, width (H.erase u)=b*R := by
  have n : (H.erase u).card=b+1 := by rw [card_erase_of_mem m,eq];omega
  obtain ⟨Q,pk⟩ := commit (k:=1) (erase_subset u H)
    (fun _ g => essential crit (mem_erase.mp g).2)
  have l := erase_live crit.1 u
  obtain ⟨v,g⟩ := l
  have e := packed_cost pk v g
  rw [n,Nat.mul_one] at e
  obtain ⟨r,lt,le⟩ := floor_tick (d:=width (H.erase u)) (b:=b) (by omega) (by omega)
  refine ⟨r+1,?_⟩
  rw [Nat.mul_succ]
  by_contra no
  apply crit.2 _ (erase_ssubset m)
  refine ⟨⟨v,g⟩,Q,r,?_,lt⟩
  intro w a
  have d := packed_cost pk _ a
  rw [n,Nat.mul_one] at d
  omega

/-- More than one tick remains. A common center has a wholly unused
row, and each target can finish after one correct insertion plus r batches. -/
theorem boundary_shape (batch : 2≤b) (crit : Critical H b) (eq : H.card=b+2) :
    ∃ r, 1≤r ∧ width H=b*(r+1)+1 ∧
      ∃ Q : Board J, Q.card<Fintype.card J ∧ Fits H Q (b*r+1) := by
  obtain ⟨u,m,c⟩ := one_private batch crit eq
  obtain ⟨R,h⟩ := deletion_round batch crit eq m
  have sz := count_fresh crit.1 m
  rw [c,h] at sz
  obtain ⟨Q,pk⟩ := commit (H:=H) (S:=H) (Subset.refl _) (fun _ g => essential crit g)
  have bound := packed_limit (by omega) pk
  have total := pk.count
  rw [Nat.mul_one,eq] at total
  have bl := balance crit.1.1
  have large : 2≤R := by
    by_contra! t
    have up := Nat.mul_le_mul_left b (show R≤1 by omega)
    rw [Nat.mul_one] at up
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R≠0 by omega)
  refine ⟨r,by omega,sz.symm,Q,?_,?_⟩
  · have low := Nat.mul_le_mul_left b large
    omega
  · intro w g
    have d := packed_cost pk _ g
    rw [Nat.mul_one,eq] at d
    rw [Nat.mul_succ] at sz
    omega

#print axioms one_private
#print axioms deletion_round
#print axioms boundary_shape
end Reveal
