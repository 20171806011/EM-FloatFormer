import Commit
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S H C : Book J} {b : ℕ} {Q : Board J}
open scoped Classical

theorem floor_tick (pos : 0<b) {d : ℕ} (p : 0<d) :
    ∃ r, b*r<d ∧ d≤b*r+b := by
  have m := Nat.mod_lt (d-1) pos
  have e := Nat.div_add_mod (d-1) b
  exact ⟨(d-1)/b,by omega,by omega⟩

theorem whole_tick (pos : 0<b) (live : S.Nonempty)
    (cost : ∀ w∈S, dist Q (ideal w)+b≤width S) : Bad S b := by
  obtain ⟨w,m⟩ := live
  have k := cost _ m
  obtain ⟨r,sm,big⟩ := floor_tick (d:=width S) pos (by omega)
  refine ⟨⟨w,m⟩,Q,r,?_,sm⟩
  intro v h
  have y := cost _ h
  omega

theorem single_votes (pos : 0<b) (sub : S⊆H) (large : b+2≤S.card)
    (enough : ∀ w∈S, 1≤(fresh H w).card) : Bad S b := by
  obtain ⟨Q,g⟩ := commit sub enough
  apply whole_tick (Q:=Q) pos (card_pos.mp (by omega))
  intro w m
  have e := packed_cost g w m
  rw [Nat.mul_one] at e
  omega

theorem critical_limit (pos : 0<b) (crit : Critical H b) : H.card≤b+2 := by
  by_contra! big
  obtain ⟨S,sub,n⟩ := exists_subset_card_eq big.le
  have strict : S⊂H := Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro e;rw [e] at n;omega⟩
  exact crit.2 _ strict (single_votes pos sub n.ge fun _ m => essential crit (sub m))

theorem small_test (pos : 0<b) : Cuts C b ↔ Local C b (b+2) := by
  constructor
  · exact fun c _ sub _ => no_bad.mp c _ sub
  intro local_ok
  by_contra h
  obtain ⟨H,sub,crit⟩ := select_critical h
  exact local_ok _ sub (critical_limit pos crit) crit.1

theorem rounded_test (pos : 0<b) : Rounded C b ↔ Local C b (b+2) :=
  (rounds pos).symm.trans (small_test pos)

#print axioms floor_tick
#print axioms whole_tick
#print axioms single_votes
#print axioms critical_limit
#print axioms small_test
#print axioms rounded_test
end Reveal
