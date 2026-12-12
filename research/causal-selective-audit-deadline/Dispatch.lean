import Order
namespace Patch
open Finset
variable {I J : Type} [Fintype I] [DecidableEq J]
variable {e T : ℕ} {A : I → Finset J} {f : Target I J}

variable [Fintype J]

theorem build (nonempty : ∀ j, ∃ i, j∈A i) (h : Achievable A e T) :
    Nonempty (Plan e T A) := by
  classical
  obtain ⟨p,lim⟩ := h
  have last (j : J) : ∃ i, j ∈ A i ∧ ∀ k, j ∈ A k → (p k).val≤(p i).val := by
    obtain ⟨k,hk⟩ := nonempty j
    let S := univ.filter (fun a => j ∈ A a)
    have g : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
    obtain ⟨i,a,b⟩ := exists_max_image S (fun t => (p t).val) g
    exact ⟨i,(mem_filter.mp a).2,fun k e => b k (mem_filter.mpr ⟨mem_univ _,e⟩)⟩
  choose tip hit mx using last
  let r := fun j => (p (tip j)).val
  obtain ⟨q,sorted⟩ := ordered r
  let w := fun j => T + (q j).val - Fintype.card J
  have rel (j : J) : (r j+1)*need e + Fintype.card J ≤ T+1+(q j).val := by
    have tail : late q (q j).val ⊆ debt A p (r j) := by
      intro l m
      exact mem_biUnion.mpr
        ⟨tip l,(mem_late _ _ _).mpr (sorted _ _ ((mem_late _ _ _).mp m)),hit _⟩
    have x := card_le_card tail
    rw [late_size q (q j).isLt.le] at x
    have y := lim (r j) (p (tip j)).isLt
    omega
  have fits (j : J) : Fintype.card J ≤ T+(q j).val := by
    have a := rel j
    have b : 0<(r j+1)*need e := Nat.mul_pos (by omega) (by unfold need;omega)
    omega
  refine ⟨⟨p,w,?_,?_,?_⟩⟩
  · intro i j h
    have a := fits i
    have b := fits j
    apply q.injective
    apply Fin.ext
    unfold w at h
    omega
  · intro j
    have a := (q j).isLt
    have b := fits j
    have c := rel j
    have d : 0<(r j+1)*need e := Nat.mul_pos (by omega) (by unfold need;omega)
    unfold w
    omega
  · intro i j m
    have a := rel j
    have b : (p i).val≤r j := mx j i m
    have g : ((p i).val+1)*need e ≤ (r j+1)*need e := Nat.mul_le_mul_right (need e) (Nat.succ_le_succ b)
    unfold w
    omega

def dispatch (D : Plan e T A) (i : I) (r : Fin (need e)) :=
  (D.pos i).val * need e + r.val

omit [DecidableEq J] [Fintype J] in
theorem exclusive (D : Plan e T A) :
    Function.Injective (fun z : I × Fin (need e) => dispatch D z.1 z.2) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ same
  change (D.pos i).val * need e + a.val = (D.pos j).val * need e + b.val at same
  have eq : (D.pos i).val = (D.pos j).val := by
    rcases lt_trichotomy (D.pos i).val (D.pos j).val with h|h|h
    · have m := Nat.mul_le_mul_right (need e) h
      rw [Nat.succ_mul] at m
      omega
    · exact h
    · have m := Nat.mul_le_mul_right (need e) h
      rw [Nat.succ_mul] at m
      omega
  have ij := D.pos.injective (Fin.ext eq)
  rw [eq] at same
  exact Prod.ext ij (Fin.ext (Nat.add_left_cancel same))

def used (D : Plan e T A) (t : ℕ) (i : I) :=
  (univ.filter fun r => dispatch D i r<t).card

omit [DecidableEq J] [Fintype J] in
theorem polls (D : Plan e T A) (t : ℕ) : (∑ i,used D t i) ≤ t := by
  classical
  let tick := fun z : I × Fin (need e) => dispatch D z.1 z.2
  let s := univ.filter fun z => tick z < t
  have eq : s.card=∑ i, used D t i := by
    simp only [s,card_filter,Fintype.sum_prod_type,used,tick]
  have inj : Function.Injective tick := exclusive D
  have sub : s.image tick ⊆ range t := by
    intro n g
    obtain ⟨v,a,rfl⟩ := mem_image.mp g
    exact mem_range.mpr (mem_filter.mp a).2
  have m := card_le_card sub
  rwa [card_image_of_injective _ inj,card_range,eq] at m

omit [DecidableEq J] [Fintype J] in
theorem done (D : Plan e T A) (i : I) (j : J) (h : j∈A i)
    (t : ℕ) (m : D.write j<t) : used D t i=need e := by
  have a := D.ready i j h
  rw [Nat.succ_mul] at a
  have all : ∀ r : Fin (need e), dispatch D i r<t := by intro r;unfold dispatch;omega
  simp [used,all]

#print axioms build
#print axioms exclusive
#print axioms polls
#print axioms done
end Patch
