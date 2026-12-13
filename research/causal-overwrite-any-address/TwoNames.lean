import Pairing
namespace Revise
open Finset
noncomputable section
variable {d r W : ℕ} {U : Type} {F : Probe d U} {q : U → Tree d}
  {p : State d U} {u v : U} {A B : Bits d} {i j : Fin d}

theorem avoid_two (h : 3≤A.card) (i j : Fin d) :
    ∃ l∈A, l≠i ∧ l≠j := by
  have less : ({i,j} : Bits d).card<A.card := lt_of_le_of_lt card_le_two h
  obtain ⟨l,t,g⟩ := exists_mem_notMem_of_card_lt_card less
  exact ⟨l,t,by simpa using g⟩

theorem del_pair (h : j≠i) : ({i,j} : Bits d).erase i={j} := by
  ext x
  simp
  grind

/-- Near a reachable empty configuration all nonempty subsets off its zero path
must have other labels. This is a one-way implication, not a canonical coloring. -/
def forbidden (F : Probe d U) (p : State d U) (u : U) (A : Bits d) :=
  ∀ X : Bits d, X⊆A → X.Nonempty → ¬reaches F p u X

theorem zero_forbids (ok : soundP F q p) (z : reaches F p u ∅) :
    forbidden F p u (zeroPath (q u))ᶜ := by
  intro X S n h
  exact zero_hidden ok z h n (fun _ m => mem_compl.mp (S m))

theorem forcing_pair (ban : forbidden F p v A) (cover : ∀ z : U, z=u ∨ z=v)
    (a : i∈A) (b : j∈A) : reaches F p u {i,j} := by
  obtain ⟨z,h⟩ := any_raw F p {i,j}
  rcases cover z with rfl|rfl
  · exact h
  · exact (ban {i,j} (by intro m hm; simp at hm;rcases hm with rfl|rfl <;> assumption) (by simp) h).elim

theorem forcing_single (ban : forbidden F p v A) (cover : ∀ z : U, z=u ∨ z=v)
    (a : i∈A) : reaches F p u {i} := by
  simpa using forcing_pair ban cover a a

theorem no_second_empty_free (ban : forbidden F p v A) (cover : ∀ z : U, z=u ∨ z=v)
    (large : 3≤A.card) : reaches F p u ∅ := by
  obtain ⟨i,a⟩ := card_pos.mp (by omega : 0<A.card)
  obtain ⟨j,b,ne,diff⟩ := avoid_two large i (F.addr u i false)
  obtain ⟨w,h,l⟩ := erase_same (forcing_single ban cover a)
    (forcing_pair ban cover a b) i (by simp [Ne.symm diff])
  rw [del_pair ne] at l
  simp only [erase_singleton] at h
  rcases cover w with rfl|rfl
  · exact h
  · exact (ban _ (by simpa using b) (by simp) l).elim

theorem forced_disjoint (fa : forbidden F p v A) (fb : forbidden F p u B)
    (cover : ∀ z : U, z=u ∨ z=v) (a : i∈A) (b : j∈B) : j≠i := by
  rintro rfl
  exact fb _ (by simpa using b) (by simp) (forcing_single fa cover a)

/-- A cross-pair with the row label forces a specific pre-read address on deletion. -/
theorem row_address (fa : forbidden F p v A) (fb : forbidden F p u B)
    (cover : ∀ z : U, z=u ∨ z=v) (large : 3≤A.card)
    (a : i∈A) (b : j∈B) (cross : reaches F p u {i,j}) :
    F.addr u i false=j := by
  by_contra miss
  obtain ⟨l,c,ne,diff⟩ := avoid_two large i (F.addr u i false)
  obtain ⟨z,x,y⟩ := erase_same cross (forcing_pair fa cover a c) i
    (by simp [miss,Ne.symm diff])
  rw [del_pair (forced_disjoint fa fb cover a b)] at x
  rw [del_pair ne] at y
  rcases cover z with rfl|rfl
  · exact fb _ (by simpa using b) (by simp) x
  · exact fa _ (by simpa using c) (by simp) y

theorem no_cover_grid (fa : forbidden F p v A) (fb : forbidden F p u B)
    (cover : ∀ z : U, z=u ∨ z=v) (large : 3≤A.card) (wide : 3≤B.card) : False := by
  obtain ⟨i,a⟩ := card_pos.mp (by omega : 0<A.card)
  obtain ⟨l,c,ne⟩ := exists_mem_ne (show 1<A.card by omega) i
  obtain ⟨j,b,s,t⟩ := avoid_two wide (F.addr u i false) (F.addr u l false)
  have force : ∀ h∈A, j≠F.addr u h false → F.addr v j false=h := by
    intro h m miss
    obtain ⟨z,g⟩ := any_raw F p {h,j}
    rcases cover z with rfl|rfl
    · exact (miss (row_address fa fb cover large m b g).symm).elim
    · exact row_address fb fa (fun w => (cover w).symm) wide b m (by rwa [pair_comm])
  exact ne ((force l c t).symm.trans (force i a s))

theorem path_gap (cap : budget q r) (h : 3≤d-r) (w : U) :
    3≤((zeroPath (q w))ᶜ).card := by
  have c := (path_bound _).trans (cap w)
  rw [card_compl,Fintype.card_fin]
  omega

theorem no_two [Fintype U] (ok : soundP F q p) (cap : budget q r)
    (small : Fintype.card U≤2) (h : 3≤d-r) : False := by
  classical
  obtain ⟨v,z⟩ := any_raw F p ∅
  have fa := zero_forbids ok z
  have large := path_gap cap h v
  obtain ⟨i,a⟩ := card_pos.mp (show 0<((zeroPath (q v))ᶜ).card by omega)
  obtain ⟨u,w⟩ := any_raw F p {i}
  have ne : u≠v := by rintro rfl;exact fa _ (by simpa using a) (by simp) w
  have cover : ∀ z : U, z=u ∨ z=v := by
    have e : ({u,v} : Finset U)=univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_pair ne,card_univ];exact small)
    intro x
    simpa using (show x∈({u,v} : Finset U) by rw [e];simp)
  have other := no_second_empty_free fa cover large
  exact no_cover_grid fa (zero_forbids ok other) cover large (path_gap cap h u)

theorem one_bit (X : Bits d) : canProbe X r 2 ↔ d-r≤2 := by
  constructor
  · rintro ⟨V,l,G,t,u,c,b,g⟩
    by_contra! h
    exact no_two g b c h
  · intro h
    apply paired_upper
    have h2 : (d-r+1)/2=0 ∨ (d-r+1)/2=1 := by omega
    rcases h2 with v|v <;> rw [v] <;> decide

theorem zero_bits (X : Bits d) : canProbe X r 1 ↔ d≤r := by
  constructor
  · rintro ⟨V,l,G,t,u,c,b,g⟩
    obtain ⟨z,empty⟩ := any_raw G (u,X) ∅
    have all : univ⊆zeroPath (t z) := by
      intro i _
      by_contra miss
      obtain ⟨v,yes⟩ := any_raw G (u,X) {i}
      rw [Fintype.card_le_one_iff.mp c v z] at yes
      exact zero_hidden g empty yes (by simp) (by simpa using miss)
    simpa using (card_le_card all).trans ((path_bound _).trans (b z))
  · intro h
    exact addressed_upper X (by omega)

theorem simple_gap (X : Bits 2) :
    canProbe X 0 2 ∧ ¬canProbe X 0 1 ∧ canSee X 0 3 ∧ ¬canSee X 0 2 := by
  rw [one_bit,zero_bits,price_visible,price_visible]
  decide

#print axioms avoid_two
#print axioms del_pair
#print axioms zero_forbids
#print axioms forcing_pair
#print axioms forcing_single
#print axioms no_second_empty_free
#print axioms forced_disjoint
#print axioms row_address
#print axioms no_cover_grid
#print axioms path_gap
#print axioms no_two
#print axioms one_bit
#print axioms zero_bits
#print axioms simple_gap
end
end Revise
