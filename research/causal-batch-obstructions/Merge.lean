import Boundary
namespace Reveal
open Finset
variable {J O : Type} [Fintype J] [DecidableEq J]
variable {H : Book J} {b r : ℕ} {Q : Board J} {tag : Bool → O}
open scoped Classical

def Room (O : Type) (n : ℕ) := Nonempty (Fin n ↪ O)

omit [Fintype J] [DecidableEq J] in
theorem smaller_names (room : Room O (b+1)) (sizeH : H.card≤b+1) :
    ∃ code : Truth J → O, Names H code := by
  obtain ⟨t⟩ := room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Actual H)≤Fintype.card (Fin (b+1)) by
      unfold Actual;rw [Fintype.card_coe,Fintype.card_fin];exact sizeH)
  let f := Function.extend (@Subtype.val _ (fun w => w∈H)) (fun w => t (e w)) (fun _ => t 0)
  have g (w : Actual H) : f w.val=t (e w) := Subtype.val_injective.extend_apply _ _ _
  refine ⟨f,?_⟩
  intro x hx y hy same
  rw [show f x=t (e ⟨x,hx⟩) from g ⟨x,hx⟩,
      show f y=t (e ⟨y,hy⟩) from g ⟨y,hy⟩] at same
  exact congrArg Subtype.val (e.injective (t.injective same))

theorem tag_of_room (batch : 2≤b) (room : Room O (b+1)) :
    ∃ tag : Bool → O, Function.Injective tag := by
  obtain ⟨t⟩ := room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Bool≤Fintype.card (Fin (b+1)) by
      rw [Fintype.card_bool,Fintype.card_fin];omega)
  exact ⟨fun i => t (e i), t.injective.comp e.injective⟩

theorem unused_row (small : Q.card<Fintype.card J) : ∃ j, ∀ c : Bool, (j,c)∉Q := by
  have gap : ¬(univ : Finset J)⊆Q.image Prod.fst := by
    intro h
    have lo := card_le_card h
    rw [card_univ] at lo
    exact small.not_ge (lo.trans card_image_le)
  obtain ⟨j,m⟩ := sdiff_nonempty.mpr gap
  exact ⟨j,fun c h => (mem_sdiff.mp m).2 (mem_image.mpr ⟨(j,c),h,rfl⟩)⟩

theorem one_correct {j : J} (empty : ∀ c : Bool, (j,c)∉Q) (w : Truth J) :
    dist Q (insert (j,w j) Q)≤1 ∧
    dist (insert (j,w j) Q) (ideal w)+1=dist Q (ideal w) := by
  have no := empty (w j)
  have yes : (j,w j)∈ideal w := (belongs _ _ _).mpr rfl
  constructor
  · have g := delete_step (insert (j,w j) Q) (j,w j)
    rw [erase_insert no] at g
    rwa [symmetry]
  have eq : insert (j,w j) Q \ ideal w=Q \ ideal w := by
    ext p
    simp only [mem_sdiff,mem_insert]
    grind
  have k := accounting (insert (j,w j) Q) (ideal w)
  rw [card_insert_of_notMem no,eq] at k
  have n := accounting Q (ideal w)
  omega

/-- One symbol for each word except a pair agreeing at the unused row.
The second symbol disambiguates that pair before the next write. -/
theorem merge_pair (batch : 2≤b) (room : Room O (b+1)) (inj : Function.Injective tag)
    (eq : H.card=b+2) (small : Q.card<Fintype.card J) (fit : Fits H Q (b*r+1)) :
    Nonempty (Plan H O b r) := by
  obtain ⟨j,empty⟩ := unused_row small
  obtain ⟨u,m,v,n,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s:=H) (t:=(univ : Finset Bool)) (f:=fun w => w j)
    (by rw [card_univ,Fintype.card_bool];omega) (fun _ _ => mem_univ _)
  obtain ⟨code,names⟩ := smaller_names (H:=H.erase v) room
    (by rw [card_erase_of_mem n,eq];omega)
  let rep := fun w : Truth J => if w=v then u else w
  have inside (x : Truth J) (h : x∈H) : rep x∈H.erase v := by
    by_cases g : x=v
    · simp [rep,g,m,ne]
    simp [rep,g,h]
  have align (x : Truth J) : x j=rep x j := by
    by_cases g : x=v
    · simpa [rep,g] using same.symm
    simp [rep,g]
  refine ⟨⟨Q,fun w => insert (j,w j) Q,fun w => code (rep w),
    fun w => tag (decide (w=v)),?_,?_,?_,?_⟩⟩
  · exact fun w _ => (one_correct empty w).1.trans (by omega)
  · intro w h
    have z := fit _ h
    have l := (one_correct empty w).2
    omega
  · intro x a y c e
    rw [align x,align y,names _ (inside _ a) _ (inside _ c) e]
  · intro x a y c e g
    have h := names _ (inside _ a) _ (inside _ c) e
    have k : x=v ↔ y=v := by simpa using inj g
    by_cases yes : x=v
    · exact yes.trans (k.mp yes).symm
    have no := mt k.mpr yes
    simpa [rep,yes,no] using h

#print axioms smaller_names
#print axioms tag_of_room
#print axioms unused_row
#print axioms one_correct
#print axioms merge_pair
end Reveal
