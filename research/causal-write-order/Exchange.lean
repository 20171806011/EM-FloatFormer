import Saturation
namespace Timing
open Finset
open scoped Classical

variable {k H q W : ℕ} {w : Writer k H} {p : Tree (Fin H) (Addr k)}
variable {x y z : Addr k} {i j : Fin k} {F G : Finset (Fin k)}

def Last (w : Writer k H) (i : Fin k) :=
  (∀ x,0<toll w x i) ∧ ∀ l : Fin k,i.val<l.val → ∀ x y,menu w x l=menu w y l

theorem last_or_flat (w : Writer k H) :
    (∃ i,Last w i) ∨ Stable w (fun _ => false) k ∅ := by
  let d : Addr k := fun _ => false
  let S := univ.filter fun i => 0<toll w d i
  by_cases h : S.Nonempty
  · obtain ⟨i,m,largest⟩ := exists_max_image S Fin.val h
    have pos := (mem_filter.mp m).2
    left
    refine ⟨i,?_,?_⟩
    · intro x
      unfold toll at *
      cases e : w i with
      | leaf _ => rw [e,Tree.cost] at pos;omega
      | ask _ _ => rw [Tree.cost];omega
    intro l u x y
    have no : toll w d l=0 := by
      by_contra a
      exact (not_le_of_gt u) (largest _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))
    exact (Tree.no_answer no _).symm.trans (Tree.no_answer no _)
  right
  intro x _ i _
  have no : toll w d i=0 := by
    by_contra a
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  exact (Tree.no_answer no _).symm

theorem recenter (cell : Stable w x i.val F) (hy : Pins x F y) : Stable w y i.val F := by
  intro z hz j h
  exact (cell _ (fun l m => (hz l m).trans (hy l m)) _ h).trans (cell _ hy j h).symm

theorem last_cell (ok : Fits (pipeline w p) k q) (las : Last w i)
    (cell : Stable w x i.val F) (bound : F.card+toll w x i≤W) :
    ∃ G : Finset (Fin k), F⊆G ∧ G.card≤W ∧ (∀ j∈G,j∉F → j.val<i.val) ∧ Stable w x k G := by
  obtain ⟨L,sub,b,early,out⟩ := pin_tree ok i.isLt.le (w i) cell
  refine ⟨L,sub,b.trans bound,early,?_⟩
  intro z hz l _
  rcases lt_trichotomy l.val i.val with r|r|r
  · exact cell _ (weaker sub hz) _ r
  · rw [show l=i from Fin.ext r];exact out z hz
  exact las.2 l r _ _

/-- Under equality every site occurs somewhere in the refined cell.
The opposite site of a newly fixed early digit can only be supplied by
the last probing slot; all other menus are still the old menus. -/
theorem forced_swap (ok : Fits (pipeline w p) k q) (las : Last w i)
    (cell : Stable w x i.val F) (sub : F⊆G) (full : Stable w x k G)
    (sat : H+G.card≤2*k) (early : j.val<i.val) (fix : j∈G)
    (hy : Pins x F y) (diff : y j≠x j) : ∃ b,menu w x i b=action w y j := by
  obtain ⟨z,hz,hit⟩ := tight_hit ok full sat (action w y j)
  rw [physical] at hit
  obtain ⟨l,_,e⟩ := mem_image.mp hit
  rcases lt_trichotomy l.val i.val with r|r|r
  · have same := cross ok cell (weaker sub hz) hy r early e
    subst l
    change menu w z j (z j)=menu w y j (y j) at e
    rw [full _ hz _ j.isLt,cell _ hy j early,hz j fix] at e
    exact False.elim (diff (two_choices ok x j e.symm))
  · have h : l=i := Fin.ext r
    subst l
    refine ⟨z i,?_⟩
    rw [←full _ hz _ i.isLt]
    exact e
  let v := Function.update y l (z l)
  have prior : history w v j.val=history w y j.val := by
    apply forward j.isLt.le
    intro a h
    exact Function.update_of_ne (show a≠l from fun u => by have m := congrArg Fin.val u;omega) _ _
  have jl : j≠l := fun u => by have m := congrArg Fin.val u;omega
  have av : action w v j=action w y j := by
    unfold action
    rw [prior,show v j=y j from Function.update_of_ne jl _ _]
  have bv : action w v l=action w z l := by
    change menu w v l (v l)=menu w z l (z l)
    rw [las.2 l r v z,show v l=z l from Function.update_self _ _ _]
  exact False.elim (jl (inject_actions ok v (av.trans (e.symm.trans bv.symm))))

theorem insert_choice (w : Writer k H) (x : Addr k) (i : Fin k) (b : Bool) :
    history w (Function.update x i b) (i.val+1)=insert (menu w x i b) (history w x i.val) := by
  have pre : history w (Function.update x i b) i.val=history w x i.val := by
    apply forward i.isLt.le
    intro j h
    exact Function.update_of_ne (show j≠i from fun u => (ne_of_lt h) (congrArg Fin.val u)) _ _
  rw [update]
  unfold action menu
  rw [pre,Function.update_self]

theorem not_old (ok : Fits (pipeline w p) k q) (x : Addr k) (i : Fin k) (b : Bool) :
    menu w x i b∉history w x i.val := by
  have pre : history w (Function.update x i b) i.val=history w x i.val := by
    apply forward i.isLt.le
    intro j h
    exact Function.update_of_ne (show j≠i from fun u => (ne_of_lt h) (congrArg Fin.val u)) _ _
  have h := fresh ok (Function.update x i b) i
  unfold action at h
  rw [pre,Function.update_self] at h
  exact h

#print axioms last_or_flat
#print axioms recenter
#print axioms last_cell
#print axioms forced_swap
#print axioms insert_choice
#print axioms not_old
end Timing
