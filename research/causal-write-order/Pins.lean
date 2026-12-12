import Serial
namespace Timing
open Finset
open scoped Classical

variable {k H q : ℕ} {w : Writer k H} {p : Tree (Fin H) (Addr k)}
variable {x y z : Addr k} {t : ℕ} {F G : Finset (Fin k)}

def menu (w : Writer k H) (x : Addr k) (i : Fin k) :=
  (w i).out (sense (history w x i.val))

theorem two_choices (ok : Fits (pipeline w p) k q) (x : Addr k) (i : Fin k) :
    Function.Injective (menu w x i) := by
  intro b c e
  let y := Function.update x i b
  let z := Function.update x i c
  have pre : ∀ a,history w (Function.update x i a) i.val=history w x i.val := by
    intro a
    apply forward i.isLt.le
    intro j h
    exact Function.update_of_ne (show j≠i from fun r => (ne_of_lt h) (congrArg Fin.val r)) _ _
  have same : history w y (i.val+1)=history w z (i.val+1) := by
    rw [update,update]
    unfold action y z
    rw [pre,pre,Function.update_self,Function.update_self]
    unfold menu at e
    rw [e]
  have post : ∀ j : Fin k,i.val+1≤j.val → y j=z j := by
    intro j h
    have r : j≠i := fun a => by have u := congrArg Fin.val a;omega
    simp [y,z,r]
  have a := congrFun (inject_cut ok (coalesce i.isLt same post)) i
  simpa [y,z] using a

def Pins (x : Addr k) (F : Finset (Fin k)) (y : Addr k) := ∀ j∈F,y j=x j
def Stable (w : Writer k H) (x : Addr k) (t : ℕ) (F : Finset (Fin k)) :=
  ∀ y,Pins x F y → ∀ i : Fin k,i.val<t → menu w y i=menu w x i

theorem self_pins (x : Addr k) (F : Finset (Fin k)) : Pins x F x :=
  fun _ _ => rfl

theorem weaker (s : F⊆G) (h : Pins x G y) : Pins x F y :=
  fun i m => h i (s m)

theorem restrict_cell (s : F⊆G) (h : Stable w x t F) : Stable w x t G :=
  fun _ a => h _ (weaker s a)

theorem cross (ok : Fits (pipeline w p) k q) (cell : Stable w x t F)
    (hy : Pins x F y) (hz : Pins x F z) {i j : Fin k}
    (hi : i.val<t) (hj : j.val<t)
    (e : action w y i=action w z j) : i=j := by
  by_contra neq
  let v := Function.update z i (y i)
  have hv : Pins x F v := by
    intro l m
    by_cases h : l=i
    · subst l;exact (Function.update_self _ _ _).trans (hy i m)
    exact (Function.update_of_ne h _ _).trans (hz l m)
  have yi : action w v i=action w y i := by
    change menu w v i (v i)=menu w y i (y i)
    rw [cell _ hv i hi,cell _ hy i hi,show v i=y i from Function.update_self _ _ _]
  have zj : action w v j=action w z j := by
    change menu w v j (v j)=menu w z j (z j)
    rw [cell _ hv j hj,cell _ hz j hj,show v j=z j from Function.update_of_ne (Ne.symm neq) _ _]
  exact neq (inject_actions ok v (yi.trans (e.trans zj.symm)))

/-- One physical membership query can be frozen by fixing at most one
more digit. Simultaneous independent causes would violate freshness. -/
theorem one_pin (ok : Fits (pipeline w p) k q) (cell : Stable w x t F)
    (ht : t≤k) (a : Fin H) :
    ∃ G : Finset (Fin k), F⊆G ∧ G.card≤F.card+1 ∧
      (∀ i∈G,i∉F → i.val<t) ∧
      ∀ z,Pins x G z → sense (history w z t) a=sense (history w x t) a := by
  by_cases h : ∃ y,Pins x F y ∧ a∈history w y t
  · obtain ⟨y,hy,m⟩ := h
    obtain ⟨i,hi,e⟩ := (membership w y ht a).mp m
    have unique : ∀ z,Pins x F z → (a∈history w z t ↔ menu w x i (z i)=a) := by
      intro z hz
      rw [membership _ _ ht,←cell _ hz i hi]
      constructor
      · rintro ⟨j,hj,f⟩
        have r := cross ok cell hy hz hi hj (e.trans f.symm)
        subst j
        exact f
      exact fun u => ⟨i,hi,u⟩
    refine ⟨insert i F,subset_insert _ _,card_insert_le _ _,?_,?_⟩
    · intro j m h;rw [(mem_insert.mp m).resolve_right h];exact hi
    intro z hz
    have sub := weaker (subset_insert i F) hz
    simp only [sense,unique _ sub,unique _ (self_pins _ _),hz i (mem_insert_self _ _)]
  refine ⟨F,Subset.rfl,by omega,fun _ m h => False.elim (h m),?_⟩
  intro z hz
  have ne : ∀ v,Pins x F v → a∉history w v t := fun v hv m => h ⟨v,hv,m⟩
  simp [sense,ne _ hz,ne _ (self_pins _ _)]

theorem pin_tree {A : Type} (ok : Fits (pipeline w p) k q) (ht : t≤k)
    (r : Tree (Fin H) A) (cell : Stable w x t F) :
    ∃ G : Finset (Fin k), F⊆G ∧ G.card≤F.card+r.cost (sense (history w x t)) ∧
      (∀ i∈G,i∉F → i.val<t) ∧
      ∀ z,Pins x G z → r.out (sense (history w z t))=r.out (sense (history w x t)) := by
  induction r generalizing F with
  | leaf _ => exact ⟨F,Subset.rfl,le_rfl,fun _ m h => False.elim (h m),fun _ _ => rfl⟩
  | ask a n ih =>
    obtain ⟨L,sub,h1,orig,same⟩ := one_pin ok cell ht a
    obtain ⟨D,s,h2,past,out⟩ := ih (sense (history w x t) a) (restrict_cell sub cell)
    refine ⟨D,sub.trans s,?_,?_,?_⟩
    · rw [Tree.cost];omega
    · intro i m no;by_cases h : i∈L
      · exact orig i h no
      exact past i m h
    intro z hz
    rw [Tree.out,Tree.out,same z (weaker s hz)]
    exact out z hz

#print axioms two_choices
#print axioms self_pins
#print axioms weaker
#print axioms restrict_cell
#print axioms cross
#print axioms one_pin
#print axioms pin_tree
end Timing
