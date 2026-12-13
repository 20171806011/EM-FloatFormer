import Construct
namespace Revise
open Finset
noncomputable section
variable {d r W : ℕ} {U : Type}

def canSee (X : Bits d) (r W : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, ∃ F : Driver d U, ∃ q : U → Tree d, ∃ u : U,
    Fintype.card U≤W ∧ budget q r ∧ correct F q (u,X)
def canHide (X : Bits d) (r W : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, ∃ f : Blind d U, ∃ q : U → Tree d, ∃ u : U,
    Fintype.card U≤W ∧ budget q r ∧ correct (forget f) q (u,X)

theorem choose_slots (d r : ℕ) : ∃ P : Bits d, P.card=min d r := by
  have h : min d r≤(univ : Bits d).card := by simp
  obtain ⟨P,_,l⟩ := exists_subset_card_eq h
  exact ⟨P,l⟩

theorem price_visible (X : Bits d) : canSee X r W ↔ d-r+1≤W := by
  constructor
  · rintro ⟨V,_,F,q,u,c,b,g⟩
    exact (visible_lower g b).trans c
  · intro cap
    obtain ⟨P,p⟩ := choose_slots d r
    refine ⟨Counter Pᶜ,inferInstance,revise Pᶜ,countTree P,weight Pᶜ X,?_,?_,count_correct P X⟩
    · rw [count_size];omega
    · exact fun u => (count_depth P u).trans (by omega)

theorem price_blind (X : Bits d) : canHide X r W ↔ 2^(d-r)≤W := by
  constructor
  · rintro ⟨V,_,f,q,u,c,b,g⟩
    exact (blind_lower g b).trans c
  · intro cap
    obtain ⟨P,p⟩ := choose_slots d r
    refine ⟨Record Pᶜ,inferInstance,replace Pᶜ,recordTree P,save Pᶜ X,?_,?_,record_correct P X⟩
    · rw [record_size,show d-P.card=d-r by omega];exact cap
    · exact fun u => (record_depth P u).trans (by omega)

/-- Initialization without reading X is different: the empty history may already be queried. -/
theorem unknown_start (F : Driver d U) (q : U → Tree d) (u : U)
    (cap : budget q r) (all : ∀ X, correct F q (u,X)) : d≤r := by
  have sub : univ⊆zeroPath (q u) := by
    intro i _
    by_contra miss
    have z : read (q u) ∅=true ↔ (∅ : Bits d).Nonempty :=
      all ∅ _ (empty_path ..)
    have a : read (q u) {i}=true :=
      (all {i} _ (empty_path ..)).mpr (singleton_nonempty i)
    rw [path_same _ _ (by simpa using miss)] at a
    exact not_nonempty_empty (z.mp a)
  have t := (card_le_card sub).trans ((path_bound _).trans (cap u))
  simpa using t

theorem scan_only (d : ℕ) :
    ∃ f : Blind d Unit, ∃ q : Unit → Tree d, budget q d ∧ ∀ X, correct (forget f) q ((),X) := by
  let f : Blind d Unit := fun _ _ _ => ()
  let q : Unit → Tree d := fun _ => scan false (univ : Bits d).toList
  refine ⟨f,q,fun u => by simp [q,depth_scan],?_⟩
  intro X t _
  exact probe_rest (P:=univ) false t.2 (by simp)

theorem extremes (X : Bits d) (W : ℕ) :
    (canHide X 0 W ↔ 2^d≤W) ∧ (canSee X 0 W ↔ d+1≤W) ∧
    (canHide X d W ↔ 1≤W) ∧ (canSee X d W ↔ 1≤W) := by
  simp [price_visible,price_blind]

theorem concrete (X : Bits 64) :
    canHide X 4 (2^60) ∧ ¬canHide X 4 (2^59) ∧
    canSee X 4 (2^6) ∧ ¬canSee X 4 (2^5) := by
  rw [price_blind,price_blind,price_visible,price_visible]
  decide

#print axioms choose_slots
#print axioms price_visible
#print axioms price_blind
#print axioms unknown_start
#print axioms scan_only
#print axioms extremes
#print axioms concrete
end
end Revise
