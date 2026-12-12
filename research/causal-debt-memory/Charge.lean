import Protocol
namespace Flush
open Finset
open scoped Classical

variable {L : Type} {X : Family L} {s d r l M : ℕ}

noncomputable def trim (D : Finset L) (d : ℕ) :=
  Classical.choose (exists_subset_card_eq (min_le_right d D.card))

theorem trim_spec (D : Finset L) (d : ℕ) :
    trim D d⊆D ∧ (trim D d).card=min d D.card :=
  Classical.choose_spec (exists_subset_card_eq (min_le_right d D.card))

variable [DecidableEq L] {Q : Finset L} {p : Program X M}

def bucket (X : Family L) (Q R : Finset L) := X.filter (fun B => B ∩ Q=R)

noncomputable def cost (X : Family L) (Q : Finset L) (d : ℕ) :=
  ∑ R∈Q.powerset,price (bucket X Q R) d

theorem bucket_size (u : Uniform X s) (Q R : Finset L) : Uniform (bucket X Q R) s :=
  fun _ h => u _ (mem_filter.mp h).1

def signature (p : Program X M) (Q : Finset L) (m : Fin M) :=
  Q.filter fun j => p.answer m (some j)=true

theorem signature_ok (ok : Legal p Q r l) (x : ↥X) :
    signature p Q (p.tag x)=x.val ∩ Q := by
  ext j
  rw [signature,mem_filter,mem_inter]
  by_cases h : j∈Q
  · rw [(ok.after x (some j) h).1,reply,decide_eq_true_eq]
    tauto
  tauto

theorem group_charge (u : Uniform X s) (ok : Legal p Q r l) (R : Finset L) :
    price (bucket X Q R) (s-r)≤(univ.filter fun m => signature p Q m=R).card := by
  let T := univ.filter fun m => signature p Q m=R
  let A := T.filter fun m => s-r≤(p.late m none).card
  let F := A.image fun m => trim (p.late m none) (s-r)
  have cover : Hits (bucket X Q R) (s-r) F := by
    constructor
    · intro D h
      obtain ⟨m,hA,rfl⟩ := mem_image.mp h
      exact (trim_spec _ _).2.trans (min_eq_left (mem_filter.mp hA).2)
    intro B g
    obtain ⟨m,e⟩ := mem_filter.mp g
    let x : ↥X := ⟨B,m⟩
    have t : p.tag x∈T := mem_filter.mpr ⟨mem_univ _,(signature_ok ok x).trans e⟩
    have a : p.tag x∈A := mem_filter.mpr ⟨t,debt_bound u ok x⟩
    refine ⟨_,mem_image.mpr ⟨p.tag x,a,rfl⟩,?_⟩
    apply (trim_spec _ _).1.trans
    rw [owed ok x none (by trivial)]
    exact sdiff_subset
  exact (minimal cover).trans (card_image_le.trans (card_filter_le _ _))

theorem charge_labels (u : Uniform X s) (ok : Legal p Q r l) :
    cost X Q (s-r)≤M := by
  have maps : Set.MapsTo (signature p Q) ↑(univ : Finset (Fin M)) ↑Q.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  have g := card_eq_sum_card_fiberwise maps
  rw [card_univ,Fintype.card_fin] at g
  apply le_trans _ g.ge
  exact sum_le_sum fun R _ => group_charge u ok R

theorem no_question (X : Family L) (d : ℕ) : cost X ∅ d=price X d := by
  have e : bucket X ∅ ∅=X := by ext; simp [bucket]
  rw [cost,powerset_empty,sum_singleton,e]

#print axioms trim_spec
#print axioms bucket_size
#print axioms signature_ok
#print axioms group_charge
#print axioms charge_labels
#print axioms no_question
end Flush
