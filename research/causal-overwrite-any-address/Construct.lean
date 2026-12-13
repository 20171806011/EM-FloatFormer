import Ambiguity
namespace Revise
open Finset
noncomputable section
variable {d r : ℕ} {U : Type}

/-- Only the constructive direction needs a canonical encoding invariant. -/
theorem invariant (F : Driver d U) (q : U → Tree d) (enc : Bits d → U)
    (step : ∀ X i b, F (enc X) i (decide (i∈X)) b=enc (write X i b))
    (test : ∀ X, read (q (enc X)) X=true ↔ X.Nonempty) (X : Bits d) :
    correct F q (enc X,X) := by
  intro t h
  obtain ⟨w,_,rfl⟩ := h
  induction w generalizing X with
  | nil => exact test _
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    have u : put F (enc X,X) i b=(enc (write X i b),write X i b) := Prod.ext (step ..) rfl
    rw [run,u]
    exact ih _ (by simp [within])

abbrev Record (A : Bits d) := ↥(A.powerset)

def save (A X : Bits d) : Record A := ⟨A ∩ X,mem_powerset.mpr inter_subset_left⟩
def replace (A : Bits d) : Blind d (Record A) := fun z i b => save A (write z.val i b)

theorem replace_exact (A X : Bits d) (i : Fin d) (b : Bool) :
    forget (replace A) (save A X) i (decide (i∈X)) b=save A (write X i b) := by
  apply Subtype.ext
  ext j
  cases b <;> simp [forget,replace,save,write] <;> grind

def recordTree (P : Bits d) (z : Record Pᶜ) : Tree d :=
  scan (decide z.val.Nonempty) P.toList

theorem record_depth (P : Bits d) : budget (recordTree P) P.card := by
  intro z
  rw [recordTree,depth_scan,length_toList]

theorem record_correct (P X : Bits d) :
    correct (forget (replace Pᶜ)) (recordTree P) (save Pᶜ X,X) := by
  apply invariant _ _ _ (replace_exact _)
  intro Y
  exact probe_rest _ _ _ (by exact decide_eq_true_iff)

theorem record_size (P : Bits d) : Fintype.card (Record Pᶜ)=2^(d-P.card) := by
  rw [Fintype.card_coe,card_powerset,card_compl,Fintype.card_fin]

abbrev Counter (A : Bits d) := Fin (A.card+1)
def weight (A X : Bits d) : Counter A :=
  ⟨(A ∩ X).card,Nat.lt_succ_of_le (card_le_card inter_subset_left)⟩

def tally (A : Bits d) (z : ℕ) (i : Fin d) (old b : Bool) :=
  if i∈A then z-old.toNat+b.toNat else z

def revise (A : Bits d) : Driver d (Counter A) :=
  fun z i old b => ⟨min (tally A z.val i old b) A.card,Nat.lt_succ_of_le (min_le_right ..)⟩

theorem weight_update (A X : Bits d) (i : Fin d) (b : Bool) :
    tally A (A∩X).card i (decide (i∈X)) b=(A∩write X i b).card := by
  by_cases h : i∈A
  · have ins : A∩insert i X=insert i (A∩X) := by ext j;by_cases e : j=i <;> simp [e,h]
    have del : A∩X.erase i=(A∩X).erase i := by ext j;simp;tauto
    by_cases x : i∈X
    · have y := mem_inter.mpr ⟨h,x⟩
      have p := card_pos.mpr (show (A∩X).Nonempty from ⟨i,y⟩)
      cases b
      · simp [write,tally,h,x,del,card_erase_of_mem y]
      · simp [write,tally,h,x];omega
    · have y : i∉A∩X := by simp [x]
      cases b
      · simp [write,tally,h,x]
      · simp [write,tally,h,x,ins,card_insert_of_notMem y]
  · have same : A∩write X i b=A∩X := by
      ext j;by_cases e : j=i <;> cases b <;> simp [e,h,write]
    rw [same,tally,ite_eq_right h]

theorem revise_exact (A X : Bits d) (i : Fin d) (b : Bool) :
    revise A (weight A X) i (decide (i∈X)) b=weight A (write X i b) := by
  apply Fin.ext
  change min (tally A (A∩X).card i (decide (i∈X)) b) _=_
  rw [weight_update,min_eq_left (card_le_card inter_subset_left)]
  rfl

def countTree (P : Bits d) (z : Counter Pᶜ) : Tree d :=
  scan (decide (0<z.val)) P.toList

theorem count_depth (P : Bits d) : budget (countTree P) P.card := by
  intro z
  rw [countTree,depth_scan,length_toList]

theorem count_correct (P X : Bits d) :
    correct (revise Pᶜ) (countTree P) (weight Pᶜ X,X) := by
  apply invariant _ _ _ (revise_exact _)
  intro Y
  exact probe_rest _ _ _ (by simp [weight,card_pos])

theorem count_size (P : Bits d) : Fintype.card (Counter Pᶜ)=d-P.card+1 := by
  rw [Fintype.card_fin,card_compl,Fintype.card_fin]

#print axioms invariant
#print axioms replace_exact
#print axioms record_depth
#print axioms record_correct
#print axioms record_size
#print axioms weight_update
#print axioms revise_exact
#print axioms count_depth
#print axioms count_correct
#print axioms count_size
end
end Revise
