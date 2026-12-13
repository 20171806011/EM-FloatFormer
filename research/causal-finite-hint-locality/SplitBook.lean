import Saturate
namespace Reveal
open Finset

abbrev Mark (b : ℕ) := Fin 2 ⊕ Fin b
abbrev Row (b : ℕ) := Mark b ⊕ Fin (b-1)
variable {b : ℕ}

def groupBit (k : Mark b) : Bool :=
  match k with
  | .inl _ => true
  | .inr _ => false

def splitWord (k : Mark b) : Truth (Row b)
  | .inl i => decide (i=k)
  | .inr _ => groupBit k

def splitBook (b : ℕ) : Book (Row b) := univ.image splitWord

theorem split_inj : Function.Injective (splitWord (b:=b)) := by
  intro u v e
  simpa [splitWord] using congrFun e (Sum.inl u)

theorem present (k : Mark b) : splitWord k∈splitBook b :=
  mem_image.mpr ⟨k,mem_univ _,rfl⟩

theorem split_count (b : ℕ) : (splitBook b).card=b+2 := by
  rw [splitBook,card_image_of_injective _ split_inj,card_univ]
  simp [Mark,Fintype.card_sum,Nat.add_comm]

theorem split_dimension (batch : 2≤b) : Fintype.card (Row b)=2*b+1 := by
  simp only [Row,Mark,Fintype.card_sum,Fintype.card_fin]
  omega

theorem opposes (batch : 2≤b) (c : Bool) :
    ∃ k l : Mark b, k≠l ∧ groupBit k≠c ∧ groupBit l≠c := by
  cases c with
  | false =>
    exact ⟨Sum.inl 0,Sum.inl 1,by simp,by simp [groupBit],by simp [groupBit]⟩
  | true =>
    refine ⟨Sum.inr ⟨0,by omega⟩,Sum.inr ⟨1,by omega⟩,?_,by simp [groupBit],by simp [groupBit]⟩
    intro e
    have g := congrArg Fin.val (Sum.inr.inj e)
    simp at g

theorem split_width (batch : 2≤b) : width (splitBook b)=2*b+1 := by
  have clear : flats (splitBook b)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨j,c⟩ h
    cases j with
    | inl i =>
      obtain ⟨k,_,_,ne,_⟩ := opposes batch (groupBit i)
      have d : i≠k := fun e => ne (congrArg groupBit e.symm)
      have x := sub_flat (present i) h
      have y := sub_flat (present k) h
      simp [belongs,splitWord,d] at x y
      grind
    | inr i =>
      obtain ⟨k,_,_,ne,_⟩ := opposes batch c
      exact ne ((belongs (splitWord k) (Sum.inr i) c).mp (sub_flat (present k) h))
  simp [width,clear,split_dimension batch]

theorem split_private (w : Truth (Row b)) (m : w∈splitBook b) :
    1≤(fresh (splitBook b) w).card := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp m
  apply card_pos.mpr
  refine ⟨(Sum.inl k,false),(fresh_rule (present k)).mpr ⟨by simp [belongs,splitWord],?_⟩⟩
  intro v h ne
  obtain ⟨l,_,rfl⟩ := mem_image.mp h
  have d : k≠l := fun e => ne (congrArg splitWord e.symm)
  simp [belongs,splitWord,d]

theorem split_bad (batch : 2≤b) : Bad (splitBook b) b :=
  single_votes (by omega) (Subset.refl _) (split_count b).ge split_private

#print axioms split_inj
#print axioms present
#print axioms split_count
#print axioms split_dimension
#print axioms opposes
#print axioms split_width
#print axioms split_private
#print axioms split_bad
end Reveal
