import SplitBook
namespace Reveal
open Finset
variable {b : ℕ} {S : Book (Row b)} {k l : Mark b}

def wedge (k l : Mark b) : Finset (Row b) :=
  insert (Sum.inl k) (insert (Sum.inl l) (univ.image Sum.inr))

theorem wedge_size (batch : 2≤b) (ne : k≠l) : (wedge k l).card=b+1 := by
  have one : (Sum.inl k : Row b)∉insert (Sum.inl l) (univ.image Sum.inr) := by simp [ne]
  have two : (Sum.inl l : Row b)∉(univ.image Sum.inr) := by simp
  rw [wedge,card_insert_of_notMem one,card_insert_of_notMem two,
    card_image_of_injective _ Sum.inr_injective,card_univ,Fintype.card_fin]
  omega

theorem far_apart (batch : 2≤b) (d : groupBit k≠groupBit l) :
    b+1≤(diff (splitWord k) (splitWord l)).card := by
  have ne : k≠l := fun e => d (congrArg groupBit e)
  rw [←wedge_size batch ne]
  apply card_le_card
  intro j h
  apply (in_diff _ _ _).mpr
  simp only [wedge,mem_insert,mem_image] at h
  rcases h with rfl|rfl|⟨i,_,rfl⟩
  · simp [splitWord,ne]
  · simp [splitWord,ne.symm]
  exact d

theorem one_group (batch : 2≤b) (sub : S⊆splitBook b) (c : Bool)
    (same : ∀ i : Mark b, splitWord i∈S → groupBit i=c) : width S≤b := by
  obtain ⟨u,v,ne,p,q⟩ := opposes batch c
  let f := fun j : Row b => (j,match j with | .inl _ => false | .inr _ => c)
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have constant : (wedge u v).image f⊆flats S := by
    intro x m
    obtain ⟨j,h,rfl⟩ := mem_image.mp m
    apply (in_flats _ _).mpr
    intro w n
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub n)
    have a := same i n
    have r : u≠i := fun e => p ((congrArg groupBit e).trans a)
    have s : v≠i := fun e => q ((congrArg groupBit e).trans a)
    simp only [wedge,mem_insert,mem_image] at h
    rcases h with rfl|rfl|⟨t,_,rfl⟩
    · simp [f,belongs,splitWord,r]
    · simp [f,belongs,splitWord,s]
    · simp [f,belongs,splitWord,a]
  have t := card_le_card constant
  rw [card_image_of_injective _ inj,wedge_size batch ne] at t
  rw [width,split_dimension batch]
  omega

theorem proper_bound (batch : 2≤b) (sub : S⊂splitBook b) : width S≤2*b := by
  obtain ⟨w,m,miss⟩ := (ssubset_iff_of_subset sub.1).mp sub
  have below : S⊆(splitBook b).erase w := fun _ h =>
    mem_erase.mpr ⟨by intro e;subst w;exact miss h,sub.1 h⟩
  have sz := count_fresh (split_bad batch) m
  have n := split_private w m
  rw [split_width batch] at sz
  exact (width_mono below).trans (by omega)

theorem split_critical (batch : 2≤b) : Critical (splitBook b) b := by
  refine ⟨split_bad batch,?_⟩
  rintro A sub ⟨live,Q,r,fit,gap⟩
  have bound := proper_bound batch sub
  have last : r=1 := by
    by_cases zero : r=0
    · rw [zero,Nat.mul_zero] at gap fit
      exact (gap.not_ge (zero_center live fit).le).elim
    by_contra miss
    have mult := Nat.mul_le_mul_left b (show 2≤r by omega)
    omega
  rw [last,Nat.mul_one] at gap fit
  obtain ⟨w,m⟩ := live
  obtain ⟨k,_,rfl⟩ := mem_image.mp (sub.1 m)
  apply gap.not_ge
  apply one_group batch sub.1 (groupBit k)
  intro l n
  by_contra ne
  have g := pair_floor fit n m
  have h := far_apart batch ne
  omega

theorem split_radius (batch : 2≤b) : radius (splitBook b)=b+1 := by
  obtain ⟨Q,g⟩ := center (splitBook b)
  let k : Mark b := .inl 0
  let l : Mark b := .inr ⟨0,by omega⟩
  have lo := (far_apart batch (show groupBit k≠groupBit l by simp [k,l,groupBit])).trans
    (pair_floor g (present k) (present l))
  obtain ⟨B,pk⟩ := commit (Subset.refl _) (split_private (b:=b))
  have hi : Fits (splitBook b) B (b+1) := by
    intro w m
    have h := packed_cost pk w m
    rw [split_count,split_width batch,Nat.mul_one] at h
    omega
  exact le_antisymm (optimal hi) lo

theorem sharp_local (batch : 2≤b) :
    Local (splitBook b) b (b+1) ∧ ¬Rounded (splitBook b) b := by
  constructor
  · intro A sub lim
    apply (split_critical batch).2
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨sub,?_⟩
    intro eq
    rw [eq,split_count] at lim
    omega
  intro h
  exact no_bad.mp ((rounds (by omega)).mpr h) _ (Subset.refl _) (split_bad batch)

#print axioms wedge_size
#print axioms far_apart
#print axioms one_group
#print axioms proper_bound
#print axioms split_critical
#print axioms split_radius
#print axioms sharp_local
end Reveal
