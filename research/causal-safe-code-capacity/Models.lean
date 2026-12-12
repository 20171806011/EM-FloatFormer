import Views
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

theorem cube_size (J : Type) [Fintype J] [DecidableEq J] :
    (univ : Book J).card=2^Fintype.card J := by
  rw [card_univ,Fintype.card_fun,Fintype.card_bool]

theorem cube_width (J : Type) [Fintype J] [DecidableEq J] :
    width (univ : Book J)=Fintype.card J := by
  have e : active (univ : Book J) = univ := by
    apply eq_univ_of_forall
    exact fun j => (in_active _).mpr ⟨fun _ => false,mem_univ _,fun _ => true,mem_univ _,by simp⟩
  rw [←active_card (univ_nonempty : (univ : Book J).Nonempty),e,card_univ]

def cut (d n : ℕ) : Truth (Fin d) := fun j => decide (j.val<n)
def prefixes (d : ℕ) : Book (Fin d) := (range (d+1)).image (cut d)

theorem cut_mem (d i : ℕ) (h : i≤d) : cut d i ∈ prefixes d :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

theorem prefixes_size (d : ℕ) : (prefixes d).card=d+1 := by
  have diff (i j : ℕ) (p : i<j) (q : j≤d) : cut d i≠cut d j := by
    intro e
    have f := congrFun e ⟨i,by omega⟩
    simp [cut,p] at f
  have inj : Set.InjOn (cut d) (↑(range (d+1)) : Set ℕ) := by
    intro i m j k e
    have a := mem_range.mp m
    have b := mem_range.mp k
    by_cases ij : i<j
    · exact (diff i j ij (by omega) e).elim
    by_cases ji : j<i
    · exact (diff j i ji (by omega) e.symm).elim
    omega
  rw [prefixes,card_image_of_injOn inj,card_range]

theorem prefixes_width (d : ℕ) : width (prefixes d)=d := by
  have a := cut_mem d 0 (by omega)
  have b := cut_mem d d (by omega)
  have e : active (prefixes d) = univ := by
    apply eq_univ_of_forall
    intro i
    exact (in_active _).mpr ⟨_,a,_,b,by simp [cut,i.isLt]⟩
  rw [←active_card ⟨_,a⟩,e,card_univ,Fintype.card_fin]

theorem prefixes_chain (d : ℕ) : Chain (prefixes d) := by
  have inside (i j : ℕ) (h : i≤j) : Between (cut d 0) (cut d j) (cut d i) := by
    intro k g
    simp [cut] at g ⊢
    omega
  refine ⟨_,cut_mem d 0 (by omega),?_⟩
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  exact (le_total i j).imp (inside i j) (inside j i)

abbrev FourRows := Fin 4
def bitword (t : ℕ) : Truth FourRows := fun j => t.testBit j.val
def face6 : Book FourRows := {bitword 0,bitword 15,bitword 1,bitword 3,bitword 5,bitword 7}
def cross6 : Book FourRows := {bitword 0,bitword 15,bitword 3,bitword 12,bitword 5,bitword 10}

theorem all_ends (C : Book FourRows) : Covers C (bitword 0) (bitword 15) := by
  have differs : ∀ i, bitword 0 i≠bitword 15 i := by decide +kernel
  exact fun _ _ j g => False.elim (differs j g)

theorem face_model : face6.Nonempty ∧ width face6=4 ∧ face6.card=6 ∧ Wide face6 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  apply shape_safe (all_ends _)
  left
  unfold Slab
  decide +kernel

theorem cross_model : cross6.Nonempty ∧ width cross6=4 ∧ cross6.card=6 ∧ Wide cross6 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  apply shape_safe (all_ends _)
  right
  refine ⟨bitword 3,bitword 12,bitword 5,bitword 10,by decide +kernel,?_,?_,?_⟩
  · unfold Covers Between
    decide +kernel
  · unfold Covers Between
    decide +kernel
  · decide +kernel

#print axioms cube_size
#print axioms cube_width
#print axioms cut_mem
#print axioms prefixes_size
#print axioms prefixes_width
#print axioms prefixes_chain
#print axioms all_ends
#print axioms face_model
#print axioms cross_model
end Reveal
