import Coordinates
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {H Z : Finset J} {n : ℕ}

structure Scales (H : Finset J) (n : ℕ) : Prop where
  heavy : H.card+1=2*n
  light : (univ \ H).card=2*n

def negs (A : Finset J) (w : Truth J) := A.filter fun j => w j=false
def charge (H : Finset J) (w : Truth J) : ℕ :=
  2*(negs H w).card+(negs (univ \ H) w).card
def weighted (H : Finset J) (n : ℕ) : Book J :=
  univ.filter (fun w => charge H w≤2*n)
def positive (Q : Board J) : Finset J :=
  univ.filter (fun j => (j,true)∈Q ∧ (j,false)∉Q)
def flipSet (Z : Finset J) : Truth J := fun j => decide (j∉Z)

theorem scale_size (sizes : Scales H n) : Fintype.card J+1=4*n := by
  have e := card_sdiff_add_card_eq_card (subset_univ H)
  rw [card_univ] at e
  have a := sizes.heavy
  have c := sizes.light
  omega

theorem scales_exist (sizeJ : Fintype.card J+1=4*n) :
    ∃ H : Finset J, Scales H n := by
  obtain ⟨G,sub,e⟩ := exists_subset_card_eq
    (show 2*n-1≤(univ : Finset J).card by rw [card_univ];omega)
  exact ⟨G,by constructor;omega;rw [card_sdiff_of_subset sub,card_univ];omega⟩

theorem weighted_live (H : Finset J) (n : ℕ) : (weighted H n).Nonempty := by
  refine ⟨(fun _ => true),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simp [charge,negs]

omit [Fintype J] in
theorem neg_flip (A Z : Finset J) : negs A (flipSet Z)=A ∩ Z := by
  ext i
  simp [negs,flipSet]

/-- Flip all requested light positions, and just enough heavy positions
to oppose at least half the requested positions in total. -/
theorem interrupt (sizes : Scales H n) (P : Finset J) :
    ∃ Z⊆P, P.card≤2*Z.card ∧ flipSet Z∈weighted H n := by
  let A := P ∩ H
  let B := P \ H
  have span : B.card+A.card=P.card := card_sdiff_add_card_inter P H
  have ah := card_le_card (show A⊆H from inter_subset_right)
  have bl := card_le_card (show B⊆univ \ H from fun _ h =>
    mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩)
  have a := sizes.heavy
  have l := sizes.light
  let q := (A.card-B.card+1)/2
  have qle : q≤A.card := by unfold q;omega
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq qle
  have inside (j : J) (m : j∈T) : j∈P ∧ j∈H := mem_inter.mp (sub m)
  have apart : Disjoint T B := disjoint_left.mpr
    (fun j m h => (mem_sdiff.mp h).2 (inside j m).2)
  have heavy : H ∩ (T ∪ B)=T := by
    ext i
    simp only [mem_inter,mem_union,B,mem_sdiff]
    exact ⟨by grind,fun h => ⟨(inside i h).2,Or.inl h⟩⟩
  have light : (univ \ H) ∩ (T ∪ B)=B := by
    ext i
    simp only [mem_inter,mem_union,B,mem_sdiff,mem_univ,true_and]
    have g : i∈T → i∈H := fun h => (inside i h).2
    grind
  refine ⟨T ∪ B,union_subset (fun i h => (inside i h).1) sdiff_subset,?_,?_⟩
  · rw [card_union_of_disjoint apart,eq]
    unfold q
    omega
  · apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [charge,neg_flip,neg_flip,heavy,light,eq]
    unfold q
    omega

theorem opposes_board (Q : Board J) (sub : Z⊆positive Q)
    (many : (positive Q).card≤2*Z.card) :
    Fintype.card J≤dist Q (ideal (flipSet Z)) := by
  have byrow (j : J) : 1+2*(if j∈Z then 1 else 0) ≤
      fee Q j (flipSet Z j)+(if j∈positive Q then 1 else 0) := by
    by_cases g : j∈Z
    · obtain ⟨a,c⟩ := (mem_filter.mp (sub g)).2
      simp [fee,flipSet,positive,g,a,c]
    · by_cases a : (j,true)∈Q <;> by_cases c : (j,false)∈Q <;>
        simp [fee,flipSet,positive,g,a,c]
  have lo := sum_le_sum (s:=(univ : Finset J)) (fun j _ => byrow j)
  have count (T : Finset J) : (∑ j, if j∈T then 1 else 0)=T.card := by
    rw [←card_filter,filter_mem_eq_inter,univ_inter]
  rw [sum_add_distrib,←mul_sum,count,sum_add_distrib,count,←physical_cost,
    sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_one] at lo
  omega

theorem exact_physical (sizes : Scales H n) : radius (weighted H n)=Fintype.card J := by
  obtain ⟨Q,fit⟩ := center (weighted H n)
  obtain ⟨Z,sub,many,hit⟩ := interrupt sizes (positive Q)
  have lo := (opposes_board Q sub many).trans (fit _ hit)
  exact le_antisymm ((cheap _).trans (Nat.sub_le _ _)) lo

#print axioms scale_size
#print axioms scales_exist
#print axioms weighted_live
#print axioms neg_flip
#print axioms interrupt
#print axioms opposes_board
#print axioms exact_physical
end Reveal
