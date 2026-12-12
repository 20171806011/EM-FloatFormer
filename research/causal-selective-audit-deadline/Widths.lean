import Blowup
namespace Patch
open Finset
variable {K : Type} [Fintype K] [DecidableEq K] {N : Graph}
variable {T c : ℕ}

def price (K : Type) [Fintype K] (c : ℕ) :=
  3 * Fintype.card (Node K) + c * Fintype.card K

/-- The order runs from high to low group labels. At a nonempty suffix
all groups strictly below its largest label occur in full. -/
theorem reverse_schedule (K : Type) [Fintype K] [DecidableEq K]
    (upper : Narrow N c) : Achievable (jobs K N) 1 (price K c) := by
  classical
  obtain ⟨p,sorted⟩ := ordered (fun i : Node K => 32-i.1.val)
  refine ⟨p,?_⟩
  intro k lt
  let U := late p k
  have size : U.card=Fintype.card (Node K)-k := late_size p lt.le
  have live : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,m,big⟩ := exists_max_image U (fun i => i.1.val) live
  let m0 := a.1
  let whole : Finset G := univ.filter fun x : G => x.val<m0.val
  have all (i : Node K) (h : i.1.val<m0.val) : i∈U := by
    by_contra no
    change i∉late p k at no
    change a∈late p k at m
    rw [mem_late] at no m
    have contra := sorted i a (by omega)
    have at0 : i.1.val<a.1.val := h
    have lim : a.1.val<32 := a.1.isLt
    omega
  have sub : expand K whole ⊆ U := by
    intro i hi
    exact all i (mem_filter.mp (mem_product.mp hi).1).2
  have wholeN : whole.card=m0.val := by
    have eq : ∀ v : G, (univ.filter fun x : G => x.val<v.val).card=v.val := by decide +kernel
    exact eq m0
  have strict : expand K whole ⊂ U := by
    apply (ssubset_iff_of_subset sub).mpr
    refine ⟨a,m,?_⟩
    intro h
    exact (Nat.lt_irrefl _) (mem_filter.mp (mem_product.mp h).1).2
  have count := card_lt_card strict
  rw [expanded,wholeN] at count
  have inc : U.biUnion (jobs K N) ⊆ U ∪ expand K (spill N m0) := by
    intro j h
    obtain ⟨i,mem,valid⟩ := mem_biUnion.mp h
    rcases (mem_jobs _ _).mp valid with eq|g
    · exact mem_union.mpr (Or.inl (eq ▸ mem))
    by_cases prev : j.1.val<m0.val
    · exact mem_union.mpr (Or.inl (all j prev))
    refine mem_union.mpr (Or.inr (mem_product.mpr ⟨mem_sdiff.mpr ⟨?_,?_⟩,mem_univ _⟩))
    · exact mem_biUnion.mpr ⟨i.1,mem_filter.mpr ⟨mem_univ _,big i mem⟩,g⟩
    · exact fun a => prev (mem_filter.mp a).2
  have debtSize := (card_le_card inc).trans (card_union_le _ _)
  rw [expanded] at debtSize
  have extra := Nat.mul_le_mul_right (Fintype.card K) (upper m0)
  rw [Nat.add_mul,Nat.mul_assoc] at extra
  change (k+1)*3+(U.biUnion (jobs K N)).card≤price K c+1
  unfold price
  omega

theorem first_bound [Nonempty K] (reg : Regular N)
    (ok : Achievable (jobs K N) 1 T) : price K 5 ≤ T := by
  obtain ⟨p,lim⟩ := ok
  let k := Fintype.card (Node K)-1
  have pos : 0<Fintype.card (Node K) := Fintype.card_pos
  have lt : k<Fintype.card (Node K) := by unfold k;omega
  have size := late_size p lt.le
  have live : (late p k).Nonempty := card_pos.mp (by omega)
  obtain ⟨i,m⟩ := live
  have part : jobs K N i ⊆ debt (jobs K N) p k :=
    fun j g => mem_biUnion.mpr ⟨i,m,g⟩
  have bound := card_le_card part
  rw [graph_weight reg] at bound
  have cut := lim k lt
  change (k+1)*3+_≤_ at cut
  unfold price k at *
  omega

theorem spread [Nonempty K] (reg : Regular N) (growth : Dilates N)
    (U : Finset (Node K)) (size : U.card=Fintype.card K+1) :
    9*Fintype.card K+1 ≤ (U.biUnion (jobs K N)).card := by
  let L := U.image Prod.fst
  let H := L.biUnion N
  have pos : 0<Fintype.card K := Fintype.card_pos
  have two : 1<L.card := by
    have sub : U ⊆ expand K L := fun i h =>
      mem_product.mpr ⟨mem_image.mpr ⟨i,h,rfl⟩,mem_univ _⟩
    have count := card_le_card sub
    rw [expanded] at count
    by_contra! h
    have b := Nat.mul_le_mul_right (Fintype.card K) h
    omega
  have inc (x y : G) (a : x ∈ L) (b : y ∈ L) :
      (N x ∪ N y).card ≤ H.card := by
    apply card_le_card
    intro z g
    rcases mem_union.mp g with h|h
    · exact mem_biUnion.mpr ⟨x,a,h⟩
    · exact mem_biUnion.mpr ⟨y,b,h⟩
  rw [collect]
  change _ ≤ (U ∪ expand K H).card
  by_cases no : Disjoint U (expand K H)
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
    have s := Nat.mul_le_mul_right (Fintype.card K) ((growth x y ne).1.trans (inc x y hx hy))
    rw [card_union_of_disjoint no,expanded]
    omega
  · rw [disjoint_left] at no
    push Not at no
    obtain ⟨i,m,h⟩ := no
    obtain ⟨y,g,edge⟩ := mem_biUnion.mp (mem_product.mp h).1
    have touched : i.1∈L := mem_image.mpr ⟨i,m,rfl⟩
    have ne : i.1≠y := fun eq => reg.no y (eq ▸ edge)
    have b := ((growth _ _ ne).2 edge).trans (inc _ _ touched g)
    have high := Nat.mul_le_mul_right (Fintype.card K) b
    have contain : expand K H ⊆ U ∪ expand K H := subset_union_right
    have lim := card_le_card contain
    rw [expanded] at lim
    omega

theorem second_bound [Nonempty K] (reg : Regular N) (growth : Dilates N)
    (ok : Achievable (jobs K N) 1 T) : price K 6 ≤ T := by
  obtain ⟨p,lim⟩ := ok
  let k := Fintype.card (Node K)-(Fintype.card K+1)
  have pos : 0<Fintype.card K := Fintype.card_pos
  have n := node_count K
  have lt : k<Fintype.card (Node K) := by unfold k;omega
  have size := late_size p lt.le
  have eq : (late p k).card=Fintype.card K+1 := by unfold k at *;omega
  have bound := spread reg growth _ eq
  have cut := lim k lt
  change (k+1)*3+((late p k).biUnion (jobs K N)).card≤T+1 at cut
  unfold price k at *
  omega

#print axioms reverse_schedule
#print axioms first_bound
#print axioms spread
#print axioms second_bound
end Patch
