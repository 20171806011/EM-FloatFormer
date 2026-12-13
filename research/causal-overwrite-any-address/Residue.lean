import Triangle
namespace Revise
open Finset
noncomputable section
variable {d r W : ℕ} {U : Type} {F : Probe d U} {p : State d U} {q : U → Tree d}
  {A : Bits d} {T : Finset U}

/-- At least three distinct names not admitting the empty vector. -/
theorem triangle_card (h : quiet F p A) (large : 3≤A.card)
    (inT : ∀ X : Bits d, X⊆A → X.Nonempty → ∀ z, reaches F p z X → z∈T) :
    3≤T.card := by
  classical
  by_contra! small
  choose f yes using fun i : Fin d => any_raw F p {i}
  have ht : Set.MapsTo f ↑A ↑T := fun i a =>
    inT {i} (by simpa using (show i∈A from a)) (by simp) _ (yes i)
  obtain ⟨i,a,j,b,ij,s⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show T.card<A.card by omega) ht
  obtain ⟨k,c,ki,kj⟩ := avoid_two large i j
  have x := yes i
  have y : reaches F p (f i) {j} := s.symm ▸ yes j
  have noik := excludes_pair h b c ij ki.symm kj.symm x y
  obtain ⟨v,e⟩ := any_raw F p {i,k}
  have nv : f i≠v := by intro q;rw [←q] at e;exact noik e
  have a1 : f i∈T := ht a
  have a2 : v∈T := inT {i,k}
    (by intro l g;simp at g;rcases g with rfl|rfl <;> assumption) (by simp) _ e
  have eq : ({f i,v} : Finset U)=T := by
    apply eq_of_subset_of_card_le
    · intro l g;simp at g;rcases g with rfl|rfl <;> assumption
    · rw [card_pair nv];omega
  have all : coverPos F p A (f i) v := by
    intro X S n z g
    have a3 := inT X S n z g
    rw [←eq] at a3
    simpa using a3
  exact triangle h all a b c ij ki.symm kj.symm x y

theorem union_cap (q : U → Tree d) (cap : budget q r) (Z : Finset U) :
    (Z.biUnion fun z => zeroPath (q z)).card≤Z.card*r := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert u Z m ih =>
    rw [biUnion_insert,card_insert_of_notMem m,Nat.succ_mul]
    have a := (path_bound _).trans (cap u)
    exact (card_union_le ..).trans (by omega)

/-- A dimension-free lower envelope on the number of names outside the zero fiber. -/
def positiveFloor (n : ℕ) := if n=0 then 0 else if n≤2 then 1 else 3

theorem residual_floor [Fintype U] (ok : soundP F q p) (cap : budget q r) :
    ∃ z, 1≤z ∧ z+positiveFloor (d-z*r)≤Fintype.card U := by
  classical
  let Z := univ.filter fun z => reaches F p z ∅
  let A := (Z.biUnion fun z => zeroPath (q z))ᶜ
  have sub : d-Z.card*r≤A.card := by
    unfold A
    rw [card_compl,Fintype.card_fin]
    exact Nat.sub_le_sub_left (union_cap q cap Z) _
  have h : quiet F p A := by
    intro z g X S n w
    exact zero_hidden ok g w n (fun i m paths => mem_compl.mp (S m)
      (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,g⟩,paths⟩))
  have inT : ∀ X : Bits d, X⊆A → X.Nonempty → ∀ z, reaches F p z X → z∈Zᶜ := by
    intro X S n z w
    exact mem_compl.mpr (fun b => h z (mem_filter.mp b).2 X S n w)
  obtain ⟨v,e⟩ := any_raw F p ∅
  have pos : 0<Z.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  refine ⟨Z.card,pos,?_⟩
  have total := card_le_univ Z
  have rest : Zᶜ.card=Fintype.card U-Z.card := card_compl _
  unfold positiveFloor
  split
  · omega
  split
  · obtain ⟨i,c⟩ := card_pos.mp (show 0<A.card by omega)
    obtain ⟨z,w⟩ := any_raw F p {i}
    have nonzero : 0<Zᶜ.card := card_pos.mpr
      ⟨z,inT {i} (by simpa using c) (by simp) _ w⟩
    omega
  · have m := triangle_card h (by omega) inT
    omega

theorem three_name_limit (X : Bits d) (h : canProbe X r 3) :
    d≤max (2*r+2) (3*r) := by
  obtain ⟨V,l,G,t,u,c,b,g⟩ := h
  obtain ⟨z,le,a⟩ := residual_floor g b
  have q : z=1 ∨ z=2 ∨ z=3 := by omega
  rcases q with rfl|rfl|rfl <;> unfold positiveFloor at a <;>
    split at a <;> first | omega | (split at a <;> omega)

theorem price_three (X : Bits d) : canProbe X 0 3 ↔ d≤2 := by
  constructor
  · intro h;simpa using three_name_limit X h
  · intro h;exact addressed_upper X (by omega)

theorem exact_four (X : Bits d) (range : d=3 ∨ d=4) :
    canProbe X 0 4 ∧ ¬canProbe X 0 3 := by
  rw [price_three]
  refine ⟨paired_upper X ?_,by omega⟩
  rw [show (d-0+1)/2=2 by omega]
  decide

theorem four_gap (X : Bits 4) :
    canProbe X 0 4 ∧ ¬canProbe X 0 3 ∧ canSee X 0 5 ∧ ¬canSee X 0 4 := by
  rw [price_three,price_visible,price_visible]
  exact ⟨(exact_four X (Or.inr rfl)).1,by decide⟩

theorem five_with_one_read (X : Bits 5) :
    canProbe X 1 4 ∧ ¬canProbe X 1 3 := by
  refine ⟨paired_upper X (by decide),fun h => ?_⟩
  exact (by decide : ¬ 5≤max (2*1+2) (3*1)) (three_name_limit X h)

#print axioms triangle_card
#print axioms union_cap
#print axioms residual_floor
#print axioms three_name_limit
#print axioms price_three
#print axioms exact_four
#print axioms four_gap
#print axioms five_with_one_read
end
end Revise
