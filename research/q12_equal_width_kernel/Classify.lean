import Clique

namespace Q12WidthKernel
open Finset
variable {V : Type*} [DecidableEq V]

def AffineCut (B : Sym2 V → Bit) (g : V → Bit) (t : Bit) : Prop :=
  ∀ x y : V, x≠y → edge B x y=g x+g y+t

def Flat (B : Sym2 V → Bit) (t : Bit) : Prop := ∀ x y : V, x≠y → edge B x y=t

omit [DecidableEq V] in
theorem star_sum_formula (B : Sym2 V → Bit) (g : V → Bit) (t : Bit) (h : AffineCut B g t)
    (x : V) (S : Finset V) (hx : x∉S) :
    (∑ y ∈ S, edge B x y) = (S.card : Bit)*g x+(∑ y ∈ S, g y)+(S.card : Bit)*t := by
  calc
    _ = ∑ y ∈ S, (g x+g y+t) := by
      apply sum_congr rfl
      intro y hy
      exact h x y (by intro e; subst y; exact hx hy)
    _ = _ := by simp only [sum_add_distrib,sum_const,nsmul_eq_mul]

theorem choose_pair_succ (n : ℕ) : (n+1).choose 2=n.choose 2+n := by
  rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]

theorem true_clique_weight (B : Sym2 V → Bit) (hB : NoLoops B) (g : V → Bit) (t : Bit)
    (h : AffineCut B g t) (S : Finset V) :
    clique B S = ((S.card-1:ℕ):Bit)*(∑ x ∈ S, g x)+((S.card.choose 2 : ℕ):Bit)*t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [clique]
  | @insert x S hx ih =>
    rw [clique_insert B hB x S hx,ih,star_sum_formula B g t h x S hx,
      card_insert_of_notMem hx,sum_insert hx, Nat.add_sub_cancel_right,choose_pair_succ, Nat.cast_add]
    by_cases z : S.card=0
    · have E : S=∅ := card_eq_zero.mp z
      simp [E]
    · have C : ((S.card-1:ℕ):Bit)+1=(S.card:Bit) := by
        have nn : S.card-1+1=S.card := by omega
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun x : ℕ => (x:Bit)) nn
      linear_combination (∑ i ∈ S, g i)*C

theorem complete_width_forces_affine_cut [Fintype V]
    (B : Sym2 V → Bit) (hB : NoLoops B) (k : ℕ) (hk : 2≤k) (hn : k+2≤Fintype.card V)
    (a b c : V) (ba : b≠a) (ca : c≠a) (bc : b≠c) (hK : Kernel B k) :
    ∃ g t, AffineCut B g t := by
  exact affine_cut_representation B
    (fun u v x y h1 h2 h3 h4 h5 h6 =>
      four_distinct_rectangle B hB k hk hn hK u v x y h1 h2 h3 h4 h5 h6)
    a b c ba ca bc

theorem odd_factor_width_kernel [Fintype V] (B : Sym2 V → Bit) (hB : NoLoops B)
    (k : ℕ) (hk : 2≤k) (hn : k+2≤Fintype.card V)
    (a b c : V) (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (hfirst : ((k-1:ℕ):Bit)=0) :
    Kernel B k ↔ ∃ g t, AffineCut B g t ∧ ((k.choose 2 : ℕ):Bit)*t=0 := by
  constructor
  · intro H
    obtain ⟨g,t,h⟩ := complete_width_forces_affine_cut B hB k hk hn a b c ba ca bc H
    obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show k≤(univ : Finset V).card by rw [card_univ]; omega)
    have v := H S hS
    rw [true_clique_weight B hB g t h S,hS,hfirst,zero_mul,zero_add] at v
    exact ⟨g,t,h,v⟩
  · rintro ⟨g,t,h,z⟩ S hS
    rw [true_clique_weight B hB g t h S,hS,hfirst,zero_mul,zero_add,z]

theorem even_width_flat [Fintype V] (B : Sym2 V → Bit) (hB : NoLoops B)
    (k : ℕ) (hk : 2≤k) (hn : k+2≤Fintype.card V)
    (g : V → Bit) (t : Bit) (h : AffineCut B g t)
    (hK : Kernel B k) (hfirst : ((k-1:ℕ):Bit)=1) : Flat B t := by
  classical
  intro u v ne
  let D : Finset V := {u,v}
  have d : D.card=2 := by simp [D,ne]
  obtain ⟨S,sub,m⟩ := exists_subset_card_eq (show k-1≤((univ : Finset V)\D).card by
    rw [card_sdiff_of_subset (subset_univ D),card_univ,d]; omega)
  have U : u∉S := fun p => (mem_sdiff.mp (sub p)).2 (by simp [D])
  have V' : v∉S := fun p => (mem_sdiff.mp (sub p)).2 (by simp [D])
  have sz : S.card+1=k := by rw [m]; omega
  have A := hK (insert u S) (by rw [card_insert_of_notMem U,sz])
  have C := hK (insert v S) (by rw [card_insert_of_notMem V',sz])
  rw [true_clique_weight B hB g t h _,card_insert_of_notMem U,sz,hfirst,one_mul,sum_insert U] at A
  rw [true_clique_weight B hB g t h _,card_insert_of_notMem V',sz,hfirst,one_mul,sum_insert V'] at C
  have e : g u=g v := add_right_cancel (add_right_cancel (A.trans C.symm))
  rw [h u v ne,e,bit_cancel,zero_add]

omit [DecidableEq V] in
theorem flat_is_affine (B : Sym2 V → Bit) (t : Bit) (h : Flat B t) :
    AffineCut B (fun _ : V => 0) t := by
  intro x y ne
  simpa using h x y ne

theorem even_factor_width_kernel [Fintype V] (B : Sym2 V → Bit) (hB : NoLoops B)
    (k : ℕ) (hk : 2≤k) (hn : k+2≤Fintype.card V)
    (a b c : V) (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (hfirst : ((k-1:ℕ):Bit)=1) :
    Kernel B k ↔ ∃ t, Flat B t ∧ ((k.choose 2 : ℕ):Bit)*t=0 := by
  constructor
  · intro H
    obtain ⟨g,t,h⟩ := complete_width_forces_affine_cut B hB k hk hn a b c ba ca bc H
    have flat := even_width_flat B hB k hk hn g t h H hfirst
    obtain ⟨S,_,hS⟩ := exists_subset_card_eq (show k≤(univ : Finset V).card by rw [card_univ]; omega)
    have v := H S hS
    rw [true_clique_weight B hB _ t (flat_is_affine B t flat) S,hS,sum_const_zero,mul_zero,zero_add] at v
    exact ⟨t,flat,v⟩
  · rintro ⟨t,flat,z⟩ S hS
    rw [true_clique_weight B hB _ t (flat_is_affine B t flat) S,hS,sum_const_zero,mul_zero,zero_add,z]

theorem choose_pair_four_period (k : ℕ) :
    (((k+4).choose 2 : ℕ):Bit)=(k.choose 2:ℕ) := by
  have e : (k+4).choose 2=k.choose 2+4*k+6 := by
    change (k+1+1+1+1).choose 2=k.choose 2+4*k+6
    simp only [choose_pair_succ]
    omega
  rw [e,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  rw [show ((4:ℕ):Bit)=0 by decide, show ((6:ℕ):Bit)=0 by decide,zero_mul,add_zero,add_zero]

theorem choose_pair_mod_four (k : ℕ) :
    (k.choose 2:Bit) = ((k%4).choose 2:Bit) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k<4
    · rw [Nat.mod_eq_of_lt h]
    · have e : (k-4)+4=k := by omega
      calc
        _ = ((((k-4)+4).choose 2 : ℕ):Bit) := by rw [e]
        _ = ((k-4).choose 2:Bit) := choose_pair_four_period _
        _ = (((k-4)%4).choose 2:Bit) := ih _ (by omega)
        _ = _ := by rw [show (k-4)%4=k%4 by omega]

theorem cut_star_kills (B : Sym2 V → Bit) (g : V → Bit)
    (h : AffineCut B g 0) (a : V) (s : ∀ x : V, x≠a → edge B a x=0) : Flat B 0 := by
  have equal (x : V) : g x=g a := by
    by_cases e : x=a
    · rw [e]
    · have q := s x e
      rw [h a x (Ne.symm e),add_zero] at q
      exact (bit_eq_of_add_zero q).symm
  intro x y xy
  rw [h x y xy,equal x,equal y,bit_cancel,add_zero]

theorem affine_star_nonstar_kills (B : Sym2 V → Bit) (g : V → Bit) (t : Bit)
    (h : AffineCut B g t) (a b c : V) (ba : b≠a) (ca : c≠a) (bc : b≠c)
    (s : ∀ x : V, x≠a → edge B a x=0) (z : edge B b c=0) : Flat B 0 := by
  have B0 := s b ba
  have C0 := s c ca
  rw [h _ _ ba.symm] at B0
  rw [h _ _ ca.symm] at C0
  rw [h _ _ bc] at z
  have E := congrArg₂ (fun u v : Bit => u+v) B0 C0
  rw [zero_add] at E
  have a : (g a + g b + t) + (g a + g c + t) = g b+g c := by
    calc
      _ = (g a+g a)+(t+t)+(g b+g c) := by ring
      _ = _ := by rw [bit_cancel,bit_cancel,zero_add,zero_add]
  rw [a] at E
  rw [E,zero_add] at z
  rw [z] at h
  exact cut_star_kills B g h _ s

#print axioms star_sum_formula
#print axioms choose_pair_succ
#print axioms true_clique_weight
#print axioms complete_width_forces_affine_cut
#print axioms odd_factor_width_kernel
#print axioms even_width_flat
#print axioms flat_is_affine
#print axioms even_factor_width_kernel
#print axioms choose_pair_four_period
#print axioms choose_pair_mod_four
#print axioms cut_star_kills
#print axioms affine_star_nonstar_kills
end Q12WidthKernel
