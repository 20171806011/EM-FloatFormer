import Std
set_option autoImplicit false
namespace SweepBlocks

def Two {X : Type} (E : X → X → Prop) (i a b : X) : Prop :=
  a ≠ b ∧ ∀ z, E i z ↔ z = a ∨ z = b

def Symm {X : Type} (E : X → X → Prop) : Prop :=
  ∀ i j, E i j → E j i

def Meet {X : Type} (E : X → X → Prop) : Prop :=
  ∀ i j a, i ≠ j → E i a → E j a → ∀ b, E i b → E j b

theorem pair_from_two {X : Type} {E : X → X → Prop} {i a b : X}
    (exist : ∃ x y, Two E i x y) (hn : a ≠ b) (ha : E i a) (hb : E i b) :
    Two E i a b := by
  rcases exist with ⟨x,y,hxy,hrow⟩
  rcases (hrow a).mp ha with h|h
  · rcases (hrow b).mp hb with h'|h'
    · exact False.elim (hn (h.trans h'.symm))
    · simpa [h,h'] using (show Two E i x y from ⟨hxy,hrow⟩)
  · rcases (hrow b).mp hb with h'|h'
    · rw [h,h']
      exact ⟨Ne.symm hxy, fun z => (hrow z).trans or_comm⟩
    · exact False.elim (hn (h.trans h'.symm))

theorem second_neighbor {X : Type} {E : X → X → Prop} {i a : X}
    (exist : ∃ x y, Two E i x y) (ha : E i a) :
    ∃ b, Two E i a b := by
  rcases exist with ⟨x,y,hxy,hrow⟩
  rcases (hrow a).mp ha with h|h
  · exact ⟨y, by simpa [h] using (show Two E i x y from ⟨hxy,hrow⟩)⟩
  · exact ⟨x, by rw [h]; exact ⟨Ne.symm hxy, fun z => (hrow z).trans or_comm⟩⟩

theorem self_loop_forces_pair {X : Type} {E : X → X → Prop}
    (sym : Symm E) (meet : Meet E) (two : ∀ i, ∃ x y, Two E i x y)
    {i j : X} (hi : Two E i i j) : Two E j i j := by
  have hii := (hi.2 i).mpr (Or.inl rfl)
  have hij := (hi.2 j).mpr (Or.inr rfl)
  have hji := sym i j hij
  have hjj := meet i j i hi.1 hii hji j hij
  exact pair_from_two (two j) hi.1 hji hjj

theorem loopless_forces_four_cycle {X : Type} {E : X → X → Prop}
    (sym : Symm E) (meet : Meet E) (two : ∀ i, ∃ x y, Two E i x y)
    (noLoop : ∀ i, ¬ E i i) {i j k : X} (hi : Two E i j k) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
      Two E j i l ∧ Two E k i l ∧ Two E l j k := by
  have hij := (hi.2 j).mpr (Or.inl rfl)
  have hik := (hi.2 k).mpr (Or.inr rfl)
  have hji := sym i j hij
  have hki := sym i k hik
  obtain ⟨l,hl⟩ := second_neighbor (two j) hji
  have hjl := (hl.2 l).mpr (Or.inr rfl)
  have hkl := meet j k i hi.1 hji hki l hjl
  have hlj := sym j l hjl
  have hlk := sym k l hkl
  have hn1 : l ≠ j := fun he => noLoop j (he ▸ hjl)
  have hn2 : l ≠ k := fun he => noLoop k (he ▸ hkl)
  exact ⟨l,Ne.symm hl.1,hn1,hn2,hl,pair_from_two (two k) hl.1 hki hkl,
    pair_from_two (two l) hi.1 hlj hlk⟩

theorem unordered_pair (a b c d : Int) (hs : a+b=c+d) (hp : a*b=c*d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have hz : (a-c)*(a-d)=0 := by
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm c a]
    have ht : a*(c+d)=a*(a+b) := by rw [← hs]
    simp only [Int.mul_add] at ht
    omega
  rcases Int.mul_eq_zero.mp hz with h|h <;> omega

abbrev Z := Int × Int
def zadd (x y : Z) : Z := (x.1+y.1,x.2+y.2)
def conj (x : Z) : Z := (x.1,-x.2)
def zmul (x y : Z) : Z := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def power (x : Z) := x.1*x.1+x.2*x.2

def tap (side : Bool) (i j : Fin 4) : Z :=
  if (decide (i.val<2) : Bool) = decide (j.val<2) then (0,0)
  else if (i.val+j.val)%2=0 then if side then (1,2) else (4,2)
  else if side then (4,-2) else (1,-2)

def sum4 (f : Fin 4 → Z) : Z :=
  zadd (zadd (f 0) (f 1)) (zadd (f 2) (f 3))

def rowInner (side : Bool) (i j : Fin 4) : Z :=
  sum4 (fun k => zmul (tap side i k) (conj (tap side j k)))

set_option maxRecDepth 8000

theorem four_block_unitary : ∀ side : Bool, ∀ i j : Fin 4,
    tap side i j = tap side j i ∧
    rowInner side i j = (if i=j then (25,0) else (0,0)) ∧
    sum4 (tap side i) = (5,0) := by decide

theorem four_block_equal_balanced_gram : ∀ i j k : Fin 4,
    j ≠ k → zmul (tap false i j) (conj (tap false i k)) =
            zmul (tap true i j) (conj (tap true i k)) := by decide

def edited (side : Bool) (i : Fin 4) : Int :=
  power (sum4 (fun j => zmul (tap side 0 j) (if j=i then (1,0) else (2,0))))

theorem four_block_decisive_switch :
    2*(100-edited false 2)>75 ∧ 2*(100-edited false 3)≤75 ∧
    2*(100-edited true 2)≤75 ∧ 2*(100-edited true 3)>75 := by decide

theorem one_imbalance_gap (a b u v c : Int) :
    (a*u+b*v+c)-(b*u+a*v+c)=(a-b)*(u-v) := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega

#print axioms pair_from_two
#print axioms second_neighbor
#print axioms self_loop_forces_pair
#print axioms loopless_forces_four_cycle
#print axioms unordered_pair
#print axioms four_block_unitary
#print axioms four_block_equal_balanced_gram
#print axioms four_block_decisive_switch
#print axioms one_imbalance_gap
end SweepBlocks
