import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace Q4Ring
section Group
variable {ι G : Type*} [AddCommGroup G] [DecidableEq ι]

def repair (r : ι → G) (e : ι) (S : G) : ι → G :=
  fun i => r i - if i=e then S else 0

/-- A whole record is corrected by a vector S in an arbitrary additive group.
This includes product groups of phases. -/
theorem repair_sum (r : ι → G) (e : ι) (S : G) (arc : Finset ι) :
    ∑ i ∈ arc, repair r e S i =
      (∑ i ∈ arc, r i) - if e∈arc then S else 0 := by
  unfold repair
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']

theorem corrected_loop (r : ι → G) (e : ι) (all : Finset ι) (he : e∈all) :
    ∑ i ∈ all, repair r e (∑ j ∈ all, r j) i = 0 := by
  rw [repair_sum, ite_eq_left he, sub_self]

/-- A sealed single stale record is compelled to absorb the entire
reported loop residual. No per-tone bad-record choice. -/
theorem repair_forced (r x : ι → G) (e : ι) (all : Finset ι) (he : e∈all)
    (hx : ∑ j ∈ all, x j = 0)
    (match_other : ∀ j∈all, j≠e → x j=r j) :
    x e=repair r e (∑ j ∈ all, r j) e := by
  have key : (∑ j ∈ all.erase e, x j) = ∑ j ∈ all.erase e, r j := by
    apply Finset.sum_congr rfl
    intro i hi
    exact match_other i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have hR := Finset.sum_erase_add _ r he
  have hX := Finset.sum_erase_add _ x he
  rw [key, hx] at hX
  simp only [repair, ite_true]
  calc
    x e = x e - (∑ j ∈ all.erase e, r j) - x e := by
      conv_lhs => rw [←sub_zero (x e),←hX]
      abel
    _ = r e - (∑ j ∈ all.erase e, r j) - r e := by abel
    _ = r e - (∑ j ∈ all, r j) := by rw [←hR]; abel

theorem zero_closure_immutable (r : ι → G) (e : ι) : repair r e 0 = r := by
  funext i; simp [repair]

/-- A matched read tests a Boolean membership iff the closure
in its actual reporting group is nonzero. -/
theorem good_tone (R S : G) (h : S≠0) : R - S ≠ R := by
  intro he
  apply h
  calc
    S = R - (R-S) := by abel
    _ = 0 := by rw [he, sub_self]

theorem effect_only_its_image {H : Type*} [AddCommGroup H]
    (L : G →+ H) (R S : G) (h : L S=0) : L (R-S)=L R := by
  rw [map_sub,h,sub_zero]
end Group

/-- Read count of any binary branching reference procedure. Leaves can
have arbitrary labels; repeated leaf labels do not improve this bound. -/
inductive Tree where
  | stop
  | ask (left right : Tree)
def leaves : Tree → ℕ
  | .stop => 1
  | .ask l r => leaves l+leaves r
def depth : Tree → ℕ
  | .stop => 0
  | .ask l r => max (depth l) (depth r)+1
theorem binary_capacity (t : Tree) : leaves t ≤ 2^(depth t) := by
  induction t with
  | stop => decide
  | ask l r hl hr =>
    let z:= max (depth l) (depth r)
    have hL : 2^(depth l) ≤ 2^z := Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have hR : 2^(depth r) ≤ 2^z := Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    change leaves l+leaves r ≤ 2^(z+1)
    rw [pow_succ]
    omega

/-- Half-open circular arc. If its endpoints exclude the step vertex,
the two adjacent stale-edge locations have the same return. -/
def arc (a b i : ℕ) : Prop :=
  if a≤b then a≤i ∧ i<b else a≤i ∨ i<b

theorem arc_adjacent (a b i : ℕ) (h : 0<i) (ha : i≠a) (hb : i≠b) :
    arc a b i ↔ arc a b (i-1) := by
  unfold arc
  split_ifs <;> omega

theorem arc_wrap_adjacent (N a b : ℕ) (hN : 0<N)
    (ha : 0<a) (hb : 0<b) (haN : a<N) (hbN : b<N) :
    arc a b 0 ↔ arc a b (N-1) := by
  unfold arc
  split_ifs <;> omega

def endpoints (l : List (ℕ×ℕ)) : List ℕ := l.flatMap fun q => [q.1,q.2]
theorem endpoints_len (l : List (ℕ×ℕ)) : (endpoints l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons p qs ih =>
    simp only [endpoints,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem fixed_reference_lower (n : ℕ) (l : List (ℕ×ℕ))
    (cover : ∀ i<n, i∈endpoints l) : n≤2*l.length := by
  have hsub : Finset.range n ⊆ (endpoints l).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (cover i (Finset.mem_range.mp hi))
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_range] at hc
  exact hc.trans ((List.toFinset_card_le (endpoints l)).trans (le_of_eq (endpoints_len l)))

/-- Terminal comparison in the balanced adaptive search. -/
theorem balanced_branches (n d : ℕ) (hn : 2≤n) (hb : n≤2^(d+1)) :
    0<n/2 ∧ 0<n-n/2 ∧ n/2≤2^d ∧ n-n/2≤2^d := by
  rw [pow_succ] at hb
  omega
end Q4Ring

#print axioms Q4Ring.repair_sum
#print axioms Q4Ring.corrected_loop
#print axioms Q4Ring.repair_forced
#print axioms Q4Ring.zero_closure_immutable
#print axioms Q4Ring.good_tone
#print axioms Q4Ring.effect_only_its_image
#print axioms Q4Ring.binary_capacity
#print axioms Q4Ring.arc_adjacent
#print axioms Q4Ring.arc_wrap_adjacent
#print axioms Q4Ring.endpoints_len
#print axioms Q4Ring.fixed_reference_lower
#print axioms Q4Ring.balanced_branches
