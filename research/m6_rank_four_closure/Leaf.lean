import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
namespace M6Closure

/-- Independent forms on a fiber allow any specified two raw answers at every control,
even though the representative in each fiber might yield different answers. -/
theorem every_control_lifts {C W : Type*}
    (a b : C → Bool) (u v : W → Bool)
    (surj : ∀ i j, ∃ w, u w = i ∧ v w = j)
    (c : C) (i j : Bool) :
    ∃ w, xor (a c) (u w) = i ∧ xor (b c) (v w) = j := by
  obtain ⟨w, hw, hv⟩ := surj (xor (a c) i) (xor (b c) j)
  refine ⟨w, ?_, ?_⟩
  · rw [hw]; cases a c <;> cases i <;> rfl
  · rw [hv]; cases b c <;> cases j <;> rfl

/-- On a fixed reached leaf the three queried slot answers are a conjunction, not an
ordered constraint. A different input satisfying them all follows that same leaf. -/
theorem whole_side_in_half {C X : Type*} (pi : X → C) (summary normal : C → Bool)
    (q raw1 raw2 : X → Bool) (bit i j answer : Bool)
    (lift : ∀ c, summary c = bit → ∃ x, pi x = c ∧ raw1 x = i ∧ raw2 x = j)
    (correct : ∀ x, summary (pi x) = bit → raw1 x = i → raw2 x = j → q x = answer)
    (factor : ∀ x, xor (q x) (xor (raw1 x) (raw2 x)) = normal (pi x)) :
    ∀ c, summary c = bit → normal c = xor answer (xor i j) := by
  intro c hc
  obtain ⟨x,hx,h1,h2⟩ := lift c hc
  have hq := correct x (hx ▸ hc) h1 h2
  have hn := (factor x).symm
  rw [hx,hq,h1,h2] at hn
  exact hn

/-- No balancing assumption on the physical bit label. If its two sides fit into
two half-sized sets, they must equal them. -/
theorem sides_are_hyperplanes {C : Type*} [Fintype C] [DecidableEq C]
    (A B H K : Finset C) (n : Nat)
    (hA : A ⊆ H) (hB : B ⊆ K) (nH : H.card = n) (nK : K.card = n)
    (total : A.card + B.card = 2*n) : A = H ∧ B = K := by
  have a := Finset.card_le_card hA
  have b := Finset.card_le_card hB
  constructor
  · apply Finset.eq_of_subset_of_card_le hA
    omega
  · apply Finset.eq_of_subset_of_card_le hB
    omega

/-- If one branch is empty and the other fits in a strict half, no decoder can be exact. -/
theorem nonempty_answers (a b n : Nat) (hn : 0<n) (ha : a≤n) (hb : b≤n)
    (total : a+b=2*n) : 0<a ∧ 0<b := by omega

/-- The constant-bit objection also works without having to pick a representative of
an empty branch; fitting the other, full side in a half is impossible. -/
theorem full_side_not_half {C : Type*} [Fintype C] [DecidableEq C]
    (A H : Finset C) (hl : H.card < A.card) : ¬ A⊆H := by
  intro h
  exact (Nat.not_le_of_lt hl) (Finset.card_le_card h)

/-- A physical summary agrees with one signed affine normal everywhere once one value
class equals a hyperplane. -/
theorem affine_from_value_class {C : Type*} (s h : C → Bool) (side level : Bool)
    (eqClass : ∀ c, s c = side ↔ h c = level) :
    ∀ c, s c = xor (h c) (xor level side) := by
  intro c
  have hc := eqClass c
  cases hs : s c <;> cases hh : h c <;> cases side <;> cases level <;> simp_all

/-- Two menus cannot be hit by one physical affine normal when they are disjoint. -/
theorem distinct_physical_slots {N I : Type*} (normal : I → N) (A B : N → Prop)
    (sep : ∀ n, A n → ¬ B n) {i j : I} (hi : A (normal i)) (hj : B (normal j)) : i ≠ j := by
  rintro rfl
  exact sep _ hi hj

/-- With at most two arbitrary raw answers and two control fibers inducing the same
summary, any realized path between opposite constant query values is invalid. -/
theorem collision_refutes_leaf {X C : Type*} (pi : X→C) (sig : C→Fin 8)
    (rawPath : X→Prop) (query : X→Bool) (c d : C) (result : Bool)
    (same : sig c = sig d)
    (exactLeaf : ∀ x, sig (pi x) = sig c → rawPath x → query x = result)
    (liftC : ∃ x, pi x = c ∧ rawPath x ∧ query x = true)
    (liftD : ∃ x, pi x = d ∧ rawPath x ∧ query x = false) : False := by
  obtain ⟨x,hx,px,qx⟩ := liftC
  obtain ⟨y,hy,py,qy⟩ := liftD
  have t := exactLeaf x (congrArg sig hx) px
  have f := exactLeaf y ((congrArg sig hy).trans same.symm) py
  rw [qx] at t
  rw [qy] at f
  exact Bool.noConfusion (t.trans f.symm)

#print axioms every_control_lifts
#print axioms whole_side_in_half
#print axioms sides_are_hyperplanes
#print axioms nonempty_answers
#print axioms full_side_not_half
#print axioms affine_from_value_class
#print axioms distinct_physical_slots
#print axioms collision_refutes_leaf
end M6Closure
