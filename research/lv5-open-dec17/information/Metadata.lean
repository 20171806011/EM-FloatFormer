import Std

namespace Metadata
/-- Once a restriction leaves only two inputs, a required self toggle
makes a witnessed second dependence unconditional. -/
theorem witness_becomes_guaranteed (f : Bool → Bool → Bool)
    (self : ∀ i j, f (!i) j = !f i j)
    (i0 j0 : Bool) (witness : f i0 (!j0) ≠ f i0 j0) :
    ∀ i j, f i (!j) = !f i j := by
  intro i j
  have h0 := self false false
  have h1 := self false true
  cases a : f false false <;> cases b : f false true <;>
    cases c : f true false <;> cases d : f true true <;>
    cases i0 <;> cases j0 <;> cases i <;> cases j <;>
    simp [a,b,c,d] at h0 h1 witness ⊢

def cycleMap {A : Type} (next : A → A) (col : A → Bool) (x : A → Bool) : A → Bool :=
  fun i => x i ^^ x (next i) ^^ col i

theorem full_flip_collides {A : Type} (next : A → A) (col x : A → Bool) :
    cycleMap next col (fun i => !x i) = cycleMap next col x := by
  funext i
  cases hi : x i <;> cases hj : x (next i) <;> cases hc : col i <;>
    simp [cycleMap,hi,hj,hc]

theorem cycle_is_not_injective {A : Type} (a : A) (next : A → A) (col : A → Bool) :
    ¬ (∀ x y, cycleMap next col x = cycleMap next col y → x = y) := by
  intro h
  have eq := h _ _ (full_flip_collides next col (fun (_ : A) => false))
  have bad := congrFun eq a
  simp at bad

/-- Any already guaranteed dependency survives restriction when its
flipped coordinate remains in the active face. The combinatorial proof
supplies the commuting extension for the chosen face. -/
theorem toggle_preserved_by_extension
    {A B : Type} (lift : A → B) (flipA : A → A) (flipB : B → B)
    (comm : ∀ x, lift (flipA x) = flipB (lift x))
    (f : B → Bool) (toggle : ∀ y, f (flipB y) = !f y) (x : A) :
    f (lift (flipA x)) = !f (lift x) := by
  rw [comm]
  exact toggle (lift x)

#print axioms witness_becomes_guaranteed
#print axioms full_flip_collides
#print axioms cycle_is_not_injective
#print axioms toggle_preserved_by_extension
end Metadata

