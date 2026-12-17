import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
namespace M6RankFive

/-- Once the first raw bit varies under the fiber shift, one fixed root branch
suffices. Even if the second raw is used on that branch, no adaptivity is left. -/
theorem nonzero_root_flattens {X : Type*} (S : X → Prop) (mv : X → X)
    (q i j : X → Bool) (a b dq dj : Bool)
    (stay : ∀ x, S x → S (mv x))
    (flip : ∀ x, i (mv x) = !(i x))
    (shiftQ : ∀ x, q (mv x) = xor (q x) dq)
    (shiftJ : ∀ x, j (mv x) = xor (j x) dj)
    (cofactor : ∀ x, S x → i x = false →
      q x = xor a (b && j x)) :
    ∀ x, S x → q x = xor (xor a (b && j x)) ((xor dq (b && dj)) && i x) := by
  intro x hx
  cases his : i x
  · simpa [his] using cofactor x hx his
  · have h := cofactor (mv x) (stay x hx) (by simp [flip, his])
    rw [shiftQ, shiftJ] at h
    cases hxq : q x <;> cases a <;> cases b <;> cases hxj : j x <;>
      cases dq <;> cases dj <;> simp_all

theorem bool_unary_affine (f : Bool → Bool) :
    ∀ b, f b = xor (f false) ((xor (f false) (f true)) && b) := by
  intro b
  cases b <;> cases h0 : f false <;> cases h1 : f true <;> simp_all

/-- Root that is constant on a fiber permits different one-read contrasts
on the two parts. This theorem assembles the converse exact reader. -/
theorem split_then_one {X : Type*} (S : X → Prop) (q i j k : X → Bool)
    (a b c d : Bool)
    (left : ∀ x, S x → i x = false → q x = xor a (b && j x))
    (right : ∀ x, S x → i x = true → q x = xor c (d && k x)) :
    ∀ x, S x → q x = (if i x then xor c (d && k x) else xor a (b && j x)) := by
  intro x hx
  cases h : i x
  · simpa [h] using left x hx h
  · simpa [h] using right x hx h

theorem even_quotient_capacity : ¬ (7 + (21 + 1) ≤ 7 * 4) := by decide
theorem ordinary_quotient_capacity : ¬ (32 ≤ 1 + 7 + 21) := by decide

theorem same_direction_period {X : Type*} (mv : X → X) (f : X → Fin 8)
    (inClass : ∀ l x, f x = l → f (mv x) = l) : ∀ x, f (mv x) = f x := by
  intro x
  exact inClass (f x) x rfl

#print axioms nonzero_root_flattens
#print axioms bool_unary_affine
#print axioms split_then_one
#print axioms even_quotient_capacity
#print axioms ordinary_quotient_capacity
#print axioms same_direction_period
end M6RankFive
