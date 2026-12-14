import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

noncomputable section
namespace QueryFrontier
open Finset
open scoped Classical
variable {I : Type} [Fintype I]

def blockCode (p e r n : I → ℕ) :=
  (2:ℕ)^(∑ i, e i*(r i-n i)) * ∏ i, (p i)^(n i)

theorem block_exponent (p e r n : I → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hne : ∀ i, p i ≠ 2) (hi : Function.Injective p) (j : I) :
    (blockCode p e r n).factorization (p j) = n j := by
  have h0 : ∀ i : I, p i ^ n i ≠ 0 := fun i => pow_ne_zero _ (hp i).ne_zero
  have h0' : (∏ i, (p i)^(n i)) ≠ 0 :=
    (prod_pos (s := univ) (fun i _ => Nat.pos_of_ne_zero (h0 i))).ne'
  rw [blockCode,Nat.factorization_mul (pow_ne_zero _ (by decide)) h0']
  simp only [Finsupp.add_apply,Nat.prime_two.factorization_pow,Finsupp.single_apply,Ne.symm (hne j),
    ite_false,zero_add]
  rw [Nat.factorization_prod_apply (fun i _ => h0 i)]
  simp only [fun i => (hp i).factorization_pow,Finsupp.single_apply,hi.eq_iff]
  simp only [sum_ite_eq',mem_univ,ite_true]

theorem block_count_inj (p e r : I → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (hne : ∀ i, p i ≠ 2) (hi : Function.Injective p) :
    Function.Injective (blockCode p e r) := by
  intro f g h
  funext j
  rw [← block_exponent p e r f hp hne hi j,h,block_exponent p e r g hp hne hi j]

theorem pointwise_no_cross {X J K : Type} [Fintype K] (i : J → K)
    (p e r : K→ℕ) (hp : ∀ k, Nat.Prime (p k))
    (hne : ∀ k, p k ≠ 2) (hi : Function.Injective p)
    (u v : X → K → ℕ) (h : ∀ x, blockCode p e r (u x) = blockCode p e r (v x)) :
    ∀ x j, u x (i j) = v x (i j) :=
  fun x j => congrFun (block_count_inj p e r hp hne hi (h x)) (i j)

theorem distinct_children {P L : Type} [Fintype P] [Fintype L] {n : ℕ}
    (child : P → Fin n → L) (h₁ : ∀ p, Function.Injective (child p))
    (h₂ : ∀ p q : P, ∀ x y : Fin n, p ≠ q → child p x ≠ child q y) :
    Fintype.card P*n ≤ Fintype.card L := by
  have h : Function.Injective (fun w : P×Fin n => child w.1 w.2) := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    have h : a=b := by by_contra h; exact (h₂ a b x y h) e
    subst b
    exact congrArg (fun z => (a,z)) (h₁ a e)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ h

end QueryFrontier

