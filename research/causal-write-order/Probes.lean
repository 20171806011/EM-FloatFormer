import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Timing
open Finset
open scoped Classical

inductive Tree (Q A : Type) where
  | leaf (a : A)
  | ask (q : Q) (next : Bool → Tree Q A)

namespace Tree
variable {Q A : Type}

def out : Tree Q A → (Q → Bool) → A
  | .leaf a, _ => a
  | .ask q n, r => (n (r q)).out r

def cost : Tree Q A → (Q → Bool) → ℕ
  | .leaf _, _ => 0
  | .ask q n, r => (n (r q)).cost r + 1

/-- Equivalent to using one fixed list of probes in this tick:
the output factors through this vector, at the same price. -/
def Batch (p : Tree Q A) :=
  ∃ (n : ℕ) (test : Fin n → Q), (∀ r,p.cost r=n) ∧
    ∀ r s, (∀ j, r (test j)=s (test j)) → p.out r=p.out s

noncomputable def tops : Tree Q A → ℕ → Finset A
  | .leaf a, _ => {a}
  | .ask _ _, 0 => ∅
  | .ask _ n, k+1 => (n false).tops k ∪ (n true).tops k

theorem leaf_count (p : Tree Q A) (k : ℕ) : (p.tops k).card≤2^k := by
  induction k generalizing p with
  | zero => cases p <;> simp [tops]
  | succ k ih =>
    cases p with
    | leaf a => rw [tops,card_singleton];exact Nat.one_le_pow _ _ (by decide)
    | ask q n =>
      rw [tops,Nat.pow_succ]
      apply (card_union_le _ _).trans
      have a := ih (n false)
      have b := ih (n true)
      omega

theorem in_top (p : Tree Q A) (r : Q → Bool) (k : ℕ)
    (bound : p.cost r≤k) : p.out r∈p.tops k := by
  induction k generalizing p with
  | zero =>
    cases p with
    | leaf a => simp [tops,out]
    | ask q n => simp [cost] at bound
  | succ k ih =>
    cases p with
    | leaf a => simp [tops,out]
    | ask q n =>
      rw [out,tops,mem_union]
      rw [cost] at bound
      have h := ih (n (r q)) (by omega)
      cases e : r q <;> rw [e] at h
      · exact Or.inl h
      exact Or.inr h

theorem no_answer {p : Tree Q A} {r : Q → Bool} (none : p.cost r=0) (s : Q → Bool) :
    p.out r=p.out s := by
  cases p with
  | leaf _ => rfl
  | ask q n => simp [cost] at none

theorem capacity {X M : Type} [Fintype X] [Fintype M]
    (p : M → Tree Q A) (state : X → M) (read : X → Q → Bool)
    (separate : Function.Injective (fun x => (p (state x)).out (read x)))
    (n : ℕ) (bound : ∀ x,(p (state x)).cost (read x)≤n) :
    Fintype.card X≤Fintype.card M*2^n := by
  let out := fun x => (p (state x)).out (read x)
  let L := fun m => (p m).tops n
  have sub : univ.image out⊆univ.biUnion L := by
    intro a g
    obtain ⟨x,_,rfl⟩ := mem_image.mp g
    exact mem_biUnion.mpr ⟨state x,mem_univ _,in_top _ _ _ (bound x)⟩
  calc
    _ = (univ.image out).card := by rw [card_image_of_injective _ separate,card_univ]
    _ ≤ _ := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _m : M,(2:ℕ)^n := sum_le_sum fun m _ => leaf_count _ _
    _ = _ := by simp

theorem some_expensive {X M : Type} [Fintype X] [Nonempty X] [Fintype M] {m k : ℕ}
    (sizeX : Fintype.card X=2^k) (sizeM : Fintype.card M=2^m)
    (p : M → Tree Q A) (state : X → M) (read : X → Q → Bool)
    (separate : Function.Injective (fun x => (p (state x)).out (read x))) :
    ∃ x,k-m≤(p (state x)).cost (read x) := by
  obtain ⟨x,_,h⟩ := exists_max_image univ (fun x => (p (state x)).cost (read x)) univ_nonempty
  have cap := capacity p state read separate _ (fun y => h y (mem_univ _))
  rw [sizeX,sizeM,←pow_add] at cap
  have a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap
  exact ⟨x,by omega⟩

#print axioms leaf_count
#print axioms in_top
#print axioms no_answer
#print axioms capacity
#print axioms some_expensive
end Tree
end Timing
