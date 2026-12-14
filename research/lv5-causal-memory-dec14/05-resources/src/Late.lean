import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- A late one-bit answer table has only one unit of squared correlation
   across the full word set. No consistency between its answers is assumed. -/
noncomputable section
namespace LateEvidence

open Finset

abbrev size (X : Type) [Fintype X] : ℝ := Fintype.card X

variable {X : Type} [Fintype X] [DecidableEq X]

structure Test (X : Type) [Fintype X] [DecidableEq X] where
  val : X → X → ℝ
  sign : ∀ x a, val x a ^ 2 = 1
  orth : ∀ a b, ∑ x, val x a * val x b = if a = b then size X else 0

def unitTest : Test Unit where
  val := fun _ _ => 1
  sign := by simp
  orth := by simp [size]

def extend (h : Test X) : Test (Bool × X) where
  val := fun x a => if x.1 && a.1 then -h.val x.2 a.2 else h.val x.2 a.2
  sign := by
    rintro ⟨u,x⟩ ⟨v,a⟩
    cases u <;> cases v <;> simp [h.sign]
  orth := by
    rintro ⟨u,a⟩ ⟨v,b⟩
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    cases u <;> cases v <;> by_cases hab : a = b <;>
      simp [h.orth,hab,size,Fintype.card_prod] <;> ring

structure Cube (n : ℕ) where
  carrier : Type
  finite : Fintype carrier
  dec : DecidableEq carrier
  had : @Test carrier finite dec
  count : @Fintype.card carrier finite = 2^n

def canonical : (n : ℕ) → Cube n
  | 0 => ⟨Unit, inferInstance, inferInstance, unitTest, by simp⟩
  | n+1 =>
    let c := canonical n
    letI := c.finite
    letI := c.dec
    ⟨Bool × c.carrier, inferInstance, inferInstance, extend c.had,
      by rw [Fintype.card_prod, Fintype.card_bool, c.count,pow_succ']⟩

structure Table (X : Type) where
  answer : X → ℝ
  sign : ∀ a, answer a ^ 2 = 1

def corr (h : Test X) (g : Table X) (x : X) :=
  (∑ a, h.val x a * g.answer a) / size X

theorem positive_size (X : Type) [Fintype X] [Nonempty X] : 0 < size X :=
  Nat.cast_pos.mpr Fintype.card_pos

omit [DecidableEq X] in
theorem expand_sq (f : X → ℝ) :
    (∑ i, f i)^2 = ∑ i, ∑ j, f i * f j := by
  rw [sq,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_sum]

theorem parseval [Nonempty X] (h : Test X) (g : Table X) :
    ∑ x, corr h g x ^ 2 = 1 := by
  have hx := positive_size X
  simp only [corr, div_pow, expand_sq]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv,div_eq_one_iff_eq (pow_ne_zero 2 hx.ne')]
  rw [Finset.sum_comm]
  have term (a b : X) : ∑ x, h.val x a * g.answer a * (h.val x b * g.answer b) =
      if a = b then size X else 0 := by
    have eq : (∑ x, h.val x a * g.answer a * (h.val x b * g.answer b)) =
        (∑ x, h.val x a * h.val x b) * (g.answer a * g.answer b) := by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [eq, h.orth]
    by_cases e : a=b
    · subst b
      simp [←sq, g.sign]
    · simp [e]
  calc
    _ = ∑ a : X, ∑ b : X, if a=b then size X else 0 := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      exact sum_congr rfl fun b _ => term a b
    _ = _ := by simp [size,sq]

theorem corr_le [Nonempty X] (h : Test X) (g : Table X) (x : X) :
    corr h g x ≤ 1 := by
  have hle := single_le_sum (f := fun i => corr h g i ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ x)
  rw [parseval] at hle
  nlinarith only [hle]

/- An adaptive controller choosing a binary probe after every prefix of receipts
   induces for each fixed state an invertible triangular map noise -> receipt. -/
abbrev Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

def noiseStep {Y : Type} (clean : Bool) (later : Bool → (Y ≃ Y)) :
    Bool × Y ≃ Bool × Y where
  toFun z := (clean ^^ z.1, later (clean ^^ z.1) z.2)
  invFun y := (clean ^^ y.1, (later y.1).symm y.2)
  left_inv := by rintro ⟨b,z⟩; cases clean <;> cases b <;> simp
  right_inv := by rintro ⟨b,z⟩; cases clean <;> cases b <;> simp

inductive Reads : ℕ → Type
  | leaf : Reads 0
  | more {n} (clean : Bool) (rest : Bool → Reads n) : Reads (n+1)

def realization {n : ℕ} : Reads n → (Word n ≃ Word n)
  | .leaf => Equiv.refl _
  | .more clean rest => noiseStep clean (fun b => realization (rest b))

theorem receipt_as_noise {n : ℕ} (tree : Reads n) (y : Word n) :
    ∃! z, realization tree z = y :=
  ⟨(realization tree).symm y, (realization tree).apply_symm_apply y,
    fun z hz => by rw [←hz, Equiv.symm_apply_apply]⟩

end LateEvidence

