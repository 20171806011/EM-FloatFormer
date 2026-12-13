import CarryRational
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {n : ℕ}

/-- With N = n + m - 1 uniform cells we can cover every given m-valued
row coordinate by coordinate at retention n/N without adding support. -/
def slots (J : Type) [Fintype J] (n : ℕ) := n + (Fintype.card J - 1)

def keep (J : Type) [Fintype J] (n : ℕ) : ℝ := (n:ℝ) / slots J n

theorem slots_pos (J : Type) [Fintype J] (h : 0 < n) : 0 < slots J n :=
  Nat.add_pos_left h _

theorem keep_pos (J : Type) [Fintype J] (h : 0 < n) : 0 < keep J n :=
  div_pos (Nat.cast_pos.mpr h) (Nat.cast_pos.mpr (slots_pos J h))

theorem keep_le (J : Type) [Fintype J] (h : 0 < n) : keep J n ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (slots_pos J h))).mpr
    (Nat.cast_le.mpr (Nat.le_add_right _ _))

theorem pack_ceiling (p : Law J) (n : ℕ) :
    ∑ i, ⌈(n:ℝ)*p.p i⌉₊ ≤ slots J n := by
  obtain ⟨j,_⟩ := positive_member p
  have a : (∑ i, (⌈(n:ℝ)*p.p i⌉₊:ℝ)) < ∑ i, ((n:ℝ)*p.p i + 1) :=
    sum_lt_sum_of_nonempty ⟨j,mem_univ _⟩ fun i _ =>
      Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg n) (p.nn i))
  rw [← Nat.cast_sum,sum_add_distrib,← mul_sum,p.total,mul_one,sum_const,card_univ,
    nsmul_eq_mul,mul_one,← Nat.cast_add,Nat.cast_lt] at a
  unfold slots
  omega

theorem quotas (p : Law J) (n : ℕ) :
    ∃ k : J → ℕ, (∑ i, k i) = slots J n ∧
      (∀ i, (n:ℝ)*p.p i ≤ (k i:ℝ)) ∧ (∀ i, p.p i = 0 → k i = 0) := by
  obtain ⟨j,a⟩ := positive_member p
  let m (i : J) := ⌈(n:ℝ)*p.p i⌉₊
  let r := slots J n - ∑ i, m i
  refine ⟨fun i => m i + if i = j then r else 0,?_,?_,?_⟩
  · simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    exact Nat.add_sub_of_le (pack_ceiling p n)
  · intro i
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  · intro i z
    have ne : i ≠ j := fun e => a.ne' (e ▸ z)
    simp [m,z,ne]

theorem cover (p : Law J) (h : 0 < n) :
    ∃ r : Law J, Counts (slots J n) r ∧
      (∀ i, keep J n * p.p i ≤ r.p i) ∧ (∀ i, p.p i = 0 → r.p i = 0) := by
  obtain ⟨k,t,b,c⟩ := quotas p n
  have den : (0:ℝ) < slots J n := Nat.cast_pos.mpr (slots_pos J h)
  let r : Law J := {
    p i := (k i:ℝ) / slots J n
    nn i := div_nonneg (Nat.cast_nonneg _) den.le
    total := by
      simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,t,mul_inv_cancel₀ den.ne'] }
  refine ⟨r,⟨k,t,fun _ => rfl⟩,fun i => ?_,fun i e => ?_⟩
  · change (n:ℝ) / (slots J n:ℝ) * p.p i ≤ (k i:ℝ) / slots J n
    rw [div_mul_eq_mul_div]
    exact (div_le_div_iff_of_pos_right den).mpr (b i)
  · simp [r,c i e]

end Carry

#print axioms Carry.slots_pos
#print axioms Carry.keep_pos
#print axioms Carry.keep_le
#print axioms Carry.pack_ceiling
#print axioms Carry.quotas
#print axioms Carry.cover
