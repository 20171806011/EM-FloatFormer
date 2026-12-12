import CarryGrid
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {J : Type} [Fintype J] {n : ℕ} [NeZero n]

def uniform (n : ℕ) [NeZero n] : Law (Fin n) where
  p _ := (n:ℝ)⁻¹
  nn _ := by positivity
  total := by
    have n0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp [mul_inv_cancel₀ n0]

def Counts (n : ℕ) (p : Law J) : Prop :=
  ∃ m : J → ℕ, (∑ i, m i) = n ∧ ∀ j, p.p j = (m j:ℝ) / n

theorem even_permutation (e : Fin n ≃ Fin n) (g : Fin n → J) :
    push (uniform n) (fun i => g (e i)) = push (uniform n) g := by
  apply test_ext
  intro f
  rw [push_test,push_test]
  exact Equiv.sum_comp e (fun i => (n:ℝ)⁻¹ * f (g i))

theorem palette {p : Law J} (h : Counts n p) :
    ∃ g : Fin n → J, push (uniform n) g = p := by
  obtain ⟨m,t,d⟩ := h
  have s : Fintype.card (Σ j, Fin (m j)) = n := by
    simp only [Fintype.card_sigma,Fintype.card_fin,t]
  let e := (Fintype.equivFinOfCardEq s).symm
  refine ⟨fun i => (e i).1, ?_⟩
  apply test_ext
  intro f
  rw [push_test,value]
  refine (Equiv.sum_comp e (fun w => (n:ℝ)⁻¹ * f w.1)).trans ?_
  rw [Fintype.sum_sigma,value]
  apply sum_congr rfl
  intro j _
  simp [d j,div_eq_mul_inv,mul_assoc]

/-- A cyclic table simultaneously balances every row and every column. -/
theorem make_grid {p : Law J} (h : Counts n p) : Nonempty (Grid p (Fin n)) := by
  obtain ⟨g,u⟩ := palette h
  exact ⟨uniform n, fun x y => g (x+y),
    fun x => (even_permutation (Equiv.addLeft x) g).trans u,
    fun y => (even_permutation (Equiv.addRight y) g).trans u⟩

omit [NeZero n] in
theorem stretch_palette {p : Law J} (h : Counts n p) (k : ℕ) [NeZero k] :
    Counts (n*k) p := by
  obtain ⟨m,t,d⟩ := h
  refine ⟨fun j => m j*k,by rw [← sum_mul,t],fun j => ?_⟩
  have k0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [d,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ k0]

end Carry

#print axioms Carry.even_permutation
#print axioms Carry.palette
#print axioms Carry.make_grid
#print axioms Carry.stretch_palette
