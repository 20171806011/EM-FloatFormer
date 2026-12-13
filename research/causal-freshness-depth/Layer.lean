import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
namespace Revision
open Module

variable {A V : Type} [AddCommGroup V] [Module ℝ V]
variable {r : List A → V} {T : A → V →ₗ[ℝ] V} {j k : ℕ}

def layer (r : List A → V) (k : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ {x | ∃ a : List A, a.length ≤ k ∧ x=r a}

theorem in_layer (r : List A → V) (a : List A) (p : a.length ≤ k) :
    r a ∈ layer r k := Submodule.subset_span ⟨a,p,rfl⟩

theorem layer_mono (r : List A → V) (e : j ≤ k) : layer r j ≤ layer r k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,p,rfl⟩
  exact in_layer _ a (p.trans e)

theorem advance (u : ∀ a o, r (o::a) = T o (r a)) (o : A) {x : V} (h : x ∈ layer r k) :
    T o x ∈ layer r (k+1) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,p,rfl⟩ := hx
    rw [← u]
    exact in_layer _ _ (by simpa using p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul t x _ a => rw [map_smul]; exact Submodule.smul_mem _ t a

theorem stable (u : ∀ a o, r (o::a) = T o (r a)) (g : layer r k=layer r (k+1)) (a : List A) :
    r a ∈ layer r k := by
  induction a with
  | nil => exact in_layer _ _ (Nat.zero_le _)
  | cons o a ih => rw [u,g]; exact advance u o ih

variable [FiniteDimensional ℝ V]

theorem rank_growth (r : List A → V) (p : r [] ≠ 0)
    (u : ∀ k < j, layer r k ≠ layer r (k+1)) : j < finrank ℝ (layer r j) := by
  induction j with
  | zero =>
    by_contra! v
    have t : layer r 0 = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero v)
    have b := in_layer r [] (show 0 ≤ 0 from le_rfl)
    rw [t] at b
    exact p b
  | succ j ih =>
    have x := ih (fun k h => u k (by omega))
    have y := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (layer_mono r (show j ≤ j+1 by omega)) (u j (by omega)))
    omega

theorem finite_certificate (u : ∀ a o, r (o::a) = T o (r a))
    (b : finrank ℝ (layer r k) ≤ k) (a : List A) : r a ∈ layer r k := by
  by_cases p : r [] = 0
  · have t : r a = 0 := by
      induction a with
      | nil => exact p
      | cons o a ih => rw [u,ih,map_zero]
    rw [t]; exact Submodule.zero_mem _
  have z : ∃ i < k, layer r i = layer r (i+1) := by
    by_contra! h
    exact (rank_growth r p h).not_ge b
  obtain ⟨i,e,t⟩ := z
  exact layer_mono r e.le (stable u t a)

end Revision

#print axioms Revision.in_layer
#print axioms Revision.layer_mono
#print axioms Revision.advance
#print axioms Revision.stable
#print axioms Revision.rank_growth
#print axioms Revision.finite_certificate
