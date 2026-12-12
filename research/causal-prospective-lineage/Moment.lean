import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Arrow
noncomputable section
open Finset

/-- Signed pair-of-lanes moment: one scalar per prefix. -/
theorem telescope (f : ℕ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    f n + ∑ k ∈ range n, (if j ≤ k then f k - f (k+1) else 0) = f j := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    simp [h]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : j ≤ n
    · rw [ite_eq_left h]
      linarith [ih h]
    · have hz : ∑ k ∈ range n, (if j ≤ k then f k - f (k+1) else 0) = 0 := by
        apply sum_eq_zero
        intro k hk
        rw [mem_range] at hk
        exact ite_eq_right (by omega)
      rw [hz,ite_eq_right h,show j=n+1 by omega]
      ring

variable {K Q X I H : Type} [Fintype K] [Fintype Q] [Fintype X]

def dot (v f : X → ℝ) := ∑ x, v x * f x
def combine (Z : K → X → ℝ) (w : K → ℝ) (x : X) := ∑ k, w k * Z k x

theorem dot_combine (Z : K → X → ℝ) (w : K → ℝ) (f : X → ℝ) :
    dot (combine Z w) f = ∑ k, w k * dot (Z k) f := by
  unfold dot combine
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro x _
  ring

def readings (M : Q → K → ℝ) : (K → ℝ) →ₗ[ℝ] (Q → ℝ) where
  toFun w q := ∑ k, w k * M q k
  map_add' w v := by
    funext q
    simp [add_mul,sum_add_distrib]
  map_smul' a w := by
    funext q
    simp [mul_sum,mul_assoc]

theorem missing_direction (M : Q → K → ℝ)
    (few : Fintype.card Q < Fintype.card K) :
    ∃ w : K → ℝ, (∃ k, w k ≠ 0) ∧ ∀ q, (∑ k, w k * M q k) = 0 := by
  have ne : ¬Function.Injective (readings M) := by
    intro h
    have hb := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Module.finrank_pi] at hb
    exact (not_le_of_gt few) hb
  unfold Function.Injective at ne
  push Not at ne
  obtain ⟨w,v,he,hn⟩ := ne
  refine ⟨w-v,?_,?_⟩
  · by_contra! h
    exact hn (sub_eq_zero.mp (funext h))
  · intro q
    have h : readings M (w-v) = 0 := by rw [map_sub,he,sub_self]
    exact congrFun h q

/-- Distinguish one lane i and a reference lane none. The change
in an expectation is the integral against v of their score difference. -/
def contrast (v : X → ℝ) (i : I) (f : Option I → X → ℝ) :=
  dot v (fun x => f (some i) x - f none x)

theorem separated_contrast (v : X → ℝ) (i : I) (a : Option I → ℝ) (b : X → ℝ) :
    contrast v i (fun j x => a j * b x) = (a (some i) - a none) * dot v b := by
  unfold contrast dot
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

/-- Score-separating signed timing perturbations are indexed by lane
and an independent demanded cut. Fewer scalar separable probes always
miss a direction, even when their lane and timing factors are arbitrary. -/
theorem aggregate_lower [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    (allowed : (X → ℝ) → Prop)
    (Z : I × H → X → ℝ)
    (base : ∀ k f, allowed f → dot (Z k) f = 0)
    (score : H → Option I → X → ℝ)
    (delta : ∀ k i h, contrast (Z k) i (score h) = if k=(i,h) then 1 else 0)
    (a : Q → Option I → ℝ) (b : Q → X → ℝ)
    (few : Fintype.card Q < Fintype.card I * Fintype.card H) :
    ∃ (v : X → ℝ) (i : I) (h : H),
      (∀ f, allowed f → dot v f = 0) ∧
      (∀ q, contrast v i (fun j x => a q j * b q x) = 0) ∧
      contrast v i (score h) ≠ 0 := by
  have small : Fintype.card Q < Fintype.card (I × H) := by
    rw [Fintype.card_prod]; exact few
  obtain ⟨w,⟨⟨i,h⟩,hn⟩,kill⟩ :=
    missing_direction (fun q k => dot (Z k) (b q)) small
  refine ⟨combine Z w,i,h,?_,?_,?_⟩
  · intro f hf
    rw [dot_combine]
    exact sum_eq_zero fun k _ => by rw [base k f hf,mul_zero]
  · intro q
    rw [separated_contrast,dot_combine,kill q,mul_zero]
  · unfold contrast
    rw [dot_combine]
    change (∑ k, w k * contrast (Z k) i (score h)) ≠ 0
    simp [delta,hn]

/-- A signed direction can perturb the *same* strictly positive flat
baseline; thus an adaptive protocol's baseline answers can be kept. -/
theorem scale_positive (v : X → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ x, 0 < 1+t*v x ∧ 0 < 1-t*v x := by
  have h0 : 0 ≤ ∑ x, |v x| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 : 0 < 1 + ∑ x, |v x| := by positivity
  refine ⟨1 / (1+∑ x, |v x|),by positivity,?_⟩
  intro x
  have h : |v x| ≤ ∑ y, |v y| :=
    single_le_sum (f := fun y => |v y|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have hu : (1 / (1+∑ y, |v y|))*v x < 1 := by
    rw [one_div,inv_mul_lt_iff₀ h1]
    linarith [le_abs_self (v x)]
  have hl : -1 < (1 / (1+∑ y, |v y|))*v x := by
    rw [one_div,lt_inv_mul_iff₀ h1]
    linarith [neg_le_abs (v x)]
  constructor <;> linarith

theorem base_cancels (v : X → ℝ) (t : ℝ) (f g : X → ℝ) :
    (∑ x, ((1+t*v x)*f x + (1-t*v x)*g x)) -
    (∑ x, (f x + g x)) = t * dot v (fun x => f x - g x) := by
  unfold dot
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  ring

end
end Arrow
#print axioms Arrow.telescope
#print axioms Arrow.dot_combine
#print axioms Arrow.missing_direction
#print axioms Arrow.separated_contrast
#print axioms Arrow.aggregate_lower
#print axioms Arrow.scale_positive
#print axioms Arrow.base_cancels
