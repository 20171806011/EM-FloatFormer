import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset BigOperators
namespace CollateralPair

def choosePair (d : ℝ) : ℝ := d*(d-1)/2

/-- One integer lattice chord supports the factorial moment from below. -/
theorem factorialChord (d k : ℤ) :
    (k:ℝ)*(d:ℝ) - (k:ℝ)*((k:ℝ)+1)/2 ≤ choosePair (d:ℝ) := by
  have hs : 0 ≤ (d-k)*(d-k-1) := by
    by_cases h : d≤k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hr : (0:ℝ) ≤ ((d:ℝ)-(k:ℝ))*((d:ℝ)-(k:ℝ)-1) := by exact_mod_cast hs
  unfold choosePair
  nlinarith

theorem factorialCeiling (d m : ℝ) (hd : 0 ≤ d) (h : d ≤ m) :
    choosePair d ≤ (m-1)*d/2 := by
  unfold choosePair
  nlinarith [mul_nonneg hd (sub_nonneg.mpr h)]

/-- Integer interpolation, where the predecessor k may not be skipped. -/
theorem factorialAttain (k u : ℝ) :
    (1-u)*choosePair k+u*choosePair (k+1) =
       k*(k+u)-k*(k+1)/2 := by unfold choosePair; ring

/-- The adjacent-supporting chord for 1/d on positive integer d. -/
theorem reciprocalFloor (d k : ℤ) (hd : 0 < d) (hk : 0 < k) :
    (2*(k:ℝ)+1-(d:ℝ))/((k:ℝ)*((k:ℝ)+1)) ≤ 1/(d:ℝ) := by
  have hs : 0 ≤ (d-k)*(d-k-1) := by
    by_cases h : d≤k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hr : (0:ℝ) ≤ ((d:ℝ)-(k:ℝ))*((d:ℝ)-(k:ℝ)-1) := by exact_mod_cast hs
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : 0 < (k:ℝ) := by exact_mod_cast hk
  apply (div_le_div_iff₀ (by positivity) hp).2
  nlinarith

theorem reciprocalCeiling (d m : ℝ) (hd : 1 ≤ d) (hm : d ≤ m) :
    1/d ≤ (m+1-d)/m := by
  have hd' : 0 < d := by linarith
  have hm' : 0 < m := by linarith
  apply (div_le_div_iff₀ hd' hm').2
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hm)]

theorem reciprocalAttain (x k : ℝ) (hk : 0 < k) :
    (1-x)/k+x/(k+1) = (2*k+1-(k+x))/(k*(k+1)) := by
  field_simp
  ring

theorem reciprocalEndAttain (x m : ℝ) (hm : 0 < m) :
    (1-x)+x/m = (m+1-(1+x*(m-1)))/m := by
  field_simp
  ring

/-- The normalized size-biased law has expectation 1+2q/s. -/
theorem sizeBiasMean {α : Type*} (I : Finset α) (p d : α → ℝ) (s q : ℝ)
    (hs : s ≠ 0) (hm : ∑ i ∈ I, p i*d i = s)
    (hq : ∑ i ∈ I, p i*choosePair (d i) = q) :
    ∑ i ∈ I, (p i*d i/s)*d i = 1+2*q/s := by
  have h : ∑ i ∈ I, (p i*d i/s)*d i =
      (∑ i ∈ I, (p i*d i+2*(p i*choosePair (d i))))/s := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    unfold choosePair
    ring
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hm, hq]
  field_simp

theorem sizeBiasPositiveMass {α : Type*} (I : Finset α) (p d : α → ℝ) (s : ℝ)
    (hs : s ≠ 0) (hd : ∀ i ∈ I, d i ≠ 0) :
    s*(∑ i ∈ I, (p i*d i/s)/d i) = ∑ i ∈ I, p i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hd i hi]

theorem upperDirect (s q m : ℝ) (hs : s ≠ 0) (hm : m ≠ 0) :
    s*((m+1-(1+2*q/s))/m) = s-2*q/m := by field_simp; ring

theorem lowerDirect (s q k : ℝ) (hs : s ≠ 0) (hk : 0 < k) :
    s*((2*k+1-(1+2*q/s))/(k*(k+1))) = (2*k*s-2*q)/(k*(k+1)) := by
  field_simp
  ring

/-- When D is at most two, the extra count closes the loss budget exactly. -/
theorem boundedTwo (D : ℕ) (h : D ≤ 2) :
    (1:ℝ) - D + choosePair D = if D=0 then 1 else 0 := by
  have h' : D=0 ∨ D=1 ∨ D=2 := by omega
  rcases h' with h'|h'|h' <;> subst D <;> norm_num [choosePair]

/-- An unequal pair weighting has a signed null direction for the additional
one pooled statistic but not for the zero-damage count. -/
theorem nonuniformBlind (u v : ℝ) (ne : u ≠ v) :
    u*v+v*(-u)=0 ∧ v+(-u)≠0 := by
  constructor
  · ring
  · intro h; apply ne; linarith

theorem clippedConvex (l u p : ℝ) (h : l ≤ p ∧ p ≤ u)
    (hs : l < u) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*l+t*u=p := by
  refine ⟨(p-l)/(u-l),div_nonneg (by linarith [h.1]) (by linarith),?_,?_⟩
  · exact (div_le_one (by linarith)).2 (by linarith [h.2])
  · field_simp
    ring

end CollateralPair
#print axioms CollateralPair.factorialChord
#print axioms CollateralPair.factorialCeiling
#print axioms CollateralPair.factorialAttain
#print axioms CollateralPair.reciprocalFloor
#print axioms CollateralPair.reciprocalCeiling
#print axioms CollateralPair.reciprocalAttain
#print axioms CollateralPair.reciprocalEndAttain
#print axioms CollateralPair.sizeBiasMean
#print axioms CollateralPair.sizeBiasPositiveMass
#print axioms CollateralPair.upperDirect
#print axioms CollateralPair.lowerDirect
#print axioms CollateralPair.boundedTwo
#print axioms CollateralPair.nonuniformBlind
#print axioms CollateralPair.clippedConvex
