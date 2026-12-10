import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace SerialFrontier
noncomputable def cost (α γ τ m : ℝ) := α/τ + γ*m*τ

/-- The only comparison used by the first-surviving-start serialization. -/
theorem parked_le_live {ι : Type*} (started : Finset ι) (parked live : ι → ℝ)
    (h : ∀ i ∈ started, parked i ≤ live i) :
    ∑ i ∈ started, parked i ≤ ∑ i ∈ started, live i := Finset.sum_le_sum h

theorem serialized_capacity (localPeak oldPeak parked oldOther cap : ℝ)
    (hp : localPeak ≤ oldPeak) (hb : parked ≤ oldOther)
    (hcap : oldPeak + oldOther ≤ cap) : localPeak + parked ≤ cap := by linarith

theorem serialized_clock (α γ τ localM parked oldOther : ℝ) (hg : 0 ≤ γ)
    (ht : 0 < τ) (hb : parked ≤ oldOther) :
    cost α γ τ (localM+parked) ≤ cost α γ τ (localM+oldOther) := by
  unfold cost
  gcongr

theorem strictly_lighter_clock (α γ τ m n : ℝ) (hg : 0 < γ)
    (ht : 0 < τ) (hm : m < n) : cost α γ τ m < cost α γ τ n := by
  unfold cost
  gcongr

def serialTwice : Fin 8 → ℕ := ![1,3,3,3,5,7,7,7]
def mixedTwice : Fin 8 → ℕ := ![1,3,3,3,5,5,5,7]

theorem sorted_mixed_le_serial : ∀ i, mixedTwice i ≤ serialTwice i := by
  intro i; fin_cases i <;> decide
theorem sorted_mixed_strict : mixedTwice 5 < serialTwice 5 := by decide

/-- At most one low move, four high moves, and a final high crossing suffice. -/
theorem mixed_thresholds (u : Fin 8 → ℕ)
    (mono : Monotone u) (h0 : 1 ≤ u 0) (h1 : 3 ≤ u 1)
    (h4 : 5 ≤ u 4) (h7 : 7 ≤ u 7) :
    ∀ i, mixedTwice i ≤ u i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h1.trans (mono (by decide : (1:Fin 8) ≤ 2))
  · exact h1.trans (mono (by decide : (1:Fin 8) ≤ 3))
  · exact h4
  · exact h4.trans (mono (by decide : (4:Fin 8) ≤ 5))
  · exact h4.trans (mono (by decide : (4:Fin 8) ≤ 6))
  · exact h7

theorem energy_domination {ι : Type*} (ns : Finset ι) (α γ : ℝ)
    (τ m n : ι → ℝ) (hg : 0 ≤ γ)
    (ht : ∀ i ∈ ns, 0 < τ i) (hm : ∀ i ∈ ns, m i ≤ n i) :
    (∑ i ∈ ns, cost α γ (τ i) (m i)) ≤ ∑ i ∈ ns, cost α γ (τ i) (n i) := by
  apply Finset.sum_le_sum
  intro i hi
  unfold cost
  have := ht i hi
  have := hm i hi
  gcongr

theorem expensive_before_cheaper (a b lo hi : ℝ)
    (hab : b ≤ a) (hlo : lo ≤ hi) : a*lo+b*hi ≤ b*lo+a*hi := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hlo)]

theorem weighted_witness_capacity : max (3+1) (2+2 : ℕ) = 4 ∧ 3+2 = (5:ℕ) := by decide

#print axioms parked_le_live
#print axioms serialized_capacity
#print axioms serialized_clock
#print axioms strictly_lighter_clock
#print axioms sorted_mixed_le_serial
#print axioms sorted_mixed_strict
#print axioms mixed_thresholds
#print axioms energy_domination
#print axioms expensive_before_cheaper
#print axioms weighted_witness_capacity
end SerialFrontier
