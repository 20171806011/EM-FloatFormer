import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M2FiberMix
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

abbrev total {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ k, u k

def pair {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) : ℝ := u i * u j / total u

theorem pair_nonneg {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (i j : Fin n) :
    0 ≤ pair u i j :=
  div_nonneg (mul_nonneg (hu i) (hu j)) (Finset.sum_nonneg fun k _ => hu k)

/-- An actual unnormalized pair density: no hidden renormalization by the
message, action, or the region where the two times are far apart. -/
theorem first_marginal {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin n) :
    (∑ j, pair u i j)=u i := by
  unfold pair
  simp_rw [div_eq_mul_inv, mul_assoc (u i), ← Finset.mul_sum, ← Finset.sum_mul]
  by_cases hz : total u=0
  · have hle : u i ≤ total u :=
      Finset.single_le_sum (f:=u) (fun j _ => hu j) (mem_univ i)
    have hi : u i=0 := le_antisymm (hz ▸ hle) (hu i)
    simp [hi]
  · rw [mul_inv_cancel₀ hz, mul_one]

theorem second_marginal {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i) (i : Fin n) :
    (∑ j, pair u j i)=u i := by
  have he : ∀ j, pair u j i=pair u i j := by intro j; unfold pair; rw [mul_comm (u j)]
  simpa only [he] using first_marginal hu i

theorem cross_mass {n : ℕ} {u : Fin n → ℝ} (hu : ∀ i, 0 ≤ u i)
    {m : ℝ} (hm : ∀ j, u j ≤ m) (hno : 0 < total u) :
    total u-m ≤ total u-(∑ j, pair u j j) := by
  have hdiag : (∑ j, pair u j j) ≤ ∑ j, (m*u j)/total u := by
    apply Finset.sum_le_sum
    intro j _
    apply div_le_div_of_nonneg_right _ hno.le
    exact mul_le_mul_of_nonneg_right (hm j) (hu j)
  have rhs : (∑ j, (m*u j)/total u)=m := by
    simp_rw [div_eq_mul_inv, mul_assoc m, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [mul_inv_cancel₀ hno.ne', mul_one]
  rw [rhs] at hdiag
  exact sub_le_sub_left hdiag _

/-- Removed time is bounded by the actual off-diagonal pair mass. -/
theorem off_diagonal {n : ℕ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) {m : ℝ} (hm : ∀ j, u j ≤ m) (hno : 0 < total u) :
    total u-m ≤ ∑ i, ∑ j ∈ (univ : Finset (Fin n)).erase i, pair u i j := by
  have hrow (i : Fin n) :
      (∑ j ∈ (univ : Finset (Fin n)).erase i, pair u i j) = u i - pair u i i := by
    apply eq_sub_of_add_eq
    rw [Finset.sum_erase_add _ _ (mem_univ i), first_marginal hu i]
  simp_rw [hrow, Finset.sum_sub_distrib]
  exact cross_mass hu hm hno

def wins {n : ℕ} (u : Fin n → ℝ → ℝ) (i : Fin n) : Set ℝ :=
  {x | 0<u i x ∧ (∀ j, u j x≤u i x) ∧ ∀ j, j < i → u j x<u i x}

theorem measurable_wins {n : ℕ} {u : Fin n → ℝ → ℝ} (hu : ∀ i, Measurable (u i))
    (i : Fin n) : MeasurableSet (wins u i) := by
  change MeasurableSet ({x | (0:ℝ) < u i x} ∩
    ({x | ∀ j, u j x ≤ u i x} ∩ {x | ∀ j, j < i → u j x < u i x}))
  refine (measurableSet_lt measurable_const (hu i)).inter ?_
  apply MeasurableSet.inter
  · rw [show {x | ∀ j, u j x ≤ u i x} = ⋂ j, {x | u j x ≤ u i x} by ext x; simp]
    exact MeasurableSet.iInter fun j => measurableSet_le (hu j) (hu i)
  · rw [show {x | ∀ j, j < i → u j x < u i x} = ⋂ j : {j : Fin n // j < i}, {x | u j x < u i x}
      by ext x; simp]
    exact MeasurableSet.iInter fun j => measurableSet_lt (hu j) (hu i)

theorem winners_disjoint {n : ℕ} (u : Fin n → ℝ → ℝ) : Pairwise (fun i j => Disjoint (wins u i) (wins u j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · exact (not_lt_of_ge (hi.2.1 j)) (hj.2.2 i hlt)
  · exact (not_lt_of_ge (hj.2.1 i)) (hi.2.2 j hgt)

theorem winner_exists {n : ℕ} {u : Fin n → ℝ → ℝ} {x : ℝ}
    (hpos : ∃ i, 0 < u i x) : ∃ i, x ∈ wins u i := by
  classical
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨imax, _, hm⟩ := Finset.exists_max_image (univ : Finset (Fin n))
    (fun j => u j x) ⟨i, mem_univ _⟩
  let S := univ.filter (fun j => u j x=u imax x)
  have hS : S.Nonempty := ⟨imax, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let k := S.min' hS
  have hk : u k x=u imax x := (mem_filter.mp (min'_mem S hS)).2
  refine ⟨k, ?_⟩
  refine ⟨by rw [hk]; exact lt_of_lt_of_le hi (hm i (mem_univ _)), ?_, ?_⟩
  · intro j
    rw [hk]
    exact hm j (mem_univ _)
  · intro j hj
    rw [hk]
    by_contra! hn
    have hjmem : j ∈ S := mem_filter.mpr ⟨mem_univ _, le_antisymm (hm j (mem_univ _)) hn⟩
    exact not_lt_of_ge (Finset.min'_le S j hjmem) hj

end
end M2FiberMix
#print axioms M2FiberMix.pair_nonneg
#print axioms M2FiberMix.first_marginal
#print axioms M2FiberMix.second_marginal
#print axioms M2FiberMix.cross_mass
#print axioms M2FiberMix.off_diagonal
#print axioms M2FiberMix.measurable_wins
#print axioms M2FiberMix.winners_disjoint
#print axioms M2FiberMix.winner_exists
