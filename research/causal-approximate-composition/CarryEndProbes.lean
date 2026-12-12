import CarryNecessary

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] {c ρ : ℝ} (a : Atomic c ρ) (A : Pair I)

theorem probe_merger (h : ρ = c/(1+c)) :
    probeGain a A (rightProbe a) = probeGain a A (mirror a.pos) := by
  have x : c ≠ 0 := a.pos.ne'
  have y : 1+c ≠ 0 := by linarith [a.pos]
  have g : farPrice c ρ = 1/c := by
    rw [farPrice,h]
    field_simp
    ring
  unfold probeGain
  rw [right_price a A,middle_price a A,g,gap_at_reciprocal _ _ a.small.le,h]
  field_simp
  ring

/-- At the boundary only the first two probes are needed. -/
theorem two_probe_edge (h : ρ = c/(1+c)) (s : Shared A) (d : ℝ) :
    ProbeBound a A d ↔
      probeGain a A (leftProbe a) ≤ d ∧ probeGain a A (mirror a.pos) ≤ d := by
  rw [ProbeBound,atomic_iff a A s d]
  have u (C : Pair Bool) :
      fixed A C ≤ fixed (mirror a.pos) C+d ↔ probeGain a A C ≤ d :=
    sub_le_iff_le_add'.symm
  simp_rw [u]
  constructor
  · exact fun t => ⟨t _ (Or.inl rfl),t _ (Or.inr (Or.inl rfl))⟩
  rintro ⟨x,y⟩ C z
  rcases z with rfl|rfl|rfl
  · exact x
  · exact y
  exact (probe_merger a A h).trans_le y

end Carry

#print axioms Carry.probe_merger
#print axioms Carry.two_probe_edge
