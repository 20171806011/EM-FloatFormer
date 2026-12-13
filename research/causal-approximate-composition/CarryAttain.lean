import CarryDisjoint

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {D : Type} [Fintype D] {Z : D → Type} [∀ i, Fintype (Z i)]
  {H : ∀ i, Pair (Z i)} {c ρ : ℝ} {a : Atomic c ρ}

/-- This lower-bound assumption only asks for no false acceptances on
binary input pairs. Tests may even be supported outside the floor class. -/
def DetectBinary (a : Atomic c ρ) (H : ∀ i, Pair (Z i)) :=
  (∀ i, Shared (H i)) ∧ ∀ A : Pair Bool, Shared A → ∀ d : ℝ, 0 ≤ d →
    (∀ i, probeGain a A (H i) ≤ d) → ProbeBound a A d

theorem attain_binary (p : DetectBinary a H) {A : Pair Bool} (s : Shared A)
    {d : ℝ} (v : 0 < d) (k : ∀ b : ℝ, ProbeBound a A b → d ≤ b) :
    ∃ i, d ≤ probeGain a A (H i) := by
  by_contra! h
  obtain ⟨t,_,w,u,g⟩ := common_step v (fun i => d-probeGain a A (H i))
    (fun i => sub_pos.mpr (h i))
  have e := k (d-t) (p.2 A s _ (sub_nonneg.mpr u.le) (fun i => by linarith only [g i]))
  linarith only [w,e]

theorem reach_spectrum (p : DetectBinary a H) {b z : ℝ} {L M R : Pair Bool}
    (x : 0 < b) (y : 0 < z) (l : DiagnosticXY c z 0 L)
    (m : DiagnosticXY c b b M) (r : DiagnosticXY c 0 z R) :
    (∃ i, z ≤ probeGain a L (H i)) ∧
    (∃ j, 2*b/(1+c) ≤ probeGain a M (H j)) ∧
    (∃ k, (1-ρ)*z ≤ probeGain a R (H k)) := by
  have u : 0 < 1+c := by linarith [a.pos]
  have v := (atom_bounds a).2.2.1
  refine ⟨attain_binary p l.1 y ?_,attain_binary p m.1 (by positivity) ?_,
    attain_binary p r.1 (by positivity) ?_⟩
  · intro d t
    exact l.2.1.symm.trans_le ((finite_floor a _ l.1).mp t).1
  · intro d t
    have k := ((finite_floor a _ m.1).mp t).2.1
    rw [m.2.1,m.2.2] at k
    rw [div_le_iff₀ u]
    linarith only [k]
  intro d t
  have k := ((finite_floor a _ r.1).mp t).2.2
  have w : 0 ≤ testGap R (mirror a.pos) (farPrice c ρ) := by
    rw [gap_far _ _ a.small.le (atom_bounds a).2.2.2.2]
    exact profile_nonneg _ _
  rw [r.2.2] at k
  linarith only [k,mul_nonneg a.floor.le w]

end Carry

#print axioms Carry.attain_binary
#print axioms Carry.reach_spectrum
