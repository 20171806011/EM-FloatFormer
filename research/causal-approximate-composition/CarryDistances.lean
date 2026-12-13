import CarryAttain

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] {c ρ b z : ℝ} (a : Atomic c ρ)
  {L M R : Pair Bool} {C : Pair I}

theorem first_incompatible (s : Shared C) (x : 0 < b) (y : 0 < z)
    (l : DiagnosticXY c z 0 L) (m : DiagnosticXY c b b M) :
    probeGain a L C + probeGain a M C < z+2*b/(1+c) := by
  have u : 0 < 1+c := by linarith [a.pos]
  have v : b < 2*b/(1+c) := (lt_div_iff₀ u).mpr (by
    linarith only [mul_lt_mul_of_pos_right a.small x])
  have t := div_mul_cancel₀ (2*b) u.ne'
  exact pair_incompatible a l m s (by linarith) (by linarith)
    (by linarith only [t,mul_pos a.pos y])

theorem other_incompatible (s : Shared C) (y : 0 < z) (e : z = (1-c)*b)
    (l : DiagnosticXY c z 0 L) (m : DiagnosticXY c b b M) (r : DiagnosticXY c 0 z R)
    (h : ρ < c/(1+c)) :
    probeGain a L C + probeGain a R C < z+(1-ρ)*z ∧
    probeGain a M C + probeGain a R C < 2*b/(1+c)+(1-ρ)*z := by
  have u : 0 < 1+c := by linarith [a.pos]
  have q : 0 < (1-ρ)*z := mul_pos (atom_bounds a).2.2.1 y
  have v : z < (1+c)*((1-ρ)*z) := by
    linarith only [mul_lt_mul_of_pos_right ((lt_div_iff₀ u).mp h) y]
  have t := div_mul_cancel₀ (2*b) u.ne'
  have w : b+z < 2*b/(1+c)+(1-ρ)*z := by
    apply (mul_lt_mul_iff_right₀ u).mp
    linarith only [v,t,e,mul_lt_mul_of_pos_right a.small y]
  exact ⟨pair_incompatible a l r s (by linarith) (by linarith)
    (by linarith only [v,mul_pos a.pos y]),pair_incompatible a m r s
      (by linarith) (by linarith) (by linarith only [v,t])⟩

end Carry

#print axioms Carry.first_incompatible
#print axioms Carry.other_incompatible
