import Quota
import Finite
noncomputable section
namespace Tilt

variable {u : ℝ} {n m : ℕ}

theorem selective_one (a : 0 ≤ u) (g : m ≤ 2^(n+1)) :
    (∀ A : Event (n+1), size A=m →
      value u 1 0 (segment (n+1) m) ≤ value u 1 0 A) ∧
    2^(n+1) * (value u 1 0 (segment (n+1) m)-density (n+1) m) =
      u * (ibill (n+1) m:ℝ) := by
  have e : mass (segment (n+1) m)=density (n+1) m := by rw [size_density,segment_size g]
  constructor
  · intro A t
    have p := hard_lower A 1 0
    rw [t,← hard_segment g] at p
    rw [one_interpolation a,one_interpolation a A,e,size_density,t]
    linarith only [mul_le_mul_of_nonneg_left p a]
  have z := hard_launch (segment (n+1) m)
  rw [segment_size g,e] at z
  rw [one_interpolation a,e,← z]
  ring

theorem operational_floor (a : 0 ≤ u) (b : u ≤ 1) (A : Event n) (r s : ℕ) :
    ∃ P, legal r s P ∧ mass A + u * (((r:ℝ)+2*s)/((r:ℝ)+2*s+Real.sqrt ((n:ℝ)+9))) *
      (mass A*(1-mass A)) ≤ run u A P := by
  exact (mixed_exact a b A r s _).mp (finite_all a b A r s)

theorem operational_cascade (g : m ≤ 2^n) (r s : ℕ) (z : ℝ) :
    (∀ A : Event n, size A=m → ∃ P, legal r s P ∧ z ≤ run 1 A P) ↔ z ≤ cascade n r s m := by
  constructor
  · intro h
    have k := (mixed_exact (by norm_num : (0:ℝ) ≤ 1) le_rfl _ r s _).mpr
      (h (segment n m) (segment_size g))
    rwa [hard_segment g] at k
  intro t A v
  apply (mixed_exact (by norm_num : (0:ℝ) ≤ 1) le_rfl _ r s _).mp
  rw [←v] at t
  exact t.trans (hard_lower A r s)

end Tilt
end

#print axioms Tilt.selective_one
#print axioms Tilt.operational_floor
#print axioms Tilt.operational_cascade
