import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace LinearCap
/-- x=√(s+p), z=√s; the difference of this primitive is the price difference. -/
noncomputable def J (x z : ℝ) : ℝ := 8/3*x^3-8*z*x^2
theorem bregman (x y z : ℝ) :
    J x z-J y z-(4*y-8*z)*(x^2-y^2)=(4/3)*(x-y)^2*(2*x+y) := by
  unfold J; ring
theorem strong_radius (U x y : ℝ) (h₁ : 0≤x) (h₂ : 0≤y)
    (hx : x≤U) (hy : y≤U) : 3*(x+y)^2≤4*U*(2*x+y) := by
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hx), mul_nonneg h₁ (sub_nonneg.mpr hy),
    mul_nonneg h₂ (sub_nonneg.mpr hx), mul_nonneg h₂ (sub_nonneg.mpr hy)]
theorem cap_growth (U x y z : ℝ) (hU : 0<U)
    (hx : 0≤x) (hy : 0≤y) (hxU : x≤U) (hyU : y≤U)
    (kkt : 0 ≤ (4*y-8*z)*(x^2-y^2)) :
    (x^2-y^2)^2/U ≤ J x z-J y z := by
  apply (div_le_iff₀ hU).2
  have e := bregman x y z
  have r := mul_le_mul_of_nonneg_right (strong_radius U x y hx hy hxU hyU)
            (sq_nonneg (x-y))
  have h := mul_nonneg kkt (le_of_lt hU)
  have id : J x z-J y z = (4*y-8*z)*(x^2-y^2) + 4/3*(x-y)^2*(2*x+y) := by linarith
  rw [id]; nlinarith only [r,h]
theorem boundary_kkt (x y z : ℝ) (hx : 0≤x) (hxy : x≤y) (hy : y≤2*z) :
    0≤(4*y-8*z)*(x^2-y^2) := by
  apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤y+x by linarith)]
theorem stationary_kkt (x z : ℝ) : (4*(2*z)-8*z)*(x^2-(2*z)^2)=0 := by ring
/-- The time map at p=3s and at general p, using square-root variables. -/
theorem interior_time (z : ℝ) (hz : z≠0) :
  4*(2*z-z)+4*(1-3*z^2)/z = 4/z-8*z := by field_simp; ring
theorem cap_transition (z : ℝ) (hz : z≠0) :
  4/z-8*z = 4*(3-2*(3*z^2))/(3*z) := by field_simp; ring
theorem slope_nonpos (x z : ℝ) (h : x≤2*z) : 4*(x-2*z)≤0 := by linarith
/-- One-sided small-cap energy limit, s=(4/c)^2. -/
theorem endpoint_energy (c : ℝ) (hc : c≠0) : 8*(4/c)-(4/c)^2*c=16/c := by
  field_simp; ring
theorem endpoint_slope (c : ℝ) : 4*(4/c-2*(4/c)) = -(16/c) := by ring
/-- Retained endpoints fit under the exact integer cap if we reserve the block budget. -/
theorem discrete_guard (k h b M t : ℕ) (hb : h≤b)
    (hM : 2*b+2≤M) (ht : t≤M) (hk : k=max 1 (t-b)) :
    k+h≤M ∧ h+b+1≤M := by omega
/-- The tail loses at most one block relative to the desired integer target. -/
theorem rounding_guard (b t k : ℕ) (hk : k=max 1 (t-b)) :
    t≤k+b ∧ k≤t+1 := by omega
theorem move_excess (n k q r : ℤ) (h : q=n-k+r) :
  (2*n-1+2*q) = 4*n-2*k+2*r-1 := by omega
theorem peak_error (U gap peak : ℝ) (hU : 0<U) (h : peak^2/U≤gap) :
    peak^2≤U*gap := by have := (div_le_iff₀ hU).mp h; linarith
theorem rescale_gap (G T c s : ℝ) (hT : T≠0) (hc : c≠0) :
    G*((T/c+c/T)/2)-s*c - (G-s*c) = G*(T-c)^2/(2*T*c) := by
  field_simp; ring
#print axioms bregman
#print axioms strong_radius
#print axioms cap_growth
#print axioms boundary_kkt
#print axioms stationary_kkt
#print axioms interior_time
#print axioms cap_transition
#print axioms slope_nonpos
#print axioms endpoint_energy
#print axioms endpoint_slope
#print axioms discrete_guard
#print axioms rounding_guard
#print axioms move_excess
#print axioms peak_error
#print axioms rescale_gap
end LinearCap
