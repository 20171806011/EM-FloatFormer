import Trace
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped InnerProductSpace
noncomputable section
namespace Spectral

variable {U E Z X : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Unit command, specified by the interface. -/
def Probe (U : Type) [NormedAddCommGroup U] := {a : U // ‖a‖ = 1}

def probeVec (a : Probe U) : U := a.val

omit [InnerProductSpace ℝ U] in
theorem probe_norm (a : Probe U) : ‖probeVec a‖ = 1 := a.property

/-- Multiplicative inner product of rank-one matrices, with Frobenius norm. -/
structure Outer (U E Z : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  make : U → E → Z
  inner : ∀ a v b d, ⟪make a b, make v d⟫_ℝ = ⟪a,v⟫_ℝ * ⟪b,d⟫_ℝ

def cosProbe (a v : Probe U) := ⟪probeVec a, probeVec v⟫_ℝ

theorem cos_bounds (a v : Probe U) : |cosProbe a v| ≤ 1 := by
  simpa [cosProbe,probe_norm] using abs_real_inner_le_norm (probeVec a) (probeVec v)

theorem cos_self (v : Probe U) : cosProbe v v = 1 := by
  rw [cosProbe, real_inner_self_eq_norm_sq, probe_norm, one_pow]

theorem outer_norm (T : Outer U E Z) (a : Probe U) (b : E) :
    ‖T.make (probeVec a) b‖^2 = ‖b‖^2 := by
  rw [← real_inner_self_eq_norm_sq, T.inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, probe_norm, one_pow, one_mul]

theorem outer_distance (T : Outer U E Z) (a v : Probe U) (b d : E) :
    dist (T.make (probeVec a) b) (T.make (probeVec v) d) ^ 2 =
      ‖b‖^2 - 2*cosProbe a v*⟪b,d⟫_ℝ + ‖d‖^2 := by
  rw [dist_eq_norm, norm_sub_sq_real, outer_norm, outer_norm, T.inner, cosProbe]
  ring

theorem resolved_distance (T : Outer U E Z) (a v : Probe U) (b d : E) :
    dist (T.make (probeVec a) b) (T.make (probeVec v) d) ^ 2 =
      ‖b - cosProbe a v • d‖^2 + (1 - cosProbe a v ^ 2)*‖d‖^2 := by
  rw [outer_distance, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A checkable spectral gap, also allowing a completely zero channel. -/
structure Channel (X U E : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  response : X → Probe U → E
  best : X → Probe U
  gapRatio : ℝ
  nonneg : 0 ≤ gapRatio
  strict : gapRatio < 1
  orthogonal : ∀ x a, let d := response x (best x)
    ⟪d, response x a - cosProbe a (best x) • d⟫_ℝ = 0
  residual : ∀ x a, let d := response x (best x)
    ‖response x a - cosProbe a (best x) • d‖ ^ 2 ≤
      gapRatio ^ 2 * ((1 - cosProbe a (best x) ^ 2) * ‖d‖^2)

def slope (H : Channel X U E) (x : X) := H.response x (H.best x)

def feature (H : Channel X U E) (T : Outer U E Z) (x : X) : Z :=
  T.make (probeVec (H.best x)) (slope H x)

theorem cross_term {k t : ℝ} {w u : E} (hk : 0 ≤ k)
    (h : ‖u‖ ^ 2 ≤ k ^ 2*t) : |2 * ⟪w,u⟫_ℝ| ≤ k*(‖w‖^2 + t) := by
  have h1 := abs_real_inner_le_norm w u
  have h2 : 2*‖w‖*‖u‖ ≤ k*(‖w‖^2+t) := by
    by_cases hz : k = 0
    · have hu : ‖u‖ = 0 := by rw [hz] at h; nlinarith
      simp [hu,hz]
    · apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hk (Ne.symm hz))).mp
      nlinarith [sq_nonneg (k*‖w‖ - ‖u‖)]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

omit [InnerProductSpace ℝ E] in
theorem angular_nonneg (a v : Probe U) (d : E) :
    0 ≤ (1 - cosProbe a v ^ 2) * ‖d‖^2 := by
  have h := abs_le.mp (cos_bounds a v)
  exact mul_nonneg (by nlinarith [h.1,h.2]) (sq_nonneg _)

theorem residual_bound (H : Channel X U E) (T : Outer U E Z) (x : X)
    (a : Probe U) (b : E) :
    |2 * ⟪b,H.response x a - cosProbe a (H.best x) • slope H x⟫_ℝ| ≤
      H.gapRatio * dist (T.make (probeVec a) b) (feature H T x) ^ 2 := by
  rw [feature, resolved_distance]
  have h := cross_term (w := b - cosProbe a (H.best x) • slope H x)
    H.nonneg (H.residual x a)
  rw [← show slope H x = H.response x (H.best x) from rfl] at h
  rw [inner_sub_left, real_inner_smul_left, show
    ⟪slope H x, H.response x a - cosProbe a (H.best x) • slope H x⟫_ℝ = 0 from
    H.orthogonal x a, mul_zero, sub_zero] at h
  exact h

end Spectral

#print axioms Spectral.probe_norm
#print axioms Spectral.cos_bounds
#print axioms Spectral.cos_self
#print axioms Spectral.outer_norm
#print axioms Spectral.outer_distance
#print axioms Spectral.resolved_distance
#print axioms Spectral.cross_term
#print axioms Spectral.angular_nonneg
#print axioms Spectral.residual_bound
