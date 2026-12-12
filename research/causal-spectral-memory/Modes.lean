import Regret
open scoped InnerProductSpace
noncomputable section
namespace Spectral

variable {U E Z X : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem remove_axis (a v : Probe U) :
    ⟪probeVec a - cosProbe a v • probeVec v,probeVec v⟫_ℝ = 0 ∧
    ‖probeVec a - cosProbe a v • probeVec v‖^2 = 1 - cosProbe a v ^ 2 := by
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,probe_norm,probe_norm,cosProbe]
  constructor <;> ring

/-- K is the physical, task-weighted map from a command to response coefficients. -/
structure Modes (X U E : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  K : X → U →ₗ[ℝ] E
  v : X → Probe U
  k : ℝ
  interval : 0 ≤ k ∧ k < 1
  leading : ∀ x a, ⟪K x (probeVec (v x)), K x a⟫_ℝ =
      ⟪a, probeVec (v x)⟫_ℝ * ‖K x (probeVec (v x))‖ ^ 2
  rest : ∀ x a, ⟪a, probeVec (v x)⟫_ℝ = 0 →
      ‖K x a‖ ^ 2 ≤ k ^ 2 * (‖a‖ ^ 2 * ‖K x (probeVec (v x))‖ ^ 2)

def induced (S : Modes X U E) : Channel X U E where
  response x a := S.K x (probeVec a)
  best := S.v
  gapRatio := S.k
  nonneg := S.interval.1
  strict := S.interval.2
  orthogonal := by
    intro x a
    dsimp only
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      S.leading,cosProbe,sub_self]
  residual := by
    intro x a
    dsimp only
    have h := S.rest x _ (remove_axis a (S.v x)).1
    rw [map_sub,map_smul,(remove_axis a (S.v x)).2] at h
    exact h

def singleMode (v : X → Probe U) (d : X → E) : Channel X U E where
  response x a := cosProbe a (v x) • d x
  best := v
  gapRatio := 0
  nonneg := le_rfl
  strict := zero_lt_one
  orthogonal := by intro x a; simp [cos_self]
  residual := by intro x a; simp [cos_self]

theorem single_slope (v : X → Probe U) (d : X → E) (x : X) :
    slope (singleMode v d) x = d x := by
  simp [slope,singleMode,cos_self]

theorem fixed_direction_cost (v : X → Probe U) (d : E)
    (T : Outer U E Z) (x y : X) :
    dist (feature (singleMode v (fun _ => d)) T x)
      (feature (singleMode v (fun _ => d)) T y) ^ 2 =
      ‖d‖^2 * dist (probeVec (v x)) (probeVec (v y))^2 := by
  rw [feature,feature,single_slope,single_slope,outer_distance,real_inner_self_eq_norm_sq]
  simp only [singleMode,cosProbe,dist_eq_norm,norm_sub_sq_real,probe_norm]
  ring

theorem mixed_response (α b c : ℝ) :
    ((α+b) + (α-b) + (α+c) + (α-c))/4 = α ∧
    ((α+b)^2 + (α-b)^2 + (α+c)^2 + (α-c)^2)/4 = α^2 + (b^2 + c^2)/2 := by
  constructor <;> ring

theorem hidden_bound {u v : ℝ} (h : u^2 + v^2 ≤ 1) :
    (2*u)^2 + v^2 ≤ 4 ∧ 4 - ((2*u)^2 + v^2) ≥ 3*(1-u^2) := by
  constructor <;> nlinarith

theorem late_bound {u v w t : ℝ} (h : u^2 + v^2 + w^2 + t^2 ≤ 1) :
    8 - ((2*u)^2 + (4*v)^2/2 + (3*w)^2/2 + t^2) ≥ (7/2)*(1-v^2) := by
  nlinarith [sq_nonneg u, sq_nonneg t]

theorem early_bound {u v t : ℝ} (h : u^2 + v^2 + t^2 ≤ 1) :
    16 - ((2*u)^2 + (4*v)^2 + t^2) ≥ 12*(1-v^2) ∧
    9 - ((2*u)^2 + (3*v)^2 + t^2) ≥ 5*(1-v^2) := by
  constructor <;> nlinarith [sq_nonneg t]

theorem mode_floors :
    1-(4:ℝ)/(5*16^2) = 319/320 ∧ 1-(8:ℝ)/(5*16^2) = 159/160 ∧
    1-((16:ℝ)+9)/(2*5*16^2) = 507/512 := by norm_num

end Spectral

#print axioms Spectral.remove_axis
#print axioms Spectral.single_slope
#print axioms Spectral.fixed_direction_cost
#print axioms Spectral.mixed_response
#print axioms Spectral.hidden_bound
#print axioms Spectral.late_bound
#print axioms Spectral.early_bound
#print axioms Spectral.mode_floors
