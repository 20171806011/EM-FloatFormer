import Curvature

/-! New kernels for the joint curvature/noise converse.  No Fourier or
operational theorem is introduced as an axiom. See JOINT_NOISE_CURVATURE.md. -/
namespace JointNoiseCurvature
open A2Curvature

/-- The two bounded noises constrain the observation difference, uniformly
in the actions, including identical actions. -/
theorem observation_band {a b s v σ n₀ n₁ : ℝ}
    (hσ : 0 ≤ σ) (h₀ : |n₀| ≤ 4) (h₁ : |n₁| ≤ 4) :
    |(sensor a s v + σ*n₀) - (sensor b s v + σ*n₁) - (b-a)*s| ≤ 8*σ := by
  have hid : (sensor a s v + σ*n₀) - (sensor b s v + σ*n₁) - (b-a)*s =
      σ*(n₀-n₁) := by unfold sensor; ring
  rw [hid, abs_mul, abs_of_nonneg hσ]
  have hh : |n₀-n₁| ≤ 8 := (abs_sub _ _).trans (by linarith)
  nlinarith

/-- Two successful endpoint predictions impose the curved residual. -/
theorem endpoint_residual {s z f g q : ℝ}
    (h₀ : |z-f| ≤ q) (h₁ : |z-F 1 s-g| ≤ q) :
    |f-g-F 1 s| ≤ 2*q := by
  obtain ⟨h₀l,h₀u⟩ := abs_le.mp h₀
  obtain ⟨h₁l,h₁u⟩ := abs_le.mp h₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A conservative actual exponential Lipschitz bound on the needed compact
interval; no unproved derivative estimate is assumed. -/
theorem actual_lipschitz {x y : ℝ} (hy : Real.exp y ≤ 2)
    (hxy : |x-y| ≤ 1) : |F 1 x-F 1 y| ≤ 5*|x-y| := by
  have hr := remainder_bound (δ := 1) (by norm_num) hy hxy
  have hc : |slope 1 y| ≤ 3 := by
    unfold slope
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hsq : (x-y)^2 ≤ |x-y| := by
    have h := mul_le_mul_of_nonneg_left hxy (abs_nonneg (x-y))
    nlinarith [sq_abs (x-y)]
  calc
    |F 1 x-F 1 y| = |(F 1 x-F 1 y-slope 1 y*(x-y)) + slope 1 y*(x-y)| := by ring_nf
    _ ≤ |F 1 x-F 1 y-slope 1 y*(x-y)| + |slope 1 y*(x-y)| := abs_add_le _ _
    _ ≤ 5*|x-y| := by
      rw [abs_mul]
      have hh := mul_le_mul_of_nonneg_right hc (abs_nonneg (x-y))
      nlinarith

/-- Transfer success to the noiseless difference coordinate for every
strictly positive action gap. There is no minimum-gap hypothesis. -/
theorem transfer_residual {s u f g q σ D : ℝ}
    (hD : 0 < D) (hres : |f-g-F 1 s| ≤ 2*q)
    (hdist : |s-u| ≤ 8*σ/D) (hu : Real.exp u ≤ 2)
    (hstep : |s-u| ≤ 1) :
    |f-g-F 1 u| ≤ 2*q+40*σ/D := by
  have hlip := actual_lipschitz hu hstep
  calc
    _ = |(f-g-F 1 s)+(F 1 s-F 1 u)| := by ring_nf
    _ ≤ |f-g-F 1 s|+|F 1 s-F 1 u| := abs_add_le _ _
    _ ≤ 2*q+5*(8*σ/D) := by linarith
    _ = 2*q+40*σ/D := by ring

/-- The raw observation area factor is D sqrt(tau). Its square is uniformly
O(sigma) even as D tends to zero. -/
theorem gap_scale {D r σ : ℝ} (hD : 0 < D) (hD₁ : D ≤ 1)
    (hr : 0 ≤ r) (hrs : r ≤ σ) :
    D^2*(8*r+40*σ/D) ≤ 48*σ := by
  have hσ : 0 ≤ σ := hr.trans hrs
  have hDsq : D^2 ≤ 1 := by nlinarith
  have hfirst : D^2*r ≤ σ :=
    (mul_le_mul_of_nonneg_right hDsq hr).trans (by simpa using hrs)
  have hsecond : D*σ ≤ σ := by nlinarith
  have hid : D^2*(8*r+40*σ/D) = 8*(D^2*r)+40*(D*σ) := by
    field_simp
  rw [hid]
  linarith

theorem sqrt_gap_scale {D r σ : ℝ} (hD : 0 < D) (hD₁ : D ≤ 1)
    (hr : 0 ≤ r) (hrs : r ≤ σ) :
    D*Real.sqrt (8*r+40*σ/D) ≤ Real.sqrt (48*σ) := by
  have hσ : 0 ≤ σ := hr.trans hrs
  have hτ : 0 ≤ 8*r+40*σ/D := by positivity
  have hleft : 0 ≤ D*Real.sqrt (8*r+40*σ/D) := by positivity
  have hsq := gap_scale hD hD₁ hr hrs
  have hid := Real.sq_sqrt hτ
  have hout := Real.sq_sqrt (show 0 ≤ 48*σ by positivity)
  nlinarith [Real.sqrt_nonneg (48*σ)]

/-- Covering algebra, separated from the not-yet-formalized measure proof. -/
theorem cover_budget {N C r σ : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hσ : 0 < σ) (hcover : (1/2:ℝ) ≤ N*(C*r^2/Real.sqrt σ)) :
    Real.sqrt σ/(2*C*r^2) ≤ N := by
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  apply (div_le_iff₀ (by positivity : 0 < 2*C*r^2)).mpr
  have h := (le_div_iff₀ hs).mp (show (1/2:ℝ) ≤ N*C*r^2/Real.sqrt σ by
    simpa only [mul_div_assoc, mul_assoc] using hcover)
  nlinarith

/-- r=u^4, sigma=u^2, epsilon=u^8: the new lower main term is 7/8. -/
theorem seven_eighths_identity (u : ℝ) :
    -2*Real.log (u^4)+(1/2:ℝ)*Real.log (u^2) =
      (7/8:ℝ)*(-Real.log (u^8)) := by
  simp only [Real.log_pow]
  ring

/-- The coarser-residue proposal's two candidate states can have exactly
identical observations at its prescribed action, yet different demands. -/
theorem alias_identity {c : ℝ} (hc : c ≠ 0) (s v z h : ℝ) :
    sensor (1/c) (s+h) (v+h/c) = sensor (1/c) s v ∧
    target 1 (1/c) (s+h) (z+h) - target 1 (1/c) s z =
      h-(F 1 (s+h)-F 1 s)/c := by
  constructor
  · unfold sensor
    field_simp
    <;> ring
  · unfold target
    field_simp
    <;> ring
/-- Actual exponential lower bound behind the failed residue codec's alias
separation; this is not merely a sensor identity. -/
theorem alias_curvature_gap {s h : ℝ} (hh : 0 ≤ h) :
    h/2-Real.exp s*(Real.exp h-1)/2 ≤ -h*s/2 := by
  have hs : 1+s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have he : h ≤ Real.exp h-1 := by linarith [Real.add_one_le_exp h]
  have hm : (1+s)*h ≤ Real.exp s*(Real.exp h-1) :=
    mul_le_mul hs he hh (Real.exp_pos s).le
  nlinarith
end JointNoiseCurvature

#print axioms JointNoiseCurvature.observation_band
#print axioms JointNoiseCurvature.endpoint_residual
#print axioms JointNoiseCurvature.actual_lipschitz
#print axioms JointNoiseCurvature.transfer_residual
#print axioms JointNoiseCurvature.gap_scale
#print axioms JointNoiseCurvature.sqrt_gap_scale
#print axioms JointNoiseCurvature.cover_budget
#print axioms JointNoiseCurvature.seven_eighths_identity
#print axioms JointNoiseCurvature.alias_identity

#print axioms JointNoiseCurvature.alias_curvature_gap
