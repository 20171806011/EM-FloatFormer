import SmoothClock

namespace Q2PhaseClock
open Set MeasureTheory intervalIntegral

noncomputable def sideVel (K r h x : ℝ) : ℝ := r-K*min h (max 0 x)
noncomputable def sideBump (K eta h x : ℝ) : ℝ :=
  -eta + ∫ t in (0:ℝ)..x, sideVel K (sideRisk K eta h) h t

theorem continuous_sideVel (K r h : ℝ) : Continuous (sideVel K r h) := by
  unfold sideVel
  have m : Continuous (fun y : ℝ => max 0 y) := (continuous_const : Continuous (fun _ : ℝ => (0:ℝ))).max (continuous_id : Continuous (@id ℝ))
  have c : Continuous (fun y : ℝ => min h (max 0 y)) :=
    (continuous_const : Continuous (fun _ : ℝ => h)).min m
  exact continuous_const.sub (continuous_const.mul c)

theorem side_range (K eta h x : ℝ) (hK : 0≤K) (he : 0≤eta) (hh : 0<h) :
    -sideRisk K eta h≤sideVel K (sideRisk K eta h) h x ∧ sideVel K (sideRisk K eta h) h x≤sideRisk K eta h := by
  have q : 0≤min h (max 0 x) := le_min hh.le (le_max_left _ _)
  have u : min h (max 0 x)≤h := min_le_left _ _
  have P : 0≤2*eta/h := div_nonneg (by linarith) hh.le
  have W := mul_le_mul_of_nonneg_left u hK
  have Z := mul_nonneg hK q
  unfold sideVel sideRisk
  exact ⟨by linarith,by linarith⟩

theorem side_lipschitz (K r h x y : ℝ) (hK : 0≤K) :
    |sideVel K r h x-sideVel K r h y|≤K*|x-y| := by
  unfold sideVel
  have e : r-K*min h (max 0 x)-(r-K*min h (max 0 y))=
      -(K*(min h (max 0 x)-min h (max 0 y))) := by ring
  rw [e,abs_neg,abs_mul,abs_of_nonneg hK,min_comm h (max 0 x),min_comm h (max 0 y),
      max_comm 0 x,max_comm 0 y]
  have e := abs_min_sub_min_le_max (max x 0) h (max y 0) h
  rw [sub_self,abs_zero,max_eq_left (abs_nonneg (max x 0-max y 0))] at e
  have u : |min (max x 0) h-min (max y 0) h|≤|max x 0-max y 0| := e
  exact mul_le_mul_of_nonneg_left (u.trans (abs_max_sub_max_le_abs _ _ _)) hK

theorem side_bump_derivative (K eta h x : ℝ) :
    HasDerivAt (sideBump K eta h) (sideVel K (sideRisk K eta h) h x) x := by
  exact ((continuous_sideVel K (sideRisk K eta h) h).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _

theorem side_bump_endpoints (K eta h : ℝ) (hh : 0<h) :
    sideBump K eta h 0= -eta ∧ sideBump K eta h h=eta ∧
      sideVel K (sideRisk K eta h) h 0=sideRisk K eta h := by
  refine ⟨by simp [sideBump],?_,by simp [sideVel,min_eq_right hh.le]⟩
  unfold sideBump
  rw [integral_congr (g:=fun q : ℝ => sideRisk K eta h-K*q) ?_,integral_affine]
  · unfold sideRisk
    field_simp [ne_of_gt hh]
    ring
  · intro q hq
    rw [uIcc_of_le hh.le] at hq
    simp [sideVel,max_eq_right hq.1,min_eq_right hq.2]

/-- A nonnegative local perturbation supported between two phase anchors.
The clock may be shifted by the same ±eta at every actually queried stamp,
while this term raises the true epoch separation at the unqueried target. -/
noncomputable def centeredLocalBump (K a x : ℝ) : ℝ :=
  timeBump (K/2) (K*a/2) (x+a) - timeBump (K/2) (K*a/2) (x-a)

theorem local_bump_zero_off_support (K a x : ℝ)
    (hK : 0≤K) (ha : 0≤a) (hx : 2*a≤|x|) :
    centeredLocalBump K a x=0 := by
  have rwk : K*a/2=(K/2)*a := by ring
  have hK' : 0≤K/2 := by linarith
  unfold centeredLocalBump
  by_cases h : 0≤x
  · rw [abs_of_nonneg h] at hx
    rw [bump_saturates (K/2) (K*a/2) a (x+a) hK' rwk ha (by linarith),
        bump_saturates (K/2) (K*a/2) a (x-a) hK' rwk ha (by linarith),sub_self]
  · rw [abs_of_nonpos (le_of_not_ge h)] at hx
    have p : x+a= -(-x-a) := by ring
    have q : x-a= -(-x+a) := by ring
    rw [p,q,bump_odd,bump_odd,
        bump_saturates (K/2) (K*a/2) a (-x-a) hK' rwk ha (by linarith),
        bump_saturates (K/2) (K*a/2) a (-x+a) hK' rwk ha (by linarith),sub_self]

theorem local_bump_peak (K a : ℝ) (hK : 0<K) (ha : 0<a) :
    centeredLocalBump K a 0=K*a^2/2 ∧ 0<centeredLocalBump K a 0 := by
  have H : (K/2)*a≤K*a/2 := by linarith
  have h := timeBump_at_height (K/2) (K*a/2) a (by linarith) ha.le H
  unfold centeredLocalBump
  rw [zero_add,zero_sub,bump_odd,h]
  have eq : K*a/2*a-K/2*a^2/2- -(K*a/2*a-K/2*a^2/2)=K*a^2/2 := by ring
  rw [eq]
  exact ⟨rfl,by positivity⟩

noncomputable def localSpeed (K a x : ℝ) : ℝ :=
  velocityBump (K/2) (K*a/2) (x+a)-velocityBump (K/2) (K*a/2) (x-a)

theorem local_bump_derivative (K a x : ℝ) :
    HasDerivAt (centeredLocalBump K a) (localSpeed K a x) x := by
  change HasDerivAt (fun y : ℝ => timeBump (K/2) (K*a/2) (y+a) - timeBump (K/2) (K*a/2) (y-a))
    (velocityBump (K/2) (K*a/2) (x+a) - velocityBump (K/2) (K*a/2) (x-a)) x
  simpa only [Pi.sub_def,Function.comp_apply,mul_one,id_eq] using
    (((timeBump_derivative (K/2) (K*a/2) (x+a)).comp x ((hasDerivAt_id x).add_const a)).sub
    ((timeBump_derivative (K/2) (K*a/2) (x-a)).comp x ((hasDerivAt_id x).sub_const a)))

theorem local_bump_speed_bound (K a x : ℝ) (hK : 0≤K) (ha : 0≤a) :
    |localSpeed K a x|≤K*a/2 := by
  have A := velocity_bounds (K/2) (K*a/2) (x+a) (by linarith) (by positivity)
  have B := velocity_bounds (K/2) (K*a/2) (x-a) (by linarith) (by positivity)
  unfold localSpeed
  exact abs_le.mpr ⟨by linarith [A.1,B.2],by linarith [A.2,B.1]⟩

theorem local_bump_speed_lipschitz (K a x y : ℝ) (hK : 0≤K) :
    |localSpeed K a x-localSpeed K a y|≤K*|x-y| := by
  unfold localSpeed
  have hK' : 0≤K/2 := by linarith
  have A := velocity_lipschitz (K/2) (K*a/2) (x+a) (y+a) hK'
  have B := velocity_lipschitz (K/2) (K*a/2) (x-a) (y-a) hK'
  rw [show x+a-(y+a)=x-y by ring] at A
  rw [show x-a-(y-a)=x-y by ring] at B
  obtain ⟨a1,a2⟩ := abs_le.mp A
  obtain ⟨b1,b2⟩ := abs_le.mp B
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms continuous_sideVel
#print axioms side_range
#print axioms side_lipschitz
#print axioms side_bump_derivative
#print axioms side_bump_endpoints
#print axioms local_bump_zero_off_support
#print axioms local_bump_peak
#print axioms local_bump_derivative
#print axioms local_bump_speed_bound
#print axioms local_bump_speed_lipschitz
end Q2PhaseClock
