import Std
namespace ReaderRegularity

/-- Integer numerator of cubic smoothstep at x/d. -/
def rampNum (d x : Int) : Int := x*x*(3*d-2*x)
def slopeNum (d x : Int) : Int := 6*x*(d-x)

theorem ramp_complement (d x : Int) :
    d*d*d-rampNum d x = (d-x)*(d-x)*(d+2*x) := by
  have hsq : (d-x)*(d-x) = d*d-2*(d*x)+x*x := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm x d]
    omega
  rw [hsq]
  simp only [rampNum,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add]
  have e1 : d*d*(2*x)=2*(d*d*x) := by ac_rfl
  have e2 : (2*(d*x))*d=2*(d*d*x) := by ac_rfl
  have e3 : (2*(d*x))*(2*x)=4*(d*x*x) := by
    calc (2*(d*x))*(2*x)=(2*2)*(d*x*x) := by ac_rfl
         _=4*(d*x*x) := rfl
  have e4 : x*x*d = d*x*x := by ac_rfl
  have e5 : x*x*(3*d)=3*(d*x*x) := by ac_rfl
  have e6 : x*x*(2*x)=2*(x*x*x) := by ac_rfl
  rw [e1,e2,e3,e4,e5,e6]
  omega

theorem ramp_range (d x : Int) (hx : 0≤x) (hxd : x≤d) :
    0≤rampNum d x ∧ rampNum d x≤d*d*d := by
  constructor
  · exact Int.mul_nonneg (Int.mul_nonneg hx hx) (by omega)
  · have h : 0 ≤ (d-x)*(d-x)*(d+2*x) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    rw [←ramp_complement] at h
    omega

theorem ramp_seams (d : Int) :
    rampNum d 0=0 ∧ rampNum d d=d*d*d ∧
      slopeNum d 0=0 ∧ slopeNum d d=0 := by
  have h := ramp_complement d d
  simp [rampNum, slopeNum] at h ⊢
  omega

theorem slope_bound (d x : Int) (hx : 0≤x) (hxd : x≤d) :
    0≤slopeNum d x ∧ 2*slopeNum d x ≤ 3*(d*d) := by
  constructor
  · exact Int.mul_nonneg (Int.mul_nonneg (by decide) hx) (by omega)
  · have sq : 0≤(d-2*x)*(d-2*x) := by
      by_cases h : 0≤d-2*x
      · exact Int.mul_nonneg h h
      · have h' : 0≤ -(d-2*x) := by omega
        simpa only [Int.neg_mul_neg] using Int.mul_nonneg h' h'
    have hr : (d-2*x)*(d-2*x) = d*d-4*(x*(d-x)) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have e1 : (2*x)*d=2*(x*d) := by ac_rfl
      have e2 : d*(2*x)=2*(x*d) := by ac_rfl
      have e3 : (2*x)*(2*x)=4*(x*x) := by
        calc (2*x)*(2*x)=(2*2)*(x*x) := by ac_rfl
             _=4*(x*x) := rfl
      rw [e1,e2,e3]
      omega
    rw [hr] at sq
    unfold slopeNum
    rw [Int.mul_assoc 6 x (d-x)]
    omega

theorem curvature_bound (d x : Int) (hx : 0≤x) (hxd : x≤d) :
    -6*d ≤ 6*d-12*x ∧ 6*d-12*x ≤ 6*d := by omega

/-- Convolution support can't leave the original wider constant plateau:
all lengths are multiplied by 8 in normalized period units. -/
theorem collar_survives_mollification (e h H : Int)
    (he : -2*H≤e ∧ e≤2*H) (hh : -H≤h ∧ h≤H) :
    -3*H≤e-h ∧ e-h≤3*H := by omega

theorem nearest_left_or_right_collar (e H : Int)
    (he : -3*H≤e ∧ e≤3*H) :
    (0≤e ∧ e≤3*H) ∨ (5*H≤e+8*H ∧ e+8*H<8*H) := by omega

theorem strict_noise_guard (tau r nz H : Int) (hr : 0<r)
    (hH : 4*tau+4*r+12*nz≤H) :
    4*tau+2*r+12*nz<H := by omega

theorem saturation_collar (t u h : Int)
    (ht : -12≤t ∧ t≤4) (hu : -2≤u ∧ u≤2) (hh : -1≤h ∧ h≤1) :
    -16≤t+u-h ∧ t+u-h≤16 := by omega

theorem rare_tail_budget (good bad budget : Int)
    (hg : 4*good≤budget) (hb : 4*bad≤budget) : 2*(good+bad)≤budget := by omega

/-- Saturating the good-set amplitude by a compact fixed cutoff can be
split into a pure amplitude shift plus an independent phase error. -/
theorem cutoff_phase_split (a b e f : Int) :
    a*e-b*f = a*(e-f)+(a-b)*f := by
  simp only [Int.mul_sub, Int.sub_mul]
  omega

/-- Once the two endpoint slopes are small within a strip, they cannot
cancel the expanding target. Scaled signed displacement version. -/
theorem small_slopes_expand (s F a b : Int)
    (hF : 8*s≤F) (ha : -s≤a ∧ a≤s) (hb : -s≤b ∧ b≤s) :
    6*s≤F-(a-b) := by omega

#print axioms ramp_complement
#print axioms ramp_range
#print axioms ramp_seams
#print axioms slope_bound
#print axioms curvature_bound
#print axioms collar_survives_mollification
#print axioms nearest_left_or_right_collar
#print axioms strict_noise_guard
#print axioms saturation_collar
#print axioms rare_tail_budget
#print axioms cutoff_phase_split
#print axioms small_slopes_expand
end ReaderRegularity
