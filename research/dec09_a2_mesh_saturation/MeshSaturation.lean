import Std
namespace MeshSaturation

/-- At least half a bin's mass is good at both states; the bin itself
has at least one eighth of its width in mass. -/
theorem common_good_mass (mass badL badR h common : Int)
    (dense : h≤8*mass) (left : 4*badL≤mass) (right : 4*badR≤mass)
    (inclusion_exclusion : mass-badL-badR≤common) : h≤16*common := by omega

/-- Anti-concentration turns retained common mass into query diameter.
The interval error is paid once, not once per endpoint. -/
theorem anticons_small (mass h intercept diamSlope : Int)
    (retain : h≤16*mass) (inter : mass≤diamSlope+intercept)
    (fine : 32*intercept≤h) : h≤32*diamSlope := by omega

theorem screening_total (sparse badAncestor ownBad kept : Int)
    (sparseBound : sparse≤32) (ancestorBound : badAncestor≤4)
    (badBound : ownBad≤1) (unionBound : 256-sparse-badAncestor-ownBad≤kept) :
    219≤kept ∧ 192<kept := by omega

/-- If h is at least half the smaller admissible scale, its product
with horizontal separation controls the minimum of separation and W. -/
theorem scale_product (u W : Nat) (scaled : Nat)
    (hu : u≤2*scaled ∨ W≤2*scaled) :
    min u W≤2*scaled := by omega

/-- Exact power comparison for the Gaussian-shift margin. With R=σ/r,
the allowed likelihood-factor upper bound x has x^32≤R; hence the
threshold (2C)^32<R^31 implies 2Cx<R. Denominator-free version. -/
theorem likelihood_power_margin (x R C : Nat) (hR : 0<R)
    (hx : x^32≤R) (hc : (2*C)^32<R^31) : 2*C*x<R := by
  by_cases h : 2*C*x<R
  · exact h
  · have H₁ := Nat.pow_le_pow_left (Nat.le_of_not_gt h) 32
    rw [Nat.mul_pow] at H₁
    have H₂ := Nat.mul_le_mul_left ((2*C)^32) hx
    have H₃ := Nat.mul_lt_mul_of_pos_right hc hR
    have he : R^31*R = R^32 := rfl
    rw [he] at H₃
    omega

theorem coarse_pair_localizes (u W sigma err : Nat)
    (hW : sigma≤W) (hc : min u W≤err) (he : err<sigma) :
    u≤err ∧ u<sigma := by omega

def targetDiff (z u t : Int) : Int := z-t*u

theorem pair_two_queries (z u t q : Int) :
    targetDiff z u t-targetDiff z u q = (q-t)*u := by
  simp only [targetDiff,Int.sub_mul]
  omega

theorem bounded_sensor_shift (w d : Int) (W : Int)
    (hw : -W≤w ∧ w≤W) (hd : -W≤d ∧ d≤W) :
    -2*W≤w+d ∧ w+d≤2*W := by omega

theorem bin_thinning_abstraction (k P theta hits : Nat)
    (occupancy : P≤4*k) (cross : hits≤theta+2) :
    P*hits≤4*k*(theta+2) := by
  have h1 := Nat.mul_le_mul_right hits occupancy
  have h2 := Nat.mul_le_mul_left (4*k) cross
  exact Nat.le_trans h1 h2

/-- Grid denominator ceil(1/σ) with rational σ=sigma/denominator. -/
theorem dense_grid_model_link (sigma denominator : Nat)
    (hp : 0<sigma) (hsmall : sigma≤denominator) :
    let P := (denominator+sigma-1)/sigma
    denominator≤P*sigma ∧ P*sigma≤2*denominator := by
  let n := denominator+sigma-1
  have h1 := Nat.mod_lt n hp
  have h2 := Nat.mod_add_div n sigma
  have h3 : n%sigma+(n/sigma)*sigma=n := by
    simpa only [Nat.mul_comm sigma (n/sigma)] using h2
  change denominator≤n/sigma*sigma ∧ n/sigma*sigma≤2*denominator
  unfold n at h1 h3 ⊢
  omega

theorem likelihood_completes_square (u d : Int) :
    -u*u+4*d*u-2*d*d = -(u-2*d)*(u-2*d)+2*d*d := by
  simp only [Int.neg_mul,Int.sub_mul,Int.mul_sub]
  have e1 : (2*d)*u=2*(d*u) := by ac_rfl
  have e2 : u*(2*d)=2*(d*u) := by ac_rfl
  have e3 : (2*d)*(2*d)=4*(d*d) := by
    calc (2*d)*(2*d)=(2*2)*(d*d) := by ac_rfl
         _=4*(d*d) := rfl
  rw [e1,e2,e3]
  simp only [Int.mul_assoc]
  omega

#print axioms common_good_mass
#print axioms anticons_small
#print axioms screening_total
#print axioms scale_product
#print axioms likelihood_power_margin
#print axioms coarse_pair_localizes
#print axioms pair_two_queries
#print axioms bounded_sensor_shift
#print axioms bin_thinning_abstraction
#print axioms dense_grid_model_link
#print axioms likelihood_completes_square
end MeshSaturation
