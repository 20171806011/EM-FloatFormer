import Transfer
/- An exact support-price certificate; rational instances of the general cubic. -/
namespace Calibration
set_option maxHeartbeats 3000000

def F (r s : Rat) := 1+s-s*s+r*s*s*s/3

def dF (r s : Rat) := 1-2*s+r*s*s

theorem cubic_tangent (r s t : Rat) :
    F r s + dF r s*(t-s) - F r t =
      (t-s)*(t-s)*(1-r*(2*s+t)/3) := by
  unfold F dF; grind

theorem square_nn (x : Rat) : 0 ≤ x*x := by
  rcases Rat.le_total (a:=x) (b:=0) with h|h
  · have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind
  · exact Rat.mul_nonneg h h

theorem price_gap (r q p s t : Rat) (hq : 0 ≤ q)
    (hcurv : 0 ≤ 1-r*(2*s+t)/3) (hp : 0 ≤ (p-q*dF r s)*(t-s)) :
    q*F r t ≤ q*F r s + p*(t-s) := by
  have hm := Rat.mul_nonneg (square_nn (t-s)) hcurv
  rw [← cubic_tangent] at hm
  have hh := Rat.mul_nonneg hq hm
  grind

theorem price_gap_strict (r q p s t : Rat) (hq : 0 < q)
    (hcurv : 0 < 1-r*(2*s+t)/3) (hp : 0 ≤ (p-q*dF r s)*(t-s))
    (hd : t ≠ s) : q*F r t < q*F r s + p*(t-s) := by
  have hm : 0 < (t-s)*(t-s) := by
    have hn := square_nn (t-s)
    have hh : t-s ≠ 0 := by grind
    rcases Rat.le_total (a:=t-s) (b:=0) with z|z
    · have := Rat.mul_pos (show 0 < -(t-s) by grind) (show 0 < -(t-s) by grind)
      grind
    · exact Rat.mul_pos (show 0 < t-s by grind) (show 0 < t-s by grind)
  have hh := Rat.mul_pos hm hcurv
  rw [← cubic_tangent] at hh
  have hk := Rat.mul_pos hq hh
  grind

theorem interior_price (w c r p s t : Rat) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hcurv : 0 ≤ 1-r*(2*s+t)/3) (hp : c*dF r s = p) :
    w*c*F r t ≤ w*c*F r s + p*(w*t-w*s) := by
  have h := price_gap r c p s t hc hcurv (by rw [hp]; grind)
  have hm := Rat.mul_le_mul_of_nonneg_left h hw
  grind

theorem zero_price (w c r p t : Rat) (hw : 0 ≤ w) (hc : 0 ≤ c)
    (hcurv : 0 ≤ 1-r*t/3) (hp : c ≤ p) (ht : 0 ≤ t) :
    w*c*F r t ≤ w*c*F r 0 + p*(w*t-w*0) := by
  have hc' : 0 ≤ 1-r*(2*0+t)/3 := by grind
  have ht' : 0 ≤ (p-c*dF r 0)*(t-0) := by
    unfold dF
    have := Rat.mul_nonneg (show 0 ≤ p-c by grind) ht
    grind
  have hh := price_gap r c p 0 t hc hc' ht'
  have hm := Rat.mul_le_mul_of_nonneg_left hh hw
  grind

theorem global_price {T : Type} (xs : List T) (w c s t : T → Rat) (p r : Rat)
    (hp : 0 ≤ p)
    (hx : ∀ x ∈ xs, w x*c x*F r (t x) ≤
      w x*c x*F r (s x)+p*(w x*t x-w x*s x))
    (budget : total (fun x => w x*t x) xs ≤ total (fun x => w x*s x) xs) :
    total (fun x => w x*c x*F r (t x)) xs ≤
      total (fun x => w x*c x*F r (s x)) xs := by
  have h := total_mono _ _ _ hx
  rw [total_add, total_scale, total_sub] at h
  have hb := Rat.mul_le_mul_of_nonneg_left budget hp
  grind

theorem expected_cap (a b c x y px py : Rat) (z : a*x+b*y+c*0=px) (hh : px≤py) :
    a*x+b*y ≤ py := by grind

theorem posterior_weighted_value (p1 p2 w1 w2 value : Rat)
    (h : value*(p1+p2)=p1*w1+p2*w2) :
    (p1+p2)*value = p1*w1+p2*w2 := by grind

/-- Distributive calibration/deployment alias polynomial in three phase scores. -/
theorem ternary_alias (k x y z : Rat) (hz : x+y+z=0) (hh : x*x+y*y+z*z=3/2) :
    ((1+k*x)^2*x + (1+k*y)^2*y + (1+k*z)^2*z -
      2*((1+k*x)*(1+k*y)*z+(1+k*y)*(1+k*z)*x+(1+k*z)*(1+k*x)*y))/9 =
    2*k/3 - k*k*x*y*z/3 := by
  have hs : x*x*x+y*y*y+z*z*z = 3*x*y*z := by grind
  grind

theorem alias_gap (q : Rat) (h : 0 < q) :
    2*q/3 - q*q/12 < 2*q/3 := by
  have := Rat.mul_pos h h
  grind

theorem rotated_coeff_zero (a b c s : Rat)
    (ha : a = c*a-s*b) (hb : b = s*a+c*b)
    (h : 0 < (1-c)*(1-c)+s*s) : a = 0 ∧ b=0 := by
  have haa : a*((1-c)*(1-c)+s*s)=0 := by grind
  have hbb : b*((1-c)*(1-c)+s*s)=0 := by grind
  have hdet : (1-c)*(1-c)+s*s ≠ 0 := by grind
  exact ⟨(Rat.mul_eq_zero.mp haa).resolve_right hdet,
    (Rat.mul_eq_zero.mp hbb).resolve_right hdet⟩

end Calibration
