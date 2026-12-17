import Std
namespace M3Window

def target (z t u : Int) : Int := z-t*u
def transport (y t c a : Int) : Int := y-(t-c)*a
def clamp (lo hi y : Int) : Int := max lo (min hi y)

theorem transport_error (z t c u a y : Int) :
    transport y t c a - target z t u =
      (y-target z c u)+(t-c)*(u-a) := by
  unfold transport target
  rw [Int.sub_mul,Int.mul_sub,Int.sub_mul,Int.sub_mul]
  omega

theorem signed_product (x y h w : Int) (hxL : -w≤x) (hxR : x≤w)
    (hyL : 0≤y) (hyR : y≤h) :
    -(w*h)≤x*y ∧ x*y≤w*h := by
  have hw : 0≤w := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right hxL hyL
  have h2 := Int.mul_le_mul_of_nonneg_right hxR hyL
  have h3 := Int.mul_le_mul_of_nonneg_left hyR hw
  rw [Int.neg_mul] at h1
  omega

theorem clip_envelope {lo hi y v e : Int} (hv1 : lo≤v) (hv2 : v≤hi)
    (he1 : -e≤y-v) (he2 : y-v≤e) :
    -e≤clamp lo hi y-v ∧ clamp lo hi y-v≤e := by
  unfold clamp
  by_cases hy : y≤hi
  · rw [Int.min_eq_right hy]
    by_cases h : lo≤y
    · rw [Int.max_eq_right h]; exact ⟨he1,he2⟩
    · rw [Int.max_eq_left (by omega)]; omega
  · rw [Int.min_eq_left (by omega), Int.max_eq_right (by omega)]
    omega

theorem clip_range_error {lo hi y v : Int} (hv1 : lo≤v) (hv2 : v≤hi) :
    -(hi-lo)≤clamp lo hi y-v ∧ clamp lo hi y-v≤hi-lo := by
  have hl : lo≤clamp lo hi y := Int.le_max_left _ _
  have hh : clamp lo hi y≤hi := Int.max_le.mpr ⟨by omega,Int.min_le_left _ _⟩
  omega

theorem guarded_window {z t c u a y f w h lo hi : Int}
    (dxL : -w≤t-c) (dxR : t-c≤w) (duL : 0≤u-a) (duR : u-a≤h)
    (heL : -f≤y-target z c u) (heR : y-target z c u≤f)
    (hlo : lo≤target z t u) (hhi : target z t u≤hi) :
    -(f+w*h)≤clamp lo hi (transport y t c a)-target z t u ∧
      clamp lo hi (transport y t c a)-target z t u≤f+w*h := by
  have hh := signed_product _ _ _ _ dxL dxR duL duR
  apply clip_envelope hlo hhi <;> rw [transport_error] <;> omega

theorem radius_slack {r f e : Nat} (hf : 64*f≤r) (he : 4*e≤r) :
    64*(f+e)≤17*r := by omega

#print axioms transport_error
#print axioms signed_product
#print axioms clip_envelope
#print axioms clip_range_error
#print axioms guarded_window
#print axioms radius_slack
end M3Window
