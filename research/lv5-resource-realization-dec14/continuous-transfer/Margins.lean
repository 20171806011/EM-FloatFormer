import Sorted

/- Side-label ambiguity and the two threshold perturbations. -/
namespace CausalGate
set_option maxHeartbeats 3000000

theorem bounded_sign (x y h : Rat) (hl : -1 ≤ h) (hr : h ≤ 1) :
    x*h - y*h ≤ (x-y).abs := by
  rcases Rat.le_total (a:=x) (b:=y) with t|t
  · have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ 1+h by grind)
    rw [Rat.abs_of_nonpos (show x-y ≤ 0 by grind)]; grind
  · have := Rat.mul_nonneg (show 0 ≤ x-y by grind) (show 0 ≤ 1-h by grind)
    rw [Rat.abs_of_nonneg (show 0 ≤ x-y by grind)]; grind

theorem weak_forces_difference {X : Type} (xs : List X) (p q h : X → Rat)
    (d : Rat) (hd : d ≤ avg xs p h) (hd' : avg xs q h ≤ -d)
    (hh : ∀ x ∈ xs, -1 ≤ h x ∧ h x ≤ 1) :
    2*d ≤ tot xs (fun x => (p x - q x).abs) := by
  have h1 := tot_mono xs (fun x => p x*h x-q x*h x) (fun x => (p x-q x).abs)
    (fun x hx => bounded_sign _ _ _ (hh x hx).1 (hh x hx).2)
  rw [tot_sub] at h1
  unfold avg at *
  grind

theorem overlap_mass {X : Type} (xs : List X) (p q : X → Rat)
    (hp : law xs p) (hq : law xs q) :
    tot xs (fun x => min (p x) (q x)) = 1 - tot xs (fun x => (p x-q x).abs)/2 := by
  have hh := grouped_id xs p q
  rw [hp.2,hq.2] at hh
  have hv : tot xs (fun x => min (p x) (q x)) =
      2 * tot xs (fun x => best (p x) (q x)) := by
    rw [← tot_scale]
    apply tot_congr
    intro x _
    unfold best; grind
  grind

theorem pooled_charge {X : Type} (xs : List X) (p q a b : X → Rat)
    (hpa : ∀ x ∈ xs, 0 ≤ a x) (hqb : ∀ x ∈ xs, 0 ≤ b x) :
    tot xs (fun x => min (p x) (q x) * (a x + b x)) ≤ avg xs p a + avg xs q b := by
  unfold avg
  rw [← tot_add]
  apply tot_mono
  intro x hx
  have ha := hpa x hx
  have hb := hqb x hx
  rw [Rat.min_def]; split
  · have := Rat.mul_le_mul_of_nonneg_right (show p x ≤ q x by grind) hb; grind
  · have := Rat.mul_le_mul_of_nonneg_right (show q x ≤ p x by grind) ha; grind

theorem affine_overlap {X : Type} (xs : List X) (p q a b : X → Rat)
    (v : Rat) (hp : law xs p) (hq : law xs q)
    (hpa : ∀ x ∈ xs, 0 ≤ a x) (hqb : ∀ x ∈ xs, 0 ≤ b x)
    (hh : ∀ x ∈ xs, 2*v ≤ a x + b x) :
    (1 - tot xs (fun x => (p x-q x).abs)/2)*v ≤ (avg xs p a + avg xs q b)/2 := by
  have H := pooled_charge xs p q a b hpa hqb
  have I := tot_mono xs (fun x => 2*v*min (p x) (q x))
    (fun x => min (p x) (q x)*(a x+b x)) (fun x hx => by
      have hm : 0 ≤ min (p x) (q x) := by
        have := hp.1 x hx
        have := hq.1 x hx
        rw [Rat.min_def]; split <;> grind
      have := Rat.mul_le_mul_of_nonneg_left (hh x hx) hm; grind)
  rw [tot_scale,overlap_mass xs p q hp hq] at I
  grind

theorem shift_mass (x rho s t : Rat) :
    ((s-t)-(-s-t))/2 + x*rho*((s-t)^2-(-s-t)^2)/4 = s*(1-x*rho*t) := by grind

theorem shift_cap (z rho s d : Rat) (hz : 0 ≤ z) (hr : 0 ≤ rho)
    (hs : 0 ≤ s) (hd : 0 ≤ d) : s*(1-rho*z*d/2) ≤ s := by
  have := Rat.mul_nonneg hs (Rat.mul_nonneg hr (Rat.mul_nonneg hz hd))
  grind

theorem shift_linear (s rho u : Rat) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hr : 0 ≤ rho) (hr' : rho ≤ 1) (hu : 0 ≤ u) :
    3/2 ≤ 2-rho*rho*s*(1-u) := by
  have hh := Rat.mul_nonneg (sq_nn rho) hs
  have := Rat.mul_nonneg hh hu
  have := Rat.mul_nonneg hs (Rat.mul_nonneg (show 0 ≤ 1-rho by grind)
    (show 0 ≤ 1+rho by grind))
  grind

theorem shift_gain (c rho d z v : Rat) (hc : 3/2 ≤ c) (hd : 0 ≤ d)
    (hz : d ≤ z) (hr : 0 ≤ rho) (hr' : rho ≤ 1) (hv : v ≤ 1) :
    d*d/8 ≤ c*(d/2)*z/4 - rho*(d/2)*(d/2)*v/4 := by
  have := Rat.mul_nonneg (show 0 ≤ c-3/2 by grind)
    (Rat.mul_nonneg hd (show 0 ≤ z by grind))
  have := Rat.mul_nonneg hd (show 0 ≤ z-d by grind)
  have := Rat.mul_nonneg (sq_nn d)
    (show 0 ≤ 1-rho*v by have := Rat.mul_le_mul_of_nonneg_left hv hr; grind)
  grind

theorem tilt_range (mu : Rat) (h : -1 ≤ mu) (h' : mu ≤ 1) :
    0 ≤ (1-mu*mu)/2 ∧ (1-mu*mu)/2 ≤ 1-mu.abs := by
  have := Rat.mul_nonneg (show 0 ≤ 1-mu by grind) (show 0 ≤ 1+mu by grind)
  have := sq_nn (1-mu)
  have := sq_nn (1+mu)
  rcases Rat.le_total (a:=mu) (b:=0) with hh|hh
  · rw [Rat.abs_of_nonpos hh]; grind
  · rw [Rat.abs_of_nonneg hh]; grind

theorem tilt_integral (rho x mu t : Rat) (hx : x*x=1) :
    x*(1+x*rho*mu) * (t+x*rho*(-t*mu-t*t/2))/2 =
    x*t*(1-rho*rho*mu*mu)/2 - rho*t*t*(1+x*rho*mu)/4 := by grind

theorem tilt_point (rho m : Rat) (hr : 0 ≤ rho) (hr' : rho ≤ 1)
    (hm : 0 ≤ m) (hm' : m ≤ 1) :
    (1-m)*(1-m) ≤ (1-m)*(1-rho*rho*m) := by
  have := Rat.mul_nonneg (Rat.mul_nonneg hm (show 0 ≤ 1-m by grind))
    (Rat.mul_nonneg (show 0 ≤ 1-rho by grind) (show 0 ≤ 1+rho by grind))
  grind

theorem tilt_second (u w : Rat) (hu : u ≤ 1/3) (hw : u*u ≤ w) :
    4/9 ≤ 1-2*u+w := by
  have := sq_nn (u-1/3); grind

theorem tilt_gain (a b rho d z v s : Rat)
    (ha : b ≤ a) (hb : 4/9 ≤ b) (hr : 0 ≤ rho) (hr' : rho ≤ 1)
    (hd : 0 ≤ d) (hz : d ≤ z) (hv : v ≤ 1) (hs : 1/2 ≤ s) :
    d*d/24 ≤ s*(d*z*a/4 - rho*d*d*v*b/16) := by
  have hbd := Rat.mul_nonneg (show 0 ≤ b by grind) (sq_nn d)
  have h1 := Rat.mul_nonneg (show 0 ≤ a-b by grind) (Rat.mul_nonneg hd (show 0 ≤ z by grind))
  have h2 := Rat.mul_nonneg (show 0 ≤ b by grind) (Rat.mul_nonneg hd (show 0 ≤ z-d by grind))
  have h3 := Rat.mul_nonneg hbd (show 0 ≤ 1-rho*v by
    have := Rat.mul_le_mul_of_nonneg_left hv hr; grind)
  have h4 := Rat.mul_nonneg (sq_nn d) (show 0 ≤ b-4/9 by grind)
  have ht : d*d/12 ≤ d*z*a/4 - rho*d*d*v*b/16 := by grind
  have := Rat.mul_le_mul_of_nonneg_left ht (show 0 ≤ s by grind)
  have := Rat.mul_nonneg (sq_nn d) (show 0 ≤ s-1/2 by grind)
  grind

theorem positive_gap (d v w : Rat) (hd : 0 < d) (h : d*d/24 ≤ v-w) : w < v := by
  have := Rat.mul_pos hd hd; grind

end CausalGate
