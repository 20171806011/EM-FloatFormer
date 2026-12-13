import Signal

noncomputable section
namespace Marginal

def fits (p : ℕ) (r s w : ℝ) :=
  0 < s ∧ 0 < w ∧ w^p ≤ r^p*s^(p+1)

variable {p : ℕ} {r s t w u v η : ℝ}

theorem later (a : fits p r s w) (hr : 0 ≤ r) (b : s ≤ t) : fits p r t w :=
  ⟨a.1.trans_le b,a.2.1,a.2.2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.1.le b _) (by positivity))⟩

/-- A smaller inverse age yields a larger estimate, and the excess
    is at most the relative age difference times that estimate. -/
theorem age_shift (hp : 0 < p) (hs : 0 < s) (hv : 0 < v)
    (hu : 0 < u) (a : s ≤ t) (b : s*u^p=1) (c : t*v^p=1) :
    v ≤ u ∧ s*(u-v) ≤ (t-s)*u := by
  have z : v ≤ u := by
    apply le_of_pow_le_pow_left₀ hp.ne' hu.le
    apply le_of_mul_le_mul_left _ hs
    rw [b,← c]
    exact mul_le_mul_of_nonneg_right a (by positivity)
  have g : s*u ≤ t*v := by
    apply le_of_mul_le_mul_right _ (show 0 < v^(p-1) by positivity)
    calc
      _ ≤ s*u*u^(p-1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le z _) (by positivity)
      _ = t*v*v^(p-1) := by
        rw [mul_assoc s,mul_assoc t,← pow_succ',← pow_succ',show p-1+1=p by omega,b,c]
  exact ⟨z,by nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr z)]⟩

theorem interval_error (hp : 0 < p) (hr : 0 < r) (fit : fits p r s w)
    (hv : 0 < v) (hu : 0 < u) (a : s ≤ t) (b : s*u^p=1) (c : t*v^p=1)
    (d : t ≤ s+w) : v ≤ u ∧ u-v ≤ r := by
  obtain ⟨z,g⟩ := age_shift hp fit.1 hv hu a b c
  have q : w*u ≤ r*s := by
    apply le_of_pow_le_pow_left₀ hp.ne' (mul_nonneg hr.le fit.1.le)
    rw [mul_pow,mul_pow]
    calc
      _ ≤ (r^p*s^(p+1))*u^p := mul_le_mul_of_nonneg_right fit.2.2 (by positivity)
      _ = _ := by rw [pow_succ]; linear_combination r^p*s^p*b
  exact ⟨z,le_of_mul_le_mul_left (by nlinarith) fit.1⟩

theorem discard_error (hp : 0 < p) (hr : 0 < r) (_he : 0 ≤ η)
    (hs : 0 < s) (hv : 0 < v) (hu : 0 < u) (a : s ≤ t) (b : s*u^p=1) (c : t*v^p=1)
    (d : t-s ≤ η*s) (frozen : η^p ≤ r^p*s) :
    v ≤ u ∧ u-v ≤ r := by
  obtain ⟨z,g⟩ := age_shift hp hs hv hu a b c
  have q : η*u ≤ r := by
    apply le_of_pow_le_pow_left₀ hp.ne' hr.le
    rw [mul_pow]
    calc
      _ ≤ (r^p*s)*u^p := mul_le_mul_of_nonneg_right frozen (by positivity)
      _ = _ := by rw [mul_assoc,b,mul_one]
  have y : s*(u-v) ≤ s*r := by
    nlinarith [mul_le_mul_of_nonneg_left q hs.le,mul_le_mul_of_nonneg_right d hu.le]
  exact ⟨z,le_of_mul_le_mul_left y hs⟩

theorem overflow (hp : 0 < p) (hr : 0 < r) (hs : 0 < s)
    (b : s*u^p=1) (big : 1 ≤ r^p*s) : u ≤ r := by
  apply le_of_pow_le_pow_left₀ hp.ne' hr.le
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem not_too_old (fit : fits p r s w) (hp : 0 < p)
    (small : r^p*s ≤ 1) (y : 1 ≤ s+w) : w ≤ s ∧ 1/2 ≤ s := by
  have cap : w^p ≤ s^p := by
    have z := fit.2.2
    rw [pow_succ] at z
    have ps := pow_nonneg fit.1.le p
    nlinarith [mul_le_mul_of_nonneg_left small ps]
  have a := le_of_pow_le_pow_left₀ hp.ne' fit.1.le cap
  exact ⟨a,by linarith⟩

/-- The only alternatives to a width cap are a wide cell and a
    failed double-width parent. This controls the per-band count. -/
theorem parent_width (hp : 0 < p) (hr : 0 < r) (fit : fits p r s w)
    (small : r^p*s ≤ 1) (near : s-w ≤ t) (parent : ¬fits p r t (2*w)) :
    r^p*s^(p+1) ≤ (8*w)^p := by
  obtain ⟨a,b,_⟩ := fit
  by_cases q : s ≤ 2*w
  · calc
      _ ≤ s^p := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left small (pow_nonneg a.le p)]
      _ ≤ _ := pow_le_pow_left₀ a.le (by linarith) _
  have c : 0 < t := by linarith
  have d : r^p*t^(p+1) ≤ (2*w)^p := by
    by_contra! z
    exact parent ⟨c,by positivity,z.le⟩
  have z : (2:ℝ)^(p+1) ≤ 4^p := by
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ r^p*(2*t)^(p+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a.le (by linarith) _) (by positivity)
    _ = 2^(p+1)*(r^p*t^(p+1)) := by rw [mul_pow]; ring
    _ ≤ 4^p*(2*w)^p := mul_le_mul z d (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; ring_nf

theorem budget_sum {a b c d δ : ℝ} (hd : 0 < δ)
    (h₁ : a ≤ 2*δ/3) (h₂ : b ≤ δ/8) (h₃ : c ≤ δ/8)
    (z : d ≤ a+b+c) : d ≤ δ := by linarith

end Marginal
#print axioms Marginal.later
#print axioms Marginal.age_shift
#print axioms Marginal.interval_error
#print axioms Marginal.discard_error
#print axioms Marginal.overflow
#print axioms Marginal.not_too_old
#print axioms Marginal.parent_width
#print axioms Marginal.budget_sum
