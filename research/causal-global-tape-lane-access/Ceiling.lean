import Count
set_option maxRecDepth 4096
namespace Probe
open TapeGap Dimension Weave
noncomputable section
variable {R : Type} [Fintype R] {d a b : ℕ} {q x : ℝ}

def bar (q : ℝ) (a : ℕ) := q^a * (1+(a:ℝ)*(1-q))

theorem few_lower (μ : Law R) (f : R → Mask d) (n : ℕ) :
    bar (skip μ f) n≤fewMass μ f n := by
  obtain ⟨lo,hi⟩ := skip_bounds μ f
  have h := pow_le_pow_of_le_one lo hi (Nat.sub_le n 1)
  have e := mul_le_mul_of_nonneg_left h (show 0≤(n:ℝ)*(1-skip μ f) by
    exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hi))
  rw [bar,few_eq]
  linarith only [e]

theorem decreasing (lo : 0≤q) (_hi : q≤1) (len : a≤b) : bar q b ≤ bar q a := by
  induction b, len using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    apply le_trans _ ih
    rw [bar,bar,pow_succ,Nat.cast_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg lo _)
    linarith [mul_nonneg (by positivity : (0:ℝ)≤(n:ℝ)+1) (sq_nonneg (1-q))]

theorem long_enough (lo : 0≤q) (hi : q≤1) (len : a≤b*831) :
    bar (q^b) 831 ≤ bar q a := by
  apply le_trans _ (decreasing lo hi len)
  have h := miss_power (sub_nonneg.mpr hi) (show 1-q≤1 by linarith) b
  rw [sub_sub_cancel] at h
  rw [bar,bar,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (pow_nonneg lo _) _)
  push_cast
  linarith

def big (x : ℝ) := x^832
def envelope (x : ℝ) := x-(1+831*(1-x))*big x

theorem risk_bound (μ : Law R) (f : R → Mask d) (len : a≤b*831) :
    (1-fewMass μ f a)*skip μ f^b≤envelope (skip μ f^b) := by
  obtain ⟨lo,hi⟩ := skip_bounds μ f
  have h := (long_enough lo hi len).trans (few_lower μ f _)
  calc
    _ ≤ (1-bar (skip μ f^b) 831)*skip μ f^b :=
      mul_le_mul_of_nonneg_right (by linarith only [h]) (pow_nonneg lo b)
    _ = _ := by
      generalize skip μ f^b = z
      rw [envelope,big,bar,show 832=831+1 by decide,pow_succ]
      norm_num
      ring

theorem big_zero {x : ℝ} (p : 0≤x) : 0≤big x := pow_nonneg p 832
attribute [local irreducible] envelope big
theorem piece {l h c : ℝ} (p : 0≤l) (endpt : h≤1) (left : l≤x) (right : x≤h)
    (nn : 0≤c) (lp : c≤l^64) (bound : h-(1+831*(1-h))*c^13<1979/2000) :
    envelope x<1979/2000 := by
  have q := lp.trans (pow_le_pow_left₀ p left 64)
  have u := pow_le_pow_left₀ nn q 13
  rw [←pow_mul,show 64*13=832 by decide,←big] at u
  have y := mul_le_mul (show 1+831*(1-h)≤1+831*(1-x) by linarith)
    u (pow_nonneg nn 13) (by linarith)
  unfold envelope
  exact lt_of_le_of_lt (sub_le_sub right y) bound

theorem ceiling (lo : 0≤x) (hi : x≤1) : envelope x<1979/2000 := by
  by_cases h : x<1979/2000
  · unfold envelope
    exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (by linarith) (big_zero lo))) h
  have u := not_lt.mp h
  by_cases a : x≤1981/2000
  · exact piece (c:=1/2) (by norm_num) (by norm_num) u a (by norm_num) (by norm_num) (by norm_num)
  by_cases b : x≤124/125
  · exact piece (c:=27/50) (by norm_num) (by norm_num) (not_le.mp a).le b
      (by norm_num) (by norm_num) (by norm_num)
  by_cases g : x≤199/200
  · exact piece (c:=299/500) (by norm_num) (by norm_num) (not_le.mp b).le g
      (by norm_num) (by norm_num) (by norm_num)
  · exact piece (c:=18/25) (by norm_num) (by norm_num) (not_le.mp g).le hi
      (by norm_num) (by norm_num) (by norm_num)

theorem uniform_bound (μ : Law R) (f : R → Mask d) (len : a≤b*831) :
    (1-fewMass μ f a)*skip μ f^b<1979/2000 := by
  obtain ⟨lo,hi⟩ := skip_bounds μ f
  exact lt_of_le_of_lt (risk_bound μ f len) (ceiling (pow_nonneg lo b) (pow_le_one₀ lo hi))

#print axioms few_lower
#print axioms decreasing
#print axioms long_enough
#print axioms risk_bound
#print axioms big_zero
#print axioms piece
#print axioms ceiling
#print axioms uniform_bound
end
end Probe
