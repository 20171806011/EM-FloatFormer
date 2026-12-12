import Stationary
import Public

noncomputable section
namespace Marginal
variable {M : Type} [Fintype M] {p : ℕ} {η δ : ℝ}

def surcharge (p : ℕ) (η δ : ℝ) := η^(p-1)/δ^p
def factor (p : ℕ) : ℝ := 64*p + (48*p)^p * (128*p+32/3)

theorem scale_identity (hp : 0 < p) (hd : 0 < δ) :
    η*surcharge p η δ = (48*(p:ℝ))^p*(scale p η δ)^p := by
  unfold surcharge scale
  rw [← mul_div_assoc,← pow_succ',show p-1+1=p by omega,div_pow,mul_pow]
  field_simp
  simp only [mul_pow]
  ring

theorem tiny (hp : 0 < p) (hd : 0 < δ) (he : 0 ≤ η) (e : η ≤ δ) :
    surcharge p η δ ≤ 1/δ := by
  unfold surcharge
  rw [div_le_div_iff₀ (by positivity) hd,one_mul]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he e (p-1)) hd.le
  rw [← pow_succ,show p-1+1=p by omega] at h
  exact h

variable (C : Certified M p η δ)
include C

theorem clock_lower (hp : 0 < p) (hd : 0 < δ) (he : 0 ≤ η) (ee : η ≤ 1) :
    1/δ + surcharge p η δ ≤ factor p * Fintype.card M := by
  let m : ℝ := Fintype.card M
  have pos : 0 ≤ m := by unfold m; positivity
  have low : 1/δ < 32*p*m := by
    rw [div_lt_iff₀ hd]
    unfold m
    linarith [base_grid C hp hd he]
  change _ ≤ factor p * m
  unfold factor
  have c : 0 ≤ (48*(p:ℝ))^p := by positivity
  rcases le_or_gt η δ with a|a
  · have y : 0 ≤ (48*(p:ℝ))^p * (128*p+32/3)*m := by positivity
    linarith [tiny hp hd he a]
  have ep := hd.trans a
  have w := public_scale C hp hd ep ee
  have term : surcharge p η δ ≤ (48*(p:ℝ))^p * (128*p+32/3)*m := by
    apply le_of_mul_le_mul_left _ ep
    rw [scale_identity hp hd]
    have u : 1 < η*(32*p*m) := by
      rw [div_lt_iff₀ hd] at low
      have g : 0 ≤ 32*(p:ℝ)*m := by positivity
      linarith [mul_le_mul_of_nonneg_right a.le g]
    calc
      _ ≤ (48*(p:ℝ))^p * (4+32/3*η*m) := mul_le_mul_of_nonneg_left w.le c
      _ ≤ (48*(p:ℝ))^p * (η*(128*p+32/3)*m) :=
        mul_le_mul_of_nonneg_left (by linarith) c
      _ = _ := by ring
  have pm : 0 ≤ (p:ℝ)*m := by positivity
  linarith

theorem no_clock_lower (a : privateClock C.toMachine) (hd : 0 < δ) :
    1/δ^p ≤ 4^p * (Fintype.card M:ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have t := stationary_lower C a hd
  rw [mul_pow] at t
  linarith

end Marginal
#print axioms Marginal.scale_identity
#print axioms Marginal.tiny
#print axioms Marginal.clock_lower
#print axioms Marginal.no_clock_lower
