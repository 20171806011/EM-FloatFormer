import Controller
noncomputable section
namespace Marginal
variable {p : ℕ} {τ : ℝ}

/-- Q is the upward table rounding to the stationary spatial grid. -/
structure Rounding (p : ℕ) (τ : ℝ) where
  Q : ℝ → ℝ
  above : ∀ z, 0 ≤ z → z ≤ 1 → z ≤ Q z
  cap : ∀ z, 0 ≤ z → z ≤ 1 → Q z ≤ 1
  near : ∀ z, 0 ≤ z → z ≤ 1 → Q z ≤ τ ∨
    Q z ≤ z + τ*z^p/(2*p)

theorem neutral_loss {u g a : ℝ} (hu : 0 ≤ u) (uu : u ≤ 1)
    (hg : 0 ≤ g) (gg : g ≤ 1) (ha : 1 ≤ a)
    (h : g^p*(1+a*u^p)=1) : u^p ≤ 2*p*(1-g) := by
  have w := power_error hg gg p
  simp only [one_pow,one_mul,mul_one] at w
  have v : u^p ≤ 1 := by simpa using pow_le_pow_left₀ hu uu p
  have j : 0 ≤ a*u^p-u^p := by nlinarith [show 0 ≤ u^p by positivity]
  have d : 1-g^p = a*u^p*g^p := by linarith
  have r : 0 ≤ g^p := by positivity
  have t : g^p ≤ 1 := by simpa using pow_le_pow_left₀ hg gg p
  nlinarith [mul_nonneg j r,mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr t)]

theorem invariant {v z : ℝ} (Q : Rounding p τ) (l : 0 ≤ v)
    (a : v ≤ z) (b : z ≤ 1) (c : z-v + τ*z^p/(2*p) ≤ τ) :
    v ≤ Q.Q z ∧ Q.Q z ≤ 1 ∧ Q.Q z - v ≤ τ := by
  have d := l.trans a
  have low := a.trans (Q.above z d b)
  refine ⟨low,Q.cap z d b,?_⟩
  rcases Q.near z d b with w|w <;> linarith

theorem neutral_step {u g h x a : ℝ} (Q : Rounding p τ) (hp : 0 < p) (ht : 0 ≤ τ)
    (ux : x ≤ u) (hx : 0 ≤ x) (hu : u ≤ 1) (err : u-x ≤ τ)
    (hg : 0 ≤ g) (gg : g ≤ 1) (ha : 1 ≤ a)
    (law : g^p*(1+a*u^p)=1) (hh : g ≤ h) (mono : x*h ≤ u*g) :
    x*h ≤ Q.Q (u*g) ∧ Q.Q (u*g) ≤ 1 ∧ Q.Q (u*g)-x*h ≤ τ := by
  have u0 := hx.trans ux
  have z : u*g ≤ u := mul_le_of_le_one_right u0 gg
  have zz : u*g-x*h ≤ τ*g := by
    nlinarith [mul_le_mul_of_nonneg_left hh hx,mul_le_mul_of_nonneg_right err hg]
  apply invariant Q (mul_nonneg hx (hg.trans hh)) mono (z.trans hu)
  have hd := (pow_le_pow_left₀ (mul_nonneg u0 hg) z p).trans (neutral_loss u0 hu hg gg ha law)
  have b : τ*(u*g)^p/(2*p) ≤ τ*(1-g) := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hd ht]
  linarith

theorem reload_step {v z : ℝ} (Q : Rounding p τ) (hp : 2 ≤ p) (ht : 0 ≤ τ)
    (l : 0 ≤ v) (a : v ≤ z) (b : z ≤ 1) (h : z-v ≤ 2*τ/3) :
    v ≤ Q.Q z ∧ Q.Q z ≤ 1 ∧ Q.Q z-v ≤ τ := by
  apply invariant Q l a b
  have c : (2:ℝ) ≤ p := by exact_mod_cast hp
  have t : z^p ≤ 1 := by simpa using pow_le_pow_left₀ (l.trans a) b p
  have g : τ*z^p/(2*p) ≤ τ/3 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 2*p)]
    nlinarith
  linarith

end Marginal
#print axioms Marginal.neutral_loss
#print axioms Marginal.invariant
#print axioms Marginal.neutral_step
#print axioms Marginal.reload_step
