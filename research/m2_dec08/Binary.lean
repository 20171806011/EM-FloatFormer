import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two prototypes 0 and a with equal prior weights. At a given
observation l is the likelihood at 0 and r is the likelihood at a.
Reflection about the observation midpoint interchanges l and r.
For normal densities their ratio gives the usual logistic mean.
All the inequalities below allow a=0. -/

namespace M2Dec08.Binary

noncomputable def posterior (a l r : ℝ) := a*r/(l+r)

theorem posterior_bounds {a l r : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hr : 0 < r) :
    0 ≤ posterior a l r ∧ posterior a l r ≤ a := by
  unfold posterior
  refine ⟨div_nonneg (mul_nonneg ha hr.le) (add_pos hl hr).le, ?_⟩
  rw [div_le_iff₀ (add_pos hl hr)]
  nlinarith [mul_nonneg ha hl.le]

theorem posterior_reflect {a l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    posterior a r l = a - posterior a l r := by
  unfold posterior
  rw [add_comm r l]
  field_simp [ne_of_gt (add_pos hl hr)]
  ring

/-- The posterior mean minimizes the sum of density-weighted losses
point by point; the remaining term is the density of harmonic overlap. -/
theorem risk_decomposition {a l r : ℝ} (hl : 0 < l) (hr : 0 < r) (g : ℝ) :
    l*g^2+r*(g-a)^2 =
      (l+r)*(g-posterior a l r)^2 + a^2*(l*r/(l+r)) := by
  unfold posterior
  field_simp [ne_of_gt (add_pos hl hr)]
  ring

/-- Fold the likelihood at the reflected observation back to the
original observation. Each of the two individual state risks has
the same symmetrized density, one half times a² times the harmonic
overlap density. No average-case to worst-case inequality is used. -/
theorem folded_losses {a l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    (l*(posterior a l r)^2 + r*(posterior a r l)^2)/2 =
      a^2*(l*r/(l+r))/2 ∧
    (r*(posterior a l r-a)^2 + l*(posterior a r l-a)^2)/2 =
      a^2*(l*r/(l+r))/2 := by
  have hw := posterior_reflect (a := a) hl hr
  have h := risk_decomposition (a := a) hl hr (posterior a l r)
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
  rw [hw]
  constructor <;> nlinarith only [h]

/-- For any nonnegative integrator I (Lebesgue integration in the
application), it suffices that it commute with the single scalar
multiple of the overlap occurring here. These are the integrals of
the explicitly folded individual state densities. -/
theorem folded_risks {I : (ℝ → ℝ) → ℝ} (a : ℝ) (l r : ℝ → ℝ)
    (hl : ∀ y, 0 < l y) (hr : ∀ y, 0 < r y)
    (scale : I (fun y => a^2*(l y*r y/(l y+r y))/2) =
      a^2 * I (fun y => l y*r y/(l y+r y))/2) :
    I (fun y => (l y*(posterior a (l y) (r y))^2 +
      r y*(posterior a (r y) (l y))^2)/2) =
        a^2*I (fun y => l y*r y/(l y+r y))/2 ∧
    I (fun y => (r y*(posterior a (l y) (r y)-a)^2 +
      l y*(posterior a (r y) (l y)-a)^2)/2) =
        a^2*I (fun y => l y*r y/(l y+r y))/2 := by
  constructor
  · refine Eq.trans (congrArg I (funext fun y => (folded_losses (a := a) (hl y) (hr y)).1)) scale
  · refine Eq.trans (congrArg I (funext fun y => (folded_losses (a := a) (hl y) (hr y)).2)) scale

theorem certified_bit_risk {a H R : ℝ} (eq : R = a^2*H/2)
    (barrier : a^2*H ≤ 971311/1000000) : R ≤ (7/10)^2 := by
  linarith

/-- Each pure-state loss X is bounded by a². -/
theorem bounded_loss {a l r : ℝ} (ha : 0 ≤ a) (hmax : a ≤ 12)
    (hl : 0 < l) (hr : 0 < r) (b : ℝ) (bit : b = 0 ∨ b = a) :
    (posterior a l r - b)^2 ≤ 144 := by
  obtain ⟨h0, h1⟩ := posterior_bounds ha hl hr
  have h2 : posterior a l r ≤ 12 := le_trans h1 hmax
  rcases bit with h | h
  · rw [h]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 12 + posterior a l r by linarith)]
  · rw [h]
    have hh : 0 ≤ a-posterior a l r := by linarith
    have hw : a-posterior a l r ≤ 12 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 12+(a-posterior a l r) by linarith)]

/-- An explicit pointwise Young inequality transports squared loss
under a likelihood ratio L, using only its centered second moment.
For a Gaussian shift h the latter moment is exp(h²)-1. -/
theorem likelihood_transport {X : ℝ} (hX : 0 ≤ X) (hmax : X ≤ 144) (L : ℝ) :
    L*X ≤ (1+144/4000)*X + 1000*(L-1)^2 := by
  nlinarith [sq_nonneg (X-2000*(L-1)), mul_nonneg hX (sub_nonneg.mpr hmax)]

theorem suffix_loss (err suffix : ℝ) :
    (err-suffix)^2 ≤ (101/100)*err^2 + 101*suffix^2 := by
  nlinarith [sq_nonneg (err + 100*suffix)]

theorem coarse_tail {g : ℝ} (hg : 5 ≤ g) :
    (2*g+14)^2 ≤ 24*g^2 := by
  have h : 0 ≤ g*(g-5) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h]

theorem perturbation_size : (12/4095 : ℝ) + 1/1000000 < 3/1000 := by norm_num

/-- Finite-error assembly. "ideal" is a single-state binary risk, chi
is E(L-1)², shifted is the perturbed-observation risk for the
same target, and full is the Cantor scalar mean squared error. -/
theorem scalar_budget {ideal chi shifted full : ℝ}
    (h₀ : ideal ≤ (7/10)^2)
    (hχ : chi ≤ 2*(3/1000)^2)
    (hs : shifted ≤ (1+144/4000)*ideal + 1000*chi)
    (hf : full ≤ (101/100)*shifted + 101*(3/1000)^2 + 24*(11/100000)) :
    full < (732/1000)^2 := by
  linarith

#print axioms posterior_bounds
#print axioms posterior_reflect
#print axioms risk_decomposition
#print axioms folded_losses
#print axioms folded_risks
#print axioms certified_bit_risk
#print axioms bounded_loss
#print axioms likelihood_transport
#print axioms suffix_loss
#print axioms coarse_tail
#print axioms perturbation_size
#print axioms scalar_budget

end M2Dec08.Binary
