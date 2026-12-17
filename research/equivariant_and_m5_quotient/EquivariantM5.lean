import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Gauge, clock and statistical decision theory

The probability calculations below use normalized finite posterior weights or a linear
expectation functional on its integrable span. The latter is represented on the
three-dimensional space of affine functions of two residuals, so it does not require an expectation
defined on arbitrary, potentially nonintegrable functions. Integral and Gaussian
density arguments for the continuous experiment are in the accompanying theory.
-/

namespace EquivariantM5

open scoped BigOperators ComplexConjugate

noncomputable section

/-- A common complex multiplier represents gain times global phase. Window multipliers
represent the local phases. The composition law also tracks the independent clock. -/
theorem action_composition {ι : Type*} (z u v : ι → ℂ) (a b : ℂ) (l k t : ℝ) :
    ((fun j => b * v j * (a * u j * z j)), k * (l * t)) =
      ((fun j => (b * a) * (v j * u j) * z j), (k * l) * t) := by
  congr 1
  · funext j
    ring
  · ring

/-- The normalized Hermitian anchor is a single-valued complex ratio. -/
theorem hermitian_anchor (z w : ℂ) (hw : w ≠ 0) :
    z * conj w / (Complex.normSq w : ℂ) = z / w := by
  rw [← Complex.mul_conj]
  have hconj : conj w ≠ 0 := by simpa using hw
  field_simp

/-- Ratios are a maximal invariant. The backward direction reconstructs the common
multiplier from the two reference windows. -/
theorem anchor_classifies_orbits {ι : Type*} (j : ι) (z w : ι → ℂ)
    (hz : z j ≠ 0) (hw : w j ≠ 0) :
    (∀ i, w i / w j = z i / z j) ↔ ∃ c : ℂ, c ≠ 0 ∧ ∀ i, w i = c * z i := by
  constructor
  · intro h
    refine ⟨w j / z j, div_ne_zero hw hz, fun i => ?_⟩
    have hi := (div_eq_div_iff hw hz).mp (h i)
    field_simp
    linear_combination hi
  · rintro ⟨c, hc, h⟩ i
    rw [h i, h j]
    field_simp

/-- A local phase change acts on the two endpoints of a lag with opposite signs;
the common gain and global phase cancel. -/
theorem local_ratio_covariance (c v u z w : ℂ) (hc : c ≠ 0) (hu : u ≠ 0)
    (hw : w ≠ 0) :
    (c * v * z) / (c * u * w) = (v / u) * (z / w) := by
  field_simp

/-- IVT gives an antipodal collision of a scalar representation of a circle with
period `2*t`. Only endpoint closure and continuity on the real line are needed. -/
theorem continuous_antipodal_collision (f : ℝ → ℝ) (hf : Continuous f)
    (t : ℝ) (ht : 0 < t) (hclose : f (t + t) = f 0) :
    ∃ x ∈ Set.Icc 0 t, f x = f (x + t) := by
  let d : ℝ → ℝ := fun x => f x - f (x + t)
  have hd : Continuous d := hf.sub (hf.comp (continuous_id.add continuous_const))
  have hflip : d t = -d 0 := by simp [d, hclose]
  have hzero : (0 : ℝ) ∈ d '' Set.Icc 0 t := by
    rcases le_total (d 0) 0 with h | h
    · exact intermediate_value_Icc ht.le hd.continuousOn ⟨h, by linarith⟩
    · exact intermediate_value_Icc' ht.le hd.continuousOn ⟨by linarith, h⟩
  obtain ⟨x, hx, he⟩ := hzero
  exact ⟨x, hx, sub_eq_zero.mp he⟩

/-- Decoding a principal angle reconstructs the unit phasor exactly. Under additive
angle noise, its chord error is independent of the chosen angle representative. -/
theorem decoded_chart_noise_modulus (z : ℂ) (hz : ‖z‖ = 1) (ε : ℝ) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z ∧
      ‖z * Complex.exp (Complex.I * (ε : ℂ)) - z‖ = ‖2 * Real.sin (ε/2)‖ := by
  constructor
  · simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  · calc
      _ = ‖z * (Complex.exp (Complex.I * (ε : ℂ)) - 1)‖ := by rw [mul_sub, mul_one]
      _ = _ := by rw [norm_mul, hz, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one]

/-- If two nearby physical inputs have far apart scalar targets, every Lipschitz
scalar predictor pays the following sum of endpoint errors. -/
theorem scalar_jump_modulus {X : Type*} [PseudoMetricSpace X]
    {L : NNReal} (f : X → ℝ) (hf : LipschitzWith L f) (x y : X) (a b : ℝ) :
    dist a b - (L : ℝ) * dist x y ≤ dist a (f x) + dist (f y) b := by
  have h₁ := dist_triangle a (f x) b
  have h₂ := dist_triangle (f x) (f y) b
  have h₃ := hf.dist_le_mul x y
  linarith

/-- A clock action of arbitrary real weight is completely determined by the
value on the unit-clock slice. -/
theorem clock_homogeneity_iff {X : Type*} (F : X → ℝ → ℝ) (w : ℝ) :
    (∀ x l t, 0 < l → 0 < t → F x (l * t) = l ^ w * F x t) ↔
      ∀ x t, 0 < t → F x t = t ^ w * F x 1 := by
  constructor
  · intro h x t ht
    simpa using h x t 1 ht zero_lt_one
  · intro h x l t hl ht
    rw [h x (l * t) (mul_pos hl ht), h x t ht, Real.mul_rpow hl.le ht.le, mul_assoc]

/-- On the affine residual space, take the expectation of the two Gaussian
quadratic log-likelihood ratios. Their centered-noise coefficients drop out.
`E` is the expectation of a triple (constant, first residual, second residual).
The companion paper identifies these quadratics with the fixed-action log densities. -/
theorem gaussian_expected_log_ratio (p q r s τ σ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ)
    (E : ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (h₁ : E (1, 0, 0) = 1) (h₀ : E (0, 1, 0) = 0) (h₀' : E (0, 0, 1) = 0) :
    (∀ u v : ℝ, ((p + u - q)^2 - u^2) / (2*τ^2) +
      ((r + v - s)^2 - v^2) / (2*σ^2) =
        (p-q)^2 / (2*τ^2) + (r-s)^2 / (2*σ^2) +
          (p-q) / τ^2 * u + (r-s) / σ^2 * v) ∧
    E ((p-q)^2 / (2*τ^2) + (r-s)^2 / (2*σ^2), (p-q) / τ^2, (r-s) / σ^2) =
      ((p-q)^2 / τ^2 + (r-s)^2 / σ^2) / 2 := by
  constructor
  · intro u v
    field_simp
    ring
  · have h (a b c : ℝ) : E (a, b, c) = a := by
      have he : (a, b, c) = a • (1, 0, 0) + b • (0, 1, 0) + c • (0, 0, 1) := by
        simp
      rw [he, map_add, map_add, map_smul, map_smul, map_smul, h₁, h₀, h₀']
      simp
    rw [h]
    ring

/-- A randomized binary decision based on any message has the same probability at
two states in a fiber. The larger of its two misclassification probabilities is
at least one half, regardless of message cardinality. -/
theorem same_fiber_message {X S M : Type*} (ψ : X → S) (K : S → M → ℝ)
    [Fintype M] (x y : X) (hxy : ψ x = ψ y) (dec : M → ℝ) :
    (∀ m, K (ψ x) m = K (ψ y) m) ∧ 1/2 ≤
      max (∑ m, K (ψ x) m * dec m) (1 - ∑ m, K (ψ y) m * dec m) := by
  constructor
  · intro m
    rw [hxy]
  · rw [hxy]
    let p := ∑ m, K (ψ y) m * dec m
    change 1/2 ≤ max p (1-p)
    linarith [le_max_left p (1-p), le_max_right p (1-p)]

/-- The joint affinity is an overlap-weighted sum of the affinities of the
message-dependent follow-ups. This identity allows different actions on different
messages. The finite output sum is the discrete analogue of the Gaussian integral. -/
theorem adaptive_affinity {M Y : Type*} [Fintype M] [Fintype Y]
    (u v : M → ℝ) (K H : M → Y → ℝ) (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) :
    (∑ m, ∑ y, Real.sqrt ((u m * K m y) * (v m * H m y))) =
      ∑ m, Real.sqrt (u m * v m) * ∑ y, Real.sqrt (K m y * H m y) := by
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show (u m * K m y) * (v m * H m y) = (u m * v m) * (K m y * H m y) by ring,
    Real.sqrt_mul (mul_nonneg (hu m) (hv m))]

/-- Pointwise two-point overlap lower bound. Integrate with respect to a common
dominating measure to get a bound for the average of the two risks. -/
theorem two_point_overlap (p q a b u : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    min p q * (a-b)^2 / 4 ≤ (p * (u-a)^2 + q * (u-b)^2) / 2 := by
  have hp' := mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg (u-a))
  have hq' := mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg (u-b))
  have hres := mul_nonneg (le_min hp hq) (sq_nonneg (2*u-a-b))
  nlinarith only [hp', hq', hres]

/-- Exact minimax risk for two targets under identical finite transcript laws,
including the attaining midpoint rule. -/
theorem indistinguishable_minimax {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (a b : ℝ) :
    (∀ d : ι → ℝ, (a-b)^2/4 ≤
        max (∑ i, w i * (d i-a)^2) (∑ i, w i * (d i-b)^2)) ∧
      max (∑ i, w i * ((a+b)/2-a)^2) (∑ i, w i * ((a+b)/2-b)^2) = (a-b)^2/4 := by
  constructor
  · intro d
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      two_point_overlap (w i) (w i) a b (d i) (hw i) (hw i))
    simp only [min_self, ← Finset.sum_div, ← Finset.sum_mul, hw₁, one_mul,
      Finset.sum_add_distrib] at h
    have ha := le_max_left (∑ i, w i * (d i-a)^2) (∑ i, w i * (d i-b)^2)
    have hb := le_max_right (∑ i, w i * (d i-a)^2) (∑ i, w i * (d i-b)^2)
    linarith
  · rw [← Finset.sum_mul, ← Finset.sum_mul, hw₁, one_mul, one_mul]
    have ha : ((a+b)/2-a)^2 = (a-b)^2/4 := by ring
    have hb : ((a+b)/2-b)^2 = (a-b)^2/4 := by ring
    rw [ha, hb, max_self]

/-- Normalized posterior weights give an exact decomposition into Bayes risk
and the squared distance to the posterior mean. -/
theorem posterior_excess {ι : Type*} [Fintype ι] (w t : ι → ℝ)
    (hw : ∑ i, w i = 1) (u : ℝ) :
    ∑ i, w i * (t i-u)^2 =
      (∑ i, w i * (t i)^2) - (∑ i, w i * t i)^2 + (u - ∑ i, w i * t i)^2 := by
  calc
    _ = ∑ i, (w i * (t i)^2 - (w i * t i) * (2*u) + w i * u^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                      ← Finset.sum_mul, hw]; ring

/-- The ambiguity of a posterior is half its squared pairwise separation. -/
theorem pairwise_posterior_variance {ι : Type*} [Fintype ι] (w t : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    (∑ i, ∑ j, w i * w j * (t j - t i)^2) / 2 =
      (∑ i, w i * (t i)^2) - (∑ i, w i * t i)^2 := by
  let m := ∑ i, w i * t i
  let v := (∑ i, w i * (t i)^2) - m^2
  have hi (i : ι) : (∑ j, w i * w j * (t j - t i)^2) =
      w i * v + w i * (t i - m)^2 := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, posterior_excess w t hw (t i)]
    change w i * (v + (t i - m)^2) = _
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul, posterior_excess w t hw m]
  change (v + (v + (m-m)^2))/2 = v
  ring

/-- If the decoder can predict the branch with an explicit error probability,
then the good-branch approximation and the bad-branch loss give a constructive
finite-transcript risk certificate. This assumes a decoder event, not an encoder
with privileged access to the true branch. -/
theorem branch_decoder_bound {ι : Type*} [Fintype ι] (w loss : ι → ℝ)
    (good : ι → Prop) [DecidablePred good] (hw : ∀ i, 0 ≤ w i) (e D : ℝ)
    (hgood : ∀ i, good i → loss i ≤ e) (hbad : ∀ i, ¬good i → loss i ≤ D) :
    ∑ i, w i * loss i ≤
      (∑ i, if good i then w i else 0) * e + (∑ i, if good i then 0 else w i) * D := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : good i
  · simpa [h] using mul_le_mul_of_nonneg_left (hgood i h) (hw i)
  · simpa [h] using mul_le_mul_of_nonneg_left (hbad i h) (hw i)

end

end EquivariantM5

#print axioms EquivariantM5.action_composition
#print axioms EquivariantM5.hermitian_anchor
#print axioms EquivariantM5.anchor_classifies_orbits
#print axioms EquivariantM5.local_ratio_covariance
#print axioms EquivariantM5.continuous_antipodal_collision
#print axioms EquivariantM5.decoded_chart_noise_modulus
#print axioms EquivariantM5.scalar_jump_modulus
#print axioms EquivariantM5.clock_homogeneity_iff
#print axioms EquivariantM5.gaussian_expected_log_ratio
#print axioms EquivariantM5.same_fiber_message
#print axioms EquivariantM5.adaptive_affinity
#print axioms EquivariantM5.two_point_overlap
#print axioms EquivariantM5.indistinguishable_minimax
#print axioms EquivariantM5.posterior_excess
#print axioms EquivariantM5.pairwise_posterior_variance
#print axioms EquivariantM5.branch_decoder_bound
