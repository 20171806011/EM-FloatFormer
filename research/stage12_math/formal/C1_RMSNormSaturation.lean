import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# EM-FloatFormer Stage 12 Math: Conjecture 1 (`Stage12Math.C1`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of **Conjecture 1**
(*RMSNorm Ray-Saturation & Leverage–Dynamic-Range Tradeoff vs Constant-Norm Multi-Knot Basis*),
compiled with `-DwarningAsError=true` and audited strictly against
`{propext, Classical.choice, Quot.sound}`.

## Contents
1. **Centered Ray Geometry, Exact Coordinate Derivative & Speed Envelope**:
   - `centered_ray_decomposition`, `ray_circle_or_ellipse`, `collinear_ray_cases`
   - `ray_difference_quotient_tendsto`, `ray_speed_sq`, `ray_speed_le_envelope`
2. **Universal Two-Point Product Law, Sharpness, Tradeoff & Missing-Square Counterexample**:
   - `lagrange_two_point`, `ray_speed_product`, `ray_speed_product_eq_iff`
   - `readout_sensitivity_product`, `center_leverage_tradeoff`, `one_power_lipschitz_counterexample`
3. **Calculus-Free Lifted-Circle Finite-Difference Chord Compression (`ε ≥ 0`)**:
   - `normalized_chord_identity`, `ray_chord_global`, `ray_chord_same_side`, `ray_chord_to_endpoint`
4. **Optimal Threshold Heads, Margin Collapse & Two-Column Linear Injection**:
   - `threshold_head_optimal`, `threshold_slope_and_tail`
   - `two_write_radial_limit`, `two_write_crowding`, `two_write_threshold_iff`
5. **Naive Obstructions, Paired Quadrature Basis, Isometric `K + 1` Compression & Perturbation Stability**:
   - `thermometer_sqnorm`, `skew_antipodal_zero`, `bipolar_extremes_indistinguishable`
   - `paired_sqnorm`, `paired_step_margin`, `paired_ramp_sign`
   - `quadrature_order`, `paired_skew_isometry`, `paired_order_bound`, `paired_order_pos_iff`, `paired_step_order_exact`
   - `augmented_step_gram`, `augmented_step_order`
   - `scaled_write_norm`, `scaled_write_chord`, `write_gain_perturbation`, `perturbed_step_margin`
-/

namespace Stage12Math.C1

open scoped BigOperators

/-! ## Core Euclidean & RMSNorm Primitives -/

/-- Standard Euclidean inner product on `ℝ^D`. -/
def eucDot {D : ℕ} (x y : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, x i * y i

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `ℝ^D`. -/
def eucNormSq {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, (x i) ^ 2

/-- Euclidean norm `‖x‖₂ = √(‖x‖₂²)` on `ℝ^D`. -/
noncomputable def eucNorm {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  Real.sqrt (eucNormSq x)

/-- Parameter-free regularized RMSNorm `γ_ε(h) = √D · h / √(‖h‖₂² + D·ε)`. -/
noncomputable def rmsNorm {D : ℕ} (ε : ℝ) (h : Fin D → ℝ) : Fin D → ℝ :=
  fun i => Real.sqrt (D : ℝ) * h i / Real.sqrt (eucNormSq h + (D : ℝ) * ε)

/-- Single-direction affine scalar injection `h(z) = h₀ + z • r`. -/
def rayVec {D : ℕ} (h₀ r : Fin D → ℝ) (z : ℝ) : Fin D → ℝ :=
  fun i => h₀ i + z * r i

/-- Regularized RMSNorm along a single affine ray `γ_ε(z) = RMSNorm_ε(h₀ + z • r)`. -/
noncomputable def rmsRay {D : ℕ} (ε : ℝ) (h₀ r : Fin D → ℝ) (z : ℝ) : Fin D → ℝ :=
  rmsNorm ε (rayVec h₀ r z)

/-- Centered shift `z* = -⟨h₀, r⟩ / ‖r‖₂²`. -/
noncomputable def rayCenter {D : ℕ} (h₀ r : Fin D → ℝ) : ℝ :=
  -(eucDot h₀ r) / eucNormSq r

/-- Perpendicular component `p = h₀ + z* • r`. -/
noncomputable def rayPerp {D : ℕ} (h₀ r : Fin D → ℝ) : Fin D → ℝ :=
  rayVec h₀ r (rayCenter h₀ r)

/-- Exact denominator `ρ(z) = √(‖h₀ + z • r‖₂² + D·ε)`. -/
noncomputable def rayDenom {D : ℕ} (ε : ℝ) (h₀ r : Fin D → ℝ) (z : ℝ) : ℝ :=
  Real.sqrt (eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε)

/-- Exact coordinate derivative vector of `rmsRay` at `z`:
`γ'_ε(z) = √D · ((‖p‖₂² + D·ε) • r - ‖r‖₂² (z - z*) • p) / ρ(z)³`. -/
noncomputable def rmsRayDeriv {D : ℕ} (ε : ℝ) (h₀ r : Fin D → ℝ) (z : ℝ) : Fin D → ℝ :=
  let p := rayPerp h₀ r
  let Bsq := eucNormSq p + (D : ℝ) * ε
  let u := z - rayCenter h₀ r
  let ρ := rayDenom ε h₀ r z
  fun i => Real.sqrt (D : ℝ) * (Bsq * r i - eucNormSq r * u * p i) / (ρ ^ 3)

/-- Upper-Dini sensitivity lower bound at `z` for any (not necessarily differentiable) readout `f`. -/
def HasSensitivityAtLeast {D : ℕ} (g : ℝ → Fin D → ℝ) (f : (Fin D → ℝ) → ℝ)
    (z Λ : ℝ) : Prop :=
  ∀ ξ > 0, ∀ η > 0, ∃ t : ℝ, t ≠ 0 ∧ |t| < η ∧
    Λ - ξ ≤ |f (g (z + t)) - f (g z)| / |t|

/-- Euclidean `L`-Lipschitz readout `|f(x) - f(y)| ≤ L · ‖x - y‖₂`. -/
def IsLipschitzReadout {D : ℕ} (f : (Fin D → ℝ) → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y : Fin D → ℝ, |f x - f y| ≤ L * eucNorm (fun i => x i - y i)

/-- Two-column affine linear injection `h(z₁, z₂) = h₀ + z₁ • r₁ + z₂ • r₂`. -/
def twoRayVec {D : ℕ} (h₀ r₁ r₂ : Fin D → ℝ) (z₁ z₂ : ℝ) : Fin D → ℝ :=
  fun i => h₀ i + z₁ * r₁ i + z₂ * r₂ i

/-- Regularized RMSNorm after two-column linear injection. -/
noncomputable def twoRmsRay {D : ℕ} (ε : ℝ) (h₀ r₁ r₂ : Fin D → ℝ) (z₁ z₂ : ℝ) : Fin D → ℝ :=
  rmsNorm ε (twoRayVec h₀ r₁ r₂ z₁ z₂)

/-- Standard `{0, 1}` step thermometer activation `u_k(E) = 1[E ≥ c_k]`. -/
noncomputable def stepAct {K : ℕ} (knots : Fin K → ℝ) (k : Fin K) (E : ℝ) : ℝ :=
  if knots k ≤ E then 1 else 0

/-- Standard `{0, 1}` thermometer embedding `t_k(E) = 1[E ≥ c_k]`. -/
noncomputable def stepThermometer {K : ℕ} (knots : Fin K → ℝ) (E : ℝ) : Fin K → ℝ :=
  fun k => stepAct knots k E

/-- Bipolar `{-1, +1}` thermometer embedding `σ_k(E) = +1` if `E ≥ c_k` else `-1`. -/
noncomputable def bipolarThermometer {K : ℕ} (knots : Fin K → ℝ) (E : ℝ) : Fin K → ℝ :=
  fun k => if knots k ≤ E then 1 else -1

/-- Bilinear form `xᵀ S y = ∑ i, ∑ j, x_i S_{ij} y_j` on `ℝ^M`. -/
def bilin {M : ℕ} (S : Fin M → Fin M → ℝ) (x y : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin M, x i * S i j * y j

/-- Skew-symmetry predicate `Sᵀ = -S`. -/
def IsSkew {M : ℕ} (S : Fin M → Fin M → ℝ) : Prop :=
  ∀ i j : Fin M, S j i = -S i j

/-- Clipped continuous piecewise-linear ramp activation on `[a, b]`. -/
noncomputable def rampAct (a b E : ℝ) : ℝ :=
  max 0 (min 1 ((E - a) / (b - a)))

/-- Paired quadrature multi-knot embedding `ψ_k(E) = (c / √K) · (√(1 - u_k(E)), √(u_k(E)))`. -/
noncomputable def pairedCode {K : ℕ} (c : ℝ) (u : Fin K → ℝ → ℝ) (E : ℝ) : Fin K → ℝ × ℝ :=
  fun k =>
    let s := c / Real.sqrt (K : ℝ)
    (s * Real.sqrt (1 - u k E), s * Real.sqrt (u k E))

/-- Euclidean inner product on paired feature space `Fin K → ℝ × ℝ`. -/
def pairedDot {K : ℕ} (x y : Fin K → ℝ × ℝ) : ℝ :=
  ∑ k : Fin K, ((x k).1 * (y k).1 + (x k).2 * (y k).2)

/-- Squared Euclidean norm on paired feature space `Fin K → ℝ × ℝ`. -/
def pairedNormSq {K : ℕ} (x : Fin K → ℝ × ℝ) : ℝ :=
  pairedDot x x

/-- Block-diagonal orthogonal skew rotation `S = ⊕_k [[0, -1], [1, 0]]`. -/
def pairedSkewAct {K : ℕ} (y : Fin K → ℝ × ℝ) : Fin K → ℝ × ℝ :=
  fun k => (-(y k).2, (y k).1)

/-- Antisymmetric bilinear form `xᵀ S y = ∑ k, (x_k.2 · y_k.1 - x_k.1 · y_k.2)`. -/
def pairedSkewForm {K : ℕ} (x y : Fin K → ℝ × ℝ) : ℝ :=
  pairedDot x (pairedSkewAct y)

/-- Unit block-contrast threshold head `w_k = (1 / √2)(-e_{2k} + e_{2k+1})`. -/
noncomputable def pairedContrast {K : ℕ} (k₀ : Fin K) : Fin K → ℝ × ℝ :=
  fun k => if k = k₀ then (-1 / Real.sqrt 2, 1 / Real.sqrt 2) else (0, 0)

/-- Number of crossed knots `n(E) = ∑ k, 1[E ≥ c_k]` as a real scalar. -/
noncomputable def knotCount {K : ℕ} (knots : Fin K → ℝ) (E : ℝ) : ℝ :=
  ∑ k : Fin K, stepAct knots k E

/-- Balanced `(K + 1)`-dimensional isometrically compressed hard-step code
`φ(E) = (c / √2, (c / √(2K)) · σ(E))`. -/
noncomputable def augmentedCode {K : ℕ} (c : ℝ) (knots : Fin K → ℝ) (E : ℝ) :
    ℝ × (Fin K → ℝ) :=
  (c / Real.sqrt 2, fun k => (c / Real.sqrt (2 * (K : ℝ))) * bipolarThermometer knots E k)

/-- Euclidean inner product on `ℝ × (Fin K → ℝ)`. -/
def augDot {K : ℕ} (x y : ℝ × (Fin K → ℝ)) : ℝ :=
  x.1 * y.1 + eucDot x.2 y.2

/-- Unit-operator-norm skew operator `T = [[0, -v_Kᵀ], [v_K, 0]]` on `ℝ × (Fin K → ℝ)`. -/
noncomputable def augSkewAct {K : ℕ} (y : ℝ × (Fin K → ℝ)) : ℝ × (Fin K → ℝ) :=
  (-(∑ k : Fin K, y.2 k) / Real.sqrt (K : ℝ), fun _ => y.1 / Real.sqrt (K : ℝ))

/-- Scaled isometry `⟨W x, W y⟩ = β² ⟨x, y⟩` from paired feature space into `ℝ^D`. -/
def IsScaledIsometry {K D : ℕ} (W : (Fin K → ℝ × ℝ) → (Fin D → ℝ)) (β : ℝ) : Prop :=
  0 < β ∧
  (∀ x y, eucDot (W x) (W y) = β ^ 2 * pairedDot x y) ∧
  (∀ x y i, W (fun k => ((x k).1 - (y k).1, (x k).2 - (y k).2)) i = W x i - W y i)

/-! ## Private Algebraic & Euclidean Helpers -/

private lemma abs_add_le_aux (a b : ℝ) : |a + b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_le_abs a, neg_le_abs b],
              by linarith [le_abs_self a, le_abs_self b]⟩

private lemma abs_sub_le_aux (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  abs_le.mpr ⟨by linarith [neg_le_abs a, le_abs_self b],
              by linarith [le_abs_self a, neg_le_abs b]⟩

private lemma sq_pos_ne {a : ℝ} (ha : a ≠ 0) : 0 < a ^ 2 :=
  lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 ha))

private lemma sqrt_lt_sqrt_of_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    Real.sqrt x < Real.sqrt y := by
  by_contra hle
  have hge : Real.sqrt y ≤ Real.sqrt x := le_of_not_gt hle
  have hy : 0 ≤ y := le_trans hx (le_of_lt h)
  have hsq : y ≤ x := by
    rw [← Real.sq_sqrt hx, ← Real.sq_sqrt hy]
    nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  linarith

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hgt
  have hlt : y < x := lt_of_not_ge hgt
  nlinarith

private lemma div_div_div_cancel_aux {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    a / c / (b / c) = a / b := by
  rw [div_eq_iff (div_ne_zero hb hc)]
  calc a / c = (a / b * b) / c := by rw [div_mul_cancel₀ _ hb]
    _ = a / b * (b / c) := by ring

private lemma one_div_div_aux {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    1 / (a / b) = b / a := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  calc (1 : ℝ) = (b / a) * (a / b) := by
        rw [div_mul_div_comm, mul_comm b a, div_self (mul_ne_zero ha hb)]

private lemma mul_div_mul_right_aux {a b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * c) / (b * c) = a / b := by
  rw [div_eq_div_iff (mul_ne_zero hb hc) hb]
  ring

private lemma mul_div_cancel_left_aux {a b : ℝ} (hb : b ≠ 0) :
    b * (a / b) = a := by
  rw [mul_comm, div_mul_cancel₀ _ hb]

private lemma sum_const_fin {K : ℕ} (c : ℝ) :
    (∑ _ : Fin K, c) = (K : ℝ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_neg_fin {K : ℕ} (f : Fin K → ℝ) :
    (∑ k : Fin K, -f k) = -(∑ k : Fin K, f k) := by
  have h1 : (∑ k : Fin K, -f k) = ∑ k : Fin K, (-1 : ℝ) * f k :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ← Finset.mul_sum]
  ring

private lemma sum_ge_single {K : ℕ} (f : Fin K → ℝ) (hf : ∀ k, 0 ≤ f k) (k₀ : Fin K) :
    f k₀ ≤ ∑ k : Fin K, f k := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ k₀)]
  have hrest : 0 ≤ ∑ k ∈ Finset.univ.erase k₀, f k :=
    Finset.sum_nonneg fun k _ => hf k
  linarith

private lemma sum_ite_single {K : ℕ} (k₀ : Fin K) (v : ℝ) :
    (∑ k : Fin K, if k = k₀ then v else 0) = v := by
  rw [← Finset.add_sum_erase Finset.univ (fun k => if k = k₀ then v else 0) (Finset.mem_univ k₀)]
  have h0 : ∑ k ∈ Finset.univ.erase k₀, (if k = k₀ then v else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    exact ite_eq_right (Finset.mem_erase.mp hk).1
  rw [ite_eq_left rfl, h0, add_zero]

private def pair2 (x y : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then x else y

private lemma pair2_zero (x y : ℝ) : pair2 x y 0 = x := ite_eq_left rfl

private lemma pair2_one (x y : ℝ) : pair2 x y 1 = y := ite_eq_right (by decide)

private lemma eucNormSq_pair2 (x y : ℝ) : eucNormSq (pair2 x y) = x ^ 2 + y ^ 2 := by
  unfold eucNormSq
  rw [Fin.sum_univ_two, pair2_zero, pair2_one]

private lemma eucNormSq_pair2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    eucNormSq (fun i => pair2 x₁ y₁ i - pair2 x₂ y₂ i) = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  unfold eucNormSq
  rw [Fin.sum_univ_two]
  dsimp only
  rw [pair2_zero, pair2_zero, pair2_one, pair2_one]

private lemma eucDot_comm {D : ℕ} (x y : Fin D → ℝ) : eucDot x y = eucDot y x := by
  unfold eucDot
  refine Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

private lemma eucDot_self {D : ℕ} (x : Fin D → ℝ) : eucDot x x = eucNormSq x := by
  unfold eucDot eucNormSq
  refine Finset.sum_congr rfl fun i _ => (sq (x i)).symm

private lemma eucDot_add_left {D : ℕ} (x y z : Fin D → ℝ) :
    eucDot (fun i => x i + y i) z = eucDot x z + eucDot y z := by
  unfold eucDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma eucDot_add_right {D : ℕ} (x y z : Fin D → ℝ) :
    eucDot x (fun i => y i + z i) = eucDot x y + eucDot x z := by
  rw [eucDot_comm, eucDot_add_left, eucDot_comm y x, eucDot_comm z x]

private lemma eucDot_sub_right {D : ℕ} (x y z : Fin D → ℝ) :
    eucDot x (fun i => y i - z i) = eucDot x y - eucDot x z := by
  unfold eucDot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma eucDot_smul_left {D : ℕ} (c : ℝ) (x y : Fin D → ℝ) :
    eucDot (fun i => c * x i) y = c * eucDot x y := by
  unfold eucDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma eucDot_smul_right {D : ℕ} (c : ℝ) (x y : Fin D → ℝ) :
    eucDot x (fun i => c * y i) = c * eucDot x y := by
  rw [eucDot_comm, eucDot_smul_left, eucDot_comm]

private lemma eucNormSq_nonneg {D : ℕ} (x : Fin D → ℝ) : 0 ≤ eucNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma eucNorm_nonneg {D : ℕ} (x : Fin D → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

private lemma eucNorm_sq {D : ℕ} (x : Fin D → ℝ) : (eucNorm x) ^ 2 = eucNormSq x :=
  Real.sq_sqrt (eucNormSq_nonneg x)

private lemma eucNormSq_eq_zero_iff {D : ℕ} (x : Fin D → ℝ) : eucNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · intro hx
    subst hx
    simp [eucNormSq]

private lemma eucNormSq_pos_of_ne_zero {D : ℕ} {x : Fin D → ℝ} (hx : x ≠ 0) :
    0 < eucNormSq x :=
  lt_of_le_of_ne (eucNormSq_nonneg x) (Ne.symm (mt (eucNormSq_eq_zero_iff x).mp hx))

private lemma eucNorm_pos_of_ne_zero {D : ℕ} {x : Fin D → ℝ} (hx : x ≠ 0) :
    0 < eucNorm x :=
  Real.sqrt_pos.mpr (eucNormSq_pos_of_ne_zero hx)

private lemma eucNormSq_add {D : ℕ} (x y : Fin D → ℝ) :
    eucNormSq (fun i => x i + y i) = eucNormSq x + 2 * eucDot x y + eucNormSq y := by
  unfold eucNormSq eucDot
  have h1 :
      ∑ i : Fin D, (x i + y i) ^ 2 =
        ∑ i : Fin D, ((x i) ^ 2 + (2 * (x i * y i) + (y i) ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma eucNormSq_sub {D : ℕ} (x y : Fin D → ℝ) :
    eucNormSq (fun i => x i - y i) = eucNormSq x - 2 * eucDot x y + eucNormSq y := by
  unfold eucNormSq eucDot
  have h1 :
      ∑ i : Fin D, (x i - y i) ^ 2 =
        ∑ i : Fin D, ((x i) ^ 2 + ((-2 : ℝ) * (x i * y i) + (y i) ^ 2)) := by
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma eucNormSq_smul {D : ℕ} (c : ℝ) (x : Fin D → ℝ) :
    eucNormSq (fun i => c * x i) = c ^ 2 * eucNormSq x := by
  unfold eucNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma eucNorm_smul {D : ℕ} (c : ℝ) (x : Fin D → ℝ) :
    eucNorm (fun i => c * x i) = |c| * eucNorm x := by
  unfold eucNorm
  rw [eucNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma eucDot_sq_le {D : ℕ} (x y : Fin D → ℝ) :
    (eucDot x y) ^ 2 ≤ eucNormSq x * eucNormSq y := by
  by_cases hx : x = 0
  · subst hx
    simp [eucDot, eucNormSq]
  · have hpos : 0 < eucNormSq x := eucNormSq_pos_of_ne_zero hx
    set t : ℝ := -(eucDot x y) / eucNormSq x
    have hq := eucNormSq_nonneg (fun i => y i + t * x i)
    rw [eucNormSq_add, eucNormSq_smul, eucDot_smul_right, eucDot_comm y x] at hq
    have hval :
        eucNormSq y + 2 * (t * eucDot x y) + t ^ 2 * eucNormSq x =
          eucNormSq y - (eucDot x y) ^ 2 / eucNormSq x := by
      dsimp only [t]
      have hne : eucNormSq x ≠ 0 := ne_of_gt hpos
      rw [div_pow, show (-(eucDot x y)) ^ 2 = (eucDot x y) ^ 2 by ring]
      have h1 : (eucDot x y) ^ 2 / (eucNormSq x) ^ 2 * eucNormSq x =
          (eucDot x y) ^ 2 / eucNormSq x := by
        rw [eq_div_iff hne, mul_assoc, ← sq (eucNormSq x), div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
      have h2 : -(eucDot x y) / eucNormSq x * eucDot x y =
          -((eucDot x y) ^ 2 / eucNormSq x) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      rw [h1, h2]
      ring
    rw [hval] at hq
    have hdiv : (eucDot x y) ^ 2 / eucNormSq x ≤ eucNormSq y := by linarith
    exact ((div_le_iff₀ hpos).mp hdiv).trans_eq (mul_comm _ _)

private lemma abs_eucDot_le {D : ℕ} (x y : Fin D → ℝ) :
    |eucDot x y| ≤ eucNorm x * eucNorm y := by
  have hsq : (|eucDot x y|) ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
    rw [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq]
    exact eucDot_sq_le x y
  exact le_of_sq_le_sq_nonneg (mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)) hsq

private lemma eucNorm_add_le {D : ℕ} (x y : Fin D → ℝ) :
    eucNorm (fun i => x i + y i) ≤ eucNorm x + eucNorm y := by
  have hcs : eucDot x y ≤ eucNorm x * eucNorm y :=
    le_trans (le_abs_self _) (abs_eucDot_le x y)
  have hsq : eucNormSq (fun i => x i + y i) ≤ (eucNorm x + eucNorm y) ^ 2 := by
    rw [eucNormSq_add]
    have hx := eucNorm_sq x
    have hy := eucNorm_sq y
    nlinarith
  calc eucNorm (fun i => x i + y i)
      = Real.sqrt (eucNormSq (fun i => x i + y i)) := rfl
    _ ≤ Real.sqrt ((eucNorm x + eucNorm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = eucNorm x + eucNorm y := Real.sqrt_sq (add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y))

private lemma eucNorm_le_add_sub {D : ℕ} (x y : Fin D → ℝ) :
    eucNorm x ≤ eucNorm y + eucNorm (fun i => x i - y i) := by
  have hrew : x = fun i => y i + (x i - y i) := by funext i; ring
  conv_lhs => rw [hrew]
  exact eucNorm_add_le y (fun i => x i - y i)

private lemma rayDenom_sq_centered {D : ℕ} (ε : ℝ) (h₀ r : Fin D → ℝ) (hr : r ≠ 0) (z : ℝ) :
    eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε =
      (eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) + eucNormSq r * (z - rayCenter h₀ r) ^ 2 := by
  have hrne : eucNormSq r ≠ 0 := ne_of_gt (eucNormSq_pos_of_ne_zero hr)
  have hperp : eucDot (rayPerp h₀ r) r = 0 := by
    unfold rayPerp rayVec rayCenter
    rw [eucDot_add_left, eucDot_smul_left, eucDot_self, div_mul_cancel₀ _ hrne]
    ring
  have hdecomp : rayVec h₀ r z = fun i => rayPerp h₀ r i + (z - rayCenter h₀ r) * r i := by
    funext i
    unfold rayPerp rayVec
    ring
  rw [hdecomp, eucNormSq_add, eucDot_smul_right, hperp, eucNormSq_smul]
  ring

/-! ## Section 1: Centered Ray Geometry, Exact Derivative & Speed Envelope -/

/-- **Theorem 1 (`centered_ray_decomposition`)**:
For any `h₀, r ∈ ℝ^D` with `r ≠ 0` (orthogonal or non-orthogonal) and any `ε, z ∈ ℝ`:
1. `p = h₀ + z* r` is strictly orthogonal to `r`;
2. `h(z) = p + (z - z*) r`;
3. `‖h(z)‖₂² = ‖p‖₂² + ‖r‖₂² (z - z*)²` and `‖h(z)‖₂² + D·ε = (‖p‖₂² + D·ε) + ‖r‖₂² (z - z*)²`. -/
theorem centered_ray_decomposition {D : ℕ} (ε : ℝ) (h₀ r : Fin D → ℝ) (hr : r ≠ 0) (z : ℝ) :
    eucDot (rayPerp h₀ r) r = 0 ∧
    rayVec h₀ r z = (fun i => rayPerp h₀ r i + (z - rayCenter h₀ r) * r i) ∧
    eucNormSq (rayVec h₀ r z) = eucNormSq (rayPerp h₀ r) + eucNormSq r * (z - rayCenter h₀ r) ^ 2 ∧
    eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε =
      (eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) + eucNormSq r * (z - rayCenter h₀ r) ^ 2 := by
  have hrne : eucNormSq r ≠ 0 := ne_of_gt (eucNormSq_pos_of_ne_zero hr)
  have hperp : eucDot (rayPerp h₀ r) r = 0 := by
    unfold rayPerp rayVec rayCenter
    rw [eucDot_add_left, eucDot_smul_left, eucDot_self, div_mul_cancel₀ _ hrne]
    ring
  have hdecomp : rayVec h₀ r z = fun i => rayPerp h₀ r i + (z - rayCenter h₀ r) * r i := by
    funext i
    unfold rayPerp rayVec
    ring
  have hnsq : eucNormSq (rayVec h₀ r z) =
      eucNormSq (rayPerp h₀ r) + eucNormSq r * (z - rayCenter h₀ r) ^ 2 := by
    rw [hdecomp, eucNormSq_add, eucDot_smul_right, hperp, eucNormSq_smul]
    ring
  exact ⟨hperp, hdecomp, hnsq, by rw [hnsq]; ring⟩

/-- **Theorem 2 (`ray_circle_or_ellipse`)**:
In the nondegenerate case (`p = rayPerp h₀ r ≠ 0`, `r ≠ 0`, `D > 0`, `ε ≥ 0`), letting
`e = p / ‖p‖₂` and `v = r / ‖r‖₂`, the normalized ray `γ_ε(z)` lies in `span(e, v)` with
strictly positive `e`-coordinate, satisfies the exact half-ellipse equation
`⟨γ_ε(z), e⟩² / (D · (‖p‖² / (‖p‖² + Dε))) + ⟨γ_ε(z), v⟩² / D = 1`, and for `ε = 0` traces the
open semicircle of radius `√D`. -/
theorem ray_circle_or_ellipse {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0) (hp : rayPerp h₀ r ≠ 0) (z : ℝ) :
    let p := rayPerp h₀ r
    let e : Fin D → ℝ := fun i => p i / eucNorm p
    let v : Fin D → ℝ := fun i => r i / eucNorm r
    let γ := rmsRay ε h₀ r z
    let Bsq := eucNormSq p + (D : ℝ) * ε
    eucNormSq e = 1 ∧
    eucNormSq v = 1 ∧
    eucDot e v = 0 ∧
    γ = (fun i => eucDot γ e * e i + eucDot γ v * v i) ∧
    0 < eucDot γ e ∧
    (eucDot γ e) ^ 2 / ((D : ℝ) * (eucNormSq p / Bsq)) + (eucDot γ v) ^ 2 / (D : ℝ) = 1 ∧
    (ε = 0 → eucNormSq γ = (D : ℝ) ∧ (eucDot γ e) ^ 2 + (eucDot γ v) ^ 2 = (D : ℝ)) := by
  dsimp only
  set p := rayPerp h₀ r
  set A := eucNorm p
  set b := eucNorm r
  set e : Fin D → ℝ := fun i => p i / A
  set v : Fin D → ℝ := fun i => r i / b
  set γ := rmsRay ε h₀ r z
  set Bsq := eucNormSq p + (D : ℝ) * ε
  set u := z - rayCenter h₀ r
  set ρ := rayDenom ε h₀ r z
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hDr
  have hApos : 0 < A := eucNorm_pos_of_ne_zero hp
  have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
  have hAsq : A ^ 2 = eucNormSq p := eucNorm_sq p
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  have hAne : A ≠ 0 := ne_of_gt hApos
  have hbne : b ≠ 0 := ne_of_gt hbpos
  have hBsq_pos : 0 < Bsq := add_pos_of_pos_of_nonneg (eucNormSq_pos_of_ne_zero hp)
    (mul_nonneg (le_of_lt hDr) hε)
  rcases centered_ray_decomposition (D := D) ε h₀ r hr z with ⟨hpr, hdecomp, _, hden_sq⟩
  have hρsq_pos : 0 < eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε := by
    rw [hden_sq]
    exact add_pos_of_pos_of_nonneg hBsq_pos (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u))
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρsq_pos
  have hρne : ρ ≠ 0 := ne_of_gt hρpos
  have hρsq : ρ ^ 2 = Bsq + eucNormSq r * u ^ 2 := by
    dsimp only [ρ, rayDenom]
    rw [Real.sq_sqrt (le_of_lt hρsq_pos), hden_sq]
  have he1 : eucNormSq e = 1 := by
    have hew : e = fun i => A⁻¹ * p i := by funext i; dsimp only [e]; rw [div_eq_mul_inv]; ring
    rw [hew, eucNormSq_smul, ← hAsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hAne)]
  have hv1 : eucNormSq v = 1 := by
    have hvw : v = fun i => b⁻¹ * r i := by funext i; dsimp only [v]; rw [div_eq_mul_inv]; ring
    rw [hvw, eucNormSq_smul, ← hbsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hbne)]
  have hev : eucDot e v = 0 := by
    have hew : e = fun i => A⁻¹ * p i := by funext i; dsimp only [e]; rw [div_eq_mul_inv]; ring
    have hvw : v = fun i => b⁻¹ * r i := by funext i; dsimp only [v]; rw [div_eq_mul_inv]; ring
    rw [hew, hvw, eucDot_smul_left, eucDot_smul_right, hpr]
    ring
  have hγ_eq : γ = fun i => (Real.sqrt (D : ℝ) / ρ) * (p i + u * r i) := by
    funext i
    change Real.sqrt (D : ℝ) * rayVec h₀ r z i / ρ = _
    rw [hdecomp]
    ring
  have hdot_e : eucDot γ e = Real.sqrt (D : ℝ) * A / ρ := by
    have hew : e = fun i => A⁻¹ * p i := by funext i; dsimp only [e]; rw [div_eq_mul_inv]; ring
    rw [hγ_eq, hew, eucDot_smul_left, eucDot_smul_right, eucDot_add_left, eucDot_smul_left,
      eucDot_self, eucDot_comm r p, hpr, ← hAsq]
    have h1 : A⁻¹ * (A ^ 2 + u * 0) = A := by
      rw [mul_zero, add_zero, sq, ← mul_assoc, inv_mul_cancel₀ hAne, one_mul]
    rw [h1]
    ring
  have hdot_v : eucDot γ v = Real.sqrt (D : ℝ) * b * u / ρ := by
    have hvw : v = fun i => b⁻¹ * r i := by funext i; dsimp only [v]; rw [div_eq_mul_inv]; ring
    rw [hγ_eq, hvw, eucDot_smul_left, eucDot_smul_right, eucDot_add_left, eucDot_smul_left,
      hpr, eucDot_self, ← hbsq]
    have h1 : b⁻¹ * (0 + u * b ^ 2) = u * b := by
      rw [zero_add, sq]
      calc b⁻¹ * (u * (b * b)) = u * (b⁻¹ * b * b) := by ring
        _ = u * b := by rw [inv_mul_cancel₀ hbne, one_mul]
    rw [h1]
    ring
  have hspan : γ = fun i => eucDot γ e * e i + eucDot γ v * v i := by
    funext i
    rw [hdot_e, hdot_v, hγ_eq]
    dsimp only [e, v]
    have h1 : Real.sqrt (D : ℝ) * A / ρ * (p i / A) = Real.sqrt (D : ℝ) / ρ * p i := by
      rw [div_mul_div_comm]
      have hnum : Real.sqrt (D : ℝ) * A * p i = (Real.sqrt (D : ℝ) * p i) * A := by ring
      rw [hnum, mul_div_mul_right_aux hρne hAne]
      ring
    have h2 : Real.sqrt (D : ℝ) * b * u / ρ * (r i / b) = Real.sqrt (D : ℝ) / ρ * (u * r i) := by
      rw [div_mul_div_comm]
      have hnum : Real.sqrt (D : ℝ) * b * u * r i = (Real.sqrt (D : ℝ) * (u * r i)) * b := by ring
      rw [hnum, mul_div_mul_right_aux hρne hbne]
      ring
    rw [h1, h2]
    ring
  have hpos_e : 0 < eucDot γ e := by
    rw [hdot_e]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr hDr) hApos) hρpos
  have hellipse :
      (eucDot γ e) ^ 2 / ((D : ℝ) * (eucNormSq p / Bsq)) + (eucDot γ v) ^ 2 / (D : ℝ) = 1 := by
    rw [hdot_e, hdot_v, div_pow, div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hDr), hAsq, hbsq]
    have hterm1 :
        (D : ℝ) * eucNormSq p / ρ ^ 2 / ((D : ℝ) * (eucNormSq p / Bsq)) = Bsq / ρ ^ 2 := by
      have hAp : eucNormSq p ≠ 0 := ne_of_gt (eucNormSq_pos_of_ne_zero hp)
      have hBne : Bsq ≠ 0 := ne_of_gt hBsq_pos
      have hden_ne : (D : ℝ) * (eucNormSq p / Bsq) ≠ 0 :=
        mul_ne_zero hDne (div_ne_zero hAp hBne)
      rw [div_eq_iff hden_ne, div_eq_iff (pow_ne_zero 2 hρne)]
      have hcancel : Bsq / ρ ^ 2 * ((D : ℝ) * (eucNormSq p / Bsq)) * ρ ^ 2 =
          (D : ℝ) * eucNormSq p := by
        calc Bsq / ρ ^ 2 * ((D : ℝ) * (eucNormSq p / Bsq)) * ρ ^ 2
            = (Bsq / ρ ^ 2 * ρ ^ 2) * ((D : ℝ) * (eucNormSq p / Bsq)) := by ring
          _ = Bsq * ((D : ℝ) * (eucNormSq p / Bsq)) := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hρne)]
          _ = (D : ℝ) * (eucNormSq p / Bsq * Bsq) := by ring
          _ = (D : ℝ) * eucNormSq p := by rw [div_mul_cancel₀ _ hBne]
      exact hcancel.symm
    have hterm2 :
        (D : ℝ) * eucNormSq r * u ^ 2 / ρ ^ 2 / (D : ℝ) = eucNormSq r * u ^ 2 / ρ ^ 2 := by
      rw [div_eq_iff hDne]
      ring
    rw [hterm1, hterm2, ← add_div, ← hρsq, div_self (pow_ne_zero 2 hρne)]
  have hzero : ε = 0 → eucNormSq γ = (D : ℝ) ∧ (eucDot γ e) ^ 2 + (eucDot γ v) ^ 2 = (D : ℝ) := by
    intro hε0
    have hB0 : Bsq = eucNormSq p := by dsimp only [Bsq]; rw [hε0]; ring
    have hρ0 : ρ ^ 2 = eucNormSq p + eucNormSq r * u ^ 2 := by rw [hρsq, hB0]
    have hcoords : (eucDot γ e) ^ 2 + (eucDot γ v) ^ 2 = (D : ℝ) := by
      rw [hdot_e, hdot_v, div_pow, div_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (le_of_lt hDr), hAsq, hbsq, ← add_div, div_eq_iff (pow_ne_zero 2 hρne), hρ0]
      ring
    have hgnorm : eucNormSq γ = (D : ℝ) := by
      rw [hspan, eucNormSq_add, eucNormSq_smul, eucNormSq_smul, eucDot_smul_left,
        eucDot_smul_right, he1, hv1, hev]
      linarith
    exact ⟨hgnorm, hcoords⟩
  exact ⟨he1, hv1, hev, hspan, hpos_e, hellipse, hzero⟩

/-- **Theorem 3 (`collinear_ray_cases`)**:
When `h₀` is collinear with `r ≠ 0` (`rayPerp h₀ r = 0`):
(a) for `ε = 0`, `rmsRay` collapses to constant `±√D · (r / ‖r‖₂)` on each open side of `z*`,
    with `rmsRayDeriv 0 h₀ r z = 0` everywhere on `z ≠ z*`;
(b) for `ε > 0`, `rmsRay` maps `ℝ` into the open segment `(-√D · v, +√D · v)` with exact
    speed `√D · ‖r‖₂ · (D·ε) / ρ(z)³` decaying as `O(|z - z*|⁻³)`, strictly below the `O(|z - z*|⁻²)`
    envelope whenever `z ≠ z*`. -/
theorem collinear_ray_cases {D : ℕ} (hD : 0 < D) (h₀ r : Fin D → ℝ)
    (hr : r ≠ 0) (hp0 : rayPerp h₀ r = 0) :
    let v : Fin D → ℝ := fun i => r i / eucNorm r
    (∀ z : ℝ, rayCenter h₀ r < z →
      rmsRay 0 h₀ r z = (fun i => Real.sqrt (D : ℝ) * v i) ∧
      rmsRayDeriv 0 h₀ r z = 0) ∧
    (∀ z : ℝ, z < rayCenter h₀ r →
      rmsRay 0 h₀ r z = (fun i => -(Real.sqrt (D : ℝ) * v i)) ∧
      rmsRayDeriv 0 h₀ r z = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∀ z : ℝ,
      let u := z - rayCenter h₀ r
      let ρ := rayDenom ε h₀ r z
      let coeff := Real.sqrt (D : ℝ) * eucNorm r * u / ρ
      rmsRay ε h₀ r z = (fun i => coeff * v i) ∧
      |coeff| < Real.sqrt (D : ℝ) ∧
      eucNorm (rmsRayDeriv ε h₀ r z) = Real.sqrt (D : ℝ) * eucNorm r * ((D : ℝ) * ε) / ρ ^ 3 ∧
      (z ≠ rayCenter h₀ r →
        eucNorm (rmsRayDeriv ε h₀ r z) <
          Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt ((D : ℝ) * ε) /
            ((D : ℝ) * ε + eucNormSq r * u ^ 2))) := by
  dsimp only
  set b := eucNorm r
  set v : Fin D → ℝ := fun i => r i / b
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
  have hbne : b ≠ 0 := ne_of_gt hbpos
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  have hp_nsq : eucNormSq (rayPerp h₀ r) = 0 := by rw [hp0]; simp [eucNormSq]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hu : 0 < z - rayCenter h₀ r := sub_pos.mpr hz
    rcases centered_ray_decomposition (D := D) 0 h₀ r hr z with ⟨_, hdecomp, _, hden⟩
    have hden' : eucNormSq (rayVec h₀ r z) + (D : ℝ) * 0 = (b * (z - rayCenter h₀ r)) ^ 2 := by
      rw [hden, hp_nsq, ← hbsq]; ring
    have hsqrt : Real.sqrt (eucNormSq (rayVec h₀ r z) + (D : ℝ) * 0) = b * (z - rayCenter h₀ r) := by
      rw [hden', Real.sqrt_sq (le_of_lt (mul_pos hbpos hu))]
    constructor
    · funext i
      unfold rmsRay rmsNorm
      rw [hsqrt, hdecomp, hp0]
      simp only [Pi.zero_apply, zero_add]
      have hune : z - rayCenter h₀ r ≠ 0 := ne_of_gt hu
      rw [div_eq_iff (mul_ne_zero hbne hune)]
      have hc : Real.sqrt (D : ℝ) * (r i / b) * (b * (z - rayCenter h₀ r)) =
          Real.sqrt (D : ℝ) * ((z - rayCenter h₀ r) * r i) := by
        calc Real.sqrt (D : ℝ) * (r i / b) * (b * (z - rayCenter h₀ r))
            = Real.sqrt (D : ℝ) * ((z - rayCenter h₀ r) * (r i / b * b)) := by ring
          _ = Real.sqrt (D : ℝ) * ((z - rayCenter h₀ r) * r i) := by rw [div_mul_cancel₀ _ hbne]
      exact hc.symm
    · funext i
      unfold rmsRayDeriv
      rw [hp_nsq, hp0]
      simp
  · intro z hz
    have hu : 0 < rayCenter h₀ r - z := sub_pos.mpr hz
    rcases centered_ray_decomposition (D := D) 0 h₀ r hr z with ⟨_, hdecomp, _, hden⟩
    have hden' : eucNormSq (rayVec h₀ r z) + (D : ℝ) * 0 = (b * (rayCenter h₀ r - z)) ^ 2 := by
      rw [hden, hp_nsq, ← hbsq]; ring
    have hsqrt : Real.sqrt (eucNormSq (rayVec h₀ r z) + (D : ℝ) * 0) = b * (rayCenter h₀ r - z) := by
      rw [hden', Real.sqrt_sq (le_of_lt (mul_pos hbpos hu))]
    constructor
    · funext i
      unfold rmsRay rmsNorm
      rw [hsqrt, hdecomp, hp0]
      simp only [Pi.zero_apply, zero_add]
      have hune : rayCenter h₀ r - z ≠ 0 := ne_of_gt hu
      rw [div_eq_iff (mul_ne_zero hbne hune)]
      have hc : -(Real.sqrt (D : ℝ) * (r i / b)) * (b * (rayCenter h₀ r - z)) =
          Real.sqrt (D : ℝ) * ((z - rayCenter h₀ r) * r i) := by
        calc -(Real.sqrt (D : ℝ) * (r i / b)) * (b * (rayCenter h₀ r - z))
            = -(Real.sqrt (D : ℝ) * ((rayCenter h₀ r - z) * (r i / b * b))) := by ring
          _ = -(Real.sqrt (D : ℝ) * ((rayCenter h₀ r - z) * r i)) := by rw [div_mul_cancel₀ _ hbne]
          _ = Real.sqrt (D : ℝ) * ((z - rayCenter h₀ r) * r i) := by ring
      exact hc.symm
    · funext i
      unfold rmsRayDeriv
      rw [hp_nsq, hp0]
      simp
  · intro ε hε z
    set u := z - rayCenter h₀ r
    set C := (D : ℝ) * ε
    set ρ := rayDenom ε h₀ r z
    have hCpos : 0 < C := mul_pos hDr hε
    rcases centered_ray_decomposition (D := D) ε h₀ r hr z with ⟨_, hdecomp, _, hden⟩
    have hρsq_eq : eucNormSq (rayVec h₀ r z) + C = C + b ^ 2 * u ^ 2 := by
      rw [hden, hp_nsq, ← hbsq]; ring
    have hρsq_pos : 0 < eucNormSq (rayVec h₀ r z) + C := by
      rw [hρsq_eq]
      exact add_pos_of_pos_of_nonneg hCpos (mul_nonneg (sq_nonneg b) (sq_nonneg u))
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρsq_pos
    have hρne : ρ ≠ 0 := ne_of_gt hρpos
    have hρsq : ρ ^ 2 = C + b ^ 2 * u ^ 2 := by
      dsimp only [ρ, rayDenom]
      rw [Real.sq_sqrt (le_of_lt hρsq_pos), hρsq_eq]
    have hray : rmsRay ε h₀ r z = fun i => (Real.sqrt (D : ℝ) * b * u / ρ) * v i := by
      funext i
      unfold rmsRay rmsNorm
      change Real.sqrt (D : ℝ) * rayVec h₀ r z i / ρ = _
      rw [hdecomp, hp0]
      simp only [Pi.zero_apply, zero_add]
      dsimp only [v]
      have hc : Real.sqrt (D : ℝ) * b * u / ρ * (r i / b) =
          Real.sqrt (D : ℝ) * (u * r i) / ρ := by
        rw [div_mul_div_comm]
        have hnum : Real.sqrt (D : ℝ) * b * u * r i = (Real.sqrt (D : ℝ) * (u * r i)) * b := by ring
        rw [hnum, mul_div_mul_right_aux hρne hbne]
      exact hc.symm
    have hcoeff : |Real.sqrt (D : ℝ) * b * u / ρ| < Real.sqrt (D : ℝ) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (le_of_lt hbpos), abs_of_nonneg (le_of_lt hρpos), div_lt_iff₀ hρpos]
      have hbu : b * |u| < ρ := by
        have hlt : (b * |u|) ^ 2 < ρ ^ 2 := by
          rw [mul_pow, sq_abs, hρsq]
          linarith
        calc b * |u| = Real.sqrt ((b * |u|) ^ 2) :=
              (Real.sqrt_sq (mul_nonneg (le_of_lt hbpos) (abs_nonneg u))).symm
          _ < Real.sqrt (ρ ^ 2) := sqrt_lt_sqrt_of_lt (sq_nonneg _) hlt
          _ = ρ := Real.sqrt_sq (le_of_lt hρpos)
      have hdpos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hDr
      nlinarith
    have hderiv_vec : rmsRayDeriv ε h₀ r z = fun i => (Real.sqrt (D : ℝ) * C / ρ ^ 3) * r i := by
      funext i
      unfold rmsRayDeriv
      rw [hp_nsq, hp0]
      simp only [zero_add, Pi.zero_apply, mul_zero, sub_zero]
      dsimp only [C, ρ]
      ring
    have hspeed : eucNorm (rmsRayDeriv ε h₀ r z) = Real.sqrt (D : ℝ) * b * C / ρ ^ 3 := by
      rw [hderiv_vec, eucNorm_smul]
      have hc_nonneg : 0 ≤ Real.sqrt (D : ℝ) * C / ρ ^ 3 :=
        div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hCpos)) (pow_nonneg (le_of_lt hρpos) 3)
      rw [abs_of_nonneg hc_nonneg]
      dsimp only [b]
      ring
    have hstrict : z ≠ rayCenter h₀ r →
        eucNorm (rmsRayDeriv ε h₀ r z) <
          Real.sqrt (D : ℝ) * b * Real.sqrt C / (C + eucNormSq r * u ^ 2) := by
      intro hzne
      have hu2 : 0 < u ^ 2 := sq_pos_ne (sub_ne_zero.mpr hzne)
      have hC_lt_ρ2 : C < ρ ^ 2 := by
        rw [hρsq]
        have : 0 < b ^ 2 * u ^ 2 := mul_pos (sq_pos_ne hbne) hu2
        linarith
      have hsqrtC_lt_ρ : Real.sqrt C < ρ := by
        calc Real.sqrt C < Real.sqrt (ρ ^ 2) := sqrt_lt_sqrt_of_lt (le_of_lt hCpos) hC_lt_ρ2
          _ = ρ := Real.sqrt_sq (le_of_lt hρpos)
      rw [hspeed]
      have hden_eq : C + eucNormSq r * u ^ 2 = ρ ^ 2 := by rw [hρsq, hbsq]
      rw [hden_eq, div_lt_div_iff₀ (pow_pos hρpos 3) (pow_pos hρpos 2)]
      have hfac : 0 < Real.sqrt (D : ℝ) * b * Real.sqrt C :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr hDr) hbpos) (Real.sqrt_pos.mpr hCpos)
      have hC_eq : C = Real.sqrt C * Real.sqrt C := (Real.mul_self_sqrt (le_of_lt hCpos)).symm
      have hstep : Real.sqrt (D : ℝ) * b * C * ρ ^ 2 =
          (Real.sqrt (D : ℝ) * b * Real.sqrt C) * Real.sqrt C * ρ ^ 2 := by
        calc Real.sqrt (D : ℝ) * b * C * ρ ^ 2
            = Real.sqrt (D : ℝ) * b * (Real.sqrt C * Real.sqrt C) * ρ ^ 2 :=
              congrArg (fun x => Real.sqrt (D : ℝ) * b * x * ρ ^ 2) hC_eq
          _ = (Real.sqrt (D : ℝ) * b * Real.sqrt C) * Real.sqrt C * ρ ^ 2 := by ring
      have hstep2 : Real.sqrt (D : ℝ) * b * Real.sqrt C * ρ ^ 3 =
          (Real.sqrt (D : ℝ) * b * Real.sqrt C) * ρ * ρ ^ 2 := by ring
      rw [hstep, hstep2]
      have hρ2_pos : 0 < ρ ^ 2 := pow_pos hρpos 2
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsqrtC_lt_ρ hfac) hρ2_pos
    exact ⟨hray, hcoeff, hspeed, hstrict⟩

private lemma ray_dq_scalar_bounds {B rsq u ρ ρt t : ℝ}
    (hBpos : 0 < B) (hrsq : 0 ≤ rsq) (hρ_ge : B ≤ ρ) (hρt_ge : B ≤ ρt)
    (ht1 : |t| ≤ 1) (hdiff_sq : ρt ^ 2 - ρ ^ 2 = rsq * (2 * u + t) * t) :
    |1 / ρt - 1 / ρ| ≤ (rsq * (2 * |u| + 1) / (2 * B ^ 3)) * |t| ∧
    |-(rsq * (2 * u + t)) / (ρ * ρt * (ρ + ρt)) + rsq * u / ρ ^ 3| ≤
      (rsq * (|u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) +
        |u| * (rsq * (2 * |u| + 1)) + ρ ^ 2) / (2 * B ^ 5)) * |t| := by
  have hρpos : 0 < ρ := lt_of_lt_of_le hBpos hρ_ge
  have hρtpos : 0 < ρt := lt_of_lt_of_le hBpos hρt_ge
  have hρne : ρ ≠ 0 := ne_of_gt hρpos
  have hρtne : ρt ≠ 0 := ne_of_gt hρtpos
  have hsum_pos : 0 < ρ + ρt := add_pos hρpos hρtpos
  have hsum_ge : 2 * B ≤ ρ + ρt := by linarith only [hρ_ge, hρt_ge]
  have hsum_ne : ρ + ρt ≠ 0 := ne_of_gt hsum_pos
  have hdiff_lin : ρt - ρ = rsq * (2 * u + t) * t / (ρ + ρt) := by
    rw [eq_div_iff hsum_ne]
    calc (ρt - ρ) * (ρ + ρt) = ρt ^ 2 - ρ ^ 2 := by ring
      _ = rsq * (2 * u + t) * t := hdiff_sq
  have h2u_le : |2 * u + t| ≤ 2 * |u| + 1 := by
    have htri := abs_add_le_aux (2 * u) t
    have h2 : |2 * u| = 2 * |u| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [htri, h2, ht1]
  have hprod_le : rsq * |2 * u + t| * |t| ≤ rsq * (2 * |u| + 1) * |t| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2u_le hrsq) (abs_nonneg t)
  have hprod_nn : 0 ≤ rsq * |2 * u + t| * |t| :=
    mul_nonneg (mul_nonneg hrsq (abs_nonneg _)) (abs_nonneg t)
  have h2B_pos : 0 < 2 * B := mul_pos (by norm_num) hBpos
  have hc₁_le : |1 / ρt - 1 / ρ| ≤ (rsq * (2 * |u| + 1) / (2 * B ^ 3)) * |t| := by
    have hden1 : ρ * ρt * (ρ + ρt) ≠ 0 := mul_ne_zero (mul_ne_zero hρne hρtne) hsum_ne
    have hc₁_eq : 1 / ρt - 1 / ρ = -(rsq * (2 * u + t) * t) / (ρ * ρt * (ρ + ρt)) := by
      rw [eq_div_iff hden1, sub_mul]
      have ha : 1 / ρt * (ρ * ρt * (ρ + ρt)) = ρ * (ρ + ρt) := by
        calc 1 / ρt * (ρ * ρt * (ρ + ρt)) = (1 / ρt * ρt) * (ρ * (ρ + ρt)) := by ring
          _ = ρ * (ρ + ρt) := by rw [div_mul_cancel₀ _ hρtne, one_mul]
      have hb : 1 / ρ * (ρ * ρt * (ρ + ρt)) = ρt * (ρ + ρt) := by
        calc 1 / ρ * (ρ * ρt * (ρ + ρt)) = (1 / ρ * ρ) * (ρt * (ρ + ρt)) := by ring
          _ = ρt * (ρ + ρt) := by rw [div_mul_cancel₀ _ hρne, one_mul]
      rw [ha, hb]
      calc ρ * (ρ + ρt) - ρt * (ρ + ρt) = -(ρt ^ 2 - ρ ^ 2) := by ring
        _ = -(rsq * (2 * u + t) * t) := by rw [hdiff_sq]
    have hden_pos : 0 < ρ * ρt * (ρ + ρt) := mul_pos (mul_pos hρpos hρtpos) hsum_pos
    have hden_ge : 2 * B ^ 3 ≤ ρ * ρt * (ρ + ρt) := by
      have h2 : B ^ 2 ≤ ρ * ρt := by
        calc B ^ 2 = B * B := by ring
          _ ≤ ρ * ρt := mul_le_mul hρ_ge hρt_ge (le_of_lt hBpos) (le_of_lt hρpos)
      calc 2 * B ^ 3 = B ^ 2 * (2 * B) := by ring
        _ ≤ (ρ * ρt) * (ρ + ρt) :=
            mul_le_mul h2 hsum_ge (le_of_lt h2B_pos) (le_of_lt (mul_pos hρpos hρtpos))
    have hB3_pos : 0 < 2 * B ^ 3 := mul_pos (by norm_num) (pow_pos hBpos 3)
    rw [hc₁_eq, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg hrsq,
      abs_of_nonneg (le_of_lt hden_pos),
      show rsq * (2 * |u| + 1) / (2 * B ^ 3) * |t| =
        rsq * (2 * |u| + 1) * |t| / (2 * B ^ 3) by ring,
      div_le_div_iff₀ hden_pos hB3_pos]
    exact mul_le_mul hprod_le hden_ge (le_of_lt hB3_pos) (le_trans hprod_nn hprod_le)
  have hc₂_le :
      |-(rsq * (2 * u + t)) / (ρ * ρt * (ρ + ρt)) + rsq * u / ρ ^ 3| ≤
        (rsq * (|u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) +
          |u| * (rsq * (2 * |u| + 1)) + ρ ^ 2) / (2 * B ^ 5)) * |t| := by
    have hden_pos : 0 < ρ ^ 3 * ρt * (ρ + ρt) :=
      mul_pos (mul_pos (pow_pos hρpos 3) hρtpos) hsum_pos
    have hden_ne : ρ ^ 3 * ρt * (ρ + ρt) ≠ 0 := ne_of_gt hden_pos
    have hc₂_eq :
        -(rsq * (2 * u + t)) / (ρ * ρt * (ρ + ρt)) + rsq * u / ρ ^ 3 =
          rsq * (u * ρ * (ρt - ρ) + u * (ρt ^ 2 - ρ ^ 2) - t * ρ ^ 2) /
            (ρ ^ 3 * ρt * (ρ + ρt)) := by
      rw [eq_div_iff hden_ne, add_mul]
      have ha : -(rsq * (2 * u + t)) / (ρ * ρt * (ρ + ρt)) * (ρ ^ 3 * ρt * (ρ + ρt)) =
          -(rsq * (2 * u + t)) * ρ ^ 2 := by
        have hfac : ρ ^ 3 * ρt * (ρ + ρt) = (ρ * ρt * (ρ + ρt)) * ρ ^ 2 := by ring
        rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hρne hρtne) hsum_ne)]
      have hb : rsq * u / ρ ^ 3 * (ρ ^ 3 * ρt * (ρ + ρt)) = rsq * u * (ρt * (ρ + ρt)) := by
        have hfac : ρ ^ 3 * ρt * (ρ + ρt) = ρ ^ 3 * (ρt * (ρ + ρt)) := by ring
        rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hρne)]
      rw [ha, hb]; ring
    have hdl_le : |ρt - ρ| ≤ (rsq * (2 * |u| + 1) / (2 * B)) * |t| := by
      rw [hdiff_lin, abs_div, abs_mul, abs_mul, abs_of_nonneg hrsq,
        abs_of_nonneg (le_of_lt hsum_pos),
        show rsq * (2 * |u| + 1) / (2 * B) * |t| = rsq * (2 * |u| + 1) * |t| / (2 * B) by ring,
        div_le_div_iff₀ hsum_pos h2B_pos]
      exact mul_le_mul hprod_le hsum_ge (le_of_lt h2B_pos) (le_trans hprod_nn hprod_le)
    have hds_le : |ρt ^ 2 - ρ ^ 2| ≤ rsq * (2 * |u| + 1) * |t| := by
      rw [hdiff_sq, abs_mul, abs_mul, abs_of_nonneg hrsq]
      exact hprod_le
    have hnum_le :
        |u * ρ * (ρt - ρ) + u * (ρt ^ 2 - ρ ^ 2) - t * ρ ^ 2| ≤
          (|u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) +
            |u| * (rsq * (2 * |u| + 1)) + ρ ^ 2) * |t| := by
      have ht1' : |u * ρ * (ρt - ρ)| ≤ |u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) * |t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (le_of_lt hρpos)]
        have h := mul_le_mul_of_nonneg_left hdl_le (mul_nonneg (abs_nonneg u) (le_of_lt hρpos))
        have hr : |u| * ρ * (rsq * (2 * |u| + 1) / (2 * B) * |t|) =
            |u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) * |t| := by ring
        exact le_trans h (le_of_eq hr)
      have ht2' : |u * (ρt ^ 2 - ρ ^ 2)| ≤ |u| * (rsq * (2 * |u| + 1)) * |t| := by
        rw [abs_mul]
        have h := mul_le_mul_of_nonneg_left hds_le (abs_nonneg u)
        have hr : |u| * (rsq * (2 * |u| + 1) * |t|) = |u| * (rsq * (2 * |u| + 1)) * |t| := by ring
        exact le_trans h (le_of_eq hr)
      have ht3' : |t * ρ ^ 2| = ρ ^ 2 * |t| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ρ), mul_comm]
      have htri1 := abs_sub_le_aux (u * ρ * (ρt - ρ) + u * (ρt ^ 2 - ρ ^ 2)) (t * ρ ^ 2)
      have htri2 := abs_add_le_aux (u * ρ * (ρt - ρ)) (u * (ρt ^ 2 - ρ ^ 2))
      have hsum_r :
          |u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) * |t| +
            |u| * (rsq * (2 * |u| + 1)) * |t| + ρ ^ 2 * |t| =
          (|u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) +
            |u| * (rsq * (2 * |u| + 1)) + ρ ^ 2) * |t| := by ring
      linarith only [htri1, htri2, ht1', ht2', ht3', hsum_r]
    have hden_ge : 2 * B ^ 5 ≤ ρ ^ 3 * ρt * (ρ + ρt) := by
      have h3 : B ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (le_of_lt hBpos) hρ_ge 3
      have h4 : B ^ 4 ≤ ρ ^ 3 * ρt := by
        calc B ^ 4 = B ^ 3 * B := by ring
          _ ≤ ρ ^ 3 * ρt := mul_le_mul h3 hρt_ge (le_of_lt hBpos) (pow_nonneg (le_of_lt hρpos) 3)
      calc 2 * B ^ 5 = B ^ 4 * (2 * B) := by ring
        _ ≤ (ρ ^ 3 * ρt) * (ρ + ρt) :=
            mul_le_mul h4 hsum_ge (le_of_lt h2B_pos)
              (mul_nonneg (pow_nonneg (le_of_lt hρpos) 3) (le_of_lt hρtpos))
    have hB5_pos : 0 < 2 * B ^ 5 := mul_pos (by norm_num) (pow_pos hBpos 5)
    rw [hc₂_eq, abs_div, abs_mul, abs_of_nonneg hrsq, abs_of_nonneg (le_of_lt hden_pos),
      show rsq * (|u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) +
            |u| * (rsq * (2 * |u| + 1)) + ρ ^ 2) / (2 * B ^ 5) * |t| =
        rsq * ((|u| * ρ * (rsq * (2 * |u| + 1) / (2 * B)) +
            |u| * (rsq * (2 * |u| + 1)) + ρ ^ 2) * |t|) / (2 * B ^ 5) by ring,
      div_le_div_iff₀ hden_pos hB5_pos]
    have hmul_num := mul_le_mul_of_nonneg_left hnum_le hrsq
    have hnn : 0 ≤ rsq * |u * ρ * (ρt - ρ) + u * (ρt ^ 2 - ρ ^ 2) - t * ρ ^ 2| :=
      mul_nonneg hrsq (abs_nonneg _)
    exact mul_le_mul hmul_num hden_ge (le_of_lt hB5_pos) (le_trans hnn hmul_num)
  exact ⟨hc₁_le, hc₂_le⟩

/-- **Theorem 4 (`ray_difference_quotient_tendsto`)**:
Whenever `B² = ‖rayPerp h₀ r‖₂² + D·ε > 0` and `r ≠ 0`, the Euclidean vector difference
quotient `(rmsRay ε h₀ r (z + t) - rmsRay ε h₀ r z) / t` converges in Euclidean norm to
`rmsRayDeriv ε h₀ r z` as `t → 0` (with an explicit constructive `O(|t|)` remainder bound and
zero calculus imports). -/
theorem ray_difference_quotient_tendsto {D : ℕ} (ε : ℝ)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) (z : ℝ) :
    ∀ δ > 0, ∃ η > 0, ∀ t : ℝ, t ≠ 0 → |t| < η →
      eucNorm (fun i =>
        (rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) / t - rmsRayDeriv ε h₀ r z i) < δ := by
  set p := rayPerp h₀ r
  set Bsq := eucNormSq p + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set u := z - rayCenter h₀ r
  set ρ := rayDenom ε h₀ r z
  set d := Real.sqrt (D : ℝ)
  have hd_nonneg : 0 ≤ d := Real.sqrt_nonneg _
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB
  have hρsq_z : eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε = Bsq + eucNormSq r * u ^ 2 :=
    rayDenom_sq_centered ε h₀ r hr z
  have hρ_ge_B : B ≤ ρ := by
    dsimp only [ρ, rayDenom, B]
    apply Real.sqrt_le_sqrt
    rw [hρsq_z]
    linarith only [mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u)]
  have hρpos : 0 < ρ := lt_of_lt_of_le hBpos hρ_ge_B
  have hρne : ρ ≠ 0 := ne_of_gt hρpos
  have hρsq_nn : 0 ≤ eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε := by
    rw [hρsq_z]; exact le_of_lt (add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u)))
  have hρsq : ρ ^ 2 = Bsq + eucNormSq r * u ^ 2 := by
    dsimp only [ρ, rayDenom]
    rw [Real.sq_sqrt hρsq_nn, hρsq_z]
  have hdecomp_z : rayVec h₀ r z = fun i => p i + u * r i :=
    (centered_ray_decomposition ε h₀ r hr z).2.1
  set M₁ : ℝ := eucNormSq r * (2 * |u| + 1) / (2 * B ^ 3)
  set M₂ : ℝ := eucNormSq r *
    (|u| * ρ * (eucNormSq r * (2 * |u| + 1) / (2 * B)) +
      |u| * (eucNormSq r * (2 * |u| + 1)) + ρ ^ 2) / (2 * B ^ 5)
  set M : ℝ := d * (M₁ * eucNorm r + M₂ * eucNorm (rayVec h₀ r z))
  have h2u1_nn : 0 ≤ 2 * |u| + 1 := by linarith only [abs_nonneg u]
  have hM₁_nn : 0 ≤ M₁ :=
    div_nonneg (mul_nonneg (eucNormSq_nonneg r) h2u1_nn)
      (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hBpos) 3))
  have hM₂_nn : 0 ≤ M₂ := by
    apply div_nonneg _ (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hBpos) 5))
    apply mul_nonneg (eucNormSq_nonneg r)
    have ht1 : 0 ≤ |u| * ρ * (eucNormSq r * (2 * |u| + 1) / (2 * B)) :=
      mul_nonneg (mul_nonneg (abs_nonneg u) (le_of_lt hρpos))
        (div_nonneg (mul_nonneg (eucNormSq_nonneg r) h2u1_nn) (mul_nonneg (by norm_num) (le_of_lt hBpos)))
    have ht2 : 0 ≤ |u| * (eucNormSq r * (2 * |u| + 1)) :=
      mul_nonneg (abs_nonneg u) (mul_nonneg (eucNormSq_nonneg r) h2u1_nn)
    exact add_nonneg (add_nonneg ht1 ht2) (sq_nonneg ρ)
  have hM_nn : 0 ≤ M :=
    mul_nonneg hd_nonneg (add_nonneg (mul_nonneg hM₁_nn (eucNorm_nonneg r))
      (mul_nonneg hM₂_nn (eucNorm_nonneg _)))
  intro δ hδ
  have hM1_pos : 0 < M + 1 := by linarith only [hM_nn]
  refine ⟨min 1 (δ / (M + 1)), lt_min (by norm_num) (div_pos hδ hM1_pos), ?_⟩
  intro t ht hlt
  have ht1 : |t| ≤ 1 := le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
  have htδ : |t| < δ / (M + 1) := lt_of_lt_of_le hlt (min_le_right _ _)
  set ρt := rayDenom ε h₀ r (z + t)
  have hρtsq_eq : eucNormSq (rayVec h₀ r (z + t)) + (D : ℝ) * ε = Bsq + eucNormSq r * (u + t) ^ 2 := by
    have h1 := rayDenom_sq_centered ε h₀ r hr (z + t)
    have h2 : z + t - rayCenter h₀ r = u + t := by dsimp only [u]; ring
    rw [h2] at h1
    exact h1
  have hρt_ge_B : B ≤ ρt := by
    dsimp only [ρt, rayDenom, B]
    apply Real.sqrt_le_sqrt
    rw [hρtsq_eq]
    linarith only [mul_nonneg (eucNormSq_nonneg r) (sq_nonneg (u + t))]
  have hρtpos : 0 < ρt := lt_of_lt_of_le hBpos hρt_ge_B
  have hρtne : ρt ≠ 0 := ne_of_gt hρtpos
  have hρtsq_nn : 0 ≤ eucNormSq (rayVec h₀ r (z + t)) + (D : ℝ) * ε := by
    rw [hρtsq_eq]
    exact le_of_lt (add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg (u + t))))
  have hρtsq : ρt ^ 2 = Bsq + eucNormSq r * (u + t) ^ 2 := by
    dsimp only [ρt, rayDenom]
    rw [Real.sq_sqrt hρtsq_nn, hρtsq_eq]
  have hsum_ne : ρ + ρt ≠ 0 := ne_of_gt (add_pos hρpos hρtpos)
  have hdiff_sq : ρt ^ 2 - ρ ^ 2 = eucNormSq r * (2 * u + t) * t := by
    rw [hρtsq, hρsq]; ring
  set c₁ : ℝ := 1 / ρt - 1 / ρ
  set c₂ : ℝ := -(eucNormSq r * (2 * u + t)) / (ρ * ρt * (ρ + ρt)) + eucNormSq r * u / ρ ^ 3
  have hvec_id :
      (fun i => (rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) / t - rmsRayDeriv ε h₀ r z i) =
        fun i => d * (c₁ * r i) + d * (c₂ * rayVec h₀ r z i) := by
    funext i
    have hray_zt : rayVec h₀ r (z + t) i = rayVec h₀ r z i + t * r i := by
      unfold rayVec; ring
    have hinv_diff : (1 / ρt - 1 / ρ) / t = -(eucNormSq r * (2 * u + t)) / (ρ * ρt * (ρ + ρt)) := by
      have hden1 : ρ * ρt * (ρ + ρt) ≠ 0 := mul_ne_zero (mul_ne_zero hρne hρtne) hsum_ne
      rw [div_eq_div_iff ht hden1]
      have h1 : (1 / ρt - 1 / ρ) * (ρ * ρt * (ρ + ρt)) = (ρ - ρt) * (ρ + ρt) := by
        rw [sub_mul]
        have ha : 1 / ρt * (ρ * ρt * (ρ + ρt)) = ρ * (ρ + ρt) := by
          calc 1 / ρt * (ρ * ρt * (ρ + ρt)) = (1 / ρt * ρt) * (ρ * (ρ + ρt)) := by ring
            _ = ρ * (ρ + ρt) := by rw [div_mul_cancel₀ _ hρtne, one_mul]
        have hb : 1 / ρ * (ρ * ρt * (ρ + ρt)) = ρt * (ρ + ρt) := by
          calc 1 / ρ * (ρ * ρt * (ρ + ρt)) = (1 / ρ * ρ) * (ρt * (ρ + ρt)) := by ring
            _ = ρt * (ρ + ρt) := by rw [div_mul_cancel₀ _ hρne, one_mul]
        rw [ha, hb]; ring
      calc (1 / ρt - 1 / ρ) * (ρ * ρt * (ρ + ρt))
          = (ρ - ρt) * (ρ + ρt) := h1
        _ = -(ρt ^ 2 - ρ ^ 2) := by ring
        _ = -(eucNormSq r * (2 * u + t)) * t := by rw [hdiff_sq]; ring
    have hdq : (rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) / t =
        d * (r i / ρt + (-(eucNormSq r * (2 * u + t)) / (ρ * ρt * (ρ + ρt))) * rayVec h₀ r z i) := by
      change (d * rayVec h₀ r (z + t) i / ρt - d * rayVec h₀ r z i / ρ) / t = _
      rw [hray_zt, ← hinv_diff, div_eq_iff ht]
      have hc : d * (r i / ρt + (1 / ρt - 1 / ρ) / t * rayVec h₀ r z i) * t =
          d * (r i / ρt * t + ((1 / ρt - 1 / ρ) / t * t) * rayVec h₀ r z i) := by ring
      rw [hc, div_mul_cancel₀ _ ht]
      ring
    have hder : rmsRayDeriv ε h₀ r z i =
        d * (r i / ρ - (eucNormSq r * u / ρ ^ 3) * rayVec h₀ r z i) := by
      unfold rmsRayDeriv
      change d * (Bsq * r i - eucNormSq r * u * p i) / ρ ^ 3 = _
      rw [hdecomp_z]
      have hBsq_sub : Bsq = ρ ^ 2 - eucNormSq r * u ^ 2 := by linarith only [hρsq]
      rw [hBsq_sub, div_eq_iff (pow_ne_zero 3 hρne)]
      have hc : d * (r i / ρ - eucNormSq r * u / ρ ^ 3 * (p i + u * r i)) * ρ ^ 3 =
          d * (r i / ρ * ρ ^ 3 - (eucNormSq r * u / ρ ^ 3 * ρ ^ 3) * (p i + u * r i)) := by ring
      rw [hc, div_mul_cancel₀ _ (pow_ne_zero 3 hρne)]
      have hcube : r i / ρ * ρ ^ 3 = r i * ρ ^ 2 := by
        calc r i / ρ * ρ ^ 3 = (r i / ρ * ρ) * ρ ^ 2 := by ring
          _ = r i * ρ ^ 2 := by rw [div_mul_cancel₀ _ hρne]
      rw [hcube]
      ring
    rw [hdq, hder]
    dsimp only [c₁, c₂]
    ring
  rcases ray_dq_scalar_bounds hBpos (eucNormSq_nonneg r) hρ_ge_B hρt_ge_B ht1 hdiff_sq with
    ⟨hc₁_le, hc₂_le⟩
  rw [hvec_id]
  have hnorm_le :
      eucNorm (fun i => d * (c₁ * r i) + d * (c₂ * rayVec h₀ r z i)) ≤ M * |t| := by
    have h1 := eucNorm_add_le (fun i => (d * c₁) * r i) (fun i => (d * c₂) * rayVec h₀ r z i)
    have h1' : (fun i => d * (c₁ * r i) + d * (c₂ * rayVec h₀ r z i)) =
        fun i => (d * c₁) * r i + (d * c₂) * rayVec h₀ r z i := by funext i; ring
    rw [h1']
    rw [eucNorm_smul, eucNorm_smul, abs_mul, abs_mul, abs_of_nonneg hd_nonneg] at h1
    have ha : d * |c₁| * eucNorm r ≤ d * (M₁ * |t|) * eucNorm r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁_le hd_nonneg) (eucNorm_nonneg r)
    have hb : d * |c₂| * eucNorm (rayVec h₀ r z) ≤ d * (M₂ * |t|) * eucNorm (rayVec h₀ r z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₂_le hd_nonneg) (eucNorm_nonneg _)
    have hsum_eq :
        d * (M₁ * |t|) * eucNorm r + d * (M₂ * |t|) * eucNorm (rayVec h₀ r z) = M * |t| := by
      dsimp only [M]; ring
    linarith only [h1, ha, hb, hsum_eq]
  have hMlt : M * |t| < δ := by
    have hstep : M * |t| ≤ M * (δ / (M + 1)) :=
      mul_le_mul_of_nonneg_left (le_of_lt htδ) hM_nn
    have hfrac : M * (δ / (M + 1)) < δ := by
      rw [show M * (δ / (M + 1)) = M * δ / (M + 1) by ring, div_lt_iff₀ hM1_pos]
      have hmul : δ * (M + 1) = M * δ + δ := by ring
      linarith only [hmul, hδ]
    exact lt_of_le_of_lt hstep hfrac
  exact lt_of_le_of_lt hnorm_le hMlt

/-- **Theorem 5 (`ray_speed_sq`)**:
Exact squared Euclidean speed of the regularized normalized ray:
`‖γ'_ε(z)‖₂² = D·‖r‖₂²·B² / ρ(z)⁴ - D·‖r‖₂²·(D·ε)·(‖r‖₂²·(z - z*)²) / ρ(z)⁶`,
where `B² = ‖rayPerp h₀ r‖₂² + D·ε`. When `ε = 0`, this simplifies to
`‖γ'_0(z)‖₂ = √D · ‖p‖₂ · ‖r‖₂ / (‖p‖₂² + ‖r‖₂² (z - z*)²)`. -/
theorem ray_speed_sq {D : ℕ} (hD : 0 < D) (ε : ℝ)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) (z : ℝ) :
    let p := rayPerp h₀ r
    let Bsq := eucNormSq p + (D : ℝ) * ε
    let u := z - rayCenter h₀ r
    let ρ := rayDenom ε h₀ r z
    eucNormSq (rmsRayDeriv ε h₀ r z) =
      (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 -
        (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) * (eucNormSq r * u ^ 2) / ρ ^ 6 ∧
    (ε = 0 →
      eucNorm (rmsRayDeriv 0 h₀ r z) =
        Real.sqrt (D : ℝ) * eucNorm p * eucNorm r / (eucNormSq p + eucNormSq r * u ^ 2)) := by
  dsimp only
  set p := rayPerp h₀ r
  set Bsq := eucNormSq p + (D : ℝ) * ε
  set u := z - rayCenter h₀ r
  set ρ := rayDenom ε h₀ r z
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rcases centered_ray_decomposition (D := D) ε h₀ r hr z with ⟨hpr, _, _, hden⟩
  have hρsq_pos : 0 < eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε := by
    rw [hden]
    exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u))
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρsq_pos
  have hρne : ρ ≠ 0 := ne_of_gt hρpos
  have hρsq : ρ ^ 2 = Bsq + eucNormSq r * u ^ 2 := by
    dsimp only [ρ, rayDenom]
    rw [Real.sq_sqrt (le_of_lt hρsq_pos), hden]
  have hvec_smul : rmsRayDeriv ε h₀ r z =
      fun i => (Real.sqrt (D : ℝ) / ρ ^ 3) * (Bsq * r i - eucNormSq r * u * p i) := by
    funext i; unfold rmsRayDeriv; dsimp only [p, Bsq, u, ρ]; ring
  have hinner_nsq :
      eucNormSq (fun i => Bsq * r i - eucNormSq r * u * p i) =
        Bsq ^ 2 * eucNormSq r + (eucNormSq r) ^ 2 * u ^ 2 * eucNormSq p := by
    rw [eucNormSq_sub, eucNormSq_smul, eucNormSq_smul, eucDot_smul_left, eucDot_smul_right,
      eucDot_comm r p, hpr]
    ring
  have hmain : eucNormSq (rmsRayDeriv ε h₀ r z) =
      (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 -
        (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) * (eucNormSq r * u ^ 2) / ρ ^ 6 := by
    rw [hvec_smul, eucNormSq_smul, hinner_nsq, div_pow, Real.sq_sqrt (le_of_lt hDr)]
    have h6 : (ρ ^ 3) ^ 2 = ρ ^ 6 := by ring
    rw [h6]
    have hden6 : ρ ^ 6 ≠ 0 := pow_ne_zero 6 hρne
    rw [eq_sub_iff_add_eq]
    have hcomb :
        (D : ℝ) / ρ ^ 6 * (Bsq ^ 2 * eucNormSq r + eucNormSq r ^ 2 * u ^ 2 * eucNormSq p) +
          (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) * (eucNormSq r * u ^ 2) / ρ ^ 6 =
        (D : ℝ) * eucNormSq r * Bsq * ρ ^ 2 / ρ ^ 6 := by
      have hnum :
          (D : ℝ) * (Bsq ^ 2 * eucNormSq r + eucNormSq r ^ 2 * u ^ 2 * eucNormSq p) +
            (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) * (eucNormSq r * u ^ 2) =
          (D : ℝ) * eucNormSq r * Bsq * ρ ^ 2 := by
        rw [hρsq]; dsimp only [Bsq]; ring
      rw [show (D : ℝ) / ρ ^ 6 * (Bsq ^ 2 * eucNormSq r + eucNormSq r ^ 2 * u ^ 2 * eucNormSq p) =
          (D : ℝ) * (Bsq ^ 2 * eucNormSq r + eucNormSq r ^ 2 * u ^ 2 * eucNormSq p) / ρ ^ 6 by ring,
        ← add_div, hnum]
    rw [hcomb, div_eq_iff hden6]
    have h4 : (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 * ρ ^ 6 =
        (D : ℝ) * eucNormSq r * Bsq * ρ ^ 2 := by
      calc (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 * ρ ^ 6
          = ((D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 * ρ ^ 4) * ρ ^ 2 := by ring
        _ = (D : ℝ) * eucNormSq r * Bsq * ρ ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero 4 hρne)]
    exact h4.symm
  have hzero : ε = 0 →
      eucNorm (rmsRayDeriv 0 h₀ r z) =
        Real.sqrt (D : ℝ) * eucNorm p * eucNorm r / (eucNormSq p + eucNormSq r * u ^ 2) := by
    intro hε0
    subst hε0
    have hB0 : Bsq = eucNormSq p := by dsimp only [Bsq]; ring
    have hsq0 : eucNormSq (rmsRayDeriv 0 h₀ r z) =
        (Real.sqrt (D : ℝ) * eucNorm p * eucNorm r / (eucNormSq p + eucNormSq r * u ^ 2)) ^ 2 := by
      rw [hmain, hB0]
      have hterm0 : (D : ℝ) * eucNormSq r * ((D : ℝ) * 0) * (eucNormSq r * u ^ 2) / ρ ^ 6 = 0 := by
        ring
      rw [hterm0, sub_zero, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (le_of_lt hDr), eucNorm_sq p, eucNorm_sq r]
      have hρ4 : ρ ^ 4 = (eucNormSq p + eucNormSq r * u ^ 2) ^ 2 := by
        calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
          _ = (eucNormSq p + eucNormSq r * u ^ 2) ^ 2 := by rw [hρsq, hB0]
      rw [hρ4]
      ring
    have hrhs_nn : 0 ≤ Real.sqrt (D : ℝ) * eucNorm p * eucNorm r /
        (eucNormSq p + eucNormSq r * u ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eucNorm_nonneg p)) (eucNorm_nonneg r))
        (by linarith [eucNormSq_nonneg p, mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u)])
    change Real.sqrt (eucNormSq (rmsRayDeriv 0 h₀ r z)) = _
    rw [hsq0, Real.sqrt_sq hrhs_nn]
  exact ⟨hmain, hzero⟩

/-- **Theorem 6 (`ray_speed_le_envelope`)**:
For all `ε ≥ 0`, `‖γ'_ε(z)‖₂ ≤ √D · ‖r‖₂ · B / (B² + ‖r‖₂² (z - z*)²)` with `B = √(‖p‖₂² + D·ε)`.
Exact equality holds whenever `ε = 0` or `z = z*`. -/
theorem ray_speed_le_envelope {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) (z : ℝ) :
    let Bsq := eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε
    let u := z - rayCenter h₀ r
    eucNorm (rmsRayDeriv ε h₀ r z) ≤
      Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2) ∧
    ((ε = 0 ∨ z = rayCenter h₀ r) →
      eucNorm (rmsRayDeriv ε h₀ r z) =
        Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2)) := by
  dsimp only
  set p := rayPerp h₀ r
  set Bsq := eucNormSq p + (D : ℝ) * ε
  set u := z - rayCenter h₀ r
  set ρ := rayDenom ε h₀ r z
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hden := rayDenom_sq_centered ε h₀ r hr z
  have hρsq_pos : 0 < eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε := by
    rw [hden]
    exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u))
  have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρsq_pos
  have hρsq : ρ ^ 2 = Bsq + eucNormSq r * u ^ 2 := by
    dsimp only [ρ, rayDenom]
    rw [Real.sq_sqrt (le_of_lt hρsq_pos), hden]
  have hspeed := (ray_speed_sq hD ε h₀ r hr hB z).1
  have henv_nn : 0 ≤ Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eucNorm_nonneg r)) (Real.sqrt_nonneg _))
      (by linarith [hB, mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u)])
  have henv_sq :
      (Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2)) ^ 2 =
        (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hDr), eucNorm_sq r,
      Real.sq_sqrt (le_of_lt hB)]
    have h4 : ρ ^ 4 = (Bsq + eucNormSq r * u ^ 2) ^ 2 := by rw [← hρsq]; ring
    rw [h4]
  have hcorr_nn :
      0 ≤ (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) * (eucNormSq r * u ^ 2) / ρ ^ 6 :=
    div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hDr) (eucNormSq_nonneg r))
        (mul_nonneg (le_of_lt hDr) hε)) (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u)))
      (pow_nonneg (le_of_lt hρpos) 6)
  have hle : eucNorm (rmsRayDeriv ε h₀ r z) ≤
      Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2) := by
    unfold eucNorm
    have hsq_le : eucNormSq (rmsRayDeriv ε h₀ r z) ≤
        (Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2)) ^ 2 := by
      rw [hspeed, henv_sq]
      linarith
    calc Real.sqrt (eucNormSq (rmsRayDeriv ε h₀ r z))
        ≤ Real.sqrt ((Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq /
            (Bsq + eucNormSq r * u ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2) :=
          Real.sqrt_sq henv_nn
  have heq : (ε = 0 ∨ z = rayCenter h₀ r) →
      eucNorm (rmsRayDeriv ε h₀ r z) =
        Real.sqrt (D : ℝ) * eucNorm r * Real.sqrt Bsq / (Bsq + eucNormSq r * u ^ 2) := by
    intro hcase
    have hcorr0 : (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) * (eucNormSq r * u ^ 2) / ρ ^ 6 = 0 := by
      rcases hcase with hε0 | hz0
      · rw [hε0]; ring
      · have hu0 : u = 0 := sub_eq_zero.mpr hz0
        rw [hu0]; ring
    change Real.sqrt (eucNormSq (rmsRayDeriv ε h₀ r z)) = _
    rw [hspeed, hcorr0, sub_zero, ← henv_sq, Real.sqrt_sq henv_nn]
  exact ⟨hle, heq⟩

/-! ## Section 2: Lagrange Two-Point Product Law, Sharpness & Missing-Square Counterexample -/

/-- **Theorem 7 (`lagrange_two_point`)**:
Exact algebraic identity driving the universal non-orthogonal two-point sensitivity product bound. -/
theorem lagrange_two_point (B b u₁ u₂ : ℝ) :
    (B ^ 2 + b ^ 2 * u₁ ^ 2) * (B ^ 2 + b ^ 2 * u₂ ^ 2) -
      B ^ 2 * b ^ 2 * (u₁ - u₂) ^ 2 =
    (B ^ 2 + b ^ 2 * u₁ * u₂) ^ 2 := by
  ring

/-- **Theorem 8 (`ray_speed_product`)**:
Universal two-point geometric speed product bound for ANY `h₀, r ∈ ℝ^D` (`r ≠ 0`, orthogonal
or non-orthogonal), ANY `ε ≥ 0` (`B² > 0`), and ANY `z₁ ≠ z₂`:
`‖γ'_ε(z₁)‖₂ · ‖γ'_ε(z₂)‖₂ ≤ D / (z₁ - z₂)²`. -/
theorem ray_speed_product {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    (z₁ z₂ : ℝ) (hne : z₁ ≠ z₂) :
    eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂) ≤
      (D : ℝ) / (z₁ - z₂) ^ 2 := by
  set Bsq := eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set b := eucNorm r
  set u₁ := z₁ - rayCenter h₀ r
  set u₂ := z₂ - rayCenter h₀ r
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  have h1 := (ray_speed_le_envelope hD ε hε h₀ r hr hB z₁).1
  have h2 := (ray_speed_le_envelope hD ε hε h₀ r hr hB z₂).1
  have hden1 : 0 < Bsq + eucNormSq r * u₁ ^ 2 :=
    add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₁))
  have hden2 : 0 < Bsq + eucNormSq r * u₂ ^ 2 :=
    add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₂))
  have hprod_le :
      eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂) ≤
        (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
          (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) :=
    mul_le_mul h1 h2 (eucNorm_nonneg _)
      (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (eucNorm_nonneg r))
        (Real.sqrt_nonneg _)) (le_of_lt hden1))
  have hnum_eq :
      (Real.sqrt (D : ℝ) * b * B) * (Real.sqrt (D : ℝ) * b * B) = (D : ℝ) * (B ^ 2 * b ^ 2) := by
    have hDsq : Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ) = (D : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hDr)
    calc (Real.sqrt (D : ℝ) * b * B) * (Real.sqrt (D : ℝ) * b * B)
        = (Real.sqrt (D : ℝ) * Real.sqrt (D : ℝ)) * (B ^ 2 * b ^ 2) := by ring
      _ = (D : ℝ) * (B ^ 2 * b ^ 2) := by rw [hDsq]
  have hudiff : u₁ - u₂ = z₁ - z₂ := by dsimp only [u₁, u₂]; ring
  have hlag : B ^ 2 * b ^ 2 * (z₁ - z₂) ^ 2 ≤
      (Bsq + eucNormSq r * u₁ ^ 2) * (Bsq + eucNormSq r * u₂ ^ 2) := by
    rw [← hBsq, ← hbsq, ← hudiff]
    linarith [lagrange_two_point B b u₁ u₂, sq_nonneg (B ^ 2 + b ^ 2 * u₁ * u₂)]
  have hdz : 0 < (z₁ - z₂) ^ 2 := sq_pos_ne (sub_ne_zero.mpr hne)
  have hfrac_le :
      (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
        (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) ≤
      (D : ℝ) / (z₁ - z₂) ^ 2 := by
    rw [div_mul_div_comm, hnum_eq, div_le_div_iff₀ (mul_pos hden1 hden2) hdz, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlag (le_of_lt hDr)
  exact le_trans hprod_le hfrac_le

/-- **Theorem 9 (`ray_speed_product_eq_iff`)**:
Sharpness of the two-point product bound:
1. For `ε = 0` and `p ≠ 0`, equality `‖γ'_0(z₁)‖₂ · ‖γ'_0(z₂)‖₂ = D / (z₁ - z₂)²` holds
   **if and only if** `‖p‖₂² + ‖r‖₂² (z₁ - z*)(z₂ - z*) = 0` (forcing `z*` strictly between
   `z₁` and `z₂`).
2. For `ε > 0` (`r ≠ 0`, `z₁ ≠ z₂`), the product inequality is **strict**. -/
theorem ray_speed_product_eq_iff {D : ℕ} (hD : 0 < D) (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (z₁ z₂ : ℝ) (hne : z₁ ≠ z₂) :
    (rayPerp h₀ r ≠ 0 →
      (eucNorm (rmsRayDeriv 0 h₀ r z₁) * eucNorm (rmsRayDeriv 0 h₀ r z₂) =
          (D : ℝ) / (z₁ - z₂) ^ 2 ↔
        eucNormSq (rayPerp h₀ r) + eucNormSq r * (z₁ - rayCenter h₀ r) * (z₂ - rayCenter h₀ r) = 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂) <
        (D : ℝ) / (z₁ - z₂) ^ 2) := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hrpos : 0 < eucNormSq r := eucNormSq_pos_of_ne_zero hr
  have hdz : 0 < (z₁ - z₂) ^ 2 := sq_pos_ne (sub_ne_zero.mpr hne)
  set p := rayPerp h₀ r
  set u₁ := z₁ - rayCenter h₀ r
  set u₂ := z₂ - rayCenter h₀ r
  have hudiff : u₁ - u₂ = z₁ - z₂ := by dsimp only [u₁, u₂]; ring
  constructor
  · intro hp
    have hApos : 0 < eucNormSq p := eucNormSq_pos_of_ne_zero hp
    have hB0 : 0 < eucNormSq p + (D : ℝ) * 0 := by linarith
    have hs1 := (ray_speed_sq hD 0 h₀ r hr hB0 z₁).2 rfl
    have hs2 := (ray_speed_sq hD 0 h₀ r hr hB0 z₂).2 rfl
    have hd1 : 0 < eucNormSq p + eucNormSq r * u₁ ^ 2 :=
      add_pos_of_pos_of_nonneg hApos (mul_nonneg (le_of_lt hrpos) (sq_nonneg u₁))
    have hd2 : 0 < eucNormSq p + eucNormSq r * u₂ ^ 2 :=
      add_pos_of_pos_of_nonneg hApos (mul_nonneg (le_of_lt hrpos) (sq_nonneg u₂))
    rw [hs1, hs2, div_mul_div_comm]
    have hnum :
        (Real.sqrt (D : ℝ) * eucNorm p * eucNorm r) *
          (Real.sqrt (D : ℝ) * eucNorm p * eucNorm r) =
        (D : ℝ) * (eucNormSq p * eucNormSq r) := by
      calc (Real.sqrt (D : ℝ) * eucNorm p * eucNorm r) *
            (Real.sqrt (D : ℝ) * eucNorm p * eucNorm r)
          = (Real.sqrt (D : ℝ) ^ 2) * (eucNorm p ^ 2 * eucNorm r ^ 2) := by ring
        _ = (D : ℝ) * (eucNormSq p * eucNormSq r) := by
            rw [Real.sq_sqrt (le_of_lt hDr), eucNorm_sq p, eucNorm_sq r]
    rw [hnum, div_eq_div_iff (ne_of_gt (mul_pos hd1 hd2)) (ne_of_gt hdz)]
    have hlag : (eucNormSq p + eucNormSq r * u₁ ^ 2) * (eucNormSq p + eucNormSq r * u₂ ^ 2) -
        eucNormSq p * eucNormSq r * (z₁ - z₂) ^ 2 =
        (eucNormSq p + eucNormSq r * u₁ * u₂) ^ 2 := by
      have := lagrange_two_point (eucNorm p) (eucNorm r) u₁ u₂
      rw [eucNorm_sq p, eucNorm_sq r, hudiff] at this
      exact this
    constructor
    · intro heq
      have hsq0 : (eucNormSq p + eucNormSq r * u₁ * u₂) ^ 2 = 0 := by
        have hDcancel : (D : ℝ) * ((eucNormSq p + eucNormSq r * u₁ * u₂) ^ 2) = 0 := by
          calc (D : ℝ) * ((eucNormSq p + eucNormSq r * u₁ * u₂) ^ 2)
              = (D : ℝ) * ((eucNormSq p + eucNormSq r * u₁ ^ 2) * (eucNormSq p + eucNormSq r * u₂ ^ 2) -
                  eucNormSq p * eucNormSq r * (z₁ - z₂) ^ 2) := by rw [← hlag]
            _ = (D : ℝ) * ((eucNormSq p + eucNormSq r * u₁ ^ 2) * (eucNormSq p + eucNormSq r * u₂ ^ 2)) -
                  (D : ℝ) * (eucNormSq p * eucNormSq r) * (z₁ - z₂) ^ 2 := by ring
            _ = 0 := by linarith [heq]
        exact (mul_eq_zero.mp hDcancel).resolve_left (ne_of_gt hDr)
      exact sq_eq_zero_iff.mp hsq0
    · intro hzero
      have hsq0 : (eucNormSq p + eucNormSq r * u₁ * u₂) ^ 2 = 0 := by rw [hzero]; ring
      rw [hsq0] at hlag
      have heq' : eucNormSq p * eucNormSq r * (z₁ - z₂) ^ 2 =
          (eucNormSq p + eucNormSq r * u₁ ^ 2) * (eucNormSq p + eucNormSq r * u₂ ^ 2) := by linarith
      calc (D : ℝ) * (eucNormSq p * eucNormSq r) * (z₁ - z₂) ^ 2
          = (D : ℝ) * (eucNormSq p * eucNormSq r * (z₁ - z₂) ^ 2) := by ring
        _ = (D : ℝ) * ((eucNormSq p + eucNormSq r * u₁ ^ 2) * (eucNormSq p + eucNormSq r * u₂ ^ 2)) := by
            rw [heq']
  · intro ε hε
    set Bsq := eucNormSq p + (D : ℝ) * ε
    set B := Real.sqrt Bsq
    set b := eucNorm r
    have hB : 0 < Bsq := add_pos_of_nonneg_of_pos (eucNormSq_nonneg p) (mul_pos hDr hε)
    have hBpos : 0 < B := Real.sqrt_pos.mpr hB
    have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
    have h1 := (ray_speed_le_envelope hD ε (le_of_lt hε) h₀ r hr hB z₁).1
    have h2 := (ray_speed_le_envelope hD ε (le_of_lt hε) h₀ r hr hB z₂).1
    have hden1 : 0 < Bsq + eucNormSq r * u₁ ^ 2 :=
      add_pos_of_pos_of_nonneg hB (mul_nonneg (le_of_lt hrpos) (sq_nonneg u₁))
    have hden2 : 0 < Bsq + eucNormSq r * u₂ ^ 2 :=
      add_pos_of_pos_of_nonneg hB (mul_nonneg (le_of_lt hrpos) (sq_nonneg u₂))
    have hstrict_at : ∀ z : ℝ, z - rayCenter h₀ r ≠ 0 →
        eucNorm (rmsRayDeriv ε h₀ r z) <
          Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2) := by
      intro z hzu
      have hsp := (ray_speed_sq hD ε h₀ r hr hB z).1
      set ρ := rayDenom ε h₀ r z
      have hden_z := rayDenom_sq_centered ε h₀ r hr z
      have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by
        rw [hden_z]; exact add_pos_of_pos_of_nonneg hB (mul_nonneg (le_of_lt hrpos) (sq_nonneg _)))
      have hρsq : ρ ^ 2 = Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2 := by
        dsimp only [ρ, rayDenom]
        rw [Real.sq_sqrt (by rw [hden_z]; exact le_of_lt (add_pos_of_pos_of_nonneg hB
          (mul_nonneg (le_of_lt hrpos) (sq_nonneg _)))), hden_z]
      have hcorr_pos :
          0 < (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) *
            (eucNormSq r * (z - rayCenter h₀ r) ^ 2) / ρ ^ 6 :=
        div_pos (mul_pos (mul_pos (mul_pos hDr hrpos) (mul_pos hDr hε))
          (mul_pos hrpos (sq_pos_ne hzu))) (pow_pos hρpos 6)
      have henv_pos :
          0 < Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2) :=
        div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hDr) hbpos) hBpos)
          (add_pos_of_pos_of_nonneg hB (mul_nonneg (le_of_lt hrpos) (sq_nonneg _)))
      have henv_sq :
          (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2)) ^ 2 =
            (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hDr), eucNorm_sq r,
          Real.sq_sqrt (le_of_lt hB)]
        have h4 : ρ ^ 4 = (Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2) ^ 2 := by
          rw [← hρsq]; ring
        rw [h4]
      have hsq_lt : eucNormSq (rmsRayDeriv ε h₀ r z) <
          (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2)) ^ 2 := by
        rw [hsp, henv_sq]; linarith
      unfold eucNorm
      calc Real.sqrt (eucNormSq (rmsRayDeriv ε h₀ r z))
          < Real.sqrt ((Real.sqrt (D : ℝ) * b * B /
              (Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2)) ^ 2) :=
            sqrt_lt_sqrt_of_lt (eucNormSq_nonneg _) hsq_lt
        _ = Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2) :=
            Real.sqrt_sq (le_of_lt henv_pos)
    have hsp_pos : ∀ z : ℝ, 0 < eucNorm (rmsRayDeriv ε h₀ r z) := by
      intro z
      have hsp := (ray_speed_sq hD ε h₀ r hr hB z).1
      set ρ := rayDenom ε h₀ r z
      have hden_z := rayDenom_sq_centered ε h₀ r hr z
      have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by
        rw [hden_z]; exact add_pos_of_pos_of_nonneg hB (mul_nonneg (le_of_lt hrpos) (sq_nonneg _)))
      have hρsq : ρ ^ 2 = Bsq + eucNormSq r * (z - rayCenter h₀ r) ^ 2 := by
        dsimp only [ρ, rayDenom]
        rw [Real.sq_sqrt (by rw [hden_z]; exact le_of_lt (add_pos_of_pos_of_nonneg hB
          (mul_nonneg (le_of_lt hrpos) (sq_nonneg _)))), hden_z]
      have hnsq_pos : 0 < eucNormSq (rmsRayDeriv ε h₀ r z) := by
        rw [hsp]
        have heq_sub :
            (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 -
              (D : ℝ) * eucNormSq r * ((D : ℝ) * ε) *
                (eucNormSq r * (z - rayCenter h₀ r) ^ 2) / ρ ^ 6 =
            (D : ℝ) * eucNormSq r * (Bsq ^ 2 + eucNormSq p * (eucNormSq r * (z - rayCenter h₀ r) ^ 2)) /
              ρ ^ 6 := by
          rw [eq_div_iff (pow_ne_zero 6 (ne_of_gt hρpos)), sub_mul]
          have h4 : (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 * ρ ^ 6 =
              (D : ℝ) * eucNormSq r * Bsq * ρ ^ 2 := by
            calc (D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 * ρ ^ 6
                = ((D : ℝ) * eucNormSq r * Bsq / ρ ^ 4 * ρ ^ 4) * ρ ^ 2 := by ring
              _ = (D : ℝ) * eucNormSq r * Bsq * ρ ^ 2 := by
                  rw [div_mul_cancel₀ _ (pow_ne_zero 4 (ne_of_gt hρpos))]
          rw [h4, div_mul_cancel₀ _ (pow_ne_zero 6 (ne_of_gt hρpos)), hρsq]
          dsimp only [Bsq]; ring
        rw [heq_sub]
        exact div_pos
          (mul_pos (mul_pos hDr hrpos)
            (add_pos_of_pos_of_nonneg (sq_pos_ne (ne_of_gt hB))
              (mul_nonneg (eucNormSq_nonneg p) (mul_nonneg (le_of_lt hrpos) (sq_nonneg _)))))
          (pow_pos hρpos 6)
      exact Real.sqrt_pos.mpr hnsq_pos
    have henv_prod_le :
        (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
          (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) ≤
        (D : ℝ) / (z₁ - z₂) ^ 2 := by
      have hnum_eq :
          (Real.sqrt (D : ℝ) * b * B) * (Real.sqrt (D : ℝ) * b * B) =
            (D : ℝ) * (B ^ 2 * b ^ 2) := by
        calc (Real.sqrt (D : ℝ) * b * B) * (Real.sqrt (D : ℝ) * b * B)
            = (Real.sqrt (D : ℝ) ^ 2) * (B ^ 2 * b ^ 2) := by ring
          _ = (D : ℝ) * (B ^ 2 * b ^ 2) := by rw [Real.sq_sqrt (le_of_lt hDr)]
      have hlag : B ^ 2 * b ^ 2 * (z₁ - z₂) ^ 2 ≤
          (Bsq + eucNormSq r * u₁ ^ 2) * (Bsq + eucNormSq r * u₂ ^ 2) := by
        have hlag_eq := lagrange_two_point B b u₁ u₂
        have hBsq' : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
        have hbsq' : b ^ 2 = eucNormSq r := eucNorm_sq r
        rw [← hBsq', ← hbsq', ← hudiff]
        linarith [hlag_eq, sq_nonneg (B ^ 2 + b ^ 2 * u₁ * u₂)]
      rw [div_mul_div_comm, hnum_eq, div_le_div_iff₀ (mul_pos hden1 hden2) hdz, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlag (le_of_lt hDr)
    by_cases hu1 : u₁ = 0
    · have hu2 : u₂ ≠ 0 := by
        intro h0
        apply hne
        dsimp only [u₁, u₂] at hu1 h0
        linarith
      have h2lt := hstrict_at z₂ hu2
      have h1pos : 0 < eucNorm (rmsRayDeriv ε h₀ r z₁) := hsp_pos z₁
      have henv2_pos : 0 < Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2) :=
        div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hDr) hbpos) hBpos) hden2
      have hmul_lt :
          eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂) <
            (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
              (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) := by
        have step1 : eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂) <
            eucNorm (rmsRayDeriv ε h₀ r z₁) *
              (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) :=
          mul_lt_mul_of_pos_left h2lt h1pos
        have step2 :
            eucNorm (rmsRayDeriv ε h₀ r z₁) *
                (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) ≤
              (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
                (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt henv2_pos)
        exact lt_of_lt_of_le step1 step2
      exact lt_of_lt_of_le hmul_lt henv_prod_le
    · have h1lt := hstrict_at z₁ hu1
      have h2pos : 0 < eucNorm (rmsRayDeriv ε h₀ r z₂) := hsp_pos z₂
      have henv1_pos : 0 < Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2) :=
        div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hDr) hbpos) hBpos) hden1
      have hmul_lt :
          eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂) <
            (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
              (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) := by
        have step1 : eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂) <
            (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
              eucNorm (rmsRayDeriv ε h₀ r z₂) :=
          mul_lt_mul_of_pos_right h1lt h2pos
        have step2 :
            (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
                eucNorm (rmsRayDeriv ε h₀ r z₂) ≤
              (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₁ ^ 2)) *
                (Real.sqrt (D : ℝ) * b * B / (Bsq + eucNormSq r * u₂ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt henv1_pos)
        exact lt_of_lt_of_le step1 step2
      exact lt_of_lt_of_le hmul_lt henv_prod_le

private lemma sensitivity_le_lip_mul_speed {D : ℕ} (ε : ℝ)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    (f : (Fin D → ℝ) → ℝ) (L : ℝ) (hf : IsLipschitzReadout f L)
    (z Λ : ℝ) (hsens : HasSensitivityAtLeast (rmsRay ε h₀ r) f z Λ) :
    Λ ≤ L * eucNorm (rmsRayDeriv ε h₀ r z) := by
  by_contra hgt
  have hlt : L * eucNorm (rmsRayDeriv ε h₀ r z) < Λ := lt_of_not_ge hgt
  set gap : ℝ := Λ - L * eucNorm (rmsRayDeriv ε h₀ r z)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hL0 : 0 ≤ L := hf.1
  set δ : ℝ := gap / (2 * (L + 1))
  have hδ : 0 < δ := div_pos hgap (by linarith)
  obtain ⟨η, hη, hlim⟩ := ray_difference_quotient_tendsto ε h₀ r hr hB z δ hδ
  obtain ⟨t, htne, htlt, hquot⟩ := hsens (gap / 2) (by linarith) η hη
  have hdiff_lt := hlim t htne htlt
  set dq : Fin D → ℝ := fun i => (rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) / t
  have hdq_norm : eucNorm dq = eucNorm (fun i => rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) / |t| := by
    have hsmul : dq = fun i => t⁻¹ * (rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) := by
      funext i; dsimp only [dq]; rw [div_eq_mul_inv]; ring
    rw [hsmul, eucNorm_smul, abs_inv, div_eq_mul_inv]
    ring
  have hdq_le : eucNorm dq < eucNorm (rmsRayDeriv ε h₀ r z) + δ := by
    have htri := eucNorm_le_add_sub dq (rmsRayDeriv ε h₀ r z)
    have hdiff_eq : eucNorm (fun i => dq i - rmsRayDeriv ε h₀ r z i) < δ := hdiff_lt
    linarith
  have hf_le : |f (rmsRay ε h₀ r (z + t)) - f (rmsRay ε h₀ r z)| / |t| ≤ L * eucNorm dq := by
    have htpos : 0 < |t| := abs_pos.mpr htne
    have hlip := hf.2 (rmsRay ε h₀ r (z + t)) (rmsRay ε h₀ r z)
    rw [hdq_norm, div_le_iff₀ htpos]
    have hrhs : L * (eucNorm (fun i => rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) / |t|) * |t| =
        L * eucNorm (fun i => rmsRay ε h₀ r (z + t) i - rmsRay ε h₀ r z i) := by
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt htpos)]
    rw [hrhs]
    exact hlip
  have hLδ : L * δ < gap / 2 := by
    dsimp only [δ]
    rw [show L * (gap / (2 * (L + 1))) = L * gap / (2 * (L + 1)) by ring,
      div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hupper : |f (rmsRay ε h₀ r (z + t)) - f (rmsRay ε h₀ r z)| / |t| < Λ - gap / 2 := by
    have hstep : L * eucNorm dq ≤ L * (eucNorm (rmsRayDeriv ε h₀ r z) + δ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hdq_le) hL0
    dsimp only [gap] at hLδ ⊢
    linarith
  linarith

/-- **Theorem 10 (`readout_sensitivity_product`)**:
For ANY `L`-Lipschitz frozen readout `f` (differentiable or not), ANY affine ray `h₀ + z r`
(`r ≠ 0`, orthogonal or non-orthogonal), ANY `ε ≥ 0` (`B² > 0`), and ANY two points `z₁ ≠ z₂`:
if `f ∘ γ_ε` has upper-Dini sensitivity `≥ Λ₁ ≥ 0` at `z₁` and `≥ Λ₂ ≥ 0` at `z₂`, then
`Λ₁ · Λ₂ ≤ D · L² / (z₁ - z₂)²`. -/
theorem readout_sensitivity_product {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    (f : (Fin D → ℝ) → ℝ) (L : ℝ) (hf : IsLipschitzReadout f L)
    (z₁ z₂ Λ₁ Λ₂ : ℝ) (hne : z₁ ≠ z₂) (hΛ₂ : 0 ≤ Λ₂)
    (hs₁ : HasSensitivityAtLeast (rmsRay ε h₀ r) f z₁ Λ₁)
    (hs₂ : HasSensitivityAtLeast (rmsRay ε h₀ r) f z₂ Λ₂) :
    Λ₁ * Λ₂ ≤ (D : ℝ) * L ^ 2 / (z₁ - z₂) ^ 2 := by
  have hb₁ := sensitivity_le_lip_mul_speed ε h₀ r hr hB f L hf z₁ Λ₁ hs₁
  have hb₂ := sensitivity_le_lip_mul_speed ε h₀ r hr hB f L hf z₂ Λ₂ hs₂
  have hprod := ray_speed_product hD ε hε h₀ r hr hB z₁ z₂ hne
  have hL0 : 0 ≤ L := hf.1
  have h1 : Λ₁ * Λ₂ ≤
      (L * eucNorm (rmsRayDeriv ε h₀ r z₁)) * (L * eucNorm (rmsRayDeriv ε h₀ r z₂)) :=
    mul_le_mul hb₁ hb₂ hΛ₂ (mul_nonneg hL0 (eucNorm_nonneg _))
  have h2 :
      (L * eucNorm (rmsRayDeriv ε h₀ r z₁)) * (L * eucNorm (rmsRayDeriv ε h₀ r z₂)) =
        L ^ 2 * (eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂)) := by
    ring
  have h3 : L ^ 2 * (eucNorm (rmsRayDeriv ε h₀ r z₁) * eucNorm (rmsRayDeriv ε h₀ r z₂)) ≤
      L ^ 2 * ((D : ℝ) / (z₁ - z₂) ^ 2) :=
    mul_le_mul_of_nonneg_left hprod (sq_nonneg L)
  have h4 : L ^ 2 * ((D : ℝ) / (z₁ - z₂) ^ 2) = (D : ℝ) * L ^ 2 / (z₁ - z₂) ^ 2 := by ring
  linarith

/-- **Theorem 11 (`center_leverage_tradeoff`)**:
Leverage–dynamic-range tradeoff:
1. Achieving sensitivity `≥ Λ > 0` at ANY point `z₀` forces `‖r‖₂ / B ≥ Λ / (√D · L)` and bounds
   sensitivity `Λ'` at every `z` with `|z - z₀| ≥ δ > 0` by `D · L² / (Λ · δ²)`.
2. Relative to the geometric center `z*`, at every `z` with `|z - z*| ≥ δ > 0`:
   - universal ceiling `Λ' ≤ √D · L / (2 · δ)` (independent of `Λ`);
   - sharper centered bound `Λ' ≤ Λ / (1 + k₀² · δ²)` whenever `k₀ · δ ≥ 1`, where
     `k₀ = Λ / (√D · L)`. -/
theorem center_leverage_tradeoff {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    (f : (Fin D → ℝ) → ℝ) (L : ℝ) (hL : 0 < L) (hf : IsLipschitzReadout f L)
    (z₀ Λ : ℝ) (hΛ : 0 < Λ)
    (hs₀ : HasSensitivityAtLeast (rmsRay ε h₀ r) f z₀ Λ) :
    let B := Real.sqrt (eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    let k₀ := Λ / (Real.sqrt (D : ℝ) * L)
    k₀ ≤ eucNorm r / B ∧
    (∀ z δ Λ' : ℝ, 0 < δ → 0 ≤ Λ' → δ ≤ |z - z₀| →
      HasSensitivityAtLeast (rmsRay ε h₀ r) f z Λ' →
      Λ' ≤ (D : ℝ) * L ^ 2 / (Λ * δ ^ 2)) ∧
    (∀ z δ Λ' : ℝ, 0 < δ → δ ≤ |z - rayCenter h₀ r| →
      HasSensitivityAtLeast (rmsRay ε h₀ r) f z Λ' →
      Λ' ≤ Real.sqrt (D : ℝ) * L / (2 * δ) ∧
      (1 ≤ k₀ * δ → Λ' ≤ Λ / (1 + k₀ ^ 2 * δ ^ 2))) := by
  dsimp only
  set Bsq := eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set b := eucNorm r
  set d := Real.sqrt (D : ℝ)
  set k₀ := Λ / (d * L)
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdpos : 0 < d := Real.sqrt_pos.mpr hDr
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB
  have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  have hk₀_le : k₀ ≤ b / B := by
    have h1 := sensitivity_le_lip_mul_speed ε h₀ r hr hB f L hf z₀ Λ hs₀
    have h2 := (ray_speed_le_envelope hD ε hε h₀ r hr hB z₀).1
    have hden_ge : Bsq ≤ Bsq + eucNormSq r * (z₀ - rayCenter h₀ r) ^ 2 := by
      linarith [mul_nonneg (eucNormSq_nonneg r) (sq_nonneg (z₀ - rayCenter h₀ r))]
    have hden_pos : 0 < Bsq + eucNormSq r * (z₀ - rayCenter h₀ r) ^ 2 := lt_of_lt_of_le hB hden_ge
    have hpeak : d * b * B / (Bsq + eucNormSq r * (z₀ - rayCenter h₀ r) ^ 2) ≤ d * b / B := by
      rw [div_le_div_iff₀ hden_pos hBpos]
      have hnum : d * b * B * B = d * b * Bsq := by rw [← hBsq]; ring
      rw [hnum]
      exact mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (le_of_lt hdpos) (le_of_lt hbpos))
    have hΛ_le : Λ ≤ L * (d * b / B) :=
      le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hpeak) (le_of_lt hL))
    dsimp only [k₀]
    rw [div_le_div_iff₀ (mul_pos hdpos hL) hBpos]
    have hstep : Λ * B ≤ L * (d * b / B) * B := mul_le_mul_of_nonneg_right hΛ_le (le_of_lt hBpos)
    have hrhs : L * (d * b / B) * B = b * (d * L) := by
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hBpos)]; ring
    linarith
  refine ⟨hk₀_le, ?_, ?_⟩
  · intro z δ Λ' hδ hΛ' hdist hs'
    have hne : z₀ ≠ z := by
      intro heq
      rw [heq, sub_self, abs_zero] at hdist
      linarith
    have hprod := readout_sensitivity_product hD ε hε h₀ r hr hB f L hf z₀ z Λ Λ' hne
      hΛ' hs₀ hs'
    have hsq_ge : δ ^ 2 ≤ (z₀ - z) ^ 2 := by
      have h1 : δ ^ 2 ≤ |z - z₀| ^ 2 := pow_le_pow_left₀ (le_of_lt hδ) hdist 2
      rw [sq_abs] at h1
      have h2 : (z - z₀) ^ 2 = (z₀ - z) ^ 2 := by ring
      linarith
    have hfrac_le : (D : ℝ) * L ^ 2 / (z₀ - z) ^ 2 ≤ (D : ℝ) * L ^ 2 / δ ^ 2 := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (sq_pos_ne (ne_of_gt hδ)) hsq_ge)
        (sq_pos_ne (ne_of_gt hδ))]
      exact mul_le_mul_of_nonneg_left hsq_ge (mul_nonneg (le_of_lt hDr) (sq_nonneg L))
    have hΛprod : Λ * Λ' ≤ (D : ℝ) * L ^ 2 / δ ^ 2 := le_trans hprod hfrac_le
    rw [le_div_iff₀ (mul_pos hΛ (sq_pos_ne (ne_of_gt hδ)))]
    have hmul := mul_le_mul_of_nonneg_right hΛprod (sq_nonneg δ)
    rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_ne (ne_of_gt hδ)))] at hmul
    linarith
  · intro z δ Λ' hδ hdist hs'
    set u := z - rayCenter h₀ r
    have h1 := sensitivity_le_lip_mul_speed ε h₀ r hr hB f L hf z Λ' hs'
    have h2 := (ray_speed_le_envelope hD ε hε h₀ r hr hB z).1
    have hden_pos : 0 < Bsq + eucNormSq r * u ^ 2 :=
      add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u))
    have hu2_ge : δ ^ 2 ≤ u ^ 2 := by
      have := pow_le_pow_left₀ (le_of_lt hδ) hdist 2
      rwa [sq_abs] at this
    have hamgm : 2 * B * b * δ ≤ Bsq + eucNormSq r * u ^ 2 := by
      have hsq : 0 ≤ (B - b * |u|) ^ 2 := sq_nonneg _
      have h1' : 2 * B * b * |u| ≤ B ^ 2 + b ^ 2 * |u| ^ 2 := by nlinarith
      rw [hBsq, hbsq, sq_abs] at h1'
      have h2' : 2 * B * b * δ ≤ 2 * B * b * |u| :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      linarith
    have hceil : Λ' ≤ d * L / (2 * δ) := by
      have hstep : d * b * B / (Bsq + eucNormSq r * u ^ 2) ≤ d / (2 * δ) := by
        rw [div_le_div_iff₀ hden_pos (by linarith)]
        have : d * b * B * (2 * δ) = d * (2 * B * b * δ) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hamgm (le_of_lt hdpos)
      have hmul := le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hstep) (le_of_lt hL))
      have hrew : L * (d / (2 * δ)) = d * L / (2 * δ) := by ring
      linarith
    have hsharp : 1 ≤ k₀ * δ → Λ' ≤ Λ / (1 + k₀ ^ 2 * δ ^ 2) := by
      intro hkδ
      set k : ℝ := b / B
      have hk_pos : 0 < k := div_pos hbpos hBpos
      have hk0_pos : 0 < k₀ := div_pos hΛ (mul_pos hdpos hL)
      have hden_k : Bsq + eucNormSq r * u ^ 2 = Bsq * (1 + k ^ 2 * u ^ 2) := by
        dsimp only [k]
        rw [div_pow, hBsq, hbsq]
        have hBne : Bsq ≠ 0 := ne_of_gt hB
        rw [mul_add, mul_one]
        have hc : Bsq * (eucNormSq r / Bsq * u ^ 2) = eucNormSq r * u ^ 2 := by
          calc Bsq * (eucNormSq r / Bsq * u ^ 2) = (eucNormSq r / Bsq * Bsq) * u ^ 2 := by ring
            _ = eucNormSq r * u ^ 2 := by rw [div_mul_cancel₀ _ hBne]
        rw [hc]
      have henv_k : d * b * B / (Bsq + eucNormSq r * u ^ 2) = d * k / (1 + k ^ 2 * u ^ 2) := by
        rw [hden_k]
        have hden1 : 0 < 1 + k ^ 2 * u ^ 2 := by positivity
        rw [div_eq_div_iff (ne_of_gt (mul_pos hB hden1)) (ne_of_gt hden1)]
        dsimp only [k]
        have hc : d * (b / B) * (Bsq * (1 + (b / B) ^ 2 * u ^ 2)) =
            d * b * B * (1 + (b / B) ^ 2 * u ^ 2) := by
          rw [← hBsq]
          calc d * (b / B) * (B ^ 2 * (1 + (b / B) ^ 2 * u ^ 2))
              = d * (b / B * B) * B * (1 + (b / B) ^ 2 * u ^ 2) := by ring
            _ = d * b * B * (1 + (b / B) ^ 2 * u ^ 2) := by rw [div_mul_cancel₀ _ (ne_of_gt hBpos)]
        exact hc.symm
      have hmono1 : d * k / (1 + k ^ 2 * u ^ 2) ≤ d * k / (1 + k ^ 2 * δ ^ 2) := by
        have hdu : 1 + k ^ 2 * δ ^ 2 ≤ 1 + k ^ 2 * u ^ 2 := by
          have := mul_le_mul_of_nonneg_left hu2_ge (sq_nonneg k)
          linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact mul_le_mul_of_nonneg_left hdu (mul_nonneg (le_of_lt hdpos) (le_of_lt hk_pos))
      have hmono2 : k / (1 + k ^ 2 * δ ^ 2) ≤ k₀ / (1 + k₀ ^ 2 * δ ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hprod1 : 1 ≤ k * k₀ * δ ^ 2 := by
          have hk0δ : 1 ≤ (k₀ * δ) ^ 2 := by nlinarith
          have : k₀ ^ 2 * δ ^ 2 ≤ k * k₀ * δ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hk₀_le (mul_nonneg (le_of_lt hk0_pos) (sq_nonneg δ))
            linarith
          nlinarith
        have hfac : k₀ * (1 + k ^ 2 * δ ^ 2) - k * (1 + k₀ ^ 2 * δ ^ 2) =
            (k - k₀) * (k * k₀ * δ ^ 2 - 1) := by ring
        have hprod_nn : 0 ≤ (k - k₀) * (k * k₀ * δ ^ 2 - 1) :=
          mul_nonneg (sub_nonneg.mpr hk₀_le) (sub_nonneg.mpr hprod1)
        linarith
      have hstep : d * b * B / (Bsq + eucNormSq r * u ^ 2) ≤ d * k₀ / (1 + k₀ ^ 2 * δ ^ 2) := by
        rw [henv_k]
        calc d * k / (1 + k ^ 2 * u ^ 2)
            ≤ d * k / (1 + k ^ 2 * δ ^ 2) := hmono1
          _ = d * (k / (1 + k ^ 2 * δ ^ 2)) := by ring
          _ ≤ d * (k₀ / (1 + k₀ ^ 2 * δ ^ 2)) := mul_le_mul_of_nonneg_left hmono2 (le_of_lt hdpos)
          _ = d * k₀ / (1 + k₀ ^ 2 * δ ^ 2) := by ring
      have hfin := le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 hstep) (le_of_lt hL))
      have hrew : L * (d * k₀ / (1 + k₀ ^ 2 * δ ^ 2)) = Λ / (1 + k₀ ^ 2 * δ ^ 2) := by
        dsimp only [k₀]
        have hmul : L * (d * (Λ / (d * L))) = Λ := by
          calc L * (d * (Λ / (d * L))) = Λ / (d * L) * (d * L) := by ring
            _ = Λ := div_mul_cancel₀ _ (ne_of_gt (mul_pos hdpos hL))
        calc L * (d * (Λ / (d * L)) / (1 + (Λ / (d * L)) ^ 2 * δ ^ 2))
            = L * (d * (Λ / (d * L))) / (1 + (Λ / (d * L)) ^ 2 * δ ^ 2) := by ring
          _ = Λ / (1 + (Λ / (d * L)) ^ 2 * δ ^ 2) := by rw [hmul]
      linarith
    exact ⟨hceil, hsharp⟩

/-- **Theorem 12 (`one_power_lipschitz_counterexample`)**:
Explicit counterexample falsifying the draft one-power bound `D · L / (Λ · δ²)` (missing square
on `L`): for `D = 2`, `h₀ = e₀`, `r = e₁`, `ε = 0`, `f(x) = 4 x₁` (`L = 4`), and `δ = 1`, we have
`S(0) ≥ 4√2`, `S(1) ≥ 2`, yet `D · L / (Λ · δ²) = √2 < 2`. -/
theorem one_power_lipschitz_counterexample :
    ∃ (h₀ r : Fin 2 → ℝ) (f : (Fin 2 → ℝ) → ℝ) (L Λ δ : ℝ),
      r ≠ 0 ∧ eucDot h₀ r = 0 ∧ eucNormSq h₀ = 1 ∧ eucNormSq r = 1 ∧
      0 < L ∧ 0 < Λ ∧ 0 < δ ∧
      IsLipschitzReadout f L ∧
      HasSensitivityAtLeast (rmsRay 0 h₀ r) f 0 Λ ∧
      HasSensitivityAtLeast (rmsRay 0 h₀ r) f 1 2 ∧
      δ ≤ |(1 : ℝ) - 0| ∧
      (2 : ℝ) * L / (Λ * δ ^ 2) < 2 := by
  set h₀ : Fin 2 → ℝ := pair2 1 0
  set r : Fin 2 → ℝ := pair2 0 1
  have hval : ∀ z : ℝ, 4 * rmsRay 0 h₀ r z 1 = 4 * Real.sqrt 2 * z / Real.sqrt (1 + z ^ 2) := by
    intro z
    unfold rmsRay rmsNorm rayVec eucNormSq
    rw [Fin.sum_univ_two]
    dsimp only [h₀, r]
    simp only [pair2_zero, pair2_one]
    have hnum : (1 + z * 0) ^ 2 + (0 + z * 1) ^ 2 + ((2 : ℕ) : ℝ) * 0 = 1 + z ^ 2 := by
      norm_num
    have h2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [hnum, h2]
    ring
  refine ⟨h₀, r, (fun x => 4 * x 1), 4, 4 * Real.sqrt 2, 1, ?_, ?_, ?_, ?_,
    by norm_num, mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)), by norm_num, ?_, ?_, ?_,
    by norm_num, ?_⟩
  · intro h0
    have h1 := congrFun h0 1
    dsimp only [r] at h1
    rw [pair2_one] at h1
    change (1 : ℝ) = 0 at h1
    norm_num at h1
  · unfold eucDot
    rw [Fin.sum_univ_two]
    dsimp only [h₀, r]
    rw [pair2_zero, pair2_zero, pair2_one, pair2_one]
    norm_num
  · rw [eucNormSq_pair2]; norm_num
  · rw [eucNormSq_pair2]; norm_num
  · refine ⟨by norm_num, fun x y => ?_⟩
    have h1 : |4 * x 1 - 4 * y 1| = 4 * |x 1 - y 1| := by
      rw [show 4 * x 1 - 4 * y 1 = 4 * (x 1 - y 1) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have h2 : |x 1 - y 1| ≤ eucNorm (fun i => x i - y i) := by
      unfold eucNorm eucNormSq
      rw [Fin.sum_univ_two, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x 0 - y 0)])
    linarith
  · intro ξ hξ η hη
    set t : ℝ := min (η / 2) (min 1 (ξ / 8))
    have htpos : 0 < t := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
    have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have htξ : t ≤ ξ / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
    have htη : |t| < η := by
      rw [abs_of_nonneg (le_of_lt htpos)]
      have : t ≤ η / 2 := min_le_left _ _
      linarith
    refine ⟨t, ne_of_gt htpos, htη, ?_⟩
    dsimp only
    rw [zero_add, hval t, hval 0]
    have h0 : 4 * Real.sqrt 2 * (0 : ℝ) / Real.sqrt (1 + (0 : ℝ) ^ 2) = 0 := by ring
    rw [h0, sub_zero]
    have hden_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden_ge1 : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg t])
    have hpos_val : 0 < 4 * Real.sqrt 2 * t / Real.sqrt (1 + t ^ 2) :=
      div_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) htpos) hden_pos
    rw [abs_of_nonneg (le_of_lt hpos_val), abs_of_nonneg (le_of_lt htpos)]
    have hsimp : 4 * Real.sqrt 2 * t / Real.sqrt (1 + t ^ 2) / t =
        4 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2) := by
      rw [div_div, mul_div_mul_right_aux (ne_of_gt hden_pos) (ne_of_gt htpos)]
    rw [hsimp]
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt ((2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hdiff : 4 * Real.sqrt 2 - 4 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2) ≤ 4 * t ^ 2 := by
      have hrat : Real.sqrt (1 + t ^ 2) - 1 = t ^ 2 / (Real.sqrt (1 + t ^ 2) + 1) := by
        rw [eq_div_iff (by linarith)]
        have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      have hrew : 4 * Real.sqrt 2 - 4 * Real.sqrt 2 / Real.sqrt (1 + t ^ 2) =
          4 * Real.sqrt 2 * (Real.sqrt (1 + t ^ 2) - 1) / Real.sqrt (1 + t ^ 2) := by
        rw [eq_div_iff (ne_of_gt hden_pos), sub_mul, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
        ring
      rw [hrew, hrat]
      have hstep : 4 * Real.sqrt 2 * (t ^ 2 / (Real.sqrt (1 + t ^ 2) + 1)) / Real.sqrt (1 + t ^ 2) =
          4 * Real.sqrt 2 * t ^ 2 / (Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) + 1)) := by
        rw [← mul_div_assoc, div_div, mul_comm (Real.sqrt (1 + t ^ 2) + 1)]
      rw [hstep, div_le_iff₀ (by positivity)]
      have hden_ge2 : 2 ≤ Real.sqrt (1 + t ^ 2) * (Real.sqrt (1 + t ^ 2) + 1) := by nlinarith
      nlinarith [sq_nonneg t, hsqrt2_le2]
    have ht2_le : t ^ 2 ≤ t := by nlinarith
    linarith
  · intro ξ hξ η hη
    set t : ℝ := min (η / 2) (ξ / 5)
    have htpos : 0 < t := lt_min (by linarith) (by linarith)
    have htξ : t ≤ ξ / 5 := min_le_right _ _
    have htη : |t| < η := by
      rw [abs_of_nonneg (le_of_lt htpos)]
      have : t ≤ η / 2 := min_le_left _ _
      linarith
    refine ⟨t, ne_of_gt htpos, htη, ?_⟩
    dsimp only
    rw [hval (1 + t), hval 1]
    set s : ℝ := Real.sqrt (1 + (1 + t) ^ 2)
    have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hssq : s ^ 2 = 1 + (1 + t) ^ 2 := Real.sq_sqrt (by positivity)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hden_pos : 0 < s * (Real.sqrt 2 * (1 + t) + s) :=
      mul_pos hspos (add_pos (mul_pos hsqrt2_pos (by linarith)) hspos)
    have hs_le : s ≤ Real.sqrt 2 * (1 + t) := by
      have hsq : s ^ 2 ≤ (Real.sqrt 2 * (1 + t)) ^ 2 := by
        rw [hssq, mul_pow, hsqrt2_sq]
        nlinarith
      exact le_of_sq_le_sq_nonneg (mul_nonneg (le_of_lt hsqrt2_pos) (by linarith)) hsq
    have hdiff_eq :
        4 * Real.sqrt 2 * (1 + t) / s - 4 * Real.sqrt 2 * 1 / Real.sqrt (1 + 1 ^ 2) =
          4 * t * (2 + t) / (s * (Real.sqrt 2 * (1 + t) + s)) := by
      have h12 : Real.sqrt (1 + (1 : ℝ) ^ 2) = Real.sqrt 2 := by norm_num
      rw [h12]
      have hden1 : s * (Real.sqrt 2 * (1 + t) + s) ≠ 0 := ne_of_gt hden_pos
      rw [eq_div_iff hden1, sub_mul]
      have ha : 4 * Real.sqrt 2 * (1 + t) / s * (s * (Real.sqrt 2 * (1 + t) + s)) =
          4 * Real.sqrt 2 * (1 + t) * (Real.sqrt 2 * (1 + t) + s) := by
        calc 4 * Real.sqrt 2 * (1 + t) / s * (s * (Real.sqrt 2 * (1 + t) + s))
            = (4 * Real.sqrt 2 * (1 + t) / s * s) * (Real.sqrt 2 * (1 + t) + s) := by ring
          _ = 4 * Real.sqrt 2 * (1 + t) * (Real.sqrt 2 * (1 + t) + s) := by
              rw [div_mul_cancel₀ _ (ne_of_gt hspos)]
      have hb : 4 * Real.sqrt 2 * 1 / Real.sqrt 2 * (s * (Real.sqrt 2 * (1 + t) + s)) =
          4 * (s * (Real.sqrt 2 * (1 + t) + s)) := by
        have h4 : 4 * Real.sqrt 2 * 1 / Real.sqrt 2 = 4 := by
          rw [div_eq_iff (ne_of_gt hsqrt2_pos)]; ring
        rw [h4]
      rw [ha, hb]
      nlinarith [hssq, hsqrt2_sq]
    rw [hdiff_eq]
    have hpos_d : 0 < 4 * t * (2 + t) / (s * (Real.sqrt 2 * (1 + t) + s)) :=
      div_pos (mul_pos (mul_pos (by norm_num) htpos) (by linarith)) hden_pos
    rw [abs_of_nonneg (le_of_lt hpos_d), abs_of_nonneg (le_of_lt htpos)]
    have hquot_eq : 4 * t * (2 + t) / (s * (Real.sqrt 2 * (1 + t) + s)) / t =
        4 * (2 + t) / (s * (Real.sqrt 2 * (1 + t) + s)) := by
      rw [div_div, div_eq_div_iff (ne_of_gt (mul_pos hden_pos htpos)) (ne_of_gt hden_pos)]
      ring
    rw [hquot_eq]
    have hden_le : s * (Real.sqrt 2 * (1 + t) + s) ≤ 4 * (1 + t) ^ 2 := by
      have h1 : Real.sqrt 2 * (1 + t) + s ≤ 2 * Real.sqrt 2 * (1 + t) := by linarith
      have h2 : s * (Real.sqrt 2 * (1 + t) + s) ≤
          (Real.sqrt 2 * (1 + t)) * (2 * Real.sqrt 2 * (1 + t)) :=
        mul_le_mul hs_le h1 (le_of_lt (add_pos (mul_pos hsqrt2_pos (by linarith)) hspos))
          (le_of_lt (mul_pos hsqrt2_pos (by linarith)))
      have h3 : (Real.sqrt 2 * (1 + t)) * (2 * Real.sqrt 2 * (1 + t)) = 4 * (1 + t) ^ 2 := by
        nlinarith [hsqrt2_sq]
      linarith
    have hge1 : (2 + t) / (1 + t) ^ 2 ≤ 4 * (2 + t) / (s * (Real.sqrt 2 * (1 + t) + s)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have hrew : 4 * (2 + t) * (1 + t) ^ 2 = (2 + t) * (4 * (1 + t) ^ 2) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hden_le (by linarith)
    have hge2 : 2 - 5 * t ≤ (2 + t) / (1 + t) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hpoly : (2 + t) - (2 - 5 * t) * (1 + t) ^ 2 = 2 * t + 8 * t ^ 2 + 5 * t ^ 3 := by ring
      have hnn : 0 ≤ 2 * t + 8 * t ^ 2 + 5 * t ^ 3 := by positivity
      linarith
    linarith
  · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hval' : (2 : ℝ) * 4 / (4 * Real.sqrt 2 * 1 ^ 2) = Real.sqrt 2 := by
      rw [div_eq_iff (ne_of_gt (mul_pos (mul_pos (by norm_num) hsqrt2_pos) (by norm_num)))]
      nlinarith [hsqrt2_sq]
    rw [hval']
    have hlt : Real.sqrt 2 < Real.sqrt ((2 : ℝ) ^ 2) := sqrt_lt_sqrt_of_lt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at hlt

/-! ## Section 3: Calculus-Free Lifted-Circle Finite-Difference Chord Compression -/

/-- **Theorem 13 (`normalized_chord_identity`)**:
Exact algebraic norm identity for any two nonzero vectors `X, Y ∈ ℝ^M`:
`‖X - Y‖₂² = (‖X‖₂ - ‖Y‖₂)² + ‖X‖₂ · ‖Y‖₂ · ‖X / ‖X‖₂ - Y / ‖Y‖₂‖₂²`,
yielding `‖X / ‖X‖₂ - Y / ‖Y‖₂‖₂ ≤ ‖X - Y‖₂ / √(‖X‖₂ · ‖Y‖₂)`. -/
theorem normalized_chord_identity {M : ℕ} (X Y : Fin M → ℝ) (hX : X ≠ 0) (hY : Y ≠ 0) :
    eucNormSq (fun i => X i - Y i) =
      (eucNorm X - eucNorm Y) ^ 2 +
        eucNorm X * eucNorm Y *
          eucNormSq (fun i => X i / eucNorm X - Y i / eucNorm Y) ∧
    eucNorm (fun i => X i / eucNorm X - Y i / eucNorm Y) ≤
      eucNorm (fun i => X i - Y i) / Real.sqrt (eucNorm X * eucNorm Y) := by
  set nX := eucNorm X
  set nY := eucNorm Y
  have hnX : 0 < nX := eucNorm_pos_of_ne_zero hX
  have hnY : 0 < nY := eucNorm_pos_of_ne_zero hY
  have hXsq : nX ^ 2 = eucNormSq X := eucNorm_sq X
  have hYsq : nY ^ 2 = eucNormSq Y := eucNorm_sq Y
  have hunit_diff :
      eucNormSq (fun i => X i / nX - Y i / nY) = 2 - 2 * eucDot X Y / (nX * nY) := by
    have hrew : (fun i => X i / nX - Y i / nY) =
        fun i => nX⁻¹ * X i - nY⁻¹ * Y i := by
      funext i; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [hrew, eucNormSq_sub, eucNormSq_smul, eucNormSq_smul, eucDot_smul_left, eucDot_smul_right,
      ← hXsq, ← hYsq, inv_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hnX)),
      inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hnY))]
    have hinv_prod : nX⁻¹ * (nY⁻¹ * eucDot X Y) = eucDot X Y / (nX * nY) := by
      rw [eq_div_iff (ne_of_gt (mul_pos hnX hnY))]
      calc nX⁻¹ * (nY⁻¹ * eucDot X Y) * (nX * nY)
          = (nX⁻¹ * nX) * (nY⁻¹ * nY) * eucDot X Y := by ring
        _ = eucDot X Y := by
            rw [inv_mul_cancel₀ (ne_of_gt hnX), inv_mul_cancel₀ (ne_of_gt hnY), one_mul, one_mul]
    rw [hinv_prod]
    ring
  have hid :
      eucNormSq (fun i => X i - Y i) =
        (nX - nY) ^ 2 + nX * nY * eucNormSq (fun i => X i / nX - Y i / nY) := by
    rw [eucNormSq_sub, hunit_diff, ← hXsq, ← hYsq]
    have hcancel : nX * nY * (2 - 2 * eucDot X Y / (nX * nY)) = 2 * nX * nY - 2 * eucDot X Y := by
      rw [mul_sub, mul_div_cancel_left_aux (ne_of_gt (mul_pos hnX hnY))]
      ring
    rw [hcancel]
    ring
  have hbound :
      eucNorm (fun i => X i / nX - Y i / nY) ≤
        eucNorm (fun i => X i - Y i) / Real.sqrt (nX * nY) := by
    have hsq_le : eucNormSq (fun i => X i / nX - Y i / nY) ≤
        (eucNorm (fun i => X i - Y i) / Real.sqrt (nX * nY)) ^ 2 := by
      rw [div_pow, eucNorm_sq, Real.sq_sqrt (le_of_lt (mul_pos hnX hnY)),
        le_div_iff₀ (mul_pos hnX hnY)]
      nlinarith [hid, sq_nonneg (nX - nY)]
    unfold eucNorm
    calc Real.sqrt (eucNormSq (fun i => X i / nX - Y i / nY))
        ≤ Real.sqrt ((eucNorm (fun i => X i - Y i) / Real.sqrt (nX * nY)) ^ 2) :=
          Real.sqrt_le_sqrt hsq_le
      _ = eucNorm (fun i => X i - Y i) / Real.sqrt (nX * nY) :=
          Real.sqrt_sq (div_nonneg (eucNorm_nonneg _) (Real.sqrt_nonneg _))
  exact ⟨hid, hbound⟩

private lemma rmsRay_chord_le_lifted {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) (z₁ z₂ : ℝ) :
    let B := Real.sqrt (eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    let b := eucNorm r
    let u₁ := z₁ - rayCenter h₀ r
    let u₂ := z₂ - rayCenter h₀ r
    let ρ₁ := rayDenom ε h₀ r z₁
    let ρ₂ := rayDenom ε h₀ r z₂
    eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
      (D : ℝ) * ((B / ρ₂ - B / ρ₁) ^ 2 + (b * u₂ / ρ₂ - b * u₁ / ρ₁) ^ 2) := by
  dsimp only
  set p := rayPerp h₀ r
  set Bsq := eucNormSq p + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set b := eucNorm r
  set u₁ := z₁ - rayCenter h₀ r
  set u₂ := z₂ - rayCenter h₀ r
  set ρ₁ := rayDenom ε h₀ r z₁
  set ρ₂ := rayDenom ε h₀ r z₂
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  rcases centered_ray_decomposition (D := D) ε h₀ r hr z₁ with ⟨hpr, hdec1, _, _⟩
  rcases centered_ray_decomposition (D := D) ε h₀ r hr z₂ with ⟨_, hdec2, _, _⟩
  have hrew : (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) =
      fun i => Real.sqrt (D : ℝ) * ((1 / ρ₂ - 1 / ρ₁) * p i + (u₂ / ρ₂ - u₁ / ρ₁) * r i) := by
    funext i
    change Real.sqrt (D : ℝ) * rayVec h₀ r z₂ i / ρ₂ - Real.sqrt (D : ℝ) * rayVec h₀ r z₁ i / ρ₁ = _
    rw [hdec1, hdec2]
    ring
  rw [hrew, eucNormSq_smul, Real.sq_sqrt (le_of_lt hDr), eucNormSq_add, eucNormSq_smul,
    eucNormSq_smul, eucDot_smul_left, eucDot_smul_right, hpr]
  have hAp_le : eucNormSq p ≤ B ^ 2 := by
    rw [hBsq]; dsimp only [Bsq]
    linarith [mul_nonneg (le_of_lt hDr) hε]
  have hterm1 : (1 / ρ₂ - 1 / ρ₁) ^ 2 * eucNormSq p ≤ (B / ρ₂ - B / ρ₁) ^ 2 := by
    have heq : (B / ρ₂ - B / ρ₁) ^ 2 = (1 / ρ₂ - 1 / ρ₁) ^ 2 * B ^ 2 := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hAp_le (sq_nonneg _)
  have hterm2 : (u₂ / ρ₂ - u₁ / ρ₁) ^ 2 * eucNormSq r = (b * u₂ / ρ₂ - b * u₁ / ρ₁) ^ 2 := by
    rw [← hbsq]; ring
  nlinarith [hDr]

/-- **Theorem 14 (`ray_chord_global`)**:
Global calculus-free Lipschitz bound for regularized RMSNorm along any affine ray (`ε ≥ 0`, `B² > 0`):
`‖γ_ε(z₂) - γ_ε(z₁)‖₂ ≤ √D · (‖r‖₂ / B) · |z₂ - z₁|` for all `z₁, z₂ ∈ ℝ`. -/
theorem ray_chord_global {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) (z₁ z₂ : ℝ) :
    let B := Real.sqrt (eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    eucNorm (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
      Real.sqrt (D : ℝ) * (eucNorm r / B) * |z₂ - z₁| := by
  dsimp only
  set Bsq := eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set b := eucNorm r
  set u₁ := z₁ - rayCenter h₀ r
  set u₂ := z₂ - rayCenter h₀ r
  set ρ₁ := rayDenom ε h₀ r z₁
  set ρ₂ := rayDenom ε h₀ r z₂
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  set X₁ : Fin 2 → ℝ := pair2 B (b * u₁)
  set X₂ : Fin 2 → ℝ := pair2 B (b * u₂)
  have hX₁_nsq : eucNormSq X₁ = ρ₁ ^ 2 := by
    rw [eucNormSq_pair2, hBsq]
    dsimp only [ρ₁, rayDenom]
    have hden := rayDenom_sq_centered ε h₀ r hr z₁
    have hnn : 0 ≤ eucNormSq (rayVec h₀ r z₁) + (D : ℝ) * ε := by
      rw [hden]
      exact le_of_lt (add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₁)))
    rw [Real.sq_sqrt hnn, hden, ← hbsq]; ring
  have hX₂_nsq : eucNormSq X₂ = ρ₂ ^ 2 := by
    rw [eucNormSq_pair2, hBsq]
    dsimp only [ρ₂, rayDenom]
    have hden := rayDenom_sq_centered ε h₀ r hr z₂
    have hnn : 0 ≤ eucNormSq (rayVec h₀ r z₂) + (D : ℝ) * ε := by
      rw [hden]
      exact le_of_lt (add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₂)))
    rw [Real.sq_sqrt hnn, hden, ← hbsq]; ring
  have hρ₁_ge : B ≤ ρ₁ := by
    dsimp only [ρ₁, rayDenom, B]
    apply Real.sqrt_le_sqrt
    rw [rayDenom_sq_centered ε h₀ r hr z₁]
    linarith [mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₁)]
  have hρ₂_ge : B ≤ ρ₂ := by
    dsimp only [ρ₂, rayDenom, B]
    apply Real.sqrt_le_sqrt
    rw [rayDenom_sq_centered ε h₀ r hr z₂]
    linarith [mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₂)]
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le hBpos hρ₁_ge
  have hρ₂_pos : 0 < ρ₂ := lt_of_lt_of_le hBpos hρ₂_ge
  have hX₁_n : eucNorm X₁ = ρ₁ := by unfold eucNorm; rw [hX₁_nsq, Real.sqrt_sq (le_of_lt hρ₁_pos)]
  have hX₂_n : eucNorm X₂ = ρ₂ := by unfold eucNorm; rw [hX₂_nsq, Real.sqrt_sq (le_of_lt hρ₂_pos)]
  have hX₁_ne : X₁ ≠ 0 := by
    intro h0; have h := congrFun h0 0; dsimp only [X₁] at h; rw [pair2_zero] at h
    change B = 0 at h; linarith
  have hX₂_ne : X₂ ≠ 0 := by
    intro h0; have h := congrFun h0 0; dsimp only [X₂] at h; rw [pair2_zero] at h
    change B = 0 at h; linarith
  have hchord := (normalized_chord_identity X₂ X₁ hX₂_ne hX₁_ne).1
  rw [hX₁_n, hX₂_n] at hchord
  have hdiff_nsq : eucNormSq (fun i => X₂ i - X₁ i) = b ^ 2 * (z₂ - z₁) ^ 2 := by
    rw [eucNormSq_pair2_sub]; dsimp only [u₁, u₂]; ring
  have hunit_nsq :
      eucNormSq (fun i => X₂ i / ρ₂ - X₁ i / ρ₁) =
        (B / ρ₂ - B / ρ₁) ^ 2 + (b * u₂ / ρ₂ - b * u₁ / ρ₁) ^ 2 := by
    unfold eucNormSq
    rw [Fin.sum_univ_two]
    dsimp only [X₁, X₂]
    rw [pair2_zero, pair2_zero, pair2_one, pair2_one]
  have hunit_le : (B / ρ₂ - B / ρ₁) ^ 2 + (b * u₂ / ρ₂ - b * u₁ / ρ₁) ^ 2 ≤
      (b / B) ^ 2 * (z₂ - z₁) ^ 2 := by
    rw [← hunit_nsq]
    have hprod_ge : B ^ 2 ≤ ρ₂ * ρ₁ := by nlinarith
    have hstep : ρ₂ * ρ₁ * eucNormSq (fun i => X₂ i / ρ₂ - X₁ i / ρ₁) ≤ b ^ 2 * (z₂ - z₁) ^ 2 := by
      rw [← hdiff_nsq]
      nlinarith [hchord, sq_nonneg (ρ₂ - ρ₁)]
    have hstep2 : B ^ 2 * eucNormSq (fun i => X₂ i / ρ₂ - X₁ i / ρ₁) ≤ b ^ 2 * (z₂ - z₁) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hprod_ge (eucNormSq_nonneg (fun i => X₂ i / ρ₂ - X₁ i / ρ₁))
      linarith
    rw [div_pow, show b ^ 2 / B ^ 2 * (z₂ - z₁) ^ 2 = b ^ 2 * (z₂ - z₁) ^ 2 / B ^ 2 by ring,
      le_div_iff₀ (pow_pos hBpos 2)]
    linarith
  have hsq_bound :
      eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
        (Real.sqrt (D : ℝ) * (b / B) * |z₂ - z₁|) ^ 2 := by
    have hl := rmsRay_chord_le_lifted hD ε hε h₀ r hr hB z₁ z₂
    have hrhs_sq : (Real.sqrt (D : ℝ) * (b / B) * |z₂ - z₁|) ^ 2 =
        (D : ℝ) * ((b / B) ^ 2 * (z₂ - z₁) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hDr), sq_abs]; ring
    rw [hrhs_sq]
    exact le_trans hl (mul_le_mul_of_nonneg_left hunit_le (le_of_lt hDr))
  unfold eucNorm
  calc Real.sqrt (eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i))
      ≤ Real.sqrt ((Real.sqrt (D : ℝ) * (b / B) * |z₂ - z₁|) ^ 2) := Real.sqrt_le_sqrt hsq_bound
    _ = Real.sqrt (D : ℝ) * (b / B) * |z₂ - z₁| :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (div_nonneg (eucNorm_nonneg r) (le_of_lt hBpos))) (abs_nonneg _))

private lemma pair2_unit_chord_le {B b u₁ u₂ ρ₁ ρ₂ : ℝ}
    (hb : 0 < b) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hρ₁_sq : ρ₁ ^ 2 = B ^ 2 + (b * u₁) ^ 2)
    (hρ₂_sq : ρ₂ ^ 2 = B ^ 2 + (b * u₂) ^ 2) :
    (B / ρ₂ - B / ρ₁) ^ 2 + (b * u₂ / ρ₂ - b * u₁ / ρ₁) ^ 2 ≤
      ((B / b) * (1 / u₁ - 1 / u₂)) ^ 2 := by
  set Y₁ : Fin 2 → ℝ := pair2 (B / (b * u₁)) 1
  set Y₂ : Fin 2 → ℝ := pair2 (B / (b * u₂)) 1
  have hY₁_nsq : eucNormSq Y₁ = (ρ₁ / (b * u₁)) ^ 2 := by
    rw [eucNormSq_pair2, one_pow, div_pow, div_pow, hρ₁_sq, add_div,
      div_self (pow_ne_zero 2 (ne_of_gt (mul_pos hb hu₁)))]
  have hY₂_nsq : eucNormSq Y₂ = (ρ₂ / (b * u₂)) ^ 2 := by
    rw [eucNormSq_pair2, one_pow, div_pow, div_pow, hρ₂_sq, add_div,
      div_self (pow_ne_zero 2 (ne_of_gt (mul_pos hb hu₂)))]
  have hY₁_n : eucNorm Y₁ = ρ₁ / (b * u₁) := by
    unfold eucNorm; rw [hY₁_nsq, Real.sqrt_sq (le_of_lt (div_pos hρ₁ (mul_pos hb hu₁)))]
  have hY₂_n : eucNorm Y₂ = ρ₂ / (b * u₂) := by
    unfold eucNorm; rw [hY₂_nsq, Real.sqrt_sq (le_of_lt (div_pos hρ₂ (mul_pos hb hu₂)))]
  have hY₁_ge1 : 1 ≤ eucNorm Y₁ := by
    rw [hY₁_n, le_div_iff₀ (mul_pos hb hu₁), one_mul]
    exact le_of_sq_le_sq_nonneg (le_of_lt hρ₁) (by linarith only [hρ₁_sq, sq_nonneg B])
  have hY₂_ge1 : 1 ≤ eucNorm Y₂ := by
    rw [hY₂_n, le_div_iff₀ (mul_pos hb hu₂), one_mul]
    exact le_of_sq_le_sq_nonneg (le_of_lt hρ₂) (by linarith only [hρ₂_sq, sq_nonneg B])
  have hY₁_ne : Y₁ ≠ 0 := by
    intro h0; have h := congrFun h0 1; dsimp only [Y₁] at h; rw [pair2_one] at h
    change (1 : ℝ) = 0 at h; norm_num at h
  have hY₂_ne : Y₂ ≠ 0 := by
    intro h0; have h := congrFun h0 1; dsimp only [Y₂] at h; rw [pair2_one] at h
    change (1 : ℝ) = 0 at h; norm_num at h
  have hchord := (normalized_chord_identity Y₂ Y₁ hY₂_ne hY₁_ne).1
  have hunit_eq :
      eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁) =
        (B / ρ₂ - B / ρ₁) ^ 2 + (b * u₂ / ρ₂ - b * u₁ / ρ₁) ^ 2 := by
    unfold eucNormSq
    rw [Fin.sum_univ_two]
    dsimp only [Y₁, Y₂]
    rw [pair2_zero, pair2_zero, pair2_one, pair2_one, hY₁_n, hY₂_n,
      div_div_div_cancel_aux (ne_of_gt hρ₂) (ne_of_gt (mul_pos hb hu₂)),
      div_div_div_cancel_aux (ne_of_gt hρ₁) (ne_of_gt (mul_pos hb hu₁)),
      one_div_div_aux (ne_of_gt hρ₂) (ne_of_gt (mul_pos hb hu₂)),
      one_div_div_aux (ne_of_gt hρ₁) (ne_of_gt (mul_pos hb hu₁))]
  have hdiff_Y : eucNormSq (fun i => Y₂ i - Y₁ i) = ((B / b) * (1 / u₁ - 1 / u₂)) ^ 2 := by
    rw [eucNormSq_pair2_sub]; ring
  rw [← hunit_eq]
  have hprod_ge1 : 1 ≤ eucNorm Y₂ * eucNorm Y₁ := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ eucNorm Y₂ * eucNorm Y₁ := mul_le_mul hY₂_ge1 hY₁_ge1 (by norm_num) (le_trans (by norm_num) hY₂_ge1)
  have hnn : 0 ≤ eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁) :=
    eucNormSq_nonneg _
  have hstep1 : eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁) ≤
      eucNorm Y₂ * eucNorm Y₁ * eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁) := by
    calc eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁)
        = 1 * eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁) := by ring
      _ ≤ eucNorm Y₂ * eucNorm Y₁ * eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁) :=
          mul_le_mul_of_nonneg_right hprod_ge1 hnn
  have hstep2 : eucNorm Y₂ * eucNorm Y₁ * eucNormSq (fun i => Y₂ i / eucNorm Y₂ - Y₁ i / eucNorm Y₁) ≤
      ((B / b) * (1 / u₁ - 1 / u₂)) ^ 2 := by
    rw [← hdiff_Y]
    linarith only [hchord, sq_nonneg (eucNorm Y₂ - eucNorm Y₁)]
  exact le_trans hstep1 hstep2

/-- **Theorem 15 (`ray_chord_same_side`)**:
Same-side reciprocal secant chord compression (calculus-free, valid for all `ε ≥ 0`, `B² > 0`):
for `0 < u₁ < u₂` (where `u_i = z_i - z*`),
`‖γ_ε(z₂) - γ_ε(z₁)‖₂ ≤ √D · (B / ‖r‖₂) · (1 / u₁ - 1 / u₂)`,
and for `0 < δ ≤ u₁ < u₂`, `‖γ_ε(z₂) - γ_ε(z₁)‖₂ ≤ √D · (B / ‖r‖₂) · ((z₂ - z₁) / δ²)`.
Symmetric bounds hold on the negative side `u₁ < u₂ < 0`. -/
theorem ray_chord_same_side {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) :
    let B := Real.sqrt (eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    (∀ z₁ z₂ : ℝ, 0 < z₁ - rayCenter h₀ r → z₁ < z₂ →
      eucNorm (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
        Real.sqrt (D : ℝ) * (B / eucNorm r) *
          (1 / (z₁ - rayCenter h₀ r) - 1 / (z₂ - rayCenter h₀ r)) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ z₁ - rayCenter h₀ r →
        eucNorm (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
          Real.sqrt (D : ℝ) * (B / eucNorm r) * ((z₂ - z₁) / δ ^ 2)) ∧
    (∀ z₁ z₂ : ℝ, z₂ - rayCenter h₀ r < 0 → z₁ < z₂ →
      eucNorm (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
        Real.sqrt (D : ℝ) * (B / eucNorm r) *
          (1 / (rayCenter h₀ r - z₂) - 1 / (rayCenter h₀ r - z₁))) := by
  dsimp only
  set Bsq := eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set b := eucNorm r
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB
  have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  constructor
  · intro z₁ z₂ hu₁ hlt
    set u₁ := z₁ - rayCenter h₀ r
    set u₂ := z₂ - rayCenter h₀ r
    have hu_lt : u₁ < u₂ := by dsimp only [u₁, u₂]; linarith only [hlt]
    have hu₂ : 0 < u₂ := lt_trans hu₁ hu_lt
    set ρ₁ := rayDenom ε h₀ r z₁
    set ρ₂ := rayDenom ε h₀ r z₂
    have hρ₁_raw : 0 < eucNormSq (rayVec h₀ r z₁) + (D : ℝ) * ε := by
      rw [rayDenom_sq_centered ε h₀ r hr z₁]
      exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₁))
    have hρ₂_raw : 0 < eucNormSq (rayVec h₀ r z₂) + (D : ℝ) * ε := by
      rw [rayDenom_sq_centered ε h₀ r hr z₂]
      exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u₂))
    have hρ₁_pos : 0 < ρ₁ := Real.sqrt_pos.mpr hρ₁_raw
    have hρ₂_pos : 0 < ρ₂ := Real.sqrt_pos.mpr hρ₂_raw
    have hρ₁_sq : ρ₁ ^ 2 = B ^ 2 + (b * u₁) ^ 2 := by
      dsimp only [ρ₁, rayDenom]
      rw [Real.sq_sqrt (le_of_lt hρ₁_raw), rayDenom_sq_centered ε h₀ r hr z₁, hBsq, ← hbsq]; ring
    have hρ₂_sq : ρ₂ ^ 2 = B ^ 2 + (b * u₂) ^ 2 := by
      dsimp only [ρ₂, rayDenom]
      rw [Real.sq_sqrt (le_of_lt hρ₂_raw), rayDenom_sq_centered ε h₀ r hr z₂, hBsq, ← hbsq]; ring
    have hunit_le : (B / ρ₂ - B / ρ₁) ^ 2 + (b * u₂ / ρ₂ - b * u₁ / ρ₁) ^ 2 ≤
        ((B / b) * (1 / u₁ - 1 / u₂)) ^ 2 :=
      pair2_unit_chord_le hbpos hu₁ hu₂ hρ₁_pos hρ₂_pos hρ₁_sq hρ₂_sq
    have hrecip_nn : 0 ≤ 1 / u₁ - 1 / u₂ := by
      have : 1 / u₂ ≤ 1 / u₁ := by
        rw [div_le_div_iff₀ hu₂ hu₁]; linarith only [hu_lt]
      linarith only [this]
    have hsq_bound :
        eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
          (Real.sqrt (D : ℝ) * (B / b) * (1 / u₁ - 1 / u₂)) ^ 2 := by
      have hl := rmsRay_chord_le_lifted hD ε hε h₀ r hr hB z₁ z₂
      have hrhs : (Real.sqrt (D : ℝ) * (B / b) * (1 / u₁ - 1 / u₂)) ^ 2 =
          (D : ℝ) * ((B / b) * (1 / u₁ - 1 / u₂)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hDr)]; ring
      rw [hrhs]
      exact le_trans hl (mul_le_mul_of_nonneg_left hunit_le (le_of_lt hDr))
    have hmain : eucNorm (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
        Real.sqrt (D : ℝ) * (B / b) * (1 / u₁ - 1 / u₂) := by
      change Real.sqrt (eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i)) ≤ _
      calc Real.sqrt (eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i))
          ≤ Real.sqrt ((Real.sqrt (D : ℝ) * (B / b) * (1 / u₁ - 1 / u₂)) ^ 2) :=
            Real.sqrt_le_sqrt hsq_bound
        _ = Real.sqrt (D : ℝ) * (B / b) * (1 / u₁ - 1 / u₂) :=
            Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
              (div_nonneg (le_of_lt hBpos) (le_of_lt hbpos))) hrecip_nn)
    refine ⟨hmain, fun δ hδ hδu => ?_⟩
    have hdiff_eq : 1 / u₁ - 1 / u₂ = (z₂ - z₁) / (u₁ * u₂) := by
      rw [eq_div_iff (ne_of_gt (mul_pos hu₁ hu₂)), sub_mul]
      have ha : 1 / u₁ * (u₁ * u₂) = u₂ := by
        rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hu₁), one_mul]
      have hb : 1 / u₂ * (u₁ * u₂) = u₁ := by
        rw [mul_comm u₁ u₂, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hu₂), one_mul]
      rw [ha, hb]; dsimp only [u₁, u₂]; ring
    have hprod_ge : δ ^ 2 ≤ u₁ * u₂ := by
      have hδu₂ : δ ≤ u₂ := le_trans hδu (le_of_lt hu_lt)
      calc δ ^ 2 = δ * δ := by ring
        _ ≤ u₁ * u₂ := mul_le_mul hδu hδu₂ (le_of_lt hδ) (le_of_lt hu₁)
    have hfrac_le : 1 / u₁ - 1 / u₂ ≤ (z₂ - z₁) / δ ^ 2 := by
      rw [hdiff_eq, div_le_div_iff₀ (mul_pos hu₁ hu₂) (pow_pos hδ 2)]
      exact mul_le_mul_of_nonneg_left hprod_ge (by linarith only [hlt])
    exact le_trans hmain (mul_le_mul_of_nonneg_left hfrac_le
      (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (le_of_lt hBpos) (le_of_lt hbpos))))
  · intro z₁ z₂ hu₂ hlt
    set u₁' := rayCenter h₀ r - z₂
    set u₂' := rayCenter h₀ r - z₁
    have hu₁' : 0 < u₁' := by dsimp only [u₁']; linarith only [hu₂]
    have hu'_lt : u₁' < u₂' := by dsimp only [u₁', u₂']; linarith only [hlt]
    have hu₂' : 0 < u₂' := lt_trans hu₁' hu'_lt
    set ρ₁ := rayDenom ε h₀ r z₁
    set ρ₂ := rayDenom ε h₀ r z₂
    have hρ₁_raw : 0 < eucNormSq (rayVec h₀ r z₁) + (D : ℝ) * ε := by
      rw [rayDenom_sq_centered ε h₀ r hr z₁]
      exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg _))
    have hρ₂_raw : 0 < eucNormSq (rayVec h₀ r z₂) + (D : ℝ) * ε := by
      rw [rayDenom_sq_centered ε h₀ r hr z₂]
      exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg _))
    have hρ₁_pos : 0 < ρ₁ := Real.sqrt_pos.mpr hρ₁_raw
    have hρ₂_pos : 0 < ρ₂ := Real.sqrt_pos.mpr hρ₂_raw
    have hρ₁_sq : ρ₁ ^ 2 = B ^ 2 + (b * u₂') ^ 2 := by
      dsimp only [ρ₁, rayDenom]
      rw [Real.sq_sqrt (le_of_lt hρ₁_raw), rayDenom_sq_centered ε h₀ r hr z₁, hBsq, ← hbsq]
      dsimp only [u₂']; ring
    have hρ₂_sq : ρ₂ ^ 2 = B ^ 2 + (b * u₁') ^ 2 := by
      dsimp only [ρ₂, rayDenom]
      rw [Real.sq_sqrt (le_of_lt hρ₂_raw), rayDenom_sq_centered ε h₀ r hr z₂, hBsq, ← hbsq]
      dsimp only [u₁']; ring
    have hunit_le :
        (B / ρ₂ - B / ρ₁) ^ 2 +
          (b * (z₂ - rayCenter h₀ r) / ρ₂ - b * (z₁ - rayCenter h₀ r) / ρ₁) ^ 2 ≤
          ((B / b) * (1 / u₁' - 1 / u₂')) ^ 2 := by
      have hsym :
          (B / ρ₂ - B / ρ₁) ^ 2 +
            (b * (z₂ - rayCenter h₀ r) / ρ₂ - b * (z₁ - rayCenter h₀ r) / ρ₁) ^ 2 =
          (B / ρ₁ - B / ρ₂) ^ 2 + (b * u₂' / ρ₁ - b * u₁' / ρ₂) ^ 2 := by
        dsimp only [u₁', u₂']; ring
      rw [hsym]
      exact pair2_unit_chord_le hbpos hu₁' hu₂' hρ₂_pos hρ₁_pos hρ₂_sq hρ₁_sq
    have hrecip_nn : 0 ≤ 1 / u₁' - 1 / u₂' := by
      have : 1 / u₂' ≤ 1 / u₁' := by
        rw [div_le_div_iff₀ hu₂' hu₁']; linarith only [hu'_lt]
      linarith only [this]
    have hsq_bound :
        eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i) ≤
          (Real.sqrt (D : ℝ) * (B / b) * (1 / u₁' - 1 / u₂')) ^ 2 := by
      have hl := rmsRay_chord_le_lifted hD ε hε h₀ r hr hB z₁ z₂
      have hrhs : (Real.sqrt (D : ℝ) * (B / b) * (1 / u₁' - 1 / u₂')) ^ 2 =
          (D : ℝ) * ((B / b) * (1 / u₁' - 1 / u₂')) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hDr)]; ring
      rw [hrhs]
      exact le_trans hl (mul_le_mul_of_nonneg_left hunit_le (le_of_lt hDr))
    change Real.sqrt (eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i)) ≤ _
    calc Real.sqrt (eucNormSq (fun i => rmsRay ε h₀ r z₂ i - rmsRay ε h₀ r z₁ i))
        ≤ Real.sqrt ((Real.sqrt (D : ℝ) * (B / b) * (1 / u₁' - 1 / u₂')) ^ 2) :=
          Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt (D : ℝ) * (B / b) * (1 / u₁' - 1 / u₂') :=
          Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (div_nonneg (le_of_lt hBpos) (le_of_lt hbpos))) hrecip_nn)

/-- **Theorem 16 (`ray_chord_to_endpoint`)**:
Ray collapse to the two antipodal endpoints `±√D · (r / ‖r‖₂)` for every `ε ≥ 0` (`B² > 0`):
- for `z > z*`: `‖γ_ε(z) - √D · v‖₂ ≤ √D · B / (‖r‖₂ · (z - z*))`;
- for `z < z*`: `‖γ_ε(z) - (-√D · v)‖₂ ≤ √D · B / (‖r‖₂ · (z* - z))`. -/
theorem ray_chord_to_endpoint {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε) :
    let B := Real.sqrt (eucNormSq (rayPerp h₀ r) + (D : ℝ) * ε)
    let v : Fin D → ℝ := fun i => r i / eucNorm r
    (∀ z : ℝ, rayCenter h₀ r < z →
      eucNorm (fun i => rmsRay ε h₀ r z i - Real.sqrt (D : ℝ) * v i) ≤
        Real.sqrt (D : ℝ) * (B / (eucNorm r * (z - rayCenter h₀ r)))) ∧
    (∀ z : ℝ, z < rayCenter h₀ r →
      eucNorm (fun i => rmsRay ε h₀ r z i - (-(Real.sqrt (D : ℝ) * v i))) ≤
        Real.sqrt (D : ℝ) * (B / (eucNorm r * (rayCenter h₀ r - z)))) := by
  dsimp only
  set p := rayPerp h₀ r
  set Bsq := eucNormSq p + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set b := eucNorm r
  set v : Fin D → ℝ := fun i => r i / b
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB
  have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  have hAp_le : eucNormSq p ≤ B ^ 2 := by
    rw [hBsq]; dsimp only [Bsq]; linarith [mul_nonneg (le_of_lt hDr) hε]
  have hpair_end : ∀ (u ρ : ℝ), 0 < u → 0 < ρ → ρ ^ 2 = B ^ 2 + (b * u) ^ 2 →
      (B / ρ) ^ 2 + (b * u / ρ - 1) ^ 2 ≤ (B / (b * u)) ^ 2 := by
    intro u ρ hu hρpos hρsq
    set Y : Fin 2 → ℝ := pair2 (B / (b * u)) 1
    set E : Fin 2 → ℝ := pair2 0 1
    have hY_nsq : eucNormSq Y = (ρ / (b * u)) ^ 2 := by
      rw [eucNormSq_pair2, one_pow, div_pow, div_pow, hρsq, add_div,
        div_self (pow_ne_zero 2 (ne_of_gt (mul_pos hbpos hu)))]
    have hY_n : eucNorm Y = ρ / (b * u) := by
      unfold eucNorm; rw [hY_nsq, Real.sqrt_sq (le_of_lt (div_pos hρpos (mul_pos hbpos hu)))]
    have hE_n : eucNorm E = 1 := by
      unfold eucNorm; rw [eucNormSq_pair2]; norm_num
    have hY_ge1 : 1 ≤ eucNorm Y := by
      rw [hY_n, le_div_iff₀ (mul_pos hbpos hu), one_mul]
      exact le_of_sq_le_sq_nonneg (le_of_lt hρpos) (by nlinarith [hρsq, sq_nonneg B])
    have hY_ne : Y ≠ 0 := by
      intro h0; have h := congrFun h0 1; dsimp only [Y] at h; rw [pair2_one] at h
      change (1 : ℝ) = 0 at h; norm_num at h
    have hE_ne : E ≠ 0 := by
      intro h0; have h := congrFun h0 1; dsimp only [E] at h; rw [pair2_one] at h
      change (1 : ℝ) = 0 at h; norm_num at h
    have hchord := (normalized_chord_identity Y E hY_ne hE_ne).1
    have hunit_eq : eucNormSq (fun i => Y i / eucNorm Y - E i / eucNorm E) =
        (B / ρ) ^ 2 + (b * u / ρ - 1) ^ 2 := by
      unfold eucNormSq
      rw [Fin.sum_univ_two]
      dsimp only [Y, E]
      rw [pair2_zero, pair2_zero, pair2_one, pair2_one, hY_n, hE_n,
        zero_div, sub_zero, div_one,
        div_div_div_cancel_aux (ne_of_gt hρpos) (ne_of_gt (mul_pos hbpos hu)),
        one_div_div_aux (ne_of_gt hρpos) (ne_of_gt (mul_pos hbpos hu))]
    have hdiff_eq : eucNormSq (fun i => Y i - E i) = (B / (b * u)) ^ 2 := by
      rw [eucNormSq_pair2_sub]; ring
    rw [← hunit_eq]
    rw [hE_n, mul_one] at hchord
    have hstep : eucNorm Y * eucNormSq (fun i => Y i / eucNorm Y - E i / 1) ≤ (B / (b * u)) ^ 2 := by
      rw [← hdiff_eq]; nlinarith [hchord, sq_nonneg (eucNorm Y - 1)]
    have h1 : eucNormSq (fun i => Y i / eucNorm Y - E i / eucNorm E) =
        eucNormSq (fun i => Y i / eucNorm Y - E i / 1) := by rw [hE_n]
    rw [h1]
    nlinarith [eucNormSq_nonneg (fun i => Y i / eucNorm Y - E i / 1)]
  constructor
  · intro z hz
    set u := z - rayCenter h₀ r
    have hu : 0 < u := sub_pos.mpr hz
    set ρ := rayDenom ε h₀ r z
    rcases centered_ray_decomposition (D := D) ε h₀ r hr z with ⟨hpr, hdec, _, hden⟩
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by
      rw [hden]; exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u)))
    have hρsq : ρ ^ 2 = B ^ 2 + (b * u) ^ 2 := by
      dsimp only [ρ, rayDenom]
      rw [Real.sq_sqrt (by rw [hden]; linarith [mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u)]),
        hden, hBsq, ← hbsq]; ring
    have hrew : (fun i => rmsRay ε h₀ r z i - Real.sqrt (D : ℝ) * v i) =
        fun i => Real.sqrt (D : ℝ) * ((1 / ρ) * p i + (u / ρ - 1 / b) * r i) := by
      funext i
      change Real.sqrt (D : ℝ) * rayVec h₀ r z i / ρ - Real.sqrt (D : ℝ) * (r i / b) = _
      rw [hdec]; ring
    have hnsq_le : eucNormSq (fun i => rmsRay ε h₀ r z i - Real.sqrt (D : ℝ) * v i) ≤
        (D : ℝ) * ((B / ρ) ^ 2 + (b * u / ρ - 1) ^ 2) := by
      rw [hrew, eucNormSq_smul, Real.sq_sqrt (le_of_lt hDr), eucNormSq_add, eucNormSq_smul,
        eucNormSq_smul, eucDot_smul_left, eucDot_smul_right, hpr]
      have h1 : (1 / ρ) ^ 2 * eucNormSq p ≤ (B / ρ) ^ 2 := by
        have : (B / ρ) ^ 2 = (1 / ρ) ^ 2 * B ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hAp_le (sq_nonneg _)
      have h2 : (u / ρ - 1 / b) ^ 2 * eucNormSq r = (b * u / ρ - 1) ^ 2 := by
        rw [← hbsq]
        have : (u / ρ - 1 / b) * b = b * u / ρ - 1 := by
          rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hbpos)]; ring
        calc (u / ρ - 1 / b) ^ 2 * b ^ 2 = ((u / ρ - 1 / b) * b) ^ 2 := by ring
          _ = (b * u / ρ - 1) ^ 2 := by rw [this]
      nlinarith [hDr]
    have hsq_bound : eucNormSq (fun i => rmsRay ε h₀ r z i - Real.sqrt (D : ℝ) * v i) ≤
        (Real.sqrt (D : ℝ) * (B / (b * u))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hDr)]
      exact le_trans hnsq_le (mul_le_mul_of_nonneg_left (hpair_end u ρ hu hρpos hρsq) (le_of_lt hDr))
    unfold eucNorm
    calc Real.sqrt (eucNormSq (fun i => rmsRay ε h₀ r z i - Real.sqrt (D : ℝ) * v i))
        ≤ Real.sqrt ((Real.sqrt (D : ℝ) * (B / (b * u))) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt (D : ℝ) * (B / (b * u)) :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (le_of_lt hBpos) (le_of_lt (mul_pos hbpos hu))))
  · intro z hz
    set u' := rayCenter h₀ r - z
    have hu' : 0 < u' := sub_pos.mpr hz
    set ρ := rayDenom ε h₀ r z
    rcases centered_ray_decomposition (D := D) ε h₀ r hr z with ⟨hpr, hdec, _, hden⟩
    have hρ_raw : 0 < eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε := by
      rw [hden]; exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg _))
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρ_raw
    have hρsq : ρ ^ 2 = B ^ 2 + (b * u') ^ 2 := by
      dsimp only [ρ, rayDenom]
      rw [Real.sq_sqrt (le_of_lt hρ_raw), hden, hBsq, ← hbsq]; dsimp only [u']; ring
    have hrew : (fun i => rmsRay ε h₀ r z i - (-(Real.sqrt (D : ℝ) * v i))) =
        fun i => Real.sqrt (D : ℝ) * ((1 / ρ) * p i + (-(u' / ρ) + 1 / b) * r i) := by
      funext i
      change Real.sqrt (D : ℝ) * rayVec h₀ r z i / ρ - (-(Real.sqrt (D : ℝ) * (r i / b))) = _
      rw [hdec]; dsimp only [u']; ring
    have hnsq_le : eucNormSq (fun i => rmsRay ε h₀ r z i - (-(Real.sqrt (D : ℝ) * v i))) ≤
        (D : ℝ) * ((B / ρ) ^ 2 + (b * u' / ρ - 1) ^ 2) := by
      rw [hrew, eucNormSq_smul, Real.sq_sqrt (le_of_lt hDr), eucNormSq_add, eucNormSq_smul,
        eucNormSq_smul, eucDot_smul_left, eucDot_smul_right, hpr]
      have h1 : (1 / ρ) ^ 2 * eucNormSq p ≤ (B / ρ) ^ 2 := by
        have : (B / ρ) ^ 2 = (1 / ρ) ^ 2 * B ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hAp_le (sq_nonneg _)
      have h2 : (-(u' / ρ) + 1 / b) ^ 2 * eucNormSq r = (b * u' / ρ - 1) ^ 2 := by
        rw [← hbsq]
        have : (-(u' / ρ) + 1 / b) * b = -(b * u' / ρ - 1) := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hbpos)]; ring
        calc (-(u' / ρ) + 1 / b) ^ 2 * b ^ 2 = ((-(u' / ρ) + 1 / b) * b) ^ 2 := by ring
          _ = (-(b * u' / ρ - 1)) ^ 2 := by rw [this]
          _ = (b * u' / ρ - 1) ^ 2 := by ring
      nlinarith [hDr]
    have hsq_bound : eucNormSq (fun i => rmsRay ε h₀ r z i - (-(Real.sqrt (D : ℝ) * v i))) ≤
        (Real.sqrt (D : ℝ) * (B / (b * u'))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hDr)]
      exact le_trans hnsq_le (mul_le_mul_of_nonneg_left (hpair_end u' ρ hu' hρpos hρsq) (le_of_lt hDr))
    unfold eucNorm
    calc Real.sqrt (eucNormSq (fun i => rmsRay ε h₀ r z i - (-(Real.sqrt (D : ℝ) * v i))))
        ≤ Real.sqrt ((Real.sqrt (D : ℝ) * (B / (b * u'))) ^ 2) := Real.sqrt_le_sqrt hsq_bound
      _ = Real.sqrt (D : ℝ) * (B / (b * u')) :=
          Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (le_of_lt hBpos) (le_of_lt (mul_pos hbpos hu'))))

/-! ## Section 4: Threshold Heads, Margin Collapse & Two-Column Linear Injection -/

/-- Optimal unit homogeneous linear threshold head `w_τ` orthogonal to `h(τ)`. -/
noncomputable def optThresholdHead {D : ℕ} (h₀ r : Fin D → ℝ) (τ : ℝ) : Fin D → ℝ :=
  let p := rayPerp h₀ r
  let A := eucNorm p
  let b := eucNorm r
  let s := τ - rayCenter h₀ r
  let H := Real.sqrt (eucNormSq p + eucNormSq r * s ^ 2)
  fun i => (A * (r i / b) - b * s * (p i / A)) / H

/-- **Theorem 17 (`threshold_head_optimal`)**:
In the nondegenerate case (`p ≠ 0`, `r ≠ 0`, `D > 0`, `ε ≥ 0`, `L > 0`), for EVERY finite
threshold `τ ∈ ℝ`:
1. `w_τ` is a unit vector strictly orthogonal to `h(τ)`;
2. `L · ⟨w_τ, γ_ε(z)⟩ = √D · L · ‖p‖₂ · ‖r‖₂ · (z - τ) / (H · ρ(z))`, so `0 ≤ g_τ(z) ↔ τ ≤ z`
   (a single normalized ray CAN place a threshold at any finite `τ`);
3. among all homogeneous heads `w` with `‖w‖₂ ≤ L` and `⟨w, h(τ)⟩ = 0`, `L · w_τ` attains the
   exact maximum numerator slope `⟨w, r⟩ ≤ L · ‖p‖₂ · ‖r‖₂ / H`. -/
theorem threshold_head_optimal {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0) (hp : rayPerp h₀ r ≠ 0)
    (L : ℝ) (hL : 0 < L) (τ : ℝ) :
    let p := rayPerp h₀ r
    let s := τ - rayCenter h₀ r
    let H := Real.sqrt (eucNormSq p + eucNormSq r * s ^ 2)
    let wτ := optThresholdHead h₀ r τ
    eucNormSq wτ = 1 ∧
    eucDot wτ (rayVec h₀ r τ) = 0 ∧
    (∀ z : ℝ, L * eucDot wτ (rmsRay ε h₀ r z) =
        Real.sqrt (D : ℝ) * L * eucNorm p * eucNorm r * (z - τ) / (H * rayDenom ε h₀ r z) ∧
      (0 ≤ L * eucDot wτ (rmsRay ε h₀ r z) ↔ τ ≤ z)) ∧
    (∀ w : Fin D → ℝ, eucNorm w ≤ L → eucDot w (rayVec h₀ r τ) = 0 →
      eucDot w r ≤ L * eucNorm p * eucNorm r / H) ∧
    L * eucDot wτ r = L * eucNorm p * eucNorm r / H := by
  dsimp only
  set p := rayPerp h₀ r
  set A := eucNorm p
  set b := eucNorm r
  set s := τ - rayCenter h₀ r
  set H := Real.sqrt (eucNormSq p + eucNormSq r * s ^ 2)
  set wτ := optThresholdHead h₀ r τ
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hApos : 0 < A := eucNorm_pos_of_ne_zero hp
  have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
  have hAne : A ≠ 0 := ne_of_gt hApos
  have hbne : b ≠ 0 := ne_of_gt hbpos
  have hAsq : A ^ 2 = eucNormSq p := eucNorm_sq p
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  have hHsq_pos : 0 < eucNormSq p + eucNormSq r * s ^ 2 :=
    add_pos_of_pos_of_nonneg (eucNormSq_pos_of_ne_zero hp)
      (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg s))
  have hHpos : 0 < H := Real.sqrt_pos.mpr hHsq_pos
  have hHne : H ≠ 0 := ne_of_gt hHpos
  have hHsq : H ^ 2 = eucNormSq p + eucNormSq r * s ^ 2 := Real.sq_sqrt (le_of_lt hHsq_pos)
  rcases centered_ray_decomposition (D := D) ε h₀ r hr τ with ⟨hpr, hdecτ, _, _⟩
  have hwτ_rew : wτ = fun i => (A / (H * b)) * r i - (b * s / (H * A)) * p i := by
    funext i; unfold wτ optThresholdHead; dsimp only [p, A, b, s, H]; ring
  have hwτ_unit : eucNormSq wτ = 1 := by
    rw [hwτ_rew, eucNormSq_sub, eucNormSq_smul, eucNormSq_smul, eucDot_smul_left, eucDot_smul_right,
      eucDot_comm r p, hpr, ← hAsq, ← hbsq]
    have h1 : (A / (H * b)) ^ 2 * b ^ 2 = A ^ 2 / H ^ 2 := by
      rw [div_pow, mul_pow, eq_div_iff (pow_ne_zero 2 hHne)]
      have hc : A ^ 2 / (H ^ 2 * b ^ 2) * b ^ 2 * H ^ 2 =
          A ^ 2 / (H ^ 2 * b ^ 2) * (H ^ 2 * b ^ 2) := by ring
      rw [hc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hHne) (pow_ne_zero 2 hbne))]
    have h2 : (b * s / (H * A)) ^ 2 * A ^ 2 = b ^ 2 * s ^ 2 / H ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, eq_div_iff (pow_ne_zero 2 hHne)]
      have hc : b ^ 2 * s ^ 2 / (H ^ 2 * A ^ 2) * A ^ 2 * H ^ 2 =
          b ^ 2 * s ^ 2 / (H ^ 2 * A ^ 2) * (H ^ 2 * A ^ 2) := by ring
      rw [hc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hHne) (pow_ne_zero 2 hAne))]
    rw [h1, h2]
    have hsub0 : A ^ 2 / H ^ 2 - 2 * (A / (H * b) * (b * s / (H * A) * 0)) + b ^ 2 * s ^ 2 / H ^ 2 =
        (A ^ 2 + b ^ 2 * s ^ 2) / H ^ 2 := by ring
    rw [hsub0, hAsq, hbsq, ← hHsq, div_self (pow_ne_zero 2 hHne)]
  have hwτ_dot_r : eucDot wτ r = A * b / H := by
    rw [hwτ_rew, eucDot_comm, eucDot_sub_right, eucDot_smul_right, eucDot_smul_right,
      eucDot_self, eucDot_comm r p, hpr, ← hbsq, eq_div_iff hHne]
    have hc : (A / (H * b) * b ^ 2 - b * s / (H * A) * 0) * H = A * b := by
      rw [mul_zero, sub_zero]
      calc A / (H * b) * b ^ 2 * H = A / (H * b) * (H * b) * b := by ring
        _ = A * b := by rw [div_mul_cancel₀ _ (mul_ne_zero hHne hbne)]
    exact hc
  have hwτ_dot_p : eucDot wτ p = -(b * s * A / H) := by
    rw [hwτ_rew, eucDot_comm, eucDot_sub_right, eucDot_smul_right, eucDot_smul_right,
      hpr, eucDot_self, ← hAsq]
    have hc : (A / (H * b) * 0 - b * s / (H * A) * A ^ 2) * H = -(b * s * A) := by
      rw [mul_zero, zero_sub, neg_mul]
      calc -(b * s / (H * A) * A ^ 2 * H) = -(b * s / (H * A) * (H * A) * A) := by ring
        _ = -(b * s * A) := by rw [div_mul_cancel₀ _ (mul_ne_zero hHne hAne)]
    rw [← neg_div, eq_div_iff hHne]
    exact hc
  have hwτ_orth : eucDot wτ (rayVec h₀ r τ) = 0 := by
    rw [hdecτ, eucDot_add_right, eucDot_smul_right, hwτ_dot_p, hwτ_dot_r]
    ring
  have hscore : ∀ z : ℝ,
      L * eucDot wτ (rmsRay ε h₀ r z) =
        Real.sqrt (D : ℝ) * L * A * b * (z - τ) / (H * rayDenom ε h₀ r z) ∧
      (0 ≤ L * eucDot wτ (rmsRay ε h₀ r z) ↔ τ ≤ z) := by
    intro z
    rcases centered_ray_decomposition (D := D) ε h₀ r hr z with ⟨_, hdecz, _, hdenz⟩
    have hρpos : 0 < rayDenom ε h₀ r z := Real.sqrt_pos.mpr (by
      rw [hdenz]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (eucNormSq_pos_of_ne_zero hp) (mul_nonneg (le_of_lt hDr) hε))
        (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg _)))
    have hγ_smul : rmsRay ε h₀ r z =
        fun i => (Real.sqrt (D : ℝ) / rayDenom ε h₀ r z) * (p i + (z - rayCenter h₀ r) * r i) := by
      funext i
      change Real.sqrt (D : ℝ) * rayVec h₀ r z i / rayDenom ε h₀ r z = _
      rw [hdecz]; ring
    have heq : L * eucDot wτ (rmsRay ε h₀ r z) =
        Real.sqrt (D : ℝ) * L * A * b * (z - τ) / (H * rayDenom ε h₀ r z) := by
      rw [hγ_smul, eucDot_smul_right, eucDot_add_right, eucDot_smul_right, hwτ_dot_p, hwτ_dot_r]
      have hzu : z - rayCenter h₀ r - s = z - τ := by dsimp only [s]; ring
      calc L * (Real.sqrt (D : ℝ) / rayDenom ε h₀ r z *
              (-(b * s * A / H) + (z - rayCenter h₀ r) * (A * b / H)))
          = Real.sqrt (D : ℝ) * L * A * b * (z - rayCenter h₀ r - s) / (H * rayDenom ε h₀ r z) := by ring
        _ = Real.sqrt (D : ℝ) * L * A * b * (z - τ) / (H * rayDenom ε h₀ r z) := by rw [hzu]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hfac_pos : 0 < Real.sqrt (D : ℝ) * L * A * b / (H * rayDenom ε h₀ r z) :=
      div_pos (mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hDr) hL) hApos) hbpos)
        (mul_pos hHpos hρpos)
    have hsplit : Real.sqrt (D : ℝ) * L * A * b * (z - τ) / (H * rayDenom ε h₀ r z) =
        (Real.sqrt (D : ℝ) * L * A * b / (H * rayDenom ε h₀ r z)) * (z - τ) := by ring
    rw [hsplit]
    constructor
    · intro hnn
      have : 0 ≤ z - τ := by nlinarith
      linarith
    · intro hτz
      exact mul_nonneg (le_of_lt hfac_pos) (sub_nonneg.mpr hτz)
  have hopt : ∀ w : Fin D → ℝ, eucNorm w ≤ L → eucDot w (rayVec h₀ r τ) = 0 →
      eucDot w r ≤ L * A * b / H := by
    intro w hwL hw0
    have hproj : r = fun i => (A * b / H) * wτ i + (s * b ^ 2 / H ^ 2) * rayVec h₀ r τ i := by
      funext i
      rw [hwτ_rew, hdecτ]
      have h1 : A * b / H * (A / (H * b) * r i - b * s / (H * A) * p i) =
          (A ^ 2 / H ^ 2) * r i - (b ^ 2 * s / H ^ 2) * p i := by
        have ha : A * b / H * (A / (H * b)) = A ^ 2 / H ^ 2 := by
          rw [div_mul_div_comm]
          have hnum : A * b * A = A ^ 2 * b := by ring
          have hden : H * (H * b) = H ^ 2 * b := by ring
          rw [hnum, hden, mul_div_mul_right_aux (pow_ne_zero 2 hHne) hbne]
        have hb : A * b / H * (b * s / (H * A)) = b ^ 2 * s / H ^ 2 := by
          rw [div_mul_div_comm]
          have hnum : A * b * (b * s) = (b ^ 2 * s) * A := by ring
          have hden : H * (H * A) = H ^ 2 * A := by ring
          rw [hnum, hden, mul_div_mul_right_aux (pow_ne_zero 2 hHne) hAne]
        rw [mul_sub, ← mul_assoc, ← mul_assoc, ha, hb]
      rw [h1]
      have hcoeff : A ^ 2 / H ^ 2 + s * b ^ 2 / H ^ 2 * s = 1 := by
        have : A ^ 2 / H ^ 2 + s * b ^ 2 / H ^ 2 * s = (A ^ 2 + b ^ 2 * s ^ 2) / H ^ 2 := by ring
        rw [this, hAsq, hbsq, ← hHsq, div_self (pow_ne_zero 2 hHne)]
      have hcomb :
          A ^ 2 / H ^ 2 * r i - b ^ 2 * s / H ^ 2 * p i + s * b ^ 2 / H ^ 2 * (p i + s * r i) =
            (A ^ 2 / H ^ 2 + s * b ^ 2 / H ^ 2 * s) * r i := by ring
      rw [hcomb, hcoeff, one_mul]
    have hwr : eucDot w r = (A * b / H) * eucDot w wτ := by
      conv_lhs => rw [hproj]
      rw [eucDot_add_right, eucDot_smul_right, eucDot_smul_right, hw0]
      ring
    rw [hwr]
    have hcs : eucDot w wτ ≤ eucNorm w * eucNorm wτ :=
      le_trans (le_abs_self _) (abs_eucDot_le w wτ)
    have hwτ_n : eucNorm wτ = 1 := by unfold eucNorm; rw [hwτ_unit, Real.sqrt_one]
    rw [hwτ_n, mul_one] at hcs
    have hstep := mul_le_mul_of_nonneg_left (le_trans hcs hwL)
      (div_nonneg (mul_nonneg (le_of_lt hApos) (le_of_lt hbpos)) (le_of_lt hHpos))
    have hrew : A * b / H * L = L * A * b / H := by ring
    exact le_trans hstep (le_of_eq hrew)
  have hattain : L * eucDot wτ r = L * A * b / H := by rw [hwτ_dot_r]; ring
  exact ⟨hwτ_unit, hwτ_orth, hscore, hopt, hattain⟩

private lemma tail_ratio_bound {B b s u ρ : ℝ}
    (hb : 0 < b) (hu1 : 1 ≤ u) (hρpos : 0 < ρ)
    (hρsq : ρ ^ 2 = B ^ 2 + (b * u) ^ 2) :
    |(b * (u - s) - ρ) / ρ| ≤ (|s| + B ^ 2 / (2 * b ^ 2)) / u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu1
  have hbu_pos : 0 < b * u := mul_pos hb hu_pos
  have h2bu_pos : 0 < 2 * b * u := mul_pos (mul_pos (by norm_num) hb) hu_pos
  have hρ_ge_bu : b * u ≤ ρ :=
    le_of_sq_le_sq_nonneg (le_of_lt hρpos) (by linarith only [hρsq, sq_nonneg B])
  have hsum_pos : 0 < ρ + b * u := add_pos hρpos hbu_pos
  have hnum_split : b * (u - s) - ρ = -(b * s) - B ^ 2 / (ρ + b * u) := by
    have hrat : ρ - b * u = B ^ 2 / (ρ + b * u) := by
      rw [eq_div_iff (ne_of_gt hsum_pos)]
      calc (ρ - b * u) * (ρ + b * u) = ρ ^ 2 - (b * u) ^ 2 := by ring
        _ = B ^ 2 := by linarith only [hρsq]
    have hrew : b * (u - s) - ρ = -(b * s) - (ρ - b * u) := by ring
    rw [hrew, hrat]
  rw [hnum_split, abs_div, abs_of_nonneg (le_of_lt hρpos)]
  have htri : |-(b * s) - B ^ 2 / (ρ + b * u)| ≤ b * |s| + B ^ 2 / (2 * b * u) := by
    have h1 := abs_sub_le_aux (-(b * s)) (B ^ 2 / (ρ + b * u))
    have h2 : |-(b * s)| = b * |s| := by
      rw [abs_neg, abs_mul, abs_of_nonneg (le_of_lt hb)]
    have h3 : |B ^ 2 / (ρ + b * u)| = B ^ 2 / (ρ + b * u) :=
      abs_of_nonneg (div_nonneg (sq_nonneg B) (le_of_lt hsum_pos))
    have h4 : B ^ 2 / (ρ + b * u) ≤ B ^ 2 / (2 * b * u) := by
      rw [div_le_div_iff₀ hsum_pos h2bu_pos]
      have h2le : 2 * b * u ≤ ρ + b * u := by linarith only [hρ_ge_bu]
      exact mul_le_mul_of_nonneg_left h2le (sq_nonneg B)
    linarith only [h1, h2, h3, h4]
  have hdiv1 : |-(b * s) - B ^ 2 / (ρ + b * u)| / ρ ≤ (b * |s| + B ^ 2 / (2 * b * u)) / (b * u) := by
    rw [div_le_div_iff₀ hρpos hbu_pos]
    have hstep1 : |-(b * s) - B ^ 2 / (ρ + b * u)| * (b * u) ≤
        (b * |s| + B ^ 2 / (2 * b * u)) * (b * u) :=
      mul_le_mul_of_nonneg_right htri (le_of_lt hbu_pos)
    have hstep2 : (b * |s| + B ^ 2 / (2 * b * u)) * (b * u) ≤
        (b * |s| + B ^ 2 / (2 * b * u)) * ρ :=
      mul_le_mul_of_nonneg_left hρ_ge_bu
        (add_nonneg (mul_nonneg (le_of_lt hb) (abs_nonneg s))
          (div_nonneg (sq_nonneg B) (le_of_lt h2bu_pos)))
    exact le_trans hstep1 hstep2
  have hdiv2 : (b * |s| + B ^ 2 / (2 * b * u)) / (b * u) =
      |s| / u + B ^ 2 / (2 * b ^ 2 * u ^ 2) := by
    rw [add_div]
    have ha : b * |s| / (b * u) = |s| / u := by
      rw [mul_comm b |s|, mul_comm b u, mul_div_mul_right_aux (ne_of_gt hu_pos) (ne_of_gt hb)]
    have hb' : B ^ 2 / (2 * b * u) / (b * u) = B ^ 2 / (2 * b ^ 2 * u ^ 2) := by
      rw [div_div, show (2 * b * u) * (b * u) = 2 * b ^ 2 * u ^ 2 by ring]
    rw [ha, hb']
  have hdiv3 : B ^ 2 / (2 * b ^ 2 * u ^ 2) ≤ B ^ 2 / (2 * b ^ 2) / u := by
    have h2b2_pos : 0 < 2 * b ^ 2 := mul_pos (by norm_num) (pow_pos hb 2)
    rw [div_div, div_le_div_iff₀ (mul_pos h2b2_pos (pow_pos hu_pos 2)) (mul_pos h2b2_pos hu_pos)]
    have hu2 : u ≤ u ^ 2 := by
      calc u = u * 1 := by ring
        _ ≤ u * u := mul_le_mul_of_nonneg_left hu1 (le_of_lt hu_pos)
        _ = u ^ 2 := by ring
    have hl : B ^ 2 * (2 * b ^ 2 * u) = (B ^ 2 * (2 * b ^ 2)) * u := by ring
    have hr : B ^ 2 * (2 * b ^ 2 * u ^ 2) = (B ^ 2 * (2 * b ^ 2)) * u ^ 2 := by ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left hu2 (mul_nonneg (sq_nonneg B) (le_of_lt h2b2_pos))
  have hsum_eq : |s| / u + B ^ 2 / (2 * b ^ 2) / u = (|s| + B ^ 2 / (2 * b ^ 2)) / u := by
    rw [add_div]
  linarith only [hdiv1, hdiv2, hdiv3, hsum_eq]

/-- **Theorem 18 (`threshold_slope_and_tail`)**:
Exact crossing-slope and outward tail-margin collapse of the optimal threshold head `g_τ`
(and outward margin ceiling for any nonlinear `L`-Lipschitz readout):
1. Exact crossing slope `L · ⟨w_τ, γ'_ε(τ)⟩ = √D · L · ‖p‖₂ · ‖r‖₂ / (H · ρ(τ))`, bounded by
   `√D · L · ‖p‖₂ / (‖r‖₂ · s²)` for `s = τ - z* ≠ 0`;
2. On the outward side (`s ≥ 0`), `g_τ(z) < √D · L · ‖p‖₂ / H` for every `z > τ`;
3. Exact right-tail limit `lim_{z → +∞} g_τ(z) = √D · L · ‖p‖₂ / H` for every `τ ∈ ℝ`;
4. For ANY `L`-Lipschitz readout `f` with `f(γ_ε(τ)) = 0` and `s = τ - z* > 0`,
   `|f(γ_ε(z))| ≤ √D · L · B / (‖r‖₂ · s)` for every `z ≥ τ`. -/
theorem threshold_slope_and_tail {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r : Fin D → ℝ) (hr : r ≠ 0) (hp : rayPerp h₀ r ≠ 0)
    (L : ℝ) (hL : 0 < L) (τ : ℝ) :
    let p := rayPerp h₀ r
    let s := τ - rayCenter h₀ r
    let H := Real.sqrt (eucNormSq p + eucNormSq r * s ^ 2)
    let B := Real.sqrt (eucNormSq p + (D : ℝ) * ε)
    let wτ := optThresholdHead h₀ r τ
    L * eucDot wτ (rmsRayDeriv ε h₀ r τ) =
      Real.sqrt (D : ℝ) * L * eucNorm p * eucNorm r / (H * rayDenom ε h₀ r τ) ∧
    (s ≠ 0 →
      L * eucDot wτ (rmsRayDeriv ε h₀ r τ) ≤
        Real.sqrt (D : ℝ) * L * eucNorm p / (eucNorm r * s ^ 2)) ∧
    (0 ≤ s → ∀ z : ℝ, τ < z →
      L * eucDot wτ (rmsRay ε h₀ r z) < Real.sqrt (D : ℝ) * L * eucNorm p / H) ∧
    (∀ δ > 0, ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z →
      |L * eucDot wτ (rmsRay ε h₀ r z) - Real.sqrt (D : ℝ) * L * eucNorm p / H| < δ) ∧
    (0 < s → ∀ f : (Fin D → ℝ) → ℝ, IsLipschitzReadout f L →
      f (rmsRay ε h₀ r τ) = 0 → ∀ z : ℝ, τ ≤ z →
      |f (rmsRay ε h₀ r z)| ≤ Real.sqrt (D : ℝ) * L * B / (eucNorm r * s)) := by
  dsimp only
  set p := rayPerp h₀ r
  set A := eucNorm p
  set b := eucNorm r
  set s := τ - rayCenter h₀ r
  set H := Real.sqrt (eucNormSq p + eucNormSq r * s ^ 2)
  set Bsq := eucNormSq p + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  set wτ := optThresholdHead h₀ r τ
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hApos : 0 < A := eucNorm_pos_of_ne_zero hp
  have hbpos : 0 < b := eucNorm_pos_of_ne_zero hr
  have hbsq : b ^ 2 = eucNormSq r := eucNorm_sq r
  have hB : 0 < Bsq := add_pos_of_pos_of_nonneg (eucNormSq_pos_of_ne_zero hp)
    (mul_nonneg (le_of_lt hDr) hε)
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB)
  have hHsq_pos : 0 < eucNormSq p + eucNormSq r * s ^ 2 :=
    add_pos_of_pos_of_nonneg (eucNormSq_pos_of_ne_zero hp)
      (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg s))
  have hHpos : 0 < H := Real.sqrt_pos.mpr hHsq_pos
  have hHsq : H ^ 2 = eucNormSq p + eucNormSq r * s ^ 2 := Real.sq_sqrt (le_of_lt hHsq_pos)
  rcases threshold_head_optimal hD ε hε h₀ r hr hp L hL τ with
    ⟨_, hwτ_orth, hscore, _, hwτ_r⟩
  have hwτ_dot_r : eucDot wτ r = A * b / H := by
    have : L * eucDot wτ r = L * (A * b / H) := by rw [hwτ_r]; ring
    exact mul_left_cancel₀ (ne_of_gt hL) this
  have hwτ_dot_p : eucDot wτ p = -(b * s * A / H) := by
    have hdecτ := (centered_ray_decomposition (D := D) ε h₀ r hr τ).2.1
    rw [hdecτ, eucDot_add_right, eucDot_smul_right] at hwτ_orth
    change eucDot wτ p + s * eucDot wτ r = 0 at hwτ_orth
    rw [hwτ_dot_r] at hwτ_orth
    have hrew : s * (A * b / H) = b * s * A / H := by ring
    linarith only [hwτ_orth, hrew]
  have hρτ_raw : 0 < eucNormSq (rayVec h₀ r τ) + (D : ℝ) * ε := by
    rw [rayDenom_sq_centered ε h₀ r hr τ]
    exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg s))
  have hρτ_pos : 0 < rayDenom ε h₀ r τ := Real.sqrt_pos.mpr hρτ_raw
  have hρτ_sq : rayDenom ε h₀ r τ ^ 2 = Bsq + eucNormSq r * s ^ 2 := by
    unfold rayDenom
    rw [Real.sq_sqrt (le_of_lt hρτ_raw), rayDenom_sq_centered ε h₀ r hr τ]
  have hslope : L * eucDot wτ (rmsRayDeriv ε h₀ r τ) =
      Real.sqrt (D : ℝ) * L * A * b / (H * rayDenom ε h₀ r τ) := by
    have hder : rmsRayDeriv ε h₀ r τ =
        fun i => (Real.sqrt (D : ℝ) / rayDenom ε h₀ r τ ^ 3) * (Bsq * r i - eucNormSq r * s * p i) := by
      funext i; unfold rmsRayDeriv; dsimp only [p, Bsq, s]; ring
    rw [hder, eucDot_smul_right, eucDot_sub_right, eucDot_smul_right, eucDot_smul_right,
      hwτ_dot_r, hwτ_dot_p]
    have hcomb : Bsq * (A * b / H) - eucNormSq r * s * -(b * s * A / H) =
        (Bsq + eucNormSq r * s ^ 2) * (A * b / H) := by ring
    rw [hcomb, ← hρτ_sq]
    have hρne : rayDenom ε h₀ r τ ≠ 0 := ne_of_gt hρτ_pos
    have hHne : H ≠ 0 := ne_of_gt hHpos
    rw [eq_div_iff (mul_ne_zero hHne hρne)]
    calc L * (Real.sqrt (D : ℝ) / rayDenom ε h₀ r τ ^ 3 * (rayDenom ε h₀ r τ ^ 2 * (A * b / H))) *
          (H * rayDenom ε h₀ r τ)
        = Real.sqrt (D : ℝ) * L * A * b *
            ((rayDenom ε h₀ r τ ^ 2 * rayDenom ε h₀ r τ) / rayDenom ε h₀ r τ ^ 3) * (H / H) := by ring
      _ = Real.sqrt (D : ℝ) * L * A * b := by
          have h3 : rayDenom ε h₀ r τ ^ 2 * rayDenom ε h₀ r τ = rayDenom ε h₀ r τ ^ 3 := by ring
          rw [h3, div_self (pow_ne_zero 3 hρne), div_self hHne, mul_one, mul_one]
  have hslope_le : s ≠ 0 →
      L * eucDot wτ (rmsRayDeriv ε h₀ r τ) ≤ Real.sqrt (D : ℝ) * L * A / (b * s ^ 2) := by
    intro hsne
    rw [hslope]
    have hHge : b * |s| ≤ H := by
      have : (b * |s|) ^ 2 ≤ H ^ 2 := by
        rw [mul_pow, sq_abs, hHsq, hbsq]; linarith only [eucNormSq_nonneg p]
      exact le_of_sq_le_sq_nonneg (le_of_lt hHpos) this
    have hρge : b * |s| ≤ rayDenom ε h₀ r τ := by
      have : (b * |s|) ^ 2 ≤ rayDenom ε h₀ r τ ^ 2 := by
        rw [mul_pow, sq_abs, hρτ_sq, hbsq]; linarith only [hB]
      exact le_of_sq_le_sq_nonneg (le_of_lt hρτ_pos) this
    have hprod_ge : b ^ 2 * s ^ 2 ≤ H * rayDenom ε h₀ r τ := by
      have h1 : (b * |s|) * (b * |s|) ≤ H * rayDenom ε h₀ r τ :=
        mul_le_mul hHge hρge (mul_nonneg (le_of_lt hbpos) (abs_nonneg s)) (le_of_lt hHpos)
      have h2 : (b * |s|) * (b * |s|) = b ^ 2 * s ^ 2 := by
        calc (b * |s|) * (b * |s|) = b ^ 2 * |s| ^ 2 := by ring
          _ = b ^ 2 * s ^ 2 := by rw [sq_abs]
      linarith only [h1, h2]
    rw [div_le_div_iff₀ (mul_pos hHpos hρτ_pos) (mul_pos hbpos (sq_pos_ne hsne))]
    have hlhs : Real.sqrt (D : ℝ) * L * A * b * (b * s ^ 2) =
        Real.sqrt (D : ℝ) * L * A * (b ^ 2 * s ^ 2) := by ring
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left hprod_ge
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hL)) (le_of_lt hApos))
  have htail_lt : 0 ≤ s → ∀ z : ℝ, τ < z →
      L * eucDot wτ (rmsRay ε h₀ r z) < Real.sqrt (D : ℝ) * L * A / H := by
    intro hs0 z hz
    rw [(hscore z).1]
    set u := z - rayCenter h₀ r
    have hus : u - s = z - τ := by dsimp only [u, s]; ring
    have hu_pos : 0 < u := by linarith only [hs0, hz, hus]
    have hρ_raw : 0 < eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε := by
      rw [rayDenom_sq_centered ε h₀ r hr z]
      exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u))
    have hρpos : 0 < rayDenom ε h₀ r z := Real.sqrt_pos.mpr hρ_raw
    have hρsq : rayDenom ε h₀ r z ^ 2 = B ^ 2 + (b * u) ^ 2 := by
      unfold rayDenom
      rw [Real.sq_sqrt (le_of_lt hρ_raw), rayDenom_sq_centered ε h₀ r hr z, hBsq, ← hbsq]; ring
    have hbu_lt_ρ : b * u < rayDenom ε h₀ r z := by
      have hlt : (b * u) ^ 2 < rayDenom ε h₀ r z ^ 2 := by
        have hB2 : 0 < B ^ 2 := pow_pos hBpos 2
        linarith only [hρsq, hB2]
      calc b * u = Real.sqrt ((b * u) ^ 2) := (Real.sqrt_sq (le_of_lt (mul_pos hbpos hu_pos))).symm
        _ < Real.sqrt (rayDenom ε h₀ r z ^ 2) := sqrt_lt_sqrt_of_lt (sq_nonneg _) hlt
        _ = rayDenom ε h₀ r z := Real.sqrt_sq (le_of_lt hρpos)
    have hzt_le_u : z - τ ≤ u := by linarith only [hs0, hus]
    have hbzt_lt : b * (z - τ) < rayDenom ε h₀ r z :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hzt_le_u (le_of_lt hbpos)) hbu_lt_ρ
    rw [div_lt_div_iff₀ (mul_pos hHpos hρpos) hHpos]
    have hfac : 0 < Real.sqrt (D : ℝ) * L * A * H :=
      mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hDr) hL) hApos) hHpos
    have hlhs : Real.sqrt (D : ℝ) * L * A * b * (z - τ) * H =
        (Real.sqrt (D : ℝ) * L * A * H) * (b * (z - τ)) := by ring
    have hrhs : Real.sqrt (D : ℝ) * L * A * (H * rayDenom ε h₀ r z) =
        (Real.sqrt (D : ℝ) * L * A * H) * rayDenom ε h₀ r z := by ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left hbzt_lt hfac
  have htail_lim : ∀ δ > 0, ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z →
      |L * eucDot wτ (rmsRay ε h₀ r z) - Real.sqrt (D : ℝ) * L * A / H| < δ := by
    intro δ hδ
    set C0 : ℝ := Real.sqrt (D : ℝ) * L * A / H
    have hC0 : 0 < C0 := div_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hDr) hL) hApos) hHpos
    set U : ℝ := max 1 (C0 * (|s| + B ^ 2 / (2 * b ^ 2)) / δ + 1)
    have hUpos : 0 < U := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨rayCenter h₀ r + U, fun z hz => ?_⟩
    set u := z - rayCenter h₀ r
    have hu_ge : U ≤ u := by dsimp only [u]; linarith only [hz]
    have hu_pos : 0 < u := lt_of_lt_of_le hUpos hu_ge
    have hu_ge1 : 1 ≤ u := le_trans (le_max_left _ _) hu_ge
    set ρ := rayDenom ε h₀ r z
    have hρ_raw : 0 < eucNormSq (rayVec h₀ r z) + (D : ℝ) * ε := by
      rw [rayDenom_sq_centered ε h₀ r hr z]
      exact add_pos_of_pos_of_nonneg hB (mul_nonneg (eucNormSq_nonneg r) (sq_nonneg u))
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr hρ_raw
    have hρsq : ρ ^ 2 = B ^ 2 + (b * u) ^ 2 := by
      dsimp only [ρ, rayDenom]
      rw [Real.sq_sqrt (le_of_lt hρ_raw), rayDenom_sq_centered ε h₀ r hr z, hBsq, ← hbsq]; ring
    rw [(hscore z).1]
    have hdiff_fac :
        Real.sqrt (D : ℝ) * L * A * b * (z - τ) / (H * ρ) - C0 =
          C0 * ((b * (z - τ) - ρ) / ρ) := by
      dsimp only [C0]
      have hne : H * ρ ≠ 0 := ne_of_gt (mul_pos hHpos hρpos)
      have hHne : H ≠ 0 := ne_of_gt hHpos
      rw [show Real.sqrt (D : ℝ) * L * A / H * ((b * (z - τ) - ρ) / ρ) =
          Real.sqrt (D : ℝ) * L * A * (b * (z - τ) - ρ) / (H * ρ) by ring,
        eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne,
        show Real.sqrt (D : ℝ) * L * A / H * (H * ρ) =
          (Real.sqrt (D : ℝ) * L * A / H * H) * ρ by ring,
        div_mul_cancel₀ _ hHne]
      ring
    have hzt : z - τ = u - s := by dsimp only [u, s]; ring
    have hrat_le : |(b * (z - τ) - ρ) / ρ| ≤ (|s| + B ^ 2 / (2 * b ^ 2)) / u := by
      rw [hzt]
      exact tail_ratio_bound hbpos hu_ge1 hρpos hρsq
    rw [hdiff_fac, abs_mul, abs_of_nonneg (le_of_lt hC0)]
    have hprod_le : C0 * |(b * (z - τ) - ρ) / ρ| ≤ C0 * ((|s| + B ^ 2 / (2 * b ^ 2)) / u) :=
      mul_le_mul_of_nonneg_left hrat_le (le_of_lt hC0)
    have hlt_δ : C0 * ((|s| + B ^ 2 / (2 * b ^ 2)) / u) < δ := by
      rw [show C0 * ((|s| + B ^ 2 / (2 * b ^ 2)) / u) =
          C0 * (|s| + B ^ 2 / (2 * b ^ 2)) / u by ring, div_lt_iff₀ hu_pos]
      have hU2 : C0 * (|s| + B ^ 2 / (2 * b ^ 2)) / δ + 1 ≤ u :=
        le_trans (le_max_right _ _) hu_ge
      have hmul := mul_le_mul_of_nonneg_right hU2 (le_of_lt hδ)
      rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hδ)] at hmul
      have hmul_comm : u * δ = δ * u := mul_comm u δ
      linarith only [hmul, hmul_comm, hδ]
    exact lt_of_le_of_lt hprod_le hlt_δ
  have hout : 0 < s → ∀ f : (Fin D → ℝ) → ℝ, IsLipschitzReadout f L →
      f (rmsRay ε h₀ r τ) = 0 → ∀ z : ℝ, τ ≤ z →
      |f (rmsRay ε h₀ r z)| ≤ Real.sqrt (D : ℝ) * L * B / (b * s) := by
    intro hs f hf hfτ z hz
    rcases eq_or_lt_of_le hz with rfl | hlt
    · rw [hfτ, abs_zero]
      exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt hL)) (le_of_lt hBpos))
        (le_of_lt (mul_pos hbpos hs))
    · have hchord := ((ray_chord_same_side hD ε hε h₀ r hr hB).1 τ z hs hlt).1
      have hlip := hf.2 (rmsRay ε h₀ r z) (rmsRay ε h₀ r τ)
      rw [hfτ, sub_zero] at hlip
      have hu2 : 0 < z - rayCenter h₀ r := by
        have hus : z - rayCenter h₀ r - s = z - τ := by dsimp only [s]; ring
        linarith only [hs, hlt, hus]
      have hrec : 1 / s - 1 / (z - rayCenter h₀ r) ≤ 1 / s := by
        have hpos_r : 0 < 1 / (z - rayCenter h₀ r) := div_pos (by norm_num) hu2
        linarith only [hpos_r]
      have hstep : eucNorm (fun i => rmsRay ε h₀ r z i - rmsRay ε h₀ r τ i) ≤
          Real.sqrt (D : ℝ) * (B / b) * (1 / s) :=
        le_trans hchord (mul_le_mul_of_nonneg_left hrec
          (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (le_of_lt hBpos) (le_of_lt hbpos))))
      have hfin := le_trans hlip (mul_le_mul_of_nonneg_left hstep (le_of_lt hL))
      have hrew : L * (Real.sqrt (D : ℝ) * (B / b) * (1 / s)) =
          Real.sqrt (D : ℝ) * L * B / (b * s) := by ring
      exact le_trans hfin (le_of_eq hrew)
  exact ⟨hslope, hslope_le, htail_lt, htail_lim, hout⟩

/-- **Theorem 19 (`two_write_radial_limit`)**:
For two-column linear injection `h(z₁, z₂) = h₀ + z₁ r₁ + z₂ r₂`, along any nonzero angular
direction `r_q = q₁ r₁ + q₂ r₂ ≠ 0`, `twoRmsRay ε h₀ r₁ r₂ (t q₁) (t q₂)` coincides with the
single ray `rmsRay ε h₀ r_q t`: it converges to the angular unit vector `√D · r_q / ‖r_q‖₂` as
`t → +∞` at rate `O(1/t)` (preserving far-field ratios), while radial speed decays as `O(1/t²)`. -/
theorem two_write_radial_limit {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r₁ r₂ : Fin D → ℝ) (q₁ q₂ : ℝ)
    (hrq : (fun i => q₁ * r₁ i + q₂ * r₂ i) ≠ 0)
    (hB : 0 < eucNormSq (rayPerp h₀ (fun i => q₁ * r₁ i + q₂ * r₂ i)) + (D : ℝ) * ε) :
    let rq : Fin D → ℝ := fun i => q₁ * r₁ i + q₂ * r₂ i
    let B := Real.sqrt (eucNormSq (rayPerp h₀ rq) + (D : ℝ) * ε)
    let vq : Fin D → ℝ := fun i => rq i / eucNorm rq
    (∀ t : ℝ, twoRmsRay ε h₀ r₁ r₂ (t * q₁) (t * q₂) = rmsRay ε h₀ rq t) ∧
    (∀ t : ℝ, rayCenter h₀ rq < t →
      eucNorm (fun i => twoRmsRay ε h₀ r₁ r₂ (t * q₁) (t * q₂) i - Real.sqrt (D : ℝ) * vq i) ≤
        Real.sqrt (D : ℝ) * (B / (eucNorm rq * (t - rayCenter h₀ rq)))) ∧
    (∀ δ > 0, ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      eucNorm (fun i => twoRmsRay ε h₀ r₁ r₂ (t * q₁) (t * q₂) i - Real.sqrt (D : ℝ) * vq i) < δ) := by
  dsimp only
  set rq : Fin D → ℝ := fun i => q₁ * r₁ i + q₂ * r₂ i
  set B := Real.sqrt (eucNormSq (rayPerp h₀ rq) + (D : ℝ) * ε)
  set vq : Fin D → ℝ := fun i => rq i / eucNorm rq
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB
  have hbq_pos : 0 < eucNorm rq := eucNorm_pos_of_ne_zero hrq
  have hray_eq : ∀ t : ℝ, twoRmsRay ε h₀ r₁ r₂ (t * q₁) (t * q₂) = rmsRay ε h₀ rq t := by
    intro t
    unfold twoRmsRay rmsRay
    have hv : twoRayVec h₀ r₁ r₂ (t * q₁) (t * q₂) = rayVec h₀ rq t := by
      funext i; unfold twoRayVec rayVec; dsimp only [rq]; ring
    rw [hv]
  have hend : ∀ t : ℝ, rayCenter h₀ rq < t →
      eucNorm (fun i => twoRmsRay ε h₀ r₁ r₂ (t * q₁) (t * q₂) i - Real.sqrt (D : ℝ) * vq i) ≤
        Real.sqrt (D : ℝ) * (B / (eucNorm rq * (t - rayCenter h₀ rq))) := by
    intro t ht
    rw [hray_eq t]
    exact (ray_chord_to_endpoint hD ε hε h₀ rq hrq hB).1 t ht
  have hlim : ∀ δ > 0, ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
      eucNorm (fun i => twoRmsRay ε h₀ r₁ r₂ (t * q₁) (t * q₂) i - Real.sqrt (D : ℝ) * vq i) < δ := by
    intro δ hδ
    set gap : ℝ := Real.sqrt (D : ℝ) * B / (eucNorm rq * δ) + 1
    have hgap_pos : 0 < gap := by positivity
    refine ⟨rayCenter h₀ rq + gap, fun t ht => ?_⟩
    have hgt : rayCenter h₀ rq < t := by linarith
    have hle := hend t hgt
    have hstrict : Real.sqrt (D : ℝ) * (B / (eucNorm rq * (t - rayCenter h₀ rq))) < δ := by
      rw [show Real.sqrt (D : ℝ) * (B / (eucNorm rq * (t - rayCenter h₀ rq))) =
          Real.sqrt (D : ℝ) * B / (eucNorm rq * (t - rayCenter h₀ rq)) by ring,
        div_lt_iff₀ (mul_pos hbq_pos (sub_pos.mpr hgt))]
      have hge : gap ≤ t - rayCenter h₀ rq := by linarith
      have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt (mul_pos hbq_pos hδ))
      dsimp only [gap] at hmul
      have hc : eucNorm rq * δ * (Real.sqrt (D : ℝ) * B / (eucNorm rq * δ) + 1) =
          Real.sqrt (D : ℝ) * B + eucNorm rq * δ := by
        rw [mul_add, mul_one, mul_div_cancel_left_aux (ne_of_gt (mul_pos hbq_pos hδ))]
      rw [hc] at hmul
      have hpos_extra : 0 < eucNorm rq * δ := mul_pos hbq_pos hδ
      linarith
    exact lt_of_le_of_lt hle hstrict
  exact ⟨hray_eq, hend, hlim⟩

/-- **Theorem 20 (`two_write_crowding`)**:
Cross-window RMSNorm crowding in mutually orthogonal two-column injection (`h₀ ⊥ r₁`, `h₀ ⊥ r₂`,
`r₁ ⊥ r₂`, `r₁ ≠ 0`, `r₂ ≠ 0`): holding nuisance window `z₂ ≠ 0` fixed compresses the `z₁`-speed
as `‖∂_{z₁} γ_ε‖₂ ≤ √D · ‖r₁‖₂ / (‖r₂‖₂ · |z₂|)` uniformly over all `z₁ ∈ ℝ`, with exact
attainment `√D · ‖r₁‖₂ / √(‖h₀‖₂² + z₂² ‖r₂‖₂² + D·ε)` at `z₁ = 0`. -/
theorem two_write_crowding {D : ℕ} (hD : 0 < D) (ε : ℝ) (hε : 0 ≤ ε)
    (h₀ r₁ r₂ : Fin D → ℝ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h01 : eucDot h₀ r₁ = 0) (h02 : eucDot h₀ r₂ = 0) (h12 : eucDot r₁ r₂ = 0)
    (z₂ : ℝ) (hz₂ : z₂ ≠ 0) :
    let h₀' : Fin D → ℝ := fun i => h₀ i + z₂ * r₂ i
    (∀ z₁ : ℝ, twoRmsRay ε h₀ r₁ r₂ z₁ z₂ = rmsRay ε h₀' r₁ z₁) ∧
    (∀ z₁ : ℝ, eucNorm (rmsRayDeriv ε h₀' r₁ z₁) ≤
      Real.sqrt (D : ℝ) * eucNorm r₁ / (eucNorm r₂ * |z₂|)) ∧
    eucNorm (rmsRayDeriv ε h₀' r₁ 0) =
      Real.sqrt (D : ℝ) * eucNorm r₁ /
        Real.sqrt (eucNormSq h₀ + z₂ ^ 2 * eucNormSq r₂ + (D : ℝ) * ε) := by
  dsimp only
  set h₀' : Fin D → ℝ := fun i => h₀ i + z₂ * r₂ i
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdot' : eucDot h₀' r₁ = 0 := by
    dsimp only [h₀']
    rw [eucDot_add_left, eucDot_smul_left, h01, eucDot_comm r₂ r₁, h12]
    ring
  have hcenter' : rayCenter h₀' r₁ = 0 := by unfold rayCenter; rw [hdot']; ring
  have hperp' : rayPerp h₀' r₁ = h₀' := by
    funext i; unfold rayPerp rayVec; rw [hcenter']; ring
  have hnsq' : eucNormSq h₀' = eucNormSq h₀ + z₂ ^ 2 * eucNormSq r₂ := by
    dsimp only [h₀']
    rw [eucNormSq_add, eucNormSq_smul, eucDot_smul_right, h02]
    ring
  have hB' : 0 < eucNormSq (rayPerp h₀' r₁) + (D : ℝ) * ε := by
    rw [hperp', hnsq']
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (eucNormSq_nonneg h₀)
        (mul_pos (sq_pos_ne hz₂) (eucNormSq_pos_of_ne_zero hr₂)))
      (mul_nonneg (le_of_lt hDr) hε)
  set Bsq := eucNormSq (rayPerp h₀' r₁) + (D : ℝ) * ε
  set B := Real.sqrt Bsq
  have hBpos : 0 < B := Real.sqrt_pos.mpr hB'
  have hBsq : B ^ 2 = Bsq := Real.sq_sqrt (le_of_lt hB')
  have hB_ge : eucNorm r₂ * |z₂| ≤ B := by
    have hsq : (eucNorm r₂ * |z₂|) ^ 2 ≤ B ^ 2 := by
      rw [mul_pow, eucNorm_sq r₂, sq_abs, hBsq]
      dsimp only [Bsq]
      rw [hperp', hnsq']
      linarith [eucNormSq_nonneg h₀, mul_nonneg (le_of_lt hDr) hε]
    exact le_of_sq_le_sq_nonneg (le_of_lt hBpos) hsq
  have hslice : ∀ z₁ : ℝ, twoRmsRay ε h₀ r₁ r₂ z₁ z₂ = rmsRay ε h₀' r₁ z₁ := by
    intro z₁; unfold twoRmsRay rmsRay
    have : twoRayVec h₀ r₁ r₂ z₁ z₂ = rayVec h₀' r₁ z₁ := by
      funext i; unfold twoRayVec rayVec; dsimp only [h₀']; ring
    rw [this]
  have hcrowd : ∀ z₁ : ℝ, eucNorm (rmsRayDeriv ε h₀' r₁ z₁) ≤
      Real.sqrt (D : ℝ) * eucNorm r₁ / (eucNorm r₂ * |z₂|) := by
    intro z₁
    have henv := (ray_speed_le_envelope hD ε hε h₀' r₁ hr₁ hB' z₁).1
    have hden_ge : Bsq ≤ Bsq + eucNormSq r₁ * (z₁ - rayCenter h₀' r₁) ^ 2 := by
      linarith [mul_nonneg (eucNormSq_nonneg r₁) (sq_nonneg (z₁ - rayCenter h₀' r₁))]
    have hden_pos : 0 < Bsq + eucNormSq r₁ * (z₁ - rayCenter h₀' r₁) ^ 2 := lt_of_lt_of_le hB' hden_ge
    have hstep1 : Real.sqrt (D : ℝ) * eucNorm r₁ * B /
        (Bsq + eucNormSq r₁ * (z₁ - rayCenter h₀' r₁) ^ 2) ≤
        Real.sqrt (D : ℝ) * eucNorm r₁ / B := by
      rw [div_le_div_iff₀ hden_pos hBpos]
      have : Real.sqrt (D : ℝ) * eucNorm r₁ * B * B = Real.sqrt (D : ℝ) * eucNorm r₁ * Bsq := by
        rw [← hBsq]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hden_ge (mul_nonneg (Real.sqrt_nonneg _) (eucNorm_nonneg r₁))
    have hstep2 : Real.sqrt (D : ℝ) * eucNorm r₁ / B ≤
        Real.sqrt (D : ℝ) * eucNorm r₁ / (eucNorm r₂ * |z₂|) := by
      rw [div_le_div_iff₀ hBpos (mul_pos (eucNorm_pos_of_ne_zero hr₂) (abs_pos.mpr hz₂))]
      exact mul_le_mul_of_nonneg_left hB_ge (mul_nonneg (Real.sqrt_nonneg _) (eucNorm_nonneg r₁))
    exact le_trans henv (le_trans hstep1 hstep2)
  have hat0 : eucNorm (rmsRayDeriv ε h₀' r₁ 0) =
      Real.sqrt (D : ℝ) * eucNorm r₁ /
        Real.sqrt (eucNormSq h₀ + z₂ ^ 2 * eucNormSq r₂ + (D : ℝ) * ε) := by
    have heq := (ray_speed_le_envelope hD ε hε h₀' r₁ hr₁ hB' 0).2 (Or.inr hcenter'.symm)
    rw [heq, hcenter', sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, add_zero]
    have hB_eq : Bsq = eucNormSq h₀ + z₂ ^ 2 * eucNormSq r₂ + (D : ℝ) * ε := by
      dsimp only [Bsq]; rw [hperp', hnsq']
    rw [show Real.sqrt (D : ℝ) * eucNorm r₁ * B / Bsq = Real.sqrt (D : ℝ) * eucNorm r₁ / B by
      rw [div_eq_div_iff (ne_of_gt hB') (ne_of_gt hBpos), ← hBsq]; ring]
    dsimp only [B]
    rw [hB_eq]
  exact ⟨hslice, hcrowd, hat0⟩

/-- **Theorem 21 (`two_write_threshold_iff`)**:
Full-domain inhomogeneous threshold realizability under two-column linear injection:
assuming `‖h(z₁, z₂)‖₂² + D·ε > 0` for all `(z₁, z₂)`, a homogeneous head `w` implements
`0 ≤ ⟨w, γ_ε(z₁, z₂)⟩ ↔ τ ≤ z₁` independently of `z₂` **if and only if**
`⟨w, r₂⟩ = 0`, `⟨w, h₀ + τ r₁⟩ = 0`, and `⟨w, r₁⟩ > 0`.
In particular, if `h₀ = α r₁ + β r₂` (e.g. `h₀ = 0`) and `τ + α ≠ 0`, NO such head exists. -/
theorem two_write_threshold_iff {D : ℕ} (hD : 0 < D) (ε : ℝ)
    (h₀ r₁ r₂ w : Fin D → ℝ) (τ : ℝ)
    (hden : ∀ z₁ z₂ : ℝ, 0 < eucNormSq (twoRayVec h₀ r₁ r₂ z₁ z₂) + (D : ℝ) * ε) :
    ((∀ z₁ z₂ : ℝ, 0 ≤ eucDot w (twoRmsRay ε h₀ r₁ r₂ z₁ z₂) ↔ τ ≤ z₁) ↔
      (eucDot w r₂ = 0 ∧ eucDot w (rayVec h₀ r₁ τ) = 0 ∧ 0 < eucDot w r₁)) ∧
    (∀ α β : ℝ, h₀ = (fun i => α * r₁ i + β * r₂ i) → τ + α ≠ 0 →
      ¬ (∀ z₁ z₂ : ℝ, 0 ≤ eucDot w (twoRmsRay ε h₀ r₁ r₂ z₁ z₂) ↔ τ ≤ z₁)) := by
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsign : ∀ z₁ z₂ : ℝ,
      0 ≤ eucDot w (twoRmsRay ε h₀ r₁ r₂ z₁ z₂) ↔
        0 ≤ eucDot w h₀ + z₁ * eucDot w r₁ + z₂ * eucDot w r₂ := by
    intro z₁ z₂
    set ρ := Real.sqrt (eucNormSq (twoRayVec h₀ r₁ r₂ z₁ z₂) + (D : ℝ) * ε)
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr (hden z₁ z₂)
    have hfac_pos : 0 < Real.sqrt (D : ℝ) / ρ := div_pos (Real.sqrt_pos.mpr hDr) hρpos
    have hdot_eq : eucDot w (twoRmsRay ε h₀ r₁ r₂ z₁ z₂) =
        (Real.sqrt (D : ℝ) / ρ) * (eucDot w h₀ + z₁ * eucDot w r₁ + z₂ * eucDot w r₂) := by
      have hsmul : twoRmsRay ε h₀ r₁ r₂ z₁ z₂ =
          fun i => (Real.sqrt (D : ℝ) / ρ) * twoRayVec h₀ r₁ r₂ z₁ z₂ i := by
        funext i; unfold twoRmsRay rmsNorm; dsimp only [ρ]; ring
      rw [hsmul, eucDot_smul_right]
      have hv : twoRayVec h₀ r₁ r₂ z₁ z₂ =
          fun i => (h₀ i + z₁ * r₁ i) + z₂ * r₂ i := by funext i; unfold twoRayVec; ring
      rw [hv, eucDot_add_right, eucDot_add_right, eucDot_smul_right, eucDot_smul_right]
    rw [hdot_eq]
    constructor
    · intro hnn; nlinarith
    · intro hnn; exact mul_nonneg (le_of_lt hfac_pos) hnn
  have hiff :
      (∀ z₁ z₂ : ℝ, 0 ≤ eucDot w (twoRmsRay ε h₀ r₁ r₂ z₁ z₂) ↔ τ ≤ z₁) ↔
        (eucDot w r₂ = 0 ∧ eucDot w (rayVec h₀ r₁ τ) = 0 ∧ 0 < eucDot w r₁) := by
    have hτdot : eucDot w (rayVec h₀ r₁ τ) = eucDot w h₀ + τ * eucDot w r₁ := by
      unfold rayVec; rw [eucDot_add_right, eucDot_smul_right]
    constructor
    · intro hall
      have hlin : ∀ z₁ z₂ : ℝ, 0 ≤ eucDot w h₀ + z₁ * eucDot w r₁ + z₂ * eucDot w r₂ ↔ τ ≤ z₁ :=
        fun z₁ z₂ => (hsign z₁ z₂).symm.trans (hall z₁ z₂)
      set c := eucDot w (rayVec h₀ r₁ τ)
      set a := eucDot w r₁
      set b₂ := eucDot w r₂
      have hc0 : 0 ≤ c := by
        have h0 := (hlin τ 0).mpr le_rfl
        rw [hτdot]; linarith
      have hb₂ : b₂ = 0 := by
        by_contra hbne
        have hbad := (hlin τ (-(c + 1) / b₂)).mpr le_rfl
        have hcalc : eucDot w h₀ + τ * eucDot w r₁ + -(c + 1) / b₂ * eucDot w r₂ = -1 := by
          have : -(c + 1) / b₂ * eucDot w r₂ = -(c + 1) := div_mul_cancel₀ _ hbne
          rw [this, ← hτdot]
          ring
        linarith
      have h1d : ∀ z₁ : ℝ, 0 ≤ c + (z₁ - τ) * a ↔ τ ≤ z₁ := by
        intro z₁
        have h := hlin z₁ 0
        have heq : eucDot w h₀ + z₁ * a + 0 * b₂ = c + (z₁ - τ) * a := by
          rw [hτdot]; ring
        rwa [heq] at h
      have hneg_lt : ∀ t : ℝ, 0 < t → c - t * a < 0 := by
        intro t ht
        by_contra hge
        have hnn : 0 ≤ c + ((τ - t) - τ) * a := by linarith
        have := (h1d (τ - t)).mp hnn
        linarith
      have ha_pos : 0 < a := by
        by_contra hale
        have h1 := hneg_lt 1 (by norm_num)
        nlinarith
      have hc_eq : c = 0 := by
        by_contra hcne
        have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcne)
        have hbad := hneg_lt (c / (2 * a)) (div_pos hcpos (by linarith))
        have hmul : c / (2 * a) * a = c / 2 := by
          rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
          calc c / (2 * a) * a * 2 = c / (2 * a) * (2 * a) := by ring
            _ = c := div_mul_cancel₀ _ (ne_of_gt (by linarith))
        linarith
      exact ⟨hb₂, hc_eq, ha_pos⟩
    · rintro ⟨hb₂, hc0, ha⟩ z₁ z₂
      rw [hsign z₁ z₂]
      have heq : eucDot w h₀ + z₁ * eucDot w r₁ + z₂ * eucDot w r₂ = (z₁ - τ) * eucDot w r₁ := by
        rw [hb₂, mul_zero, add_zero]
        rw [hτdot] at hc0
        linarith
      rw [heq]
      constructor
      · intro hnn; nlinarith
      · intro hτz; exact mul_nonneg (sub_nonneg.mpr hτz) (le_of_lt ha)
  refine ⟨hiff, ?_⟩
  intro α β hh₀ hτα hall
  rcases hiff.mp hall with ⟨hb₂, hc0, ha⟩
  have hcomb : eucDot w (rayVec h₀ r₁ τ) = (τ + α) * eucDot w r₁ + β * eucDot w r₂ := by
    have hv : rayVec h₀ r₁ τ = fun i => (τ + α) * r₁ i + β * r₂ i := by
      funext i; unfold rayVec; rw [hh₀]; ring
    rw [hv, eucDot_add_right, eucDot_smul_right, eucDot_smul_right]
  rw [hcomb, hb₂, mul_zero, add_zero] at hc0
  have : (τ + α) * eucDot w r₁ ≠ 0 := mul_ne_zero hτα (ne_of_gt ha)
  exact this hc0

/-! ## Section 5: Naive Obstructions, Constant-Norm Multi-Knot Remedy & Perturbation Stability -/

/-- **Theorem 22 (`thermometer_sqnorm`)**:
The standard `{0, 1}` thermometer embedding has squared Euclidean norm equal to the active knot
count `n(E) = ∑ k, 1[E ≥ c_k]`, hence is NOT constant-norm (`0` below all knots vs `K > 0` above
all knots). -/
theorem thermometer_sqnorm {K : ℕ} (knots : Fin K → ℝ) (E : ℝ) :
    eucNormSq (stepThermometer knots E) = knotCount knots E ∧
    ((∀ k, E < knots k) → eucNormSq (stepThermometer knots E) = 0) ∧
    ((∀ k, knots k ≤ E) → eucNormSq (stepThermometer knots E) = (K : ℝ)) := by
  have hmain : eucNormSq (stepThermometer knots E) = knotCount knots E := by
    unfold eucNormSq stepThermometer knotCount stepAct
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> norm_num
  refine ⟨hmain, ?_, ?_⟩
  · intro hlow
    rw [hmain]; unfold knotCount stepAct
    refine Finset.sum_eq_zero fun k _ => ?_
    exact ite_eq_right (not_le.mpr (hlow k))
  · intro hhigh
    rw [hmain]; unfold knotCount stepAct
    have h1 : (∑ k : Fin K, if knots k ≤ E then (1 : ℝ) else 0) = ∑ _ : Fin K, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ite_eq_left (hhigh k)
    rw [h1, sum_const_fin, mul_one]

/-- **Theorem 23 (`skew_antipodal_zero`)**:
Every real skew-symmetric bilinear form (`Sᵀ = -S`) vanishes identically on the diagonal
`xᵀ S x = 0` AND on every antipodal pair `xᵀ S (-x) = 0`. -/
theorem skew_antipodal_zero {M : ℕ} (S : Fin M → Fin M → ℝ) (hS : IsSkew S)
    (x : Fin M → ℝ) :
    bilin S x x = 0 ∧ bilin S x (fun i => -x i) = 0 := by
  have hself : bilin S x x = 0 := by
    have hneg : bilin S x x = -bilin S x x := by
      unfold bilin
      conv_lhs => rw [Finset.sum_comm]
      rw [← sum_neg_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sum_neg_fin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hS i j]
      ring
    linarith
  have hanti : bilin S x (fun i => -x i) = 0 := by
    have heq : bilin S x (fun i => -x i) = -bilin S x x := by
      unfold bilin
      rw [← sum_neg_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sum_neg_fin]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [heq, hself, neg_zero]
  exact ⟨hself, hanti⟩

/-- **Theorem 24 (`bipolar_extremes_indistinguishable`)**:
A pure bipolar `{-1, +1}^K` thermometer has exact constant squared norm `K`, yet its extreme bins
(`E_low < min c_k` and `E_high ≥ max c_k`) are antipodal, so **every** skew-symmetric bilinear
form gives `σ(E_high)ᵀ S σ(E_low) = 0` (falsifying pure-bipolar skew order). -/
theorem bipolar_extremes_indistinguishable {K : ℕ} (knots : Fin K → ℝ) (E_low E_high : ℝ)
    (hlow : ∀ k : Fin K, E_low < knots k) (hhigh : ∀ k : Fin K, knots k ≤ E_high) :
    (∀ E : ℝ, eucNormSq (bipolarThermometer knots E) = (K : ℝ)) ∧
    bipolarThermometer knots E_low = (fun k => -(bipolarThermometer knots E_high k)) ∧
    (∀ S : Fin K → Fin K → ℝ, IsSkew S →
      bilin S (bipolarThermometer knots E_high) (bipolarThermometer knots E_low) = 0) := by
  have hnorm : ∀ E : ℝ, eucNormSq (bipolarThermometer knots E) = (K : ℝ) := by
    intro E
    unfold eucNormSq bipolarThermometer
    have h1 : (∑ k : Fin K, (if knots k ≤ E then (1 : ℝ) else -1) ^ 2) = ∑ _ : Fin K, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> norm_num
    rw [h1, sum_const_fin, mul_one]
  have hanti : bipolarThermometer knots E_low = fun k => -(bipolarThermometer knots E_high k) := by
    funext k
    unfold bipolarThermometer
    rw [ite_eq_right (not_le.mpr (hlow k)), ite_eq_left (hhigh k)]
  refine ⟨hnorm, hanti, fun S hS => ?_⟩
  rw [hanti]
  exact (skew_antipodal_zero S hS (bipolarThermometer knots E_high)).2

/-- **Theorem 25 (`paired_sqnorm`)**:
For any `K > 0`, `c ∈ ℝ`, and activations `u_k(E) ∈ [0, 1]`, the paired quadrature embedding
`ψ_k(E) = (c / √K)(√(1 - u_k(E)), √(u_k(E)))` has **exact constant squared Euclidean norm `c²`**
across the entire real line. -/
theorem paired_sqnorm {K : ℕ} (hK : 0 < K) (c : ℝ) (u : Fin K → ℝ → ℝ) (E : ℝ)
    (hu0 : ∀ k : Fin K, 0 ≤ u k E) (hu1 : ∀ k : Fin K, u k E ≤ 1) :
    pairedNormSq (pairedCode c u E) = c ^ 2 := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  unfold pairedNormSq pairedDot pairedCode
  dsimp only
  have hterm :
      (∑ k : Fin K,
        (c / Real.sqrt (K : ℝ) * Real.sqrt (1 - u k E) * (c / Real.sqrt (K : ℝ) * Real.sqrt (1 - u k E)) +
         c / Real.sqrt (K : ℝ) * Real.sqrt (u k E) * (c / Real.sqrt (K : ℝ) * Real.sqrt (u k E)))) =
      ∑ _ : Fin K, c ^ 2 / (K : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : Real.sqrt (1 - u k E) * Real.sqrt (1 - u k E) = 1 - u k E :=
      Real.mul_self_sqrt (sub_nonneg.mpr (hu1 k))
    have h2 : Real.sqrt (u k E) * Real.sqrt (u k E) = u k E :=
      Real.mul_self_sqrt (hu0 k)
    have hKsq : (c / Real.sqrt (K : ℝ)) ^ 2 = c ^ 2 / (K : ℝ) := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hKr)]
    calc c / Real.sqrt (K : ℝ) * Real.sqrt (1 - u k E) * (c / Real.sqrt (K : ℝ) * Real.sqrt (1 - u k E)) +
          c / Real.sqrt (K : ℝ) * Real.sqrt (u k E) * (c / Real.sqrt (K : ℝ) * Real.sqrt (u k E))
        = (c / Real.sqrt (K : ℝ)) ^ 2 *
            (Real.sqrt (1 - u k E) * Real.sqrt (1 - u k E) + Real.sqrt (u k E) * Real.sqrt (u k E)) := by ring
      _ = (c ^ 2 / (K : ℝ)) * ((1 - u k E) + u k E) := by rw [hKsq, h1, h2]
      _ = c ^ 2 / (K : ℝ) := by ring
  rw [hterm, sum_const_fin, mul_div_cancel_left_aux (ne_of_gt hKr)]

private lemma pairedContrast_dot {K : ℕ} (k₀ : Fin K) (y : Fin K → ℝ × ℝ) :
    pairedDot (pairedContrast k₀) y = ((y k₀).2 - (y k₀).1) / Real.sqrt 2 := by
  unfold pairedDot pairedContrast
  have hrew :
      (∑ k : Fin K,
        ((if k = k₀ then (-1 / Real.sqrt 2, 1 / Real.sqrt 2) else (0, 0)).1 * (y k).1 +
         (if k = k₀ then (-1 / Real.sqrt 2, 1 / Real.sqrt 2) else (0, 0)).2 * (y k).2)) =
      ∑ k : Fin K, if k = k₀ then ((y k₀).2 - (y k₀).1) / Real.sqrt 2 else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = k₀
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only; ring
    · rw [ite_eq_right hk, ite_eq_right hk]; dsimp only; ring
  rw [hrew, sum_ite_single]

private lemma pairedContrast_unit {K : ℕ} (k₀ : Fin K) :
    pairedNormSq (pairedContrast k₀) = 1 := by
  unfold pairedNormSq
  rw [pairedContrast_dot]
  unfold pairedContrast
  rw [ite_eq_left rfl]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [div_eq_iff h2ne]
  have hsub : 1 / Real.sqrt 2 - -1 / Real.sqrt 2 = 2 / Real.sqrt 2 := by ring
  rw [hsub, div_eq_iff h2ne]
  nlinarith [h2]

/-- **Theorem 26 (`paired_step_margin`)**:
Uniform linear threshold separation for hard step knots `u_k(E) = 1[E ≥ c_k]`:
for every knot `k ∈ Fin K`, `pairedContrast k` is a unit vector giving exact signed margin
`+c / √(2K)` when `knots k ≤ E` (including equality `E = c_k`) and `-c / √(2K)` when `E < knots k`. -/
theorem paired_step_margin {K : ℕ} (hK : 0 < K) (c : ℝ) (knots : Fin K → ℝ) (k : Fin K) (E : ℝ) :
    pairedNormSq (pairedContrast k) = 1 ∧
    (knots k ≤ E →
      pairedDot (pairedContrast k) (pairedCode c (stepAct knots) E) =
        c / Real.sqrt (2 * (K : ℝ))) ∧
    (E < knots k →
      pairedDot (pairedContrast k) (pairedCode c (stepAct knots) E) =
        -(c / Real.sqrt (2 * (K : ℝ)))) := by
  have hsqrt2K : Real.sqrt (2 * (K : ℝ)) = Real.sqrt 2 * Real.sqrt (K : ℝ) :=
    Real.sqrt_mul (by norm_num) (K : ℝ)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨pairedContrast_unit k, ?_, ?_⟩
  · intro hge
    rw [pairedContrast_dot]
    unfold pairedCode stepAct
    dsimp only
    rw [ite_eq_left hge, sub_self, Real.sqrt_zero, Real.sqrt_one, hsqrt2K]
    have hne1 : Real.sqrt (K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [div_eq_div_iff hne2 (mul_ne_zero hne2 hne1)]
    calc (c / Real.sqrt (K : ℝ) * 1 - c / Real.sqrt (K : ℝ) * 0) * (Real.sqrt 2 * Real.sqrt (K : ℝ))
        = (c / Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) * Real.sqrt 2 := by ring
      _ = c * Real.sqrt 2 := by rw [div_mul_cancel₀ _ hne1]
  · intro hlt
    rw [pairedContrast_dot]
    unfold pairedCode stepAct
    dsimp only
    rw [ite_eq_right (not_le.mpr hlt), sub_zero, Real.sqrt_zero, Real.sqrt_one, hsqrt2K]
    have hne1 : Real.sqrt (K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [← neg_div, div_eq_div_iff hne2 (mul_ne_zero hne2 hne1)]
    calc (c / Real.sqrt (K : ℝ) * 0 - c / Real.sqrt (K : ℝ) * 1) * (Real.sqrt 2 * Real.sqrt (K : ℝ))
        = -((c / Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) * Real.sqrt 2) := by ring
      _ = -c * Real.sqrt 2 := by rw [div_mul_cancel₀ _ hne1]; ring

/-- **Theorem 27 (`paired_ramp_sign`)**:
Exact midpoint crossing and plateau margin for continuous clipped-ramp paired knots:
for `a < b` with midpoint `m = (a + b) / 2`, `rampAct a b E ∈ [0, 1]`, and the unit probe
`pairedContrast k` has exact zero crossing at `m`, strictly positive score iff `E > m`, strictly
negative score iff `E < m`, and attains full uniform plateau margin `±c / √(2K)` outside `[a, b]`. -/
theorem paired_ramp_sign {K : ℕ} (hK : 0 < K) (c : ℝ) (hc : 0 < c)
    (u : Fin K → ℝ → ℝ) (k : Fin K) (a b E : ℝ) (hab : a < b)
    (huk : u k E = rampAct a b E) :
    let m := (a + b) / 2
    let score := pairedDot (pairedContrast k) (pairedCode c u E)
    (0 ≤ rampAct a b E ∧ rampAct a b E ≤ 1) ∧
    (0 < score ↔ m < E) ∧
    (score = 0 ↔ E = m) ∧
    (score < 0 ↔ E < m) ∧
    (b ≤ E → score = c / Real.sqrt (2 * (K : ℝ))) ∧
    (E ≤ a → score = -(c / Real.sqrt (2 * (K : ℝ)))) := by
  dsimp only
  set m := (a + b) / 2
  set r := rampAct a b E
  have hba : 0 < b - a := sub_pos.mpr hab
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsqrt2K : Real.sqrt (2 * (K : ℝ)) = Real.sqrt 2 * Real.sqrt (K : ℝ) :=
    Real.sqrt_mul (by norm_num) (K : ℝ)
  have hfac_pos : 0 < c / Real.sqrt (2 * (K : ℝ)) :=
    div_pos hc (Real.sqrt_pos.mpr (by positivity))
  have hscore_eq : pairedDot (pairedContrast k) (pairedCode c u E) =
      (c / Real.sqrt (2 * (K : ℝ))) * (Real.sqrt r - Real.sqrt (1 - r)) := by
    rw [pairedContrast_dot]
    unfold pairedCode
    dsimp only
    rw [huk, hsqrt2K]
    have hne1 : Real.sqrt (K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hKpos)
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [div_eq_iff hne2]
    symm
    calc c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * (Real.sqrt r - Real.sqrt (1 - r)) * Real.sqrt 2
        = (c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * Real.sqrt 2) * (Real.sqrt r - Real.sqrt (1 - r)) := by ring
      _ = (c / Real.sqrt (K : ℝ)) * (Real.sqrt r - Real.sqrt (1 - r)) := by
          have : c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * Real.sqrt 2 = c / Real.sqrt (K : ℝ) := by
            rw [eq_div_iff hne1]
            calc c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * Real.sqrt 2 * Real.sqrt (K : ℝ)
                = c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * (Real.sqrt 2 * Real.sqrt (K : ℝ)) := by ring
              _ = c := div_mul_cancel₀ _ (mul_ne_zero hne2 hne1)
          rw [this]
      _ = c / Real.sqrt (K : ℝ) * Real.sqrt r - c / Real.sqrt (K : ℝ) * Real.sqrt (1 - r) := by ring
  have hhalf_gt : 1 / 2 < r ↔ m < E := by
    dsimp only [r, rampAct, m]
    constructor
    · intro hgt
      have hmin_gt : 1 / 2 < min 1 ((E - a) / (b - a)) := by
        by_contra hle
        have hle' : min 1 ((E - a) / (b - a)) ≤ 1 / 2 := le_of_not_gt hle
        have : max 0 (min 1 ((E - a) / (b - a))) ≤ 1 / 2 := max_le (by norm_num) hle'
        linarith
      have hfrac : 1 / 2 < (E - a) / (b - a) := lt_of_lt_of_le hmin_gt (min_le_right _ _)
      rw [lt_div_iff₀ hba] at hfrac
      linarith
    · intro hEm
      have hfrac : 1 / 2 < (E - a) / (b - a) := by rw [lt_div_iff₀ hba]; linarith
      have hmin : 1 / 2 < min 1 ((E - a) / (b - a)) := lt_min (by norm_num) hfrac
      exact lt_of_lt_of_le hmin (le_max_right _ _)
  have hhalf_lt : r < 1 / 2 ↔ E < m := by
    dsimp only [r, rampAct, m]
    constructor
    · intro hlt
      have hmin_lt : min 1 ((E - a) / (b - a)) < 1 / 2 := lt_of_le_of_lt (le_max_right _ _) hlt
      have hfrac : (E - a) / (b - a) < 1 / 2 := by
        by_contra hge
        have hge' : 1 / 2 ≤ (E - a) / (b - a) := le_of_not_gt hge
        have : 1 / 2 ≤ min 1 ((E - a) / (b - a)) := le_min (by norm_num) hge'
        linarith
      rw [div_lt_iff₀ hba] at hfrac
      linarith
    · intro hEm
      have hfrac : (E - a) / (b - a) < 1 / 2 := by rw [div_lt_iff₀ hba]; linarith
      have hmin : min 1 ((E - a) / (b - a)) < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) hfrac
      exact max_lt (by norm_num) hmin
  have hhalf_eq : r = 1 / 2 ↔ E = m := by
    constructor
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hhalf_lt.mpr hlt]
      · linarith [hhalf_gt.mpr hgt]
    · intro heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hhalf_lt.mp hlt]
      · linarith [hhalf_gt.mp hgt]
  have hdiff_pos : 0 < Real.sqrt r - Real.sqrt (1 - r) ↔ 1 / 2 < r := by
    constructor
    · intro hpos
      have hlt : Real.sqrt (1 - r) < Real.sqrt r := by linarith
      have hsq : 1 - r < r := by
        have h1 : Real.sqrt (1 - r) ^ 2 < Real.sqrt r ^ 2 := by
          nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg (1 - r)]
        rw [Real.sq_sqrt (sub_nonneg.mpr hr1), Real.sq_sqrt hr0] at h1
        exact h1
      linarith
    · intro hgt
      have hlt : Real.sqrt (1 - r) < Real.sqrt r :=
        sqrt_lt_sqrt_of_lt (sub_nonneg.mpr hr1) (by linarith)
      linarith
  have hdiff_neg : Real.sqrt r - Real.sqrt (1 - r) < 0 ↔ r < 1 / 2 := by
    constructor
    · intro hneg
      have hlt : Real.sqrt r < Real.sqrt (1 - r) := by linarith
      have hsq : r < 1 - r := by
        have h1 : Real.sqrt r ^ 2 < Real.sqrt (1 - r) ^ 2 := by
          nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg (1 - r)]
        rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1)] at h1
        exact h1
      linarith
    · intro hlt
      have hsq : Real.sqrt r < Real.sqrt (1 - r) := sqrt_lt_sqrt_of_lt hr0 (by linarith)
      linarith
  have hdiff_zero : Real.sqrt r - Real.sqrt (1 - r) = 0 ↔ r = 1 / 2 := by
    constructor
    · intro hz
      have heq : Real.sqrt r = Real.sqrt (1 - r) := by linarith
      have hsq : r = 1 - r := by
        have h1 : Real.sqrt r ^ 2 = Real.sqrt (1 - r) ^ 2 := by rw [heq]
        rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1)] at h1
        exact h1
      linarith
    · intro heq
      rw [heq]; norm_num
  refine ⟨⟨hr0, hr1⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hscore_eq]
    constructor
    · intro hpos; exact hhalf_gt.mp (hdiff_pos.mp (by nlinarith))
    · intro hEm; exact mul_pos hfac_pos (hdiff_pos.mpr (hhalf_gt.mpr hEm))
  · rw [hscore_eq]
    constructor
    · intro hz
      have : Real.sqrt r - Real.sqrt (1 - r) = 0 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hfac_pos)
      exact hhalf_eq.mp (hdiff_zero.mp this)
    · intro hEm
      rw [hdiff_zero.mpr (hhalf_eq.mpr hEm), mul_zero]
  · rw [hscore_eq]
    constructor
    · intro hneg; exact hhalf_lt.mp (hdiff_neg.mp (by nlinarith))
    · intro hEm; exact mul_neg_of_pos_of_neg hfac_pos (hdiff_neg.mpr (hhalf_lt.mpr hEm))
  · intro hbE
    have hr_one : r = 1 := by
      dsimp only [r, rampAct]
      have hge1 : 1 ≤ (E - a) / (b - a) := (le_div_iff₀ hba).mpr (by linarith)
      rw [min_eq_left hge1, max_eq_right (by norm_num)]
    rw [hscore_eq, hr_one, sub_self, Real.sqrt_one, Real.sqrt_zero, sub_zero, mul_one]
  · intro hEa
    have hr_zero : r = 0 := by
      dsimp only [r, rampAct]
      have hle0 : (E - a) / (b - a) ≤ 0 := (div_le_iff₀ hba).mpr (by linarith)
      have hmin : min 1 ((E - a) / (b - a)) ≤ 0 := le_trans (min_le_right _ _) hle0
      rw [max_eq_left hmin]
    rw [hscore_eq, hr_zero, sub_zero, Real.sqrt_zero, Real.sqrt_one]
    ring

/-- **Theorem 28 (`quadrature_order`)**:
Core block skew-determinant inequality for paired quadrature activations (`0 ≤ q ≤ p ≤ 1`):
`p - q ≤ √p · √(1 - q) - √(1 - p) · √q`, with strict positivity `0 < ...` iff `q < p` (no
endpoint division or case split). -/
theorem quadrature_order {p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1) :
    p - q ≤ Real.sqrt p * Real.sqrt (1 - q) - Real.sqrt (1 - p) * Real.sqrt q ∧
    (0 < Real.sqrt p * Real.sqrt (1 - q) - Real.sqrt (1 - p) * Real.sqrt q ↔ q < p) := by
  have hp0 : 0 ≤ p := le_trans hq0 hqp
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (le_trans hqp hp1)
  set X := Real.sqrt p * Real.sqrt (1 - q)
  set Y := Real.sqrt (1 - p) * Real.sqrt q
  have hX0 : 0 ≤ X := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hY0 : 0 ≤ Y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hXsq : X ^ 2 = p * (1 - q) := by
    dsimp only [X]; rw [mul_pow, Real.sq_sqrt hp0, Real.sq_sqrt h1q]
  have hYsq : Y ^ 2 = (1 - p) * q := by
    dsimp only [Y]; rw [mul_pow, Real.sq_sqrt h1p, Real.sq_sqrt hq0]
  have hdiff_sq : X ^ 2 - Y ^ 2 = p - q := by rw [hXsq, hYsq]; ring
  have hYX : Y ≤ X := le_of_sq_le_sq_nonneg hX0 (by linarith [hdiff_sq, hqp])
  have hsum_sq : (X + Y) ^ 2 ≤ 1 := by
    set Z := Real.sqrt p * Real.sqrt q - Real.sqrt (1 - p) * Real.sqrt (1 - q)
    have hid : (X + Y) ^ 2 + Z ^ 2 = 1 := by
      dsimp only [X, Y, Z]
      have h1 : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp0
      have h2 : (Real.sqrt q) ^ 2 = q := Real.sq_sqrt hq0
      have h3 : (Real.sqrt (1 - p)) ^ 2 = 1 - p := Real.sq_sqrt h1p
      have h4 : (Real.sqrt (1 - q)) ^ 2 = 1 - q := Real.sq_sqrt h1q
      have hexp :
          (Real.sqrt p * Real.sqrt (1 - q) + Real.sqrt (1 - p) * Real.sqrt q) ^ 2 +
            (Real.sqrt p * Real.sqrt q - Real.sqrt (1 - p) * Real.sqrt (1 - q)) ^ 2 =
          (Real.sqrt p) ^ 2 * (Real.sqrt (1 - q)) ^ 2 +
          (Real.sqrt (1 - p)) ^ 2 * (Real.sqrt q) ^ 2 +
          (Real.sqrt p) ^ 2 * (Real.sqrt q) ^ 2 +
          (Real.sqrt (1 - p)) ^ 2 * (Real.sqrt (1 - q)) ^ 2 := by ring
      rw [hexp, h1, h2, h3, h4]
      ring
    linarith [sq_nonneg Z]
  have hsum_le1 : X + Y ≤ 1 := le_of_sq_le_sq_nonneg (by norm_num) (by linarith)
  have hineq : p - q ≤ X - Y := by
    have hfac : p - q = (X - Y) * (X + Y) := by linarith [hdiff_sq]
    nlinarith [sub_nonneg.mpr hYX, hsum_le1]
  have hstrict : 0 < X - Y ↔ q < p := by
    constructor
    · intro hpos
      have hlt : Y < X := by linarith
      have : Y ^ 2 < X ^ 2 := by nlinarith
      linarith [hdiff_sq]
    · intro hlt
      linarith [hineq]
  exact ⟨hineq, hstrict⟩

/-- **Theorem 29 (`paired_skew_isometry`)**:
The block-diagonal paired skew operator `S = ⊕_k [[0, -1], [1, 0]]` is strictly antisymmetric
(`yᵀ S x = -xᵀ S y`) and an exact Euclidean isometry (`‖S y‖₂² = ‖y‖₂²`, operator norm `1`). -/
theorem paired_skew_isometry {K : ℕ} (x y : Fin K → ℝ × ℝ) :
    pairedSkewForm y x = -pairedSkewForm x y ∧
    pairedNormSq (pairedSkewAct y) = pairedNormSq y := by
  constructor
  · unfold pairedSkewForm pairedDot pairedSkewAct
    rw [← sum_neg_fin]
    refine Finset.sum_congr rfl fun k _ => by ring
  · unfold pairedNormSq pairedDot pairedSkewAct
    refine Finset.sum_congr rfl fun k _ => by ring

private lemma pairedSkewForm_code {K : ℕ} (hK : 0 < K) (c : ℝ) (u : Fin K → ℝ → ℝ) (E₁ E₂ : ℝ) :
    pairedSkewForm (pairedCode c u E₁) (pairedCode c u E₂) =
      (c ^ 2 / (K : ℝ)) *
        ∑ k : Fin K,
          (Real.sqrt (u k E₁) * Real.sqrt (1 - u k E₂) -
           Real.sqrt (1 - u k E₁) * Real.sqrt (u k E₂)) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  unfold pairedSkewForm pairedDot pairedSkewAct pairedCode
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hKsq : (c / Real.sqrt (K : ℝ)) ^ 2 = c ^ 2 / (K : ℝ) := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hKr)]
  calc c / Real.sqrt (K : ℝ) * Real.sqrt (1 - u k E₁) * -(c / Real.sqrt (K : ℝ) * Real.sqrt (u k E₂)) +
        c / Real.sqrt (K : ℝ) * Real.sqrt (u k E₁) * (c / Real.sqrt (K : ℝ) * Real.sqrt (1 - u k E₂))
      = (c / Real.sqrt (K : ℝ)) ^ 2 *
          (Real.sqrt (u k E₁) * Real.sqrt (1 - u k E₂) -
           Real.sqrt (1 - u k E₁) * Real.sqrt (u k E₂)) := by ring
    _ = c ^ 2 / (K : ℝ) *
          (Real.sqrt (u k E₁) * Real.sqrt (1 - u k E₂) -
           Real.sqrt (1 - u k E₁) * Real.sqrt (u k E₂)) := by rw [hKsq]

/-- **Theorem 30 (`paired_order_bound`)**:
For any `K > 0` and ordered activations `0 ≤ u_k(E₂) ≤ u_k(E₁) ≤ 1`, the unit-operator-norm
antisymmetric bilinear form satisfies
`(c² / K) · ∑ k, (u_k(E₁) - u_k(E₂)) ≤ ψ(E₁)ᵀ S ψ(E₂)`. -/
theorem paired_order_bound {K : ℕ} (hK : 0 < K) (c : ℝ) (u : Fin K → ℝ → ℝ) (E₁ E₂ : ℝ)
    (h0 : ∀ k : Fin K, 0 ≤ u k E₂) (hle : ∀ k : Fin K, u k E₂ ≤ u k E₁)
    (h1 : ∀ k : Fin K, u k E₁ ≤ 1) :
    (c ^ 2 / (K : ℝ)) * (∑ k : Fin K, (u k E₁ - u k E₂)) ≤
      pairedSkewForm (pairedCode c u E₁) (pairedCode c u E₂) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [pairedSkewForm_code hK]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg c) (le_of_lt hKr))
  exact Finset.sum_le_sum fun k _ => (quadrature_order (h0 k) (hle k) (h1 k)).1

/-- **Theorem 31 (`paired_order_pos_iff`)**:
For `K > 0`, `c ≠ 0`, and ordered activations `0 ≤ u_k(E₂) ≤ u_k(E₁) ≤ 1`, the antisymmetric
bilinear order score is strictly positive **if and only if** at least one knot activation strictly
increases (`∃ k, u_k(E₂) < u_k(E₁)`). -/
theorem paired_order_pos_iff {K : ℕ} (hK : 0 < K) (c : ℝ) (hc : c ≠ 0)
    (u : Fin K → ℝ → ℝ) (E₁ E₂ : ℝ)
    (h0 : ∀ k : Fin K, 0 ≤ u k E₂) (hle : ∀ k : Fin K, u k E₂ ≤ u k E₁)
    (h1 : ∀ k : Fin K, u k E₁ ≤ 1) :
    0 < pairedSkewForm (pairedCode c u E₁) (pairedCode c u E₂) ↔
      ∃ k : Fin K, u k E₂ < u k E₁ := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hfac_pos : 0 < c ^ 2 / (K : ℝ) := div_pos (sq_pos_ne hc) hKr
  rw [pairedSkewForm_code hK]
  set f : Fin K → ℝ := fun k =>
    Real.sqrt (u k E₁) * Real.sqrt (1 - u k E₂) - Real.sqrt (1 - u k E₁) * Real.sqrt (u k E₂)
  have hf_nn : ∀ k : Fin K, 0 ≤ f k := fun k =>
    le_trans (sub_nonneg.mpr (hle k)) (quadrature_order (h0 k) (hle k) (h1 k)).1
  constructor
  · intro hpos
    by_contra hno
    have heq_all : ∀ k : Fin K, u k E₁ = u k E₂ := by
      intro k
      have hge : u k E₁ ≤ u k E₂ := le_of_not_gt fun hlt => hno ⟨k, hlt⟩
      exact le_antisymm hge (hle k)
    have hsum0 : ∑ k : Fin K, f k = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      dsimp only [f]; rw [heq_all k]; ring
    rw [hsum0, mul_zero] at hpos
    linarith
  · rintro ⟨k₀, hlt⟩
    have hk₀_pos : 0 < f k₀ := (quadrature_order (h0 k₀) (hle k₀) (h1 k₀)).2.mpr hlt
    have hsum_pos : 0 < ∑ k : Fin K, f k := lt_of_lt_of_le hk₀_pos (sum_ge_single f hf_nn k₀)
    exact mul_pos hfac_pos hsum_pos

/-- **Theorem 32 (`paired_step_order_exact`)**:
For hard step knots `u_k(E) = 1[E ≥ c_k]` and ANY `E₁, E₂ ∈ ℝ`, the paired skew-bilinear score
equals the exact scaled bin-count difference `(c² / K) · (n(E₁) - n(E₂))`. -/
theorem paired_step_order_exact {K : ℕ} (hK : 0 < K) (c : ℝ) (knots : Fin K → ℝ) (E₁ E₂ : ℝ) :
    pairedSkewForm (pairedCode c (stepAct knots) E₁) (pairedCode c (stepAct knots) E₂) =
      (c ^ 2 / (K : ℝ)) * (knotCount knots E₁ - knotCount knots E₂) := by
  rw [pairedSkewForm_code hK]
  congr 1
  unfold knotCount
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : knots k ≤ E₁ <;> by_cases h2 : knots k ≤ E₂
  · simp only [stepAct, ite_eq_left h1, ite_eq_left h2, sub_self, Real.sqrt_zero, Real.sqrt_one]; ring
  · simp only [stepAct, ite_eq_left h1, ite_eq_right h2, sub_zero, sub_self, Real.sqrt_zero, Real.sqrt_one]; ring
  · simp only [stepAct, ite_eq_right h1, ite_eq_left h2, sub_zero, sub_self, Real.sqrt_zero, Real.sqrt_one]; ring
  · simp only [stepAct, ite_eq_right h1, ite_eq_right h2, sub_zero, Real.sqrt_zero, Real.sqrt_one]; ring

/-- **Theorem 33 (`augmented_step_gram`)**:
Exact isometric compression of the `2K`-dim hard-knot paired code to the balanced `(K + 1)`-dim
augmented bipolar code `φ(E) = (c / √2, (c / √(2K)) · σ(E))`:
1. Constant norm `⟨φ(E), φ(E)⟩ = c²`;
2. Exact Gram isometry `⟨φ(E₁), φ(E₂)⟩ = ⟨ψ_step(E₁), ψ_step(E₂)⟩` for ALL `E₁, E₂ ∈ ℝ`;
3. Identical coordinate threshold margins `±c / √(2K)` on every knot `k ∈ Fin K`. -/
theorem augmented_step_gram {K : ℕ} (hK : 0 < K) (c : ℝ) (knots : Fin K → ℝ) (E₁ E₂ : ℝ) :
    augDot (augmentedCode c knots E₁) (augmentedCode c knots E₁) = c ^ 2 ∧
    augDot (augmentedCode c knots E₁) (augmentedCode c knots E₂) =
      pairedDot (pairedCode c (stepAct knots) E₁) (pairedCode c (stepAct knots) E₂) ∧
    (∀ k : Fin K,
      (knots k ≤ E₁ → (augmentedCode c knots E₁).2 k = c / Real.sqrt (2 * (K : ℝ))) ∧
      (E₁ < knots k → (augmentedCode c knots E₁).2 k = -(c / Real.sqrt (2 * (K : ℝ))))) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
  have hgram :
      augDot (augmentedCode c knots E₁) (augmentedCode c knots E₂) =
        pairedDot (pairedCode c (stepAct knots) E₁) (pairedCode c (stepAct knots) E₂) := by
    unfold augDot augmentedCode eucDot pairedDot pairedCode
    dsimp only
    have hanchor : c / Real.sqrt 2 * (c / Real.sqrt 2) = ∑ _ : Fin K, c ^ 2 / (2 * (K : ℝ)) := by
      rw [sum_const_fin]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hl : c / Real.sqrt 2 * (c / Real.sqrt 2) = c ^ 2 / 2 := by
        rw [div_mul_div_comm, h2]; ring
      rw [hl, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
      symm
      calc (K : ℝ) * (c ^ 2 / (2 * (K : ℝ))) * 2 = c ^ 2 / (2 * (K : ℝ)) * (2 * (K : ℝ)) := by ring
        _ = c ^ 2 := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hKne)
    rw [hanchor, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq2K : (c / Real.sqrt (2 * (K : ℝ))) * (c / Real.sqrt (2 * (K : ℝ))) =
        c ^ 2 / (2 * (K : ℝ)) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; ring
    have hsqK : (c / Real.sqrt (K : ℝ)) * (c / Real.sqrt (K : ℝ)) = c ^ 2 / (K : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hKr)]; ring
    have hlhs :
        c ^ 2 / (2 * (K : ℝ)) +
          c / Real.sqrt (2 * (K : ℝ)) * bipolarThermometer knots E₁ k *
            (c / Real.sqrt (2 * (K : ℝ)) * bipolarThermometer knots E₂ k) =
        c ^ 2 / (2 * (K : ℝ)) * (1 + bipolarThermometer knots E₁ k * bipolarThermometer knots E₂ k) := by
      calc c ^ 2 / (2 * (K : ℝ)) +
            c / Real.sqrt (2 * (K : ℝ)) * bipolarThermometer knots E₁ k *
              (c / Real.sqrt (2 * (K : ℝ)) * bipolarThermometer knots E₂ k)
          = c ^ 2 / (2 * (K : ℝ)) +
              (c / Real.sqrt (2 * (K : ℝ)) * (c / Real.sqrt (2 * (K : ℝ)))) *
                (bipolarThermometer knots E₁ k * bipolarThermometer knots E₂ k) := by ring
        _ = c ^ 2 / (2 * (K : ℝ)) *
              (1 + bipolarThermometer knots E₁ k * bipolarThermometer knots E₂ k) := by
            rw [hsq2K]; ring
    have hrhs :
        c / Real.sqrt (K : ℝ) * Real.sqrt (1 - stepAct knots k E₁) *
            (c / Real.sqrt (K : ℝ) * Real.sqrt (1 - stepAct knots k E₂)) +
          c / Real.sqrt (K : ℝ) * Real.sqrt (stepAct knots k E₁) *
            (c / Real.sqrt (K : ℝ) * Real.sqrt (stepAct knots k E₂)) =
        c ^ 2 / (K : ℝ) *
          (Real.sqrt (1 - stepAct knots k E₁) * Real.sqrt (1 - stepAct knots k E₂) +
           Real.sqrt (stepAct knots k E₁) * Real.sqrt (stepAct knots k E₂)) := by
      calc c / Real.sqrt (K : ℝ) * Real.sqrt (1 - stepAct knots k E₁) *
              (c / Real.sqrt (K : ℝ) * Real.sqrt (1 - stepAct knots k E₂)) +
            c / Real.sqrt (K : ℝ) * Real.sqrt (stepAct knots k E₁) *
              (c / Real.sqrt (K : ℝ) * Real.sqrt (stepAct knots k E₂))
          = (c / Real.sqrt (K : ℝ) * (c / Real.sqrt (K : ℝ))) *
              (Real.sqrt (1 - stepAct knots k E₁) * Real.sqrt (1 - stepAct knots k E₂) +
               Real.sqrt (stepAct knots k E₁) * Real.sqrt (stepAct knots k E₂)) := by ring
        _ = _ := by rw [hsqK]
    rw [hlhs, hrhs]
    by_cases h1 : knots k ≤ E₁ <;> by_cases h2 : knots k ≤ E₂
    · simp only [bipolarThermometer, stepAct, ite_eq_left h1, ite_eq_left h2, sub_self,
        Real.sqrt_zero, Real.sqrt_one]; ring
    · simp only [bipolarThermometer, stepAct, ite_eq_left h1, ite_eq_right h2, sub_zero, sub_self,
        Real.sqrt_zero, Real.sqrt_one]; ring
    · simp only [bipolarThermometer, stepAct, ite_eq_right h1, ite_eq_left h2, sub_zero, sub_self,
        Real.sqrt_zero, Real.sqrt_one]; ring
    · simp only [bipolarThermometer, stepAct, ite_eq_right h1, ite_eq_right h2, sub_zero,
        Real.sqrt_zero, Real.sqrt_one]; ring
  have hnorm : augDot (augmentedCode c knots E₁) (augmentedCode c knots E₁) = c ^ 2 := by
    have hu0 : ∀ k : Fin K, 0 ≤ stepAct knots k E₁ := fun k => by
      unfold stepAct; split_ifs <;> norm_num
    have hu1 : ∀ k : Fin K, stepAct knots k E₁ ≤ 1 := fun k => by
      unfold stepAct; split_ifs <;> norm_num
    have hps := paired_sqnorm hK c (stepAct knots) E₁ hu0 hu1
    have hself : augDot (augmentedCode c knots E₁) (augmentedCode c knots E₁) =
        pairedNormSq (pairedCode c (stepAct knots) E₁) := by
      unfold augDot augmentedCode eucDot pairedNormSq pairedDot pairedCode
      dsimp only
      have hanchor : c / Real.sqrt 2 * (c / Real.sqrt 2) = ∑ _ : Fin K, c ^ 2 / (2 * (K : ℝ)) := by
        rw [sum_const_fin]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hl : c / Real.sqrt 2 * (c / Real.sqrt 2) = c ^ 2 / 2 := by
          rw [div_mul_div_comm, h2]; ring
        rw [hl, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
        symm
        calc (K : ℝ) * (c ^ 2 / (2 * (K : ℝ))) * 2 = c ^ 2 / (2 * (K : ℝ)) * (2 * (K : ℝ)) := by ring
          _ = c ^ 2 := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hKne)
      rw [hanchor, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq2K : (c / Real.sqrt (2 * (K : ℝ))) * (c / Real.sqrt (2 * (K : ℝ))) =
          c ^ 2 / (2 * (K : ℝ)) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; ring
      have hsqK : (c / Real.sqrt (K : ℝ)) * (c / Real.sqrt (K : ℝ)) = c ^ 2 / (K : ℝ) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hKr)]; ring
      by_cases h1 : knots k ≤ E₁
      · simp only [bipolarThermometer, stepAct, ite_eq_left h1, sub_self, Real.sqrt_zero, Real.sqrt_one]
        calc c ^ 2 / (2 * (K : ℝ)) +
              c / Real.sqrt (2 * (K : ℝ)) * 1 * (c / Real.sqrt (2 * (K : ℝ)) * 1)
            = c ^ 2 / (2 * (K : ℝ)) + (c / Real.sqrt (2 * (K : ℝ)) * (c / Real.sqrt (2 * (K : ℝ)))) := by ring
          _ = c ^ 2 / (K : ℝ) := by rw [hsq2K]; ring
          _ = c / Real.sqrt (K : ℝ) * 0 * (c / Real.sqrt (K : ℝ) * 0) +
                c / Real.sqrt (K : ℝ) * 1 * (c / Real.sqrt (K : ℝ) * 1) := by
              rw [← hsqK]; ring
      · simp only [bipolarThermometer, stepAct, ite_eq_right h1, sub_zero, Real.sqrt_zero, Real.sqrt_one]
        calc c ^ 2 / (2 * (K : ℝ)) +
              c / Real.sqrt (2 * (K : ℝ)) * -1 * (c / Real.sqrt (2 * (K : ℝ)) * -1)
            = c ^ 2 / (2 * (K : ℝ)) + (c / Real.sqrt (2 * (K : ℝ)) * (c / Real.sqrt (2 * (K : ℝ)))) := by ring
          _ = c ^ 2 / (K : ℝ) := by rw [hsq2K]; ring
          _ = c / Real.sqrt (K : ℝ) * 1 * (c / Real.sqrt (K : ℝ) * 1) +
                c / Real.sqrt (K : ℝ) * 0 * (c / Real.sqrt (K : ℝ) * 0) := by
              rw [← hsqK]; ring
    rw [hself, hps]
  refine ⟨hnorm, hgram, fun k => ⟨?_, ?_⟩⟩
  · intro hge
    unfold augmentedCode bipolarThermometer
    dsimp only
    rw [ite_eq_left hge, mul_one]
  · intro hlt
    unfold augmentedCode bipolarThermometer
    dsimp only
    rw [ite_eq_right (not_le.mpr hlt)]
    ring

/-- **Theorem 34 (`augmented_step_order`)**:
The balanced `(K + 1)`-dimensional skew operator `T = [[0, -v_Kᵀ], [v_K, 0]]` is:
1. strictly antisymmetric (`⟨y, T x⟩ = -⟨x, T y⟩`);
2. contractive with exact operator norm `1` (`‖T y‖₂² ≤ ‖y‖₂²`, attained at `(1, 0)`);
3. reproduces the exact paired bin-count order score
   `φ(E₁)ᵀ T φ(E₂) = (c² / K) · (n(E₁) - n(E₂))` for ALL `E₁, E₂ ∈ ℝ`. -/
theorem augmented_step_order {K : ℕ} (hK : 0 < K) (c : ℝ) (knots : Fin K → ℝ) :
    (∀ x y : ℝ × (Fin K → ℝ), augDot y (augSkewAct x) = -augDot x (augSkewAct y)) ∧
    (∀ y : ℝ × (Fin K → ℝ), augDot (augSkewAct y) (augSkewAct y) ≤ augDot y y) ∧
    augDot (augSkewAct (1, (0 : Fin K → ℝ))) (augSkewAct (1, (0 : Fin K → ℝ))) =
      augDot (1, (0 : Fin K → ℝ)) (1, (0 : Fin K → ℝ)) ∧
    (∀ E₁ E₂ : ℝ,
      augDot (augmentedCode c knots E₁) (augSkewAct (augmentedCode c knots E₂)) =
        (c ^ 2 / (K : ℝ)) * (knotCount knots E₁ - knotCount knots E₂)) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
  have hskew : ∀ x y : ℝ × (Fin K → ℝ), augDot y (augSkewAct x) = -augDot x (augSkewAct y) := by
    intro x y
    unfold augDot augSkewAct eucDot
    dsimp only
    have h1 : (∑ k : Fin K, y.2 k * (x.1 / Real.sqrt (K : ℝ))) =
        (∑ k : Fin K, y.2 k) * (x.1 / Real.sqrt (K : ℝ)) := by rw [Finset.sum_mul]
    have h2 : (∑ k : Fin K, x.2 k * (y.1 / Real.sqrt (K : ℝ))) =
        (∑ k : Fin K, x.2 k) * (y.1 / Real.sqrt (K : ℝ)) := by rw [Finset.sum_mul]
    rw [h1, h2]
    ring
  have hop : ∀ y : ℝ × (Fin K → ℝ), augDot (augSkewAct y) (augSkewAct y) ≤ augDot y y := by
    intro y
    unfold augDot augSkewAct
    dsimp only
    rw [eucDot_self, eucDot_self]
    have hfirst : (-(∑ k : Fin K, y.2 k) / Real.sqrt (K : ℝ)) *
        (-(∑ k : Fin K, y.2 k) / Real.sqrt (K : ℝ)) =
        (∑ k : Fin K, y.2 k) ^ 2 / (K : ℝ) := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hKr)]; ring
    have hsecond : eucNormSq (fun _ : Fin K => y.1 / Real.sqrt (K : ℝ)) = y.1 ^ 2 := by
      unfold eucNormSq
      rw [sum_const_fin, div_pow, Real.sq_sqrt (le_of_lt hKr), mul_div_cancel_left_aux hKne]
    have hcs : (∑ k : Fin K, y.2 k) ^ 2 / (K : ℝ) ≤ eucNormSq y.2 := by
      have h := eucDot_sq_le (fun _ : Fin K => (1 : ℝ)) y.2
      have hdot1 : eucDot (fun _ : Fin K => (1 : ℝ)) y.2 = ∑ k : Fin K, y.2 k := by
        unfold eucDot; refine Finset.sum_congr rfl fun k _ => one_mul _
      have hnsq1 : eucNormSq (fun _ : Fin K => (1 : ℝ)) = (K : ℝ) := by
        unfold eucNormSq
        have : (∑ _ : Fin K, (1 : ℝ) ^ 2) = ∑ _ : Fin K, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun _ _ => one_pow 2
        rw [this, sum_const_fin, mul_one]
      rw [hdot1, hnsq1] at h
      exact (div_le_iff₀ hKr).mpr (by linarith)
    rw [hfirst, hsecond]
    linarith [sq y.1]
  have hattain : augDot (augSkewAct (1, (0 : Fin K → ℝ))) (augSkewAct (1, (0 : Fin K → ℝ))) =
      augDot (1, (0 : Fin K → ℝ)) (1, (0 : Fin K → ℝ)) := by
    unfold augDot augSkewAct eucDot
    dsimp only
    simp only [Pi.zero_apply]
    have h0 : (∑ _ : Fin K, (0 : ℝ)) = 0 := by rw [sum_const_fin, mul_zero]
    have h1 : (∑ _ : Fin K, (1 / Real.sqrt (K : ℝ)) * (1 / Real.sqrt (K : ℝ))) = 1 := by
      rw [sum_const_fin, div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hKr), one_mul,
        mul_div_cancel_left_aux hKne]
    have h2 : (∑ _ : Fin K, (0 : ℝ) * 0) = 0 := by
      have : (∑ _ : Fin K, (0 : ℝ) * 0) = ∑ _ : Fin K, (0 : ℝ) := by
        refine Finset.sum_congr rfl fun _ _ => mul_zero 0
      rw [this, h0]
    rw [h0, h1, h2]
    ring
  have horder : ∀ E₁ E₂ : ℝ,
      augDot (augmentedCode c knots E₁) (augSkewAct (augmentedCode c knots E₂)) =
        (c ^ 2 / (K : ℝ)) * (knotCount knots E₁ - knotCount knots E₂) := by
    intro E₁ E₂
    unfold augDot augmentedCode augSkewAct eucDot
    dsimp only
    have hsqrt2K : Real.sqrt (2 * (K : ℝ)) = Real.sqrt 2 * Real.sqrt (K : ℝ) :=
      Real.sqrt_mul (by norm_num) (K : ℝ)
    have hsum1 :
        (∑ k : Fin K,
          c / Real.sqrt (2 * (K : ℝ)) * bipolarThermometer knots E₁ k *
            (c / Real.sqrt 2 / Real.sqrt (K : ℝ))) =
        (c ^ 2 / (2 * (K : ℝ))) * ∑ k : Fin K, bipolarThermometer knots E₁ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsqrt2K]
      have hfac : c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * (c / Real.sqrt 2 / Real.sqrt (K : ℝ)) =
          c ^ 2 / (2 * (K : ℝ)) := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hK2 : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt (le_of_lt hKr)
        rw [div_div, div_mul_div_comm]
        have hden : (Real.sqrt 2 * Real.sqrt (K : ℝ)) * (Real.sqrt 2 * Real.sqrt (K : ℝ)) =
            2 * (K : ℝ) := by
          calc (Real.sqrt 2 * Real.sqrt (K : ℝ)) * (Real.sqrt 2 * Real.sqrt (K : ℝ))
              = Real.sqrt 2 ^ 2 * Real.sqrt (K : ℝ) ^ 2 := by ring
            _ = 2 * (K : ℝ) := by rw [h2, hK2]
        rw [hden]; ring
      calc c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * bipolarThermometer knots E₁ k *
            (c / Real.sqrt 2 / Real.sqrt (K : ℝ))
          = (c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * (c / Real.sqrt 2 / Real.sqrt (K : ℝ))) *
              bipolarThermometer knots E₁ k := by ring
        _ = c ^ 2 / (2 * (K : ℝ)) * bipolarThermometer knots E₁ k := by rw [hfac]
    have hsum2 :
        c / Real.sqrt 2 * (-(∑ k : Fin K, c / Real.sqrt (2 * (K : ℝ)) * bipolarThermometer knots E₂ k) /
          Real.sqrt (K : ℝ)) =
        -(c ^ 2 / (2 * (K : ℝ))) * ∑ k : Fin K, bipolarThermometer knots E₂ k := by
      rw [← Finset.mul_sum, hsqrt2K]
      have hfac : c / Real.sqrt 2 * (c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) / Real.sqrt (K : ℝ)) =
          c ^ 2 / (2 * (K : ℝ)) := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hK2 : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt (le_of_lt hKr)
        rw [div_div, div_mul_div_comm]
        have hden : Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) =
            2 * (K : ℝ) := by
          calc Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ))
              = Real.sqrt 2 ^ 2 * Real.sqrt (K : ℝ) ^ 2 := by ring
            _ = 2 * (K : ℝ) := by rw [h2, hK2]
        rw [hden]; ring
      calc c / Real.sqrt 2 *
            (-(c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) * ∑ k : Fin K, bipolarThermometer knots E₂ k) /
              Real.sqrt (K : ℝ))
          = -(c / Real.sqrt 2 * (c / (Real.sqrt 2 * Real.sqrt (K : ℝ)) / Real.sqrt (K : ℝ))) *
              ∑ k : Fin K, bipolarThermometer knots E₂ k := by ring
        _ = -(c ^ 2 / (2 * (K : ℝ))) * ∑ k : Fin K, bipolarThermometer knots E₂ k := by rw [hfac]
    rw [hsum1, hsum2]
    have hcomb :
        -(c ^ 2 / (2 * (K : ℝ))) * ∑ k : Fin K, bipolarThermometer knots E₂ k +
          c ^ 2 / (2 * (K : ℝ)) * ∑ k : Fin K, bipolarThermometer knots E₁ k =
        (c ^ 2 / (2 * (K : ℝ))) *
          ∑ k : Fin K, (bipolarThermometer knots E₁ k - bipolarThermometer knots E₂ k) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hcomb]
    have hdiff_eq :
        (∑ k : Fin K, (bipolarThermometer knots E₁ k - bipolarThermometer knots E₂ k)) =
          2 * (knotCount knots E₁ - knotCount knots E₂) := by
      unfold knotCount
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold bipolarThermometer stepAct
      by_cases h1 : knots k ≤ E₁ <;> by_cases h2 : knots k ≤ E₂
      · simp only [ite_eq_left h1, ite_eq_left h2]; ring
      · simp only [ite_eq_left h1, ite_eq_right h2]; ring
      · simp only [ite_eq_right h1, ite_eq_left h2]; ring
      · simp only [ite_eq_right h1, ite_eq_right h2]; ring
    rw [hdiff_eq]
    ring
  exact ⟨hskew, hop, hattain, horder⟩

/-- **Theorem 35 (`scaled_write_norm`)**:
Exact pre-RMSNorm norm expansion under a scaled isometry `W` (`⟨W x, W y⟩ = β² ⟨x, y⟩`):
1. `‖h₀ + W x‖₂² = ‖h₀‖₂² + β² ‖x‖₂² + 2 ⟨h₀, W x⟩`;
2. When `⟨h₀, W x⟩ = 0` and `‖x‖₂² = c²` (`ρ₀ = √(‖h₀‖₂² + β² c² + D·ε) > 0`), parameter-free
   RMSNorm becomes an **exact fixed scalar multiplication** `γ_ε(h₀ + W x) = (√D / ρ₀)(h₀ + W x)`
   with zero nonlinear norm distortion. -/
theorem scaled_write_norm {K D : ℕ} (ε β c : ℝ) (h₀ : Fin D → ℝ)
    (W : (Fin K → ℝ × ℝ) → (Fin D → ℝ)) (hW : IsScaledIsometry W β)
    (x : Fin K → ℝ × ℝ) :
    eucNormSq (fun i => h₀ i + W x i) =
      eucNormSq h₀ + β ^ 2 * pairedNormSq x + 2 * eucDot h₀ (W x) ∧
    (eucDot h₀ (W x) = 0 → pairedNormSq x = c ^ 2 →
      let ρ₀ := Real.sqrt (eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε)
      rmsNorm ε (fun i => h₀ i + W x i) =
        fun i => (Real.sqrt (D : ℝ) / ρ₀) * (h₀ i + W x i)) := by
  have hnsq : eucNormSq (fun i => h₀ i + W x i) =
      eucNormSq h₀ + β ^ 2 * pairedNormSq x + 2 * eucDot h₀ (W x) := by
    rw [eucNormSq_add, ← eucDot_self (W x), hW.2.1 x x]
    unfold pairedNormSq
    ring
  refine ⟨hnsq, fun h0 hx => ?_⟩
  dsimp only
  funext i
  unfold rmsNorm
  rw [hnsq, h0, hx]
  have heq : eucNormSq h₀ + β ^ 2 * c ^ 2 + 2 * 0 + (D : ℝ) * ε =
      eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε := by ring
  rw [heq]
  ring

/-- **Theorem 36 (`scaled_write_chord`)**:
Under a scaled isometry `W` orthogonal to `h₀` and constant-norm features `‖x₁‖₂² = ‖x₂‖₂² = c²`:
1. Every post-RMSNorm chord transfers **isotropically** with constant gain `√D · β / ρ₀`;
2. Every feature probe `w` lifts to `w' = W w / β` with identical norm `‖w'‖₂² = ‖w‖₂²` and
   exact post-RMSNorm score `(√D · β / ρ₀) ⟨w, x₁⟩` (zero RMSNorm saturation). -/
theorem scaled_write_chord {K D : ℕ} (ε β c : ℝ)
    (h₀ : Fin D → ℝ) (W : (Fin K → ℝ × ℝ) → (Fin D → ℝ)) (hW : IsScaledIsometry W β)
    (x₁ x₂ : Fin K → ℝ × ℝ)
    (h01 : eucDot h₀ (W x₁) = 0) (h02 : eucDot h₀ (W x₂) = 0)
    (hx₁ : pairedNormSq x₁ = c ^ 2) (hx₂ : pairedNormSq x₂ = c ^ 2) :
    let ρ₀ := Real.sqrt (eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε)
    eucNorm (fun i => rmsNorm ε (fun j => h₀ j + W x₂ j) i - rmsNorm ε (fun j => h₀ j + W x₁ j) i) =
      (Real.sqrt (D : ℝ) * β / ρ₀) *
        Real.sqrt (pairedNormSq (fun k => ((x₂ k).1 - (x₁ k).1, (x₂ k).2 - (x₁ k).2))) ∧
    (∀ w : Fin K → ℝ × ℝ, eucDot h₀ (W w) = 0 →
      let w' : Fin D → ℝ := fun i => W w i / β
      eucNormSq w' = pairedNormSq w ∧
      eucDot w' (rmsNorm ε (fun j => h₀ j + W x₁ j)) =
        (Real.sqrt (D : ℝ) * β / ρ₀) * pairedDot w x₁) := by
  dsimp only
  set ρ₀ := Real.sqrt (eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε)
  have hβpos : 0 < β := hW.1
  have hβne : β ≠ 0 := ne_of_gt hβpos
  have hρ₀_nn : 0 ≤ ρ₀ := Real.sqrt_nonneg _
  have hγ₁ := (scaled_write_norm ε β c h₀ W hW x₁).2 h01 hx₁
  have hγ₂ := (scaled_write_norm ε β c h₀ W hW x₂).2 h02 hx₂
  have hchord :
      eucNorm (fun i => rmsNorm ε (fun j => h₀ j + W x₂ j) i - rmsNorm ε (fun j => h₀ j + W x₁ j) i) =
        (Real.sqrt (D : ℝ) * β / ρ₀) *
          Real.sqrt (pairedNormSq (fun k => ((x₂ k).1 - (x₁ k).1, (x₂ k).2 - (x₁ k).2))) := by
    rw [hγ₁, hγ₂]
    set dx : Fin K → ℝ × ℝ := fun k => ((x₂ k).1 - (x₁ k).1, (x₂ k).2 - (x₁ k).2)
    have hdiff : (fun i => Real.sqrt (D : ℝ) / ρ₀ * (h₀ i + W x₂ i) -
        Real.sqrt (D : ℝ) / ρ₀ * (h₀ i + W x₁ i)) =
        fun i => (Real.sqrt (D : ℝ) / ρ₀) * W dx i := by
      funext i; rw [hW.2.2 x₂ x₁ i]; ring
    rw [hdiff, eucNorm_smul, abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hρ₀_nn)]
    have hWdx : eucNorm (W dx) = β * Real.sqrt (pairedNormSq dx) := by
      unfold eucNorm
      rw [← eucDot_self (W dx), hW.2.1 dx dx]
      unfold pairedNormSq
      rw [Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq (le_of_lt hβpos)]
    rw [hWdx]
    ring
  refine ⟨hchord, fun w hw0 => ?_⟩
  set w' : Fin D → ℝ := fun i => W w i / β
  have hw'_smul : w' = fun i => β⁻¹ * W w i := by
    funext i; dsimp only [w']; rw [div_eq_mul_inv]; ring
  have hw'_nsq : eucNormSq w' = pairedNormSq w := by
    rw [hw'_smul, eucNormSq_smul, ← eucDot_self (W w), hW.2.1 w w, inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hβne), one_mul]
    rfl
  have hw'_dot : eucDot w' (rmsNorm ε (fun j => h₀ j + W x₁ j)) =
      (Real.sqrt (D : ℝ) * β / ρ₀) * pairedDot w x₁ := by
    rw [hγ₁, eucDot_smul_right, eucDot_add_right, hw'_smul, eucDot_smul_left, eucDot_smul_left,
      eucDot_comm (W w) h₀, hw0, hW.2.1 w x₁]
    have hcancel : β⁻¹ * (β ^ 2 * pairedDot w x₁) = β * pairedDot w x₁ := by
      calc β⁻¹ * (β ^ 2 * pairedDot w x₁) = (β⁻¹ * β) * β * pairedDot w x₁ := by ring
        _ = β * pairedDot w x₁ := by rw [inv_mul_cancel₀ hβne, one_mul]
    rw [hcancel]
    ring
  exact ⟨hw'_nsq, hw'_dot⟩

/-- **Theorem 37 (`write_gain_perturbation`)**:
Non-orthogonal baseline perturbation stability bound: keeping `IsScaledIsometry W β` and
`‖x‖₂² = c²`, if the prompt-dependent baseline cross-term satisfies `|⟨h₀, W x⟩| ≤ η` with
`2η < ρ₀² = ‖h₀‖₂² + β² c² + D·ε`, then actual RMSNorm output deviates from the nominal
constant-gain vector `γ̄_E = (√D / ρ₀)(h₀ + W x)` by at most
`Δ_η = 2 √D · η / (ρ₀ (ρ₀ + √(ρ₀² - 2η)))`. -/
theorem write_gain_perturbation {K D : ℕ} (hD : 0 < D) (ε β c η : ℝ) (hε : 0 ≤ ε)
    (h₀ : Fin D → ℝ) (W : (Fin K → ℝ × ℝ) → (Fin D → ℝ)) (hW : IsScaledIsometry W β)
    (x : Fin K → ℝ × ℝ) (hx : pairedNormSq x = c ^ 2)
    (hη0 : 0 ≤ η) (hq : |eucDot h₀ (W x)| ≤ η)
    (hρ0 : 2 * η < eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε) :
    let ρ0sq := eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε
    let ρ₀ := Real.sqrt ρ0sq
    let hE : Fin D → ℝ := fun i => h₀ i + W x i
    let γBar : Fin D → ℝ := fun i => Real.sqrt (D : ℝ) * hE i / ρ₀
    eucNorm (fun i => rmsNorm ε hE i - γBar i) ≤
      2 * Real.sqrt (D : ℝ) * η / (ρ₀ * (ρ₀ + Real.sqrt (ρ0sq - 2 * η))) := by
  dsimp only
  set ρ0sq := eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε
  set ρ₀ := Real.sqrt ρ0sq
  set hE : Fin D → ℝ := fun i => h₀ i + W x i
  set γBar : Fin D → ℝ := fun i => Real.sqrt (D : ℝ) * hE i / ρ₀
  set ρE := Real.sqrt (eucNormSq hE + (D : ℝ) * ε)
  have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hρ0sq_pos : 0 < ρ0sq := by linarith
  have hρ₀_pos : 0 < ρ₀ := Real.sqrt_pos.mpr hρ0sq_pos
  have hρ₀_sq : ρ₀ ^ 2 = ρ0sq := Real.sq_sqrt (le_of_lt hρ0sq_pos)
  have hnsq := (scaled_write_norm ε β c h₀ W hW x).1
  rw [hx] at hnsq
  have hρEsq_eq : eucNormSq hE + (D : ℝ) * ε = ρ0sq + 2 * eucDot h₀ (W x) := by
    dsimp only [hE, ρ0sq]; linarith
  have hq_lo : -η ≤ eucDot h₀ (W x) := (abs_le.mp hq).1
  have hlow_pos : 0 < ρ0sq - 2 * η := by linarith
  have hρEsq_ge : ρ0sq - 2 * η ≤ eucNormSq hE + (D : ℝ) * ε := by linarith
  have hρEsq_pos : 0 < eucNormSq hE + (D : ℝ) * ε := lt_of_lt_of_le hlow_pos hρEsq_ge
  have hρE_pos : 0 < ρE := Real.sqrt_pos.mpr hρEsq_pos
  have hρE_sq : ρE ^ 2 = ρ0sq + 2 * eucDot h₀ (W x) := by
    dsimp only [ρE]; rw [Real.sq_sqrt (le_of_lt hρEsq_pos), hρEsq_eq]
  have hρE_ge : Real.sqrt (ρ0sq - 2 * η) ≤ ρE := Real.sqrt_le_sqrt hρEsq_ge
  have hdiff_vec : (fun i => rmsNorm ε hE i - γBar i) =
      fun i => (Real.sqrt (D : ℝ) * (ρ₀ - ρE) / (ρE * ρ₀)) * hE i := by
    funext i
    unfold rmsNorm
    dsimp only [γBar, ρE]
    have hρEne : Real.sqrt (eucNormSq hE + (D : ℝ) * ε) ≠ 0 := ne_of_gt hρE_pos
    have hρ₀ne : ρ₀ ≠ 0 := ne_of_gt hρ₀_pos
    rw [show Real.sqrt (D : ℝ) * (ρ₀ - Real.sqrt (eucNormSq hE + (D : ℝ) * ε)) /
          (Real.sqrt (eucNormSq hE + (D : ℝ) * ε) * ρ₀) * hE i =
        Real.sqrt (D : ℝ) * hE i * (ρ₀ - Real.sqrt (eucNormSq hE + (D : ℝ) * ε)) /
          (Real.sqrt (eucNormSq hE + (D : ℝ) * ε) * ρ₀) by ring,
      eq_div_iff (mul_ne_zero hρEne hρ₀ne), sub_mul]
    have ha : Real.sqrt (D : ℝ) * hE i / Real.sqrt (eucNormSq hE + (D : ℝ) * ε) *
        (Real.sqrt (eucNormSq hE + (D : ℝ) * ε) * ρ₀) =
        Real.sqrt (D : ℝ) * hE i * ρ₀ := by
      calc Real.sqrt (D : ℝ) * hE i / Real.sqrt (eucNormSq hE + (D : ℝ) * ε) *
            (Real.sqrt (eucNormSq hE + (D : ℝ) * ε) * ρ₀)
          = (Real.sqrt (D : ℝ) * hE i / Real.sqrt (eucNormSq hE + (D : ℝ) * ε) *
              Real.sqrt (eucNormSq hE + (D : ℝ) * ε)) * ρ₀ := by ring
        _ = Real.sqrt (D : ℝ) * hE i * ρ₀ := by rw [div_mul_cancel₀ _ hρEne]
    have hb : Real.sqrt (D : ℝ) * hE i / ρ₀ * (Real.sqrt (eucNormSq hE + (D : ℝ) * ε) * ρ₀) =
        Real.sqrt (D : ℝ) * hE i * Real.sqrt (eucNormSq hE + (D : ℝ) * ε) := by
      calc Real.sqrt (D : ℝ) * hE i / ρ₀ * (Real.sqrt (eucNormSq hE + (D : ℝ) * ε) * ρ₀)
          = (Real.sqrt (D : ℝ) * hE i / ρ₀ * ρ₀) * Real.sqrt (eucNormSq hE + (D : ℝ) * ε) := by ring
        _ = Real.sqrt (D : ℝ) * hE i * Real.sqrt (eucNormSq hE + (D : ℝ) * ε) := by
            rw [div_mul_cancel₀ _ hρ₀ne]
    rw [ha, hb]; ring
  rw [hdiff_vec, eucNorm_smul, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (le_of_lt (mul_pos hρE_pos hρ₀_pos))]
  have hnorm_le_ρE : eucNorm hE ≤ ρE :=
    Real.sqrt_le_sqrt (by linarith [mul_nonneg (le_of_lt hDr) hε])
  have hratio_le1 : eucNorm hE / ρE ≤ 1 := (div_le_iff₀ hρE_pos).mpr (by linarith)
  have hrat_diff : |ρ₀ - ρE| ≤ 2 * η / (ρ₀ + Real.sqrt (ρ0sq - 2 * η)) := by
    have hprod : |ρ₀ - ρE| * (ρ₀ + ρE) = 2 * |eucDot h₀ (W x)| := by
      have h1 : |ρ₀ - ρE| * (ρ₀ + ρE) = |(ρ₀ - ρE) * (ρ₀ + ρE)| := by
        rw [abs_mul, abs_of_nonneg (le_of_lt (add_pos hρ₀_pos hρE_pos))]
      have h2 : (ρ₀ - ρE) * (ρ₀ + ρE) = -(2 * eucDot h₀ (W x)) := by
        nlinarith [hρ₀_sq, hρE_sq]
      rw [h1, h2, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [le_div_iff₀ (add_pos hρ₀_pos (Real.sqrt_pos.mpr hlow_pos))]
    have hstep1 : |ρ₀ - ρE| * (ρ₀ + Real.sqrt (ρ0sq - 2 * η)) ≤ |ρ₀ - ρE| * (ρ₀ + ρE) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hrew : Real.sqrt (D : ℝ) * |ρ₀ - ρE| / (ρE * ρ₀) * eucNorm hE =
      (Real.sqrt (D : ℝ) / ρ₀) * (eucNorm hE / ρE) * |ρ₀ - ρE| := by ring
  rw [hrew]
  have hstep1 : (Real.sqrt (D : ℝ) / ρ₀) * (eucNorm hE / ρE) * |ρ₀ - ρE| ≤
      (Real.sqrt (D : ℝ) / ρ₀) * 1 * (2 * η / (ρ₀ + Real.sqrt (ρ0sq - 2 * η))) := by
    have ha : (Real.sqrt (D : ℝ) / ρ₀) * (eucNorm hE / ρE) ≤ (Real.sqrt (D : ℝ) / ρ₀) * 1 :=
      mul_le_mul_of_nonneg_left hratio_le1 (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hρ₀_pos))
    exact mul_le_mul ha hrat_diff (abs_nonneg _) (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hρ₀_pos)) (by norm_num))
  have hrew2 : (Real.sqrt (D : ℝ) / ρ₀) * 1 * (2 * η / (ρ₀ + Real.sqrt (ρ0sq - 2 * η))) =
      2 * Real.sqrt (D : ℝ) * η / (ρ₀ * (ρ₀ + Real.sqrt (ρ0sq - 2 * η))) := by
    rw [mul_one, div_mul_div_comm]
    ring
  linarith

/-- **Theorem 38 (`perturbed_step_margin`)**:
Signed threshold margin persistence under non-orthogonal baseline cross-term `|⟨h₀, W ψ(E)⟩| ≤ η`:
subtracting the prompt-dependent nominal baseline offset `(√D / ρ₀) ⟨w', h₀⟩` from the lifted
unit probe `w' = W(pairedContrast k) / β`, hard step knots retain exact margin at least
`√D · β · c / (ρ₀ · √(2K)) - Δ_η` on both sides of every knot `k ∈ Fin K`. -/
theorem perturbed_step_margin {K D : ℕ} (hD : 0 < D) (hK : 0 < K)
    (ε β c η : ℝ) (hε : 0 ≤ ε)
    (h₀ : Fin D → ℝ) (W : (Fin K → ℝ × ℝ) → (Fin D → ℝ)) (hW : IsScaledIsometry W β)
    (knots : Fin K → ℝ) (k : Fin K) (E : ℝ)
    (hη0 : 0 ≤ η) (hq : |eucDot h₀ (W (pairedCode c (stepAct knots) E))| ≤ η)
    (hρ0 : 2 * η < eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε) :
    let ρ0sq := eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε
    let ρ₀ := Real.sqrt ρ0sq
    let Δη := 2 * Real.sqrt (D : ℝ) * η / (ρ₀ * (ρ₀ + Real.sqrt (ρ0sq - 2 * η)))
    let hE : Fin D → ℝ := fun i => h₀ i + W (pairedCode c (stepAct knots) E) i
    let w' : Fin D → ℝ := fun i => W (pairedContrast k) i / β
    let centeredScore := eucDot w' (rmsNorm ε hE) - (Real.sqrt (D : ℝ) / ρ₀) * eucDot w' h₀
    eucNormSq w' = 1 ∧
    (knots k ≤ E →
      Real.sqrt (D : ℝ) * β * c / (ρ₀ * Real.sqrt (2 * (K : ℝ))) - Δη ≤ centeredScore) ∧
    (E < knots k →
      centeredScore ≤ -(Real.sqrt (D : ℝ) * β * c / (ρ₀ * Real.sqrt (2 * (K : ℝ))) - Δη)) := by
  dsimp only
  set x := pairedCode c (stepAct knots) E
  set ρ0sq := eucNormSq h₀ + β ^ 2 * c ^ 2 + (D : ℝ) * ε
  set ρ₀ := Real.sqrt ρ0sq
  set Δη := 2 * Real.sqrt (D : ℝ) * η / (ρ₀ * (ρ₀ + Real.sqrt (ρ0sq - 2 * η)))
  set hE : Fin D → ℝ := fun i => h₀ i + W x i
  set γBar : Fin D → ℝ := fun i => Real.sqrt (D : ℝ) * hE i / ρ₀
  set w' : Fin D → ℝ := fun i => W (pairedContrast k) i / β
  have hβpos : 0 < β := hW.1
  have hβne : β ≠ 0 := ne_of_gt hβpos
  have hu0 : ∀ j : Fin K, 0 ≤ stepAct knots j E := fun j => by
    unfold stepAct; split_ifs <;> norm_num
  have hu1 : ∀ j : Fin K, stepAct knots j E ≤ 1 := fun j => by
    unfold stepAct; split_ifs <;> norm_num
  have hx : pairedNormSq x = c ^ 2 := paired_sqnorm hK c (stepAct knots) E hu0 hu1
  have hpert := write_gain_perturbation hD ε β c η hε h₀ W hW x hx hη0 hq hρ0
  have hw'_smul : w' = fun i => β⁻¹ * W (pairedContrast k) i := by
    funext i; dsimp only [w']; rw [div_eq_mul_inv]; ring
  have hw'_unit : eucNormSq w' = 1 := by
    rw [hw'_smul, eucNormSq_smul, ← eucDot_self (W (pairedContrast k)),
      hW.2.1 (pairedContrast k) (pairedContrast k), inv_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hβne), one_mul]
    exact pairedContrast_unit k
  have hw'_norm : eucNorm w' = 1 := by unfold eucNorm; rw [hw'_unit, Real.sqrt_one]
  have hnom : eucDot w' γBar - (Real.sqrt (D : ℝ) / ρ₀) * eucDot w' h₀ =
      (Real.sqrt (D : ℝ) * β / ρ₀) * pairedDot (pairedContrast k) x := by
    have hγBar_smul : γBar = fun i => (Real.sqrt (D : ℝ) / ρ₀) * hE i := by
      funext i; dsimp only [γBar]; ring
    rw [hγBar_smul, eucDot_smul_right]
    dsimp only [hE]
    rw [eucDot_add_right, hw'_smul, eucDot_smul_left, eucDot_smul_left, hW.2.1 (pairedContrast k) x]
    have hcancel : β⁻¹ * (β ^ 2 * pairedDot (pairedContrast k) x) =
        β * pairedDot (pairedContrast k) x := by
      calc β⁻¹ * (β ^ 2 * pairedDot (pairedContrast k) x)
          = (β⁻¹ * β) * β * pairedDot (pairedContrast k) x := by ring
        _ = β * pairedDot (pairedContrast k) x := by rw [inv_mul_cancel₀ hβne, one_mul]
    rw [hcancel]
    ring
  have herr : |eucDot w' (rmsNorm ε hE) - eucDot w' γBar| ≤ Δη := by
    rw [← eucDot_sub_right]
    have hcs := abs_eucDot_le w' (fun i => rmsNorm ε hE i - γBar i)
    rw [hw'_norm, one_mul] at hcs
    exact le_trans hcs hpert
  rcases abs_le.mp herr with ⟨herr_lo, herr_hi⟩
  have hstep := paired_step_margin hK c knots k E
  refine ⟨hw'_unit, ?_, ?_⟩
  · intro hge
    have hm := hstep.2.1 hge
    have hnom_val : eucDot w' γBar - (Real.sqrt (D : ℝ) / ρ₀) * eucDot w' h₀ =
        Real.sqrt (D : ℝ) * β * c / (ρ₀ * Real.sqrt (2 * (K : ℝ))) := by
      rw [hnom, hm]; ring
    linarith [herr_lo]
  · intro hlt
    have hm := hstep.2.2 hlt
    have hnom_val : eucDot w' γBar - (Real.sqrt (D : ℝ) / ρ₀) * eucDot w' h₀ =
        -(Real.sqrt (D : ℝ) * β * c / (ρ₀ * Real.sqrt (2 * (K : ℝ)))) := by
      rw [hnom, hm]; ring
    linarith [herr_hi]

/-! ## Transitive Kernel Axiom Audit (1:1 Coverage of All Public Theorems) -/

#print axioms centered_ray_decomposition
#print axioms ray_circle_or_ellipse
#print axioms collinear_ray_cases
#print axioms ray_difference_quotient_tendsto
#print axioms ray_speed_sq
#print axioms ray_speed_le_envelope
#print axioms lagrange_two_point
#print axioms ray_speed_product
#print axioms ray_speed_product_eq_iff
#print axioms readout_sensitivity_product
#print axioms center_leverage_tradeoff
#print axioms one_power_lipschitz_counterexample
#print axioms normalized_chord_identity
#print axioms ray_chord_global
#print axioms ray_chord_same_side
#print axioms ray_chord_to_endpoint
#print axioms threshold_head_optimal
#print axioms threshold_slope_and_tail
#print axioms two_write_radial_limit
#print axioms two_write_crowding
#print axioms two_write_threshold_iff
#print axioms thermometer_sqnorm
#print axioms skew_antipodal_zero
#print axioms bipolar_extremes_indistinguishable
#print axioms paired_sqnorm
#print axioms paired_step_margin
#print axioms paired_ramp_sign
#print axioms quadrature_order
#print axioms paired_skew_isometry
#print axioms paired_order_bound
#print axioms paired_order_pos_iff
#print axioms paired_step_order_exact
#print axioms augmented_step_gram
#print axioms augmented_step_order
#print axioms scaled_write_norm
#print axioms scaled_write_chord
#print axioms write_gain_perturbation
#print axioms perturbed_step_margin

end Stage12Math.C1
