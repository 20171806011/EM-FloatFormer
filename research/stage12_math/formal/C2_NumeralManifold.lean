import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 12 Math: Conjecture 2 Formal Suite (`Stage12Math.C2`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e5`) formalization of the audited
**Conjecture 2** mathematical theorems (separating sharp geometric reconstruction
obstructions, formal falsifications/counterexamples, frozen-readout obstructions,
and barycentric/piecewise-linear knot interpolation guarantees), targeting
`-DwarningAsError=true` and strictly audited against `{propext, Classical.choice, Quot.sound}`:

1. `rank1_affine_three_knot_minimax_error`:
   Exact minimax L∞ approximation error `κ / 2` for any rank-≤ 1 affine write
   `L(x) = h₀ + x • r` on three knots `x₀ < x₁ < x₂`, with sharp attainment by the
   shifted chord `L*`.
2. `helical_three_knot_affine_lower_bound`:
   Any curve in `ℝ^D` containing an orthogonal 2D circular/Fourier block of radius `R`
   (with arbitrary helical pitch and extra coordinates) incurs affine error `≥ R / 2`
   on `{0, π / (2ω), π / ω}`.
3. `arbitrary_line_quarter_turn_lower_bound`:
   Even allowing an arbitrary nonlinear scalar warp `φ(x)` along ANY 1D affine line
   in `ℝ^D`, any four states projecting onto a centered quarter-turn quartet of radius
   `R` incur worst-case Euclidean distance `≥ R / √2` (sharp on the planar quartet).
4. `rank1_monotone_threshold_counterexamples`:
   Formal falsification of two overclaims in draft Conjecture 2:
   (a) with free bias `b(τ)` (and fixed `w = r ≠ 0`), `h₀ + x • r` realizes every
       monotone threshold `1[x ≥ τ]` and `1[x ≤ τ]`;
   (b) with zero bias (`b = 0`) and `r ≠ 0`, `h₀ ∉ span{r}`, Gram–Schmidt duals yield
       `⟨w_r - τ w₀, h₀ + x • r⟩ = x - τ`;
   (c) curved helical `e(x) = (1, x, R cos(ωx), R sin(ωx))` vs `L(x) = (1, x, 0, 0)`
       has constant error `|R|` everywhere while matching the frozen zero-bias readout
       `w_τ = (-τ, 1, 0, 0)` identically (`⟨w_τ, L(x)⟩ = ⟨w_τ, e(x)⟩ = x - τ`).
5. `rank1_band_indicator_impossibility`:
   No single affine readout `⟨w, h₀ + x • r⟩ + b` can realize a 2-threshold band
   indicator on any outside–inside–outside triple `x₁ < x₂ < x₃` (under both `≤ 0 / > 0`
   and `< 0 / ≥ 0` conventions).
6. `frozen_positive_dependence_readout_obstruction`:
   Any frozen oriented readout family `{s_i w_i}` with a nontrivial nonnegative linear
   dependence `∑ a_i s_i w_i = 0` defeats every affine write `h₀ + x • r` regardless
   of biases `b_i` — including three wrapped Fourier tangent normals at `0, 2π/3, 4π/3`.
7. `zero_bias_semicircle_three_yes_four_no`:
   Exact 3-vs-4 phase transition for frozen zero-bias semicircle tangent readouts
   `w_t = (-sin t, cos t)` on `(0, π)`: every 3 distinct interior thresholds are
   simultaneously realizable by an affine write, whereas no 4 are.
8. `barycentric_knot_interpolation_exact_and_quadratic_bound`:
   Piecewise-linear barycentric (hat) interpolation achieves nonnegativity, partition of
   unity, 2-adjacent support, cell-choice independence across shared knots, exact zero
   error at every knot, sharp quadratic error `(L₂ / 2)(x - a)(b - x) ≤ (L₂ / 8)(b - a)²`
   (attained by the parabola), and Lipschitz margin-to-decision sign preservation.
9. `barycentric_dual_linear_separability_and_band_realization`:
   Under a biorthogonal dual anchor family `⟨u_i, E_j⟩ = δ_{ij}`, a single zero-bias
   linear readout achieves arbitrary knot lookup, exact continuous affine recovery
   `⟨w_τ, ê(x)⟩ = x - τ` across every cell, and exact signed band realization (`+1` on
   interior band cells, `-1` on strictly exterior cells).
-/

namespace Stage12Math.C2

open scoped BigOperators

/-! ## Section 0: Self-Contained Euclidean Primitives on `Fin D → ℝ` -/

/-- Real Euclidean inner product `⟨u, v⟩ = ∑ i, u i * v i` on `ℝ^D`. -/
def rInner {D : ℕ} (u v : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, u i * v i

/-- Real Euclidean squared norm `‖v‖₂² = ∑ i, (v i)²` on `ℝ^D`. -/
def rNormSq {D : ℕ} (v : Fin D → ℝ) : ℝ :=
  ∑ i : Fin D, (v i) ^ 2

/-- Real Euclidean norm `‖v‖₂ = √(‖v‖₂²)` on `ℝ^D`. -/
noncomputable def rNorm {D : ℕ} (v : Fin D → ℝ) : ℝ :=
  Real.sqrt (rNormSq v)

/-- Rank-≤ 1 affine residual write `L(x) = h₀ + x • r` on `ℝ^D`. -/
def affineWrite {D : ℕ} (h₀ r : Fin D → ℝ) (x : ℝ) : Fin D → ℝ :=
  h₀ + x • r

/-- Weighted linear combination `∑ j, w j • E j` computed componentwise on `ℝ^D`. -/
def vecComb {K D : ℕ} (w : Fin K → ℝ) (E : Fin K → (Fin D → ℝ)) : Fin D → ℝ :=
  fun d => ∑ j : Fin K, w j * E j d

/-- Chord-defect vector `δ = e(x₁) - ((1 - λ) e(x₀) + λ e(x₂))` with `λ = (x₁ - x₀)/(x₂ - x₀)`. -/
noncomputable def chordDefect {D : ℕ} (e : ℝ → (Fin D → ℝ)) (x₀ x₁ x₂ : ℝ) : Fin D → ℝ :=
  let lam := (x₁ - x₀) / (x₂ - x₀)
  e x₁ - ((1 - lam) • e x₀ + lam • e x₂)

/-- Frozen zero-bias semicircle tangent readout normal `w_t = (-sin t, cos t)` on `ℝ²`. -/
noncomputable def semiNormal (t : ℝ) : Fin 2 → ℝ :=
  ![-Real.sin t, Real.cos t]

/-- Cell-local barycentric (hat) weights on adjacent knots `[c m.castSucc, c m.succ]`. -/
noncomputable def cellBaryWeights {n : ℕ} (c : Fin (n + 1) → ℝ) (m : Fin n) (x : ℝ) :
    Fin (n + 1) → ℝ :=
  fun j =>
    if j = m.castSucc then (c m.succ - x) / (c m.succ - c m.castSucc)
    else if j = m.succ then (x - c m.castSucc) / (c m.succ - c m.castSucc)
    else 0

/-- Piecewise-linear barycentric knot interpolant evaluated on cell `m : Fin n`. -/
noncomputable def baryInterp {n D : ℕ} (c : Fin (n + 1) → ℝ) (m : Fin n)
    (E : Fin (n + 1) → (Fin D → ℝ)) (x : ℝ) : Fin D → ℝ :=
  vecComb (cellBaryWeights c m x) E

private lemma vec2_0 {α : Type*} (a b : α) : ![a, b] 0 = a := rfl
private lemma vec2_1 {α : Type*} (a b : α) : ![a, b] 1 = b := rfl
private lemma vec2_mk0 {α : Type*} (a b : α) (h : 0 < 2) : ![a, b] ⟨0, h⟩ = a :=
  Matrix.cons_val_zero' h a ![b]
private lemma vec2_mk1 {α : Type*} (a b : α) (h : 1 < 2) : ![a, b] ⟨1, h⟩ = b := by
  rw [Matrix.cons_val_succ' h a ![b]]
  exact Matrix.cons_val_zero' (Nat.lt_of_succ_lt_succ h) b ![]
private lemma vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private lemma vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private lemma vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private lemma vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl

private lemma rNormSq_nonneg {D : ℕ} (v : Fin D → ℝ) : 0 ≤ rNormSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma rNorm_nonneg {D : ℕ} (v : Fin D → ℝ) : 0 ≤ rNorm v :=
  Real.sqrt_nonneg _

private lemma rNorm_sq {D : ℕ} (v : Fin D → ℝ) : (rNorm v) ^ 2 = rNormSq v :=
  Real.sq_sqrt (rNormSq_nonneg v)

private lemma rNormSq_eq_zero_iff {D : ℕ} (v : Fin D → ℝ) : rNormSq v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j)).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · intro hv
    subst hv
    simp [rNormSq]

private lemma rNormSq_pos_of_ne_zero {D : ℕ} {v : Fin D → ℝ} (hv : v ≠ 0) :
    0 < rNormSq v :=
  lt_of_le_of_ne (rNormSq_nonneg v) (Ne.symm (mt (rNormSq_eq_zero_iff v).mp hv))

private lemma rInner_comm {D : ℕ} (u v : Fin D → ℝ) : rInner u v = rInner v u := by
  unfold rInner
  refine Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

private lemma rInner_self {D : ℕ} (v : Fin D → ℝ) : rInner v v = rNormSq v := by
  unfold rInner rNormSq
  refine Finset.sum_congr rfl fun i _ => (sq (v i)).symm

private lemma rInner_add_left {D : ℕ} (u₁ u₂ v : Fin D → ℝ) :
    rInner (u₁ + u₂) v = rInner u₁ v + rInner u₂ v := by
  unfold rInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma rInner_add_right {D : ℕ} (u v₁ v₂ : Fin D → ℝ) :
    rInner u (v₁ + v₂) = rInner u v₁ + rInner u v₂ := by
  rw [rInner_comm, rInner_add_left, rInner_comm, rInner_comm u v₂]

private lemma rInner_sub_left {D : ℕ} (u₁ u₂ v : Fin D → ℝ) :
    rInner (u₁ - u₂) v = rInner u₁ v - rInner u₂ v := by
  unfold rInner
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private lemma rInner_sub_right {D : ℕ} (u v₁ v₂ : Fin D → ℝ) :
    rInner u (v₁ - v₂) = rInner u v₁ - rInner u v₂ := by
  rw [rInner_comm, rInner_sub_left, rInner_comm, rInner_comm u v₂]

private lemma rInner_smul_left {D : ℕ} (c : ℝ) (u v : Fin D → ℝ) :
    rInner (c • u) v = c * rInner u v := by
  unfold rInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma rInner_smul_right {D : ℕ} (u : Fin D → ℝ) (c : ℝ) (v : Fin D → ℝ) :
    rInner u (c • v) = c * rInner u v := by
  rw [rInner_comm, rInner_smul_left, rInner_comm]

private lemma rInner_neg_left {D : ℕ} (u v : Fin D → ℝ) :
    rInner (-u) v = -rInner u v := by
  unfold rInner
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

private lemma rInner_zero_left {D : ℕ} (v : Fin D → ℝ) : rInner 0 v = 0 := by
  simp [rInner]

private lemma rNormSq_smul {D : ℕ} (c : ℝ) (v : Fin D → ℝ) :
    rNormSq (c • v) = c ^ 2 * rNormSq v := by
  unfold rNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma rNorm_smul {D : ℕ} (c : ℝ) (v : Fin D → ℝ) :
    rNorm (c • v) = |c| * rNorm v := by
  unfold rNorm
  rw [rNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma rNormSq_neg {D : ℕ} (v : Fin D → ℝ) : rNormSq (-v) = rNormSq v := by
  unfold rNormSq
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.neg_apply]
  ring

private lemma rNorm_neg {D : ℕ} (v : Fin D → ℝ) : rNorm (-v) = rNorm v := by
  unfold rNorm
  rw [rNormSq_neg]

private lemma rNormSq_add_expand {D : ℕ} (u v : Fin D → ℝ) :
    rNormSq (u + v) = rNormSq u + 2 * rInner u v + rNormSq v := by
  unfold rNormSq rInner
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

private lemma rNormSq_sub_expand {D : ℕ} (u v : Fin D → ℝ) :
    rNormSq (u - v) = rNormSq u - 2 * rInner u v + rNormSq v := by
  unfold rNormSq rInner
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

private lemma rInner_le_rNorm_mul {D : ℕ} (u v : Fin D → ℝ) :
    rInner u v ≤ rNorm u * rNorm v := by
  have hsq : (rInner u v) ^ 2 ≤ rNormSq u * rNormSq v := by
    by_cases hu : u = 0
    · subst hu
      simp [rInner, rNormSq]
    · have hpos : 0 < rNormSq u := rNormSq_pos_of_ne_zero hu
      set t : ℝ := -rInner u v / rNormSq u
      have hquad : 0 ≤ rNormSq (v + t • u) := rNormSq_nonneg _
      rw [rNormSq_add_expand, rNormSq_smul, rInner_smul_right, rInner_comm v u] at hquad
      have hmul : t * rNormSq u = -rInner u v := div_mul_cancel₀ (-rInner u v) (ne_of_gt hpos)
      have hval :
          rNormSq v + 2 * (t * rInner u v) + t ^ 2 * rNormSq u =
            rNormSq v - (rInner u v) ^ 2 / rNormSq u := by
        have h1 : t ^ 2 * rNormSq u = t * (t * rNormSq u) := by ring
        have h2 : (rInner u v) ^ 2 / rNormSq u = -(t * rInner u v) := by
          dsimp only [t]
          ring
        rw [h1, hmul, h2]
        ring
      rw [hval] at hquad
      have hdiv : (rInner u v) ^ 2 / rNormSq u ≤ rNormSq v := by linarith
      exact (div_le_iff₀ hpos).mp hdiv |>.trans_eq (mul_comm _ _)
  have hprod_nonneg : 0 ≤ rNorm u * rNorm v := mul_nonneg (rNorm_nonneg u) (rNorm_nonneg v)
  have hprod_sq : (rNorm u * rNorm v) ^ 2 = rNormSq u * rNormSq v := by
    rw [mul_pow, rNorm_sq, rNorm_sq]
  nlinarith

private lemma abs_rInner_le_rNorm_mul {D : ℕ} (u v : Fin D → ℝ) :
    |rInner u v| ≤ rNorm u * rNorm v := by
  rw [abs_le]
  refine ⟨?_, rInner_le_rNorm_mul u v⟩
  have hneg := rInner_le_rNorm_mul (-u) v
  rw [rInner_neg_left, rNorm_neg] at hneg
  linarith

private lemma rNorm_add_le {D : ℕ} (u v : Fin D → ℝ) :
    rNorm (u + v) ≤ rNorm u + rNorm v := by
  have hcs := rInner_le_rNorm_mul u v
  have hsq : rNormSq (u + v) ≤ (rNorm u + rNorm v) ^ 2 := by
    rw [rNormSq_add_expand]
    have h1 : (rNorm u) ^ 2 = rNormSq u := rNorm_sq u
    have h2 : (rNorm v) ^ 2 = rNormSq v := rNorm_sq v
    nlinarith
  calc rNorm (u + v)
      = Real.sqrt (rNormSq (u + v)) := rfl
    _ ≤ Real.sqrt ((rNorm u + rNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = rNorm u + rNorm v := Real.sqrt_sq (add_nonneg (rNorm_nonneg u) (rNorm_nonneg v))

private lemma rNorm_orthonormal_proj_le {D : ℕ} {u v : Fin D → ℝ}
    (hu : rNormSq u = 1) (hv : rNormSq v = 1) (huv : rInner u v = 0) (w : Fin D → ℝ) :
    (rInner u w) ^ 2 + (rInner v w) ^ 2 ≤ rNormSq w := by
  set a : ℝ := rInner u w
  set b : ℝ := rInner v w
  have hnonneg : 0 ≤ rNormSq (w - (a • u + b • v)) := rNormSq_nonneg _
  rw [rNormSq_sub_expand, rInner_add_right, rInner_smul_right, rInner_smul_right,
    rNormSq_add_expand, rNormSq_smul, rNormSq_smul, rInner_smul_left, rInner_smul_right,
    hu, hv, huv, rInner_comm w u, rInner_comm w v] at hnonneg
  dsimp only [a, b] at hnonneg ⊢
  have hsimp :
      rNormSq w - 2 * (rInner u w * rInner u w + rInner v w * rInner v w) +
          (rInner u w ^ 2 * 1 + 2 * (rInner u w * (rInner v w * 0)) + rInner v w ^ 2 * 1) =
        rNormSq w - (rInner u w ^ 2 + rInner v w ^ 2) := by
    ring
  linarith

private lemma rInner_vecComb_left {K D : ℕ} (y : Fin K → ℝ)
    (u : Fin K → (Fin D → ℝ)) (v : Fin D → ℝ) :
    rInner (vecComb y u) v = ∑ j : Fin K, y j * rInner (u j) v := by
  unfold rInner vecComb
  calc ∑ d : Fin D, (∑ j : Fin K, y j * u j d) * v d
      = ∑ d : Fin D, ∑ j : Fin K, y j * (u j d * v d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ j : Fin K, ∑ d : Fin D, y j * (u j d * v d) := Finset.sum_comm
    _ = ∑ j : Fin K, y j * ∑ d : Fin D, u j d * v d := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]

/-! ## Section 1: Three-Knot Affine Minimax Obstruction & Helical Lower Bound -/

/-- **Theorem 1 (`rank1_affine_three_knot_minimax_error`)**:
For any curve `e : ℝ → ℝ^D` and any three knots `x₀ < x₁ < x₂` with chord defect
`δ = chordDefect e x₀ x₁ x₂` and curvature defect `κ = ‖δ‖₂`:
1. Every affine map `L(x) = h₀ + x • r` (rank ≤ 1) suffers worst-case error `≥ κ / 2`
   across `{x₀, x₁, x₂}`;
2. This lower bound is **sharp**: the shifted chord `L*` attains exact residual `κ / 2`
   at all three knots. -/
theorem rank1_affine_three_knot_minimax_error {D : ℕ}
    (e : ℝ → (Fin D → ℝ)) {x₀ x₁ x₂ : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) :
    let δ := chordDefect e x₀ x₁ x₂
    let κ := rNorm δ
    (∀ h₀ r : Fin D → ℝ,
      let L := affineWrite h₀ r
      κ / 2 ≤ max (rNorm (e x₀ - L x₀)) (max (rNorm (e x₁ - L x₁)) (rNorm (e x₂ - L x₂)))) ∧
    (∃ hStar rStar : Fin D → ℝ,
      let LStar := affineWrite hStar rStar
      rNorm (e x₀ - LStar x₀) = κ / 2 ∧
      rNorm (e x₁ - LStar x₁) = κ / 2 ∧
      rNorm (e x₂ - LStar x₂) = κ / 2 ∧
      max (rNorm (e x₀ - LStar x₀)) (max (rNorm (e x₁ - LStar x₁)) (rNorm (e x₂ - LStar x₂))) =
        κ / 2) := by
  dsimp only
  set lam : ℝ := (x₁ - x₀) / (x₂ - x₀)
  set δ : Fin D → ℝ := chordDefect e x₀ x₁ x₂
  set κ : ℝ := rNorm δ
  have hden : 0 < x₂ - x₀ := by linarith
  have hden_ne : x₂ - x₀ ≠ 0 := ne_of_gt hden
  have hlam_pos : 0 < lam := div_pos (by linarith) hden
  have hlam_lt : lam < 1 := (div_lt_one hden).mpr (by linarith)
  have h1mlam_pos : 0 < 1 - lam := by linarith
  have haff_x : (1 - lam) * x₀ + lam * x₂ = x₁ := by
    have hmul : lam * (x₂ - x₀) = x₁ - x₀ := div_mul_cancel₀ (x₁ - x₀) hden_ne
    calc (1 - lam) * x₀ + lam * x₂ = x₀ + lam * (x₂ - x₀) := by ring
      _ = x₀ + (x₁ - x₀) := by rw [hmul]
      _ = x₁ := by ring
  refine ⟨?_, ?_⟩
  · intro h₀ r
    set L := affineWrite h₀ r
    set d₀ := e x₀ - L x₀
    set d₁ := e x₁ - L x₁
    set d₂ := e x₂ - L x₂
    have hdecomp : δ = d₁ + ((-(1 - lam)) • d₀ + (-lam) • d₂) := by
      funext i
      simp only [δ, chordDefect, d₀, d₁, d₂, L, affineWrite, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      have hx1 : x₁ = (1 - lam) * x₀ + lam * x₂ := haff_x.symm
      change e x₁ i - ((1 - lam) * e x₀ i + lam * e x₂ i) =
        (e x₁ i - (h₀ i + x₁ * r i)) +
          (-(1 - lam) * (e x₀ i - (h₀ i + x₀ * r i)) + -lam * (e x₂ i - (h₀ i + x₂ * r i)))
      rw [hx1]
      ring
    have htri1 : κ ≤ rNorm d₁ + rNorm ((-(1 - lam)) • d₀ + (-lam) • d₂) := by
      change rNorm δ ≤ _
      rw [hdecomp]
      exact rNorm_add_le _ _
    have htri2 : rNorm ((-(1 - lam)) • d₀ + (-lam) • d₂) ≤
        rNorm ((-(1 - lam)) • d₀) + rNorm ((-lam) • d₂) :=
      rNorm_add_le _ _
    have hsmul0 : rNorm ((-(1 - lam)) • d₀) = (1 - lam) * rNorm d₀ := by
      rw [rNorm_smul, abs_neg, abs_of_pos h1mlam_pos]
    have hsmul2 : rNorm ((-lam) • d₂) = lam * rNorm d₂ := by
      rw [rNorm_smul, abs_neg, abs_of_pos hlam_pos]
    set M : ℝ := max (rNorm d₀) (max (rNorm d₁) (rNorm d₂))
    have hM0 : rNorm d₀ ≤ M := le_max_left _ _
    have hM1 : rNorm d₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM2 : rNorm d₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have hmul0 : (1 - lam) * rNorm d₀ ≤ (1 - lam) * M :=
      mul_le_mul_of_nonneg_left hM0 (le_of_lt h1mlam_pos)
    have hmul2 : lam * rNorm d₂ ≤ lam * M :=
      mul_le_mul_of_nonneg_left hM2 (le_of_lt hlam_pos)
    have hsumM : (1 - lam) * M + lam * M = M := by ring
    linarith
  · set rStar : Fin D → ℝ := (x₂ - x₀)⁻¹ • (e x₂ - e x₀)
    set hStar : Fin D → ℝ := e x₀ - x₀ • rStar + (1 / 2 : ℝ) • δ
    refine ⟨hStar, rStar, ?_⟩
    set LStar := affineWrite hStar rStar
    have hres0 : e x₀ - LStar x₀ = (-(1 / 2 : ℝ)) • δ := by
      funext i
      simp only [LStar, affineWrite, hStar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hres2 : e x₂ - LStar x₂ = (-(1 / 2 : ℝ)) • δ := by
      funext i
      simp only [LStar, affineWrite, hStar, rStar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      have hmul : (x₂ - x₀) * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i)) = e x₂ i - e x₀ i := by
        rw [← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]
      have hstep :
          e x₂ i - (e x₀ i - x₀ * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i)) + 1 / 2 * δ i +
              x₂ * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i))) =
            (e x₂ i - e x₀ i) - (x₂ - x₀) * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i)) - 1 / 2 * δ i := by
        ring
      rw [hstep, hmul]
      ring
    have hres1 : e x₁ - LStar x₁ = (1 / 2 : ℝ) • δ := by
      funext i
      simp only [LStar, affineWrite, hStar, rStar, δ, chordDefect, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      have hlam_eq : (x₁ - x₀) * (x₂ - x₀)⁻¹ = lam := (div_eq_mul_inv (x₁ - x₀) (x₂ - x₀)).symm
      have hsub : (x₁ - x₀) * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i)) = lam * (e x₂ i - e x₀ i) := by
        rw [← mul_assoc, hlam_eq]
      change e x₁ i - (e x₀ i - x₀ * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i)) +
          1 / 2 * (e x₁ i - ((1 - lam) * e x₀ i + lam * e x₂ i)) +
          x₁ * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i))) =
        1 / 2 * (e x₁ i - ((1 - lam) * e x₀ i + lam * e x₂ i))
      have hstep :
          e x₁ i - (e x₀ i - x₀ * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i)) +
              1 / 2 * (e x₁ i - ((1 - lam) * e x₀ i + lam * e x₂ i)) +
              x₁ * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i))) =
            e x₁ i - e x₀ i - (x₁ - x₀) * ((x₂ - x₀)⁻¹ * (e x₂ i - e x₀ i)) -
              1 / 2 * (e x₁ i - ((1 - lam) * e x₀ i + lam * e x₂ i)) := by
        ring
      rw [hstep, hsub]
      ring
    have hn0 : rNorm (e x₀ - LStar x₀) = κ / 2 := by
      rw [hres0, rNorm_smul]
      have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      ring
    have hn1 : rNorm (e x₁ - LStar x₁) = κ / 2 := by
      rw [hres1, rNorm_smul]
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      ring
    have hn2 : rNorm (e x₂ - LStar x₂) = κ / 2 := by
      rw [hres2, rNorm_smul]
      have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      ring
    refine ⟨hn0, hn1, hn2, ?_⟩
    rw [hn0, hn1, hn2, max_self, max_self]

/-- **Theorem 2 (`helical_three_knot_affine_lower_bound`)**:
If `e : ℝ → ℝ^D` has an orthogonal 2D circular/Fourier block of radius `R ≥ 0` and
frequency `ω > 0` along orthonormal directions `u, v ∈ ℝ^D` (with arbitrary helical
pitch and arbitrary additional coordinates in `(span{u, v})⊥`), then on the three knots
`x₀ = 0, x₁ = π / (2ω), x₂ = π / ω`, the chord defect satisfies `‖δ‖₂ ≥ R` and every
rank-≤ 1 affine write incurs worst-case error `≥ R / 2`. -/
theorem helical_three_knot_affine_lower_bound {D : ℕ}
    (u v : Fin D → ℝ) (hu : rNormSq u = 1) (hv : rNormSq v = 1) (huv : rInner u v = 0)
    (e : ℝ → (Fin D → ℝ)) (c_u c_v R ω : ℝ) (hR : 0 ≤ R) (hω : 0 < ω)
    (hproj_u : ∀ x : ℝ, rInner u (e x) = c_u + R * Real.cos (ω * x))
    (hproj_v : ∀ x : ℝ, rInner v (e x) = c_v + R * Real.sin (ω * x)) :
    let x₀ : ℝ := 0
    let x₁ : ℝ := Real.pi / (2 * ω)
    let x₂ : ℝ := Real.pi / ω
    x₀ < x₁ ∧ x₁ < x₂ ∧
    R ≤ rNorm (chordDefect e x₀ x₁ x₂) ∧
    ∀ h₀ r : Fin D → ℝ,
      let L := affineWrite h₀ r
      R / 2 ≤ max (rNorm (e x₀ - L x₀)) (max (rNorm (e x₁ - L x₁)) (rNorm (e x₂ - L x₂))) := by
  dsimp only
  set x₀ : ℝ := 0
  set x₁ : ℝ := Real.pi / (2 * ω)
  set x₂ : ℝ := Real.pi / ω
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx01 : x₀ < x₁ := div_pos hpi (by linarith)
  have hx12 : x₁ < x₂ := by
    have hhalf : x₁ = x₂ / 2 := by
      dsimp only [x₁, x₂]
      ring
    have hx2_pos : 0 < x₂ := div_pos hpi hω
    linarith
  have hlam : (x₁ - x₀) / (x₂ - x₀) = 1 / 2 := by
    have hx2_ne : x₂ - x₀ ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans hx01 hx12))
    have hnum : x₁ - x₀ = (1 / 2 : ℝ) * (x₂ - x₀) := by
      dsimp only [x₀, x₁, x₂]
      ring
    rw [hnum, div_eq_iff hx2_ne]
  have hω0 : ω * x₀ = 0 := by simp [x₀]
  have hω1 : ω * x₁ = Real.pi / 2 := by
    dsimp only [x₁]
    calc ω * (Real.pi / (2 * ω)) = (Real.pi / 2) * (ω / ω) := by ring
      _ = Real.pi / 2 := by rw [div_self (ne_of_gt hω), mul_one]
  have hω2 : ω * x₂ = Real.pi := by
    dsimp only [x₂]
    calc ω * (Real.pi / ω) = Real.pi * (ω / ω) := by ring
      _ = Real.pi := by rw [div_self (ne_of_gt hω), mul_one]
  set δ := chordDefect e x₀ x₁ x₂
  have hdu : rInner u δ = 0 := by
    dsimp only [δ, chordDefect]
    rw [hlam, rInner_sub_right, rInner_add_right, rInner_smul_right, rInner_smul_right,
      hproj_u x₀, hproj_u x₁, hproj_u x₂, hω0, hω1, hω2,
      Real.cos_zero, Real.cos_pi_div_two, Real.cos_pi]
    ring
  have hdv : rInner v δ = R := by
    dsimp only [δ, chordDefect]
    rw [hlam, rInner_sub_right, rInner_add_right, rInner_smul_right, rInner_smul_right,
      hproj_v x₀, hproj_v x₁, hproj_v x₂, hω0, hω1, hω2,
      Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi]
    ring
  have hbessel := rNorm_orthonormal_proj_le hu hv huv δ
  rw [hdu, hdv] at hbessel
  have hR_le : R ≤ rNorm δ := by
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR).symm
      _ ≤ Real.sqrt (rNormSq δ) := Real.sqrt_le_sqrt (by linarith)
      _ = rNorm δ := rfl
  refine ⟨hx01, hx12, hR_le, ?_⟩
  intro h₀ r
  have hmin := (rank1_affine_three_knot_minimax_error e hx01 hx12).1 h₀ r
  dsimp only at hmin
  linarith

/-! ## Section 2: Arbitrary Nonlinear Scalar Warp on Any 1D Affine Line Obstruction -/

private lemma planar_square_bound {a b R d M : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (h1 : |R * a - d| ≤ M) (h2 : |-(R * a) - d| ≤ M)
    (h3 : |R * b - d| ≤ M) (h4 : |-(R * b) - d| ≤ M) :
    R ^ 2 ≤ 2 * M ^ 2 := by
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  obtain ⟨h3l, h3r⟩ := abs_le.mp h3
  obtain ⟨h4l, h4r⟩ := abs_le.mp h4
  have ha : 0 ≤ (M - R * a) * (M + R * a) := mul_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ (M - R * b) * (M + R * b) := mul_nonneg (by linarith) (by linarith)
  have he : R ^ 2 * (a ^ 2 + b ^ 2) = R ^ 2 * 1 := congrArg (fun k : ℝ => R ^ 2 * k) hab
  nlinarith

/-- **Theorem 3 (`arbitrary_line_quarter_turn_lower_bound`)**:
Even allowing an **arbitrary nonlinear scalar reparameterization** `t : Fin 4 → ℝ` along
**any** 1D affine line `h₀ + t • r` in `ℝ^D`:
1. Any four target states `p 0, p 1, p 2, p 3 ∈ ℝ^D` whose orthogonal projections onto an
   orthonormal plane `(u, v)` form the centered quarter-turn quartet
   `(c_u ± R, c_v), (c_u, c_v ± R)` (including any helix with arbitrary pitch and extra
   orthogonal coordinates) suffer worst-case Euclidean distance `≥ R / √2`;
2. This universal constant is **sharp** on the planar quartet (attained by the centered
   diagonal `u + v` at feet `±R/2`, where all four residuals equal `R / √2` identically). -/
theorem arbitrary_line_quarter_turn_lower_bound {D : ℕ}
    (u v : Fin D → ℝ) (hu : rNormSq u = 1) (hv : rNormSq v = 1) (huv : rInner u v = 0)
    (c_u c_v R : ℝ) (hR : 0 ≤ R) :
    (∀ (p : Fin 4 → (Fin D → ℝ)),
      rInner u (p 0) = c_u + R → rInner v (p 0) = c_v →
      rInner u (p 1) = c_u → rInner v (p 1) = c_v + R →
      rInner u (p 2) = c_u - R → rInner v (p 2) = c_v →
      rInner u (p 3) = c_u → rInner v (p 3) = c_v - R →
      ∀ (h₀ r : Fin D → ℝ) (t : Fin 4 → ℝ),
        R / Real.sqrt 2 ≤
          max (max (rNorm (p 0 - (h₀ + t 0 • r))) (rNorm (p 1 - (h₀ + t 1 • r))))
              (max (rNorm (p 2 - (h₀ + t 2 • r))) (rNorm (p 3 - (h₀ + t 3 • r))))) ∧
    (let c0 : Fin D → ℝ := c_u • u + c_v • v
     let pPlanar : Fin 4 → (Fin D → ℝ) :=
       ![c0 + R • u, c0 + R • v, c0 - R • u, c0 - R • v]
     let tOpt : Fin 4 → ℝ := ![R / 2, R / 2, -(R / 2), -(R / 2)]
     ∀ k : Fin 4, rNorm (pPlanar k - (c0 + tOpt k • (u + v))) = R / Real.sqrt 2) := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · intro p hu0 hv0 hu1 hv1 hu2 hv2 hu3 hv3 h₀ r t
    set α : ℝ := rInner u r
    set β : ℝ := rInner v r
    have hab_ex : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a * α + b * β = 0 := by
      by_cases h0 : α ^ 2 + β ^ 2 = 0
      · refine ⟨1, 0, by norm_num, ?_⟩
        have hαsq : α ^ 2 = 0 := by linarith [sq_nonneg α, sq_nonneg β]
        have hα : α = 0 := sq_eq_zero_iff.mp hαsq
        rw [hα]
        ring
      · have hpos : 0 < α ^ 2 + β ^ 2 :=
          lt_of_le_of_ne (add_nonneg (sq_nonneg α) (sq_nonneg β)) (Ne.symm h0)
        set s : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
        have hs_sq : s ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (le_of_lt hpos)
        refine ⟨-β / s, α / s, ?_, ?_⟩
        · have hsne : s ≠ 0 := ne_of_gt hs_pos
          calc (-β / s) ^ 2 + (α / s) ^ 2
              = (α ^ 2 + β ^ 2) / s ^ 2 := by ring
            _ = s ^ 2 / s ^ 2 := by rw [hs_sq]
            _ = 1 := div_self (pow_ne_zero 2 hsne)
        · ring
    obtain ⟨a, b, hab, horth⟩ := hab_ex
    set n : Fin D → ℝ := a • u + b • v
    have hn_sq : rNormSq n = 1 := by
      dsimp only [n]
      rw [rNormSq_add_expand, rNormSq_smul, rNormSq_smul, rInner_smul_left, rInner_smul_right,
        hu, hv, huv]
      simp only [mul_zero, mul_one, add_zero]
      exact hab
    have hn_norm : rNorm n = 1 := by
      unfold rNorm
      rw [hn_sq, Real.sqrt_one]
    have hnr : rInner n r = 0 := by
      dsimp only [n]
      rw [rInner_add_left, rInner_smul_left, rInner_smul_left]
      exact horth
    set d : ℝ := rInner n h₀ - (a * c_u + b * c_v)
    set M : ℝ :=
      max (max (rNorm (p 0 - (h₀ + t 0 • r))) (rNorm (p 1 - (h₀ + t 1 • r))))
          (max (rNorm (p 2 - (h₀ + t 2 • r))) (rNorm (p 3 - (h₀ + t 3 • r))))
    have hM_nonneg : 0 ≤ M :=
      le_trans (rNorm_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hproj_step : ∀ k : Fin 4,
        |a * rInner u (p k) + b * rInner v (p k) - rInner n h₀| ≤
          rNorm (p k - (h₀ + t k • r)) := by
      intro k
      have hinner :
          rInner n (p k - (h₀ + t k • r)) =
            a * rInner u (p k) + b * rInner v (p k) - rInner n h₀ := by
        rw [rInner_sub_right, rInner_add_right, rInner_smul_right, hnr, mul_zero, add_zero]
        have hnp : rInner n (p k) = a * rInner u (p k) + b * rInner v (p k) := by
          dsimp only [n]
          rw [rInner_add_left, rInner_smul_left, rInner_smul_left]
        rw [hnp]
      have hcs := abs_rInner_le_rNorm_mul n (p k - (h₀ + t k • r))
      rw [hn_norm, one_mul, hinner] at hcs
      exact hcs
    have h1 : |R * a - d| ≤ M := by
      have hk := hproj_step 0
      rw [hu0, hv0] at hk
      have heq : a * (c_u + R) + b * c_v - rInner n h₀ = R * a - d := by
        dsimp only [d]; ring
      rw [heq] at hk
      exact le_trans hk (le_trans (le_max_left _ _) (le_max_left _ _))
    have h3 : |R * b - d| ≤ M := by
      have hk := hproj_step 1
      rw [hu1, hv1] at hk
      have heq : a * c_u + b * (c_v + R) - rInner n h₀ = R * b - d := by
        dsimp only [d]; ring
      rw [heq] at hk
      exact le_trans hk (le_trans (le_max_right _ _) (le_max_left _ _))
    have h2 : |-(R * a) - d| ≤ M := by
      have hk := hproj_step 2
      rw [hu2, hv2] at hk
      have heq : a * (c_u - R) + b * c_v - rInner n h₀ = -(R * a) - d := by
        dsimp only [d]; ring
      rw [heq] at hk
      exact le_trans hk (le_trans (le_max_left _ _) (le_max_right _ _))
    have h4 : |-(R * b) - d| ≤ M := by
      have hk := hproj_step 3
      rw [hu3, hv3] at hk
      have heq : a * c_u + b * (c_v - R) - rInner n h₀ = -(R * b) - d := by
        dsimp only [d]; ring
      rw [heq] at hk
      exact le_trans hk (le_trans (le_max_right _ _) (le_max_right _ _))
    have hsq : R ^ 2 ≤ 2 * M ^ 2 := planar_square_bound hab h1 h2 h3 h4
    have hmsq : (M * Real.sqrt 2) ^ 2 = 2 * M ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [div_le_iff₀ hsqrt2_pos]
    calc R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR).symm
      _ ≤ Real.sqrt ((M * Real.sqrt 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = M * Real.sqrt 2 := Real.sqrt_sq (mul_nonneg hM_nonneg (le_of_lt hsqrt2_pos))
  · dsimp only
    set c0 : Fin D → ℝ := c_u • u + c_v • v
    have hnorm_half : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = (R / 2) ^ 2 → s₂ ^ 2 = (R / 2) ^ 2 →
        rNorm (s₁ • u + s₂ • v) = R / Real.sqrt 2 := by
      intro s₁ s₂ hs₁ hs₂
      unfold rNorm
      rw [rNormSq_add_expand, rNormSq_smul, rNormSq_smul, rInner_smul_left, rInner_smul_right,
        hu, hv, huv, hs₁, hs₂]
      have hsimp : (R / 2) ^ 2 * 1 + 2 * (s₁ * (s₂ * 0)) + (R / 2) ^ 2 * 1 = R ^ 2 / 2 := by ring
      rw [hsimp, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR]
    intro k
    fin_cases k
    · change rNorm ((c0 + R • u) - (c0 + (R / 2) • (u + v))) = R / Real.sqrt 2
      have hvec : (c0 + R • u) - (c0 + (R / 2) • (u + v)) = (R / 2) • u + (-(R / 2)) • v := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec]
      exact hnorm_half (R / 2) (-(R / 2)) rfl (by ring)
    · change rNorm ((c0 + R • v) - (c0 + (R / 2) • (u + v))) = R / Real.sqrt 2
      have hvec : (c0 + R • v) - (c0 + (R / 2) • (u + v)) = (-(R / 2)) • u + (R / 2) • v := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec]
      exact hnorm_half (-(R / 2)) (R / 2) (by ring) rfl
    · change rNorm ((c0 - R • u) - (c0 + (-(R / 2)) • (u + v))) = R / Real.sqrt 2
      have hvec : (c0 - R • u) - (c0 + (-(R / 2)) • (u + v)) = (-(R / 2)) • u + (R / 2) • v := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec]
      exact hnorm_half (-(R / 2)) (R / 2) (by ring) rfl
    · change rNorm ((c0 - R • v) - (c0 + (-(R / 2)) • (u + v))) = R / Real.sqrt 2
      have hvec : (c0 - R • v) - (c0 + (-(R / 2)) • (u + v)) = (R / 2) • u + (-(R / 2)) • v := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hvec]
      exact hnorm_half (R / 2) (-(R / 2)) rfl (by ring)

/-! ## Section 3: Formal Falsification & Honesty Counterexamples -/

/-- **Theorem 4 (`rank1_monotone_threshold_counterexamples`)**:
Formal refutation of the two naive overclaims in draft Conjecture 2:
1. (**Free bias `b(τ)`**): For any `h₀, r ∈ ℝ^D` with `r ≠ 0`, fixed `w = r` and
   `b(τ) = -(⟨r, h₀⟩ + τ ‖r‖₂²)` realize every monotone threshold `1[x ≥ τ]` and
   (negated) every reversed threshold `1[x ≤ τ]`;
2. (**Zero bias under independence**): Whenever `r ≠ 0` and `h₀ ∉ span{r}`, explicit
   Gram–Schmidt duals `w₀, w_r` satisfy `⟨w_r - τ w₀, h₀ + x • r⟩ = x - τ` identically;
3. (**Curvature without causal dependence**): On `ℝ⁴`, the curved helical manifold
   `e(x) = (1, x, R cos(ωx), R sin(ωx))` vs `L(x) = (1, x, 0, 0)` has constant Euclidean
   error `‖e(x) - L(x)‖₂ = |R|` everywhere, yet the same frozen zero-bias readout
   `w_τ = (-τ, 1, 0, 0)` gives `⟨w_τ, e(x)⟩ = ⟨w_τ, L(x)⟩ = x - τ` for every `x, τ`. -/
theorem rank1_monotone_threshold_counterexamples :
    (∀ {D : ℕ} (h₀ r : Fin D → ℝ), r ≠ 0 →
      let b : ℝ → ℝ := fun τ => -(rInner r h₀ + τ * rNormSq r)
      ∀ x τ : ℝ,
        rInner r (affineWrite h₀ r x) + b τ = rNormSq r * (x - τ) ∧
        (0 ≤ rInner r (affineWrite h₀ r x) + b τ ↔ τ ≤ x) ∧
        (0 ≤ rInner (-r) (affineWrite h₀ r x) + (-b τ) ↔ x ≤ τ)) ∧
    (∀ {D : ℕ} (h₀ r : Fin D → ℝ), r ≠ 0 → (∀ c : ℝ, h₀ ≠ c • r) →
      ∃ w₀ w_r : Fin D → ℝ, ∀ x τ : ℝ,
        rInner (w_r - τ • w₀) (affineWrite h₀ r x) = x - τ ∧
        (0 ≤ rInner (w_r - τ • w₀) (affineWrite h₀ r x) ↔ τ ≤ x) ∧
        (0 ≤ rInner (-(w_r - τ • w₀)) (affineWrite h₀ r x) ↔ x ≤ τ)) ∧
    (∀ R ω : ℝ,
      let e : ℝ → (Fin 4 → ℝ) := fun x => ![1, x, R * Real.cos (ω * x), R * Real.sin (ω * x)]
      let L : ℝ → (Fin 4 → ℝ) := affineWrite ![1, 0, 0, 0] ![0, 1, 0, 0]
      let w : ℝ → (Fin 4 → ℝ) := fun τ => ![-τ, 1, 0, 0]
      ∀ x τ : ℝ,
        rNorm (e x - L x) = |R| ∧
        rInner (w τ) (e x) = x - τ ∧
        rInner (w τ) (L x) = x - τ ∧
        rInner (w τ) (L x) = rInner (w τ) (e x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D h₀ r hr
    dsimp only
    have hr_pos : 0 < rNormSq r := rNormSq_pos_of_ne_zero hr
    intro x τ
    have hscore :
        rInner r (affineWrite h₀ r x) + -(rInner r h₀ + τ * rNormSq r) = rNormSq r * (x - τ) := by
      unfold affineWrite
      rw [rInner_add_right, rInner_smul_right, rInner_self]
      ring
    have hneg_score :
        rInner (-r) (affineWrite h₀ r x) + -(-(rInner r h₀ + τ * rNormSq r)) =
          rNormSq r * (τ - x) := by
      unfold affineWrite
      rw [rInner_neg_left, rInner_add_right, rInner_smul_right, rInner_self]
      ring
    refine ⟨hscore, ?_, ?_⟩
    · rw [hscore]
      constructor
      · intro h
        have hsub : 0 ≤ x - τ := (mul_nonneg_iff_of_pos_left hr_pos).mp h
        linarith
      · intro h
        exact mul_nonneg (le_of_lt hr_pos) (by linarith)
    · rw [hneg_score]
      constructor
      · intro h
        have hsub : 0 ≤ τ - x := (mul_nonneg_iff_of_pos_left hr_pos).mp h
        linarith
      · intro h
        exact mul_nonneg (le_of_lt hr_pos) (by linarith)
  · intro D h₀ r hr hindep
    have hr_pos : 0 < rNormSq r := rNormSq_pos_of_ne_zero hr
    have hr_ne : rNormSq r ≠ 0 := ne_of_gt hr_pos
    set c : ℝ := rInner h₀ r / rNormSq r
    set q : Fin D → ℝ := h₀ - c • r
    have hq_ne : q ≠ 0 := by
      intro hq0
      exact hindep c (sub_eq_zero.mp hq0)
    have hq_pos : 0 < rNormSq q := rNormSq_pos_of_ne_zero hq_ne
    have hq_ne0 : rNormSq q ≠ 0 := ne_of_gt hq_pos
    have hqr : rInner q r = 0 := by
      dsimp only [q, c]
      rw [rInner_sub_left, rInner_smul_left, rInner_self, div_mul_cancel₀ _ hr_ne, sub_self]
    have hqh0 : rInner q h₀ = rNormSq q := by
      have hh0 : h₀ = q + c • r := by
        funext i
        simp only [q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      conv_lhs => rw [hh0]
      rw [rInner_add_right, rInner_self, rInner_smul_right, hqr, mul_zero, add_zero]
    set w₀ : Fin D → ℝ := (rNormSq q)⁻¹ • q
    set w_r : Fin D → ℝ := (rNormSq r)⁻¹ • r - c • w₀
    have hw0_r : rInner w₀ r = 0 := by
      dsimp only [w₀]
      rw [rInner_smul_left, hqr, mul_zero]
    have hw0_h0 : rInner w₀ h₀ = 1 := by
      dsimp only [w₀]
      rw [rInner_smul_left, hqh0, inv_mul_cancel₀ hq_ne0]
    have hwr_r : rInner w_r r = 1 := by
      dsimp only [w_r]
      rw [rInner_sub_left, rInner_smul_left, rInner_smul_left, rInner_self, hw0_r,
        inv_mul_cancel₀ hr_ne, mul_zero, sub_zero]
    have hwr_h0 : rInner w_r h₀ = 0 := by
      dsimp only [w_r]
      rw [rInner_sub_left, rInner_smul_left, rInner_smul_left, hw0_h0, rInner_comm r h₀]
      dsimp only [c]
      rw [div_eq_mul_inv]
      ring
    refine ⟨w₀, w_r, fun x τ => ?_⟩
    have hval : rInner (w_r - τ • w₀) (affineWrite h₀ r x) = x - τ := by
      unfold affineWrite
      rw [rInner_sub_left, rInner_add_right, rInner_add_right,
        rInner_smul_right w_r x r,
        rInner_smul_left τ w₀ h₀,
        rInner_smul_left τ w₀ (x • r),
        rInner_smul_right w₀ x r,
        hwr_h0, hwr_r, hw0_h0, hw0_r]
      ring
    refine ⟨hval, ?_, ?_⟩
    · rw [hval]
      constructor <;> intro h <;> linarith
    · rw [rInner_neg_left, hval]
      constructor <;> intro h <;> linarith
  · intro R ω
    dsimp only
    intro x τ
    set e : Fin 4 → ℝ := ![1, x, R * Real.cos (ω * x), R * Real.sin (ω * x)]
    set L : Fin 4 → ℝ := affineWrite ![1, 0, 0, 0] ![0, 1, 0, 0] x
    set w : Fin 4 → ℝ := ![-τ, 1, 0, 0]
    have herr : rNorm (e - L) = |R| := by
      unfold rNorm rNormSq
      rw [Fin.sum_univ_four]
      simp only [e, L, affineWrite, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vec4_0, vec4_1, vec4_2, vec4_3]
      have hcs : Real.cos (ω * x) ^ 2 + Real.sin (ω * x) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (ω * x)
      have hsum :
          (1 - (1 + x * 0)) ^ 2 + (x - (0 + x * 1)) ^ 2 +
              (R * Real.cos (ω * x) - (0 + x * 0)) ^ 2 +
              (R * Real.sin (ω * x) - (0 + x * 0)) ^ 2 =
            R ^ 2 * (Real.cos (ω * x) ^ 2 + Real.sin (ω * x) ^ 2) := by
        ring
      rw [hsum, hcs, mul_one, Real.sqrt_sq_eq_abs]
    have hwe : rInner w e = x - τ := by
      unfold rInner
      rw [Fin.sum_univ_four]
      simp only [w, e, vec4_0, vec4_1, vec4_2, vec4_3]
      ring
    have hwL : rInner w L = x - τ := by
      unfold rInner
      rw [Fin.sum_univ_four]
      simp only [w, L, affineWrite, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vec4_0, vec4_1, vec4_2, vec4_3]
      ring
    exact ⟨herr, hwe, hwL, hwL.trans hwe.symm⟩

/-! ## Section 4: Band Impossibility & Frozen-Readout Obstructions -/

/-- **Theorem 5 (`rank1_band_indicator_impossibility`)**:
For any rank-≤ 1 affine write `L(x) = h₀ + x • r`, any linear readout `w ∈ ℝ^D`, any
bias `b ∈ ℝ`, and any outside–inside–outside triple `x₁ < x₂ < x₃`, the affine score
`g(x) = ⟨w, L(x)⟩ + b` cannot be positive strictly inside while nonpositive outside
(nor nonnegative strictly inside while negative outside). -/
theorem rank1_band_indicator_impossibility {D : ℕ}
    (h₀ r w : Fin D → ℝ) (b : ℝ) {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    let g : ℝ → ℝ := fun x => rInner w (affineWrite h₀ r x) + b
    (g x₁ ≤ 0 → g x₃ ≤ 0 → g x₂ ≤ 0) ∧
    (g x₁ < 0 → g x₃ < 0 → g x₂ < 0) ∧
    ¬ (g x₁ ≤ 0 ∧ 0 < g x₂ ∧ g x₃ ≤ 0) ∧
    ¬ (g x₁ < 0 ∧ 0 ≤ g x₂ ∧ g x₃ < 0) := by
  dsimp only
  set g : ℝ → ℝ := fun x => rInner w (affineWrite h₀ r x) + b
  have hden : 0 < x₃ - x₁ := by linarith
  set t : ℝ := (x₂ - x₁) / (x₃ - x₁)
  have ht_pos : 0 < t := div_pos (by linarith) hden
  have ht_lt : t < 1 := (div_lt_one hden).mpr (by linarith)
  have h1mt_pos : 0 < 1 - t := by linarith
  have hx2 : (1 - t) * x₁ + t * x₃ = x₂ := by
    have hmul : t * (x₃ - x₁) = x₂ - x₁ := div_mul_cancel₀ (x₂ - x₁) (ne_of_gt hden)
    calc (1 - t) * x₁ + t * x₃ = x₁ + t * (x₃ - x₁) := by ring
      _ = x₁ + (x₂ - x₁) := by rw [hmul]
      _ = x₂ := by ring
  have hconv : g x₂ = (1 - t) * g x₁ + t * g x₃ := by
    dsimp only [g, affineWrite]
    rw [rInner_add_right, rInner_add_right, rInner_add_right,
      rInner_smul_right, rInner_smul_right, rInner_smul_right, ← hx2]
    ring
  have hle : g x₁ ≤ 0 → g x₃ ≤ 0 → g x₂ ≤ 0 := by
    intro h1 h3
    rw [hconv]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1mt_pos) h1)
      (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) h3)
  have hlt : g x₁ < 0 → g x₃ < 0 → g x₂ < 0 := by
    intro h1 h3
    rw [hconv]
    exact add_neg
      (mul_neg_of_pos_of_neg h1mt_pos h1)
      (mul_neg_of_pos_of_neg ht_pos h3)
  refine ⟨hle, hlt, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    linarith [hle h1 h3]
  · rintro ⟨h1, h2, h3⟩
    linarith [hlt h1 h3]

/-- **Theorem 6 (`frozen_positive_dependence_readout_obstruction`)**:
1. (**General Nontrivial Nonnegative Dependence Obstruction — Arbitrary Biases**):
   If frozen oriented readout normals `{s_i w_i}` admit a nontrivial nonnegative linear
   dependence `∑ a_i s_i w_i = 0` (`a_i ≥ 0`, `∃ j, a_j > 0`), then for EVERY affine write
   `h₀ + x • r` and EVERY choice of biases `b_i ∈ ℝ`, some index `i` has nonpositive
   oriented slope `s_i ⟨w_i, r⟩ ≤ 0` and fails every strict forward crossing across `x₁ < x₂`.
2. (**Concrete 3-Wrapped-Phase Fourier Corollary**):
   Three equally spaced tangent normals `w_k = (-sin(2πk/3), cos(2πk/3))` (`k = 0, 1, 2`)
   sum to `0`, defeating every rank-≤ 1 affine write even with arbitrary biases. -/
theorem frozen_positive_dependence_readout_obstruction :
    (∀ {D m : ℕ} (w : Fin m → (Fin D → ℝ)) (s a : Fin m → ℝ),
      (∀ i, 0 ≤ a i) → (∃ j, 0 < a j) → vecComb (fun i => a i * s i) w = 0 →
      ∀ (h₀ r : Fin D → ℝ) (b : Fin m → ℝ),
        ∃ i : Fin m,
          s i * rInner (w i) r ≤ 0 ∧
          ∀ x₁ x₂ : ℝ, x₁ < x₂ →
            let g : ℝ → ℝ := fun x => rInner (w i) (affineWrite h₀ r x) + b i
            s i * g x₂ ≤ s i * g x₁ ∧ ¬ (s i * g x₁ < 0 ∧ 0 ≤ s i * g x₂)) ∧
    (let wWrap : Fin 3 → (Fin 2 → ℝ) :=
       ![semiNormal 0, semiNormal (2 * Real.pi / 3), semiNormal (4 * Real.pi / 3)]
     vecComb (fun _ => (1 : ℝ)) wWrap = 0 ∧
     ∀ (h₀ r : Fin 2 → ℝ) (b : Fin 3 → ℝ),
       ∃ i : Fin 3,
         rInner (wWrap i) r ≤ 0 ∧
         ∀ x₁ x₂ : ℝ, x₁ < x₂ →
           rInner (wWrap i) (affineWrite h₀ r x₂) + b i ≤
             rInner (wWrap i) (affineWrite h₀ r x₁) + b i) := by
  have hgen :
      ∀ {D m : ℕ} (w : Fin m → (Fin D → ℝ)) (s a : Fin m → ℝ),
        (∀ i, 0 ≤ a i) → (∃ j, 0 < a j) → vecComb (fun i => a i * s i) w = 0 →
        ∀ (h₀ r : Fin D → ℝ) (b : Fin m → ℝ),
          ∃ i : Fin m,
            s i * rInner (w i) r ≤ 0 ∧
            ∀ x₁ x₂ : ℝ, x₁ < x₂ →
              let g : ℝ → ℝ := fun x => rInner (w i) (affineWrite h₀ r x) + b i
              s i * g x₂ ≤ s i * g x₁ ∧ ¬ (s i * g x₁ < 0 ∧ 0 ≤ s i * g x₂) := by
    intro D m w s a ha_nonneg ha_pos hdep h₀ r b
    have hsum0 : ∑ i : Fin m, a i * (s i * rInner (w i) r) = 0 := by
      have h0 : rInner (vecComb (fun i => a i * s i) w) r = 0 := by
        rw [hdep, rInner_zero_left]
      rw [rInner_vecComb_left] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hex : ∃ i : Fin m, s i * rInner (w i) r ≤ 0 := by
      by_contra hno
      have hall : ∀ i : Fin m, 0 < s i * rInner (w i) r :=
        fun i => lt_of_not_ge fun hi => hno ⟨i, hi⟩
      obtain ⟨j, hj⟩ := ha_pos
      have hpos : 0 < ∑ i : Fin m, a i * (s i * rInner (w i) r) :=
        Finset.sum_pos'
          (fun i _ => mul_nonneg (ha_nonneg i) (le_of_lt (hall i)))
          ⟨j, Finset.mem_univ j, mul_pos hj (hall j)⟩
      linarith
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun x₁ x₂ hx => ?_⟩
    dsimp only
    have hdiff :
        s i * (rInner (w i) (affineWrite h₀ r x₂) + b i) -
            s i * (rInner (w i) (affineWrite h₀ r x₁) + b i) =
          (s i * rInner (w i) r) * (x₂ - x₁) := by
      unfold affineWrite
      rw [rInner_add_right, rInner_add_right, rInner_smul_right, rInner_smul_right]
      ring
    have hle :
        s i * (rInner (w i) (affineWrite h₀ r x₂) + b i) ≤
          s i * (rInner (w i) (affineWrite h₀ r x₁) + b i) := by
      have hnp : (s i * rInner (w i) r) * (x₂ - x₁) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hi (by linarith)
      linarith
    refine ⟨hle, ?_⟩
    rintro ⟨h1, h2⟩
    linarith
  refine ⟨hgen, ?_⟩
  dsimp only
  set wWrap : Fin 3 → (Fin 2 → ℝ) :=
    ![semiNormal 0, semiNormal (2 * Real.pi / 3), semiNormal (4 * Real.pi / 3)]
  have hwrap0 : vecComb (fun _ => (1 : ℝ)) wWrap = 0 := by
    set α : ℝ := 2 * Real.pi / 3
    have h4a : 4 * Real.pi / 3 = 2 * Real.pi - α := by dsimp only [α]; ring
    have h4b : 4 * Real.pi / 3 = α + α := by dsimp only [α]; ring
    have hsin4 : Real.sin (4 * Real.pi / 3) = -Real.sin α := by
      rw [h4a, Real.sin_two_pi_sub]
    have hcos4 : Real.cos (4 * Real.pi / 3) = Real.cos α := by
      rw [h4a, Real.cos_two_pi_sub]
    have hcos_dbl : Real.cos (4 * Real.pi / 3) = 2 * (Real.cos α) ^ 2 - 1 := by
      rw [h4b, Real.cos_add]
      have hsq := Real.sin_sq_add_cos_sq α
      nlinarith
    have hquad : (Real.cos α - 1) * (2 * Real.cos α + 1) = 0 := by
      calc (Real.cos α - 1) * (2 * Real.cos α + 1)
          = (2 * (Real.cos α) ^ 2 - 1) - Real.cos α := by ring
        _ = Real.cos (4 * Real.pi / 3) - Real.cos (4 * Real.pi / 3) := by
            rw [← hcos_dbl, ← hcos4]
        _ = 0 := sub_self _
    have hcos_ne1 : Real.cos α ≠ 1 := by
      intro h1
      have hpi := Real.pi_pos
      have hiff := Real.cos_eq_one_iff_of_lt_of_lt (x := α) (by dsimp only [α]; linarith)
        (by dsimp only [α]; linarith)
      have h0 : α = 0 := hiff.mp h1
      dsimp only [α] at h0
      linarith
    have h2cos : 2 * Real.cos α + 1 = 0 :=
      (mul_eq_zero.mp hquad).resolve_left (sub_ne_zero.mpr hcos_ne1)
    dsimp only [α] at hsin4 hcos4 h2cos
    funext d
    fin_cases d
    · unfold vecComb
      rw [Fin.sum_univ_three]
      simp only [wWrap, semiNormal, Pi.zero_apply, vec3_0, vec3_1, vec3_2, vec2_mk0, Real.sin_zero]
      rw [hsin4]
      ring
    · unfold vecComb
      rw [Fin.sum_univ_three]
      simp only [wWrap, semiNormal, Pi.zero_apply, vec3_0, vec3_1, vec3_2, vec2_mk1, Real.cos_zero]
      rw [hcos4]
      linarith
  refine ⟨hwrap0, ?_⟩
  intro h₀ r b
  have hdep1 : vecComb (fun _ : Fin 3 => (1 : ℝ) * 1) wWrap = 0 := by
    simpa only [mul_one] using hwrap0
  obtain ⟨i, hi, hmono⟩ := hgen wWrap (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) ⟨0, zero_lt_one⟩ hdep1 h₀ r b
  rw [one_mul] at hi
  refine ⟨i, hi, fun x₁ x₂ hx => ?_⟩
  have hstep := (hmono x₁ x₂ hx).1
  simpa only [one_mul] using hstep

/-! ## Section 5: Sharp 3-Yes / 4-No Phase Transition on Zero-Bias Semicircle Readout -/

private def det2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private noncomputable def qVec (t : ℝ) : Fin 2 → ℝ :=
  ![Real.cos t, Real.sin t]

private lemma rInner_semiNormal_eq_det2 (t : ℝ) (y : Fin 2 → ℝ) :
    rInner (semiNormal t) y = det2 (qVec t) y := by
  unfold rInner det2
  rw [Fin.sum_univ_two]
  simp only [semiNormal, qVec, vec2_0, vec2_1]
  ring

private lemma det2_qVec (t₁ t₂ : ℝ) :
    det2 (qVec t₁) (qVec t₂) = Real.sin (t₂ - t₁) := by
  unfold det2
  simp only [qVec, vec2_0, vec2_1, Real.sin_sub]
  ring

private lemma det2_affine (h₀ r : Fin 2 → ℝ) (t₁ t₂ : ℝ) :
    det2 (affineWrite h₀ r t₁) (affineWrite h₀ r t₂) = (t₂ - t₁) * det2 h₀ r := by
  unfold det2 affineWrite
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mul_sin_lt_sin_mul {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v ≤ Real.pi) :
    u * Real.sin v < v * Real.sin u := by
  have hv0 : 0 < v := lt_trans hu huv
  have hvne : v ≠ 0 := ne_of_gt hv0
  have h1 : 0 < 1 - u / v := sub_pos.mpr ((div_lt_one hv0).mpr huv)
  have h2 : 0 < u / v := div_pos hu hv0
  have hsum : (1 - u / v) + u / v = 1 := sub_add_cancel 1 (u / v)
  have hconc := strictConcaveOn_sin_Icc.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show v ∈ Set.Icc 0 Real.pi from ⟨hv0.le, hv⟩)
    (ne_of_lt hv0) h1 h2 hsum
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hconc
  rw [div_mul_cancel₀ u hvne] at hconc
  have hmul : v * (u / v * Real.sin v) < v * Real.sin u :=
    mul_lt_mul_of_pos_left hconc hv0
  have hcancel : v * (u / v * Real.sin v) = u * Real.sin v := by
    calc v * (u / v * Real.sin v)
        = (u / v * v) * Real.sin v := by ring
      _ = u * Real.sin v := by rw [div_mul_cancel₀ u hvne]
  linarith

/-- **Theorem 7 (`zero_bias_semicircle_three_yes_four_no`)**:
Exact 3-vs-4 calibration phase transition for the frozen zero-bias semicircle tangent
readout `semiNormal t = (-sin t, cos t)` on `t ∈ (0, π)`:
1. (**Any 3 Succeed**): For ANY three strictly ordered thresholds `0 < t₁ < t₂ < t₃ < π`,
   there exists a rank-1 affine write `L(x) = h₀ + x • r` realizing exact calibrated
   forward comparison at all three thresholds simultaneously;
2. (**No 4 Succeed**): For ANY four strictly ordered thresholds `0 < t₁ < t₂ < t₃ < t₄ < π`,
   NO affine write `L(x) = h₀ + x • r` can simultaneously calibrate all four thresholds
   with positive slope. -/
theorem zero_bias_semicircle_three_yes_four_no :
    (∀ t₁ t₂ t₃ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < t₃ → t₃ < Real.pi →
      ∃ h₀ r : Fin 2 → ℝ,
        let L := affineWrite h₀ r
        (rInner (semiNormal t₁) (L t₁) = 0 ∧ 0 < rInner (semiNormal t₁) r ∧
          ∀ x : ℝ, (0 ≤ rInner (semiNormal t₁) (L x) ↔ t₁ ≤ x)) ∧
        (rInner (semiNormal t₂) (L t₂) = 0 ∧ 0 < rInner (semiNormal t₂) r ∧
          ∀ x : ℝ, (0 ≤ rInner (semiNormal t₂) (L x) ↔ t₂ ≤ x)) ∧
        (rInner (semiNormal t₃) (L t₃) = 0 ∧ 0 < rInner (semiNormal t₃) r ∧
          ∀ x : ℝ, (0 ≤ rInner (semiNormal t₃) (L x) ↔ t₃ ≤ x))) ∧
    (∀ t₁ t₂ t₃ t₄ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t₄ < Real.pi →
      ∀ h₀ r : Fin 2 → ℝ,
        let L := affineWrite h₀ r
        ¬ ((rInner (semiNormal t₁) (L t₁) = 0 ∧ 0 < rInner (semiNormal t₁) r) ∧
           (rInner (semiNormal t₂) (L t₂) = 0 ∧ 0 < rInner (semiNormal t₂) r) ∧
           (rInner (semiNormal t₃) (L t₃) = 0 ∧ 0 < rInner (semiNormal t₃) r) ∧
           (rInner (semiNormal t₄) (L t₄) = 0 ∧ 0 < rInner (semiNormal t₄) r))) := by
  refine ⟨?_, ?_⟩
  · intro t₁ t₂ t₃ ht1 h12 h23 ht3
    set Δ₁₃ : ℝ := t₃ - t₁
    set Δ₁₂ : ℝ := t₂ - t₁
    set Δ₂₃ : ℝ := t₃ - t₂
    have hΔ13 : 0 < Δ₁₃ := by linarith
    have hΔ12 : 0 < Δ₁₂ := by linarith
    have hΔ23 : 0 < Δ₂₃ := by linarith
    have hs13 : 0 < Real.sin Δ₁₃ := Real.sin_pos_of_pos_of_lt_pi hΔ13 (by linarith)
    have hs12 : 0 < Real.sin Δ₁₂ := Real.sin_pos_of_pos_of_lt_pi hΔ12 (by linarith)
    have hs23 : 0 < Real.sin Δ₂₃ := Real.sin_pos_of_pos_of_lt_pi hΔ23 (by linarith)
    set lam : ℝ := Δ₁₂ / Δ₁₃
    have hlam_pos : 0 < lam := div_pos hΔ12 hΔ13
    have h1mlam_pos : 0 < 1 - lam := by
      have : lam < 1 := (div_lt_one hΔ13).mpr (by linarith)
      linarith
    set s₁ : ℝ := Real.sin Δ₂₃ / ((1 - lam) * Real.sin Δ₁₃)
    set s₃ : ℝ := Real.sin Δ₁₂ / (lam * Real.sin Δ₁₃)
    have hs1_pos : 0 < s₁ := div_pos hs23 (mul_pos h1mlam_pos hs13)
    have hs3_pos : 0 < s₃ := div_pos hs12 (mul_pos hlam_pos hs13)
    set y₁ : Fin 2 → ℝ := s₁ • qVec t₁
    set y₃ : Fin 2 → ℝ := s₃ • qVec t₃
    set r : Fin 2 → ℝ := Δ₁₃⁻¹ • (y₃ - y₁)
    set h₀ : Fin 2 → ℝ := y₁ - t₁ • r
    refine ⟨h₀, r, ?_⟩
    dsimp only
    set L := affineWrite h₀ r
    have hL1 : L t₁ = y₁ := by
      funext i
      simp only [L, affineWrite, h₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hL3 : L t₃ = y₃ := by
      funext i
      simp only [L, affineWrite, h₀, r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hmul : Δ₁₃ * (Δ₁₃⁻¹ * (y₃ i - y₁ i)) = y₃ i - y₁ i := by
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hΔ13), one_mul]
      have hstep :
          y₁ i - t₁ * (Δ₁₃⁻¹ * (y₃ i - y₁ i)) + t₃ * (Δ₁₃⁻¹ * (y₃ i - y₁ i)) =
            y₁ i + Δ₁₃ * (Δ₁₃⁻¹ * (y₃ i - y₁ i)) := by
        dsimp only [Δ₁₃]
        ring
      rw [hstep, hmul]
      ring
    have hL2 : L t₂ = qVec t₂ := by
      have h1mlam_s1 : (1 - lam) * s₁ = Real.sin Δ₂₃ / Real.sin Δ₁₃ := by
        symm
        rw [div_eq_iff (ne_of_gt hs13)]
        dsimp only [s₁]
        calc Real.sin Δ₂₃
            = Real.sin Δ₂₃ / ((1 - lam) * Real.sin Δ₁₃) * ((1 - lam) * Real.sin Δ₁₃) :=
                (div_mul_cancel₀ _ (ne_of_gt (mul_pos h1mlam_pos hs13))).symm
          _ = (1 - lam) * (Real.sin Δ₂₃ / ((1 - lam) * Real.sin Δ₁₃)) * Real.sin Δ₁₃ := by ring
      have hlam_s3 : lam * s₃ = Real.sin Δ₁₂ / Real.sin Δ₁₃ := by
        symm
        rw [div_eq_iff (ne_of_gt hs13)]
        dsimp only [s₃]
        calc Real.sin Δ₁₂
            = Real.sin Δ₁₂ / (lam * Real.sin Δ₁₃) * (lam * Real.sin Δ₁₃) :=
                (div_mul_cancel₀ _ (ne_of_gt (mul_pos hlam_pos hs13))).symm
          _ = lam * (Real.sin Δ₁₂ / (lam * Real.sin Δ₁₃)) * Real.sin Δ₁₃ := by ring
      have htrig_cos :
          Real.sin Δ₂₃ * Real.cos t₁ + Real.sin Δ₁₂ * Real.cos t₃ =
            Real.sin Δ₁₃ * Real.cos t₂ := by
        dsimp only [Δ₂₃, Δ₁₂, Δ₁₃]
        simp only [Real.sin_sub]
        ring
      have htrig_sin :
          Real.sin Δ₂₃ * Real.sin t₁ + Real.sin Δ₁₂ * Real.sin t₃ =
            Real.sin Δ₁₃ * Real.sin t₂ := by
        dsimp only [Δ₂₃, Δ₁₂, Δ₁₃]
        simp only [Real.sin_sub]
        ring
      funext i
      have hlin : L t₂ i = (1 - lam) * y₁ i + lam * y₃ i := by
        simp only [L, affineWrite, h₀, r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hlam_eq : Δ₁₂ * Δ₁₃⁻¹ = lam := (div_eq_mul_inv Δ₁₂ Δ₁₃).symm
        have hstep1 :
            y₁ i - t₁ * (Δ₁₃⁻¹ * (y₃ i - y₁ i)) + t₂ * (Δ₁₃⁻¹ * (y₃ i - y₁ i)) =
              y₁ i + (Δ₁₂ * Δ₁₃⁻¹) * (y₃ i - y₁ i) := by
          dsimp only [Δ₁₂]
          ring
        rw [hstep1, hlam_eq]
        ring
      rw [hlin]
      simp only [y₁, y₃, Pi.smul_apply, smul_eq_mul]
      have hcomb :
          (1 - lam) * (s₁ * qVec t₁ i) + lam * (s₃ * qVec t₃ i) =
            (Real.sin Δ₂₃ * qVec t₁ i + Real.sin Δ₁₂ * qVec t₃ i) / Real.sin Δ₁₃ := by
        have hmul1 : (1 - lam) * (s₁ * qVec t₁ i) = ((1 - lam) * s₁) * qVec t₁ i := by ring
        have hmul3 : lam * (s₃ * qVec t₃ i) = (lam * s₃) * qVec t₃ i := by ring
        rw [hmul1, hmul3, h1mlam_s1, hlam_s3]
        ring
      rw [hcomb]
      fin_cases i
      · simp only [qVec, vec2_mk0]
        rw [htrig_cos]
        calc Real.sin Δ₁₃ * Real.cos t₂ / Real.sin Δ₁₃
            = Real.cos t₂ * (Real.sin Δ₁₃ / Real.sin Δ₁₃) := by ring
          _ = Real.cos t₂ := by rw [div_self (ne_of_gt hs13), mul_one]
      · simp only [qVec, vec2_mk1]
        rw [htrig_sin]
        calc Real.sin Δ₁₃ * Real.sin t₂ / Real.sin Δ₁₃
            = Real.sin t₂ * (Real.sin Δ₁₃ / Real.sin Δ₁₃) := by ring
          _ = Real.sin t₂ := by rw [div_self (ne_of_gt hs13), mul_one]
    have hz1 : rInner (semiNormal t₁) (L t₁) = 0 := by
      rw [hL1, rInner_semiNormal_eq_det2]
      unfold det2
      simp only [y₁, qVec, Pi.smul_apply, smul_eq_mul, vec2_0, vec2_1]
      ring
    have hz2 : rInner (semiNormal t₂) (L t₂) = 0 := by
      rw [hL2, rInner_semiNormal_eq_det2]
      unfold det2
      simp only [qVec, vec2_0, vec2_1]
      ring
    have hz3 : rInner (semiNormal t₃) (L t₃) = 0 := by
      rw [hL3, rInner_semiNormal_eq_det2]
      unfold det2
      simp only [y₃, qVec, Pi.smul_apply, smul_eq_mul, vec2_0, vec2_1]
      ring
    have hsl1 : 0 < rInner (semiNormal t₁) r := by
      rw [rInner_semiNormal_eq_det2]
      have hval : det2 (qVec t₁) r = Δ₁₃⁻¹ * (s₃ * Real.sin Δ₁₃) := by
        unfold det2
        simp only [r, y₁, y₃, qVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          vec2_0, vec2_1, Δ₁₃, Real.sin_sub]
        ring
      rw [hval]
      exact mul_pos (inv_pos.mpr hΔ13) (mul_pos hs3_pos hs13)
    have hsl2 : 0 < rInner (semiNormal t₂) r := by
      rw [rInner_semiNormal_eq_det2]
      have hval : det2 (qVec t₂) r = Δ₁₃⁻¹ * (s₃ * Real.sin Δ₂₃ + s₁ * Real.sin Δ₁₂) := by
        unfold det2
        simp only [r, y₁, y₃, qVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          vec2_0, vec2_1, Δ₂₃, Δ₁₂, Real.sin_sub]
        ring
      rw [hval]
      exact mul_pos (inv_pos.mpr hΔ13) (add_pos (mul_pos hs3_pos hs23) (mul_pos hs1_pos hs12))
    have hsl3 : 0 < rInner (semiNormal t₃) r := by
      rw [rInner_semiNormal_eq_det2]
      have hval : det2 (qVec t₃) r = Δ₁₃⁻¹ * (s₁ * Real.sin Δ₁₃) := by
        unfold det2
        simp only [r, y₁, y₃, qVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          vec2_0, vec2_1, Δ₁₃, Real.sin_sub]
        ring
      rw [hval]
      exact mul_pos (inv_pos.mpr hΔ13) (mul_pos hs1_pos hs13)
    have hiff_step : ∀ t : ℝ, rInner (semiNormal t) (L t) = 0 →
        0 < rInner (semiNormal t) r →
        ∀ x : ℝ, (0 ≤ rInner (semiNormal t) (L x) ↔ t ≤ x) := by
      intro t hzt hslt x
      have hsc : rInner (semiNormal t) (L x) = rInner (semiNormal t) r * (x - t) := by
        have hLx : rInner (semiNormal t) (L x) =
            rInner (semiNormal t) h₀ + x * rInner (semiNormal t) r := by
          dsimp only [L, affineWrite]
          rw [rInner_add_right, rInner_smul_right]
        have hLt : rInner (semiNormal t) (L t) =
            rInner (semiNormal t) h₀ + t * rInner (semiNormal t) r := by
          dsimp only [L, affineWrite]
          rw [rInner_add_right, rInner_smul_right]
        calc rInner (semiNormal t) (L x)
            = rInner (semiNormal t) (L x) - rInner (semiNormal t) (L t) := by rw [hzt, sub_zero]
          _ = (rInner (semiNormal t) h₀ + x * rInner (semiNormal t) r) -
              (rInner (semiNormal t) h₀ + t * rInner (semiNormal t) r) := by rw [hLx, hLt]
          _ = rInner (semiNormal t) r * (x - t) := by ring
      rw [hsc]
      constructor
      · intro h
        have : 0 ≤ x - t := (mul_nonneg_iff_of_pos_left hslt).mp h
        linarith
      · intro h
        exact mul_nonneg (le_of_lt hslt) (by linarith)
    exact ⟨⟨hz1, hsl1, hiff_step t₁ hz1 hsl1⟩,
           ⟨hz2, hsl2, hiff_step t₂ hz2 hsl2⟩,
           ⟨hz3, hsl3, hiff_step t₃ hz3 hsl3⟩⟩
  · intro t₁ t₂ t₃ t₄ ht1 h12 h23 h34 ht4 h₀ r
    dsimp only
    rintro ⟨⟨hz1, hsl1⟩, ⟨hz2, hsl2⟩, ⟨hz3, _⟩, ⟨hz4, _⟩⟩
    set L := affineWrite h₀ r
    have hscale : ∀ t : ℝ, rInner (semiNormal t) (L t) = 0 →
        ∃ s : ℝ, L t = s • qVec t := by
      intro t hzt
      rw [rInner_semiNormal_eq_det2] at hzt
      refine ⟨rInner (qVec t) (L t), ?_⟩
      have hcs : (Real.cos t) ^ 2 + (Real.sin t) ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      have hdet : Real.cos t * L t 1 - Real.sin t * L t 0 = 0 := by
        simpa only [det2, qVec, vec2_0, vec2_1] using hzt
      have hrin : rInner (qVec t) (L t) = Real.cos t * L t 0 + Real.sin t * L t 1 := by
        unfold rInner
        rw [Fin.sum_univ_two]
        simp only [qVec, vec2_0, vec2_1]
      funext i
      fin_cases i
      · rw [Pi.smul_apply, smul_eq_mul, hrin]
        simp only [qVec, vec2_mk0]
        have h1 : Real.cos t * L t 1 = Real.sin t * L t 0 := by linarith
        calc L t 0
            = ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) * L t 0 := by rw [hcs, one_mul]
          _ = Real.cos t * L t 0 * Real.cos t + Real.sin t * (Real.sin t * L t 0) := by ring
          _ = Real.cos t * L t 0 * Real.cos t + Real.sin t * (Real.cos t * L t 1) := by rw [← h1]
          _ = (Real.cos t * L t 0 + Real.sin t * L t 1) * Real.cos t := by ring
      · rw [Pi.smul_apply, smul_eq_mul, hrin]
        simp only [qVec, vec2_mk1]
        have h1 : Real.sin t * L t 0 = Real.cos t * L t 1 := by linarith
        calc L t 1
            = ((Real.cos t) ^ 2 + (Real.sin t) ^ 2) * L t 1 := by rw [hcs, one_mul]
          _ = Real.cos t * (Real.cos t * L t 1) + Real.sin t * L t 1 * Real.sin t := by ring
          _ = Real.cos t * (Real.sin t * L t 0) + Real.sin t * L t 1 * Real.sin t := by rw [← h1]
          _ = (Real.cos t * L t 0 + Real.sin t * L t 1) * Real.sin t := by ring
    obtain ⟨s₁, hs₁⟩ := hscale t₁ hz1
    obtain ⟨s₂, hs₂⟩ := hscale t₂ hz2
    obtain ⟨s₃, hs₃⟩ := hscale t₃ hz3
    obtain ⟨s₄, hs₄⟩ := hscale t₄ hz4
    set D₀ : ℝ := det2 h₀ r
    have hD0_ne : D₀ ≠ 0 := by
      intro hD0
      have hdet_r : ∀ t s : ℝ, L t = s • qVec t → s * rInner (semiNormal t) r = D₀ := by
        intro t s hst
        have h1 : det2 (L t) r = D₀ := by
          unfold D₀ det2 L affineWrite
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hst] at h1
        rw [rInner_semiNormal_eq_det2, ← h1]
        unfold det2
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      have hs1_0 : s₁ = 0 := by
        have h1 := hdet_r t₁ s₁ hs₁
        rw [hD0] at h1
        exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt hsl1)
      have hs2_0 : s₂ = 0 := by
        have h2 := hdet_r t₂ s₂ hs₂
        rw [hD0] at h2
        exact (mul_eq_zero.mp h2).resolve_right (ne_of_gt hsl2)
      have hL10 : L t₁ = 0 := by rw [hs₁, hs1_0, zero_smul]
      have hL20 : L t₂ = 0 := by rw [hs₂, hs2_0, zero_smul]
      have hr0 : r = 0 := by
        funext i
        have h1 := congrFun hL10 i
        have h2 := congrFun hL20 i
        simp only [L, affineWrite, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2
        have hsub : (t₂ - t₁) * r i = 0 := by
          calc (t₂ - t₁) * r i = (h₀ i + t₂ * r i) - (h₀ i + t₁ * r i) := by ring
            _ = 0 - 0 := by rw [h2, h1]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hsub).resolve_left (ne_of_gt (by linarith))
      rw [hr0, rInner_comm, rInner_zero_left] at hsl1
      exact lt_irrefl 0 hsl1
    have hpair : ∀ (ti tj si sj : ℝ), L ti = si • qVec ti → L tj = sj • qVec tj →
        (tj - ti) * D₀ = si * sj * Real.sin (tj - ti) := by
      intro ti tj si sj hti htj
      have h1 : det2 (L ti) (L tj) = (tj - ti) * D₀ := det2_affine h₀ r ti tj
      have h2 : det2 (L ti) (L tj) = si * sj * Real.sin (tj - ti) := by
        rw [hti, htj, ← det2_qVec ti tj]
        unfold det2
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      linarith
    set a : ℝ := t₂ - t₁
    set b : ℝ := t₃ - t₂
    set c : ℝ := t₄ - t₃
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hc_pos : 0 < c := by linarith
    have hab_eq : t₃ - t₁ = a + b := by dsimp only [a, b]; ring
    have hbc_eq : t₄ - t₂ = b + c := by dsimp only [b, c]; ring
    have h13 : (a + b) * D₀ = s₁ * s₃ * Real.sin (a + b) := by
      simpa only [hab_eq] using hpair t₁ t₃ s₁ s₃ hs₁ hs₃
    have h24 : (b + c) * D₀ = s₂ * s₄ * Real.sin (b + c) := by
      simpa only [hbc_eq] using hpair t₂ t₄ s₂ s₄ hs₂ hs₄
    have h12_eq : a * D₀ = s₁ * s₂ * Real.sin a := hpair t₁ t₂ s₁ s₂ hs₁ hs₂
    have h34_eq : c * D₀ = s₃ * s₄ * Real.sin c := hpair t₃ t₄ s₃ s₄ hs₃ hs₄
    have hcross :
        D₀ ^ 2 * ((a + b) * (b + c) * (Real.sin a * Real.sin c) -
            a * c * (Real.sin (a + b) * Real.sin (b + c))) = 0 := by
      have hprod1 :
          ((a + b) * D₀) * ((b + c) * D₀) * (Real.sin a * Real.sin c) =
            (s₁ * s₃ * Real.sin (a + b)) * (s₂ * s₄ * Real.sin (b + c)) *
              (Real.sin a * Real.sin c) := by
        rw [h13, h24]
      have hprod2 :
          (a * D₀) * (c * D₀) * (Real.sin (a + b) * Real.sin (b + c)) =
            (s₁ * s₂ * Real.sin a) * (s₃ * s₄ * Real.sin c) *
              (Real.sin (a + b) * Real.sin (b + c)) := by
        rw [h12_eq, h34_eq]
      have hrhs :
          (s₁ * s₃ * Real.sin (a + b)) * (s₂ * s₄ * Real.sin (b + c)) *
              (Real.sin a * Real.sin c) =
            (s₁ * s₂ * Real.sin a) * (s₃ * s₄ * Real.sin c) *
              (Real.sin (a + b) * Real.sin (b + c)) := by
        ring
      have hsub :
          ((a + b) * D₀) * ((b + c) * D₀) * (Real.sin a * Real.sin c) -
              (a * D₀) * (c * D₀) * (Real.sin (a + b) * Real.sin (b + c)) = 0 := by
        linarith
      rw [← hsub]
      ring
    have hlt1 : a * Real.sin (a + b) < (a + b) * Real.sin a :=
      mul_sin_lt_sin_mul ha_pos (by linarith) (by dsimp only [a, b]; linarith)
    have hlt2 : c * Real.sin (b + c) < (b + c) * Real.sin c :=
      mul_sin_lt_sin_mul hc_pos (by linarith) (by dsimp only [b, c]; linarith)
    have hs_bc_pos : 0 < Real.sin (b + c) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp only [b, c]; linarith)
    have hs_a_pos : 0 < Real.sin a :=
      Real.sin_pos_of_pos_of_lt_pi ha_pos (by dsimp only [a]; linarith)
    have hprod_lt :
        (a * Real.sin (a + b)) * (c * Real.sin (b + c)) <
          ((a + b) * Real.sin a) * ((b + c) * Real.sin c) := by
      have hstep1 :
          (a * Real.sin (a + b)) * (c * Real.sin (b + c)) <
            ((a + b) * Real.sin a) * (c * Real.sin (b + c)) :=
        mul_lt_mul_of_pos_right hlt1 (mul_pos hc_pos hs_bc_pos)
      have hstep2 :
          ((a + b) * Real.sin a) * (c * Real.sin (b + c)) <
            ((a + b) * Real.sin a) * ((b + c) * Real.sin c) :=
        mul_lt_mul_of_pos_left hlt2 (mul_pos (by linarith) hs_a_pos)
      exact lt_trans hstep1 hstep2
    have hgap_pos :
        0 < (a + b) * (b + c) * (Real.sin a * Real.sin c) -
            a * c * (Real.sin (a + b) * Real.sin (b + c)) := by
      have hre1 : (a + b) * (b + c) * (Real.sin a * Real.sin c) =
          ((a + b) * Real.sin a) * ((b + c) * Real.sin c) := by ring
      have hre2 : a * c * (Real.sin (a + b) * Real.sin (b + c)) =
          (a * Real.sin (a + b)) * (c * Real.sin (b + c)) := by ring
      linarith
    have hD0_sq_pos : 0 < D₀ ^ 2 := sq_pos_of_ne_zero hD0_ne
    have hnz :
        0 < D₀ ^ 2 * ((a + b) * (b + c) * (Real.sin a * Real.sin c) -
            a * c * (Real.sin (a + b) * Real.sin (b + c))) :=
      mul_pos hD0_sq_pos hgap_pos
    linarith

/-! ## Section 6: Barycentric Knot Interpolation, Sharp `L₂Δ²/8` Bound & Linear Separability -/

private lemma castSucc_lt_succ_of {n : ℕ} (m : Fin n) : m.castSucc < m.succ :=
  Fin.castSucc_lt_succ

private lemma castSucc_ne_succ {n : ℕ} (m : Fin n) : m.castSucc ≠ m.succ :=
  ne_of_lt (castSucc_lt_succ_of m)

private lemma cellBaryWeights_split {n : ℕ} (c : Fin (n + 1) → ℝ) (m : Fin n) (x : ℝ)
    (j : Fin (n + 1)) :
    cellBaryWeights c m x j =
      (if j = m.castSucc then (c m.succ - x) / (c m.succ - c m.castSucc) else 0) +
      (if j = m.succ then (x - c m.castSucc) / (c m.succ - c m.castSucc) else 0) := by
  unfold cellBaryWeights
  by_cases hj1 : j = m.castSucc
  · subst hj1
    simp [castSucc_ne_succ m]
  · by_cases hj2 : j = m.succ
    · subst hj2
      simp [hj1]
    · simp [hj1, hj2]

private lemma cellBaryWeights_at_left {n : ℕ} (c : Fin (n + 1) → ℝ) (m : Fin n)
    (hstep : c m.castSucc < c m.succ) :
    cellBaryWeights c m (c m.castSucc) = fun j => if j = m.castSucc then 1 else 0 := by
  funext j
  unfold cellBaryWeights
  have hne : c m.succ - c m.castSucc ≠ 0 := ne_of_gt (sub_pos.mpr hstep)
  by_cases hj1 : j = m.castSucc
  · simp [hj1, div_self hne]
  · by_cases hj2 : j = m.succ
    · simp [hj2, (castSucc_ne_succ m).symm]
    · simp [hj1, hj2]

private lemma cellBaryWeights_at_right {n : ℕ} (c : Fin (n + 1) → ℝ) (m : Fin n)
    (hstep : c m.castSucc < c m.succ) :
    cellBaryWeights c m (c m.succ) = fun j => if j = m.succ then 1 else 0 := by
  funext j
  unfold cellBaryWeights
  have hne : c m.succ - c m.castSucc ≠ 0 := ne_of_gt (sub_pos.mpr hstep)
  by_cases hj1 : j = m.castSucc
  · subst hj1
    simp [castSucc_ne_succ m]
  · by_cases hj2 : j = m.succ
    · simp [hj2, (castSucc_ne_succ m).symm, div_self hne]
    · simp [hj1, hj2]

private lemma baryInterp_eq_two_point {n D : ℕ} (c : Fin (n + 1) → ℝ) (m : Fin n)
    (E : Fin (n + 1) → (Fin D → ℝ)) (x : ℝ) :
    baryInterp c m E x =
      ((c m.succ - x) / (c m.succ - c m.castSucc)) • E m.castSucc +
      ((x - c m.castSucc) / (c m.succ - c m.castSucc)) • E m.succ := by
  funext d
  unfold baryInterp vecComb
  set α : ℝ := (c m.succ - x) / (c m.succ - c m.castSucc)
  set β : ℝ := (x - c m.castSucc) / (c m.succ - c m.castSucc)
  have hterm : ∀ j : Fin (n + 1),
      cellBaryWeights c m x j * E j d =
        (if j = m.castSucc then α * E j d else 0) + (if j = m.succ then β * E j d else 0) := by
    intro j
    rw [cellBaryWeights_split c m x j]
    by_cases hj1 : j = m.castSucc
    · subst hj1
      simp [castSucc_ne_succ m, α]
    · by_cases hj2 : j = m.succ
      · subst hj2
        simp [hj1, β]
      · simp [hj1, hj2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma exists_containing_cell :
    ∀ {n : ℕ}, 0 < n → ∀ (c : Fin (n + 1) → ℝ) {x : ℝ},
      c 0 ≤ x → x ≤ c (Fin.last n) → ∃ m : Fin n, c m.castSucc ≤ x ∧ x ≤ c m.succ
  | 0, hn, _, _, _, _ => False.elim (Nat.lt_irrefl 0 hn)
  | 1, _, c, x, hlo, hhi => by
      refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, ?_⟩
      · have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = (0 : Fin 2) := by ext; rfl
        rw [h0]
        exact hlo
      · have h1 : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = Fin.last 1 := by ext; rfl
        rw [h1]
        exact hhi
  | n + 2, _, c, x, hlo, hhi => by
      by_cases hx : x ≤ c (Fin.last (n + 1)).castSucc
      · have h0 : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := by ext; rfl
        have hlo' : c (0 : Fin (n + 2)).castSucc ≤ x := by
          rw [h0]
          exact hlo
        obtain ⟨m, hm1, hm2⟩ :=
          exists_containing_cell (Nat.succ_pos n) (fun i : Fin (n + 2) => c i.castSucc) hlo' hx
        refine ⟨m.castSucc, hm1, ?_⟩
        have heq : m.succ.castSucc = m.castSucc.succ := by ext; simp
        rw [← heq]
        exact hm2
      · refine ⟨Fin.last (n + 1), le_of_not_ge hx, ?_⟩
        have hlast : (Fin.last (n + 1)).succ = Fin.last (n + 2) := by ext; simp
        rw [hlast]
        exact hhi

private lemma cellBaryWeights_unique {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : StrictMono c)
    {m₁ m₂ : Fin n} {x : ℝ}
    (h1a : c m₁.castSucc ≤ x) (h1b : x ≤ c m₁.succ)
    (h2a : c m₂.castSucc ≤ x) (h2b : x ≤ c m₂.succ) :
    cellBaryWeights c m₁ x = cellBaryWeights c m₂ x := by
  have hlt_case : ∀ {a b : Fin n}, a < b →
      x ≤ c a.succ → c b.castSucc ≤ x →
      cellBaryWeights c a x = cellBaryWeights c b x := by
    intro a b hab hax hbx
    have hle_idx : a.succ ≤ b.castSucc := Nat.succ_le_of_lt hab
    have hle_c : c a.succ ≤ c b.castSucc := hc.monotone hle_idx
    have hxa : x = c a.succ := by linarith
    have hxb : x = c b.castSucc := by linarith
    have hidx : a.succ = b.castSucc := hc.injective (hxa.symm.trans hxb)
    calc cellBaryWeights c a x
        = cellBaryWeights c a (c a.succ) := by rw [hxa]
      _ = fun j => if j = a.succ then 1 else 0 :=
          cellBaryWeights_at_right c a (hc (castSucc_lt_succ_of a))
      _ = fun j => if j = b.castSucc then 1 else 0 := by rw [hidx]
      _ = cellBaryWeights c b (c b.castSucc) :=
          (cellBaryWeights_at_left c b (hc (castSucc_lt_succ_of b))).symm
      _ = cellBaryWeights c b x := by rw [← hxb]
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact hlt_case hlt h1b h2a
  · subst heq
    rfl
  · exact (hlt_case hgt h2b h1a).symm

/-- **Theorem 8 (`barycentric_knot_interpolation_exact_and_quadratic_bound`)**:
On any strictly increasing knot grid `c : Fin (n + 1) → ℝ` (`StrictMono c`) with anchor
states `E j = e (c j) ∈ ℝ^D`:
1. (**Simplex, 2-Sparse Support & Exact Knot Interpolation**): On every cell
   `[c m.castSucc, c m.succ]`, weights are nonnegative, sum to `1`, vanish outside
   `{m.castSucc, m.succ}`, agree across shared knots (cell-choice independence), cover
   `[c 0, c (Fin.last n)]` when `n > 0`, and incur **zero error** at every knot;
2. (**Sharp `O(Δ² L₂)` Curvature Error Bound**): Under the quadratic Taylor remainder
   bound `‖e(y) - e(x) - (y - x) • v(x)‖₂ ≤ (L₂ / 2)(y - x)²` on `[c m.castSucc, c m.succ]`,
   `‖ê(x) - e(x)‖₂ ≤ (L₂ / 2)(x - c m.castSucc)(c m.succ - x) ≤ (L₂ / 8)(c m.succ - c m.castSucc)²`;
3. (**Sharpness of Both Constants `1/2` and `1/8`**): On any unit direction `u ∈ ℝ^D`,
   the parabola `eQuad(x) = ((L₂ / 2) x²) • u` satisfies the exact Taylor bound and attains
   equality `(L₂ / 2)(x - a)(b - x)` pointwise and `(L₂ / 8)(b - a)²` at the midpoint;
4. (**Lipschitz Margin-to-Decision Transfer**): If a frozen decision score `F` is
   `C`-Lipschitz at `e(x)` with native margin `|F(e(x))| > C ε`, then `‖h - e(x)‖₂ ≤ ε`
   preserves the strict sign of `F`. -/
theorem barycentric_knot_interpolation_exact_and_quadratic_bound :
    (∀ {n D : ℕ} (c : Fin (n + 1) → ℝ), StrictMono c →
      ∀ (e : ℝ → (Fin D → ℝ)),
        let E : Fin (n + 1) → (Fin D → ℝ) := fun j => e (c j)
        (∀ (m : Fin n) (x : ℝ), c m.castSucc ≤ x → x ≤ c m.succ →
          (∀ j, 0 ≤ cellBaryWeights c m x j) ∧
          (∑ j : Fin (n + 1), cellBaryWeights c m x j = 1) ∧
          (∀ j, j ≠ m.castSucc → j ≠ m.succ → cellBaryWeights c m x j = 0)) ∧
        (∀ m : Fin n,
          baryInterp c m E (c m.castSucc) = e (c m.castSucc) ∧
          baryInterp c m E (c m.succ) = e (c m.succ)) ∧
        (∀ (m₁ m₂ : Fin n) (x : ℝ),
          c m₁.castSucc ≤ x → x ≤ c m₁.succ → c m₂.castSucc ≤ x → x ≤ c m₂.succ →
          baryInterp c m₁ E x = baryInterp c m₂ E x) ∧
        (0 < n → ∀ x : ℝ, c 0 ≤ x → x ≤ c (Fin.last n) →
          ∃ m : Fin n, c m.castSucc ≤ x ∧ x ≤ c m.succ) ∧
        (0 < n → ∀ k : Fin (n + 1),
          ∃ m : Fin n, c m.castSucc ≤ c k ∧ c k ≤ c m.succ ∧
            baryInterp c m E (c k) = e (c k))) ∧
    (∀ {n D : ℕ} (c : Fin (n + 1) → ℝ), StrictMono c →
      ∀ (e v : ℝ → (Fin D → ℝ)) (m : Fin n) (L₂ : ℝ), 0 ≤ L₂ →
        (∀ x y : ℝ, c m.castSucc ≤ x → x ≤ c m.succ → c m.castSucc ≤ y → y ≤ c m.succ →
          rNorm (e y - e x - (y - x) • v x) ≤ (L₂ / 2) * (y - x) ^ 2) →
        ∀ x : ℝ, c m.castSucc ≤ x → x ≤ c m.succ →
          rNorm (baryInterp c m (fun j => e (c j)) x - e x) ≤
            (L₂ / 2) * (x - c m.castSucc) * (c m.succ - x) ∧
          (L₂ / 2) * (x - c m.castSucc) * (c m.succ - x) ≤
            (L₂ / 8) * (c m.succ - c m.castSucc) ^ 2) ∧
    (∀ {D : ℕ} (u : Fin D → ℝ), rNormSq u = 1 →
      ∀ (L₂ a b : ℝ), 0 ≤ L₂ → a < b →
        let eQuad : ℝ → (Fin D → ℝ) := fun x => ((L₂ / 2) * x ^ 2) • u
        let vQuad : ℝ → (Fin D → ℝ) := fun x => (L₂ * x) • u
        (∀ x y : ℝ, rNorm (eQuad y - eQuad x - (y - x) • vQuad x) = (L₂ / 2) * (y - x) ^ 2) ∧
        (∀ x : ℝ, a ≤ x → x ≤ b →
          rNorm (((b - x) / (b - a)) • eQuad a + ((x - a) / (b - a)) • eQuad b - eQuad x) =
            (L₂ / 2) * (x - a) * (b - x)) ∧
        rNorm (((b - (a + b) / 2) / (b - a)) • eQuad a +
            (((a + b) / 2 - a) / (b - a)) • eQuad b - eQuad ((a + b) / 2)) =
          (L₂ / 8) * (b - a) ^ 2) ∧
    (∀ {D : ℕ} (F : (Fin D → ℝ) → ℝ) (e h : Fin D → ℝ) (C ε : ℝ),
      0 ≤ C → |F h - F e| ≤ C * rNorm (h - e) → rNorm (h - e) ≤ ε → C * ε < |F e| →
      (0 < F e → 0 < F h) ∧ (F e < 0 → F h < 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n D c hc e
    dsimp only
    set E : Fin (n + 1) → (Fin D → ℝ) := fun j => e (c j)
    have hcell : ∀ (m : Fin n) (x : ℝ), c m.castSucc ≤ x → x ≤ c m.succ →
        (∀ j, 0 ≤ cellBaryWeights c m x j) ∧
        (∑ j : Fin (n + 1), cellBaryWeights c m x j = 1) ∧
        (∀ j, j ≠ m.castSucc → j ≠ m.succ → cellBaryWeights c m x j = 0) := by
      intro m x hax hxb
      have hba : 0 < c m.succ - c m.castSucc := sub_pos.mpr (hc (castSucc_lt_succ_of m))
      refine ⟨?_, ?_, ?_⟩
      · intro j
        unfold cellBaryWeights
        split_ifs
        · exact div_nonneg (sub_nonneg.mpr hxb) (le_of_lt hba)
        · exact div_nonneg (sub_nonneg.mpr hax) (le_of_lt hba)
        · exact le_rfl
      · simp_rw [cellBaryWeights_split c m x]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
        rw [← add_div, show (c m.succ - x) + (x - c m.castSucc) = c m.succ - c m.castSucc by ring,
          div_self (ne_of_gt hba)]
      · intro j hj1 hj2
        unfold cellBaryWeights
        simp [hj1, hj2]
    have hknots : ∀ m : Fin n,
        baryInterp c m E (c m.castSucc) = e (c m.castSucc) ∧
        baryInterp c m E (c m.succ) = e (c m.succ) := by
      intro m
      have hba : 0 < c m.succ - c m.castSucc := sub_pos.mpr (hc (castSucc_lt_succ_of m))
      have hne : c m.succ - c m.castSucc ≠ 0 := ne_of_gt hba
      constructor
      · dsimp only [E]
        rw [baryInterp_eq_two_point, div_self hne, sub_self, zero_div, one_smul, zero_smul,
          add_zero]
      · dsimp only [E]
        rw [baryInterp_eq_two_point, sub_self, zero_div, div_self hne, zero_smul, one_smul,
          zero_add]
    have huniq : ∀ (m₁ m₂ : Fin n) (x : ℝ),
        c m₁.castSucc ≤ x → x ≤ c m₁.succ → c m₂.castSucc ≤ x → x ≤ c m₂.succ →
        baryInterp c m₁ E x = baryInterp c m₂ E x := by
      intro m₁ m₂ x h1a h1b h2a h2b
      unfold baryInterp
      rw [cellBaryWeights_unique hc h1a h1b h2a h2b]
    have hcov : 0 < n → ∀ x : ℝ, c 0 ≤ x → x ≤ c (Fin.last n) →
        ∃ m : Fin n, c m.castSucc ≤ x ∧ x ≤ c m.succ :=
      fun hn _ hlo hhi => exists_containing_cell hn c hlo hhi
    have hk_exact : 0 < n → ∀ k : Fin (n + 1),
        ∃ m : Fin n, c m.castSucc ≤ c k ∧ c k ≤ c m.succ ∧ baryInterp c m E (c k) = e (c k) := by
      intro hn k
      by_cases hlt : k.val < n
      · set m : Fin n := ⟨k.val, hlt⟩
        have hmk : m.castSucc = k := by ext; rfl
        refine ⟨m, ?_, ?_, ?_⟩
        · rw [hmk]
        · rw [← hmk]
          exact le_of_lt (hc (castSucc_lt_succ_of m))
        · rw [← hmk]
          exact (hknots m).1
      · have hk_lt : k.val < n + 1 := k.isLt
        have hk_eq : k.val = n := by omega
        set m : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
        have hmk : m.succ = k := by ext; simp only [m, Fin.val_succ]; omega
        refine ⟨m, ?_, ?_, ?_⟩
        · rw [← hmk]
          exact le_of_lt (hc (castSucc_lt_succ_of m))
        · rw [hmk]
        · rw [← hmk]
          exact (hknots m).2
    exact ⟨hcell, hknots, huniq, hcov, hk_exact⟩
  · intro n D c hc e v m L₂ hL2 htaylor x hax hxb
    set a : ℝ := c m.castSucc
    set b : ℝ := c m.succ
    have hab : a < b := hc (castSucc_lt_succ_of m)
    have hba : 0 < b - a := sub_pos.mpr hab
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    set α : ℝ := (b - x) / (b - a)
    set β : ℝ := (x - a) / (b - a)
    have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hxb) (le_of_lt hba)
    have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hax) (le_of_lt hba)
    have hαβ : α + β = 1 := by
      dsimp only [α, β]
      rw [← add_div, show (b - x) + (x - a) = b - a by ring, div_self hba_ne]
    have hcancel : α * (a - x) + β * (b - x) = 0 := by
      dsimp only [α, β]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show (b - x) * (a - x) + (x - a) * (b - x) = 0 by ring, zero_div]
    set ra : Fin D → ℝ := e a - e x - (a - x) • v x
    set rb : Fin D → ℝ := e b - e x - (b - x) • v x
    have hdecomp : baryInterp c m (fun j => e (c j)) x - e x = α • ra + β • rb := by
      rw [baryInterp_eq_two_point]
      funext d
      simp only [ra, rb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      change α * e a d + β * e b d - e x d =
        α * (e a d - e x d - (a - x) * v x d) + β * (e b d - e x d - (b - x) * v x d)
      have hre :
          α * (e a d - e x d - (a - x) * v x d) + β * (e b d - e x d - (b - x) * v x d) =
            (α * e a d + β * e b d) - (α + β) * e x d - (α * (a - x) + β * (b - x)) * v x d := by
        ring
      rw [hre, hαβ, hcancel]
      ring
    have hra : rNorm ra ≤ (L₂ / 2) * (a - x) ^ 2 :=
      htaylor x a hax hxb le_rfl (le_of_lt hab)
    have hrb : rNorm rb ≤ (L₂ / 2) * (b - x) ^ 2 :=
      htaylor x b hax hxb (le_of_lt hab) le_rfl
    have htri : rNorm (baryInterp c m (fun j => e (c j)) x - e x) ≤
        α * rNorm ra + β * rNorm rb := by
      rw [hdecomp]
      calc rNorm (α • ra + β • rb)
          ≤ rNorm (α • ra) + rNorm (β • rb) := rNorm_add_le _ _
        _ = α * rNorm ra + β * rNorm rb := by
            rw [rNorm_smul, rNorm_smul, abs_of_nonneg hα, abs_of_nonneg hβ]
    have hcomb_eq :
        α * ((L₂ / 2) * (a - x) ^ 2) + β * ((L₂ / 2) * (b - x) ^ 2) =
          (L₂ / 2) * (x - a) * (b - x) := by
      dsimp only [α, β]
      calc (b - x) / (b - a) * (L₂ / 2 * (a - x) ^ 2) +
              (x - a) / (b - a) * (L₂ / 2 * (b - x) ^ 2)
          = (L₂ / 2 * (x - a) * (b - x)) * ((b - a) / (b - a)) := by ring
        _ = (L₂ / 2) * (x - a) * (b - x) := by rw [div_self hba_ne, mul_one]
    have hpt :
        rNorm (baryInterp c m (fun j => e (c j)) x - e x) ≤ (L₂ / 2) * (x - a) * (b - x) := by
      have h1 : α * rNorm ra ≤ α * ((L₂ / 2) * (a - x) ^ 2) := mul_le_mul_of_nonneg_left hra hα
      have h2 : β * rNorm rb ≤ β * ((L₂ / 2) * (b - x) ^ 2) := mul_le_mul_of_nonneg_left hrb hβ
      linarith
    have hamgm : (L₂ / 2) * (x - a) * (b - x) ≤ (L₂ / 8) * (b - a) ^ 2 := by
      have hsq : 0 ≤ (2 * x - a - b) ^ 2 := sq_nonneg _
      have hdiff : (L₂ / 8) * (b - a) ^ 2 - (L₂ / 2) * (x - a) * (b - x) =
          (L₂ / 8) * (2 * x - a - b) ^ 2 := by ring
      have hnn : 0 ≤ (L₂ / 8) * (2 * x - a - b) ^ 2 := mul_nonneg (by linarith) hsq
      linarith
    exact ⟨hpt, hamgm⟩
  · intro D u hu L₂ a b hL2 hab
    dsimp only
    have hu_norm : rNorm u = 1 := by
      unfold rNorm
      rw [hu, Real.sqrt_one]
    have hba_ne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    have htay : ∀ x y : ℝ,
        rNorm (((L₂ / 2) * y ^ 2) • u - ((L₂ / 2) * x ^ 2) • u - (y - x) • ((L₂ * x) • u)) =
          (L₂ / 2) * (y - x) ^ 2 := by
      intro x y
      have hvec :
          ((L₂ / 2) * y ^ 2) • u - ((L₂ / 2) * x ^ 2) • u - (y - x) • ((L₂ * x) • u) =
            ((L₂ / 2) * (y - x) ^ 2) • u := by
        funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hvec, rNorm_smul, hu_norm, mul_one,
        abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg (y - x)))]
    have hpt : ∀ x : ℝ, a ≤ x → x ≤ b →
        rNorm (((b - x) / (b - a)) • (((L₂ / 2) * a ^ 2) • u) +
            ((x - a) / (b - a)) • (((L₂ / 2) * b ^ 2) • u) - ((L₂ / 2) * x ^ 2) • u) =
          (L₂ / 2) * (x - a) * (b - x) := by
      intro x hax hxb
      have hscal :
          (b - x) / (b - a) * ((L₂ / 2) * a ^ 2) + (x - a) / (b - a) * ((L₂ / 2) * b ^ 2) -
              (L₂ / 2) * x ^ 2 =
            (L₂ / 2) * (x - a) * (b - x) := by
        apply mul_right_cancel₀ hba_ne
        have h1 : (b - x) / (b - a) * ((L₂ / 2) * a ^ 2) * (b - a) =
            (b - x) * ((L₂ / 2) * a ^ 2) := by
          calc (b - x) / (b - a) * ((L₂ / 2) * a ^ 2) * (b - a)
              = ((b - x) / (b - a) * (b - a)) * ((L₂ / 2) * a ^ 2) := by ring
            _ = (b - x) * ((L₂ / 2) * a ^ 2) := by rw [div_mul_cancel₀ _ hba_ne]
        have h2 : (x - a) / (b - a) * ((L₂ / 2) * b ^ 2) * (b - a) =
            (x - a) * ((L₂ / 2) * b ^ 2) := by
          calc (x - a) / (b - a) * ((L₂ / 2) * b ^ 2) * (b - a)
              = ((x - a) / (b - a) * (b - a)) * ((L₂ / 2) * b ^ 2) := by ring
            _ = (x - a) * ((L₂ / 2) * b ^ 2) := by rw [div_mul_cancel₀ _ hba_ne]
        calc ((b - x) / (b - a) * ((L₂ / 2) * a ^ 2) + (x - a) / (b - a) * ((L₂ / 2) * b ^ 2) -
                (L₂ / 2) * x ^ 2) * (b - a)
            = (b - x) / (b - a) * ((L₂ / 2) * a ^ 2) * (b - a) +
              (x - a) / (b - a) * ((L₂ / 2) * b ^ 2) * (b - a) -
              (L₂ / 2) * x ^ 2 * (b - a) := by ring
          _ = (b - x) * ((L₂ / 2) * a ^ 2) + (x - a) * ((L₂ / 2) * b ^ 2) -
              (L₂ / 2) * x ^ 2 * (b - a) := by rw [h1, h2]
          _ = (L₂ / 2) * (x - a) * (b - x) * (b - a) := by ring
      have hvec :
          ((b - x) / (b - a)) • (((L₂ / 2) * a ^ 2) • u) +
              ((x - a) / (b - a)) • (((L₂ / 2) * b ^ 2) • u) - ((L₂ / 2) * x ^ 2) • u =
            ((L₂ / 2) * (x - a) * (b - x)) • u := by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [← hscal]
        ring
      rw [hvec, rNorm_smul, hu_norm, mul_one,
        abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hax))
          (sub_nonneg.mpr hxb))]
    refine ⟨htay, hpt, ?_⟩
    have hmid := hpt ((a + b) / 2) (by linarith) (by linarith)
    rw [hmid]
    ring
  · intro D F e h C ε hC hlip herr hmargin
    have hdiff : |F h - F e| ≤ C * ε := le_trans hlip (mul_le_mul_of_nonneg_left herr hC)
    have hbd := abs_le.mp hdiff
    constructor
    · intro hpos
      rw [abs_of_pos hpos] at hmargin
      linarith
    · intro hneg
      rw [abs_of_neg hneg] at hmargin
      linarith

/-- **Theorem 9 (`barycentric_dual_linear_separability_and_band_realization`)**:
Given a strictly increasing knot grid `c : Fin (n + 1) → ℝ` (`StrictMono c`), anchor
states `E : Fin (n + 1) → ℝ^D`, and a biorthogonal dual family `u : Fin (n + 1) → ℝ^D`
(`⟨u_i, E_j⟩ = δ_{ij}`):
1. (**Arbitrary Knot Lookup & Cell Convexity**): For every target vector `y`, the single
   zero-bias linear weight `w_y = ∑ y_j u_j` satisfies `⟨w_y, E_j⟩ = y_j` and interpolates
   convexly between `y m.castSucc` and `y m.succ` on every cell `[c m.castSucc, c m.succ]`;
2. (**Exact Continuous Linear Threshold Recovery**): Choosing `y_j = c_j - τ` yields
   `⟨w_τ, ê(x)⟩ = x - τ` identically on every cell (realizing all `1[x ≥ τ]` and `1[x ≤ τ]`);
3. (**Exact Signed Band Realization**): Choosing signed labels `yBand j = +1` for
   `a ≤ j ≤ b` and `-1` otherwise gives `+1` on every interior band cell, `-1` on every
   strictly exterior cell, and separates the outside–inside–outside triple `c 0 < c a < c n`
   when `0 < a ≤ b < Fin.last n` (directly contrasting Theorem 5). -/
theorem barycentric_dual_linear_separability_and_band_realization {n D : ℕ}
    (c : Fin (n + 1) → ℝ) (hc : StrictMono c)
    (E u : Fin (n + 1) → (Fin D → ℝ))
    (hdual : ∀ i j : Fin (n + 1), rInner (u i) (E j) = if i = j then 1 else 0) :
    (∀ (y : Fin (n + 1) → ℝ),
      let wy := vecComb y u
      (∀ j : Fin (n + 1), rInner wy (E j) = y j) ∧
      ∀ (m : Fin n) (x : ℝ), c m.castSucc ≤ x → x ≤ c m.succ →
        rInner wy (baryInterp c m E x) =
          ((c m.succ - x) / (c m.succ - c m.castSucc)) * y m.castSucc +
          ((x - c m.castSucc) / (c m.succ - c m.castSucc)) * y m.succ ∧
        min (y m.castSucc) (y m.succ) ≤ rInner wy (baryInterp c m E x) ∧
        rInner wy (baryInterp c m E x) ≤ max (y m.castSucc) (y m.succ)) ∧
    (∀ (τ : ℝ),
      let wτ := vecComb (fun j => c j - τ) u
      ∀ (m : Fin n) (x : ℝ),
        rInner wτ (baryInterp c m E x) = x - τ ∧
        (0 ≤ rInner wτ (baryInterp c m E x) ↔ τ ≤ x) ∧
        (0 ≤ rInner (-wτ) (baryInterp c m E x) ↔ x ≤ τ)) ∧
    (∀ (a b : Fin (n + 1)), a ≤ b →
      let yBand : Fin (n + 1) → ℝ := fun j => if a ≤ j ∧ j ≤ b then 1 else -1
      let wBand := vecComb yBand u
      (∀ j : Fin (n + 1),
        (a ≤ j ∧ j ≤ b → rInner wBand (E j) = 1) ∧
        (¬ (a ≤ j ∧ j ≤ b) → rInner wBand (E j) = -1)) ∧
      (∀ (m : Fin n) (x : ℝ), a ≤ m.castSucc → m.succ ≤ b →
        rInner wBand (baryInterp c m E x) = 1) ∧
      (∀ (m : Fin n) (x : ℝ), (m.succ < a ∨ b < m.castSucc) →
        rInner wBand (baryInterp c m E x) = -1) ∧
      (0 < a → b < Fin.last n →
        c 0 < c a ∧ c a < c (Fin.last n) ∧
        rInner wBand (E 0) < 0 ∧ 0 < rInner wBand (E a) ∧ rInner wBand (E (Fin.last n)) < 0)) := by
  have hlookup : ∀ (y : Fin (n + 1) → ℝ) (j : Fin (n + 1)), rInner (vecComb y u) (E j) = y j := by
    intro y j
    rw [rInner_vecComb_left]
    have hterm : ∀ i : Fin (n + 1), y i * rInner (u i) (E j) = if i = j then y i else 0 := by
      intro i
      rw [hdual i j]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
  have hcell_eval : ∀ (y : Fin (n + 1) → ℝ) (m : Fin n) (x : ℝ),
      rInner (vecComb y u) (baryInterp c m E x) =
        ((c m.succ - x) / (c m.succ - c m.castSucc)) * y m.castSucc +
        ((x - c m.castSucc) / (c m.succ - c m.castSucc)) * y m.succ := by
    intro y m x
    rw [baryInterp_eq_two_point, rInner_add_right, rInner_smul_right, rInner_smul_right,
      hlookup y m.castSucc, hlookup y m.succ]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    dsimp only
    refine ⟨hlookup y, fun m x hax hxb => ?_⟩
    have hba : 0 < c m.succ - c m.castSucc := sub_pos.mpr (hc (castSucc_lt_succ_of m))
    have hα : 0 ≤ (c m.succ - x) / (c m.succ - c m.castSucc) :=
      div_nonneg (sub_nonneg.mpr hxb) (le_of_lt hba)
    have hβ : 0 ≤ (x - c m.castSucc) / (c m.succ - c m.castSucc) :=
      div_nonneg (sub_nonneg.mpr hax) (le_of_lt hba)
    have hsum : (c m.succ - x) / (c m.succ - c m.castSucc) +
        (x - c m.castSucc) / (c m.succ - c m.castSucc) = 1 := by
      rw [← add_div, show (c m.succ - x) + (x - c m.castSucc) = c m.succ - c m.castSucc by ring,
        div_self (ne_of_gt hba)]
    have heval := hcell_eval y m x
    refine ⟨heval, ?_, ?_⟩
    · rw [heval]
      have h1 : (c m.succ - x) / (c m.succ - c m.castSucc) * min (y m.castSucc) (y m.succ) ≤
          (c m.succ - x) / (c m.succ - c m.castSucc) * y m.castSucc :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hα
      have h2 : (x - c m.castSucc) / (c m.succ - c m.castSucc) * min (y m.castSucc) (y m.succ) ≤
          (x - c m.castSucc) / (c m.succ - c m.castSucc) * y m.succ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hβ
      have hcomb :
          (c m.succ - x) / (c m.succ - c m.castSucc) * min (y m.castSucc) (y m.succ) +
              (x - c m.castSucc) / (c m.succ - c m.castSucc) * min (y m.castSucc) (y m.succ) =
            min (y m.castSucc) (y m.succ) := by
        rw [← add_mul, hsum, one_mul]
      linarith
    · rw [heval]
      have h1 : (c m.succ - x) / (c m.succ - c m.castSucc) * y m.castSucc ≤
          (c m.succ - x) / (c m.succ - c m.castSucc) * max (y m.castSucc) (y m.succ) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hα
      have h2 : (x - c m.castSucc) / (c m.succ - c m.castSucc) * y m.succ ≤
          (x - c m.castSucc) / (c m.succ - c m.castSucc) * max (y m.castSucc) (y m.succ) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hβ
      have hcomb :
          (c m.succ - x) / (c m.succ - c m.castSucc) * max (y m.castSucc) (y m.succ) +
              (x - c m.castSucc) / (c m.succ - c m.castSucc) * max (y m.castSucc) (y m.succ) =
            max (y m.castSucc) (y m.succ) := by
        rw [← add_mul, hsum, one_mul]
      linarith
  · intro τ
    dsimp only
    intro m x
    have hba_ne : c m.succ - c m.castSucc ≠ 0 :=
      ne_of_gt (sub_pos.mpr (hc (castSucc_lt_succ_of m)))
    have hval : rInner (vecComb (fun j => c j - τ) u) (baryInterp c m E x) = x - τ := by
      rw [hcell_eval]
      calc (c m.succ - x) / (c m.succ - c m.castSucc) * (c m.castSucc - τ) +
              (x - c m.castSucc) / (c m.succ - c m.castSucc) * (c m.succ - τ)
          = (x - τ) * ((c m.succ - c m.castSucc) / (c m.succ - c m.castSucc)) := by ring
        _ = x - τ := by rw [div_self hba_ne, mul_one]
    refine ⟨hval, ?_, ?_⟩
    · rw [hval]
      constructor <;> intro h <;> linarith
    · rw [rInner_neg_left, hval]
      constructor <;> intro h <;> linarith
  · intro a b hab
    dsimp only
    set yBand : Fin (n + 1) → ℝ := fun j => if a ≤ j ∧ j ≤ b then 1 else -1
    set wBand : Fin D → ℝ := vecComb yBand u
    have hknots : ∀ j : Fin (n + 1),
        (a ≤ j ∧ j ≤ b → rInner wBand (E j) = 1) ∧
        (¬ (a ≤ j ∧ j ≤ b) → rInner wBand (E j) = -1) := by
      intro j
      rw [hlookup yBand j]
      dsimp only [yBand]
      exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
    have hint : ∀ (m : Fin n) (x : ℝ), a ≤ m.castSucc → m.succ ≤ b →
        rInner wBand (baryInterp c m E x) = 1 := by
      intro m x ha1 hb2
      have hba_ne : c m.succ - c m.castSucc ≠ 0 :=
        ne_of_gt (sub_pos.mpr (hc (castSucc_lt_succ_of m)))
      have hlt_m : m.castSucc < m.succ := castSucc_lt_succ_of m
      have h1 : yBand m.castSucc = 1 :=
        ite_eq_left ⟨ha1, le_trans (le_of_lt hlt_m) hb2⟩
      have h2 : yBand m.succ = 1 :=
        ite_eq_left ⟨le_trans ha1 (le_of_lt hlt_m), hb2⟩
      rw [hcell_eval yBand m x, h1, h2]
      calc (c m.succ - x) / (c m.succ - c m.castSucc) * 1 +
              (x - c m.castSucc) / (c m.succ - c m.castSucc) * 1
          = (c m.succ - c m.castSucc) / (c m.succ - c m.castSucc) := by ring
        _ = 1 := div_self hba_ne
    have hext : ∀ (m : Fin n) (x : ℝ), (m.succ < a ∨ b < m.castSucc) →
        rInner wBand (baryInterp c m E x) = -1 := by
      intro m x hside
      have hba_ne : c m.succ - c m.castSucc ≠ 0 :=
        ne_of_gt (sub_pos.mpr (hc (castSucc_lt_succ_of m)))
      have hlt_m : m.castSucc < m.succ := castSucc_lt_succ_of m
      have h1 : yBand m.castSucc = -1 := by
        apply ite_eq_right
        rintro ⟨ha1, hb1⟩
        rcases hside with hs | hs
        · exact not_lt_of_ge ha1 (lt_trans hlt_m hs)
        · exact not_lt_of_ge hb1 hs
      have h2 : yBand m.succ = -1 := by
        apply ite_eq_right
        rintro ⟨ha2, hb2⟩
        rcases hside with hs | hs
        · exact not_lt_of_ge ha2 hs
        · exact not_lt_of_ge hb2 (lt_trans hs hlt_m)
      rw [hcell_eval yBand m x, h1, h2]
      calc (c m.succ - x) / (c m.succ - c m.castSucc) * -1 +
              (x - c m.castSucc) / (c m.succ - c m.castSucc) * -1
          = -((c m.succ - c m.castSucc) / (c m.succ - c m.castSucc)) := by ring
        _ = -1 := by rw [div_self hba_ne]
    refine ⟨hknots, hint, hext, ?_⟩
    intro ha0 hbLast
    have hc0a : c 0 < c a := hc ha0
    have hcaLast : c a < c (Fin.last n) := hc (lt_of_le_of_lt hab hbLast)
    have h0 : rInner wBand (E 0) = -1 :=
      (hknots 0).2 (fun h => not_lt_of_ge h.1 ha0)
    have ha : rInner wBand (E a) = 1 :=
      (hknots a).1 ⟨le_rfl, hab⟩
    have hL : rInner wBand (E (Fin.last n)) = -1 :=
      (hknots (Fin.last n)).2 (fun h => not_lt_of_ge h.2 hbLast)
    exact ⟨hc0a, hcaLast, by linarith, by linarith, by linarith⟩

/-! ## Transitive Kernel Axiom Audit -/

#print axioms rank1_affine_three_knot_minimax_error
#print axioms helical_three_knot_affine_lower_bound
#print axioms arbitrary_line_quarter_turn_lower_bound
#print axioms rank1_monotone_threshold_counterexamples
#print axioms rank1_band_indicator_impossibility
#print axioms frozen_positive_dependence_readout_obstruction
#print axioms zero_bias_semicircle_three_yes_four_no
#print axioms barycentric_knot_interpolation_exact_and_quadratic_bound
#print axioms barycentric_dual_linear_separability_and_band_realization

end Stage12Math.C2
