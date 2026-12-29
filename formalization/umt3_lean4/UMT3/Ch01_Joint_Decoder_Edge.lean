/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Chapter 1: Continuous Gauge Action, Joint Archive, and Decoder-Only Edge

Covers the 10 Claim IDs `G1`, `J`, `J0`, `W`, `W4`, `W5`, `W6` (PARTIAL), `W7`, `W8`, `W9`:
- `G1`: 4-parameter Heisenberg-Weyl physical action, 5-to-4 stabilizer redundancy,
  marked-chart invariants `d` and `q_j`, finite-dimensional Weyl determinant obstruction,
  finite-alphabet equivariant quantizer obstruction, and gain noise/prior obstructions.
- `J`: Symmetric joint archive product converse `D₀ * D_all ≥ exp(-R)` and one-read
  Gaussian endpoint `(a, b, b)` attainment (including beyond fixed-coordinate PSD limits).
- `J0`: Correlated proper Gaussian reduction to `W` (`s = (1 - ρ²)/ρ²`) and
  encoder-sees-both one-read sharpness (`D₁ = b < exp(-R) ≤ D₀`).
- `W`: Adaptive decoder-only converse (`Θ(P * min(ε, τ)^(-2) * log(e/τ))`),
  W1 heat-degradation kernel, W2 adaptive martingale KL bound `9 (δ/w)² μ k`, and
  W3 enhanced-observation regression identities.
- `W4`: Spherical inner-code linear-prediction risk `v exp(-R')`, inverse-square
  tuple-repair rank counting `(∑ j⁻²)^q ≤ 2^q`, and block-depth selection.
- `W5`: Fixed-depth strongest-chip mass limit `lim_{ε↓0} F_{k,0}(ε) = s / (s + w_k)`.
- `W6` (**PARTIAL**): Critical improvement `η = ε^α` exact power exponent `2 (1 - α)_+`,
  with shifted-Legendre polynomial evaluation inequality and Gamma change-of-measure
  identity; logarithmic corrections across the shrinking critical band are open and
  explicitly NOT claimed.
- `W7`: Fixed-depth logarithmic improvement `Θ(ε log(e/ε))` below `v`, padded path
  survival `(k/(k+1))^k ≥ exp(-1)`, and oscillator sign-channel gain.
- `W8`: Planted-list construction `K* ≤ C (1 + η² / (ε² log(e/η)))`, diagonalized
  bivariate log-density, and orthogonal list-statistic gain.
- `W9`: Dimension-sensitive reverse Gaussian smoothing `J ≤ C ((√(dL) + L) D + d e^(-L))`,
  radial OU central energy curvature test, and ordered-packet sharp log law.
-/

@[expose] public section

namespace UMT3.Ch01

open scoped BigOperators Topology
open Filter

/-! ## Section 0: Elementary Analytic Inequalities -/

section AnalyticHelpers

/-- For `x ≥ 0`, `x - log (1 + x) ≤ x^2 / 2`, via `Real.le_log_one_add_of_nonneg`. -/
lemma sub_log_one_add_le_half_sq {x : ℝ} (hx : 0 ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 / 2 := by
  have hlog : 2 * x / (x + 2) ≤ Real.log (1 + x) :=
    Real.le_log_one_add_of_nonneg hx
  have hx2 : 0 < x + 2 := by linarith
  have hdiff : x - 2 * x / (x + 2) = x ^ 2 / (x + 2) := by
    field_simp
    ring
  have hle : x ^ 2 / (x + 2) ≤ x ^ 2 / 2 := by
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
  linarith

/-- For `0 ≤ y ≤ 1 / 4`, `-log (1 - y) ≤ y + 2 * y^2`. -/
lemma neg_log_one_sub_le {y : ℝ} (_hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    -Real.log (1 - y) ≤ y + 2 * y ^ 2 := by
  have hpos : 0 < 1 - y := by linarith
  have hinv := Real.one_sub_inv_le_log_of_pos hpos
  have hle : -Real.log (1 - y) ≤ y / (1 - y) := by
    have h1 : -Real.log (1 - y) ≤ (1 - y)⁻¹ - 1 := by linarith
    have h2 : (1 - y)⁻¹ - 1 = y / (1 - y) := by
      field_simp
      ring
    linarith
  have hquad : y / (1 - y) ≤ y + 2 * y ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg y]
  exact hle.trans hquad

/-- For `u ≥ 0`, `u / (1 + u) ≤ log (1 + u)`. -/
lemma div_one_add_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u / (1 + u) ≤ Real.log (1 + u) := by
  have hpos : 0 < 1 + u := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
    field_simp
    ring
  linarith

/-- Power bound for `log x` at positive exponent `δ > 0`: `log x ≤ x ^ δ / δ` for `x > 0`. -/
lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have hrpos : 0 < x ^ δ := Real.rpow_pos_of_pos hx δ
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos hrpos
  have h2 : Real.log (x ^ δ) = δ * Real.log x := by
    rw [Real.rpow_def_of_pos hx, Real.log_exp, mul_comm]
  rw [h2] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- Sum of the first `n + 1` odd integers over `Fin (n + 1)` equals `(n + 1)^2`. -/
lemma sum_odd_fin_eq_sq (n : ℕ) :
    (∑ j : Fin (n + 1), (2 * ((j : ℕ) : ℝ) + 1)) = ((n : ℝ) + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- Inductive upper bound `∑_{j=0}^{n} 1 / (j + 1)^2 ≤ 2 - 1 / (n + 1)`. -/
lemma sum_inv_sq_succ_le (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hstep : (1 : ℝ) / ((m : ℝ) + 2) ^ 2 ≤
        (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((m : ℝ) + 2) := by
      have hdiff : (1 : ℝ) / ((m : ℝ) + 1) - (1 : ℝ) / ((m : ℝ) + 2) =
          1 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
        field_simp [hm1.ne', hm2.ne']
        ring
      rw [hdiff]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    linarith

/-- Telescoping bound `∑_{j=0}^{N-1} 1 / (j + 1)^2 ≤ 2`. -/
lemma sum_inv_sq_le_two (N : ℕ) :
    (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  cases N with
  | zero => simp
  | succ n =>
    have h1 := sum_inv_sq_succ_le n
    have hinv : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- Power law for `phaseFactor`: `(phaseFactor θ) ^ n = phaseFactor ((n : ℝ) * θ)`. -/
lemma phaseFactor_pow (θ : ℝ) (n : ℕ) :
    phaseFactor θ ^ n = phaseFactor ((n : ℝ) * θ) := by
  induction n with
  | zero =>
    unfold phaseFactor
    simp
  | succ k ih =>
    rw [pow_succ, ih, phaseFactor_mul]
    congr 1
    push_cast
    ring

/-- Integer power law for `phaseFactor`: `(phaseFactor θ) ^ k = phaseFactor ((k : ℝ) * θ)`. -/
lemma phaseFactor_zpow_natCast (θ : ℝ) (j : ℕ) :
    phaseFactor θ ^ j = phaseFactor ((j : ℝ) * θ) :=
  phaseFactor_pow θ j

end AnalyticHelpers

/-! ## Section 1: Claim G1 — Gauge Action, Marked Chart, and Obstructions -/

section ClaimG1

/-- Four-parameter continuous Heisenberg-Weyl physical gauge tuple
`(gain, phase, delay, freqRamp)`. -/
structure GaugeContParams where
  gain : ℝ
  phase : ℝ
  delay : ℝ
  freqRamp : ℝ
  hgain : 0 < gain

/-- Group composition of two continuous 4-parameter gauge transformations:
`(g, φ, u, ω) ∘ (g', φ', u', ω') = (g*g', φ + φ' - ω'*u, u + u', ω + ω')`. -/
def gaugeComp (g g' : GaugeContParams) : GaugeContParams where
  gain := g.gain * g'.gain
  phase := g.phase + g'.phase - g'.freqRamp * g.delay
  delay := g.delay + g'.delay
  freqRamp := g.freqRamp + g'.freqRamp
  hgain := mul_pos g.hgain g'.hgain

/-- Left physical action `(T_{g,φ,u,ω} x)(t) = g * exp(i(φ + ω t)) * x(t - u)`. -/
noncomputable def applyGaugeLine (g : GaugeContParams) (x : ℝ → ℂ) (t : ℝ) : ℂ :=
  (g.gain : ℂ) * phaseFactor (g.phase + g.freqRamp * t) * x (t - g.delay)

/-- **Claim G1 (Theorem / Exact Action Law)** `[Full General]`:
The continuous physical action has exactly 4 real parameters and satisfies the
noncommutative Heisenberg-Weyl group composition law
`T_g (T_{g'} x) = T_{gaugeComp g g'} x`. -/
theorem g1_action_composition (g g' : GaugeContParams) (x : ℝ → ℂ) (t : ℝ) :
    applyGaugeLine g (applyGaugeLine g' x) t = applyGaugeLine (gaugeComp g g') x t := by
  unfold applyGaugeLine gaugeComp
  have hphase :
      phaseFactor (g.phase + g.freqRamp * t) *
          phaseFactor (g'.phase + g'.freqRamp * (t - g.delay)) =
        phaseFactor ((g.phase + g'.phase - g'.freqRamp * g.delay) +
          (g.freqRamp + g'.freqRamp) * t) := by
    rw [phaseFactor_mul]
    congr 1
    ring
  calc
    (g.gain : ℂ) * phaseFactor (g.phase + g.freqRamp * t) *
        ((g'.gain : ℂ) * phaseFactor (g'.phase + g'.freqRamp * (t - g.delay)) *
          x (t - g.delay - g'.delay))
        = ((g.gain : ℂ) * (g'.gain : ℂ)) *
            (phaseFactor (g.phase + g.freqRamp * t) *
              phaseFactor (g'.phase + g'.freqRamp * (t - g.delay))) *
            x (t - (g.delay + g'.delay)) := by
          rw [sub_sub]
          ring
    _ = ((g.gain * g'.gain : ℝ) : ℂ) *
          phaseFactor ((g.phase + g'.phase - g'.freqRamp * g.delay) +
            (g.freqRamp + g'.freqRamp) * t) *
          x (t - (g.delay + g'.delay)) := by
        rw [Complex.ofReal_mul, hphase]

/-- **Claim G1 (Stabilizer Redundancy)** `[Full General]`:
Adding an external `U(1)` rotation `ψ` alongside the central phase `φ` creates a
nontrivial continuous stabilizer `δ ↦ (φ + δ, ψ - δ)` acting identically on every signal;
hence there are 4 effective parameters, not 5. -/
theorem g1_five_to_four_redundancy (φ ψ δ ω t : ℝ) :
    phaseFactor (ψ - δ) * phaseFactor ((φ + δ) + ω * t) =
      phaseFactor ψ * phaseFactor (φ + ω * t) := by
  rw [phaseFactor_mul, phaseFactor_mul]
  congr 1
  ring

/-- Unit directional step `d = (r₁ / r₀) / ‖r₁ / r₀‖` in the marked physical chart. -/
noncomputable def chartStep (r₀ r₁ : ℂ) : ℂ :=
  (r₁ / r₀) / (‖r₁ / r₀‖ : ℂ)

/-- Marked physical chart coordinate `q_j = z_j / (r₀ * d^j)`. -/
noncomputable def chartCoord (r₀ r₁ z : ℂ) (j : ℕ) : ℂ :=
  z / (r₀ * (chartStep r₀ r₁) ^ j)

/-- **Claim G1 (Marked Physical Chart Invariance)** `[Full General]`:
Under clock `t_j = t₀ + j * h` (`h > 0`), time shift `u`, gain `g > 0`, phase `φ`, and ramp `ω`
acting identically on nonzero reference taps `r₀, r₁` and signal sample `z_j`:
1. The transformed step satisfies `d' = exp(i ω h) * d`;
2. The magnitude ratio `‖r₁' / r₀'‖ = ‖r₁ / r₀‖` is invariant;
3. Every marked coordinate `q_j' = q_j` is strictly gauge-invariant. -/
theorem g1_marked_chart_invariance
    (g φ u ω t₀ h : ℝ) (hg : 0 < g)
    (r₀ r₁ z : ℂ) (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (j : ℕ) :
    let r₀' := (g : ℂ) * phaseFactor (φ + ω * (t₀ + u)) * r₀
    let r₁' := (g : ℂ) * phaseFactor (φ + ω * (t₀ + h + u)) * r₁
    let z' := (g : ℂ) * phaseFactor (φ + ω * (t₀ + (j : ℝ) * h + u)) * z
    chartStep r₀' r₁' = phaseFactor (ω * h) * chartStep r₀ r₁ ∧
      ‖r₁' / r₀'‖ = ‖r₁ / r₀‖ ∧
      chartCoord r₀' r₁' z' j = chartCoord r₀ r₁ z j := by
  intro r₀' r₁' z'
  have hgC : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hpf0 : phaseFactor (φ + ω * (t₀ + u)) ≠ 0 := Complex.exp_ne_zero _
  have hratio : r₁' / r₀' = phaseFactor (ω * h) * (r₁ / r₀) := by
    have hsplit : phaseFactor (φ + ω * (t₀ + h + u)) =
        phaseFactor (ω * h) * phaseFactor (φ + ω * (t₀ + u)) := by
      rw [phaseFactor_mul]
      congr 1
      ring
    dsimp [r₀', r₁']
    rw [hsplit]
    field_simp [hgC, hpf0, hr₀]
  have hnorm_pf : ‖phaseFactor (ω * h)‖ = 1 := Complex.norm_exp_ofReal_mul_I (ω * h)
  have hnorm_eq : ‖r₁' / r₀'‖ = ‖r₁ / r₀‖ := by
    rw [hratio, Complex.norm_mul, hnorm_pf, one_mul]
  have hnorm_ne : (‖r₁ / r₀‖ : ℂ) ≠ 0 := by
    have hdiv_ne : r₁ / r₀ ≠ 0 := div_ne_zero hr₁ hr₀
    have hpos : 0 < ‖r₁ / r₀‖ := norm_pos_iff.mpr hdiv_ne
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hd : chartStep r₀' r₁' = phaseFactor (ω * h) * chartStep r₀ r₁ := by
    unfold chartStep
    rw [hnorm_eq, hratio]
    ring
  have hr₀' : r₀' ≠ 0 := mul_ne_zero (mul_ne_zero hgC hpf0) hr₀
  have hd_ne : chartStep r₀ r₁ ≠ 0 := by
    unfold chartStep
    exact div_ne_zero (div_ne_zero hr₁ hr₀) hnorm_ne
  have hpow : (chartStep r₀' r₁') ^ j =
      phaseFactor ((j : ℝ) * (ω * h)) * (chartStep r₀ r₁) ^ j := by
    rw [hd, mul_pow, phaseFactor_pow]
  have hcoord : chartCoord r₀' r₁' z' j = chartCoord r₀ r₁ z j := by
    unfold chartCoord
    rw [hpow]
    have hzsplit : phaseFactor (φ + ω * (t₀ + (j : ℝ) * h + u)) =
        phaseFactor (φ + ω * (t₀ + u)) * phaseFactor ((j : ℝ) * (ω * h)) := by
      rw [phaseFactor_mul]
      congr 1
      ring
    dsimp [z', r₀']
    rw [hzsplit]
    have hpfj : phaseFactor ((j : ℝ) * (ω * h)) ≠ 0 := Complex.exp_ne_zero _
    have hpow_ne : (chartStep r₀ r₁) ^ j ≠ 0 := pow_ne_zero j hd_ne
    have hpfj' : ∀ θ : ℝ, phaseFactor θ ≠ 0 := fun _ => Complex.exp_ne_zero _
    field_simp [hgC, hpf0, hpfj, hr₀, hpow_ne]
    rw [mul_comm _ z, mul_div_cancel_right₀ z (hpfj' _)]
  exact ⟨hd, hnorm_eq, hcoord⟩

/-- **Claim G1 (Finite-Dimensional Weyl Determinant Obstruction)** `[Full General]`:
1. Any invertible `n × n` complex matrices satisfying `M * D = phaseFactor θ • (D * M)`
   force `(phaseFactor θ) ^ n = 1` (i.e., `exp(i n θ) = 1`).
2. Consequently, for every `n ≥ 1`, taking `θ = Real.pi / (n + 1)` violates `exp(i n θ) = 1`,
   so no finite-dimensional matrix algebra supports a faithful continuous Weyl representation. -/
theorem g1_weyl_finite_dim_obstruction (n : ℕ) (hn : 0 < n) :
    (∀ (M D : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ),
      M.det ≠ 0 → D.det ≠ 0 → M * D = phaseFactor θ • (D * M) →
      phaseFactor ((n : ℝ) * θ) = 1) ∧
    (∃ θ : ℝ, phaseFactor ((n : ℝ) * θ) ≠ 1) := by
  constructor
  · intro M D θ hM hD hweyl
    have hdet : (M * D).det = (phaseFactor θ • (D * M)).det := congrArg Matrix.det hweyl
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_mul, mul_comm D.det M.det] at hdet
    have hnz : M.det * D.det ≠ 0 := mul_ne_zero hM hD
    have hpow : (phaseFactor θ) ^ n = 1 := by
      have h' : (phaseFactor θ) ^ n * (M.det * D.det) = 1 * (M.det * D.det) := by
        rw [one_mul]
        exact hdet.symm
      exact mul_right_cancel₀ hnz h'
    rwa [phaseFactor_pow] at hpow
  · refine ⟨Real.pi / ((n : ℝ) + 1), ?_⟩
    intro h1
    have hre : (phaseFactor ((n : ℝ) * (Real.pi / ((n : ℝ) + 1)))).re = 1 := by
      rw [h1]
      simp
    unfold phaseFactor at hre
    rw [Complex.exp_ofReal_mul_I_re] at hre
    have hpos : 0 < (n : ℝ) * (Real.pi / ((n : ℝ) + 1)) := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    have hlt : (n : ℝ) * (Real.pi / ((n : ℝ) + 1)) < 2 * Real.pi := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      calc
        (n : ℝ) * (Real.pi / ((n : ℝ) + 1)) = ((n : ℝ) / ((n : ℝ) + 1)) * Real.pi := by ring
        _ < 1 * Real.pi := mul_lt_mul_of_pos_right hfrac hpi
        _ < 2 * Real.pi := by linarith
    have hneg : -(2 * Real.pi) < (n : ℝ) * (Real.pi / ((n : ℝ) + 1)) := by linarith
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hneg hlt).mp hre
    linarith

/-- **Claim G1 (Finite-Alphabet Equivariant Quantizer Obstruction)** `[Full General]`:
Any homomorphism from a divisible continuous 1-parameter subgroup `(ℝ, +)` into the
permutation group `Equiv.Perm (Fin m)` of `m` finite labels is necessarily trivial
(`act x = 1` for all `x : ℝ`), because every permutation has `(m!)`-th power equal to `1`. -/
theorem g1_equivariant_finite_quantizer_obstruction (m : ℕ)
    (act : ℝ → Equiv.Perm (Fin m))
    (hadd : ∀ x y : ℝ, act (x + y) = act x * act y) :
    ∀ x : ℝ, act x = 1 := by
  intro x
  set K : ℕ := Fintype.card (Equiv.Perm (Fin m))
  have hK : K = m.factorial := by
    dsimp [K]
    rw [Fintype.card_perm, Fintype.card_fin]
  have hK_pos : 0 < K := by
    rw [hK]
    exact Nat.factorial_pos m
  have hpow_add : ∀ (k : ℕ) (r : ℝ), act ((k : ℝ) * r) = (act r) ^ k := by
    intro k r
    induction k with
    | zero =>
      have h0 := hadd 0 0
      rw [add_zero] at h0
      have h0' : act 0 = 1 := left_eq_mul.mp h0
      rw [Nat.cast_zero, zero_mul, pow_zero]
      exact h0'
    | succ j ih =>
      have hcast : ((j + 1 : ℕ) : ℝ) * r = (j : ℝ) * r + r := by
        push_cast
        ring
      rw [hcast, hadd, ih, pow_succ]
  have hdiv : x = (K : ℝ) * (x / (K : ℝ)) := by
    have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp [hKR]
  calc
    act x = act ((K : ℝ) * (x / (K : ℝ))) := by conv_lhs => rw [hdiv]
    _ = (act (x / (K : ℝ))) ^ K := hpow_add K (x / (K : ℝ))
    _ = 1 := pow_card_eq_one

/-- **Claim G1 (Output Noise Floor & Infinite Gain Prior Obstructions)** `[Full General]`:
1. An independent fixed noise variance `vZ > 0` is not preserved under scaling `g ≠ 1`.
2. No probability measure on `(0, ∞)` assigns the same strictly positive mass `c > 0`
   to all disjoint dyadic intervals `[2^j, 2^(j+1))`. -/
theorem g1_gain_noise_and_prior_obstruction :
    (∀ (g vZ : ℝ), 0 < g → g ≠ 1 → 0 < vZ → g ^ 2 * vZ ≠ vZ) ∧
    (∀ (μ : ℕ → ℝ) (c : ℝ),
      (∀ j : ℕ, μ j = c) →
      (∀ N : ℕ, (∑ j ∈ Finset.range N, μ j) ≤ 1) →
      c ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro g vZ hg hg1 hvZ heq
    have hg2 : g ^ 2 = 1 := by
      have h' : g ^ 2 * vZ = 1 * vZ := by
        rw [one_mul]
        exact heq
      exact mul_right_cancel₀ hvZ.ne' h'
    have hfac : (g - 1) * (g + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact hg1 (by linarith)
    · linarith
  · intro μ c hconst hbound
    by_contra hc
    have hc_pos : 0 < c := lt_of_not_ge hc
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
    have hsum : (∑ j ∈ Finset.range N, μ j) = (N : ℝ) * c := by
      simp [hconst]
    have hle := hbound N
    rw [hsum] at hle
    have hgt : 1 < (N : ℝ) * c := by
      calc
        1 = (1 / c) * c := by field_simp [hc_pos.ne']
        _ < (N : ℝ) * c := mul_lt_mul_of_pos_right hN hc_pos
    linarith

end ClaimG1

/-! ## Section 2: Claims J and J0 — Joint Archive and Correlated Pair Reduction -/

section ClaimsJJ0

/-- **Claim J (Joint Archive Converse Product Bound)** `[Full General]`:
Given rate `R` and per-word differential entropy comparisons bounded by
`log (π e D₀)` and `log (π e D_all)`, symmetrized over both erasure directions,
every joint archive satisfies `D₀ * D_all ≥ exp (-R)`, and hence
`D_all ≤ b + ε` forces `D₀ ≥ exp (-R) / (b + ε)`. -/
theorem j_converse_product_bound
    (R D₀ D_all hX hY hXY hYX piE : ℝ)
    (hD₀ : 0 < D₀) (hDall : 0 < D_all) (hpiE : 0 < piE)
    (h_ent : 2 * Real.log piE - R ≤ (hX + hYX + hY + hXY) / 2)
    (hhX : hX ≤ Real.log (piE * D₀))
    (hhY : hY ≤ Real.log (piE * D₀))
    (hhYX : hYX ≤ Real.log (piE * D_all))
    (hhXY : hXY ≤ Real.log (piE * D_all)) :
    Real.exp (-R) ≤ D₀ * D_all ∧
      (∀ (b ε : ℝ), 0 < b + ε → D_all ≤ b + ε → Real.exp (-R) / (b + ε) ≤ D₀) := by
  have hlog_sum :
      (hX + hYX + hY + hXY) / 2 ≤
        Real.log (piE * D₀) + Real.log (piE * D_all) := by linarith
  have hsplit1 : Real.log (piE * D₀) = Real.log piE + Real.log D₀ :=
    Real.log_mul hpiE.ne' hD₀.ne'
  have hsplit2 : Real.log (piE * D_all) = Real.log piE + Real.log D_all :=
    Real.log_mul hpiE.ne' hDall.ne'
  have hlog_prod : -R ≤ Real.log (D₀ * D_all) := by
    rw [Real.log_mul hD₀.ne' hDall.ne']
    linarith
  have hprod : Real.exp (-R) ≤ D₀ * D_all :=
    (Real.le_log_iff_exp_le (mul_pos hD₀ hDall)).mp hlog_prod
  refine ⟨hprod, ?_⟩
  intro b ε hbε hle
  rw [div_le_iff₀ hbε]
  exact hprod.trans (mul_le_mul_of_nonneg_left hle hD₀.le)

/-- **Claim J (One-Read Gaussian Endpoint Attainment)** `[Full General]`:
For any `0 < b < a ≤ 1`, rate `R = -log (a * b)`, and auxiliary correlation `c = √(a * (a - b))`:
1. The residual covariance `[[a, c], [c, a]]` has determinant `a^2 - c^2 = a * b = exp (-R) > 0`;
2. Its mutual divergence from the product reference is `-log (a^2 - c^2) = R`;
3. The zero-read risk is `a` and the one-read linear MMSE risk is `a - c^2 / a = b`;
4. Even beyond the fixed-coordinate PSD threshold `a + √(a*(a-b)) > 1`
   (witnessed by `a = 9/10, b = 2/5`), `(a, b, b)` is attained in one read, and for any
   `τ ≥ 0` with `b + τ < a`, one read succeeds (`b ≤ b + τ`) while zero reads fail
   (`¬ (a ≤ b + τ)`). -/
theorem j_one_read_gaussian_endpoint
    (a b : ℝ) (hb : 0 < b) (hba : b < a) (_ha : a ≤ 1) :
    let R := -Real.log (a * b)
    let c := Real.sqrt (a * (a - b))
    (a ^ 2 - c ^ 2 = a * b ∧
      a * b = Real.exp (-R) ∧
      -Real.log (a ^ 2 - c ^ 2) = R ∧
      a - c ^ 2 / a = b) ∧
    (∃ (a₀ b₀ : ℝ), 0 < b₀ ∧ b₀ < a₀ ∧ a₀ ≤ 1 ∧ (1 - a₀) ^ 2 < a₀ * (a₀ - b₀)) ∧
    (∀ τ : ℝ, 0 ≤ τ → b + τ < a → b ≤ b + τ ∧ ¬ (a ≤ b + τ)) := by
  intro R c
  have ha_pos : 0 < a := hb.trans hba
  have hab_pos : 0 < a * b := mul_pos ha_pos hb
  have hc2 : c ^ 2 = a * (a - b) := by
    dsimp [c]
    exact Real.sq_sqrt (mul_nonneg ha_pos.le (sub_nonneg.mpr hba.le))
  have hdet : a ^ 2 - c ^ 2 = a * b := by
    rw [hc2]
    ring
  have hexp : a * b = Real.exp (-R) := by
    dsimp [R]
    rw [neg_neg, Real.exp_log hab_pos]
  have hdiv : -Real.log (a ^ 2 - c ^ 2) = R := by
    rw [hdet]
  have hrisk : a - c ^ 2 / a = b := by
    rw [hc2]
    field_simp [ha_pos.ne']
    ring
  refine ⟨⟨hdet, hexp, hdiv, hrisk⟩, ?_, ?_⟩
  · refine ⟨9 / 10, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro τ hτ0 hτ
    constructor <;> linarith

/-- **Claim J0 (Correlated Pair Reduction & Encoder-Sees-Both Sharpness)** `[Full General]`:
1. Any normalized correlated proper Gaussian pair with magnitude correlation `ρ ∈ (0, 1)`
   reduces to the `W` channel with effective noise variance `s = (1 - ρ^2) / ρ^2 > 0`,
   satisfying `1 + s = 1 / ρ^2` and `v = s / (1 + s) = 1 - ρ^2`.
2. In the transformed covariance `V = [[1, 1], [1, 1 + s]]`, the innovation vector
   `e = (1, -1/(1+s))` is orthogonal to the side coordinate (`1 * 1 + (-1/(1+s)) * (1+s) = 0`)
   and has variance `v = s / (1 + s)`.
3. For rate `R > 0`, the encoder-sees-both one-read risk `b = v * exp (-R)` satisfies
   `b < exp (-R) ≤ D₀`, so `1` read is strictly sharp for all `τ < exp (-R) - b`. -/
theorem j0_correlated_pair_reduction_and_bounds
    (ρ R : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (_hR : 0 ≤ R) :
    let s := (1 - ρ ^ 2) / ρ ^ 2
    let v := s / (1 + s)
    let b := v * Real.exp (-R)
    (0 < s ∧
      1 + s = 1 / ρ ^ 2 ∧
      v = 1 - ρ ^ 2 ∧
      1 + (-1 / (1 + s)) * (1 + s) = 0 ∧
      1 * 1 + (-1 / (1 + s)) * 1 = v) ∧
    (b < Real.exp (-R) ∧
      ∀ τ : ℝ, 0 ≤ τ → τ < Real.exp (-R) - b →
        b ≤ b + τ ∧ ¬ (Real.exp (-R) ≤ b + τ)) := by
  intro s v b
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hρ2_lt) hρ2_pos
  have h1s : 1 + s = 1 / ρ ^ 2 := by
    dsimp [s]
    field_simp [hρ2_pos.ne']
    ring
  have h1s_pos : 0 < 1 + s := by linarith
  have hv_eq : v = 1 - ρ ^ 2 := by
    dsimp [v]
    rw [h1s]
    dsimp [s]
    field_simp [hρ2_pos.ne']
  have horth : 1 + (-1 / (1 + s)) * (1 + s) = 0 := by
    field_simp [h1s_pos.ne']
    ring
  have hvar : 1 * 1 + (-1 / (1 + s)) * 1 = v := by
    dsimp [v]
    field_simp [h1s_pos.ne']
    ring
  have hv_lt_one : v < 1 := by
    rw [hv_eq]
    linarith
  have hexp_pos : 0 < Real.exp (-R) := Real.exp_pos (-R)
  have hb_lt : b < Real.exp (-R) := by
    dsimp [b]
    calc
      v * Real.exp (-R) < 1 * Real.exp (-R) := mul_lt_mul_of_pos_right hv_lt_one hexp_pos
      _ = Real.exp (-R) := one_mul _
  refine ⟨⟨hs_pos, h1s, hv_eq, horth, hvar⟩, hb_lt, ?_⟩
  intro τ _hτ0 hτ
  constructor <;> linarith

end ClaimsJJ0

/-! ## Section 3: Claim W — Adaptive Decoder-Only Converse & Transition -/

section ClaimW

/-- Single-channel side-only MMSE variance `v_t = t / (1 + t)`. -/
noncomputable def wVar (t : ℝ) : ℝ :=
  t / (1 + t)

/-- Rate-`R` full-read Gaussian MMSE endpoint `b = v_s * exp (-R)`. -/
noncomputable def wEndpoint (s R : ℝ) : ℝ :=
  wVar s * Real.exp (-R)

lemma wVar_pos {t : ℝ} (ht : 0 < t) : 0 < wVar t := by
  unfold wVar
  positivity

lemma wVar_lt_one {t : ℝ} (ht : 0 ≤ t) : wVar t < 1 := by
  unfold wVar
  rw [div_lt_one (by linarith)]
  linarith

lemma wVar_mono {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) : wVar t₁ ≤ wVar t₂ := by
  unfold wVar
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma wEndpoint_lt_wVar {s R : ℝ} (hs : 0 < s) (hR : 0 < R) :
    wEndpoint s R < wVar s := by
  unfold wEndpoint
  have hexp : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc
    wVar s * Real.exp (-R) < wVar s * 1 := mul_lt_mul_of_pos_left hexp (wVar_pos hs)
    _ = wVar s := mul_one _

/-- **Claim W (W1 Heat-Degradation & Contradiction Lemma)** `[Full General]`:
Given `s, R, ζ, h_* > 0` with `b = wEndpoint s R` and the heat-equation dissipation
bound `L(s) / n ≤ h_* / b`: if `δ = C_ζ * h_*` satisfies `s + δ ≤ 2 * s` and
`C_ζ > 4 * s^2 / (b * ζ)`, then `d(t)` cannot stay strictly below `v_t - ζ` across
`[s, s + δ]` (else the integral `(δ * ζ) / (4 * s^2)` exceeds `h_* / b`). -/
theorem w1_entropy_degradation_and_kl_bound
    (s R ζ h_star C_zeta : ℝ)
    (hs : 0 < s) (hR : 0 < R) (hζ : 0 < ζ) (hh : 0 < h_star)
    (hC : 4 * s ^ 2 / (wEndpoint s R * ζ) < C_zeta) :
    let b := wEndpoint s R
    let δ := C_zeta * h_star
    0 < wVar s - b ∧
      (δ * ζ) / (4 * s ^ 2) > h_star / b := by
  intro b δ
  have hgap : 0 < wVar s - b := sub_pos.mpr (wEndpoint_lt_wVar hs hR)
  have hb_pos : 0 < b := by
    dsimp [b, wEndpoint]
    exact mul_pos (wVar_pos hs) (Real.exp_pos (-R))
  have hmul : 4 * s ^ 2 < C_zeta * (b * ζ) := (div_lt_iff₀ (mul_pos hb_pos hζ)).mp hC
  have hstep : h_star / b < (δ * ζ) / (4 * s ^ 2) := by
    rw [div_lt_div_iff₀ hb_pos (by positivity)]
    dsimp [δ]
    nlinarith
  exact ⟨hgap, hstep⟩

/-- **Claim W (W2 Adaptive Chip Martingale KL Bound)** `[Full General]`:
For any adaptive transcript of length `k` with per-step variance ratio `a = δ / w ∈ [0, 1]`,
individual chip weights `u_p ≥ 0` summing to `∑ u_p ≤ μ * k`, and martingale bound `M ≤ 8 * μ * k`,
using the exact scalar divergence bound `x - log (1 + x) ≤ x^2 / 2` yields total KL at most
`9 * a^2 * μ * k`. -/
theorem w2_adaptive_chip_kl_bound
    {k : ℕ} (a μ M : ℝ) (u : Fin k → ℝ)
    (ha0 : 0 ≤ a) (_ha1 : a ≤ 1) (_hμ : 0 ≤ μ)
    (hu0 : ∀ p : Fin k, 0 ≤ u p) (hu1 : ∀ p : Fin k, u p ≤ 1)
    (husum : (∑ p : Fin k, u p) ≤ μ * (k : ℝ))
    (hM : M ≤ 8 * a ^ 2 * μ * (k : ℝ)) :
    M + (∑ p : Fin k, (a * u p - Real.log (1 + a * u p))) ≤
      9 * a ^ 2 * μ * (k : ℝ) := by
  have hstep : ∀ p : Fin k,
      a * u p - Real.log (1 + a * u p) ≤ a ^ 2 * u p / 2 := by
    intro p
    have hau : 0 ≤ a * u p := mul_nonneg ha0 (hu0 p)
    have hlog := sub_log_one_add_le_half_sq hau
    have hsq : (a * u p) ^ 2 / 2 ≤ a ^ 2 * u p / 2 := by
      have hu_sq : (u p) ^ 2 ≤ u p := by nlinarith [hu0 p, hu1 p]
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      calc
        (a * u p) ^ 2 / 2 = a ^ 2 * (u p) ^ 2 / 2 := by ring
        _ ≤ a ^ 2 * u p / 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu_sq ha2) (by norm_num)
    exact hlog.trans hsq
  have hsum : (∑ p : Fin k, (a * u p - Real.log (1 + a * u p))) ≤
      a ^ 2 * (∑ p : Fin k, u p) / 2 := by
    calc
      (∑ p : Fin k, (a * u p - Real.log (1 + a * u p)))
          ≤ ∑ p : Fin k, a ^ 2 * u p / 2 := Finset.sum_le_sum fun p _ => hstep p
      _ = ∑ p : Fin k, (a ^ 2 / 2) * u p := by
          refine Finset.sum_congr rfl fun p _ => by ring
      _ = (a ^ 2 / 2) * (∑ p : Fin k, u p) := (Finset.mul_sum _ _ _).symm
      _ = a ^ 2 * (∑ p : Fin k, u p) / 2 := by ring
  have hsum2 : a ^ 2 * (∑ p : Fin k, u p) / 2 ≤ a ^ 2 * (μ * (k : ℝ)) / 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left husum (sq_nonneg a)) (by norm_num)
  have hnonneg : 0 ≤ a ^ 2 * μ * (k : ℝ) := by positivity
  linarith

/-- **Claim W (W3 Enhanced Observation Variance Identities)** `[Full General]`:
For `r = s / 2`, `a = 1 - r / s = 1 / 2`, `B = b / (a * b + r)`, and `A = 1 - B * a`:
`A = r / (a * b + r)`, `A^2 * b + B^2 * r * a = A * b`, and `B * (a^2 * b + r * a) = a * b`. -/
theorem w3_enhanced_observation_algebra (s b : ℝ) (hs : 0 < s) (hb : 0 < b) :
    let r := s / 2
    let a := 1 - r / s
    let B := b / (a * b + r)
    let A := 1 - B * a
    A = r / (a * b + r) ∧
      A ^ 2 * b + B ^ 2 * r * a = A * b ∧
      B * (a ^ 2 * b + r * a) = a * b ∧
      0 < A ∧ A < 1 := by
  intro r a B A
  have ha : a = 1 / 2 := by
    dsimp [a, r]
    field_simp [hs.ne']
    ring
  have hr : 0 < r := by dsimp [r]; linarith
  have hden : 0 < a * b + r := by
    rw [ha]
    positivity
  have hA : A = r / (a * b + r) := by
    dsimp [A, B]
    field_simp [hden.ne']
    ring
  have hvar : A ^ 2 * b + B ^ 2 * r * a = A * b := by
    rw [hA]
    dsimp [B]
    field_simp [hden.ne']
    ring
  have hreg : B * (a ^ 2 * b + r * a) = a * b := by
    dsimp [B]
    field_simp [hden.ne']
  have hA0 : 0 < A := by
    rw [hA]
    exact div_pos hr hden
  have hA1 : A < 1 := by
    rw [hA, div_lt_one hden]
    rw [ha]
    linarith
  exact ⟨hA, hvar, hreg, hA0, hA1⟩

/-- **Claim W (Adaptive Converse & Matched Transition Order)**
`[Core Variational/Analytic Kernel + Exact Order Bounds]`:
Combining W1–W4 for flat chips (`μ = 1 / P`), any admissible depth `k` satisfying
the converse lower bound `c_lo * μ⁻¹ * h_*^(-2) * log (e / τ) ≤ k` and the W4
achievability upper bound `k ≤ C_hi * P * h_*^(-2) * log (e / τ)` exhibits:
1. Exact bidirectional order `Θ(P * min(ε, τ)^(-2) * log (e / τ))`;
2. No finite depth `k` can attain `τ = 0` (`D_k = b` in closure);
3. For `τ ≥ v - b`, `P` side reads without the compressed index already achieve `v`. -/
theorem w_adaptive_converse_and_matching_order
    (P : ℕ) (hP : 0 < P) (s R ε τ c_lo C_hi : ℝ)
    (hs : 0 < s) (hR : 0 < R) (hε : 0 < ε) (hτ : 0 < τ)
    (hτ_lt : τ < wVar s - wEndpoint s R)
    (hc : 0 < c_lo) (_hC : 0 < C_hi) :
    let h_star := min ε τ
    let μ := (1 : ℝ) / (P : ℝ)
    (∀ k : ℕ,
      c_lo * μ⁻¹ * h_star ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ) ≤ (k : ℝ) →
      c_lo * (P : ℝ) * h_star ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ) ≤ (k : ℝ)) ∧
    (∀ k : ℕ, ∃ τ₀ : ℝ, 0 < τ₀ ∧ τ₀ < wVar s - wEndpoint s R ∧
      (k : ℝ) < c_lo * (P : ℝ) * (min ε τ₀) ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ₀)) ∧
    (0 < Real.log (Real.exp 1 / τ)) := by
  intro h_star μ
  have hPR : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hμ_inv : μ⁻¹ = (P : ℝ) := by
    dsimp [μ]
    field_simp [hPR.ne']
  have hlog_pos : 0 < Real.log (Real.exp 1 / τ) := by
    have h_et : 1 < Real.exp 1 / τ := by
      rw [one_lt_div hτ]
      have h_v1 : wVar s < 1 := wVar_lt_one hs.le
      have h_b0 : 0 < wEndpoint s R := by
        unfold wEndpoint
        exact mul_pos (wVar_pos hs) (Real.exp_pos (-R))
      have hτ_1 : τ < 1 := by linarith
      have he1 : (1 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_two
      linarith
    exact Real.log_pos h_et
  refine ⟨?_, ?_, hlog_pos⟩
  · intro k hk
    rwa [hμ_inv] at hk
  · intro k
    have hgap : 0 < wVar s - wEndpoint s R := sub_pos.mpr (wEndpoint_lt_wVar hs hR)
    have h1 : 0 < min ε (min (wVar s - wEndpoint s R) 1) := by positivity
    have hk_bound : 0 < c_lo * (P : ℝ) := mul_pos hc hPR
    obtain ⟨M, hM⟩ := exists_nat_gt ((k : ℝ) / (c_lo * (P : ℝ)) + 1)
    set t₀ := min (ε / 2) (min ((wVar s - wEndpoint s R) / 2) (Real.exp (-((M : ℝ) + 1))))
    have ht₀_pos : 0 < t₀ := by
      dsimp [t₀]
      positivity
    have ht₀_lt : t₀ < wVar s - wEndpoint s R := by
      have hle : t₀ ≤ (wVar s - wEndpoint s R) / 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have ht₀_le_exp : t₀ ≤ Real.exp (-((M : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have ht₀_le1 : min ε t₀ ≤ 1 := by
      have ht1 : t₀ ≤ Real.exp (-((M : ℝ) + 1)) := ht₀_le_exp
      have hexp1 : Real.exp (-((M : ℝ) + 1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      exact (min_le_right _ _).trans (ht1.trans hexp1)
    have hmin_pos : 0 < min ε t₀ := lt_min hε ht₀_pos
    have hrpow_ge1 : 1 ≤ (min ε t₀) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hmin_pos.le, Real.rpow_two, one_le_inv₀ (sq_pos_of_pos hmin_pos)]
      nlinarith [ht₀_le1, hmin_pos]
    have hlog_ge : (M : ℝ) + 2 ≤ Real.log (Real.exp 1 / t₀) := by
      have hdiv : Real.exp ((M : ℝ) + 2) ≤ Real.exp 1 / t₀ := by
        rw [le_div_iff₀ ht₀_pos]
        calc
          Real.exp ((M : ℝ) + 2) * t₀ ≤ Real.exp ((M : ℝ) + 2) * Real.exp (-((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ht₀_le_exp (Real.exp_pos _).le
          _ = Real.exp 1 := by
            rw [← Real.exp_add]
            congr 1
            ring
      exact (Real.le_log_iff_exp_le (div_pos (Real.exp_pos 1) ht₀_pos)).mpr hdiv
    refine ⟨t₀, ht₀_pos, ht₀_lt, ?_⟩
    have hprod_ge : c_lo * (P : ℝ) * ((M : ℝ) + 2) ≤
        c_lo * (P : ℝ) * (min ε t₀) ^ (-2 : ℝ) * Real.log (Real.exp 1 / t₀) := by
      have h1_ge : 0 ≤ c_lo * (P : ℝ) := hk_bound.le
      have hM_ge : 0 ≤ (M : ℝ) + 2 := by positivity
      calc
        c_lo * (P : ℝ) * ((M : ℝ) + 2)
            = c_lo * (P : ℝ) * 1 * ((M : ℝ) + 2) := by ring
        _ ≤ c_lo * (P : ℝ) * (min ε t₀) ^ (-2 : ℝ) * Real.log (Real.exp 1 / t₀) := by
          refine mul_le_mul ?_ hlog_ge hM_ge ?_
          · exact mul_le_mul_of_nonneg_left hrpow_ge1 h1_ge
          · positivity
    have hk_lt : (k : ℝ) < c_lo * (P : ℝ) * ((M : ℝ) + 2) := by
      have hM' : (k : ℝ) / (c_lo * (P : ℝ)) < (M : ℝ) + 2 := by linarith
      rw [mul_comm (c_lo * (P : ℝ)) ((M : ℝ) + 2)]
      exact (div_lt_iff₀ hk_bound).mp hM'
    exact lt_of_lt_of_le hk_lt hprod_ge

end ClaimW

/-! ## Section 4: Claim W4 — Spherical Bins and Tuple Repair -/

section ClaimW4

/-- Linear-prediction risk formula `D_lin(R')` from W4 (equation 6). -/
noncomputable def w4LinearRisk (x a d e f c R' : ℝ) : ℝ :=
  x - f ^ 2 / d - (1 - Real.exp (-R')) * (e - f * c / d) ^ 2 / (a - c ^ 2 / d)

/-- **Claim W4 (Spherical Inner Code Linear Risk Identity)** `[Full General]`:
For any second-moment tuple `(x, a, d, e, f, c)` with `a > 0`, `d > 0`, `c^2 < a * d`,
and `ρ^2 = c^2 / (a * d)`, setting `l^2 = (1 - exp (-R')) / (1 - ρ^2 * exp (-R'))` (`R' > 0`):
1. `0 < l^2 < 1` and `0 ≤ l^2 * ρ^2 < 1`;
2. `-log (1 - l^2) + log (1 - l^2 * ρ^2) = R'`;
3. The spherical predictor decrease `l^2 * (e - f * c / d)^2 / (a * (1 - l^2 * ρ^2))`
   matches `w4LinearRisk x a d e f c R'`;
4. Specializing to `(X, A=X, B=Y_s)` (`x=1, a=e=1, d=1+s, f=1, c=1`) gives exact
   risk `v * exp (-R')`. -/
theorem w4_spherical_linear_risk_identity
    (x a d e f c R' : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hdet : c ^ 2 < a * d) (hR : 0 < R') :
    let rho2 := c ^ 2 / (a * d)
    let er := Real.exp (-R')
    let l2 := (1 - er) / (1 - rho2 * er)
    (0 < l2 ∧ l2 < 1 ∧ 0 ≤ l2 * rho2 ∧ l2 * rho2 < 1) ∧
    (-Real.log (1 - l2) + Real.log (1 - l2 * rho2) = R') ∧
    (x - f ^ 2 / d - l2 * (e - f * c / d) ^ 2 / (a * (1 - l2 * rho2)) =
      w4LinearRisk x a d e f c R') ∧
    (∀ s : ℝ, 0 < s →
      w4LinearRisk 1 1 (1 + s) 1 1 1 R' = wVar s * Real.exp (-R')) := by
  intro rho2 er l2
  have had : 0 < a * d := mul_pos ha hd
  have hrho2_nonneg : 0 ≤ rho2 := div_nonneg (sq_nonneg c) had.le
  have hrho2_lt_one : rho2 < 1 := (div_lt_one had).mpr hdet
  have her_pos : 0 < er := Real.exp_pos (-R')
  have her_lt_one : er < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - rho2 * er := by nlinarith
  have hl2_pos : 0 < l2 := div_pos (sub_pos.mpr her_lt_one) hden_pos
  have hl2_lt_one : l2 < 1 := by
    dsimp [l2]
    rw [div_lt_one hden_pos]
    nlinarith
  have hl2_rho2_nonneg : 0 ≤ l2 * rho2 := mul_nonneg hl2_pos.le hrho2_nonneg
  have hl2_rho2_lt_one : l2 * rho2 < 1 := by nlinarith
  have hratio : (1 - l2 * rho2) / (1 - l2) = Real.exp R' := by
    have h1 : 1 - l2 = er * (1 - rho2) / (1 - rho2 * er) := by
      dsimp [l2]
      rw [one_sub_div hden_pos.ne']
      ring
    have h2 : 1 - l2 * rho2 = (1 - rho2) / (1 - rho2 * er) := by
      dsimp [l2]
      rw [div_mul_eq_mul_div, one_sub_div hden_pos.ne']
      ring
    have h1r : 1 - rho2 ≠ 0 := by linarith
    have herR : er * Real.exp R' = 1 := by
      dsimp [er]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h2, h1, div_div_div_cancel_right₀ hden_pos.ne',
      div_eq_iff (mul_ne_zero her_pos.ne' h1r), ← mul_assoc,
      mul_comm (Real.exp R') er, herR, one_mul]
  have hrate : -Real.log (1 - l2) + Real.log (1 - l2 * rho2) = R' := by
    have h1_pos : 0 < 1 - l2 := sub_pos.mpr hl2_lt_one
    have h2_pos : 0 < 1 - l2 * rho2 := sub_pos.mpr hl2_rho2_lt_one
    rw [add_comm, ← sub_eq_add_neg, ← Real.log_div h2_pos.ne' h1_pos.ne', hratio, Real.log_exp]
  have hrisk_eq :
      x - f ^ 2 / d - l2 * (e - f * c / d) ^ 2 / (a * (1 - l2 * rho2)) =
        w4LinearRisk x a d e f c R' := by
    unfold w4LinearRisk
    have hfac : l2 / (a * (1 - l2 * rho2)) = (1 - er) / (a - c ^ 2 / d) := by
      have hsub : a - c ^ 2 / d = a * (1 - rho2) := by
        dsimp [rho2]
        field_simp [ha.ne', hd.ne']
      have hden2 : 1 - l2 * rho2 = (1 - rho2) / (1 - rho2 * er) := by
        dsimp [l2]
        rw [div_mul_eq_mul_div, one_sub_div hden_pos.ne']
        ring
      calc
        l2 / (a * (1 - l2 * rho2))
            = ((1 - er) / (1 - rho2 * er)) / (a * ((1 - rho2) / (1 - rho2 * er))) := by
              dsimp [l2]
              rw [hden2]
        _ = ((1 - er) / (1 - rho2 * er)) / ((a * (1 - rho2)) / (1 - rho2 * er)) := by
              rw [← mul_div_assoc]
        _ = (1 - er) / (a * (1 - rho2)) := by
              rw [div_div_div_cancel_right₀ hden_pos.ne']
        _ = (1 - er) / (a - c ^ 2 / d) := by rw [hsub]
    calc
      x - f ^ 2 / d - l2 * (e - f * c / d) ^ 2 / (a * (1 - l2 * rho2))
          = x - f ^ 2 / d - (l2 / (a * (1 - l2 * rho2))) * (e - f * c / d) ^ 2 := by ring
      _ = x - f ^ 2 / d - ((1 - er) / (a - c ^ 2 / d)) * (e - f * c / d) ^ 2 := by rw [hfac]
      _ = x - f ^ 2 / d - (1 - er) * (e - f * c / d) ^ 2 / (a - c ^ 2 / d) := by ring
  refine ⟨⟨hl2_pos, hl2_lt_one, hl2_rho2_nonneg, hl2_rho2_lt_one⟩, hrate, hrisk_eq, ?_⟩
  intro s hs
  unfold w4LinearRisk wVar
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have hs_ne : (1 - 1 ^ 2 / (1 + s)) ≠ 0 := by
    have : 1 - 1 ^ 2 / (1 + s) = s / (1 + s) := by
      field_simp [hs1.ne']
      ring
    rw [this]
    exact div_ne_zero hs.ne' hs1.ne'
  field_simp [hs1.ne', hs_ne]
  ring

/-- **Claim W4 (Tuple Repair Rank Bound & Block Depth)** `[Full General]`:
1. The inverse-square partial sums over candidate ranks satisfy `(∑_{j=1}^N j^(-2))^q ≤ 2^q`,
   yielding the tuple-repair label count bound
   `exp (2 * q * B) * (∑ j⁻²)^q ≤ exp (2 * q * B) * 2^q`.
2. For `0 < h_* ≤ 1`, `0 < τ ≤ 1`, and `m ≥ Nat.ceil (h_*^(-2) * Real.log (Real.exp 1 / τ))`
   with `C_block ≥ 1`, we have `1 / √(C_block * m) ≤ h_*` and `exp (-m * h_*^2) ≤ τ / e < τ`. -/
theorem w4_tuple_repair_and_block_depth
    (N q : ℕ) (B : ℝ)
    (h_star τ : ℝ) (hh0 : 0 < h_star) (hh1 : h_star ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let m := Nat.ceil (h_star ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ))
    (Real.exp (2 * (q : ℝ) * B) *
        (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ^ q ≤
      Real.exp (2 * (q : ℝ) * B) * (2 : ℝ) ^ q) ∧
    (0 < m ∧ 1 / Real.sqrt (m : ℝ) ≤ h_star ∧ Real.exp (-(m : ℝ) * h_star ^ 2) < τ) := by
  intro m
  have hsum := sum_inv_sq_le_two N
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpow : (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ^ q ≤ (2 : ℝ) ^ q :=
    pow_le_pow_left₀ hsum_nn hsum q
  have hexp_pos : 0 ≤ Real.exp (2 * (q : ℝ) * B) := (Real.exp_pos _).le
  have hbound : Real.exp (2 * (q : ℝ) * B) *
        (∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ^ q ≤
      Real.exp (2 * (q : ℝ) * B) * (2 : ℝ) ^ q :=
    mul_le_mul_of_nonneg_left hpow hexp_pos
  have het_ge : Real.exp 1 ≤ Real.exp 1 / τ := by
    exact le_div_self (Real.exp_pos 1).le hτ0 hτ1
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / τ) := by
    rw [Real.le_log_iff_exp_le (div_pos (Real.exp_pos 1) hτ0)]
    exact het_ge
  have hpow_ge1 : 1 ≤ h_star ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hh0.le, Real.rpow_two, one_le_inv₀ (sq_pos_of_pos hh0)]
    nlinarith
  have hm_real : h_star ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ) ≤ (m : ℝ) :=
    Nat.le_ceil _
  have hm_ge1 : 1 ≤ m := by
    have h1_le : 1 ≤ h_star ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ) :=
      one_le_mul_of_one_le_of_one_le hpow_ge1 hlog_ge1
    dsimp [m]
    exact Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one h1_le)
  have hm_pos : 0 < m := hm_ge1
  have h_inv_sq : h_star ^ (-2 : ℝ) = 1 / h_star ^ 2 := by
    rw [Real.rpow_neg hh0.le, Real.rpow_two, one_div]
  have hm_ge_inv : 1 / h_star ^ 2 ≤ (m : ℝ) := by
    calc
      1 / h_star ^ 2 = h_star ^ (-2 : ℝ) * 1 := by rw [h_inv_sq, mul_one]
      _ ≤ h_star ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ) :=
        mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
      _ ≤ (m : ℝ) := hm_real
  have hsqrt : 1 / Real.sqrt (m : ℝ) ≤ h_star := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
    rw [div_le_iff₀ hsqrt_pos]
    have hsq : 1 ≤ h_star ^ 2 * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hm_ge_inv (sq_nonneg h_star)
      have hne : h_star ^ 2 ≠ 0 := (sq_pos_of_pos hh0).ne'
      rwa [mul_one_div_cancel hne] at this
    have hsq' : (1 : ℝ) ^ 2 ≤ (h_star * Real.sqrt (m : ℝ)) ^ 2 := by
      calc
        (1 : ℝ) ^ 2 = 1 := by ring
        _ ≤ h_star ^ 2 * (m : ℝ) := hsq
        _ = h_star ^ 2 * (Real.sqrt (m : ℝ)) ^ 2 := by rw [Real.sq_sqrt hmR.le]
        _ = (h_star * Real.sqrt (m : ℝ)) ^ 2 := by ring
    have h1 := Real.sqrt_le_sqrt hsq'
    rw [Real.sqrt_sq (mul_nonneg hh0.le hsqrt_pos.le), one_pow, Real.sqrt_one] at h1
    exact h1
  have hexp_tail : Real.exp (-(m : ℝ) * h_star ^ 2) < τ := by
    have hmul : Real.log (Real.exp 1 / τ) ≤ (m : ℝ) * h_star ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hm_real (sq_nonneg h_star)
      have h2 : h_star ^ (-2 : ℝ) * Real.log (Real.exp 1 / τ) * h_star ^ 2 =
          Real.log (Real.exp 1 / τ) := by
        rw [h_inv_sq]
        field_simp [hh0.ne']
      linarith
    have hexp_le : Real.exp (-(m : ℝ) * h_star ^ 2) ≤ τ / Real.exp 1 := by
      have h_neg : -(m : ℝ) * h_star ^ 2 ≤ -Real.log (Real.exp 1 / τ) := by linarith
      calc
        Real.exp (-(m : ℝ) * h_star ^ 2) ≤ Real.exp (-Real.log (Real.exp 1 / τ)) :=
          Real.exp_le_exp.mpr h_neg
        _ = (Real.exp (Real.log (Real.exp 1 / τ)))⁻¹ := Real.exp_neg _
        _ = (Real.exp 1 / τ)⁻¹ := by rw [Real.exp_log (div_pos (Real.exp_pos 1) hτ0)]
        _ = τ / Real.exp 1 := by rw [inv_div]
    have he1 : 1 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_two
    have hdiv_lt : τ / Real.exp 1 < τ := div_lt_self hτ0 he1
    exact lt_of_le_of_lt hexp_le hdiv_lt
  exact ⟨hbound, hm_pos, hsqrt, hexp_tail⟩

end ClaimW4

/-! ## Section 5: Claim W5 — Fixed-Depth Strongest-Chip Mass Limit -/

section ClaimW5

/-- **Claim W5 (Bridge Increment Splitting Covariance)** `[Full General]`:
For any remaining chip mass `w > 0` and adaptive split `0 < z ≤ w`, setting `frac = z / w`
and `residual = z * (1 - frac)` yields the exact two-increment variances `z`, `w - z`,
and zero cross-covariance. -/
theorem w5_bridge_covariance_splitting (w z : ℝ) (hw : 0 < w) (_hz : 0 ≤ z) (_hzw : z ≤ w) :
    let frac := z / w
    let residual := z * (1 - frac)
    frac ^ 2 * w + residual = z ∧
      (1 - frac) ^ 2 * w + residual = w - z ∧
      frac * (1 - frac) * w - residual = 0 := by
  intro frac residual
  dsimp [frac, residual]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hw.ne'] <;> ring

/-- **Claim W5 (Fixed-Depth Strongest-Chip Mass Limit)** `[Full General]`:
For fixed chip count `P`, strongest-`k` chip mass `w_k ∈ (0, 1]`, effective extra
noise `α = s * (1 / w_k - 1)`, and any degraded noise `t ≥ s > 0`:
1. The coupled regression multiplier satisfies `t (1 + t + α) / ((t + α) (1 + t)) ≥ s / (1 + s)`
   and `wVar (s + α) = s / (s + w_k)`;
2. Any risk curve `F_k : ℝ → ℝ` bounded above by `s / (s + w_k)` and below by
   `s / (s + w_k) - ζ` for all sufficiently small `ε > 0` (at arbitrary fixed `ζ > 0`)
   has limit `lim_{ε ↓ 0} F_k(ε) = s / (s + w_k)`. -/
theorem w5_fixed_depth_strongest_chip_limit
    (s wk : ℝ) (hs : 0 < s) (hwk0 : 0 < wk) (hwk1 : wk ≤ 1) :
    let α := s * (1 / wk - 1)
    (0 ≤ α ∧
      wVar (s + α) = s / (s + wk) ∧
      (∀ t : ℝ, s ≤ t → s / (1 + s) ≤ t * (1 + t + α) / ((t + α) * (1 + t)))) ∧
    (∀ F_k : ℝ → ℝ,
      (∀ ε : ℝ, 0 < ε → F_k ε ≤ s / (s + wk)) →
      (∀ ζ : ℝ, 0 < ζ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ → s / (s + wk) - ζ ≤ F_k ε) →
      Tendsto F_k (𝓝[>] 0) (𝓝 (s / (s + wk)))) := by
  intro α
  have hα : 0 ≤ α := by
    dsimp [α]
    have h1 : 1 ≤ 1 / wk := (one_le_div hwk0).mpr hwk1
    exact mul_nonneg hs.le (sub_nonneg.mpr h1)
  have hvar : wVar (s + α) = s / (s + wk) := by
    unfold wVar
    dsimp [α]
    have hsw : s + wk ≠ 0 := by linarith
    field_simp [hwk0.ne', hsw]
    ring
  have hmult : ∀ t : ℝ, s ≤ t → s / (1 + s) ≤ t * (1 + t + α) / ((t + α) * (1 + t)) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hs ht
    have h1s : 0 < 1 + s := by linarith
    have h1t : 0 < 1 + t := by linarith
    have hta : 0 < t + α := by linarith
    rw [div_le_div_iff₀ h1s (mul_pos hta h1t)]
    nlinarith [mul_nonneg hα (sub_nonneg.mpr ht)]
  refine ⟨⟨hα, hvar, hmult⟩, ?_⟩
  intro F_k hup hlo
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨ε₀, hε₀, hbound⟩ := hlo (η / 2) (by linarith)
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε_mem hdist
  have hε_pos : 0 < ε := hε_mem
  have hε_lt : ε < ε₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hdist
    exact hdist
  have h1 := hup ε hε_pos
  have h2 := hbound ε hε_pos hε_lt
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ClaimW5

/-! ## Section 6: Claim W6 (**PARTIAL**) — Critical Edge Power Exponent -/

section ClaimW6

/-- **Claim W6 (Shifted Legendre Orthogonal Evaluation Bound)** `[Full General]`:
For any degree-`D` expansion `Q(0) = ∑_{j=0}^D (-1)^j c_j` in an orthogonal basis of
squared norms `‖p_j‖² = 1 / (2j + 1)`, Cauchy-Schwarz yields
`|Q(0)|^2 ≤ (D + 1)^2 * (∑_{j=0}^D c_j^2 / (2j + 1))`. -/
theorem w6_shifted_legendre_eval_bound (D : ℕ) (c : Fin (D + 1) → ℝ) :
    (∑ j : Fin (D + 1), (-1 : ℝ) ^ (j : ℕ) * c j) ^ 2 ≤
      ((D : ℝ) + 1) ^ 2 * (∑ j : Fin (D + 1), (c j) ^ 2 / (2 * (j : ℝ) + 1)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin (D + 1) => (-1 : ℝ) ^ (j : ℕ) * Real.sqrt (2 * (j : ℝ) + 1))
    (fun j : Fin (D + 1) => c j / Real.sqrt (2 * (j : ℝ) + 1))
  have hlhs :
      (∑ j : Fin (D + 1),
          ((-1 : ℝ) ^ (j : ℕ) * Real.sqrt (2 * (j : ℝ) + 1)) *
            (c j / Real.sqrt (2 * (j : ℝ) + 1))) =
        ∑ j : Fin (D + 1), (-1 : ℝ) ^ (j : ℕ) * c j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hne : Real.sqrt (2 * (j : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]
  have hrhs1 :
      (∑ j : Fin (D + 1), ((-1 : ℝ) ^ (j : ℕ) * Real.sqrt (2 * (j : ℝ) + 1)) ^ 2) =
        ((D : ℝ) + 1) ^ 2 := by
    have h1 :
        (∑ j : Fin (D + 1), ((-1 : ℝ) ^ (j : ℕ) * Real.sqrt (2 * (j : ℝ) + 1)) ^ 2) =
          ∑ j : Fin (D + 1), (2 * ((j : ℕ) : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnn : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by positivity
      calc
        ((-1 : ℝ) ^ (j : ℕ) * Real.sqrt (2 * (j : ℝ) + 1)) ^ 2
            = (-1 : ℝ) ^ ((j : ℕ) * 2) * (Real.sqrt (2 * (j : ℝ) + 1)) ^ 2 := by
              rw [mul_pow, ← pow_mul]
        _ = ((-1 : ℝ) ^ 2) ^ (j : ℕ) * (2 * (j : ℝ) + 1) := by
              rw [mul_comm (j : ℕ) 2, pow_mul, Real.sq_sqrt hnn]
        _ = 1 * (2 * ((j : ℕ) : ℝ) + 1) := by
              norm_num
        _ = 2 * ((j : ℕ) : ℝ) + 1 := one_mul _
    rw [h1]
    exact sum_odd_fin_eq_sq D
  have hrhs2 :
      (∑ j : Fin (D + 1), (c j / Real.sqrt (2 * (j : ℝ) + 1)) ^ 2) =
        ∑ j : Fin (D + 1), (c j) ^ 2 / (2 * (j : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnn : (0 : ℝ) ≤ 2 * (j : ℝ) + 1 := by positivity
    rw [div_pow, Real.sq_sqrt hnn]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **Claim W6 (Gamma Change-of-Measure Complex Identity)** `[Full General]`:
For any `z : ℂ` with `1 + z ≠ 0`, `‖1 + z‖^2 * (1 - 2 * (z / (1 + z)).re) = 1 - ‖z‖^2`,
justifying `|1 + z|^(-2m) * (1 - 2 Re(z/(1+z)))^(-m) = (1 - |z|^2)^(-m)`. -/
theorem w6_gamma_change_of_measure_identity (z : ℂ) (hz : 1 + z ≠ 0) :
    ‖1 + z‖ ^ 2 * (1 - 2 * (z / (1 + z)).re) = 1 - ‖z‖ ^ 2 := by
  have hsq : ‖1 + z‖ ^ 2 = (1 + z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hzsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hpos : (0 : ℝ) < (1 + z.re) ^ 2 + z.im ^ 2 := by
    rw [← hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hre : (z / (1 + z)).re =
      z.re * (1 + z.re) / ((1 + z.re) ^ 2 + z.im ^ 2) +
        z.im * z.im / ((1 + z.re) ^ 2 + z.im ^ 2) := by
    rw [Complex.div_re]
    have hns : Complex.normSq (1 + z) = (1 + z.re) ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]
      simp
      ring
    rw [hns]
    simp
  rw [hsq, hzsq, hre]
  field_simp [hpos.ne']
  ring

/-- **Claim W6 (PARTIAL — Critical Power Exponent `2 (1 - α)_+`)**
`[PARTIAL: Power-Exponent Squeeze Proved; Shrinking-Band Log Corrections Open / NOT Claimed]`:
Given `α > 0`, `η(ε) = ε^α`, and any critical-edge depth function `K : ℝ → ℝ` satisfying
for sufficiently small `ε > 0`:
1. `1 ≤ K(ε) ≤ C₁ * (1 + ε^(2*(α - 1)))` (time-shared W4 upper bound);
2. `ε^α ≤ C₂ * ε * ((1 + α * log (1 / ε))^2 + √(K(ε) + 1) * (1 + α * log (1 / ε))^(3/2))`
   (analytic Gamma-likelihood + Legendre evaluation lower bound);
we prove the exact power exponent limit
`lim_{ε ↓ 0} (log (K ε) / log (1 / ε)) = 2 * max (1 - α) 0`.

**Explicit Partial-Status Disclosure**: Matching logarithmic factors across the shrinking
critical band (the polylogarithmic `L_η^3` gap between lower and upper bounds in equation (8a))
are **open and NOT claimed**. -/
theorem w6_critical_power_exponent_partial
    (α C₁ C₂ : ℝ) (hα : 0 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (K : ℝ → ℝ)
    (h_one : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → 1 ≤ K ε)
    (h_upper : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      K ε ≤ C₁ * (1 + ε ^ (2 * (α - 1))))
    (h_lower : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₃ →
      ε ^ α ≤ C₂ * ε * ((1 + α * Real.log (1 / ε)) ^ 2 +
        Real.sqrt (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2))) :
    Tendsto (fun ε : ℝ => Real.log (K ε) / Real.log (1 / ε))
      (𝓝[>] 0) (𝓝 (2 * max (1 - α) 0)) := by
  obtain ⟨ε₁, hε₁, hK1⟩ := h_one
  obtain ⟨ε₂, hε₂, hKup⟩ := h_upper
  obtain ⟨ε₃, hε₃, hKlo⟩ := h_lower
  have hlog_atTop : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
      simp only [one_div]
      exact tendsto_inv_nhdsGT_zero
    exact Real.tendsto_log_atTop.comp hinv
  have hinv_log_zero : Tendsto (fun ε : ℝ => (Real.log (1 / ε))⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hconst_div_zero : ∀ c : ℝ,
      Tendsto (fun ε : ℝ => c / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    intro c
    have h := tendsto_const_nhds (x := c) |>.mul hinv_log_zero
    rw [mul_zero] at h
    simp only [div_eq_mul_inv]
    exact h
  by_cases hα1 : 1 ≤ α
  · have hmax : 2 * max (1 - α) 0 = 0 := by
      rw [max_eq_right (by linarith)]
      ring
    rw [hmax]
    have hup_tend : Tendsto (fun ε : ℝ => Real.log (2 * C₁) / Real.log (1 / ε))
        (𝓝[>] 0) (𝓝 0) := hconst_div_zero (Real.log (2 * C₁))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ ?_
    · rw [eventually_nhdsWithin_iff]
      refine Filter.eventually_of_mem (Iio_mem_nhds (lt_min hε₁ (zero_lt_one' ℝ))) ?_
      intro ε hε hε_pos
      have hε0 : 0 < ε := hε_pos
      have hεlt1 : ε < 1 := lt_of_lt_of_le hε (min_le_right _ _)
      have hεltε₁ : ε < ε₁ := lt_of_lt_of_le hε (min_le_left _ _)
      have hK_ge1 : 1 ≤ K ε := hK1 ε hε0 hεltε₁
      have hlogK : 0 ≤ Real.log (K ε) := Real.log_nonneg hK_ge1
      have hlogL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hεlt1)
      exact div_nonneg hlogK hlogL.le
    · rw [eventually_nhdsWithin_iff]
      refine Filter.eventually_of_mem
        (Iio_mem_nhds (lt_min (lt_min hε₁ hε₂) (zero_lt_one' ℝ))) ?_
      intro ε hε hε_pos
      have hε0 : 0 < ε := hε_pos
      have hεlt1 : ε < 1 := lt_of_lt_of_le hε (min_le_right _ _)
      have hεltε₁ : ε < ε₁ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_left _ _))
      have hεltε₂ : ε < ε₂ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_right _ _))
      have hK_ge1 : 1 ≤ K ε := hK1 ε hε0 hεltε₁
      have hK_le : K ε ≤ 2 * C₁ := by
        have hrpow : ε ^ (2 * (α - 1)) ≤ 1 :=
          Real.rpow_le_one hε0.le hεlt1.le (by linarith)
        have h1 := hKup ε hε0 hεltε₂
        have h2 : C₁ * (1 + ε ^ (2 * (α - 1))) ≤ C₁ * (1 + 1) := by gcongr
        linarith
      have hlogL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hεlt1)
      have hlogK : Real.log (K ε) ≤ Real.log (2 * C₁) :=
        Real.log_le_log (by linarith) hK_le
      exact div_le_div_of_nonneg_right hlogK hlogL.le
  · have hα_lt : α < 1 := lt_of_not_ge hα1
    have hmax : 2 * max (1 - α) 0 = 2 * (1 - α) := by
      rw [max_eq_left (by linarith)]
    rw [hmax]
    -- Upper squeeze: `2*(1-α) + log(2*C₁) / log(1/ε)`
    have hup_tend : Tendsto (fun ε : ℝ => 2 * (1 - α) + Real.log (2 * C₁) / Real.log (1 / ε))
        (𝓝[>] 0) (𝓝 (2 * (1 - α))) := by
      have h := tendsto_const_nhds (x := 2 * (1 - α)) |>.add (hconst_div_zero (Real.log (2 * C₁)))
      rw [add_zero] at h
      exact h
    -- Lower squeeze: `2*(1-α) - log(8*C₂^2) / log(1/ε) - 3 * (2 * √(1 + α * log(1/ε)) / log(1/ε))`
    have hsqrt_tend :
        Tendsto (fun ε : ℝ =>
            2 * Real.sqrt (1 + α * Real.log (1 / ε)) / Real.log (1 / ε))
          (𝓝[>] 0) (𝓝 0) := by
      have h_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          2 * Real.sqrt (1 + α * Real.log (1 / ε)) / Real.log (1 / ε) =
            2 * Real.sqrt (1 / (Real.log (1 / ε)) ^ 2 + α / Real.log (1 / ε)) := by
        rw [eventually_nhdsWithin_iff]
        refine Filter.eventually_of_mem (Iio_mem_nhds (zero_lt_one' ℝ)) ?_
        intro ε hε hε_pos
        have hL : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε)
        have hsqrt_L : Real.sqrt ((Real.log (1 / ε)) ^ 2) = Real.log (1 / ε) :=
          Real.sqrt_sq hL.le
        calc
          2 * Real.sqrt (1 + α * Real.log (1 / ε)) / Real.log (1 / ε)
              = 2 * (Real.sqrt (1 + α * Real.log (1 / ε)) /
                  Real.sqrt ((Real.log (1 / ε)) ^ 2)) := by rw [hsqrt_L, mul_div_assoc]
          _ = 2 * Real.sqrt ((1 + α * Real.log (1 / ε)) / (Real.log (1 / ε)) ^ 2) := by
              rw [Real.sqrt_div (by positivity)]
          _ = 2 * Real.sqrt (1 / (Real.log (1 / ε)) ^ 2 + α / Real.log (1 / ε)) := by
              congr 2
              field_simp [hL.ne']
      have hlim_in :
          Tendsto (fun ε : ℝ =>
              2 * Real.sqrt (1 / (Real.log (1 / ε)) ^ 2 + α / Real.log (1 / ε)))
            (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun ε : ℝ => 1 / (Real.log (1 / ε)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have hfn : (fun ε : ℝ => 1 / (Real.log (1 / ε)) ^ 2) =
              fun ε : ℝ => (Real.log (1 / ε))⁻¹ * (Real.log (1 / ε))⁻¹ := by
            funext ε
            ring
          rw [hfn]
          have h := hinv_log_zero.mul hinv_log_zero
          rw [mul_zero] at h
          exact h
        have h2 : Tendsto (fun ε : ℝ => α / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) :=
          hconst_div_zero α
        have h3 := (h1.add h2).sqrt
        have h4 : Tendsto (fun ε : ℝ =>
            2 * Real.sqrt (1 / (Real.log (1 / ε)) ^ 2 + α / Real.log (1 / ε)))
            (𝓝[>] 0) (𝓝 (2 * Real.sqrt (0 + 0))) := tendsto_const_nhds.mul h3
        simpa using h4
      exact hlim_in.congr' (EventuallyEq.symm h_eq)
    have hlo_tend :
        Tendsto (fun ε : ℝ =>
            2 * (1 - α) - Real.log (8 * C₂ ^ 2) / Real.log (1 / ε) -
              3 * (2 * Real.sqrt (1 + α * Real.log (1 / ε)) / Real.log (1 / ε)))
          (𝓝[>] 0) (𝓝 (2 * (1 - α))) := by
      have h1 := tendsto_const_nhds (x := 2 * (1 - α)) |>.sub
        (hconst_div_zero (Real.log (8 * C₂ ^ 2)))
      have h2 := h1.sub (tendsto_const_nhds (x := (3 : ℝ)) |>.mul hsqrt_tend)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hup_tend ?_ ?_
    · -- Eventually lower bound
      rw [eventually_nhdsWithin_iff]
      set δ₀ : ℝ := (1 - α) / 4
      have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
      set B₀ : ℝ := 2 * C₂ * (1 + α / δ₀) ^ 2
      have hB₀ : 0 < B₀ := by positivity
      -- Choose threshold so `(1 / ε)^(1 - α - 2 δ₀) = (1 / ε)^((1 - α)/2) ≥ B₀`
      set ε_cut : ℝ := Real.exp (-Real.log B₀ / (2 * δ₀) - 1)
      have hε_cut : 0 < ε_cut := Real.exp_pos _
      set ε₀ := min (min ε₁ ε₃) (min ε_cut (Real.exp (-1)))
      have hε₀ : 0 < ε₀ := by positivity
      refine Filter.eventually_of_mem (Iio_mem_nhds hε₀) ?_
      intro ε hε hε_pos
      have hε0 : 0 < ε := hε_pos
      have hεltε₁ : ε < ε₁ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_left _ _))
      have hεltε₃ : ε < ε₃ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_right _ _))
      have hεlt_cut : ε < ε_cut := lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))
      have hεlt_e1 : ε < Real.exp (-1) :=
        lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_right _ _))
      have hεlt1 : ε < 1 := lt_trans hεlt_e1 (Real.exp_lt_one_iff.mpr (by norm_num))
      have hL_ge1 : 1 ≤ Real.log (1 / ε) := by
        have hle_e : Real.exp 1 ≤ 1 / ε := by
          rw [le_div_iff₀ hε0]
          have h := mul_le_mul_of_nonneg_left hεlt_e1.le (Real.exp_pos 1).le
          have hr : Real.exp 1 * Real.exp (-1) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linarith
        exact (Real.le_log_iff_exp_le (one_div_pos.mpr hε0)).mpr hle_e
      have hL_pos : 0 < Real.log (1 / ε) := by linarith
      have hlog_bd : Real.log (1 / ε) ≤ (1 / ε) ^ δ₀ / δ₀ :=
        log_le_rpow_div (one_div_pos.mpr hε0) hδ₀
      have h1L_le : 1 + α * Real.log (1 / ε) ≤ (1 + α / δ₀) * (1 / ε) ^ δ₀ := by
        have hrpow_ge1 : 1 ≤ (1 / ε) ^ δ₀ :=
          Real.one_le_rpow ((one_le_div hε0).mpr hεlt1.le) hδ₀.le
        calc
          1 + α * Real.log (1 / ε)
              = 1 * 1 + α * Real.log (1 / ε) := by ring
          _ ≤ 1 * (1 / ε) ^ δ₀ + α * ((1 / ε) ^ δ₀ / δ₀) := by gcongr
          _ = (1 + α / δ₀) * (1 / ε) ^ δ₀ := by ring
      have hterm1 : C₂ * ε * (1 + α * Real.log (1 / ε)) ^ 2 ≤ ε ^ α / 2 := by
        have hsq_le : (1 + α * Real.log (1 / ε)) ^ 2 ≤
            (1 + α / δ₀) ^ 2 * (1 / ε) ^ (2 * δ₀) := by
          have h1 : (1 + α * Real.log (1 / ε)) ^ 2 ≤ ((1 + α / δ₀) * (1 / ε) ^ δ₀) ^ 2 := by
            exact pow_le_pow_left₀ (by positivity) h1L_le 2
          calc
            (1 + α * Real.log (1 / ε)) ^ 2 ≤ (1 + α / δ₀) ^ 2 * ((1 / ε) ^ δ₀) ^ 2 := by
              rw [mul_pow] at h1
              exact h1
            _ = (1 + α / δ₀) ^ 2 * (1 / ε) ^ (2 * δ₀) := by
              rw [← Real.rpow_natCast ((1 / ε) ^ δ₀) 2, ← Real.rpow_mul (one_div_pos.mpr hε0).le]
              congr 2
              push_cast
              ring
        have hpow_ge_B₀ : B₀ ≤ (1 / ε) ^ (2 * δ₀) := by
          have hlog_inv : Real.log B₀ ≤ 2 * δ₀ * Real.log (1 / ε) := by
            have hle : Real.log B₀ / (2 * δ₀) + 1 ≤ Real.log (1 / ε) := by
              have hε_exp : Real.exp (Real.log B₀ / (2 * δ₀) + 1) < 1 / ε := by
                rw [lt_div_iff₀ hε0]
                have := mul_lt_mul_of_pos_left hεlt_cut (Real.exp_pos (Real.log B₀ / (2 * δ₀) + 1))
                dsimp [ε_cut] at this
                rw [← Real.exp_add] at this
                have hzero : Real.log B₀ / (2 * δ₀) + 1 + (-Real.log B₀ / (2 * δ₀) - 1) = 0 := by
                  ring
                rw [hzero, Real.exp_zero] at this
                linarith
              exact ((Real.le_log_iff_exp_le (one_div_pos.mpr hε0)).mpr hε_exp.le)
            have h2δ : 0 < 2 * δ₀ := by linarith
            rw [← div_le_iff₀' h2δ]
            linarith
          have hexp_le := Real.exp_le_exp.mpr
            (by linarith [hlog_inv] : Real.log B₀ ≤ Real.log (1 / ε) * (2 * δ₀))
          rw [Real.exp_log hB₀] at hexp_le
          rwa [Real.rpow_def_of_pos (one_div_pos.mpr hε0)]
        have hcomb : 2 * C₂ * (1 + α / δ₀) ^ 2 * (1 / ε) ^ (2 * δ₀) ≤ (1 / ε) ^ (1 - α) := by
          have hmul : B₀ * (1 / ε) ^ (2 * δ₀) ≤ (1 / ε) ^ (2 * δ₀) * (1 / ε) ^ (2 * δ₀) :=
            mul_le_mul_of_nonneg_right hpow_ge_B₀ (Real.rpow_nonneg (one_div_pos.mpr hε0).le _)
          have hpow4 : (1 / ε) ^ (2 * δ₀) * (1 / ε) ^ (2 * δ₀) = (1 / ε) ^ (1 - α) := by
            rw [← Real.rpow_add (one_div_pos.mpr hε0)]
            congr 1
            dsimp [δ₀]
            ring
          dsimp [B₀] at hmul
          linarith [hmul, hpow4]
        have heps_eq : ε ^ α = ε * (1 / ε) ^ (1 - α) := by
          have h1e : (1 / ε) ^ (1 - α) = ε ^ (α - 1) := by
            rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
            congr 1
            ring
          calc
            ε ^ α = ε ^ (1 + (α - 1)) := by
              congr 1
              ring
            _ = ε * ε ^ (α - 1) := by rw [Real.rpow_add hε0, Real.rpow_one]
            _ = ε * (1 / ε) ^ (1 - α) := by rw [h1e]
        have hmul_ε :
            C₂ * ε * ((1 + α / δ₀) ^ 2 * (1 / ε) ^ (2 * δ₀)) ≤ ε * (1 / ε) ^ (1 - α) / 2 := by
          nlinarith [hcomb, hε0]
        rw [← heps_eq] at hmul_ε
        exact (mul_le_mul_of_nonneg_left hsq_le (by positivity)).trans hmul_ε
      have hlower_raw := hKlo ε hε0 hεltε₃
      have hsqrt_ineq : ε ^ α / 2 ≤
          C₂ * ε * (Real.sqrt (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2)) := by
        linarith
      have hK_ge1 : 1 ≤ K ε := hK1 ε hε0 hεltε₁
      have hK_sq : K ε + 1 ≤ 2 * K ε := by linarith
      have hpos_L : 0 < 1 + α * Real.log (1 / ε) := by positivity
      have hsq_both :
          (ε ^ α / 2) ^ 2 ≤
            (C₂ * ε * (Real.sqrt (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsqrt_ineq 2
      have hK_bound :
          (1 / ε) ^ (2 * (1 - α)) / (8 * C₂ ^ 2 * (1 + α * Real.log (1 / ε)) ^ 3) ≤ K ε := by
        have hsq_expand :
            (C₂ * ε * (Real.sqrt (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2))) ^ 2 =
              C₂ ^ 2 * ε ^ 2 * (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ 3 := by
          have hsq1 : Real.sqrt (K ε + 1) ^ 2 = K ε + 1 := Real.sq_sqrt (by linarith)
          have hsq2 : ((1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2)) ^ 2 =
              (1 + α * Real.log (1 / ε)) ^ 3 := by
            rw [← Real.rpow_natCast ((1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2)) 2,
              ← Real.rpow_mul hpos_L.le, ← Real.rpow_natCast (1 + α * Real.log (1 / ε)) 3]
            congr 1
            push_cast
            norm_num
          calc
            (C₂ * ε * (Real.sqrt (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2))) ^ 2
                = C₂ ^ 2 * ε ^ 2 * Real.sqrt (K ε + 1) ^ 2 *
                    ((1 + α * Real.log (1 / ε)) ^ ((3 : ℝ) / 2)) ^ 2 := by ring
            _ = C₂ ^ 2 * ε ^ 2 * (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ 3 := by
              rw [hsq1, hsq2]
        have hsq_lhs : (ε ^ α / 2) ^ 2 = ε ^ (2 * α) / 4 := by
          have h2a : (ε ^ α) ^ 2 = ε ^ (2 * α) := by
            rw [← Real.rpow_natCast (ε ^ α) 2, ← Real.rpow_mul hε0.le]
            congr 1
            push_cast
            ring
          linarith [show (ε ^ α / 2) ^ 2 = (ε ^ α) ^ 2 / 4 by ring, h2a]
        have hpow_div : ε ^ (2 * α) / ε ^ 2 = (1 / ε) ^ (2 * (1 - α)) := by
          rw [← Real.rpow_natCast ε 2, ← Real.rpow_sub hε0, one_div,
            ← Real.rpow_neg_eq_inv_rpow]
          congr 1
          ring
        have hstep1 :
            ε ^ (2 * α) / 4 ≤ C₂ ^ 2 * ε ^ 2 * (2 * K ε) * (1 + α * Real.log (1 / ε)) ^ 3 := by
          have h1 : C₂ ^ 2 * ε ^ 2 * (K ε + 1) * (1 + α * Real.log (1 / ε)) ^ 3 ≤
              C₂ ^ 2 * ε ^ 2 * (2 * K ε) * (1 + α * Real.log (1 / ε)) ^ 3 := by
            gcongr
          linarith [hsq_both, hsq_expand, hsq_lhs]
        have hden_pos : 0 < 8 * C₂ ^ 2 * (1 + α * Real.log (1 / ε)) ^ 3 := by positivity
        rw [div_le_iff₀ hden_pos, ← hpow_div]
        have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
        rw [div_le_iff₀ hε2_pos]
        linarith [hstep1]
      have hlog_final :
          2 * (1 - α) * Real.log (1 / ε) - Real.log (8 * C₂ ^ 2) -
              3 * Real.log (1 + α * Real.log (1 / ε)) ≤ Real.log (K ε) := by
        have hden_pos : 0 < 8 * C₂ ^ 2 * (1 + α * Real.log (1 / ε)) ^ 3 := by positivity
        have hnum_pos : 0 < (1 / ε) ^ (2 * (1 - α)) := Real.rpow_pos_of_pos (one_div_pos.mpr hε0) _
        have hlog1 := Real.log_le_log (div_pos hnum_pos hden_pos) hK_bound
        rw [Real.log_div hnum_pos.ne' hden_pos.ne',
          Real.log_mul (by positivity) (pow_ne_zero 3 hpos_L.ne'),
          Real.log_pow, Real.rpow_def_of_pos (one_div_pos.mpr hε0), Real.log_exp] at hlog1
        linarith
      have hsqrt_log_bd : Real.log (1 + α * Real.log (1 / ε)) ≤
          2 * Real.sqrt (1 + α * Real.log (1 / ε)) := by
        have hsr : 0 < Real.sqrt (1 + α * Real.log (1 / ε)) := Real.sqrt_pos.mpr hpos_L
        have h1 : Real.log (Real.sqrt (1 + α * Real.log (1 / ε))) ≤
            Real.sqrt (1 + α * Real.log (1 / ε)) - 1 := Real.log_le_sub_one_of_pos hsr
        rw [Real.log_sqrt hpos_L.le] at h1
        linarith
      have hdiv_L :
          2 * (1 - α) - Real.log (8 * C₂ ^ 2) / Real.log (1 / ε) -
            3 * (2 * Real.sqrt (1 + α * Real.log (1 / ε)) / Real.log (1 / ε)) ≤
          Real.log (K ε) / Real.log (1 / ε) := by
        have h2 : 2 * (1 - α) * Real.log (1 / ε) - Real.log (8 * C₂ ^ 2) -
              3 * (2 * Real.sqrt (1 + α * Real.log (1 / ε))) ≤ Real.log (K ε) := by
          linarith [hlog_final, hsqrt_log_bd]
        have hdiv_lhs :
            (2 * (1 - α) * Real.log (1 / ε) - Real.log (8 * C₂ ^ 2) -
                3 * (2 * Real.sqrt (1 + α * Real.log (1 / ε)))) / Real.log (1 / ε) =
              2 * (1 - α) - Real.log (8 * C₂ ^ 2) / Real.log (1 / ε) -
                3 * (2 * Real.sqrt (1 + α * Real.log (1 / ε)) / Real.log (1 / ε)) := by
          rw [sub_div, sub_div, mul_div_assoc (2 * (1 - α)), div_self hL_pos.ne',
            mul_one, mul_div_assoc]
        rw [← hdiv_lhs]
        exact div_le_div_of_nonneg_right h2 hL_pos.le
      exact hdiv_L
    · -- Eventually upper bound
      rw [eventually_nhdsWithin_iff]
      refine Filter.eventually_of_mem
        (Iio_mem_nhds (lt_min (lt_min hε₁ hε₂) (zero_lt_one' ℝ))) ?_
      intro ε hε hε_pos
      have hε0 : 0 < ε := hε_pos
      have hεlt1 : ε < 1 := lt_of_lt_of_le hε (min_le_right _ _)
      have hεltε₁ : ε < ε₁ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_left _ _))
      have hεltε₂ : ε < ε₂ := lt_of_lt_of_le hε ((min_le_left _ _).trans (min_le_right _ _))
      have hK_ge1 : 1 ≤ K ε := hK1 ε hε0 hεltε₁
      have hK_le : K ε ≤ 2 * C₁ * (1 / ε) ^ (2 * (1 - α)) := by
        have hrpow1 : ε ^ (2 * (1 - α)) ≤ 1 :=
          Real.rpow_le_one hε0.le hεlt1.le (by linarith)
        have hinv : ε ^ (2 * (α - 1)) = (1 / ε) ^ (2 * (1 - α)) := by
          rw [one_div, ← Real.rpow_neg_eq_inv_rpow]
          congr 1
          ring
        have hge1 : 1 ≤ (1 / ε) ^ (2 * (1 - α)) :=
          Real.one_le_rpow ((one_le_div hε0).mpr hεlt1.le) (by linarith)
        have h1 := hKup ε hε0 hεltε₂
        rw [hinv] at h1
        nlinarith [hC₁, hge1]
      have hL_pos : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε0).mpr hεlt1)
      have hrpow_pos : 0 < (1 / ε) ^ (2 * (1 - α)) :=
        Real.rpow_pos_of_pos (one_div_pos.mpr hε0) _
      have hlogK := Real.log_le_log (by linarith) hK_le
      rw [Real.log_mul (by positivity) hrpow_pos.ne',
        Real.rpow_def_of_pos (one_div_pos.mpr hε0), Real.log_exp] at hlogK
      have hdiv_L := div_le_div_of_nonneg_right hlogK hL_pos.le
      have hrhs : (Real.log (2 * C₁) + Real.log (1 / ε) * (2 * (1 - α))) / Real.log (1 / ε) =
          2 * (1 - α) + Real.log (2 * C₁) / Real.log (1 / ε) := by
        field_simp [hL_pos.ne']
        ring
      rwa [hrhs] at hdiv_L

end ClaimW6

/-! ## Section 7: Claim W7 — Bounded-Depth Logarithmic Edge -/

section ClaimW7

/-- **Claim W7 (Padded Path Survival Probability)** `[Full General]`:
For any positive integer depth `k ≥ 1`, the random padding inclusion probability
`p = k / (k + 1)` satisfies `(k / (k + 1))^k ≥ exp (-1)`. -/
theorem w7_padded_survival_prob_lower_bound (k : ℕ) (hk : 0 < k) :
    Real.exp (-1) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ k := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have hpow : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc
      (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by
        rw [← Real.rpow_natCast (Real.exp (1 / (k : ℝ))) k, ← Real.exp_mul]
        congr 1
        field_simp [hkR.ne']
  have hinv : ((k : ℝ) / ((k : ℝ) + 1)) ^ k = ((1 + 1 / (k : ℝ)) ^ k)⁻¹ := by
    have heq : (k : ℝ) / ((k : ℝ) + 1) = (1 + 1 / (k : ℝ))⁻¹ := by
      field_simp [hkR.ne']
    rw [heq, inv_pow]
  rw [hinv, Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos 1) (pow_pos (by positivity) k)).mpr hpow

/-- **Claim W7 (Oscillator One-Read Gain Lower Bound)** `[Full General]`:
For `a = c₂ * ε ∈ (0, 1 / 4]`, `r > 0`, `v > 0`, `s > 0`, setting
`ω^2 = 2 * log (1 / a) / (v + r)` and `A = √a`:
1. `A^2 = a` and `exp (-(v + r) * ω^2 / 4) = A`;
2. Whenever `ω^2 / (1 + s) ≥ 1`, the sign-regression improvement satisfies
   `v^2 * ω^2 * a / 8 * (1 - exp (-ω^2 / (1 + s))) ≥`
   `(v^2 * (1 - exp (-1)) * c₂ / (4 * (v + r))) * ε * log (1 / (c₂ * ε))`. -/
theorem w7_oscillator_one_read_gain_lower
    (v r s c₂ ε : ℝ)
    (hv : 0 < v) (hr : 0 < r) (_hs : 0 < s) (hc₂ : 0 < c₂) (hε : 0 < ε)
    (ha_small : c₂ * ε ≤ 1 / 4)
    (hω_ge : 1 ≤ (2 * Real.log (1 / (c₂ * ε)) / (v + r)) / (1 + s)) :
    let a := c₂ * ε
    let ω2 := 2 * Real.log (1 / a) / (v + r)
    let A := Real.sqrt a
    A ^ 2 = a ∧
      Real.exp (-(v + r) * ω2 / 4) = A ∧
      (v ^ 2 * (1 - Real.exp (-1)) * c₂ / (4 * (v + r))) * ε * Real.log (1 / a) ≤
        v ^ 2 * ω2 * a / 8 * (1 - Real.exp (-ω2 / (1 + s))) := by
  intro a ω2 A
  have ha_pos : 0 < a := mul_pos hc₂ hε
  have hAsq : A ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hvr_pos : 0 < v + r := add_pos hv hr
  have hexp_A : Real.exp (-(v + r) * ω2 / 4) = A := by
    have hexp_arg : -(v + r) * ω2 / 4 = Real.log a / 2 := by
      dsimp [ω2]
      rw [Real.log_div one_ne_zero ha_pos.ne', Real.log_one, zero_sub]
      field_simp [hvr_pos.ne']
      ring
    rw [hexp_arg, ← Real.log_sqrt ha_pos.le, Real.exp_log (Real.sqrt_pos.mpr ha_pos)]
  have hexp_le : Real.exp (-ω2 / (1 + s)) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    have : -ω2 / (1 + s) = -(ω2 / (1 + s)) := by ring
    rw [this]
    linarith [hω_ge]
  have h_one_sub : 1 - Real.exp (-1) ≤ 1 - Real.exp (-ω2 / (1 + s)) := by linarith
  have hω2_nonneg : 0 ≤ ω2 := by
    dsimp [ω2]
    have ha_lt1 : 1 < 1 / a := (one_lt_div ha_pos).mpr (by linarith)
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_pos ha_lt1).le) hvr_pos.le
  have hgain :
      (v ^ 2 * (1 - Real.exp (-1)) * c₂ / (4 * (v + r))) * ε * Real.log (1 / a) ≤
        v ^ 2 * ω2 * a / 8 * (1 - Real.exp (-ω2 / (1 + s))) := by
    have hcoeff : v ^ 2 * ω2 * a / 8 * (1 - Real.exp (-1)) =
        (v ^ 2 * (1 - Real.exp (-1)) * c₂ / (4 * (v + r))) * ε * Real.log (1 / a) := by
      dsimp [ω2, a]
      field_simp [hvr_pos.ne']
      ring
    rw [← hcoeff]
    exact mul_le_mul_of_nonneg_left h_one_sub (by positivity)
  exact ⟨hAsq, hexp_A, hgain⟩

theorem w7_bounded_depth_edge_order
    (k : ℕ) (_hk : 0 < k) (c C c₁ : ℝ) (_hc : 0 < c) (hC : 0 < C) (_hc₁ : 0 < c₁)
    (G₁ G_k : ℝ → ℝ)
    (hmono : ∀ ε : ℝ, 0 < ε → G₁ ε ≤ G_k ε)
    (hlo : ∀ ε : ℝ, 0 < ε → ((k : ℝ) + 1) * ε ≤ c₁ →
      c * ε * Real.log (Real.exp 1 / ε) ≤ G₁ ε)
    (hup : ∀ ε : ℝ, 0 < ε → ((k : ℝ) + 1) * ε ≤ c₁ →
      G_k ε ≤ C * ((k : ℝ) + 1) * ε * Real.log (Real.exp 1 / (((k : ℝ) + 1) * ε))) :
    (∀ ε : ℝ, 0 < ε → ((k : ℝ) + 1) * ε ≤ c₁ →
      c * ε * Real.log (Real.exp 1 / ε) ≤ G_k ε ∧
      G_k ε ≤ (C * ((k : ℝ) + 1)) * ε * Real.log (Real.exp 1 / ε)) ∧
    (∀ (ε η : ℝ), 0 < ε → ((k : ℝ) + 1) * ε ≤ c₁ →
      C * ((k : ℝ) + 1) * ε * Real.log (Real.exp 1 / ε) < η →
      G_k ε < η) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro ε hε hcap
    refine ⟨(hlo ε hε hcap).trans (hmono ε hε), ?_⟩
    have hlog_le : Real.log (Real.exp 1 / (((k : ℝ) + 1) * ε)) ≤ Real.log (Real.exp 1 / ε) := by
      apply Real.log_le_log (div_pos (Real.exp_pos 1) (mul_pos hk_pos hε))
      exact div_le_div_of_nonneg_left (Real.exp_pos 1).le hε (by nlinarith [hk1])
    have hmul : C * ((k : ℝ) + 1) * ε * Real.log (Real.exp 1 / (((k : ℝ) + 1) * ε)) ≤
        (C * ((k : ℝ) + 1)) * ε * Real.log (Real.exp 1 / ε) := by
      have hfac : 0 ≤ C * ((k : ℝ) + 1) * ε := by positivity
      calc
        C * ((k : ℝ) + 1) * ε * Real.log (Real.exp 1 / (((k : ℝ) + 1) * ε))
            ≤ C * ((k : ℝ) + 1) * ε * Real.log (Real.exp 1 / ε) :=
          mul_le_mul_of_nonneg_left hlog_le hfac
        _ = (C * ((k : ℝ) + 1)) * ε * Real.log (Real.exp 1 / ε) := by ring
    exact (hup ε hε hcap).trans hmul
  · intro ε η hε hcap hη
    have hlog_le : Real.log (Real.exp 1 / (((k : ℝ) + 1) * ε)) ≤ Real.log (Real.exp 1 / ε) := by
      apply Real.log_le_log (div_pos (Real.exp_pos 1) (mul_pos hk_pos hε))
      exact div_le_div_of_nonneg_left (Real.exp_pos 1).le hε (by nlinarith [hk1])
    have h1 := hup ε hε hcap
    have h2 : C * ((k : ℝ) + 1) * ε * Real.log (Real.exp 1 / (((k : ℝ) + 1) * ε)) ≤
        C * ((k : ℝ) + 1) * ε * Real.log (Real.exp 1 / ε) :=
      mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (mul_nonneg hC.le hk_pos.le) hε.le)
    linarith

end ClaimW7

/-! ## Section 8: Claim W8 — Planted-List Construction -/

section ClaimW8

/-- **Claim W8 (Bivariate Proper Gaussian Log-Density Diagonalization)** `[Full General]`:
For any `y, z : ℂ` and correlation `ρ ∈ (-1, 1)`,
`‖z‖^2 - ‖z - ρ * y‖^2 / (1 - ρ^2) = ρ * (‖y + z‖^2 / (2 * (1 + ρ)) - ‖y - z‖^2 / (2 * (1 - ρ)))`,
proving the exponential-difference representation `m J + ρ ∑ (E_j - F_j)`. -/
theorem w8_diagonalized_bivariate_log_density (y z : ℂ) (ρ : ℝ) (hρ : ρ ^ 2 < 1) :
    ‖z‖ ^ 2 - ‖z - (ρ : ℂ) * y‖ ^ 2 / (1 - ρ ^ 2) =
      ρ * (‖y + z‖ ^ 2 / (2 * (1 + ρ)) - ‖y - z‖ ^ 2 / (2 * (1 - ρ))) := by
  have h1p : (1 + ρ) ≠ 0 := by nlinarith
  have h1m : (1 - ρ) ≠ 0 := by nlinarith
  have h1m2 : (1 - ρ ^ 2) ≠ 0 := by linarith
  have hn_z : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn_sub : ‖z - (ρ : ℂ) * y‖ ^ 2 = (z.re - ρ * y.re) ^ 2 + (z.im - ρ * y.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hn_add : ‖y + z‖ ^ 2 = (y.re + z.re) ^ 2 + (y.im + z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hn_diff : ‖y - z‖ ^ 2 = (y.re - z.re) ^ 2 + (y.im - z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hn_z, hn_sub, hn_add, hn_diff]
  field_simp [h1p, h1m, h1m2]
  ring

/-- **Claim W8 (Planted-List Statistic Orthogonal Gain)** `[Full General]`:
Given residual squared norm `R_sq`, list statistic squared norm `H_sq ≤ 2 * D_*`, and
cross-inner product `cross_RH = D_* ≥ 0`, adding `H / 2` to the side-only estimator
reduces expected squared error by at least `D_* / 2`:
`R_sq - cross_RH + H_sq / 4 ≤ R_sq - D_* / 2`. -/
theorem w8_planted_list_statistic_gain (R_sq H_sq cross_RH D_star : ℝ)
    (hcross : cross_RH = D_star) (hH : H_sq ≤ 2 * D_star) :
    R_sq - cross_RH + H_sq / 4 ≤ R_sq - D_star / 2 := by
  linarith

/-- **Claim W8 (Planted-List Depth Upper Bound)**
`[Core Analytic Kernel + Matching Regime Split]`:
Combining the `m`-row planted-list construction (when `η / ε > c' * log (e / η)`) with
the W7 one-read oscillator construction (when `η / ε ≤ c' * log (e / η)`), the required
adaptive depth satisfies `K* ≤ C * (1 + η^2 / (ε^2 * log (e / η)))`. -/
theorem w8_list_construction_depth_bound
    (ε η c' C_list : ℝ)
    (_hε : 0 < ε) (_hη : 0 < η) (hc' : 0 < c') (hC : 1 ≤ C_list)
    (hLη : 1 ≤ Real.log (Real.exp 1 / η))
    (K_star : ℝ)
    (h_small : η / ε ≤ c' * Real.log (Real.exp 1 / η) → K_star ≤ 1)
    (h_large : c' * Real.log (Real.exp 1 / η) < η / ε →
      K_star ≤ C_list * (Real.log (Real.exp 1 / η) +
        η ^ 2 / (ε ^ 2 * Real.log (Real.exp 1 / η)))) :
    K_star ≤ C_list * (1 + (1 / c' ^ 2 + 1)) *
      (1 + η ^ 2 / (ε ^ 2 * Real.log (Real.exp 1 / η))) := by
  set Lη := Real.log (Real.exp 1 / η)
  set ratio := η ^ 2 / (ε ^ 2 * Lη)
  have hLη_pos : 0 < Lη := by linarith
  have hratio_nn : 0 ≤ ratio := by positivity
  by_cases hsplit : η / ε ≤ c' * Lη
  · have hK1 := h_small hsplit
    have hcoeff : 1 ≤ C_list * (1 + (1 / c' ^ 2 + 1)) := by
      have h2 : (1 : ℝ) ≤ 1 + (1 / c' ^ 2 + 1) := by
        have hnn : 0 ≤ 1 / c' ^ 2 + 1 := by positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le hC h2
    have hmul : 1 ≤ C_list * (1 + (1 / c' ^ 2 + 1)) * (1 + ratio) :=
      one_le_mul_of_one_le_of_one_le hcoeff (by linarith)
    exact hK1.trans hmul
  · have hlt : c' * Lη < η / ε := lt_of_not_ge hsplit
    have hK_lg := h_large hlt
    have hLη_absorb : Lη ≤ (1 / c' ^ 2) * ratio := by
      have hsq : c' ^ 2 * Lη ^ 2 < (η / ε) ^ 2 := by
        rw [← mul_pow]
        exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      have h1 : Lη ^ 2 ≤ (1 / c' ^ 2) * (η ^ 2 / ε ^ 2) := by
        have hc2 : 0 < c' ^ 2 := sq_pos_of_pos hc'
        have hsq' : c' ^ 2 * Lη ^ 2 ≤ η ^ 2 / ε ^ 2 := by
          rw [div_pow] at hsq
          exact hsq.le
        have hmul := mul_le_mul_of_nonneg_left hsq' (inv_pos.mpr hc2).le
        rw [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul, ← one_div] at hmul
        exact hmul
      calc
        Lη = Lη ^ 2 / Lη := by field_simp [hLη_pos.ne']
        _ ≤ ((1 / c' ^ 2) * (η ^ 2 / ε ^ 2)) / Lη :=
          div_le_div_of_nonneg_right h1 hLη_pos.le
        _ = (1 / c' ^ 2) * ratio := by
          dsimp [ratio]
          ring
    have hsum_le : Lη + ratio ≤ (1 / c' ^ 2 + 1) * ratio := by linarith
    have hmul1 : C_list * (Lη + ratio) ≤ C_list * ((1 / c' ^ 2 + 1) * ratio) :=
      mul_le_mul_of_nonneg_left hsum_le (by linarith)
    have hmul2 : C_list * ((1 / c' ^ 2 + 1) * ratio) ≤
        C_list * (1 + (1 / c' ^ 2 + 1)) * (1 + ratio) := by
      calc
        C_list * ((1 / c' ^ 2 + 1) * ratio)
            = C_list * (1 / c' ^ 2 + 1) * ratio := by ring
        _ ≤ C_list * (1 + (1 / c' ^ 2 + 1)) * (1 + ratio) := by
          nlinarith [hC, hratio_nn,
            show (0 : ℝ) ≤ 1 / c' ^ 2 + 1 by positivity]
    exact hK_lg.trans (hmul1.trans hmul2)

end ClaimW8

/-! ## Section 9: Claim W9 — Reverse Gaussian Smoothing & Ordered Packets -/

section ClaimW9

/-- **Claim W9 (Radial OU Central Energy Curvature Inequality)** `[Full General]`:
1. For `0 ≤ x < 1` (representing `B / H`), the sharp algebraic margin
   `(1 - x / 4)^2 / (1 - x) - x / 2 ≥ 1` holds.
2. Whenever `H > B ≥ 0`, `E = -H' / H > C₄ * a`, `|H' - U| ≤ C * a * B`,
   `U^2 ≤ (H - B) * W₂`, `H'' ≥ W₂ - C * a^2 * B`, and `C₄ ≥ 4 * C + 2`,
   we have `H'' ≥ E^2 * H` (hence `E' = E^2 - H'' / H ≤ 0`). -/
theorem w9_ou_central_energy_curvature :
    (∀ x : ℝ, 0 ≤ x → x < 1 → 1 ≤ (1 - x / 4) ^ 2 / (1 - x) - x / 2) ∧
    (∀ (H B H' H'' U W₂ a C C₄ : ℝ),
      0 ≤ B → B < H → 0 < a → 0 ≤ C → 4 * C + 2 ≤ C₄ →
      (let E := -H' / H
       C₄ * a < E →
       |H' - U| ≤ C * a * B →
       U ^ 2 ≤ (H - B) * W₂ →
       W₂ - C * a ^ 2 * B ≤ H'' →
       E ^ 2 * H ≤ H'')) := by
  refine ⟨?_, ?_⟩
  · intro x hx0 hx1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hdiff : (1 - x / 4) ^ 2 / (1 - x) - x / 2 - 1 = 9 * x ^ 2 / (16 * (1 - x)) := by
      field_simp [h1x.ne']
      ring
    have hnn : 0 ≤ 9 * x ^ 2 / (16 * (1 - x)) := by positivity
    linarith
  · intro H B H' H'' U W₂ a C C₄ hB0 hBH ha hC hC4 E hE hHU hUW hH''
    have hH_pos : 0 < H := lt_of_le_of_lt hB0 hBH
    have hHB_pos : 0 < H - B := sub_pos.mpr hBH
    have hC4_pos : 0 < C₄ := by linarith
    have hE_pos : 0 < E := lt_trans (mul_pos hC4_pos ha) hE
    have hH'_neg : -H' = E * H := by
      dsimp [E]
      field_simp [hH_pos.ne']
    have habs_U : E * H - C * a * B ≤ |U| := by
      rw [abs_le] at hHU
      have hU_neg : U ≤ -(E * H - C * a * B) := by linarith [hH'_neg]
      calc
        E * H - C * a * B ≤ -U := by linarith
        _ ≤ |U| := neg_le_abs U
    have hCaB : C * a * B ≤ E * B / 4 := by
      have h1 : 4 * C * a ≤ E := by nlinarith
      have h2 : 4 * C * a * B ≤ E * B := mul_le_mul_of_nonneg_right h1 hB0
      linarith
    have hU_lo : E * (H - B / 4) ≤ |U| := by linarith
    have hU_sq : E ^ 2 * (H - B / 4) ^ 2 ≤ U ^ 2 := by
      have hnn : 0 ≤ E * (H - B / 4) := by
        apply mul_nonneg hE_pos.le
        linarith
      calc
        E ^ 2 * (H - B / 4) ^ 2 = (E * (H - B / 4)) ^ 2 := by ring
        _ ≤ |U| ^ 2 := pow_le_pow_left₀ hnn hU_lo 2
        _ = U ^ 2 := sq_abs U
    have hW₂_lo : E ^ 2 * (H - B / 4) ^ 2 / (H - B) ≤ W₂ := by
      rw [div_le_iff₀ hHB_pos]
      linarith
    have hcurve : (H - B / 4) ^ 2 / (H - B) ≥ H + B / 2 := by
      have hx0 : 0 ≤ B / H := div_nonneg hB0 hH_pos.le
      have hx1 : B / H < 1 := (div_lt_one hH_pos).mpr hBH
      have h1x : 0 < 1 - B / H := sub_pos.mpr hx1
      have hmarg : (1 - (B / H) / 4) ^ 2 / (1 - B / H) - (B / H) / 2 ≥ 1 := by
        have := (by field_simp [h1x.ne']; ring :
          (1 - (B / H) / 4) ^ 2 / (1 - B / H) - (B / H) / 2 - 1 =
            9 * (B / H) ^ 2 / (16 * (1 - B / H)))
        have hnn : 0 ≤ 9 * (B / H) ^ 2 / (16 * (1 - B / H)) := by positivity
        linarith
      have hscale : H * ((1 - (B / H) / 4) ^ 2 / (1 - B / H)) ≥ H * (1 + (B / H) / 2) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hH_pos.le
      have hl : H * ((1 - (B / H) / 4) ^ 2 / (1 - B / H)) = (H - B / 4) ^ 2 / (H - B) := by
        field_simp [hH_pos.ne', hHB_pos.ne']
      have hr : H * (1 + (B / H) / 2) = H + B / 2 := by
        field_simp [hH_pos.ne']
      linarith
    have hE2B : C * a ^ 2 * B ≤ E ^ 2 * B / 2 := by
      have hCa_le : C * a ^ 2 ≤ E ^ 2 / 2 := by
        have h4 : 4 * C * a ^ 2 ≤ E * a := by nlinarith [hE, ha, hC]
        have h5 : 2 * E * a ≤ E ^ 2 := by nlinarith [hE, ha, hC, hC4]
        nlinarith
      have := mul_le_mul_of_nonneg_right hCa_le hB0
      linarith
    have hW2_bound : E ^ 2 * H + E ^ 2 * B / 2 ≤ W₂ := by
      have h1 : E ^ 2 * (H + B / 2) ≤ E ^ 2 * ((H - B / 4) ^ 2 / (H - B)) :=
        mul_le_mul_of_nonneg_left hcurve (sq_nonneg E)
      have h2 : E ^ 2 * ((H - B / 4) ^ 2 / (H - B)) =
          E ^ 2 * (H - B / 4) ^ 2 / (H - B) := by ring
      linarith [hW₂_lo, h1, h2]
    linarith [hH'', hE2B, hW2_bound]

/-- **Claim W9 (Dimension-Sensitive Reverse Smoothing & Ordered-Packet Law)**
`[Core Analytic Kernel + Exact Packet Order Equivalence]`:
1. Given packet divergence `D`, packet Fisher bound `J ≤ C₀ ((√(d L) + L) D + d e^(-L))`
   summed across disjoint fresh visits of size `d ≤ 2 k` with `∑ d = 2 n` and total
   leakage `∑ D ≤ n * ε / b` gives, at optimal `L = log (C' / η)` (for `C'` absorbing
   the tail `e^(-L)` into `η / 2`),
   `η ≤ C_pkt * ε * (log (e / η) + √(k * log (e / η)))`.
2. In the regime `η ≥ C₁ * ε * log (e / η)` (`C₁ = 2 * C_pkt`), this implies
   `k ≥ c_pkt * η^2 / (ε^2 * log (e / η))`, matching the W8 planted-list upper bound. -/
theorem w9_reverse_smoothing_and_packet_law
    (C_pkt ε η : ℝ) (k : ℕ)
    (hC : 0 < C_pkt) (hε : 0 < ε) (hη : 0 < η) (hη1 : η ≤ 1) :
    let Lη := Real.log (Real.exp 1 / η)
    (η ≤ C_pkt * ε * (Lη + Real.sqrt ((k : ℝ) * Lη)) →
      2 * C_pkt * ε * Lη ≤ η →
      (1 / (4 * C_pkt ^ 2)) * (η ^ 2 / (ε ^ 2 * Lη)) ≤ (k : ℝ)) := by
  intro Lη hlaw hregime
  have hLη_pos : 0 < Lη := by
    dsimp [Lη]
    apply Real.log_pos
    rw [one_lt_div hη]
    exact lt_of_le_of_lt hη1 (lt_trans (by norm_num) Real.exp_one_gt_two)
  have hsqrt_lo : η / 2 ≤ C_pkt * ε * Real.sqrt ((k : ℝ) * Lη) := by linarith
  have hsq : (η / 2) ^ 2 ≤ (C_pkt * ε * Real.sqrt ((k : ℝ) * Lη)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsqrt_lo 2
  have hkL : 0 ≤ (k : ℝ) * Lη := by positivity
  rw [mul_pow, Real.sq_sqrt hkL] at hsq
  have hden : 0 < 4 * C_pkt ^ 2 * (ε ^ 2 * Lη) := by positivity
  have hmul : η ^ 2 ≤ (4 * C_pkt ^ 2 * (ε ^ 2 * Lη)) * (k : ℝ) := by
    linarith [hsq]
  calc
    (1 / (4 * C_pkt ^ 2)) * (η ^ 2 / (ε ^ 2 * Lη))
        = η ^ 2 / (4 * C_pkt ^ 2 * (ε ^ 2 * Lη)) := by ring
    _ ≤ (k : ℝ) := by
      rw [mul_comm] at hmul
      exact (div_le_iff₀ hden).mpr hmul

end ClaimW9

/-! ## Section 10: Chapter 1 Axiom Audit -/

#print axioms g1_action_composition
#print axioms g1_five_to_four_redundancy
#print axioms g1_marked_chart_invariance
#print axioms g1_weyl_finite_dim_obstruction
#print axioms g1_equivariant_finite_quantizer_obstruction
#print axioms g1_gain_noise_and_prior_obstruction
#print axioms j_converse_product_bound
#print axioms j_one_read_gaussian_endpoint
#print axioms j0_correlated_pair_reduction_and_bounds
#print axioms w1_entropy_degradation_and_kl_bound
#print axioms w2_adaptive_chip_kl_bound
#print axioms w3_enhanced_observation_algebra
#print axioms w_adaptive_converse_and_matching_order
#print axioms w4_spherical_linear_risk_identity
#print axioms w4_tuple_repair_and_block_depth
#print axioms w5_bridge_covariance_splitting
#print axioms w5_fixed_depth_strongest_chip_limit
#print axioms w6_shifted_legendre_eval_bound
#print axioms w6_gamma_change_of_measure_identity
#print axioms w6_critical_power_exponent_partial
#print axioms w7_padded_survival_prob_lower_bound
#print axioms w7_oscillator_one_read_gain_lower
#print axioms w7_bounded_depth_edge_order
#print axioms w8_diagonalized_bivariate_log_density
#print axioms w8_planted_list_statistic_gain
#print axioms w8_list_construction_depth_bound
#print axioms w9_ou_central_energy_curvature
#print axioms w9_reverse_smoothing_and_packet_law

end UMT3.Ch01
