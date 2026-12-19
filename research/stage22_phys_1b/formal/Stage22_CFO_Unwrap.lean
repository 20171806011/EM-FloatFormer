import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 22 Additive Cloud-CI Formalization (`Stage22_CFO_Unwrap`)

Strictly additive Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization complementing frozen `Stage22_CFO_NonDeg.lean` (do not modify the frozen file).
Targets `-DwarningAsError=true` and strict 1:1 transitive kernel audit against
`{propext, Classical.choice, Quot.sound}` with zero `sorry`, `admit`, `axiom`,
`native_decide`, or `bv_decide`.

## Public Theorems

### Paper A Flagship Theorems (`T1`–`T6` + Zero-Slip Margin)
1. `two_half_complex_alias_iff` — exact complex two-half alias lattice `g' = g + k * π / Δτ`,
   pairwise uniqueness under `|g' - g| < π / |Δτ|`, and `W = 512, Δτ = 128` gap `π / 128 < 0.05`.
2. `wrapped_phase_zero_slip_margin` — principal-branch `wrapAngle : ℝ → [-π, π)` and zero-slip
   margin `|ε| < π - 2 * Δτ * ν_admit` (`π - 2 > 1.1415` at `g = 4, W = 512, Δτ = 128`).
3. `full_burst_mf_global_identifiability` — explicit flat-fading pilot hypothesis `∀ t, p t ≠ 0`
   uniquely identifying `exp(i * ω)` / `ω ∈ (-π, π]` and `(ν, q, Δφ) ∈ [-π, π) × {±1} × [-π, π)`.
4. `mf_8w_grid_branch_margin_and_concavity` — for all even `W = 2 * H ≥ 16`:
   `c₀ = 1 - (π / 16)² / 6 ∈ (0.993574, 0.993575)`, `8W`-FFT grid lower bound `c₀ * W`,
   wrong-branch ceiling `(3 / 4) * W`, `ℓ₂` lock-in radius `> 0.121787`, contrast floor `> 0.274`,
   and strict concavity `J''(δ) < 0` (`> 74×` margin).
5. `b2_ksubset_component_homomorphism` — component-sum homomorphism over all `2^6 = 64` undirected
   edge subsets of `K₄(ℤ₄)` for `comp1`: exact `23 / 1 / 40` partition (`0 / 1 / 2` bits),
   unique 1-bit mask `18` (`M₃ = {(0,2),(1,3)}`), exact 2-bit rewiring `M₂ = {(0,3),(2,1)}`,
   orientation-matched `{(0,2),(3,1)}`, and general `FourDistinct` rewiring.
6. `discrete_coboundary_blindness` — `ℤ₄` coboundary shifts preserve `100%` of triangle cocycle
   closures while shifting every cross-gauge edge strictly off truth.
7. `em2_k4_holonomy_contraction_factor` — exact 2-layer linearized `EM2` contraction factor
   `((1 - 2μ) / (1 + 2μ))²` matching `operators_s20c.py` (`α = 65/100, W = 512`), `α₀₁ = π`
   edge-sign preservation, `0.157 < λ < 0.158 < 1 / 5`, and `√2 * λ < 1 / 2`.

### Hardware Appendix & Coupling Proposition (`HW1`–`HW8` + `Prop. 1`)
8. `unitary_cfo_bargmann_invariance` — scalar unitary and vector linear CFO invariance of `W₀₁₂`.
9. `centered_diff_cfo_real_holonomy_dichotomy` — real-axis collapse of centered Dirichlet sums.
10. `dd_unit_cp0_holonomy_zero` — scalar / `ℂℙ⁰` hard-slice projection forces `Im(W₀₁₂) = 0`.
11. `qpsk_3blk_pythagorean_witness` — `3blk-QPSK` `W_c = (3 ± 4i) / 27`, `‖W_c‖ = 5 / 27`,
    `2θ > 1.70 rad`.
12. `mf_wrong_branch_isi_perturbed` — bounded envelope perturbation `|e[t]| ≤ ε_ISI` with exact
    critical threshold `0.122179 < ε_crit < 0.122180`.
13. `dyadic_ladder_unwrapping` — coprime CRT (`HIGH_SNR_ONLY >= 30 dB` for `(256, 255)`) plus
    constant `π / 2`-margin dyadic lag-doubling ladder.
14. `q4_aliasing_and_aligned_start_blinding` — `Q4` `k * π / 2` invariance, `4 ∣ st` blinding,
    and `shifted_by_i` `(512, 2049, 3586, 5635)` witness.
15. `s4_two_neg_two_pos_cfo_pairing_law` — `S₄` (`24` permutations) partition: `four_distinct`
    `(8, 0, 8, 8) / 24` (`8/24 = 1/3`), `shared_node` `(0, 16, 8, 0) / 24`, `sin(g/2)*cos(g/4) > 0`.
16. `deterministic_frontend_host_prop1` — demoted Proposition 1 with `ε`-faithful / `η`-vulnerable
    lower bound, constant-host collapse, stochastic TV coupling, and dual `FourDistinct` parity.
-/

namespace Stage22_CFO_Unwrap

open scoped BigOperators

/-! ## Section 0: Shared Complex-Exponential, Analytic Taylor, and `π` Primitives -/

private lemma bool_ite_true {α : Type*} (a b : α) :
    (if (true = true) then a else b) = a :=
  ite_eq_left rfl

private lemma bool_ite_false {α : Type*} (a b : α) :
    (if (false = true) then a else b) = b :=
  ite_eq_right Bool.false_ne_true

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ u : ℝ, g u = f u) (hd : f' = g') :
    HasDerivAt g g' x := by
  have heq : g = f := funext hfg
  subst heq
  subst hd
  exact h

private lemma int_cast_of_nat : ∀ n : ℕ, (((n : ℤ) : ℝ)) = (n : ℝ)
  | 0 => by simp only [Nat.cast_zero, Int.cast_zero]
  | n + 1 => by
      simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, int_cast_of_nat n]

private lemma int_cast_natAbs_eq_abs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  by_cases hk : 0 ≤ k
  · have hpos : k = (k.natAbs : ℤ) := by omega
    have hr : (k : ℝ) = (k.natAbs : ℝ) :=
      (congrArg (fun z : ℤ => (z : ℝ)) hpos).trans (int_cast_of_nat k.natAbs)
    calc (k.natAbs : ℝ) = |(k.natAbs : ℝ)| := (abs_of_nonneg (Nat.cast_nonneg _)).symm
      _ = |(k : ℝ)| := congrArg abs hr.symm
  · have hneg : k = -(k.natAbs : ℤ) := by omega
    have hr : (k : ℝ) = -(k.natAbs : ℝ) := by exact_mod_cast hneg
    calc (k.natAbs : ℝ) = |(k.natAbs : ℝ)| := (abs_of_nonneg (Nat.cast_nonneg _)).symm
      _ = |-(k.natAbs : ℝ)| := (abs_neg _).symm
      _ = |(k : ℝ)| := congrArg abs hr.symm

private lemma conj_exp_mul_I (θ : ℝ) :
    starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [h1, h2]
  apply Complex.ext
  · simp only [Complex.conj_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.conj_im, Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

private lemma exp_real_mul_I_re (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).re = Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma exp_real_mul_I_im (θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I)).im = Real.sin θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma norm_exp_real_mul_I (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, exp_real_mul_I_re, exp_real_mul_I_im]
  have hsq : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq θ]
  rw [hsq, Real.sqrt_one]

private lemma norm_ofReal_eq_abs (r : ℝ) : ‖(r : ℂ)‖ = |r| := by
  rw [Complex.norm_def, Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]

private lemma exp_two_pi_mul_I :
    Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  have h2 : (2 * Real.pi : ℝ) = Real.pi + Real.pi := by ring
  rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma exp_neg_two_pi_mul_I :
    Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
  have hprod :
      Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rwa [exp_two_pi_mul_I, one_mul] at hprod

private lemma exp_nat_two_pi_mul_I : ∀ n : ℕ,
    Complex.exp ((((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1
  | 0 => by
      rw [Nat.cast_zero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  | n + 1 => by
      have hstep : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) = (n : ℝ) * (2 * Real.pi) + 2 * Real.pi := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hstep, Complex.ofReal_add, add_mul, Complex.exp_add,
        exp_nat_two_pi_mul_I n, exp_two_pi_mul_I, one_mul]

private lemma exp_neg_nat_two_pi_mul_I : ∀ n : ℕ,
    Complex.exp ((((-(n : ℝ)) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1
  | 0 => by
      rw [Nat.cast_zero, neg_zero, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  | n + 1 => by
      have hstep : (-((n + 1 : ℕ) : ℝ)) * (2 * Real.pi) =
          (-(n : ℝ)) * (2 * Real.pi) + (-(2 * Real.pi)) := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hstep, Complex.ofReal_add, add_mul, Complex.exp_add,
        exp_neg_nat_two_pi_mul_I n, exp_neg_two_pi_mul_I, one_mul]

private lemma exp_int_two_pi_mul_I (k : ℤ) :
    Complex.exp ((((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
  by_cases hk : 0 ≤ k
  · have hki : k = (k.natAbs : ℤ) := by omega
    have hr : (k : ℝ) = (k.natAbs : ℝ) :=
      (congrArg (fun z : ℤ => (z : ℝ)) hki).trans (int_cast_of_nat k.natAbs)
    rw [hr]; exact exp_nat_two_pi_mul_I k.natAbs
  · have hki : k = -(k.natAbs : ℤ) := by omega
    have hr : (k : ℝ) = -(k.natAbs : ℝ) := by exact_mod_cast hki
    rw [hr]; exact exp_neg_nat_two_pi_mul_I k.natAbs

private lemma exp_real_mul_I_eq_one_iff (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    have h2pi_pos : 0 < 2 * Real.pi := by linarith only [Real.pi_pos]
    let k : ℤ := Int.floor (θ / (2 * Real.pi) + 1 / 2)
    let r : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hlo_m : (k : ℝ) * (2 * Real.pi) ≤ (θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (Int.floor_le _) h2pi_pos.le
    have hhi_m : (θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) < ((k : ℝ) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) h2pi_pos
    have hsimp : (θ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = θ + Real.pi := by
      rw [add_mul, div_mul_cancel₀ θ h2pi_pos.ne']; ring
    rw [hsimp] at hlo_m hhi_m
    have hrexp : Complex.exp ((r : ℂ) * Complex.I) = 1 := by
      have hr_eq : r = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp only [r]; rw [Int.cast_neg]; ring
      rw [hr_eq, Complex.ofReal_add, add_mul, Complex.exp_add, h, exp_int_two_pi_mul_I (-k),
        one_mul]
    have hcos : Real.cos r = 1 := by
      have hre := congrArg Complex.re hrexp
      rwa [exp_real_mul_I_re, Complex.one_re] at hre
    have hr0 : r = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt
        (by dsimp only [r]; linarith only [hlo_m, Real.pi_pos])
        (by dsimp only [r]; linarith only [hhi_m, Real.pi_pos])).mp hcos
    exact ⟨k, by dsimp only [r] at hr0; linarith only [hr0]⟩
  · rintro ⟨k, rfl⟩
    exact exp_int_two_pi_mul_I k

private lemma exp_real_mul_I_eq_exp_iff (a b : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) ↔
      ∃ k : ℤ, a - b = (k : ℝ) * (2 * Real.pi) := by
  rw [← exp_real_mul_I_eq_one_iff (a - b)]
  constructor
  · intro h
    have hmul :
        Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (((-b : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((b : ℂ) * Complex.I) * Complex.exp (((-b : ℝ) : ℂ) * Complex.I) := by
      rw [h]
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_add,
      show a + -b = a - b by ring, add_neg_cancel, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero] at hmul
    exact hmul
  · intro h
    have hmul :
        Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
          1 * Complex.exp ((b : ℂ) * Complex.I) := by
      rw [h]
    rwa [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel, one_mul] at hmul

private lemma exp_real_mul_I_ne_zero (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
  intro h
  have h1 := norm_exp_real_mul_I θ
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma complex_re_le_norm (z : ℂ) : z.re ≤ ‖z‖ := by
  by_cases h : 0 ≤ z.re
  · rw [Complex.norm_def]
    exact (Real.le_sqrt h (Complex.normSq_nonneg z)).mpr (by
      rw [Complex.normSq_apply]; nlinarith only [sq_nonneg z.im])
  · linarith only [h, Complex.norm_nonneg z]

private lemma complex_norm_sum_le {α : Type*} (s : Finset α) (f : α → ℂ) :
    ‖∑ x ∈ s, f x‖ ≤ ∑ x ∈ s, ‖f x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero, le_rfl]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith only [norm_add_le (f a) (∑ x ∈ t, f x), ih]

private lemma complex_norm_exp_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  rw [Complex.norm_def, Complex.normSq_apply, Complex.sub_re, exp_real_mul_I_re,
    Complex.one_re, Complex.sub_im, exp_real_mul_I_im, Complex.one_im, sub_zero]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have hadd : Real.cos θ = Real.cos (θ / 2 + θ / 2) := congrArg Real.cos (by ring)
    rw [hadd, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq (θ / 2)]
  have hval : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith only [hcos, Real.sin_sq_add_cos_sq θ]
  rw [hval, Real.sqrt_sq (by positivity)]

private lemma complex_norm_one_sub_exp_neg (θ : ℝ) :
    ‖1 - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  rw [show 1 - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      -(Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) - 1) by ring,
    norm_neg, complex_norm_exp_sub_one (-θ),
    show (-θ) / 2 = -(θ / 2) by ring, Real.sin_neg, abs_neg]

private lemma complex_norm_exp_sub_exp_neg (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ =
      2 * |Real.sin θ| := by
  rw [Complex.norm_def, Complex.normSq_apply,
    Complex.sub_re, exp_real_mul_I_re, exp_real_mul_I_re, Real.cos_neg, sub_self,
    Complex.sub_im, exp_real_mul_I_im, exp_real_mul_I_im, Real.sin_neg]
  have hval : (0 : ℝ) * 0 + (Real.sin θ - -Real.sin θ) * (Real.sin θ - -Real.sin θ) =
      (2 * |Real.sin θ|) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [hval, Real.sqrt_sq (by positivity)]

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun y _ =>
    (hderiv y).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := fun y _ =>
    (hderiv y).differentiableAt.differentiableWithinAt
  have hnn : ∀ y ∈ interior (Set.Icc 0 x), 0 ≤ deriv f y := fun y hy => by
    rw [(hderiv y).deriv]
    exact hf' y (interior_subset hy).1
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hnn
  have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rwa [hf0] at hle

private lemma cos_le_one_elem (x : ℝ) : Real.cos x ≤ 1 := by
  nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]

private lemma cos_ge_neg_one_elem (x : ℝ) : -1 ≤ Real.cos x := by
  nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]

private lemma sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun _ => rfl) rfl)
    (fun t _ => by linarith only [cos_le_one_elem t]) hx
  linarith only [h]

private lemma abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hpos : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => by
    have h0 := nonneg_of_hasDerivAt_nonneg
      (f := fun t => t + Real.sin t) (f' := fun t => 1 + Real.cos t)
      (by norm_num [Real.sin_zero])
      (fun t => hasDerivAt_of_eq ((hasDerivAt_id t).add (Real.hasDerivAt_sin t))
        (fun _ => rfl) rfl)
      (fun t _ => by linarith only [cos_ge_neg_one_elem t]) hy
    exact abs_le.mpr ⟨by linarith only [h0], sin_le_self_nonneg hy⟩
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; exact hpos x hx
  · rw [show |Real.sin x| = |Real.sin (-x)| by rw [Real.sin_neg, abs_neg],
      show |x| = -x from abs_of_neg (lt_of_not_ge hx)]
    exact hpos (-x) (by linarith only [hx])

private lemma cos_ge_taylor2 (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hnn : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y := fun y hy => by
    have h := nonneg_of_hasDerivAt_nonneg
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
      (by norm_num [Real.cos_zero])
      (fun t => hasDerivAt_of_eq
        ((Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))))
        (fun u => by change Real.cos u - (1 - u ^ 2 / 2) = Real.cos u - (1 - 1 / 2 * u ^ 2); ring)
        (by norm_num; ring))
      (fun t ht => by linarith only [sin_le_self_nonneg ht]) hy
    linarith only [h]
  by_cases hx : 0 ≤ x
  · exact hnn x hx
  · have h := hnn (-x) (by linarith only [hx])
    rw [Real.cos_neg] at h
    linarith only [h, show (-x) ^ 2 = x ^ 2 by ring]

private lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))))
      (fun u => by change Real.sin u - (u - u ^ 3 / 6) = Real.sin u - (u - 1 / 6 * u ^ 3); ring)
      (by norm_num; ring))
    (fun t _ => by linarith only [cos_ge_taylor2 t]) hx
  linarith only [h]

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by norm_num [Real.cos_zero])
    (fun t => hasDerivAt_of_eq
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub (Real.hasDerivAt_cos t))
      (fun u => by
        change (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u =
          (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4) - Real.cos u; ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [sin_ge_taylor3 ht]) hx
  linarith only [h]

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
        ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub (Real.hasDerivAt_sin t))
      (fun u => by
        change (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u =
          (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5) - Real.sin u; ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [cos_le_taylor4 ht]) hx
  linarith only [h]

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by norm_num [Real.cos_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub
          ((hasDerivAt_pow 6 t).const_mul (1 / 720 : ℝ))))
      (fun u => by
        change Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) =
          Real.cos u - (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4 - 1 / 720 * u ^ 6); ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [sin_le_taylor5 ht]) hx
  linarith only [h]

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
          ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub
          ((hasDerivAt_pow 7 t).const_mul (1 / 5040 : ℝ))))
      (fun u => by
        change Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) =
          Real.sin u - (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5 - 1 / 5040 * u ^ 7); ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [cos_ge_taylor6 ht]) hx
  linarith only [h]

private lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (by norm_num [Real.cos_zero])
    (fun t => hasDerivAt_of_eq
      ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub
        ((hasDerivAt_pow 6 t).const_mul (1 / 720 : ℝ))).add
        ((hasDerivAt_pow 8 t).const_mul (1 / 40320 : ℝ))).sub (Real.hasDerivAt_cos t))
      (fun u => by
        change (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320) - Real.cos u =
          (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4 - 1 / 720 * u ^ 6 + 1 / 40320 * u ^ 8) -
            Real.cos u; ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [sin_ge_taylor7 ht]) hx
  linarith only [h]

private lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq
      ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
        ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub
        ((hasDerivAt_pow 7 t).const_mul (1 / 5040 : ℝ))).add
        ((hasDerivAt_pow 9 t).const_mul (1 / 362880 : ℝ))).sub (Real.hasDerivAt_sin t))
      (fun u => by
        change (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880) - Real.sin u =
          (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5 - 1 / 5040 * u ^ 7 + 1 / 362880 * u ^ 9) -
            Real.sin u; ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [cos_le_taylor8 ht]) hx
  linarith only [h]

private lemma cos_antitone_Icc_pi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    Real.cos b ≤ Real.cos a := by
  have hd : ∀ y : ℝ, HasDerivAt (fun x : ℝ => -Real.cos x) (Real.sin y) y := fun y =>
    hasDerivAt_of_eq (Real.hasDerivAt_cos y).neg (fun _ => rfl) (neg_neg _)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [interior_Icc] at hy
      rw [(hd y).deriv]
      exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt ha hy.1) (lt_of_lt_of_le hy.2 hb)).le)
  have hle := hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  linarith only [hle]

private lemma sin_monotone_Icc_pi_div_two {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) : Real.sin a ≤ Real.sin b := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun y _ => (Real.hasDerivAt_sin y).continuousAt.continuousWithinAt)
    (fun y _ => (Real.hasDerivAt_sin y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [interior_Icc] at hy
      rw [(Real.hasDerivAt_sin y).deriv]
      have hrew : Real.cos y = Real.sin (Real.pi / 2 - y) := by
        rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      rw [hrew]
      exact (Real.sin_pos_of_pos_of_lt_pi
        (by linarith only [hy.2, hb]) (by linarith only [hy.1, ha, Real.pi_pos])).le)
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

private lemma pi_bounds_d4 : (3.1415 : ℝ) < Real.pi ∧ Real.pi < (3.1416 : ℝ) := by
  have h2_le : (2 : ℝ) ≤ Real.pi := by
    by_contra hlt
    have hc := cos_ge_taylor2 (Real.pi / 2)
    rw [Real.cos_pi_div_two] at hc
    have hp0 : 0 < Real.pi / 2 := by linarith only [Real.pi_pos]
    have hsq : (Real.pi / 2) ^ 2 < 1 := by nlinarith only [hp0, hlt]
    linarith only [hc, hsq]
  have hcos_two : ∀ y : ℝ, Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := fun y => by
    have hadd : Real.cos (2 * y) = Real.cos (y + y) := congrArg Real.cos (by ring)
    rw [hadd, Real.cos_add]
    nlinarith only [Real.sin_sq_add_cos_sq y]
  have hlo : (3.1415 : ℝ) < Real.pi := by
    let y : ℝ := 3.1415 / 4
    have hsy_pos : 0 < Real.sin y :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp only [y]; norm_num)
        (by dsimp only [y]; linarith only [h2_le])
    have hsy_le := sin_le_taylor9 (show 0 ≤ y by dsimp only [y]; norm_num)
    have hbound : (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) ^ 2 < 1 / 2 := by
      dsimp only [y]; norm_num
    have hsq : Real.sin y ^ 2 ≤
        (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul hsy_le hsy_le hsy_pos.le (le_trans hsy_pos.le hsy_le)
    have hcos_pos : 0 < Real.cos (2 * y) := by
      rw [hcos_two y]
      have hlt : Real.sin y ^ 2 < 1 / 2 := lt_of_le_of_lt hsq hbound
      have h2 : 2 * Real.sin y ^ 2 < 1 := by
        have hm := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
        rwa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at hm
      exact sub_pos.mpr h2
    by_contra hle
    have hanti := cos_antitone_Icc_pi (by linarith only [Real.pi_pos])
      (show Real.pi / 2 ≤ 2 * y by dsimp only [y]; linarith only [hle])
      (by dsimp only [y]; linarith only [h2_le])
    rw [Real.cos_pi_div_two] at hanti
    linarith only [hcos_pos, hanti]
  have hhi : Real.pi < (3.1416 : ℝ) := by
    let y : ℝ := 3.1416 / 4
    have hsy_ge := sin_ge_taylor7 (show 0 ≤ y by dsimp only [y]; norm_num)
    have hlhs_pos : 0 < y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 := by
      dsimp only [y]; norm_num
    have hbound : (1 / 2 : ℝ) < (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) ^ 2 := by
      dsimp only [y]; norm_num
    have hsq : (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) ^ 2 ≤ Real.sin y ^ 2 := by
      nlinarith only [hlhs_pos, hsy_ge]
    have hcos_neg : Real.cos (2 * y) < 0 := by
      rw [hcos_two y]
      have hlt : (1 / 2 : ℝ) < Real.sin y ^ 2 := lt_of_lt_of_le hbound hsq
      have h2 : (1 : ℝ) < 2 * Real.sin y ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 2)
        rwa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] at hm
      exact sub_neg.mpr h2
    by_contra hge
    have hanti := cos_antitone_Icc_pi (by dsimp only [y]; norm_num)
      (show 2 * y ≤ Real.pi / 2 by dsimp only [y]; linarith only [hge])
      (by linarith only [Real.pi_pos])
    rw [Real.cos_pi_div_two] at hanti
    linarith only [hcos_neg, hanti]
  exact ⟨hlo, hhi⟩

/-! ## Section 1: Two-Half Complex Aliasing & Zero-Slip Wrapping Margin -/

/-- Intra-burst half-window phase `θ_{ij}(φ, g; Δτ) = (φ j - φ i) + g * (τ j - τ i) + g * Δτ`. -/
def halfWindowPhase {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n) : ℝ :=
  (phi j - phi i) + g * (tau j - tau i) + g * Δτ

/-- Complex unit-modulus half-window observation `exp(i * θ_{ij}(φ, g; Δτ))`. -/
noncomputable def halfWindowUnit {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n) : ℂ :=
  Complex.exp (((halfWindowPhase tau phi g Δτ i j : ℝ) : ℂ) * Complex.I)

/-- Principal-branch angle wrapper mapping `ℝ → [-π, π)`. -/
noncomputable def wrapAngle (x : ℝ) : ℝ :=
  x - (Int.floor (x / (2 * Real.pi) + 1 / 2) : ℝ) * (2 * Real.pi)

/-- **Theorem 1 (`two_half_complex_alias_iff`)**:
1. For any `Δτ ≠ 0`, two complex half-window cross-products agree iff
   `∃ k : ℤ, g' = g + k * π / Δτ`;
2. Under `|g' - g| < π / |Δτ|`, equality forces `g' = g`;
3. For `W = 512, Δτ = 128`, `exp(i * 128 * (ω + 2π/128)) = exp(i * 128 * ω)`,
   `exp(i * 2 * (ω + π/128) * 128) = exp(i * 2 * ω * 128)`, and `π/256 < π/128 < 0.05`. -/
theorem two_half_complex_alias_iff :
    (∀ {n : ℕ} (tau phi : Fin n → ℝ) (g g' Δτ : ℝ) (i j : Fin n),
      Δτ ≠ 0 →
      (starRingEnd ℂ (halfWindowUnit tau phi g' (-Δτ) i j) * halfWindowUnit tau phi g' Δτ i j =
        starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j ↔
        ∃ k : ℤ, g' = g + (k : ℝ) * Real.pi / Δτ)) ∧
    (∀ {n : ℕ} (tau phi : Fin n → ℝ) (g g' Δτ : ℝ) (i j : Fin n),
      Δτ ≠ 0 →
      |g' - g| < Real.pi / |Δτ| →
      starRingEnd ℂ (halfWindowUnit tau phi g' (-Δτ) i j) * halfWindowUnit tau phi g' Δτ i j =
        starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j →
      g' = g) ∧
    (∀ ω : ℝ,
      Complex.exp (((128 * (ω + 2 * Real.pi / 128) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((128 * ω : ℝ) : ℂ) * Complex.I) ∧
      Complex.exp (((2 * (ω + Real.pi / 128) * 128 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * ω * 128 : ℝ) : ℂ) * Complex.I)) ∧
    (Real.pi / 256 < Real.pi / 128 ∧ Real.pi / 128 < (0.05 : ℝ)) := by
  have hcross : ∀ {n : ℕ} (tau phi : Fin n → ℝ) (g Δτ : ℝ) (i j : Fin n),
      starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j =
        Complex.exp (((2 * g * Δτ : ℝ) : ℂ) * Complex.I) := fun tau phi g Δτ i j => by
    unfold halfWindowUnit
    rw [conj_exp_mul_I, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    have hsum : -halfWindowPhase tau phi g (-Δτ) i j + halfWindowPhase tau phi g Δτ i j =
        2 * g * Δτ := by unfold halfWindowPhase; ring
    rw [hsum]
  have hiff : ∀ {n : ℕ} (tau phi : Fin n → ℝ) (g g' Δτ : ℝ) (i j : Fin n),
      Δτ ≠ 0 →
      (starRingEnd ℂ (halfWindowUnit tau phi g' (-Δτ) i j) * halfWindowUnit tau phi g' Δτ i j =
        starRingEnd ℂ (halfWindowUnit tau phi g (-Δτ) i j) * halfWindowUnit tau phi g Δτ i j ↔
        ∃ k : ℤ, g' = g + (k : ℝ) * Real.pi / Δτ) := fun tau phi g g' Δτ i j hΔτ => by
    rw [hcross, hcross, exp_real_mul_I_eq_exp_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by field_simp [hΔτ]; linarith only [hk]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by field_simp [hΔτ]; ring⟩
  refine ⟨hiff, ?_, ?_, ?_⟩
  · intro _ tau phi g g' Δτ i j hΔτ hbound hEq
    rcases (hiff tau phi g g' Δτ i j hΔτ).mp hEq with ⟨k, rfl⟩
    have hsub : |g + (k : ℝ) * Real.pi / Δτ - g| = |(k : ℝ)| * (Real.pi / |Δτ|) := by
      rw [show g + (k : ℝ) * Real.pi / Δτ - g = (k : ℝ) * Real.pi / Δτ by ring,
        abs_div, abs_mul, abs_of_pos Real.pi_pos]
      ring
    rw [hsub] at hbound
    have hpos : 0 < Real.pi / |Δτ| := div_pos Real.pi_pos (abs_pos.mpr hΔτ)
    have hk_lt : |(k : ℝ)| < 1 := by nlinarith only [hbound, hpos]
    have hlt_n : (k.natAbs : ℝ) < 1 := by linarith only [int_cast_natAbs_eq_abs k, hk_lt]
    have hn0 : k.natAbs = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
      linarith only [hlt_n, h1]
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [Int.cast_zero, zero_mul, zero_div, add_zero]
  · intro ω
    constructor
    · rw [show (128 * (ω + 2 * Real.pi / 128) : ℝ) = 128 * ω + 2 * Real.pi by ring,
        Complex.ofReal_add, add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
    · rw [show (2 * (ω + Real.pi / 128) * 128 : ℝ) = 2 * ω * 128 + 2 * Real.pi by ring,
        Complex.ofReal_add, add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
  · exact ⟨by linarith only [Real.pi_pos], by linarith only [pi_bounds_d4.2]⟩

/-- **Theorem 1b (`wrapped_phase_zero_slip_margin`)**:
For `0 < Δτ`, `0 < ν_admit < π / (2 * Δτ)`, `|g| ≤ ν_admit`, and `|ε| < π - 2 * Δτ * ν_admit`,
principal-branch wrapping incurs zero wrap slips. At `g = 4, W = 512, Δτ = 128`, margin is
`π - 2 > 1.1415 rad`. -/
theorem wrapped_phase_zero_slip_margin :
    (∀ x : ℝ, -Real.pi ≤ wrapAngle x ∧ wrapAngle x < Real.pi ∧
      Complex.exp ((wrapAngle x : ℂ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I)) ∧
    (∀ x : ℝ, -Real.pi ≤ x → x < Real.pi → wrapAngle x = x) ∧
    (∀ ν_admit g Δτ ε : ℝ,
      0 < Δτ → 0 < ν_admit → ν_admit < Real.pi / (2 * Δτ) →
      |g| ≤ ν_admit → |ε| < Real.pi - 2 * Δτ * ν_admit →
      wrapAngle (2 * g * Δτ + ε) = 2 * g * Δτ + ε) ∧
    (Real.pi - 2 * 128 * ((4 : ℝ) / 512) = Real.pi - 2 ∧
      (1.1415 : ℝ) < Real.pi - 2) := by
  have hrange : ∀ x : ℝ, -Real.pi ≤ wrapAngle x ∧ wrapAngle x < Real.pi := fun x => by
    have h2pi_pos : 0 < 2 * Real.pi := by linarith only [Real.pi_pos]
    let k : ℤ := Int.floor (x / (2 * Real.pi) + 1 / 2)
    have hlo_m : (k : ℝ) * (2 * Real.pi) ≤ (x / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right (Int.floor_le _) h2pi_pos.le
    have hhi_m : (x / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) < ((k : ℝ) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) h2pi_pos
    have hsimp : (x / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = x + Real.pi := by
      rw [add_mul, div_mul_cancel₀ x h2pi_pos.ne']; ring
    rw [hsimp] at hlo_m hhi_m
    rw [show ((k : ℝ) + 1) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi by ring] at hhi_m
    unfold wrapAngle
    exact ⟨by change -Real.pi ≤ x - (k : ℝ) * (2 * Real.pi); linarith only [hlo_m],
           by change x - (k : ℝ) * (2 * Real.pi) < Real.pi; linarith only [hhi_m]⟩
  have hid : ∀ x : ℝ, -Real.pi ≤ x → x < Real.pi → wrapAngle x = x := fun x hlo hhi => by
    have h2pi_pos : 0 < 2 * Real.pi := by linarith only [Real.pi_pos]
    have h0 : (0 : ℝ) ≤ x / (2 * Real.pi) + 1 / 2 := by
      have h1 := div_le_div_of_nonneg_right hlo h2pi_pos.le
      have h2 : (-Real.pi) / (2 * Real.pi) = -(1 / 2 : ℝ) := by field_simp [Real.pi_pos.ne']
      linarith only [h1, h2]
    have h1 : x / (2 * Real.pi) + 1 / 2 < 1 := by
      have h1' := div_lt_div_of_pos_right hhi h2pi_pos
      have h2' : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by field_simp [Real.pi_pos.ne']
      linarith only [h1', h2']
    have hz1i : (0 : ℤ) < Int.floor (x / (2 * Real.pi) + 1 / 2) + 1 := by
      exact_mod_cast (show (0 : ℝ) < (Int.floor (x / (2 * Real.pi) + 1 / 2) : ℝ) + 1 by
        linarith only [h0, Int.lt_floor_add_one (x / (2 * Real.pi) + 1 / 2)])
    have hz2i : Int.floor (x / (2 * Real.pi) + 1 / 2) < 1 := by
      exact_mod_cast (show (Int.floor (x / (2 * Real.pi) + 1 / 2) : ℝ) < 1 by
        linarith only [h1, Int.floor_le (x / (2 * Real.pi) + 1 / 2)])
    have hfl : Int.floor (x / (2 * Real.pi) + 1 / 2) = 0 := by omega
    unfold wrapAngle
    rw [hfl, Int.cast_zero, zero_mul, sub_zero]
  refine ⟨fun x => ⟨(hrange x).1, (hrange x).2, ?_⟩, hid, ?_,
    ⟨by ring, by linarith only [pi_bounds_d4.1]⟩⟩
  · rw [exp_real_mul_I_eq_exp_iff]
    exact ⟨-Int.floor (x / (2 * Real.pi) + 1 / 2), by unfold wrapAngle; rw [Int.cast_neg]; ring⟩
  · intro ν_admit g Δτ ε hΔτ _ _ hg hε
    have habs_g : |2 * g * Δτ| ≤ 2 * Δτ * ν_admit := by
      have h1 : |2 * g * Δτ| = 2 * Δτ * |g| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hΔτ]; ring
      rw [h1]; nlinarith only [hΔτ, hg]
    exact hid _
      (by linarith only [(abs_le.mp habs_g).1, (abs_lt.mp hε).1])
      (by linarith only [(abs_le.mp habs_g).2, (abs_lt.mp hε).2])

/-! ## Section 2: Full-Burst `MF` Global Identifiability & `8W`-FFT Branch Margin -/

/-- Centered sample timestamp `τ[t] = t - H + 1/2` for an even window `W = 2 * H`. -/
noncomputable def centeredTau (H : ℕ) (t : Fin (2 * H)) : ℝ :=
  (t.val : ℝ) - (H : ℝ) + 1 / 2

/-- Full-burst `MF` cross-correlation observation with flat-fading non-vanishing pilot `p`. -/
noncomputable def fullBurstObs (H : ℕ) (p : Fin (2 * H) → ℂ) (Δφ ν : ℝ) (q : ℤ)
    (t : Fin (2 * H)) : ℂ :=
  p t * Complex.exp (((Δφ + ν * centeredTau H t : ℝ) : ℂ) * Complex.I) *
    (if t.val < H then (1 : ℂ) else (q : ℂ))

private lemma unique_in_mod_2pi {a b : ℝ}
    (ha : -Real.pi ≤ a ∧ a ≤ Real.pi) (hb : -Real.pi ≤ b ∧ b ≤ Real.pi)
    (hlt : a < Real.pi ∨ -Real.pi < b) (hlt2 : b < Real.pi ∨ -Real.pi < a)
    (hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    a = b := by
  rcases (exp_real_mul_I_eq_exp_iff a b).mp hexp with ⟨k, hk⟩
  have h2pi : 0 < 2 * Real.pi := by linarith only [Real.pi_pos]
  have hlo : -(2 * Real.pi) < a - b := by
    rcases hlt2 with h | h <;> linarith only [ha.1, hb.2, h]
  have hhi : a - b < 2 * Real.pi := by
    rcases hlt with h | h <;> linarith only [ha.2, hb.1, h]
  have hk1i : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by nlinarith only [h2pi, hlo, hk])
  have hk2i : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < (1 : ℝ) by nlinarith only [h2pi, hhi, hk])
  have hk0 : k = 0 := by omega
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hk
  linarith only [hk]

/-- **Theorem 2 (`full_burst_mf_global_identifiability`)**:
1. Under `∀ t, p t ≠ 0`, consecutive-lag matching uniquely identifies `exp(i * ω)` and `ω ∈ (-π, π]`;
2. For any even window `W = 2 * H ≥ 4`, matching `fullBurstObs` uniquely identifies
   `(ν, q, Δφ) ∈ [-π, π) × {+1, -1} × [-π, π)`. -/
theorem full_burst_mf_global_identifiability :
    (∀ (L : ℕ) (p : Fin (L + 1) → ℂ) (φ φ' ω ω' : ℝ) (t : Fin L),
      p t.castSucc ≠ 0 → p t.succ ≠ 0 →
      p t.castSucc * Complex.exp (((φ' + ω' * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) =
        p t.castSucc * Complex.exp (((φ + ω * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) →
      p t.succ * Complex.exp (((φ' + ω' * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
        p t.succ * Complex.exp (((φ + ω * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) →
      Complex.exp ((ω' : ℂ) * Complex.I) = Complex.exp ((ω : ℂ) * Complex.I) ∧
      (-Real.pi < ω ∧ ω ≤ Real.pi → -Real.pi < ω' ∧ ω' ≤ Real.pi → ω' = ω)) ∧
    (∀ (H : ℕ) (_ : 2 ≤ H) (p : Fin (2 * H) → ℂ)
      (Δφ Δφ' ν ν' : ℝ) (q q' : ℤ),
      (∀ t : Fin (2 * H), p t ≠ 0) →
      (q = 1 ∨ q = -1) → (q' = 1 ∨ q' = -1) →
      (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
      (-Real.pi ≤ Δφ ∧ Δφ < Real.pi) → (-Real.pi ≤ Δφ' ∧ Δφ' < Real.pi) →
      (∀ t : Fin (2 * H), fullBurstObs H p Δφ' ν' q' t = fullBurstObs H p Δφ ν q t) →
      ν' = ν ∧ q' = q ∧ Δφ' = Δφ) := by
  constructor
  · intro _ p φ φ' ω ω' t hp0 hp1 h0 h1
    have h0' := mul_left_cancel₀ hp0 h0
    have h1' := mul_left_cancel₀ hp1 h1
    have hstep : ∀ (a b : ℝ),
        Complex.exp (((a + b * ((t.val + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((a + b * (t.val : ℝ) : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((b : ℂ) * Complex.I) := fun a b => by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      have harg : a + b * ((t.val + 1 : ℕ) : ℝ) = (a + b * (t.val : ℝ)) + b := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [harg]
    rw [hstep φ' ω', hstep φ ω, h0'] at h1'
    have hexp := mul_left_cancel₀ (exp_real_mul_I_ne_zero _) h1'
    exact ⟨hexp, fun hω hω' =>
      unique_in_mod_2pi ⟨hω'.1.le, hω'.2⟩ ⟨hω.1.le, hω.2⟩ (Or.inr hω.1) (Or.inr hω'.1) hexp⟩
  · intro H hH p Δφ Δφ' ν ν' q q' hp _ _ hν hν' hφ hφ' heq
    let t0 : Fin (2 * H) := ⟨0, by omega⟩
    let t1 : Fin (2 * H) := ⟨1, by omega⟩
    let tH : Fin (2 * H) := ⟨H, by omega⟩
    have h0 := heq t0
    have h1 := heq t1
    have hH_eq := heq tH
    unfold fullBurstObs at h0 h1 hH_eq
    rw [ite_eq_left (by dsimp only [t0]; omega), ite_eq_left (by dsimp only [t0]; omega),
      mul_one, mul_one] at h0
    rw [ite_eq_left (by dsimp only [t1]; omega), ite_eq_left (by dsimp only [t1]; omega),
      mul_one, mul_one] at h1
    rw [ite_eq_right (by dsimp only [tH]; omega), ite_eq_right (by dsimp only [tH]; omega)] at hH_eq
    have he0 := mul_left_cancel₀ (hp t0) h0
    have he1 := mul_left_cancel₀ (hp t1) h1
    have htau_step : ∀ (a b : ℝ),
        Complex.exp (((a + b * centeredTau H t1 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((a + b * centeredTau H t0 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((b : ℂ) * Complex.I) := fun a b => by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      have hd : a + b * centeredTau H t1 = (a + b * centeredTau H t0) + b := by
        unfold centeredTau; dsimp only [t0, t1]; push_cast; ring
      rw [hd]
    rw [htau_step Δφ' ν', htau_step Δφ ν, he0] at he1
    have hν_eq := unique_in_mod_2pi ⟨hν'.1, hν'.2.le⟩ ⟨hν.1, hν.2.le⟩ (Or.inl hν'.2) (Or.inl hν.2)
      (mul_left_cancel₀ (exp_real_mul_I_ne_zero _) he1)
    subst hν_eq
    have hexp_φ : Complex.exp ((Δφ' : ℂ) * Complex.I) = Complex.exp ((Δφ : ℂ) * Complex.I) := by
      have hf : ∀ a : ℝ,
          Complex.exp (((a + ν' * centeredTau H t0 : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((a : ℂ) * Complex.I) *
              Complex.exp (((ν' * centeredTau H t0 : ℝ) : ℂ) * Complex.I) := fun a => by
        rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      rw [hf Δφ', hf Δφ] at he0
      exact mul_right_cancel₀ (exp_real_mul_I_ne_zero _) he0
    have hφ_eq := unique_in_mod_2pi ⟨hφ'.1, hφ'.2.le⟩ ⟨hφ.1, hφ.2.le⟩ (Or.inl hφ'.2) (Or.inl hφ.2)
      hexp_φ
    subst hφ_eq
    rw [mul_assoc, mul_assoc] at hH_eq
    have hq_c : (q' : ℂ) = (q : ℂ) :=
      mul_left_cancel₀ (exp_real_mul_I_ne_zero _) (mul_left_cancel₀ (hp tH) hH_eq)
    exact ⟨rfl, by exact_mod_cast hq_c, rfl⟩

/-- Noiseless `MF` correlation sum `S(δ, s) = ∑_t s^{1_{t ≥ H}} exp(-i * δ * τ[t])`. -/
noncomputable def corrSum (H : ℕ) (δ : ℝ) (s : ℤ) : ℂ :=
  ∑ t : Fin (2 * H),
    (if t.val < H then (1 : ℂ) else (s : ℂ)) *
      Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)

/-- Real main-branch correlation sum `S₀(δ) = ∑_t cos(δ * τ[t])`. -/
noncomputable def mfS0 (H : ℕ) (δ : ℝ) : ℝ :=
  ∑ t : Fin (2 * H), Real.cos (δ * centeredTau H t)

/-- First derivative factor `S₁(δ) = ∑_t τ[t] * sin(δ * τ[t])` (`S₀' = -S₁`). -/
noncomputable def mfS1 (H : ℕ) (δ : ℝ) : ℝ :=
  ∑ t : Fin (2 * H), centeredTau H t * Real.sin (δ * centeredTau H t)

/-- Second derivative factor `S₂(δ) = -∑_t τ[t]² * cos(δ * τ[t])` (`S₀'' = S₂`). -/
noncomputable def mfS2 (H : ℕ) (δ : ℝ) : ℝ :=
  -∑ t : Fin (2 * H), centeredTau H t ^ 2 * Real.cos (δ * centeredTau H t)

/-- Exact second derivative `J''(δ) = 2 * (S₁(δ)² + S₀(δ) * S₂(δ))` of `J(δ) = S₀(δ)²`. -/
noncomputable def mfJ2 (H : ℕ) (δ : ℝ) : ℝ :=
  2 * (mfS1 H δ ^ 2 + mfS0 H δ * mfS2 H δ)

/-- Elementary `8W`-FFT main-lobe lower-bound constant `c₀ = 1 - (π / 16)² / 6 ≈ 0.993574`. -/
noncomputable def mfC0 : ℝ :=
  1 - (Real.pi / 16) ^ 2 / 6

private lemma centeredTau_rev (H : ℕ) (t : Fin (2 * H)) :
    centeredTau H t.rev = -centeredTau H t := by
  have hrev := Fin.val_rev t
  have hadd : t.rev.val + t.val + 1 = 2 * H := by omega
  have hr : (t.rev.val : ℝ) + (t.val : ℝ) + 1 = 2 * (H : ℝ) := by exact_mod_cast hadd
  unfold centeredTau
  linarith only [hr]

private lemma abs_centeredTau_lt (H : ℕ) (t : Fin (2 * H)) :
    |centeredTau H t| < (H : ℝ) := by
  have ht : (t.val : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast t.isLt
  have hlo : (0 : ℝ) ≤ (t.val : ℝ) := Nat.cast_nonneg t.val
  unfold centeredTau
  exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [ht]⟩

private lemma tauSumSq_eq (H : ℕ) :
    (∑ t : Fin (2 * H), centeredTau H t ^ 2) =
      (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 := by
  have hrange : ∀ m : ℕ,
      (∑ k ∈ Finset.range (2 * m), ((k : ℝ) - (m : ℝ) + 1 / 2) ^ 2) =
        (2 * (m : ℝ)) * ((2 * (m : ℝ)) ^ 2 - 1) / 12 := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ']
        have hmid :
            (∑ k ∈ Finset.range (2 * m),
              (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) =
            ∑ k ∈ Finset.range (2 * m), ((k : ℝ) - (m : ℝ) + 1 / 2) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by
            simp only [Nat.cast_add, Nat.cast_one]; ring
        rw [hmid, ih]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
        ring
  unfold centeredTau
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) - (H : ℝ) + 1 / 2) ^ 2) (2 * H)]
  exact hrange H

private lemma corrSum_one_eq_mfS0 (H : ℕ) (δ : ℝ) :
    (corrSum H δ 1).re = mfS0 H δ ∧ (corrSum H δ 1).im = 0 := by
  have hrew : corrSum H δ 1 =
      ∑ t : Fin (2 * H), Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I) := by
    unfold corrSum
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : t.val < H
    · rw [ite_eq_left h, one_mul]
    · rw [ite_eq_right h, Int.cast_one, one_mul]
  constructor
  · rw [hrew, Complex.re_sum]
    unfold mfS0
    exact Finset.sum_congr rfl fun t _ => by
      rw [exp_real_mul_I_re, show -δ * centeredTau H t = -(δ * centeredTau H t) by ring, Real.cos_neg]
  · rw [hrew, Complex.im_sum]
    have him_eq :
        (∑ t : Fin (2 * H), (Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)).im) =
          ∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t) :=
      Finset.sum_congr rfl fun _ _ => exp_real_mul_I_im _
    have hbij :
        (∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t)) =
          ∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t.rev) :=
      Finset.sum_bij' (fun t _ => t.rev) (fun t _ => t.rev)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun t _ => Fin.rev_rev t) (fun t _ => Fin.rev_rev t)
        (fun t _ => by rw [Fin.rev_rev])
    have hneg :
        (∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t.rev)) =
          -(∑ t : Fin (2 * H), Real.sin (-δ * centeredTau H t)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => by
        rw [centeredTau_rev, show -δ * -centeredTau H t = -(-δ * centeredTau H t) by ring,
          Real.sin_neg]
    rw [him_eq]
    linarith only [hbij, hneg]

private lemma mfC0_bounds : (0.993574 : ℝ) < mfC0 ∧ mfC0 < (0.99357486 : ℝ) := by
  rcases pi_bounds_d4 with ⟨hlo, hhi⟩
  unfold mfC0
  have hrew : (Real.pi / 16) ^ 2 / 6 = Real.pi ^ 2 / 1536 := by ring
  rw [hrew]
  have hsq_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith only [Real.pi_pos, hhi]
  have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith only [Real.pi_pos, hlo]
  exact ⟨by linarith only [hsq_hi], by linarith only [hsq_lo]⟩

private lemma mfS0_lower_bound {H : ℕ} (hH : 8 ≤ H) {δ : ℝ}
    (hδ : |δ| ≤ Real.pi / (16 * (H : ℝ))) :
    mfC0 * (2 * (H : ℝ)) ≤ mfS0 H δ := by
  have hH_r : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_r]
  have hstep : mfS0 H δ ≥
      (2 * (H : ℝ)) - δ ^ 2 / 2 * (∑ t : Fin (2 * H), centeredTau H t ^ 2) := by
    unfold mfS0
    have hsum : (∑ t : Fin (2 * H), (1 - δ ^ 2 / 2 * centeredTau H t ^ 2)) ≤
        ∑ t : Fin (2 * H), Real.cos (δ * centeredTau H t) :=
      Finset.sum_le_sum fun t _ => by
        have hc := cos_ge_taylor2 (δ * centeredTau H t)
        linarith only [hc, show (δ * centeredTau H t) ^ 2 / 2 = δ ^ 2 / 2 * centeredTau H t ^ 2 by ring]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat] at hsum
    exact hsum
  rw [tauSumSq_eq H] at hstep
  have hδ_sq : δ ^ 2 ≤ (Real.pi / (16 * (H : ℝ))) ^ 2 := by
    rw [← sq_abs δ]; nlinarith only [abs_nonneg δ, hδ]
  have hτ_le : (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 ≤ (2 * (H : ℝ)) * ((H : ℝ) ^ 2 / 3) := by
    nlinarith only [hH_pos]
  have hτ_nn : 0 ≤ (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 := by
    have h1 : (1 : ℝ) ≤ (2 * (H : ℝ)) ^ 2 := by nlinarith only [hH_r]
    nlinarith only [hH_pos, h1]
  have hprod :
      δ ^ 2 / 2 * ((2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12) ≤
        ((Real.pi / (16 * (H : ℝ))) ^ 2 / 2) * ((2 * (H : ℝ)) * ((H : ℝ) ^ 2 / 3)) :=
    mul_le_mul (by linarith only [hδ_sq]) hτ_le hτ_nn (by positivity)
  have hsimp :
      ((Real.pi / (16 * (H : ℝ))) ^ 2 / 2) * ((2 * (H : ℝ)) * ((H : ℝ) ^ 2 / 3)) =
        (Real.pi / 16) ^ 2 / 6 * (2 * (H : ℝ)) := by
    field_simp [hH_pos.ne']; ring
  unfold mfC0
  linarith only [hstep, hprod, hsimp]

private lemma corrSum_neg_telescoping (H : ℕ) (δ : ℝ) :
    2 * |Real.sin (δ / 2)| * ‖corrSum H δ (-1)‖ = 4 * Real.sin ((H : ℝ) * δ / 2) ^ 2 := by
  have hfac :
      corrSum H δ (-1) =
        (1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
          ∑ k ∈ Finset.range H,
            Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) := by
    have hcast : corrSum H δ (-1) =
        ∑ t : Fin (2 * H),
          (if t.val < H then (1 : ℂ) else (-1 : ℂ)) *
            Complex.exp (((-δ * ((t.val : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) := by
      unfold corrSum centeredTau
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : t.val < H
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Int.cast_neg, Int.cast_one]
    rw [hcast, Fin.sum_univ_eq_sum_range
      (fun k => (if k < H then (1 : ℂ) else (-1 : ℂ)) *
        Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) (2 * H),
      show 2 * H = H + H by omega, Finset.sum_range_add]
    have hL :
        (∑ k ∈ Finset.range H, (if k < H then (1 : ℂ) else (-1 : ℂ)) *
            Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
          ∑ k ∈ Finset.range H,
            Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) :=
      Finset.sum_congr rfl fun k hk => by rw [ite_eq_left (Finset.mem_range.mp hk), one_mul]
    have hR :
        (∑ k ∈ Finset.range H, (if H + k < H then (1 : ℂ) else (-1 : ℂ)) *
            Complex.exp (((-δ * (((H + k : ℕ) : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
          -Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I) *
            ∑ k ∈ Finset.range H,
              Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ite_eq_right (by omega)]
      have harg : -δ * (((H + k : ℕ) : ℝ) - (H : ℝ) + 1 / 2) =
          -(H : ℝ) * δ + -δ * ((k : ℝ) - (H : ℝ) + 1 / 2) := by rw [Nat.cast_add]; ring
      rw [harg, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    rw [hL, hR]; ring
  have htele : ∀ (m : ℕ) (c : ℝ),
      (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) *
          (∑ k ∈ Finset.range m,
            Complex.exp (((-δ * ((k : ℝ) + c + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-δ * c : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-δ * ((m : ℝ) + c) : ℝ) : ℂ) * Complex.I) := fun m c => by
    induction m with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, zero_add, sub_self]
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, sub_mul, ← Complex.exp_add, ← Complex.exp_add,
          ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
          show δ / 2 + -δ * ((m : ℝ) + c + 1 / 2) = -δ * ((m : ℝ) + c) by ring,
          show -(δ / 2) + -δ * ((m : ℝ) + c + 1 / 2) = -δ * (((m + 1 : ℕ) : ℝ) + c) by
            rw [Nat.cast_add, Nat.cast_one]; ring]
        ring
  have hprod :
      (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) * corrSum H δ (-1) =
      (1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp ((((H : ℝ) * δ : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [hfac]
    have hsum_rw :
        (∑ k ∈ Finset.range H,
          Complex.exp (((-δ * ((k : ℝ) - (H : ℝ) + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
        ∑ k ∈ Finset.range H,
          Complex.exp (((-δ * ((k : ℝ) + (-(H : ℝ)) + 1 / 2) : ℝ) : ℂ) * Complex.I) :=
      Finset.sum_congr rfl fun k _ => by
        rw [show (k : ℝ) - (H : ℝ) + 1 / 2 = (k : ℝ) + (-(H : ℝ)) + 1 / 2 by ring]
    rw [hsum_rw,
      show (Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) *
          ((1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
            ∑ k ∈ Finset.range H,
              Complex.exp (((-δ * ((k : ℝ) + (-(H : ℝ)) + 1 / 2) : ℝ) : ℂ) * Complex.I)) =
        (1 - Complex.exp (((-(H : ℝ) * δ : ℝ) : ℂ) * Complex.I)) *
          ((Complex.exp (((δ / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((-(δ / 2) : ℝ) : ℂ) * Complex.I)) *
            ∑ k ∈ Finset.range H,
              Complex.exp (((-δ * ((k : ℝ) + (-(H : ℝ)) + 1 / 2) : ℝ) : ℂ) * Complex.I)) by ring,
      htele H (-(H : ℝ)),
      show -δ * (-(H : ℝ)) = (H : ℝ) * δ by ring,
      show -δ * ((H : ℝ) + -(H : ℝ)) = 0 by ring,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hn := congrArg (fun z : ℂ => ‖z‖) hprod
  rw [Complex.norm_mul, Complex.norm_mul, complex_norm_exp_sub_exp_neg (δ / 2),
    show (-(H : ℝ) * δ : ℝ) = -((H : ℝ) * δ) by ring,
    complex_norm_one_sub_exp_neg ((H : ℝ) * δ),
    complex_norm_exp_sub_one ((H : ℝ) * δ)] at hn
  have hsq :
      (2 * |Real.sin ((H : ℝ) * δ / 2)|) * (2 * |Real.sin ((H : ℝ) * δ / 2)|) =
        4 * Real.sin ((H : ℝ) * δ / 2) ^ 2 := by
    nlinarith only [sq_abs (Real.sin ((H : ℝ) * δ / 2))]
  linarith only [hn, hsq]

private lemma corrSum_neg_norm_shift_2pi (H : ℕ) (δ : ℝ) (k : ℤ) :
    ‖corrSum H (δ - (k : ℝ) * (2 * Real.pi)) (-1)‖ = ‖corrSum H δ (-1)‖ := by
  have hpar_val : Complex.exp ((((k : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I) =
      if k % 2 = 0 then (1 : ℂ) else (-1 : ℂ) := by
    by_cases hev : k % 2 = 0
    · rw [ite_eq_left hev]
      have hk_r : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast (show k = 2 * (k / 2) by omega)
      rw [show (k : ℝ) * Real.pi = ((k / 2 : ℤ) : ℝ) * (2 * Real.pi) by rw [hk_r]; ring]
      exact exp_int_two_pi_mul_I (k / 2)
    · rw [ite_eq_right hev]
      have hk_r : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (show k = 2 * (k / 2) + 1 by omega)
      rw [show (k : ℝ) * Real.pi = ((k / 2 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi by rw [hk_r]; ring,
        Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (k / 2),
        Complex.exp_pi_mul_I, one_mul]
  have hfac :
      corrSum H (δ - (k : ℝ) * (2 * Real.pi)) (-1) =
        (if k % 2 = 0 then (1 : ℂ) else (-1 : ℂ)) * corrSum H δ (-1) := by
    unfold corrSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have harg : -(δ - (k : ℝ) * (2 * Real.pi)) * centeredTau H t =
        (((k * (t.val : ℤ) - k * (H : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) +
          ((k : ℝ) * Real.pi) + (-δ * centeredTau H t) := by
      unfold centeredTau; push_cast; ring
    rw [harg, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul,
      Complex.exp_add, Complex.exp_add, exp_int_two_pi_mul_I, one_mul, hpar_val]
    ring
  rw [hfac, Complex.norm_mul]
  by_cases hev : k % 2 = 0
  · rw [ite_eq_left hev, norm_one, one_mul]
  · rw [ite_eq_right hev, norm_neg, norm_one, one_mul]

private lemma corrSum_neg_norm_neg (H : ℕ) (δ : ℝ) :
    ‖corrSum H (-δ) (-1)‖ = ‖corrSum H δ (-1)‖ := by
  have hconj : corrSum H (-δ) (-1) = starRingEnd ℂ (corrSum H δ (-1)) := by
    unfold corrSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, conj_exp_mul_I]
    have hcoeff :
        starRingEnd ℂ (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) =
          if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ) := by
      by_cases h : t.val < H
      · rw [ite_eq_left h, map_one]
      · rw [ite_eq_right h, Int.cast_neg, Int.cast_one, map_neg, map_one]
    rw [hcoeff, show -(-δ * centeredTau H t) = - -δ * centeredTau H t by ring]
  rw [hconj, Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
    Complex.conj_re, Complex.conj_im]
  ring_nf

private lemma wrong_branch_ceil_Icc {H : ℕ} (hH : 8 ≤ H) (δ : ℝ) :
    ‖corrSum H δ (-1)‖ ≤ (3 / 4 : ℝ) * (2 * (H : ℝ)) := by
  have hH_r : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_r]
  rcases pi_bounds_d4 with ⟨hpi_lo, _⟩
  have hc0_lo : (0.993574 : ℝ) < mfC0 := mfC0_bounds.1
  let k : ℤ := Int.floor (δ / (2 * Real.pi) + 1 / 2)
  let r : ℝ := δ - (k : ℝ) * (2 * Real.pi)
  have h2pi_pos : 0 < 2 * Real.pi := by linarith only [Real.pi_pos]
  have hlo_m : (k : ℝ) * (2 * Real.pi) ≤ (δ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) :=
    mul_le_mul_of_nonneg_right (Int.floor_le _) h2pi_pos.le
  have hhi_m : (δ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) < ((k : ℝ) + 1) * (2 * Real.pi) :=
    mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) h2pi_pos
  have hsimp : (δ / (2 * Real.pi) + 1 / 2) * (2 * Real.pi) = δ + Real.pi := by
    rw [add_mul, div_mul_cancel₀ δ h2pi_pos.ne']; ring
  rw [hsimp] at hlo_m hhi_m
  rw [show ((k : ℝ) + 1) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 2 * Real.pi by ring] at hhi_m
  have hr_abs_le : |r| ≤ Real.pi :=
    abs_le.mpr ⟨by change -Real.pi ≤ δ - (k : ℝ) * (2 * Real.pi); linarith only [hlo_m],
                by change δ - (k : ℝ) * (2 * Real.pi) ≤ Real.pi; linarith only [hhi_m]⟩
  have hnorm_eq : ‖corrSum H δ (-1)‖ = ‖corrSum H |r| (-1)‖ := by
    rw [← corrSum_neg_norm_shift_2pi H δ k]
    by_cases hr : 0 ≤ r
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg (lt_of_not_ge hr), corrSum_neg_norm_neg]
  rw [hnorm_eq]
  set x : ℝ := |r| / 2
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx_pi2 : x ≤ Real.pi / 2 := by dsimp only [x]; linarith only [hr_abs_le]
  by_cases hx_zero : x = 0
  · rw [show |r| = 0 by dsimp only [x] at hx_zero; linarith only [hx_zero]]
    have hzero_sum : corrSum H 0 (-1) = 0 := by
      unfold corrSum
      have hraw :
          (∑ j : Fin (2 * H),
            (if j.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
              Complex.exp (((-(0 : ℝ) * centeredTau H j : ℝ) : ℂ) * Complex.I)) =
          ∑ j : Fin (2 * H), (if j.val < H then (1 : ℂ) else (-1 : ℂ)) :=
        Finset.sum_congr rfl fun j _ => by
          rw [show (-(0 : ℝ) * centeredTau H j : ℝ) = 0 by ring, Complex.ofReal_zero, zero_mul,
            Complex.exp_zero, mul_one]
          by_cases hj : j.val < H
          · rw [ite_eq_left hj, ite_eq_left hj]
          · rw [ite_eq_right hj, ite_eq_right hj, Int.cast_neg, Int.cast_one]
      rw [hraw, Fin.sum_univ_eq_sum_range (fun j => if j < H then (1 : ℂ) else (-1 : ℂ)) (2 * H),
        show 2 * H = H + H by omega, Finset.sum_range_add]
      have hL0 : (∑ j ∈ Finset.range H, if j < H then (1 : ℂ) else (-1 : ℂ)) = (H : ℂ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))
          (fun j hj => ite_eq_left (Finset.mem_range.mp hj)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hR0 : (∑ j ∈ Finset.range H, if H + j < H then (1 : ℂ) else (-1 : ℂ)) = -(H : ℂ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℂ)) (fun j _ => ite_eq_right (by omega)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one]
      rw [hL0, hR0]; ring
    rw [hzero_sum, norm_zero]; positivity
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hsinx_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith only [hx_pi2, Real.pi_pos])
    have htele := corrSum_neg_telescoping H |r|
    have hnorm_div : ‖corrSum H |r| (-1)‖ = 2 * Real.sin ((H : ℝ) * x) ^ 2 / Real.sin x := by
      rw [show |r| / 2 = x from rfl,
        show (H : ℝ) * |r| / 2 = (H : ℝ) * x by dsimp only [x]; ring,
        abs_of_pos hsinx_pos] at htele
      rw [eq_div_iff hsinx_pos.ne']
      linarith only [htele]
    rw [hnorm_div, div_le_iff₀ hsinx_pos]
    by_cases htail : Real.pi / (2 * (H : ℝ)) ≤ x
    · have hbase_le : Real.pi / (2 * (H : ℝ)) ≤ Real.pi / 16 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith only [hH_r])
      have hsin_mono := sin_monotone_Icc_pi_div_two (by positivity) htail hx_pi2
      have hsin_lb : Real.pi / (2 * (H : ℝ)) * mfC0 ≤ Real.sin (Real.pi / (2 * (H : ℝ))) := by
        have ht := sin_ge_taylor3 (by positivity : 0 ≤ Real.pi / (2 * (H : ℝ)))
        have hbp : 0 < Real.pi / (2 * (H : ℝ)) := by positivity
        have hsq : (Real.pi / (2 * (H : ℝ))) ^ 2 ≤ (Real.pi / 16) ^ 2 := by
          nlinarith only [hbp, hbase_le]
        have h2 := mul_le_mul_of_nonneg_left (show 1 - (Real.pi / 16) ^ 2 / 6 ≤
          1 - (Real.pi / (2 * (H : ℝ))) ^ 2 / 6 by linarith only [hsq]) hbp.le
        unfold mfC0
        linarith only [ht, h2, show Real.pi / (2 * (H : ℝ)) - (Real.pi / (2 * (H : ℝ))) ^ 3 / 6 =
          Real.pi / (2 * (H : ℝ)) * (1 - (Real.pi / (2 * (H : ℝ))) ^ 2 / 6) by ring]
      have hHsin : (Real.pi / 2) * mfC0 ≤ (H : ℝ) * Real.sin x := by
        have hmul := mul_le_mul_of_nonneg_left (le_trans hsin_lb hsin_mono) hH_pos.le
        rwa [show (H : ℝ) * (Real.pi / (2 * (H : ℝ)) * mfC0) = (Real.pi / 2) * mfC0 by
          field_simp [hH_pos.ne']] at hmul
      have hsin_sq_le_one : Real.sin ((H : ℝ) * x) ^ 2 ≤ 1 := by
        nlinarith only [Real.sin_sq_add_cos_sq ((H : ℝ) * x), sq_nonneg (Real.cos ((H : ℝ) * x))]
      have hcoef : (2 : ℝ) ≤ (3 / 2 : ℝ) * ((Real.pi / 2) * mfC0) := by
        nlinarith only [hpi_lo, hc0_lo]
      linarith only [hsin_sq_le_one, hcoef, hHsin]
    · set u : ℝ := (H : ℝ) * x
      have hu_pos : 0 < u := mul_pos hH_pos hx_pos
      have hx_lt : x < Real.pi / (2 * (H : ℝ)) := lt_of_not_ge htail
      have hu_lt_pi2 : u < Real.pi / 2 := by
        have hmul := mul_lt_mul_of_pos_left hx_lt hH_pos
        rwa [show (H : ℝ) * (Real.pi / (2 * (H : ℝ))) = Real.pi / 2 by
          field_simp [hH_pos.ne']] at hmul
      have hx_le_16 : x ≤ Real.pi / 16 :=
        le_trans hx_lt.le (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith only [hH_r]))
      have hsinx_lb : x * mfC0 ≤ Real.sin x := by
        have ht := sin_ge_taylor3 hx0
        have hsq : x ^ 2 ≤ (Real.pi / 16) ^ 2 := by nlinarith only [hx0, hx_le_16]
        have h2 := mul_le_mul_of_nonneg_left
          (show 1 - (Real.pi / 16) ^ 2 / 6 ≤ 1 - x ^ 2 / 6 by linarith only [hsq]) hx0
        unfold mfC0
        linarith only [ht, h2, show x - x ^ 3 / 6 = x * (1 - x ^ 2 / 6) by ring]
      have hHsinx : u * mfC0 ≤ (H : ℝ) * Real.sin x := by
        have hmul := mul_le_mul_of_nonneg_left hsinx_lb hH_pos.le
        rwa [show (H : ℝ) * (x * mfC0) = u * mfC0 by dsimp only [u]; ring] at hmul
      have hsinu_bound : Real.sin u ^ 2 ≤ (3 / 4 : ℝ) * mfC0 * u := by
        by_cases hmid : u ≤ (1.35 : ℝ)
        · have hsin_nn : 0 ≤ Real.sin u :=
            (Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith only [hu_lt_pi2, Real.pi_pos])).le
          have hs5 := sin_le_taylor5 hu_pos.le
          have hu2_le : u ^ 2 ≤ (1.35 : ℝ) ^ 2 := by nlinarith only [hu_pos, hmid]
          let c : ℝ := 151 / 1000
          let t : ℝ := c * u ^ 2
          have ht_le1 : t ≤ 1 := by dsimp only [t, c]; linarith only [hu2_le]
          have hs_quad : Real.sin u ≤ u * (1 - t) := by
            have hinner : 0 ≤ (1 / 6 - c) - u ^ 2 / 120 := by
              dsimp only [c]; linarith only [hu2_le]
            have hrem : 0 ≤ u ^ 3 * ((1 / 6 - c) - u ^ 2 / 120) :=
              mul_nonneg (by positivity) hinner
            calc Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := hs5
              _ ≤ u - u ^ 3 / 6 + u ^ 5 / 120 + u ^ 3 * ((1 / 6 - c) - u ^ 2 / 120) :=
                  le_add_of_nonneg_right hrem
              _ = u * (1 - t) := by dsimp only [t]; ring
          have hsq_u : Real.sin u ^ 2 ≤ u ^ 2 * (1 - t) ^ 2 := by
            have h1 : 0 ≤ u * (1 - t) := mul_nonneg hu_pos.le (by linarith only [ht_le1])
            nlinarith only [hsin_nn, hs_quad, h1]
          have hpoly_id :
              (256 : ℝ) - 3125 * t * (1 - t) ^ 4 =
                (5 * t - 1) ^ 2 * (5 * (1 - t) * ((5 * t - 13 / 2) ^ 2 + 23 / 4) + 16) := by
            ring
          have hfac_nn : 0 ≤ (5 * t - 1) ^ 2 *
              (5 * (1 - t) * ((5 * t - 13 / 2) ^ 2 + 23 / 4) + 16) := by
            have h1 : 0 ≤ 1 - t := by linarith only [ht_le1]
            have h2 : 0 ≤ (5 * t - 13 / 2) ^ 2 + 23 / 4 := by positivity
            positivity
          have hpoly_nn : t * (1 - t) ^ 4 ≤ (256 / 3125 : ℝ) := by
            linarith only [hpoly_id, hfac_nn]
          have hlhs_sq : (u * (1 - t) ^ 2) ^ 2 ≤ (2048 / 3775 : ℝ) := by
            have hrew : (u * (1 - t) ^ 2) ^ 2 = (t * (1 - t) ^ 4) / c := by
              dsimp only [t, c]
              field_simp [(by norm_num : (151 / 1000 : ℝ) ≠ 0)]
            rw [hrew]; dsimp only [c]; linarith only [hpoly_nn]
          have hrhs_sq : (2048 / 3775 : ℝ) ≤ ((3 / 4 : ℝ) * mfC0) ^ 2 := by
            nlinarith only [hc0_lo]
          have hu_bd : u * (1 - t) ^ 2 ≤ (3 / 4 : ℝ) * mfC0 := by
            by_contra hgt
            have h0 : 0 ≤ u * (1 - t) ^ 2 := by positivity
            have h1 : 0 ≤ (3 / 4 : ℝ) * mfC0 := by linarith only [hc0_lo]
            nlinarith only [h0, h1, hgt, hlhs_sq, hrhs_sq]
          have hmul_u := mul_le_mul_of_nonneg_left hu_bd hu_pos.le
          rw [show u * (u * (1 - t) ^ 2) = u ^ 2 * (1 - t) ^ 2 by ring] at hmul_u
          linarith only [hsq_u, hmul_u]
        · have hu_ge : (1.35 : ℝ) < u := lt_of_not_ge hmid
          have hsin_sq_le_one : Real.sin u ^ 2 ≤ 1 := by
            nlinarith only [Real.sin_sq_add_cos_sq u, sq_nonneg (Real.cos u)]
          have hcmp : (1 : ℝ) ≤ (3 / 4 : ℝ) * mfC0 * 1.35 := by linarith only [hc0_lo]
          have hmul : (3 / 4 : ℝ) * mfC0 * 1.35 ≤ (3 / 4 : ℝ) * mfC0 * u :=
            mul_le_mul_of_nonneg_left hu_ge.le (by linarith only [hc0_lo])
          linarith only [hsin_sq_le_one, hcmp, hmul]
      linarith only [hsinu_bound, hHsinx]

private lemma mf_concavity_on_grid {H : ℕ} (hH : 8 ≤ H) {δ : ℝ}
    (hδ : |δ| ≤ Real.pi / (16 * (H : ℝ))) :
    HasDerivAt (fun x : ℝ => mfS0 H x ^ 2) (-2 * mfS0 H δ * mfS1 H δ) δ ∧
    HasDerivAt (fun x : ℝ => -2 * mfS0 H x * mfS1 H x) (mfJ2 H δ) δ ∧
    mfS1 H δ ^ 2 * 74 < -(mfS0 H δ * mfS2 H δ) ∧
    mfJ2 H δ < 0 := by
  have hH_r : (8 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by linarith only [hH_r]
  rcases pi_bounds_d4 with ⟨_, hpi_hi⟩
  have hS0_deriv : ∀ x : ℝ, HasDerivAt (mfS0 H) (-mfS1 H x) x := fun x =>
    hasDerivAt_of_eq
      (HasDerivAt.fun_sum (u := Finset.univ) fun t _ => by
        have hin : HasDerivAt (fun u : ℝ => u * centeredTau H t) (centeredTau H t) x :=
          hasDerivAt_of_eq ((hasDerivAt_id x).mul_const (centeredTau H t))
            (fun _ => rfl) (one_mul _)
        exact hasDerivAt_of_eq ((Real.hasDerivAt_cos (x * centeredTau H t)).comp x hin)
          (fun _ => rfl) (by ring : -Real.sin (x * centeredTau H t) * centeredTau H t =
            -(centeredTau H t * Real.sin (x * centeredTau H t))))
      (fun _ => rfl) (by unfold mfS1; rw [Finset.sum_neg_distrib])
  have hS1_deriv : ∀ x : ℝ, HasDerivAt (mfS1 H) (-mfS2 H x) x := fun x =>
    hasDerivAt_of_eq
      (HasDerivAt.fun_sum (u := Finset.univ) fun t _ => by
        have hin : HasDerivAt (fun u : ℝ => u * centeredTau H t) (centeredTau H t) x :=
          hasDerivAt_of_eq ((hasDerivAt_id x).mul_const (centeredTau H t))
            (fun _ => rfl) (one_mul _)
        exact hasDerivAt_of_eq
          (((Real.hasDerivAt_sin (x * centeredTau H t)).comp x hin).const_mul (centeredTau H t))
          (fun _ => rfl) (by ring : centeredTau H t * (Real.cos (x * centeredTau H t) *
            centeredTau H t) = centeredTau H t ^ 2 * Real.cos (x * centeredTau H t)))
      (fun _ => rfl) (by unfold mfS2; exact (neg_neg _).symm)
  have hd1 : HasDerivAt (fun x : ℝ => mfS0 H x ^ 2) (-2 * mfS0 H δ * mfS1 H δ) δ :=
    hasDerivAt_of_eq ((hS0_deriv δ).mul (hS0_deriv δ))
      (fun x => by change mfS0 H x ^ 2 = mfS0 H x * mfS0 H x; ring) (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => -2 * mfS0 H x * mfS1 H x) (mfJ2 H δ) δ :=
    hasDerivAt_of_eq (((hS0_deriv δ).const_mul (-2 : ℝ)).mul (hS1_deriv δ))
      (fun _ => rfl) (by unfold mfJ2; ring)
  set clb : ℝ := 1 - (3.1416 / 16 : ℝ) ^ 2 / 2
  have hclb_pos : 0 < clb := by dsimp only [clb]; norm_num
  have hcos_pt : ∀ t : Fin (2 * H), clb ≤ Real.cos (δ * centeredTau H t) := fun t => by
    have hdt : |δ * centeredTau H t| ≤ (3.1416 / 16 : ℝ) := by
      rw [abs_mul]
      have h1 := mul_le_mul hδ (abs_centeredTau_lt H t).le (abs_nonneg _) (by positivity)
      rw [show (Real.pi / (16 * (H : ℝ))) * (H : ℝ) = Real.pi / 16 by
        field_simp [hH_pos.ne']] at h1
      linarith only [h1, hpi_hi]
    have hsq : (δ * centeredTau H t) ^ 2 ≤ (3.1416 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs (δ * centeredTau H t)]; nlinarith only [abs_nonneg (δ * centeredTau H t), hdt]
    dsimp only [clb]; linarith only [cos_ge_taylor2 (δ * centeredTau H t), hsq]
  have hS0_lb : clb * (2 * (H : ℝ)) ≤ mfS0 H δ := by
    unfold mfS0
    have hs := Finset.sum_le_sum (s := Finset.univ) fun t _ => hcos_pt t
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_ofNat] at hs
    linarith only [hs]
  set T2 : ℝ := ∑ t : Fin (2 * H), centeredTau H t ^ 2
  have hT2_eq : T2 = (2 * (H : ℝ)) * ((2 * (H : ℝ)) ^ 2 - 1) / 12 := tauSumSq_eq H
  have hT2_pos : 0 < T2 := by
    have h1 : (1 : ℝ) < (2 * (H : ℝ)) ^ 2 := by nlinarith only [hH_r]
    rw [hT2_eq]; nlinarith only [hH_r, h1]
  have hS2_lb : clb * T2 ≤ -mfS2 H δ := by
    unfold mfS2
    rw [neg_neg]
    have hs : (∑ t : Fin (2 * H), clb * centeredTau H t ^ 2) ≤
        ∑ t : Fin (2 * H), centeredTau H t ^ 2 * Real.cos (δ * centeredTau H t) :=
      Finset.sum_le_sum fun t _ => by
        rw [mul_comm clb]
        exact mul_le_mul_of_nonneg_left (hcos_pt t) (sq_nonneg _)
    rwa [← Finset.mul_sum] at hs
  have hS1_ub : |mfS1 H δ| ≤ |δ| * T2 := by
    unfold mfS1
    calc |∑ t : Fin (2 * H), centeredTau H t * Real.sin (δ * centeredTau H t)|
        ≤ ∑ t : Fin (2 * H), |centeredTau H t * Real.sin (δ * centeredTau H t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin (2 * H), |δ| * centeredTau H t ^ 2 :=
          Finset.sum_le_sum fun t _ => by
            rw [abs_mul]
            have hsin := abs_sin_le_abs (δ * centeredTau H t)
            rw [abs_mul] at hsin
            have h1 := mul_le_mul_of_nonneg_left hsin (abs_nonneg (centeredTau H t))
            have hsq : |centeredTau H t| * (|δ| * |centeredTau H t|) = |δ| * centeredTau H t ^ 2 := by
              rw [show |centeredTau H t| * (|δ| * |centeredTau H t|) =
                |δ| * (|centeredTau H t| ^ 2) by ring, sq_abs]
            linarith only [h1, hsq]
      _ = |δ| * T2 := (Finset.mul_sum _ _ _).symm
  have hS1_sq : mfS1 H δ ^ 2 ≤ ((3.1416 : ℝ) ^ 2 / 768) * ((2 * (H : ℝ)) * T2) := by
    have h1 : mfS1 H δ ^ 2 ≤ (|δ| * T2) ^ 2 := by
      rw [← sq_abs (mfS1 H δ)]; nlinarith only [abs_nonneg (mfS1 H δ), hS1_ub]
    have hδ_le_hi : |δ| ≤ (3.1416 : ℝ) / (16 * (H : ℝ)) :=
      le_trans hδ (div_le_div_of_nonneg_right hpi_hi.le (by positivity))
    have hδ_sq : δ ^ 2 ≤ ((3.1416 : ℝ) / (16 * (H : ℝ))) ^ 2 := by
      rw [← sq_abs δ]; nlinarith only [abs_nonneg δ, hδ_le_hi]
    have hT2_le : T2 ≤ (2 * (H : ℝ)) * (4 * (H : ℝ) ^ 2 / 12) := by
      rw [hT2_eq]; nlinarith only [hH_pos]
    have h3 : δ ^ 2 * T2 ≤ ((3.1416 : ℝ) ^ 2 / 768) * (2 * (H : ℝ)) := by
      calc δ ^ 2 * T2
          ≤ ((3.1416 : ℝ) / (16 * (H : ℝ))) ^ 2 * ((2 * (H : ℝ)) * (4 * (H : ℝ) ^ 2 / 12)) :=
            mul_le_mul hδ_sq hT2_le hT2_pos.le (by positivity)
        _ = ((3.1416 : ℝ) ^ 2 / 768) * (2 * (H : ℝ)) := by field_simp [hH_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_right h3 hT2_pos.le
    rw [show (|δ| * T2) ^ 2 = (δ ^ 2 * T2) * T2 by rw [mul_pow, sq_abs]; ring] at h1
    linarith only [h1, hmul]
  have hprod_lb : clb ^ 2 * ((2 * (H : ℝ)) * T2) ≤ -(mfS0 H δ * mfS2 H δ) := by
    have hmul := mul_le_mul hS0_lb hS2_lb (by positivity : 0 ≤ clb * T2)
      (by linarith only [hS0_lb, mul_pos hclb_pos (by linarith only [hH_pos] : (0 : ℝ) < 2 * (H : ℝ))])
    calc clb ^ 2 * ((2 * (H : ℝ)) * T2)
        = (clb * (2 * (H : ℝ))) * (clb * T2) := by ring
      _ ≤ mfS0 H δ * (-mfS2 H δ) := hmul
      _ = -(mfS0 H δ * mfS2 H δ) := by ring
  have hrat : 74 * ((3.1416 : ℝ) ^ 2 / 768) < clb ^ 2 := by dsimp only [clb]; norm_num
  have hwt_pos : 0 < (2 * (H : ℝ)) * T2 := mul_pos (by linarith only [hH_pos]) hT2_pos
  have h74_step2 := mul_lt_mul_of_pos_right hrat hwt_pos
  have h74 : mfS1 H δ ^ 2 * 74 < -(mfS0 H δ * mfS2 H δ) :=
    calc mfS1 H δ ^ 2 * 74
        ≤ (((3.1416 : ℝ) ^ 2 / 768) * ((2 * (H : ℝ)) * T2)) * 74 :=
          mul_le_mul_of_nonneg_right hS1_sq (by norm_num)
      _ = (74 * ((3.1416 : ℝ) ^ 2 / 768)) * ((2 * (H : ℝ)) * T2) := by ring
      _ < clb ^ 2 * ((2 * (H : ℝ)) * T2) := h74_step2
      _ ≤ -(mfS0 H δ * mfS2 H δ) := hprod_lb
  exact ⟨hd1, hd2, h74, by unfold mfJ2; linarith only [h74, sq_nonneg (mfS1 H δ)]⟩

/-- **Theorem 3 (`mf_8w_grid_branch_margin_and_concavity`)**:
For all even windows `W = 2 * H ≥ 16`: `0.993574 < mfC0 < 0.993575`, `8W`-FFT grid lower bound
`mfC0 * W`, uniform wrong-branch ceiling `(3 / 4) * W`, `ℓ₂` lock-in radius `> 0.121787`, contrast
floor `> 0.274`, and strict concavity `J''(δ) < 0` with `> 74×` curvature margin. -/
theorem mf_8w_grid_branch_margin_and_concavity (H : ℕ) (hH : 8 ≤ H) :
    ((0.993574 : ℝ) < mfC0 ∧ mfC0 < (0.993575 : ℝ) ∧ (3 / 4 : ℝ) < mfC0) ∧
    (∀ ν₀ ν_g : ℝ, |ν_g - ν₀| ≤ Real.pi / (16 * (H : ℝ)) →
      mfC0 * (2 * (H : ℝ)) ≤ ‖corrSum H (ν_g - ν₀) 1‖ ∧
      (corrSum H (ν_g - ν₀) 1).re = mfS0 H (ν_g - ν₀) ∧
      (corrSum H (ν_g - ν₀) 1).im = 0) ∧
    (∀ δ : ℝ, ‖corrSum H δ (-1)‖ ≤ (3 / 4 : ℝ) * (2 * (H : ℝ))) ∧
    ((0.121787 : ℝ) < (mfC0 - 3 / 4) / 2 ∧
      (0.274 : ℝ) < (mfC0 ^ 2 - 9 / 16) / (mfC0 ^ 2 + 9 / 16)) ∧
    (∀ δ : ℝ, |δ| ≤ Real.pi / (16 * (H : ℝ)) →
      HasDerivAt (fun x : ℝ => mfS0 H x ^ 2) (-2 * mfS0 H δ * mfS1 H δ) δ ∧
      HasDerivAt (fun x : ℝ => -2 * mfS0 H x * mfS1 H x) (mfJ2 H δ) δ ∧
      mfS1 H δ ^ 2 * 74 < -(mfS0 H δ * mfS2 H δ) ∧
      mfJ2 H δ < 0) := by
  rcases mfC0_bounds with ⟨hc_lo, hc_hi⟩
  refine ⟨⟨hc_lo, by linarith only [hc_hi], by linarith only [hc_lo]⟩, ?_,
    fun δ => wrong_branch_ceil_Icc hH δ, ?_, fun δ hδ => mf_concavity_on_grid hH hδ⟩
  · intro ν₀ ν_g hgrid
    have ⟨hre, him⟩ := corrSum_one_eq_mfS0 H (ν_g - ν₀)
    exact ⟨le_trans (mfS0_lower_bound hH hgrid) (hre ▸ complex_re_le_norm _), hre, him⟩
  · refine ⟨by linarith only [hc_lo], ?_⟩
    rw [lt_div_iff₀ (by positivity : 0 < mfC0 ^ 2 + 9 / 16)]
    nlinarith only [hc_lo]

/-! ## Section 3: `K₄(ℤ₄)` `2^6 = 64` Edge-Subset Homomorphism & Discrete Coboundary Blindness -/

/-- Exact addition modulo 4 on `Fin 4`. -/
def z4Add (a b : Fin 4) : Fin 4 := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
/-- Exact negation modulo 4 on `Fin 4`. -/
def z4Neg (a : Fin 4) : Fin 4 := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
/-- Exact subtraction modulo 4 on `Fin 4`. -/
def z4Sub (a b : Fin 4) : Fin 4 := z4Add a (z4Neg b)
/-- Exact multiplication modulo 4 on `Fin 4`. -/
def z4Mul (a b : Fin 4) : Fin 4 := ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by decide)⟩
/-- Directed mod-4 potential edge `k(i → j) = (p j - p i) mod 4`. -/
def edgeZ4 {n : ℕ} (p : Fin n → Fin 4) (i j : Fin n) : Fin 4 := z4Sub (p j) (p i)
/-- Composite target sum `r = k(u → v) + k(w → z) + d (mod 4)`. -/
def targetSum (p : Fin 4 → Fin 4) (u v w z d : Fin 4) : Fin 4 :=
  z4Add (z4Add (edgeZ4 p u v) (edgeZ4 p w z)) d
/-- Pairwise distinctness of four nodes in `Fin 4`. -/
def FourDistinct (u v w z : Fin 4) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

/-- Canonical 4-node potential constructor. -/
def mkState4 (p0 p1 p2 p3 : Fin 4) : Fin 4 → Fin 4 :=
  fun i => match i.val with | 0 => p0 | 1 => p1 | 2 => p2 | _ => p3

/-- Exact count of states in `ℤ₄⁴` (`256` total) satisfying predicate `P`. -/
def countStates4 (P : (Fin 4 → Fin 4) → Bool) : ℕ :=
  ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
    if P (mkState4 p0 p1 p2 p3) then 1 else 0

/-- First endpoint of undirected `K₄` edges `0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)`. -/
def k4U (e : Fin 6) : Fin 4 :=
  match e.val with | 0 | 1 | 2 => 0 | 3 | 4 => 1 | _ => 2

/-- Second endpoint of undirected `K₄` edges. -/
def k4V (e : Fin 6) : Fin 4 :=
  match e.val with | 0 => 1 | 1 | 3 => 2 | _ => 3

/-- Observed edge vector on undirected subset `S : Fin 6 → Bool`. -/
def subsetKey (S : Fin 6 → Bool) (p : Fin 4 → Fin 4) : Fin 6 → Fin 4 :=
  fun e => if S e then edgeZ4 p (k4U e) (k4V e) else 0

/-- Boolean equality test on `subsetKey S p` and `subsetKey S q`. -/
def subsetKeyEq (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4) : Bool :=
  (!S 0 || edgeZ4 p 0 1 == edgeZ4 q 0 1) && (!S 1 || edgeZ4 p 0 2 == edgeZ4 q 0 2) &&
  (!S 2 || edgeZ4 p 0 3 == edgeZ4 q 0 3) && (!S 3 || edgeZ4 p 1 2 == edgeZ4 q 1 2) &&
  (!S 4 || edgeZ4 p 1 3 == edgeZ4 q 1 3) && (!S 5 || edgeZ4 p 2 3 == edgeZ4 q 2 3)

/-- Undirected adjacency closure check on `K₄` induced by edge subset `S`. -/
def k4Adj (S : Fin 6 → Bool) (u v : Fin 4) : Bool :=
  match u.val, v.val with
  | 0, 1 | 1, 0 => S 0 | 0, 2 | 2, 0 => S 1 | 0, 3 | 3, 0 => S 2
  | 1, 2 | 2, 1 => S 3 | 1, 3 | 3, 1 => S 4 | 2, 3 | 3, 2 => S 5
  | _, _ => true

/-- One step of minimum-label propagation along `k4Adj S`. -/
def k4Relax (S : Fin 6 → Bool) (r : Fin 4 → Fin 4) (u : Fin 4) : Fin 4 :=
  let m0 := r u
  let m1 := if k4Adj S u 0 && (r 0).val < m0.val then r 0 else m0
  let m2 := if k4Adj S u 1 && (r 1).val < m1.val then r 1 else m1
  let m3 := if k4Adj S u 2 && (r 2).val < m2.val then r 2 else m2
  if k4Adj S u 3 && (r 3).val < m3.val then r 3 else m3

/-- Connected-component representative of node `u` in `(Fin 4, S)` (3 steps suffice for `n = 4`). -/
def k4Rep (S : Fin 6 → Bool) (u : Fin 4) : Fin 4 :=
  k4Relax S (k4Relax S (k4Relax S (fun x => x))) u

/-- Weight vector `c = (-1, +1, -1, +1) ≡ (3, 1, 3, 1) (mod 4)` for `comp1`. -/
def comp1Weight (x : Fin 4) : Fin 4 :=
  match x.val with | 0 | 2 => 3 | _ => 1

/-- Component weight sum `∑_{x : k4Rep S x = r} c_x (mod 4)`. -/
def k4CompSum (S : Fin 6 → Bool) (r : Fin 4) : Fin 4 :=
  z4Add
    (z4Add (if k4Rep S 0 == r then comp1Weight 0 else 0)
           (if k4Rep S 1 == r then comp1Weight 1 else 0))
    (z4Add (if k4Rep S 2 == r then comp1Weight 2 else 0)
           (if k4Rep S 3 == r then comp1Weight 3 else 0))

/-- Subset leaks 0 bits iff some connected component has weight sum `1` or `3 (mod 4)`. -/
def isZeroBitSubset (S : Fin 6 → Bool) : Bool :=
  (k4CompSum S 0 == 1 || k4CompSum S 0 == 3) || (k4CompSum S 1 == 1 || k4CompSum S 1 == 3) ||
  (k4CompSum S 2 == 1 || k4CompSum S 2 == 3) || (k4CompSum S 3 == 1 || k4CompSum S 3 == 3)

/-- Subset leaks 1 bit iff no component sum is odd and some component sum is `2 (mod 4)`. -/
def isOneBitSubset (S : Fin 6 → Bool) : Bool :=
  (!isZeroBitSubset S) &&
  ((k4CompSum S 0 == 2) || (k4CompSum S 1 == 2) || (k4CompSum S 2 == 2) || (k4CompSum S 3 == 2))

/-- Subset determines `comp1` deterministically (2 bits) iff every component sum is `0 (mod 4)`. -/
def isTwoBitSubset (S : Fin 6 → Bool) : Bool :=
  (!isZeroBitSubset S) && (!isOneBitSubset S)

/-- Bitmask decoding `Fin 64 → (Fin 6 → Bool)`. -/
def subsetOfMask (m : Fin 64) : Fin 6 → Bool :=
  fun e => match e.val with
    | 0 => m.val % 2 == 1 | 1 => (m.val / 2) % 2 == 1 | 2 => (m.val / 4) % 2 == 1
    | 3 => (m.val / 8) % 2 == 1 | 4 => (m.val / 16) % 2 == 1 | _ => (m.val / 32) % 2 == 1

/-- Bitmask encoding `(Fin 6 → Bool) → Fin 64`. -/
def maskOfSubset (S : Fin 6 → Bool) : Fin 64 :=
  ⟨(if S 0 then 1 else 0) + (if S 1 then 2 else 0) + (if S 2 then 4 else 0) +
    (if S 3 then 8 else 0) + (if S 4 then 16 else 0) + (if S 5 then 32 else 0), by
    cases S 0 <;> cases S 1 <;> cases S 2 <;> cases S 3 <;> cases S 4 <;> cases S 5 <;> decide⟩

/-- Exact mutual information `I(K_S; R)` (in nats) of edge subset `S` for `comp1` on `ℤ₄⁴`. -/
noncomputable def subsetMI4 (S : Fin 6 → Bool) (d : Fin 4) : ℝ :=
  (1 / 256 : ℝ) *
    ∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4,
      let p := mkState4 p0 p1 p2 p3
      let ksz : ℝ := (countStates4 (fun q => subsetKeyEq S q p) : ℝ)
      ∑ t : Fin 4,
        let fsz : ℝ := (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ)
        (fsz / ksz) * Real.log (4 * fsz / ksz)

private lemma z4Add_comm (a b : Fin 4) : z4Add a b = z4Add b a := by
  fin_cases a <;> fin_cases b <;> decide
private lemma z4Add_assoc (a b c : Fin 4) : z4Add (z4Add a b) c = z4Add a (z4Add b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma z4Add_zero (a : Fin 4) : z4Add a 0 = a := by fin_cases a <;> decide
private lemma z4Zero_add (a : Fin 4) : z4Add 0 a = a := by rw [z4Add_comm, z4Add_zero]
private lemma z4Sub_add_cancel (a b : Fin 4) : z4Add (z4Sub a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide
private lemma z4Add_sub_cancel (a b : Fin 4) : z4Sub (z4Add a b) b = a := by
  fin_cases a <;> fin_cases b <;> decide
private lemma z4Sub_self (a : Fin 4) : z4Sub a a = 0 := by fin_cases a <;> decide
private lemma z4Sub_zero (a : Fin 4) : z4Sub a 0 = a := by fin_cases a <;> decide
private lemma z4Sub_eq_zero_iff (a b : Fin 4) : z4Sub a b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide
private lemma z4Sub_telescope_3 (a b c : Fin 4) :
    z4Add (z4Sub a b) (z4Sub b c) = z4Sub a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma z4Sub_sub_cancel_mid (a b c : Fin 4) :
    z4Sub (z4Sub a b) (z4Sub c b) = z4Sub a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
private lemma z4Add_swap4 (a b c d : Fin 4) :
    z4Add (z4Add a b) (z4Add c d) = z4Add (z4Add a c) (z4Add b d) := by
  rw [z4Add_assoc a b, ← z4Add_assoc b c d, z4Add_comm b c, z4Add_assoc c b d, ← z4Add_assoc a c]
private lemma z4Sub_eq_iff_edge_eq (pu pv qu qv : Fin 4) :
    z4Sub pv pu = z4Sub qv qu ↔ z4Sub pu qu = z4Sub pv qv := by
  fin_cases pu <;> fin_cases pv <;> fin_cases qu <;> fin_cases qv <;> decide
private lemma z4Add_eq_z4Add_sub (a b c d : Fin 4) :
    z4Sub (z4Add a b) (z4Add c d) = z4Add (z4Sub a c) (z4Sub b d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
private lemma z4Mul_sub_distrib (m a b : Fin 4) :
    z4Sub (z4Mul m a) (z4Mul m b) = z4Mul m (z4Sub a b) := by
  fin_cases m <;> fin_cases a <;> fin_cases b <;> decide
private lemma z4Mul_add_distrib (m a b : Fin 4) :
    z4Add (z4Mul m a) (z4Mul m b) = z4Mul m (z4Add a b) := by
  fin_cases m <;> fin_cases a <;> fin_cases b <;> decide
private lemma z4Mul_zero (a : Fin 4) : z4Mul a 0 = 0 := by fin_cases a <;> decide
private lemma z4_one_mul (a : Fin 4) : z4Mul 1 a = a := by fin_cases a <;> decide
private lemma fin4_beq_self (a : Fin 4) : (a == a) = true := by fin_cases a <;> decide
private lemma fin4_beq_eq_true {a b : Fin 4} (h : a = b) : (a == b) = true := by
  subst h; exact fin4_beq_self a
private lemma fin4_beq_eq_false {a b : Fin 4} (h : a ≠ b) : (a == b) = false := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl
private lemma fin4_beq_iff (a b : Fin 4) : (a == b) = true ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide
private lemma bool_eq_false_of_ne_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h
private lemma bool_and6 {b0 b1 b2 b3 b4 b5 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
private lemma mkState4_eta (p : Fin 4 → Fin 4) : mkState4 (p 0) (p 1) (p 2) (p 3) = p := by
  funext i; fin_cases i <;> rfl

private lemma sum_states4_eq_sum_fn {β : Type*} [AddCommMonoid β] (f : (Fin 4 → Fin 4) → β) :
    (∑ p0 : Fin 4, ∑ p1 : Fin 4, ∑ p2 : Fin 4, ∑ p3 : Fin 4, f (mkState4 p0 p1 p2 p3)) =
      ∑ p : Fin 4 → Fin 4, f p := by
  symm
  let e : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → (Fin 4 → Fin 4) :=
    fun t => mkState4 t.1 t.2.1 t.2.2.1 t.2.2.2
  have hbij : (∑ p : Fin 4 → Fin 4, f p) =
      ∑ t : Fin 4 × Fin 4 × Fin 4 × Fin 4, f (e t) :=
    Finset.sum_bij' (fun p _ => (p 0, p 1, p 2, p 3)) (fun t _ => e t)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun p _ => mkState4_eta p)
      (fun t _ => by rcases t with ⟨_, _, _, _⟩; rfl)
      (fun p _ => congrArg f (mkState4_eta p).symm)
  rw [hbij]
  simp only [Fintype.sum_prod_type]
  rfl

private lemma countStates4_eq_sum (P : (Fin 4 → Fin 4) → Bool) :
    countStates4 P = ∑ p : Fin 4 → Fin 4, if P p then 1 else 0 :=
  sum_states4_eq_sum_fn (fun p => if P p then 1 else 0)

private lemma countStates4_bij (P Q : (Fin 4 → Fin 4) → Bool)
    (f g : (Fin 4 → Fin 4) → (Fin 4 → Fin 4))
    (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) (hPQ : ∀ p, P p = Q (f p)) :
    countStates4 P = countStates4 Q := by
  rw [countStates4_eq_sum, countStates4_eq_sum]
  exact Finset.sum_bij' (fun p _ => f p) (fun q _ => g q)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun p _ => hgf p) (fun q _ => hfg q)
    (fun p _ => congrArg (fun b : Bool => if b then (1 : ℕ) else 0) (hPQ p))

private lemma bit_ite (n w : ℕ) : (if (n % 2 == 1) = true then w else 0) = w * (n % 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private lemma maskOfSubset_subsetOfMask (m : Fin 64) : maskOfSubset (subsetOfMask m) = m := by
  apply Fin.ext
  unfold maskOfSubset subsetOfMask
  change (if (m.val % 2 == 1) = true then 1 else 0) +
      (if ((m.val / 2) % 2 == 1) = true then 2 else 0) +
      (if ((m.val / 4) % 2 == 1) = true then 4 else 0) +
      (if ((m.val / 8) % 2 == 1) = true then 8 else 0) +
      (if ((m.val / 16) % 2 == 1) = true then 16 else 0) +
      (if ((m.val / 32) % 2 == 1) = true then 32 else 0) = m.val
  simp only [bit_ite]
  have hm := m.isLt
  omega

private lemma subsetOfMask_maskOfSubset (S : Fin 6 → Bool) : subsetOfMask (maskOfSubset S) = S := by
  have hval : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      let v := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)
      (v % 2 == 1) = b0 ∧ ((v / 2) % 2 == 1) = b1 ∧ ((v / 4) % 2 == 1) = b2 ∧
      ((v / 8) % 2 == 1) = b3 ∧ ((v / 16) % 2 == 1) = b4 ∧ ((v / 32) % 2 == 1) = b5 := by
    intro b0 b1 b2 b3 b4 b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
  rcases hval (S 0) (S 1) (S 2) (S 3) (S 4) (S 5) with ⟨h0, h1, h2, h3, h4, h5⟩
  funext e
  fin_cases e
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma sum_subsets_eq_sum_mask (f : (Fin 6 → Bool) → ℕ) :
    (∑ S : Fin 6 → Bool, f S) = ∑ m : Fin 64, f (subsetOfMask m) :=
  Finset.sum_bij' (fun S _ => maskOfSubset S) (fun m _ => subsetOfMask m)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun S _ => subsetOfMask_maskOfSubset S) (fun m _ => maskOfSubset_subsetOfMask m)
    (fun S _ => congrArg f (subsetOfMask_maskOfSubset S).symm)

private def maskInd (P : Fin 64 → Bool) (k : ℕ) : ℕ :=
  if h : k < 64 then (if P ⟨k, h⟩ then 1 else 0) else 0

private def countMaskChunk8 (P : Fin 64 → Bool) (off : ℕ) : ℕ :=
  maskInd P (off + 0) + maskInd P (off + 1) + maskInd P (off + 2) + maskInd P (off + 3) +
  maskInd P (off + 4) + maskInd P (off + 5) + maskInd P (off + 6) + maskInd P (off + 7)

private lemma sum_fin64_eq_chunks8 (P : Fin 64 → Bool) :
    (∑ m : Fin 64, if P m then 1 else 0) =
      countMaskChunk8 P 0 + countMaskChunk8 P 8 + countMaskChunk8 P 16 + countMaskChunk8 P 24 +
      countMaskChunk8 P 32 + countMaskChunk8 P 40 + countMaskChunk8 P 48 + countMaskChunk8 P 56 := by
  have h8 : ∀ off : ℕ, (∑ i ∈ Finset.range 8, maskInd P (off + i)) = countMaskChunk8 P off := fun off => by
    unfold countMaskChunk8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have heq : (∑ m : Fin 64, if P m then 1 else 0) = ∑ k ∈ Finset.range 64, maskInd P k := by
    rw [← Fin.sum_univ_eq_sum_range (maskInd P) 64]
    exact Finset.sum_congr rfl fun m _ => by dsimp only [maskInd]; rw [dite_eq_left m.isLt]
  rw [heq]
  have s0 : (∑ k ∈ Finset.range 8, maskInd P k) = ∑ i ∈ Finset.range 8, maskInd P (0 + i) :=
    Finset.sum_congr rfl fun _ _ => by rw [Nat.zero_add]
  have s1 : (∑ k ∈ Finset.range 16, maskInd P k) =
      (∑ k ∈ Finset.range 8, maskInd P k) + ∑ i ∈ Finset.range 8, maskInd P (8 + i) :=
    Finset.sum_range_add (maskInd P) 8 8
  have s2 : (∑ k ∈ Finset.range 24, maskInd P k) =
      (∑ k ∈ Finset.range 16, maskInd P k) + ∑ i ∈ Finset.range 8, maskInd P (16 + i) :=
    Finset.sum_range_add (maskInd P) 16 8
  have s3 : (∑ k ∈ Finset.range 32, maskInd P k) =
      (∑ k ∈ Finset.range 24, maskInd P k) + ∑ i ∈ Finset.range 8, maskInd P (24 + i) :=
    Finset.sum_range_add (maskInd P) 24 8
  have s4 : (∑ k ∈ Finset.range 40, maskInd P k) =
      (∑ k ∈ Finset.range 32, maskInd P k) + ∑ i ∈ Finset.range 8, maskInd P (32 + i) :=
    Finset.sum_range_add (maskInd P) 32 8
  have s5 : (∑ k ∈ Finset.range 48, maskInd P k) =
      (∑ k ∈ Finset.range 40, maskInd P k) + ∑ i ∈ Finset.range 8, maskInd P (40 + i) :=
    Finset.sum_range_add (maskInd P) 40 8
  have s6 : (∑ k ∈ Finset.range 56, maskInd P k) =
      (∑ k ∈ Finset.range 48, maskInd P k) + ∑ i ∈ Finset.range 8, maskInd P (48 + i) :=
    Finset.sum_range_add (maskInd P) 48 8
  have s7 : (∑ k ∈ Finset.range 64, maskInd P k) =
      (∑ k ∈ Finset.range 56, maskInd P k) + ∑ i ∈ Finset.range 8, maskInd P (56 + i) :=
    Finset.sum_range_add (maskInd P) 56 8
  rw [← h8 0, ← h8 8, ← h8 16, ← h8 24, ← h8 32, ← h8 40, ← h8 48, ← h8 56]
  omega

private lemma all_masks_chunk8 (P : Fin 64 → Bool)
    (h0 : countMaskChunk8 P 0 = 8) (h1 : countMaskChunk8 P 8 = 8)
    (h2 : countMaskChunk8 P 16 = 8) (h3 : countMaskChunk8 P 24 = 8)
    (h4 : countMaskChunk8 P 32 = 8) (h5 : countMaskChunk8 P 40 = 8)
    (h6 : countMaskChunk8 P 48 = 8) (h7 : countMaskChunk8 P 56 = 8) :
    ∀ m : Fin 64, P m = true := by
  have htot : (∑ m : Fin 64, if P m then 1 else 0) = 64 := by
    rw [sum_fin64_eq_chunks8 P, h0, h1, h2, h3, h4, h5, h6, h7]
  intro m
  by_contra hfalse
  have hPf := bool_eq_false_of_ne_true hfalse
  have hle : (∑ x : Fin 64, if P x then 1 else 0) ≤ ∑ x : Fin 64, if x = m then 0 else 1 :=
    Finset.sum_le_sum fun x _ => by
      by_cases hxm : x = m
      · rw [hxm, hPf, bool_ite_false, ite_eq_left rfl]
      · rw [ite_eq_right hxm]; cases P x <;> decide
  have hsum1 :
      (∑ x : Fin 64, if x = m then (0 : ℕ) else 1) +
        (∑ x : Fin 64, if x = m then (1 : ℕ) else 0) = ∑ _ : Fin 64, (1 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      by_cases hx : x = m
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
  have hsingle : (∑ x : Fin 64, if x = m then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single m]
    · exact ite_eq_left rfl
    · intro x _ hne; exact ite_eq_right hne
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have h64 : (∑ _ : Fin 64, (1 : ℕ)) = 64 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  omega

private lemma k4Rep_edge_const (S : Fin 6 → Bool) (e : Fin 6) (he : S e = true) :
    k4Rep S (k4U e) = k4Rep S (k4V e) := by
  let P : Fin 64 → Bool := fun m =>
    let T := subsetOfMask m
    (!T 0 || (k4Rep T 0 == k4Rep T 1)) && (!T 1 || (k4Rep T 0 == k4Rep T 2)) &&
    (!T 2 || (k4Rep T 0 == k4Rep T 3)) && (!T 3 || (k4Rep T 1 == k4Rep T 2)) &&
    (!T 4 || (k4Rep T 1 == k4Rep T 3)) && (!T 5 || (k4Rep T 2 == k4Rep T 3))
  have hall : ∀ m : Fin 64, P m = true :=
    all_masks_chunk8 P (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hm := hall (maskOfSubset S)
  dsimp only [P] at hm
  rw [subsetOfMask_maskOfSubset S] at hm
  rcases bool_and6 hm with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases e
  · change S 0 = true at he; rw [he] at h0; exact (fin4_beq_iff _ _).mp h0
  · change S 1 = true at he; rw [he] at h1; exact (fin4_beq_iff _ _).mp h1
  · change S 2 = true at he; rw [he] at h2; exact (fin4_beq_iff _ _).mp h2
  · change S 3 = true at he; rw [he] at h3; exact (fin4_beq_iff _ _).mp h3
  · change S 4 = true at he; rw [he] at h4; exact (fin4_beq_iff _ _).mp h4
  · change S 5 = true at he; rw [he] at h5; exact (fin4_beq_iff _ _).mp h5

private lemma k4Relax_preserves_const (S : Fin 6 → Bool) (q r : Fin 4 → Fin 4)
    (hadj : ∀ u v : Fin 4, k4Adj S u v = true → q u = q v)
    (hr : ∀ u : Fin 4, q (r u) = q u) (u : Fin 4) :
    q (k4Relax S r u) = q u := by
  have hstep : ∀ (a m : Fin 4), q m = q u →
      q (if k4Adj S u a && (r a).val < m.val then r a else m) = q u := fun a m hm => by
    by_cases hc : (k4Adj S u a && (r a).val < m.val) = true
    · rw [ite_eq_left hc]
      have ha : k4Adj S u a = true := by
        cases h : k4Adj S u a
        · rw [h, Bool.false_and] at hc; exact absurd hc Bool.false_ne_true
        · rfl
      rw [hr a, hadj u a ha]
    · rw [ite_eq_right hc, hm]
  unfold k4Relax; dsimp only
  exact hstep 3 _ (hstep 2 _ (hstep 1 _ (hstep 0 _ (hr u))))

private lemma subsetKeyEq_iff_ker (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4) :
    subsetKeyEq S p q = true ↔
      ∀ e : Fin 6, S e = true → z4Sub (p (k4U e)) (q (k4U e)) = z4Sub (p (k4V e)) (q (k4V e)) := by
  constructor
  · intro h e hSe
    unfold subsetKeyEq at h
    rcases bool_and6 h with ⟨h0, h1, h2, h3, h4, h5⟩
    fin_cases e
    · change S 0 = true at hSe; rw [hSe] at h0
      exact (z4Sub_eq_iff_edge_eq (p 0) (p 1) (q 0) (q 1)).mp ((fin4_beq_iff _ _).mp h0)
    · change S 1 = true at hSe; rw [hSe] at h1
      exact (z4Sub_eq_iff_edge_eq (p 0) (p 2) (q 0) (q 2)).mp ((fin4_beq_iff _ _).mp h1)
    · change S 2 = true at hSe; rw [hSe] at h2
      exact (z4Sub_eq_iff_edge_eq (p 0) (p 3) (q 0) (q 3)).mp ((fin4_beq_iff _ _).mp h2)
    · change S 3 = true at hSe; rw [hSe] at h3
      exact (z4Sub_eq_iff_edge_eq (p 1) (p 2) (q 1) (q 2)).mp ((fin4_beq_iff _ _).mp h3)
    · change S 4 = true at hSe; rw [hSe] at h4
      exact (z4Sub_eq_iff_edge_eq (p 1) (p 3) (q 1) (q 3)).mp ((fin4_beq_iff _ _).mp h4)
    · change S 5 = true at hSe; rw [hSe] at h5
      exact (z4Sub_eq_iff_edge_eq (p 2) (p 3) (q 2) (q 3)).mp ((fin4_beq_iff _ _).mp h5)
  · intro hall
    unfold subsetKeyEq
    have hbit : ∀ e : Fin 6, (!S e || edgeZ4 p (k4U e) (k4V e) == edgeZ4 q (k4U e) (k4V e)) = true :=
      fun e => by
        cases hSe : S e
        · rfl
        · exact (fin4_beq_iff _ _).mpr
            ((z4Sub_eq_iff_edge_eq (p (k4U e)) (p (k4V e)) (q (k4U e)) (q (k4V e))).mpr (hall e hSe))
    have b0 : (!S 0 || edgeZ4 p 0 1 == edgeZ4 q 0 1) = true := hbit 0
    have b1 : (!S 1 || edgeZ4 p 0 2 == edgeZ4 q 0 2) = true := hbit 1
    have b2 : (!S 2 || edgeZ4 p 0 3 == edgeZ4 q 0 3) = true := hbit 2
    have b3 : (!S 3 || edgeZ4 p 1 2 == edgeZ4 q 1 2) = true := hbit 3
    have b4 : (!S 4 || edgeZ4 p 1 3 == edgeZ4 q 1 3) = true := hbit 4
    have b5 : (!S 5 || edgeZ4 p 2 3 == edgeZ4 q 2 3) = true := hbit 5
    rw [b0, b1, b2, b3, b4, b5]; rfl

private lemma subsetKeyEq_trans (S : Fin 6 → Bool) (a b c : Fin 4 → Fin 4)
    (hab : subsetKeyEq S a b = true) (hbc : subsetKeyEq S b c = true) :
    subsetKeyEq S a c = true := by
  rw [subsetKeyEq_iff_ker] at hab hbc ⊢
  intro e hSe
  rw [← z4Sub_telescope_3 (a (k4U e)) (b (k4U e)) (c (k4U e)),
    hab e hSe, hbc e hSe, z4Sub_telescope_3]

private lemma subsetKeyEq_symm (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4) :
    subsetKeyEq S p q = subsetKeyEq S q p := by
  have hb : ∀ a b : Fin 4, (a == b) = (b == a) := fun a b => by
    fin_cases a <;> fin_cases b <;> decide
  unfold subsetKeyEq
  rw [hb (edgeZ4 p 0 1), hb (edgeZ4 p 0 2), hb (edgeZ4 p 0 3),
    hb (edgeZ4 p 1 2), hb (edgeZ4 p 1 3), hb (edgeZ4 p 2 3)]

private lemma ker_const_on_rep (S : Fin 6 → Bool) (z : Fin 4 → Fin 4)
    (hz : subsetKeyEq S z (fun _ => 0) = true) :
    ∀ u : Fin 4, z (k4Rep S u) = z u := by
  have he := (subsetKeyEq_iff_ker S z (fun _ => 0)).mp hz
  have hedge : ∀ e : Fin 6, S e = true → z (k4U e) = z (k4V e) := fun e hSe => by
    have h := he e hSe; rwa [z4Sub_zero, z4Sub_zero] at h
  have hadj : ∀ u v : Fin 4, k4Adj S u v = true → z u = z v := fun u v huv => by
    fin_cases u <;> fin_cases v
    all_goals first
      | rfl
      | exact hedge 0 huv | exact (hedge 0 huv).symm
      | exact hedge 1 huv | exact (hedge 1 huv).symm
      | exact hedge 2 huv | exact (hedge 2 huv).symm
      | exact hedge 3 huv | exact (hedge 3 huv).symm
      | exact hedge 4 huv | exact (hedge 4 huv).symm
      | exact hedge 5 huv | exact (hedge 5 huv).symm
  exact k4Relax_preserves_const S z _ hadj
    (k4Relax_preserves_const S z _ hadj (k4Relax_preserves_const S z (fun x => x) hadj (fun _ => rfl)))

private lemma pick4_fin4 (r c : Fin 4) (z : Fin 4 → Fin 4) :
    z4Add (z4Add (if r == 0 then z4Mul (z 0) c else 0)
                 (if r == 1 then z4Mul (z 1) c else 0))
          (z4Add (if r == 2 then z4Mul (z 2) c else 0)
                 (if r == 3 then z4Mul (z 3) c else 0)) =
    z4Mul (z r) c := by
  fin_cases r
  · change z4Add (z4Add (if (0 : Fin 4) == 0 then z4Mul (z 0) c else 0)
                        (if (0 : Fin 4) == 1 then z4Mul (z 1) c else 0))
                 (z4Add (if (0 : Fin 4) == 2 then z4Mul (z 2) c else 0)
                        (if (0 : Fin 4) == 3 then z4Mul (z 3) c else 0)) = z4Mul (z 0) c
    rw [fin4_beq_eq_true (rfl : (0 : Fin 4) = 0),
      fin4_beq_eq_false (by decide : (0 : Fin 4) ≠ 1),
      fin4_beq_eq_false (by decide : (0 : Fin 4) ≠ 2),
      fin4_beq_eq_false (by decide : (0 : Fin 4) ≠ 3),
      bool_ite_true, bool_ite_false, bool_ite_false, bool_ite_false,
      z4Add_zero, z4Add_zero, z4Add_zero]
  · change z4Add (z4Add (if (1 : Fin 4) == 0 then z4Mul (z 0) c else 0)
                        (if (1 : Fin 4) == 1 then z4Mul (z 1) c else 0))
                 (z4Add (if (1 : Fin 4) == 2 then z4Mul (z 2) c else 0)
                        (if (1 : Fin 4) == 3 then z4Mul (z 3) c else 0)) = z4Mul (z 1) c
    rw [fin4_beq_eq_false (by decide : (1 : Fin 4) ≠ 0),
      fin4_beq_eq_true (rfl : (1 : Fin 4) = 1),
      fin4_beq_eq_false (by decide : (1 : Fin 4) ≠ 2),
      fin4_beq_eq_false (by decide : (1 : Fin 4) ≠ 3),
      bool_ite_false, bool_ite_true, bool_ite_false, bool_ite_false,
      z4Zero_add, z4Add_zero, z4Add_zero]
  · change z4Add (z4Add (if (2 : Fin 4) == 0 then z4Mul (z 0) c else 0)
                        (if (2 : Fin 4) == 1 then z4Mul (z 1) c else 0))
                 (z4Add (if (2 : Fin 4) == 2 then z4Mul (z 2) c else 0)
                        (if (2 : Fin 4) == 3 then z4Mul (z 3) c else 0)) = z4Mul (z 2) c
    rw [fin4_beq_eq_false (by decide : (2 : Fin 4) ≠ 0),
      fin4_beq_eq_false (by decide : (2 : Fin 4) ≠ 1),
      fin4_beq_eq_true (rfl : (2 : Fin 4) = 2),
      fin4_beq_eq_false (by decide : (2 : Fin 4) ≠ 3),
      bool_ite_false, bool_ite_false, bool_ite_true, bool_ite_false,
      z4Add_zero, z4Add_zero, z4Zero_add]
  · change z4Add (z4Add (if (3 : Fin 4) == 0 then z4Mul (z 0) c else 0)
                        (if (3 : Fin 4) == 1 then z4Mul (z 1) c else 0))
                 (z4Add (if (3 : Fin 4) == 2 then z4Mul (z 2) c else 0)
                        (if (3 : Fin 4) == 3 then z4Mul (z 3) c else 0)) = z4Mul (z 3) c
    rw [fin4_beq_eq_false (by decide : (3 : Fin 4) ≠ 0),
      fin4_beq_eq_false (by decide : (3 : Fin 4) ≠ 1),
      fin4_beq_eq_false (by decide : (3 : Fin 4) ≠ 2),
      fin4_beq_eq_true (rfl : (3 : Fin 4) = 3),
      bool_ite_false, bool_ite_false, bool_ite_false, bool_ite_true,
      z4Add_zero, z4Zero_add, z4Zero_add]

private lemma targetSum_eq_sum_compSum (S : Fin 6 → Bool) (z : Fin 4 → Fin 4)
    (hz : subsetKeyEq S z (fun _ => 0) = true) :
    targetSum z 0 1 2 3 0 =
      z4Add (z4Add (z4Mul (z 0) (k4CompSum S 0)) (z4Mul (z 1) (k4CompSum S 1)))
            (z4Add (z4Mul (z 2) (k4CompSum S 2)) (z4Mul (z 3) (k4CompSum S 3))) := by
  have hrep := ker_const_on_rep S z hz
  have hdist : ∀ (v r : Fin 4),
      z4Mul v (k4CompSum S r) =
        z4Add (z4Add (if k4Rep S 0 == r then z4Mul v 3 else 0)
                     (if k4Rep S 1 == r then z4Mul v 1 else 0))
              (z4Add (if k4Rep S 2 == r then z4Mul v 3 else 0)
                     (if k4Rep S 3 == r then z4Mul v 1 else 0)) := fun v r => by
    have hite : ∀ (b : Bool) (c : Fin 4), z4Mul v (if b then c else 0) = if b then z4Mul v c else 0 :=
      fun b c => by
        cases b
        · rw [bool_ite_false, bool_ite_false, z4Mul_zero]
        · rw [bool_ite_true, bool_ite_true]
    unfold k4CompSum comp1Weight
    rw [← z4Mul_add_distrib, ← z4Mul_add_distrib, ← z4Mul_add_distrib]
    simp only [hite]; rfl
  have hrearr : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 : Fin 4),
      z4Add (z4Add (z4Add (z4Add a0 b0) (z4Add c0 d0)) (z4Add (z4Add a1 b1) (z4Add c1 d1)))
            (z4Add (z4Add (z4Add a2 b2) (z4Add c2 d2)) (z4Add (z4Add a3 b3) (z4Add c3 d3))) =
      z4Add (z4Add (z4Add (z4Add a0 a1) (z4Add a2 a3)) (z4Add (z4Add b0 b1) (z4Add b2 b3)))
            (z4Add (z4Add (z4Add c0 c1) (z4Add c2 c3)) (z4Add (z4Add d0 d1) (z4Add d2 d3))) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
    rw [z4Add_swap4 (z4Add a0 b0) (z4Add c0 d0) (z4Add a1 b1) (z4Add c1 d1),
        z4Add_swap4 (z4Add a2 b2) (z4Add c2 d2) (z4Add a3 b3) (z4Add c3 d3),
        z4Add_swap4 (z4Add (z4Add a0 b0) (z4Add a1 b1)) (z4Add (z4Add c0 d0) (z4Add c1 d1))
                    (z4Add (z4Add a2 b2) (z4Add a3 b3)) (z4Add (z4Add c2 d2) (z4Add c3 d3)),
        z4Add_swap4 a0 b0 a1 b1, z4Add_swap4 c0 d0 c1 d1,
        z4Add_swap4 a2 b2 a3 b3, z4Add_swap4 c2 d2 c3 d3,
        z4Add_swap4 (z4Add a0 a1) (z4Add b0 b1) (z4Add a2 a3) (z4Add b2 b3),
        z4Add_swap4 (z4Add c0 c1) (z4Add d0 d1) (z4Add c2 c3) (z4Add d2 d3)]
  rw [hdist (z 0) 0, hdist (z 1) 1, hdist (z 2) 2, hdist (z 3) 3, hrearr,
    pick4_fin4 (k4Rep S 0) 3 z, pick4_fin4 (k4Rep S 1) 1 z,
    pick4_fin4 (k4Rep S 2) 3 z, pick4_fin4 (k4Rep S 3) 1 z,
    hrep 0, hrep 1, hrep 2, hrep 3]
  unfold targetSum edgeZ4
  have hz_eq : ∀ u0 u1 u2 u3 : Fin 4,
      z4Add (z4Add (z4Sub u1 u0) (z4Sub u3 u2)) 0 =
        z4Add (z4Add (z4Mul u0 3) (z4Mul u1 1)) (z4Add (z4Mul u2 3) (z4Mul u3 1)) := by
    intro u0 u1 u2 u3; fin_cases u0 <;> fin_cases u1 <;> fin_cases u2 <;> fin_cases u3 <;> decide
  exact hz_eq (z 0) (z 1) (z 2) (z 3)

private lemma targetSum_shift_add (p q : Fin 4 → Fin 4) (d : Fin 4) :
    targetSum (fun i => z4Add (p i) (q i)) 0 1 2 3 d =
      z4Add (targetSum p 0 1 2 3 d) (targetSum q 0 1 2 3 0) := by
  unfold targetSum edgeZ4
  rw [z4Add_eq_z4Add_sub (p 1) (q 1) (p 0) (q 0), z4Add_eq_z4Add_sub (p 3) (q 3) (p 2) (q 2),
    z4Add_zero, z4Add_swap4 (z4Sub (p 1) (p 0)) (z4Sub (q 1) (q 0))
      (z4Sub (p 3) (p 2)) (z4Sub (q 3) (q 2)),
    z4Add_assoc _ _ d, z4Add_comm (z4Add (z4Sub (q 1) (q 0)) (z4Sub (q 3) (q 2))) d, ← z4Add_assoc]

private lemma subsetKeyEq_add_shift (S : Fin 6 → Bool) (p q z : Fin 4 → Fin 4) :
    subsetKeyEq S (fun i => z4Add (p i) (z i)) (fun i => z4Add (q i) (z i)) =
      subsetKeyEq S p q := by
  have hbeq_add : ∀ a b c : Fin 4, (z4Add a c == z4Add b c) = (a == b) := fun a b c => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hbit : ∀ u v : Fin 4,
      (edgeZ4 (fun i => z4Add (p i) (z i)) u v == edgeZ4 (fun i => z4Add (q i) (z i)) u v) =
        (edgeZ4 p u v == edgeZ4 q u v) := fun u v => by
    unfold edgeZ4; dsimp only; rw [z4Add_eq_z4Add_sub, z4Add_eq_z4Add_sub, hbeq_add]
  unfold subsetKeyEq
  rw [hbit 0 1, hbit 0 2, hbit 0 3, hbit 1 2, hbit 1 3, hbit 2 3]

private lemma subsetKeyEq_ker_add (S : Fin 6 → Bool) (p q : Fin 4 → Fin 4)
    (hq : subsetKeyEq S q (fun _ => 0) = true) (m : Fin 4) :
    subsetKeyEq S (fun i => z4Add (p i) (z4Mul m (q i))) p = true := by
  rw [subsetKeyEq_iff_ker]
  intro e hSe
  have hq' := (subsetKeyEq_iff_ker S q (fun _ => 0)).mp hq e hSe
  rw [z4Sub_zero, z4Sub_zero] at hq'
  have hs : ∀ a b : Fin 4, z4Sub (z4Add a b) a = b := fun a b => by
    rw [z4Add_comm, z4Add_sub_cancel]
  rw [hs, hs, hq']

private lemma exists_ker_shift_of_compSum (S : Fin 6 → Bool) (r : Fin 4) :
    let q : Fin 4 → Fin 4 := fun x => if k4Rep S x == r then 1 else 0
    subsetKeyEq S q (fun _ => 0) = true ∧ targetSum q 0 1 2 3 0 = k4CompSum S r := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [subsetKeyEq_iff_ker]
    intro e hSe
    rw [z4Sub_zero, z4Sub_zero, k4Rep_edge_const S e hSe]
  · have hbool : ∀ b0 b1 b2 b3 : Bool,
        z4Add (z4Add (z4Sub (if b1 then 1 else 0) (if b0 then 1 else 0))
                     (z4Sub (if b3 then 1 else 0) (if b2 then 1 else 0))) 0 =
        z4Add (z4Add (if b0 then 3 else 0) (if b1 then 1 else 0))
              (z4Add (if b2 then 3 else 0) (if b3 then 1 else 0)) := by
      intro b0 b1 b2 b3
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    unfold targetSum edgeZ4 k4CompSum comp1Weight
    exact hbool (k4Rep S 0 == r) (k4Rep S 1 == r) (k4Rep S 2 == r) (k4Rep S 3 == r)

private lemma targetSum_mul (m : Fin 4) (q : Fin 4 → Fin 4) :
    targetSum (fun i => z4Mul m (q i)) 0 1 2 3 0 = z4Mul m (targetSum q 0 1 2 3 0) := by
  unfold targetSum edgeZ4
  rw [z4Mul_sub_distrib, z4Mul_sub_distrib, z4Mul_add_distrib, z4Add_zero, z4Add_zero]

private lemma countStates4_ker_pos (S : Fin 6 → Bool) (p : Fin 4 → Fin 4) :
    0 < countStates4 (fun q => subsetKeyEq S q p) := by
  rw [countStates4_eq_sum]
  have hself : subsetKeyEq S p p = true := by
    unfold subsetKeyEq; simp only [fin4_beq_self, Bool.or_true, Bool.and_self]
  have hle := Finset.single_le_sum (f := fun q => if subsetKeyEq S q p then (1 : ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  rw [hself, bool_ite_true] at hle
  omega

private lemma avg_over_coset (S : Fin 6 → Bool) (g : (Fin 4 → Fin 4) → ℝ) :
    (∑ p : Fin 4 → Fin 4,
      (∑ q : Fin 4 → Fin 4, if subsetKeyEq S q p then g q else 0) /
        (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) =
    ∑ q : Fin 4 → Fin 4, g q := by
  have hk_eq : ∀ p q : Fin 4 → Fin 4, subsetKeyEq S q p = true →
      countStates4 (fun r => subsetKeyEq S r p) = countStates4 (fun r => subsetKeyEq S r q) :=
    fun p q hqp => by
      rw [countStates4_eq_sum, countStates4_eq_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq_b : subsetKeyEq S r p = subsetKeyEq S r q := by
        by_cases h1 : subsetKeyEq S r p = true
        · have hpq : subsetKeyEq S p q = true := by rwa [subsetKeyEq_symm]
          rw [h1, subsetKeyEq_trans S r p q h1 hpq]
        · have hf1 := bool_eq_false_of_ne_true h1
          have hf2 : subsetKeyEq S r q = false := by
            cases hx : subsetKeyEq S r q
            · rfl
            · exact absurd (subsetKeyEq_trans S r q p hx hqp) h1
          rw [hf1, hf2]
      exact congrArg (fun b : Bool => if b then (1 : ℕ) else 0) heq_b
  have hrew :
      (∑ p : Fin 4 → Fin 4,
        (∑ q : Fin 4 → Fin 4, if subsetKeyEq S q p then g q else 0) /
          (countStates4 (fun r => subsetKeyEq S r p) : ℝ)) =
      ∑ p : Fin 4 → Fin 4, ∑ q : Fin 4 → Fin 4,
        if subsetKeyEq S q p then g q / (countStates4 (fun r => subsetKeyEq S r q) : ℝ) else 0 :=
    Finset.sum_congr rfl fun p _ => by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqp : subsetKeyEq S q p = true
      · rw [ite_eq_left hqp, ite_eq_left hqp, hk_eq p q hqp, ← div_eq_mul_inv]
      · rw [bool_eq_false_of_ne_true hqp, bool_ite_false, bool_ite_false, zero_mul]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hrew_s :
      (∑ p : Fin 4 → Fin 4,
        if subsetKeyEq S q p then g q / (countStates4 (fun r => subsetKeyEq S r q) : ℝ) else 0) =
      ∑ p : Fin 4 → Fin 4,
        (if subsetKeyEq S p q then (1 : ℝ) else 0) *
          (g q / (countStates4 (fun r => subsetKeyEq S r q) : ℝ)) :=
    Finset.sum_congr rfl fun p _ => by
      rw [subsetKeyEq_symm S q p]
      cases subsetKeyEq S p q
      · rw [bool_ite_false, bool_ite_false, zero_mul]
      · rw [bool_ite_true, bool_ite_true, one_mul]
  have hcard :
      (∑ p : Fin 4 → Fin 4, if subsetKeyEq S p q then (1 : ℝ) else 0) =
        (countStates4 (fun p => subsetKeyEq S p q) : ℝ) := by
    rw [countStates4_eq_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ => by
      cases subsetKeyEq S p q
      · rw [bool_ite_false, bool_ite_false, Nat.cast_zero]
      · rw [bool_ite_true, bool_ite_true, Nat.cast_one]
  rw [hrew_s, ← Finset.sum_mul, hcard]
  have hpos : (countStates4 (fun r => subsetKeyEq S r q) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (countStates4_ker_pos S q).ne'
  field_simp [hpos]

private lemma comp1_mask_counts :
    (∑ S : Fin 6 → Bool, if isZeroBitSubset S then 1 else 0) = 23 ∧
    (∑ S : Fin 6 → Bool, if isOneBitSubset S then 1 else 0) = 1 ∧
    (∑ S : Fin 6 → Bool, if isTwoBitSubset S then 1 else 0) = 40 ∧
    (∀ S : Fin 6 → Bool, isOneBitSubset S = true → maskOfSubset S = ⟨18, by decide⟩) := by
  have hz : (∑ S : Fin 6 → Bool, if isZeroBitSubset S then 1 else 0) = 23 := by
    rw [sum_subsets_eq_sum_mask, sum_fin64_eq_chunks8]
    have h0 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 0 = 7 := by decide
    have h1 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 8 = 4 := by decide
    have h2 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 16 = 4 := by decide
    have h3 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 24 = 1 := by decide
    have h4 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 32 = 4 := by decide
    have h5 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 40 = 1 := by decide
    have h6 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 48 = 1 := by decide
    have h7 : countMaskChunk8 (fun m => isZeroBitSubset (subsetOfMask m)) 56 = 1 := by decide
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have ho : (∑ S : Fin 6 → Bool, if isOneBitSubset S then 1 else 0) = 1 := by
    rw [sum_subsets_eq_sum_mask, sum_fin64_eq_chunks8]
    have h0 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 0 = 0 := by decide
    have h1 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 8 = 0 := by decide
    have h2 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 16 = 1 := by decide
    have h3 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 24 = 0 := by decide
    have h4 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 32 = 0 := by decide
    have h5 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 40 = 0 := by decide
    have h6 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 48 = 0 := by decide
    have h7 : countMaskChunk8 (fun m => isOneBitSubset (subsetOfMask m)) 56 = 0 := by decide
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hpart :
      (∑ S : Fin 6 → Bool, if isZeroBitSubset S then 1 else 0) +
        (∑ S : Fin 6 → Bool, if isOneBitSubset S then 1 else 0) +
        (∑ S : Fin 6 → Bool, if isTwoBitSubset S then 1 else 0) = 64 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hone : ∀ S : Fin 6 → Bool,
        (if isZeroBitSubset S then 1 else 0) + (if isOneBitSubset S then 1 else 0) +
          (if isTwoBitSubset S then 1 else 0) = 1 := fun S => by
      unfold isTwoBitSubset isOneBitSubset
      cases isZeroBitSubset S <;>
        cases ((k4CompSum S 0 == 2) || (k4CompSum S 1 == 2) ||
          (k4CompSum S 2 == 2) || (k4CompSum S 3 == 2)) <;> decide
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ)) (fun S _ => hone S),
      Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Finset.prod_congr rfl (g := fun _ => (2 : ℕ)) (fun _ _ => Fintype.card_bool),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    norm_num
  have huniq : ∀ S : Fin 6 → Bool, isOneBitSubset S = true → maskOfSubset S = ⟨18, by decide⟩ := by
    let P : Fin 64 → Bool := fun m => !isOneBitSubset (subsetOfMask m) || (m == ⟨18, by decide⟩)
    have hall : ∀ m : Fin 64, P m = true :=
      all_masks_chunk8 P (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    intro S hS
    have hm := hall (maskOfSubset S)
    dsimp only [P] at hm
    rw [subsetOfMask_maskOfSubset S, hS, Bool.not_true, Bool.false_or] at hm
    exact eq_of_beq hm
  exact ⟨hz, ho, by omega, huniq⟩

private lemma fiber_shift_bij (S : Fin 6 → Bool) (p q0 : Fin 4 → Fin 4) (d t : Fin 4)
    (hq0 : subsetKeyEq S q0 (fun _ => 0) = true) :
    countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) =
      countStates4 (fun q => subsetKeyEq S q p &&
        targetSum q 0 1 2 3 d == z4Add t (targetSum q0 0 1 2 3 0)) := by
  let s := targetSum q0 0 1 2 3 0
  let f : (Fin 4 → Fin 4) → (Fin 4 → Fin 4) := fun q i => z4Add (q i) (q0 i)
  refine countStates4_bij _ _ f (fun q i => z4Sub (q i) (q0 i))
    (fun q => funext fun i => z4Sub_add_cancel (q i) (q0 i))
    (fun q => funext fun i => z4Add_sub_cancel (q i) (q0 i)) (fun q => ?_)
  have hk_eq : subsetKeyEq S (f q) p = subsetKeyEq S q p := by
    have h1 := subsetKeyEq_add_shift S q p q0
    have h2 : subsetKeyEq S (fun i => z4Add (p i) (q0 i)) p = true := by
      simpa only [z4_one_mul] using subsetKeyEq_ker_add S p q0 hq0 1
    have h2s : subsetKeyEq S p (fun i => z4Add (p i) (q0 i)) = true := by
      rwa [subsetKeyEq_symm]
    rw [← h1]
    by_cases hfp : subsetKeyEq S (f q) p = true
    · rw [hfp, subsetKeyEq_trans S (f q) p _ hfp h2s]
    · have hf1 := bool_eq_false_of_ne_true hfp
      have hf2 : subsetKeyEq S (f q) (fun i => z4Add (p i) (q0 i)) = false := by
        cases hx : subsetKeyEq S (f q) (fun i => z4Add (p i) (q0 i))
        · rfl
        · exact absurd (subsetKeyEq_trans S (f q) _ p hx h2) hfp
      rw [hf1, hf2]
  have ht_eq : (targetSum q 0 1 2 3 d == t) = (targetSum (f q) 0 1 2 3 d == z4Add t s) := by
    rw [targetSum_shift_add q q0 d]
    have hb : ∀ a t0 s0 : Fin 4, (a == t0) = (z4Add a s0 == z4Add t0 s0) := fun a t0 s0 => by
      fin_cases a <;> fin_cases t0 <;> fin_cases s0 <;> decide
    exact hb _ t s
  rw [hk_eq, ht_eq]

private lemma fiber_sum_eq_ksz (S : Fin 6 → Bool) (p : Fin 4 → Fin 4) (d : Fin 4) :
    (∑ t : Fin 4, countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t)) =
      countStates4 (fun q => subsetKeyEq S q p) := by
  simp_rw [countStates4_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (targetSum q 0 1 2 3 d)]
  · rw [fin4_beq_self, Bool.and_true]
  · intro t _ hne; rw [fin4_beq_eq_false (Ne.symm hne), Bool.and_false, bool_ite_false]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma card_states4 : (Fintype.card (Fin 4 → Fin 4) : ℝ) = 256 := by
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]; norm_num

private lemma avg_predictor_count (S : Fin 6 → Bool) (d : Fin 4) (f : (Fin 6 → Fin 4) → Fin 4) :
    (countStates4 (fun p => targetSum p 0 1 2 3 d == f (subsetKey S p)) : ℝ) =
      ∑ p : Fin 4 → Fin 4,
        (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) /
          (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by
  have hkey_eq : ∀ p q : Fin 4 → Fin 4, subsetKeyEq S q p = true → subsetKey S q = subsetKey S p :=
    fun p q hqp => funext fun e => by
      unfold subsetKey
      cases hSe : S e
      · rfl
      · rw [bool_ite_true, bool_ite_true]
        exact (z4Sub_eq_iff_edge_eq (q (k4U e)) (q (k4V e)) (p (k4U e)) (p (k4V e))).mpr
          ((subsetKeyEq_iff_ker S q p).mp hqp e hSe)
  have hcast :
      (∑ q : Fin 4 → Fin 4, ((if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℕ) else 0 : ℕ) : ℝ)) =
        ∑ q : Fin 4 → Fin 4, if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun q _ => by
      cases targetSum q 0 1 2 3 d == f (subsetKey S q)
      · rw [bool_ite_false, bool_ite_false, Nat.cast_zero]
      · rw [bool_ite_true, bool_ite_true, Nat.cast_one]
  rw [countStates4_eq_sum, Nat.cast_sum, hcast,
    ← avg_over_coset S (fun q => if targetSum q 0 1 2 3 d == f (subsetKey S q) then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine congrArg (fun x : ℝ => x / (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) ?_
  rw [countStates4_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hqp : subsetKeyEq S q p = true
  · rw [ite_eq_left hqp, hkey_eq p q hqp, hqp, Bool.true_and]
    cases targetSum q 0 1 2 3 d == f (subsetKey S p)
    · rw [bool_ite_false, bool_ite_false, Nat.cast_zero]
    · rw [bool_ite_true, bool_ite_true, Nat.cast_one]
  · rw [bool_eq_false_of_ne_true hqp, bool_ite_false, Bool.false_and, bool_ite_false, Nat.cast_zero]

/-- **Theorem 4 (`b2_ksubset_component_homomorphism`)**:
Exact `23 / 1 / 40` partition over all `2^6 = 64` undirected edge subsets of `K₄(ℤ₄)` for `comp1`
(`r = k(0→1) + k(2→3) + d`), unique 1-bit mask `18` (`M₃ = {(0,2),(1,3)}`), exact 2-bit rewiring
`M₂ = {(0,3),(2,1)}` (and `{(0,2),(3,1)}` / general `FourDistinct` rewiring), and complete
`MI` / Bayes-accuracy trichotomy. -/
theorem b2_ksubset_component_homomorphism :
    ((∑ S : Fin 6 → Bool, if isZeroBitSubset S then 1 else 0) = 23 ∧
      (∑ S : Fin 6 → Bool, if isOneBitSubset S then 1 else 0) = 1 ∧
      (∑ S : Fin 6 → Bool, if isTwoBitSubset S then 1 else 0) = 40 ∧
      (23 : ℕ) + 1 + 40 = 64) ∧
    (∀ S : Fin 6 → Bool, isOneBitSubset S = true → maskOfSubset S = ⟨18, by decide⟩) ∧
    (∀ (p : Fin 4 → Fin 4) (d : Fin 4),
      z4Add (z4Add (edgeZ4 p 0 3) (edgeZ4 p 2 1)) d = targetSum p 0 1 2 3 d ∧
      z4Add (z4Add (edgeZ4 p 0 2) (edgeZ4 p 3 1)) d = targetSum p 0 1 3 2 d ∧
      ∀ (u v w z : Fin 4),
        z4Add (edgeZ4 p u z) (edgeZ4 p w v) = z4Add (edgeZ4 p u v) (edgeZ4 p w z)) ∧
    (∀ (S : Fin 6 → Bool) (d : Fin 4),
      (isZeroBitSubset S = true →
        subsetMI4 S d = 0 ∧
        ∀ f : (Fin 6 → Fin 4) → Fin 4,
          (countStates4 (fun p => targetSum p 0 1 2 3 d == f (subsetKey S p)) : ℝ) / 256 = 1 / 4) ∧
      (isOneBitSubset S = true →
        subsetMI4 S d = Real.log 2 ∧
        ∀ f : (Fin 6 → Fin 4) → Fin 4,
          (countStates4 (fun p => targetSum p 0 1 2 3 d == f (subsetKey S p)) : ℝ) / 256 ≤ 1 / 2) ∧
      (isTwoBitSubset S = true →
        subsetMI4 S d = 2 * Real.log 2 ∧
        ∃ f : (Fin 6 → Fin 4) → Fin 4,
          ∀ p : Fin 4 → Fin 4, targetSum p 0 1 2 3 d = f (subsetKey S p))) := by
  refine ⟨⟨comp1_mask_counts.1, comp1_mask_counts.2.1, comp1_mask_counts.2.2.1, by norm_num⟩,
    comp1_mask_counts.2.2.2, ?_, ?_⟩
  · intro p d
    have hrew : ∀ u v w z : Fin 4,
        z4Add (edgeZ4 p u z) (edgeZ4 p w v) = z4Add (edgeZ4 p u v) (edgeZ4 p w z) :=
      fun u v w z => by
        unfold edgeZ4
        have h : ∀ a b c d' : Fin 4,
            z4Add (z4Sub d' a) (z4Sub b c) = z4Add (z4Sub b a) (z4Sub d' c) := by
          intro a b c d'; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d' <;> decide
        exact h (p u) (p v) (p w) (p z)
    exact ⟨by unfold targetSum; rw [hrew 0 1 2 3], by unfold targetSum; rw [hrew 0 1 3 2], hrew⟩
  · intro S d
    have hdiff_ker : ∀ p q : Fin 4 → Fin 4, subsetKeyEq S q p = true →
        subsetKeyEq S (fun i => z4Sub (q i) (p i)) (fun _ => 0) = true := fun p q hqp => by
      rw [subsetKeyEq_iff_ker] at hqp ⊢
      intro e hSe; rw [z4Sub_zero, z4Sub_zero]; exact hqp e hSe
    have hmi_eq : subsetMI4 S d = (1 / 256 : ℝ) *
        ∑ p : Fin 4 → Fin 4, ∑ t : Fin 4,
          ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
            (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
          Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
            (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) := by
      unfold subsetMI4
      exact congrArg ((1 / 256 : ℝ) * ·) (sum_states4_eq_sum_fn (fun p =>
        ∑ t : Fin 4,
          ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
            (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
          Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
            (countStates4 (fun q => subsetKeyEq S q p) : ℝ))))
    refine ⟨?_, ?_, ?_⟩
    · -- Zero-bit case
      intro h0
      have hex1 : ∃ q0 : Fin 4 → Fin 4,
          subsetKeyEq S q0 (fun _ => 0) = true ∧ targetSum q0 0 1 2 3 0 = 1 := by
        have hpick : ∀ r : Fin 4, (k4CompSum S r == 1 || k4CompSum S r == 3) = true →
            ∃ q0 : Fin 4 → Fin 4,
              subsetKeyEq S q0 (fun _ => 0) = true ∧ targetSum q0 0 1 2 3 0 = 1 := fun r hr => by
          rcases exists_ker_shift_of_compSum S r with ⟨hkr, htr⟩
          let qr : Fin 4 → Fin 4 := fun x => if k4Rep S x == r then 1 else 0
          have hor : k4CompSum S r = 1 ∨ k4CompSum S r = 3 := by
            generalize k4CompSum S r = v at hr ⊢
            fin_cases v
            · exact absurd hr (by decide)
            · exact Or.inl rfl
            · exact absurd hr (by decide)
            · exact Or.inr rfl
          rcases hor with h1 | h3
          · exact ⟨qr, hkr, htr.trans h1⟩
          · have hkr3 : subsetKeyEq S (fun i => z4Mul 3 (qr i)) (fun _ => 0) = true := by
              have h := subsetKeyEq_ker_add S (fun _ => 0) qr hkr 3
              have hz : (fun i => z4Add ((fun _ => (0 : Fin 4)) i) (z4Mul 3 (qr i))) =
                  (fun i => z4Mul 3 (qr i)) := funext fun i => z4Zero_add _
              rwa [hz] at h
            exact ⟨fun i => z4Mul 3 (qr i), hkr3, by rw [targetSum_mul, htr, h3]; decide⟩
        unfold isZeroBitSubset at h0
        simp only [Bool.or_eq_true] at h0
        rcases h0 with (((c0 | c1) | c2) | c3)
        · exact hpick 0 ((Bool.or_eq_true _ _).mpr c0)
        · exact hpick 1 ((Bool.or_eq_true _ _).mpr c1)
        · exact hpick 2 ((Bool.or_eq_true _ _).mpr c2)
        · exact hpick 3 ((Bool.or_eq_true _ _).mpr c3)
      rcases hex1 with ⟨q0, hq0_ker, hq0_t⟩
      have hfib_eq : ∀ (p : Fin 4 → Fin 4) (t : Fin 4),
          4 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) =
            countStates4 (fun q => subsetKeyEq S q p) := fun p t => by
        have hstep : ∀ a : Fin 4,
            countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == a) =
              countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == z4Add a 1) :=
          fun a => by simpa only [hq0_t] using fiber_shift_bij S p q0 d a hq0_ker
        have h01 := hstep 0; have h12 := hstep 1; have h23 := hstep 2
        rw [show z4Add 0 1 = (1 : Fin 4) by decide] at h01
        rw [show z4Add 1 1 = (2 : Fin 4) by decide] at h12
        rw [show z4Add 2 1 = (3 : Fin 4) by decide] at h23
        have hsum := fiber_sum_eq_ksz S p d
        rw [Fin.sum_univ_four] at hsum
        fin_cases t
        · change 4 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == 0) = _
          omega
        · change 4 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == 1) = _
          omega
        · change 4 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == 2) = _
          omega
        · change 4 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == 3) = _
          omega
      constructor
      · rw [hmi_eq, Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun t _ => ?_,
          mul_zero]
        have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
        have hf4 : 4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) =
            (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by exact_mod_cast hfib_eq p t
        rw [hf4, div_self hpos, Real.log_one, mul_zero]
      · intro f
        rw [avg_predictor_count S d f]
        have hpt : ∀ p : Fin 4 → Fin 4,
            (countStates4 (fun q => subsetKeyEq S q p &&
              targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) /
              (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = 1 / 4 := fun p => by
          have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
          have hf4 : 4 * (countStates4 (fun q => subsetKeyEq S q p &&
              targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) =
              (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by
            exact_mod_cast hfib_eq p (f (subsetKey S p))
          field_simp [hpos]; linarith only [hf4]
        rw [Finset.sum_congr rfl fun p _ => hpt p]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4]; norm_num
    · -- One-bit case: unique mask 18 = {(0,2), (1,3)}
      intro h1
      have hS18 : S = subsetOfMask ⟨18, by decide⟩ := by
        rw [← comp1_mask_counts.2.2.2 S h1, subsetOfMask_maskOfSubset S]
      have hcs_even : ∀ r : Fin 4, k4CompSum S r = 0 ∨ k4CompSum S r = 2 := fun r => by
        rw [hS18]; fin_cases r <;> decide
      have hex2 : ∃ q0 : Fin 4 → Fin 4,
          subsetKeyEq S q0 (fun _ => 0) = true ∧ targetSum q0 0 1 2 3 0 = 2 := by
        rw [hS18]
        rcases exists_ker_shift_of_compSum (subsetOfMask ⟨18, by decide⟩) 0 with ⟨hk0, ht0⟩
        exact ⟨_, hk0, ht0.trans (by decide)⟩
      rcases hex2 with ⟨q0, hq0_ker, hq0_t⟩
      have hpar_const : ∀ (p q : Fin 4 → Fin 4), subsetKeyEq S q p = true →
          targetSum q 0 1 2 3 d = targetSum p 0 1 2 3 d ∨
            targetSum q 0 1 2 3 d = z4Add (targetSum p 0 1 2 3 d) 2 := fun p q hqp => by
        let z : Fin 4 → Fin 4 := fun i => z4Sub (q i) (p i)
        have hmul_even : ∀ a c : Fin 4, c = 0 ∨ c = 2 → z4Mul a c = 0 ∨ z4Mul a c = 2 :=
          fun a c hc => by rcases hc with rfl | rfl <;> fin_cases a <;> decide
        have hadd_even : ∀ x y : Fin 4, (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) →
            z4Add x y = 0 ∨ z4Add x y = 2 := fun x y hx hy => by
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
        have hz_even : targetSum z 0 1 2 3 0 = 0 ∨ targetSum z 0 1 2 3 0 = 2 := by
          rw [targetSum_eq_sum_compSum S z (hdiff_ker p q hqp)]
          exact hadd_even _ _
            (hadd_even _ _ (hmul_even _ _ (hcs_even 0)) (hmul_even _ _ (hcs_even 1)))
            (hadd_even _ _ (hmul_even _ _ (hcs_even 2)) (hmul_even _ _ (hcs_even 3)))
        have hq_eq : q = fun i => z4Add (p i) (z i) := funext fun i => by
          dsimp only [z]; rw [z4Add_comm, z4Sub_add_cancel]
        rw [hq_eq, targetSum_shift_add]
        rcases hz_even with hz0 | hz2
        · exact Or.inl (by rw [hz0, z4Add_zero])
        · exact Or.inr (by rw [hz2])
      have hfib_1bit : ∀ (p : Fin 4 → Fin 4) (t : Fin 4),
          2 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) =
            if t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
            then countStates4 (fun q => subsetKeyEq S q p) else 0 := fun p t => by
        have hzero_other : ∀ t' : Fin 4,
            ¬(t' = targetSum p 0 1 2 3 d ∨ t' = z4Add (targetSum p 0 1 2 3 d) 2) →
            countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t') = 0 :=
          fun t' hnot => by
            rw [countStates4_eq_sum]
            refine Finset.sum_eq_zero fun q _ => ?_
            by_cases hqp : subsetKeyEq S q p = true
            · have hne : targetSum q 0 1 2 3 d ≠ t' := fun heq => by
                rcases hpar_const p q hqp with ha | hb
                · exact hnot (Or.inl (heq.symm.trans ha))
                · exact hnot (Or.inr (heq.symm.trans hb))
              rw [hqp, Bool.true_and, fin4_beq_eq_false hne, bool_ite_false]
            · rw [bool_eq_false_of_ne_true hqp, Bool.false_and, bool_ite_false]
        have hpair :
            countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == targetSum p 0 1 2 3 d) =
              countStates4 (fun q => subsetKeyEq S q p &&
                targetSum q 0 1 2 3 d == z4Add (targetSum p 0 1 2 3 d) 2) := by
          simpa only [hq0_t] using fiber_shift_bij S p q0 d (targetSum p 0 1 2 3 d) hq0_ker
        have hsum := fiber_sum_eq_ksz S p d
        have hsplit :
            (∑ x : Fin 4, countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == x)) =
              countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == targetSum p 0 1 2 3 d) +
              countStates4 (fun q => subsetKeyEq S q p &&
                targetSum q 0 1 2 3 d == z4Add (targetSum p 0 1 2 3 d) 2) := by
          rw [Fin.sum_univ_four]
          have h4 : ∀ r0 : Fin 4, r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by decide
          rcases h4 (targetSum p 0 1 2 3 d) with hr | hr | hr | hr
          · rw [hr, show z4Add 0 2 = (2 : Fin 4) by decide,
              hzero_other 1 (by rw [hr]; decide), hzero_other 3 (by rw [hr]; decide)]; omega
          · rw [hr, show z4Add 1 2 = (3 : Fin 4) by decide,
              hzero_other 0 (by rw [hr]; decide), hzero_other 2 (by rw [hr]; decide)]; omega
          · rw [hr, show z4Add 2 2 = (0 : Fin 4) by decide,
              hzero_other 1 (by rw [hr]; decide), hzero_other 3 (by rw [hr]; decide)]; omega
          · rw [hr, show z4Add 3 2 = (1 : Fin 4) by decide,
              hzero_other 0 (by rw [hr]; decide), hzero_other 2 (by rw [hr]; decide)]; omega
        rw [hsplit] at hsum
        by_cases ht_in : t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
        · rw [ite_eq_left ht_in]
          rcases ht_in with rfl | rfl <;> omega
        · rw [ite_eq_right ht_in, hzero_other t ht_in]
      constructor
      · rw [hmi_eq]
        have hpt : ∀ p : Fin 4 → Fin 4,
            (∑ t : Fin 4,
              ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
              Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ))) = Real.log 2 := fun p => by
          have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
          have hterm : ∀ t : Fin 4,
              ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
              Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) =
              if t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
              then (1 / 2 : ℝ) * Real.log 2 else 0 := fun t => by
            have hf := hfib_1bit p t
            by_cases hin : t = targetSum p 0 1 2 3 d ∨ t = z4Add (targetSum p 0 1 2 3 d) 2
            · rw [ite_eq_left hin] at hf ⊢
              have hfr : 2 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) =
                  (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by exact_mod_cast hf
              rw [show (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                  (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = 1 / 2 by field_simp [hpos]; linarith only [hfr],
                show 4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                  (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = 2 by field_simp [hpos]; linarith only [hfr]]
            · rw [ite_eq_right hin] at hf ⊢
              have hf0 : (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) = 0 := by
                exact_mod_cast (show countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) = 0 by omega)
              rw [hf0, zero_div, zero_mul]
          rw [Finset.sum_congr rfl fun t _ => hterm t, Fin.sum_univ_four]
          have h4 : ∀ r0 : Fin 4, r0 = 0 ∨ r0 = 1 ∨ r0 = 2 ∨ r0 = 3 := by decide
          rcases h4 (targetSum p 0 1 2 3 d) with hr | hr | hr | hr
          · rw [hr, show z4Add 0 2 = (2 : Fin 4) by decide, ite_eq_left (Or.inl rfl),
              ite_eq_right (by decide), ite_eq_left (Or.inr rfl), ite_eq_right (by decide)]; ring
          · rw [hr, show z4Add 1 2 = (3 : Fin 4) by decide, ite_eq_right (by decide),
              ite_eq_left (Or.inl rfl), ite_eq_right (by decide), ite_eq_left (Or.inr rfl)]; ring
          · rw [hr, show z4Add 2 2 = (0 : Fin 4) by decide, ite_eq_left (Or.inr rfl),
              ite_eq_right (by decide), ite_eq_left (Or.inl rfl), ite_eq_right (by decide)]; ring
          · rw [hr, show z4Add 3 2 = (1 : Fin 4) by decide, ite_eq_right (by decide),
              ite_eq_left (Or.inr rfl), ite_eq_right (by decide), ite_eq_left (Or.inl rfl)]; ring
        rw [Finset.sum_congr rfl fun p _ => hpt p]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4]; ring
      · intro f
        rw [avg_predictor_count S d f]
        have hsum_le :
            (∑ p : Fin 4 → Fin 4,
              (countStates4 (fun q => subsetKeyEq S q p &&
                targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) ≤
            ∑ _ : Fin 4 → Fin 4, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun p _ => by
            have hpos : 0 < (countStates4 (fun q => subsetKeyEq S q p) : ℝ) :=
              Nat.cast_pos.mpr (countStates4_ker_pos S p)
            have hfib := hfib_1bit p (f (subsetKey S p))
            have hle_nat :
                2 * countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) ≤
                  countStates4 (fun q => subsetKeyEq S q p) := by
              by_cases hin : f (subsetKey S p) = targetSum p 0 1 2 3 d ∨
                  f (subsetKey S p) = z4Add (targetSum p 0 1 2 3 d) 2
              · rw [ite_eq_left hin] at hfib; omega
              · rw [ite_eq_right hin] at hfib; omega
            have hle_r :
                2 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == f (subsetKey S p)) : ℝ) ≤
                  (countStates4 (fun q => subsetKeyEq S q p) : ℝ) := by exact_mod_cast hle_nat
            rw [div_le_iff₀ hpos]; linarith only [hle_r]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4] at hsum_le
        linarith only [hsum_le]
    · -- Two-bit case: every component sum is 0 mod 4
      intro h2
      have hcs0 : ∀ r : Fin 4, k4CompSum S r = 0 := by
        unfold isTwoBitSubset isOneBitSubset at h2
        have hnot0 : isZeroBitSubset S = false := by
          cases hx : isZeroBitSubset S
          · rfl
          · rw [hx] at h2; simp only [Bool.not_true, Bool.false_and] at h2
            exact absurd h2 Bool.false_ne_true
        rw [hnot0] at h2
        simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true'] at h2
        unfold isZeroBitSubset at hnot0
        simp only [Bool.or_eq_false_iff] at hnot0 h2
        have hz_of : ∀ x : Fin 4, (x == 1) = false → (x == 3) = false → (x == 2) = false → x = 0 :=
          fun x h1' h3' h2' => by
            fin_cases x
            · rfl
            · exact absurd h1' (by decide)
            · exact absurd h2' (by decide)
            · exact absurd h3' (by decide)
        intro r; fin_cases r
        · exact hz_of _ hnot0.1.1.1.1 hnot0.1.1.1.2 h2.1.1.1
        · exact hz_of _ hnot0.1.1.2.1 hnot0.1.1.2.2 h2.1.1.2
        · exact hz_of _ hnot0.1.2.1 hnot0.1.2.2 h2.1.2
        · exact hz_of _ hnot0.2.1 hnot0.2.2 h2.2
      have hdet : ∀ (p q : Fin 4 → Fin 4), subsetKeyEq S q p = true →
          targetSum q 0 1 2 3 d = targetSum p 0 1 2 3 d := fun p q hqp => by
        let z : Fin 4 → Fin 4 := fun i => z4Sub (q i) (p i)
        have ht_z := targetSum_eq_sum_compSum S z (hdiff_ker p q hqp)
        rw [hcs0 0, hcs0 1, hcs0 2, hcs0 3] at ht_z
        simp only [z4Mul_zero, z4Add_zero] at ht_z
        have hq_eq : q = fun i => z4Add (p i) (z i) := funext fun i => by
          dsimp only [z]; rw [z4Add_comm, z4Sub_add_cancel]
        rw [hq_eq, targetSum_shift_add, ht_z, z4Add_zero]
      constructor
      · rw [hmi_eq]
        have hpt : ∀ p : Fin 4 → Fin 4,
            (∑ t : Fin 4,
              ((countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ)) *
              Real.log (4 * (countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ))) = 2 * Real.log 2 := fun p => by
          have hpos : (countStates4 (fun q => subsetKeyEq S q p) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (countStates4_ker_pos S p).ne'
          rw [Finset.sum_eq_single (targetSum p 0 1 2 3 d)]
          · have hfull : countStates4 (fun q => subsetKeyEq S q p &&
                targetSum q 0 1 2 3 d == targetSum p 0 1 2 3 d) =
                countStates4 (fun q => subsetKeyEq S q p) := by
              rw [countStates4_eq_sum, countStates4_eq_sum]
              exact Finset.sum_congr rfl fun q _ => by
                by_cases hqp : subsetKeyEq S q p = true
                · rw [hqp, Bool.true_and, fin4_beq_eq_true (hdet p q hqp)]
                · rw [bool_eq_false_of_ne_true hqp, Bool.false_and]
            rw [hfull, div_self hpos, one_mul,
              show 4 * (countStates4 (fun q => subsetKeyEq S q p) : ℝ) /
                (countStates4 (fun q => subsetKeyEq S q p) : ℝ) = (2 : ℝ) * 2 by
                  field_simp [hpos]; norm_num,
              Real.log_mul (by norm_num) (by norm_num)]
            ring
          · intro t _ hne
            have hz : countStates4 (fun q => subsetKeyEq S q p && targetSum q 0 1 2 3 d == t) = 0 := by
              rw [countStates4_eq_sum]
              exact Finset.sum_eq_zero fun q _ => by
                by_cases hqp : subsetKeyEq S q p = true
                · rw [hqp, Bool.true_and, fin4_beq_eq_false (by rw [hdet p q hqp]; exact Ne.symm hne),
                    bool_ite_false]
                · rw [bool_eq_false_of_ne_true hqp, Bool.false_and, bool_ite_false]
            rw [hz, Nat.cast_zero, zero_div, zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Finset.sum_congr rfl fun p _ => hpt p]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_states4]; ring
      · classical
        refine ⟨fun k =>
          if h : ∃ p : Fin 4 → Fin 4, subsetKey S p = k then
            targetSum (Classical.choose h) 0 1 2 3 d
          else 0, fun p => ?_⟩
        have hex : ∃ q : Fin 4 → Fin 4, subsetKey S q = subsetKey S p := ⟨p, rfl⟩
        dsimp only
        rw [dite_eq_left hex]
        have hch := Classical.choose_spec hex
        have hkeq : subsetKeyEq S (Classical.choose hex) p = true := by
          rw [subsetKeyEq_iff_ker]
          intro e hSe
          have he := congrFun hch e
          unfold subsetKey at he
          rw [ite_eq_left hSe, ite_eq_left hSe] at he
          exact (z4Sub_eq_iff_edge_eq (Classical.choose hex (k4U e)) (Classical.choose hex (k4V e))
            (p (k4U e)) (p (k4V e))).mp he
        exact (hdet p (Classical.choose hex) hkeq).symm

/-- Coboundary shift of a `ℤ₄` edge labeling `k` by node gauge `δτ : Fin n → Fin 4`. -/
def z4CoboundaryShift {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4)
    (i j : Fin n) : Fin 4 :=
  z4Add (k i j) (z4Sub (δτ j) (δτ i))

/-- **Theorem 5 (`discrete_coboundary_blindness`)**:
Any `ℤ₄` coboundary shift preserves `100%` of triangle cocycle holonomies while shifting every
cross-gauge edge (`δτ i ≠ δτ j`) strictly off truth, instantiated on `δτ = (0, 0, 1, 1)`. -/
theorem discrete_coboundary_blindness :
    (∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j l : Fin n),
      z4Add (z4Add (z4CoboundaryShift k δτ i j) (z4CoboundaryShift k δτ j l))
        (z4CoboundaryShift k δτ l i) =
      z4Add (z4Add (k i j) (k j l)) (k l i)) ∧
    (∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j : Fin n),
      δτ i ≠ δτ j → z4CoboundaryShift k δτ i j ≠ k i j) ∧
    (∀ (p : Fin 4 → Fin 4),
      let k := fun i j : Fin 4 => edgeZ4 p i j
      let δτ : Fin 4 → Fin 4 := mkState4 0 0 1 1
      let k' := z4CoboundaryShift k δτ
      (∀ i j l : Fin 4, z4Add (z4Add (k' i j) (k' j l)) (k' l i) = 0) ∧
      (∀ i j : Fin 4, δτ i ≠ δτ j → k' i j ≠ k i j) ∧
      (k' 0 2 ≠ k 0 2 ∧ k' 0 3 ≠ k 0 3 ∧ k' 1 2 ≠ k 1 2 ∧ k' 1 3 ≠ k 1 3 ∧
        k' 2 0 ≠ k 2 0 ∧ k' 3 0 ≠ k 3 0 ∧ k' 2 1 ≠ k 2 1 ∧ k' 3 1 ≠ k 3 1)) := by
  have htri : ∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j l : Fin n),
      z4Add (z4Add (z4CoboundaryShift k δτ i j) (z4CoboundaryShift k δτ j l))
        (z4CoboundaryShift k δτ l i) =
      z4Add (z4Add (k i j) (k j l)) (k l i) := fun k δτ i j l => by
    unfold z4CoboundaryShift
    have h : ∀ (a b c x y z : Fin 4),
        z4Add (z4Add (z4Add a (z4Sub y x)) (z4Add b (z4Sub z y))) (z4Add c (z4Sub x z)) =
          z4Add (z4Add a b) c := fun a b c x y z => by
      have hz_cancel : z4Add (z4Add (z4Sub y x) (z4Sub z y)) (z4Sub x z) = 0 := by
        fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
      rw [z4Add_swap4 a (z4Sub y x) b (z4Sub z y),
        z4Add_swap4 (z4Add a b) (z4Add (z4Sub y x) (z4Sub z y)) c (z4Sub x z),
        hz_cancel, z4Add_zero]
    exact h (k i j) (k j l) (k l i) (δτ i) (δτ j) (δτ l)
  have hne : ∀ {n : ℕ} (k : Fin n → Fin n → Fin 4) (δτ : Fin n → Fin 4) (i j : Fin n),
      δτ i ≠ δτ j → z4CoboundaryShift k δτ i j ≠ k i j := fun k δτ i j hδ hEq => by
    unfold z4CoboundaryShift at hEq
    have hc : z4Sub (z4Add (k i j) (z4Sub (δτ j) (δτ i))) (k i j) = z4Sub (k i j) (k i j) :=
      congrArg (fun x => z4Sub x (k i j)) hEq
    rw [z4Add_comm, z4Add_sub_cancel, z4Sub_self] at hc
    exact hδ ((z4Sub_eq_zero_iff (δτ j) (δτ i)).mp hc).symm
  refine ⟨htri, hne, fun p => ?_⟩
  dsimp only
  refine ⟨fun i j l => ?_, fun i j h => hne _ _ i j h,
    hne _ _ 0 2 (by decide), hne _ _ 0 3 (by decide),
    hne _ _ 1 2 (by decide), hne _ _ 1 3 (by decide),
    hne _ _ 2 0 (by decide), hne _ _ 3 0 (by decide),
    hne _ _ 2 1 (by decide), hne _ _ 3 1 (by decide)⟩
  rw [htri]
  unfold edgeZ4
  have hz3 : ∀ a b c : Fin 4, z4Add (z4Add (z4Sub b a) (z4Sub c b)) (z4Sub a c) = 0 := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact hz3 (p i) (p j) (p l)

/-! ## Section 4: `EM2` `K₄` Holonomy Contraction Factor (`operators_s20c.py`) -/

/-- Exact normalized linearized 1-layer `EM2` step on the invariant `K₄` 2D phase subspace. -/
noncomputable def em2LinStep (μ : ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  ((xy.1 + 4 * μ * xy.2) / (1 + 2 * μ), (xy.2 + μ * xy.1) / (1 + 2 * μ))

/-- Triangle holonomy defect `H = θ₀₁ + θ₁₂ + θ₂₀ = x - 2 * y` on the invariant subspace. -/
def holDefect (xy : ℝ × ℝ) : ℝ := xy.1 - 2 * xy.2

/-- **Theorem 6 (`em2_k4_holonomy_contraction_factor`)**:
Matches `operators_s20c.py` (`EM2_ALPHA = 65/100`, `W = 512`, `τ_deg = 0.25 / √512`,
`μ = α / (3 + τ_deg)`): exact 2-layer contraction factor `λ = ((1 - 2μ) / (1 + 2μ))²`,
`α₀₁ = π` edge-sign preservation, `0.157 < λ < 0.158 < 1/5`, and `√2 * λ < 1/2`. -/
theorem em2_k4_holonomy_contraction_factor :
    (∀ (μ : ℝ) (xy : ℝ × ℝ), 1 + 2 * μ ≠ 0 →
      holDefect (em2LinStep μ xy) = ((1 - 2 * μ) / (1 + 2 * μ)) * holDefect xy ∧
      holDefect (em2LinStep μ (em2LinStep μ xy)) =
        ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2 * holDefect xy) ∧
    (∀ μ : ℝ, 0 < 2 * μ → 2 * μ < 1 →
      (-1 + 2 * μ < 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 + 2 * μ)) ∧
    (let τ_deg : ℝ := (1 / 4 : ℝ) / Real.sqrt 512
     let μ : ℝ := (65 / 100 : ℝ) / (3 + τ_deg)
     let lam : ℝ := ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2
     (0.157 : ℝ) < lam ∧ lam < (0.158 : ℝ) ∧ lam < (1 / 5 : ℝ) ∧
       Real.sqrt 2 * lam < (1 / 2 : ℝ)) := by
  have h1 : ∀ (μ : ℝ) (xy : ℝ × ℝ), 1 + 2 * μ ≠ 0 →
      holDefect (em2LinStep μ xy) = ((1 - 2 * μ) / (1 + 2 * μ)) * holDefect xy :=
    fun μ xy hne => by unfold holDefect em2LinStep; dsimp only; field_simp [hne]; ring
  refine ⟨fun μ xy hne => ⟨h1 μ xy hne, by rw [h1 μ (em2LinStep μ xy) hne, h1 μ xy hne]; ring⟩,
    fun μ hpos hlt => ⟨by linarith only [hlt], by norm_num, by linarith only [hpos]⟩, ?_⟩
  dsimp only
  have h22 : (22 : ℝ) < Real.sqrt 512 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h23 : Real.sqrt 512 < (23 : ℝ) := by
    calc Real.sqrt 512 < Real.sqrt ((23 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 23 := Real.sqrt_sq (by norm_num)
  set τ_deg : ℝ := (1 / 4 : ℝ) / Real.sqrt 512
  have htd_lo : (1 / 92 : ℝ) < τ_deg := by
    dsimp only [τ_deg]; rw [div_lt_div_iff₀ (by norm_num) (by linarith only [h22])]
    linarith only [h23]
  have htd_hi : τ_deg < (1 / 88 : ℝ) := by
    dsimp only [τ_deg]; rw [div_lt_div_iff₀ (by linarith only [h22]) (by norm_num)]
    linarith only [h22]
  set μ : ℝ := (65 / 100 : ℝ) / (3 + τ_deg)
  have hμ_lo : (286 / 1325 : ℝ) < μ := by
    dsimp only [μ]
    calc (286 / 1325 : ℝ) = (65 / 100 : ℝ) / (3 + 1 / 88) := by norm_num
      _ < (65 / 100 : ℝ) / (3 + τ_deg) :=
        div_lt_div_of_pos_left (by norm_num) (by linarith only [htd_lo]) (by linarith only [htd_hi])
  have hμ_hi : μ < (299 / 1385 : ℝ) := by
    dsimp only [μ]
    calc (65 / 100 : ℝ) / (3 + τ_deg)
        < (65 / 100 : ℝ) / (3 + 1 / 92) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith only [htd_lo])
      _ = (299 / 1385 : ℝ) := by norm_num
  have hden_pos : 0 < 1 + 2 * μ := by linarith only [hμ_lo]
  have hrat_lo : (3968 / 10000 : ℝ) < (1 - 2 * μ) / (1 + 2 * μ) := by
    rw [lt_div_iff₀ hden_pos]; linarith only [hμ_hi]
  have hrat_hi : (1 - 2 * μ) / (1 + 2 * μ) < (3970 / 10000 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]; linarith only [hμ_lo]
  have hlam_lo : (0.157 : ℝ) < ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2 := by nlinarith only [hrat_lo]
  have hlam_hi : ((1 - 2 * μ) / (1 + 2 * μ)) ^ 2 < (0.158 : ℝ) := by nlinarith only [hrat_lo, hrat_hi]
  have hsqrt2 : Real.sqrt 2 < (3 / 2 : ℝ) := by
    calc Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  exact ⟨hlam_lo, hlam_hi, by linarith only [hlam_hi],
    by nlinarith only [hsqrt2, hlam_lo, hlam_hi, Real.sqrt_nonneg 2]⟩

/-! ## Section 5: Hardware Appendix (`HW1`–`HW8`) & Coupling Proposition 1 -/

/-- Scalar 3-point Bargmann triple `W₀₁₂ = (z₀ * conj z₁) * (z₁ * conj z₂) * (z₂ * conj z₀)`. -/
def bargmannScalar (z0 z1 z2 : ℂ) : ℂ :=
  (z0 * starRingEnd ℂ z1) * (z1 * starRingEnd ℂ z2) * (z2 * starRingEnd ℂ z0)

/-- Normalized Hermitian inner product on `ℂ^L`. -/
noncomputable def innerL {L : ℕ} (a b : Fin L → ℂ) : ℂ :=
  (∑ t : Fin L, starRingEnd ℂ (a t) * b t) / (L : ℂ)

/-- **Theorem 7 (`unitary_cfo_bargmann_invariance`)**:
Scalar unitary rotations and vector-valued global linear CFO leave the 3-point Bargmann triple
identically invariant. -/
theorem unitary_cfo_bargmann_invariance :
    (∀ (φ0 φ1 φ2 : ℝ) (z0 z1 z2 : ℂ),
      bargmannScalar
        (Complex.exp ((φ0 : ℂ) * Complex.I) * z0)
        (Complex.exp ((φ1 : ℂ) * Complex.I) * z1)
        (Complex.exp ((φ2 : ℂ) * Complex.I) * z2) =
      bargmannScalar z0 z1 z2) ∧
    (∀ {L : ℕ} (ω φ0 φ1 φ2 : ℝ) (m0 m1 m2 : ℝ) (z0 z1 z2 : Fin L → ℂ),
      let rot := fun (φ m : ℝ) (z : Fin L → ℂ) (t : Fin L) =>
        Complex.exp (((φ + ω * (m * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * z t
      innerL (rot φ0 m0 z0) (rot φ1 m1 z1) *
        innerL (rot φ1 m1 z1) (rot φ2 m2 z2) *
        innerL (rot φ2 m2 z2) (rot φ0 m0 z0) =
      innerL z0 z1 * innerL z1 z2 * innerL z2 z0) := by
  have hexp_cancel : ∀ (a b : ℝ),
      starRingEnd ℂ (Complex.exp ((a : ℂ) * Complex.I)) * Complex.exp ((b : ℂ) * Complex.I) =
        Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) := fun a b => by
    rw [conj_exp_mul_I, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      show -a + b = b - a by ring]
  have htriple_one : ∀ a b c : ℝ, a + b + c = 0 →
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) *
        Complex.exp ((c : ℂ) * Complex.I) = 1 := fun a b c hz => by
    rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_add, hz, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
  constructor
  · intro φ0 φ1 φ2 z0 z1 z2
    have hrot : ∀ (a b : ℝ) (u v : ℂ),
        (Complex.exp ((a : ℂ) * Complex.I) * u) *
          starRingEnd ℂ (Complex.exp ((b : ℂ) * Complex.I) * v) =
        Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) * (u * starRingEnd ℂ v) := fun a b u v => by
      rw [map_mul, show (Complex.exp ((a : ℂ) * Complex.I) * u) *
          (starRingEnd ℂ (Complex.exp ((b : ℂ) * Complex.I)) * starRingEnd ℂ v) =
        (starRingEnd ℂ (Complex.exp ((b : ℂ) * Complex.I)) *
          Complex.exp ((a : ℂ) * Complex.I)) * (u * starRingEnd ℂ v) by ring, hexp_cancel]
    unfold bargmannScalar
    rw [hrot φ0 φ1 z0 z1, hrot φ1 φ2 z1 z2, hrot φ2 φ0 z2 z0]
    calc _ = (Complex.exp (((φ0 - φ1 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ1 - φ2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((φ2 - φ0 : ℝ) : ℂ) * Complex.I)) *
              ((z0 * starRingEnd ℂ z1) * (z1 * starRingEnd ℂ z2) * (z2 * starRingEnd ℂ z0)) := by ring
      _ = _ := by rw [htriple_one _ _ _ (by ring), one_mul]
  · intro L ω φ0 φ1 φ2 m0 m1 m2 z0 z1 z2
    dsimp only
    have hip_rot : ∀ (fa fb ma mb : ℝ) (za zb : Fin L → ℂ),
        innerL (fun t => Complex.exp (((fa + ω * (ma * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * za t)
               (fun t => Complex.exp (((fb + ω * (mb * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * zb t) =
        Complex.exp ((((fb - fa) + ω * (mb - ma) * (L : ℝ) : ℝ) : ℂ) * Complex.I) * innerL za zb :=
      fun fa fb ma mb za zb => by
        unfold innerL
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only
        rw [map_mul, show (starRingEnd ℂ (Complex.exp (((fa + ω * (ma * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I)) *
              starRingEnd ℂ (za t)) *
              (Complex.exp (((fb + ω * (mb * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I) * zb t) =
            (starRingEnd ℂ (Complex.exp (((fa + ω * (ma * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((fb + ω * (mb * (L : ℝ) + (t.val : ℝ)) : ℝ) : ℂ) * Complex.I)) *
              (starRingEnd ℂ (za t) * zb t) by ring, hexp_cancel,
          show (fb + ω * (mb * (L : ℝ) + (t.val : ℝ))) - (fa + ω * (ma * (L : ℝ) + (t.val : ℝ))) =
            (fb - fa) + ω * (mb - ma) * (L : ℝ) by ring]
    rw [hip_rot φ0 φ1 m0 m1 z0 z1, hip_rot φ1 φ2 m1 m2 z1 z2, hip_rot φ2 φ0 m2 m0 z2 z0]
    calc _ = (Complex.exp ((((φ1 - φ0) + ω * (m1 - m0) * (L : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((((φ2 - φ1) + ω * (m2 - m1) * (L : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((((φ0 - φ2) + ω * (m0 - m2) * (L : ℝ) : ℝ) : ℂ) * Complex.I)) *
              (innerL z0 z1 * innerL z1 z2 * innerL z2 z0) := by ring
      _ = _ := by rw [htriple_one _ _ _ (by ring), one_mul]

/-- Centered Dirichlet sum `D_L(Δω) = ∑_{t=0}^{L-1} exp(i * Δω * (t - (L - 1)/2))`. -/
noncomputable def centeredDirichlet (L : ℕ) (Δω : ℝ) : ℂ :=
  ∑ t : Fin L, Complex.exp (((Δω * ((t.val : ℝ) - ((L : ℝ) - 1) / 2) : ℝ) : ℂ) * Complex.I)

/-- **Theorem 8 (`centered_diff_cfo_real_holonomy_dichotomy`)**:
Centered symmetric Dirichlet sums are purely real (`Im D_L = 0`), forcing `Im(W) = 0` and
`{0, π}` phase dichotomy whenever `W ≠ 0`. -/
theorem centered_diff_cfo_real_holonomy_dichotomy (L : ℕ) (Δω01 Δω12 Δω20 : ℝ) :
    let W := centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20
    (centeredDirichlet L Δω01).im = 0 ∧
    (centeredDirichlet L Δω01).re =
      ∑ t : Fin L, Real.cos (Δω01 * ((t.val : ℝ) - ((L : ℝ) - 1) / 2)) ∧
    W.im = 0 ∧
    (W ≠ 0 → 0 < W.re ∨ W.re < 0) := by
  have hreal : ∀ ω : ℝ, (centeredDirichlet L ω).im = 0 ∧
      (centeredDirichlet L ω).re =
        ∑ t : Fin L, Real.cos (ω * ((t.val : ℝ) - ((L : ℝ) - 1) / 2)) := fun ω => by
    have hconj : starRingEnd ℂ (centeredDirichlet L ω) = centeredDirichlet L ω := by
      unfold centeredDirichlet
      rw [map_sum]
      refine Finset.sum_bij' (fun t _ => t.rev) (fun t _ => t.rev)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun t _ => Fin.rev_rev t) (fun t _ => Fin.rev_rev t) (fun t _ => ?_)
      have hrev := Fin.val_rev t
      have hadd : t.rev.val + t.val + 1 = L := by omega
      have hr : (t.rev.val : ℝ) + (t.val : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hadd
      have harg : -(ω * ((t.val : ℝ) - ((L : ℝ) - 1) / 2)) =
          ω * ((t.rev.val : ℝ) - ((L : ℝ) - 1) / 2) := by
        rw [show (t.rev.val : ℝ) = (L : ℝ) - 1 - (t.val : ℝ) by linarith only [hr]]; ring
      rw [conj_exp_mul_I, harg]
    have him : (centeredDirichlet L ω).im = 0 := by
      have h := congrArg Complex.im hconj; rw [Complex.conj_im] at h; linarith only [h]
    have hre : (centeredDirichlet L ω).re =
        ∑ t : Fin L, Real.cos (ω * ((t.val : ℝ) - ((L : ℝ) - 1) / 2)) := by
      unfold centeredDirichlet; rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ => exp_real_mul_I_re _
    exact ⟨him, hre⟩
  dsimp only
  have h01 := hreal Δω01; have h12 := hreal Δω12; have h20 := hreal Δω20
  have hW_im :
      (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).im = 0 := by
    simp only [Complex.mul_im, Complex.mul_re, h01.1, h12.1, h20.1]; ring
  refine ⟨h01.1, h01.2, hW_im, fun hne => ?_⟩
  by_contra hnot
  have hre0 :
      (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).re = 0 := by
    by_cases hgt : 0 <
        (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).re
    · exact absurd (Or.inl hgt) hnot
    · by_cases hlt :
          (centeredDirichlet L Δω01 * centeredDirichlet L Δω12 * centeredDirichlet L Δω20).re < 0
      · exact absurd (Or.inr hlt) hnot
      · linarith only [hgt, hlt]
  exact hne (Complex.ext hre0 hW_im)

/-- **Theorem 9 (`dd_unit_cp0_holonomy_zero`)**:
Real / `ℂℙ⁰` projection and scalar QPSK hard-slicing force `Im(W₀₁₂) = 0` (`W₀₁₂ = 1` when
unit-modulus). -/
theorem dd_unit_cp0_holonomy_zero :
    (∀ z0 z1 z2 : ℂ, z0.im = 0 → z1.im = 0 → z2.im = 0 →
      (bargmannScalar z0 z1 z2).im = 0) ∧
    (∀ z0 z1 z2 : ℂ,
      bargmannScalar z0 z1 z2 =
        ((Complex.normSq z0 * Complex.normSq z1 * Complex.normSq z2 : ℝ) : ℂ) ∧
      (bargmannScalar z0 z1 z2).im = 0 ∧
      (Complex.normSq z0 = 1 → Complex.normSq z1 = 1 → Complex.normSq z2 = 1 →
        bargmannScalar z0 z1 z2 = 1)) := by
  have hgen : ∀ z0 z1 z2 : ℂ,
      bargmannScalar z0 z1 z2 =
        ((Complex.normSq z0 * Complex.normSq z1 * Complex.normSq z2 : ℝ) : ℂ) := fun z0 z1 z2 => by
    unfold bargmannScalar
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.normSq_apply]; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im, Complex.normSq_apply]; ring
  exact ⟨fun z0 z1 z2 _ _ _ => by rw [hgen, Complex.ofReal_im],
    fun z0 z1 z2 => ⟨hgen z0 z1 z2, by rw [hgen, Complex.ofReal_im],
      fun h0 h1 h2 => by rw [hgen, h0, h1, h2]; norm_num⟩⟩

/-- Exact 3-block QPSK vector `CURVED(+)`. -/
def qpsk3BlkPos (k : Fin 4) : Fin 3 → ℂ :=
  match k.val with
  | 0 => fun _ => 1
  | 1 => fun m => if m.val = 1 then Complex.I else 1
  | 2 => fun m => if m.val = 1 then -1 else 1
  | _ => fun m => if m.val = 1 then -Complex.I else 1

/-- Conjugate twin `CURVED(-)`. -/
def qpsk3BlkNeg (k : Fin 4) : Fin 3 → ℂ := fun m => starRingEnd ℂ (qpsk3BlkPos k m)

/-- Triangle Bargmann triple for `ℂ³` vectors under normalized Hermitian inner product `innerL`. -/
noncomputable def qpsk3BlkTriple (v : Fin 4 → Fin 3 → ℂ) (i j k : Fin 4) : ℂ :=
  innerL (v i) (v j) * innerL (v j) (v k) * innerL (v k) (v i)

/-- **Theorem 10 (`qpsk_3blk_pythagorean_witness`)**:
On all four triangles of the un-sliced 3-block QPSK constellation: `W_c(±) = (3 ± 4i) / 27`,
`‖W_c‖ = 5 / 27`, opposite imaginary sign `±4 / 27`, and angular separation `2θ > 1.70 rad`. -/
theorem qpsk_3blk_pythagorean_witness :
    (∀ (t : Fin 4 × Fin 4 × Fin 4),
      t ∈ ([(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)] : List (Fin 4 × Fin 4 × Fin 4)) →
      qpsk3BlkTriple qpsk3BlkPos t.1 t.2.1 t.2.2 = (3 + 4 * Complex.I) / 27 ∧
      qpsk3BlkTriple qpsk3BlkNeg t.1 t.2.1 t.2.2 = (3 - 4 * Complex.I) / 27 ∧
      ‖qpsk3BlkTriple qpsk3BlkPos t.1 t.2.1 t.2.2‖ = 5 / 27 ∧
      ‖qpsk3BlkTriple qpsk3BlkNeg t.1 t.2.1 t.2.2‖ = 5 / 27 ∧
      (qpsk3BlkTriple qpsk3BlkPos t.1 t.2.1 t.2.2).im = 4 / 27 ∧
      (qpsk3BlkTriple qpsk3BlkNeg t.1 t.2.1 t.2.2).im = -(4 / 27)) ∧
    (∀ θ : ℝ, 0 < θ → θ < Real.pi / 2 → Real.cos θ = 3 / 5 → Real.sin θ = 4 / 5 →
      Complex.exp ((θ : ℂ) * Complex.I) = (3 + 4 * Complex.I) / 5 ∧
      Real.cos (2 * θ) = -(7 / 25) ∧ Real.sin (2 * θ) = 24 / 25 ∧
      (1.70 : ℝ) < 2 * θ) := by
  have inner3_eq : ∀ (a b : Fin 3 → ℂ),
      innerL a b = (starRingEnd ℂ (a 0) * b 0 + starRingEnd ℂ (a 1) * b 1 +
        starRingEnd ℂ (a 2) * b 2) / 3 := fun a b => by
    unfold innerL; rw [Fin.sum_univ_three]; norm_num
  have hdiv27_re : ∀ z : ℂ, (z / 27).re = z.re / 27 := fun z => by
    rw [show z / (27 : ℂ) = (((27 : ℝ)⁻¹ : ℝ) : ℂ) * z by rw [div_eq_inv_mul]; norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hdiv27_im : ∀ z : ℂ, (z / 27).im = z.im / 27 := fun z => by
    rw [show z / (27 : ℂ) = (((27 : ℝ)⁻¹ : ℝ) : ℂ) * z by rw [div_eq_inv_mul]; norm_num,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnorm_pm : ∀ s : ℝ, s = 4 ∨ s = -4 → ‖((3 + (s : ℂ) * Complex.I) / 27 : ℂ)‖ = 5 / 27 :=
    fun s hs => by
      rw [Complex.norm_def, Complex.normSq_apply, hdiv27_re, hdiv27_im]
      have hre : (3 + (s : ℂ) * Complex.I).re = 3 := by
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; norm_num
      have him : (3 + (s : ℂ) * Complex.I).im = s := by
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; norm_num
      rw [hre, him]
      rcases hs with rfl | rfl
      · rw [show (3 / 27 : ℝ) * (3 / 27) + (4 / 27) * (4 / 27) = (5 / 27) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      · rw [show (3 / 27 : ℝ) * (3 / 27) + (-4 / 27) * (-4 / 27) = (5 / 27) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  constructor
  · intro t ht
    rcases t with ⟨a, b, c⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at ht
    have hdiv3 : ∀ z w u : ℂ, (z / 3) * (w / 3) * (u / 3) = (z * w * u) / 27 := fun _ _ _ => by ring
    have hp : qpsk3BlkTriple qpsk3BlkPos a b c = (3 + 4 * Complex.I) / 27 := by
      unfold qpsk3BlkTriple
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [inner3_eq, inner3_eq, inner3_eq, hdiv3]; congr 1
         apply Complex.ext <;> simp [qpsk3BlkPos] <;> norm_num)
    have hn : qpsk3BlkTriple qpsk3BlkNeg a b c = (3 - 4 * Complex.I) / 27 := by
      unfold qpsk3BlkTriple
      rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        (rw [inner3_eq, inner3_eq, inner3_eq, hdiv3]; congr 1
         apply Complex.ext <;> simp [qpsk3BlkNeg, qpsk3BlkPos] <;> norm_num)
    have hn_eq : ((3 - 4 * Complex.I) / 27 : ℂ) = (3 + ((-4 : ℝ) : ℂ) * Complex.I) / 27 := by
      rw [Complex.ofReal_neg]; push_cast; ring
    have hp_eq : ((3 + 4 * Complex.I) / 27 : ℂ) = (3 + ((4 : ℝ) : ℂ) * Complex.I) / 27 := by
      push_cast; rfl
    refine ⟨hp, hn, by rw [hp, hp_eq, hnorm_pm 4 (Or.inl rfl)],
      by rw [hn, hn_eq, hnorm_pm (-4) (Or.inr rfl)], ?_, ?_⟩
    · rw [hp, hdiv27_im]; simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]; norm_num
    · rw [hn, hdiv27_im]; simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im]; norm_num
  · intro θ hθ0 _ hcos hsin
    refine ⟨?_, by rw [show 2 * θ = θ + θ by ring, Real.cos_add, hcos, hsin]; norm_num,
      by rw [show 2 * θ = θ + θ by ring, Real.sin_add, hcos, hsin]; norm_num, ?_⟩
    · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
      push_cast; ring
    · have hcos085 : (3 / 5 : ℝ) < Real.cos 0.85 := by
        linarith only [cos_ge_taylor2 (0.85 : ℝ)]
      by_contra hle
      have hanti : Real.cos 0.85 ≤ Real.cos θ :=
        cos_antitone_Icc_pi hθ0.le (by linarith only [hle]) (by linarith only [pi_bounds_d4.1])
      linarith only [hcos, hcos085, hanti]

/-- Perturbed `MF` correlation sum with bounded pilot-envelope error `|p[t]|² = 1 + e[t]`. -/
noncomputable def corrSumPerturbed (H : ℕ) (e : Fin (2 * H) → ℝ) (δ : ℝ) (s : ℤ) : ℂ :=
  ∑ t : Fin (2 * H),
    (((1 + e t : ℝ) : ℂ)) * (if t.val < H then (1 : ℂ) else (s : ℂ)) *
      Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)

/-- **Theorem 11 (`mf_wrong_branch_isi_perturbed`)**:
Under `∀ t, |e t| ≤ ε_ISI` (`W = 2 * H ≥ 16`), main-branch lower bound `(1 - ε_ISI) * mfC0 * W`
and wrong-branch ceiling `(3 / 4 + ε_ISI) * W` separate iff `ε_ISI < ε_crit = (mfC0 - 3/4) / (1 + mfC0)`,
with `0.122179 < ε_crit < 0.122180`. -/
theorem mf_wrong_branch_isi_perturbed (H : ℕ) (hH : 8 ≤ H) (e : Fin (2 * H) → ℝ)
    (ε_ISI : ℝ) (_ : 0 ≤ ε_ISI) (he : ∀ t : Fin (2 * H), |e t| ≤ ε_ISI) :
    let ε_crit : ℝ := (mfC0 - 3 / 4) / (1 + mfC0)
    (∀ ν₀ ν_g : ℝ, |ν_g - ν₀| ≤ Real.pi / (16 * (H : ℝ)) →
      (1 - ε_ISI) * mfC0 * (2 * (H : ℝ)) ≤ ‖corrSumPerturbed H e (ν_g - ν₀) 1‖) ∧
    (∀ δ : ℝ, ‖corrSumPerturbed H e δ (-1)‖ ≤ (3 / 4 + ε_ISI) * (2 * (H : ℝ))) ∧
    ((3 / 4 + ε_ISI < (1 - ε_ISI) * mfC0 ↔ ε_ISI < ε_crit) ∧
      (0.122179 : ℝ) < ε_crit ∧ ε_crit < (0.122180 : ℝ) ∧
      (ε_ISI < ε_crit → 0 < ((1 - ε_ISI) * mfC0 - (3 / 4 + ε_ISI)) / 2)) := by
  dsimp only
  rcases mfC0_bounds with ⟨hc_lo, hc_hi⟩
  rcases pi_bounds_d4 with ⟨_, hpi_hi⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hden_pos : 0 < 1 + mfC0 := by linarith only [hc_lo]
  refine ⟨?_, ?_,
    by
      rw [lt_div_iff₀ hden_pos]
      have hd1 : (1 - ε_ISI) * mfC0 = mfC0 - ε_ISI * mfC0 := by ring
      have hd2 : ε_ISI * (1 + mfC0) = ε_ISI + ε_ISI * mfC0 := by ring
      exact ⟨fun h => by linarith only [h, hd1, hd2], fun h => by linarith only [h, hd1, hd2]⟩,
    by rw [lt_div_iff₀ hden_pos]; linarith only [hc_lo],
    by rw [div_lt_iff₀ hden_pos]; linarith only [hc_hi],
    fun hlt => by
      rw [lt_div_iff₀ hden_pos] at hlt
      linarith only [hlt, show (1 - ε_ISI) * mfC0 = mfC0 - ε_ISI * mfC0 by ring,
        show ε_ISI * (1 + mfC0) = ε_ISI + ε_ISI * mfC0 by ring]⟩
  · intro ν₀ ν_g hgrid
    by_cases hle1 : ε_ISI ≤ 1
    · have hcos_nn : ∀ t : Fin (2 * H), 0 ≤ Real.cos ((ν_g - ν₀) * centeredTau H t) := fun t => by
        have hdt : |(ν_g - ν₀) * centeredTau H t| ≤ (3.1416 / 16 : ℝ) := by
          rw [abs_mul]
          have h1 := mul_le_mul hgrid (abs_centeredTau_lt H t).le (abs_nonneg _) (by positivity)
          rw [show (Real.pi / (16 * (H : ℝ))) * (H : ℝ) = Real.pi / 16 by
            field_simp [hH_pos.ne']] at h1
          linarith only [h1, hpi_hi]
        have hsq : ((ν_g - ν₀) * centeredTau H t) ^ 2 ≤ (3.1416 / 16 : ℝ) ^ 2 := by
          rw [← sq_abs ((ν_g - ν₀) * centeredTau H t)]
          nlinarith only [abs_nonneg ((ν_g - ν₀) * centeredTau H t), hdt]
        linarith only [cos_ge_taylor2 ((ν_g - ν₀) * centeredTau H t), hsq]
      have hre :
          (corrSumPerturbed H e (ν_g - ν₀) 1).re =
            ∑ t : Fin (2 * H), (1 + e t) * Real.cos ((ν_g - ν₀) * centeredTau H t) := by
        unfold corrSumPerturbed; rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hs1 : (if t.val < H then (1 : ℂ) else ((1 : ℤ) : ℂ)) = 1 := by
          by_cases h : t.val < H
          · exact ite_eq_left h
          · rw [ite_eq_right h, Int.cast_one]
        rw [hs1, mul_one, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          exp_real_mul_I_re, show -(ν_g - ν₀) * centeredTau H t = -((ν_g - ν₀) * centeredTau H t) by ring,
          Real.cos_neg]; ring
      have hsum_lb : (1 - ε_ISI) * mfS0 H (ν_g - ν₀) ≤ (corrSumPerturbed H e (ν_g - ν₀) 1).re := by
        rw [hre]; unfold mfS0; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp (he t)).1]) (hcos_nn t)
      calc (1 - ε_ISI) * mfC0 * (2 * (H : ℝ))
          = (1 - ε_ISI) * (mfC0 * (2 * (H : ℝ))) := by ring
        _ ≤ (1 - ε_ISI) * mfS0 H (ν_g - ν₀) :=
            mul_le_mul_of_nonneg_left (mfS0_lower_bound hH hgrid) (by linarith only [hle1])
        _ ≤ (corrSumPerturbed H e (ν_g - ν₀) 1).re := hsum_lb
        _ ≤ ‖corrSumPerturbed H e (ν_g - ν₀) 1‖ := complex_re_le_norm _
    · have hneg : (1 - ε_ISI) * mfC0 * (2 * (H : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle1]) (by linarith only [hc_lo]))
          (by linarith only [hH_pos])
      exact le_trans hneg (Complex.norm_nonneg _)
  · intro δ
    have hsplit : corrSumPerturbed H e δ (-1) =
        corrSum H δ (-1) +
          ∑ t : Fin (2 * H),
            (e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
              Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I) := by
      unfold corrSumPerturbed corrSum
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by rw [Complex.ofReal_add, Complex.ofReal_one]; ring
    have herr :
        ‖∑ t : Fin (2 * H),
          (e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
            Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)‖ ≤
          ε_ISI * (2 * (H : ℝ)) := by
      calc _ ≤ ∑ t : Fin (2 * H),
              ‖(e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
                Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)‖ :=
            complex_norm_sum_le _ _
        _ ≤ ∑ _ : Fin (2 * H), ε_ISI := Finset.sum_le_sum fun t _ => by
            rw [Complex.norm_mul, Complex.norm_mul, norm_ofReal_eq_abs, norm_exp_real_mul_I, mul_one]
            have hsign : ‖(if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ))‖ = 1 := by
              by_cases h : t.val < H
              · rw [ite_eq_left h, norm_one]
              · rw [ite_eq_right h, Int.cast_neg, Int.cast_one, norm_neg, norm_one]
            rw [hsign, mul_one]; exact he t
        _ = ε_ISI * (2 * (H : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hsplit]
    calc ‖corrSum H δ (-1) + ∑ t : Fin (2 * H),
            (e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
              Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖corrSum H δ (-1)‖ + ‖∑ t : Fin (2 * H),
            (e t : ℂ) * (if t.val < H then (1 : ℂ) else ((-1 : ℤ) : ℂ)) *
              Complex.exp (((-δ * centeredTau H t : ℝ) : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ ≤ (3 / 4 : ℝ) * (2 * (H : ℝ)) + ε_ISI * (2 * (H : ℝ)) :=
          add_le_add (wrong_branch_ceil_Icc hH δ) herr
      _ = (3 / 4 + ε_ISI) * (2 * (H : ℝ)) := by ring

private lemma bezout_nat_coprime : ∀ (a b : ℕ), Nat.Coprime a b →
    ∃ x y : ℤ, x * (a : ℤ) + y * (b : ℤ) = 1 := fun a => by
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b hcop
      by_cases ha : a = 0
      · subst ha
        have hb1 : b = 1 := by unfold Nat.Coprime at hcop; rwa [Nat.gcd_zero_left] at hcop
        subst hb1; exact ⟨0, 1, by norm_num⟩
      · have hcop_r : Nat.Coprime (b % a) a := by
          unfold Nat.Coprime at hcop ⊢; rw [← Nat.gcd_rec a b]; exact hcop
        rcases ih (b % a) (Nat.mod_lt b (Nat.pos_of_ne_zero ha)) a hcop_r with ⟨x, y, hxy⟩
        refine ⟨y - x * (b / a : ℕ), x, ?_⟩
        have hdiv : (b : ℤ) = (a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod b a).symm
        calc (y - x * ((b / a : ℕ) : ℤ)) * (a : ℤ) + x * (b : ℤ)
            = y * (a : ℤ) - x * ((a : ℤ) * ((b / a : ℕ) : ℤ)) +
                x * ((a : ℤ) * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ)) := by rw [← hdiv]; ring
          _ = x * ((b % a : ℕ) : ℤ) + y * (a : ℤ) := by ring
          _ = 1 := hxy

/-- **Theorem 12 (`dyadic_ladder_unwrapping`)** — **TAG: `HIGH_SNR_ONLY >= 30 dB` for CRT `(256, 255)`!**
Separates algebraic coprime CRT uniqueness (`π / 256` Bézout margin, `HIGH_SNR_ONLY >= 30 dB` in
AWGN) from the constant `π / 2`-margin dyadic lag-doubling ladder `{1, 2, 4, …, 2^k}`. -/
theorem dyadic_ladder_unwrapping :
    (∀ (L₁ L₂ : ℕ), Nat.Coprime L₁ L₂ → ∀ (ν ν' : ℝ),
      (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
      Complex.exp ((((L₁ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₁ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      Complex.exp ((((L₂ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₂ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      ν' = ν) ∧
    (Nat.Coprime 256 255 ∧ (1 : ℤ) * 256 + (-1 : ℤ) * 255 = 1 ∧
      ∀ (ν ν' : ℝ), (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
        Complex.exp (((256 * ν' : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((256 * ν : ℝ) : ℂ) * Complex.I) →
        Complex.exp (((255 * ν' : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((255 * ν : ℝ) : ℂ) * Complex.I) →
        ν' = ν) ∧
    (∀ (k : ℕ) (Δν : ℝ),
      (|((2 ^ (k + 1) : ℕ) : ℝ) * Δν| < Real.pi →
        |((2 ^ k : ℕ) : ℝ) * Δν| < Real.pi / 2) ∧
      (|Δν| < Real.pi / ((2 ^ k : ℕ) : ℝ) →
        Complex.exp (((((2 ^ k : ℕ) : ℝ) * Δν : ℝ) : ℂ) * Complex.I) = 1 →
        Δν = 0)) := by
  have hcrt : ∀ (L₁ L₂ : ℕ), Nat.Coprime L₁ L₂ → ∀ (ν ν' : ℝ),
      (-Real.pi ≤ ν ∧ ν < Real.pi) → (-Real.pi ≤ ν' ∧ ν' < Real.pi) →
      Complex.exp ((((L₁ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₁ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      Complex.exp ((((L₂ : ℝ) * ν' : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((((L₂ : ℝ) * ν : ℝ) : ℂ) * Complex.I) →
      ν' = ν := fun L₁ L₂ hcop ν ν' hν hν' h1 h2 => by
    rcases (exp_real_mul_I_eq_exp_iff ((L₁ : ℝ) * ν') ((L₁ : ℝ) * ν)).mp h1 with ⟨k₁, hk₁⟩
    rcases (exp_real_mul_I_eq_exp_iff ((L₂ : ℝ) * ν') ((L₂ : ℝ) * ν)).mp h2 with ⟨k₂, hk₂⟩
    rcases bezout_nat_coprime L₁ L₂ hcop with ⟨a, b, hab⟩
    have hab_r : (a : ℝ) * (L₁ : ℝ) + (b : ℝ) * (L₂ : ℝ) = 1 := by exact_mod_cast hab
    have hdiff : ν' - ν = ((a * k₁ + b * k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      calc ν' - ν = ((a : ℝ) * (L₁ : ℝ) + (b : ℝ) * (L₂ : ℝ)) * (ν' - ν) := by rw [hab_r, one_mul]
        _ = (a : ℝ) * ((L₁ : ℝ) * ν' - (L₁ : ℝ) * ν) + (b : ℝ) * ((L₂ : ℝ) * ν' - (L₂ : ℝ) * ν) := by ring
        _ = (a : ℝ) * ((k₁ : ℝ) * (2 * Real.pi)) + (b : ℝ) * ((k₂ : ℝ) * (2 * Real.pi)) := by
            rw [hk₁, hk₂]
        _ = ((a * k₁ + b * k₂ : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have h2pi : 0 < 2 * Real.pi := by linarith only [Real.pi_pos]
    set m : ℤ := a * k₁ + b * k₂
    have hmi1 : (-1 : ℤ) < m := by
      exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith only [h2pi, hdiff, hν.1, hν.2, hν'.1, hν'.2])
    have hmi2 : m < (1 : ℤ) := by
      exact_mod_cast (show (m : ℝ) < (1 : ℝ) by nlinarith only [h2pi, hdiff, hν.1, hν.2, hν'.1, hν'.2])
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero, zero_mul] at hdiff
    linarith only [hdiff]
  refine ⟨hcrt, ⟨by decide, by norm_num, fun ν ν' hν hν' h1 h2 =>
    hcrt 256 255 (by decide) ν ν' hν hν'
      (by rwa [show ((256 : ℕ) : ℝ) = (256 : ℝ) by norm_num])
      (by rwa [show ((255 : ℕ) : ℝ) = (255 : ℝ) by norm_num])⟩, fun k Δν => ⟨?_, ?_⟩⟩
  · intro hlt
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_assoc, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hlt
    linarith only [hlt]
  · intro hlt hexp
    rcases (exp_real_mul_I_eq_one_iff (((2 ^ k : ℕ) : ℝ) * Δν)).mp hexp with ⟨m, hm⟩
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < 2) (n := k)
    have habs : |((2 ^ k : ℕ) : ℝ) * Δν| < Real.pi := by
      rw [abs_mul, abs_of_pos hpow_pos]
      linarith only [(lt_div_iff₀ hpow_pos).mp hlt]
    rw [hm, abs_mul, abs_of_pos (by linarith only [Real.pi_pos] : 0 < 2 * Real.pi)] at habs
    have hmk : |(m : ℝ)| < 1 / 2 := by nlinarith only [Real.pi_pos, habs]
    have hm0 : m = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ (m.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega : m.natAbs ≠ 0)
      linarith only [int_cast_natAbs_eq_abs m, h1, hmk]
    rw [hm0, Int.cast_zero, zero_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_left hpow_pos.ne'

/-- **Theorem 13 (`q4_aliasing_and_aligned_start_blinding`)**:
Step-2 blinding at `ω = π`, `Q4` `k * π / 2` invariance, `4 ∣ st` aligned-start blinding, and
`shifted_by_i` `(512, 2049, 3586, 5635)` witness separating all 4 residue classes mod 4. -/
theorem q4_aliasing_and_aligned_start_blinding :
    (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 ∧
      ∀ t : ℕ,
        Complex.exp (((Real.pi * ((t + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)) ∧
    (∀ (ω : ℝ) (k : ℤ) (st : ℕ),
      Complex.exp (((4 * (ω + (k : ℝ) * (Real.pi / 2)) * (st : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((4 * ω * (st : ℝ) : ℝ) : ℂ) * Complex.I) ∧
      (4 ∣ st → Complex.exp ((((k : ℝ) * (Real.pi / 2) * (st : ℝ) : ℝ) : ℂ) * Complex.I) = 1)) ∧
    ((4 ∣ 512 ∧ 4 ∣ 2048 ∧ 4 ∣ 3584 ∧ 4 ∣ 5632) ∧
      (512 % 4 = 0 ∧ 2049 % 4 = 1 ∧ 3586 % 4 = 2 ∧ 5635 % 4 = 3) ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 512 : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 2049 : ℝ) : ℂ) * Complex.I) = -Complex.I ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 3586 : ℝ) : ℂ) * Complex.I) = -1 ∧
      Complex.exp ((((-1 : ℝ) * (Real.pi / 2) * 5635 : ℝ) : ℂ) * Complex.I) = Complex.I ∧
      Complex.exp ((((-2 : ℝ) * (Real.pi / 2) * 512 : ℝ) : ℂ) * Complex.I) = 1 ∧
      Complex.exp ((((-2 : ℝ) * (Real.pi / 2) * 2049 : ℝ) : ℂ) * Complex.I) = -1) := by
  refine ⟨⟨exp_two_pi_mul_I, fun t => by
      rw [show Real.pi * ((t + 2 : ℕ) : ℝ) = Real.pi * (t : ℝ) + 2 * Real.pi by
        rw [Nat.cast_add, Nat.cast_ofNat]; ring,
        Complex.ofReal_add, add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]⟩,
    fun ω k st => ⟨by
      rw [show 4 * (ω + (k : ℝ) * (Real.pi / 2)) * (st : ℝ) =
        4 * ω * (st : ℝ) + ((k * (st : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I, mul_one],
      fun ⟨m, hm⟩ => by
        rw [hm, show (k : ℝ) * (Real.pi / 2) * ((4 * m : ℕ) : ℝ) =
          ((k * (m : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
        exact exp_int_two_pi_mul_I (k * (m : ℤ))⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩,
     ⟨by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [show ((-1 : ℝ) * (Real.pi / 2) * 512 : ℝ) = ((-128 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact exp_int_two_pi_mul_I (-128)
  · rw [show ((-1 : ℝ) * (Real.pi / 2) * 2049 : ℝ) =
      ((-512 : ℤ) : ℝ) * (2 * Real.pi) + (-(Real.pi / 2)) by push_cast; ring,
      Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-512), one_mul,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply Complex.ext <;> simp
  · rw [show ((-1 : ℝ) * (Real.pi / 2) * 3586 : ℝ) =
      ((-897 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi by push_cast; ring,
      Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-897), one_mul,
      Complex.exp_pi_mul_I]
  · rw [show ((-1 : ℝ) * (Real.pi / 2) * 5635 : ℝ) =
      ((-1409 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi / 2 by push_cast; ring,
      Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-1409), one_mul,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    apply Complex.ext <;> simp
  · rw [show ((-2 : ℝ) * (Real.pi / 2) * 512 : ℝ) = ((-256 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact exp_int_two_pi_mul_I (-256)
  · rw [show ((-2 : ℝ) * (Real.pi / 2) * 2049 : ℝ) =
      ((-1025 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi by push_cast; ring,
      Complex.ofReal_add, add_mul, Complex.exp_add, exp_int_two_pi_mul_I (-1025), one_mul,
      Complex.exp_pi_mul_I]

/-- Explicit enumeration of all 24 permutations `(u, v, w, z)` of `Fin 4`. -/
def s4Perms : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
   (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
   (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
   (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0)]

/-- `2-neg / 2-pos` CFO sign assignment on `Fin 4`: `(-1, -1, +1, +1)`. -/
def twoNegTwoPosSign (i : Fin 4) : ℤ := if i.val < 2 then -1 else 1

/-- Normalized directed edge shift `d(a, b) = (s b - s a) / 2 ∈ {-1, 0, +1}`. -/
def edgeShiftSign (a b : Fin 4) : ℤ := (twoNegTwoPosSign b - twoNegTwoPosSign a) / 2

/-- **Theorem 14 (`s4_two_neg_two_pos_cfo_pairing_law`)**:
Enumerating all `24` `S₄` permutations under `2-neg / 2-pos` CFO shifts: `four_distinct` gives
`(8, 0, 8, 8) / 24` (`8/24 = 1/3`), `shared_node` gives `(0, 16, 8, 0) / 24`, and
`sin(g / 2) * cos(g / 4) > 0` on `0 < g < 2π`. -/
theorem s4_two_neg_two_pos_cfo_pairing_law :
    (s4Perms.length = 24 ∧ s4Perms.Nodup ∧
      ∀ t ∈ s4Perms, FourDistinct t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
    (s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      d1 == 0 && d2 == 0) = 8 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      (d1 == 0) != (d2 == 0)) = 0 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      d1 != 0 && d2 != 0 && d1 == d2) = 8 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.2.2.1 t.2.2.2
      d1 != 0 && d2 != 0 && d1 != d2) = 8 ∧
     ((8 : ℝ) / 24 = 1 / 3)) ∧
    (s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      d1 == 0 && d2 == 0) = 0 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      (d1 == 0) != (d2 == 0)) = 16 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      d1 != 0 && d2 != 0 && d1 == d2) = 8 ∧
     s4Perms.countP (fun t =>
      let d1 := edgeShiftSign t.1 t.2.1
      let d2 := edgeShiftSign t.1 t.2.2.1
      d1 != 0 && d2 != 0 && d1 != d2) = 0) ∧
    (∀ g : ℝ, 0 < g → g < 2 * Real.pi →
      0 < Real.sin (g / 2) ∧ 0 < Real.cos (g / 4) ∧
      0 < Real.sin (g / 2) * Real.cos (g / 4)) := by
  refine ⟨⟨by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by norm_num⟩,
    ⟨by decide, by decide, by decide, by decide⟩, fun g hg0 hg2pi => ?_⟩
  · intro t ht
    have hchk : s4Perms.all (fun x =>
        (x.1 != x.2.1) && (x.1 != x.2.2.1) && (x.1 != x.2.2.2) &&
        (x.2.1 != x.2.2.1) && (x.2.1 != x.2.2.2) && (x.2.2.1 != x.2.2.2)) = true := by decide
    have h := List.all_eq_true.mp hchk t ht
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · have hs : 0 < Real.sin (g / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith only [hg0]) (by linarith only [hg2pi])
    have hc : 0 < Real.cos (g / 4) := by
      have hrew : Real.cos (g / 4) = Real.sin (Real.pi / 2 - g / 4) := by
        rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
      rw [hrew]
      exact Real.sin_pos_of_pos_of_lt_pi
        (by linarith only [hg2pi]) (by linarith only [hg0, Real.pi_pos])
    exact ⟨hs, hc, mul_pos hs hc⟩

/-- Total variation distance `d_TV(p, q) = (1/2) * ∑_a |p a - q a|` on finite type `Y`. -/
noncomputable def tvDist {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Y, |p a - q a|

private lemma four_distinct_sum_eq (u v w z : Fin 4) (hfd : FourDistinct u v w z) (f : Fin 4 → ℕ) :
    f u + f v + f w + f z = f 0 + f 1 + f 2 + f 3 := by
  rcases hfd with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  have hval : ∀ {a b : Fin 4}, a ≠ b → a.val ≠ b.val := fun h hv => h (Fin.ext hv)
  have h1 := hval huv; have h2 := hval huw; have h3 := hval huz
  have h4 := hval hvw; have h5 := hval hvz; have h6 := hval hwz
  have hcover : ∀ x : Fin 4, x = u ∨ x = v ∨ x = w ∨ x = z := fun x => by
    have := x.isLt; have := u.isLt; have := v.isLt; have := w.isLt; have := z.isLt
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · by_cases hxw : x = w
        · exact Or.inr (Or.inr (Or.inl hxw))
        · by_cases hxz : x = z
          · exact Or.inr (Or.inr (Or.inr hxz))
          · exfalso
            have hx1 := hval hxu; have hx2 := hval hxv; have hx3 := hval hxw; have hx4 := hval hxz
            omega
  have hpt : ∀ x : Fin 4,
      (if x = u then f u else 0) + (if x = v then f v else 0) +
      (if x = w then f w else 0) + (if x = z then f z else 0) = f x := fun x => by
    rcases hcover x with rfl | rfl | rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right huv, ite_eq_right huw, ite_eq_right huz]; omega
    · rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl, ite_eq_right hvw, ite_eq_right hvz]; omega
    · rw [ite_eq_right (Ne.symm huw), ite_eq_right (Ne.symm hvw), ite_eq_left rfl, ite_eq_right hwz]; omega
    · rw [ite_eq_right (Ne.symm huz), ite_eq_right (Ne.symm hvz), ite_eq_right (Ne.symm hwz), ite_eq_left rfl]; omega
  have hsingle : ∀ a : Fin 4, (∑ x : Fin 4, if x = a then f a else 0) = f a := fun a => by
    rw [Finset.sum_eq_single a]
    · exact ite_eq_left rfl
    · intro x _ hne; exact ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ a) h
  have hsum := congrArg (fun g : Fin 4 → ℕ => ∑ x : Fin 4, g x) (funext hpt)
  simp only [Finset.sum_add_distrib, hsingle] at hsum
  rwa [Fin.sum_univ_four] at hsum

private lemma z4Add_val_mod_two (x y : Fin 4) : (z4Add x y).val % 2 = (x.val + y.val) % 2 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma z4Sub_val_mod_two (x y : Fin 4) : (z4Sub x y).val % 2 = (x.val + y.val) % 2 := by
  fin_cases x <;> fin_cases y <;> decide

/-- **Proposition 1 (`deterministic_frontend_host_prop1`)**:
Demoted companion proposition complementing frozen `Stage22_CFO_NonDeg.deterministic_frontend_host_bound`:
`ε`-faithful / `η`-vulnerable lower bound `d * (1 - ε - η) ≤ Δ ≤ d`, constant-host collapse,
stochastic BF16 total-variation coupling bound, and dual `FourDistinct` parity coupling `s₁ ≡ s₂ (mod 2)`. -/
theorem deterministic_frontend_host_prop1 :
    (∀ {Ω Q T Y : Type*} [DecidableEq T] [DecidableEq Y]
      (s : Finset Ω) (H : Q → T → Y) (q : Ω → Q) (T_E T_star : Ω → T) (y : Ω → Y)
      (ε η : ℝ),
      let D := s.filter (fun ω => T_E ω ≠ T_star ω)
      let acc := fun (T' : Ω → T) =>
        ((s.filter (fun ω => H (q ω) (T' ω) = y ω)).card : ℝ) / (s.card : ℝ)
      let d := (D.card : ℝ) / (s.card : ℝ)
      (((D.filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card : ℝ) ≤ ε * (D.card : ℝ)) →
      (((D.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) ≤ η * (D.card : ℝ)) →
      d * (1 - ε - η) ≤ acc T_star - acc T_E ∧ acc T_star - acc T_E ≤ d) ∧
    (∀ {Ω Q T Y : Type*} [DecidableEq Y]
      (s : Finset Ω) (H : Q → T → Y) (q : Ω → Q) (T_E T_star : Ω → T) (y : Ω → Y),
      (∀ (q0 : Q) (t1 t2 : T), H q0 t1 = H q0 t2) →
      ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) / (s.card : ℝ) -
        ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) / (s.card : ℝ) = 0) ∧
    (∀ {Ω T Y : Type*} [DecidableEq T] [Fintype Y] [DecidableEq Y]
      (s : Finset Ω) (w : Ω → ℝ) (T_E T_star : Ω → T) (p_E p_star : Ω → Y → ℝ) (y : Ω → Y),
      (∀ ω ∈ s, 0 ≤ w ω) →
      (∀ ω ∈ s, (∀ a : Y, 0 ≤ p_E ω a ∧ 0 ≤ p_star ω a) ∧
        (∑ a : Y, p_E ω a) = 1 ∧ (∑ a : Y, p_star ω a) = 1) →
      |(∑ ω ∈ s, w ω * p_E ω (y ω)) - (∑ ω ∈ s, w ω * p_star ω (y ω))| ≤
        (∑ ω ∈ s, if T_E ω ≠ T_star ω then w ω else 0) +
        (∑ ω ∈ s, if T_E ω = T_star ω then w ω * tvDist (p_E ω) (p_star ω) else 0)) ∧
    (∀ (p : Fin 4 → Fin 4) (u1 v1 w1 z1 u2 v2 w2 z2 : Fin 4),
      FourDistinct u1 v1 w1 z1 → FourDistinct u2 v2 w2 z2 →
      (z4Add (edgeZ4 p u1 v1) (edgeZ4 p w1 z1)).val % 2 =
        (z4Add (edgeZ4 p u2 v2) (edgeZ4 p w2 z2)).val % 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ s H q T_E T_star y ε η D acc d hε hη
    dsimp only [D, acc, d] at hε hη ⊢
    have hdiff_eq :
        ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) =
        (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) := by
      have hsum : ∀ (P : _ → Prop) [DecidablePred P],
          ((s.filter P).card : ℝ) = ∑ ω ∈ s, if P ω then (1 : ℝ) else 0 := fun P _ => by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun ω _ => by
          by_cases h : P ω
          · rw [ite_eq_left h, ite_eq_left h, Nat.cast_one]
          · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero]
      have hsplit : ∀ (P : _ → Prop) [DecidablePred P],
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter P).card : ℝ) =
            ∑ ω ∈ s, if T_E ω ≠ T_star ω then (if P ω then (1 : ℝ) else 0) else 0 := fun P _ => by
        rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun ω _ => by
          by_cases hd : T_E ω ≠ T_star ω
          · by_cases hp : P ω
            · rw [ite_eq_left ⟨hd, hp⟩, ite_eq_left hd, ite_eq_left hp, Nat.cast_one]
            · rw [ite_eq_right (fun h => hp h.2), ite_eq_left hd, ite_eq_right hp, Nat.cast_zero]
          · rw [ite_eq_right (fun h => hd h.1), ite_eq_right hd, Nat.cast_zero]
      rw [hsum, hsum, hsplit, hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by
        by_cases hd : T_E ω ≠ T_star ω
        · rw [ite_eq_left hd, ite_eq_left hd]
        · have heq : T_E ω = T_star ω := not_ne_iff.mp hd
          rw [ite_eq_right hd, ite_eq_right hd, heq, sub_self, sub_self]
    have hpart_star :
        (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) +
        (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card : ℝ) =
        ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) := by
      have hnat :
          ((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) = y ω)).card +
          ((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card =
          (s.filter (fun ω => T_E ω ≠ T_star ω)).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ)) fun ω _ => by
          by_cases h : H (q ω) (T_star ω) = y ω
          · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
          · rw [ite_eq_right h, ite_eq_left h],
          Finset.sum_const, smul_eq_mul, mul_one]
      exact_mod_cast hnat
    have hnum_lo :
        ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) * (1 - ε - η) ≤
          ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) := by
      have hexp : ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) * (1 - ε - η) =
          ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) -
          ε * ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) -
          η * ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) := by ring
      linarith only [hdiff_eq, hpart_star, hε, hη, hexp]
    have hnum_hi :
        ((s.filter (fun ω => H (q ω) (T_star ω) = y ω)).card : ℝ) -
          ((s.filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) ≤
        ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) := by
      have hnn1 : (0 : ℝ) ≤
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_E ω) = y ω)).card : ℝ) :=
        Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤
          (((s.filter (fun ω => T_E ω ≠ T_star ω)).filter (fun ω => H (q ω) (T_star ω) ≠ y ω)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith only [hdiff_eq, hpart_star, hnn1, hnn2]
    have hc_nn : (0 : ℝ) ≤ (s.card : ℝ) := Nat.cast_nonneg s.card
    refine ⟨?_, by rw [← sub_div]; exact div_le_div_of_nonneg_right hnum_hi hc_nn⟩
    rw [← sub_div]
    calc ((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) / (s.card : ℝ) * (1 - ε - η)
        = (((s.filter (fun ω => T_E ω ≠ T_star ω)).card : ℝ) * (1 - ε - η)) / (s.card : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hnum_lo hc_nn
  · intro _ _ _ _ _ s H q T_E T_star y hconst
    have hfilt : s.filter (fun ω => H (q ω) (T_star ω) = y ω) =
        s.filter (fun ω => H (q ω) (T_E ω) = y ω) :=
      Finset.filter_congr fun ω _ => by rw [hconst (q ω) (T_star ω) (T_E ω)]
    rw [hfilt, sub_self]
  · intro _ _ Y _ _ _ s w T_E T_star p_E p_star y hnn hdist
    have hpoint_tv : ∀ (p q : Y → ℝ) (y0 : Y),
        (∑ a : Y, p a) = 1 → (∑ a : Y, q a) = 1 → |p y0 - q y0| ≤ tvDist p q :=
      fun p q y0 hp hq => by
        have hsum0 : (∑ a : Y, (p a - q a)) = 0 := by rw [Finset.sum_sub_distrib, hp, hq, sub_self]
        have hrest : (∑ a ∈ Finset.univ.erase y0, (p a - q a)) = -(p y0 - q y0) := by
          linarith only [hsum0, Finset.add_sum_erase Finset.univ (fun a : Y => p a - q a) (Finset.mem_univ y0)]
        have hrest_le : |p y0 - q y0| ≤ ∑ a ∈ Finset.univ.erase y0, |p a - q a| := by
          rw [← abs_neg, ← hrest]; exact Finset.abs_sum_le_sum_abs _ _
        have htot := Finset.add_sum_erase Finset.univ (fun a : Y => |p a - q a|) (Finset.mem_univ y0)
        unfold tvDist; linarith only [hrest_le, htot]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    calc |∑ ω ∈ s, (w ω * p_E ω (y ω) - w ω * p_star ω (y ω))|
        ≤ ∑ ω ∈ s, |w ω * p_E ω (y ω) - w ω * p_star ω (y ω)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ω ∈ s, ((if T_E ω ≠ T_star ω then w ω else 0) +
            (if T_E ω = T_star ω then w ω * tvDist (p_E ω) (p_star ω) else 0)) :=
          Finset.sum_le_sum fun ω hω => by
            have hw := hnn ω hω
            rcases hdist ω hω with ⟨hnn_pq, hsum_p, hsum_q⟩
            rw [← mul_sub, abs_mul, abs_of_nonneg hw]
            by_cases heq : T_E ω = T_star ω
            · rw [ite_eq_right (not_not_intro heq), ite_eq_left heq, zero_add]
              exact mul_le_mul_of_nonneg_left (hpoint_tv _ _ (y ω) hsum_p hsum_q) hw
            · rw [ite_eq_left heq, ite_eq_right heq, add_zero]
              have hp1 : p_E ω (y ω) ≤ 1 := by
                linarith only [hsum_p, Finset.single_le_sum (fun a _ => (hnn_pq a).1) (Finset.mem_univ (y ω))]
              have hq1 : p_star ω (y ω) ≤ 1 := by
                linarith only [hsum_q, Finset.single_le_sum (fun a _ => (hnn_pq a).2) (Finset.mem_univ (y ω))]
              have h1 : |p_E ω (y ω) - p_star ω (y ω)| ≤ 1 :=
                abs_le.mpr ⟨by linarith only [(hnn_pq (y ω)).1, hq1],
                  by linarith only [(hnn_pq (y ω)).2, hp1]⟩
              calc w ω * |p_E ω (y ω) - p_star ω (y ω)| ≤ w ω * 1 := mul_le_mul_of_nonneg_left h1 hw
                _ = w ω := mul_one _
  · intro p u1 v1 w1 z1 u2 v2 w2 z2 hfd1 hfd2
    have hpar : ∀ (u v w z : Fin 4), FourDistinct u v w z →
        (z4Add (edgeZ4 p u v) (edgeZ4 p w z)).val % 2 =
          ((p 0).val + (p 1).val + (p 2).val + (p 3).val) % 2 := fun u v w z hfd => by
      have hsum := four_distinct_sum_eq u v w z hfd (fun i => (p i).val)
      rw [edgeZ4, edgeZ4, z4Add_val_mod_two, Nat.add_mod, z4Sub_val_mod_two, z4Sub_val_mod_two,
        ← Nat.add_mod]
      rw [show (p v).val + (p u).val + ((p z).val + (p w).val) =
          (p u).val + (p v).val + (p w).val + (p z).val by ring, hsum]
    rw [hpar u1 v1 w1 z1 hfd1, hpar u2 v2 w2 z2 hfd2]

/-! ## Strict 1:1 Transitive Kernel Axiom Audit -/

#print axioms two_half_complex_alias_iff
#print axioms wrapped_phase_zero_slip_margin
#print axioms full_burst_mf_global_identifiability
#print axioms mf_8w_grid_branch_margin_and_concavity
#print axioms b2_ksubset_component_homomorphism
#print axioms discrete_coboundary_blindness
#print axioms em2_k4_holonomy_contraction_factor
#print axioms unitary_cfo_bargmann_invariance
#print axioms centered_diff_cfo_real_holonomy_dichotomy
#print axioms dd_unit_cp0_holonomy_zero
#print axioms qpsk_3blk_pythagorean_witness
#print axioms mf_wrong_branch_isi_perturbed
#print axioms dyadic_ladder_unwrapping
#print axioms q4_aliasing_and_aligned_start_blinding
#print axioms s4_two_neg_two_pos_cfo_pairing_law
#print axioms deterministic_frontend_host_prop1

end Stage22_CFO_Unwrap
