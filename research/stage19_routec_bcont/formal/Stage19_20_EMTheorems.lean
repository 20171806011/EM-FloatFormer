import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 19–20 Core Theoretical Theorems (`Stage19_20`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization of the Stage 19–20 core mathematical results, designed to compile cleanly
under `-DwarningAsError=true` and pass strict transitive audit against
`{propext, Classical.choice, Quot.sound}`.

## Public Theorems

1. `text_prior_cancellation_binary` (Theorem S19-A):
   Exact cancellation of arbitrary signal-independent text priors `c q y` under the
   antisymmetric counterfactual binary logit contrast `Δ`, exact vanishing on identical
   representations (`POWER_68` / `NULL_68`), and exact antisymmetry under swap.
2. `text_prior_cancellation_multiclass_centered` (Theorem S19-B):
   Exact cancellation of arbitrary signal-independent text priors `c q y` under `K`-page
   group-centered logits (`K > 0`), exact vanishing on constant-representation groups,
   and exact zero-sum conservation across pages.
3. `b2_edge03_parity_identity` (Theorem S19-C):
   Exact algebraic parity identity `((φ 2 - φ 0) + (φ 2 - φ 3)) % 2 = (φ 3 - φ 0) % 2`
   (and its mod-4 counterpart) explaining the single-edge `0 → 3` baseline `1/2` on `X2`,
   paired with an explicit mod-4 counterexample proving `X1 % 2` is not determined by
   `φ 3 - φ 0` (nor `(φ 3 - φ 0) % 4`) alone.
4. `hermitian_symplectic_u1_invariance` (Theorem S20-A):
   Global `U(1)` phase-rotation invariance of the Hermitian inner product `cInner` (both
   `.re` and symplectic `.im`) and exact Hermitian conjugate antisymmetry
   `cInner y x = conj (cInner x y)`, `(cInner y x).im = -(cInner x y).im`.
5. `wilson_loop_local_u1_gauge_invariance` (Theorem S20-B):
   Exact local `U(1)^3` gauge invariance of the 3-point Complex Wilson Loop
   `wilsonLoop z₁ z₂ z₃ = cInner z₁ z₂ * cInner z₂ z₃ * cInner z₃ z₁`, and immediate
   exact invariance under arbitrary linear carrier-frequency offset (CFO)
   `θ_r = θ₀ + ω₀ * t_r`.
6. `cfo_single_edge_rotation_and_equidistant_cancellation` (Theorem S20-C):
   Exact single-edge phase rotation `exp(i * ω₀ * (n - m))` under linear CFO and exact
   cancellation of both `θ₀` and `ω₀` in the equidistant second-difference product
   `cInner z₀' z₁' * conj (cInner z₁' z₂')`.
7. `rank1_scalar_wilson_loop_real_nonneg` (Theorem S20-D):
   Exact collapse of the scalar (`K = 1`) and arbitrary-`K` rank-1 collinear Wilson loop
   to a pure real non-negative value (`im = 0`, `re ≥ 0`, and `re > 0` for nonzero scalar
   frames), formalizing the rank-1 cycle-consistency caveat.
-/

namespace Stage19_20

open scoped BigOperators

/-! ## Core Definitions -/

/-- Antisymmetric counterfactual binary logit contrast
`binaryContrast ℓ x_pos x_neg q y_pos y_neg =
  ((ℓ x_pos q y_pos - ℓ x_pos q y_neg) - (ℓ x_neg q y_pos - ℓ x_neg q y_neg)) / 2`. -/
noncomputable def binaryContrast {α β γ : Type*}
    (ℓ : α → β → γ → ℝ) (x_pos x_neg : α) (q : β) (y_pos y_neg : γ) : ℝ :=
  ((ℓ x_pos q y_pos - ℓ x_pos q y_neg) - (ℓ x_neg q y_pos - ℓ x_neg q y_neg)) / 2

/-- `K`-page group-centered logit
`centeredLogit ℓ x i q y = ℓ (x i) q y - (∑ j : Fin K, ℓ (x j) q y) / (K : ℝ)`. -/
noncomputable def centeredLogit {α β γ : Type*} {K : ℕ}
    (ℓ : α → β → γ → ℝ) (x : Fin K → α) (i : Fin K) (q : β) (y : γ) : ℝ :=
  ℓ (x i) q y - (∑ j : Fin K, ℓ (x j) q y) / (K : ℝ)

/-- B2 four-node target `X1(φ) = (φ 1 - φ 0) + (φ 3 - φ 2)`. -/
def b2X1 (φ : Fin 4 → ℤ) : ℤ :=
  (φ 1 - φ 0) + (φ 3 - φ 2)

/-- B2 four-node target `X2(φ) = (φ 2 - φ 0) + (φ 2 - φ 3)`. -/
def b2X2 (φ : Fin 4 → ℤ) : ℤ :=
  (φ 2 - φ 0) + (φ 2 - φ 3)

/-- Explicit mod-4 witness configuration `(0, 0, 0, 0)` for B2 non-identifiability of `X1`. -/
def b2Witness0 : Fin 4 → ℤ :=
  fun _ => 0

/-- Explicit mod-4 witness configuration `(0, 1, 0, 0)` sharing edge `0 → 3` and `X2` with
`b2Witness0` while flipping `X1 % 2` from `0` to `1`. -/
def b2Witness1 : Fin 4 → ℤ :=
  fun i => if i = 1 then 1 else 0

/-- Complex `K`-dimensional frame vector space `ℂ^K` (matching `Stage12Math.C5.Vec`). -/
abbrev Vec (K : ℕ) := Fin K → ℂ

/-- Explicit finite Hermitian inner product `⟨x, y⟩ = ∑ j, conj(x j) * y j` on `ℂ^K`
(matching `Stage12Math.C5.cInner`). -/
noncomputable def cInner {K : ℕ} (x y : Vec K) : ℂ :=
  ∑ j : Fin K, starRingEnd ℂ (x j) * y j

/-- Global `U(1)` phase rotation `(globalPhaseRotate x θ) j = exp(i θ) * x j`
(matching `Stage12Math.C5.globalPhaseRotate`). -/
noncomputable def globalPhaseRotate {K : ℕ} (x : Vec K) (θ : ℝ) : Vec K :=
  fun j => Complex.exp ((θ : ℂ) * Complex.I) * x j

/-- 3-point Complex Wilson Loop `wilsonLoop z₁ z₂ z₃ = ⟨z₁, z₂⟩ * ⟨z₂, z₃⟩ * ⟨z₃, z₁⟩`. -/
noncomputable def wilsonLoop {K : ℕ} (z₁ z₂ z₃ : Vec K) : ℂ :=
  cInner z₁ z₂ * cInner z₂ z₃ * cInner z₃ z₁

/-! ## Private Algebraic & Complex Helpers -/

private lemma sum_const_fin {K : ℕ} (a : ℝ) :
    (∑ _ : Fin K, a) = (K : ℝ) * a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma mul_div_cancel_left_real {a b : ℝ} (hb : b ≠ 0) :
    (b * a) / b = a := by
  rw [div_eq_iff hb]
  ring

private lemma conj_conj (z : ℂ) : starRingEnd ℂ (starRingEnd ℂ z) = z := by
  apply Complex.ext
  · rw [Complex.conj_re, Complex.conj_re]
  · rw [Complex.conj_im, Complex.conj_im, neg_neg]

private lemma conj_mul_self (z : ℂ) : starRingEnd ℂ z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private lemma normSq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < Complex.normSq z :=
  lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm (mt Complex.normSq_eq_zero.mp hz))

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

private lemma cInner_globalPhaseRotate {K : ℕ} (x y : Vec K) (θ₁ θ₂ : ℝ) :
    cInner (globalPhaseRotate x θ₁) (globalPhaseRotate y θ₂) =
      Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) * cInner x y := by
  unfold cInner globalPhaseRotate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, conj_exp_mul_I]
  have hexp :
      Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((θ₂ : ℂ) * Complex.I) =
        Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    rw [Complex.ofReal_neg, Complex.ofReal_sub]
    ring
  calc Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ (x j) *
          (Complex.exp ((θ₂ : ℂ) * Complex.I) * y j)
      = (Complex.exp (((-θ₁ : ℝ) : ℂ) * Complex.I) * Complex.exp ((θ₂ : ℂ) * Complex.I)) *
          (starRingEnd ℂ (x j) * y j) := by ring
    _ = Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ (x j) * y j) := by
        rw [hexp]

private lemma cInner_conj_symm {K : ℕ} (x y : Vec K) :
    cInner y x = starRingEnd ℂ (cInner x y) := by
  unfold cInner
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, conj_conj]
  ring

private lemma sum_fin_one (f : Fin 1 → ℂ) : (∑ j : Fin 1, f j) = f 0 := by
  refine Finset.sum_eq_single (0 : Fin 1) ?_ ?_
  · intro j _ hj
    fin_cases j
    exact absurd rfl hj
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin 1)) h0

/-! ## Section 1: Stage 19 Text-Prior Cancellation & B2 Parity Audit -/

/-- **Theorem S19-A (`text_prior_cancellation_binary`)**:
For any additive logit decomposition `ℓ x q y = c q y + s x q y` with signal-independent
text shortcut `c q y`, the antisymmetric counterfactual contrast `binaryContrast`:
1. cancels `c` identically (`binaryContrast (c + s) = binaryContrast s`),
2. vanishes identically whenever `x_pos = x_neg` (`POWER_68` / `NULL_68`), and
3. is strictly antisymmetric under swapping `(x_pos, x_neg)`. -/
theorem text_prior_cancellation_binary {α β γ : Type*}
    (c : β → γ → ℝ) (s ℓ : α → β → γ → ℝ)
    (x_pos x_neg x : α) (q : β) (y_pos y_neg : γ) :
    binaryContrast (fun z q' y' => c q' y' + s z q' y') x_pos x_neg q y_pos y_neg =
      binaryContrast s x_pos x_neg q y_pos y_neg ∧
    binaryContrast ℓ x x q y_pos y_neg = 0 ∧
    binaryContrast ℓ x_neg x_pos q y_pos y_neg =
      -binaryContrast ℓ x_pos x_neg q y_pos y_neg := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [binaryContrast]
    ring
  · simp only [binaryContrast]
    ring
  · simp only [binaryContrast]
    ring

/-- **Theorem S19-B (`text_prior_cancellation_multiclass_centered`)**:
For any `K`-page group `x : Fin K → α` with `K > 0`, the group-centered logit `centeredLogit`:
1. cancels any signal-independent text prior `c q y` identically,
2. vanishes identically whenever all pages share a constant representation `∀ j, x j = x₀`
   (`POWER_68` / `NULL_68`), and
3. sums to zero across the `K` pages of the group. -/
theorem text_prior_cancellation_multiclass_centered {α β γ : Type*} {K : ℕ} (hK : 0 < K)
    (c : β → γ → ℝ) (s ℓ : α → β → γ → ℝ)
    (x : Fin K → α) (i : Fin K) (q : β) (y : γ) :
    centeredLogit (fun z q' y' => c q' y' + s z q' y') x i q y =
      centeredLogit s x i q y ∧
    (∀ x₀ : α, (∀ j : Fin K, x j = x₀) → centeredLogit ℓ x i q y = 0) ∧
    (∑ j : Fin K, centeredLogit ℓ x j q y) = 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  refine ⟨?_, ?_, ?_⟩
  · simp only [centeredLogit]
    rw [Finset.sum_add_distrib, sum_const_fin, add_div, mul_div_cancel_left_real hKne]
    ring
  · intro x₀ hconst
    unfold centeredLogit
    have hxi : x i = x₀ := hconst i
    have hsum : (∑ j : Fin K, ℓ (x j) q y) = ∑ _ : Fin K, ℓ x₀ q y :=
      Finset.sum_congr rfl fun j _ => by rw [hconst j]
    rw [hxi, hsum, sum_const_fin, mul_div_cancel_left_real hKne, sub_self]
  · unfold centeredLogit
    rw [Finset.sum_sub_distrib, sum_const_fin]
    have hmul :
        (K : ℝ) * ((∑ j : Fin K, ℓ (x j) q y) / (K : ℝ)) = ∑ j : Fin K, ℓ (x j) q y := by
      rw [mul_comm, div_mul_cancel₀ _ hKne]
    rw [hmul, sub_self]

/-- **Theorem S19-C (`b2_edge03_parity_identity`)**:
Formalization of the B2 four-node mod-4 algebraic audit:
1. For every `φ : Fin 4 → ℤ`, `X2(φ) = (φ 2 - φ 0) + (φ 2 - φ 3)` satisfies the exact parity
   identity `((φ 2 - φ 0) + (φ 2 - φ 3)) % 2 = (φ 3 - φ 0) % 2` (and identically after mod-4
   reduction), proving why the unqueried edge `0 → 3` leaks `X2 % 2` and yields the exact
   single-edge baseline `1/2`.
2. Explicit mod-4 witness pair `b2Witness0 = (0, 0, 0, 0)` and `b2Witness1 = (0, 1, 0, 0)`
   with identical edge `0 → 3` and identical `X2` yet opposite `X1 % 2` (`0 ≠ 1`), proving
   that no function of `φ 3 - φ 0` (nor of `(φ 3 - φ 0) % 4`) determines `X1 % 2`. -/
theorem b2_edge03_parity_identity :
    (∀ φ : Fin 4 → ℤ,
      ((φ 2 - φ 0) + (φ 2 - φ 3)) % 2 = (φ 3 - φ 0) % 2 ∧
      b2X2 φ % 2 = (φ 3 - φ 0) % 2 ∧
      (((φ 2 - φ 0) % 4 + (φ 2 - φ 3) % 4) % 4) % 2 = ((φ 3 - φ 0) % 4) % 2) ∧
    (∃ φ₀ φ₁ : Fin 4 → ℤ,
      (∀ i : Fin 4, 0 ≤ φ₀ i ∧ φ₀ i < 4) ∧
      (∀ i : Fin 4, 0 ≤ φ₁ i ∧ φ₁ i < 4) ∧
      φ₀ 3 - φ₀ 0 = φ₁ 3 - φ₁ 0 ∧
      b2X2 φ₀ = b2X2 φ₁ ∧
      b2X1 φ₀ % 2 = 0 ∧
      b2X1 φ₁ % 2 = 1 ∧
      b2X1 φ₀ % 2 ≠ b2X1 φ₁ % 2) ∧
    (¬ ∃ f : ℤ → ℤ, ∀ φ : Fin 4 → ℤ, b2X1 φ % 2 = f (φ 3 - φ 0)) ∧
    (¬ ∃ f : ℤ → ℤ, ∀ φ : Fin 4 → ℤ, b2X1 φ % 2 = f ((φ 3 - φ 0) % 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ
    refine ⟨by omega, ?_, by omega⟩
    unfold b2X2
    omega
  · refine ⟨b2Witness0, b2Witness1, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
    · intro _
      unfold b2Witness0
      norm_num
    · intro i
      unfold b2Witness1
      split_ifs <;> norm_num
  · rintro ⟨_, hf⟩
    have h0 := hf b2Witness0
    have h1 := hf b2Witness1
    have hedge : b2Witness0 3 - b2Witness0 0 = b2Witness1 3 - b2Witness1 0 := by decide
    have hx0 : b2X1 b2Witness0 % 2 = 0 := by decide
    have hx1 : b2X1 b2Witness1 % 2 = 1 := by decide
    rw [hedge, hx0] at h0
    rw [hx1] at h1
    have h01 : (0 : ℤ) = 1 := h0.trans h1.symm
    exact absurd h01 (by decide)
  · rintro ⟨_, hf⟩
    have h0 := hf b2Witness0
    have h1 := hf b2Witness1
    have hedge4 :
        (b2Witness0 3 - b2Witness0 0) % 4 = (b2Witness1 3 - b2Witness1 0) % 4 := by decide
    have hx0 : b2X1 b2Witness0 % 2 = 0 := by decide
    have hx1 : b2X1 b2Witness1 % 2 = 1 := by decide
    rw [hedge4, hx0] at h0
    rw [hx1] at h1
    have h01 : (0 : ℤ) = 1 := h0.trans h1.symm
    exact absurd h01 (by decide)

/-! ## Section 2: Stage 20 Hermitian Symplectic Invariance, Wilson Loops & CFO Cancellation -/

/-- **Theorem S20-A (`hermitian_symplectic_u1_invariance`)**:
Using the exact `cInner` and `globalPhaseRotate` primitives from `Stage12Math.C5`:
1. Common global `U(1)` rotation leaves `cInner` — hence both its real symmetric part `.re`
   and its imaginary symplectic part `.im` — strictly invariant.
2. Hermitian conjugate symmetry `cInner y x = conj (cInner x y)` holds identically, yielding
   exact real symmetry `(cInner y x).re = (cInner x y).re` and exact symplectic antisymmetry
   `(cInner y x).im = -(cInner x y).im`. -/
theorem hermitian_symplectic_u1_invariance {K : ℕ} (x y : Vec K) (θ : ℝ) :
    cInner (globalPhaseRotate x θ) (globalPhaseRotate y θ) = cInner x y ∧
    (cInner (globalPhaseRotate x θ) (globalPhaseRotate y θ)).re = (cInner x y).re ∧
    (cInner (globalPhaseRotate x θ) (globalPhaseRotate y θ)).im = (cInner x y).im ∧
    cInner y x = starRingEnd ℂ (cInner x y) ∧
    (cInner y x).re = (cInner x y).re ∧
    (cInner y x).im = -(cInner x y).im := by
  have hinv : cInner (globalPhaseRotate x θ) (globalPhaseRotate y θ) = cInner x y := by
    rw [cInner_globalPhaseRotate, sub_self, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul]
  have hsym : cInner y x = starRingEnd ℂ (cInner x y) := cInner_conj_symm x y
  refine ⟨hinv, congrArg Complex.re hinv, congrArg Complex.im hinv, hsym, ?_, ?_⟩
  · rw [hsym, Complex.conj_re]
  · rw [hsym, Complex.conj_im]

/-- **Theorem S20-B (`wilson_loop_local_u1_gauge_invariance`)**:
For any three complex frame vectors `z₁ z₂ z₃ : Fin K → ℂ`:
1. The 3-point Complex Wilson Loop `wilsonLoop z₁ z₂ z₃` is strictly invariant under
   arbitrary independent local `U(1)^3` per-frame phase rotations `(θ₁, θ₂, θ₃)`.
2. As an immediate corollary, `wilsonLoop` is strictly invariant under arbitrary linear
   carrier-frequency offset (CFO) `θ_r = θ₀ + ω₀ * t_r` at arbitrary timestamps `(t₁, t₂, t₃)`. -/
theorem wilson_loop_local_u1_gauge_invariance {K : ℕ} (z₁ z₂ z₃ : Vec K) :
    (∀ θ₁ θ₂ θ₃ : ℝ,
      wilsonLoop (globalPhaseRotate z₁ θ₁) (globalPhaseRotate z₂ θ₂) (globalPhaseRotate z₃ θ₃) =
        wilsonLoop z₁ z₂ z₃) ∧
    (∀ θ₀ ω₀ t₁ t₂ t₃ : ℝ,
      wilsonLoop
        (globalPhaseRotate z₁ (θ₀ + ω₀ * t₁))
        (globalPhaseRotate z₂ (θ₀ + ω₀ * t₂))
        (globalPhaseRotate z₃ (θ₀ + ω₀ * t₃)) =
        wilsonLoop z₁ z₂ z₃) := by
  have hlocal : ∀ θ₁ θ₂ θ₃ : ℝ,
      wilsonLoop (globalPhaseRotate z₁ θ₁) (globalPhaseRotate z₂ θ₂) (globalPhaseRotate z₃ θ₃) =
        wilsonLoop z₁ z₂ z₃ := by
    intro θ₁ θ₂ θ₃
    unfold wilsonLoop
    rw [cInner_globalPhaseRotate z₁ z₂ θ₁ θ₂,
        cInner_globalPhaseRotate z₂ z₃ θ₂ θ₃,
        cInner_globalPhaseRotate z₃ z₁ θ₃ θ₁]
    have hphase :
        Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ₃ - θ₂ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ₁ - θ₃ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have hzero :
          ((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I +
            ((θ₃ - θ₂ : ℝ) : ℂ) * Complex.I +
            ((θ₁ - θ₃ : ℝ) : ℂ) * Complex.I = 0 := by
        rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub]
        ring
      rw [hzero, Complex.exp_zero]
    calc Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) * cInner z₁ z₂ *
            (Complex.exp (((θ₃ - θ₂ : ℝ) : ℂ) * Complex.I) * cInner z₂ z₃) *
            (Complex.exp (((θ₁ - θ₃ : ℝ) : ℂ) * Complex.I) * cInner z₃ z₁)
        = (Complex.exp (((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ₃ - θ₂ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((θ₁ - θ₃ : ℝ) : ℂ) * Complex.I)) *
            (cInner z₁ z₂ * cInner z₂ z₃ * cInner z₃ z₁) := by ring
      _ = cInner z₁ z₂ * cInner z₂ z₃ * cInner z₃ z₁ := by rw [hphase, one_mul]
  refine ⟨hlocal, ?_⟩
  intro θ₀ ω₀ t₁ t₂ t₃
  exact hlocal (θ₀ + ω₀ * t₁) (θ₀ + ω₀ * t₂) (θ₀ + ω₀ * t₃)

/-- **Theorem S20-C (`cfo_single_edge_rotation_and_equidistant_cancellation`)**:
Under linear CFO phase drift `θ(t) = θ₀ + ω₀ * t`:
1. Any single-edge Hermitian cross-product transforms by the exact frequency-offset factor
   `exp(i * ω₀ * (n - m))` (cancelling the initial phase offset `θ₀` while retaining `ω₀`).
2. For equidistant frames at `m, m + d, m + 2 * d`, the second-difference coherent product
   `cInner z₀' z₁' * conj (cInner z₁' z₂')` cancels both `θ₀` and `ω₀` identically. -/
theorem cfo_single_edge_rotation_and_equidistant_cancellation {K : ℕ} :
    (∀ (z_m z_n : Vec K) (θ₀ ω₀ m n : ℝ),
      cInner (globalPhaseRotate z_m (θ₀ + ω₀ * m)) (globalPhaseRotate z_n (θ₀ + ω₀ * n)) =
        Complex.exp (((ω₀ * (n - m) : ℝ) : ℂ) * Complex.I) * cInner z_m z_n) ∧
    (∀ (z₀ z₁ z₂ : Vec K) (θ₀ ω₀ m d : ℝ),
      let z₀' := globalPhaseRotate z₀ (θ₀ + ω₀ * m)
      let z₁' := globalPhaseRotate z₁ (θ₀ + ω₀ * (m + d))
      let z₂' := globalPhaseRotate z₂ (θ₀ + ω₀ * (m + 2 * d))
      cInner z₀' z₁' * starRingEnd ℂ (cInner z₁' z₂') =
        cInner z₀ z₁ * starRingEnd ℂ (cInner z₁ z₂)) := by
  have hedge : ∀ (z_m z_n : Vec K) (θ₀ ω₀ m n : ℝ),
      cInner (globalPhaseRotate z_m (θ₀ + ω₀ * m)) (globalPhaseRotate z_n (θ₀ + ω₀ * n)) =
        Complex.exp (((ω₀ * (n - m) : ℝ) : ℂ) * Complex.I) * cInner z_m z_n := by
    intro z_m z_n θ₀ ω₀ m n
    rw [cInner_globalPhaseRotate]
    have hdiff : (θ₀ + ω₀ * n) - (θ₀ + ω₀ * m) = ω₀ * (n - m) := by ring
    rw [hdiff]
  refine ⟨hedge, ?_⟩
  intro z₀ z₁ z₂ θ₀ ω₀ m d
  dsimp only
  rw [hedge z₀ z₁ θ₀ ω₀ m (m + d), hedge z₁ z₂ θ₀ ω₀ (m + d) (m + 2 * d)]
  have hd1 : ω₀ * ((m + d) - m) = ω₀ * d := by ring
  have hd2 : ω₀ * ((m + 2 * d) - (m + d)) = ω₀ * d := by ring
  rw [hd1, hd2, map_mul, conj_exp_mul_I]
  have hcancel :
      Complex.exp (((ω₀ * d : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(ω₀ * d) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        ((ω₀ * d : ℝ) : ℂ) * Complex.I + ((-(ω₀ * d) : ℝ) : ℂ) * Complex.I = 0 := by
      rw [Complex.ofReal_neg]
      ring
    rw [hzero, Complex.exp_zero]
  calc Complex.exp (((ω₀ * d : ℝ) : ℂ) * Complex.I) * cInner z₀ z₁ *
          (Complex.exp (((-(ω₀ * d) : ℝ) : ℂ) * Complex.I) * starRingEnd ℂ (cInner z₁ z₂))
      = (Complex.exp (((ω₀ * d : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(ω₀ * d) : ℝ) : ℂ) * Complex.I)) *
          (cInner z₀ z₁ * starRingEnd ℂ (cInner z₁ z₂)) := by ring
    _ = cInner z₀ z₁ * starRingEnd ℂ (cInner z₁ z₂) := by rw [hcancel, one_mul]

/-- **Theorem S20-D (`rank1_scalar_wilson_loop_real_nonneg`)**:
Formalization of the rank-1 / scalar Wilson-loop caveat:
1. For scalar (`K = 1`) complex frames `a₁, a₂, a₃ : ℂ` (and equivalently any `z₁, z₂, z₃ : Vec 1`),
   `wilsonLoop` collapses identically to the real non-negative product
   `(Complex.normSq a₁ * Complex.normSq a₂ * Complex.normSq a₃ : ℝ)` with zero imaginary part,
   and is strictly real-positive whenever `a₁, a₂, a₃ ≠ 0`.
2. More generally, for any dimension `K` and any noiseless rank-1 collinear triple
   `z_r = c_r • u`, `wilsonLoop` collapses identically to the real non-negative scalar
   `Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (∑ j, Complex.normSq (u j)) ^ 3`
   with identically zero imaginary phase. -/
theorem rank1_scalar_wilson_loop_real_nonneg :
    (∀ a₁ a₂ a₃ : ℂ,
      let z₁ : Vec 1 := fun _ => a₁
      let z₂ : Vec 1 := fun _ => a₂
      let z₃ : Vec 1 := fun _ => a₃
      wilsonLoop z₁ z₂ z₃ =
        ((Complex.normSq a₁ * Complex.normSq a₂ * Complex.normSq a₃ : ℝ) : ℂ) ∧
      0 ≤ (wilsonLoop z₁ z₂ z₃).re ∧
      (wilsonLoop z₁ z₂ z₃).im = 0 ∧
      (a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → 0 < (wilsonLoop z₁ z₂ z₃).re)) ∧
    (∀ (z₁ z₂ z₃ : Vec 1),
      wilsonLoop z₁ z₂ z₃ =
        ((Complex.normSq (z₁ 0) * Complex.normSq (z₂ 0) * Complex.normSq (z₃ 0) : ℝ) : ℂ) ∧
      0 ≤ (wilsonLoop z₁ z₂ z₃).re ∧
      (wilsonLoop z₁ z₂ z₃).im = 0 ∧
      (z₁ 0 ≠ 0 → z₂ 0 ≠ 0 → z₃ 0 ≠ 0 → 0 < (wilsonLoop z₁ z₂ z₃).re)) ∧
    (∀ {K : ℕ} (u : Vec K) (c₁ c₂ c₃ : ℂ),
      let P : ℝ := ∑ j : Fin K, Complex.normSq (u j)
      wilsonLoop (fun j => c₁ * u j) (fun j => c₂ * u j) (fun j => c₃ * u j) =
        ((Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * P ^ 3 : ℝ) : ℂ) ∧
      0 ≤ (wilsonLoop (fun j => c₁ * u j) (fun j => c₂ * u j) (fun j => c₃ * u j)).re ∧
      (wilsonLoop (fun j => c₁ * u j) (fun j => c₂ * u j) (fun j => c₃ * u j)).im = 0) := by
  have hvec1 : ∀ (z₁ z₂ z₃ : Vec 1),
      wilsonLoop z₁ z₂ z₃ =
        ((Complex.normSq (z₁ 0) * Complex.normSq (z₂ 0) * Complex.normSq (z₃ 0) : ℝ) : ℂ) ∧
      0 ≤ (wilsonLoop z₁ z₂ z₃).re ∧
      (wilsonLoop z₁ z₂ z₃).im = 0 ∧
      (z₁ 0 ≠ 0 → z₂ 0 ≠ 0 → z₃ 0 ≠ 0 → 0 < (wilsonLoop z₁ z₂ z₃).re) := by
    intro z₁ z₂ z₃
    have heq : wilsonLoop z₁ z₂ z₃ =
        ((Complex.normSq (z₁ 0) * Complex.normSq (z₂ 0) * Complex.normSq (z₃ 0) : ℝ) : ℂ) := by
      unfold wilsonLoop cInner
      rw [sum_fin_one, sum_fin_one, sum_fin_one]
      calc starRingEnd ℂ (z₁ 0) * z₂ 0 * (starRingEnd ℂ (z₂ 0) * z₃ 0) *
              (starRingEnd ℂ (z₃ 0) * z₁ 0)
          = (starRingEnd ℂ (z₁ 0) * z₁ 0) * (starRingEnd ℂ (z₂ 0) * z₂ 0) *
              (starRingEnd ℂ (z₃ 0) * z₃ 0) := by ring
        _ = (Complex.normSq (z₁ 0) : ℂ) * (Complex.normSq (z₂ 0) : ℂ) *
              (Complex.normSq (z₃ 0) : ℂ) := by
            rw [conj_mul_self, conj_mul_self, conj_mul_self]
        _ = ((Complex.normSq (z₁ 0) * Complex.normSq (z₂ 0) *
              Complex.normSq (z₃ 0) : ℝ) : ℂ) := by
            push_cast
            ring
    refine ⟨heq, ?_, ?_, ?_⟩
    · rw [heq, Complex.ofReal_re]
      exact mul_nonneg
        (mul_nonneg (Complex.normSq_nonneg (z₁ 0)) (Complex.normSq_nonneg (z₂ 0)))
        (Complex.normSq_nonneg (z₃ 0))
    · rw [heq, Complex.ofReal_im]
    · intro h1 h2 h3
      rw [heq, Complex.ofReal_re]
      exact mul_pos
        (mul_pos (normSq_pos_of_ne_zero h1) (normSq_pos_of_ne_zero h2))
        (normSq_pos_of_ne_zero h3)
  refine ⟨?_, hvec1, ?_⟩
  · intro a₁ a₂ a₃
    dsimp only
    exact hvec1 (fun _ => a₁) (fun _ => a₂) (fun _ => a₃)
  · intro K u c₁ c₂ c₃
    dsimp only
    set P : ℝ := ∑ j : Fin K, Complex.normSq (u j)
    have hcolInner : ∀ a b : ℂ,
        cInner (fun j => a * u j) (fun j => b * u j) =
          (starRingEnd ℂ a * b) * (P : ℂ) := by
      intro a b
      unfold cInner
      have hcast : (P : ℂ) = ∑ j : Fin K, (Complex.normSq (u j) : ℂ) := by
        dsimp only [P]
        push_cast
        rfl
      rw [hcast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      calc starRingEnd ℂ a * starRingEnd ℂ (u j) * (b * u j)
          = (starRingEnd ℂ a * b) * (starRingEnd ℂ (u j) * u j) := by ring
        _ = (starRingEnd ℂ a * b) * (Complex.normSq (u j) : ℂ) := by rw [conj_mul_self]
    have hW : wilsonLoop (fun j => c₁ * u j) (fun j => c₂ * u j) (fun j => c₃ * u j) =
        ((Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * P ^ 3 : ℝ) : ℂ) := by
      unfold wilsonLoop
      rw [hcolInner c₁ c₂, hcolInner c₂ c₃, hcolInner c₃ c₁]
      calc starRingEnd ℂ c₁ * c₂ * (P : ℂ) * (starRingEnd ℂ c₂ * c₃ * (P : ℂ)) *
              (starRingEnd ℂ c₃ * c₁ * (P : ℂ))
          = (starRingEnd ℂ c₁ * c₁) * (starRingEnd ℂ c₂ * c₂) * (starRingEnd ℂ c₃ * c₃) *
              ((P : ℂ) * (P : ℂ) * (P : ℂ)) := by ring
        _ = (Complex.normSq c₁ : ℂ) * (Complex.normSq c₂ : ℂ) * (Complex.normSq c₃ : ℂ) *
              ((P : ℂ) * (P : ℂ) * (P : ℂ)) := by
            rw [conj_mul_self, conj_mul_self, conj_mul_self]
        _ = ((Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * P ^ 3 : ℝ) : ℂ) := by
            have hcube : Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * P ^ 3 =
                Complex.normSq c₁ * Complex.normSq c₂ * Complex.normSq c₃ * (P * P * P) := by ring
            rw [hcube]
            push_cast
            ring
    have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (u j)
    refine ⟨hW, ?_, ?_⟩
    · rw [hW, Complex.ofReal_re]
      exact mul_nonneg
        (mul_nonneg
          (mul_nonneg (Complex.normSq_nonneg c₁) (Complex.normSq_nonneg c₂))
          (Complex.normSq_nonneg c₃))
        (pow_nonneg hP_nonneg 3)
    · rw [hW, Complex.ofReal_im]

/-! ## Strict 1:1 Transitive Kernel Axiom Audit -/

#print axioms text_prior_cancellation_binary
#print axioms text_prior_cancellation_multiclass_centered
#print axioms b2_edge03_parity_identity
#print axioms hermitian_symplectic_u1_invariance
#print axioms wilson_loop_local_u1_gauge_invariance
#print axioms cfo_single_edge_rotation_and_equidistant_cancellation
#print axioms rank1_scalar_wilson_loop_real_nonneg

end Stage19_20
