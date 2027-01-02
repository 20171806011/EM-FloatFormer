/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Wave 3 Hardware Gauge Extensions: Memoryless PA Nonlinearity, `(3,4,5)` Improperness Barrier,
& 4-Parameter Affine Heisenberg–Weyl Unimodularity Dichotomy (`EMFFUnified/HardwareGaugeExt.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization aligned 1:1 with GUT-02 Wave 2/3
(`modules/GUT_02_W2_iq_imbalance_hw_joint_invariants.md`,
`modules/GUT_02_W3_pa_nonlinearity_and_sfo_joint_gauge.md`,
`certificates/check_gut02_w2_iq_imbalance.py`, and `certificates/check_gut02_w3_pa_sfo.py`):

1. **Section 1 (Constant-Envelope PA Invariance & Cubic/Saleh Gaussian-Flip Counterexamples)**:
   - Formalizes `structure MemorylessPA` (`gAmp`, `psiPhase` AM-AM/AM-PM curves) and proves
     that on any constant-envelope waveform (`|x(t)| = c > 0`, covering `FSK_CPM`, `FM_ANALOG`,
     `CSS`), arbitrary memoryless PA distortion reduces identically to a pure `ℝ_+ × U(1)` gauge
     transformation `(g(c) / c, ψ(c))` with exact post-RMS invariance (`ratio = 1`).
   - Machine-checks two exact rational non-constant-envelope PA cumulant-flip witnesses:
     (i) cubic clipping `γ = 1 / 4` on uniform 2-ring QAM `(r₁ = 1, r₂ = 2)` flipping normalized
     fourth cumulant `κ̃₄ = -16 / 25 → 0` (exact Gaussian null);
     (ii) strictly-positive Saleh foldback (`p₁ = 1/5, p₂ = 4/5`, `r₁ = 1, r₂ = 3`, output power
     ratio `t = 1 / 6 > 0`) flipping `κ̃₄ = -1113 / 1369 → 0`.
2. **Section 2 (Exact `(3,4,5)` Pythagorean Improper-Signal Blind-Whitening Collapse)**:
   - Certifies that under zero hardware I/Q imbalance (`κ_IQ = 0`), applying blind scalar
     Widely-Linear whitening to an elliptical signal with I:Q power ratio `4 : 1` (`ρ_imp = 3/5`)
     falsely estimates `κ_fake = 1/3`, crushes the power ratio `4 : 1 → 1 : 1`, and leaves
     squared cosine alignment `9 / 10 < 1`.
3. **Section 3 (4-Parameter Affine Heisenberg–Weyl Semidirect Product Unimodularity Dichotomy)**:
   - Formalizes both the **4-parameter non-unimodular Carnot affine Heisenberg–Weyl group**
     `AffHWCarnot` (`(a, b) = (1, 1)`, group laws, modular homomorphism `Δ(λ) = λ⁻⁴`, witness
     `Δ(2) = 1 / 16 ≠ 1`) and the **4-parameter physical SFO symplectic subgroup** `AffHWSymp`
     (`(a, b) = (-1, 1)`, group laws, exact symplectic unimodularity `Δ(λ) = 1` via `λ⁻¹ · λ = 1`).
4. **Section 4 (OFDM Subcarrier vs. Chirp/CSS SFO Scaling Laws)**:
   - Proves exact linear-in-subcarrier OFDM SFO drift `Δω_k = ν + δ_SFO (k Δω)` versus exact
     quadratic-in-clock Chirp/CSS rate distortion `μ'_c = (1 + δ_SFO)^2 μ_c`.

Formalized cleanly under standard Lean foundations only (cloud-CI blueprint `lean4_blueprint_decl`;
NOT tagged `KERNEL_VERIFIED_*` before GitHub Actions cloud verification).
-/

@[expose] public section

namespace EMFFUnified.HardwareGaugeExt

/-! ## Section 1: Memoryless PA Constant-Envelope Invariance & QAM-to-Gaussian Flip Witnesses -/

/-- Memoryless nonlinear power amplifier (Saleh / Rapp AM-AM and AM-PM transfer curves). -/
structure MemorylessPA where
  /-- AM-AM output amplitude curve `g(r)`. -/
  gAmp : ℝ → ℝ
  /-- AM-PM output phase distortion curve `ψ(r)`. -/
  psiPhase : ℝ → ℝ
  /-- Nonnegativity on positive amplitudes (`g(r) > 0` for `r > 0` in the active region). -/
  hg_pos : ∀ r, 0 < r → 0 < gAmp r

/-- Effective positive `ℝ_+` amplitude scaling induced by `pa` at envelope radius `c > 0`. -/
noncomputable def paEffectiveGain (pa : MemorylessPA) (c : ℝ) : ℝ :=
  pa.gAmp c / c

/-- **Theorem 1 (`pa_constant_envelope_reduces_to_scale_phase`)**:
For any memoryless AM-AM/AM-PM power amplifier `pa` and any waveform sample trajectory with
constant envelope `r(t) = c > 0` (`FSK_CPM`, `FM_ANALOG`, `CSS`), the PA output amplitude
`pa.gAmp (r t)` and phase `θ(t) + pa.psiPhase (r t)` reduce identically to a time-independent
`ℝ_+ × U(1)` gauge action `(paEffectiveGain pa c, pa.psiPhase c)` with strictly positive gain
and exact post-RMS envelope invariance (`g(r t) / g(c) = 1`). -/
theorem pa_constant_envelope_reduces_to_scale_phase {T : Type*} (pa : MemorylessPA)
    (r θ : T → ℝ) (c : ℝ) (hc : 0 < c) (hconst : ∀ t, r t = c) :
    0 < paEffectiveGain pa c ∧
    (∀ t, pa.gAmp (r t) = paEffectiveGain pa c * r t) ∧
    (∀ t, pa.gAmp (r t) / pa.gAmp c = 1) ∧
    (∀ t, θ t + pa.psiPhase (r t) = θ t + pa.psiPhase c) := by
  have hgc_pos : 0 < pa.gAmp c := pa.hg_pos c hc
  have hgain_pos : 0 < paEffectiveGain pa c := div_pos hgc_pos hc
  refine ⟨hgain_pos, ?_, ?_, ?_⟩
  · intro t
    rw [hconst t]
    unfold paEffectiveGain
    field_simp [hc.ne']
  · intro t
    rw [hconst t]
    exact div_self hgc_pos.ne'
  · intro t
    rw [hconst t]

/-- **Theorem 2 (`pa_cubic_clipping_rational_gaussian_flip`)**:
Exact rational non-constant-envelope PA cumulant-flip witness: on a balanced 2-ring proper QAM
constellation (`r₁ = 1, r₂ = 2`, equal probability `1 / 2`), the clean normalized fourth cumulant
is `κ̃₄(x) = -16 / 25 < 0` (sub-Gaussian QAM), whereas cubic PA clipping `g(r) = r (1 - γ r^2)`
at `γ = 1 / 4` yields `g(1) = 3 / 4, g(2) = 0`, flipping the output normalized fourth cumulant
identically to `κ̃₄(y) = 0` (indistinguishable from circular complex Gaussian at 4th order). -/
theorem pa_cubic_clipping_rational_gaussian_flip :
    let m2Clean : ℚ := (1 ^ 2 + 2 ^ 2) / 2
    let m4Clean : ℚ := (1 ^ 4 + 2 ^ 4) / 2
    let k4Clean : ℚ := m4Clean / (m2Clean ^ 2) - 2
    let γ : ℚ := 1 / 4
    let g1 : ℚ := 1 * (1 - γ * 1 ^ 2)
    let g2 : ℚ := 2 * (1 - γ * 2 ^ 2)
    let m2Out : ℚ := (g1 ^ 2 + g2 ^ 2) / 2
    let m4Out : ℚ := (g1 ^ 4 + g2 ^ 4) / 2
    let k4Out : ℚ := m4Out / (m2Out ^ 2) - 2
    k4Clean = -16 / 25 ∧
    k4Clean < 0 ∧
    g1 = 3 / 4 ∧
    g2 = 0 ∧
    k4Out = 0 := by
  dsimp only
  norm_num

/-- **Theorem 3 (`pa_saleh_strictly_positive_gaussian_flip`)**:
Exact rational witness with **strictly positive output amplitudes on every ring**: on a 2-ring
proper QAM constellation with ring probabilities `(p₁, p₂) = (1/5, 4/5)` and radii `(r₁, r₂) = (1, 3)`,
the clean normalized fourth cumulant is `κ̃₄(x) = -1113 / 1369 < 0`, whereas Saleh TWTA foldback
yielding positive output power ratio `t = g(3)^2 / g(1)^2 = 1 / 6 > 0` flips the output fourth
cumulant identically to `κ̃₄(y) = 0`. -/
theorem pa_saleh_strictly_positive_gaussian_flip :
    let m2Clean : ℚ := (1 / 5) * 1 ^ 2 + (4 / 5) * 3 ^ 2
    let m4Clean : ℚ := (1 / 5) * 1 ^ 4 + (4 / 5) * 3 ^ 4
    let k4Clean : ℚ := m4Clean / (m2Clean ^ 2) - 2
    let t : ℚ := 1 / 6
    let m2Out : ℚ := (1 / 5) * 1 + (4 / 5) * t
    let m4Out : ℚ := (1 / 5) * 1 ^ 2 + (4 / 5) * t ^ 2
    let k4Out : ℚ := m4Out / (m2Out ^ 2) - 2
    k4Clean = -1113 / 1369 ∧
    k4Clean < 0 ∧
    0 < t ∧
    k4Out = 0 := by
  dsimp only
  norm_num

/-! ## Section 2: Exact `(3,4,5)` Pythagorean Improper-Signal Blind-Whitening Collapse -/

/-- **Theorem 4 (`improper_pythagorean_345_blind_whitening_collapse`)**:
Exact algebraic barrier against unconditional blind scalar Widely-Linear whitening (`W2-3`):
under ZERO hardware I/Q imbalance (`κ_IQ = 0`), an elliptical 4-QAM constellation `x ∈ {±2 ± i}`
(true I:Q power ratio `4 : 1`) has exact intrinsic improperness `ρ_imp = 3 / 5`, causing
`√(1 - ρ_imp^2) = 4 / 5`, falsely estimated image leakage `κ_fake = 1 / 3`, complete erasure
of I:Q power ellipticity (`4 : 1 → 1 : 1`), and exact squared cosine alignment `9 / 10 < 1`. -/
theorem improper_pythagorean_345_blind_whitening_collapse :
    let iPow : ℝ := 4
    let qPow : ℝ := 1
    let rhoImp : ℝ := (iPow - qPow) / (iPow + qPow)
    let kappaFake : ℝ := rhoImp / (1 + Real.sqrt (1 - rhoImp ^ 2))
    let newI : ℝ := 2 * (1 - kappaFake)
    let newQ : ℝ := 1 * (1 + kappaFake)
    let cosSq : ℝ := (2 * newI + 1 * newQ) ^ 2 / ((iPow + qPow) * (newI ^ 2 + newQ ^ 2))
    rhoImp = 3 / 5 ∧
    Real.sqrt (1 - rhoImp ^ 2) = 4 / 5 ∧
    kappaFake = 1 / 3 ∧
    newI = 4 / 3 ∧
    newQ = 4 / 3 ∧
    newI ^ 2 / newQ ^ 2 = 1 ∧
    cosSq = 9 / 10 ∧
    cosSq < 1 := by
  dsimp only
  have hrho : ((4 : ℝ) - 1) / (4 + 1) = 3 / 5 := by norm_num
  have hsq : (1 : ℝ) - (3 / 5 : ℝ) ^ 2 = (4 / 5 : ℝ) ^ 2 := by norm_num
  have hrt_s : Real.sqrt ((1 : ℝ) - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  have hrt : Real.sqrt ((1 : ℝ) - (((4 : ℝ) - 1) / (4 + 1)) ^ 2) = 4 / 5 := by
    rw [hrho, hrt_s]
  have hkf : (((4 : ℝ) - 1) / (4 + 1)) / (1 + Real.sqrt (1 - (((4 : ℝ) - 1) / (4 + 1)) ^ 2)) =
      1 / 3 := by
    rw [hrho, hrt_s]
    norm_num
  refine ⟨hrho, hrt, hkf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkf]; norm_num
  · rw [hkf]; norm_num
  · rw [hkf]; norm_num
  · rw [hkf]; norm_num
  · rw [hkf]; norm_num

/-! ## Section 3: 4-Parameter Affine Heisenberg–Weyl Unimodularity Dichotomy -/

/-- Element of the 4-parameter **non-unimodular Carnot affine Heisenberg–Weyl group**
`AffHWCarnot = ℝ_+ ⋉_{(1,1)} H_3(ℝ)`, where dilation `λ > 0` scales `(s, ν, φ) ↦ (λ s, λ ν, λ² φ)`. -/
structure AffHWCarnot where
  /-- Positive dilation factor `λ > 0`. -/
  lam : ℝ
  /-- Time-shift coordinate `s ∈ ℝ`. -/
  s : ℝ
  /-- Frequency-shift coordinate `ν ∈ ℝ`. -/
  nu : ℝ
  /-- Central phase coordinate `φ ∈ ℝ`. -/
  phi : ℝ
  /-- Strict positivity `0 < λ`. -/
  hlam : 0 < lam

/-- Group multiplication on `AffHWCarnot`:
`(λ₁, s₁, ν₁, φ₁) · (λ₂, s₂, ν₂, φ₂) = (λ₁ λ₂, s₁ + λ₁ s₂, ν₁ + λ₁ ν₂, φ₁ + λ₁² φ₂ - λ₁ ν₂ s₁)`. -/
def affCarnotMul (g h : AffHWCarnot) : AffHWCarnot where
  lam := g.lam * h.lam
  s := g.s + g.lam * h.s
  nu := g.nu + g.lam * h.nu
  phi := g.phi + g.lam ^ 2 * h.phi - g.lam * h.nu * g.s
  hlam := mul_pos g.hlam h.hlam

/-- Identity element `(1, 0, 0, 0) ∈ AffHWCarnot`. -/
def affCarnotOne : AffHWCarnot where
  lam := 1
  s := 0
  nu := 0
  phi := 0
  hlam := zero_lt_one

/-- Exact group inverse in `AffHWCarnot`. -/
noncomputable def affCarnotInv (g : AffHWCarnot) : AffHWCarnot where
  lam := g.lam⁻¹
  s := -(g.lam⁻¹ * g.s)
  nu := -(g.lam⁻¹ * g.nu)
  phi := -(g.lam⁻¹ ^ 2 * (g.phi + g.nu * g.s))
  hlam := inv_pos.mpr g.hlam

/-- Left-translation Jacobian determinant `det(D L_g) = λ · λ · λ · λ² = λ⁵` on `AffHWCarnot`. -/
def affCarnotLeftJac (g : AffHWCarnot) : ℝ := g.lam ^ 5

/-- Right-translation Jacobian determinant `det(D R_g) = λ` on `AffHWCarnot`. -/
def affCarnotRightJac (g : AffHWCarnot) : ℝ := g.lam

/-- Exact modular function `Δ_{1,1}(g) = λ⁻⁴` on `AffHWCarnot`. -/
noncomputable def affCarnotModular (g : AffHWCarnot) : ℝ := (g.lam ^ 4)⁻¹

/-- **Theorem 5 (`affHWCarnot_group_laws`)**:
`AffHWCarnot` satisfies exact associativity, left/right identity, and left/right inverse laws. -/
theorem affHWCarnot_group_laws (g h k : AffHWCarnot) :
    affCarnotMul (affCarnotMul g h) k = affCarnotMul g (affCarnotMul h k) ∧
    affCarnotMul affCarnotOne g = g ∧
    affCarnotMul g affCarnotOne = g ∧
    affCarnotMul (affCarnotInv g) g = affCarnotOne ∧
    affCarnotMul g (affCarnotInv g) = affCarnotOne := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases g; cases h; cases k
    simp only [affCarnotMul, AffHWCarnot.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · cases g
    simp only [affCarnotMul, affCarnotOne, AffHWCarnot.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · cases g
    simp only [affCarnotMul, affCarnotOne, AffHWCarnot.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · cases g with
    | mk gl gs gn gp hgl =>
      simp only [affCarnotMul, affCarnotInv, affCarnotOne, AffHWCarnot.mk.injEq]
      have hne : gl ≠ 0 := hgl.ne'
      refine ⟨inv_mul_cancel₀ hne, ?_, ?_, ?_⟩
      · field_simp [hne]; ring
      · field_simp [hne]; ring
      · field_simp [hne]; ring
  · cases g with
    | mk gl gs gn gp hgl =>
      simp only [affCarnotMul, affCarnotInv, affCarnotOne, AffHWCarnot.mk.injEq]
      have hne : gl ≠ 0 := hgl.ne'
      refine ⟨mul_inv_cancel₀ hne, ?_, ?_, ?_⟩
      · field_simp [hne]; ring
      · field_simp [hne]; ring
      · field_simp [hne]; ring

/-- **Theorem 6 (`affHWCarnot_nonunimodular_homomorphism`)**:
The 4-parameter affine Heisenberg–Weyl group `AffHWCarnot` is **strictly non-unimodular**:
`Δ_{1,1}(g) = λ⁻⁴` is a group homomorphism, satisfies `affCarnotRightJac g / affCarnotLeftJac g = Δ_{1,1}(g)`,
and evaluates to `1 / 16 ≠ 1` at the explicit witness `λ = 2`. -/
theorem affHWCarnot_nonunimodular_homomorphism (g h : AffHWCarnot) :
    affCarnotModular (affCarnotMul g h) = affCarnotModular g * affCarnotModular h ∧
    affCarnotModular affCarnotOne = 1 ∧
    affCarnotRightJac g / affCarnotLeftJac g = affCarnotModular g ∧
    (∃ w : AffHWCarnot, affCarnotModular w = 1 / 16 ∧ affCarnotModular w ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold affCarnotModular affCarnotMul
    have h1 : g.lam ≠ 0 := g.hlam.ne'
    have h2 : h.lam ≠ 0 := h.hlam.ne'
    field_simp [h1, h2]
  · unfold affCarnotModular affCarnotOne
    norm_num
  · unfold affCarnotRightJac affCarnotLeftJac affCarnotModular
    have h1 : g.lam ≠ 0 := g.hlam.ne'
    field_simp [h1]
  · refine ⟨⟨2, 1, 1, 0, by norm_num⟩, ?_, ?_⟩
    · unfold affCarnotModular; norm_num
    · unfold affCarnotModular; norm_num

/-- Element of the 4-parameter **physical SFO symplectic affine Heisenberg–Weyl group**
`AffHWSymp = ℝ_+ ⋉_{(-1,1)} HW(ℝ)`, acting on baseband waveforms by
`x(t) ↦ √λ e^{i(φ + ν t)} x(λ(t - s))` (conjugate dilation `(s, ν, φ) ↦ (λ⁻¹ s, λ ν, φ)`). -/
structure AffHWSymp where
  /-- Positive sampling-clock dilation factor `λ = 1 + δ_SFO > 0`. -/
  lam : ℝ
  /-- Physical time-shift coordinate `s ∈ ℝ`. -/
  s : ℝ
  /-- Carrier frequency offset `ν ∈ ℝ`. -/
  nu : ℝ
  /-- Central phase coordinate `φ ∈ ℝ`. -/
  phi : ℝ
  /-- Strict positivity `0 < λ`. -/
  hlam : 0 < lam

/-- Group multiplication on `AffHWSymp`:
`(λ₁, s₁, ν₁, φ₁) · (λ₂, s₂, ν₂, φ₂) = (λ₁ λ₂, s₁ + λ₁⁻¹ s₂, ν₁ + λ₁ ν₂, φ₁ + φ₂ - λ₁ ν₂ s₁)`. -/
noncomputable def affSympMul (g h : AffHWSymp) : AffHWSymp where
  lam := g.lam * h.lam
  s := g.s + g.lam⁻¹ * h.s
  nu := g.nu + g.lam * h.nu
  phi := g.phi + h.phi - g.lam * h.nu * g.s
  hlam := mul_pos g.hlam h.hlam

/-- Identity element `(1, 0, 0, 0) ∈ AffHWSymp`. -/
def affSympOne : AffHWSymp where
  lam := 1
  s := 0
  nu := 0
  phi := 0
  hlam := zero_lt_one

/-- Exact group inverse in `AffHWSymp`. -/
noncomputable def affSympInv (g : AffHWSymp) : AffHWSymp where
  lam := g.lam⁻¹
  s := -(g.lam * g.s)
  nu := -(g.lam⁻¹ * g.nu)
  phi := -(g.phi + g.nu * g.s)
  hlam := inv_pos.mpr g.hlam

/-- Left-translation Jacobian determinant on `AffHWSymp`:
`det(D L_g) = λ · λ⁻¹ · λ · 1 = λ` (symplectic volume preservation `λ⁻¹ · λ = 1`!). -/
noncomputable def affSympLeftJac (g : AffHWSymp) : ℝ := g.lam * g.lam⁻¹ * g.lam

/-- Right-translation Jacobian determinant `det(D R_g) = λ` on `AffHWSymp`. -/
def affSympRightJac (g : AffHWSymp) : ℝ := g.lam

/-- **Theorem 7 (`affHWSymp_group_laws_and_exact_unimodularity`)**:
The physical SFO symplectic group `AffHWSymp` satisfies exact group laws AND is **surprisingly
unimodular** (`affSympRightJac g / affSympLeftJac g = 1` for every `g`, because symplectic time-
frequency contraction `λ⁻¹` and dilation `λ` cancel identically), contrasting sharply with
non-symplectic `AffHWCarnot` (`Δ = λ⁻⁴ ≠ 1`) while still remaining noncompact (no Haar probability). -/
theorem affHWSymp_group_laws_and_exact_unimodularity (g h k : AffHWSymp) :
    affSympMul (affSympMul g h) k = affSympMul g (affSympMul h k) ∧
    affSympMul affSympOne g = g ∧
    affSympMul (affSympInv g) g = affSympOne ∧
    affSympLeftJac g = g.lam ∧
    affSympRightJac g / affSympLeftJac g = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases g with
    | mk gl1 gs1 gn1 gp1 hgl1 =>
      cases h with
      | mk gl2 gs2 gn2 gp2 _hgl2 =>
        cases k with
        | mk gl3 gs3 gn3 gp3 _hgl3 =>
          simp only [affSympMul, AffHWSymp.mk.injEq]
          have h1 : gl1 ≠ 0 := hgl1.ne'
          refine ⟨by ring, ?_, by ring, ?_⟩
          · rw [mul_inv gl1 gl2]
            ring
          · have hcancel : gl1 * gl1⁻¹ = 1 := mul_inv_cancel₀ h1
            calc
              gp1 + gp2 - gl1 * gn2 * gs1 + gp3 - gl1 * gl2 * gn3 * (gs1 + gl1⁻¹ * gs2)
                  = gp1 + gp2 - gl1 * gn2 * gs1 + gp3 - gl1 * gl2 * gn3 * gs1 -
                    (gl1 * gl1⁻¹) * (gl2 * gn3 * gs2) := by ring
              _ = gp1 + gp2 - gl1 * gn2 * gs1 + gp3 - gl1 * gl2 * gn3 * gs1 -
                    1 * (gl2 * gn3 * gs2) := by rw [hcancel]
              _ = gp1 + (gp2 + gp3 - gl2 * gn3 * gs2) - gl1 * (gn2 + gl2 * gn3) * gs1 := by ring
  · cases g
    simp only [affSympMul, affSympOne, AffHWSymp.mk.injEq]
    refine ⟨by ring, ?_, by ring, by ring⟩
    rw [inv_one, one_mul, zero_add]
  · cases g with
    | mk gl gs gn gp hgl =>
      simp only [affSympMul, affSympInv, affSympOne, AffHWSymp.mk.injEq]
      have hne : gl ≠ 0 := hgl.ne'
      refine ⟨inv_mul_cancel₀ hne, ?_, by ring, ?_⟩
      · rw [inv_inv]
        ring
      · have hcancel : gl⁻¹ * gl = 1 := inv_mul_cancel₀ hne
        calc
          -(gp + gn * gs) + gp - gl⁻¹ * gn * -(gl * gs)
              = (gl⁻¹ * gl) * (gn * gs) - gn * gs := by ring
          _ = 1 * (gn * gs) - gn * gs := by rw [hcancel]
          _ = 0 := by ring
  · unfold affSympLeftJac
    rw [mul_inv_cancel₀ g.hlam.ne', one_mul]
  · unfold affSympRightJac affSympLeftJac
    rw [mul_inv_cancel₀ g.hlam.ne', one_mul, div_self g.hlam.ne']

/-! ## Section 4: OFDM Subcarrier vs. Chirp/CSS Quadratic SFO Scaling Identities -/

/-- **Theorem 8 (`ofdm_vs_chirp_sfo_scaling_laws`)**:
Under joint CFO `ν` and sampling-frequency offset `λ = 1 + δ_SFO`:
1. The `k`-th OFDM subcarrier (`ω_k = k Δω`) acquires frequency error `ν + δ_SFO * (k * Δω)`
   (linear in subcarrier index `k`, producing irreducible inter-carrier phase slope across `k`);
2. A linear Chirp/CSS waveform (`ω₀ t + (1/2) μ_c t^2`) acquires linear frequency shift
   `ν + δ_SFO * ω₀` and **quadratic chirp-slope mismatch**
   `(1 + δ_SFO)^2 * μ_c - μ_c = (2 * δ_SFO + δ_SFO^2) * μ_c`. -/
theorem ofdm_vs_chirp_sfo_scaling_laws (ν δSFO Δω k ω₀ μc t : ℝ) :
    (ν * t + (k * Δω) * ((1 + δSFO) * t)) - (k * Δω) * t =
      (ν + δSFO * (k * Δω)) * t ∧
    (ν * t + ω₀ * ((1 + δSFO) * t) + (1 / 2) * μc * ((1 + δSFO) * t) ^ 2) -
        (ω₀ * t + (1 / 2) * μc * t ^ 2) =
      (ν + δSFO * ω₀) * t + (1 / 2) * ((2 * δSFO + δSFO ^ 2) * μc) * t ^ 2 := by
  constructor <;> ring

end EMFFUnified.HardwareGaugeExt
