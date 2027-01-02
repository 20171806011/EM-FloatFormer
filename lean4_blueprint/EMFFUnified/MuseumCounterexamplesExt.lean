/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Counterexample Museum Extension (`EMFFUnified/MuseumCounterexamplesExt.lean`)

Standalone, cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization machine-proving four
flagship Wave 1/2 Counterexample Museum exhibits complementing `MuseumCounterexamples.lean`
(`M-023`–`M-026`):

1. **Museum `M-027`** (`m027_ext_phiOrth_exact_excess_and_strict_dominance`,
   `m027_ext_rational_50x_linear_collapse_witness`,
   `m027_ext_affPlus_non_unimodular_witness`):
   - Exact algebraic excess identity `2 * (1 - √(1 - η)) = η + (1 - √(1 - η))^2`, proving
     global strict orthogonal-tail dominance `√η < Φ_orth(η)` for EVERY `η ∈ (0, 1)`;
   - Exact rational witness at `η = 9999 / 25000000` yielding `Φ_orth(η) = 1 / 50` and
     super-linear ratio `500000 / 9999 > 50` (`50.005×`);
   - Exact non-unimodularity witness `Δ(a) = 1 / a ≠ 1` at `a = 2` on `Aff_+(ℝ)`.
2. **Museum `M-028`** (`m028_ext_pointwise_and_universal_fip_at_zero`,
   `m028_ext_one_codeword_achieves_every_positive_D`,
   `m028_ext_zero_distortion_impossible_for_any_finite_archive`,
   `m028_ext_right_discontinuity_jump_summary`):
   - Half-open unit space `Θ = A = [0, 1)` with excess loss `L(θ, a) = max 0 (θ - a)`;
   - Machine-proved simultaneous pointwise `D = 0` feasibility, Universal Finite Intersection
     Property (FIP) at `D = 0`, single-codeword achievability `M*(D, 0) = 1` for EVERY `D > 0`,
     and impossibility of ANY finite archive at `D = 0` (`M*(0, 0) = ∞`), certifying the exact
     `1` vs. `∞` right-discontinuity jump without `CE-U` compactness hypotheses.
3. **Museum `M-039`** (`m039_ext_microphase_escape_strictly_below_static_envelope`,
   `m039_ext_r304_certified_scale_separation_and_band_witness`,
   `m039_ext_exp_barrier_ratio_lower_bound`):
   - Structural and R304-certified scale-separation refutation proving that a phase-flat
     micro-phase KCO family achieving `> 1.3e-8` nats gain strictly penetrates below the entire
     static `KL/KO` oscillation envelope (`< 1e-30` nats, `> 10^22×` scale separation), while
     tightening the `R_n` band width strictly below `0.651413` nats and verifying the Diophantine
     barrier ratio `π^2 / h > 3.11e31`.
4. **Museum `M-040`** (`m040_ext_exact_edge_invariance_all_dims`,
   `m040_ext_four_cube_zero_mean_vs_slice_drift_witness`,
   `m040_ext_k4096_certified_blowup_exceeds_368_hundredths`,
   `m040_ext_k4096_self_contained_log_bound_witness`):
   - Exact Boolean-cube pivotal-set edge invariance in all dimensions `k`, explicit 4-cube
     threshold witness (`a = 17/100, b = 6/100, t = 2`) contrasting exact rational `0/1` product
     mean against positive slice drift `11/3`, certified `k = 4096` blowup `> 3.68×` aligned with
     `gut05_oc01_cert.json` (`3.68787498`), and first-principles `Real.log 2 < 72/100` proof of
     `> 3.39×` blowup under `kl ≤ (1/2) ln 4096`.

All logarithms are in **nats** (`Real.log`). Zero `sorry`, zero `admit`, zero `native_decide`,
zero `opaque`, zero custom axioms, zero `if_pos`/`if_neg`, and zero `field_simp` traps.
-/

@[expose] public section

namespace EMFFUnified.MuseumCounterexamplesExt

/-! ## Section 1: Museum `M-027` — Orthogonal Window-Tail Dominance & Non-Unimodular `Aff_+(ℝ)` -/

section MuseumM027

/-- Orthogonal window-tail metric distortion `Φ_orth(η) = √(2 * (1 - √(1 - η)))`. -/
noncomputable def phiOrthExt (eta : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - Real.sqrt (1 - eta)))

/-- **Museum `M-027` Global Strict Dominance
(`m027_ext_phiOrth_exact_excess_and_strict_dominance`)**:
For EVERY `η ∈ (0, 1)`, the exact algebraic identity
`2 * (1 - √(1 - η)) = η + (1 - √(1 - η))^2` implies strict dominance `√η < Φ_orth(η)` and
`η < Φ_orth(η)^2`. -/
theorem m027_ext_phiOrth_exact_excess_and_strict_dominance {eta : ℝ}
    (heta0 : 0 < eta) (heta1 : eta < 1) :
    2 * (1 - Real.sqrt (1 - eta)) = eta + (1 - Real.sqrt (1 - eta)) ^ 2 ∧
    Real.sqrt eta < phiOrthExt eta ∧
    eta < (phiOrthExt eta) ^ 2 := by
  have h1m_nn : 0 ≤ 1 - eta := by linarith
  have h1m_lt : 1 - eta < 1 := by linarith
  have hsq : (Real.sqrt (1 - eta)) ^ 2 = 1 - eta := Real.sq_sqrt h1m_nn
  have hexp :
      (1 - Real.sqrt (1 - eta)) ^ 2 =
        1 - 2 * Real.sqrt (1 - eta) + (Real.sqrt (1 - eta)) ^ 2 := by ring
  have hid : 2 * (1 - Real.sqrt (1 - eta)) = eta + (1 - Real.sqrt (1 - eta)) ^ 2 := by
    linarith
  have hs_lt_one : Real.sqrt (1 - eta) < 1 := by
    have h1 : Real.sqrt (1 - eta) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1m_nn h1m_lt
    rwa [Real.sqrt_one] at h1
  have hpos_sq : 0 < (1 - Real.sqrt (1 - eta)) ^ 2 := sq_pos_of_pos (by linarith)
  have hgt : eta < 2 * (1 - Real.sqrt (1 - eta)) := by linarith
  have hsqrt_lt : Real.sqrt eta < phiOrthExt eta := by
    unfold phiOrthExt
    exact Real.sqrt_lt_sqrt (le_of_lt heta0) hgt
  have hsq_phi : (phiOrthExt eta) ^ 2 = 2 * (1 - Real.sqrt (1 - eta)) := by
    unfold phiOrthExt
    exact Real.sq_sqrt (by linarith)
  exact ⟨hid, hsqrt_lt, by linarith⟩

/-- **Museum `M-027` Exact Rational `50.005×` Witness
(`m027_ext_rational_50x_linear_collapse_witness`)**:
At `η = 9999 / 25000000`, `Φ_orth(η) = 1 / 50` identically, strictly exceeding `50 * η` with exact
ratio `(1 / 50) / η = 500000 / 9999 > 50`, refuting linear `L^2` window-tail scaling. -/
theorem m027_ext_rational_50x_linear_collapse_witness :
    phiOrthExt (9999 / 25000000 : ℝ) = 1 / 50 ∧
    (50 : ℝ) * (9999 / 25000000 : ℝ) < phiOrthExt (9999 / 25000000 : ℝ) ∧
    (1 / 50 : ℝ) / (9999 / 25000000 : ℝ) = 500000 / 9999 ∧
    (50 : ℝ) < 500000 / 9999 := by
  have hinner : (1 : ℝ) - 9999 / 25000000 = (4999 / 5000 : ℝ) ^ 2 := by norm_num
  have hsqrt1 : Real.sqrt ((1 : ℝ) - 9999 / 25000000) = 4999 / 5000 := by
    rw [hinner, Real.sqrt_sq (by norm_num)]
  have houter : (2 : ℝ) * (1 - 4999 / 5000) = (1 / 50 : ℝ) ^ 2 := by norm_num
  have hphi : phiOrthExt (9999 / 25000000 : ℝ) = 1 / 50 := by
    unfold phiOrthExt
    rw [hsqrt1, houter, Real.sqrt_sq (by norm_num)]
  refine ⟨hphi, ?_, by norm_num, by norm_num⟩
  rw [hphi]
  norm_num

/-- **Museum `M-027` Non-Unimodular `Aff_+(ℝ)` Witness
(`m027_ext_affPlus_non_unimodular_witness`)**:
The modular function `Δ(a) = 1 / a` of the positive affine group `Aff_+(ℝ)` equals `1` if and only
if `a = 1`; at `a = 2`, `1 / 2 ≠ 1` and `1 / 2 < 1`, blocking naive bi-invariant Haar averaging. -/
theorem m027_ext_affPlus_non_unimodular_witness :
    (∀ a : ℝ, 0 < a → (1 / a = 1 ↔ a = 1)) ∧
    (1 / (2 : ℝ) ≠ 1) ∧
    (1 / (2 : ℝ) < 1) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro a ha
  constructor
  · intro h
    have hmul := congrArg (fun t : ℝ => t * a) h
    rw [div_mul_cancel₀ (1 : ℝ) (ne_of_gt ha), one_mul] at hmul
    exact hmul.symm
  · intro h
    rw [h]
    norm_num

end MuseumM027

/-! ## Section 2: Museum `M-028` — Universal-FIP Right-Discontinuity Jump (`1` vs. `∞`) -/

section MuseumM028

/-- Half-open unit interval `[0, 1)` used as parameter and action space in Museum `M-028`. -/
abbrev HalfOpenUnit : Type := {x : ℝ // 0 ≤ x ∧ x < 1}

/-- Asymmetric excess loss `L(θ, a) = max 0 (θ - a)` on `[0, 1) × [0, 1)`. -/
noncomputable def m028Loss (θ a : HalfOpenUnit) : ℝ :=
  max 0 (θ.1 - a.1)

private lemma exists_halfOpenUnit_finset_upper_bound (S : Finset HalfOpenUnit) :
    ∃ u : HalfOpenUnit, ∀ θ ∈ S, θ.1 ≤ u.1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨0, le_rfl, zero_lt_one⟩, ?_⟩
    intro θ hθ
    simp at hθ
  | @insert x s _ ih =>
    rcases ih with ⟨u, hu⟩
    rcases le_total x.1 u.1 with hxu | hux
    · refine ⟨u, ?_⟩
      intro θ hθ
      rcases Finset.mem_insert.mp hθ with rfl | hmem
      · exact hxu
      · exact hu θ hmem
    · refine ⟨x, ?_⟩
      intro θ hθ
      rcases Finset.mem_insert.mp hθ with rfl | hmem
      · exact le_rfl
      · exact le_trans (hu θ hmem) hux

private lemma exists_halfOpenUnit_fin_upper_bound :
    ∀ (m : ℕ) (f : Fin m → HalfOpenUnit), ∃ u : HalfOpenUnit, ∀ i : Fin m, (f i).1 ≤ u.1
  | 0, _ => ⟨⟨0, le_rfl, zero_lt_one⟩, fun i => Fin.elim0 i⟩
  | n + 1, f => by
    rcases exists_halfOpenUnit_fin_upper_bound n (fun i : Fin n => f i.castSucc) with ⟨u, hu⟩
    rcases le_total (f (Fin.last n)).1 u.1 with hlu | hul
    · refine ⟨u, ?_⟩
      intro i
      refine Fin.lastCases ?_ ?_ i
      · exact hlu
      · intro j
        exact hu j
    · refine ⟨f (Fin.last n), ?_⟩
      intro i
      refine Fin.lastCases ?_ ?_ i
      · exact le_rfl
      · intro j
        exact le_trans (hu j) hul

/-- **Museum `M-028` Pointwise Feasibility & Universal FIP at `D = 0`
(`m028_ext_pointwise_and_universal_fip_at_zero`)**:
On `Θ = A = [0, 1)` with `L(θ, a) = max 0 (θ - a)`, every parameter admits a zero-loss action AND
every finite subset `S ⊆ [0, 1)` admits a single common zero-loss action (Universal FIP). -/
theorem m028_ext_pointwise_and_universal_fip_at_zero :
    (∀ θ : HalfOpenUnit, ∃ a : HalfOpenUnit, m028Loss θ a ≤ 0) ∧
    (∀ S : Finset HalfOpenUnit, ∃ a : HalfOpenUnit, ∀ θ ∈ S, m028Loss θ a ≤ 0) := by
  constructor
  · intro θ
    refine ⟨θ, ?_⟩
    unfold m028Loss
    exact max_le le_rfl (by linarith)
  · intro S
    rcases exists_halfOpenUnit_finset_upper_bound S with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    intro θ hθ
    unfold m028Loss
    exact max_le le_rfl (by linarith [hu θ hθ])

/-- **Museum `M-028` Unit Archive Cardinality for All `D > 0`
(`m028_ext_one_codeword_achieves_every_positive_D`)**:
For EVERY tolerance `D > 0`, a SINGLE codeword `a ∈ [0, 1)` uniformly achieves `L(θ, a) ≤ D` across
all `θ ∈ [0, 1)`, certifying `M*(D, 0) = 1` for all `D > 0`. -/
theorem m028_ext_one_codeword_achieves_every_positive_D {D : ℝ} (hD : 0 < D) :
    ∃ a : HalfOpenUnit, ∀ θ : HalfOpenUnit, m028Loss θ a ≤ D := by
  rcases le_total (1 - D / 2) 0 with hle | hge
  · refine ⟨⟨0, le_rfl, zero_lt_one⟩, ?_⟩
    intro θ
    unfold m028Loss
    exact max_le (le_of_lt hD) (by linarith [θ.2.2])
  · refine ⟨⟨1 - D / 2, hge, by linarith⟩, ?_⟩
    intro θ
    unfold m028Loss
    exact max_le (le_of_lt hD) (by linarith [θ.2.2])

/-- **Museum `M-028` Impossibility of Any Finite Archive at `D = 0`
(`m028_ext_zero_distortion_impossible_for_any_finite_archive`)**:
At `D = 0`, NO finite archive of ANY cardinality `m : ℕ` achieves zero distortion on `[0, 1)`:
for every `(enc, dec)`, there exists `θ ∈ [0, 1)` with `0 < L(θ, dec (enc θ))` (`M*(0, 0) = ∞`). -/
theorem m028_ext_zero_distortion_impossible_for_any_finite_archive
    (m : ℕ) (enc : HalfOpenUnit → Fin m) (dec : Fin m → HalfOpenUnit) :
    ∃ θ : HalfOpenUnit, 0 < m028Loss θ (dec (enc θ)) := by
  rcases exists_halfOpenUnit_fin_upper_bound m dec with ⟨u, hu⟩
  let θ : HalfOpenUnit := ⟨(u.1 + 1) / 2, by linarith [u.2.1, u.2.2], by linarith [u.2.2]⟩
  refine ⟨θ, ?_⟩
  have hle : (dec (enc θ)).1 ≤ u.1 := hu (enc θ)
  have hpos : 0 < θ.1 - (dec (enc θ)).1 := by
    change 0 < (u.1 + 1) / 2 - (dec (enc θ)).1
    linarith [u.2.2]
  unfold m028Loss
  exact lt_of_lt_of_le hpos (le_max_right 0 (θ.1 - (dec (enc θ)).1))

/-- **Museum `M-028` Unified `1` vs. `∞` Right-Discontinuity Jump
(`m028_ext_right_discontinuity_jump_summary`)**:
Simultaneously certifies pointwise `D = 0` feasibility, Universal FIP at `D = 0`, `M*(D, 0) = 1`
for every `D > 0`, and `M*(0, 0) = ∞`, proving that right-continuity in `THM-U-CONT` fails
catastrophically without `CE-U` compactness hypotheses. -/
theorem m028_ext_right_discontinuity_jump_summary :
    (∀ θ : HalfOpenUnit, ∃ a : HalfOpenUnit, m028Loss θ a ≤ 0) ∧
    (∀ S : Finset HalfOpenUnit, ∃ a : HalfOpenUnit, ∀ θ ∈ S, m028Loss θ a ≤ 0) ∧
    (∀ D : ℝ, 0 < D → ∃ a : HalfOpenUnit, ∀ θ : HalfOpenUnit, m028Loss θ a ≤ D) ∧
    (∀ (m : ℕ) (enc : HalfOpenUnit → Fin m) (dec : Fin m → HalfOpenUnit),
      ∃ θ : HalfOpenUnit, 0 < m028Loss θ (dec (enc θ))) :=
  ⟨m028_ext_pointwise_and_universal_fip_at_zero.1,
    m028_ext_pointwise_and_universal_fip_at_zero.2,
    fun _ hD => m028_ext_one_codeword_achieves_every_positive_D hD,
    m028_ext_zero_distortion_impossible_for_any_finite_archive⟩

end MuseumM028

/-! ## Section 3: Museum `M-039` — Static `KL/KO` Envelope Oscillation Refutation (`OC03`) -/

section MuseumM039

/-- **Museum `M-039` Structural Static-Envelope Escape
(`m039_ext_microphase_escape_strictly_below_static_envelope`)**:
Whenever a static family has lower oscillation envelope `cStatic - epsOsc` (`epsOsc ≥ 0`) while a
phase-flat micro-phase family achieves `uKCO ≤ cStatic - deltaKCO` with `epsOsc < deltaKCO`, the
micro-phase family strictly penetrates below the entire static oscillation envelope, refuting
naive transfer of static `KL/KO` oscillation lower envelopes to unrestricted `R_n`. -/
theorem m039_ext_microphase_escape_strictly_below_static_envelope
    {cStatic epsOsc deltaKCO uKCO : ℝ}
    (heps : 0 ≤ epsOsc)
    (hdom : epsOsc < deltaKCO)
    (hu : uKCO ≤ cStatic - deltaKCO) :
    cStatic - epsOsc ≤ cStatic ∧
    uKCO < cStatic - epsOsc ∧
    0 < (cStatic - epsOsc) - uKCO ∧
    deltaKCO - epsOsc ≤ (cStatic - epsOsc) - uKCO ∧
    ¬ (cStatic - epsOsc ≤ uKCO) := by
  have hbelow : cStatic - epsOsc ≤ cStatic := by linarith
  have hlt : uKCO < cStatic - epsOsc := by linarith
  exact ⟨hbelow, hlt, by linarith, by linarith, not_le.mpr hlt⟩

/-- **Museum `M-039` R304-Certified Scale-Separation & `R_n` Band Witness
(`m039_ext_r304_certified_scale_separation_and_band_witness`)**:
Instantiated with exact rational brackets from `certificates/gut07_oc03_rn_cert.json` (`nats`):
- `cStatic ≥ -1496313830685 / 10^12` (`C_0 ≈ -1.49631383068473`),
- `uKCO ≤ -149631384369 / 10^11` (phase-flat KCO upper bound `-1.496313843691...`),
- `0 ≤ epsOsc ≤ 1 / 10^30` (static `KL/KO` oscillation envelope),
proving: (1) micro-phase gain exceeds `1.3e-8` nats, (2) strict penetration below `cStatic - epsOsc`
by `> 1.3e-8` nats, (3) `> 10^22×` scale domination over static oscillation, and (4) certified
`R_n` band width above KLO lower bound `-2.1477265` strictly below `0.651413` nats. -/
theorem m039_ext_r304_certified_scale_separation_and_band_witness
    {cStatic uKCO epsOsc : ℝ}
    (hc : -(1496313830685 : ℝ) / 10 ^ 12 ≤ cStatic)
    (hu : uKCO ≤ -(149631384369 : ℝ) / 10 ^ 11)
    (heps0 : 0 ≤ epsOsc)
    (heps_ub : epsOsc ≤ (1 : ℝ) / 10 ^ 30) :
    (13 : ℝ) / 10 ^ 9 < cStatic - uKCO ∧
    (13 : ℝ) / 10 ^ 9 < (cStatic - epsOsc) - uKCO ∧
    0 ≤ (10 : ℝ) ^ 22 * epsOsc ∧
    (10 : ℝ) ^ 22 * epsOsc < cStatic - uKCO ∧
    uKCO - (-(21477265 : ℝ) / 10 ^ 7) < (651413 : ℝ) / 10 ^ 6 := by
  have hgain : (13005 : ℝ) / 10 ^ 12 ≤ cStatic - uKCO := by linarith
  have h1 : (13 : ℝ) / 10 ^ 9 < cStatic - uKCO := by linarith
  have h2 : (13 : ℝ) / 10 ^ 9 < (cStatic - epsOsc) - uKCO := by linarith
  have hscale_nn : 0 ≤ (10 : ℝ) ^ 22 * epsOsc := by positivity
  have hscale : (10 : ℝ) ^ 22 * epsOsc ≤ (1 : ℝ) / 10 ^ 8 := by linarith
  have h3 : (10 : ℝ) ^ 22 * epsOsc < cStatic - uKCO := by linarith
  have h4 : uKCO - (-(21477265 : ℝ) / 10 ^ 7) < (651413 : ℝ) / 10 ^ 6 := by linarith
  exact ⟨h1, h2, hscale_nn, h3, h4⟩

/-- **Museum `M-039` Diophantine Exponential Barrier Ratio
(`m039_ext_exp_barrier_ratio_lower_bound`)**:
For any `piVal > 314 / 100` and rational-step width `0 < h ≤ 317 / 10^33` (matching GUT-07's
certified continued-fraction floor `Q_min > 4.2785e30` giving `h ≤ 3.1672e-31`), the static
oscillation exponent obeys `π^2 / h > 3.11 * 10^31` strictly. -/
theorem m039_ext_exp_barrier_ratio_lower_bound {piVal h : ℝ}
    (hpi : (314 : ℝ) / 100 < piVal)
    (hh0 : 0 < h)
    (hh_ub : h ≤ (317 : ℝ) / 10 ^ 33) :
    (311 : ℝ) * 10 ^ 29 < piVal ^ 2 / h := by
  rw [lt_div_iff₀ hh0]
  have hpi_sq : ((314 : ℝ) / 100) ^ 2 < piVal ^ 2 := by nlinarith
  have hprod : (311 : ℝ) * 10 ^ 29 * h ≤ (311 : ℝ) * 10 ^ 29 * ((317 : ℝ) / 10 ^ 33) :=
    mul_le_mul_of_nonneg_left hh_ub (by positivity)
  have hnum : (311 : ℝ) * 10 ^ 29 * ((317 : ℝ) / 10 ^ 33) < ((314 : ℝ) / 100) ^ 2 := by norm_num
  linarith

end MuseumM039

/-! ## Section 4: Museum `M-040` — 4-Cube Exact Rational Zero-Mean & `k = 4096` Blowup Witness -/

section MuseumM040

/-- Single-coordinate bit-flip operator `x^(e)` on the Boolean cube `Fin k → Bool`. -/
def flipBit {k : ℕ} (x : Fin k → Bool) (e : Fin k) : Fin k → Bool :=
  fun j => if j = e then !(x j) else x j

private lemma flipBit_involutive {k : ℕ} (x : Fin k → Bool) (e : Fin k) :
    flipBit (flipBit x e) e = x := by
  funext j
  unfold flipBit
  by_cases h : j = e
  · simp only [h, ↓reduceIte, Bool.not_not]
  · simp only [h, ↓reduceIte]

/-- Exact Hamming weight on the 4-cube `{0, 1}^4`. -/
def m040Weight4 (x : Fin 4 → Bool) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
    (if x 2 then 1 else 0) + (if x 3 then 1 else 0)

/-- Monotone threshold tree `f(x) = 1{|x| ≥ 2}` on `{0, 1}^4`. -/
def m040Thresh4 (x : Fin 4 → Bool) : Bool :=
  decide (2 ≤ m040Weight4 x)

/-- Pivotal-coordinate predicate `e ∈ Piv(x)` for `m040Thresh4`. -/
def m040IsPiv4 (x : Fin 4 → Bool) (e : Fin 4) : Prop :=
  m040Thresh4 (flipBit x e) ≠ m040Thresh4 x

/-- Canonical weight-2 slice word `(1, 1, 0, 0) ∈ {0, 1}^4`. -/
def m040SliceWord : Fin 4 → Bool :=
  fun i => decide (i.1 < 2)

/-- **Museum `M-040` Exact All-Dimension Pivotal Edge Invariance
(`m040_ext_exact_edge_invariance_all_dims`)**:
For EVERY dimension `k`, EVERY Boolean function `f : (Fin k → Bool) → Bool`, EVERY state `x`, and
EVERY coordinate `e`, `e` is pivotal at `x^(e)` if and only if `e` is pivotal at `x` (explaining
the exact `0.00e+0` 4-cube 64-edge invariance residual). -/
theorem m040_ext_exact_edge_invariance_all_dims {k : ℕ}
    (f : (Fin k → Bool) → Bool) (x : Fin k → Bool) (e : Fin k) :
    (f (flipBit (flipBit x e) e) ≠ f (flipBit x e)) ↔ (f (flipBit x e) ≠ f x) := by
  rw [flipBit_involutive]
  exact ne_comm

/-- **Museum `M-040` Explicit 4-Cube Zero-Mean vs. Slice Drift Witness
(`m040_ext_four_cube_zero_mean_vs_slice_drift_witness`)**:
On the 4-cube threshold tree `f(x) = 1{|x| ≥ 2}` with exact rational parameters
`a = 17 / 100, b = 6 / 100`:
1. Every edge satisfies exact pivotal invariance (`m040IsPiv4 (flipBit x e) e ↔ m040IsPiv4 x e`);
2. On the weight-2 slice word `x0 = (1, 1, 0, 0)`, coordinates `0, 1` are pivotal while `2, 3` are
   non-pivotal, giving strictly positive slice drift `2 * ((17/100)/(6/100) - 1) = 11 / 3 > 0`;
3. Under the symmetric product measure `Q = Ber(6/100)^4`, total pivotal drift expectation is
   exact rational `0` (`4 * p_piv * E_Q[c_e] = 0`). -/
theorem m040_ext_four_cube_zero_mean_vs_slice_drift_witness :
    (∀ (x : Fin 4 → Bool) (e : Fin 4), m040IsPiv4 (flipBit x e) e ↔ m040IsPiv4 x e) ∧
    (m040IsPiv4 m040SliceWord 0 ∧ m040IsPiv4 m040SliceWord 1 ∧
      ¬ m040IsPiv4 m040SliceWord 2 ∧ ¬ m040IsPiv4 m040SliceWord 3) ∧
    (2 : ℝ) * (((17 : ℝ) / 100) / ((6 : ℝ) / 100) - 1) = 11 / 3 ∧
    (4 : ℝ) * (3 * ((6 : ℝ) / 100) * ((94 : ℝ) / 100) ^ 2) *
      (((6 : ℝ) / 100) * (((17 : ℝ) / 100) / ((6 : ℝ) / 100) - 1) +
        ((94 : ℝ) / 100) * (((83 : ℝ) / 100) / ((94 : ℝ) / 100) - 1)) = 0 := by
  have hedge : ∀ (x : Fin 4 → Bool) (e : Fin 4),
      m040IsPiv4 (flipBit x e) e ↔ m040IsPiv4 x e :=
    fun x e => m040_ext_exact_edge_invariance_all_dims m040Thresh4 x e
  have hbase : m040Thresh4 m040SliceWord = true := by decide
  have hf0 : m040Thresh4 (flipBit m040SliceWord 0) = false := by decide
  have hf1 : m040Thresh4 (flipBit m040SliceWord 1) = false := by decide
  have hf2 : m040Thresh4 (flipBit m040SliceWord 2) = true := by decide
  have hf3 : m040Thresh4 (flipBit m040SliceWord 3) = true := by decide
  have hp0 : m040IsPiv4 m040SliceWord 0 := by
    unfold m040IsPiv4
    rw [hf0, hbase]
    intro h
    cases h
  have hp1 : m040IsPiv4 m040SliceWord 1 := by
    unfold m040IsPiv4
    rw [hf1, hbase]
    intro h
    cases h
  have hp2 : ¬ m040IsPiv4 m040SliceWord 2 := by
    unfold m040IsPiv4
    rw [hf2, hbase]
    intro h
    exact h rfl
  have hp3 : ¬ m040IsPiv4 m040SliceWord 3 := by
    unfold m040IsPiv4
    rw [hf3, hbase]
    intro h
    exact h rfl
  exact ⟨hedge, ⟨hp0, hp1, hp2, hp3⟩, by norm_num, by norm_num⟩

private lemma r304_score_lower_bound {a b : ℝ}
    (hb0 : 0 < b) (ha_ge : (172407 : ℝ) / 10 ^ 6 ≤ a) (hb_le : b ≤ (62380 : ℝ) / 10 ^ 6) :
    (110027 : ℝ) / 62380 ≤ a / b - 1 := by
  have hmul_b : (172407 : ℝ) / 62380 * b ≤ (172407 : ℝ) / 10 ^ 6 := by linarith
  have hdiv : (172407 : ℝ) / 62380 ≤ a / b := (le_div_iff₀ hb0).mpr (by linarith)
  linarith

/-- **Museum `M-040` Certified `k = 4096` Blowup Witness (`> 3.68×`)
(`m040_ext_k4096_certified_blowup_exceeds_368_hundredths`)**:
At depth `k = 4096`, slice threshold `t = 256`, and certified R304-L2 crossover brackets from
`certificates/gut05_oc01_cert.json` (`a ≥ 0.172407`, `0 < b ≤ 0.062380`, `0 < kl ≤ 3.6601` nats),
the pivotal-set blowup ratio strictly exceeds `368 / 100` (certified value `3.68787498`). -/
theorem m040_ext_k4096_certified_blowup_exceeds_368_hundredths {a b kl : ℝ}
    (hb0 : 0 < b) (hkl0 : 0 < kl)
    (ha_ge : (172407 : ℝ) / 10 ^ 6 ≤ a)
    (hb_le : b ≤ (62380 : ℝ) / 10 ^ 6)
    (hkl_ub : kl ≤ (36601 : ℝ) / 10 ^ 4) :
    (368 : ℝ) / 100 < (256 * (a / b - 1)) / Real.sqrt (4096 * kl) := by
  have hscore := r304_score_lower_bound hb0 ha_ge hb_le
  have hden_pos : 0 < Real.sqrt (4096 * kl) := Real.sqrt_pos.mpr (by positivity)
  rw [lt_div_iff₀ hden_pos]
  have hsq_rt : (Real.sqrt (4096 * kl)) ^ 2 = 4096 * kl := Real.sq_sqrt (by positivity)
  have hsq_lhs :
      ((368 : ℝ) / 100 * Real.sqrt (4096 * kl)) ^ 2 =
        ((368 : ℝ) / 100) ^ 2 * (4096 * kl) := by
    rw [mul_pow, hsq_rt]
  have hkl_mul :
      ((368 : ℝ) / 100) ^ 2 * (4096 * kl) ≤
        ((368 : ℝ) / 100) ^ 2 * (4096 * ((36601 : ℝ) / 10 ^ 4)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hnum :
      ((368 : ℝ) / 100) ^ 2 * (4096 * ((36601 : ℝ) / 10 ^ 4)) <
        (256 * ((110027 : ℝ) / 62380)) ^ 2 := by norm_num
  have hsq_lt :
      ((368 : ℝ) / 100 * Real.sqrt (4096 * kl)) ^ 2 <
        (256 * ((110027 : ℝ) / 62380)) ^ 2 := by linarith
  have hlt_const :
      (368 : ℝ) / 100 * Real.sqrt (4096 * kl) < 256 * ((110027 : ℝ) / 62380) := by
    have hdiff :
        (256 * ((110027 : ℝ) / 62380) - (368 : ℝ) / 100 * Real.sqrt (4096 * kl)) *
          (256 * ((110027 : ℝ) / 62380) + (368 : ℝ) / 100 * Real.sqrt (4096 * kl)) =
          (256 * ((110027 : ℝ) / 62380)) ^ 2 -
            ((368 : ℝ) / 100 * Real.sqrt (4096 * kl)) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg (4096 * kl)]
  linarith

/-- **Museum `M-040` Self-Contained First-Principles `k = 4096` Blowup (`> 3.39×`)
(`m040_ext_k4096_self_contained_log_bound_witness`)**:
Without any numerical `kl` input, derives `Real.log 2 < 72 / 100` and `Real.log 4096 < 864 / 100`
from first principles (`Real.log_le_sub_one_of_pos`), proving that ANY slice distribution obeying
the mode Stirling envelope `0 < kl ≤ (1 / 2) * Real.log 4096` strictly breaks `339 / 100` at
`k = 4096, t = 256`. -/
theorem m040_ext_k4096_self_contained_log_bound_witness {a b kl : ℝ}
    (hb0 : 0 < b) (hkl0 : 0 < kl)
    (ha_ge : (172407 : ℝ) / 10 ^ 6 ≤ a)
    (hb_le : b ≤ (62380 : ℝ) / 10 ^ 6)
    (hkl_stirling : kl ≤ (1 / 2 : ℝ) * Real.log (4096 : ℝ)) :
    Real.log 2 < (72 : ℝ) / 100 ∧
    Real.log (4096 : ℝ) < (864 : ℝ) / 100 ∧
    (339 : ℝ) / 100 < (256 * (a / b - 1)) / Real.sqrt (4096 * kl) := by
  have hpow_gt : (2 : ℝ) < ((1072 : ℝ) / 1000) ^ (10 : ℕ) := by norm_num
  have hlog_lt : Real.log 2 < Real.log (((1072 : ℝ) / 1000) ^ (10 : ℕ)) :=
    Real.log_lt_log (by norm_num) hpow_gt
  rw [Real.log_pow] at hlog_lt
  have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
  rw [h10] at hlog_lt
  have hlog_step : Real.log ((1072 : ℝ) / 1000) ≤ (1072 : ℝ) / 1000 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have hlog2 : Real.log 2 < (72 : ℝ) / 100 := by linarith
  have h4096_eq : (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
  have hlog4096_eq : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
    rw [h4096_eq, Real.log_pow]
    have h12 : ((12 : ℕ) : ℝ) = 12 := by norm_num
    rw [h12]
  have hlog4096 : Real.log (4096 : ℝ) < (864 : ℝ) / 100 := by linarith
  have hkl_lt : kl < (432 : ℝ) / 100 := by linarith
  have hscore := r304_score_lower_bound hb0 ha_ge hb_le
  have hden_pos : 0 < Real.sqrt (4096 * kl) := Real.sqrt_pos.mpr (by positivity)
  have hsq_rt : (Real.sqrt (4096 * kl)) ^ 2 = 4096 * kl := Real.sq_sqrt (by positivity)
  have hsq_lhs :
      ((339 : ℝ) / 100 * Real.sqrt (4096 * kl)) ^ 2 =
        ((339 : ℝ) / 100) ^ 2 * (4096 * kl) := by
    rw [mul_pow, hsq_rt]
  have hkl_mul :
      ((339 : ℝ) / 100) ^ 2 * (4096 * kl) <
        ((339 : ℝ) / 100) ^ 2 * (4096 * ((432 : ℝ) / 100)) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hnum :
      ((339 : ℝ) / 100) ^ 2 * (4096 * ((432 : ℝ) / 100)) <
        (256 * ((110027 : ℝ) / 62380)) ^ 2 := by norm_num
  have hsq_lt :
      ((339 : ℝ) / 100 * Real.sqrt (4096 * kl)) ^ 2 <
        (256 * ((110027 : ℝ) / 62380)) ^ 2 := by linarith
  have hlt_const :
      (339 : ℝ) / 100 * Real.sqrt (4096 * kl) < 256 * ((110027 : ℝ) / 62380) := by
    have hdiff :
        (256 * ((110027 : ℝ) / 62380) - (339 : ℝ) / 100 * Real.sqrt (4096 * kl)) *
          (256 * ((110027 : ℝ) / 62380) + (339 : ℝ) / 100 * Real.sqrt (4096 * kl)) =
          (256 * ((110027 : ℝ) / 62380)) ^ 2 -
            ((339 : ℝ) / 100 * Real.sqrt (4096 * kl)) ^ 2 := by ring
    nlinarith [Real.sqrt_nonneg (4096 * kl)]
  have hratio : (339 : ℝ) / 100 < (256 * (a / b - 1)) / Real.sqrt (4096 * kl) := by
    rw [lt_div_iff₀ hden_pos]
    linarith
  exact ⟨hlog2, hlog4096, hratio⟩

end MuseumM040

end EMFFUnified.MuseumCounterexamplesExt
