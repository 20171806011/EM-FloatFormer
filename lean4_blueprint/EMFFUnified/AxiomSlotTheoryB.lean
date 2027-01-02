/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Pluggable Theory B Interface (`EMFFUnified/AxiomSlotTheoryB.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-06
(`board/lemmas/L06_axiom_slot_theory_b.md`, `board/lemmas/LEMMA_axiom_slot_theory_b.md`),
GUT-04 (`CRIT-04-07` α-Lipschitz bridge closure), and GUT-20 Tension T-03:
- **Zero Custom `axiom` Declarations**: Pending external Theory B final-manuscript constants are
  encapsulated exclusively inside `structure AxiomSlotTheoryB` (`abbrev AxiomSlot_TheoryB`),
  passed as an explicit theorem hypothesis `(slot : AxiomSlotTheoryB)`.
- **Minimal 3-Axiom Compression (`A1`–`A3`)**: All pole divergence (`D1`), converse pole-to-power
  duality (`D2`), and Theorem XT-2 greedy deficit transfers (`D3`) are proved unconditionally as
  derived theorems from the 3 atomic fields (`ax1_ratio_and_envelope`,
  `ax2_subcritical_linear_and_rare_atom`, `ax3_critical_power_envelope`).
- **Provable Consistency / Non-Vacuity**: Instantiated via a concrete zero-`sorry` witness
  `theoryB1780_verified_fragment` from verified `THEORY_B_1780_DIGEST.md`, paired with
  `TheoryB1780VerifiedConstants`, the decoupled Law I–IV tie-margin guard `B08TieMarginGuard`,
  and the §101 rare-history compatibility guard `residualHistoryTC`.

All information quantities are strictly in **nats** (`Real.log`). Zero `sorry`, zero `admit`,
zero `native_decide`, zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.TheoryB

/-! ## Section 1: Minimal 3-Axiom Pluggable Interface (`AxiomSlotTheoryB`) -/

/-- Minimal 3-atomic-axiom pluggable Law IV interface (`abbrev AxiomSlot_TheoryB`).
NEVER declared as a Lean `axiom`; passed explicitly as a hypothesis parameter so downstream
theorems depending on pending final Theory B constants remain `CONDITIONAL_ON_THEORY_B` while
unconditional `Theory B-1780` fragments remain cleanly separated. All information quantities are
strictly in **nats** (`Real.log`). -/
structure AxiomSlotTheoryB where
  /-- Target alphabet cardinality `m ≥ 2`. -/
  m : ℕ
  /-- Number of candidate observable columns `n_col`. -/
  nCol : ℕ
  /-- Adaptive greedy query budget `k_read`. -/
  kRead : ℕ
  /-- Smallest strictly positive prior atom `q_min = p_1`. -/
  qMin : ℝ
  /-- Target Shannon entropy `H_0 = H(p_prior)` in **nats**. -/
  hEntropy : ℝ
  /-- Row-ratio bound `L_rat ≥ 1`. -/
  lRat : ℝ
  /-- Log row-ratio cap `B_log = ln L_rat` in **nats**. -/
  bLog : ℝ
  /-- Two-sided (`true`) vs. one-sided (`false`) row-ratio cap convention. -/
  isTwoSided : Bool
  /-- Non-trivial target size `m ≥ 2`. -/
  hm : 2 ≤ m
  /-- Positive read budget `1 ≤ k_read`. -/
  hk_pos : 1 ≤ kRead
  /-- Read budget bounded by candidate columns `k_read ≤ n_col`. -/
  hk_le_n : kRead ≤ nCol
  /-- Strict positivity of smallest prior atom `q_min > 0`. -/
  hqMin_pos : 0 < qMin
  /-- Upper bound `q_min ≤ 1 / m`. -/
  hqMin_le : qMin ≤ 1 / (m : ℝ)
  /-- Positive target entropy `H_0 > 0` (nats). -/
  hEntropy_pos : 0 < hEntropy
  /-- Target entropy upper bound `H_0 ≤ ln m` (nats). -/
  hEntropy_le : hEntropy ≤ Real.log (m : ℝ)
  /-- Row-ratio lower bound `L_rat ≥ 1`. -/
  hlRat_ge_one : 1 ≤ lRat
  /-- Exact identity `B_log = ln L_rat` (nats). -/
  hbLog_eq : bLog = Real.log lRat
  /-- Discrete independent worst-case greedy ratio `R_greedy` (adversarial ties). -/
  rGreedy : ℝ
  /-- Measure-theoretic critical greedy ratio `R_c` (adversarial ties). -/
  rCrit : ℝ
  /-- Linear total-correlation error coefficient `b_lin(α)` (`nats/nat`). -/
  bLin : ℝ → ℝ
  /-- Small-information linear coefficient `b_small(α)` allowing rare atoms. -/
  bSmall : ℝ → ℝ
  /-- Ordinary second-order coefficient `b_2(α)` around strictly positive product table. -/
  b2 : ℝ → ℝ
  /-- Budgeted absolute greedy deficit curve `E_α(δ)` in **nats** (adversarial ties). -/
  eAlpha : ℝ → ℝ → ℝ
  /-- Critical power-law validity radius `δ_crit > 0` (nats). -/
  deltaCrit : ℝ
  /-- Critical lower `√δ` constant `c_{sqrt,lo} ≥ 0`. -/
  cSqrtLower : ℝ
  /-- Critical upper power-law constant `C_{crit,up} ≥ 0`. -/
  cCritUpper : ℝ
  /-- Critical upper power-law exponent `γ_{crit,up} ∈ (0, 1/2]`. -/
  gammaCritUpper : ℝ
  /-- **Atomic Axiom A1 (`ax1_ratio_and_envelope`)**:
  Multiplier ordering `k_read / n_col ≤ R_c ≤ R_greedy ≤ 1`, bounds `0 ≤ E_α(δ) ≤ α H_0`,
  monotonicity in `δ`, zero deficit at `δ = 0` for `α ≤ R_c`, `α`-monotonicity & `H_0`-Lipschitz
  shift bridge `E_{α₁}(δ) ≤ E_{α₂}(δ) ≤ E_{α₁}(δ) + (α₂ - α₁) H_0` (`CRIT-04-07`), and exact
  low-multiplier identity `E_α(δ) = α min(δ, H_0)` for `0 ≤ α ≤ k_read / n_col`
  (`Theory B-1780` Thm 1 & Thm 3). -/
  ax1_ratio_and_envelope :
    ((kRead : ℝ) / (nCol : ℝ) ≤ rCrit ∧ rCrit ≤ rGreedy ∧ rGreedy ≤ 1) ∧
    (∀ α δ, 0 ≤ α → α ≤ 1 → 0 ≤ δ → 0 ≤ eAlpha α δ ∧ eAlpha α δ ≤ α * hEntropy) ∧
    (∀ α δ₁ δ₂, 0 ≤ α → α ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ δ₂ → eAlpha α δ₁ ≤ eAlpha α δ₂) ∧
    (∀ α, 0 ≤ α → α ≤ rCrit → eAlpha α 0 = 0) ∧
    (∀ α₁ α₂ δ, 0 ≤ α₁ → α₁ ≤ α₂ → α₂ ≤ 1 → 0 ≤ δ →
      eAlpha α₁ δ ≤ eAlpha α₂ δ ∧ eAlpha α₂ δ ≤ eAlpha α₁ δ + (α₂ - α₁) * hEntropy) ∧
    (∀ α δ, 0 ≤ α → α ≤ (kRead : ℝ) / (nCol : ℝ) → 0 ≤ δ →
      eAlpha α δ = α * min δ hEntropy)
  /-- **Atomic Axiom A2 (`ax2_subcritical_linear_and_rare_atom`)**:
  Subcritical linear TC bound `E_α(δ) ≤ b_lin(α) δ` for `α ∈ [0, R_c)`, rare-atom ordering
  `0 ≤ b_2(α) ≤ b_small(α) ≤ b_lin(α)`, and exact low-multiplier slope `b_lin(α) = α`. -/
  ax2_subcritical_linear_and_rare_atom :
    (∀ α δ, 0 ≤ α → α < rCrit → 0 ≤ δ → eAlpha α δ ≤ bLin α * δ) ∧
    (∀ α, 0 ≤ α → α < rCrit → 0 ≤ b2 α ∧ b2 α ≤ bSmall α ∧ bSmall α ≤ bLin α) ∧
    (∀ α, 0 ≤ α → α ≤ (kRead : ℝ) / (nCol : ℝ) → bLin α = α)
  /-- **Atomic Axiom A3 (`ax3_critical_power_envelope`)**:
  Two-sided critical power-law envelope `c_{sqrt,lo} √δ ≤ E_{R_c}(δ) ≤ C_{crit,up} δ^{γ}`
  for `0 < δ ≤ δ_crit`. -/
  ax3_critical_power_envelope :
    0 < deltaCrit ∧ 0 ≤ cSqrtLower ∧ 0 ≤ cCritUpper ∧
    0 < gammaCritUpper ∧ gammaCritUpper ≤ 1 / 2 ∧
    (∀ δ, 0 < δ → δ ≤ deltaCrit →
      cSqrtLower * Real.sqrt δ ≤ eAlpha rCrit δ ∧
      eAlpha rCrit δ ≤ cCritUpper * δ ^ gammaCritUpper)

/-- Canonical prose-aligned alias `AxiomSlot_TheoryB`. -/
abbrev AxiomSlot_TheoryB := AxiomSlotTheoryB

/-! ## Section 2: Companion Guards (`B08TieMarginGuard` & `residualHistoryTC`) -/

/-- Decoupled Bridge B-08 tie-margin guard for Law I (`U(1) → C_M`) coupled with Law IV greedy
selection. Kept outside `AxiomSlotTheoryB` so pure Law IV remains independent of `U(1)`. -/
structure B08TieMarginGuard where
  /-- Cyclic subgroup discretization order `M ≥ 1`. -/
  mHaar : ℕ
  /-- Periodic `C^{1,1}_{2π}` phase-orbit MI curvature `L_{θ,2} ≥ 0`. -/
  lTheta2 : ℝ
  /-- Strict minimum greedy tie-separation margin `γ_{tie}^{min}`. -/
  gammaTieMin : ℝ
  /-- Positive discretization order `M ≥ 1`. -/
  hmHaar_pos : 1 ≤ mHaar
  /-- Nonnegative phase curvature `L_{θ,2} ≥ 0`. -/
  hlTheta2_nonneg : 0 ≤ lTheta2
  /-- Sharp B-08 tie-stability condition `(π^2 / (4 M^2)) L_{θ,2} < γ_{tie}^{min}`. -/
  hmargin_gt : (Real.pi ^ 2 / (4 * (mHaar : ℝ) ^ 2)) * lTheta2 < gammaTieMin

/-- **Bridge B-08 Margin Preservation Lemma (`b08_tie_margin_blocks_haar_flip`)**:
Under `B08TieMarginGuard`, any two competing candidate columns whose true conditional MIs are
separated by at least `γ_{tie}^{min}` retain their strict ordering after `C_M` Haar
discretization with per-column perturbation `≤ (π^2 / (8 M^2)) L_{θ,2}`. -/
theorem b08_tie_margin_blocks_haar_flip (g : B08TieMarginGuard)
    (miBest miAlt miBestHat miAltHat : ℝ)
    (hsep : g.gammaTieMin ≤ miBest - miAlt)
    (hbest : |miBestHat - miBest| ≤ (Real.pi ^ 2 / (8 * (g.mHaar : ℝ) ^ 2)) * g.lTheta2)
    (halt : |miAltHat - miAlt| ≤ (Real.pi ^ 2 / (8 * (g.mHaar : ℝ) ^ 2)) * g.lTheta2) :
    miAltHat < miBestHat := by
  have h1 : miBest - (Real.pi ^ 2 / (8 * (g.mHaar : ℝ) ^ 2)) * g.lTheta2 ≤ miBestHat := by
    linarith [(abs_le.mp hbest).1]
  have h2 : miAltHat ≤ miAlt + (Real.pi ^ 2 / (8 * (g.mHaar : ℝ) ^ 2)) * g.lTheta2 := by
    linarith [(abs_le.mp halt).2]
  have h2eps :
      2 * ((Real.pi ^ 2 / (8 * (g.mHaar : ℝ) ^ 2)) * g.lTheta2) =
        (Real.pi ^ 2 / (4 * (g.mHaar : ℝ) ^ 2)) * g.lTheta2 := by
    ring
  linarith [g.hmargin_gt]

/-- Rare-history conditional TC compatibility formula (`Theory B-1780 §101`):
`δ_h = (δ_0 - C_0(v)) / v`. Never substitute root `δ_0` for `δ_h` on rare histories! -/
noncomputable def residualHistoryTC (delta0 c0v v : ℝ) : ℝ :=
  (delta0 - c0v) / v

/-- Rare-history amplification and incompatibility theorem (`§101`):
1. On a rare history `0 < v < 1` with `C_0(v) = 0` and `δ_0 > 0`, `δ_h > δ_0`;
2. Whenever off-history divergence exceeds root budget (`C_0(v) > δ_0`) with `v > 0`,
   `δ_h < 0` certifies marginal incompatibility. -/
theorem residualHistoryTC_guards (delta0 c0v v : ℝ) (hv : 0 < v) :
    (0 < delta0 → c0v = 0 → v < 1 → delta0 < residualHistoryTC delta0 c0v v) ∧
    (delta0 < c0v → residualHistoryTC delta0 c0v v < 0) := by
  refine ⟨?_, ?_⟩
  · intro hdel hc0 hv1
    unfold residualHistoryTC
    rw [hc0, sub_zero, lt_div_iff₀ hv]
    nlinarith
  · intro hinc
    unfold residualHistoryTC
    exact div_neg_of_neg_of_pos (sub_neg.mpr hinc) hv

/-! ## Section 3: Verified `Theory B-1780` Constants & Concrete Non-Empty Witness -/

/-- Exact verified quantitative constants from `THEORY_B_1780_DIGEST.md` and
`certificates/check_gut06_b08_tie_margin.py` (unconditional verified tier, NOT pending). -/
structure TheoryB1780VerifiedConstants where
  /-- Exact extra-one-column gap `D_2 = Γ_2 = 1 / 2`. -/
  d2 : ℝ
  /-- Exact extra-one-column gap `D_3 = Γ_3 = 1 / 3`. -/
  d3 : ℝ
  /-- Verified ordinary second-order equality threshold `k_read ≥ 46` (`Thm 370`). -/
  k46Threshold : ℕ
  /-- `§11` exact 128-atom witness coefficients `(k/n = 2/3, O = 7/2, δ_0 = 1/2, G = 2)` in `ln 2`. -/
  sec11OOpt : ℝ
  /-- `§11` exact TC slack coefficient `1 / 2` (units of `ln 2`). -/
  sec11Delta0 : ℝ
  /-- `§11` exact greedy gain coefficient `2` (units of `ln 2`). -/
  sec11GGreedy : ℝ
  /-- `§55` rare-atom separation witness `b_2 = 9/8 < 27/16`. -/
  sec55B2 : ℝ
  /-- `§55` rare-atom lower certificate `27/16 < b_small`. -/
  sec55BSmallFloor : ℝ
  /-- Exact value `D_2 = 1 / 2`. -/
  hd2 : d2 = 1 / 2
  /-- Exact value `D_3 = 1 / 3`. -/
  hd3 : d3 = 1 / 3
  /-- Exact threshold `k46Threshold = 46`. -/
  hk46 : k46Threshold = 46
  /-- Exact `§11` tightness equality `G = (2/3)(O - δ_0)`. -/
  hsec11 : sec11GGreedy = (2 / 3 : ℝ) * (sec11OOpt - sec11Delta0)
  /-- Exact `§55` strict separation `b_2 < 27/16`. -/
  hsec55 : sec55B2 < sec55BSmallFloor

/-- Concrete verified `Theory B-1780` constant record. -/
noncomputable def theoryB1780VerifiedConstants : TheoryB1780VerifiedConstants where
  d2 := 1 / 2
  d3 := 1 / 3
  k46Threshold := 46
  sec11OOpt := 7 / 2
  sec11Delta0 := 1 / 2
  sec11GGreedy := 2
  sec55B2 := 9 / 8
  sec55BSmallFloor := 27 / 16
  hd2 := rfl
  hd3 := rfl
  hk46 := rfl
  hsec11 := by norm_num
  hsec55 := by norm_num

/-- **Consistency & Non-Vacuity Witness (`theoryB1780_verified_fragment`)**:
Constructive, zero-`sorry`, zero-axiom inhabitant of `AxiomSlotTheoryB` realized by the
unconditionally proved `Theory B-1780` universal-column-bound fragment (`m = 2, nCol = 3,
kRead = 2, qMin = 1/2, hEntropy = ln 2, lRat = 1, rCrit = rGreedy = 2/3`). -/
noncomputable def theoryB1780_verified_fragment : AxiomSlotTheoryB where
  m := 2
  nCol := 3
  kRead := 2
  qMin := 1 / 2
  hEntropy := Real.log 2
  lRat := 1
  bLog := 0
  isTwoSided := true
  hm := le_refl 2
  hk_pos := by omega
  hk_le_n := by omega
  hqMin_pos := by norm_num
  hqMin_le := by norm_num
  hEntropy_pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  hEntropy_le := by simp only [Nat.cast_ofNat, le_refl]
  hlRat_ge_one := le_refl 1
  hbLog_eq := Real.log_one.symm
  rGreedy := 2 / 3
  rCrit := 2 / 3
  bLin := fun α => α
  bSmall := fun α => α
  b2 := fun α => α
  eAlpha := fun α δ => α * min δ (Real.log 2)
  deltaCrit := Real.log 2
  cSqrtLower := 0
  cCritUpper := (2 / 3 : ℝ) * Real.sqrt (Real.log 2)
  gammaCritUpper := 1 / 2
  ax1_ratio_and_envelope := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num
    · intro α δ hα0 _hα1 hδ0
      refine ⟨mul_nonneg hα0 (le_min hδ0 hln2.le), ?_⟩
      exact mul_le_mul_of_nonneg_left (min_le_right δ (Real.log 2)) hα0
    · intro α δ₁ δ₂ hα0 _hα1 _hδ₁ h12
      have hmin : min δ₁ (Real.log 2) ≤ min δ₂ (Real.log 2) :=
        le_min (le_trans (min_le_left δ₁ (Real.log 2)) h12) (min_le_right δ₁ (Real.log 2))
      exact mul_le_mul_of_nonneg_left hmin hα0
    · intro α _hα0 _hαR
      rw [min_eq_left hln2.le, mul_zero]
    · intro α₁ α₂ δ _hα₁ h12 _hα₂ hδ0
      have hmin_nn : 0 ≤ min δ (Real.log 2) := le_min hδ0 hln2.le
      have hmin : min δ (Real.log 2) ≤ Real.log 2 := min_le_right δ (Real.log 2)
      have hdiff : 0 ≤ α₂ - α₁ := sub_nonneg.mpr h12
      exact ⟨mul_le_mul_of_nonneg_right h12 hmin_nn, by nlinarith⟩
    · intro α δ _hα0 _hαk _hδ0
      rfl
  ax2_subcritical_linear_and_rare_atom := by
    refine ⟨?_, ?_, ?_⟩
    · intro α δ hα0 _hαR _hδ0
      exact mul_le_mul_of_nonneg_left (min_le_left δ (Real.log 2)) hα0
    · intro α hα0 _hαR
      exact ⟨hα0, le_refl α, le_refl α⟩
    · intro α _hα0 _hαk
      rfl
  ax3_critical_power_envelope := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    refine ⟨hln2, le_refl 0, by positivity, by norm_num, le_refl _, ?_⟩
    intro δ hδ0 hδle
    refine ⟨?_, ?_⟩
    · rw [zero_mul]
      exact mul_nonneg (by norm_num) (le_min hδ0.le hln2.le)
    · rw [min_eq_left hδle]
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt δ ≤ Real.sqrt (Real.log 2) := Real.sqrt_le_sqrt hδle
      have hmul : Real.sqrt δ * Real.sqrt δ ≤ Real.sqrt (Real.log 2) * Real.sqrt δ :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg δ)
      rw [Real.mul_self_sqrt hδ0.le] at hmul
      have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
      calc
        (2 / 3 : ℝ) * δ ≤ (2 / 3 : ℝ) * (Real.sqrt (Real.log 2) * Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left hmul h23
        _ = (2 / 3 : ℝ) * Real.sqrt (Real.log 2) * Real.sqrt δ := by ring

/-- Concrete non-vacuity check: `theoryB1780_verified_fragment` certifies `rCrit = 2/3` and
`theoryB1780VerifiedConstants` certifies `D_2 = 1/2, D_3 = 1/3, k46 = 46`. -/
theorem theoryB1780_fragment_nonvacuous :
    theoryB1780_verified_fragment.rCrit = 2 / 3 ∧
    theoryB1780VerifiedConstants.d2 = 1 / 2 ∧
    theoryB1780VerifiedConstants.d3 = 1 / 3 ∧
    theoryB1780VerifiedConstants.k46Threshold = 46 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 4: Derived Theorems D1–D3 (Zero Extra Axioms Required!) -/

/-- Helper: `0 < slot.rCrit` and `slot.rCrit ≤ 1` for every `AxiomSlotTheoryB`. -/
lemma rCrit_pos_and_le_one (slot : AxiomSlotTheoryB) :
    0 < slot.rCrit ∧ slot.rCrit ≤ 1 := by
  have hk_nat : 0 < slot.kRead := by have := slot.hk_pos; omega
  have hn_nat : 0 < slot.nCol := by have := slot.hk_pos; have := slot.hk_le_n; omega
  have hk_pos : (0 : ℝ) < (slot.kRead : ℝ) := Nat.cast_pos.mpr hk_nat
  have hn_pos : (0 : ℝ) < (slot.nCol : ℝ) := Nat.cast_pos.mpr hn_nat
  have hfrac_pos : 0 < (slot.kRead : ℝ) / (slot.nCol : ℝ) := div_pos hk_pos hn_pos
  have h1 := slot.ax1_ratio_and_envelope.1
  exact ⟨lt_of_lt_of_le hfrac_pos h1.1, le_trans h1.2.1 h1.2.2⟩

/-- **Derived Theorem D1 (`theoryB_d1_pole_divergence`)**:
Automatic left-pole divergence from `A1 + A2 + A3` alone (zero extra axioms):
whenever `0 < slot.cSqrtLower`, `0 ≤ α < slot.rCrit`, and
`slot.rCrit - α ≤ slot.cSqrtLower * √slot.deltaCrit / (2 * slot.hEntropy)`,
we have `slot.cSqrtLower ^ 2 / (4 * slot.hEntropy * (slot.rCrit - α)) ≤ slot.bLin α`. -/
theorem theoryB_d1_pole_divergence (slot : AxiomSlotTheoryB) (α : ℝ)
    (hα0 : 0 ≤ α) (hαlt : α < slot.rCrit)
    (hc_pos : 0 < slot.cSqrtLower)
    (hsmall : slot.rCrit - α ≤
      slot.cSqrtLower * Real.sqrt slot.deltaCrit / (2 * slot.hEntropy)) :
    slot.cSqrtLower ^ 2 / (4 * slot.hEntropy * (slot.rCrit - α)) ≤ slot.bLin α := by
  set Δ : ℝ := slot.rCrit - α
  set H : ℝ := slot.hEntropy
  set c : ℝ := slot.cSqrtLower
  have hΔ : 0 < Δ := sub_pos.mpr hαlt
  have hH : 0 < H := slot.hEntropy_pos
  have hδcrit : 0 < slot.deltaCrit := slot.ax3_critical_power_envelope.1
  set s : ℝ := 2 * Δ * H / c
  have hs_pos : 0 < s := by positivity
  set δ : ℝ := s ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hs_pos
  have hs_le : s ≤ Real.sqrt slot.deltaCrit := by
    have hmul : 2 * Δ * H ≤ c * Real.sqrt slot.deltaCrit := by
      have h2H : 0 < 2 * H := by positivity
      have h1 := (le_div_iff₀ h2H).mp hsmall
      have h2 : Δ * (2 * H) = 2 * Δ * H := by ring
      linarith
    exact (div_le_iff₀ hc_pos).mpr (by rw [mul_comm (Real.sqrt slot.deltaCrit) c]; exact hmul)
  have hδ_le : δ ≤ slot.deltaCrit := by
    have hsq : s ^ 2 ≤ (Real.sqrt slot.deltaCrit) ^ 2 := by nlinarith [hs_pos, hs_le]
    rwa [Real.sq_sqrt hδcrit.le] at hsq
  have hsqrt_δ : Real.sqrt δ = s := Real.sqrt_sq hs_pos.le
  have hax3 := (slot.ax3_critical_power_envelope.2.2.2.2.2 δ hδ_pos hδ_le).1
  rw [hsqrt_δ] at hax3
  have hcs : c * s = 2 * Δ * H := by
    dsimp only [s]
    exact mul_div_cancel₀ (2 * Δ * H) hc_pos.ne'
  rw [hcs] at hax3
  have hR_le_one : slot.rCrit ≤ 1 := (rCrit_pos_and_le_one slot).2
  have hshift := (slot.ax1_ratio_and_envelope.2.2.2.2.1 α slot.rCrit δ hα0 hαlt.le hR_le_one hδ_pos.le).2
  change slot.eAlpha slot.rCrit δ ≤ slot.eAlpha α δ + Δ * H at hshift
  have hax2 := slot.ax2_subcritical_linear_and_rare_atom.1 α δ hα0 hαlt hδ_pos.le
  have hΔH_le : Δ * H ≤ slot.bLin α * δ := by
    have : 2 * Δ * H ≤ slot.bLin α * δ + Δ * H := le_trans hax3 (le_trans hshift (by linarith))
    linarith
  have h4HΔ : 0 < 4 * H * Δ := by positivity
  rw [div_le_iff₀ h4HΔ]
  have hid : δ * c ^ 2 = (4 * H * Δ) * (Δ * H) := by
    dsimp only [δ, s]
    field_simp [hc_pos.ne'] <;> ring
  have hmul_c2 : (Δ * H) * c ^ 2 ≤ (slot.bLin α * (4 * H * Δ)) * (Δ * H) := by
    have h1 := mul_le_mul_of_nonneg_right hΔH_le (sq_nonneg c)
    calc
      (Δ * H) * c ^ 2 ≤ (slot.bLin α * δ) * c ^ 2 := h1
      _ = slot.bLin α * (δ * c ^ 2) := by ring
      _ = slot.bLin α * ((4 * H * Δ) * (Δ * H)) := by rw [hid]
      _ = (slot.bLin α * (4 * H * Δ)) * (Δ * H) := by ring
  have hΔH_pos : 0 < Δ * H := mul_pos hΔ hH
  rw [mul_comm (Δ * H) (c ^ 2)] at hmul_c2
  exact le_of_mul_le_mul_right hmul_c2 hΔH_pos

/-- **Derived Theorem D2 (`theoryB_d2_simple_pole_to_sqrt_upper`)**:
Converse Legendre-Fenchel pole-to-power upper duality (`p = 1` simple pole):
if a final Theory B certificate establishes `b_lin(α) ≤ cPole / (R_c - α)` on `[0, R_c)` for
some `cPole > 0`, then `E_{R_c}(δ) ≤ 2 * √(H_0 * cPole * δ)` holds unconditionally for ALL `δ ≥ 0`. -/
theorem theoryB_d2_simple_pole_to_sqrt_upper (slot : AxiomSlotTheoryB) (cPole : ℝ)
    (hcPole : 0 < cPole)
    (hpole : ∀ α, 0 ≤ α → α < slot.rCrit → slot.bLin α ≤ cPole / (slot.rCrit - α))
    (δ : ℝ) (hδ : 0 ≤ δ) :
    slot.eAlpha slot.rCrit δ ≤ 2 * Real.sqrt (slot.hEntropy * cPole * δ) := by
  set H : ℝ := slot.hEntropy
  set R : ℝ := slot.rCrit
  have hH : 0 < H := slot.hEntropy_pos
  have hR_pos : 0 < R := (rCrit_pos_and_le_one slot).1
  have hR_le : R ≤ 1 := (rCrit_pos_and_le_one slot).2
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · have hz : slot.eAlpha R 0 = 0 := slot.ax1_ratio_and_envelope.2.2.2.1 R hR_pos.le (le_refl R)
    rw [hz]
    positivity
  · set S : ℝ := Real.sqrt (H * cPole * δ)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
    rcases lt_or_ge (cPole * δ) (R ^ 2 * H) with hlt | hge
    · set x : ℝ := Real.sqrt (cPole * δ / H)
      have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
      have hx_lt_R : x < R := by
        have hsq : cPole * δ / H < R ^ 2 := (div_lt_iff₀ hH).mpr hlt
        have h1 : Real.sqrt (cPole * δ / H) < Real.sqrt (R ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
        rwa [Real.sqrt_sq hR_pos.le] at h1
      set α : ℝ := R - x
      have hα0 : 0 ≤ α := sub_nonneg.mpr hx_lt_R.le
      have hαlt : α < R := sub_lt_self R hx_pos
      have hshift := (slot.ax1_ratio_and_envelope.2.2.2.2.1 α R δ hα0 hαlt.le hR_le hδ_pos.le).2
      change slot.eAlpha R δ ≤ slot.eAlpha α δ + (R - α) * H at hshift
      have hax2 := slot.ax2_subcritical_linear_and_rare_atom.1 α δ hα0 hαlt hδ_pos.le
      have hsub : R - α = x := by dsimp only [α]; ring
      have hpα : slot.bLin α ≤ cPole / x := by
        have h1 := hpole α hα0 hαlt
        rwa [hsub] at h1
      have hterm1 : slot.bLin α * δ ≤ (cPole / x) * δ :=
        mul_le_mul_of_nonneg_right hpα hδ_pos.le
      have hxH_eq : x * H = S := by
        have hsq_eq : (x * H) ^ 2 = S ^ 2 := by
          have hx2 : x ^ 2 = cPole * δ / H := Real.sq_sqrt (by positivity)
          have hS2 : S ^ 2 = H * cPole * δ := Real.sq_sqrt (by positivity)
          calc
            (x * H) ^ 2 = x ^ 2 * H ^ 2 := by ring
            _ = (cPole * δ / H) * H ^ 2 := by rw [hx2]
            _ = H * cPole * δ := by field_simp [hH.ne']
            _ = S ^ 2 := hS2.symm
        have h1 := congr_arg Real.sqrt hsq_eq
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hS_pos.le] at h1
      have hdiv_eq : (cPole / x) * δ = S := by
        have hx2 : x ^ 2 = cPole * δ / H := Real.sq_sqrt (by positivity)
        have hmulx : ((cPole / x) * δ) * x = S * x := by
          calc
            ((cPole / x) * δ) * x = cPole * δ := by field_simp [hx_pos.ne']
            _ = (cPole * δ / H) * H := (div_mul_cancel₀ (cPole * δ) hH.ne').symm
            _ = x ^ 2 * H := by rw [hx2]
            _ = (x * H) * x := by ring
            _ = S * x := by rw [hxH_eq]
        exact mul_right_cancel₀ hx_pos.ne' hmulx
      have htot : slot.eAlpha R δ ≤ (cPole / x) * δ + x * H := by
        rw [hsub] at hshift
        linarith
      linarith
    · have hub := (slot.ax1_ratio_and_envelope.2.1 R δ hR_pos.le hR_le hδ_pos.le).2
      change slot.eAlpha R δ ≤ R * H at hub
      have hsq : (R * H) ^ 2 ≤ H * cPole * δ := by
        calc
          (R * H) ^ 2 = (R ^ 2 * H) * H := by ring
          _ ≤ (cPole * δ) * H := mul_le_mul_of_nonneg_right hge hH.le
          _ = H * cPole * δ := by ring
      have hRH_le_S : R * H ≤ S := Real.le_sqrt_of_sq_le hsq
      linarith

/-- **Derived Theorem D3 (Branch 1 — Unconditional Proved Branch, NOT `CONDITIONAL_ON_THEORY_B`)**:
`Δ_IV^{uncond}(O_opt, δ_0) = (1 - k_read / n_col) O_opt + (k_read / n_col) min(δ_0, H_0)` (nats). -/
noncomputable def deltaIVUncond (slot : AxiomSlotTheoryB) (oOpt delta0 : ℝ) : ℝ :=
  (1 - (slot.kRead : ℝ) / (slot.nCol : ℝ)) * oOpt +
    ((slot.kRead : ℝ) / (slot.nCol : ℝ)) * min delta0 slot.hEntropy

/-- **Derived Theorem D3 (Branch 2 — Subcritical Linear Branch for `α ∈ [0, R_c)`)**:
`Δ_IV^{lin}(α, O_opt, δ_0) = (1 - α) O_opt + min(α H_0, b_lin(α) δ_0)` (nats). -/
noncomputable def deltaIVLin (slot : AxiomSlotTheoryB) (α oOpt delta0 : ℝ) : ℝ :=
  (1 - α) * oOpt + min (α * slot.hEntropy) (slot.bLin α * delta0)

/-- **Derived Theorem D3 (Branch 3 — Critical Boundary Branch at `α = R_c`,
`CONDITIONAL_ON_THEORY_B` for universal `k_read ≥ 3` constant)**:
`Δ_IV^{crit}(O_opt, δ_0) = (1 - R_c) O_opt + min(R_c H_0, C_{crit,up} δ_0^{γ})` (nats). -/
noncomputable def deltaIVCrit (slot : AxiomSlotTheoryB) (oOpt delta0 : ℝ) : ℝ :=
  (1 - slot.rCrit) * oOpt +
    min (slot.rCrit * slot.hEntropy) (slot.cCritUpper * delta0 ^ slot.gammaCritUpper)

/-- **Derived Theorem D3 (`theoryB_d3_xt2_deficit_transfer`)**:
All three Law IV greedy deficit transfer branches are nonnegative, monotone nondecreasing in
`δ_0`, and dominate `O_opt - G_greedy` whenever the operational deficit contract holds. -/
theorem theoryB_d3_xt2_deficit_transfer (slot : AxiomSlotTheoryB) (oOpt gGreedy delta0 : ℝ)
    (hoOpt : 0 ≤ oOpt) (hδ0 : 0 ≤ delta0) :
    (0 ≤ deltaIVUncond slot oOpt delta0 ∧
      (((slot.kRead : ℝ) / (slot.nCol : ℝ)) * oOpt - gGreedy ≤
          slot.eAlpha ((slot.kRead : ℝ) / (slot.nCol : ℝ)) delta0 →
        oOpt - gGreedy ≤ deltaIVUncond slot oOpt delta0)) ∧
    (∀ α, 0 ≤ α → α < slot.rCrit →
      0 ≤ deltaIVLin slot α oOpt delta0 ∧
      (α * oOpt - gGreedy ≤ slot.eAlpha α delta0 →
        oOpt - gGreedy ≤ deltaIVLin slot α oOpt delta0)) ∧
    (0 < delta0 → delta0 ≤ slot.deltaCrit →
      0 ≤ deltaIVCrit slot oOpt delta0 ∧
      (slot.rCrit * oOpt - gGreedy ≤ slot.eAlpha slot.rCrit delta0 →
        oOpt - gGreedy ≤ deltaIVCrit slot oOpt delta0)) := by
  have hk_nat : 0 < slot.kRead := by have := slot.hk_pos; omega
  have hn_nat : 0 < slot.nCol := by have := slot.hk_pos; have := slot.hk_le_n; omega
  have hk_pos : (0 : ℝ) < (slot.kRead : ℝ) := Nat.cast_pos.mpr hk_nat
  have hn_pos : (0 : ℝ) < (slot.nCol : ℝ) := Nat.cast_pos.mpr hn_nat
  have hkn_le : (slot.kRead : ℝ) / (slot.nCol : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    exact_mod_cast slot.hk_le_n
  have hkn_nn : 0 ≤ (slot.kRead : ℝ) / (slot.nCol : ℝ) := div_nonneg hk_pos.le hn_pos.le
  have hR_pos : 0 < slot.rCrit := (rCrit_pos_and_le_one slot).1
  have hR_le : slot.rCrit ≤ 1 := (rCrit_pos_and_le_one slot).2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · unfold deltaIVUncond
      have h1 : 0 ≤ (1 - (slot.kRead : ℝ) / (slot.nCol : ℝ)) * oOpt :=
        mul_nonneg (sub_nonneg.mpr hkn_le) hoOpt
      have h2 : 0 ≤ ((slot.kRead : ℝ) / (slot.nCol : ℝ)) * min delta0 slot.hEntropy :=
        mul_nonneg hkn_nn (le_min hδ0 slot.hEntropy_pos.le)
      linarith
    · intro hop
      have heq := slot.ax1_ratio_and_envelope.2.2.2.2.2
        ((slot.kRead : ℝ) / (slot.nCol : ℝ)) delta0 hkn_nn (le_refl _) hδ0
      unfold deltaIVUncond
      linarith
  · intro α hα0 hαlt
    have hα1 : α ≤ 1 := le_trans hαlt.le hR_le
    have hb_nn : 0 ≤ slot.bLin α := by
      have hord := slot.ax2_subcritical_linear_and_rare_atom.2.1 α hα0 hαlt
      exact le_trans hord.1 (le_trans hord.2.1 hord.2.2)
    refine ⟨?_, ?_⟩
    · unfold deltaIVLin
      have h1 : 0 ≤ (1 - α) * oOpt := mul_nonneg (sub_nonneg.mpr hα1) hoOpt
      have h2 : 0 ≤ min (α * slot.hEntropy) (slot.bLin α * delta0) :=
        le_min (mul_nonneg hα0 slot.hEntropy_pos.le) (mul_nonneg hb_nn hδ0)
      linarith
    · intro hop
      have hbound1 := (slot.ax1_ratio_and_envelope.2.1 α delta0 hα0 hα1 hδ0).2
      have hbound2 := slot.ax2_subcritical_linear_and_rare_atom.1 α delta0 hα0 hαlt hδ0
      have hmin : slot.eAlpha α delta0 ≤ min (α * slot.hEntropy) (slot.bLin α * delta0) :=
        le_min hbound1 hbound2
      unfold deltaIVLin
      linarith
  · intro hδpos hδle
    have hC_nn : 0 ≤ slot.cCritUpper := slot.ax3_critical_power_envelope.2.2.1
    refine ⟨?_, ?_⟩
    · unfold deltaIVCrit
      have h1 : 0 ≤ (1 - slot.rCrit) * oOpt := mul_nonneg (sub_nonneg.mpr hR_le) hoOpt
      have h2 : 0 ≤ min (slot.rCrit * slot.hEntropy)
          (slot.cCritUpper * delta0 ^ slot.gammaCritUpper) :=
        le_min (mul_nonneg hR_pos.le slot.hEntropy_pos.le)
          (mul_nonneg hC_nn (Real.rpow_nonneg hδpos.le _))
      linarith
    · intro hop
      have hbound1 := (slot.ax1_ratio_and_envelope.2.1 slot.rCrit delta0 hR_pos.le hR_le hδ0).2
      have hbound2 := (slot.ax3_critical_power_envelope.2.2.2.2.2 delta0 hδpos hδle).2
      have hmin : slot.eAlpha slot.rCrit delta0 ≤
          min (slot.rCrit * slot.hEntropy)
            (slot.cCritUpper * delta0 ^ slot.gammaCritUpper) :=
        le_min hbound1 hbound2
      unfold deltaIVCrit
      linarith

/-- Monotonicity of all three Law IV deficit transfer branches in `δ_0`. -/
theorem theoryB_d3_deficit_mono (slot : AxiomSlotTheoryB) (oOpt δ₁ δ₂ : ℝ)
    (hδ₁ : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) :
    (deltaIVUncond slot oOpt δ₁ ≤ deltaIVUncond slot oOpt δ₂) ∧
    (∀ α, 0 ≤ α → α < slot.rCrit →
      deltaIVLin slot α oOpt δ₁ ≤ deltaIVLin slot α oOpt δ₂) ∧
    (deltaIVCrit slot oOpt δ₁ ≤ deltaIVCrit slot oOpt δ₂) := by
  have hk_nat : 0 < slot.kRead := by have := slot.hk_pos; omega
  have hn_nat : 0 < slot.nCol := by have := slot.hk_pos; have := slot.hk_le_n; omega
  have hk_pos : (0 : ℝ) < (slot.kRead : ℝ) := Nat.cast_pos.mpr hk_nat
  have hn_pos : (0 : ℝ) < (slot.nCol : ℝ) := Nat.cast_pos.mpr hn_nat
  have hkn_nn : 0 ≤ (slot.kRead : ℝ) / (slot.nCol : ℝ) := div_nonneg hk_pos.le hn_pos.le
  refine ⟨?_, ?_, ?_⟩
  · unfold deltaIVUncond
    have hm : min δ₁ slot.hEntropy ≤ min δ₂ slot.hEntropy :=
      le_min (le_trans (min_le_left δ₁ slot.hEntropy) h12) (min_le_right δ₁ slot.hEntropy)
    have hmul := mul_le_mul_of_nonneg_left hm hkn_nn
    linarith
  · intro α hα0 hαlt
    unfold deltaIVLin
    have hord := slot.ax2_subcritical_linear_and_rare_atom.2.1 α hα0 hαlt
    have hb_nn : 0 ≤ slot.bLin α := le_trans hord.1 (le_trans hord.2.1 hord.2.2)
    have hmul : slot.bLin α * δ₁ ≤ slot.bLin α * δ₂ := mul_le_mul_of_nonneg_left h12 hb_nn
    have hm : min (α * slot.hEntropy) (slot.bLin α * δ₁) ≤
        min (α * slot.hEntropy) (slot.bLin α * δ₂) :=
      le_min (min_le_left _ _) (le_trans (min_le_right _ _) hmul)
    linarith
  · unfold deltaIVCrit
    have hC_nn : 0 ≤ slot.cCritUpper := slot.ax3_critical_power_envelope.2.2.1
    have hgam_pos : 0 < slot.gammaCritUpper := slot.ax3_critical_power_envelope.2.2.2.1
    have hrpow : δ₁ ^ slot.gammaCritUpper ≤ δ₂ ^ slot.gammaCritUpper :=
      Real.rpow_le_rpow hδ₁ h12 hgam_pos.le
    have hmul := mul_le_mul_of_nonneg_left hrpow hC_nn
    have hm : min (slot.rCrit * slot.hEntropy)
          (slot.cCritUpper * δ₁ ^ slot.gammaCritUpper) ≤
        min (slot.rCrit * slot.hEntropy)
          (slot.cCritUpper * δ₂ ^ slot.gammaCritUpper) :=
      le_min (min_le_left _ _) (le_trans (min_le_right _ _) hmul)
    linarith

end EMFFUnified.TheoryB
