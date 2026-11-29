import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Stage 7: Quarter-Turn Scalar Feedback Bridge & E2 Leakage Witness (`Stage7.QuarterTurnLeak`)

Formalization and kernel verification of:
- **R1**: C4 (`Fin 4`) geometry, Gray bits (`grayU`, `grayB`, `bitQ`), moments (`h1`, `h2`),
  L1 budget `|h1 p| + |h2 p| ≤ 1`, 2-port BSC kernel `portKer`, exact joint/posterior/risk quantities.
- **R2**: Five discrete quarter-turn root theorems:
  1. `port_bit_risk_exact`
  2. `gray_best_blind_gap`
  3. `full_symbol_perm_zero_gap`
  4. `positive_scale_hard_invariant`
  5. `walk_no_crosstalk`
- **R3**: Three continuous Gaussian & circle root theorems:
  6. `threshold_gaussian_port_bias`
  7. `matched_pure_bit_garbling`
  8. `same_marginals_joint_gain_half`
-/

namespace Stage7.QuarterTurnLeak

open scoped NNReal ENNReal

noncomputable section

/-! ## Section 1: C4 (`Fin 4`) Geometry, Moments, and 2-Port BSC Primitives (R1) -/

/-- Real coordinate on C4 (`0 ↦ 1, 1 ↦ i, 2 ↦ -1, 3 ↦ -i`). -/
def re4 (w : Fin 4) : ℝ :=
  if w = 0 then 1 else if w = 1 then 0 else if w = 2 then -1 else 0

/-- Imaginary coordinate on C4 (`0 ↦ 1, 1 ↦ i, 2 ↦ -1, 3 ↦ -i`). -/
def im4 (w : Fin 4) : ℝ :=
  if w = 0 then 0 else if w = 1 then 1 else if w = 2 then 0 else -1

/-- First Gray bit `re4 + im4` on `Fin 4`: `(+1, +1, -1, -1)`. -/
def grayU (w : Fin 4) : ℝ := re4 w + im4 w

/-- Second Gray bit `re4 - im4` on `Fin 4`: `(+1, -1, -1, +1)`. -/
def grayB (w : Fin 4) : ℝ := re4 w - im4 w

/-- Target Gray bit on `Q = x + w` (`bitQ q := re4 q + im4 q`). -/
def bitQ (q : Fin 4) : ℝ := re4 q + im4 q

@[simp] lemma re4_0 : re4 0 = 1 := by simp [re4]
@[simp] lemma re4_1 : re4 1 = 0 := by simp [re4]
@[simp] lemma re4_2 : re4 2 = -1 := by simp [re4]
@[simp] lemma re4_3 : re4 3 = 0 := by simp [re4]

@[simp] lemma im4_0 : im4 0 = 0 := by simp [im4]
@[simp] lemma im4_1 : im4 1 = 1 := by simp [im4]
@[simp] lemma im4_2 : im4 2 = 0 := by simp [im4]
@[simp] lemma im4_3 : im4 3 = -1 := by simp [im4]

private lemma fin4_neg1 : (-1 : Fin 4) = 3 := rfl
private lemma fin4_neg2 : (-2 : Fin 4) = 2 := rfl
private lemma fin4_neg3 : (-3 : Fin 4) = 1 := rfl

lemma bitQ_eq_grayU (q : Fin 4) : bitQ q = grayU q := rfl

lemma bitQ_sq (q : Fin 4) : bitQ q ^ 2 = 1 := by
  fin_cases q <;> norm_num [bitQ]

/-- Exact quarter-turn Gray bit addition identity on `Fin 4`. -/
theorem bitQ_add (x w : Fin 4) :
    bitQ (x + w) = re4 x * grayU w + im4 x * grayB w := by
  fin_cases x <;> fin_cases w <;> norm_num [bitQ, grayU, grayB, re4, im4]

lemma grayU_sub (q x : Fin 4) :
    grayU (q - x) = re4 x * grayU q - im4 x * grayB q := by
  fin_cases q <;> fin_cases x <;>
    simp [fin4_neg1, fin4_neg2, fin4_neg3, grayU, grayB]

lemma grayB_sub (q x : Fin 4) :
    grayB (q - x) = re4 x * grayB q + im4 x * grayU q := by
  fin_cases q <;> fin_cases x <;>
    simp [fin4_neg1, fin4_neg2, fin4_neg3, grayU, grayB]

lemma grayU_sum_zero : ∑ w : Fin 4, grayU w = 0 := by
  rw [Fin.sum_univ_four]
  norm_num [grayU]

lemma grayB_sum_zero : ∑ w : Fin 4, grayB w = 0 := by
  rw [Fin.sum_univ_four]
  norm_num [grayB]

lemma grayU_shift_three (q : Fin 4) : grayU (q + 3) = -grayB q := by
  fin_cases q <;> norm_num [grayU, grayB, re4, im4]

lemma grayB_shift_three (q : Fin 4) : grayB (q + 3) = grayU q := by
  fin_cases q <;> norm_num [grayU, grayB, re4, im4]

lemma grayU_shift_one (q : Fin 4) : grayU (q + 1) = grayB q := by
  fin_cases q <;> norm_num [grayU, grayB, re4, im4]

lemma grayB_shift_one (q : Fin 4) : grayB (q + 1) = -grayU q := by
  fin_cases q <;> norm_num [grayU, grayB, re4, im4]

/-- Valid probability distribution on `Fin 4`. -/
def IsProb4 (p : Fin 4 → ℝ) : Prop :=
  (∀ x : Fin 4, 0 ≤ p x) ∧ (∑ x : Fin 4, p x = 1)

/-- First C4 moment `h1 p = E_p[re4] = p 0 - p 2`. -/
def h1 (p : Fin 4 → ℝ) : ℝ := ∑ x : Fin 4, p x * re4 x

/-- Second C4 moment `h2 p = E_p[im4] = p 1 - p 3`. -/
def h2 (p : Fin 4 → ℝ) : ℝ := ∑ x : Fin 4, p x * im4 x

/-- Port-indexed C4 moment (`port = 0 ↦ h1`, `port = 1 ↦ h2`). -/
def hPort (p : Fin 4 → ℝ) (port : Fin 2) : ℝ :=
  if port = 0 then h1 p else h2 p

lemma h1_eq (p : Fin 4 → ℝ) : h1 p = p 0 - p 2 := by
  unfold h1
  rw [Fin.sum_univ_four]
  simp only [re4_0, re4_1, re4_2, re4_3]
  ring

lemma h2_eq (p : Fin 4 → ℝ) : h2 p = p 1 - p 3 := by
  unfold h2
  rw [Fin.sum_univ_four]
  simp only [im4_0, im4_1, im4_2, im4_3]
  ring

/-- L1 moment budget `|h1 p| + |h2 p| ≤ 1` for every valid probability distribution on `Fin 4`. -/
theorem h1_abs_add_h2_abs_le_one {p : Fin 4 → ℝ} (hp : IsProb4 p) :
    |h1 p| + |h2 p| ≤ 1 := by
  rcases hp with ⟨hp0, hp1⟩
  rw [h1_eq, h2_eq]
  rw [Fin.sum_univ_four] at hp1
  have h0 := hp0 0
  have h1' := hp0 1
  have h2' := hp0 2
  have h3 := hp0 3
  have ha : |p 0 - p 2| ≤ p 0 + p 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |p 1 - p 3| ≤ p 1 + p 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Sign encoding of Boolean observation (`true ↦ +1`, `false ↦ -1`). -/
def boolSign (obs : Bool) : ℝ := if obs then 1 else -1

@[simp] lemma boolSign_true : boolSign true = 1 := rfl
@[simp] lemma boolSign_false : boolSign false = -1 := rfl
@[simp] lemma boolSign_not (obs : Bool) : boolSign (!obs) = -boolSign obs := by
  cases obs <;> norm_num

@[simp] lemma boolSign_sq (obs : Bool) : boolSign obs ^ 2 = 1 := by
  cases obs <;> norm_num

@[simp] lemma abs_boolSign_mul (obs : Bool) (x : ℝ) : |boolSign obs * x| = |x| := by
  cases obs <;> simp [boolSign]

/-- Port bit observed on mask `w` (`port = 0 ↦ grayU w`, `port = 1 ↦ grayB w`). -/
def portBit (port : Fin 2) (w : Fin 4) : ℝ :=
  if port = 0 then grayU w else grayB w

/-- 2-port BSC observation kernel `P(obs | w)` with bias `eta`. -/
def portKer (eta : ℝ) (port : Fin 2) (obs : Bool) (w : Fin 4) : ℝ :=
  (1 + boolSign obs * eta * portBit port w) / 2

/-- Joint probability over `(x, w, obs)` with uniform quarter-turn mask `w ~ Unif(Fin 4)`. -/
def jointDist (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2)
    (x w : Fin 4) (obs : Bool) : ℝ :=
  (1 / 4 : ℝ) * p x * portKer eta port obs w

/-- Joint probability of `(Q, obs)` where `Q = x + w` (`w = q - x`). -/
def jointQObs (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2)
    (q : Fin 4) (obs : Bool) : ℝ :=
  ∑ x : Fin 4, jointDist p eta port x (q - x) obs

/-- Marginal observation probability `P(obs)`. -/
def obsProb (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) (obs : Bool) : ℝ :=
  ∑ q : Fin 4, jointQObs p eta port q obs

lemma jointQObs_port0 {p : Fin 4 → ℝ} (hp : IsProb4 p) (eta : ℝ) (obs : Bool) (q : Fin 4) :
    jointQObs p eta 0 q obs =
      (1 / 8 : ℝ) * (1 + boolSign obs * eta * (h1 p * grayU q - h2 p * grayB q)) := by
  have hp1 : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa [Fin.sum_univ_four] using hp.2
  unfold jointQObs jointDist portKer portBit
  rw [Fin.sum_univ_four, h1_eq, h2_eq]
  fin_cases q <;> cases obs <;>
    simp [fin4_neg1, fin4_neg2, fin4_neg3, grayU, grayB] <;> linarith

lemma jointQObs_port1 {p : Fin 4 → ℝ} (hp : IsProb4 p) (eta : ℝ) (obs : Bool) (q : Fin 4) :
    jointQObs p eta 1 q obs =
      (1 / 8 : ℝ) * (1 + boolSign obs * eta * (h1 p * grayB q + h2 p * grayU q)) := by
  have hp1 : p 0 + p 1 + p 2 + p 3 = 1 := by
    simpa [Fin.sum_univ_four] using hp.2
  unfold jointQObs jointDist portKer portBit
  rw [Fin.sum_univ_four, h1_eq, h2_eq]
  fin_cases q <;> cases obs <;>
    simp [fin4_neg1, fin4_neg2, fin4_neg3, grayU, grayB] <;> linarith

/-- Marginal observation probability is unconditionally `1 / 2` (so `postQ` never divides by zero). -/
lemma obsProb_eq_half {p : Fin 4 → ℝ} (hp : IsProb4 p) (eta : ℝ) (port : Fin 2) (obs : Bool) :
    obsProb p eta port obs = 1 / 2 := by
  unfold obsProb
  rw [Fin.sum_univ_four]
  rcases Fin.exists_fin_two.mp ⟨port, rfl⟩ with h0 | h1p
  · rw [h0, jointQObs_port0 hp, jointQObs_port0 hp, jointQObs_port0 hp, jointQObs_port0 hp]
    norm_num [grayU, grayB]
    ring
  · rw [h1p, jointQObs_port1 hp, jointQObs_port1 hp, jointQObs_port1 hp, jointQObs_port1 hp]
    norm_num [grayU, grayB]
    ring

/-- Exact posterior `P(Q = q | obs)` on `Fin 4`. -/
def postQ (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) (obs : Bool) (q : Fin 4) : ℝ :=
  jointQObs p eta port q obs / obsProb p eta port obs

lemma postQ_port0 {p : Fin 4 → ℝ} (hp : IsProb4 p) (eta : ℝ) (obs : Bool) (q : Fin 4) :
    postQ p eta 0 obs q =
      (1 / 4 : ℝ) * (1 + boolSign obs * eta * (h1 p * grayU q - h2 p * grayB q)) := by
  unfold postQ
  rw [jointQObs_port0 hp, obsProb_eq_half hp]
  ring

lemma postQ_port1 {p : Fin 4 → ℝ} (hp : IsProb4 p) (eta : ℝ) (obs : Bool) (q : Fin 4) :
    postQ p eta 1 obs q =
      (1 / 4 : ℝ) * (1 + boolSign obs * eta * (h1 p * grayB q + h2 p * grayU q)) := by
  unfold postQ
  rw [jointQObs_port1 hp, obsProb_eq_half hp]
  ring

lemma postQ_nonneg {p : Fin 4 → ℝ} (hp : IsProb4 p) {eta : ℝ} (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1)
    (port : Fin 2) (obs : Bool) (q : Fin 4) :
    0 ≤ postQ p eta port obs q := by
  have hsum := h1_abs_add_h2_abs_le_one hp
  have hU : |grayU q| = 1 := by fin_cases q <;> norm_num [grayU]
  have hB : |grayB q| = 1 := by fin_cases q <;> norm_num [grayB]
  rcases Fin.exists_fin_two.mp ⟨port, rfl⟩ with h0 | h1p
  · rw [h0, postQ_port0 hp]
    have hbound : |boolSign obs * eta * (h1 p * grayU q - h2 p * grayB q)| ≤ 1 := by
      calc |boolSign obs * eta * (h1 p * grayU q - h2 p * grayB q)|
          = eta * |h1 p * grayU q - h2 p * grayB q| := by
              rw [mul_assoc, abs_boolSign_mul, abs_mul, abs_of_nonneg heta0]
        _ ≤ eta * (|h1 p * grayU q| + |h2 p * grayB q|) := by
              gcongr; exact abs_sub _ _
        _ = eta * (|h1 p| + |h2 p|) := by
              rw [abs_mul, abs_mul, hU, hB, mul_one, mul_one]
        _ ≤ 1 * 1 := mul_le_mul heta1 hsum (by positivity) (by positivity)
        _ = 1 := one_mul 1
    linarith [(abs_le.mp hbound).1]
  · rw [h1p, postQ_port1 hp]
    have hbound : |boolSign obs * eta * (h1 p * grayB q + h2 p * grayU q)| ≤ 1 := by
      calc |boolSign obs * eta * (h1 p * grayB q + h2 p * grayU q)|
          = eta * |h1 p * grayB q + h2 p * grayU q| := by
              rw [mul_assoc, abs_boolSign_mul, abs_mul, abs_of_nonneg heta0]
        _ ≤ eta * (|h1 p * grayB q| + |h2 p * grayU q|) := by
              gcongr; exact abs_add_le _ _
        _ = eta * (|h1 p| + |h2 p|) := by
              rw [abs_mul, abs_mul, hU, hB, mul_one, mul_one]
        _ ≤ 1 * 1 := mul_le_mul heta1 hsum (by positivity) (by positivity)
        _ = 1 := one_mul 1
    linarith [(abs_le.mp hbound).1]

lemma postQ_sum_one {p : Fin 4 → ℝ} (hp : IsProb4 p) (eta : ℝ) (port : Fin 2) (obs : Bool) :
    ∑ q : Fin 4, postQ p eta port obs q = 1 := by
  rw [Fin.sum_univ_four]
  rcases Fin.exists_fin_two.mp ⟨port, rfl⟩ with h0 | h1p
  · rw [h0, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp]
    norm_num [grayU, grayB]; ring
  · rw [h1p, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp]
    norm_num [grayU, grayB]; ring

/-- Exact bit conditional mean `E[bitQ(Q) | obs]`. -/
def bitMean (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) (obs : Bool) : ℝ :=
  ∑ q : Fin 4, postQ p eta port obs q * bitQ q

/-- Exact bit MSE `E[(bitQ(Q) - E[bitQ(Q) | obs])^2]`. -/
def bitMSE (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) : ℝ :=
  ∑ obs : Bool, obsProb p eta port obs *
    ∑ q : Fin 4, postQ p eta port obs q * (bitQ q - bitMean p eta port obs) ^ 2

/-- Bayes optimal ±1 bit decision given `obs`. -/
def bitDecision (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) (obs : Bool) : ℝ :=
  if 0 ≤ bitMean p eta port obs then 1 else -1

/-- Conditional bit error probability given `obs` and decision `d ∈ {+1, -1}`. -/
def bitErrGivenObs (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) (obs : Bool) (d : ℝ) : ℝ :=
  ∑ q : Fin 4, if bitQ q = d then 0 else postQ p eta port obs q

/-- Optimal bit BER `bitBER p eta port`. -/
def bitBER (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) : ℝ :=
  ∑ obs : Bool, obsProb p eta port obs *
    bitErrGivenObs p eta port obs (bitDecision p eta port obs)

/-- Maximum of a 4-element vector on `Fin 4`. -/
def max4 (f : Fin 4 → ℝ) : ℝ :=
  max (max (f 0) (f 1)) (max (f 2) (f 3))

/-- Full-symbol MAP success probability `E_obs[max_q postQ(q | obs)]`. -/
def symMAP (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) : ℝ :=
  ∑ obs : Bool, obsProb p eta port obs * max4 (postQ p eta port obs)

/-! ## Section 2: Mandatory Discrete Quarter-Turn Root Theorems (R2) -/

lemma bitErrGivenObs_eq {p : Fin 4 → ℝ} (hp : IsProb4 p) (eta : ℝ) (port : Fin 2)
    (obs : Bool) {d : ℝ} (hd : d = 1 ∨ d = -1) :
    bitErrGivenObs p eta port obs d = (1 - d * bitMean p eta port obs) / 2 := by
  have hmean : bitMean p eta port obs =
      (postQ p eta port obs 0 + postQ p eta port obs 1) -
      (postQ p eta port obs 2 + postQ p eta port obs 3) := by
    unfold bitMean
    rw [Fin.sum_univ_four]
    norm_num [bitQ, grayU, grayB]
    ring
  have hsum : postQ p eta port obs 0 + postQ p eta port obs 1 +
      postQ p eta port obs 2 + postQ p eta port obs 3 = 1 := by
    simpa [Fin.sum_univ_four] using postQ_sum_one hp eta port obs
  unfold bitErrGivenObs
  rw [Fin.sum_univ_four]
  rcases hd with rfl | rfl
  · norm_num [bitQ, grayU, grayB]
    linarith
  · norm_num [bitQ, grayU, grayB]
    linarith

/-- Root Theorem 1 (`port_bit_risk_exact`): Exact conditional bit mean, bit MSE,
optimal bit BER, and Bayes optimality over all `±1` decision rules. -/
theorem port_bit_risk_exact {p : Fin 4 → ℝ} (hp : IsProb4 p)
    {eta : ℝ} (heta0 : 0 ≤ eta) (_heta1 : eta ≤ 1) (port : Fin 2) :
    (∀ obs : Bool, bitMean p eta port obs = boolSign obs * eta * hPort p port) ∧
    bitMSE p eta port = 1 - eta ^ 2 * (hPort p port) ^ 2 ∧
    bitBER p eta port = (1 - eta * |hPort p port|) / 2 ∧
    (∀ d : Bool → ℝ, (∀ obs, d obs = 1 ∨ d obs = -1) →
      bitBER p eta port ≤ ∑ obs : Bool, obsProb p eta port obs * bitErrGivenObs p eta port obs (d obs)) := by
  have hMean : ∀ obs : Bool, bitMean p eta port obs = boolSign obs * eta * hPort p port := by
    intro obs
    unfold bitMean
    rw [Fin.sum_univ_four]
    rcases Fin.exists_fin_two.mp ⟨port, rfl⟩ with h0 | h1p
    · rw [h0, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp]
      simp only [hPort, ↓reduceIte]
      norm_num [bitQ, grayU, grayB]
      ring
    · rw [h1p, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp]
      simp only [hPort, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      norm_num [bitQ, grayU, grayB]
      ring
  have hMSE : bitMSE p eta port = 1 - eta ^ 2 * (hPort p port) ^ 2 := by
    unfold bitMSE
    rw [Fintype.sum_bool]
    simp only [obsProb_eq_half hp, hMean, Fin.sum_univ_four]
    rcases Fin.exists_fin_two.mp ⟨port, rfl⟩ with h0 | h1p
    · rw [h0, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp,
          postQ_port0 hp, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp]
      simp only [hPort, ↓reduceIte]
      norm_num [bitQ, grayU, grayB, boolSign]
      ring
    · rw [h1p, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp,
          postQ_port1 hp, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp]
      simp only [hPort, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      norm_num [bitQ, grayU, grayB, boolSign]
      ring
  have hErrOpt : ∀ obs : Bool, ∀ d : ℝ, d = 1 ∨ d = -1 →
      bitErrGivenObs p eta port obs (bitDecision p eta port obs) ≤
        bitErrGivenObs p eta port obs d := by
    intro obs d hd
    have hd_dec : bitDecision p eta port obs = 1 ∨ bitDecision p eta port obs = -1 := by
      unfold bitDecision; split_ifs <;> simp
    rw [bitErrGivenObs_eq hp eta port obs hd_dec, bitErrGivenObs_eq hp eta port obs hd]
    unfold bitDecision
    split_ifs with h0
    · rcases hd with rfl | rfl <;> linarith
    · rcases hd with rfl | rfl <;> linarith
  have hBER : bitBER p eta port = (1 - eta * |hPort p port|) / 2 := by
    unfold bitBER
    rw [Fintype.sum_bool]
    have hd_true : bitDecision p eta port true = 1 ∨ bitDecision p eta port true = -1 := by
      unfold bitDecision; split_ifs <;> simp
    have hd_false : bitDecision p eta port false = 1 ∨ bitDecision p eta port false = -1 := by
      unfold bitDecision; split_ifs <;> simp
    rw [obsProb_eq_half hp, obsProb_eq_half hp]
    rw [bitErrGivenObs_eq hp eta port true hd_true, bitErrGivenObs_eq hp eta port false hd_false]
    simp only [bitDecision, hMean, boolSign_true, boolSign_false, one_mul, neg_one_mul]
    have habs : |eta * hPort p port| = eta * |hPort p port| := by
      rw [abs_mul, abs_of_nonneg heta0]
    rw [← habs]
    by_cases h0 : 0 ≤ eta * hPort p port
    · rw [abs_of_nonneg h0]
      split_ifs <;> linarith
    · rw [abs_of_nonpos (le_of_not_ge h0)]
      split_ifs <;> linarith
  refine ⟨hMean, hMSE, hBER, ?_⟩
  intro d hd
  unfold bitBER
  apply Finset.sum_le_sum
  intro obs _
  apply mul_le_mul_of_nonneg_left (hErrOpt obs (d obs) (hd obs))
  rw [obsProb_eq_half hp]
  norm_num

/-- Optimal port routing rule choosing `argmax_j |h_j(p)|`. -/
def guidedPort (p : Fin 4 → ℝ) : Fin 2 :=
  if |h2 p| ≤ |h1 p| then 0 else 1

lemma abs_hPort_guidedPort (p : Fin 4 → ℝ) :
    |hPort p (guidedPort p)| = max |h1 p| |h2 p| := by
  unfold guidedPort hPort
  by_cases h : |h2 p| ≤ |h1 p|
  · simp [h]
  · have hlt : |h1 p| ≤ |h2 p| := le_of_not_ge h
    simp [h, max_eq_right hlt]

/-- Root Theorem 2 (`gray_best_blind_gap`): Guided port vs. best fixed blind port BER gap
over any finite ensemble of C4 distributions. -/
theorem gray_best_blind_gap {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (p : ι → Fin 4 → ℝ) (hp : ∀ i, IsProb4 (p i))
    {eta : ℝ} (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) :
    let guidedBER := ∑ i, w i * bitBER (p i) eta (guidedPort (p i))
    let blind0BER := ∑ i, w i * bitBER (p i) eta 0
    let blind1BER := ∑ i, w i * bitBER (p i) eta 1
    let bestBlindBER := min blind0BER blind1BER
    let gap :=
      (eta / 2) *
        ((∑ i, w i * max |h1 (p i)| |h2 (p i)|) -
          max (∑ i, w i * |h1 (p i)|) (∑ i, w i * |h2 (p i)|))
    bestBlindBER - guidedBER = gap ∧
    0 ≤ gap ∧
    (0 < eta →
      (∃ i₁, 0 < w i₁ ∧ |h2 (p i₁)| < |h1 (p i₁)|) →
      (∃ i₂, 0 < w i₂ ∧ |h1 (p i₂)| < |h2 (p i₂)|) →
      0 < gap) := by
  intro guidedBER blind0BER blind1BER bestBlindBER gap
  have hBER : ∀ i port, bitBER (p i) eta port = (1 - eta * |hPort (p i) port|) / 2 :=
    fun i port => (port_bit_risk_exact (hp i) heta0 heta1 port).2.2.1
  have hblind0 : blind0BER = (1 - eta * ∑ i, w i * |h1 (p i)|) / 2 := by
    dsimp [blind0BER]
    simp_rw [hBER _ 0, hPort]
    simp only [↓reduceIte]
    calc ∑ i, w i * ((1 - eta * |h1 (p i)|) / 2)
        = ∑ i, ((1 / 2 : ℝ) * w i - (eta / 2) * (w i * |h1 (p i)|)) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (1 / 2 : ℝ) * (∑ i, w i) - (eta / 2) * ∑ i, w i * |h1 (p i)| := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 - eta * ∑ i, w i * |h1 (p i)|) / 2 := by rw [hw1]; ring
  have hblind1 : blind1BER = (1 - eta * ∑ i, w i * |h2 (p i)|) / 2 := by
    dsimp [blind1BER]
    simp_rw [hBER _ 1, hPort]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    calc ∑ i, w i * ((1 - eta * |h2 (p i)|) / 2)
        = ∑ i, ((1 / 2 : ℝ) * w i - (eta / 2) * (w i * |h2 (p i)|)) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (1 / 2 : ℝ) * (∑ i, w i) - (eta / 2) * ∑ i, w i * |h2 (p i)| := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 - eta * ∑ i, w i * |h2 (p i)|) / 2 := by rw [hw1]; ring
  have hguided : guidedBER = (1 - eta * ∑ i, w i * max |h1 (p i)| |h2 (p i)|) / 2 := by
    dsimp [guidedBER]
    simp_rw [hBER, abs_hPort_guidedPort]
    calc ∑ i, w i * ((1 - eta * max |h1 (p i)| |h2 (p i)|) / 2)
        = ∑ i, ((1 / 2 : ℝ) * w i - (eta / 2) * (w i * max |h1 (p i)| |h2 (p i)|)) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ = (1 / 2 : ℝ) * (∑ i, w i) - (eta / 2) * ∑ i, w i * max |h1 (p i)| |h2 (p i)| := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 - eta * ∑ i, w i * max |h1 (p i)| |h2 (p i)|) / 2 := by rw [hw1]; ring
  have hbest : bestBlindBER =
      (1 - eta * max (∑ i, w i * |h1 (p i)|) (∑ i, w i * |h2 (p i)|)) / 2 := by
    dsimp [bestBlindBER]
    rw [hblind0, hblind1]
    rcases le_total (∑ i, w i * |h1 (p i)|) (∑ i, w i * |h2 (p i)|) with hle | hle
    · have hmul : eta * ∑ i, w i * |h1 (p i)| ≤ eta * ∑ i, w i * |h2 (p i)| :=
        mul_le_mul_of_nonneg_left hle heta0
      rw [min_eq_right (by linarith), max_eq_right hle]
    · have hmul : eta * ∑ i, w i * |h2 (p i)| ≤ eta * ∑ i, w i * |h1 (p i)| :=
        mul_le_mul_of_nonneg_left hle heta0
      rw [min_eq_left (by linarith), max_eq_left hle]
  have hgap_eq : bestBlindBER - guidedBER = gap := by
    rw [hbest, hguided]
    dsimp [gap]
    ring
  have hle1 : ∑ i, w i * |h1 (p i)| ≤ ∑ i, w i * max |h1 (p i)| |h2 (p i)| := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw0 i)
  have hle2 : ∑ i, w i * |h2 (p i)| ≤ ∑ i, w i * max |h1 (p i)| |h2 (p i)| := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw0 i)
  have hmax_le : max (∑ i, w i * |h1 (p i)|) (∑ i, w i * |h2 (p i)|) ≤
      ∑ i, w i * max |h1 (p i)| |h2 (p i)| := max_le hle1 hle2
  have hgap_nonneg : 0 ≤ gap := by
    dsimp [gap]
    apply mul_nonneg (by linarith) (sub_nonneg.mpr hmax_le)
  refine ⟨hgap_eq, hgap_nonneg, ?_⟩
  intro heta_pos ⟨i₁, hw_i₁, hlt₁⟩ ⟨i₂, hw_i₂, hlt₂⟩
  have hlt_sum1 : ∑ i, w i * |h1 (p i)| < ∑ i, w i * max |h1 (p i)| |h2 (p i)| := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw0 i)
    · refine ⟨i₂, Finset.mem_univ i₂, ?_⟩
      exact mul_lt_mul_of_pos_left (lt_max_of_lt_right hlt₂) hw_i₂
  have hlt_sum2 : ∑ i, w i * |h2 (p i)| < ∑ i, w i * max |h1 (p i)| |h2 (p i)| := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw0 i)
    · refine ⟨i₁, Finset.mem_univ i₁, ?_⟩
      exact mul_lt_mul_of_pos_left (lt_max_of_lt_left hlt₁) hw_i₁
  have hmax_lt : max (∑ i, w i * |h1 (p i)|) (∑ i, w i * |h2 (p i)|) <
      ∑ i, w i * max |h1 (p i)| |h2 (p i)| := max_lt hlt_sum1 hlt_sum2
  dsimp [gap]
  exact mul_pos (by linarith) (sub_pos.mpr hmax_lt)

lemma max4_perm (σ : Equiv.Perm (Fin 4)) (f : Fin 4 → ℝ) :
    max4 (fun q => f (σ q)) = max4 f := by
  have le_max4 : ∀ (g : Fin 4 → ℝ) (i : Fin 4), g i ≤ max4 g := by
    intro g i
    unfold max4
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  apply le_antisymm
  · unfold max4
    exact max_le (max_le (le_max4 f _) (le_max4 f _)) (max_le (le_max4 f _) (le_max4 f _))
  · have hinv : ∀ i : Fin 4, f i ≤ max4 (fun q => f (σ q)) := by
      intro i
      simpa using le_max4 (fun q => f (σ q)) (σ.symm i)
    unfold max4
    exact max_le (max_le (hinv 0) (hinv 1)) (max_le (hinv 2) (hinv 3))

lemma max4_affine (c a b : ℝ) (hc : 0 ≤ c) :
    max4 (fun q => (1 / 4 : ℝ) * (1 + c * (a * grayU q - b * grayB q))) =
      (1 + c * (|a| + |b|)) / 4 := by
  unfold max4
  norm_num [grayU, grayB]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    simp only [max_def]
    split_ifs <;> nlinarith
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    simp only [max_def]
    split_ifs <;> nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    simp only [max_def]
    split_ifs <;> nlinarith
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    simp only [max_def]
    split_ifs <;> nlinarith

/-- Cyclic shift `q ↦ q + 3` as an `Equiv.Perm (Fin 4)`. -/
def shift3 : Equiv.Perm (Fin 4) where
  toFun := (· + 3)
  invFun := (· + 1)
  left_inv q := by fin_cases q <;> rfl
  right_inv q := by fin_cases q <;> rfl

/-- Generic sum-form scoring rule on `Fin 4` (`∑ q, g (μ q)`), permutation-invariant by `Equiv.sum_comp`. -/
def sumScore (g : ℝ → ℝ) (μ : Fin 4 → ℝ) : ℝ := ∑ q : Fin 4, g (μ q)

lemma sumScore_perm_invariant (g : ℝ → ℝ) (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ) :
    sumScore g (fun q => μ (σ q)) = sumScore g μ := by
  unfold sumScore
  exact Equiv.sum_comp σ (fun q => g (μ q))

/-- Expected Negative Log-Likelihood (entropy) scoring rule on `Fin 4`. -/
def nllScore (μ : Fin 4 → ℝ) : ℝ :=
  sumScore (fun r => -r * Real.log r) μ

/-- Expected Brier score (`1 - ∑ q μ(q)^2`) on `Fin 4`. -/
def brierScore (μ : Fin 4 → ℝ) : ℝ :=
  1 - sumScore (fun r => r ^ 2) μ

/-- Top-1 accuracy scoring rule (`max_q μ(q)`) on `Fin 4`. -/
def top1Score (μ : Fin 4 → ℝ) : ℝ := max4 μ

lemma nllScore_perm_invariant (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ) :
    nllScore (fun q => μ (σ q)) = nllScore μ :=
  sumScore_perm_invariant _ σ μ

lemma brierScore_perm_invariant (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ) :
    brierScore (fun q => μ (σ q)) = brierScore μ := by
  unfold brierScore
  rw [sumScore_perm_invariant]

lemma top1Score_perm_invariant (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ) :
    top1Score (fun q => μ (σ q)) = top1Score μ :=
  max4_perm σ μ

/-- Root Theorem 3 (`full_symbol_perm_zero_gap`): Exact cyclic shift equivalence between ports
`0` and `1`, exact `symMAP` value, and zero gap for every permutation-invariant scoring rule
(including explicit instantiations for NLL, Brier score, and top-1 accuracy). -/
theorem full_symbol_perm_zero_gap {p : Fin 4 → ℝ} (hp : IsProb4 p)
    {eta : ℝ} (heta0 : 0 ≤ eta) (_heta1 : eta ≤ 1) :
    (∀ obs : Bool, ∀ q : Fin 4,
      postQ p eta 1 obs (q + 3) = postQ p eta 0 obs q ∧
      postQ p eta 1 (!obs) (q + 1) = postQ p eta 0 obs q) ∧
    symMAP p eta 0 = (1 + eta * (|h1 p| + |h2 p|)) / 4 ∧
    symMAP p eta 1 = (1 + eta * (|h1 p| + |h2 p|)) / 4 ∧
    (∀ F : (Fin 4 → ℝ) → ℝ,
      (∀ (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ), F (fun q => μ (σ q)) = F μ) →
      (∑ obs : Bool, obsProb p eta 0 obs * F (postQ p eta 0 obs)) =
      (∑ obs : Bool, obsProb p eta 1 obs * F (postQ p eta 1 obs))) ∧
    ((∑ obs : Bool, obsProb p eta 0 obs * nllScore (postQ p eta 0 obs)) =
     (∑ obs : Bool, obsProb p eta 1 obs * nllScore (postQ p eta 1 obs))) ∧
    ((∑ obs : Bool, obsProb p eta 0 obs * brierScore (postQ p eta 0 obs)) =
     (∑ obs : Bool, obsProb p eta 1 obs * brierScore (postQ p eta 1 obs))) ∧
    ((∑ obs : Bool, obsProb p eta 0 obs * top1Score (postQ p eta 0 obs)) =
     (∑ obs : Bool, obsProb p eta 1 obs * top1Score (postQ p eta 1 obs))) := by
  have hshift : ∀ obs : Bool, ∀ q : Fin 4,
      postQ p eta 1 obs (q + 3) = postQ p eta 0 obs q ∧
      postQ p eta 1 (!obs) (q + 1) = postQ p eta 0 obs q := by
    intro obs q
    rw [postQ_port1 hp, postQ_port1 hp, postQ_port0 hp]
    rw [grayB_shift_three, grayU_shift_three, grayB_shift_one, grayU_shift_one, boolSign_not]
    constructor <;> ring
  have hF_eq : ∀ F : (Fin 4 → ℝ) → ℝ,
      (∀ (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ), F (fun q => μ (σ q)) = F μ) →
      (∑ obs : Bool, obsProb p eta 0 obs * F (postQ p eta 0 obs)) =
      (∑ obs : Bool, obsProb p eta 1 obs * F (postQ p eta 1 obs)) := by
    intro F hF
    refine Finset.sum_congr rfl fun obs _ => ?_
    rw [obsProb_eq_half hp, obsProb_eq_half hp]
    have hfun : postQ p eta 0 obs = fun q => postQ p eta 1 obs (shift3 q) := by
      ext q
      exact (hshift obs q).1.symm
    rw [hfun, hF shift3 (postQ p eta 1 obs)]
  have hMAP0 : symMAP p eta 0 = (1 + eta * (|h1 p| + |h2 p|)) / 4 := by
    unfold symMAP
    have hobs : ∀ obs : Bool,
        max4 (postQ p eta 0 obs) = (1 + eta * (|h1 p| + |h2 p|)) / 4 := by
      intro obs
      have hfun : postQ p eta 0 obs =
          fun q => (1 / 4 : ℝ) * (1 + eta * ((boolSign obs * h1 p) * grayU q -
            (boolSign obs * h2 p) * grayB q)) := by
        ext q; rw [postQ_port0 hp]; ring
      rw [hfun, max4_affine eta (boolSign obs * h1 p) (boolSign obs * h2 p) heta0]
      rw [abs_boolSign_mul, abs_boolSign_mul]
    rw [Fintype.sum_bool]
    rw [obsProb_eq_half hp, obsProb_eq_half hp, hobs true, hobs false]
    ring
  have hMAP1 : symMAP p eta 1 = (1 + eta * (|h1 p| + |h2 p|)) / 4 := by
    rw [← hMAP0]
    exact (hF_eq max4 max4_perm).symm
  refine ⟨hshift, hMAP0, hMAP1, hF_eq, ?_, ?_, ?_⟩
  · exact hF_eq nllScore nllScore_perm_invariant
  · exact hF_eq brierScore brierScore_perm_invariant
  · exact hF_eq top1Score top1Score_perm_invariant

/-- Mismatched soft bit MSE when decoding with surrogate moment `h_tilde`. -/
def mismatchedBitMSE (p : Fin 4 → ℝ) (eta : ℝ) (port : Fin 2) (h_tilde : ℝ) : ℝ :=
  ∑ obs : Bool, obsProb p eta port obs *
    ∑ q : Fin 4, postQ p eta port obs q * (bitQ q - boolSign obs * eta * h_tilde) ^ 2

/-- Root Theorem 4 (`positive_scale_hard_invariant`): Positive scaling `(h1, h2) ↦ (κ h1, κ h2)`
(`κ > 0`) preserves port routing order, hard decision sign, and bit BER with zero loss, while
mismatched soft MSE excess equals `η^2 (h̃ - h)^2`. -/
theorem positive_scale_hard_invariant {p : Fin 4 → ℝ} (hp : IsProb4 p)
    {eta : ℝ} (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1)
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ((|kappa * h1 p| < |kappa * h2 p| ↔ |h1 p| < |h2 p|) ∧
     (|kappa * h2 p| ≤ |kappa * h1 p| ↔ |h2 p| ≤ |h1 p|) ∧
     (if |kappa * h2 p| ≤ |kappa * h1 p| then (0 : Fin 2) else 1) = guidedPort p) ∧
    (∀ (port : Fin 2) (obs : Bool),
      Real.sign (boolSign obs * eta * (kappa * hPort p port)) =
        Real.sign (boolSign obs * eta * hPort p port) ∧
      (if 0 ≤ boolSign obs * eta * (kappa * hPort p port) then (1 : ℝ) else -1) =
        bitDecision p eta port obs) ∧
    (let routedPort := if |kappa * h2 p| ≤ |kappa * h1 p| then (0 : Fin 2) else 1
     ∑ obs : Bool, obsProb p eta routedPort obs *
       bitErrGivenObs p eta routedPort obs
         (if 0 ≤ boolSign obs * eta * (kappa * hPort p routedPort) then 1 else -1) =
       bitBER p eta (guidedPort p)) ∧
    (∀ (port : Fin 2) (h_tilde : ℝ),
      mismatchedBitMSE p eta port h_tilde - bitMSE p eta port =
        eta ^ 2 * (h_tilde - hPort p port) ^ 2) := by
  have hord1 : |kappa * h1 p| < |kappa * h2 p| ↔ |h1 p| < |h2 p| := by
    rw [abs_mul, abs_mul, abs_of_pos hkappa]
    exact ⟨fun h => lt_of_mul_lt_mul_left h hkappa.le, fun h => mul_lt_mul_of_pos_left h hkappa⟩
  have hord2 : |kappa * h2 p| ≤ |kappa * h1 p| ↔ |h2 p| ≤ |h1 p| := by
    rw [abs_mul, abs_mul, abs_of_pos hkappa]
    exact ⟨fun h => le_of_mul_le_mul_left h hkappa, fun h => mul_le_mul_of_nonneg_left h hkappa.le⟩
  have hroute : (if |kappa * h2 p| ≤ |kappa * h1 p| then (0 : Fin 2) else 1) = guidedPort p := by
    unfold guidedPort
    simp only [hord2]
  have hdec : ∀ (port : Fin 2) (obs : Bool),
      Real.sign (boolSign obs * eta * (kappa * hPort p port)) =
        Real.sign (boolSign obs * eta * hPort p port) ∧
      (if 0 ≤ boolSign obs * eta * (kappa * hPort p port) then (1 : ℝ) else -1) =
        bitDecision p eta port obs := by
    intro port obs
    have hmul : boolSign obs * eta * (kappa * hPort p port) =
        kappa * (boolSign obs * eta * hPort p port) := by ring
    constructor
    · rw [hmul]
      rcases lt_trichotomy (boolSign obs * eta * hPort p port) 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt, Real.sign_of_neg (mul_neg_of_pos_of_neg hkappa hlt)]
      · rw [heq, mul_zero, Real.sign_zero]
      · rw [Real.sign_of_pos hgt, Real.sign_of_pos (mul_pos hkappa hgt)]
    · rw [hmul]
      simp only [mul_nonneg_iff_of_pos_left hkappa]
      unfold bitDecision
      rw [(port_bit_risk_exact hp heta0 heta1 port).1 obs]
  have hBER_zero_loss :
      (let routedPort := if |kappa * h2 p| ≤ |kappa * h1 p| then (0 : Fin 2) else 1
       ∑ obs : Bool, obsProb p eta routedPort obs *
         bitErrGivenObs p eta routedPort obs
           (if 0 ≤ boolSign obs * eta * (kappa * hPort p routedPort) then 1 else -1) =
         bitBER p eta (guidedPort p)) := by
    dsimp only
    rw [hroute]
    unfold bitBER
    refine Finset.sum_congr rfl fun obs _ => ?_
    rw [(hdec (guidedPort p) obs).2]
  have hmismatch : ∀ (port : Fin 2) (h_tilde : ℝ),
      mismatchedBitMSE p eta port h_tilde - bitMSE p eta port =
        eta ^ 2 * (h_tilde - hPort p port) ^ 2 := by
    intro port h_tilde
    have hmse_port : bitMSE p eta port = 1 - eta ^ 2 * (hPort p port) ^ 2 :=
      (port_bit_risk_exact hp heta0 heta1 port).2.1
    rw [hmse_port]
    unfold mismatchedBitMSE
    rw [Fintype.sum_bool]
    simp only [obsProb_eq_half hp, Fin.sum_univ_four]
    rcases Fin.exists_fin_two.mp ⟨port, rfl⟩ with h0 | h1p
    · rw [h0, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp,
          postQ_port0 hp, postQ_port0 hp, postQ_port0 hp, postQ_port0 hp]
      simp only [hPort, ↓reduceIte]
      norm_num [bitQ, grayU, grayB, boolSign]
      ring
    · rw [h1p, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp,
          postQ_port1 hp, postQ_port1 hp, postQ_port1 hp, postQ_port1 hp]
      simp only [hPort, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      norm_num [bitQ, grayU, grayB, boolSign]
      ring
  exact ⟨⟨hord1, hord2, hroute⟩, hdec, hBER_zero_loss, hmismatch⟩

/-- Symmetric quaternary drift kernel on `Fin 4` with persistence `cp ∈ [0, 1]`. -/
def driftKer (cp : ℝ) (d : Fin 4) : ℝ :=
  if d = 0 then cp + (1 - cp) / 4 else (1 - cp) / 4

/-- Convolution of `portKer eta` with `driftKer cp`. -/
def driftedPortKer (cp eta : ℝ) (port : Fin 2) (obs : Bool) (w : Fin 4) : ℝ :=
  ∑ d : Fin 4, driftKer cp d * portKer eta port obs (w + d)

lemma sum_portBit_add (port : Fin 2) (w : Fin 4) :
    ∑ d : Fin 4, portBit port (w + d) = 0 := by
  rw [Fin.sum_univ_four]
  fin_cases port <;> fin_cases w <;> norm_num [portBit, grayU, grayB, re4, im4]

/-- Root Theorem 5 (`walk_no_crosstalk`): Symmetric quaternary drift scales bias to `cp * eta`
with zero crosstalk between `grayU` and `grayB`, preserving both bit risk formulas and
full-symbol permutation zero gap. -/
theorem walk_no_crosstalk {p : Fin 4 → ℝ} (hp : IsProb4 p)
    {cp eta : ℝ} (hcp0 : 0 ≤ cp) (hcp1 : cp ≤ 1) (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) :
    (∀ d : Fin 4, 0 ≤ driftKer cp d) ∧
    (∑ d : Fin 4, driftKer cp d = 1) ∧
    (∀ port : Fin 2, ∀ obs : Bool, ∀ w : Fin 4,
      driftedPortKer cp eta port obs w = portKer (cp * eta) port obs w) ∧
    (0 ≤ cp * eta ∧ cp * eta ≤ 1) ∧
    (∀ port : Fin 2,
      (∀ obs : Bool, bitMean p (cp * eta) port obs = boolSign obs * (cp * eta) * hPort p port) ∧
      bitMSE p (cp * eta) port = 1 - (cp * eta) ^ 2 * (hPort p port) ^ 2 ∧
      bitBER p (cp * eta) port = (1 - (cp * eta) * |hPort p port|) / 2) ∧
    (symMAP p (cp * eta) 0 = (1 + (cp * eta) * (|h1 p| + |h2 p|)) / 4 ∧
     symMAP p (cp * eta) 1 = (1 + (cp * eta) * (|h1 p| + |h2 p|)) / 4 ∧
     ∀ F : (Fin 4 → ℝ) → ℝ,
       (∀ (σ : Equiv.Perm (Fin 4)) (μ : Fin 4 → ℝ), F (fun q => μ (σ q)) = F μ) →
       (∑ obs : Bool, obsProb p (cp * eta) 0 obs * F (postQ p (cp * eta) 0 obs)) =
       (∑ obs : Bool, obsProb p (cp * eta) 1 obs * F (postQ p (cp * eta) 1 obs))) := by
  have hdrift_nonneg : ∀ d : Fin 4, 0 ≤ driftKer cp d := by
    intro d
    unfold driftKer
    fin_cases d <;> norm_num <;> linarith
  have hdrift_sum : ∑ d : Fin 4, driftKer cp d = 1 := by
    unfold driftKer
    rw [Fin.sum_univ_four]
    norm_num
    ring
  have hconv : ∀ port : Fin 2, ∀ obs : Bool, ∀ w : Fin 4,
      driftedPortKer cp eta port obs w = portKer (cp * eta) port obs w := by
    intro port obs w
    unfold driftedPortKer driftKer portKer
    rw [Fin.sum_univ_four]
    fin_cases port <;> fin_cases obs <;> fin_cases w <;>
      norm_num [portBit, grayU, grayB, re4, im4, boolSign] <;> ring
  have heff0 : 0 ≤ cp * eta := mul_nonneg hcp0 heta0
  have heff1 : cp * eta ≤ 1 := by
    calc cp * eta ≤ 1 * eta := mul_le_mul_of_nonneg_right hcp1 heta0
      _ = eta := one_mul eta
      _ ≤ 1 := heta1
  have hbit : ∀ port : Fin 2,
      (∀ obs : Bool, bitMean p (cp * eta) port obs = boolSign obs * (cp * eta) * hPort p port) ∧
      bitMSE p (cp * eta) port = 1 - (cp * eta) ^ 2 * (hPort p port) ^ 2 ∧
      bitBER p (cp * eta) port = (1 - (cp * eta) * |hPort p port|) / 2 := by
    intro port
    have h := port_bit_risk_exact hp heff0 heff1 port
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hsym := full_symbol_perm_zero_gap hp heff0 heff1
  exact ⟨hdrift_nonneg, hdrift_sum, hconv, ⟨heff0, heff1⟩, hbit,
    ⟨hsym.2.1, hsym.2.2.1, hsym.2.2.2.1⟩⟩

/-! ## Section 3: Continuous Gaussian & Circle Root Theorems (R3) -/

/-- Standard 1D Gaussian probability density function. -/
def stdGaussPDF (z : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-z ^ 2 / 2)

/-- Standard 1D Gaussian cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(t) dt`. -/
def Phi (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, stdGaussPDF t

lemma stdGaussPDF_eq_gaussianPDFReal (z : ℝ) :
    stdGaussPDF z = ProbabilityTheory.gaussianPDFReal 0 1 z := by
  simp [stdGaussPDF, ProbabilityTheory.gaussianPDFReal, one_div]

lemma stdGaussPDF_neg (t : ℝ) : stdGaussPDF (-t) = stdGaussPDF t := by
  simp [stdGaussPDF]

lemma integrable_stdGaussPDF : MeasureTheory.Integrable stdGaussPDF := by
  have h : stdGaussPDF = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext stdGaussPDF_eq_gaussianPDFReal
  rw [h]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

lemma integral_stdGaussPDF : ∫ t : ℝ, stdGaussPDF t = 1 := by
  have h : stdGaussPDF = ProbabilityTheory.gaussianPDFReal 0 1 :=
    funext stdGaussPDF_eq_gaussianPDFReal
  rw [h]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

lemma integral_Ioi_stdGaussPDF (a : ℝ) :
    ∫ t in Set.Ioi a, stdGaussPDF t = 1 - Phi a := by
  have hadd := MeasureTheory.integral_add_compl (s := Set.Iic a) measurableSet_Iic integrable_stdGaussPDF
  rw [Set.compl_Iic] at hadd
  change Phi a + ∫ t in Set.Ioi a, stdGaussPDF t = ∫ t : ℝ, stdGaussPDF t at hadd
  rw [integral_stdGaussPDF] at hadd
  linarith

lemma Phi_neg (x : ℝ) : Phi (-x) = 1 - Phi x := by
  unfold Phi
  have hneg : (∫ t in Set.Iic (-x), stdGaussPDF t) =
      ∫ t in Set.Iic (-x), stdGaussPDF (-t) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
    exact (stdGaussPDF_neg t).symm
  rw [hneg, integral_comp_neg_Iic (-x) stdGaussPDF, neg_neg]
  exact integral_Ioi_stdGaussPDF x

/-- Root Theorem 6 (`threshold_gaussian_port_bias`): Threshold sign probability bias
for `Y = 2 - √2 u + τ Z` (`Z ~ N(0,1)`, `τ > 0`). -/
theorem threshold_gaussian_port_bias
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {Z : Ω → ℝ} (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P)
    {tau : ℝ} (htau : 0 < tau) (u : ℝ) :
    let Y : Ω → ℝ := fun ω => 2 - Real.sqrt 2 * u + tau * Z ω
    (P {ω | 0 < 2 - Y ω}).toReal - (P {ω | 2 - Y ω < 0}).toReal =
      2 * Phi (Real.sqrt 2 * u / tau) - 1 ∧
    (u = 1 → (P {ω | 0 < 2 - Y ω}).toReal - (P {ω | 2 - Y ω < 0}).toReal =
      2 * Phi (Real.sqrt 2 / tau) - 1) ∧
    (u = -1 → (P {ω | 0 < 2 - Y ω}).toReal - (P {ω | 2 - Y ω < 0}).toReal =
      -(2 * Phi (Real.sqrt 2 / tau) - 1)) := by
  intro Y
  set a : ℝ := Real.sqrt 2 * u / tau
  have hset_pos : {ω | 0 < 2 - Y ω} = Z ⁻¹' Set.Iio a := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, Y, a]
    constructor <;> intro h
    · exact (lt_div_iff₀ htau).mpr (by linarith)
    · have := (lt_div_iff₀ htau).mp h
      linarith
  have hset_neg : {ω | 2 - Y ω < 0} = Z ⁻¹' Set.Ioi a := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Y, a]
    constructor <;> intro h
    · exact (div_lt_iff₀ htau).mpr (by linarith)
    · have := (div_lt_iff₀ htau).mp h
      linarith
  have hp_pos : (P {ω | 0 < 2 - Y ω}).toReal = Phi a := by
    rw [hset_pos, ← MeasureTheory.Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iio,
      hZ.map_eq, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero]
    have hnonneg : 0 ≤ ∫ x in Set.Iio a, ProbabilityTheory.gaussianPDFReal 0 1 x :=
      MeasureTheory.setIntegral_nonneg measurableSet_Iio fun x _ =>
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
    rw [ENNReal.toReal_ofReal hnonneg]
    have h_ae := MeasureTheory.integral_Iic_eq_integral_Iio
      (f := stdGaussPDF) (μ := MeasureTheory.volume) (x := a)
    unfold Phi
    rw [h_ae]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun t _ => ?_
    exact (stdGaussPDF_eq_gaussianPDFReal t).symm
  have hp_neg : (P {ω | 2 - Y ω < 0}).toReal = 1 - Phi a := by
    rw [hset_neg, ← MeasureTheory.Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi,
      hZ.map_eq, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero]
    have hnonneg : 0 ≤ ∫ x in Set.Ioi a, ProbabilityTheory.gaussianPDFReal 0 1 x :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun x _ =>
        ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
    rw [ENNReal.toReal_ofReal hnonneg, ← integral_Ioi_stdGaussPDF a]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    exact (stdGaussPDF_eq_gaussianPDFReal t).symm
  have hmain : (P {ω | 0 < 2 - Y ω}).toReal - (P {ω | 2 - Y ω < 0}).toReal = 2 * Phi a - 1 := by
    rw [hp_pos, hp_neg]
    ring
  refine ⟨hmain, ?_, ?_⟩
  · intro hu
    rw [hmain]
    dsimp [a]
    rw [hu, mul_one]
  · intro hu
    rw [hmain]
    have ha : a = -(Real.sqrt 2 / tau) := by dsimp [a]; rw [hu]; ring
    rw [ha, Phi_neg]
    ring

lemma theta_coeff_sq_sum (theta : ℝ) :
    (Real.cos theta + Real.sin theta) ^ 2 + (Real.cos theta - Real.sin theta) ^ 2 = 2 := by
  ring_nf
  linear_combination 2 * Real.cos_sq_add_sin_sq theta

lemma theta_coeff_half_le_one (theta : ℝ) :
    (Real.cos theta + Real.sin theta) ^ 2 / 2 ≤ 1 := by
  have h := theta_coeff_sq_sum theta
  have hsq : 0 ≤ (Real.cos theta - Real.sin theta) ^ 2 := sq_nonneg _
  linarith

lemma garbling_variance_identity (theta tau : ℝ) :
    ((Real.cos theta + Real.sin theta) / Real.sqrt 2) ^ 2 * tau ^ 2 +
      (tau * Real.sqrt (1 - (Real.cos theta + Real.sin theta) ^ 2 / 2)) ^ 2 = tau ^ 2 := by
  have hle : 0 ≤ 1 - (Real.cos theta + Real.sin theta) ^ 2 / 2 :=
    sub_nonneg.mpr (theta_coeff_half_le_one theta)
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hle]
  ring

/-- Explicit 1D Gaussian density convolution integral for strictly positive variances. -/
lemma gaussianPDFReal_conv_integral (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (x : ℝ) :
    ∫ t : ℝ, ProbabilityTheory.gaussianPDFReal m₁ v₁ (x - t) *
        ProbabilityTheory.gaussianPDFReal m₂ v₂ t =
      ProbabilityTheory.gaussianPDFReal (m₁ + m₂) (v₁ + v₂) x := by
  have hr₁ : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hr₂ : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  set r₁ : ℝ := (v₁ : ℝ)
  set r₂ : ℝ := (v₂ : ℝ)
  set α : ℝ := (r₁ + r₂) / (2 * r₁ * r₂)
  set μt : ℝ := (r₂ * (x - m₁) + r₁ * m₂) / (r₁ + r₂)
  set E0 : ℝ := -(x - (m₁ + m₂)) ^ 2 / (2 * (r₁ + r₂))
  have hα : 0 < α := by positivity
  have h_exp : ∀ t : ℝ,
      -(x - t - m₁) ^ 2 / (2 * r₁) + -(t - m₂) ^ 2 / (2 * r₂) =
        E0 - α * (t - μt) ^ 2 := by
    intro t
    dsimp [α, μt, E0]
    field_simp
    ring
  have h_integrand : ∀ t : ℝ,
      ProbabilityTheory.gaussianPDFReal m₁ v₁ (x - t) *
          ProbabilityTheory.gaussianPDFReal m₂ v₂ t =
        ((Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹ *
          Real.exp E0) * Real.exp (-α * (t - μt) ^ 2) := by
    intro t
    simp only [ProbabilityTheory.gaussianPDFReal]
    calc (Real.sqrt (2 * Real.pi * r₁))⁻¹ * Real.exp (-(x - t - m₁) ^ 2 / (2 * r₁)) *
          ((Real.sqrt (2 * Real.pi * r₂))⁻¹ * Real.exp (-(t - m₂) ^ 2 / (2 * r₂)))
        = ((Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹) *
            (Real.exp (-(x - t - m₁) ^ 2 / (2 * r₁)) * Real.exp (-(t - m₂) ^ 2 / (2 * r₂))) := by ring
      _ = ((Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹) *
            Real.exp (-(x - t - m₁) ^ 2 / (2 * r₁) + -(t - m₂) ^ 2 / (2 * r₂)) := by
            rw [← Real.exp_add]
      _ = ((Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹) *
            Real.exp (E0 + (-α * (t - μt) ^ 2)) := by
            rw [h_exp t, sub_eq_add_neg, neg_mul]
      _ = ((Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹ *
            Real.exp E0) * Real.exp (-α * (t - μt) ^ 2) := by
            rw [Real.exp_add]; ring
  simp_rw [h_integrand]
  rw [MeasureTheory.integral_const_mul]
  have h_shift : (∫ t : ℝ, Real.exp (-α * (t - μt) ^ 2)) = ∫ t : ℝ, Real.exp (-α * t ^ 2) :=
    MeasureTheory.integral_sub_right_eq_self (fun t => Real.exp (-α * t ^ 2)) μt
  rw [h_shift, integral_gaussian α]
  have h_pref :
      (Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹ *
          Real.sqrt (Real.pi / α) =
        (Real.sqrt (2 * Real.pi * (r₁ + r₂)))⁻¹ := by
    have hL_pos : 0 < (Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹ *
        Real.sqrt (Real.pi / α) := by positivity
    have hR_pos : 0 < (Real.sqrt (2 * Real.pi * (r₁ + r₂)))⁻¹ := by positivity
    have hsq :
        ((Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹ *
            Real.sqrt (Real.pi / α)) ^ 2 =
          ((Real.sqrt (2 * Real.pi * (r₁ + r₂)))⁻¹) ^ 2 := by
      rw [mul_pow, mul_pow, inv_pow, inv_pow, inv_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp [α]
      field_simp
    nlinarith
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_add]
  calc (Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹ *
        Real.exp E0 * Real.sqrt (Real.pi / α)
      = ((Real.sqrt (2 * Real.pi * r₁))⁻¹ * (Real.sqrt (2 * Real.pi * r₂))⁻¹ *
          Real.sqrt (Real.pi / α)) * Real.exp E0 := by ring
    _ = (Real.sqrt (2 * Real.pi * (r₁ + r₂)))⁻¹ * Real.exp E0 := by rw [h_pref]
    _ = (Real.sqrt (2 * Real.pi * (r₁ + r₂)))⁻¹ *
          Real.exp (-(x - (m₁ + m₂)) ^ 2 / (2 * (r₁ + r₂))) := rfl

/-- Root Theorem 7 (`matched_pure_bit_garbling`): S3 Blackwell garbling identity for `h2 = 0`,
proving the variance budget, exact Gaussian law of the garbled variable, mean, variance,
measure convolution identity, and positive-variance PDF convolution integral. -/
theorem matched_pure_bit_garbling
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {Z0 Z' : Ω → ℝ}
    (hZ0 : ProbabilityTheory.HasLaw Z0 (ProbabilityTheory.gaussianReal 0 1) P)
    (hZ' : ProbabilityTheory.HasLaw Z' (ProbabilityTheory.gaussianReal 0 1) P)
    (hIndep : ProbabilityTheory.IndepFun Z0 Z' P)
    (theta tau u b' : ℝ) (_htau : 0 < tau) :
    let a : ℝ := Real.cos theta + Real.sin theta
    let b : ℝ := Real.cos theta - Real.sin theta
    let S0 : Ω → ℝ := fun ω => Real.sqrt 2 * u + tau * Z0 ω
    let S_sim : Ω → ℝ := fun ω =>
      (a / Real.sqrt 2) * S0 ω + b * b' + tau * Real.sqrt (1 - a ^ 2 / 2) * Z' ω
    a ^ 2 + b ^ 2 = 2 ∧
    a ^ 2 / 2 ≤ 1 ∧
    ((a / Real.sqrt 2) ^ 2 * tau ^ 2 + (tau * Real.sqrt (1 - a ^ 2 / 2)) ^ 2 = tau ^ 2) ∧
    P.map S_sim = ProbabilityTheory.gaussianReal (a * u + b * b') (NNReal.mk (tau ^ 2) (sq_nonneg tau)) ∧
    (∫ ω, S_sim ω ∂P) = a * u + b * b' ∧
    ProbabilityTheory.variance S_sim P = tau ^ 2 ∧
    (ProbabilityTheory.gaussianReal (a * u) (NNReal.mk ((a / Real.sqrt 2 * tau) ^ 2) (sq_nonneg _))).conv
      (ProbabilityTheory.gaussianReal (b * b') (NNReal.mk ((tau * Real.sqrt (1 - a ^ 2 / 2)) ^ 2) (sq_nonneg _))) =
      ProbabilityTheory.gaussianReal (a * u + b * b') (NNReal.mk (tau ^ 2) (sq_nonneg tau)) ∧
    ((NNReal.mk ((a / Real.sqrt 2 * tau) ^ 2) (sq_nonneg _)) ≠ 0 →
     (NNReal.mk ((tau * Real.sqrt (1 - a ^ 2 / 2)) ^ 2) (sq_nonneg _)) ≠ 0 →
     ∀ x : ℝ,
       ∫ t : ℝ, ProbabilityTheory.gaussianPDFReal (a * u)
           (NNReal.mk ((a / Real.sqrt 2 * tau) ^ 2) (sq_nonneg _)) (x - t) *
           ProbabilityTheory.gaussianPDFReal (b * b')
           (NNReal.mk ((tau * Real.sqrt (1 - a ^ 2 / 2)) ^ 2) (sq_nonneg _)) t =
         ProbabilityTheory.gaussianPDFReal (a * u + b * b') (NNReal.mk (tau ^ 2) (sq_nonneg tau)) x) := by
  intro a b S0 S_sim
  have hsq : a ^ 2 + b ^ 2 = 2 := theta_coeff_sq_sum theta
  have hhalf : a ^ 2 / 2 ≤ 1 := theta_coeff_half_le_one theta
  have hvar_id : (a / Real.sqrt 2) ^ 2 * tau ^ 2 + (tau * Real.sqrt (1 - a ^ 2 / 2)) ^ 2 = tau ^ 2 :=
    garbling_variance_identity theta tau
  set c₁ : ℝ := a / Real.sqrt 2 * tau
  set c₂ : ℝ := tau * Real.sqrt (1 - a ^ 2 / 2)
  let v₁ : ℝ≥0 := NNReal.mk (c₁ ^ 2) (sq_nonneg c₁)
  let v₂ : ℝ≥0 := NNReal.mk (c₂ ^ 2) (sq_nonneg c₂)
  let vτ : ℝ≥0 := NNReal.mk (tau ^ 2) (sq_nonneg tau)
  have hc_sq : c₁ ^ 2 + c₂ ^ 2 = tau ^ 2 := by
    have : c₁ ^ 2 = (a / Real.sqrt 2) ^ 2 * tau ^ 2 := by dsimp [c₁]; ring
    rw [this]
    exact hvar_id
  have hv_add : v₁ + v₂ = vτ := by
    ext; exact hc_sq
  have h_sim_eq : S_sim = fun ω => (a * u + b * b') + (c₁ * Z0 ω + c₂ * Z' ω) := by
    ext ω
    dsimp [S_sim, S0, c₁, c₂]
    have hsqrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsqrt2]
    ring
  have hZ0_c : ProbabilityTheory.HasLaw (fun ω => c₁ * Z0 ω)
      (ProbabilityTheory.gaussianReal 0 v₁) P := by
    convert ProbabilityTheory.gaussianReal_const_mul hZ0 c₁ using 2 <;> simp [v₁]
  have hZ'_c : ProbabilityTheory.HasLaw (fun ω => c₂ * Z' ω)
      (ProbabilityTheory.gaussianReal 0 v₂) P := by
    convert ProbabilityTheory.gaussianReal_const_mul hZ' c₂ using 2 <;> simp [v₂]
  have hIndep_c : ProbabilityTheory.IndepFun (fun ω => c₁ * Z0 ω) (fun ω => c₂ * Z' ω) P :=
    hIndep.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have h_sum_map : P.map (fun ω => c₁ * Z0 ω + c₂ * Z' ω) =
      ProbabilityTheory.gaussianReal 0 vτ := by
    have hadd := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hIndep_c hZ0_c hZ'_c
    rw [zero_add, hv_add] at hadd
    exact hadd
  have h_sum_law : ProbabilityTheory.HasLaw (fun ω => c₁ * Z0 ω + c₂ * Z' ω)
      (ProbabilityTheory.gaussianReal 0 vτ) P :=
    ⟨(hZ0_c.aemeasurable.add hZ'_c.aemeasurable), h_sum_map⟩
  have h_sim_law : ProbabilityTheory.HasLaw S_sim
      (ProbabilityTheory.gaussianReal (a * u + b * b') vτ) P := by
    rw [h_sim_eq]
    convert ProbabilityTheory.gaussianReal_const_add h_sum_law (a * u + b * b') using 2
    ring
  have h_map : P.map S_sim = ProbabilityTheory.gaussianReal (a * u + b * b') vτ :=
    h_sim_law.map_eq
  have h_mean : (∫ ω, S_sim ω ∂P) = a * u + b * b' := by
    have h1 : (∫ ω, S_sim ω ∂P) = ∫ x, x ∂(P.map S_sim) :=
      (MeasureTheory.integral_map h_sim_law.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    rw [h1, h_map, ProbabilityTheory.integral_id_gaussianReal]
  have h_var : ProbabilityTheory.variance S_sim P = tau ^ 2 := by
    rw [← ProbabilityTheory.variance_id_map h_sim_law.aemeasurable, h_map,
      ProbabilityTheory.variance_id_gaussianReal]
    simp [vτ]
  have h_conv_law :
      (ProbabilityTheory.gaussianReal (a * u) v₁).conv
        (ProbabilityTheory.gaussianReal (b * b') v₂) =
        ProbabilityTheory.gaussianReal (a * u + b * b') vτ := by
    rw [ProbabilityTheory.gaussianReal_conv_gaussianReal, hv_add]
  have h_conv_pdf :
      ∀ (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (x : ℝ),
        ∫ t : ℝ, ProbabilityTheory.gaussianPDFReal (a * u) v₁ (x - t) *
            ProbabilityTheory.gaussianPDFReal (b * b') v₂ t =
          ProbabilityTheory.gaussianPDFReal (a * u + b * b') vτ x := by
    intro hv₁ hv₂ x
    have h := gaussianPDFReal_conv_integral (a * u) (b * b') hv₁ hv₂ x
    rwa [hv_add] at h
  exact ⟨hsq, hhalf, hvar_id, h_map, h_mean, h_var, h_conv_law, h_conv_pdf⟩

/-! ### R3.3: E2 Circular Mirror Witness (`same_marginals_joint_gain_half`) -/

/-- Uniform angle measure on `[0, 2π)`. -/
def unifAngle : MeasureTheory.Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ •
    MeasureTheory.volume.restrict (Set.Ico 0 (2 * Real.pi))

/-- 2D standard Gaussian measure `N(0, I_2)` on `ℝ × ℝ`. -/
def gauss2D : MeasureTheory.Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)

/-- Bernoulli mixture weight `Bernoulli(rho)` for `rho ∈ [0, 1]`. -/
def bernMix (rho : ℝ) : MeasureTheory.Measure Bool :=
  ENNReal.ofReal rho • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - rho) • MeasureTheory.Measure.dirac false

/-- Product sample space `(w, phi_X, phi_Ind, Z, b)` for the E2 circular mirror witness. -/
abbrev OmegaE2 := (ℝ × ℝ) × ℝ × ℝ × ℝ × Bool

/-- Joint probability measure `P_E2 rho` on `OmegaE2`. -/
def P_E2 (rho : ℝ) : MeasureTheory.Measure OmegaE2 :=
  gauss2D.prod (unifAngle.prod (unifAngle.prod ((ProbabilityTheory.gaussianReal 0 1).prod (bernMix rho))))

/-- Uniform unit-circle law `(cos φ, sin φ)` under `unifAngle`. -/
def circLaw : MeasureTheory.Measure (ℝ × ℝ) :=
  unifAngle.map (fun φ => (Real.cos φ, Real.sin φ))

/-- Dot product on `ℝ × ℝ`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Polar angle of `w ∈ ℝ × ℝ` via `Complex.arg`. -/
def argW (w : ℝ × ℝ) : ℝ := Complex.arg ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)

/-- Mirror angle `2 * arg w - phi_X mod 2π` in `[0, 2π)`. -/
def phiMirror (w : ℝ × ℝ) (phiX : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (2 * argW w - phiX)

/-- Gaussian vector `w ~ N(0, I_2)`. -/
def w_E2 (ω : OmegaE2) : ℝ × ℝ := ω.1

/-- Secret unit-circle vector `X = (cos phi_X, sin phi_X)`. -/
def X_E2 (ω : OmegaE2) : ℝ × ℝ := (Real.cos ω.2.1, Real.sin ω.2.1)

/-- Mixture angle `phi_M`. -/
def phiM_E2 (ω : OmegaE2) : ℝ := if ω.2.2.2.2 then phiMirror ω.1 ω.2.1 else ω.2.2.1

/-- Observed unit-circle vector `M = (cos phi_M, sin phi_M)`. -/
def M_E2 (ω : OmegaE2) : ℝ × ℝ := (Real.cos (phiM_E2 ω), Real.sin (phiM_E2 ω))

/-- Target scalar `L = X · w`. -/
def L_E2 (ω : OmegaE2) : ℝ := dot2 (X_E2 ω) ω.1

/-- Scalar feedback `Y = 2 * (M · w) + tau * Z`. -/
def Y_E2 (tau : ℝ) (ω : OmegaE2) : ℝ := 2 * dot2 (M_E2 ω) ω.1 + tau * ω.2.2.2.1

/-- Factorized marginal decoder `D_fact = 0` (since `E[X | M] = 0`). -/
def D_fact (_tau _y : ℝ) : ℝ := 0

/-- Optimal joint linear decoder `D_joint (rho, tau, Y) = rho * (2 * Y / (4 + tau^2))`. -/
def D_joint (rho tau y : ℝ) : ℝ := rho * (2 * y / (4 + tau ^ 2))

instance instFact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

instance instIsProbabilityMeasure_unifAngle : MeasureTheory.IsProbabilityMeasure unifAngle := by
  refine ⟨?_⟩
  rw [unifAngle, smul_apply]
  change (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (MeasureTheory.volume.restrict (Set.Ico 0 (2 * Real.pi))) Set.univ = 1
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

instance instIsProbabilityMeasure_gauss2D : MeasureTheory.IsProbabilityMeasure gauss2D := by
  unfold gauss2D
  infer_instance

instance instIsGaussian_gauss2D : ProbabilityTheory.IsGaussian gauss2D := by
  unfold gauss2D
  infer_instance

instance instIsProbabilityMeasure_circLaw : MeasureTheory.IsProbabilityMeasure circLaw := by
  refine ⟨?_⟩
  rw [circLaw, MeasureTheory.Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp

lemma isProbabilityMeasure_bernMix {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (bernMix rho) := by
  refine ⟨?_⟩
  simp only [bernMix, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hrho.1 (sub_nonneg.mpr hrho.2)]
  simp

lemma measurable_argW : Measurable argW := by
  have h1 : Measurable fun w : ℝ × ℝ => (w.1 : ℂ) + (w.2 : ℂ) * Complex.I := by fun_prop
  have harg : Measurable Complex.arg := by
    unfold Complex.arg
    refine Measurable.ite (measurableSet_le measurable_const Complex.measurable_re) ?_ ?_
    · fun_prop
    · refine Measurable.ite (measurableSet_le measurable_const Complex.measurable_im) ?_ ?_ <;> fun_prop
  exact harg.comp h1

lemma measurable_floor_real : Measurable (Int.floor : ℝ → ℤ) := by
  refine measurable_to_countable' fun n => ?_
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Int.floor_eq_iff]
  rw [hpre]
  exact measurableSet_Ico

lemma measurable_toIcoMod_two_pi : Measurable (toIcoMod Real.two_pi_pos 0) := by
  have h : toIcoMod Real.two_pi_pos 0 =
      fun x : ℝ => 0 + (2 * Real.pi) * Int.fract ((x - 0) / (2 * Real.pi)) := by
    ext x
    rw [toIcoMod_eq_add_fract_mul Real.two_pi_pos 0 x, mul_comm (2 * Real.pi)]
  rw [h]
  have hfract : Measurable (Int.fract : ℝ → ℝ) := by
    unfold Int.fract
    have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
    exact measurable_id.sub (hcast.comp measurable_floor_real)
  exact measurable_const.add (measurable_const.mul (hfract.comp ((measurable_id.sub measurable_const).div_const _)))

lemma measurable_phiMirror : Measurable (fun p : (ℝ × ℝ) × ℝ => phiMirror p.1 p.2) :=
  measurable_toIcoMod_two_pi.comp ((measurable_const.mul (measurable_argW.comp measurable_fst)).sub measurable_snd)

lemma measurable_X_E2 : Measurable X_E2 := by
  unfold X_E2; fun_prop

lemma measurable_w_E2 : Measurable w_E2 := by
  unfold w_E2; fun_prop

private lemma measurable_if_bool {α : Type*} [MeasurableSpace α]
    (b : α → Bool) (hb : Measurable b)
    (f g : α → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => if b a then f a else g a) := by
  have hset : MeasurableSet {a : α | b a = true} := hb (measurableSet_singleton true)
  exact Measurable.ite hset hf hg

lemma measurable_phiMirror_comp {α : Type*} [MeasurableSpace α]
    {w : α → ℝ × ℝ} {x : α → ℝ} (hw : Measurable w) (hx : Measurable x) :
    Measurable (fun a => phiMirror (w a) (x a)) :=
  measurable_toIcoMod_two_pi.comp ((measurable_const.mul (measurable_argW.comp hw)).sub hx)

lemma measurable_phiM_E2 : Measurable phiM_E2 := by
  have hw : Measurable (fun ω : OmegaE2 => ω.1) := by fun_prop
  have hx : Measurable (fun ω : OmegaE2 => ω.2.1) := by fun_prop
  have h2 : Measurable (fun ω : OmegaE2 => phiMirror ω.1 ω.2.1) :=
    measurable_phiMirror_comp hw hx
  have h1 : Measurable (fun ω : OmegaE2 => ω.2.2.1) := by fun_prop
  have hb : Measurable (fun ω : OmegaE2 => ω.2.2.2.2) := by fun_prop
  exact measurable_if_bool (fun ω : OmegaE2 => ω.2.2.2.2) hb _ _ h2 h1

lemma measurable_M_E2 : Measurable M_E2 := by
  unfold M_E2
  exact (Real.measurable_cos.comp measurable_phiM_E2).prodMk
    (Real.measurable_sin.comp measurable_phiM_E2)

lemma measurable_L_E2 : Measurable L_E2 := by
  unfold L_E2 dot2 X_E2
  fun_prop

lemma measurable_Y_E2 (tau : ℝ) : Measurable (Y_E2 tau) := by
  unfold Y_E2 dot2
  have hm1 : Measurable (fun ω : OmegaE2 => (M_E2 ω).1) := measurable_fst.comp measurable_M_E2
  have hm2 : Measurable (fun ω : OmegaE2 => (M_E2 ω).2) := measurable_snd.comp measurable_M_E2
  fun_prop

lemma cos_phiMirror (w : ℝ × ℝ) (φ : ℝ) :
    Real.cos (phiMirror w φ) = Real.cos (2 * argW w - φ) := by
  unfold phiMirror
  rw [← Real.Angle.cos_coe, Real.Angle.coe_toIcoMod, Real.Angle.cos_coe]

lemma sin_phiMirror (w : ℝ × ℝ) (φ : ℝ) :
    Real.sin (phiMirror w φ) = Real.sin (2 * argW w - φ) := by
  unfold phiMirror
  rw [← Real.Angle.sin_coe, Real.Angle.coe_toIcoMod, Real.Angle.sin_coe]

/-- Exact geometric reflection identity: mirroring `φ` across `argW w` preserves the inner
product `u · w` for every `w : ℝ × ℝ`. -/
lemma dot2_mirror (w : ℝ × ℝ) (φ : ℝ) :
    dot2 (Real.cos (phiMirror w φ), Real.sin (phiMirror w φ)) w =
      dot2 (Real.cos φ, Real.sin φ) w := by
  unfold dot2
  rw [cos_phiMirror, sin_phiMirror]
  set z : ℂ := (w.1 : ℂ) + (w.2 : ℂ) * Complex.I
  have hw1 : ‖z‖ * Real.cos (argW w) = w.1 := by
    simp [z, argW]
  have hw2 : ‖z‖ * Real.sin (argW w) = w.2 := by
    simp [z, argW]
  rw [← hw1, ← hw2]
  calc Real.cos (2 * argW w - φ) * (‖z‖ * Real.cos (argW w)) +
        Real.sin (2 * argW w - φ) * (‖z‖ * Real.sin (argW w))
      = ‖z‖ * (Real.cos (2 * argW w - φ) * Real.cos (argW w) +
          Real.sin (2 * argW w - φ) * Real.sin (argW w)) := by ring
    _ = ‖z‖ * Real.cos ((2 * argW w - φ) - argW w) := by rw [← Real.cos_sub]
    _ = ‖z‖ * Real.cos (argW w - φ) := by ring_nf
    _ = ‖z‖ * (Real.cos (argW w) * Real.cos φ + Real.sin (argW w) * Real.sin φ) := by
          rw [Real.cos_sub]
    _ = Real.cos φ * (‖z‖ * Real.cos (argW w)) + Real.sin φ * (‖z‖ * Real.sin (argW w)) := by
          ring

lemma lintegral_unifAngle_eq {f : ℝ → ℝ≥0∞} :
    ∫⁻ φ, f φ ∂unifAngle =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f φ := by
  rw [unifAngle, MeasureTheory.lintegral_smul_measure, smul_eq_mul]

lemma lintegral_unifAngle_circle_sub (c : ℝ) {f : ℝ × ℝ → ℝ≥0∞} :
    ∫⁻ φ, f (Real.cos (c - φ), Real.sin (c - φ)) ∂unifAngle =
      ∫⁻ φ, f (Real.cos φ, Real.sin φ) ∂unifAngle := by
  let toAngle : AddCircle (2 * Real.pi) → Real.Angle := id
  let F : AddCircle (2 * Real.pi) → ℝ≥0∞ :=
    fun α => f (Real.Angle.cos (toAngle α), Real.Angle.sin (toAngle α))
  have h1 : (fun φ : ℝ => f (Real.cos (c - φ), Real.sin (c - φ))) =
      fun φ : ℝ => F ((c : AddCircle (2 * Real.pi)) - (φ : AddCircle (2 * Real.pi))) := by
    ext φ
    have hsub : toAngle ((c : AddCircle (2 * Real.pi)) - (φ : AddCircle (2 * Real.pi))) =
        ((c - φ : ℝ) : Real.Angle) := rfl
    change f (Real.Angle.cos ((c - φ : ℝ) : Real.Angle),
        Real.Angle.sin ((c - φ : ℝ) : Real.Angle)) =
      F ((c : AddCircle (2 * Real.pi)) - (φ : AddCircle (2 * Real.pi)))
    rw [← hsub]
  have h2 : (fun φ : ℝ => f (Real.cos φ, Real.sin φ)) =
      fun φ : ℝ => F (φ : AddCircle (2 * Real.pi)) := by
    ext φ; rfl
  have hIco : Set.Ico (0 : ℝ) (2 * Real.pi) =ᵐ[MeasureTheory.volume] Set.Ioc 0 (2 * Real.pi) :=
    MeasureTheory.Ico_ae_eq_Ioc' (by simp) (by simp)
  have hpre1 :
      (∫⁻ φ in Set.Ioc 0 (2 * Real.pi),
          F ((c : AddCircle (2 * Real.pi)) - (φ : AddCircle (2 * Real.pi)))) =
        ∫⁻ α : AddCircle (2 * Real.pi), F ((c : AddCircle (2 * Real.pi)) - α) := by
    have hp := AddCircle.lintegral_preimage (2 * Real.pi) 0
      (fun α : AddCircle (2 * Real.pi) => F ((c : AddCircle (2 * Real.pi)) - α))
    rw [zero_add] at hp
    exact hp
  have hpre2 :
      (∫⁻ φ in Set.Ioc 0 (2 * Real.pi), F (φ : AddCircle (2 * Real.pi))) =
        ∫⁻ α : AddCircle (2 * Real.pi), F α := by
    have hp := AddCircle.lintegral_preimage (2 * Real.pi) 0 F
    rw [zero_add] at hp
    exact hp
  have h_eq :
      (∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (Real.cos (c - φ), Real.sin (c - φ))) =
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (Real.cos φ, Real.sin φ) := by
    rw [h1, h2, MeasureTheory.setLIntegral_congr hIco, MeasureTheory.setLIntegral_congr hIco,
      hpre1, hpre2]
    exact MeasureTheory.lintegral_sub_left_eq_self F (c : AddCircle (2 * Real.pi))
  rw [lintegral_unifAngle_eq, lintegral_unifAngle_eq, h_eq]

lemma lintegral_gauss2D_circle_mirror (c : ℝ) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (Real.cos (2 * argW w - c), Real.sin (2 * argW w - c)) ∂gauss2D =
      ∫⁻ φ, f (Real.cos φ, Real.sin φ) ∂unifAngle := by
  let toAngle : AddCircle (2 * Real.pi) → Real.Angle := id
  let F : AddCircle (2 * Real.pi) → ℝ≥0∞ :=
    fun α => f (Real.Angle.cos (toAngle α), Real.Angle.sin (toAngle α))
  have hgauss : gauss2D =
      MeasureTheory.volume.withDensity
        (fun w : ℝ × ℝ => ProbabilityTheory.gaussianPDF 0 1 w.1 *
          ProbabilityTheory.gaussianPDF 0 1 w.2) := by
    unfold gauss2D
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact MeasureTheory.prod_withDensity
      (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)
      (ProbabilityTheory.measurable_gaussianPDF 0 1)
      (ProbabilityTheory.measurable_gaussianPDF 0 1)
  let radPDF : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2))
  have hrad_eq : ∀ r θ : ℝ,
      ProbabilityTheory.gaussianPDF 0 1 (r * Real.cos θ) *
          ProbabilityTheory.gaussianPDF 0 1 (r * Real.sin θ) =
        radPDF r := by
    intro r θ
    simp only [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDFReal,
      NNReal.coe_one, mul_one, sub_zero, radPDF]
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine congrArg ENNReal.ofReal ?_
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r * Real.cos θ) ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / 2))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(r * Real.cos θ) ^ 2 / 2) * Real.exp (-(r * Real.sin θ) ^ 2 / 2)) := by
            ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) / 2) := by
            rw [← mul_inv, Real.mul_self_sqrt hpi, ← Real.exp_add]
            congr 2; ring
      _ = (2 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 2) := by
            have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
              calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
                  = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
                _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
                _ = r ^ 2 := mul_one _
            rw [hsq]
  have hfactor : ∀ (g : ℝ × ℝ → ℝ≥0∞), Measurable g →
      (∫⁻ w, g (Real.cos (2 * argW w - c), Real.sin (2 * argW w - c)) ∂gauss2D) =
        (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * radPDF r) *
          (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            g (Real.cos (2 * θ - c), Real.sin (2 * θ - c))) := by
    intro g hg
    have hg_meas : Measurable (fun w : ℝ × ℝ =>
        g (Real.cos (2 * argW w - c), Real.sin (2 * argW w - c))) := by
      refine hg.comp ?_
      exact (Real.measurable_cos.comp ((measurable_const.mul measurable_argW).sub measurable_const)).prodMk
        (Real.measurable_sin.comp ((measurable_const.mul measurable_argW).sub measurable_const))
    have hd_meas : Measurable (fun w : ℝ × ℝ =>
        ProbabilityTheory.gaussianPDF 0 1 w.1 * ProbabilityTheory.gaussianPDF 0 1 w.2) :=
      ((ProbabilityTheory.measurable_gaussianPDF 0 1).comp measurable_fst).mul
        ((ProbabilityTheory.measurable_gaussianPDF 0 1).comp measurable_snd)
    rw [hgauss, MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hd_meas hg_meas]
    rw [← lintegral_comp_polarCoord_symm]
    have hpolar_congr :
        (∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 •
              ((fun w : ℝ × ℝ =>
                  ProbabilityTheory.gaussianPDF 0 1 w.1 * ProbabilityTheory.gaussianPDF 0 1 w.2) *
                (fun w : ℝ × ℝ =>
                  g (Real.cos (2 * argW w - c), Real.sin (2 * argW w - c))))
                (polarCoord.symm p)) =
          ∫⁻ p in polarCoord.target,
            (ENNReal.ofReal p.1 * radPDF p.1) *
              g (Real.cos (2 * p.2 - c), Real.sin (2 * p.2 - c)) := by
      refine MeasureTheory.setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_
      intro p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : p.2 ∈ Set.Ioc (-Real.pi) Real.pi := ⟨hp.2.1, hp.2.2.le⟩
      have harg : argW (p.1 * Real.cos p.2, p.1 * Real.sin p.2) = p.2 := by
        unfold argW
        have hcast : (((p.1 * Real.cos p.2 : ℝ) : ℂ) + ((p.1 * Real.sin p.2 : ℝ) : ℂ) * Complex.I) =
            (p.1 : ℂ) * (Complex.cos p.2 + Complex.sin p.2 * Complex.I) := by
          push_cast; ring
        rw [hcast]
        exact Complex.arg_mul_cos_add_sin_mul_I hp1 hp2
      simp only [Pi.mul_apply, polarCoord_symm_apply, smul_eq_mul]
      rw [hrad_eq p.1 p.2, harg, mul_assoc]
    rw [hpolar_congr, polarCoord_target, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
      ← MeasureTheory.Measure.prod_restrict]
    let fr : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r * radPDF r
    let fθ : ℝ → ℝ≥0∞ := fun θ => g (Real.cos (2 * θ - c), Real.sin (2 * θ - c))
    have hfr : Measurable fr := by
      unfold fr radPDF
      fun_prop
    have hfθ : Measurable fθ :=
      hg.comp ((Real.measurable_cos.comp ((measurable_const.mul measurable_id).sub measurable_const)).prodMk
        (Real.measurable_sin.comp ((measurable_const.mul measurable_id).sub measurable_const)))
    change (∫⁻ p : ℝ × ℝ, fr p.1 * fθ p.2
        ∂((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
          (MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi)))) =
      (∫⁻ r, fr r ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) *
        (∫⁻ θ, fθ θ ∂(MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi)))
    exact MeasureTheory.lintegral_prod_mul hfr.aemeasurable hfθ.aemeasurable
  have hrad_val : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * radPDF r) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
    have h1 := hfactor (fun _ => 1) measurable_const
    have huniv : gauss2D Set.univ = 1 := MeasureTheory.measure_univ
    rw [MeasureTheory.lintegral_one, huniv] at h1
    simp only [MeasureTheory.lintegral_const, MeasureTheory.Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_neg_eq_add, ← two_mul, one_mul] at h1
    exact ENNReal.eq_inv_of_mul_eq_one_left h1.symm
  have h_ang :
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          f (Real.cos (2 * θ - c), Real.sin (2 * θ - c))) =
        ∫⁻ φ in Set.Ico 0 (2 * Real.pi), f (Real.cos φ, Real.sin φ) := by
    let G : ℝ → ℝ≥0∞ := fun u => f (Real.cos (u - c), Real.sin (u - c))
    let H : ℝ → ℝ≥0∞ := fun φ => f (Real.cos φ, Real.sin φ)
    have hG_meas : Measurable G :=
      hf.comp ((Real.measurable_cos.comp (measurable_id.sub measurable_const)).prodMk
        (Real.measurable_sin.comp (measurable_id.sub measurable_const)))
    have hIoo : Set.Ioo (-Real.pi) Real.pi =ᵐ[MeasureTheory.volume] Set.Ioc (-Real.pi) Real.pi :=
      MeasureTheory.Ioo_ae_eq_Ioc' (by simp)
    have hIco : Set.Ico (0 : ℝ) (2 * Real.pi) =ᵐ[MeasureTheory.volume] Set.Ioc 0 (2 * Real.pi) :=
      MeasureTheory.Ico_ae_eq_Ioc' (by simp) (by simp)
    have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith [Real.pi_pos]) Real.pi_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (-Real.pi) 0) (Set.Ioc 0 Real.pi) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hmap_scale : ∀ a b : ℝ,
        (∫⁻ θ in Set.Ioc a b, G (2 * θ)) =
          ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ u in Set.Ioc (2 * a) (2 * b), G u := by
      intro a b
      have hind : (fun θ : ℝ => (Set.Ioc a b).indicator (fun θ => G (2 * θ)) θ) =
          fun θ : ℝ => (Set.Ioc (2 * a) (2 * b)).indicator G (2 * θ) := by
        ext θ
        by_cases hmem : θ ∈ Set.Ioc a b
        · have hmem2 : 2 * θ ∈ Set.Ioc (2 * a) (2 * b) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
          simp [hmem, hmem2]
        · have hmem2 : 2 * θ ∉ Set.Ioc (2 * a) (2 * b) := by
            intro hm; apply hmem; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
          simp [hmem, hmem2]
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioc, hind]
      have hmap := (MeasureTheory.lintegral_map (μ := MeasureTheory.volume)
        (hG_meas.indicator (measurableSet_Ioc (a := 2 * a) (b := 2 * b)))
        (measurable_const_mul (2 : ℝ))).symm
      rw [hmap, Real.map_volume_mul_left (two_ne_zero),
        MeasureTheory.lintegral_smul_measure, smul_eq_mul,
        MeasureTheory.lintegral_indicator measurableSet_Ioc]
      norm_num
    have hG_to_F : ∀ u : ℝ, G u = F ((u : AddCircle (2 * Real.pi)) - (c : AddCircle (2 * Real.pi))) := by
      intro u
      have hsub : toAngle ((u : AddCircle (2 * Real.pi)) - (c : AddCircle (2 * Real.pi))) =
          ((u - c : ℝ) : Real.Angle) := rfl
      change f (Real.Angle.cos ((u - c : ℝ) : Real.Angle),
          Real.Angle.sin ((u - c : ℝ) : Real.Angle)) = _
      rw [← hsub]
    have hH_to_F : ∀ φ : ℝ, H φ = F (φ : AddCircle (2 * Real.pi)) := fun _ => rfl
    have hp1 :
        (∫⁻ u in Set.Ioc (-(2 * Real.pi)) 0, G u) =
          ∫⁻ α : AddCircle (2 * Real.pi), F (α - (c : AddCircle (2 * Real.pi))) := by
      simp_rw [hG_to_F]
      have hp := AddCircle.lintegral_preimage (2 * Real.pi) (-(2 * Real.pi))
        (fun α : AddCircle (2 * Real.pi) => F (α - (c : AddCircle (2 * Real.pi))))
      rw [neg_add_cancel] at hp
      exact hp
    have hp2 :
        (∫⁻ u in Set.Ioc 0 (2 * Real.pi), G u) =
          ∫⁻ α : AddCircle (2 * Real.pi), F (α - (c : AddCircle (2 * Real.pi))) := by
      simp_rw [hG_to_F]
      have hp := AddCircle.lintegral_preimage (2 * Real.pi) 0
        (fun α : AddCircle (2 * Real.pi) => F (α - (c : AddCircle (2 * Real.pi))))
      rw [zero_add] at hp
      exact hp
    have hp3 :
        (∫⁻ φ in Set.Ioc 0 (2 * Real.pi), H φ) =
          ∫⁻ α : AddCircle (2 * Real.pi), F α := by
      simp_rw [hH_to_F]
      have hp := AddCircle.lintegral_preimage (2 * Real.pi) 0 F
      rw [zero_add] at hp
      exact hp
    change (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, G (2 * θ)) =
      ∫⁻ φ in Set.Ico 0 (2 * Real.pi), H φ
    rw [MeasureTheory.setLIntegral_congr hIoo, MeasureTheory.setLIntegral_congr hIco,
      hsplit, MeasureTheory.lintegral_union measurableSet_Ioc hdisj,
      hmap_scale (-Real.pi) 0, hmap_scale 0 Real.pi, mul_zero]
    have hneg_pi : 2 * (-Real.pi) = -(2 * Real.pi) := by ring
    rw [hneg_pi, hp1, hp2, hp3, ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
    exact MeasureTheory.lintegral_sub_right_eq_self F (c : AddCircle (2 * Real.pi))
  rw [hfactor f hf, hrad_val, lintegral_unifAngle_eq, h_ang]

lemma lintegral_P_E2 {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1)
    {F : OmegaE2 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂P_E2 rho =
      ENNReal.ofReal rho *
        (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, F (w, φX, φI, z, true)
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) +
      ENNReal.ofReal (1 - rho) *
        (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, F (w, φX, φI, z, false)
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  unfold P_E2
  rw [MeasureTheory.lintegral_prod _ hF.aemeasurable]
  have h1 : ∀ w : ℝ × ℝ,
      (∫⁻ x, F (w, x) ∂(unifAngle.prod (unifAngle.prod
        ((ProbabilityTheory.gaussianReal 0 1).prod (bernMix rho))))) =
      ENNReal.ofReal rho *
        (∫⁻ φX, ∫⁻ φI, ∫⁻ z, F (w, φX, φI, z, true)
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle) +
      ENNReal.ofReal (1 - rho) *
        (∫⁻ φX, ∫⁻ φI, ∫⁻ z, F (w, φX, φI, z, false)
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle) := by
    intro w
    have hFw : Measurable (fun x => F (w, x)) := hF.comp (measurable_const.prodMk measurable_id)
    rw [MeasureTheory.lintegral_prod _ hFw.aemeasurable]
    have h2 : ∀ φX : ℝ,
        (∫⁻ y, F (w, φX, y) ∂(unifAngle.prod
          ((ProbabilityTheory.gaussianReal 0 1).prod (bernMix rho)))) =
        ENNReal.ofReal rho *
          (∫⁻ φI, ∫⁻ z, F (w, φX, φI, z, true)
            ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle) +
        ENNReal.ofReal (1 - rho) *
          (∫⁻ φI, ∫⁻ z, F (w, φX, φI, z, false)
            ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle) := by
      intro φX
      have hFwX : Measurable (fun y => F (w, φX, y)) :=
        hFw.comp (measurable_const.prodMk measurable_id)
      rw [MeasureTheory.lintegral_prod _ hFwX.aemeasurable]
      have h3 : ∀ φI : ℝ,
          (∫⁻ z0, F (w, φX, φI, z0) ∂((ProbabilityTheory.gaussianReal 0 1).prod (bernMix rho))) =
          ENNReal.ofReal rho * (∫⁻ z, F (w, φX, φI, z, true) ∂ProbabilityTheory.gaussianReal 0 1) +
          ENNReal.ofReal (1 - rho) * (∫⁻ z, F (w, φX, φI, z, false) ∂ProbabilityTheory.gaussianReal 0 1) := by
        intro φI
        have hFwXI : Measurable (fun z0 => F (w, φX, φI, z0)) :=
          hFwX.comp (measurable_const.prodMk measurable_id)
        rw [MeasureTheory.lintegral_prod _ hFwXI.aemeasurable]
        have hbern : ∀ z : ℝ,
            (∫⁻ b, F (w, φX, φI, z, b) ∂bernMix rho) =
              ENNReal.ofReal rho * F (w, φX, φI, z, true) +
              ENNReal.ofReal (1 - rho) * F (w, φX, φI, z, false) := by
          intro z
          unfold bernMix
          rw [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
            MeasureTheory.lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
            MeasureTheory.lintegral_dirac, MeasureTheory.lintegral_dirac]
        simp_rw [hbern]
        rw [MeasureTheory.lintegral_add_left (by fun_prop),
          MeasureTheory.lintegral_const_mul _ (by fun_prop),
          MeasureTheory.lintegral_const_mul _ (by fun_prop)]
      simp_rw [h3]
      rw [MeasureTheory.lintegral_add_left (by fun_prop),
        MeasureTheory.lintegral_const_mul _ (by fun_prop),
        MeasureTheory.lintegral_const_mul _ (by fun_prop)]
    simp_rw [h2]
    rw [MeasureTheory.lintegral_add_left (by fun_prop),
      MeasureTheory.lintegral_const_mul _ (by fun_prop),
      MeasureTheory.lintegral_const_mul _ (by fun_prop)]
  simp_rw [h1]
  rw [MeasureTheory.lintegral_add_left (by fun_prop),
    MeasureTheory.lintegral_const_mul _ (by fun_prop),
    MeasureTheory.lintegral_const_mul _ (by fun_prop)]

lemma map_Xw_eq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (P_E2 rho).map (fun ω => (X_E2 ω, w_E2 ω)) = circLaw.prod gauss2D := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  ext s hs
  rw [MeasureTheory.Measure.map_apply (measurable_X_E2.prodMk measurable_w_E2) hs]
  rw [← MeasureTheory.lintegral_indicator_one hs,
    ← MeasureTheory.lintegral_indicator_one
      (MeasurableSet.preimage hs (measurable_X_E2.prodMk measurable_w_E2))]
  have hm : Measurable (fun ω : OmegaE2 => s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (X_E2 ω, w_E2 ω)) :=
    (measurable_const.indicator hs).comp (measurable_X_E2.prodMk measurable_w_E2)
  change (∫⁻ ω, s.indicator 1 (X_E2 ω, w_E2 ω) ∂P_E2 rho) =
    ∫⁻ p, s.indicator 1 p ∂(circLaw.prod gauss2D)
  rw [lintegral_P_E2 hrho hm]
  have hconst :
      (∫⁻ w, ∫⁻ φX, ∫⁻ _φI, ∫⁻ _z, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
          ((Real.cos φX, Real.sin φX), w)
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) =
        ∫⁻ p, s.indicator 1 p ∂(circLaw.prod gauss2D) := by
    simp only [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
    rw [MeasureTheory.lintegral_prod_symm (s.indicator 1) (measurable_const.indicator hs).aemeasurable]
    congr 1 with w
    unfold circLaw
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  have htrue :
      (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
          (X_E2 (w, φX, φI, z, true), w_E2 (w, φX, φI, z, true))
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) =
        ∫⁻ p, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) p ∂(circLaw.prod gauss2D) := hconst
  have hfalse :
      (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
          (X_E2 (w, φX, φI, z, false), w_E2 (w, φX, φI, z, false))
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) =
        ∫⁻ p, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) p ∂(circLaw.prod gauss2D) := hconst
  rw [htrue, hfalse, ← add_mul, ← ENNReal.ofReal_add hrho.1 (sub_nonneg.mpr hrho.2)]
  simp

lemma map_wM_eq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (P_E2 rho).map (fun ω => (w_E2 ω, M_E2 ω)) = gauss2D.prod circLaw := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  ext s hs
  rw [MeasureTheory.Measure.map_apply (measurable_w_E2.prodMk measurable_M_E2) hs]
  rw [← MeasureTheory.lintegral_indicator_one hs,
    ← MeasureTheory.lintegral_indicator_one
      (MeasurableSet.preimage hs (measurable_w_E2.prodMk measurable_M_E2))]
  have hm : Measurable (fun ω : OmegaE2 => s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (w_E2 ω, M_E2 ω)) :=
    (measurable_const.indicator hs).comp (measurable_w_E2.prodMk measurable_M_E2)
  change (∫⁻ ω, s.indicator 1 (w_E2 ω, M_E2 ω) ∂P_E2 rho) =
    ∫⁻ p, s.indicator 1 p ∂(gauss2D.prod circLaw)
  rw [lintegral_P_E2 hrho hm]
  have ht :
      (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
          (w_E2 (w, φX, φI, z, true), M_E2 (w, φX, φI, z, true))
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) =
        ∫⁻ p, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) p ∂(gauss2D.prod circLaw) := by
    simp only [w_E2, M_E2, phiM_E2, ↓reduceIte, MeasureTheory.lintegral_const,
      MeasureTheory.measure_univ, mul_one]
    rw [MeasureTheory.lintegral_prod (s.indicator 1) (measurable_const.indicator hs).aemeasurable]
    congr 1 with w
    simp_rw [cos_phiMirror, sin_phiMirror]
    rw [lintegral_unifAngle_circle_sub (2 * argW w) (f := fun m => s.indicator 1 (w, m))]
    unfold circLaw
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  have hf :
      (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
          (w_E2 (w, φX, φI, z, false), M_E2 (w, φX, φI, z, false))
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) =
        ∫⁻ p, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) p ∂(gauss2D.prod circLaw) := by
    simp only [w_E2, M_E2, phiM_E2, Bool.false_eq_true, ↓reduceIte, MeasureTheory.lintegral_const,
      MeasureTheory.measure_univ, mul_one]
    rw [MeasureTheory.lintegral_prod (s.indicator 1) (measurable_const.indicator hs).aemeasurable]
    congr 1 with w
    unfold circLaw
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  rw [ht, hf, ← add_mul, ← ENNReal.ofReal_add hrho.1 (sub_nonneg.mpr hrho.2)]
  simp

lemma map_XM_eq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (P_E2 rho).map (fun ω => (X_E2 ω, M_E2 ω)) = circLaw.prod circLaw := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  ext s hs
  rw [MeasureTheory.Measure.map_apply (measurable_X_E2.prodMk measurable_M_E2) hs]
  rw [← MeasureTheory.lintegral_indicator_one hs,
    ← MeasureTheory.lintegral_indicator_one
      (MeasurableSet.preimage hs (measurable_X_E2.prodMk measurable_M_E2))]
  have hm : Measurable (fun ω : OmegaE2 => s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (X_E2 ω, M_E2 ω)) :=
    (measurable_const.indicator hs).comp (measurable_X_E2.prodMk measurable_M_E2)
  change (∫⁻ ω, s.indicator 1 (X_E2 ω, M_E2 ω) ∂P_E2 rho) =
    ∫⁻ p, s.indicator 1 p ∂(circLaw.prod circLaw)
  rw [lintegral_P_E2 hrho hm]
  have ht :
      (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
          (X_E2 (w, φX, φI, z, true), M_E2 (w, φX, φI, z, true))
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) =
        ∫⁻ p, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) p ∂(circLaw.prod circLaw) := by
    simp only [X_E2, M_E2, phiM_E2, ↓reduceIte, MeasureTheory.lintegral_const,
      MeasureTheory.measure_univ, mul_one]
    have hswap :
        (∫⁻ w, ∫⁻ φX, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
            ((Real.cos φX, Real.sin φX), (Real.cos (phiMirror w φX), Real.sin (phiMirror w φX)))
            ∂unifAngle ∂gauss2D) =
          ∫⁻ φX, ∫⁻ w, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
            ((Real.cos φX, Real.sin φX), (Real.cos (phiMirror w φX), Real.sin (phiMirror w φX)))
            ∂gauss2D ∂unifAngle := by
      refine MeasureTheory.lintegral_lintegral_swap ?_
      have : Measurable (fun p : (ℝ × ℝ) × ℝ =>
          s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
            ((Real.cos p.2, Real.sin p.2), (Real.cos (phiMirror p.1 p.2), Real.sin (phiMirror p.1 p.2)))) := by
        refine (measurable_const.indicator hs).comp ?_
        exact ((Real.measurable_cos.comp measurable_snd).prodMk
          (Real.measurable_sin.comp measurable_snd)).prodMk
          ((Real.measurable_cos.comp measurable_phiMirror).prodMk
            (Real.measurable_sin.comp measurable_phiMirror))
      exact this.aemeasurable
    rw [hswap]
    have hinner : ∀ φX : ℝ,
        (∫⁻ w, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
            ((Real.cos φX, Real.sin φX), (Real.cos (phiMirror w φX), Real.sin (phiMirror w φX)))
            ∂gauss2D) =
          ∫⁻ φM, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
            ((Real.cos φX, Real.sin φX), (Real.cos φM, Real.sin φM)) ∂unifAngle := by
      intro φX
      simp_rw [cos_phiMirror, sin_phiMirror]
      exact lintegral_gauss2D_circle_mirror φX
        ((measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_prod (s.indicator 1) (measurable_const.indicator hs).aemeasurable]
    unfold circLaw
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
    congr 1 with x
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  have hf :
      (∫⁻ w, ∫⁻ φX, ∫⁻ φI, ∫⁻ z, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
          (X_E2 (w, φX, φI, z, false), M_E2 (w, φX, φI, z, false))
          ∂ProbabilityTheory.gaussianReal 0 1 ∂unifAngle ∂unifAngle ∂gauss2D) =
        ∫⁻ p, s.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) p ∂(circLaw.prod circLaw) := by
    simp only [X_E2, M_E2, phiM_E2, Bool.false_eq_true, ↓reduceIte, MeasureTheory.lintegral_const,
      MeasureTheory.measure_univ, mul_one]
    rw [MeasureTheory.lintegral_prod (s.indicator 1) (measurable_const.indicator hs).aemeasurable]
    unfold circLaw
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
    congr 1 with x
    rw [MeasureTheory.lintegral_map (by fun_prop) (by fun_prop)]
  rw [ht, hf, ← add_mul, ← ENNReal.ofReal_add hrho.1 (sub_nonneg.mpr hrho.2)]
  simp

lemma integral_unifAngle_cos : ∫ φ, Real.cos φ ∂unifAngle = 0 := by
  unfold unifAngle
  rw [MeasureTheory.integral_smul_measure]
  have hIco : Set.Ico (0 : ℝ) (2 * Real.pi) =ᵐ[MeasureTheory.volume] Set.Ioc 0 (2 * Real.pi) :=
    MeasureTheory.Ico_ae_eq_Ioc' (by simp) (by simp)
  rw [MeasureTheory.setIntegral_congr_set hIco, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_cos]
  simp

lemma integral_unifAngle_sin : ∫ φ, Real.sin φ ∂unifAngle = 0 := by
  unfold unifAngle
  rw [MeasureTheory.integral_smul_measure]
  have hIco : Set.Ico (0 : ℝ) (2 * Real.pi) =ᵐ[MeasureTheory.volume] Set.Ioc 0 (2 * Real.pi) :=
    MeasureTheory.Ico_ae_eq_Ioc' (by simp) (by simp)
  rw [MeasureTheory.setIntegral_congr_set hIco, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_sin]
  simp

lemma gauss2D_dot_hasLaw (φ : ℝ) :
    ProbabilityTheory.HasLaw (fun w : ℝ × ℝ => dot2 (Real.cos φ, Real.sin φ) w)
      (ProbabilityTheory.gaussianReal 0 1) gauss2D := by
  let L : StrongDual ℝ (ℝ × ℝ) :=
    Real.cos φ • ContinuousLinearMap.fst ℝ ℝ ℝ + Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_eq : (L : ℝ × ℝ → ℝ) = fun w => dot2 (Real.cos φ, Real.sin φ) w := by
    ext w
    simp [L, dot2]
  have hmap : gauss2D.map L =
      ProbabilityTheory.gaussianReal (∫ w, L w ∂gauss2D)
        (ProbabilityTheory.variance L gauss2D).toNNReal :=
    ProbabilityTheory.IsGaussian.map_eq_gaussianReal L
  have hint0 : (∫ w, L w ∂gauss2D) = 0 := by
    unfold gauss2D
    rw [MeasureTheory.integral_continuousLinearMap_prod'
      (ProbabilityTheory.IsGaussian.integrable_dual _ _)
      (ProbabilityTheory.IsGaussian.integrable_dual _ _)]
    rw [ProbabilityTheory.integral_continuousLinearMap_gaussianReal,
      ProbabilityTheory.integral_continuousLinearMap_gaussianReal]
    simp [L]
  have hvar1 : ProbabilityTheory.variance L gauss2D = 1 := by
    unfold gauss2D
    rw [ProbabilityTheory.variance_dual_prod
      (ProbabilityTheory.memLp_id_gaussianReal 2)
      (ProbabilityTheory.memLp_id_gaussianReal 2)]
    rw [ProbabilityTheory.variance_continuousLinearMap_gaussianReal,
      ProbabilityTheory.variance_continuousLinearMap_gaussianReal]
    have hc1 : (L.comp (.inl ℝ ℝ ℝ)) 1 = Real.cos φ := by simp [L]
    have hc2 : (L.comp (.inr ℝ ℝ ℝ)) 1 = Real.sin φ := by simp [L]
    rw [hc1, hc2]
    simp only [NNReal.coe_one, mul_one]
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _)]
    exact Real.cos_sq_add_sin_sq φ
  rw [hint0, hvar1, Real.toNNReal_one] at hmap
  rw [← hL_eq]
  exact ⟨L.continuous.measurable.aemeasurable, hmap⟩

lemma integral_id_sq_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have h := ProbabilityTheory.variance_eq_sub
    (μ := ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.memLp_id_gaussianReal 2)
  rw [ProbabilityTheory.variance_id_gaussianReal] at h
  simp only [Pi.pow_apply, id_eq, ProbabilityTheory.integral_id_gaussianReal, NNReal.coe_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
  exact h.symm

lemma integral_gauss2D_dot_sq (φ : ℝ) :
    ∫ w : ℝ × ℝ, (dot2 (Real.cos φ, Real.sin φ) w) ^ 2 ∂gauss2D = 1 := by
  have hlaw := gauss2D_dot_hasLaw φ
  have hmap : (∫ w : ℝ × ℝ, (dot2 (Real.cos φ, Real.sin φ) w) ^ 2 ∂gauss2D) =
      ∫ x : ℝ, x ^ 2 ∂(gauss2D.map (fun w : ℝ × ℝ => dot2 (Real.cos φ, Real.sin φ) w)) :=
    (MeasureTheory.integral_map hlaw.aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable).symm
  rw [hmap, hlaw.map_eq, integral_id_sq_gaussianReal]

lemma integrable_w1_sq_P_E2 {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Integrable (fun ω : OmegaE2 => ω.1.1 ^ 2) (P_E2 rho) := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  have hsq : MeasureTheory.Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hmp : MeasureTheory.MeasurePreserving (fun ω : OmegaE2 => ω.1.1) (P_E2 rho)
      (ProbabilityTheory.gaussianReal 0 1) :=
    MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_fst
      MeasureTheory.measurePreserving_fst
  exact hmp.integrable_comp_of_integrable hsq

lemma integrable_w2_sq_P_E2 {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Integrable (fun ω : OmegaE2 => ω.1.2 ^ 2) (P_E2 rho) := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  have hsq : MeasureTheory.Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hmp : MeasureTheory.MeasurePreserving (fun ω : OmegaE2 => ω.1.2) (P_E2 rho)
      (ProbabilityTheory.gaussianReal 0 1) :=
    MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
      MeasureTheory.measurePreserving_fst
  exact hmp.integrable_comp_of_integrable hsq

lemma integrable_z_sq_P_E2 {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Integrable (fun ω : OmegaE2 => ω.2.2.2.1 ^ 2) (P_E2 rho) := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  have hsq : MeasureTheory.Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hmp : MeasureTheory.MeasurePreserving (fun ω : OmegaE2 => ω.2.2.2.1) (P_E2 rho)
      (ProbabilityTheory.gaussianReal 0 1) :=
    MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_fst
      (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
        (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
          MeasureTheory.measurePreserving_snd))
  exact hmp.integrable_comp_of_integrable hsq

lemma integrable_L_E2_sq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Integrable (fun ω : OmegaE2 => (L_E2 ω) ^ 2) (P_E2 rho) := by
  have hdom : MeasureTheory.Integrable (fun ω : OmegaE2 => 2 * ω.1.1 ^ 2 + 2 * ω.1.2 ^ 2) (P_E2 rho) :=
    ((integrable_w1_sq_P_E2 hrho).const_mul 2).add ((integrable_w2_sq_P_E2 hrho).const_mul 2)
  refine hdom.mono' (measurable_L_E2.pow_const 2).aestronglyMeasurable ?_
  refine MeasureTheory.ae_of_all _ fun ω => ?_
  have hbound : |L_E2 ω| ≤ |ω.1.1| + |ω.1.2| := by
    unfold L_E2 dot2 X_E2
    calc |Real.cos ω.2.1 * ω.1.1 + Real.sin ω.2.1 * ω.1.2|
        ≤ |Real.cos ω.2.1 * ω.1.1| + |Real.sin ω.2.1 * ω.1.2| := abs_add_le _ _
      _ = |Real.cos ω.2.1| * |ω.1.1| + |Real.sin ω.2.1| * |ω.1.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |ω.1.1| + 1 * |ω.1.2| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
      _ = |ω.1.1| + |ω.1.2| := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : (L_E2 ω) ^ 2 ≤ (|ω.1.1| + |ω.1.2|) ^ 2 := by
    rw [← sq_abs (L_E2 ω)]
    exact sq_le_sq' (by linarith [abs_nonneg (L_E2 ω), abs_nonneg ω.1.1, abs_nonneg ω.1.2]) hbound
  change (L_E2 ω) ^ 2 ≤ 2 * ω.1.1 ^ 2 + 2 * ω.1.2 ^ 2
  nlinarith [sq_nonneg (|ω.1.1| - |ω.1.2|), sq_abs ω.1.1, sq_abs ω.1.2]

lemma integrable_Y_E2_sq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (tau : ℝ) :
    MeasureTheory.Integrable (fun ω : OmegaE2 => (Y_E2 tau ω) ^ 2) (P_E2 rho) := by
  have hdom : MeasureTheory.Integrable
      (fun ω : OmegaE2 => 16 * ω.1.1 ^ 2 + 16 * ω.1.2 ^ 2 + 2 * tau ^ 2 * ω.2.2.2.1 ^ 2)
      (P_E2 rho) :=
    (((integrable_w1_sq_P_E2 hrho).const_mul 16).add
      ((integrable_w2_sq_P_E2 hrho).const_mul 16)).add
      ((integrable_z_sq_P_E2 hrho).const_mul (2 * tau ^ 2))
  refine hdom.mono' ((measurable_Y_E2 tau).pow_const 2).aestronglyMeasurable ?_
  refine MeasureTheory.ae_of_all _ fun ω => ?_
  have hmw : |dot2 (M_E2 ω) ω.1| ≤ |ω.1.1| + |ω.1.2| := by
    unfold dot2 M_E2
    calc |Real.cos (phiM_E2 ω) * ω.1.1 + Real.sin (phiM_E2 ω) * ω.1.2|
        ≤ |Real.cos (phiM_E2 ω) * ω.1.1| + |Real.sin (phiM_E2 ω) * ω.1.2| := abs_add_le _ _
      _ = |Real.cos (phiM_E2 ω)| * |ω.1.1| + |Real.sin (phiM_E2 ω)| * |ω.1.2| := by
            rw [abs_mul, abs_mul]
      _ ≤ 1 * |ω.1.1| + 1 * |ω.1.2| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
      _ = |ω.1.1| + |ω.1.2| := by ring
  have hmw_sq : (dot2 (M_E2 ω) ω.1) ^ 2 ≤ 2 * ω.1.1 ^ 2 + 2 * ω.1.2 ^ 2 := by
    have h1 : (dot2 (M_E2 ω) ω.1) ^ 2 ≤ (|ω.1.1| + |ω.1.2|) ^ 2 := by
      rw [← sq_abs (dot2 (M_E2 ω) ω.1)]
      exact sq_le_sq' (by linarith [abs_nonneg (dot2 (M_E2 ω) ω.1), abs_nonneg ω.1.1, abs_nonneg ω.1.2]) hmw
    nlinarith [sq_nonneg (|ω.1.1| - |ω.1.2|), sq_abs ω.1.1, sq_abs ω.1.2]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (Y_E2 tau ω) ^ 2 ≤ 16 * ω.1.1 ^ 2 + 16 * ω.1.2 ^ 2 + 2 * tau ^ 2 * ω.2.2.2.1 ^ 2
  unfold Y_E2
  nlinarith [sq_nonneg (2 * dot2 (M_E2 ω) ω.1 - tau * ω.2.2.2.1)]

lemma integrable_L_mul_Y_E2 {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (tau : ℝ) :
    MeasureTheory.Integrable (fun ω : OmegaE2 => L_E2 ω * Y_E2 tau ω) (P_E2 rho) := by
  have hdom : MeasureTheory.Integrable
      (fun ω : OmegaE2 => (L_E2 ω) ^ 2 + (Y_E2 tau ω) ^ 2) (P_E2 rho) :=
    (integrable_L_E2_sq hrho).add (integrable_Y_E2_sq hrho tau)
  refine hdom.mono' ((measurable_L_E2.mul (measurable_Y_E2 tau)).aestronglyMeasurable) ?_
  refine MeasureTheory.ae_of_all _ fun ω => ?_
  rw [Real.norm_eq_abs, abs_mul]
  change |L_E2 ω| * |Y_E2 tau ω| ≤ (L_E2 ω) ^ 2 + (Y_E2 tau ω) ^ 2
  nlinarith [sq_nonneg (|L_E2 ω| - |Y_E2 tau ω|), sq_abs (L_E2 ω), sq_abs (Y_E2 tau ω)]

lemma integral_X_E2_eq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, X_E2 ω ∂P_E2 rho) = (0, 0) := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  have hmp : MeasureTheory.MeasurePreserving (fun ω : OmegaE2 => ω.2.1) (P_E2 rho) unifAngle :=
    MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_fst
      MeasureTheory.measurePreserving_snd
  have h1 : (∫ ω, X_E2 ω ∂P_E2 rho) = ∫ φ : ℝ, (Real.cos φ, Real.sin φ) ∂unifAngle := by
    rw [← hmp.map_eq, MeasureTheory.integral_map hmp.aemeasurable (by fun_prop)]
    rfl
  rw [h1]
  have hint_cos : MeasureTheory.Integrable Real.cos unifAngle :=
    MeasureTheory.Integrable.of_mem_Icc (-1) 1 (by fun_prop)
      (MeasureTheory.ae_of_all _ fun φ => abs_le.mp (Real.abs_cos_le_one φ))
  have hint_sin : MeasureTheory.Integrable Real.sin unifAngle :=
    MeasureTheory.Integrable.of_mem_Icc (-1) 1 (by fun_prop)
      (MeasureTheory.ae_of_all _ fun φ => abs_le.mp (Real.abs_sin_le_one φ))
  have hint_pair : MeasureTheory.Integrable (fun φ : ℝ => (Real.cos φ, Real.sin φ)) unifAngle :=
    hint_cos.prodMk hint_sin
  apply Prod.ext
  · change (∫ φ : ℝ, (Real.cos φ, Real.sin φ) ∂unifAngle).1 = 0
    have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hint_pair
    change (∫ φ : ℝ, Real.cos φ ∂unifAngle) = (∫ φ : ℝ, (Real.cos φ, Real.sin φ) ∂unifAngle).1 at hfst
    rw [← hfst, integral_unifAngle_cos]
  · change (∫ φ : ℝ, (Real.cos φ, Real.sin φ) ∂unifAngle).2 = 0
    have hsnd := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_pair
    change (∫ φ : ℝ, Real.sin φ ∂unifAngle) = (∫ φ : ℝ, (Real.cos φ, Real.sin φ) ∂unifAngle).2 at hsnd
    rw [← hsnd, integral_unifAngle_sin]

lemma integral_L_E2_sq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, (L_E2 ω) ^ 2 ∂P_E2 rho) = 1 := by
  have hlaw := map_Xw_eq hrho
  have hm_pair : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (dot2 p.1 p.2) ^ 2) := by
    unfold dot2; fun_prop
  have hint : MeasureTheory.Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (dot2 p.1 p.2) ^ 2)
      (circLaw.prod gauss2D) := by
    rw [← hlaw]
    exact (MeasureTheory.integrable_map_measure hm_pair.aestronglyMeasurable
      (measurable_X_E2.prodMk measurable_w_E2).aemeasurable).mpr (integrable_L_E2_sq hrho)
  have heq : (∫ ω, (L_E2 ω) ^ 2 ∂P_E2 rho) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (dot2 p.1 p.2) ^ 2 ∂(circLaw.prod gauss2D) := by
    rw [← hlaw, MeasureTheory.integral_map (measurable_X_E2.prodMk measurable_w_E2).aemeasurable
      hm_pair.aestronglyMeasurable]
    rfl
  rw [heq, MeasureTheory.integral_prod _ hint]
  unfold circLaw
  rw [MeasureTheory.integral_map (by fun_prop) hint.integral_prod_left.aestronglyMeasurable]
  simp_rw [integral_gauss2D_dot_sq]
  simp

lemma integrable_MW_sq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Integrable (fun ω : OmegaE2 => (dot2 (M_E2 ω) (w_E2 ω)) ^ 2) (P_E2 rho) := by
  have hdom : MeasureTheory.Integrable (fun ω : OmegaE2 => 2 * ω.1.1 ^ 2 + 2 * ω.1.2 ^ 2) (P_E2 rho) :=
    ((integrable_w1_sq_P_E2 hrho).const_mul 2).add ((integrable_w2_sq_P_E2 hrho).const_mul 2)
  have hm : Measurable (fun ω : OmegaE2 => (dot2 (M_E2 ω) (w_E2 ω)) ^ 2) :=
    (((measurable_fst.comp measurable_M_E2).mul (measurable_fst.comp measurable_w_E2)).add
      ((measurable_snd.comp measurable_M_E2).mul (measurable_snd.comp measurable_w_E2))).pow_const 2
  refine hdom.mono' hm.aestronglyMeasurable ?_
  refine MeasureTheory.ae_of_all _ fun ω => ?_
  have hmw : |dot2 (M_E2 ω) (w_E2 ω)| ≤ |ω.1.1| + |ω.1.2| := by
    unfold dot2 M_E2 w_E2
    calc |Real.cos (phiM_E2 ω) * ω.1.1 + Real.sin (phiM_E2 ω) * ω.1.2|
        ≤ |Real.cos (phiM_E2 ω) * ω.1.1| + |Real.sin (phiM_E2 ω) * ω.1.2| := abs_add_le _ _
      _ = |Real.cos (phiM_E2 ω)| * |ω.1.1| + |Real.sin (phiM_E2 ω)| * |ω.1.2| := by
            rw [abs_mul, abs_mul]
      _ ≤ 1 * |ω.1.1| + 1 * |ω.1.2| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
      _ = |ω.1.1| + |ω.1.2| := by ring
  have hmw_sq : (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 ≤ (|ω.1.1| + |ω.1.2|) ^ 2 := by
    rw [← sq_abs (dot2 (M_E2 ω) (w_E2 ω))]
    exact sq_le_sq' (by linarith [abs_nonneg (dot2 (M_E2 ω) (w_E2 ω)), abs_nonneg ω.1.1, abs_nonneg ω.1.2]) hmw
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 ≤ 2 * ω.1.1 ^ 2 + 2 * ω.1.2 ^ 2
  nlinarith [sq_nonneg (|ω.1.1| - |ω.1.2|), sq_abs ω.1.1, sq_abs ω.1.2]

lemma integral_MW_sq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (∫ ω, (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 ∂P_E2 rho) = 1 := by
  have hlaw := map_wM_eq hrho
  have hm_pair : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (dot2 p.2 p.1) ^ 2) := by
    unfold dot2; fun_prop
  have hint : MeasureTheory.Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (dot2 p.2 p.1) ^ 2)
      (gauss2D.prod circLaw) := by
    rw [← hlaw]
    exact (MeasureTheory.integrable_map_measure hm_pair.aestronglyMeasurable
      (measurable_w_E2.prodMk measurable_M_E2).aemeasurable).mpr (integrable_MW_sq hrho)
  have heq : (∫ ω, (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 ∂P_E2 rho) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), (dot2 p.2 p.1) ^ 2 ∂(gauss2D.prod circLaw) := by
    rw [← hlaw, MeasureTheory.integral_map (measurable_w_E2.prodMk measurable_M_E2).aemeasurable
      hm_pair.aestronglyMeasurable]
  rw [heq, MeasureTheory.integral_prod_symm _ hint]
  unfold circLaw
  rw [MeasureTheory.integral_map (by fun_prop) hint.integral_prod_right.aestronglyMeasurable]
  have hdot : ∀ φ : ℝ,
      (∫ w : ℝ × ℝ, (dot2 (Real.cos φ, Real.sin φ) w) ^ 2 ∂gauss2D) = 1 :=
    integral_gauss2D_dot_sq
  simp_rw [hdot]
  simp

lemma integral_bernMix {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (g : Bool → ℝ) :
    ∫ b, g b ∂bernMix rho = rho * g true + (1 - rho) * g false := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  unfold bernMix
  rw [MeasureTheory.integral_add_measure
    (MeasureTheory.Integrable.smul_measure (MeasureTheory.integrable_dirac (by simp))
      ENNReal.ofReal_ne_top)
    (MeasureTheory.Integrable.smul_measure (MeasureTheory.integrable_dirac (by simp))
      ENNReal.ofReal_ne_top)]
  rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac,
    ENNReal.toReal_ofReal hrho.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hrho.2)]
  simp [smul_eq_mul]

/-- Base 4-factor measure `(w, phi_X, phi_Ind, Z)` without the Bernoulli selector `b`. -/
def P_Base : MeasureTheory.Measure ((ℝ × ℝ) × ℝ × ℝ × ℝ) :=
  gauss2D.prod (unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1)))

instance instIsProbabilityMeasure_P_Base : MeasureTheory.IsProbabilityMeasure P_Base := by
  unfold P_Base; infer_instance

/-- Measurable equivalence flattening `(w, phi_X, phi_Ind, Z, b)` to `((w, phi_X, phi_Ind, Z), b)`. -/
def equivE2 : OmegaE2 ≃ᵐ (((ℝ × ℝ) × ℝ × ℝ × ℝ) × Bool) where
  toFun ω := ((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1), ω.2.2.2.2)
  invFun p := (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

lemma map_equivE2 (rho : ℝ) (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    (P_E2 rho).map equivE2 = P_Base.prod (bernMix rho) := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  have h1 : (P_E2 rho).map equivE2 =
      ((P_Base.prod (bernMix rho)).map equivE2.symm).map equivE2 := by
    congr 1
    ext s hs
    rw [MeasureTheory.Measure.map_apply equivE2.symm.measurable hs,
      ← MeasureTheory.lintegral_indicator_one hs,
      ← MeasureTheory.lintegral_indicator_one
        (MeasurableSet.preimage hs equivE2.symm.measurable)]
    have hlhs : (∫⁻ ω, s.indicator (1 : OmegaE2 → ℝ≥0∞) ω ∂P_E2 rho) =
        ∫⁻ p, s.indicator 1 (equivE2.symm p) ∂(P_Base.prod (bernMix rho)) := by
      rw [lintegral_P_E2 hrho (F := fun ω => s.indicator 1 ω) (measurable_const.indicator hs)]
      rw [MeasureTheory.lintegral_prod (fun p => s.indicator 1 (equivE2.symm p))
        ((measurable_const.indicator hs).comp equivE2.symm.measurable).aemeasurable]
      have hb : ∀ p : (ℝ × ℝ) × ℝ × ℝ × ℝ,
          (∫⁻ b, s.indicator (1 : OmegaE2 → ℝ≥0∞) (equivE2.symm (p, b)) ∂bernMix rho) =
            ENNReal.ofReal rho * s.indicator 1 (p.1, p.2.1, p.2.2.1, p.2.2.2, true) +
            ENNReal.ofReal (1 - rho) * s.indicator 1 (p.1, p.2.1, p.2.2.1, p.2.2.2, false) := by
        intro p
        unfold bernMix
        rw [MeasureTheory.lintegral_add_measure, MeasureTheory.lintegral_smul_measure,
          MeasureTheory.lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
          MeasureTheory.lintegral_dirac, MeasureTheory.lintegral_dirac]
        rfl
      simp_rw [hb]
      have hm_true : Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          s.indicator (1 : OmegaE2 → ℝ≥0∞) (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) :=
        (measurable_const.indicator hs).comp (by fun_prop)
      have hm_false : Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          s.indicator (1 : OmegaE2 → ℝ≥0∞) (p.1, p.2.1, p.2.2.1, p.2.2.2, false)) :=
        (measurable_const.indicator hs).comp (by fun_prop)
      rw [MeasureTheory.lintegral_add_left (hm_true.const_mul (ENNReal.ofReal rho)),
        MeasureTheory.lintegral_const_mul _ hm_true,
        MeasureTheory.lintegral_const_mul _ hm_false]
      unfold P_Base
      rw [MeasureTheory.lintegral_prod _ hm_true.aemeasurable,
        MeasureTheory.lintegral_prod _ hm_false.aemeasurable]
      congr 2
      · congr 1 with w
        rw [MeasureTheory.lintegral_prod]
        · congr 1 with φX
          rw [MeasureTheory.lintegral_prod]
          exact ((measurable_const.indicator hs).comp (by fun_prop)).aemeasurable
        · exact ((measurable_const.indicator hs).comp (by fun_prop)).aemeasurable
      · congr 1 with w
        rw [MeasureTheory.lintegral_prod]
        · congr 1 with φX
          rw [MeasureTheory.lintegral_prod]
          exact ((measurable_const.indicator hs).comp (by fun_prop)).aemeasurable
        · exact ((measurable_const.indicator hs).comp (by fun_prop)).aemeasurable
    exact hlhs
  rw [h1, MeasureTheory.Measure.map_map equivE2.measurable equivE2.symm.measurable]
  simp

lemma integral_P_E2_bool {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1)
    {f : OmegaE2 → ℝ} (hf_meas : Measurable f)
    (ht : MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      f (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) P_Base)
    (hf : MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      f (p.1, p.2.1, p.2.2.1, p.2.2.2, false)) P_Base) :
    ∫ ω, f ω ∂P_E2 rho =
      rho * (∫ p, f (p.1, p.2.1, p.2.2.1, p.2.2.2, true) ∂P_Base) +
      (1 - rho) * (∫ p, f (p.1, p.2.1, p.2.2.1, p.2.2.2, false) ∂P_Base) := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  have hmp : MeasureTheory.MeasurePreserving equivE2 (P_E2 rho) (P_Base.prod (bernMix rho)) :=
    ⟨equivE2.measurable, map_equivE2 rho hrho⟩
  have hcomp : (∫ ω, f ω ∂P_E2 rho) =
      ∫ q : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × Bool, f (equivE2.symm q) ∂(P_Base.prod (bernMix rho)) := by
    have hmap := MeasureTheory.integral_map (μ := P_E2 rho) (φ := equivE2)
      equivE2.measurable.aemeasurable (hf_meas.comp equivE2.symm.measurable).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    simpa [Function.comp_def] using hmap.symm
  have hint_prod : MeasureTheory.Integrable
      (fun q : ((ℝ × ℝ) × ℝ × ℝ × ℝ) × Bool => f (equivE2.symm q)) (P_Base.prod (bernMix rho)) := by
    refine (MeasureTheory.integrable_prod_iff
      (hf_meas.comp equivE2.symm.measurable).aestronglyMeasurable).mpr ?_
    constructor
    · refine MeasureTheory.ae_of_all _ fun p => MeasureTheory.Integrable.of_finite
    · have hbd : (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          ∫ b, ‖f (equivE2.symm (p, b))‖ ∂bernMix rho) =
          fun p => rho * ‖f (p.1, p.2.1, p.2.2.1, p.2.2.2, true)‖ +
            (1 - rho) * ‖f (p.1, p.2.1, p.2.2.1, p.2.2.2, false)‖ := by
        ext p
        exact integral_bernMix hrho (fun b => ‖f (equivE2.symm (p, b))‖)
      change MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          ∫ b, ‖f (equivE2.symm (p, b))‖ ∂bernMix rho) P_Base
      rw [hbd]
      exact (ht.norm.const_mul rho).add (hf.norm.const_mul (1 - rho))
  rw [hcomp, MeasureTheory.integral_prod (fun q => f (equivE2.symm q)) hint_prod]
  have hinner : ∀ p : (ℝ × ℝ) × ℝ × ℝ × ℝ,
      (∫ b, f (equivE2.symm (p, b)) ∂bernMix rho) =
        rho * f (p.1, p.2.1, p.2.2.1, p.2.2.2, true) +
        (1 - rho) * f (p.1, p.2.1, p.2.2.1, p.2.2.2, false) := by
    intro p
    exact integral_bernMix hrho (fun b => f (equivE2.symm (p, b)))
  simp_rw [hinner]
  rw [MeasureTheory.integral_add (ht.const_mul rho) (hf.const_mul (1 - rho)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

lemma integrable_P_Base_w1_sq :
    MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => p.1.1 ^ 2) P_Base :=
  (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_fst
    MeasureTheory.measurePreserving_fst).integrable_comp_of_integrable
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq

lemma integrable_P_Base_w2_sq :
    MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => p.1.2 ^ 2) P_Base :=
  (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
    MeasureTheory.measurePreserving_fst).integrable_comp_of_integrable
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq

lemma integrable_P_Base_z_sq :
    MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ => p.2.2.2 ^ 2) P_Base :=
  (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
    (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
      MeasureTheory.measurePreserving_snd)).integrable_comp_of_integrable
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq

lemma integrable_P_Base_L_sq :
    MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) ^ 2) P_Base := by
  have hdom := (integrable_P_Base_w1_sq.const_mul 2).add (integrable_P_Base_w2_sq.const_mul 2)
  refine hdom.mono' ((measurable_L_E2.comp (by fun_prop)).pow_const 2).aestronglyMeasurable ?_
  refine MeasureTheory.ae_of_all _ fun p => ?_
  have hbd : |L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true)| ≤ |p.1.1| + |p.1.2| := by
    unfold L_E2 dot2 X_E2
    calc |Real.cos p.2.1 * p.1.1 + Real.sin p.2.1 * p.1.2|
        ≤ |Real.cos p.2.1 * p.1.1| + |Real.sin p.2.1 * p.1.2| := abs_add_le _ _
      _ = |Real.cos p.2.1| * |p.1.1| + |Real.sin p.2.1| * |p.1.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |p.1.1| + 1 * |p.1.2| := by
            gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
      _ = |p.1.1| + |p.1.2| := by ring
  have hsq : (L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) ^ 2 ≤ (|p.1.1| + |p.1.2|) ^ 2 := by
    rw [← sq_abs]
    gcongr
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) ^ 2 ≤ 2 * p.1.1 ^ 2 + 2 * p.1.2 ^ 2
  nlinarith [sq_nonneg (|p.1.1| - |p.1.2|), sq_abs p.1.1, sq_abs p.1.2]

lemma integrable_P_Base_MW_z (b : Bool) :
    MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1 * p.2.2.2) P_Base := by
  have hdom := ((integrable_P_Base_w1_sq.const_mul 2).add (integrable_P_Base_w2_sq.const_mul 2)).add
    integrable_P_Base_z_sq
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1 * p.2.2.2) := by
    unfold dot2
    have hM := measurable_M_E2.comp (by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (p.1, p.2.1, p.2.2.1, p.2.2.2, b)))
    exact (((measurable_fst.comp hM).mul (measurable_fst.comp measurable_fst)).add
      ((measurable_snd.comp hM).mul (measurable_snd.comp measurable_fst))).mul
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine hdom.mono' hm.aestronglyMeasurable ?_
  refine MeasureTheory.ae_of_all _ fun p => ?_
  have hmw : |dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1| ≤ |p.1.1| + |p.1.2| := by
    unfold dot2 M_E2
    calc |Real.cos (phiM_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) * p.1.1 +
            Real.sin (phiM_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) * p.1.2|
        ≤ |Real.cos _ * p.1.1| + |Real.sin _ * p.1.2| := abs_add_le _ _
      _ = |Real.cos _| * |p.1.1| + |Real.sin _| * |p.1.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |p.1.1| + 1 * |p.1.2| := by
            gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
      _ = |p.1.1| + |p.1.2| := by ring
  have hsq : (dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1) ^ 2 ≤
      2 * p.1.1 ^ 2 + 2 * p.1.2 ^ 2 := by
    have h1 : (dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1) ^ 2 ≤ (|p.1.1| + |p.1.2|) ^ 2 := by
      rw [← sq_abs]
      gcongr
    nlinarith [sq_nonneg (|p.1.1| - |p.1.2|), sq_abs p.1.1, sq_abs p.1.2]
  rw [Real.norm_eq_abs, abs_mul]
  change |dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1| * |p.2.2.2| ≤
    (2 * p.1.1 ^ 2 + 2 * p.1.2 ^ 2) + p.2.2.2 ^ 2
  nlinarith [sq_nonneg (|dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1| - |p.2.2.2|),
    sq_abs (dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1), sq_abs p.2.2.2]

lemma integral_MW_mul_Z_zero {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, dot2 (M_E2 ω) ω.1 * ω.2.2.2.1 ∂P_E2 rho = 0 := by
  have hm : Measurable (fun ω : OmegaE2 => dot2 (M_E2 ω) ω.1 * ω.2.2.2.1) := by
    unfold dot2
    exact (((measurable_fst.comp measurable_M_E2).mul (measurable_fst.comp measurable_fst)).add
      ((measurable_snd.comp measurable_M_E2).mul (measurable_snd.comp measurable_fst))).mul
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  rw [integral_P_E2_bool hrho hm (integrable_P_Base_MW_z true) (integrable_P_Base_MW_z false)]
  have hzero : ∀ b : Bool,
      (∫ p : (ℝ × ℝ) × ℝ × ℝ × ℝ,
        dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1 * p.2.2.2 ∂P_Base) = 0 := by
    intro b
    unfold P_Base
    rw [MeasureTheory.integral_prod _ (integrable_P_Base_MW_z b)]
    have h1 : ∀ w : ℝ × ℝ,
        (∫ x : ℝ × ℝ × ℝ,
          dot2 (M_E2 (w, x.1, x.2.1, x.2.2, b)) w * x.2.2
            ∂(unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1)))) = 0 := by
      intro w
      have hm_x : Measurable (fun x : ℝ × ℝ × ℝ =>
          dot2 (M_E2 (w, x.1, x.2.1, x.2.2, b)) w * x.2.2) := by
        unfold dot2 M_E2 phiM_E2
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          fun_prop
        · simp only [↓reduceIte]
          exact (((Real.measurable_cos.comp
              (measurable_phiMirror.comp (measurable_const.prodMk measurable_fst))).mul
              measurable_const).add
            ((Real.measurable_sin.comp
              (measurable_phiMirror.comp (measurable_const.prodMk measurable_fst))).mul
              measurable_const)).mul (measurable_snd.comp measurable_snd)
      have hw_int : MeasureTheory.Integrable (fun x : ℝ × ℝ × ℝ =>
          dot2 (M_E2 (w, x.1, x.2.1, x.2.2, b)) w * x.2.2)
          (unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) := by
        have hdom : MeasureTheory.Integrable (fun x : ℝ × ℝ × ℝ =>
            (|w.1| + |w.2|) * |x.2.2|)
            (unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) := by
          have hz : MeasureTheory.Integrable (fun z : ℝ => |z|) (ProbabilityTheory.gaussianReal 0 1) :=
            (ProbabilityTheory.memLp_id_gaussianReal 1).integrable (by norm_num) |>.norm
          exact (hz.comp_snd _ |>.comp_snd _).const_mul (|w.1| + |w.2|)
        refine hdom.mono' hm_x.aestronglyMeasurable ?_
        refine MeasureTheory.ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_mul]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        unfold dot2 M_E2
        calc |Real.cos _ * w.1 + Real.sin _ * w.2|
            ≤ |Real.cos _ * w.1| + |Real.sin _ * w.2| := abs_add_le _ _
          _ = |Real.cos _| * |w.1| + |Real.sin _| * |w.2| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |w.1| + 1 * |w.2| := by
                gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
          _ = |w.1| + |w.2| := by ring
      rw [MeasureTheory.integral_prod _ hw_int]
      have h2 : ∀ φX : ℝ,
          (∫ y : ℝ × ℝ, dot2 (M_E2 (w, φX, y.1, y.2, b)) w * y.2
            ∂(unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) = 0 := by
        intro φX
        change (∫ y : ℝ × ℝ, dot2 (M_E2 (w, φX, y.1, 0, b)) w * y.2
          ∂(unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) = 0
        rw [MeasureTheory.integral_prod_mul
          (fun φI : ℝ => dot2 (M_E2 (w, φX, φI, 0, b)) w) (fun z : ℝ => z),
          ProbabilityTheory.integral_id_gaussianReal, mul_zero]
      simp_rw [h2]
      simp
    simp_rw [h1]
    simp
  rw [hzero true, hzero false]
  ring

lemma integral_Y_E2_sq {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (tau : ℝ) :
    (∫ ω, (Y_E2 tau ω) ^ 2 ∂P_E2 rho) = 4 + tau ^ 2 := by
  have : MeasureTheory.IsProbabilityMeasure (bernMix rho) := isProbabilityMeasure_bernMix hrho
  have hY : (fun ω : OmegaE2 => (Y_E2 tau ω) ^ 2) =
      fun ω : OmegaE2 =>
        (4 * (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 +
        (4 * tau) * (dot2 (M_E2 ω) ω.1 * ω.2.2.2.1)) +
        tau ^ 2 * ω.2.2.2.1 ^ 2 := by
    ext ω; unfold Y_E2 w_E2; ring
  have hint_mwz : MeasureTheory.Integrable (fun ω : OmegaE2 => dot2 (M_E2 ω) ω.1 * ω.2.2.2.1)
      (P_E2 rho) := by
    have hdom := (integrable_MW_sq hrho).add (integrable_z_sq_P_E2 hrho)
    have hm : Measurable (fun ω : OmegaE2 => dot2 (M_E2 ω) ω.1 * ω.2.2.2.1) := by
      unfold dot2
      exact (((measurable_fst.comp measurable_M_E2).mul (measurable_fst.comp measurable_fst)).add
        ((measurable_snd.comp measurable_M_E2).mul (measurable_snd.comp measurable_fst))).mul
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    refine hdom.mono' hm.aestronglyMeasurable ?_
    refine MeasureTheory.ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul]
    change |dot2 (M_E2 ω) (w_E2 ω)| * |ω.2.2.2.1| ≤
      (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 + ω.2.2.2.1 ^ 2
    nlinarith [sq_nonneg (|dot2 (M_E2 ω) (w_E2 ω)| - |ω.2.2.2.1|),
      sq_abs (dot2 (M_E2 ω) (w_E2 ω)), sq_abs ω.2.2.2.1]
  have hint_z : (∫ ω : OmegaE2, ω.2.2.2.1 ^ 2 ∂P_E2 rho) = 1 := by
    have hmp : MeasureTheory.MeasurePreserving (fun ω : OmegaE2 => ω.2.2.2.1) (P_E2 rho)
        (ProbabilityTheory.gaussianReal 0 1) :=
      MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_fst
        (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
          (MeasureTheory.MeasurePreserving.comp MeasureTheory.measurePreserving_snd
            MeasureTheory.measurePreserving_snd))
    have hmap_int : (∫ ω : OmegaE2, ω.2.2.2.1 ^ 2 ∂P_E2 rho) =
        ∫ z : ℝ, z ^ 2 ∂((P_E2 rho).map (fun ω : OmegaE2 => ω.2.2.2.1)) :=
      (MeasureTheory.integral_map hmp.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    rw [hmap_int, hmp.map_eq, integral_id_sq_gaussianReal]
  have hadd1 :
      (∫ ω : OmegaE2,
          (4 * (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 +
            (4 * tau) * (dot2 (M_E2 ω) ω.1 * ω.2.2.2.1)) +
          tau ^ 2 * ω.2.2.2.1 ^ 2 ∂P_E2 rho) =
        (∫ ω : OmegaE2,
          4 * (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 +
            (4 * tau) * (dot2 (M_E2 ω) ω.1 * ω.2.2.2.1) ∂P_E2 rho) +
        (∫ ω : OmegaE2, tau ^ 2 * ω.2.2.2.1 ^ 2 ∂P_E2 rho) :=
    MeasureTheory.integral_add
      (((integrable_MW_sq hrho).const_mul 4).add (hint_mwz.const_mul (4 * tau)))
      ((integrable_z_sq_P_E2 hrho).const_mul (tau ^ 2))
  have hadd2 :
      (∫ ω : OmegaE2,
          4 * (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 +
            (4 * tau) * (dot2 (M_E2 ω) ω.1 * ω.2.2.2.1) ∂P_E2 rho) =
        (∫ ω : OmegaE2, 4 * (dot2 (M_E2 ω) (w_E2 ω)) ^ 2 ∂P_E2 rho) +
        (∫ ω : OmegaE2, (4 * tau) * (dot2 (M_E2 ω) ω.1 * ω.2.2.2.1) ∂P_E2 rho) :=
    MeasureTheory.integral_add ((integrable_MW_sq hrho).const_mul 4) (hint_mwz.const_mul (4 * tau))
  rw [hY, hadd1, hadd2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul,
    integral_MW_sq hrho, integral_MW_mul_Z_zero hrho, hint_z]
  ring

lemma integral_L_mul_Y_E2 {rho : ℝ} (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (tau : ℝ) :
    (∫ ω, L_E2 ω * Y_E2 tau ω ∂P_E2 rho) = 2 * rho := by
  have hm : Measurable (fun ω : OmegaE2 => L_E2 ω * Y_E2 tau ω) :=
    measurable_L_E2.mul (measurable_Y_E2 tau)
  have hint_P_Base : ∀ b : Bool,
      MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
        L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b) *
        Y_E2 tau (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) P_Base := by
    intro b
    have hdom : MeasureTheory.Integrable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
        (2 * p.1.1 ^ 2 + 2 * p.1.2 ^ 2) +
        (16 * p.1.1 ^ 2 + 16 * p.1.2 ^ 2 + 2 * tau ^ 2 * p.2.2.2 ^ 2)) P_Base :=
      ((integrable_P_Base_w1_sq.const_mul 2).add (integrable_P_Base_w2_sq.const_mul 2)).add
        ((((integrable_P_Base_w1_sq.const_mul 16).add (integrable_P_Base_w2_sq.const_mul 16))).add
          (integrable_P_Base_z_sq.const_mul (2 * tau ^ 2)))
    refine hdom.mono' ((hm.comp (by fun_prop : Measurable (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2, b)))).aestronglyMeasurable) ?_
    refine MeasureTheory.ae_of_all _ fun p => ?_
    set L0 := L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)
    set Y0 := Y_E2 tau (p.1, p.2.1, p.2.2.1, p.2.2.2, b)
    have hL_bd : |L0| ≤ |p.1.1| + |p.1.2| := by
      dsimp [L0, L_E2, dot2, X_E2]
      calc |Real.cos p.2.1 * p.1.1 + Real.sin p.2.1 * p.1.2|
          ≤ |Real.cos p.2.1 * p.1.1| + |Real.sin p.2.1 * p.1.2| := abs_add_le _ _
        _ = |Real.cos p.2.1| * |p.1.1| + |Real.sin p.2.1| * |p.1.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |p.1.1| + 1 * |p.1.2| := by
              gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
        _ = |p.1.1| + |p.1.2| := by ring
    have hmw_bd : |dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1| ≤ |p.1.1| + |p.1.2| := by
      dsimp [dot2, M_E2]
      calc |Real.cos _ * p.1.1 + Real.sin _ * p.1.2|
          ≤ |Real.cos _ * p.1.1| + |Real.sin _ * p.1.2| := abs_add_le _ _
        _ = |Real.cos _| * |p.1.1| + |Real.sin _| * |p.1.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * |p.1.1| + 1 * |p.1.2| := by
              gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
        _ = |p.1.1| + |p.1.2| := by ring
    have hL_sq : L0 ^ 2 ≤ 2 * p.1.1 ^ 2 + 2 * p.1.2 ^ 2 := by
      have h1 : L0 ^ 2 ≤ (|p.1.1| + |p.1.2|) ^ 2 := by
        rw [← sq_abs]
        gcongr
      nlinarith [sq_nonneg (|p.1.1| - |p.1.2|), sq_abs p.1.1, sq_abs p.1.2]
    have hmw_sq : (dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1) ^ 2 ≤
        2 * p.1.1 ^ 2 + 2 * p.1.2 ^ 2 := by
      have h1 : (dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1) ^ 2 ≤ (|p.1.1| + |p.1.2|) ^ 2 := by
        rw [← sq_abs]
        gcongr
      nlinarith [sq_nonneg (|p.1.1| - |p.1.2|), sq_abs p.1.1, sq_abs p.1.2]
    have hY_sq : Y0 ^ 2 ≤ 16 * p.1.1 ^ 2 + 16 * p.1.2 ^ 2 + 2 * tau ^ 2 * p.2.2.2 ^ 2 := by
      dsimp [Y0, Y_E2]
      nlinarith [sq_nonneg (2 * dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, b)) p.1 - tau * p.2.2.2)]
    rw [Real.norm_eq_abs, abs_mul]
    change |L0| * |Y0| ≤
      2 * p.1.1 ^ 2 + 2 * p.1.2 ^ 2 + (16 * p.1.1 ^ 2 + 16 * p.1.2 ^ 2 + 2 * tau ^ 2 * p.2.2.2 ^ 2)
    nlinarith [sq_nonneg (|L0| - |Y0|), sq_abs L0, sq_abs Y0]
  rw [integral_P_E2_bool hrho hm (hint_P_Base true) (hint_P_Base false)]
  have htrue_val :
      (∫ p : (ℝ × ℝ) × ℝ × ℝ × ℝ,
        L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true) *
        Y_E2 tau (p.1, p.2.1, p.2.2.1, p.2.2.2, true) ∂P_Base) = 2 := by
    have h_eq : (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
        L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true) *
        Y_E2 tau (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) =
        fun p => 2 * (dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1) ^ 2 +
          tau * (dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1 * p.2.2.2) := by
      ext p
      have hm_eq : dot2 (M_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) p.1 =
          dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1 := by
        exact dot2_mirror p.1 p.2.1
      dsimp [L_E2, Y_E2, X_E2]
      rw [hm_eq]
      ring
    rw [h_eq]
    have h_cross_int : MeasureTheory.Integrable
        (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1 * p.2.2.2) P_Base := by
      have hdom := integrable_P_Base_L_sq.add integrable_P_Base_z_sq
      refine hdom.mono' (by unfold dot2; fun_prop) ?_
      refine MeasureTheory.ae_of_all _ fun p => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hL_eq : L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true) =
          dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1 := rfl
      change |dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1| * |p.2.2.2| ≤
        (L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true)) ^ 2 + p.2.2.2 ^ 2
      rw [hL_eq]
      nlinarith [sq_nonneg (|dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1| - |p.2.2.2|),
        sq_abs (dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1), sq_abs p.2.2.2]
    have h_L2_int : MeasureTheory.Integrable
        (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          (dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1) ^ 2) P_Base :=
      integrable_P_Base_L_sq
    rw [MeasureTheory.integral_add (h_L2_int.const_mul 2) (h_cross_int.const_mul tau)]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hL2 : (∫ p : (ℝ × ℝ) × ℝ × ℝ × ℝ,
        (dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1) ^ 2 ∂P_Base) = 1 := by
      unfold P_Base
      have h_L2_eq : (fun p : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
          (dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1) ^ 2) =
          fun p => L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, true) ^ 2 := rfl
      rw [h_L2_eq, MeasureTheory.integral_prod_symm _ integrable_P_Base_L_sq]
      have h1 : ∀ x : ℝ × ℝ × ℝ,
          (∫ w : ℝ × ℝ, L_E2 (w, x.1, x.2.1, x.2.2, true) ^ 2 ∂gauss2D) = 1 :=
        fun x => integral_gauss2D_dot_sq x.1
      simp_rw [h1]
      simp
    have hcross0 : (∫ p : (ℝ × ℝ) × ℝ × ℝ × ℝ,
        dot2 (Real.cos p.2.1, Real.sin p.2.1) p.1 * p.2.2.2 ∂P_Base) = 0 := by
      unfold P_Base
      rw [MeasureTheory.integral_prod _ h_cross_int]
      have h1 : ∀ w : ℝ × ℝ,
          (∫ x : ℝ × ℝ × ℝ,
            dot2 (Real.cos x.1, Real.sin x.1) w * x.2.2
              ∂(unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1)))) = 0 := by
        intro w
        rw [MeasureTheory.integral_prod_mul
          (fun φX : ℝ => dot2 (Real.cos φX, Real.sin φX) w)
          (fun y : ℝ × ℝ => y.2)]
        have hy : (∫ y : ℝ × ℝ, y.2 ∂(unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) = 0 := by
          have h1y : (fun y : ℝ × ℝ => y.2) = fun y => (1 : ℝ) * y.2 := by ext y; ring
          rw [h1y, MeasureTheory.integral_prod_mul (fun _ : ℝ => (1 : ℝ)) (fun z : ℝ => z),
            ProbabilityTheory.integral_id_gaussianReal, mul_zero]
        rw [hy, mul_zero]
      simp_rw [h1]
      simp
    rw [hL2, hcross0]
    ring
  have hfalse_val :
      (∫ p : (ℝ × ℝ) × ℝ × ℝ × ℝ,
        L_E2 (p.1, p.2.1, p.2.2.1, p.2.2.2, false) *
        Y_E2 tau (p.1, p.2.1, p.2.2.1, p.2.2.2, false) ∂P_Base) = 0 := by
    unfold P_Base
    rw [MeasureTheory.integral_prod _ (hint_P_Base false)]
    have h1 : ∀ w : ℝ × ℝ,
        (∫ x : ℝ × ℝ × ℝ,
          L_E2 (w, x.1, x.2.1, x.2.2, false) * Y_E2 tau (w, x.1, x.2.1, x.2.2, false)
            ∂(unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1)))) = 0 := by
      intro w
      have hw_int : MeasureTheory.Integrable (fun x : ℝ × ℝ × ℝ =>
          L_E2 (w, x.1, x.2.1, x.2.2, false) * Y_E2 tau (w, x.1, x.2.1, x.2.2, false))
          (unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) := by
        have hdom : MeasureTheory.Integrable (fun x : ℝ × ℝ × ℝ =>
            (|w.1| + |w.2|) * (2 * (|w.1| + |w.2|) + |tau| * |x.2.2|))
            (unifAngle.prod (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) := by
          have hz : MeasureTheory.Integrable (fun z : ℝ => |z|) (ProbabilityTheory.gaussianReal 0 1) :=
            (ProbabilityTheory.memLp_id_gaussianReal 1).integrable (by norm_num) |>.norm
          exact (MeasureTheory.integrable_const (2 * (|w.1| + |w.2|))).add
            ((hz.comp_snd _ |>.comp_snd _).const_mul |tau|) |>.const_mul (|w.1| + |w.2|)
        refine hdom.mono' (by
          unfold L_E2 Y_E2 dot2 X_E2 M_E2 phiM_E2
          simp only [Bool.false_eq_true, ↓reduceIte]
          fun_prop) ?_
        refine MeasureTheory.ae_of_all _ fun x => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have hL_bd : |L_E2 (w, x.1, x.2.1, x.2.2, false)| ≤ |w.1| + |w.2| := by
          unfold L_E2 dot2 X_E2
          calc |Real.cos x.1 * w.1 + Real.sin x.1 * w.2|
              ≤ |Real.cos x.1 * w.1| + |Real.sin x.1 * w.2| := abs_add_le _ _
            _ = |Real.cos x.1| * |w.1| + |Real.sin x.1| * |w.2| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * |w.1| + 1 * |w.2| := by
                  gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            _ = |w.1| + |w.2| := by ring
        have hY_bd : |Y_E2 tau (w, x.1, x.2.1, x.2.2, false)| ≤
            2 * (|w.1| + |w.2|) + |tau| * |x.2.2| := by
          unfold Y_E2 dot2 M_E2 phiM_E2
          simp only [Bool.false_eq_true, ↓reduceIte]
          calc |2 * (Real.cos x.2.1 * w.1 + Real.sin x.2.1 * w.2) + tau * x.2.2|
              ≤ |2 * (Real.cos x.2.1 * w.1 + Real.sin x.2.1 * w.2)| + |tau * x.2.2| :=
                  abs_add_le _ _
            _ = 2 * |Real.cos x.2.1 * w.1 + Real.sin x.2.1 * w.2| + |tau| * |x.2.2| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 2 * (|Real.cos x.2.1| * |w.1| + |Real.sin x.2.1| * |w.2|) + |tau| * |x.2.2| := by
                  gcongr; calc |Real.cos x.2.1 * w.1 + Real.sin x.2.1 * w.2|
                      ≤ |Real.cos x.2.1 * w.1| + |Real.sin x.2.1 * w.2| := abs_add_le _ _
                    _ = _ := by rw [abs_mul, abs_mul]
            _ ≤ 2 * (1 * |w.1| + 1 * |w.2|) + |tau| * |x.2.2| := by
                  gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            _ = 2 * (|w.1| + |w.2|) + |tau| * |x.2.2| := by ring
        exact mul_le_mul hL_bd hY_bd (abs_nonneg _) (by positivity)
      rw [MeasureTheory.integral_prod _ hw_int]
      have h2 : ∀ φX : ℝ,
          (∫ y : ℝ × ℝ,
            L_E2 (w, φX, y.1, y.2, false) * Y_E2 tau (w, φX, y.1, y.2, false)
              ∂(unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) = 0 := by
        intro φX
        have heq : (fun y : ℝ × ℝ =>
            L_E2 (w, φX, y.1, y.2, false) * Y_E2 tau (w, φX, y.1, y.2, false)) =
            fun y : ℝ × ℝ =>
              2 * L_E2 (w, φX, 0, 0, false) * (Real.cos y.1 * w.1 + Real.sin y.1 * w.2) +
              tau * L_E2 (w, φX, 0, 0, false) * y.2 := by
          ext y
          unfold L_E2 Y_E2 dot2 X_E2 M_E2 phiM_E2
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        rw [heq]
        have hint1 : MeasureTheory.Integrable (fun y : ℝ × ℝ =>
            2 * L_E2 (w, φX, 0, 0, false) * (Real.cos y.1 * w.1 + Real.sin y.1 * w.2))
            (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1)) := by
          refine (MeasureTheory.integrable_const
              (|2 * L_E2 (w, φX, 0, 0, false)| * (|w.1| + |w.2|))).mono'
            (by fun_prop) ?_
          refine MeasureTheory.ae_of_all _ fun y => ?_
          rw [Real.norm_eq_abs, abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          calc |Real.cos y.1 * w.1 + Real.sin y.1 * w.2|
              ≤ |Real.cos y.1 * w.1| + |Real.sin y.1 * w.2| := abs_add_le _ _
            _ = |Real.cos y.1| * |w.1| + |Real.sin y.1| * |w.2| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * |w.1| + 1 * |w.2| := by
                  gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            _ = |w.1| + |w.2| := by ring
        have hint2 : MeasureTheory.Integrable (fun y : ℝ × ℝ =>
            tau * L_E2 (w, φX, 0, 0, false) * y.2)
            (unifAngle.prod (ProbabilityTheory.gaussianReal 0 1)) :=
          ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable (by norm_num)).comp_snd _ |>.const_mul _
        rw [MeasureTheory.integral_add hint1 hint2]
        have hi1 : (∫ y : ℝ × ℝ,
            2 * L_E2 (w, φX, 0, 0, false) * (Real.cos y.1 * w.1 + Real.sin y.1 * w.2)
              ∂(unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) = 0 := by
          have hmul1 : (fun y : ℝ × ℝ =>
              2 * L_E2 (w, φX, 0, 0, false) * (Real.cos y.1 * w.1 + Real.sin y.1 * w.2)) =
              fun y : ℝ × ℝ =>
                (2 * L_E2 (w, φX, 0, 0, false) * (Real.cos y.1 * w.1 + Real.sin y.1 * w.2)) *
                  ((fun _ : ℝ => (1 : ℝ)) y.2) := by
            ext y; ring
          rw [hmul1, MeasureTheory.integral_prod_mul
            (fun φI : ℝ => 2 * L_E2 (w, φX, 0, 0, false) * (Real.cos φI * w.1 + Real.sin φI * w.2))
            (fun _ : ℝ => (1 : ℝ))]
          have hφ : (∫ φI : ℝ,
              2 * L_E2 (w, φX, 0, 0, false) * (Real.cos φI * w.1 + Real.sin φI * w.2)
                ∂unifAngle) = 0 := by
            have hcos : MeasureTheory.Integrable (fun φI : ℝ => Real.cos φI * w.1) unifAngle :=
              (MeasureTheory.Integrable.of_mem_Icc (-1) 1 (by fun_prop)
                (MeasureTheory.ae_of_all _ fun φ => abs_le.mp (Real.abs_cos_le_one φ))).mul_const _
            have hsin : MeasureTheory.Integrable (fun φI : ℝ => Real.sin φI * w.2) unifAngle :=
              (MeasureTheory.Integrable.of_mem_Icc (-1) 1 (by fun_prop)
                (MeasureTheory.ae_of_all _ fun φ => abs_le.mp (Real.abs_sin_le_one φ))).mul_const _
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hcos hsin,
              MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const,
              integral_unifAngle_cos, integral_unifAngle_sin]
            ring
          rw [hφ, zero_mul]
        have hi2 : (∫ y : ℝ × ℝ, tau * L_E2 (w, φX, 0, 0, false) * y.2
            ∂(unifAngle.prod (ProbabilityTheory.gaussianReal 0 1))) = 0 := by
          rw [MeasureTheory.integral_prod_mul
            (fun _ : ℝ => tau * L_E2 (w, φX, 0, 0, false)) (fun z : ℝ => z),
            ProbabilityTheory.integral_id_gaussianReal, mul_zero]
        rw [hi1, hi2, add_zero]
      simp_rw [h2]
      simp
    simp_rw [h1]
    simp
  rw [htrue_val, hfalse_val]
  ring

/-- Root Theorem 8 (`same_marginals_joint_gain_half`): E2 circular mirror witness proving:
(i) all three pairwise marginal laws `(X, M)`, `(w, M)`, `(X, w)` are identical for all `rho ∈ [0, 1]`;
(ii) `E[X] = (0, 0)` (and `X` is uncorrelated with every measurable function of `M`), so the
factorized decoder `D_fact = 0` achieves MSE reduction `0`;
(iii) the joint linear decoder `D_joint (rho, tau, Y)` achieves exact MSE reduction
`4 * rho^2 / (4 + tau^2)`, evaluating to `0` at `rho = 0` and `1/2` at `rho = 1, tau = 2`. -/
theorem same_marginals_joint_gain_half
    {rho₁ rho₂ rho tau : ℝ}
    (hrho₁ : rho₁ ∈ Set.Icc (0 : ℝ) 1) (hrho₂ : rho₂ ∈ Set.Icc (0 : ℝ) 1)
    (hrho : rho ∈ Set.Icc (0 : ℝ) 1) (htau : 0 < tau) :
    (P_E2 rho₁).map (fun ω => (X_E2 ω, M_E2 ω)) = (P_E2 rho₂).map (fun ω => (X_E2 ω, M_E2 ω)) ∧
    (P_E2 rho₁).map (fun ω => (w_E2 ω, M_E2 ω)) = (P_E2 rho₂).map (fun ω => (w_E2 ω, M_E2 ω)) ∧
    (P_E2 rho₁).map (fun ω => (X_E2 ω, w_E2 ω)) = (P_E2 rho₂).map (fun ω => (X_E2 ω, w_E2 ω)) ∧
    (∫ ω, X_E2 ω ∂P_E2 rho) = (0, 0) ∧
    (∀ f : ℝ × ℝ → ℝ, Measurable f →
      (∫ ω, f (M_E2 ω) * (X_E2 ω).1 ∂P_E2 rho = 0 ∧
       ∫ ω, f (M_E2 ω) * (X_E2 ω).2 ∂P_E2 rho = 0)) ∧
    (∫ ω, (L_E2 ω) ^ 2 ∂P_E2 rho) -
      (∫ ω, (L_E2 ω - D_fact tau (Y_E2 tau ω)) ^ 2 ∂P_E2 rho) = 0 ∧
    (∫ ω, (L_E2 ω) ^ 2 ∂P_E2 rho) -
      (∫ ω, (L_E2 ω - D_joint rho tau (Y_E2 tau ω)) ^ 2 ∂P_E2 rho) =
      4 * rho ^ 2 / (4 + tau ^ 2) ∧
    (4 * (0 : ℝ) ^ 2 / (4 + tau ^ 2) = 0) ∧
    (4 * (1 : ℝ) ^ 2 / (4 + (2 : ℝ) ^ 2) = 1 / 2) := by
  have hXM : (P_E2 rho₁).map (fun ω => (X_E2 ω, M_E2 ω)) =
      (P_E2 rho₂).map (fun ω => (X_E2 ω, M_E2 ω)) :=
    (map_XM_eq hrho₁).trans (map_XM_eq hrho₂).symm
  have hwM : (P_E2 rho₁).map (fun ω => (w_E2 ω, M_E2 ω)) =
      (P_E2 rho₂).map (fun ω => (w_E2 ω, M_E2 ω)) :=
    (map_wM_eq hrho₁).trans (map_wM_eq hrho₂).symm
  have hXw : (P_E2 rho₁).map (fun ω => (X_E2 ω, w_E2 ω)) =
      (P_E2 rho₂).map (fun ω => (X_E2 ω, w_E2 ω)) :=
    (map_Xw_eq hrho₁).trans (map_Xw_eq hrho₂).symm
  have hEX : (∫ ω, X_E2 ω ∂P_E2 rho) = (0, 0) := integral_X_E2_eq hrho
  have horth : ∀ f : ℝ × ℝ → ℝ, Measurable f →
      (∫ ω, f (M_E2 ω) * (X_E2 ω).1 ∂P_E2 rho = 0 ∧
       ∫ ω, f (M_E2 ω) * (X_E2 ω).2 ∂P_E2 rho = 0) := by
    intro f hf_meas
    have hlaw := map_XM_eq hrho
    constructor
    · have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 * f p.2) :=
        (measurable_fst.comp measurable_fst).mul (hf_meas.comp measurable_snd)
      have heq : (fun ω : OmegaE2 => f (M_E2 ω) * (X_E2 ω).1) =
          fun ω : OmegaE2 => (X_E2 ω, M_E2 ω).1.1 * f (X_E2 ω, M_E2 ω).2 := by
        ext ω; simp [mul_comm]
      rw [heq, ← MeasureTheory.integral_map (measurable_X_E2.prodMk measurable_M_E2).aemeasurable
        hm.aestronglyMeasurable, hlaw,
        MeasureTheory.integral_prod_mul (fun x : ℝ × ℝ => x.1) f]
      have hx : (∫ x : ℝ × ℝ, x.1 ∂circLaw) = 0 := by
        unfold circLaw
        rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
        exact integral_unifAngle_cos
      rw [hx, zero_mul]
    · have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 * f p.2) :=
        (measurable_snd.comp measurable_fst).mul (hf_meas.comp measurable_snd)
      have heq : (fun ω : OmegaE2 => f (M_E2 ω) * (X_E2 ω).2) =
          fun ω : OmegaE2 => (X_E2 ω, M_E2 ω).1.2 * f (X_E2 ω, M_E2 ω).2 := by
        ext ω; simp [mul_comm]
      rw [heq, ← MeasureTheory.integral_map (measurable_X_E2.prodMk measurable_M_E2).aemeasurable
        hm.aestronglyMeasurable, hlaw,
        MeasureTheory.integral_prod_mul (fun x : ℝ × ℝ => x.2) f]
      have hx : (∫ x : ℝ × ℝ, x.2 ∂circLaw) = 0 := by
        unfold circLaw
        rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
        exact integral_unifAngle_sin
      rw [hx, zero_mul]
  have hD_fact :
      (∫ ω, (L_E2 ω) ^ 2 ∂P_E2 rho) -
        (∫ ω, (L_E2 ω - D_fact tau (Y_E2 tau ω)) ^ 2 ∂P_E2 rho) = 0 := by
    simp [D_fact]
  have hD_joint :
      (∫ ω, (L_E2 ω) ^ 2 ∂P_E2 rho) -
        (∫ ω, (L_E2 ω - D_joint rho tau (Y_E2 tau ω)) ^ 2 ∂P_E2 rho) =
        4 * rho ^ 2 / (4 + tau ^ 2) := by
    set c : ℝ := rho * (2 / (4 + tau ^ 2))
    have hD_eq : ∀ ω : OmegaE2, D_joint rho tau (Y_E2 tau ω) = c * Y_E2 tau ω := by
      intro ω; unfold D_joint; dsimp [c]; ring
    have hexp : (fun ω : OmegaE2 => (L_E2 ω - D_joint rho tau (Y_E2 tau ω)) ^ 2) =
        fun ω : OmegaE2 =>
          ((L_E2 ω) ^ 2 - (2 * c) * (L_E2 ω * Y_E2 tau ω)) + c ^ 2 * (Y_E2 tau ω) ^ 2 := by
      ext ω; rw [hD_eq ω]; ring
    have hL2 := integrable_L_E2_sq hrho
    have hLY := integrable_L_mul_Y_E2 hrho tau
    have hY2 := integrable_Y_E2_sq hrho tau
    have hadd_J :
        (∫ ω : OmegaE2,
            ((L_E2 ω) ^ 2 - (2 * c) * (L_E2 ω * Y_E2 tau ω)) + c ^ 2 * (Y_E2 tau ω) ^ 2 ∂P_E2 rho) =
          (∫ ω : OmegaE2, (L_E2 ω) ^ 2 - (2 * c) * (L_E2 ω * Y_E2 tau ω) ∂P_E2 rho) +
          (∫ ω : OmegaE2, c ^ 2 * (Y_E2 tau ω) ^ 2 ∂P_E2 rho) :=
      MeasureTheory.integral_add (hL2.sub (hLY.const_mul (2 * c))) (hY2.const_mul (c ^ 2))
    have hsub_J :
        (∫ ω : OmegaE2, (L_E2 ω) ^ 2 - (2 * c) * (L_E2 ω * Y_E2 tau ω) ∂P_E2 rho) =
          (∫ ω : OmegaE2, (L_E2 ω) ^ 2 ∂P_E2 rho) -
          (∫ ω : OmegaE2, (2 * c) * (L_E2 ω * Y_E2 tau ω) ∂P_E2 rho) :=
      MeasureTheory.integral_sub hL2 (hLY.const_mul (2 * c))
    rw [hexp, hadd_J, hsub_J,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_L_mul_Y_E2 hrho tau, integral_Y_E2_sq hrho tau]
    have hpos : (4 + tau ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp [c]
    field_simp
    ring
  refine ⟨hXM, hwM, hXw, hEX, horth, hD_fact, hD_joint, by norm_num, by norm_num⟩

end

end Stage7.QuarterTurnLeak

#print axioms Stage7.QuarterTurnLeak.port_bit_risk_exact
#print axioms Stage7.QuarterTurnLeak.gray_best_blind_gap
#print axioms Stage7.QuarterTurnLeak.full_symbol_perm_zero_gap
#print axioms Stage7.QuarterTurnLeak.positive_scale_hard_invariant
#print axioms Stage7.QuarterTurnLeak.walk_no_crosstalk
#print axioms Stage7.QuarterTurnLeak.threshold_gaussian_port_bias
#print axioms Stage7.QuarterTurnLeak.matched_pure_bit_garbling
#print axioms Stage7.QuarterTurnLeak.same_marginals_joint_gain_half
