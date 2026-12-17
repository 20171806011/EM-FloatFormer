import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

/-!
# Stage 7: Binary Cache-Feedback Phase Transition (`Stage7.BinaryCache`)

Formalization and kernel verification of Theorem 2 (All-Randomized 1-Bit Cache-Feedback
Phase Transition) over the 4-state Walsh-Hadamard system `Fin 4`:
- Uniform latent signs `s1`, `s2` on `Fin 4` and valid randomized 1-bit kernels `ValidKernel p`;
- Exact conditional-expectation squared-energy operator `condEnergy` covering both degenerate
  constant caches (`p1 = 0 ∨ p1 = 1`) and non-degenerate caches (`0 < p1 < 1`);
- `binary_condmean_rank_one`: centered unit-variance binary random variable `uBit` and rank-1
  representation of conditional-expectation energy;
- `binary_bessel_budget`: `0 ≤ b1Sq p`, `0 ≤ b2Sq p`, and `b1Sq p + b2Sq p ≤ 1` for all
  randomized kernels `p : Fin 4 → ℝ` satisfying `ValidKernel p`;
- `all_binary_encoders_envelope`: universal blind risk-reduction upper bound and exact
  attainment by deterministic encoders `encS1` and `encS2`;
- `binary_switch_exact` & `binary_switch_3_2`: exact phase transition at
  `lamStar = (2 * B - A) / (A - B)` (and concrete `A = 3, B = 2, lamStar = 1`);
- `guided_never_switches`: cache-guided optimal risk is `A * lam / (1 + lam)` for all `lam > 0`,
  strictly attained by `encS1`.
-/

namespace Stage7.BinaryCache

/-! ## Section 1: Finite State Space (`Fin 4`), Signs, and Kernel Primitives -/

/-- First Rademacher sign on `Fin 4`: `(+1, +1, -1, -1)`. -/
def s1 : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Second Rademacher sign on `Fin 4`: `(+1, -1, +1, -1)`. -/
def s2 : Fin 4 → ℝ := ![1, -1, 1, -1]

/-- Third Walsh sign `s1 * s2` on `Fin 4`: `(+1, -1, -1, +1)`. -/
def s3 : Fin 4 → ℝ := ![1, -1, -1, 1]

@[simp] theorem s1_0 : s1 0 = 1 := rfl
@[simp] theorem s1_1 : s1 1 = 1 := rfl
@[simp] theorem s1_2 : s1 2 = -1 := rfl
@[simp] theorem s1_3 : s1 3 = -1 := rfl

@[simp] theorem s2_0 : s2 0 = 1 := rfl
@[simp] theorem s2_1 : s2 1 = -1 := rfl
@[simp] theorem s2_2 : s2 2 = 1 := rfl
@[simp] theorem s2_3 : s2 3 = -1 := rfl

@[simp] theorem s3_0 : s3 0 = 1 := rfl
@[simp] theorem s3_1 : s3 1 = -1 := rfl
@[simp] theorem s3_2 : s3 2 = -1 := rfl
@[simp] theorem s3_3 : s3 3 = 1 := rfl

/-- Uniform expectation on `Fin 4`. -/
noncomputable def unifE (f : Fin 4 → ℝ) : ℝ := (1 / 4 : ℝ) * ∑ x : Fin 4, f x

theorem unifE_s1 : unifE s1 = 0 := by
  unfold unifE
  rw [Fin.sum_univ_four]
  norm_num

theorem unifE_s2 : unifE s2 = 0 := by
  unfold unifE
  rw [Fin.sum_univ_four]
  norm_num

theorem unifE_s3 : unifE s3 = 0 := by
  unfold unifE
  rw [Fin.sum_univ_four]
  norm_num

theorem s1_s2_orthogonal : unifE (fun x => s1 x * s2 x) = 0 := by
  unfold unifE
  rw [Fin.sum_univ_four]
  norm_num

/-- Valid randomized 1-bit encoder kernel `p : Fin 4 → [0, 1]`. -/
def ValidKernel (p : Fin 4 → ℝ) : Prop := ∀ x : Fin 4, 0 ≤ p x ∧ p x ≤ 1

/-- Marginal probability of message `M = 1`. -/
noncomputable def p1 (p : Fin 4 → ℝ) : ℝ := (1 / 4 : ℝ) * ∑ x : Fin 4, p x

/-- Marginal probability of message `M = 0`. -/
noncomputable def p0 (p : Fin 4 → ℝ) : ℝ := 1 - p1 p

theorem p0_eq_unifE (p : Fin 4 → ℝ) : p0 p = (1 / 4 : ℝ) * ∑ x : Fin 4, (1 - p x) := by
  unfold p0 p1
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  ring

theorem p1_nonneg {p : Fin 4 → ℝ} (hp : ValidKernel p) : 0 ≤ p1 p := by
  unfold p1
  rw [Fin.sum_univ_four]
  have h0 := (hp 0).1
  have h1 := (hp 1).1
  have h2 := (hp 2).1
  have h3 := (hp 3).1
  linarith

theorem p1_le_one {p : Fin 4 → ℝ} (hp : ValidKernel p) : p1 p ≤ 1 := by
  unfold p1
  rw [Fin.sum_univ_four]
  have h0 := (hp 0).2
  have h1 := (hp 1).2
  have h2 := (hp 2).2
  have h3 := (hp 3).2
  linarith

theorem p0_nonneg {p : Fin 4 → ℝ} (hp : ValidKernel p) : 0 ≤ p0 p := by
  unfold p0
  linarith [p1_le_one hp]

theorem p0_le_one {p : Fin 4 → ℝ} (hp : ValidKernel p) : p0 p ≤ 1 := by
  unfold p0
  linarith [p1_nonneg hp]

theorem p1_interior_of_ne {p : Fin 4 → ℝ} (hp : ValidKernel p)
    (hne : ¬(p1 p = 0 ∨ p1 p = 1)) : 0 < p1 p ∧ p1 p < 1 := by
  push Not at hne
  exact ⟨lt_of_le_of_ne (p1_nonneg hp) (Ne.symm hne.1), lt_of_le_of_ne (p1_le_one hp) hne.2⟩

/-- Exact conditional-expectation squared-energy operator `E[E[s | M]^2]`, returning `0` on
degenerate constant caches (`p1 p = 0 ∨ p1 p = 1`) without division-by-zero hacks. -/
noncomputable def condEnergy (p s : Fin 4 → ℝ) : ℝ :=
  if p1 p = 0 ∨ p1 p = 1 then 0
  else ((1 / 4 : ℝ) * ∑ x : Fin 4, s x * p x) ^ 2 / (p1 p * (1 - p1 p))

/-- Squared conditional-mean projection onto `s1`. -/
noncomputable def b1Sq (p : Fin 4 → ℝ) : ℝ := condEnergy p s1

/-- Squared conditional-mean projection onto `s2`. -/
noncomputable def b2Sq (p : Fin 4 → ℝ) : ℝ := condEnergy p s2

/-! ## Section 2: Joint Space (`Fin 4 × Bool`), Conditional Mean, and Rank-One Energy -/

/-- Joint probability mass on `Fin 4 × Bool` (`true = 1`, `false = 0`). -/
noncomputable def jointProb (p : Fin 4 → ℝ) (x : Fin 4) (m : Bool) : ℝ :=
  (1 / 4 : ℝ) * if m then p x else 1 - p x

/-- Expectation over `Fin 4 × Bool` under `jointProb p`. -/
noncomputable def jointE (p : Fin 4 → ℝ) (g : Fin 4 → Bool → ℝ) : ℝ :=
  ∑ x : Fin 4, ∑ m : Bool, jointProb p x m * g x m

/-- Exact Bayes conditional expectation `E[s | M = m]`, returning `0` on zero-probability cells. -/
noncomputable def condMeanS (p s : Fin 4 → ℝ) (m : Bool) : ℝ :=
  if m then
    if p1 p = 0 then 0 else ((1 / 4 : ℝ) * ∑ x : Fin 4, s x * p x) / p1 p
  else
    if p0 p = 0 then 0 else ((1 / 4 : ℝ) * ∑ x : Fin 4, s x * (1 - p x)) / p0 p

/-- Centered unit-variance 1-bit random variable `u_m` on `M ∈ Bool`. -/
noncomputable def uBit (p : Fin 4 → ℝ) (m : Bool) : ℝ :=
  if m then (1 - p1 p) / Real.sqrt (p1 p * (1 - p1 p))
  else -(p1 p) / Real.sqrt (p1 p * (1 - p1 p))

theorem jointProb_nonneg {p : Fin 4 → ℝ} (hp : ValidKernel p) (x : Fin 4) (m : Bool) :
    0 ≤ jointProb p x m := by
  unfold jointProb
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hx := (hp x).2
    linarith
  · simp only [↓reduceIte]
    have hx := (hp x).1
    linarith

theorem jointProb_marginal_true (p : Fin 4 → ℝ) :
    ∑ x : Fin 4, jointProb p x true = p1 p := by
  unfold jointProb p1
  simp only [Fin.sum_univ_four, ↓reduceIte]
  ring

theorem jointProb_marginal_false (p : Fin 4 → ℝ) :
    ∑ x : Fin 4, jointProb p x false = p0 p := by
  unfold jointProb p0 p1
  simp only [Fin.sum_univ_four, Bool.false_eq_true, ↓reduceIte]
  ring

theorem jointE_one (p : Fin 4 → ℝ) : jointE p (fun _ _ => 1) = 1 := by
  unfold jointE jointProb
  simp only [Fin.sum_univ_four, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

theorem jointE_msg (p : Fin 4 → ℝ) (g : Bool → ℝ) :
    jointE p (fun _ m => g m) = p1 p * g true + p0 p * g false := by
  unfold jointE jointProb p0 p1
  simp only [Fin.sum_univ_four, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

theorem condMeanS_eq_bayes (p s : Fin 4 → ℝ) (hp1 : 0 < p1 p) (hp1' : p1 p < 1) (m : Bool) :
    condMeanS p s m = (∑ x : Fin 4, jointProb p x m * s x) / ∑ x : Fin 4, jointProb p x m := by
  have hp1_ne : p1 p ≠ 0 := ne_of_gt hp1
  have hp0_ne : p0 p ≠ 0 := by
    unfold p0
    linarith
  cases m
  · rw [jointProb_marginal_false]
    simp only [condMeanS, Bool.false_eq_true, ↓reduceIte, hp0_ne]
    unfold jointProb
    simp only [Fin.sum_univ_four, Bool.false_eq_true, ↓reduceIte]
    ring_nf
  · rw [jointProb_marginal_true]
    simp only [condMeanS, ↓reduceIte, hp1_ne]
    unfold jointProb
    simp only [Fin.sum_univ_four, ↓reduceIte]
    ring_nf

private theorem unifE_complement (p : Fin 4 → ℝ) {s : Fin 4 → ℝ} (hs : unifE s = 0) :
    (1 / 4 : ℝ) * ∑ x : Fin 4, s x * (1 - p x) = -((1 / 4 : ℝ) * ∑ x : Fin 4, s x * p x) := by
  unfold unifE at hs
  rw [Fin.sum_univ_four] at hs ⊢
  rw [Fin.sum_univ_four]
  linarith

/-- Equivalence between `condEnergy p s` and `E[E[s | M]^2]` for every valid kernel `p`
(including degenerate `p1 p = 0` and `p1 p = 1`) whenever `unifE s = 0`. -/
theorem condEnergy_eq_condMean_sq (p s : Fin 4 → ℝ) (hp : ValidKernel p) (hs : unifE s = 0) :
    condEnergy p s = p1 p * (condMeanS p s true) ^ 2 + p0 p * (condMeanS p s false) ^ 2 := by
  by_cases hdeg : p1 p = 0 ∨ p1 p = 1
  · simp only [condEnergy, hdeg, ↓reduceIte]
    rcases hdeg with hp1_0 | hp1_1
    · have hsum : p 0 + p 1 + p 2 + p 3 = 0 := by
        unfold p1 at hp1_0
        rw [Fin.sum_univ_four] at hp1_0
        linarith
      have h0 := (hp 0).1
      have h1 := (hp 1).1
      have h2 := (hp 2).1
      have h3 := (hp 3).1
      have hp_0 : p 0 = 0 := by linarith
      have hp_1 : p 1 = 0 := by linarith
      have hp_2 : p 2 = 0 := by linarith
      have hp_3 : p 3 = 0 := by linarith
      have hp0_1 : p0 p = 1 := by
        unfold p0
        linarith
      have hcomp0 : (1 / 4 : ℝ) * ∑ x : Fin 4, s x * (1 - p x) = 0 := by
        rw [Fin.sum_univ_four, hp_0, hp_1, hp_2, hp_3]
        unfold unifE at hs
        rw [Fin.sum_univ_four] at hs
        linarith
      simp only [condMeanS, hp1_0, ↓reduceIte, Bool.false_eq_true, hp0_1, one_ne_zero, hcomp0]
      norm_num
    · have hsum : p 0 + p 1 + p 2 + p 3 = 4 := by
        unfold p1 at hp1_1
        rw [Fin.sum_univ_four] at hp1_1
        linarith
      have h0 := (hp 0).2
      have h1 := (hp 1).2
      have h2 := (hp 2).2
      have h3 := (hp 3).2
      have hp_0 : p 0 = 1 := by linarith
      have hp_1 : p 1 = 1 := by linarith
      have hp_2 : p 2 = 1 := by linarith
      have hp_3 : p 3 = 1 := by linarith
      have hp0_0 : p0 p = 0 := by
        unfold p0
        linarith
      have hmain0 : (1 / 4 : ℝ) * ∑ x : Fin 4, s x * p x = 0 := by
        rw [Fin.sum_univ_four, hp_0, hp_1, hp_2, hp_3]
        unfold unifE at hs
        rw [Fin.sum_univ_four] at hs
        linarith
      simp only [condMeanS, hp1_1, one_ne_zero, ↓reduceIte, Bool.false_eq_true, hp0_0, hmain0]
      norm_num
  · have hinter := p1_interior_of_ne hp hdeg
    have hp1_ne : p1 p ≠ 0 := ne_of_gt hinter.1
    have hp0_ne : p0 p ≠ 0 := by
      unfold p0
      linarith
    have hcond : condEnergy p s =
        ((1 / 4 : ℝ) * ∑ x : Fin 4, s x * p x) ^ 2 / (p1 p * (1 - p1 p)) := by
      simp only [condEnergy, hdeg, ↓reduceIte]
    rw [hcond]
    simp only [condMeanS, hp1_ne, Bool.false_eq_true, ↓reduceIte, hp0_ne]
    rw [unifE_complement p hs]
    unfold p0 at hp0_ne ⊢
    field_simp
    ring

/-- **Root Theorem 1 (`binary_condmean_rank_one`)**:
For any valid kernel `p` with `0 < p1 p < 1`, the centered 1-bit variable `uBit p` has mean `0`,
variance `1`, and for any zero-mean `s : Fin 4 → ℝ`,
`E[E[s | M]^2] = (E[s * u])^2 = condEnergy p s`. Constant caches (`p1 = 0 ∨ p1 = 1`) yield `0`. -/
theorem binary_condmean_rank_one :
    (∀ (p : Fin 4 → ℝ), ValidKernel p → 0 < p1 p → p1 p < 1 →
      (jointE p (fun _ m => uBit p m) = 0) ∧
      (jointE p (fun _ m => (uBit p m) ^ 2) = 1) ∧
      (∀ s : Fin 4 → ℝ, unifE s = 0 →
        jointE p (fun _ m => (condMeanS p s m) ^ 2) =
          (jointE p (fun x m => s x * uBit p m)) ^ 2 ∧
        (jointE p (fun x m => s x * uBit p m)) ^ 2 = condEnergy p s)) ∧
    (∀ (p s : Fin 4 → ℝ), p1 p = 0 ∨ p1 p = 1 → condEnergy p s = 0) := by
  refine ⟨?_, ?_⟩
  · intro p hp hp1_pos hp1_lt
    have hp01_pos : 0 < p1 p * (1 - p1 p) := by
      have h1 : 0 < 1 - p1 p := by linarith
      exact mul_pos hp1_pos h1
    have hr_pos : 0 < Real.sqrt (p1 p * (1 - p1 p)) := Real.sqrt_pos.mpr hp01_pos
    have hr_ne : Real.sqrt (p1 p * (1 - p1 p)) ≠ 0 := ne_of_gt hr_pos
    have hr_sq : Real.sqrt (p1 p * (1 - p1 p)) ^ 2 = p1 p * (1 - p1 p) :=
      Real.sq_sqrt hp01_pos.le
    refine ⟨?_, ?_, ?_⟩
    · rw [jointE_msg]
      simp only [uBit, ↓reduceIte, Bool.false_eq_true, p0]
      field_simp
      ring
    · rw [jointE_msg]
      simp only [uBit, ↓reduceIte, Bool.false_eq_true, p0]
      rw [div_pow, div_pow, hr_sq]
      field_simp
      ring
    · intro s hs
      have hne : ¬(p1 p = 0 ∨ p1 p = 1) := by
        push Not
        exact ⟨ne_of_gt hp1_pos, ne_of_lt hp1_lt⟩
      have hj_su :
          jointE p (fun x m => s x * uBit p m) =
            ((1 / 4 : ℝ) * ∑ x : Fin 4, s x * p x) / Real.sqrt (p1 p * (1 - p1 p)) := by
        have hcomp := unifE_complement p hs
        have hsplit :
            jointE p (fun x m => s x * uBit p m) =
              ((1 / 4 : ℝ) * ∑ x : Fin 4, s x * p x) * uBit p true +
                ((1 / 4 : ℝ) * ∑ x : Fin 4, s x * (1 - p x)) * uBit p false := by
          unfold jointE jointProb
          simp only [Fin.sum_univ_four, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          ring
        rw [hsplit, hcomp]
        simp only [uBit, ↓reduceIte, Bool.false_eq_true]
        field_simp
        ring
      have hj_su_sq :
          (jointE p (fun x m => s x * uBit p m)) ^ 2 = condEnergy p s := by
        rw [hj_su, div_pow, hr_sq]
        simp only [condEnergy, hne, ↓reduceIte]
      have hj_cm :
          jointE p (fun _ m => (condMeanS p s m) ^ 2) = condEnergy p s := by
        rw [jointE_msg, ← condEnergy_eq_condMean_sq p s hp hs]
      exact ⟨hj_cm.trans hj_su_sq.symm, hj_su_sq⟩
  · intro p s hdeg
    simp only [condEnergy, hdeg, ↓reduceIte]

/-! ## Section 3: Bessel Budget Inequality (`binary_bessel_budget`) -/

private theorem walsh_parseval_identity (p : Fin 4 → ℝ) :
    ((1 / 4 : ℝ) * ∑ x : Fin 4, s1 x * p x) ^ 2 +
      ((1 / 4 : ℝ) * ∑ x : Fin 4, s2 x * p x) ^ 2 +
      ((1 / 4 : ℝ) * ∑ x : Fin 4, s3 x * p x) ^ 2 =
      ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) / 4 - (p1 p) ^ 2 := by
  unfold p1
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [s1_0, s1_1, s1_2, s1_3, s2_0, s2_1, s2_2, s2_3, s3_0, s3_1, s3_2, s3_3]
  ring

/-- **Root Theorem 2 (`binary_bessel_budget`)**:
For every valid randomized kernel `p : Fin 4 → [0, 1]`, both `b1Sq p` and `b2Sq p` are
nonnegative and satisfy the Bessel budget `b1Sq p + b2Sq p ≤ 1`. -/
theorem binary_bessel_budget (p : Fin 4 → ℝ) (hp : ValidKernel p) :
    0 ≤ b1Sq p ∧ 0 ≤ b2Sq p ∧ b1Sq p + b2Sq p ≤ 1 := by
  by_cases hdeg : p1 p = 0 ∨ p1 p = 1
  · have hb1 : b1Sq p = 0 := by simp only [b1Sq, condEnergy, hdeg, ↓reduceIte]
    have hb2 : b2Sq p = 0 := by simp only [b2Sq, condEnergy, hdeg, ↓reduceIte]
    rw [hb1, hb2]
    norm_num
  · have hinter := p1_interior_of_ne hp hdeg
    have hden_pos : 0 < p1 p * (1 - p1 p) := by
      have h1 : 0 < 1 - p1 p := by linarith
      exact mul_pos hinter.1 h1
    have hb1_eq :
        b1Sq p = ((1 / 4 : ℝ) * ∑ x : Fin 4, s1 x * p x) ^ 2 / (p1 p * (1 - p1 p)) := by
      simp only [b1Sq, condEnergy, hdeg, ↓reduceIte]
    have hb2_eq :
        b2Sq p = ((1 / 4 : ℝ) * ∑ x : Fin 4, s2 x * p x) ^ 2 / (p1 p * (1 - p1 p)) := by
      simp only [b2Sq, condEnergy, hdeg, ↓reduceIte]
    have hb1_nonneg : 0 ≤ b1Sq p := by rw [hb1_eq]; positivity
    have hb2_nonneg : 0 ≤ b2Sq p := by rw [hb2_eq]; positivity
    have hparseval := walsh_parseval_identity p
    have hc3_nonneg : 0 ≤ ((1 / 4 : ℝ) * ∑ x : Fin 4, s3 x * p x) ^ 2 := sq_nonneg _
    have hsq_le : ∀ x : Fin 4, (p x) ^ 2 ≤ p x := fun x => by
      have hx0 := (hp x).1
      have hx1 := (hp x).2
      nlinarith
    have havg_sq_le :
        ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) / 4 ≤ p1 p := by
      unfold p1
      rw [Fin.sum_univ_four]
      linarith [hsq_le 0, hsq_le 1, hsq_le 2, hsq_le 3]
    have hnum_le :
        ((1 / 4 : ℝ) * ∑ x : Fin 4, s1 x * p x) ^ 2 +
          ((1 / 4 : ℝ) * ∑ x : Fin 4, s2 x * p x) ^ 2 ≤ p1 p * (1 - p1 p) := by
      linarith
    have hsum_le : b1Sq p + b2Sq p ≤ 1 := by
      rw [hb1_eq, hb2_eq, ← add_div]
      exact (div_le_one hden_pos).mpr hnum_le
    exact ⟨hb1_nonneg, hb2_nonneg, hsum_le⟩

/-! ## Section 4: Pre-Query Blind Calibration Eigenvalues, Endpoints, and Envelope -/

/-- First diagonal eigenvalue `d1 = (A / 2) * b1Sq p + B * b2Sq p`. -/
noncomputable def d1 (A B : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (A / 2) * b1Sq p + B * b2Sq p

/-- Second diagonal eigenvalue `d2 = (A / 2) * b1Sq p`. -/
noncomputable def d2 (A : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (A / 2) * b1Sq p

/-- Blind Gaussian risk reduction under precision allocation `(a1, a2)`. -/
noncomputable def riskReduction (A B : ℝ) (p : Fin 4 → ℝ) (a1 a2 : ℝ) : ℝ :=
  d1 A B p * (a1 / (1 + a1)) + d2 A p * (a2 / (1 + a2))

/-- Cache-guided risk reduction under total precision budget `lam`. -/
noncomputable def guidedRisk (A B : ℝ) (p : Fin 4 → ℝ) (lam : ℝ) : ℝ :=
  (A * b1Sq p + B * b2Sq p) * (lam / (1 + lam))

/-- Deterministic pure encoder aligned with `s1`: `p = (1, 1, 0, 0)`. -/
def encS1 : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- Deterministic pure encoder aligned with `s2`: `p = (1, 0, 1, 0)`. -/
def encS2 : Fin 4 → ℝ := ![1, 0, 1, 0]

theorem riskReduction_eq (A B : ℝ) (p : Fin 4 → ℝ) (a1 a2 : ℝ) :
    riskReduction A B p a1 a2 =
      ((A / 2) * b1Sq p + B * b2Sq p) * (a1 / (1 + a1)) +
        ((A / 2) * b1Sq p) * (a2 / (1 + a2)) := rfl

theorem encS1_valid : ValidKernel encS1 := by
  intro x
  fin_cases x <;> norm_num [encS1]

theorem encS2_valid : ValidKernel encS2 := by
  intro x
  fin_cases x <;> norm_num [encS2]

theorem encS1_p1 : p1 encS1 = 1 / 2 := by
  unfold p1 encS1
  rw [Fin.sum_univ_four]
  norm_num

theorem encS2_p1 : p1 encS2 = 1 / 2 := by
  unfold p1 encS2
  rw [Fin.sum_univ_four]
  norm_num

theorem encS1_b1Sq : b1Sq encS1 = 1 := by
  unfold b1Sq condEnergy
  rw [encS1_p1]
  have hne : ¬((1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1) := by norm_num
  simp only [hne, ↓reduceIte, Fin.sum_univ_four]
  norm_num [encS1]

theorem encS1_b2Sq : b2Sq encS1 = 0 := by
  unfold b2Sq condEnergy
  rw [encS1_p1]
  have hne : ¬((1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1) := by norm_num
  simp only [hne, ↓reduceIte, Fin.sum_univ_four]
  norm_num [encS1]

theorem encS2_b1Sq : b1Sq encS2 = 0 := by
  unfold b1Sq condEnergy
  rw [encS2_p1]
  have hne : ¬((1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1) := by norm_num
  simp only [hne, ↓reduceIte, Fin.sum_univ_four]
  norm_num [encS2]

theorem encS2_b2Sq : b2Sq encS2 = 1 := by
  unfold b2Sq condEnergy
  rw [encS2_p1]
  have hne : ¬((1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1) := by norm_num
  simp only [hne, ↓reduceIte, Fin.sum_univ_four]
  norm_num [encS2]

private theorem two_coord_gain_bound {a1 a2 lam : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hsum : a1 + a2 ≤ lam) :
    a1 / (1 + a1) + a2 / (1 + a2) ≤ 2 * lam / (2 + lam) := by
  have h1 : 0 < 1 + a1 := by linarith
  have h2 : 0 < 1 + a2 := by linarith
  have h12 : 0 < 2 + (a1 + a2) := by linarith
  have hlam : 0 < 2 + lam := by linarith
  have hid1 :
      2 * (a1 + a2) / (2 + (a1 + a2)) - (a1 / (1 + a1) + a2 / (1 + a2)) =
        (a1 - a2) ^ 2 / ((2 + (a1 + a2)) * (1 + a1) * (1 + a2)) := by
    field_simp
    ring
  have hgap1 : 0 ≤ 2 * (a1 + a2) / (2 + (a1 + a2)) - (a1 / (1 + a1) + a2 / (1 + a2)) := by
    rw [hid1]
    positivity
  have hid2 :
      2 * lam / (2 + lam) - 2 * (a1 + a2) / (2 + (a1 + a2)) =
        4 * (lam - (a1 + a2)) / ((2 + lam) * (2 + (a1 + a2))) := by
    field_simp
    ring
  have hgap2 : 0 ≤ 2 * lam / (2 + lam) - 2 * (a1 + a2) / (2 + (a1 + a2)) := by
    rw [hid2]
    have hdiff : 0 ≤ lam - (a1 + a2) := by linarith
    positivity
  linarith

private theorem one_coord_gain_bound {a1 lam : ℝ} (ha1 : 0 ≤ a1) (hsum : a1 ≤ lam) :
    a1 / (1 + a1) ≤ lam / (1 + lam) := by
  have h1 : 0 < 1 + a1 := by linarith
  have hlam : 0 < 1 + lam := by linarith
  have hid :
      lam / (1 + lam) - a1 / (1 + a1) = (lam - a1) / ((1 + lam) * (1 + a1)) := by
    field_simp
    ring
  have hgap : 0 ≤ lam / (1 + lam) - a1 / (1 + a1) := by
    rw [hid]
    have hdiff : 0 ≤ lam - a1 := by linarith
    positivity
  linarith

/-- **Root Theorem 3 (`all_binary_encoders_envelope`)**:
For any `A, B, lam ≥ 0`, any valid kernel `p`, and any allocation `a1, a2 ≥ 0` with
`a1 + a2 ≤ lam`, the blind risk reduction is bounded by
`max (A * lam / (2 + lam)) (B * lam / (1 + lam))`, and both endpoints are attained explicitly
by `encS1` (at `a1 = a2 = lam / 2`) and `encS2` (at `a1 = lam, a2 = 0`). -/
theorem all_binary_encoders_envelope (A B lam : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlam : 0 ≤ lam) :
    (∀ (p : Fin 4 → ℝ), ValidKernel p →
      ∀ a1 a2 : ℝ, 0 ≤ a1 → 0 ≤ a2 → a1 + a2 ≤ lam →
        ((A / 2) * b1Sq p + B * b2Sq p) * (a1 / (1 + a1)) +
          ((A / 2) * b1Sq p) * (a2 / (1 + a2)) ≤
          max (A * lam / (2 + lam)) (B * lam / (1 + lam))) ∧
    (ValidKernel encS1 ∧ b1Sq encS1 = 1 ∧ b2Sq encS1 = 0 ∧
      0 ≤ lam / 2 ∧ lam / 2 + lam / 2 ≤ lam ∧
      riskReduction A B encS1 (lam / 2) (lam / 2) = A * lam / (2 + lam)) ∧
    (ValidKernel encS2 ∧ b1Sq encS2 = 0 ∧ b2Sq encS2 = 1 ∧
      0 ≤ lam ∧ (0 : ℝ) ≤ 0 ∧ lam + 0 ≤ lam ∧
      riskReduction A B encS2 lam 0 = B * lam / (1 + lam)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp a1 a2 ha1 ha2 hsum
    have hbudget := binary_bessel_budget p hp
    have hb1 : 0 ≤ b1Sq p := hbudget.1
    have hb2 : 0 ≤ b2Sq p := hbudget.2.1
    have hbtot : b1Sq p + b2Sq p ≤ 1 := hbudget.2.2
    have htwo : a1 / (1 + a1) + a2 / (1 + a2) ≤ 2 * lam / (2 + lam) :=
      two_coord_gain_bound ha1 ha2 hsum
    have hone : a1 / (1 + a1) ≤ lam / (1 + lam) :=
      one_coord_gain_bound ha1 (by linarith)
    have hA_term :
        (A / 2) * (a1 / (1 + a1) + a2 / (1 + a2)) ≤ A * lam / (2 + lam) := by
      have hmul := mul_le_mul_of_nonneg_left htwo (by linarith : 0 ≤ A / 2)
      have heq : (A / 2) * (2 * lam / (2 + lam)) = A * lam / (2 + lam) := by ring
      linarith
    have hB_term : B * (a1 / (1 + a1)) ≤ B * lam / (1 + lam) := by
      have hmul := mul_le_mul_of_nonneg_left hone hB
      have heq : B * (lam / (1 + lam)) = B * lam / (1 + lam) := by ring
      linarith
    let M : ℝ := max (A * lam / (2 + lam)) (B * lam / (1 + lam))
    have hM1 : A * lam / (2 + lam) ≤ M := le_max_left _ _
    have hM2 : B * lam / (1 + lam) ≤ M := le_max_right _ _
    have hM_nonneg : 0 ≤ M := le_trans (by positivity) hM1
    have hrearr :
        ((A / 2) * b1Sq p + B * b2Sq p) * (a1 / (1 + a1)) +
          ((A / 2) * b1Sq p) * (a2 / (1 + a2)) =
          b1Sq p * ((A / 2) * (a1 / (1 + a1) + a2 / (1 + a2))) +
            b2Sq p * (B * (a1 / (1 + a1))) := by
      ring
    rw [hrearr]
    have h1 : b1Sq p * ((A / 2) * (a1 / (1 + a1) + a2 / (1 + a2))) ≤ b1Sq p * M :=
      mul_le_mul_of_nonneg_left (le_trans hA_term hM1) hb1
    have h2 : b2Sq p * (B * (a1 / (1 + a1))) ≤ b2Sq p * M :=
      mul_le_mul_of_nonneg_left (le_trans hB_term hM2) hb2
    have h3 : (b1Sq p + b2Sq p) * M ≤ 1 * M :=
      mul_le_mul_of_nonneg_right hbtot hM_nonneg
    linarith
  · refine ⟨encS1_valid, encS1_b1Sq, encS1_b2Sq, by linarith, by linarith, ?_⟩
    unfold riskReduction d1 d2
    rw [encS1_b1Sq, encS1_b2Sq]
    have hden1 : (1 + lam / 2 : ℝ) ≠ 0 := by linarith
    have hden2 : (2 + lam : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  · refine ⟨encS2_valid, encS2_b1Sq, encS2_b2Sq, hlam, le_refl 0, by linarith, ?_⟩
    unfold riskReduction d1 d2
    rw [encS2_b1Sq, encS2_b2Sq]
    have hden : (1 + lam : ℝ) ≠ 0 := by linarith
    field_simp
    ring

/-! ## Section 5: Exact Phase Transition & Cache-Guided Non-Switching -/

/-- Exact phase-transition critical SNR `λ* = (2B - A) / (A - B)`. -/
noncomputable def lamStar (A B : ℝ) : ℝ := (2 * B - A) / (A - B)

private theorem switch_diff_identity {A B lam : ℝ}
    (hAB : A - B ≠ 0) (h1 : 1 + lam ≠ 0) (h2 : 2 + lam ≠ 0) :
    B * lam / (1 + lam) - A * lam / (2 + lam) =
      lam * (A - B) * (lamStar A B - lam) / ((1 + lam) * (2 + lam)) := by
  unfold lamStar
  field_simp
  ring

/-- **Root Theorem 4 (`binary_switch_exact`)**:
For `0 < B < A < 2 * B`, the critical SNR `lamStar A B` is strictly positive, `encS2` strictly
wins on `(0, lamStar A B)`, the two encoders tie at `lam = lamStar A B`, and `encS1` strictly
wins on `(lamStar A B, ∞)`. -/
theorem binary_switch_exact (A B : ℝ) (hB : 0 < B) (hBA : B < A) (hA2B : A < 2 * B) :
    0 < lamStar A B ∧
    (∀ lam : ℝ, 0 < lam → lam < lamStar A B → A * lam / (2 + lam) < B * lam / (1 + lam)) ∧
    (B * lamStar A B / (1 + lamStar A B) = A * lamStar A B / (2 + lamStar A B)) ∧
    (∀ lam : ℝ, lamStar A B < lam → B * lam / (1 + lam) < A * lam / (2 + lam)) := by
  have _ : 0 < B := hB
  have hAB_pos : 0 < A - B := by linarith
  have hAB_ne : A - B ≠ 0 := ne_of_gt hAB_pos
  have h2BA_pos : 0 < 2 * B - A := by linarith
  have hstar_pos : 0 < lamStar A B := div_pos h2BA_pos hAB_pos
  refine ⟨hstar_pos, ?_, ?_, ?_⟩
  · intro lam hlam_pos hlam_lt
    have h1 : 1 + lam ≠ 0 := by linarith
    have h2 : 2 + lam ≠ 0 := by linarith
    rw [← sub_pos]
    rw [switch_diff_identity hAB_ne h1 h2]
    have hdiff : 0 < lamStar A B - lam := by linarith
    positivity
  · have h1 : 1 + lamStar A B ≠ 0 := by linarith
    have h2 : 2 + lamStar A B ≠ 0 := by linarith
    have hid := switch_diff_identity hAB_ne h1 h2
    rw [sub_self, mul_zero, zero_div] at hid
    linarith
  · intro lam hlam_gt
    have hlam_pos : 0 < lam := lt_trans hstar_pos hlam_gt
    have h1 : 1 + lam ≠ 0 := by linarith
    have h2 : 2 + lam ≠ 0 := by linarith
    rw [← sub_pos]
    have hid := switch_diff_identity hAB_ne h1 h2
    have hneg :
        A * lam / (2 + lam) - B * lam / (1 + lam) =
          lam * (A - B) * (lam - lamStar A B) / ((1 + lam) * (2 + lam)) := by
      linarith [hid, show -(lam * (A - B) * (lamStar A B - lam) / ((1 + lam) * (2 + lam))) =
        lam * (A - B) * (lam - lamStar A B) / ((1 + lam) * (2 + lam)) from by ring]
    rw [hneg]
    have hdiff : 0 < lam - lamStar A B := by linarith
    positivity

/-- **Root Theorem 5 (`binary_switch_3_2`)**:
Concrete phase-transition instance for `A = 3, B = 2` with `lamStar 3 2 = 1`. -/
theorem binary_switch_3_2 :
    lamStar 3 2 = 1 ∧
    (∀ lam : ℝ, 0 < lam → lam < 1 → (3 : ℝ) * lam / (2 + lam) < 2 * lam / (1 + lam)) ∧
    ((2 : ℝ) * 1 / (1 + 1) = (3 : ℝ) * 1 / (2 + 1)) ∧
    (∀ lam : ℝ, 1 < lam → (2 : ℝ) * lam / (1 + lam) < (3 : ℝ) * lam / (2 + lam)) := by
  have hex := binary_switch_exact 3 2 (by norm_num) (by norm_num) (by norm_num)
  have hstar : lamStar 3 2 = 1 := by
    unfold lamStar
    norm_num
  refine ⟨hstar, ?_, ?_, ?_⟩
  · intro lam h0 h1
    exact hex.2.1 lam h0 (by rw [hstar]; exact h1)
  · have htie := hex.2.2.1
    rw [hstar] at htie
    exact htie
  · intro lam h1
    exact hex.2.2.2 lam (by rw [hstar]; exact h1)

/-- **Root Theorem 6 (`guided_never_switches`)**:
Under Cache-Guided calibration, for all `0 ≤ B < A` and all `lam > 0`, the maximum over all
valid kernels `p` is `A * lam / (1 + lam)`, strictly attained by `encS1` (and never matched by
any kernel with `b1Sq p < 1`, in particular `encS2`). -/
theorem guided_never_switches (A B lam : ℝ) (hB : 0 ≤ B) (hBA : B < A) (hlam : 0 < lam) :
    (∀ p : Fin 4 → ℝ, ValidKernel p → guidedRisk A B p lam ≤ A * lam / (1 + lam)) ∧
    (ValidKernel encS1 ∧ guidedRisk A B encS1 lam = A * lam / (1 + lam)) ∧
    (∀ p : Fin 4 → ℝ, ValidKernel p → b1Sq p < 1 →
      guidedRisk A B p lam < A * lam / (1 + lam)) ∧
    guidedRisk A B encS2 lam < A * lam / (1 + lam) := by
  have _ : 0 ≤ B := hB
  have hf_pos : 0 < lam / (1 + lam) := by positivity
  have hA_eq : A * (lam / (1 + lam)) = A * lam / (1 + lam) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hbudget := binary_bessel_budget p hp
    have hb1 : 0 ≤ b1Sq p := hbudget.1
    have hb2 : 0 ≤ b2Sq p := hbudget.2.1
    have hbtot : b1Sq p + b2Sq p ≤ 1 := hbudget.2.2
    have hcoef : A * b1Sq p + B * b2Sq p ≤ A := by
      have hB_le : B * b2Sq p ≤ A * b2Sq p :=
        mul_le_mul_of_nonneg_right hBA.le hb2
      have hA_le : A * (b1Sq p + b2Sq p) ≤ A * 1 :=
        mul_le_mul_of_nonneg_left hbtot (by linarith)
      linarith
    unfold guidedRisk
    rw [← hA_eq]
    exact mul_le_mul_of_nonneg_right hcoef hf_pos.le
  · refine ⟨encS1_valid, ?_⟩
    unfold guidedRisk
    rw [encS1_b1Sq, encS1_b2Sq]
    ring
  · intro p hp hb1_lt
    have hbudget := binary_bessel_budget p hp
    have hb2 : 0 ≤ b2Sq p := hbudget.2.1
    have hbtot : b1Sq p + b2Sq p ≤ 1 := hbudget.2.2
    have hcoef_lt : A * b1Sq p + B * b2Sq p < A := by
      have hB_le : B * b2Sq p ≤ B * (1 - b1Sq p) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
      have hgap : 0 < (A - B) * (1 - b1Sq p) :=
        mul_pos (by linarith) (by linarith)
      linarith
    unfold guidedRisk
    rw [← hA_eq]
    exact mul_lt_mul_of_pos_right hcoef_lt hf_pos
  · unfold guidedRisk
    rw [encS2_b1Sq, encS2_b2Sq]
    have hlt : B * (lam / (1 + lam)) < A * (lam / (1 + lam)) :=
      mul_lt_mul_of_pos_right hBA hf_pos
    linarith [show B * (lam / (1 + lam)) = (A * 0 + B * 1) * (lam / (1 + lam)) from by ring]

/-! ## Section 6: Standard Kernel Axiom Audit -/

#print axioms binary_condmean_rank_one
#print axioms binary_bessel_budget
#print axioms all_binary_encoders_envelope
#print axioms binary_switch_exact
#print axioms binary_switch_3_2
#print axioms guided_never_switches

end Stage7.BinaryCache
