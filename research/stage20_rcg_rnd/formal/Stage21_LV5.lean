import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# EM-FloatFormer Stage 21 LV5 Identification, Fréchet, Ledger & Transport Theorems (`Stage21_LV5`)

Machine-checked Lean 4.36.0 (`mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
formalization of Stage 21 contract specifications `21-A` through `21-E`,
engineered to compile cleanly under `-DwarningAsError=true` and pass strict 1:1
transitive kernel audit against `{propext, Classical.choice, Quot.sound}`.

## Public Theorems

1. `two_witness_equal_law` (`21-A`):
   Exact real-valued verification of §9.2's two valid parameter worlds
   `(d = 3/20, a = 13/40, k = 1/2)` vs `(d = 1/2, a = 2/5 - √51/40, k = √51/20)`:
   both lie strictly in `(0, 1)` with both error rates `< 1/2` and positive slope `k > 0`,
   both induce the exact same 4-cell joint law `(307, 333, 333, 627) / 1600` while having
   distinct reset rates `d_L ≠ d_H`, and every deterministic post-processing `F(W₁, W₂)`
   preserves identical pushforward laws and expectations.
2. `three_view_inverse` (`21-B`):
   Under the 2-state conditionally independent 3-witness mixture (`0 < d < 1, k_i > 0`),
   exact derivation of marginal means `m_i = a_i + d k_i`, 2nd central covariances
   `C_ij = v k_i k_j`, 3rd central moment `B = v (1 - 2 d) k_1 k_2 k_3`, skewness
   `z = B / √(C12 C13 C23)`, identity `4 + z² = 1 / (d (1 - d))`, exact inversion
   `d = (1 - z / √(4 + z²)) / 2`, trusted-baseline 2-witness calibration
   `d = h₁ h₂ / (h₁ h₂ + C12)`, and exact `R27` 3rd-moment separation `357/32000 ≠ 0`.
3. `frechet_paired_error` (`21-C`):
   For any non-negative 4-cell paired error distribution summing to `1` with marginals
   `a, b'`, exact Fréchet intersection bounds `max(0, a + b' - 1) ≤ t ≤ min(a, b')`,
   sharp disagreement bounds `Δ = |a - b'| ≤ q_d ≤ min(a + b', 2 - a - b') = Q`,
   exact variance identity `Var(Y) = q_d - Δ²` for either orientation `s ∈ {-1, +1}`,
   and explicit coupling witnesses attaining both endpoints `Δ` and `Q`.
4. `receipt_charge_and_budget` (`21-D`):
   Finite event-sequence induction over the paid late-read ledger: every `REQUEST`
   pre-charges `1` unit, failures/rejects never refund, every accepted valid new read
   has a strictly earlier commitment timestamp (`tCommit < tStart`) and pairwise unique
   nonce, every prefix of an execution trace has paid count `≤ 16`, budget conservation
   `paid + remaining = 16` holds throughout, and terminal quota exhaustion (`16` requests)
   leaves `remaining = 0` and blocks all further requests.
5. `same_target_majority_and_transport` (`21-E`):
   (1) For any `2b + 1` valid binary reports on the same binary target with at most `b`
   errors, strict majority equals ground truth (and `b + 1` errors invert it);
   (2) Under any paired-arm couplings with disagreement masses `≤ ε_E, ε_L` (and directly
   under finite-space TV distances `≤ ε_E, ε_L`), the 0–1 loss gap between two arms
   shifts by at most `ε_E + ε_L`.
-/

namespace Stage21_LV5

open scoped BigOperators

/-! ## Section 1: Theorem `21-A` (`two_witness_equal_law`) -/

/-- Exact 4-cell joint law `(W₁, W₂) ∈ Bool × Bool` under a homogeneous 2-state mixture
with reset probability `d`, false-positive rate `a`, and positive slope `k` (`P(W=1|D=1) = a + k`). -/
def jointLaw2 (d a k : ℝ) : Bool × Bool → ℝ
  | (true, true)   => (1 - d) * a * a + d * (a + k) * (a + k)
  | (true, false)  => (1 - d) * a * (1 - a) + d * (a + k) * (1 - (a + k))
  | (false, true)  => (1 - d) * (1 - a) * a + d * (1 - (a + k)) * (a + k)
  | (false, false) => (1 - d) * (1 - a) * (1 - a) + d * (1 - (a + k)) * (1 - (a + k))

/-- Expectation of any real observable `g ∘ F` under deterministic post-processing `F(W₁, W₂)`. -/
def pushforwardExpect {β : Type*} (p : Bool × Bool → ℝ) (F : Bool × Bool → β)
    (g : β → ℝ) : ℝ :=
  p (true, true) * g (F (true, true)) +
  p (true, false) * g (F (true, false)) +
  p (false, true) * g (F (false, true)) +
  p (false, false) * g (F (false, false))

/-- Pushforward point mass `P(F(W₁, W₂) = y)` under deterministic post-processing `F`. -/
def pushforwardMass {β : Type*} [DecidableEq β] (p : Bool × Bool → ℝ)
    (F : Bool × Bool → β) (y : β) : ℝ :=
  (if F (true, true) = y then p (true, true) else 0) +
  (if F (true, false) = y then p (true, false) else 0) +
  (if F (false, true) = y then p (false, true) else 0) +
  (if F (false, false) = y then p (false, false) else 0)

/-- §9.2 Low-reset world `L`: `d = 3/20, a = 13/40, k = 1/2`. -/
noncomputable def r27_dL : ℝ := 3 / 20
noncomputable def r27_aL : ℝ := 13 / 40
noncomputable def r27_kL : ℝ := 1 / 2

/-- §9.2 High-reset world `H`: `d = 1/2, a = 2/5 - √51/40, k = √51/20`. -/
noncomputable def r27_dH : ℝ := 1 / 2
noncomputable def r27_aH : ℝ := 2 / 5 - Real.sqrt 51 / 40
noncomputable def r27_kH : ℝ := Real.sqrt 51 / 20

private lemma sqrt51_bounds : 7 < Real.sqrt 51 ∧ Real.sqrt 51 < 8 ∧ Real.sqrt 51 ^ 2 = 51 := by
  have h51 : (0 : ℝ) ≤ 51 := by norm_num
  have h7 : (7 : ℝ) < Real.sqrt 51 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h8 : Real.sqrt 51 < 8 := by
    calc Real.sqrt 51 < Real.sqrt ((8 : ℝ) ^ 2) := Real.sqrt_lt_sqrt h51 (by norm_num)
      _ = 8 := Real.sqrt_sq (by norm_num)
  exact ⟨h7, h8, Real.sq_sqrt h51⟩

/-- **Theorem 21-A (`two_witness_equal_law`)**:
For the two §9.2 `R27` worlds `L = (3/20, 13/40, 1/2)` and
`H = (1/2, 2/5 - √51/40, √51/20)`:
1. Both worlds have valid probabilities strictly in `(0, 1)`, positive slopes `k > 0`,
   both false-positive and false-negative rates strictly below `1/2`, and distinct reset
   rates `r27_dL ≠ r27_dH`;
2. Both worlds induce the exact same 4-cell probability distribution
   `(307, 333, 333, 627) / 1600` (summing to `1`);
3. Any deterministic post-processing `F(W₁, W₂)` induces identical pushforward
   distributions and identical expectations under both worlds. -/
theorem two_witness_equal_law :
    (0 < r27_dL ∧ r27_dL < 1 ∧ 0 < r27_aL ∧ r27_aL < 1 / 2 ∧
      0 < r27_kL ∧ 1 / 2 < r27_aL + r27_kL ∧ r27_aL + r27_kL < 1) ∧
    (0 < r27_dH ∧ r27_dH < 1 ∧ 0 < r27_aH ∧ r27_aH < 1 / 2 ∧
      0 < r27_kH ∧ 1 / 2 < r27_aH + r27_kH ∧ r27_aH + r27_kH < 1) ∧
    (r27_dL ≠ r27_dH) ∧
    (jointLaw2 r27_dL r27_aL r27_kL (true, true) = 307 / 1600 ∧
      jointLaw2 r27_dL r27_aL r27_kL (true, false) = 333 / 1600 ∧
      jointLaw2 r27_dL r27_aL r27_kL (false, true) = 333 / 1600 ∧
      jointLaw2 r27_dL r27_aL r27_kL (false, false) = 627 / 1600 ∧
      jointLaw2 r27_dL r27_aL r27_kL (true, true) +
        jointLaw2 r27_dL r27_aL r27_kL (true, false) +
        jointLaw2 r27_dL r27_aL r27_kL (false, true) +
        jointLaw2 r27_dL r27_aL r27_kL (false, false) = 1) ∧
    (∀ w : Bool × Bool,
      jointLaw2 r27_dH r27_aH r27_kH w = jointLaw2 r27_dL r27_aL r27_kL w) ∧
    (∀ {β : Type*} (F : Bool × Bool → β) (g : β → ℝ),
      pushforwardExpect (jointLaw2 r27_dL r27_aL r27_kL) F g =
        pushforwardExpect (jointLaw2 r27_dH r27_aH r27_kH) F g) ∧
    (∀ {β : Type*} [DecidableEq β] (F : Bool × Bool → β) (y : β),
      pushforwardMass (jointLaw2 r27_dL r27_aL r27_kL) F y =
        pushforwardMass (jointLaw2 r27_dH r27_aH r27_kH) F y) := by
  obtain ⟨h7, h8, hsq51⟩ := sqrt51_bounds
  have hL11 : jointLaw2 r27_dL r27_aL r27_kL (true, true) = 307 / 1600 := by
    unfold jointLaw2 r27_dL r27_aL r27_kL; norm_num
  have hL10 : jointLaw2 r27_dL r27_aL r27_kL (true, false) = 333 / 1600 := by
    unfold jointLaw2 r27_dL r27_aL r27_kL; norm_num
  have hL01 : jointLaw2 r27_dL r27_aL r27_kL (false, true) = 333 / 1600 := by
    unfold jointLaw2 r27_dL r27_aL r27_kL; norm_num
  have hL00 : jointLaw2 r27_dL r27_aL r27_kL (false, false) = 627 / 1600 := by
    unfold jointLaw2 r27_dL r27_aL r27_kL; norm_num
  have hH11 : jointLaw2 r27_dH r27_aH r27_kH (true, true) = 307 / 1600 := by
    have hp : jointLaw2 r27_dH r27_aH r27_kH (true, true) = 4 / 25 + Real.sqrt 51 ^ 2 / 1600 := by
      unfold jointLaw2 r27_dH r27_aH r27_kH; ring
    rw [hp, hsq51]; norm_num
  have hH10 : jointLaw2 r27_dH r27_aH r27_kH (true, false) = 333 / 1600 := by
    have hp : jointLaw2 r27_dH r27_aH r27_kH (true, false) = 6 / 25 - Real.sqrt 51 ^ 2 / 1600 := by
      unfold jointLaw2 r27_dH r27_aH r27_kH; ring
    rw [hp, hsq51]; norm_num
  have hH01 : jointLaw2 r27_dH r27_aH r27_kH (false, true) = 333 / 1600 := by
    have hp : jointLaw2 r27_dH r27_aH r27_kH (false, true) = 6 / 25 - Real.sqrt 51 ^ 2 / 1600 := by
      unfold jointLaw2 r27_dH r27_aH r27_kH; ring
    rw [hp, hsq51]; norm_num
  have hH00 : jointLaw2 r27_dH r27_aH r27_kH (false, false) = 627 / 1600 := by
    have hp : jointLaw2 r27_dH r27_aH r27_kH (false, false) = 9 / 25 + Real.sqrt 51 ^ 2 / 1600 := by
      unfold jointLaw2 r27_dH r27_aH r27_kH; ring
    rw [hp, hsq51]; norm_num
  have heq_law : ∀ w : Bool × Bool,
      jointLaw2 r27_dH r27_aH r27_kH w = jointLaw2 r27_dL r27_aL r27_kL w := by
    rintro ⟨b1, b2⟩
    cases b1 <;> cases b2
    · rw [hH00, hL00]
    · rw [hH01, hL01]
    · rw [hH10, hL10]
    · rw [hH11, hL11]
  refine ⟨?_, ?_, ?_, ?_, heq_law, ?_, ?_⟩
  · unfold r27_dL r27_aL r27_kL
    norm_num
  · unfold r27_dH r27_aH r27_kH
    refine ⟨by norm_num, by norm_num, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · unfold r27_dL r27_dH
    norm_num
  · refine ⟨hL11, hL10, hL01, hL00, ?_⟩
    rw [hL11, hL10, hL01, hL00]
    norm_num
  · intro _ F g
    unfold pushforwardExpect
    rw [← heq_law (true, true), ← heq_law (true, false),
      ← heq_law (false, true), ← heq_law (false, false)]
  · intro _ _ F y
    unfold pushforwardMass
    rw [← heq_law (true, true), ← heq_law (true, false),
      ← heq_law (false, true), ← heq_law (false, false)]

/-! ## Section 2: Theorem `21-B` (`three_view_inverse`) -/

/-- Bernoulli point probability `p` if `true`, `1 - p` if `false`. -/
def bernProb (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

/-- Real indicator `1` if `true`, `0` if `false`. -/
def indReal : Bool → ℝ
  | true => 1
  | false => 0

/-- Exact 8-cell 3-witness conditionally independent 2-state mixture distribution. -/
def jointLaw3 (d a1 k1 a2 k2 a3 k3 : ℝ) (w : Bool × Bool × Bool) : ℝ :=
  (1 - d) * bernProb a1 w.1 * bernProb a2 w.2.1 * bernProb a3 w.2.2 +
  d * bernProb (a1 + k1) w.1 * bernProb (a2 + k2) w.2.1 * bernProb (a3 + k3) w.2.2

/-- Exact finite expectation over `Bool × Bool × Bool`. -/
def expect3 (p : Bool × Bool × Bool → ℝ) (f : Bool × Bool × Bool → ℝ) : ℝ :=
  p (true, true, true) * f (true, true, true) +
  p (true, true, false) * f (true, true, false) +
  p (true, false, true) * f (true, false, true) +
  p (true, false, false) * f (true, false, false) +
  p (false, true, true) * f (false, true, true) +
  p (false, true, false) * f (false, true, false) +
  p (false, false, true) * f (false, false, true) +
  p (false, false, false) * f (false, false, false)

/-- **Theorem 21-B (`three_view_inverse`)**:
Under the 2-state conditionally independent 3-witness mixture with `0 < d < 1` and
positive slopes `k1, k2, k3 > 0`:
1. The 8-cell distribution sums to `1`, with marginal means `m_i = a_i + d k_i`,
   2nd central covariances `C_ij = v k_i k_j` (`v = d (1 - d)`), and 3rd central moment
   `B = v (1 - 2 d) k1 k2 k3`;
2. Setting `z = B / √(C12 C13 C23)`, we have `z = (1 - 2 d) / √(d (1 - d))`,
   `4 + z² = 1 / (d (1 - d))`, and exact inversion `d = (1 - z / √(4 + z²)) / 2`;
3. Given trusted baseline false-positive rates `a1, a2` with `h_i = m_i - a_i`,
   `h1 * h2 + C12 > 0` and exact 2-witness calibration recovers `d = h1 * h2 / (h1 * h2 + C12)`;
4. On the §9.2 `R27` homogeneous two-world pair with a 3rd conditionally independent witness,
   World L has `B_L = 357 / 32000` while World H has `B_H = 0` (`B_L ≠ B_H`). -/
theorem three_view_inverse :
    (∀ d a1 k1 a2 k2 a3 k3 : ℝ,
      0 < d → d < 1 → 0 < k1 → 0 < k2 → 0 < k3 →
      let p := jointLaw3 d a1 k1 a2 k2 a3 k3
      let m1 := a1 + d * k1
      let m2 := a2 + d * k2
      let m3 := a3 + d * k3
      let v := d * (1 - d)
      let C12 := expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.1 - m2))
      let C13 := expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.2 - m3))
      let C23 := expect3 p (fun w => (indReal w.2.1 - m2) * (indReal w.2.2 - m3))
      let B := expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.1 - m2) * (indReal w.2.2 - m3))
      let z := B / Real.sqrt (C12 * C13 * C23)
      let h1 := m1 - a1
      let h2 := m2 - a2
      expect3 p (fun _ => 1) = 1 ∧
      expect3 p (fun w => indReal w.1) = m1 ∧
      expect3 p (fun w => indReal w.2.1) = m2 ∧
      expect3 p (fun w => indReal w.2.2) = m3 ∧
      C12 = v * k1 * k2 ∧
      C13 = v * k1 * k3 ∧
      C23 = v * k2 * k3 ∧
      B = v * (1 - 2 * d) * k1 * k2 * k3 ∧
      z = (1 - 2 * d) / Real.sqrt v ∧
      4 + z ^ 2 = 1 / v ∧
      (1 - z / Real.sqrt (4 + z ^ 2)) / 2 = d ∧
      0 < h1 * h2 + C12 ∧
      h1 * h2 / (h1 * h2 + C12) = d) ∧
    (let pL := jointLaw3 r27_dL r27_aL r27_kL r27_aL r27_kL r27_aL r27_kL
     let mL := r27_aL + r27_dL * r27_kL
     let BL := expect3 pL (fun w => (indReal w.1 - mL) * (indReal w.2.1 - mL) * (indReal w.2.2 - mL))
     let pH := jointLaw3 r27_dH r27_aH r27_kH r27_aH r27_kH r27_aH r27_kH
     let mH := r27_aH + r27_dH * r27_kH
     let BH := expect3 pH (fun w => (indReal w.1 - mH) * (indReal w.2.1 - mH) * (indReal w.2.2 - mH))
     BL = 357 / 32000 ∧ BH = 0 ∧ BL ≠ BH) := by
  have hmoments : ∀ d a1 k1 a2 k2 a3 k3 : ℝ,
      let p := jointLaw3 d a1 k1 a2 k2 a3 k3
      let m1 := a1 + d * k1
      let m2 := a2 + d * k2
      let m3 := a3 + d * k3
      let v := d * (1 - d)
      expect3 p (fun _ => 1) = 1 ∧
      expect3 p (fun w => indReal w.1) = m1 ∧
      expect3 p (fun w => indReal w.2.1) = m2 ∧
      expect3 p (fun w => indReal w.2.2) = m3 ∧
      expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.1 - m2)) = v * k1 * k2 ∧
      expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.2 - m3)) = v * k1 * k3 ∧
      expect3 p (fun w => (indReal w.2.1 - m2) * (indReal w.2.2 - m3)) = v * k2 * k3 ∧
      expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.1 - m2) * (indReal w.2.2 - m3)) =
        v * (1 - 2 * d) * k1 * k2 * k3 := by
    intro d a1 k1 a2 k2 a3 k3
    dsimp only
    unfold expect3 jointLaw3
    dsimp only [bernProb, indReal]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  refine ⟨?_, ?_⟩
  · intro d a1 k1 a2 k2 a3 k3 hd0 hd1 hk1 hk2 hk3
    dsimp only
    set p := jointLaw3 d a1 k1 a2 k2 a3 k3
    set m1 := a1 + d * k1
    set m2 := a2 + d * k2
    set m3 := a3 + d * k3
    set v := d * (1 - d)
    set C12 := expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.1 - m2))
    set C13 := expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.2 - m3))
    set C23 := expect3 p (fun w => (indReal w.2.1 - m2) * (indReal w.2.2 - m3))
    set B := expect3 p (fun w => (indReal w.1 - m1) * (indReal w.2.1 - m2) * (indReal w.2.2 - m3))
    set z := B / Real.sqrt (C12 * C13 * C23)
    obtain ⟨hsum, hm1, hm2, hm3, hC12, hC13, hC23, hB⟩ := hmoments d a1 k1 a2 k2 a3 k3
    change C12 = v * k1 * k2 at hC12
    change C13 = v * k1 * k3 at hC13
    change C23 = v * k2 * k3 at hC23
    change B = v * (1 - 2 * d) * k1 * k2 * k3 at hB
    have hv : 0 < v := mul_pos hd0 (by linarith)
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hvk_pos : 0 < v * k1 * k2 * k3 := mul_pos (mul_pos (mul_pos hv hk1) hk2) hk3
    have hprod : C12 * C13 * C23 = (v * k1 * k2 * k3) ^ 2 * v := by
      rw [hC12, hC13, hC23]
      ring
    have hsqrt_prod : Real.sqrt (C12 * C13 * C23) = (v * k1 * k2 * k3) * Real.sqrt v := by
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hvk_pos.le]
    have hz_eq : z = (1 - 2 * d) / Real.sqrt v := by
      dsimp only [z]
      rw [hB, hsqrt_prod]
      have hden : v * k1 * k2 * k3 * Real.sqrt v ≠ 0 := mul_ne_zero hvk_pos.ne' hsv.ne'
      rw [div_eq_div_iff hden hsv.ne']
      ring
    have h4z : 4 + z ^ 2 = 1 / v := by
      rw [hz_eq, div_pow, Real.sq_sqrt hv.le, eq_div_iff hv.ne', add_mul,
        div_mul_cancel₀ _ hv.ne']
      dsimp only [v]
      ring
    have hsqrt4z : Real.sqrt (4 + z ^ 2) = 1 / Real.sqrt v := by
      rw [h4z, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
    have hratio : z / Real.sqrt (4 + z ^ 2) = 1 - 2 * d := by
      rw [hsqrt4z, hz_eq, div_eq_iff (div_ne_zero one_ne_zero hsv.ne'), div_eq_mul_inv,
        div_eq_mul_inv]
      ring
    have hinv : (1 - z / Real.sqrt (4 + z ^ 2)) / 2 = d := by
      rw [hratio]
      ring
    have hcal_den_eq : (m1 - a1) * (m2 - a2) + C12 = d * k1 * k2 := by
      rw [hC12]
      dsimp only [m1, m2, v]
      ring
    have hcal_den_pos : 0 < (m1 - a1) * (m2 - a2) + C12 := by
      rw [hcal_den_eq]
      exact mul_pos (mul_pos hd0 hk1) hk2
    have hcal : (m1 - a1) * (m2 - a2) / ((m1 - a1) * (m2 - a2) + C12) = d := by
      rw [hcal_den_eq, div_eq_iff (mul_pos (mul_pos hd0 hk1) hk2).ne']
      dsimp only [m1, m2]
      ring
    exact ⟨hsum, hm1, hm2, hm3, hC12, hC13, hC23, hB, hz_eq, h4z, hinv, hcal_den_pos, hcal⟩
  · dsimp only
    have hBL :
        expect3 (jointLaw3 r27_dL r27_aL r27_kL r27_aL r27_kL r27_aL r27_kL)
          (fun w => (indReal w.1 - (r27_aL + r27_dL * r27_kL)) *
            (indReal w.2.1 - (r27_aL + r27_dL * r27_kL)) *
            (indReal w.2.2 - (r27_aL + r27_dL * r27_kL))) = 357 / 32000 := by
      rw [(hmoments r27_dL r27_aL r27_kL r27_aL r27_kL r27_aL r27_kL).2.2.2.2.2.2.2]
      unfold r27_dL r27_kL
      norm_num
    have hBH :
        expect3 (jointLaw3 r27_dH r27_aH r27_kH r27_aH r27_kH r27_aH r27_kH)
          (fun w => (indReal w.1 - (r27_aH + r27_dH * r27_kH)) *
            (indReal w.2.1 - (r27_aH + r27_dH * r27_kH)) *
            (indReal w.2.2 - (r27_aH + r27_dH * r27_kH))) = 0 := by
      rw [(hmoments r27_dH r27_aH r27_kH r27_aH r27_kH r27_aH r27_kH).2.2.2.2.2.2.2]
      unfold r27_dH
      ring
    refine ⟨hBL, hBH, ?_⟩
    rw [hBL, hBH]
    norm_num

/-! ## Section 3: Theorem `21-C` (`frechet_paired_error`) -/

/-- **Theorem 21-C (`frechet_paired_error`)**:
1. For any non-negative 4-cell paired error law `(p00, p01, p10, p11)` summing to `1`
   with error marginals `a = p10 + p11`, `b' = p01 + p11`, overlap `t = p11`, and
   disagreement rate `q_d = p10 + p01`:
   - `a, b' ∈ [0, 1]` and `q_d = a + b' - 2 t`;
   - sharp Fréchet bounds hold on both overlap `max(0, a + b' - 1) ≤ t ≤ min(a, b')`
     and disagreement `Δ = |a - b'| ≤ q_d ≤ min(a + b', 2 - a - b') = Q`;
   - for either predetermined sign orientation `s ∈ {-1, +1}` (`s² = 1`), the signed
     paired difference `Y ∈ {-s, 0, +s}` has exact variance `Var(Y) = q_d - Δ²`.
2. Sharpness: for every `a, b' ∈ [0, 1]`, explicit valid 4-cell couplings attain both
   the lower endpoint `q_d = Δ` (maximal overlap) and the upper endpoint `q_d = Q`
   (minimal overlap). -/
theorem frechet_paired_error :
    (∀ p00 p01 p10 p11 : ℝ,
      0 ≤ p00 → 0 ≤ p01 → 0 ≤ p10 → 0 ≤ p11 →
      p00 + p01 + p10 + p11 = 1 →
      let a := p10 + p11
      let b' := p01 + p11
      let t := p11
      let qd := p10 + p01
      let Δ := |a - b'|
      let Q := min (a + b') (2 - a - b')
      0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b' ∧ b' ≤ 1 ∧
      qd = a + b' - 2 * t ∧
      max 0 (a + b' - 1) ≤ t ∧ t ≤ min a b' ∧
      Δ ≤ qd ∧ qd ≤ Q ∧
      ∀ s : ℝ, s ^ 2 = 1 →
        let μ := s * (p10 - p01)
        p00 * (0 - μ) ^ 2 + p11 * (0 - μ) ^ 2 + p10 * (s - μ) ^ 2 + p01 * (-s - μ) ^ 2 =
          qd - Δ ^ 2) ∧
    (∀ a b' : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b' → b' ≤ 1 →
      (∃ p00 p01 p10 p11 : ℝ,
        0 ≤ p00 ∧ 0 ≤ p01 ∧ 0 ≤ p10 ∧ 0 ≤ p11 ∧
        p00 + p01 + p10 + p11 = 1 ∧
        p10 + p11 = a ∧ p01 + p11 = b' ∧
        p10 + p01 = |a - b'|) ∧
      (∃ p00 p01 p10 p11 : ℝ,
        0 ≤ p00 ∧ 0 ≤ p01 ∧ 0 ≤ p10 ∧ 0 ≤ p11 ∧
        p00 + p01 + p10 + p11 = 1 ∧
        p10 + p11 = a ∧ p01 + p11 = b' ∧
        p10 + p01 = min (a + b') (2 - a - b'))) := by
  refine ⟨?_, ?_⟩
  · intro p00 p01 p10 p11 h00 h01 h10 h11 hsum
    dsimp only
    have hΔ : |p10 + p11 - (p01 + p11)| ≤ p10 + p01 := by
      rw [abs_le]
      constructor <;> linarith
    have hQ : p10 + p01 ≤ min (p10 + p11 + (p01 + p11)) (2 - (p10 + p11) - (p01 + p11)) :=
      le_min (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by ring,
      max_le h11 (by linarith), le_min (by linarith) (by linarith), hΔ, hQ, ?_⟩
    intro s hs2
    rw [sq_abs]
    have hexp :
        p00 * (0 - s * (p10 - p01)) ^ 2 + p11 * (0 - s * (p10 - p01)) ^ 2 +
          p10 * (s - s * (p10 - p01)) ^ 2 + p01 * (-s - s * (p10 - p01)) ^ 2 =
        s ^ 2 * ((p00 + p01 + p10 + p11) * (p10 - p01) ^ 2 -
          2 * (p10 - p01) ^ 2 + (p10 + p01)) := by ring
    rw [hexp, hs2, hsum]
    ring
  · intro a b' ha0 ha1 hb0 hb1
    refine ⟨?_, ?_⟩
    · refine ⟨1 - a - b' + min a b', b' - min a b', a - min a b', min a b', ?_, ?_, ?_, ?_,
        by ring, by ring, by ring, ?_⟩
      · rcases le_total a b' with hab | hba
        · rw [min_eq_left hab]; linarith
        · rw [min_eq_right hba]; linarith
      · exact sub_nonneg.mpr (min_le_right a b')
      · exact sub_nonneg.mpr (min_le_left a b')
      · exact le_min ha0 hb0
      · rcases le_total a b' with hab | hba
        · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right hba, abs_of_nonneg (by linarith)]; ring
    · refine ⟨1 - a - b' + max 0 (a + b' - 1), b' - max 0 (a + b' - 1),
        a - max 0 (a + b' - 1), max 0 (a + b' - 1), ?_, ?_, ?_, ?_,
        by ring, by ring, by ring, ?_⟩
      · rcases le_total (a + b') 1 with h1 | h1
        · rw [max_eq_left (by linarith)]; linarith
        · rw [max_eq_right (by linarith)]; linarith
      · rcases le_total (a + b') 1 with h1 | h1
        · rw [max_eq_left (by linarith)]; linarith
        · rw [max_eq_right (by linarith)]; linarith
      · rcases le_total (a + b') 1 with h1 | h1
        · rw [max_eq_left (by linarith)]; linarith
        · rw [max_eq_right (by linarith)]; linarith
      · exact le_max_left 0 (a + b' - 1)
      · rcases le_total (a + b') 1 with h1 | h1
        · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; ring
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring

/-! ## Section 4: Theorem `21-D` (`receipt_charge_and_budget`) -/

/-- Events in the Stage 21-F paid late-read accounting ledger (quota `Kread = 16`). -/
inductive LedgerEvent where
  | request (nonce tCommit : ℕ)
  | validRead (nonce tAck tTrigger tStart tEnd tDeadline : ℕ)
  | failOrReject (nonce : ℕ)
  | noRead

/-- State of the Stage 21-F paid late-read accounting ledger. -/
structure LedgerState where
  paid : ℕ
  remaining : ℕ
  usedNonces : List ℕ
  pending : List (ℕ × ℕ)
  validReceipts : List (ℕ × ℕ × ℕ)

/-- Initial session ledger state with `0` paid reads and `16` remaining quota. -/
def initLedger : LedgerState :=
  { paid := 0, remaining := 16, usedNonces := [], pending := [], validReceipts := [] }

/-- Count of `request` events in a finite event sequence. -/
def requestCount : List LedgerEvent → ℕ
  | [] => 0
  | .request _ _ :: rest => requestCount rest + 1
  | _ :: rest => requestCount rest

/-- Self-contained pairwise-distinctness predicate on `List ℕ`. -/
def NoDupNat : List ℕ → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupNat xs

/-- Single-step ledger transition relation encoding pre-charge, no-refund failure,
causal timestamp ordering, and unique-nonce pending settlement. -/
inductive LedgerStep : LedgerState → LedgerEvent → LedgerState → Prop where
  | request (s : LedgerState) (nonce tCommit : ℕ)
      (hrem : 0 < s.remaining) (hfresh : nonce ∉ s.usedNonces) :
      LedgerStep s (.request nonce tCommit)
        { paid := s.paid + 1
          remaining := s.remaining - 1
          usedNonces := nonce :: s.usedNonces
          pending := (nonce, tCommit) :: s.pending
          validReceipts := s.validReceipts }
  | validRead (s : LedgerState) (p1 p2 : List (ℕ × ℕ))
      (nonce tCommit tAck tTrigger tStart tEnd tDeadline : ℕ)
      (hpend : s.pending = p1 ++ (nonce, tCommit) :: p2)
      (ht1 : tCommit < tAck) (ht2 : tAck ≤ tTrigger) (ht3 : tTrigger ≤ tStart)
      (ht4 : tStart < tEnd) (ht5 : tEnd ≤ tDeadline) :
      LedgerStep s (.validRead nonce tAck tTrigger tStart tEnd tDeadline)
        { paid := s.paid
          remaining := s.remaining
          usedNonces := s.usedNonces
          pending := p1 ++ p2
          validReceipts := (nonce, tCommit, tStart) :: s.validReceipts }
  | failPending (s : LedgerState) (p1 p2 : List (ℕ × ℕ)) (nonce tCommit : ℕ)
      (hpend : s.pending = p1 ++ (nonce, tCommit) :: p2) :
      LedgerStep s (.failOrReject nonce)
        { paid := s.paid
          remaining := s.remaining
          usedNonces := s.usedNonces
          pending := p1 ++ p2
          validReceipts := s.validReceipts }
  | failUnmatched (s : LedgerState) (nonce : ℕ) :
      LedgerStep s (.failOrReject nonce) s
  | noRead (s : LedgerState) :
      LedgerStep s .noRead s

/-- Multi-step execution trace over a finite sequence of ledger events. -/
inductive LedgerTrace : LedgerState → List LedgerEvent → LedgerState → Prop where
  | nil (s : LedgerState) : LedgerTrace s [] s
  | cons {s1 s2 s3 : LedgerState} {e : LedgerEvent} {es : List LedgerEvent}
      (hstep : LedgerStep s1 e s2) (hrest : LedgerTrace s2 es s3) :
      LedgerTrace s1 (e :: es) s3

private def LedgerInv (s : LedgerState) : Prop :=
  s.paid + s.remaining = 16 ∧
  s.paid = s.usedNonces.length ∧
  NoDupNat s.usedNonces ∧
  (∀ x : ℕ, x ∈ s.pending.map Prod.fst → x ∈ s.usedNonces) ∧
  NoDupNat (s.pending.map Prod.fst) ∧
  (∀ x : ℕ, x ∈ s.validReceipts.map Prod.fst → x ∈ s.usedNonces) ∧
  NoDupNat (s.validReceipts.map Prod.fst) ∧
  (∀ x : ℕ, x ∈ s.pending.map Prod.fst → x ∉ s.validReceipts.map Prod.fst) ∧
  (∀ r : ℕ × ℕ × ℕ, r ∈ s.validReceipts → r.2.1 < r.2.2) ∧
  s.validReceipts.length + s.pending.length ≤ s.paid

private lemma noDupNat_remove {l1 l2 : List ℕ} {x : ℕ}
    (h : NoDupNat (l1 ++ x :: l2)) : x ∉ l1 ++ l2 ∧ NoDupNat (l1 ++ l2) := by
  induction l1 with
  | nil => exact h
  | cons a as ih =>
    rcases h with ⟨ha, hrest⟩
    obtain ⟨hx, hnd⟩ := ih hrest
    have hax : x ≠ a := by
      intro heq
      subst heq
      exact ha (List.mem_append.mpr (Or.inr List.mem_cons_self))
    have ha' : a ∉ as ++ l2 := by
      intro hmem
      apply ha
      rcases List.mem_append.mp hmem with h1 | h2
      · exact List.mem_append.mpr (Or.inl h1)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
    refine ⟨?_, ⟨ha', hnd⟩⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hax rfl
    · exact hx htail

private lemma mem_map_insert_of_mem_append {α : Type*} (f : α → ℕ)
    (l1 l2 : List α) (a : α) {x : ℕ} (hx : x ∈ (l1 ++ l2).map f) :
    x ∈ (l1 ++ a :: l2).map f := by
  rw [List.map_append, List.mem_append] at hx ⊢
  rcases hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_cons_of_mem _ h2)

private lemma ledgerInv_init : LedgerInv initLedger := by
  refine ⟨rfl, rfl, trivial, ?_, trivial, ?_, trivial, ?_, ?_, Nat.le_refl 0⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h

private lemma ledgerInv_step {s1 s2 : LedgerState} {e : LedgerEvent}
    (hinv : LedgerInv s1) (hstep : LedgerStep s1 e s2) : LedgerInv s2 := by
  rcases hinv with ⟨hbud, hlen, hndU, hsubP, hndP, hsubV, hndV, hdisj, htime, hcnt⟩
  cases hstep with
  | request nonce _ hrem hfresh =>
    have hnotP : nonce ∉ s1.pending.map Prod.fst := fun hm => hfresh (hsubP nonce hm)
    have hnotV : nonce ∉ s1.validReceipts.map Prod.fst := fun hm => hfresh (hsubV nonce hm)
    refine ⟨by change s1.paid + 1 + (s1.remaining - 1) = 16; omega,
      by change s1.paid + 1 = (nonce :: s1.usedNonces).length; simp only [List.length_cons]; omega,
      ⟨hfresh, hndU⟩, ?_, ⟨hnotP, hndP⟩, ?_, hndV, ?_, htime,
      by simp only [List.length_cons]; omega⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsubP x htail)
    · intro x hx
      exact List.mem_cons_of_mem _ (hsubV x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hnotV
      · exact hdisj x htail
  | validRead p1 p2 nonce tCommit _ _ _ _ _ hpend ht1 ht2 ht3 _ _ =>
    rw [hpend, List.map_append, List.map_cons] at hndP
    obtain ⟨hnotP', hndP'⟩ := noDupNat_remove hndP
    have hnonceP : nonce ∈ s1.pending.map Prod.fst := by
      rw [hpend, List.map_append, List.map_cons]
      exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    have hnonceU : nonce ∈ s1.usedNonces := hsubP nonce hnonceP
    have hnonceNotV : nonce ∉ s1.validReceipts.map Prod.fst := hdisj nonce hnonceP
    have hlenP : s1.pending.length = p1.length + p2.length + 1 := by
      rw [hpend, List.length_append, List.length_cons]
      omega
    refine ⟨hbud, hlen, hndU, ?_,
      by change NoDupNat ((p1 ++ p2).map Prod.fst); rw [List.map_append]; exact hndP', ?_,
      ⟨hnonceNotV, hndV⟩, ?_, ?_, ?_⟩
    · intro x hx
      apply hsubP x
      rw [hpend]
      exact mem_map_insert_of_mem_append Prod.fst p1 p2 (nonce, tCommit) hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact hnonceU
      · exact hsubV x htail
    · intro x hx hmemV
      change x ∈ (p1 ++ p2).map Prod.fst at hx
      rcases List.mem_cons.mp hmemV with rfl | htailV
      · rw [List.map_append] at hx
        exact hnotP' hx
      · have hxP : x ∈ s1.pending.map Prod.fst := by
          rw [hpend]
          exact mem_map_insert_of_mem_append Prod.fst p1 p2 (nonce, tCommit) hx
        exact hdisj x hxP htailV
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | htail
      · exact lt_of_lt_of_le (lt_of_lt_of_le ht1 ht2) ht3
      · exact htime r htail
    · simp only [List.length_cons, List.length_append]
      omega
  | failPending p1 p2 nonce tCommit hpend =>
    rw [hpend, List.map_append, List.map_cons] at hndP
    obtain ⟨_, hndP'⟩ := noDupNat_remove hndP
    have hlenP : s1.pending.length = p1.length + p2.length + 1 := by
      rw [hpend, List.length_append, List.length_cons]
      omega
    refine ⟨hbud, hlen, hndU, ?_,
      by change NoDupNat ((p1 ++ p2).map Prod.fst); rw [List.map_append]; exact hndP',
      hsubV, hndV, ?_, htime, ?_⟩
    · intro x hx
      apply hsubP x
      rw [hpend]
      exact mem_map_insert_of_mem_append Prod.fst p1 p2 (nonce, tCommit) hx
    · intro x hx
      apply hdisj x
      rw [hpend]
      exact mem_map_insert_of_mem_append Prod.fst p1 p2 (nonce, tCommit) hx
    · simp only [List.length_append]
      omega
  | failUnmatched _ =>
    exact ⟨hbud, hlen, hndU, hsubP, hndP, hsubV, hndV, hdisj, htime, hcnt⟩
  | noRead =>
    exact ⟨hbud, hlen, hndU, hsubP, hndP, hsubV, hndV, hdisj, htime, hcnt⟩

private lemma ledgerInv_trace {s1 s2 : LedgerState} {evs : List LedgerEvent}
    (hinv : LedgerInv s1) (htr : LedgerTrace s1 evs s2) : LedgerInv s2 := by
  induction htr with
  | nil _ => exact hinv
  | cons hs _ ih => exact ih (ledgerInv_step hinv hs)

private lemma ledgerTrace_paid_eq {s1 s2 : LedgerState} {evs : List LedgerEvent}
    (htr : LedgerTrace s1 evs s2) : s2.paid = s1.paid + requestCount evs := by
  induction htr with
  | nil _ => rfl
  | cons hs _ ih =>
    cases hs with
    | request _ _ _ _ => rw [ih]; simp only [requestCount]; omega
    | validRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ih
    | failPending _ _ _ _ _ => exact ih
    | failUnmatched _ => exact ih
    | noRead => exact ih

private lemma ledgerTrace_append_split :
    ∀ (p q : List LedgerEvent) (s1 s3 : LedgerState),
      LedgerTrace s1 (p ++ q) s3 → ∃ s2 : LedgerState, LedgerTrace s1 p s2 ∧ LedgerTrace s2 q s3
  | [], _, s1, _, h => ⟨s1, LedgerTrace.nil s1, h⟩
  | _ :: ps, q, _, _, h => by
    cases h with
    | cons hs hr =>
      obtain ⟨s2, hp, hq⟩ := ledgerTrace_append_split ps q _ _ hr
      exact ⟨s2, LedgerTrace.cons hs hp, hq⟩

/-- **Theorem 21-D (`receipt_charge_and_budget`)**:
By induction over any finite event sequence `evs` starting from `initLedger` (quota `16`):
1. Every `REQUEST` pre-charges `1` unit (`paid' = paid + 1`, `remaining' + 1 = remaining`),
   while `failOrReject`, `validRead`, and `noRead` never refund (`paid' = paid`,
   `remaining' = remaining`);
2. For any trace `LedgerTrace initLedger evs s`:
   - exact charge accounting `s.paid = requestCount evs` and budget conservation
     `s.paid + s.remaining = 16` (`s.paid ≤ 16`);
   - accepted valid reads cannot exceed paid reads (`s.validReceipts.length ≤ s.paid`);
   - every valid receipt has strictly earlier commitment timestamp (`r.2.1 < r.2.2`) and
     pairwise unique nonces (`NoDupNat (s.validReceipts.map Prod.fst)`);
3. Prefix bound: every prefix `p` of `evs` (`evs = p ++ q`) reaches an intermediate state
   `sp` with `sp.paid ≤ s.paid` and `sp.paid ≤ 16`;
4. Terminal quota exhaustion: when `requestCount evs = 16`, `s.paid = 16`, `s.remaining = 0`,
   and no further `REQUEST` step is admissible. -/
theorem receipt_charge_and_budget :
    (∀ s1 s2 : LedgerState, ∀ nonce tCommit : ℕ,
      LedgerStep s1 (.request nonce tCommit) s2 →
      s2.paid = s1.paid + 1 ∧ s2.remaining + 1 = s1.remaining) ∧
    (∀ s1 s2 : LedgerState, ∀ nonce : ℕ,
      LedgerStep s1 (.failOrReject nonce) s2 →
      s2.paid = s1.paid ∧ s2.remaining = s1.remaining) ∧
    (∀ s1 s2 : LedgerState, ∀ nonce tAck tTrigger tStart tEnd tDeadline : ℕ,
      LedgerStep s1 (.validRead nonce tAck tTrigger tStart tEnd tDeadline) s2 →
      s2.paid = s1.paid ∧ s2.remaining = s1.remaining) ∧
    (∀ (evs : List LedgerEvent) (s : LedgerState),
      LedgerTrace initLedger evs s →
      s.paid = requestCount evs ∧
      s.paid + s.remaining = 16 ∧
      s.paid ≤ 16 ∧
      s.validReceipts.length ≤ s.paid ∧
      (∀ r : ℕ × ℕ × ℕ, r ∈ s.validReceipts → r.2.1 < r.2.2) ∧
      NoDupNat (s.validReceipts.map Prod.fst) ∧
      (∀ p q : List LedgerEvent, evs = p ++ q →
        ∃ sp : LedgerState, LedgerTrace initLedger p sp ∧ sp.paid ≤ s.paid ∧ sp.paid ≤ 16) ∧
      (requestCount evs = 16 →
        s.paid = 16 ∧ s.remaining = 0 ∧
        ∀ nonce tCommit : ℕ, ∀ s' : LedgerState, ¬ LedgerStep s (.request nonce tCommit) s')) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s1 s2 nonce tCommit h
    cases h with
    | request _ _ hrem _ => exact ⟨rfl, by change s1.remaining - 1 + 1 = s1.remaining; omega⟩
  · intro s1 s2 nonce h
    cases h with
    | failPending _ _ _ _ _ => exact ⟨rfl, rfl⟩
    | failUnmatched _ => exact ⟨rfl, rfl⟩
  · intro s1 s2 nonce tAck tTrigger tStart tEnd tDeadline h
    cases h with
    | validRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  · intro evs s htr
    have hinv := ledgerInv_trace ledgerInv_init htr
    rcases hinv with ⟨hbud, _, _, _, _, _, hndV, _, htime, hcnt⟩
    have hpaid : s.paid = requestCount evs := by
      have h := ledgerTrace_paid_eq htr
      change s.paid = 0 + requestCount evs at h
      omega
    refine ⟨hpaid, hbud, by omega, by omega, htime, hndV, ?_, ?_⟩
    · intro p q heq
      subst heq
      obtain ⟨sp, hp, hq⟩ := ledgerTrace_append_split p q initLedger s htr
      have hinvP := ledgerInv_trace ledgerInv_init hp
      have hpaidQ := ledgerTrace_paid_eq hq
      exact ⟨sp, hp, by omega, by have := hinvP.1; omega⟩
    · intro h16
      have hp16 : s.paid = 16 := by omega
      have hr0 : s.remaining = 0 := by omega
      refine ⟨hp16, hr0, ?_⟩
      intro nonce tCommit s' hstep
      cases hstep with
      | request _ _ hrem _ => omega

/-! ## Section 5: Theorem `21-E` (`same_target_majority_and_transport`) -/

/-- Count of reports matching Boolean value `val`. -/
def countBool {m : ℕ} (r : Fin m → Bool) (val : Bool) : ℕ :=
  ∑ i : Fin m, if r i = val then 1 else 0

/-- Count of reports disagreeing with ground-truth target bit `y`. -/
def errorCount {m : ℕ} (y : Bool) (r : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if r i ≠ y then 1 else 0

/-- Strict majority vote across `m` binary reports (`true` iff strictly more `true` than `false`). -/
def strictMajority {m : ℕ} (r : Fin m → Bool) : Bool :=
  decide (countBool r false < countBool r true)

/-- Finite-space coupling `γ` with row marginals `P` and column marginals `Q`. -/
def IsCoupling {N : ℕ} (P Q : Fin N → ℝ) (γ : Fin N → Fin N → ℝ) : Prop :=
  (∀ i j : Fin N, 0 ≤ γ i j) ∧
  (∀ i : Fin N, (∑ j : Fin N, γ i j) = P i) ∧
  (∀ j : Fin N, (∑ i : Fin N, γ i j) = Q j)

/-- Off-diagonal disagreement probability mass `P_γ(X ≠ Y)`. -/
def couplingDisagree {N : ℕ} (γ : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then γ i j else 0

/-- Expected loss `E_P[ℓ] = ∑ i, P i * ℓ i`. -/
def expLoss {N : ℕ} (P ℓ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, P i * ℓ i

/-- Finite-space total variation distance `TV(P, Q) = (1/2) ∑ i, |P i - Q i|`. -/
noncomputable def tvDist {N : ℕ} (P Q : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, |P i - Q i|

private lemma sum_one_fin_nat : ∀ m : ℕ, (∑ _ : Fin m, (1 : ℕ)) = m
  | 0 => rfl
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, sum_one_fin_nat m]

private lemma countBool_add_error {m : ℕ} (y : Bool) (r : Fin m → Bool) :
    countBool r y + errorCount y r = m := by
  unfold countBool errorCount
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin m,
      (if r i = y then (1 : ℕ) else 0) + (if r i ≠ y then 1 else 0) = 1 := by
    intro i
    by_cases h : r i = y
    · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
    · rw [ite_eq_right h, ite_eq_left h]
  rw [Finset.sum_congr rfl fun i _ => h1 i, sum_one_fin_nat]

private lemma errorCount_eq_countBool_not {m : ℕ} (y : Bool) (r : Fin m → Bool) :
    errorCount y r = countBool r (!y) := by
  unfold errorCount countBool
  refine Finset.sum_congr rfl fun i _ => ?_
  cases r i <;> cases y <;> decide

private lemma abs_expLoss_sub_le_coupling {N : ℕ} (P Q ℓ : Fin N → ℝ) (γ : Fin N → Fin N → ℝ)
    (hc : IsCoupling P Q γ) (hℓ : ∀ i : Fin N, 0 ≤ ℓ i ∧ ℓ i ≤ 1) :
    |expLoss P ℓ - expLoss Q ℓ| ≤ couplingDisagree γ := by
  rcases hc with ⟨hnn, hrow, hcol⟩
  have hP : expLoss P ℓ = ∑ i : Fin N, ∑ j : Fin N, γ i j * ℓ i := by
    unfold expLoss
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hrow i, Finset.sum_mul]
  have hQ : expLoss Q ℓ = ∑ i : Fin N, ∑ j : Fin N, γ i j * ℓ j := by
    unfold expLoss
    have h1 : (∑ j : Fin N, Q j * ℓ j) = ∑ j : Fin N, ∑ i : Fin N, γ i j * ℓ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hcol j, Finset.sum_mul]
    rw [h1, Finset.sum_comm]
  have hdiff : expLoss P ℓ - expLoss Q ℓ = ∑ i : Fin N, ∑ j : Fin N, γ i j * (ℓ i - ℓ j) := by
    rw [hP, hQ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin N, ∑ j : Fin N, γ i j * (ℓ i - ℓ j)|
      ≤ ∑ i : Fin N, |∑ j : Fin N, γ i j * (ℓ i - ℓ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, |γ i j * (ℓ i - ℓ j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then γ i j else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_right (not_not_intro rfl), sub_self, mul_zero, abs_zero]
        · rw [ite_eq_left hij, abs_mul, abs_of_nonneg (hnn i j)]
          have hℓ_diff : |ℓ i - ℓ j| ≤ 1 := by
            rw [abs_le]
            exact ⟨by linarith [(hℓ i).1, (hℓ j).2], by linarith [(hℓ i).2, (hℓ j).1]⟩
          calc γ i j * |ℓ i - ℓ j| ≤ γ i j * 1 := mul_le_mul_of_nonneg_left hℓ_diff (hnn i j)
            _ = γ i j := mul_one _

private lemma abs_expLoss_sub_le_tv {N : ℕ} (P Q ℓ : Fin N → ℝ)
    (hP : (∑ i : Fin N, P i) = 1) (hQ : (∑ i : Fin N, Q i) = 1)
    (hℓ : ∀ i : Fin N, 0 ≤ ℓ i ∧ ℓ i ≤ 1) :
    |expLoss P ℓ - expLoss Q ℓ| ≤ tvDist P Q := by
  have hshift : expLoss P ℓ - expLoss Q ℓ = ∑ i : Fin N, (P i - Q i) * (ℓ i - 1 / 2) := by
    unfold expLoss
    have h0 : (∑ i : Fin N, (P i - Q i) * (1 / 2 : ℝ)) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hP, hQ, sub_self, zero_mul]
    have h1 : (∑ i : Fin N, (P i - Q i) * (ℓ i - 1 / 2)) =
        (∑ i : Fin N, (P i * ℓ i - Q i * ℓ i)) - ∑ i : Fin N, (P i - Q i) * (1 / 2 : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h0, sub_zero, Finset.sum_sub_distrib]
  rw [hshift]
  calc |∑ i : Fin N, (P i - Q i) * (ℓ i - 1 / 2)|
      ≤ ∑ i : Fin N, |(P i - Q i) * (ℓ i - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, (1 / 2 : ℝ) * |P i - Q i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hhalf : |ℓ i - 1 / 2| ≤ 1 / 2 := by
          rw [abs_le]
          exact ⟨by linarith [(hℓ i).1], by linarith [(hℓ i).2]⟩
        calc |P i - Q i| * |ℓ i - 1 / 2|
            ≤ |P i - Q i| * (1 / 2) := mul_le_mul_of_nonneg_left hhalf (abs_nonneg _)
          _ = (1 / 2 : ℝ) * |P i - Q i| := mul_comm _ _
    _ = tvDist P Q := by
        unfold tvDist
        rw [← Finset.mul_sum]

/-- **Theorem 21-E (`same_target_majority_and_transport`)**:
1. **Same-target `2b + 1` deterministic majority**: for any `b : ℕ`, any target bit
   `y : Bool`, and any `2b + 1` valid binary reports `r : Fin (2 * b + 1) → Bool`:
   - if `errorCount y r ≤ b`, then `b + 1 ≤ countBool r y`, `countBool r (!y) < countBool r y`,
     and `strictMajority r = y`;
   - conversely, if `b + 1 ≤ errorCount y r`, then `strictMajority r = !y` (`≠ y`).
2. **Coupling and TV transport of the two-arm 0–1 loss gap**:
   - under any paired-arm couplings `γ_E, γ_L` with disagreement masses `≤ ε_E, ε_L`
     and `[0, 1]`-bounded (e.g. 0–1) losses `ℓ_E, ℓ_L`, the two-arm loss gap shifts
     by at most `ε_E + ε_L`, so any ideal gap `> ε_E + ε_L` strictly survives physical
     transport;
   - identically, under finite-space TV bounds `tvDist PE QE ≤ ε_E` and
     `tvDist PL QL ≤ ε_L`, the two-arm loss gap shifts by at most `ε_E + ε_L`. -/
theorem same_target_majority_and_transport :
    (∀ (b : ℕ) (y : Bool) (r : Fin (2 * b + 1) → Bool),
      (errorCount y r ≤ b →
        b + 1 ≤ countBool r y ∧
        countBool r (!y) < countBool r y ∧
        strictMajority r = y) ∧
      (b + 1 ≤ errorCount y r →
        strictMajority r = !y ∧ strictMajority r ≠ y)) ∧
    (∀ {N : ℕ} (PE QE PL QL ℓE ℓL : Fin N → ℝ) (γE γL : Fin N → Fin N → ℝ) (εE εL : ℝ),
      IsCoupling PE QE γE → IsCoupling PL QL γL →
      (∀ i : Fin N, 0 ≤ ℓE i ∧ ℓE i ≤ 1) →
      (∀ i : Fin N, 0 ≤ ℓL i ∧ ℓL i ≤ 1) →
      couplingDisagree γE ≤ εE → couplingDisagree γL ≤ εL →
      |(expLoss PE ℓE - expLoss PL ℓL) - (expLoss QE ℓE - expLoss QL ℓL)| ≤ εE + εL ∧
      (εE + εL < expLoss PL ℓL - expLoss PE ℓE → 0 < expLoss QL ℓL - expLoss QE ℓE)) ∧
    (∀ {N : ℕ} (PE QE PL QL ℓE ℓL : Fin N → ℝ) (εE εL : ℝ),
      (∑ i : Fin N, PE i) = 1 → (∑ i : Fin N, QE i) = 1 →
      (∑ i : Fin N, PL i) = 1 → (∑ i : Fin N, QL i) = 1 →
      (∀ i : Fin N, 0 ≤ ℓE i ∧ ℓE i ≤ 1) →
      (∀ i : Fin N, 0 ≤ ℓL i ∧ ℓL i ≤ 1) →
      tvDist PE QE ≤ εE → tvDist PL QL ≤ εL →
      |(expLoss PE ℓE - expLoss PL ℓL) - (expLoss QE ℓE - expLoss QL ℓL)| ≤ εE + εL ∧
      (εE + εL < expLoss PL ℓL - expLoss PE ℓE → 0 < expLoss QL ℓL - expLoss QE ℓE)) := by
  have hgap_comb : ∀ a b c d e1 e2 : ℝ,
      |a - c| ≤ e1 → |b - d| ≤ e2 →
      |(a - b) - (c - d)| ≤ e1 + e2 ∧ (e1 + e2 < b - a → 0 < d - c) := by
    intro a b c d e1 e2 h1 h2
    obtain ⟨h1l, h1r⟩ := abs_le.mp h1
    obtain ⟨h2l, h2r⟩ := abs_le.mp h2
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun hgt => by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · intro b y r
    have hsum := countBool_add_error y r
    rw [errorCount_eq_countBool_not y r] at hsum
    refine ⟨?_, ?_⟩
    · intro herr
      rw [errorCount_eq_countBool_not y r] at herr
      refine ⟨by omega, by omega, ?_⟩
      unfold strictMajority
      cases y
      · exact decide_eq_false (by rw [Bool.not_false] at hsum herr; omega)
      · exact decide_eq_true (by rw [Bool.not_true] at hsum herr; omega)
    · intro herr
      rw [errorCount_eq_countBool_not y r] at herr
      have hmaj : strictMajority r = !y := by
        unfold strictMajority
        cases y
        · exact decide_eq_true (by rw [Bool.not_false] at hsum herr; omega)
        · exact decide_eq_false (by rw [Bool.not_true] at hsum herr; omega)
      refine ⟨hmaj, ?_⟩
      rw [hmaj]
      cases y <;> decide
  · intro N PE QE PL QL ℓE ℓL γE γL εE εL hcE hcL hℓE hℓL hdE hdL
    have hE := le_trans (abs_expLoss_sub_le_coupling PE QE ℓE γE hcE hℓE) hdE
    have hL := le_trans (abs_expLoss_sub_le_coupling PL QL ℓL γL hcL hℓL) hdL
    exact hgap_comb (expLoss PE ℓE) (expLoss PL ℓL) (expLoss QE ℓE) (expLoss QL ℓL) εE εL hE hL
  · intro N PE QE PL QL ℓE ℓL εE εL hPE hQE hPL hQL hℓE hℓL htE htL
    have hE := le_trans (abs_expLoss_sub_le_tv PE QE ℓE hPE hQE hℓE) htE
    have hL := le_trans (abs_expLoss_sub_le_tv PL QL ℓL hPL hQL hℓL) htL
    exact hgap_comb (expLoss PE ℓE) (expLoss PL ℓL) (expLoss QE ℓE) (expLoss QL ℓL) εE εL hE hL

/-! ## Strict 1:1 Transitive Kernel Axiom Audit -/

#print axioms two_witness_equal_law
#print axioms three_view_inverse
#print axioms frechet_paired_error
#print axioms receipt_charge_and_budget
#print axioms same_target_majority_and_transport

end Stage21_LV5
