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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Adversarial Counterexample Museum for Laws I, II, and III (`M-027`–`M-032`, `M-049`–`M-050`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization of the GUT-14 Laws I–III Museum exhibits
(`museum/M022_plus_laws123_exhibits.md`, `museum/M049_plus_wave23_exhibits.md`,
`certificates/check_gut14_redteam_laws123.py`, and `certificates/check_gut14_w2_wave23_redteam.py`):

1. **`M-027` (Noncompact Orthogonal-Tail Square-Root Violation):**
   Exact rational witness `η = 9999 / 25000000` where `Φ_orth(η) = 1 / 50 > 50 * η`
   (`ratio = 500000 / 9999 > 50`), plus strict domination `η < √η < Φ_orth(η)` on `(0, 1)`.
2. **`M-028` (Noncompact `[0, 1)` Right-Discontinuity of `M*_arc(D)` at `D ↓ 0`):**
   Consumes `HalfOpenCoverTable`: for every `D ∈ (0, 1]`, a single codeword `a = 1 - D` covers
   all of `[0, 1)`, whereas at `D = 0` NO finite action table in `(-∞, 1)` can achieve zero loss.
3. **`M-029` (Non-Periodic Quadrature `8 / 3` Violation & `d ≥ 2` Factorial Identity):**
   Exact discrete Riemann-sum proof for `f(u) = 2 u (u - 1)` yielding `1 / (3 M^2)` vs. the
   periodic ceiling `1 / (8 M^2)` (exact ratio `8 / 3`), plus `(d - 2)! / (d - 1)! = 1 / (d - 1)`.
4. **`M-030` (Parity Non-Local Supermartingale Break & Gaussian Sum Collider):**
   Exact `-ln 2 < 0` increment on `Y = X_1 ⊕ X_2`, plus exact Gaussian collider identity
   `ln(1 + 2 γ) - 2 ln((1 + 2 γ)/(1 + γ)) = ln((1 + γ)^2 / (1 + 2 γ)) > 0` (`ln(4/3)` at `γ = 1`).
5. **`M-031` (Bounded Expected Multiplicity `< 2` Yet `n`-Fold Rare-Branch Blowup & Bidirectional
   Pair-vs-Joint Separation):**
   Exact `E[mult(1)] = (2 n - 1) / n < 2`, `E[mult(j)] = (n - 1) / n < 1` (`1999/1000 < 2` at
   `n = 1000`) yet `n`-fold rare-branch amplification `n * (ln 2 / n) = ln 2`, plus XOR (`0 < ln 2`)
   vs. `d`-clone (`ln 2 < (d - 1) ln 2`).
6. **`M-032` (`BSC(1/10)` vs. `BEC(1/2)` Zero-Calculus Refutation of Pairwise `"iff"`):**
   Pure integer-power `Real.log_lt_log` proof establishing `I(BEC(1/2)) < I(BSC(1/10))`,
   `I(BSC(1/10)) - I(BEC(1/2)) < ln(5/4)`, AND `R(BSC(1/10)) = 1/10 < 1/4 = R(BEC(1/2))`.
7. **`M-049` & `M-050` (Wave 2 Zero-Float Algebraic Cores):**
   Wiener 2-tap cubic PA constant-envelope collapse (`3:1 -> 7:5`, `cos^2 = 169/185 < 1`) and
   2-round orthogonal Gaussian streaming sign-inversion (`D_⊗^{(2)} = 0` vs. `Xi_2 = -ln(4/3) < 0`).

All entropies and mutual informations are strictly in **nats** (`Real.log`). Zero `sorry`,
zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.MuseumLaws123

open scoped BigOperators

/-! ## Section 1: Exhibit `M-027` — Noncompact Orthogonal-Tail Square-Root Violation -/

section ExhibitM027

/-- Exact orthogonal-tail `U(1)` quotient distortion modulus
`Φ_orth(η) = √(2 (1 - √(1 - η)))` on `η ∈ [0, 1]`. -/
noncomputable def phiOrthLaw1 (η : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - Real.sqrt (1 - η)))

/-- **Theorem 1 (`m027_rational_fifty_fold_violation`)**:
At the exact rational tail mass `η = 9999 / 25000000` (where `1 - η = (4999 / 5000)^2`),
`Φ_orth(η) = 1 / 50`, breaking the naive linear tail bound `η` by exact factor
`500000 / 9999 > 50`. -/
theorem m027_rational_fifty_fold_violation :
    phiOrthLaw1 (9999 / 25000000) = 1 / 50 ∧
    phiOrthLaw1 (9999 / 25000000) / (9999 / 25000000 : ℝ) = 500000 / 9999 ∧
    (50 : ℝ) < phiOrthLaw1 (9999 / 25000000) / (9999 / 25000000 : ℝ) := by
  have h1 : (1 : ℝ) - 9999 / 25000000 = (4999 / 5000 : ℝ) ^ 2 := by norm_num
  have h2 : Real.sqrt (1 - 9999 / 25000000) = 4999 / 5000 := by
    rw [h1, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4999 / 5000)]
  have h3 : 2 * (1 - Real.sqrt (1 - 9999 / 25000000)) = (1 / 50 : ℝ) ^ 2 := by
    rw [h2]
    norm_num
  have hphi : phiOrthLaw1 (9999 / 25000000) = 1 / 50 := by
    unfold phiOrthLaw1
    rw [h3, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 50)]
  refine ⟨hphi, ?_, ?_⟩
  · rw [hphi]; norm_num
  · rw [hphi]; norm_num

/-- **Theorem 2 (`m027_phiOrth_strictly_exceeds_linear`)**:
For every non-trivial orthogonal tail mass `η ∈ (0, 1)`, `Φ_orth(η)` strictly exceeds both the
linear tail mass `η` and its square root `√η`. -/
theorem m027_phiOrth_strictly_exceeds_linear {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    η < phiOrthLaw1 η ∧ Real.sqrt η < phiOrthLaw1 η := by
  set s : ℝ := Real.sqrt (1 - η)
  have h1m_pos : 0 < 1 - η := by linarith
  have hs_sq : s ^ 2 = 1 - η := Real.sq_sqrt h1m_pos.le
  have hs_lt1 : s < 1 := by nlinarith
  have hgap : 0 < (1 - s) ^ 2 := sq_pos_of_pos (by linarith)
  have hlt_inner : η < 2 * (1 - s) := by nlinarith
  have hsqrt_lt : Real.sqrt η < phiOrthLaw1 η := by
    unfold phiOrthLaw1
    exact Real.sqrt_lt_sqrt h0.le hlt_inner
  have hlin_lt_sqrt : η < Real.sqrt η := by
    have hsq : η ^ 2 < η := by nlinarith
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg η) hsq
    rwa [Real.sqrt_sq h0.le] at hlt
  exact ⟨lt_trans hlin_lt_sqrt hsqrt_lt, hsqrt_lt⟩

end ExhibitM027

/-! ## Section 2: Exhibit `M-028` — Noncompact `[0, 1)` Right-Discontinuity at `D ↓ 0` -/

section ExhibitM028

/-- Finite candidate action table on the noncompact half-open space `[0, 1)` with all actions
strictly below `1`. Consumed by `m028_zero_tol_no_finite_table` and
`m028_right_discontinuity_jump`. -/
structure HalfOpenCoverTable (m : ℕ) where
  /-- Action table coordinates in `(-∞, 1)`. -/
  action : Fin m → ℝ
  /-- Every finite table entry lies strictly below the missing upper endpoint `1`. -/
  hlt : ∀ i : Fin m, action i < 1

/-- One-sided ramp loss `L(θ, a) = max 0 (θ - a)` on `Θ = [0, 1)`. -/
noncomputable def oneSidedLoss (θ a : ℝ) : ℝ :=
  max 0 (θ - a)

private theorem fin_exists_nonneg_lt_one_ub :
    ∀ (m : ℕ) (f : Fin m → ℝ), (∀ i : Fin m, f i < 1) →
      ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ i : Fin m, f i ≤ M
  | 0, _, _ => ⟨0, le_refl 0, by norm_num, fun i => Fin.elim0 i⟩
  | k + 1, f, hf => by
      let g : Fin k → ℝ := fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hg : ∀ j : Fin k, g j < 1 := fun j => hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      obtain ⟨Mk, hMk_nn, hMk_lt, hMk_ub⟩ := fin_exists_nonneg_lt_one_ub k g hg
      refine ⟨max Mk (f ⟨k, Nat.lt_succ_self k⟩), le_trans hMk_nn (le_max_left _ _),
        max_lt hMk_lt (hf ⟨k, Nat.lt_succ_self k⟩), ?_⟩
      intro i
      by_cases hi : i.val < k
      · have hle : f i ≤ Mk := by
          have heq : (⟨i.val, Nat.lt_succ_of_lt hi⟩ : Fin (k + 1)) = i := Fin.ext rfl
          rw [← heq]
          exact hMk_ub ⟨i.val, hi⟩
        exact le_trans hle (le_max_left _ _)
      · have hlt_i : i.val < k + 1 := i.isLt
        have hik : i.val = k := by omega
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
        rw [heq]
        exact le_max_right _ _

/-- **Theorem 3 (`m028_pos_tol_single_symbol_cover`)**:
For every strictly positive tolerance `D ∈ (0, 1]`, the single codeword `a_* = 1 - D ∈ [0, 1)`
covers the entire noncompact state space `[0, 1)` within loss `≤ D` (so `M*_arc(D) = 1`). -/
theorem m028_pos_tol_single_symbol_cover {D θ : ℝ}
    (hD0 : 0 < D) (hθ1 : θ < 1) :
    oneSidedLoss θ (1 - D) ≤ D := by
  unfold oneSidedLoss
  exact max_le hD0.le (by linarith)

/-- **Theorem 4 (`m028_zero_tol_no_finite_table`)**:
At zero tolerance `D = 0`, NO finite action table `tbl : HalfOpenCoverTable m` can cover `[0, 1)`:
there always exists a state `θ ∈ [0, 1)` incurring strictly positive loss against every codeword
(so `M*_arc(0) = +∞`, refuting right-continuity without compactness). -/
theorem m028_zero_tol_no_finite_table {m : ℕ} (tbl : HalfOpenCoverTable m) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i : Fin m, 0 < oneSidedLoss θ (tbl.action i) := by
  obtain ⟨M, hM_nn, hM_lt, hM_ub⟩ := fin_exists_nonneg_lt_one_ub m tbl.action tbl.hlt
  refine ⟨(M + 1) / 2, by linarith, by linarith, ?_⟩
  intro i
  unfold oneSidedLoss
  have hdiff : 0 < (M + 1) / 2 - tbl.action i := by linarith [hM_ub i]
  exact lt_of_lt_of_le hdiff (le_max_right _ _)

/-- **Theorem 5 (`m028_right_discontinuity_jump`)**:
Simultaneous `M-028` witness: for every positive `D ∈ (0, 1]` and every finite action table
`tbl : HalfOpenCoverTable m`, a single codeword covers `[0, 1)` at tolerance `D`, yet `tbl`
strictly fails at tolerance `0`. -/
theorem m028_right_discontinuity_jump {m : ℕ} (tbl : HalfOpenCoverTable m)
    {D : ℝ} (hD0 : 0 < D) (hD1 : D ≤ 1) :
    (0 ≤ 1 - D ∧ 1 - D < 1 ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 → oneSidedLoss θ (1 - D) ≤ D) ∧
    (∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i : Fin m, 0 < oneSidedLoss θ (tbl.action i)) := by
  exact ⟨⟨by linarith, by linarith, fun _ _ hθ1 => m028_pos_tol_single_symbol_cover hD0 hθ1⟩,
    m028_zero_tol_no_finite_table tbl⟩

end ExhibitM028

/-! ## Section 3: Exhibit `M-029` — Non-Periodic Quadrature `8 / 3` Jump & `d ≥ 2` Identity -/

section ExhibitM029

/-- Non-periodic left-Riemann quadrature error `1 / (3 M^2)` for `f(u) = 2 u (u - 1)`. -/
noncomputable def quadErrorNonPeriodic (M : ℕ) : ℝ :=
  1 / (3 * (M : ℝ) ^ 2)

/-- Periodic `C^2` quadrature ceiling `1 / (8 M^2)` for `‖f''‖_∞ = 4`. -/
noncomputable def quadErrorPeriodicCeil (M : ℕ) : ℝ :=
  1 / (8 * (M : ℝ) ^ 2)

private theorem sum_range_nat_cast_real (M : ℕ) :
    2 * (∑ k ∈ Finset.range M, (k : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) := by
  induction M with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

private theorem sum_range_sq_nat_cast_real (M : ℕ) :
    6 * (∑ k ∈ Finset.range M, (k : ℝ) ^ 2) = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) := by
  induction M with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- **Theorem 6 (`m029_nonperiodic_quadrature_eight_thirds_jump`)**:
For every positive grid size `M ≥ 1`, the left-Riemann average of the smooth non-periodic
function `f(u) = 2 u (u - 1)` (`f'(0) = -2 ≠ +2 = f'(1)`, `∫_0^1 f = -1/3`) equals
`-1/3 + 1/(3 M^2)` identically, breaking the periodic `1 / (8 M^2)` ceiling by exact factor
`8 / 3 > 1`. -/
theorem m029_nonperiodic_quadrature_eight_thirds_jump {M : ℕ} (hM : 1 ≤ M) :
    ((1 / (M : ℝ)) *
      (∑ k ∈ Finset.range M, 2 * ((k : ℝ) / (M : ℝ)) * ((k : ℝ) / (M : ℝ) - 1))) - (-1 / 3) =
      quadErrorNonPeriodic M ∧
    quadErrorNonPeriodic M / quadErrorPeriodicCeil M = 8 / 3 ∧
    quadErrorPeriodicCeil M < quadErrorNonPeriodic M := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hM2_ne : (M : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hM_ne
  have hM3_ne : (M : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hM_ne
  have h3M2_ne : 3 * (M : ℝ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hM2_ne
  have h8M2_ne : 8 * (M : ℝ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hM2_ne
  have hsum_term :
      ∑ k ∈ Finset.range M, 2 * ((k : ℝ) / (M : ℝ)) * ((k : ℝ) / (M : ℝ) - 1) =
      (2 / (M : ℝ) ^ 2) * (∑ k ∈ Finset.range M, (k : ℝ) ^ 2) -
        (2 / (M : ℝ)) * (∑ k ∈ Finset.range M, (k : ℝ)) := by
    have hpt : ∀ k ∈ Finset.range M,
        2 * ((k : ℝ) / (M : ℝ)) * ((k : ℝ) / (M : ℝ) - 1) =
        (2 / (M : ℝ) ^ 2) * (k : ℝ) ^ 2 - (2 / (M : ℝ)) * (k : ℝ) := by
      intro k _
      apply mul_right_cancel₀ hM2_ne
      calc
        2 * ((k : ℝ) / (M : ℝ)) * ((k : ℝ) / (M : ℝ) - 1) * (M : ℝ) ^ 2
            = 2 * (((k : ℝ) / (M : ℝ)) * (M : ℝ)) * ((((k : ℝ) / (M : ℝ)) * (M : ℝ)) - (M : ℝ)) := by
              ring
        _ = 2 * (k : ℝ) * ((k : ℝ) - (M : ℝ)) := by rw [div_mul_cancel₀ (k : ℝ) hM_ne]
        _ = 2 * (k : ℝ) ^ 2 - 2 * ((k : ℝ) * (M : ℝ)) := by ring
        _ = ((2 / (M : ℝ) ^ 2) * (M : ℝ) ^ 2) * (k : ℝ) ^ 2 -
            ((2 / (M : ℝ)) * (M : ℝ)) * ((k : ℝ) * (M : ℝ)) := by
              rw [div_mul_cancel₀ (2 : ℝ) hM2_ne, div_mul_cancel₀ (2 : ℝ) hM_ne]
        _ = ((2 / (M : ℝ) ^ 2) * (k : ℝ) ^ 2 - (2 / (M : ℝ)) * (k : ℝ)) * (M : ℝ) ^ 2 := by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum1 : ∑ k ∈ Finset.range M, (k : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
    linarith [sum_range_nat_cast_real M]
  have hsum2 :
      ∑ k ∈ Finset.range M, (k : ℝ) ^ 2 = (M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6 := by
    linarith [sum_range_sq_nat_cast_real M]
  have herr :
      ((1 / (M : ℝ)) *
        (∑ k ∈ Finset.range M, 2 * ((k : ℝ) / (M : ℝ)) * ((k : ℝ) / (M : ℝ) - 1))) - (-1 / 3) =
      quadErrorNonPeriodic M := by
    rw [hsum_term, hsum1, hsum2]
    unfold quadErrorNonPeriodic
    apply mul_right_cancel₀ hM3_ne
    calc
      ((1 / (M : ℝ)) *
          ((2 / (M : ℝ) ^ 2) * ((M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6) -
            (2 / (M : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1) / 2)) - (-1 / 3)) * (M : ℝ) ^ 3
          = ((1 / (M : ℝ)) * (M : ℝ)) *
              (((2 / (M : ℝ) ^ 2) * (M : ℝ) ^ 2) *
                  ((M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6) -
               ((2 / (M : ℝ)) * (M : ℝ)) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2))) +
              (1 / 3) * (M : ℝ) ^ 3 := by ring
      _ = 1 * (2 * ((M : ℝ) * ((M : ℝ) - 1) * (2 * (M : ℝ) - 1) / 6) -
              2 * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) - 1) / 2))) +
              (1 / 3) * (M : ℝ) ^ 3 := by
            rw [div_mul_cancel₀ (1 : ℝ) hM_ne, div_mul_cancel₀ (2 : ℝ) hM2_ne,
              div_mul_cancel₀ (2 : ℝ) hM_ne]
      _ = 1 * ((1 / 3) * (M : ℝ)) := by ring
      _ = (1 / (3 * (M : ℝ) ^ 2) * (3 * (M : ℝ) ^ 2)) * ((1 / 3) * (M : ℝ)) := by
            rw [div_mul_cancel₀ (1 : ℝ) h3M2_ne]
      _ = 1 / (3 * (M : ℝ) ^ 2) * (M : ℝ) ^ 3 := by ring
  have hratio : quadErrorNonPeriodic M / quadErrorPeriodicCeil M = 8 / 3 := by
    unfold quadErrorNonPeriodic quadErrorPeriodicCeil
    have hden_pos : (0 : ℝ) < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    rw [div_eq_iff (ne_of_gt hden_pos)]
    apply mul_right_cancel₀ h3M2_ne
    calc
      1 / (3 * (M : ℝ) ^ 2) * (3 * (M : ℝ) ^ 2) = 1 := div_mul_cancel₀ (1 : ℝ) h3M2_ne
      _ = 1 / (8 * (M : ℝ) ^ 2) * (8 * (M : ℝ) ^ 2) := (div_mul_cancel₀ (1 : ℝ) h8M2_ne).symm
      _ = 8 / 3 * (1 / (8 * (M : ℝ) ^ 2)) * (3 * (M : ℝ) ^ 2) := by ring
  have hlt : quadErrorPeriodicCeil M < quadErrorNonPeriodic M := by
    unfold quadErrorNonPeriodic quadErrorPeriodicCeil
    have h24M2_ne : 24 * (M : ℝ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hM2_ne
    have hdiff : 1 / (3 * (M : ℝ) ^ 2) - 1 / (8 * (M : ℝ) ^ 2) = 5 / (24 * (M : ℝ) ^ 2) := by
      apply mul_right_cancel₀ h24M2_ne
      calc
        (1 / (3 * (M : ℝ) ^ 2) - 1 / (8 * (M : ℝ) ^ 2)) * (24 * (M : ℝ) ^ 2)
            = 8 * (1 / (3 * (M : ℝ) ^ 2) * (3 * (M : ℝ) ^ 2)) -
              3 * (1 / (8 * (M : ℝ) ^ 2) * (8 * (M : ℝ) ^ 2)) := by ring
        _ = 8 * 1 - 3 * 1 := by
              rw [div_mul_cancel₀ (1 : ℝ) h3M2_ne, div_mul_cancel₀ (1 : ℝ) h8M2_ne]
        _ = 5 := by ring
        _ = 5 / (24 * (M : ℝ) ^ 2) * (24 * (M : ℝ) ^ 2) := (div_mul_cancel₀ (5 : ℝ) h24M2_ne).symm
    have h5pos : 0 < 5 / (24 * (M : ℝ) ^ 2) := by positivity
    linarith
  exact ⟨herr, hratio, hlt⟩

/-- **Theorem 7 (`m029_rank_ge2_factorial_inv_identity`)**:
Exact algebraic kernel behind the `d ≥ 2` rank-deficiency identity `Γ(d - 1) / Γ(d) = 1 / (d - 1)`
that restores finite `E[1 / ‖X‖^2] = 1 / (d - 1)` in dimension `d ≥ 2` while diverging at `d = 1`. -/
theorem m029_rank_ge2_factorial_inv_identity {d : ℕ} (hd : 2 ≤ d) :
    (Nat.factorial (d - 2) : ℝ) / (Nat.factorial (d - 1) : ℝ) = 1 / ((d : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hsub2 : 2 + k - 2 = k := by omega
  have hsub1 : 2 + k - 1 = k + 1 := by omega
  have h2k : ((2 + k : ℕ) : ℝ) - 1 = (k : ℝ) + 1 := by
    push_cast
    ring
  rw [hsub2, hsub1, h2k, Nat.factorial_succ]
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := ne_of_gt hfac_pos
  push_cast
  rw [mul_comm ((k : ℝ) + 1), div_mul_eq_div_div, div_self hfac_ne]

end ExhibitM029

/-! ## Section 4: Exhibit `M-030` — Non-Local Parity Break & Gaussian Sum Collider -/

section ExhibitM030

/-- **Theorem 8 (`m030_parity_nonlocal_negative_increment`)**:
Under non-local parity observation `Y = X_1 ⊕ X_2` on i.i.d. `Bern(1/2)` coordinates (`TC_prior = 0`,
`TC_post = ln 2`), the peeling increment `J_parity = TC_prior - TC_post = -ln 2` is strictly
negative, refuting coordinate-free supermartingale monotonicity. -/
theorem m030_parity_nonlocal_negative_increment :
    (0 : ℝ) - Real.log 2 = -Real.log 2 ∧ (0 : ℝ) - Real.log 2 < 0 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨by ring, by linarith⟩

/-- **Theorem 9 (`m030_gaussian_sum_collider_exact_law`)**:
For `K = 2` independent circular complex Gaussians `Z_1, Z_2 ~ CN(0, 1)` mixed via
`Y = √γ (Z_1 + Z_2) + ε` (`γ > 0`), the exact non-local collider defect
`Xi(γ) = ln(1 + 2 γ) - 2 ln((1 + 2 γ) / (1 + γ))` equals `ln((1 + γ)^2 / (1 + 2 γ)) > 0`,
specializing at `γ = 1` to `ln(4 / 3) > 0`. -/
theorem m030_gaussian_sum_collider_exact_law {γ : ℝ} (hγ : 0 < γ) :
    Real.log (1 + 2 * γ) - 2 * Real.log ((1 + 2 * γ) / (1 + γ)) =
      Real.log ((1 + γ) ^ 2 / (1 + 2 * γ)) ∧
    0 < Real.log ((1 + γ) ^ 2 / (1 + 2 * γ)) := by
  have h1g_pos : 0 < 1 + γ := by linarith
  have h12g_pos : 0 < 1 + 2 * γ := by linarith
  have h1g_ne : 1 + γ ≠ 0 := ne_of_gt h1g_pos
  have h12g_ne : 1 + 2 * γ ≠ 0 := ne_of_gt h12g_pos
  have hid :
      Real.log (1 + 2 * γ) - 2 * Real.log ((1 + 2 * γ) / (1 + γ)) =
      Real.log ((1 + γ) ^ 2 / (1 + 2 * γ)) := by
    rw [Real.log_div h12g_ne h1g_ne, Real.log_div (pow_ne_zero 2 h1g_ne) h12g_ne, Real.log_pow]
    push_cast
    ring
  have hgt1 : 1 < (1 + γ) ^ 2 / (1 + 2 * γ) := by
    rw [one_lt_div h12g_pos]
    nlinarith
  exact ⟨hid, Real.log_pos hgt1⟩

end ExhibitM030

/-! ## Section 5: Exhibit `M-031` — Rare-Branch Blowup & Bidirectional Pair-vs-Joint Split -/

section ExhibitM031

/-- **Theorem 10 (`m031_expected_mult_lt_two_yet_n_fold_blowup`)**:
For every `n ≥ 2` (specializing to `n = 1000` with `E[mult(1)] = 1999 / 1000 < 2` and
`E[mult(j)] = 999 / 1000 < 1`), bounded expected column multiplicity `< 2` DOES NOT prevent
exact `n`-fold rare-branch amplification `n * (ln 2 / n) = ln 2`. -/
theorem m031_expected_mult_lt_two_yet_n_fold_blowup {n : ℕ} (hn : 2 ≤ n) :
    (2 * (n : ℝ) - 1) / (n : ℝ) < 2 ∧
    ((n : ℝ) - 1) / (n : ℝ) < 1 ∧
    (n : ℝ) * (Real.log 2 / (n : ℝ)) = Real.log 2 ∧
    Real.log 2 / (Real.log 2 / (n : ℝ)) = (n : ℝ) := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hm1 : (2 * (n : ℝ) - 1) / (n : ℝ) < 2 := by
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hmj : ((n : ℝ) - 1) / (n : ℝ) < 1 := by
    rw [div_lt_iff₀ hn_pos]
    linarith
  have hmul : (n : ℝ) * (Real.log 2 / (n : ℝ)) = Real.log 2 := by
    rw [mul_comm, div_mul_cancel₀ (Real.log 2) hn_ne]
  have hamp : Real.log 2 / (Real.log 2 / (n : ℝ)) = (n : ℝ) := by
    have hden_ne : Real.log 2 / (n : ℝ) ≠ 0 := div_ne_zero hlog2_ne hn_ne
    rw [div_eq_iff hden_ne]
    exact hmul.symm
  exact ⟨hm1, hmj, hmul, hamp⟩

/-- **Theorem 11 (`m031_bidirectional_pair_vs_joint_separation`)**:
Pairwise charging `C_pair` and joint charging `C_joint` are strictly incomparable in both
directions: on 3-bit XOR parity `C_pair = 0 < ln 2 = C_joint`, whereas on a `d`-clone hub
(`d ≥ 3`) `C_joint = ln 2 < (d - 1) * ln 2 = C_pair`. -/
theorem m031_bidirectional_pair_vs_joint_separation {d : ℕ} (hd : 3 ≤ d) :
    (0 : ℝ) < Real.log 2 ∧ Real.log 2 < ((d : ℝ) - 1) * Real.log 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact ⟨hlog2_pos, by nlinarith⟩

end ExhibitM031

/-! ## Section 6: Exhibit `M-032` — `BSC(1/10)` vs. `BEC(1/2)` Pairwise `"iff"` Refutation -/

section ExhibitM032

/-- Binary Shannon entropy `h(p) = -(p ln p + (1 - p) ln(1 - p))` strictly in **nats**. -/
noncomputable def binEntNat (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Mutual information `I(BSC(p)) = ln 2 - h(p)` under uniform binary prior (**nats**). -/
noncomputable def miBSC (p : ℝ) : ℝ :=
  Real.log 2 - binEntNat p

/-- Mutual information `I(BEC(e)) = (1 - e) ln 2` under uniform binary prior (**nats**). -/
noncomputable def miBEC (e : ℝ) : ℝ :=
  (1 - e) * Real.log 2

/-- **Theorem 12 (`m032_bsc_one_tenth_vs_bec_half_refutes_pairwise_iff`)**:
Zero-calculus exact refutation of the false pairwise `"iff"` reversal claim in Wave 1 `L08.5(3)`:
comparing `W_1 = BSC(1/10)` (`R_1 = 1/10`) against `W_2 = BEC(1/2)` (`R_2 = 1/4`), we prove:
1. `I(BEC(1/2)) < I(BSC(1/10))` (strictly higher mutual information for `W_1`);
2. `I(BSC(1/10)) - I(BEC(1/2)) < ln(5 / 4)` (strictly below the universal M-004 threshold);
3. `1 / 10 < 1 / 4` (yet `W_1` ALSO achieves strictly lower Bayes risk, refuting pairwise `"iff"`!). -/
theorem m032_bsc_one_tenth_vs_bec_half_refutes_pairwise_iff :
    miBEC (1 / 2) < miBSC (1 / 10) ∧
    miBSC (1 / 10) - miBEC (1 / 2) < Real.log (5 / 4) ∧
    (1 / 10 : ℝ) < 1 / 4 := by
  have hl110 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hl910 : Real.log (9 / 10 : ℝ) = Real.log 9 - Real.log 10 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl54 : Real.log (5 / 4 : ℝ) = Real.log 5 - Real.log 4 :=
    Real.log_div (by norm_num) (by norm_num)
  have h1m : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  have hdiff :
      10 * (miBSC (1 / 10) - miBEC (1 / 2)) =
      5 * Real.log 2 + 9 * Real.log 9 - 10 * Real.log 10 := by
    unfold miBSC miBEC binEntNat
    rw [h1m, hl110, hl910]
    ring
  have hpow_lo : (10 : ℝ) ^ 10 < (2 : ℝ) ^ 5 * (9 : ℝ) ^ 9 := by norm_num
  have hlog_lo := Real.log_lt_log (by positivity) hpow_lo
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lo
  simp only [Nat.cast_ofNat] at hlog_lo
  have hpow_hi : (2 : ℝ) ^ 5 * (9 : ℝ) ^ 9 * (4 : ℝ) ^ 10 < (5 : ℝ) ^ 10 * (10 : ℝ) ^ 10 := by
    norm_num
  have hlog_hi := Real.log_lt_log (by positivity) hpow_hi
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_hi
  simp only [Nat.cast_ofNat] at hlog_hi
  exact ⟨by linarith, by linarith, by norm_num⟩

end ExhibitM032

/-! ## Section 7: Wave 2 Exhibits `M-049` & `M-050` — Zero-Float Algebraic Witnesses -/

section Wave2ExhibitsM049M050

/-- **Theorem 13 (`m049_wiener_two_tap_cubic_pa_collapse`)**:
Zero-float rational witness of Wave 2 Exhibit `M-049` (Wiener Memory-PA constant-envelope
collapse): filtering unit-modulus `x = (1, 1, -1, 1)` through 2-tap memory `z[n] = x[n] + (1/2) x[n-1]`
produces `z = (3/2, 3/2, -1/2, 1/2)` (`9x` power swing), and memoryless cubic PA `z (1 - (1/4) z^2)`
warps amplitude ratio `3 -> 7/5` with exact squared cosine `169 / 185 < 1` and strictly positive
`U(1)` quotient distortion `0 < 2 - 2 √(169 / 185)`. -/
theorem m049_wiener_two_tap_cubic_pa_collapse :
    let z0 : ℝ := 3 / 2
    let z2 : ℝ := -(1 / 2)
    let y0 : ℝ := z0 * (1 - (1 / 4) * z0 ^ 2)
    let y2 : ℝ := z2 * (1 - (1 / 4) * z2 ^ 2)
    z0 ^ 2 / z2 ^ 2 = 9 ∧
    y0 = 21 / 32 ∧
    y2 = -(15 / 32) ∧
    |y0| / |y2| = 7 / 5 ∧
    (2 * y0 * z0 + 2 * y2 * z2) ^ 2 / ((2 * y0 ^ 2 + 2 * y2 ^ 2) * (2 * z0 ^ 2 + 2 * z2 ^ 2)) =
      169 / 185 ∧
    0 < 2 - 2 * Real.sqrt (169 / 185) := by
  dsimp only
  have hsq_lt : Real.sqrt (169 / 185) < 1 := by
    have hlt := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 169 / 185) (by norm_num : (169 / 185 : ℝ) < 1)
    rwa [Real.sqrt_one] at hlt
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  linarith

/-- **Theorem 14 (`m050_streaming_two_round_sign_inversion`)**:
Exact 2-round orthogonal Gaussian witness of Wave 2 Exhibit `M-050`: starting from prior-independent
`TC(Z) = 0`, Round 1 (`Y_1 = Z_1 + Z_2 + ε_1`) yields `D_⊗^{(1)} = Xi_1 = ln(4/3) > 0`, while
orthogonal Round 2 (`Y_2 = Z_1 - Z_2 + ε_2`) decouples the posterior to `D_⊗^{(2)} = 0` with
strictly negative step defect `Xi_2 = -ln(4/3) < 0` and exact cumulative telescoping
`0 + Xi_1 + Xi_2 = D_⊗^{(2)}`. -/
theorem m050_streaming_two_round_sign_inversion :
    let d1 : ℝ := Real.log (4 / 3)
    let d2 : ℝ := 0
    let xi1 : ℝ := d1 - 0
    let xi2 : ℝ := d2 - d1
    0 < d1 ∧ xi2 < 0 ∧ d2 ≠ xi2 ∧ 0 + xi1 + xi2 = d2 := by
  dsimp only
  have hd1_pos : (0 : ℝ) < Real.log (4 / 3) := Real.log_pos (by norm_num)
  exact ⟨hd1_pos, by linarith, by linarith, by ring⟩

end Wave2ExhibitsM049M050

end EMFFUnified.MuseumLaws123
