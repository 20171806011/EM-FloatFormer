/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# OC05 / Bridge B-09 Low-Rank LoRA Feasibility Gap (`EMFFUnified/LowRankLoRAGap.lean`)

Cloud-CI-ready Lean 4.36.0 + Mathlib4 formalization aligned 1:1 with GUT-09
(`modules/GUT_09_oc05_lora_rank_feasibility_gap.md`, `board/lemmas/L09_oc05_lora_gap.md`,
`certificates/check_gut09_oc05_lora_gap.py`, and `modules/GUT_09_W2_coupled_depth3_lora_barriers.md`):
1. Exact Barvinok–Pataki arithmetic threshold identity
   `r*(r* + 1) / 2 ≤ m_eff < (r* + 1)(r* + 2) / 2` (`barvinokPatakiRank_spec`) and sharp
   triangular-number phase transitions (`barvinokPatakiRank_tri_transition`).
2. Asymmetric `2 × 2` symmetric-part inertia lemma (`rankOneMat2_symDet_nonpos`) and the
   pure one-sided inequality `r = 1` sharp impossibility witness (`E1 = diag(8, -4)`, `E2`, `E3`,
   `det(sym(Y)) ≥ (5 / 9) c^2 > 0`, zero solver dependence, bypassing DE-04 / M-015).
3. Exact rational convex-hull strict separation witness `(9/10, 1/4, 1/4)` proving
   `conv(S_{2, 1}) ⊊ B_F(1) ∩ B_*(√2)` via explicit supporting hyperplane `diag(9/10, 1/2, 1/2)`.
4. Exact 3-level separation & low-rank breakdown of Theorem 1C (`0 < √2 - 1 < 1`), proved
   algebraically via Lagrange's identity without SVD library dependencies.
5. `θ₀`-anchored Pythagorean rank-doubling escape witness (`ε = 3/10`, `σ₀ = 1`), exact anchored
   phase boundary `ε ≤ σ₀ / 2`, finite-dimensional unanchored shrinkage lower bound
   `‖W₀‖_F - C_cap ≤ ‖W - W₀‖_F`, and the Depth-3 ReLU-mask interlocking counterexample
   defeating naive per-layer Barvinok–Pataki sufficiency.

Zero `sorry`, zero `admit`, zero `native_decide`, zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.LowRankLoRA

open scoped BigOperators

/-! ## Section 1: Exact Barvinok–Pataki Arithmetic Rank Threshold -/

section BarvinokPatakiArithmetic

/-- Triangular number `T(r) = r (r + 1) / 2`, the dimension of symmetric `r × r` matrices `S^r`. -/
def triNum (r : ℕ) : ℕ :=
  r * (r + 1) / 2

/-- Exact asymmetric nuclear-norm Barvinok–Pataki sufficient rank threshold
`r*_nuc(m_eff) = ⌊(√(8 m_eff + 1) - 1) / 2⌋`. -/
def barvinokPatakiRank (mEff : ℕ) : ℕ :=
  (Nat.sqrt (8 * mEff + 1) - 1) / 2

/-- Twice the triangular number equals `r * (r + 1)` identically. -/
lemma two_mul_triNum (r : ℕ) : 2 * triNum r = r * (r + 1) := by
  unfold triNum
  have hmod : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
  rcases hmod with h0 | h1
  · have hev : ∃ k, r = 2 * k := ⟨r / 2, by omega⟩
    rcases hev with ⟨k, rfl⟩
    set t : ℕ := k * (2 * k + 1)
    have hmul : 2 * k * (2 * k + 1) = 2 * t := by dsimp only [t]; ring
    rw [hmul]
    omega
  · have hodd : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
    rcases hodd with ⟨k, rfl⟩
    set t : ℕ := (2 * k + 1) * (k + 1)
    have hmul : (2 * k + 1) * (2 * k + 1 + 1) = 2 * t := by dsimp only [t]; ring
    rw [hmul]
    omega

/-- **Theorem B09-1 Arithmetic Core (`barvinokPatakiRank_spec`)**:
For every effective scalar constraint count `mEff : ℕ`, the Barvinok–Pataki rank threshold
`r* = barvinokPatakiRank mEff` satisfies the exact sandwich
`r*(r* + 1) / 2 ≤ mEff < (r* + 1)(r* + 2) / 2`. -/
theorem barvinokPatakiRank_spec (mEff : ℕ) :
    triNum (barvinokPatakiRank mEff) ≤ mEff ∧
      mEff < triNum (barvinokPatakiRank mEff + 1) := by
  set s : ℕ := Nat.sqrt (8 * mEff + 1)
  set r : ℕ := (s - 1) / 2
  have hs_le : s * s ≤ 8 * mEff + 1 := Nat.sqrt_le (8 * mEff + 1)
  have hs_lt : 8 * mEff + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * mEff + 1)
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hsz : s = 0 := by omega
    rw [hsz] at hs_lt
    omega
  have hr_lo : 2 * r + 1 ≤ s := by omega
  have hr_hi : s + 1 ≤ 2 * r + 3 := by omega
  have hsq_lo : (2 * r + 1) * (2 * r + 1) ≤ s * s := Nat.mul_le_mul hr_lo hr_lo
  have hsq_hi : (s + 1) * (s + 1) ≤ (2 * r + 3) * (2 * r + 3) := Nat.mul_le_mul hr_hi hr_hi
  have hid_lo : (2 * r + 1) * (2 * r + 1) = 4 * (r * (r + 1)) + 1 := by ring
  have hid_hi : (2 * r + 3) * (2 * r + 3) = 4 * ((r + 1) * (r + 2)) + 1 := by ring
  have htri_lo := two_mul_triNum r
  have htri_hi := two_mul_triNum (r + 1)
  change triNum r ≤ mEff ∧ mEff < triNum (r + 1)
  refine ⟨?_, ?_⟩
  · omega
  · have hstep : (r + 1) * (r + 1 + 1) = (r + 1) * (r + 2) := by ring
    omega

/-- Uniqueness characterization of `barvinokPatakiRank`: any `r` satisfying the triangular
sandwich `triNum r ≤ mEff < triNum (r + 1)` equals `barvinokPatakiRank mEff`. -/
theorem barvinokPatakiRank_eq_of_bounds {mEff r : ℕ}
    (hlo : triNum r ≤ mEff) (hhi : mEff < triNum (r + 1)) :
    barvinokPatakiRank mEff = r := by
  have hspec := barvinokPatakiRank_spec mEff
  set rStar : ℕ := barvinokPatakiRank mEff
  have ht_r := two_mul_triNum r
  have ht_r1 := two_mul_triNum (r + 1)
  have ht_s := two_mul_triNum rStar
  have ht_s1 := two_mul_triNum (rStar + 1)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : rStar + 1 ≤ r := hlt
    have hmul : (rStar + 1) * (rStar + 1 + 1) ≤ r * (r + 1) :=
      Nat.mul_le_mul hle (by omega)
    omega
  · have hle : r + 1 ≤ rStar := hgt
    have hmul : (r + 1) * (r + 1 + 1) ≤ rStar * (rStar + 1) :=
      Nat.mul_le_mul hle (by omega)
    omega

/-- **Exact Triangular-Number Phase Transition (`barvinokPatakiRank_tri_transition`)**:
For every `k ≥ 1`, crossing from `triNum k - 1` to `triNum k` jumps the sufficient rank threshold
by exactly `+1`, from `k - 1` to `k`. -/
theorem barvinokPatakiRank_tri_transition (k : ℕ) (hk : 1 ≤ k) :
    barvinokPatakiRank (triNum k - 1) = k - 1 ∧ barvinokPatakiRank (triNum k) = k := by
  rcases k with _ | m
  · omega
  · have htm := two_mul_triNum m
    have htm1 := two_mul_triNum (m + 1)
    have htm2 := two_mul_triNum (m + 1 + 1)
    have hstep1 : 2 * triNum m + 2 * (m + 1) = 2 * triNum (m + 1) := by
      rw [htm, htm1]; ring
    have hstep2 : 2 * triNum (m + 1) + 2 * (m + 1 + 1) = 2 * triNum (m + 1 + 1) := by
      rw [htm1, htm2]; ring
    have hm1_sub : m + 1 - 1 = m := by omega
    rw [hm1_sub]
    refine ⟨?_, ?_⟩
    · apply barvinokPatakiRank_eq_of_bounds
      · omega
      · omega
    · apply barvinokPatakiRank_eq_of_bounds (le_refl _)
      omega

end BarvinokPatakiArithmetic

/-! ## Section 2: `2 × 2` Matrix Algebra, Asymmetric Inertia & Pure-Inequality Sharpness -/

section PureInequalitySharpness

/-- Explicit `2 × 2` real matrix record for transparent algebraic certification. -/
structure Mat2 where
  /-- `(1, 1)` entry. -/
  a11 : ℝ
  /-- `(1, 2)` entry. -/
  a12 : ℝ
  /-- `(2, 1)` entry. -/
  a21 : ℝ
  /-- `(2, 2)` entry. -/
  a22 : ℝ

/-- Frobenius inner product `⟨A, B⟩_F = tr(Aᵀ B)` on `Mat2`. -/
def frobInner2 (A B : Mat2) : ℝ :=
  A.a11 * B.a11 + A.a12 * B.a12 + A.a21 * B.a21 + A.a22 * B.a22

/-- Squared Frobenius norm `‖A‖_F²` on `Mat2`. -/
def frobSq2 (A : Mat2) : ℝ :=
  A.a11 ^ 2 + A.a12 ^ 2 + A.a21 ^ 2 + A.a22 ^ 2

/-- Determinant `det(A) = a11 a22 - a12 a21` on `Mat2`. -/
def det2 (A : Mat2) : ℝ :=
  A.a11 * A.a22 - A.a12 * A.a21

/-- Determinant of the symmetric part `H(Y) = (Y + Yᵀ) / 2` on `Mat2`. -/
noncomputable def symDet2 (Y : Mat2) : ℝ :=
  Y.a11 * Y.a22 - ((Y.a12 + Y.a21) / 2) ^ 2

/-- General rank-`≤ 1` real `2 × 2` matrix `u vᵀ` with `u = (u1, u2)`, `v = (v1, v2)`. -/
def rankOneMat2 (u1 u2 v1 v2 : ℝ) : Mat2 :=
  ⟨u1 * v1, u1 * v2, u2 * v1, u2 * v2⟩

/-- Matrix subtraction `A - B` on `Mat2`. -/
def subMat2 (A B : Mat2) : Mat2 :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

/-- Matrix multiplication `A * B` on `Mat2`. -/
def mulMat2 (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

/-- **Lemma L09.1 (`2 × 2` Asymmetric Inertia Lemma — `rankOneMat2_symDet_nonpos`)**:
For every (possibly asymmetric) rank-`≤ 1` matrix `Y = u vᵀ ∈ ℝ^{2 × 2}`, the determinant of its
symmetric part `H(Y) = (Y + Yᵀ) / 2` equals `-(1 / 4) (u₁ v₂ - u₂ v₁)² ≤ 0`. -/
theorem rankOneMat2_symDet_nonpos (u1 u2 v1 v2 : ℝ) :
    symDet2 (rankOneMat2 u1 u2 v1 v2) = -(1 / 4 : ℝ) * (u1 * v2 - u2 * v1) ^ 2 ∧
      symDet2 (rankOneMat2 u1 u2 v1 v2) ≤ 0 := by
  have hid :
      symDet2 (rankOneMat2 u1 u2 v1 v2) = -(1 / 4 : ℝ) * (u1 * v2 - u2 * v1) ^ 2 := by
    unfold symDet2 rankOneMat2
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  nlinarith [sq_nonneg (u1 * v2 - u2 * v1)]

/-- Pure-integer objective channel `E₁ = diag(8, -4)` of the sharp `(m_obj=1, m_prot=2)` witness. -/
def witnessE1 : Mat2 := ⟨8, 0, 0, -4⟩

/-- Pure-integer protected channel `E₂ = [[-1, 6], [6, 5]]`. -/
def witnessE2 : Mat2 := ⟨-1, 6, 6, 5⟩

/-- Pure-integer protected channel `E₃ = [[-1, -6], [-6, 5]]`. -/
def witnessE3 : Mat2 := ⟨-1, -6, -6, 5⟩

/-- Convex nuclear-norm unit-ball feasible point `X* = (1/2) I₂` (`‖X*‖_* = 1`). -/
noncomputable def halfEye2 : Mat2 := ⟨1 / 2, 0, 0, 1 / 2⟩

/-- **Theorem B09-2 Pure One-Sided Inequality Witness (`pure_ineq_integer_witness_infeasible_rank1`)**:
With zero equalities and zero non-leakage constraints (`m_obj = 1, m_prot = 2`):
1. `X* = (1/2) I₂` (`‖X*‖_* = 1`) achieves strictly positive margin `2` on all three channels;
2. Every `2 × 2` matrix `Y` satisfying `⟨E₁, Y⟩ > 0`, `⟨E₂, Y⟩ ≥ 0`, `⟨E₃, Y⟩ ≥ 0` obeys
   `c = tr(Y) / 2 > 0` and `det(sym(Y)) ≥ (5 / 9) c² > 0`;
3. Consequently, **no** rank-`≤ 1` matrix `u vᵀ` (of arbitrary norm) satisfies the three
   pure one-sided inequalities (algebraic certificate bypassing DE-04 / M-015). -/
theorem pure_ineq_integer_witness_infeasible_rank1 :
    (frobInner2 witnessE1 halfEye2 = 2 ∧
      frobInner2 witnessE2 halfEye2 = 2 ∧
      frobInner2 witnessE3 halfEye2 = 2) ∧
    (∀ Y : Mat2,
      0 < frobInner2 witnessE1 Y →
      0 ≤ frobInner2 witnessE2 Y →
      0 ≤ frobInner2 witnessE3 Y →
      let c : ℝ := (Y.a11 + Y.a22) / 2
      0 < c ∧ (5 / 9 : ℝ) * c ^ 2 ≤ symDet2 Y) ∧
    (∀ u1 u2 v1 v2 : ℝ,
      ¬ (0 < frobInner2 witnessE1 (rankOneMat2 u1 u2 v1 v2) ∧
         0 ≤ frobInner2 witnessE2 (rankOneMat2 u1 u2 v1 v2) ∧
         0 ≤ frobInner2 witnessE3 (rankOneMat2 u1 u2 v1 v2))) := by
  have hconv :
      frobInner2 witnessE1 halfEye2 = 2 ∧
      frobInner2 witnessE2 halfEye2 = 2 ∧
      frobInner2 witnessE3 halfEye2 = 2 := by
    unfold frobInner2 witnessE1 witnessE2 witnessE3 halfEye2
    norm_num
  have halg :
      ∀ Y : Mat2,
        0 < frobInner2 witnessE1 Y →
        0 ≤ frobInner2 witnessE2 Y →
        0 ≤ frobInner2 witnessE3 Y →
        let c : ℝ := (Y.a11 + Y.a22) / 2
        0 < c ∧ (5 / 9 : ℝ) * c ^ 2 ≤ symDet2 Y := by
    intro Y h1 h2 h3
    dsimp only
    set c : ℝ := (Y.a11 + Y.a22) / 2
    set a : ℝ := (Y.a11 - Y.a22) / 2
    set b : ℝ := (Y.a12 + Y.a21) / 2
    have he1 : frobInner2 witnessE1 Y = 4 * c + 12 * a := by
      unfold frobInner2 witnessE1; dsimp only [c, a]; ring
    have he2 : frobInner2 witnessE2 Y = 4 * c - 6 * a + 12 * b := by
      unfold frobInner2 witnessE2; dsimp only [c, a, b]; ring
    have he3 : frobInner2 witnessE3 Y = 4 * c - 6 * a - 12 * b := by
      unfold frobInner2 witnessE3; dsimp only [c, a, b]; ring
    have hdet : symDet2 Y = c ^ 2 - a ^ 2 - b ^ 2 := by
      unfold symDet2; dsimp only [c, a, b]; ring
    have hc_pos : 0 < c := by linarith
    have h23_sum : 0 ≤ 4 * c - 6 * a := by linarith
    have hb_sq : (12 * b) ^ 2 ≤ (4 * c - 6 * a) ^ 2 := by
      have hprod : 0 ≤ (4 * c - 6 * a + 12 * b) * (4 * c - 6 * a - 12 * b) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h2c_5a : 0 < 2 * c + 5 * a := by linarith
    have h2c_3a : 0 ≤ 2 * c - 3 * a := by linarith
    have hquad_pos : 0 ≤ 12 * (2 * c - 3 * a) * (2 * c + 5 * a) :=
      mul_nonneg (mul_nonneg (by norm_num) h2c_3a) h2c_5a.le
    refine ⟨hc_pos, ?_⟩
    rw [hdet]
    nlinarith
  refine ⟨hconv, halg, ?_⟩
  intro u1 u2 v1 v2 ⟨h1, h2, h3⟩
  have ⟨hc_pos, hdet_lo⟩ := halg (rankOneMat2 u1 u2 v1 v2) h1 h2 h3
  have hnonpos := (rankOneMat2_symDet_nonpos u1 u2 v1 v2).2
  nlinarith [sq_pos_of_pos hc_pos]

end PureInequalitySharpness

/-! ## Section 3: Exact Convex-Hull Strict Separation (`r = 2`, `d = 3`) & 3-Level Breakdown -/

section HullAndTheorem1CBreakdown

/-- **Proposition 1.1 Exact Rational Witness (`r_support_hull_strict_separation_witness`)**:
For singular values `(9/10, 1/4, 1/4)` (`r = 2, R_F = 1`):
1. `X ∈ B_F(1) ∩ B_*(√2)` (`‖X‖_F² = 187/200 < 1` and `‖X‖_*² = 49/25 < 2`);
2. Every rank-`≤ 2` unit-Frobenius singular spectrum `(x₁, x₂)` satisfies
   `(9/10) x₁ + (1/2) x₂ ≤ √(53/50)`;
3. Yet `(9/10)(9/10) + (1/2)(1/4) + (1/2)(1/4) = 53/50 > √(53/50)`, certifying by the separating
   hyperplane `Z = diag(9/10, 1/2, 1/2)` that `X ∉ conv(S_{2, 1})`. -/
theorem r_support_hull_strict_separation_witness :
    let s1 : ℝ := 9 / 10
    let s2 : ℝ := 1 / 4
    let s3 : ℝ := 1 / 4
    (s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = 187 / 200 ∧ s1 ^ 2 + s2 ^ 2 + s3 ^ 2 < 1) ∧
    (s1 + s2 + s3 = 7 / 5 ∧ (s1 + s2 + s3) ^ 2 < 2) ∧
    (∀ x1 x2 : ℝ, x1 ^ 2 + x2 ^ 2 ≤ 1 →
      (9 / 10 : ℝ) * x1 + (1 / 2 : ℝ) * x2 ≤ Real.sqrt (53 / 50)) ∧
    (Real.sqrt (53 / 50) < (9 / 10 : ℝ) * s1 + (1 / 2 : ℝ) * s2 + (1 / 2 : ℝ) * s3) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x1 x2 hx
    have hcs : ((9 / 10 : ℝ) * x1 + (1 / 2 : ℝ) * x2) ^ 2 ≤
        ((9 / 10 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2) * (x1 ^ 2 + x2 ^ 2) := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * x1 - (9 / 10 : ℝ) * x2)]
    have hsq : ((9 / 10 : ℝ) * x1 + (1 / 2 : ℝ) * x2) ^ 2 ≤ 53 / 50 := by
      have hcoef : (9 / 10 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 53 / 50 := by norm_num
      rw [hcoef] at hcs
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  · have hrhs : (9 / 10 : ℝ) * (9 / 10) + (1 / 2 : ℝ) * (1 / 4) + (1 / 2 : ℝ) * (1 / 4) =
        53 / 50 := by norm_num
    rw [hrhs]
    have hlt : (53 / 50 : ℝ) < (53 / 50 : ℝ) ^ 2 := by norm_num
    have hsqrt : Real.sqrt (53 / 50) < Real.sqrt ((53 / 50 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by norm_num) hlt
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 53 / 50)] at hsqrt

/-- **Theorem B09-4 Algebraic Core (`low_rank_three_level_separation_witness`)**:
Certifies the strict 3-level separation `0 < √2 - 1 < 1` on `2 × 2` matrices (`J = I₄`,
`b_obj = vec(I₂)`, `R_F = √2`, `r = 1`, `η = L = 0`), proving deterministic Theorem 1C fails
strictly on the non-convex rank-1 Frobenius ball `S_{1, √2}`:
1. For every rank-`≤ 1` matrix `X = u vᵀ`, `‖X - I₂‖_F² ≥ 1` (via Lagrange's identity, zero SVD);
2. For every unit dual singular spectrum `s₁ ≥ s₂ ≥ 0` (`s₁² + s₂² = 1`),
   `s₁ + s₂ - √2 s₁ ≤ √2 - 1` (attained at `s₁ = s₂ = 1 / √2`);
3. Strict 3-level ordering `0 < √2 - 1 < 1`. -/
theorem low_rank_three_level_separation_witness :
    (∀ u1 u2 v1 v2 : ℝ,
      1 ≤ frobSq2 (subMat2 (rankOneMat2 u1 u2 v1 v2) ⟨1, 0, 0, 1⟩)) ∧
    (∀ s1 s2 : ℝ, 0 ≤ s2 → s2 ≤ s1 → s1 ^ 2 + s2 ^ 2 = 1 →
      s1 + s2 - Real.sqrt 2 * s1 ≤ Real.sqrt 2 - 1) ∧
    ((0 : ℝ) < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1) := by
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    have h1 : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_one] at h1
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    have h2 : Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at h2
  refine ⟨?_, ?_, ⟨by linarith, by linarith⟩⟩
  · intro u1 u2 v1 v2
    have hlag :
        frobSq2 (subMat2 (rankOneMat2 u1 u2 v1 v2) ⟨1, 0, 0, 1⟩) =
          (u1 * v1 + u2 * v2 - 1) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 + 1 := by
      unfold frobSq2 subMat2 rankOneMat2
      ring
    rw [hlag]
    nlinarith [sq_nonneg (u1 * v1 + u2 * v2 - 1), sq_nonneg (u1 * v2 - u2 * v1)]
  · intro s1 s2 hs2 hs21 hunit
    have hs1_nonneg : 0 ≤ s1 := le_trans hs2 hs21
    have h2s1_ge1 : 1 ≤ 2 * s1 ^ 2 := by nlinarith
    have hsqrt2_s1_ge1 : 1 ≤ Real.sqrt 2 * s1 := by
      have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2 * s1) ^ 2 := by
        calc
          (1 : ℝ) ^ 2 = 1 := by norm_num
          _ ≤ 2 * s1 ^ 2 := h2s1_ge1
          _ = (Real.sqrt 2) ^ 2 * s1 ^ 2 := by rw [hsqrt2_sq]
          _ = (Real.sqrt 2 * s1) ^ 2 := by ring
      have hnn : 0 ≤ Real.sqrt 2 * s1 := mul_nonneg (Real.sqrt_nonneg 2) hs1_nonneg
      nlinarith
    have hrhs_nn : 0 ≤ (Real.sqrt 2 - 1) * (1 + s1) :=
      mul_nonneg (by linarith) (by linarith)
    have hfac :
        ((Real.sqrt 2 - 1) * (1 + s1)) ^ 2 - s2 ^ 2 =
          (2 * Real.sqrt 2 - 2) * (Real.sqrt 2 * s1 - 1) * (s1 + 1) := by
      have hs2_eq : s2 ^ 2 = 1 - s1 ^ 2 := by linarith
      rw [hs2_eq]
      have hdiff :
          ((Real.sqrt 2 - 1) * (1 + s1)) ^ 2 - (1 - s1 ^ 2) -
            (2 * Real.sqrt 2 - 2) * (Real.sqrt 2 * s1 - 1) * (s1 + 1) =
            ((Real.sqrt 2) ^ 2 - 2) * (1 - s1 ^ 2) := by ring
      rw [hsqrt2_sq] at hdiff
      linarith
    have hdiff_nn : 0 ≤ ((Real.sqrt 2 - 1) * (1 + s1)) ^ 2 - s2 ^ 2 := by
      rw [hfac]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hs2_le : s2 ≤ (Real.sqrt 2 - 1) * (1 + s1) := by nlinarith
    linarith

end HullAndTheorem1CBreakdown

/-! ## Section 4: `θ₀`-Anchored Rank-Doubling Escape, Shrinkage Obstruction & Depth-3 Barrier -/

section AnchoredLoRAAndCoupledBarriers

/-- **Theorem B09-2(1) Cold-Start Impossibility (`cold_start_skew_identity_rank1_impossible`)**:
For every `ε > 0`, the 3-equation system `X₁₁ = ε, X₂₂ = ε, X₁₂ + X₂₁ = 0` admits NO rank-`≤ 1`
solution `u vᵀ ∈ ℝ^{2 × 2}` of any norm. -/
theorem cold_start_skew_identity_rank1_impossible (eps : ℝ) (heps : 0 < eps) :
    ∀ u1 u2 v1 v2 : ℝ,
      let X := rankOneMat2 u1 u2 v1 v2
      ¬ (X.a11 = eps ∧ X.a22 = eps ∧ X.a12 + X.a21 = 0) := by
  intro u1 u2 v1 v2 X ⟨h11, h22, hskew⟩
  have hsym : symDet2 X = eps ^ 2 := by
    unfold symDet2
    rw [h11, h22, hskew]
    ring
  have hnonpos := (rankOneMat2_symDet_nonpos u1 u2 v1 v2).2
  change symDet2 X ≤ 0 at hnonpos
  nlinarith [sq_pos_of_pos heps]

/-- **Theorem B09-5(1) Pythagorean Rank-Doubling Escape (`theta0_anchored_pythagorean_escape`)**:
Anchoring at the rank-1 matrix `W₀ = e₁ e₂ᵀ` (`σ₀ = 1`) enables an exact rank-1 anchored edit
`W = B A` (`det W = 0`) whose increment `ΔW = W - W₀` has **exact rank 2 (`det ΔW = 1/10 ≠ 0`)**
and solves the cold-start-impossible 3-equation system at `ε = 3/10`. -/
theorem theta0_anchored_pythagorean_escape :
    let W0 : Mat2 := ⟨0, 1, 0, 0⟩
    let W : Mat2 := rankOneMat2 3 1 (1 / 10) (3 / 10)
    let dW : Mat2 := subMat2 W W0
    det2 W = 0 ∧
    dW.a11 = 3 / 10 ∧
    dW.a22 = 3 / 10 ∧
    dW.a12 + dW.a21 = 0 ∧
    det2 dW = 1 / 10 ∧
    det2 dW ≠ 0 := by
  dsimp only
  unfold det2 subMat2 rankOneMat2
  norm_num

/-- **Exact Anchored Singular-Value Phase Boundary (`theta0_anchored_phase_boundary_iff`)**:
For `W₀ = σ₀ e₁ e₂ᵀ` (`σ₀ > 0`) and `ε > 0`, a rank-1 anchored completion
`W = [[ε, σ₀ + c], [-c, ε]]` (`det W = 0`) solving the skew-identity system exists
**if and only if** `ε ≤ σ₀ / 2`. -/
theorem theta0_anchored_phase_boundary_iff (sigma0 eps : ℝ) (hsig : 0 < sigma0) (heps : 0 < eps) :
    (∃ c : ℝ, det2 ⟨eps, sigma0 + c, -c, eps⟩ = 0) ↔ eps ≤ sigma0 / 2 := by
  constructor
  · rintro ⟨c, hc⟩
    unfold det2 at hc
    have hring :
        (c + sigma0 / 2) ^ 2 + eps ^ 2 - (sigma0 / 2) ^ 2 =
          eps * eps - (sigma0 + c) * (-c) := by ring
    have hsq : (c + sigma0 / 2) ^ 2 + eps ^ 2 = (sigma0 / 2) ^ 2 := by linarith
    have hle : eps ^ 2 ≤ (sigma0 / 2) ^ 2 := by nlinarith [sq_nonneg (c + sigma0 / 2)]
    nlinarith
  · intro hle
    have hdisc : 0 ≤ (sigma0 / 2) ^ 2 - eps ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt ((sigma0 / 2) ^ 2 - eps ^ 2)
    refine ⟨-(sigma0 / 2) + s, ?_⟩
    unfold det2
    have hsq : s ^ 2 = (sigma0 / 2) ^ 2 - eps ^ 2 := Real.sq_sqrt hdisc
    have hring2 :
        eps * eps - (sigma0 + (-(sigma0 / 2) + s)) * -(-(sigma0 / 2) + s) =
          eps ^ 2 - (sigma0 / 2) ^ 2 + s ^ 2 := by ring
    linarith

/-- Squared Euclidean norm on finite vectors `Fin n → ℝ` (for general `d₁ × d₂` flattened weights). -/
def vecSq {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Euclidean inner product on `Fin n → ℝ`. -/
def vecInner {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Euclidean norm `‖x‖₂ = √(∑ i, (x i)²)` on `Fin n → ℝ`. -/
noncomputable def vecNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecSq x)

lemma vecSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vecSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma vecInner_le_mul_norm {n : ℕ} (x y : Fin n → ℝ) :
    vecInner x y ≤ vecNorm x * vecNorm y := by
  have hcs : (vecInner x y) ^ 2 ≤ vecSq x * vecSq y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hx : 0 ≤ vecSq x := vecSq_nonneg x
  have hy : 0 ≤ vecSq y := vecSq_nonneg y
  have hsq : (vecInner x y) ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
    calc
      (vecInner x y) ^ 2 ≤ vecSq x * vecSq y := hcs
      _ = (Real.sqrt (vecSq x)) ^ 2 * (Real.sqrt (vecSq y)) ^ 2 := by
        rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
      _ = (vecNorm x * vecNorm y) ^ 2 := by unfold vecNorm; ring
  have hrhs : 0 ≤ vecNorm x * vecNorm y :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- **Theorem B09-5(3) Unanchored Shrinkage Obstruction (`unanchored_shrinkage_lower_bound`)**:
If pretrained anchor weights `w0` satisfy `‖w0‖ > cCap` and an unanchored trust region enforces
`‖w‖ ≤ cCap`, then the incremental edit `dw := w - w0` MUST satisfy both:
1. Forced drift lower bound `‖w0‖ - cCap ≤ ‖dw‖`;
2. Forced anti-aligned contraction `‖w0‖ * (‖w0‖ - cCap) ≤ ⟨dw, -w0⟩`. -/
theorem unanchored_shrinkage_lower_bound {n : ℕ} (w0 w : Fin n → ℝ) (cCap : ℝ)
    (hcap : vecNorm w ≤ cCap) :
    let dw : Fin n → ℝ := fun i => w i - w0 i
    vecNorm w0 - cCap ≤ vecNorm dw ∧
    vecNorm w0 * (vecNorm w0 - cCap) ≤ vecInner dw (fun i => -w0 i) := by
  dsimp only
  set dw : Fin n → ℝ := fun i => w i - w0 i
  have hnn0 : 0 ≤ vecNorm w0 := Real.sqrt_nonneg _
  have hnnd : 0 ≤ vecNorm dw := Real.sqrt_nonneg _
  have hnnw : 0 ≤ vecNorm w := Real.sqrt_nonneg _
  have hinner_id : vecInner dw (fun i => -w0 i) = vecSq w0 - vecInner w w0 := by
    unfold vecInner vecSq
    calc
      ∑ i : Fin n, (w i - w0 i) * (-w0 i)
          = ∑ i : Fin n, ((w0 i) ^ 2 - w i * w0 i) := by
            exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = (∑ i : Fin n, (w0 i) ^ 2) - ∑ i : Fin n, w i * w0 i :=
            Finset.sum_sub_distrib (fun i => (w0 i) ^ 2) (fun i => w i * w0 i)
  have hcs_w : vecInner w w0 ≤ vecNorm w * vecNorm w0 := vecInner_le_mul_norm w w0
  have hsq0 : vecSq w0 = vecNorm w0 * vecNorm w0 := by
    unfold vecNorm
    exact (Real.mul_self_sqrt (vecSq_nonneg w0)).symm
  have hanti : vecNorm w0 * (vecNorm w0 - cCap) ≤ vecInner dw (fun i => -w0 i) := by
    rw [hinner_id, hsq0]
    have hmul : vecNorm w * vecNorm w0 ≤ cCap * vecNorm w0 :=
      mul_le_mul_of_nonneg_right hcap hnn0
    have hexp :
        vecNorm w0 * (vecNorm w0 - cCap) = vecNorm w0 * vecNorm w0 - cCap * vecNorm w0 := by
      ring
    linarith
  have htri : vecNorm w0 ≤ vecNorm w + vecNorm dw := by
    have hsum_sq : vecSq w0 = vecSq w + vecSq dw + 2 * vecInner w (fun i => -dw i) := by
      unfold vecSq vecInner
      calc
        ∑ i : Fin n, (w0 i) ^ 2
            = ∑ i : Fin n, (((w i) ^ 2 + (w i - w0 i) ^ 2) + 2 * (w i * -(w i - w0 i))) := by
              exact Finset.sum_congr rfl (fun i _ => by ring)
        _ = (∑ i : Fin n, ((w i) ^ 2 + (w i - w0 i) ^ 2)) +
              ∑ i : Fin n, 2 * (w i * -(w i - w0 i)) := Finset.sum_add_distrib
        _ = ((∑ i : Fin n, (w i) ^ 2) + ∑ i : Fin n, (w i - w0 i) ^ 2) +
              2 * ∑ i : Fin n, w i * -(w i - w0 i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcs_wd : vecInner w (fun i => -dw i) ≤ vecNorm w * vecNorm (fun i => -dw i) :=
      vecInner_le_mul_norm w (fun i => -dw i)
    have hneg_norm : vecNorm (fun i => -dw i) = vecNorm dw := by
      unfold vecNorm vecSq
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hneg_norm] at hcs_wd
    have hsq_le : (vecNorm w0) ^ 2 ≤ (vecNorm w + vecNorm dw) ^ 2 := by
      have hw_sq : vecSq w = (vecNorm w) ^ 2 := (Real.sq_sqrt (vecSq_nonneg w)).symm
      have hd_sq : vecSq dw = (vecNorm dw) ^ 2 := (Real.sq_sqrt (vecSq_nonneg dw)).symm
      have h0_sq : vecSq w0 = (vecNorm w0) ^ 2 := (Real.sq_sqrt (vecSq_nonneg w0)).symm
      nlinarith
    nlinarith
  exact ⟨by linarith, hanti⟩

/-- Matrix addition `A + B` on `Mat2`. -/
def addMat2 (A B : Mat2) : Mat2 :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

/-- Identity matrix `I₂` on `Mat2`. -/
def eye2 : Mat2 :=
  ⟨1, 0, 0, 1⟩

/-- ReLU activation mask `D₂ = diag(1, 0)` on `Mat2`. -/
def maskD2 : Mat2 :=
  ⟨1, 0, 0, 0⟩

/-- Coupled 2-layer end-to-end weight increment
`ΔM(dW1, dW2; D) = (I₂ + dW2) D (I₂ + dW1) - D` on `Mat2`. -/
def coupledDeltaM (dW1 dW2 D : Mat2) : Mat2 :=
  subMat2 (mulMat2 (mulMat2 (addMat2 eye2 dW2) D) (addMat2 eye2 dW1)) D

/-- **Wave 2 Theorem W2-3 (`depth3_relu_mask_interlocking_rank1_impossible`)**:
Exact Depth-3 coupled ReLU-LoRA counterexample proving naive per-layer Barvinok–Pataki sufficiency
(`r₁ + r₂ = 2 = r*_nuc(5)`, `2` local constraints per layer) FAILS under cross-layer ReLU-mask
interlocking (`D₁ = I₂`, `D₂ = diag(1, 0)`):
1. Full-rank nuclear-unit-ball edits `dW1 = diag(-1/2, 1/2)`, `dW2 = diag(1, 0)` achieve exact zero
   protected drift `ΔM(dW1, dW2; D₂) = 0`, exact inner-layer target `dW1₁₁ = -1/2`, and full-mask
   coupled gain `ΔM(dW1, dW2; I₂)₂₂ = 1/2`;
2. Every per-layer rank-`≤ 1` pair `(dW1, dW2)` (`det2 dW1 = 0 ∧ det2 dW2 = 0`) satisfying the
   protected `D₂`-mask zero-drift condition `ΔM(dW1, dW2; D₂) = 0` and `dW1₁₁ = -1/2` is
   algebraically forced to have `dW1₂₂ = 0` and `dW2₂₂ = 0`, collapsing the full-mask channel-2
   coupled gain `ΔM(dW1, dW2; I₂)₂₂` identically to `0 < 1/2`. -/
theorem depth3_relu_mask_interlocking_rank1_impossible :
    (let dW1 : Mat2 := ⟨-1 / 2, 0, 0, 1 / 2⟩
     let dW2 : Mat2 := ⟨1, 0, 0, 0⟩
     let mProt := coupledDeltaM dW1 dW2 maskD2
     let mFull := coupledDeltaM dW1 dW2 eye2
     mProt.a11 = 0 ∧ mProt.a12 = 0 ∧ mProt.a21 = 0 ∧ mProt.a22 = 0 ∧
     dW1.a11 = -1 / 2 ∧
     mFull.a22 = 1 / 2) ∧
    (∀ dW1 dW2 : Mat2,
      det2 dW1 = 0 →
      det2 dW2 = 0 →
      let mProt := coupledDeltaM dW1 dW2 maskD2
      mProt.a11 = 0 → mProt.a12 = 0 → mProt.a21 = 0 →
      dW1.a11 = -1 / 2 →
      (coupledDeltaM dW1 dW2 eye2).a22 = 0) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    unfold coupledDeltaM subMat2 mulMat2 addMat2 eye2 maskD2
    norm_num
  · intro dW1 dW2 hdet1 hdet2 mProt hp11 hp12 hp21 ha11
    have hp11_eq : mProt.a11 = (1 + dW2.a11) * (1 + dW1.a11) - 1 := by
      dsimp only [mProt, coupledDeltaM, subMat2, mulMat2, addMat2, eye2, maskD2]
      ring
    have hp12_eq : mProt.a12 = (1 + dW2.a11) * dW1.a12 := by
      dsimp only [mProt, coupledDeltaM, subMat2, mulMat2, addMat2, eye2, maskD2]
      ring
    have hp21_eq : mProt.a21 = dW2.a21 * (1 + dW1.a11) := by
      dsimp only [mProt, coupledDeltaM, subMat2, mulMat2, addMat2, eye2, maskD2]
      ring
    have hdet1_eq : det2 dW1 = dW1.a11 * dW1.a22 - dW1.a12 * dW1.a21 := rfl
    have hdet2_eq : det2 dW2 = dW2.a11 * dW2.a22 - dW2.a12 * dW2.a21 := rfl
    have hb11 : dW2.a11 = 1 := by
      have h1 : (1 + dW2.a11) * (1 + (-1 / 2 : ℝ)) - 1 = (dW2.a11 - 1) / 2 := by ring
      rw [hp11_eq, ha11] at hp11
      linarith
    have ha12 : dW1.a12 = 0 := by
      have h2 : (1 + (1 : ℝ)) * dW1.a12 = 2 * dW1.a12 := by ring
      rw [hp12_eq, hb11] at hp12
      linarith
    have hb21 : dW2.a21 = 0 := by
      have h3 : dW2.a21 * (1 + (-1 / 2 : ℝ)) = dW2.a21 / 2 := by ring
      rw [hp21_eq, ha11] at hp21
      linarith
    have ha22 : dW1.a22 = 0 := by
      have h4 : (-1 / 2 : ℝ) * dW1.a22 - 0 * dW1.a21 = -(dW1.a22 / 2) := by ring
      rw [hdet1_eq, ha11, ha12] at hdet1
      linarith
    have hb22 : dW2.a22 = 0 := by
      have h5 : (1 : ℝ) * dW2.a22 - dW2.a12 * 0 = dW2.a22 := by ring
      rw [hdet2_eq, hb11, hb21] at hdet2
      linarith
    dsimp only [coupledDeltaM, subMat2, mulMat2, addMat2, eye2]
    rw [ha12, hb21, ha22, hb22]
    ring

/-- **Museum Exhibit `M-035B` (`m035b_bp_frobenius_ball_ejection`)**:
Even at `m_eff = 2`, `r = 1 = barvinokPatakiRank 2`, nuclear-norm facial rank reduction can eject
solutions outside the Frobenius trust ball `B_F(R_F)`: for `X₁₁ = 1/2, X₂₂ = 1/2` and `R_F = 3/4`,
full-rank `X₀ = (1/2) I₂` satisfies `‖X₀‖_F² = 1/2 < 9/16 = R_F²`, whereas EVERY rank-`≤ 1`
matrix `u vᵀ` satisfying `u₁ v₁ = 1/2` and `u₂ v₂ = 1/2` satisfies `‖u vᵀ‖_F² ≥ 1 > 9/16`. -/
theorem m035b_bp_frobenius_ball_ejection :
    (barvinokPatakiRank 2 = 1) ∧
    (frobSq2 halfEye2 = 1 / 2 ∧ frobSq2 halfEye2 < (3 / 4 : ℝ) ^ 2) ∧
    (∀ u1 u2 v1 v2 : ℝ,
      let X := rankOneMat2 u1 u2 v1 v2
      X.a11 = 1 / 2 → X.a22 = 1 / 2 →
      (3 / 4 : ℝ) ^ 2 < frobSq2 X ∧ 1 ≤ frobSq2 X) := by
  refine ⟨?_, ?_, ?_⟩
  · apply barvinokPatakiRank_eq_of_bounds
    · unfold triNum; omega
    · unfold triNum; omega
  · unfold frobSq2 halfEye2
    norm_num
  · intro u1 u2 v1 v2 X h11 h22
    have hlag :
        frobSq2 X = (X.a11 + X.a22) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 := by
      dsimp only [X]
      unfold frobSq2 rankOneMat2
      ring
    rw [h11, h22] at hlag
    have hge1 : 1 ≤ frobSq2 X := by
      rw [hlag]
      nlinarith [sq_nonneg (u1 * v2 - u2 * v1)]
    exact ⟨by linarith, hge1⟩

end AnchoredLoRAAndCoupledBarriers

end EMFFUnified.LowRankLoRA
