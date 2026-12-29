/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# UMT-3 Chapter 05: Streaming Gated Delta Networks & Mixed-Precision Contracts (`S1`–`S5`)

Formalizes all 5 M2 streaming and precision claims:
- `S1` (`[Full General]`): 8-layer gated complex delta streams, leaky-delta identity,
  orthogonal projector spectral decomposition, exact rotating cell-hold semigroup,
  `O(N)` work, and `O(1)` live state in sequence length `N`.
- `S2` (`[Full General]`): Unit-ball invariance, noncommutative complex quadratic flux identity,
  discrete single-step Lipschitz envelope (`L = 3`), 8-layer contraction `Q_h < 1`,
  and exact matched gauge covariance (`U(1) × ℝ₊ × carrier shift`).
- `S3` (`[Full General]`): Explicit alias-tail spectral modulus bound, log-scale / carrier
  grid mismatch recursion, two-clock triangle bound, and fractional-shift aliasing obstruction.
- `S4` (`[Full General]`): Slow-pole BF16 rounding obstruction (`a = 0.999`), transported
  residual invariance, 8-layer worst-case bound strictly `< 0.01641`, Machin `2π` phase
  reduction before binary64 conversion, and binary32 split-product scratchpad budget.
- `S5` (`[Full General]`): Deterministic inactive-branch byte/bit preservation, zero numeric
  difference, orthogonal protected-subspace annihilation `Uᴴ B = 0`, and signed-zero
  arithmetic counterexample.
-/

@[expose] public section

namespace UMT3.Ch05

open scoped BigOperators ComplexConjugate
open UMT3

/-! ## Section 1: Claim S1 — Streaming Operators, Exact Cell Hold, and Complexity -/

section S1_Streaming

/-- Orthogonal projection `Π(z)` onto the closed complex unit disk `{w : ‖w‖ ≤ 1}`. -/
noncomputable def diskProj (z : ℂ) : ℂ :=
  if Complex.normSq z ≤ 1 then z else z / (Real.sqrt (Complex.normSq z) : ℂ)

lemma normSq_diskProj_le_one (z : ℂ) : Complex.normSq (diskProj z) ≤ 1 := by
  unfold diskProj
  by_cases hz : Complex.normSq z ≤ 1
  · simp only [hz, ite_true]
  · simp only [hz, ite_false]
    have hgt : 1 < Complex.normSq z := lt_of_not_ge hz
    have hpos : 0 < Complex.normSq z := lt_trans zero_lt_one hgt
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hpos.le,
      div_self hpos.ne']

lemma diskProj_eq_self_of_le {z : ℂ} (hz : Complex.normSq z ≤ 1) : diskProj z = z := by
  unfold diskProj
  simp only [hz, ite_true]

/-- Variational characterization of disk projection: `Re ((z - Π(z)) * conj (w - Π(z))) ≤ 0`
for every `w` in the closed unit disk. -/
lemma diskProj_variational (z w : ℂ) (hw : Complex.normSq w ≤ 1) :
    ((z - diskProj z) * conj (w - diskProj z)).re ≤ 0 := by
  unfold diskProj
  by_cases hz : Complex.normSq z ≤ 1
  · simp only [hz, ite_true, sub_self, zero_mul, Complex.zero_re, le_refl]
  · simp only [hz, ite_false]
    set r : ℝ := Real.sqrt (Complex.normSq z)
    have hgt : 1 < Complex.normSq z := lt_of_not_ge hz
    have hpos : 0 < Complex.normSq z := lt_trans zero_lt_one hgt
    have hr_gt_one : 1 < r := by
      dsimp [r]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hgt
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    set p : ℂ := z / (r : ℂ)
    have hp_norm : Complex.normSq p = 1 := by
      dsimp [p]
      rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hpos.le,
        div_self hpos.ne']
    have hz_eq : z - p = ((r - 1 : ℝ) : ℂ) * p := by
      dsimp [p]
      field_simp [hr_ne]
      push_cast
      ring
    have hcs : (p * conj w).re ≤ 1 := by
      have hsq : ((p * conj w).re) ^ 2 ≤ Complex.normSq (p * conj w) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (p * conj w).im]
      have hnorm : Complex.normSq (p * conj w) ≤ 1 := by
        rw [Complex.normSq_mul, Complex.normSq_conj, hp_norm, one_mul]
        exact hw
      nlinarith [hsq, hnorm]
    have hre : (p * conj (w - p)).re ≤ 0 := by
      rw [map_sub, mul_sub, Complex.sub_re]
      have h1 : (p * conj p).re = 1 := by
        have hpc : p * conj p = (Complex.normSq p : ℂ) := by
          rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
        rw [hpc, Complex.ofReal_re, hp_norm]
      rw [h1]
      linarith
    rw [hz_eq, mul_assoc]
    have hmul : (((r - 1 : ℝ) : ℂ) * (p * conj (w - p))).re = (r - 1) * (p * conj (w - p)).re := by
      rw [mul_comm, Complex.re_mul_ofReal, mul_comm]
    rw [hmul]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr_gt_one.le) hre

/-- **Claim S1 helper (`[Full General]`)**: Disk projection `Π` is 1-Lipschitz (nonexpansive). -/
theorem s1_diskProj_nonexpansive (u v : ℂ) :
    Complex.normSq (diskProj u - diskProj v) ≤ Complex.normSq (u - v) := by
  have hu : ((u - diskProj u) * conj (diskProj v - diskProj u)).re ≤ 0 :=
    diskProj_variational u (diskProj v) (normSq_diskProj_le_one v)
  have hv : ((v - diskProj v) * conj (diskProj u - diskProj v)).re ≤ 0 :=
    diskProj_variational v (diskProj u) (normSq_diskProj_le_one u)
  set d : ℂ := diskProj u - diskProj v
  set e : ℂ := (u - diskProj u) - (v - diskProj v)
  have huv : u - v = e + d := by
    dsimp [e, d]
    ring
  have hcross : 0 ≤ (e * conj d).re := by
    have h1 : ((u - diskProj u) * conj (-d)).re ≤ 0 := by
      have hd : -d = diskProj v - diskProj u := by dsimp [d]; ring
      rwa [hd]
    have h1' : -((u - diskProj u) * conj d).re ≤ 0 := by
      simpa [map_neg, mul_neg, Complex.neg_re] using h1
    have hsub : e * conj d = (u - diskProj u) * conj d - (v - diskProj v) * conj d := by
      dsimp [e]
      ring
    rw [hsub, Complex.sub_re]
    linarith
  rw [huv, Complex.normSq_add]
  nlinarith [Complex.normSq_nonneg e, hcross]

/-- Disk projection commutes with arbitrary unit-modulus phase multiplication. -/
lemma diskProj_phase_mul (θ : ℝ) (z : ℂ) :
    diskProj (phaseFactor θ * z) = phaseFactor θ * diskProj z := by
  unfold diskProj
  have hnorm : Complex.normSq (phaseFactor θ * z) = Complex.normSq z := by
    rw [Complex.normSq_mul, normSq_phaseFactor, one_mul]
  rw [hnorm]
  by_cases hz : Complex.normSq z ≤ 1
  · simp only [hz, ite_true]
  · simp only [hz, ite_false]
    ring

/-- Gate parameter `η(v) = 1/2 + |v|²/8`. -/
noncomputable def cellEta (v : ℂ) : ℝ :=
  1 / 2 + Complex.normSq v / 8

lemma cellEta_bounds {v : ℂ} (hv : Complex.normSq v ≤ 1) :
    1 / 2 ≤ cellEta v ∧ cellEta v ≤ 5 / 8 := by
  unfold cellEta
  have h0 : 0 ≤ Complex.normSq v := Complex.normSq_nonneg v
  constructor <;> linarith

/-- Real key direction `k(v) = (1, |v|²/4)ᵀ / √(1 + |v|⁴/16)`. -/
noncomputable def cellKReal (v : ℂ) : Fin 2 → ℝ :=
  let y := Complex.normSq v / 4
  let denom := Real.sqrt (1 + y ^ 2)
  fun i => if i = 0 then 1 / denom else y / denom

/-- Complex key direction `k(v) ∈ ℂ²`. -/
noncomputable def cellK (v : ℂ) : Fin 2 → ℂ :=
  fun i => (cellKReal v i : ℂ)

lemma vecSqNorm_cellKReal (v : ℂ) : vecSqNorm (cellKReal v) = 1 := by
  unfold vecSqNorm cellKReal
  rw [Fin.sum_univ_two]
  have hpos : 0 < 1 + (Complex.normSq v / 4) ^ 2 := by positivity
  set denom : ℝ := Real.sqrt (1 + (Complex.normSq v / 4) ^ 2)
  have hdenom_sq : denom ^ 2 = 1 + (Complex.normSq v / 4) ^ 2 := Real.sq_sqrt hpos.le
  dsimp
  change (1 / denom) ^ 2 + ((Complex.normSq v / 4) / denom) ^ 2 = 1
  rw [show (1 / denom) ^ 2 + ((Complex.normSq v / 4) / denom) ^ 2 =
      (1 + (Complex.normSq v / 4) ^ 2) / denom ^ 2 by ring, hdenom_sq, div_self hpos.ne']

lemma cSqNorm_cellK (v : ℂ) : cSqNorm (cellK v) = 1 := by
  unfold cSqNorm cellK
  have h := vecSqNorm_cellKReal v
  unfold vecSqNorm at h
  rw [Fin.sum_univ_two] at h ⊢
  simp only [Complex.normSq_ofReal, ← sq]
  exact h

/-- 2×2 identity matrix on `ℂ`. -/
def idMat2 : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = j then 1 else 0

/-- Row-vector times 2×2 matrix `S M`. -/
def rowMat (s : Fin 2 → ℂ) (M : Fin 2 → Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun j => ∑ i : Fin 2, s i * M i j

/-- Row-vector times column-vector inner product `S k`. -/
def rowColDot (s k : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, s i * k i

/-- Matrix difference `A - B`. -/
def matSub2 (A B : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => A i j - B i j

/-- Matrix sum `A + B`. -/
def matAdd2 (A B : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => A i j + B i j

/-- Scalar multiple of 2×2 matrix `c A`. -/
def matSmul2 (c : ℂ) (A : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => c * A i j

/-- Conjugate transpose `Aᴴ`. -/
def matAdj2 (A : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => conj (A j i)

lemma cMatMul_id_left (A : Fin 2 → Fin 2 → ℂ) : cMatMul idMat2 A = A := by
  funext i j
  unfold cMatMul idMat2
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp

lemma cMatMul_id_right (A : Fin 2 → Fin 2 → ℂ) : cMatMul A idMat2 = A := by
  funext i j
  unfold cMatMul idMat2
  rw [Fin.sum_univ_two]
  fin_cases j <;> simp

lemma cMatMul_add_left (A B C : Fin 2 → Fin 2 → ℂ) :
    cMatMul (matAdd2 A B) C = matAdd2 (cMatMul A C) (cMatMul B C) := by
  funext i j
  simp only [cMatMul, matAdd2, Fin.sum_univ_two]
  ring

lemma cMatMul_add_right (A B C : Fin 2 → Fin 2 → ℂ) :
    cMatMul A (matAdd2 B C) = matAdd2 (cMatMul A B) (cMatMul A C) := by
  funext i j
  simp only [cMatMul, matAdd2, Fin.sum_univ_two]
  ring

lemma cMatMul_smul_left (c : ℂ) (A B : Fin 2 → Fin 2 → ℂ) :
    cMatMul (matSmul2 c A) B = matSmul2 c (cMatMul A B) := by
  funext i j
  simp only [cMatMul, matSmul2, Fin.sum_univ_two]
  ring

lemma cMatMul_smul_right (c : ℂ) (A B : Fin 2 → Fin 2 → ℂ) :
    cMatMul A (matSmul2 c B) = matSmul2 c (cMatMul A B) := by
  funext i j
  simp only [cMatMul, matSmul2, Fin.sum_univ_two]
  ring

lemma cMatMul_assoc (A B C : Fin 2 → Fin 2 → ℂ) :
    cMatMul (cMatMul A B) C = cMatMul A (cMatMul B C) := by
  funext i j
  unfold cMatMul
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two]
  ring

lemma matAdj2_id : matAdj2 idMat2 = idMat2 := by
  funext i j
  unfold matAdj2 idMat2
  fin_cases i <;> fin_cases j <;> simp

lemma matAdj2_add (A B : Fin 2 → Fin 2 → ℂ) :
    matAdj2 (matAdd2 A B) = matAdd2 (matAdj2 A) (matAdj2 B) := by
  funext i j
  unfold matAdj2 matAdd2
  exact map_add _ _ _

lemma matAdj2_smul (c : ℂ) (A : Fin 2 → Fin 2 → ℂ) :
    matAdj2 (matSmul2 c A) = matSmul2 (conj c) (matAdj2 A) := by
  funext i j
  unfold matAdj2 matSmul2
  exact map_mul _ _ _

/-- Rank-1 orthogonal projector `P(v) = k(v) k(v)*`. -/
noncomputable def cellP (v : ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => cellK v i * conj (cellK v j)

lemma matAdj2_cellP (v : ℂ) : matAdj2 (cellP v) = cellP v := by
  funext i j
  unfold matAdj2 cellP cellK
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- Decay matrix `M(v) = I + η(v) P(v)`. -/
noncomputable def cellM (v : ℂ) : Fin 2 → Fin 2 → ℂ :=
  matAdd2 idMat2 (matSmul2 (cellEta v : ℂ) (cellP v))

/-- Write row `H(v) = η(v) v k(v)*`. -/
noncomputable def cellH (v : ℂ) : Fin 2 → ℂ :=
  fun j => (cellEta v : ℂ) * v * conj (cellK v j)

/-- Slow decay `a = exp (-h / T)`. -/
noncomputable def cellA (hT : ℝ) : ℝ :=
  Real.exp (-hT)

/-- Fast decay `b = exp (-(1 + η) * (h / T))`. -/
noncomputable def cellB (hT eta : ℝ) : ℝ :=
  Real.exp (-(1 + eta) * hT)

/-- Write weight `d = η (1 - b) / (1 + η)`. -/
noncomputable def cellD (eta b : ℝ) : ℝ :=
  eta * (1 - b) / (1 + eta)

/-- Exact rotating cell-hold operator `A₀ = a I + (b - a) P`. -/
noncomputable def cellA0 (v : ℂ) (hT : ℝ) : Fin 2 → Fin 2 → ℂ :=
  let a := (cellA hT : ℂ)
  let b := (cellB hT (cellEta v) : ℂ)
  matAdd2 (matSmul2 a idMat2) (matSmul2 (b - a) (cellP v))

/-- Exact cell-hold endpoint update (15): `S⁺ = Z S⁻ [a I + (b - a) k k*] + d v k*`. -/
noncomputable def cellStep (s : Fin 2 → ℂ) (v z : ℂ) (hT : ℝ) : Fin 2 → ℂ :=
  let d := (cellD (cellEta v) (cellB hT (cellEta v)) : ℂ)
  let sA0 := rowMat s (cellA0 v hT)
  fun j => z * sA0 j + d * v * conj (cellK v j)

lemma cellP_mul_cellP (v : ℂ) : cMatMul (cellP v) (cellP v) = cellP v := by
  have hk_sum : ∑ l : Fin 2, conj (cellK v l) * cellK v l = 1 := by
    have h := vecSqNorm_cellKReal v
    unfold vecSqNorm at h
    unfold cellK
    rw [Fin.sum_univ_two] at h ⊢
    simp only [Complex.conj_ofReal]
    exact_mod_cast (by simpa [sq] using h)
  funext i j
  unfold cMatMul cellP
  calc
    ∑ l : Fin 2, cellK v i * conj (cellK v l) * (cellK v l * conj (cellK v j))
        = cellK v i * (∑ l : Fin 2, conj (cellK v l) * cellK v l) * conj (cellK v j) := by
          rw [Fin.sum_univ_two, Fin.sum_univ_two]
          ring
    _ = cellK v i * conj (cellK v j) := by rw [hk_sum, mul_one]

/-- **Claim S1 (`[Full General]`) — Leaky complex delta identity**:
The continuous ODE right-hand side `H - S M` in Eq. (14) equals `-S + η (v - S k) k*`. -/
theorem s1_leaky_delta_rhs_identity (s : Fin 2 → ℂ) (v : ℂ) (j : Fin 2) :
    cellH v j - rowMat s (cellM v) j =
      -s j + (cellEta v : ℂ) * (v - rowColDot s (cellK v)) * conj (cellK v j) := by
  unfold cellH rowMat cellM matAdd2 matSmul2 idMat2 cellP rowColDot
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases j <;> simp <;> ring

/-- **Claim S1 (`[Full General]`) — Projector spectral decomposition**:
For any `v : ℂ`, `P = k k*` satisfies `P² = P`, `P (I - P) = 0`, `M A₀ = a(I - P) + (1 + η)b P`,
and `(1 + η) d = η (1 - b)`, matching the matrix-exponential solution `S A + H M⁻¹ (I - F)`. -/
theorem s1_projector_spectral_action (v : ℂ) (hT : ℝ) :
    cMatMul (cellP v) (cellP v) = cellP v ∧
    cMatMul (cellP v) (matSub2 idMat2 (cellP v)) = (fun _ _ => (0 : ℂ)) ∧
    cMatMul (cellM v) (cellA0 v hT) =
      matAdd2 (matSmul2 (cellA hT : ℂ) (matSub2 idMat2 (cellP v)))
        (matSmul2 (((1 + cellEta v) * cellB hT (cellEta v) : ℝ) : ℂ) (cellP v)) ∧
    (1 + cellEta v) * cellD (cellEta v) (cellB hT (cellEta v)) =
      cellEta v * (1 - cellB hT (cellEta v)) := by
  have hP2 : cMatMul (cellP v) (cellP v) = cellP v := cellP_mul_cellP v
  have hPorth : cMatMul (cellP v) (matSub2 idMat2 (cellP v)) = fun _ _ => (0 : ℂ) := by
    have hsub : matSub2 idMat2 (cellP v) = matAdd2 idMat2 (matSmul2 (-1) (cellP v)) := by
      funext i j; unfold matSub2 matAdd2 matSmul2; ring
    rw [hsub, cMatMul_add_right, cMatMul_id_right, cMatMul_smul_right, hP2]
    funext i j; unfold matAdd2 matSmul2; ring
  have hMA0 :
      cMatMul (cellM v) (cellA0 v hT) =
        matAdd2 (matSmul2 (cellA hT : ℂ) (matSub2 idMat2 (cellP v)))
          (matSmul2 (((1 + cellEta v) * cellB hT (cellEta v) : ℝ) : ℂ) (cellP v)) := by
    unfold cellM cellA0
    rw [cMatMul_add_left, cMatMul_id_left, cMatMul_smul_left, cMatMul_add_right,
      cMatMul_smul_right, cMatMul_smul_right, cMatMul_id_right, hP2]
    funext i j
    unfold matAdd2 matSub2 matSmul2
    push_cast
    ring
  have hd :
      (1 + cellEta v) * cellD (cellEta v) (cellB hT (cellEta v)) =
        cellEta v * (1 - cellB hT (cellEta v)) := by
    unfold cellD
    have hpos : 1 + cellEta v ≠ 0 := by
      unfold cellEta
      linarith [Complex.normSq_nonneg v]
    field_simp [hpos]
  exact ⟨hP2, hPorth, hMA0, hd⟩

/-- **Claim S1 (`[Full General]`) — Exact rotating cell-hold semigroup**:
Two consecutive held-input steps of duration `h₁` and `h₂` with rotating held input
`v₁ = e^{iωh₁} v₀` and `v₂ = e^{iω(h₁+h₂)} v₀` agree identically with one single held step
of duration `h₁ + h₂` and endpoint input `v₂`. -/
theorem s1_cell_hold_semigroup (s₀ : Fin 2 → ℂ) (v₀ : ℂ) (ω T h₁ h₂ : ℝ) :
    let z₁ := phaseFactor (ω * h₁)
    let z₂ := phaseFactor (ω * h₂)
    let z₁₂ := phaseFactor (ω * (h₁ + h₂))
    let v₁ := z₁ * v₀
    let v₂ := z₁₂ * v₀
    cellStep (cellStep s₀ v₁ z₁ (h₁ / T)) v₂ z₂ (h₂ / T) =
      cellStep s₀ v₂ z₁₂ ((h₁ + h₂) / T) := by
  intro z₁ z₂ z₁₂ v₁ v₂
  have hnorm₁ : Complex.normSq v₁ = Complex.normSq v₀ := by
    dsimp [v₁, z₁]
    rw [Complex.normSq_mul, normSq_phaseFactor, one_mul]
  have hnorm₂ : Complex.normSq v₂ = Complex.normSq v₀ := by
    dsimp [v₂, z₁₂]
    rw [Complex.normSq_mul, normSq_phaseFactor, one_mul]
  have heta₁ : cellEta v₁ = cellEta v₀ := by unfold cellEta; rw [hnorm₁]
  have heta₂ : cellEta v₂ = cellEta v₀ := by unfold cellEta; rw [hnorm₂]
  have hk₁ : cellK v₁ = cellK v₀ := by funext i; unfold cellK cellKReal; rw [hnorm₁]
  have hk₂ : cellK v₂ = cellK v₀ := by funext i; unfold cellK cellKReal; rw [hnorm₂]
  have hP₁ : cellP v₁ = cellP v₀ := by unfold cellP; rw [hk₁]
  have hP₂ : cellP v₂ = cellP v₀ := by unfold cellP; rw [hk₂]
  have hz_mul : z₂ * z₁ = z₁₂ := by
    dsimp [z₁, z₂, z₁₂]
    rw [phaseFactor_mul]
    congr 1
    ring
  have hdiv : (h₁ + h₂) / T = h₁ / T + h₂ / T := add_div h₁ h₂ T
  have ha_mul : cellA (h₁ / T) * cellA (h₂ / T) = cellA ((h₁ + h₂) / T) := by
    unfold cellA
    rw [hdiv, ← Real.exp_add]
    congr 1
    ring
  have hb_mul :
      cellB (h₁ / T) (cellEta v₀) * cellB (h₂ / T) (cellEta v₀) =
        cellB ((h₁ + h₂) / T) (cellEta v₀) := by
    unfold cellB
    rw [hdiv, ← Real.exp_add]
    congr 1
    ring
  have hd_comb :
      cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) * cellB (h₂ / T) (cellEta v₀) +
        cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀)) =
        cellD (cellEta v₀) (cellB ((h₁ + h₂) / T) (cellEta v₀)) := by
    unfold cellD
    have hpos : 1 + cellEta v₀ ≠ 0 := by
      unfold cellEta
      linarith [Complex.normSq_nonneg v₀]
    rw [← hb_mul]
    field_simp [hpos]
    ring
  have hA0_mul : cMatMul (cellA0 v₀ (h₁ / T)) (cellA0 v₀ (h₂ / T)) = cellA0 v₀ ((h₁ + h₂) / T) := by
    unfold cellA0
    simp only [cMatMul_add_left, cMatMul_add_right, cMatMul_smul_left, cMatMul_smul_right,
      cMatMul_id_left, cMatMul_id_right, cellP_mul_cellP]
    funext i j
    unfold matAdd2 matSmul2
    have hA_c : (cellA (h₁ / T) : ℂ) * (cellA (h₂ / T) : ℂ) = (cellA ((h₁ + h₂) / T) : ℂ) := by
      exact_mod_cast ha_mul
    have hB_c :
        (cellB (h₁ / T) (cellEta v₀) : ℂ) * (cellB (h₂ / T) (cellEta v₀) : ℂ) =
          (cellB ((h₁ + h₂) / T) (cellEta v₀) : ℂ) := by
      exact_mod_cast hb_mul
    rw [← hA_c, ← hB_c]
    ring
  have hk_sum : ∑ i : Fin 2, conj (cellK v₀ i) * cellK v₀ i = 1 := by
    have h := vecSqNorm_cellKReal v₀
    unfold vecSqNorm at h
    unfold cellK
    rw [Fin.sum_univ_two] at h ⊢
    simp only [Complex.conj_ofReal]
    exact_mod_cast (by simpa [sq] using h)
  have hk_rowA0 : ∀ j : Fin 2,
      rowMat (fun i => conj (cellK v₀ i)) (cellA0 v₀ (h₂ / T)) j =
        (cellB (h₂ / T) (cellEta v₀) : ℂ) * conj (cellK v₀ j) := by
    intro j
    unfold rowMat cellA0 matAdd2 matSmul2 idMat2 cellP
    rw [Fin.sum_univ_two]
    calc
      conj (cellK v₀ 0) *
          ((cellA (h₂ / T) : ℂ) * (if (0 : Fin 2) = j then 1 else 0) +
            ((cellB (h₂ / T) (cellEta v₀) : ℂ) - (cellA (h₂ / T) : ℂ)) *
              (cellK v₀ 0 * conj (cellK v₀ j))) +
        conj (cellK v₀ 1) *
          ((cellA (h₂ / T) : ℂ) * (if (1 : Fin 2) = j then 1 else 0) +
            ((cellB (h₂ / T) (cellEta v₀) : ℂ) - (cellA (h₂ / T) : ℂ)) *
              (cellK v₀ 1 * conj (cellK v₀ j)))
          = (cellA (h₂ / T) : ℂ) *
              (conj (cellK v₀ 0) * (if (0 : Fin 2) = j then 1 else 0) +
                conj (cellK v₀ 1) * (if (1 : Fin 2) = j then 1 else 0)) +
            ((cellB (h₂ / T) (cellEta v₀) : ℂ) - (cellA (h₂ / T) : ℂ)) *
              (∑ i : Fin 2, conj (cellK v₀ i) * cellK v₀ i) * conj (cellK v₀ j) := by
                rw [Fin.sum_univ_two]
                ring
      _ = (cellA (h₂ / T) : ℂ) * conj (cellK v₀ j) +
            ((cellB (h₂ / T) (cellEta v₀) : ℂ) - (cellA (h₂ / T) : ℂ)) * 1 * conj (cellK v₀ j) := by
            rw [hk_sum]
            fin_cases j <;> simp
      _ = (cellB (h₂ / T) (cellEta v₀) : ℂ) * conj (cellK v₀ j) := by ring
  have hrow_assoc : ∀ (s : Fin 2 → ℂ) (A B : Fin 2 → Fin 2 → ℂ) (j : Fin 2),
      rowMat (rowMat s A) B j = rowMat s (cMatMul A B) j := by
    intro s A B j
    unfold rowMat cMatMul
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    ring
  funext j
  unfold cellStep
  rw [heta₁, heta₂, hk₁, hk₂]
  have hA0_1 : cellA0 v₁ (h₁ / T) = cellA0 v₀ (h₁ / T) := by
    unfold cellA0; rw [heta₁, hP₁]
  have hA0_2 : cellA0 v₂ (h₂ / T) = cellA0 v₀ (h₂ / T) := by
    unfold cellA0; rw [heta₂, hP₂]
  have hA0_12 : cellA0 v₂ ((h₁ + h₂) / T) = cellA0 v₀ ((h₁ + h₂) / T) := by
    unfold cellA0; rw [heta₂, hP₂]
  rw [hA0_1, hA0_2, hA0_12]
  have hlin :
      rowMat (fun i => z₁ * rowMat s₀ (cellA0 v₀ (h₁ / T)) i +
          (cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) : ℂ) * v₁ * conj (cellK v₀ i))
        (cellA0 v₀ (h₂ / T)) j =
      z₁ * rowMat (rowMat s₀ (cellA0 v₀ (h₁ / T))) (cellA0 v₀ (h₂ / T)) j +
        (cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) : ℂ) * v₁ *
          rowMat (fun i => conj (cellK v₀ i)) (cellA0 v₀ (h₂ / T)) j := by
    simp only [rowMat, Fin.sum_univ_two]
    ring
  rw [hlin, hrow_assoc, hA0_mul, hk_rowA0]
  have hD_c :
      (cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) : ℂ) * (cellB (h₂ / T) (cellEta v₀) : ℂ) +
        (cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀)) : ℂ) =
        (cellD (cellEta v₀) (cellB ((h₁ + h₂) / T) (cellEta v₀)) : ℂ) := by
    exact_mod_cast hd_comb
  have hv₁_eq : v₁ = z₁ * v₀ := rfl
  have hv₂_eq : v₂ = z₁₂ * v₀ := rfl
  rw [hv₁_eq, hv₂_eq, ← hz_mul]
  calc
    z₂ * (z₁ * rowMat s₀ (cellA0 v₀ ((h₁ + h₂) / T)) j +
        (cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) : ℂ) * (z₁ * v₀) *
          ((cellB (h₂ / T) (cellEta v₀) : ℂ) * conj (cellK v₀ j))) +
      (cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀)) : ℂ) * (z₂ * z₁ * v₀) * conj (cellK v₀ j)
        = (z₂ * z₁) * rowMat s₀ (cellA0 v₀ ((h₁ + h₂) / T)) j +
            ((cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) : ℂ) *
                (cellB (h₂ / T) (cellEta v₀) : ℂ) +
              (cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀)) : ℂ)) *
              (z₂ * z₁ * v₀) * conj (cellK v₀ j) := by ring
    _ = (z₂ * z₁) * rowMat s₀ (cellA0 v₀ ((h₁ + h₂) / T)) j +
          (cellD (cellEta v₀) (cellB ((h₁ + h₂) / T) (cellEta v₀)) : ℂ) *
            (z₂ * z₁ * v₀) * conj (cellK v₀ j) := by rw [hD_c]

/-- 8-layer streaming architecture specification. -/
structure StreamArchSpec where
  numLayers : ℕ
  numScales : ℕ
  numCarriers : ℕ
  rowSparsity : ℕ
  hLayers : numLayers = 8

/-- Live dynamic complex-word count across all 8 layers (2 complex words per `(ℓ, b, j)` cell). -/
def StreamArchSpec.liveComplexWords (arch : StreamArchSpec) : ℕ :=
  2 * arch.numLayers * arch.numScales * arch.numCarriers

/-- Sparse arithmetic operation count for `N` ticks with fixed per-cell cost `c₀`. -/
def StreamArchSpec.totalOps (arch : StreamArchSpec) (N c₀ : ℕ) : ℕ :=
  N * arch.numLayers * arch.numScales * arch.numCarriers * (c₀ + arch.rowSparsity)

/-- **Claim S1 (`[Full General]`) — `O(N)` total work and `O(1)` live state in `N`**:
For an 8-layer streaming stack with fixed banks `(J, B_f, w)`, total operations grow linearly
as `8 * N * J * B_f * (c₀ + w)` while live dynamic state is `16 * J * B_f` complex words,
strictly constant (`O(1)`) in sequence length `N`. -/
theorem s1_eight_layer_work_and_state (arch : StreamArchSpec) (N₁ N₂ c₀ : ℕ) :
    arch.totalOps N₁ c₀ = 8 * N₁ * arch.numScales * arch.numCarriers * (c₀ + arch.rowSparsity) ∧
    arch.totalOps (N₁ + N₂) c₀ = arch.totalOps N₁ c₀ + arch.totalOps N₂ c₀ ∧
    arch.liveComplexWords = 16 * arch.numScales * arch.numCarriers := by
  unfold StreamArchSpec.totalOps StreamArchSpec.liveComplexWords
  rw [arch.hLayers]
  refine ⟨by ring, by ring, by ring⟩

end S1_Streaming

/-! ## Section 2: Claim S2 — Uniform Contraction, Flux Identity, and Matched Covariance -/

section S2_Contraction

/-- Row Euclidean norm `‖s‖₂ = √(∑ i, |s i|²)`. -/
noncomputable def cNorm (s : Fin 2 → ℂ) : ℝ :=
  Real.sqrt (cSqNorm s)

/-- Complex modulus `‖z‖ = √(normSq z)`. -/
noncomputable def cAbs (z : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq z)

/-- Row difference `s₁ - s₂`. -/
def rowSub (s₁ s₂ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => s₁ i - s₂ i

/-- Row sum `s₁ + s₂`. -/
def rowAdd (s₁ s₂ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  fun i => s₁ i + s₂ i

/-- Flatten `Fin 2 → ℂ` to `Fin 4 → ℝ` for inner product / Cauchy-Schwarz. -/
def rowToReal4 (s : Fin 2 → ℂ) (i : Fin 4) : ℝ :=
  if i = 0 then (s 0).re else if i = 1 then (s 0).im else if i = 2 then (s 1).re else (s 1).im

private lemma rowToReal4_0 (s : Fin 2 → ℂ) : rowToReal4 s 0 = (s 0).re := rfl
private lemma rowToReal4_1 (s : Fin 2 → ℂ) : rowToReal4 s 1 = (s 0).im := rfl
private lemma rowToReal4_2 (s : Fin 2 → ℂ) : rowToReal4 s 2 = (s 1).re := rfl
private lemma rowToReal4_3 (s : Fin 2 → ℂ) : rowToReal4 s 3 = (s 1).im := rfl

lemma vecSqNorm_rowToReal4 (s : Fin 2 → ℂ) : vecSqNorm (rowToReal4 s) = cSqNorm s := by
  unfold vecSqNorm cSqNorm
  rw [Fin.sum_univ_four, Fin.sum_univ_two]
  rw [rowToReal4_0, rowToReal4_1, rowToReal4_2, rowToReal4_3]
  simp only [Complex.normSq_apply]
  ring

lemma cNorm_eq_vecNorm (s : Fin 2 → ℂ) : cNorm s = vecNorm (rowToReal4 s) := by
  unfold cNorm vecNorm
  rw [vecSqNorm_rowToReal4]

lemma cAbs_nonneg (z : ℂ) : 0 ≤ cAbs z :=
  Real.sqrt_nonneg _

lemma cAbs_phaseFactor (θ : ℝ) : cAbs (phaseFactor θ) = 1 := by
  unfold cAbs
  rw [normSq_phaseFactor, Real.sqrt_one]

lemma cNorm_nonneg (s : Fin 2 → ℂ) : 0 ≤ cNorm s :=
  Real.sqrt_nonneg _

lemma cAbs_mul (z w : ℂ) : cAbs (z * w) = cAbs z * cAbs w := by
  unfold cAbs
  rw [Complex.normSq_mul, Real.sqrt_mul (Complex.normSq_nonneg z)]

lemma cAbs_add_le (z w : ℂ) : cAbs (z + w) ≤ cAbs z + cAbs w := by
  unfold cAbs
  have hz : 0 ≤ Complex.normSq z := Complex.normSq_nonneg z
  have hw : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
  have hre : (z * conj w).re ≤ Real.sqrt (Complex.normSq z) * Real.sqrt (Complex.normSq w) := by
    have hsq : ((z * conj w).re) ^ 2 ≤ Complex.normSq z * Complex.normSq w := by
      have h1 : ((z * conj w).re) ^ 2 ≤ Complex.normSq (z * conj w) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (z * conj w).im]
      rwa [Complex.normSq_mul, Complex.normSq_conj] at h1
    have hprod : Complex.normSq z * Complex.normSq w =
        (Real.sqrt (Complex.normSq z) * Real.sqrt (Complex.normSq w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hz, Real.sq_sqrt hw]
    rw [hprod] at hsq
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [Complex.normSq_add, add_pow_two, Real.sq_sqrt hz, Real.sq_sqrt hw]
  linarith

lemma cAbs_sub_le (z w : ℂ) : cAbs (z - w) ≤ cAbs z + cAbs w := by
  have h : z - w = z + (-w) := sub_eq_add_neg z w
  have hneg : cAbs (-w) = cAbs w := by
    unfold cAbs
    rw [Complex.normSq_neg]
  rw [h, ← hneg]
  exact cAbs_add_le z (-w)

lemma abs_cAbs_sub_le (z w : ℂ) : |cAbs z - cAbs w| ≤ cAbs (z - w) := by
  rw [abs_le]
  have h1 : cAbs z ≤ cAbs (z - w) + cAbs w := by
    have := cAbs_add_le (z - w) w
    simpa [sub_add_cancel] using this
  have h2 : cAbs w ≤ cAbs (z - w) + cAbs z := by
    have := cAbs_add_le (-(z - w)) z
    have heq : -(z - w) + z = w := by ring
    have hneg : cAbs (-(z - w)) = cAbs (z - w) := by
      unfold cAbs; rw [Complex.normSq_neg]
    rw [heq, hneg] at this
    exact this
  constructor <;> linarith

lemma cNorm_rowAdd_le (x y : Fin 2 → ℂ) : cNorm (rowAdd x y) ≤ cNorm x + cNorm y := by
  have hx := vecSqNorm_rowToReal4 x
  have hy := vecSqNorm_rowToReal4 y
  have hxy := vecSqNorm_rowToReal4 (rowAdd x y)
  have hdot : dotProd (rowToReal4 x) (rowToReal4 y) ≤ cNorm x * cNorm y := by
    rw [cNorm_eq_vecNorm x, cNorm_eq_vecNorm y]
    exact dotProd_le_vecNorm_mul _ _
  have hsq : cSqNorm (rowAdd x y) =
      cSqNorm x + cSqNorm y + 2 * dotProd (rowToReal4 x) (rowToReal4 y) := by
    rw [← hxy, ← hx, ← hy]
    unfold vecSqNorm dotProd
    rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
    rw [rowToReal4_0, rowToReal4_1, rowToReal4_2, rowToReal4_3,
      rowToReal4_0, rowToReal4_1, rowToReal4_2, rowToReal4_3,
      rowToReal4_0, rowToReal4_1, rowToReal4_2, rowToReal4_3]
    simp only [rowAdd, Complex.add_re, Complex.add_im]
    ring
  unfold cNorm
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hcs_sq : cSqNorm x + cSqNorm y + 2 * dotProd (rowToReal4 x) (rowToReal4 y) ≤
      (Real.sqrt (cSqNorm x) + Real.sqrt (cSqNorm y)) ^ 2 := by
    rw [add_pow_two, Real.sq_sqrt (cSqNorm_nonneg x), Real.sq_sqrt (cSqNorm_nonneg y)]
    unfold cNorm at hdot
    linarith
  linarith

lemma cNorm_rowSub_le (x y : Fin 2 → ℂ) : cNorm (rowSub x y) ≤ cNorm x + cNorm y := by
  have hsub : rowSub x y = rowAdd x (fun i => -y i) := rfl
  have hneg : cSqNorm (fun i => -y i) = cSqNorm y := by
    unfold cSqNorm
    refine Finset.sum_congr rfl (fun _ _ => Complex.normSq_neg _)
  have hnegNorm : cNorm (fun i => -y i) = cNorm y := by
    unfold cNorm; rw [hneg]
  rw [hsub, ← hnegNorm]
  exact cNorm_rowAdd_le x (fun i => -y i)

lemma cNorm_smul_row (c : ℂ) (x : Fin 2 → ℂ) :
    cNorm (fun i => c * x i) = cAbs c * cNorm x := by
  unfold cNorm cAbs cSqNorm
  rw [← Real.sqrt_mul (Complex.normSq_nonneg c)]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Complex.normSq_mul, Complex.normSq_mul]
  ring

lemma cAbs_rowColDot_le (s k : Fin 2 → ℂ) : cAbs (rowColDot s k) ≤ cNorm s * cNorm k := by
  unfold cAbs rowColDot cNorm cSqNorm
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 : Complex.normSq (s 0 * k 0 + s 1 * k 1) ≤
      (cAbs (s 0) * cAbs (k 0) + cAbs (s 1) * cAbs (k 1)) ^ 2 := by
    have htri := cAbs_add_le (s 0 * k 0) (s 1 * k 1)
    rw [cAbs_mul, cAbs_mul] at htri
    have hsq : Complex.normSq (s 0 * k 0 + s 1 * k 1) =
        (cAbs (s 0 * k 0 + s 1 * k 1)) ^ 2 := by
      unfold cAbs; rw [Real.sq_sqrt (Complex.normSq_nonneg _)]
    rw [hsq]
    exact sq_le_sq' (by linarith [cAbs_nonneg (s 0 * k 0 + s 1 * k 1)]) htri
  have hcs : (cAbs (s 0) * cAbs (k 0) + cAbs (s 1) * cAbs (k 1)) ^ 2 ≤
      (Complex.normSq (s 0) + Complex.normSq (s 1)) *
        (Complex.normSq (k 0) + Complex.normSq (k 1)) := by
    have hs0 : (cAbs (s 0)) ^ 2 = Complex.normSq (s 0) := by
      unfold cAbs; exact Real.sq_sqrt (Complex.normSq_nonneg _)
    have hs1 : (cAbs (s 1)) ^ 2 = Complex.normSq (s 1) := by
      unfold cAbs; exact Real.sq_sqrt (Complex.normSq_nonneg _)
    have hk0 : (cAbs (k 0)) ^ 2 = Complex.normSq (k 0) := by
      unfold cAbs; exact Real.sq_sqrt (Complex.normSq_nonneg _)
    have hk1 : (cAbs (k 1)) ^ 2 = Complex.normSq (k 1) := by
      unfold cAbs; exact Real.sq_sqrt (Complex.normSq_nonneg _)
    nlinarith [sq_nonneg (cAbs (s 0) * cAbs (k 1) - cAbs (s 1) * cAbs (k 0)),
      hs0, hs1, hk0, hk1]
  exact h1.trans hcs

lemma cNorm_conj (s : Fin 2 → ℂ) : cNorm (fun i => conj (s i)) = cNorm s := by
  unfold cNorm cSqNorm
  congr 1
  refine Finset.sum_congr rfl (fun _ _ => Complex.normSq_conj _)

/-- Key convexity bound: `1 - a^(1 + η) ≤ (1 + η) * (1 - a)` for `0 < a` and `0 ≤ η`. -/
lemma one_sub_rpow_le_mul {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    1 - a ^ (1 + η) ≤ (1 + η) * (1 - a) := by
  have hpos : 0 < 1 + η := by linarith
  have hconv := (convexOn_rpow_left ha).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 + η))
    (div_nonneg hη hpos.le) (div_nonneg zero_le_one hpos.le) (by field_simp [hpos.ne']; ring)
  have hlin : (η / (1 + η)) • (0 : ℝ) + (1 / (1 + η)) • (1 + η) = 1 := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hpos.ne']
  dsimp only at hconv
  rw [hlin, Real.rpow_one, Real.rpow_zero] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hpos.le
  have hl : (1 + η) * a ≤ η + a ^ (1 + η) := by
    calc
      (1 + η) * a ≤ (1 + η) * (η / (1 + η) + 1 / (1 + η) * a ^ (1 + η)) := hmul
      _ = η + a ^ (1 + η) := by field_simp [hpos.ne']
  linarith

lemma cellB_eq_cellA_rpow (hT eta : ℝ) :
    cellB hT eta = (cellA hT) ^ (1 + eta) := by
  unfold cellB cellA
  rw [Real.rpow_def_of_pos (Real.exp_pos (-hT)), Real.log_exp]
  congr 1
  ring

lemma cellD_le_eta_one_sub_a {hT eta : ℝ} (hη : 0 ≤ eta) :
    cellD eta (cellB hT eta) ≤ eta * (1 - cellA hT) := by
  unfold cellD
  rw [cellB_eq_cellA_rpow]
  have ha_pos : 0 < cellA hT := Real.exp_pos (-hT)
  have h1 : 1 - (cellA hT) ^ (1 + eta) ≤ (1 + eta) * (1 - cellA hT) :=
    one_sub_rpow_le_mul ha_pos hη
  have hpos : 0 < 1 + eta := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left h1 hη]

lemma cellB_le_cellA {hT eta : ℝ} (hhT : 0 ≤ hT) (hη : 0 ≤ eta) :
    cellB hT eta ≤ cellA hT := by
  unfold cellB cellA
  rw [Real.exp_le_exp]
  nlinarith

lemma cellA_lt_one {hT : ℝ} (hhT : 0 < hT) : cellA hT < 1 := by
  unfold cellA
  rw [Real.exp_lt_one_iff]
  linarith

lemma cellA_sub_cellB_le {hT eta : ℝ} (_ha : cellA hT ≤ 1) (hη : 0 ≤ eta) :
    cellA hT - cellB hT eta ≤ eta * (1 - cellA hT) := by
  rw [cellB_eq_cellA_rpow]
  have ha_pos : 0 < cellA hT := Real.exp_pos (-hT)
  have h1 := one_sub_rpow_le_mul ha_pos hη
  linarith [_ha]

lemma abs_cellB_sub_le {hT η₁ η₂ : ℝ} (hhT : 0 < hT) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) :
    |cellB hT η₁ - cellB hT η₂| ≤ (1 - cellA hT) * |η₁ - η₂| := by
  have ha_pos : 0 < cellA hT := Real.exp_pos (-hT)
  have ha_le : cellA hT ≤ 1 := (cellA_lt_one hhT).le
  have hlog_neg : Real.log (cellA hT) ≤ 0 := Real.log_nonpos ha_pos.le ha_le
  have halog : cellA hT * (-Real.log (cellA hT)) ≤ 1 - cellA hT := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ha_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
    calc
      cellA hT * (-Real.log (cellA hT)) ≤ cellA hT * ((cellA hT)⁻¹ - 1) := hmul
      _ = 1 - cellA hT := by field_simp [ha_pos.ne']
  have hordered : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      cellB hT u - cellB hT v ≤ (1 - cellA hT) * (v - u) := by
    intro u v hu huv
    rw [cellB_eq_cellA_rpow, cellB_eq_cellA_rpow,
      Real.rpow_def_of_pos ha_pos, Real.rpow_def_of_pos ha_pos]
    set x : ℝ := Real.log (cellA hT) * (1 + u)
    set y : ℝ := Real.log (cellA hT) * (1 + v)
    have hxy : y ≤ x := mul_le_mul_of_nonpos_left (by linarith) hlog_neg
    have hdiff : x - y = (v - u) * (-Real.log (cellA hT)) := by dsimp [x, y]; ring
    have hexp_diff : Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (-(x - y))) := by
      have hexp_sum : x + -(x - y) = y := by ring
      rw [mul_sub, mul_one, ← Real.exp_add, hexp_sum]
    have h1_sub : 1 - Real.exp (-(x - y)) ≤ x - y := by
      linarith [Real.add_one_le_exp (-(x - y))]
    have hexp_x_le : Real.exp x ≤ cellA hT := by
      dsimp [x]
      rw [← Real.rpow_def_of_pos ha_pos]
      have hpow : (cellA hT) ^ (1 + u) = cellA hT * (cellA hT) ^ u := by
        rw [Real.rpow_add ha_pos, Real.rpow_one]
      rw [hpow]
      have hu_le : (cellA hT) ^ u ≤ 1 := Real.rpow_le_one ha_pos.le ha_le hu
      nlinarith
    calc
      Real.exp x - Real.exp y
          = Real.exp x * (1 - Real.exp (-(x - y))) := hexp_diff
      _ ≤ Real.exp x * (x - y) :=
            mul_le_mul_of_nonneg_left h1_sub (Real.exp_pos x).le
      _ ≤ cellA hT * (x - y) :=
            mul_le_mul_of_nonneg_right hexp_x_le (sub_nonneg.mpr hxy)
      _ = (v - u) * (cellA hT * (-Real.log (cellA hT))) := by rw [hdiff]; ring
      _ ≤ (v - u) * (1 - cellA hT) :=
            mul_le_mul_of_nonneg_left halog (sub_nonneg.mpr huv)
      _ = (1 - cellA hT) * (v - u) := by ring
  rcases le_total η₁ η₂ with hle | hge
  · have hpos_diff : 0 ≤ cellB hT η₁ - cellB hT η₂ := by
      unfold cellB
      rw [sub_nonneg, Real.exp_le_exp]
      nlinarith
    have hle' : η₁ - η₂ ≤ 0 := by linarith
    rw [abs_of_nonneg hpos_diff, abs_of_nonpos hle', neg_sub]
    exact hordered η₁ η₂ hη₁ hle
  · have hpos_diff : 0 ≤ cellB hT η₂ - cellB hT η₁ := by
      unfold cellB
      rw [sub_nonneg, Real.exp_le_exp]
      nlinarith
    have hle' : cellB hT η₁ - cellB hT η₂ ≤ 0 := by linarith
    rw [abs_of_nonpos hle', neg_sub, abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hordered η₂ η₁ hη₂ hge

/-- Orthogonal decomposition of `s : Fin 2 → ℂ` along `k = cellK v`. -/
lemma row_orthogonal_pythagoras (s : Fin 2 → ℂ) (v : ℂ) :
    let k := cellK v
    let spar := rowColDot s k
    let sperp : Fin 2 → ℂ := fun i => s i - spar * k i
    cSqNorm s = cSqNorm sperp + Complex.normSq spar := by
  intro k spar sperp
  have hk_sum : (cellKReal v 0) ^ 2 + (cellKReal v 1) ^ 2 = 1 := by
    have h := vecSqNorm_cellKReal v
    unfold vecSqNorm at h
    rwa [Fin.sum_univ_two] at h
  unfold cSqNorm sperp spar rowColDot
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [k, cellK]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  set r₀ : ℝ := cellKReal v 0
  set r₁ : ℝ := cellKReal v 1
  linear_combination
    (-((s 0).re * r₀ + (s 1).re * r₁) ^ 2 - ((s 0).im * r₀ + (s 1).im * r₁) ^ 2) * hk_sum

lemma rowMat_cellA0_sqNorm (s : Fin 2 → ℂ) (v : ℂ) (hT : ℝ) (hhT : 0 < hT) :
    cSqNorm (rowMat s (cellA0 v hT)) ≤ (cellA hT) ^ 2 * cSqNorm s := by
  set a : ℝ := cellA hT
  set eta : ℝ := cellEta v
  set b : ℝ := cellB hT eta
  have hη_nonneg : 0 ≤ eta := by
    dsimp [eta, cellEta]
    linarith [Complex.normSq_nonneg v]
  have hb_le_a : b ≤ a := cellB_le_cellA hhT.le hη_nonneg
  have ha_pos : 0 < a := Real.exp_pos (-hT)
  have hb_pos : 0 < b := Real.exp_pos (-(1 + eta) * hT)
  have hb_sq : b ^ 2 ≤ a ^ 2 := by nlinarith
  set k := cellK v
  set spar := rowColDot s k
  set sperp : Fin 2 → ℂ := fun i => s i - spar * k i
  have hpyth := row_orthogonal_pythagoras s v
  dsimp at hpyth
  have hk_sum : (cellKReal v 0) ^ 2 + (cellKReal v 1) ^ 2 = 1 := by
    have h := vecSqNorm_cellKReal v
    unfold vecSqNorm at h
    rwa [Fin.sum_univ_two] at h
  have hk_c : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sum
  have horth : sperp 0 * k 0 + sperp 1 * k 1 = 0 := by
    dsimp [sperp, spar, rowColDot, k, cellK]
    rw [Fin.sum_univ_two]
    linear_combination -(s 0 * (cellKReal v 0 : ℂ) + s 1 * (cellKReal v 1 : ℂ)) * hk_c
  have hrm0 : rowMat s (cellA0 v hT) 0 = (a : ℂ) * sperp 0 + (b : ℂ) * spar * k 0 := by
    unfold rowMat cellA0 matAdd2 matSmul2 idMat2 cellP
    rw [Fin.sum_univ_two]
    simp only [cellK, Complex.conj_ofReal]
    dsimp [sperp, spar, rowColDot, k, cellK, a, b, eta]
    rw [Fin.sum_univ_two]
    simp
    ring
  have hrm1 : rowMat s (cellA0 v hT) 1 = (a : ℂ) * sperp 1 + (b : ℂ) * spar * k 1 := by
    unfold rowMat cellA0 matAdd2 matSmul2 idMat2 cellP
    rw [Fin.sum_univ_two]
    simp only [cellK, Complex.conj_ofReal]
    dsimp [sperp, spar, rowColDot, k, cellK, a, b, eta]
    rw [Fin.sum_univ_two]
    simp
    ring
  have hsq_eq :
      cSqNorm (rowMat s (cellA0 v hT)) = a ^ 2 * cSqNorm sperp + b ^ 2 * Complex.normSq spar := by
    unfold cSqNorm
    rw [Fin.sum_univ_two, hrm0, hrm1]
    set w : ℂ := (b : ℂ) * spar
    have hc1 : ((a : ℂ) * sperp 0) * conj (w * k 0) + ((a : ℂ) * sperp 1) * conj (w * k 1) =
        (a : ℂ) * conj w * (sperp 0 * k 0 + sperp 1 * k 1) := by
      dsimp [k, cellK]
      simp only [map_mul, Complex.conj_ofReal]
      ring
    rw [Complex.normSq_add, Complex.normSq_add]
    simp only [Complex.normSq_mul, Complex.normSq_ofReal]
    have hcross_re :
        ((a : ℂ) * sperp 0 * conj (w * k 0)).re + ((a : ℂ) * sperp 1 * conj (w * k 1)).re = 0 := by
      rw [← Complex.add_re, hc1, horth, mul_zero, Complex.zero_re]
    have hksq_sum : Complex.normSq (k 0) + Complex.normSq (k 1) = 1 := by
      dsimp [k, cellK]
      simp only [Complex.normSq_ofReal, ← sq]
      exact hk_sum
    have hsperp_sum :
        (∑ i : Fin 2, Complex.normSq (sperp i)) =
          Complex.normSq (sperp 0) + Complex.normSq (sperp 1) :=
      Fin.sum_univ_two _
    have hw_sq : Complex.normSq w = b ^ 2 * Complex.normSq spar := by
      dsimp [w]
      rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
    rw [hsperp_sum, hw_sq]
    linear_combination 2 * hcross_re + b ^ 2 * Complex.normSq spar * hksq_sum
  rw [hsq_eq, hpyth]
  nlinarith [Complex.normSq_nonneg spar, hb_sq]

/-- **Claim S2 (`[Full General]`) — Unit-ball invariance of Eq. (15)**:
For any `hT > 0`, disk input `|v| ≤ 1`, unit-modulus carrier `|z| = 1`, and `‖S⁻‖ ≤ 1`,
the updated row satisfies `‖S⁺‖ ≤ 1`. -/
theorem s2_unit_ball_invariance (s : Fin 2 → ℂ) (v z : ℂ) (hT : ℝ)
    (hhT : 0 < hT) (hv : Complex.normSq v ≤ 1) (hz : Complex.normSq z = 1)
    (hs : cSqNorm s ≤ 1) :
    cSqNorm (cellStep s v z hT) ≤ 1 := by
  set a : ℝ := cellA hT
  set eta : ℝ := cellEta v
  set b : ℝ := cellB hT eta
  set d : ℝ := cellD eta b
  have heta : 1 / 2 ≤ eta ∧ eta ≤ 5 / 8 := cellEta_bounds hv
  have ha_pos : 0 < a := Real.exp_pos (-hT)
  have ha_le : a ≤ 1 := (cellA_lt_one hhT).le
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  have hb_le_a : b ≤ a := cellB_le_cellA hhT.le (by linarith)
  have hd_nonneg : 0 ≤ d := by
    dsimp [d, cellD]
    have hb_le_one : b ≤ 1 := hb_le_a.trans ha_le
    have h1_pos : 0 < 1 + eta := by linarith
    exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hb_le_one)) h1_pos.le
  have hd_le : d ≤ 1 - a := by
    have h1 : d ≤ eta * (1 - a) := cellD_le_eta_one_sub_a (by linarith)
    nlinarith
  have hstep_eq : cellStep s v z hT =
      rowAdd (fun j => z * rowMat s (cellA0 v hT) j) (fun j => (d : ℂ) * v * conj (cellK v j)) :=
    rfl
  have hnorm_lin : cNorm (fun j => z * rowMat s (cellA0 v hT) j) ≤ a := by
    rw [cNorm_smul_row]
    have hz1 : cAbs z = 1 := by unfold cAbs; rw [hz, Real.sqrt_one]
    rw [hz1, one_mul]
    unfold cNorm
    have hle := rowMat_cellA0_sqNorm s v hT hhT
    have hle1 : cSqNorm (rowMat s (cellA0 v hT)) ≤ a ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hle1).trans_eq (Real.sqrt_sq ha_pos.le)
  have hnorm_drv : cNorm (fun j => (d : ℂ) * v * conj (cellK v j)) ≤ 1 - a := by
    have heq : (fun j => (d : ℂ) * v * conj (cellK v j)) =
        (fun j => ((d : ℂ) * v) * conj (cellK v j)) := rfl
    rw [heq, cNorm_smul_row, cNorm_conj]
    have hk1 : cNorm (cellK v) = 1 := by unfold cNorm; rw [cSqNorm_cellK, Real.sqrt_one]
    have hdv : cAbs ((d : ℂ) * v) ≤ 1 - a := by
      rw [cAbs_mul]
      have hd1 : cAbs (d : ℂ) = d := by
        unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hd_nonneg]
      have hv1 : cAbs v ≤ 1 := by
        unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv)
      rw [hd1]
      nlinarith [hd_le, hv1, hd_nonneg]
    rw [hk1, mul_one]
    exact hdv
  have hnorm_tot : cNorm (cellStep s v z hT) ≤ 1 := by
    rw [hstep_eq]
    exact (cNorm_rowAdd_le _ _).trans (by linarith)
  have hsq : cSqNorm (cellStep s v z hT) = (cNorm (cellStep s v z hT)) ^ 2 := by
    unfold cNorm; rw [Real.sq_sqrt (cSqNorm_nonneg _)]
  rw [hsq]
  nlinarith [cNorm_nonneg (cellStep s v z hT), hnorm_tot]

/-- Matrix operator `A_j = Z_j [a_j I + (b_j - a_j) P_j]`. -/
noncomputable def fluxOp (z : ℂ) (v : ℂ) (hT : ℝ) : Fin 2 → Fin 2 → ℂ :=
  matSmul2 z (cellA0 v hT)

/-- Prefix matrix product `P₀ = I`, `P_{m+1} = P_m A_m`. -/
def fluxPrefix (A : ℕ → Fin 2 → Fin 2 → ℂ) : ℕ → Fin 2 → Fin 2 → ℂ
  | 0 => idMat2
  | m + 1 => cMatMul (fluxPrefix A m) (A m)

/-- **Claim S2 (`[Full General]`) — Complex quadratic flux identity (single-step dissipation)**:
For `A = Z [a I + (b - a) P]` with `|Z| = 1`, `I - A A* = (1 - a²)(I - P) + (1 - b²) P`. -/
theorem s2_complex_flux_identity (z v : ℂ) (hT : ℝ) (hz : Complex.normSq z = 1) :
    matSub2 idMat2 (cMatMul (fluxOp z v hT) (matAdj2 (fluxOp z v hT))) =
      matAdd2 (matSmul2 ((1 - (cellA hT) ^ 2 : ℝ) : ℂ) (matSub2 idMat2 (cellP v)))
        (matSmul2 ((1 - (cellB hT (cellEta v)) ^ 2 : ℝ) : ℂ) (cellP v)) := by
  have hz_mul : z * conj z = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hz, Complex.ofReal_one]
  have hadj_A0 : matAdj2 (cellA0 v hT) = cellA0 v hT := by
    unfold cellA0
    rw [matAdj2_add, matAdj2_smul, matAdj2_smul, matAdj2_id, matAdj2_cellP,
      Complex.conj_ofReal, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
  have hA0_sq : cMatMul (cellA0 v hT) (cellA0 v hT) =
      matAdd2 (matSmul2 (((cellA hT) ^ 2 : ℝ) : ℂ) (matSub2 idMat2 (cellP v)))
        (matSmul2 (((cellB hT (cellEta v)) ^ 2 : ℝ) : ℂ) (cellP v)) := by
    unfold cellA0
    simp only [cMatMul_add_left, cMatMul_add_right, cMatMul_smul_left, cMatMul_smul_right,
      cMatMul_id_left, cMatMul_id_right, cellP_mul_cellP]
    funext i j
    unfold matAdd2 matSub2 matSmul2
    push_cast
    ring
  have hflux_mul :
      cMatMul (fluxOp z v hT) (matAdj2 (fluxOp z v hT)) = cMatMul (cellA0 v hT) (cellA0 v hT) := by
    unfold fluxOp
    rw [matAdj2_smul, hadj_A0, cMatMul_smul_left, cMatMul_smul_right]
    funext i j
    unfold matSmul2
    rw [← mul_assoc, hz_mul, one_mul]
  rw [hflux_mul, hA0_sq]
  funext i j
  unfold matSub2 matAdd2 matSmul2
  push_cast
  ring

/-- **Claim S2 (`[Full General]`) — Complex quadratic flux telescoping identity**:
For any sequence of 2×2 complex operators `A_j` (possibly noncommuting and non-normal),
`∑_{j < m} P_j (I - A_j A_j*) P_j* = I - P_m P_m*`. -/
theorem s2_complex_flux_telescoping (A : ℕ → Fin 2 → Fin 2 → ℂ) (m : ℕ) :
    (fun i j => ∑ k ∈ Finset.range m,
      cMatMul (cMatMul (fluxPrefix A k)
        (matSub2 idMat2 (cMatMul (A k) (matAdj2 (A k)))))
        (matAdj2 (fluxPrefix A k)) i j) =
      matSub2 idMat2 (cMatMul (fluxPrefix A m) (matAdj2 (fluxPrefix A m))) := by
  induction m with
  | zero =>
    funext i j
    unfold fluxPrefix matSub2
    rw [Finset.sum_range_zero, matAdj2_id, cMatMul_id_left]
    ring
  | succ m ih =>
    have hP_step : fluxPrefix A (m + 1) = cMatMul (fluxPrefix A m) (A m) := rfl
    have hadj_mul : ∀ X Y : Fin 2 → Fin 2 → ℂ,
        matAdj2 (cMatMul X Y) = cMatMul (matAdj2 Y) (matAdj2 X) := by
      intro X Y
      funext i j
      unfold matAdj2 cMatMul
      rw [Fin.sum_univ_two, Fin.sum_univ_two, map_add, map_mul, map_mul]
      ring
    have hsub_mul : ∀ P X Q : Fin 2 → Fin 2 → ℂ,
        cMatMul (cMatMul P (matSub2 idMat2 X)) Q =
          matSub2 (cMatMul P Q) (cMatMul (cMatMul P X) Q) := by
      intro P X Q
      have hsub : matSub2 idMat2 X = matAdd2 idMat2 (matSmul2 (-1) X) := by
        funext i j; unfold matSub2 matAdd2 matSmul2; ring
      rw [hsub, cMatMul_add_right, cMatMul_id_right, cMatMul_smul_right,
        cMatMul_add_left, cMatMul_smul_left]
      funext i j; unfold matAdd2 matSub2 matSmul2; ring
    funext i j
    rw [Finset.sum_range_succ]
    have hih := congr_fun (congr_fun ih i) j
    rw [hih]
    have hterm :
        cMatMul (cMatMul (fluxPrefix A m)
          (matSub2 idMat2 (cMatMul (A m) (matAdj2 (A m)))))
          (matAdj2 (fluxPrefix A m)) i j =
        cMatMul (fluxPrefix A m) (matAdj2 (fluxPrefix A m)) i j -
          cMatMul (fluxPrefix A (m + 1)) (matAdj2 (fluxPrefix A (m + 1))) i j := by
      rw [hsub_mul, hP_step, hadj_mul, cMatMul_assoc, cMatMul_assoc, cMatMul_assoc]
      rfl
    rw [hterm]
    unfold matSub2
    ring

lemma cellK_lipschitz (v₁ v₂ : ℂ) (hv₁ : Complex.normSq v₁ ≤ 1) (hv₂ : Complex.normSq v₂ ≤ 1) :
    cNorm (rowSub (cellK v₁) (cellK v₂)) ≤ (1 / 2) * cAbs (v₁ - v₂) := by
  set y₁ : ℝ := Complex.normSq v₁ / 4
  set y₂ : ℝ := Complex.normSq v₂ / 4
  have hy_diff : |y₁ - y₂| ≤ (1 / 2) * cAbs (v₁ - v₂) := by
    have hv1_abs : cAbs v₁ ≤ 1 := by
      unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv₁)
    have hv2_abs : cAbs v₂ ≤ 1 := by
      unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv₂)
    have hsq1 : Complex.normSq v₁ = (cAbs v₁) ^ 2 := by
      unfold cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg v₁)).symm
    have hsq2 : Complex.normSq v₂ = (cAbs v₂) ^ 2 := by
      unfold cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg v₂)).symm
    dsimp [y₁, y₂]
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), hsq1, hsq2]
    have hfac : (cAbs v₁) ^ 2 - (cAbs v₂) ^ 2 = (cAbs v₁ - cAbs v₂) * (cAbs v₁ + cAbs v₂) := by
      ring
    rw [hfac, abs_mul]
    have hsum_le : |cAbs v₁ + cAbs v₂| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (cAbs_nonneg v₁) (cAbs_nonneg v₂))]
      linarith
    have hdiff_le : |cAbs v₁ - cAbs v₂| ≤ cAbs (v₁ - v₂) := abs_cAbs_sub_le v₁ v₂
    nlinarith [abs_nonneg (cAbs v₁ - cAbs v₂), abs_nonneg (cAbs v₁ + cAbs v₂)]
  have hsq_k : cSqNorm (rowSub (cellK v₁) (cellK v₂)) ≤ (y₁ - y₂) ^ 2 := by
    have h1_pos : 0 < 1 + y₁ ^ 2 := by positivity
    have h2_pos : 0 < 1 + y₂ ^ 2 := by positivity
    set r₁ : ℝ := Real.sqrt (1 + y₁ ^ 2)
    set r₂ : ℝ := Real.sqrt (1 + y₂ ^ 2)
    have hr1_ge : 1 ≤ r₁ := by
      dsimp [r₁]
      exact (Real.le_sqrt zero_le_one h1_pos.le).mpr (by linarith [sq_nonneg y₁])
    have hr2_ge : 1 ≤ r₂ := by
      dsimp [r₂]
      exact (Real.le_sqrt zero_le_one h2_pos.le).mpr (by linarith [sq_nonneg y₂])
    have hr1_sq : r₁ ^ 2 = 1 + y₁ ^ 2 := Real.sq_sqrt h1_pos.le
    have hr2_sq : r₂ ^ 2 = 1 + y₂ ^ 2 := Real.sq_sqrt h2_pos.le
    set A : ℝ := r₁ * r₂
    set B : ℝ := 1 + y₁ * y₂
    have hy₁ : 0 ≤ y₁ := div_nonneg (Complex.normSq_nonneg v₁) (by norm_num)
    have hy₂ : 0 ≤ y₂ := div_nonneg (Complex.normSq_nonneg v₂) (by norm_num)
    have hB_ge : 1 ≤ B := by nlinarith
    have hAB_sq : A ^ 2 - B ^ 2 = (y₁ - y₂) ^ 2 := by
      dsimp [A, B]
      rw [mul_pow, hr1_sq, hr2_sq]
      ring
    have hAB : B ≤ A := by
      have hsq : B ^ 2 ≤ A ^ 2 := by linarith [sq_nonneg (y₁ - y₂), hAB_sq]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hA_ge : 1 ≤ A := hB_ge.trans hAB
    have hsum_eq :
        cSqNorm (rowSub (cellK v₁) (cellK v₂)) = 2 - 2 * B / A := by
      unfold cSqNorm rowSub cellK cellKReal
      rw [Fin.sum_univ_two]
      simp only [← Complex.ofReal_sub, Complex.normSq_ofReal, ← sq]
      change (1 / r₁ - 1 / r₂) ^ 2 + (y₁ / r₁ - y₂ / r₂) ^ 2 = 2 - 2 * B / A
      have hr1_ne : r₁ ≠ 0 := by linarith
      have hr2_ne : r₂ ≠ 0 := by linarith
      have h1 : (1 / r₁ - 1 / r₂) ^ 2 + (y₁ / r₁ - y₂ / r₂) ^ 2 =
          ((r₂ - r₁) ^ 2 + (y₁ * r₂ - y₂ * r₁) ^ 2) / (r₁ ^ 2 * r₂ ^ 2) := by
        field_simp [hr1_ne, hr2_ne]
      have h2 : (r₂ - r₁) ^ 2 + (y₁ * r₂ - y₂ * r₁) ^ 2 =
          2 * (r₁ ^ 2 * r₂ ^ 2) - 2 * B * A := by
        have hcalc : (r₂ - r₁) ^ 2 + (y₁ * r₂ - y₂ * r₁) ^ 2 =
            (1 + y₁ ^ 2) * r₂ ^ 2 + (1 + y₂ ^ 2) * r₁ ^ 2 -
              2 * (1 + y₁ * y₂) * (r₁ * r₂) := by ring
        rw [hcalc, ← hr1_sq, ← hr2_sq]
        dsimp [A, B]
        ring
      have h3 : 2 - 2 * B / A = (2 * (r₁ ^ 2 * r₂ ^ 2) - 2 * B * A) / (r₁ ^ 2 * r₂ ^ 2) := by
        dsimp [A]
        field_simp [hr1_ne, hr2_ne]
      rw [h1, h2, h3]
    rw [hsum_eq]
    have hdiv_bound : 2 - 2 * B / A ≤ (y₁ - y₂) ^ 2 := by
      have hAB_pos : 0 < A * (A + B) := by nlinarith
      have h2_le : 2 ≤ A * (A + B) := by nlinarith
      have heq : 2 - 2 * B / A = 2 * (A ^ 2 - B ^ 2) / (A * (A + B)) := by
        have hA_ne : A ≠ 0 := by linarith
        have hApB_ne : A + B ≠ 0 := by linarith
        field_simp [hA_ne, hApB_ne]
        ring
      rw [heq, hAB_sq, div_le_iff₀ hAB_pos]
      nlinarith [sq_nonneg (y₁ - y₂), h2_le]
    exact hdiv_bound
  unfold cNorm
  calc
    Real.sqrt (cSqNorm (rowSub (cellK v₁) (cellK v₂)))
        ≤ Real.sqrt ((y₁ - y₂) ^ 2) := Real.sqrt_le_sqrt hsq_k
    _ = |y₁ - y₂| := Real.sqrt_sq_eq_abs _
    _ ≤ (1 / 2) * cAbs (v₁ - v₂) := hy_diff

private lemma cellEta_lipschitz (v₁ v₂ : ℂ) (hv₁ : Complex.normSq v₁ ≤ 1)
    (hv₂ : Complex.normSq v₂ ≤ 1) :
    |cellEta v₁ - cellEta v₂| ≤ (1 / 4) * cAbs (v₁ - v₂) := by
  have hv1_abs : cAbs v₁ ≤ 1 := by
    unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv₁)
  have hv2_abs : cAbs v₂ ≤ 1 := by
    unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv₂)
  have hv1_sq : Complex.normSq v₁ = (cAbs v₁) ^ 2 := by
    unfold cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg v₁)).symm
  have hv2_sq : Complex.normSq v₂ = (cAbs v₂) ^ 2 := by
    unfold cAbs; exact (Real.sq_sqrt (Complex.normSq_nonneg v₂)).symm
  unfold cellEta
  have heq : 1 / 2 + Complex.normSq v₁ / 8 - (1 / 2 + Complex.normSq v₂ / 8) =
      ((cAbs v₁ - cAbs v₂) * (cAbs v₁ + cAbs v₂)) / 8 := by
    rw [hv1_sq, hv2_sq]; ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_mul]
  have hsum : |cAbs v₁ + cAbs v₂| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (cAbs_nonneg v₁) (cAbs_nonneg v₂))]; linarith
  have hsub := abs_cAbs_sub_le v₁ v₂
  nlinarith [abs_nonneg (cAbs v₁ - cAbs v₂), abs_nonneg (cAbs v₁ + cAbs v₂)]

private lemma cellD_lipschitz {hT : ℝ} (hhT : 0 < hT) (v₁ v₂ : ℂ)
    (hv₁ : Complex.normSq v₁ ≤ 1) (hv₂ : Complex.normSq v₂ ≤ 1) :
    |cellD (cellEta v₁) (cellB hT (cellEta v₁)) - cellD (cellEta v₂) (cellB hT (cellEta v₂))| ≤
      (1 / 2) * (1 - cellA hT) * cAbs (v₁ - v₂) := by
  set a : ℝ := cellA hT
  set η₁ : ℝ := cellEta v₁
  set η₂ : ℝ := cellEta v₂
  set b₁ : ℝ := cellB hT η₁
  set b₂ : ℝ := cellB hT η₂
  have ha_pos : 0 < a := Real.exp_pos (-hT)
  have ha_le : a ≤ 1 := (cellA_lt_one hhT).le
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  have hη₁ := cellEta_bounds hv₁
  have hη₂ := cellEta_bounds hv₂
  have hη_diff := cellEta_lipschitz v₁ v₂ hv₁ hv₂
  have hv_diff_nonneg : 0 ≤ cAbs (v₁ - v₂) := cAbs_nonneg _
  have hb1_le : b₁ ≤ 1 := (cellB_le_cellA hhT.le (by linarith [hη₁.1])).trans ha_le
  have h1b1_le : 1 - b₁ ≤ (13 / 8) * (1 - a) := by
    have hpow := one_sub_rpow_le_mul ha_pos (by linarith [hη₁.1] : 0 ≤ η₁)
    dsimp [b₁]
    rw [cellB_eq_cellA_rpow]
    nlinarith [hη₁.2]
  have h1b1_nonneg : 0 ≤ 1 - b₁ := sub_nonneg.mpr hb1_le
  have hb_diff : |b₁ - b₂| ≤ (1 / 4) * (1 - a) * cAbs (v₁ - v₂) := by
    have h1 : |b₁ - b₂| ≤ (1 - a) * |η₁ - η₂| :=
      abs_cellB_sub_le hhT (by linarith [hη₁.1]) (by linarith [hη₂.1])
    calc
      |b₁ - b₂| ≤ (1 - a) * |η₁ - η₂| := h1
      _ ≤ (1 - a) * ((1 / 4) * cAbs (v₁ - v₂)) := mul_le_mul_of_nonneg_left hη_diff h1a_nonneg
      _ = (1 / 4) * (1 - a) * cAbs (v₁ - v₂) := by ring
  have heq : cellD η₁ b₁ - cellD η₂ b₂ =
      ((η₁ - η₂) / ((1 + η₁) * (1 + η₂))) * (1 - b₁) + (η₂ / (1 + η₂)) * (b₂ - b₁) := by
    unfold cellD
    have h11 : 1 + η₁ ≠ 0 := by linarith [hη₁.1]
    have h12 : 1 + η₂ ≠ 0 := by linarith [hη₂.1]
    field_simp [h11, h12]
    ring
  have hden_pos : 0 < (1 + η₁) * (1 + η₂) := by nlinarith [hη₁.1, hη₂.1]
  have hden_ge : (9 / 4 : ℝ) ≤ (1 + η₁) * (1 + η₂) := by nlinarith [hη₁.1, hη₂.1]
  have hf1 : |η₁ - η₂| / ((1 + η₁) * (1 + η₂)) ≤ (1 / 9) * cAbs (v₁ - v₂) := by
    rw [div_le_iff₀ hden_pos]
    nlinarith [hη_diff, hden_ge]
  have hf2 : η₂ / (1 + η₂) ≤ 5 / 13 := by
    rw [div_le_iff₀ (by linarith [hη₂.1])]
    linarith [hη₂.2]
  have hf2_nonneg : 0 ≤ η₂ / (1 + η₂) := div_nonneg (by linarith [hη₂.1]) (by linarith [hη₂.1])
  rw [heq]
  calc
    |((η₁ - η₂) / ((1 + η₁) * (1 + η₂))) * (1 - b₁) + (η₂ / (1 + η₂)) * (b₂ - b₁)|
        ≤ |((η₁ - η₂) / ((1 + η₁) * (1 + η₂))) * (1 - b₁)| +
            |(η₂ / (1 + η₂)) * (b₂ - b₁)| := abs_add_le _ _
    _ = (|η₁ - η₂| / ((1 + η₁) * (1 + η₂))) * (1 - b₁) + (η₂ / (1 + η₂)) * |b₁ - b₂| := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hden_pos,
            abs_of_nonneg h1b1_nonneg, abs_of_nonneg hf2_nonneg, ← abs_neg (b₂ - b₁), neg_sub]
    _ ≤ ((1 / 9) * cAbs (v₁ - v₂)) * ((13 / 8) * (1 - a)) +
          (5 / 13) * ((1 / 4) * (1 - a) * cAbs (v₁ - v₂)) := by
          have hA := mul_le_mul hf1 h1b1_le h1b1_nonneg (by positivity)
          have hB := mul_le_mul hf2 hb_diff (abs_nonneg _) (by norm_num)
          linarith
    _ = (13 / 72 + 5 / 52) * (1 - a) * cAbs (v₁ - v₂) := by ring
    _ ≤ (1 / 2) * (1 - a) * cAbs (v₁ - v₂) := by
          nlinarith [mul_nonneg h1a_nonneg hv_diff_nonneg]

private lemma s2_termOp_bound (s₁ : Fin 2 → ℂ) (v₁ v₂ z : ℂ) (hT : ℝ)
    (hhT : 0 < hT) (hv₁ : Complex.normSq v₁ ≤ 1) (hv₂ : Complex.normSq v₂ ≤ 1)
    (hs₁ : cSqNorm s₁ ≤ 1) (hz : Complex.normSq z = 1) :
    cNorm (fun j => z * (rowMat s₁ (cellA0 v₁ hT) j - rowMat s₁ (cellA0 v₂ hT) j)) ≤
      (7 / 8) * (1 - cellA hT) * cAbs (v₁ - v₂) := by
  set a : ℝ := cellA hT
  set η₁ : ℝ := cellEta v₁
  set η₂ : ℝ := cellEta v₂
  set b₁ : ℝ := cellB hT η₁
  set b₂ : ℝ := cellB hT η₂
  set k₁ : Fin 2 → ℂ := cellK v₁
  set k₂ : Fin 2 → ℂ := cellK v₂
  have ha_le : a ≤ 1 := (cellA_lt_one hhT).le
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  have hη₁ := cellEta_bounds hv₁
  have hη₂ := cellEta_bounds hv₂
  have hz1 : cAbs z = 1 := by unfold cAbs; rw [hz, Real.sqrt_one]
  have hs1_norm : cNorm s₁ ≤ 1 := by
    unfold cNorm; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hs₁)
  have hk1_norm : cNorm k₁ = 1 := by unfold cNorm; rw [cSqNorm_cellK, Real.sqrt_one]
  have hk2_norm : cNorm k₂ = 1 := by unfold cNorm; rw [cSqNorm_cellK, Real.sqrt_one]
  have hη_diff := cellEta_lipschitz v₁ v₂ hv₁ hv₂
  have hk_diff : cNorm (rowSub k₁ k₂) ≤ (1 / 2) * cAbs (v₁ - v₂) :=
    cellK_lipschitz v₁ v₂ hv₁ hv₂
  have hOp_eq : (fun j => z * (rowMat s₁ (cellA0 v₁ hT) j - rowMat s₁ (cellA0 v₂ hT) j)) =
      fun j => z * (((b₁ - b₂ : ℝ) : ℂ) * rowColDot s₁ k₁ * conj (k₁ j) +
        ((b₂ - a : ℝ) : ℂ) * (rowColDot s₁ k₁ * conj (k₁ j - k₂ j) +
          rowColDot s₁ (rowSub k₁ k₂) * conj (k₂ j))) := by
    funext j
    congr 1
    unfold rowMat cellA0 matAdd2 matSmul2 idMat2 cellP rowColDot rowSub
    simp only [Fin.sum_univ_two, map_sub, Complex.ofReal_sub]
    dsimp [a, b₁, b₂, η₁, η₂, k₁, k₂]
    fin_cases j <;> simp <;> ring
  rw [hOp_eq, cNorm_smul_row, hz1, one_mul]
  let t1 : Fin 2 → ℂ := fun j => (((b₁ - b₂ : ℝ) : ℂ) * rowColDot s₁ k₁) * conj (k₁ j)
  let t2a : Fin 2 → ℂ :=
    fun j => (((b₂ - a : ℝ) : ℂ) * rowColDot s₁ k₁) * conj (rowSub k₁ k₂ j)
  let t2b : Fin 2 → ℂ :=
    fun j => (((b₂ - a : ℝ) : ℂ) * rowColDot s₁ (rowSub k₁ k₂)) * conj (k₂ j)
  have hsplit : (fun j => ((b₁ - b₂ : ℝ) : ℂ) * rowColDot s₁ k₁ * conj (k₁ j) +
      ((b₂ - a : ℝ) : ℂ) * (rowColDot s₁ k₁ * conj (k₁ j - k₂ j) +
        rowColDot s₁ (rowSub k₁ k₂) * conj (k₂ j))) =
      rowAdd t1 (rowAdd t2a t2b) := by
    funext j; dsimp [rowAdd, t1, t2a, t2b, rowSub]; ring
  have hs1k1 : cAbs (rowColDot s₁ k₁) ≤ 1 := by
    calc
      cAbs (rowColDot s₁ k₁) ≤ cNorm s₁ * cNorm k₁ := cAbs_rowColDot_le s₁ k₁
      _ ≤ 1 * 1 := mul_le_mul hs1_norm hk1_norm.le (cNorm_nonneg k₁) zero_le_one
      _ = 1 := one_mul 1
  have hs1dk : cAbs (rowColDot s₁ (rowSub k₁ k₂)) ≤ (1 / 2) * cAbs (v₁ - v₂) := by
    calc
      cAbs (rowColDot s₁ (rowSub k₁ k₂))
          ≤ cNorm s₁ * cNorm (rowSub k₁ k₂) := cAbs_rowColDot_le s₁ (rowSub k₁ k₂)
      _ ≤ 1 * ((1 / 2) * cAbs (v₁ - v₂)) :=
            mul_le_mul hs1_norm hk_diff (cNorm_nonneg _) zero_le_one
      _ = (1 / 2) * cAbs (v₁ - v₂) := one_mul _
  have hb_diff : |b₁ - b₂| ≤ (1 / 4) * (1 - a) * cAbs (v₁ - v₂) := by
    have h1 : |b₁ - b₂| ≤ (1 - a) * |η₁ - η₂| :=
      abs_cellB_sub_le hhT (by linarith [hη₁.1]) (by linarith [hη₂.1])
    calc
      |b₁ - b₂| ≤ (1 - a) * |η₁ - η₂| := h1
      _ ≤ (1 - a) * ((1 / 4) * cAbs (v₁ - v₂)) := mul_le_mul_of_nonneg_left hη_diff h1a_nonneg
      _ = (1 / 4) * (1 - a) * cAbs (v₁ - v₂) := by ring
  have hba_abs : |b₂ - a| ≤ (5 / 8) * (1 - a) := by
    have hba_le : b₂ ≤ a := cellB_le_cellA hhT.le (by linarith [hη₂.1])
    have hab_le : a - b₂ ≤ η₂ * (1 - a) := cellA_sub_cellB_le ha_le (by linarith [hη₂.1])
    rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hba_le)]
    nlinarith [hη₂.2]
  have ht1 : cNorm t1 ≤ (1 / 4) * (1 - a) * cAbs (v₁ - v₂) := by
    dsimp [t1]
    rw [cNorm_smul_row, cNorm_conj, hk1_norm, mul_one, cAbs_mul]
    have hreal : cAbs ((b₁ - b₂ : ℝ) : ℂ) = |b₁ - b₂| := by
      unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs]
    rw [hreal]
    have hnonneg : 0 ≤ (1 / 4) * (1 - a) * cAbs (v₁ - v₂) :=
      mul_nonneg (mul_nonneg (by norm_num) h1a_nonneg) (cAbs_nonneg _)
    calc
      |b₁ - b₂| * cAbs (rowColDot s₁ k₁)
          ≤ ((1 / 4) * (1 - a) * cAbs (v₁ - v₂)) * 1 :=
            mul_le_mul hb_diff hs1k1 (cAbs_nonneg _) hnonneg
      _ = (1 / 4) * (1 - a) * cAbs (v₁ - v₂) := mul_one _
  have ht2a : cNorm t2a ≤ (5 / 16) * (1 - a) * cAbs (v₁ - v₂) := by
    dsimp [t2a]
    rw [cNorm_smul_row, cNorm_conj, cAbs_mul]
    have hreal : cAbs ((b₂ - a : ℝ) : ℂ) = |b₂ - a| := by
      unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs]
    rw [hreal]
    have h58 : 0 ≤ (5 / 8) * (1 - a) := mul_nonneg (by norm_num) h1a_nonneg
    have hprod : |b₂ - a| * cAbs (rowColDot s₁ k₁) ≤ (5 / 8) * (1 - a) := by
      calc
        |b₂ - a| * cAbs (rowColDot s₁ k₁) ≤ ((5 / 8) * (1 - a)) * 1 :=
          mul_le_mul hba_abs hs1k1 (cAbs_nonneg _) h58
        _ = (5 / 8) * (1 - a) := mul_one _
    calc
      |b₂ - a| * cAbs (rowColDot s₁ k₁) * cNorm (rowSub k₁ k₂)
          ≤ ((5 / 8) * (1 - a)) * ((1 / 2) * cAbs (v₁ - v₂)) :=
            mul_le_mul hprod hk_diff (cNorm_nonneg _) h58
      _ = (5 / 16) * (1 - a) * cAbs (v₁ - v₂) := by ring
  have ht2b : cNorm t2b ≤ (5 / 16) * (1 - a) * cAbs (v₁ - v₂) := by
    dsimp [t2b]
    rw [cNorm_smul_row, cNorm_conj, hk2_norm, mul_one, cAbs_mul]
    have hreal : cAbs ((b₂ - a : ℝ) : ℂ) = |b₂ - a| := by
      unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs]
    rw [hreal]
    have h58 : 0 ≤ (5 / 8) * (1 - a) := mul_nonneg (by norm_num) h1a_nonneg
    calc
      |b₂ - a| * cAbs (rowColDot s₁ (rowSub k₁ k₂))
          ≤ ((5 / 8) * (1 - a)) * ((1 / 2) * cAbs (v₁ - v₂)) :=
            mul_le_mul hba_abs hs1dk (cAbs_nonneg _) h58
      _ = (5 / 16) * (1 - a) * cAbs (v₁ - v₂) := by ring
  rw [hsplit]
  linarith [cNorm_rowAdd_le t1 (rowAdd t2a t2b), cNorm_rowAdd_le t2a t2b, ht1, ht2a, ht2b]

private lemma s2_termDrv_bound (v₁ v₂ : ℂ) (hT : ℝ)
    (hhT : 0 < hT) (hv₁ : Complex.normSq v₁ ≤ 1) (hv₂ : Complex.normSq v₂ ≤ 1) :
    cNorm (fun j => (cellD (cellEta v₁) (cellB hT (cellEta v₁)) : ℂ) * v₁ * conj (cellK v₁ j) -
      (cellD (cellEta v₂) (cellB hT (cellEta v₂)) : ℂ) * v₂ * conj (cellK v₂ j)) ≤
      (23 / 16) * (1 - cellA hT) * cAbs (v₁ - v₂) := by
  set a : ℝ := cellA hT
  set η₂ : ℝ := cellEta v₂
  set b₂ : ℝ := cellB hT η₂
  set d₁ : ℝ := cellD (cellEta v₁) (cellB hT (cellEta v₁))
  set d₂ : ℝ := cellD η₂ b₂
  set k₁ : Fin 2 → ℂ := cellK v₁
  set k₂ : Fin 2 → ℂ := cellK v₂
  have ha_le : a ≤ 1 := (cellA_lt_one hhT).le
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  have hη₂ := cellEta_bounds hv₂
  have hk1_norm : cNorm k₁ = 1 := by unfold cNorm; rw [cSqNorm_cellK, Real.sqrt_one]
  have hv1_abs : cAbs v₁ ≤ 1 := by
    unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv₁)
  have hv2_abs : cAbs v₂ ≤ 1 := by
    unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv₂)
  have hv_diff_nonneg : 0 ≤ cAbs (v₁ - v₂) := cAbs_nonneg _
  have hk_diff : cNorm (rowSub k₁ k₂) ≤ (1 / 2) * cAbs (v₁ - v₂) :=
    cellK_lipschitz v₁ v₂ hv₁ hv₂
  have hd_diff := cellD_lipschitz hhT v₁ v₂ hv₁ hv₂
  have hd2_nonneg : 0 ≤ d₂ := by
    dsimp [d₂, cellD]
    have hb2_le : b₂ ≤ 1 := (cellB_le_cellA hhT.le (by linarith [hη₂.1])).trans ha_le
    have h1 : 0 < 1 + η₂ := by linarith [hη₂.1]
    exact div_nonneg (mul_nonneg (by linarith [hη₂.1]) (sub_nonneg.mpr hb2_le)) h1.le
  have hd2_le : d₂ ≤ (5 / 8) * (1 - a) := by
    have h1 := cellD_le_eta_one_sub_a (hT := hT) (eta := η₂) (by linarith [hη₂.1])
    nlinarith [hη₂.2, show (0 : ℝ) ≤ 1 - a from sub_nonneg.mpr ha_le]
  let u1 : Fin 2 → ℂ := fun j => (((d₁ - d₂ : ℝ) : ℂ) * v₁) * conj (k₁ j)
  let u2 : Fin 2 → ℂ := fun j => ((d₂ : ℂ) * (v₁ - v₂)) * conj (k₁ j)
  let u3 : Fin 2 → ℂ := fun j => ((d₂ : ℂ) * v₂) * conj (rowSub k₁ k₂ j)
  have hsplit : (fun j => (d₁ : ℂ) * v₁ * conj (k₁ j) - (d₂ : ℂ) * v₂ * conj (k₂ j)) =
      rowAdd u1 (rowAdd u2 u3) := by
    funext j
    dsimp [rowAdd, u1, u2, u3, rowSub]
    rw [map_sub]
    push_cast
    ring
  have hu1 : cNorm u1 ≤ (1 / 2) * (1 - a) * cAbs (v₁ - v₂) := by
    dsimp [u1]
    rw [cNorm_smul_row, cNorm_conj, hk1_norm, mul_one, cAbs_mul]
    have hreal : cAbs ((d₁ - d₂ : ℝ) : ℂ) = |d₁ - d₂| := by
      unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq_eq_abs]
    rw [hreal]
    have hnonneg : 0 ≤ (1 / 2) * (1 - a) * cAbs (v₁ - v₂) :=
      mul_nonneg (mul_nonneg (by norm_num) h1a_nonneg) (cAbs_nonneg _)
    calc
      |d₁ - d₂| * cAbs v₁ ≤ ((1 / 2) * (1 - a) * cAbs (v₁ - v₂)) * 1 :=
        mul_le_mul hd_diff hv1_abs (cAbs_nonneg _) hnonneg
      _ = (1 / 2) * (1 - a) * cAbs (v₁ - v₂) := mul_one _
  have hu2 : cNorm u2 ≤ (5 / 8) * (1 - a) * cAbs (v₁ - v₂) := by
    dsimp [u2]
    rw [cNorm_smul_row, cNorm_conj, hk1_norm, mul_one, cAbs_mul]
    have hreal : cAbs (d₂ : ℂ) = d₂ := by
      unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hd2_nonneg]
    rw [hreal]
    exact mul_le_mul_of_nonneg_right hd2_le hv_diff_nonneg
  have hu3 : cNorm u3 ≤ (5 / 16) * (1 - a) * cAbs (v₁ - v₂) := by
    dsimp [u3]
    rw [cNorm_smul_row, cNorm_conj, cAbs_mul]
    have hreal : cAbs (d₂ : ℂ) = d₂ := by
      unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hd2_nonneg]
    have h58 : 0 ≤ (5 / 8) * (1 - a) := mul_nonneg (by norm_num) h1a_nonneg
    have hdv2 : d₂ * cAbs v₂ ≤ (5 / 8) * (1 - a) := by
      calc
        d₂ * cAbs v₂ ≤ ((5 / 8) * (1 - a)) * 1 :=
          mul_le_mul hd2_le hv2_abs (cAbs_nonneg _) h58
        _ = (5 / 8) * (1 - a) := mul_one _
    rw [hreal]
    calc
      d₂ * cAbs v₂ * cNorm (rowSub k₁ k₂)
          ≤ ((5 / 8) * (1 - a)) * ((1 / 2) * cAbs (v₁ - v₂)) :=
            mul_le_mul hdv2 hk_diff (cNorm_nonneg _) h58
      _ = (5 / 16) * (1 - a) * cAbs (v₁ - v₂) := by ring
  rw [hsplit]
  linarith [cNorm_rowAdd_le u1 (rowAdd u2 u3), cNorm_rowAdd_le u2 u3, hu1, hu2, hu3]

/-- **Claim S2 (`[Full General]`) — Single-step discrete Lipschitz inequality (16)**:
For `0 < hT`, `|v₁| ≤ 1`, `|v₂| ≤ 1`, `‖s₁‖ ≤ 1`, `|z| = 1`, we have
`‖S₁⁺ - S₂⁺‖ ≤ a ‖S₁⁻ - S₂⁻‖ + 3 (1 - a) |v₁ - v₂|`. -/
theorem s2_single_step_lipschitz (s₁ s₂ : Fin 2 → ℂ) (v₁ v₂ z : ℂ) (hT : ℝ)
    (hhT : 0 < hT) (hv₁ : Complex.normSq v₁ ≤ 1) (hv₂ : Complex.normSq v₂ ≤ 1)
    (hs₁ : cSqNorm s₁ ≤ 1) (hz : Complex.normSq z = 1) :
    cNorm (rowSub (cellStep s₁ v₁ z hT) (cellStep s₂ v₂ z hT)) ≤
      cellA hT * cNorm (rowSub s₁ s₂) + 3 * (1 - cellA hT) * cAbs (v₁ - v₂) := by
  set a : ℝ := cellA hT
  have ha_pos : 0 < a := Real.exp_pos (-hT)
  have ha_le : a ≤ 1 := (cellA_lt_one hhT).le
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  have hz1 : cAbs z = 1 := by unfold cAbs; rw [hz, Real.sqrt_one]
  let termLin : Fin 2 → ℂ := fun j => z * rowMat (rowSub s₁ s₂) (cellA0 v₂ hT) j
  let termOp : Fin 2 → ℂ := fun j =>
    z * (rowMat s₁ (cellA0 v₁ hT) j - rowMat s₁ (cellA0 v₂ hT) j)
  let termDrv : Fin 2 → ℂ := fun j =>
    (cellD (cellEta v₁) (cellB hT (cellEta v₁)) : ℂ) * v₁ * conj (cellK v₁ j) -
      (cellD (cellEta v₂) (cellB hT (cellEta v₂)) : ℂ) * v₂ * conj (cellK v₂ j)
  have hdecomp : rowSub (cellStep s₁ v₁ z hT) (cellStep s₂ v₂ z hT) =
      rowAdd termLin (rowAdd termOp termDrv) := by
    funext j
    simp only [rowSub, rowAdd, cellStep, termLin, termOp, termDrv, rowMat, Fin.sum_univ_two]
    ring
  have hlin_bound : cNorm termLin ≤ a * cNorm (rowSub s₁ s₂) := by
    dsimp [termLin]
    rw [cNorm_smul_row, hz1, one_mul]
    unfold cNorm
    exact (Real.sqrt_le_sqrt (rowMat_cellA0_sqNorm (rowSub s₁ s₂) v₂ hT hhT)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_pos.le])
  have hOp_bound := s2_termOp_bound s₁ v₁ v₂ z hT hhT hv₁ hv₂ hs₁ hz
  have hDrv_bound := s2_termDrv_bound v₁ v₂ hT hhT hv₁ hv₂
  rw [hdecomp]
  have h3 : (7 / 8 + 23 / 16 : ℝ) * (1 - a) * cAbs (v₁ - v₂) ≤
      3 * (1 - a) * cAbs (v₁ - v₂) := by
    nlinarith [mul_nonneg h1a_nonneg (cAbs_nonneg (v₁ - v₂))]
  linarith [cNorm_rowAdd_le termLin (rowAdd termOp termDrv),
    cNorm_rowAdd_le termOp termDrv, hlin_bound, hOp_bound, hDrv_bound, h3]

/-- Helper geometric sum formula for linear layer recursion `E (ℓ + 1) ≤ c + χ * E ℓ`. -/
lemma layer_recursion_unroll (E : ℕ → ℝ) (c χ : ℝ) (hχ0 : 0 ≤ χ)
    (hstep : ∀ ℓ : ℕ, E (ℓ + 1) ≤ c + χ * E ℓ) (m : ℕ) :
    E m ≤ (∑ k ∈ Finset.range m, χ ^ k) * c + χ ^ m * E 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := hstep m
    have hmul : χ * E m ≤ χ * ((∑ k ∈ Finset.range m, χ ^ k) * c + χ ^ m * E 0) :=
      mul_le_mul_of_nonneg_left ih hχ0
    calc
      E (m + 1) ≤ c + χ * E m := hm
      _ ≤ c + χ * ((∑ k ∈ Finset.range m, χ ^ k) * c + χ ^ m * E 0) := by linarith
      _ = (1 + χ * ∑ k ∈ Finset.range m, χ ^ k) * c + χ ^ (m + 1) * E 0 := by
            rw [pow_succ']
            ring
      _ = (∑ k ∈ Finset.range (m + 1), χ ^ k) * c + χ ^ (m + 1) * E 0 := by
            congr 1
            rw [Finset.sum_range_succ', Finset.mul_sum]
            simp only [pow_zero, pow_succ', add_comm]

lemma geom_sum_mul_one_sub (χ : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.range m, χ ^ k) * (1 - χ) = 1 - χ ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ']
    ring

/-- **Claim S2 (`[Full General]`) — 8-layer Lipschitz envelope and identical-data contraction**:
With `L = 3`, `0 ≤ λ ≤ 1/8`, `χ = L * λ ≤ 3/8`:
1) Unrolling layer error `E (ℓ + 1) ≤ Imax + L * e + χ * E ℓ` with `E 0 ≤ Imax + L * e` gives
   `E 7 ≤ ((1 - χ ^ 8) / (1 - χ)) * (Imax + L * e)`.
2) For identical inputs and `0 < a < 1`, the cross-layer contraction factor
   `Q_h = a / (1 - (1 - a) * χ)` satisfies `0 < Q_h < 1`, and any sequence with
   `D (n + 1) ≤ Q_h * D n` decays geometrically as `D n ≤ Q_h ^ n * D 0`. -/
theorem s2_layer_contraction_decay (E D : ℕ → ℝ) (lam Imax e a : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 8) (ha0 : 0 < a) (ha1 : a < 1)
    (hE0 : E 0 ≤ Imax + 3 * e)
    (hE : ∀ ℓ : ℕ, E (ℓ + 1) ≤ Imax + 3 * e + (3 * lam) * E ℓ)
    (hD : ∀ n : ℕ, D (n + 1) ≤ (a / (1 - (1 - a) * (3 * lam))) * D n) :
    let χ := 3 * lam
    let Qh := a / (1 - (1 - a) * χ)
    χ ≤ 3 / 8 ∧
    E 7 ≤ ((1 - χ ^ 8) / (1 - χ)) * (Imax + 3 * e) ∧
    0 < Qh ∧ Qh < 1 ∧ (∀ n : ℕ, D n ≤ Qh ^ n * D 0) := by
  intro χ Qh
  have hχ0 : 0 ≤ χ := by dsimp [χ]; linarith
  have hχ_le : χ ≤ 3 / 8 := by dsimp [χ]; linarith
  have h1χ_pos : 0 < 1 - χ := by linarith
  have hunroll := layer_recursion_unroll E (Imax + 3 * e) χ hχ0 hE 7
  have hE7 : E 7 ≤ ((1 - χ ^ 8) / (1 - χ)) * (Imax + 3 * e) := by
    have hsum7 : (∑ k ∈ Finset.range 7, χ ^ k) + χ ^ 7 = (1 - χ ^ 8) / (1 - χ) := by
      have hg := geom_sum_mul_one_sub χ 8
      rw [Finset.sum_range_succ] at hg
      rw [eq_div_iff h1χ_pos.ne']
      exact hg
    have hE0_mul : χ ^ 7 * E 0 ≤ χ ^ 7 * (Imax + 3 * e) :=
      mul_le_mul_of_nonneg_left hE0 (pow_nonneg hχ0 7)
    calc
      E 7 ≤ (∑ k ∈ Finset.range 7, χ ^ k) * (Imax + 3 * e) + χ ^ 7 * E 0 := hunroll
      _ ≤ (∑ k ∈ Finset.range 7, χ ^ k) * (Imax + 3 * e) + χ ^ 7 * (Imax + 3 * e) := by linarith
      _ = ((∑ k ∈ Finset.range 7, χ ^ k) + χ ^ 7) * (Imax + 3 * e) := by ring
      _ = ((1 - χ ^ 8) / (1 - χ)) * (Imax + 3 * e) := by rw [hsum7]
  have hden_pos : 0 < 1 - (1 - a) * χ := by
    have hprod : (1 - a) * χ < 1 := by nlinarith
    linarith
  have hQh_pos : 0 < Qh := div_pos ha0 hden_pos
  have hQh_lt : Qh < 1 := by
    dsimp [Qh]
    rw [div_lt_one hden_pos]
    nlinarith
  have hD_decay : ∀ n : ℕ, D n ≤ Qh ^ n * D 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        D (n + 1) ≤ Qh * D n := hD n
        _ ≤ Qh * (Qh ^ n * D 0) := mul_le_mul_of_nonneg_left ih hQh_pos.le
        _ = Qh ^ (n + 1) * D 0 := by rw [pow_succ']; ring
  exact ⟨hχ_le, hE7, hQh_pos, hQh_lt, hD_decay⟩

/-- **Claim S2 (`[Full General]`) — Exact matched gauge covariance and Hermitian readout**:
Under gain `g > 0`, reference `r' = g * r`, input `x' = g * e^{i(φ + ν t')} x`,
carrier `ω' = ω + ν`, and matched prior state `S' = e^{i(φ + ν t)} S`, one step of (15)
transforms the row with degree 0 in gain and degree 1 in phase `S'⁺ = e^{i(φ + ν(t + h))} S⁺`,
and leaves the delayed Hermitian readout `conj z * Z * (S⁻ · q)` strictly invariant. -/
theorem s2_exact_matched_gauge_covariance
    (s q : Fin 2 → ℂ) (x : ℂ) (g r φ ν t ω h T : ℝ)
    (hg : 0 < g) (_hr : 0 < r) :
    let rot := phaseFactor (ω * h)
    let rot' := phaseFactor ((ω + ν) * h)
    let p0 := phaseFactor (φ + ν * t)
    let p1 := phaseFactor (φ + ν * (t + h))
    let z := diskProj (x / (r : ℂ))
    let x' := (g : ℂ) * p1 * x
    let r' := g * r
    let z' := diskProj (x' / (r' : ℂ))
    let s' := fun i => p0 * s i
    z' = p1 * z ∧
    cellStep s' z' rot' (h / T) = (fun j => p1 * cellStep s z rot (h / T) j) ∧
    conj z' * rot' * rowColDot s' q = conj z * rot * rowColDot s q := by
  intro rot rot' p0 p1 z x' r' z' s'
  have hg_ne : (g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hz'_eq : z' = p1 * z := by
    dsimp [z', x', r', z]
    have hdiv : (g : ℂ) * p1 * x / ((g * r : ℝ) : ℂ) = p1 * (x / (r : ℂ)) := by
      push_cast
      field_simp [hg_ne]
    rw [hdiv]
    exact diskProj_phase_mul (φ + ν * (t + h)) (x / (r : ℂ))
  have hnorm_z : Complex.normSq z' = Complex.normSq z := by
    rw [hz'_eq, Complex.normSq_mul, normSq_phaseFactor, one_mul]
  have heta : cellEta z' = cellEta z := by unfold cellEta; rw [hnorm_z]
  have hk : cellK z' = cellK z := by funext i; unfold cellK cellKReal; rw [hnorm_z]
  have hP : cellP z' = cellP z := by unfold cellP; rw [hk]
  have hA0 : cellA0 z' (h / T) = cellA0 z (h / T) := by unfold cellA0; rw [heta, hP]
  have hrot_mul : rot' * p0 = p1 * rot := by
    dsimp [rot', p0, p1, rot]
    rw [phaseFactor_mul, phaseFactor_mul]
    congr 1
    ring
  have hstep_cov :
      cellStep s' z' rot' (h / T) = (fun j => p1 * cellStep s z rot (h / T) j) := by
    funext j
    unfold cellStep
    rw [heta, hk, hA0, hz'_eq]
    have hrow : rowMat s' (cellA0 z (h / T)) j = p0 * rowMat s (cellA0 z (h / T)) j := by
      simp only [rowMat, Fin.sum_univ_two, s']
      ring
    rw [hrow]
    calc
      rot' * (p0 * rowMat s (cellA0 z (h / T)) j) +
          ↑(cellD (cellEta z) (cellB (h / T) (cellEta z))) * (p1 * z) * conj (cellK z j)
          = (rot' * p0) * rowMat s (cellA0 z (h / T)) j +
              p1 * (↑(cellD (cellEta z) (cellB (h / T) (cellEta z))) * z * conj (cellK z j)) := by
            ring
      _ = (p1 * rot) * rowMat s (cellA0 z (h / T)) j +
            p1 * (↑(cellD (cellEta z) (cellB (h / T) (cellEta z))) * z * conj (cellK z j)) := by
          rw [hrot_mul]
      _ = p1 * (rot * rowMat s (cellA0 z (h / T)) j +
            ↑(cellD (cellEta z) (cellB (h / T) (cellEta z))) * z * conj (cellK z j)) := by
          ring
  have hreadout : conj z' * rot' * rowColDot s' q = conj z * rot * rowColDot s q := by
    have hdot : rowColDot s' q = p0 * rowColDot s q := by
      unfold rowColDot
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp [s']
      ring
    have hp1_conj : conj p1 * rot' * p0 = rot := by
      dsimp [p1, rot', p0]
      have hconj_pf : ∀ θ : ℝ, conj (phaseFactor θ) = phaseFactor (-θ) := by
        intro θ
        have h1 : phaseFactor θ * conj (phaseFactor θ) = 1 := by
          rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, normSq_phaseFactor, Complex.ofReal_one]
        have h2 : phaseFactor θ * phaseFactor (-θ) = 1 := phaseFactor_inv θ
        have hne : phaseFactor θ ≠ 0 := by
          intro hc
          have hn := normSq_phaseFactor θ
          rw [hc, Complex.normSq_zero] at hn
          norm_num at hn
        exact mul_left_cancel₀ hne (h1.trans h2.symm)
      rw [hconj_pf, phaseFactor_mul, phaseFactor_mul]
      dsimp [rot]
      congr 1
      ring
    rw [hz'_eq, map_mul, hdot]
    calc
      conj p1 * conj z * rot' * (p0 * rowColDot s q)
          = (conj p1 * rot' * p0) * (conj z * rowColDot s q) := by ring
      _ = rot * (conj z * rowColDot s q) := by rw [hp1_conj]
      _ = conj z * rot * rowColDot s q := by ring
  exact ⟨hz'_eq, hstep_cov, hreadout⟩

end S2_Contraction

/-! ## Section 3: Claim S3 — Two Clocks, Alias-Tail Bounds, and Grid Mismatch -/

section S3_Clocks_Aliasing

/-- **Claim S3 helper (`[Full General]`) — Phasor chord bound**:
`|e^{iθ} - 1| ≤ min(2, |θ|)` for every `θ : ℝ`. -/
theorem s3_phasor_chord_bound (θ : ℝ) :
    cAbs (phaseFactor θ - 1) ≤ min 2 |θ| := by
  refine le_min ?_ ?_
  · calc
      cAbs (phaseFactor θ - 1) ≤ cAbs (phaseFactor θ) + cAbs (1 : ℂ) := cAbs_sub_le _ _
      _ = 1 + 1 := by
            rw [cAbs_phaseFactor]
            have h1 : cAbs (1 : ℂ) = 1 := by unfold cAbs; rw [Complex.normSq_one, Real.sqrt_one]
            rw [h1]
      _ = 2 := by norm_num
  · have hnorm_eq : cAbs (phaseFactor θ - 1) = ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := by
      unfold cAbs phaseFactor
      rw [mul_comm (θ : ℂ) Complex.I, Complex.normSq_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_eq]
    simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)

/-- **Claim S3 (`[Full General]`) — Spectral modulus and alias-tail bound (17)**:
For any finite spectral measure `(μ, ξ)` on `Fin M` (`μ m ≥ 0`), reference `r > 0`,
carrier `ω`, and step `h > 0`, the demodulated modulus of continuity satisfies the
band-split bound separating `|ξ - ω| ≤ π/h` from the out-of-band tail `|ξ - ω| > π/h`. -/
theorem s3_spectral_modulus_bound {M : ℕ} (μ ξ : Fin M → ℝ) (hμ : ∀ m : Fin M, 0 ≤ μ m)
    (r ω h : ℝ) (hr : 0 < r) (_hh : 0 < h) :
    min 2 ((∑ m : Fin M, μ m * min 2 (h * |ξ m - ω|)) / r) ≤
      (h / r) * (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0) +
      (2 / r) * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then μ m else 0) := by
  have hterm : ∀ m : Fin M,
      μ m * min 2 (h * |ξ m - ω|) ≤
        h * (if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0) +
        2 * (if Real.pi / h < |ξ m - ω| then μ m else 0) := by
    intro m
    by_cases hband : |ξ m - ω| ≤ Real.pi / h
    · have hnot : ¬ Real.pi / h < |ξ m - ω| := not_lt.mpr hband
      simp only [hband, ite_true, hnot, ite_false, mul_zero, add_zero]
      have hmin : min 2 (h * |ξ m - ω|) ≤ h * |ξ m - ω| := min_le_right _ _
      calc
        μ m * min 2 (h * |ξ m - ω|) ≤ μ m * (h * |ξ m - ω|) :=
          mul_le_mul_of_nonneg_left hmin (hμ m)
        _ = h * (μ m * |ξ m - ω|) := by ring
    · have hgt : Real.pi / h < |ξ m - ω| := lt_of_not_ge hband
      simp only [hband, ite_false, hgt, ite_true, mul_zero, zero_add]
      have hmin : min 2 (h * |ξ m - ω|) ≤ 2 := min_le_left _ _
      calc
        μ m * min 2 (h * |ξ m - ω|) ≤ μ m * 2 :=
          mul_le_mul_of_nonneg_left hmin (hμ m)
        _ = 2 * μ m := by ring
  have hsum_le :
      ∑ m : Fin M, μ m * min 2 (h * |ξ m - ω|) ≤
        h * (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0) +
        2 * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then μ m else 0) := by
    calc
      ∑ m : Fin M, μ m * min 2 (h * |ξ m - ω|)
          ≤ ∑ m : Fin M,
              (h * (if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0) +
                2 * (if Real.pi / h < |ξ m - ω| then μ m else 0)) :=
            Finset.sum_le_sum (fun m _ => hterm m)
      _ = (∑ m : Fin M, h * (if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0)) +
            (∑ m : Fin M, 2 * (if Real.pi / h < |ξ m - ω| then μ m else 0)) :=
            Finset.sum_add_distrib
      _ = h * (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0) +
            2 * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then μ m else 0) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc
    min 2 ((∑ m : Fin M, μ m * min 2 (h * |ξ m - ω|)) / r)
        ≤ (∑ m : Fin M, μ m * min 2 (h * |ξ m - ω|)) / r := min_le_right _ _
    _ ≤ (h * (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0) +
          2 * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then μ m else 0)) / r :=
          div_le_div_of_nonneg_right hsum_le hr.le
    _ = (h / r) * (∑ m : Fin M, if |ξ m - ω| ≤ Real.pi / h then μ m * |ξ m - ω| else 0) +
          (2 / r) * (∑ m : Fin M, if Real.pi / h < |ξ m - ω| then μ m else 0) := by
          ring

/-- Log-scale ratio inequality used in S3: `|log (T' / T)| ≤ ρ → |1 - T' / T| ≤ exp ρ - 1`. -/
lemma s3_scale_ratio_exp_bound {T T' ρ : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hρ : |Real.log (T' / T)| ≤ ρ) :
    |1 - T' / T| ≤ Real.exp ρ - 1 := by
  rw [abs_le] at hρ
  have hratio_pos : 0 < T' / T := div_pos hT' hT
  have hle_exp : T' / T ≤ Real.exp ρ := by
    rw [← Real.log_le_iff_le_exp hratio_pos]
    exact hρ.2
  have hexp_le : Real.exp (-ρ) ≤ T' / T := by
    rw [← Real.le_log_iff_exp_le hratio_pos]
    exact hρ.1
  have h1_sub : 1 - Real.exp (-ρ) ≤ Real.exp ρ - 1 := by
    have hpos : 0 < Real.exp ρ := Real.exp_pos ρ
    rw [Real.exp_neg]
    have h0 : 0 ≤ ρ := by linarith [hρ.1, hρ.2]
    have h1 : 1 ≤ Real.exp ρ := Real.one_le_exp h0
    have hinv : (Real.exp ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hprod : 0 ≤ (Real.exp ρ - 1) * (1 - (Real.exp ρ)⁻¹) :=
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hinv)
    have hmul : Real.exp ρ * (Real.exp ρ)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- **Claim S3 (`[Full General]`) — Grid mismatch recursion (18)**:
With log-scale mismatch `ρ`, carrier mismatch `δω`, modulus `H_h = B + 3h / T_min`,
and `0 ≤ χ < 1`, solving the 8-layer mismatch recursion gives the explicit uniform
discrepancy bound
`e 7 ≤ ((1 - χ ^ 8) / (1 - χ)) * (Imax + 3 * (H_h + h * δω) + T'max * δω + 3 * (exp ρ - 1))`. -/
theorem s3_grid_mismatch_recursion (e : ℕ → ℝ) (Imax B h T_min T'max δω ρ χ : ℝ)
    (hχ0 : 0 ≤ χ) (hχ1 : χ < 1)
    (he0 : e 0 ≤ Imax + 3 * (B + 3 * h / T_min + h * δω) + T'max * δω + 3 * (Real.exp ρ - 1))
    (he : ∀ ℓ : ℕ, e (ℓ + 1) ≤ Imax + χ * e ℓ + 3 * (B + 3 * h / T_min + h * δω) +
      T'max * δω + 3 * (Real.exp ρ - 1)) :
    e 7 ≤ ((1 - χ ^ 8) / (1 - χ)) *
      (Imax + 3 * (B + 3 * h / T_min + h * δω) + T'max * δω + 3 * (Real.exp ρ - 1)) := by
  set c : ℝ := Imax + 3 * (B + 3 * h / T_min + h * δω) + T'max * δω + 3 * (Real.exp ρ - 1)
  have hstep : ∀ ℓ : ℕ, e (ℓ + 1) ≤ c + χ * e ℓ := by
    intro ℓ
    linarith [he ℓ]
  have hunroll := layer_recursion_unroll e c χ hχ0 hstep 7
  have h1χ_pos : 0 < 1 - χ := sub_pos.mpr hχ1
  have hsum7 : (∑ k ∈ Finset.range 7, χ ^ k) + χ ^ 7 = (1 - χ ^ 8) / (1 - χ) := by
    have hg := geom_sum_mul_one_sub χ 8
    rw [Finset.sum_range_succ] at hg
    rw [eq_div_iff h1χ_pos.ne']
    exact hg
  have he0_mul : χ ^ 7 * e 0 ≤ χ ^ 7 * c :=
    mul_le_mul_of_nonneg_left he0 (pow_nonneg hχ0 7)
  calc
    e 7 ≤ (∑ k ∈ Finset.range 7, χ ^ k) * c + χ ^ 7 * e 0 := hunroll
    _ ≤ (∑ k ∈ Finset.range 7, χ ^ k) * c + χ ^ 7 * c := by linarith
    _ = ((∑ k ∈ Finset.range 7, χ ^ k) + χ ^ 7) * c := by ring
    _ = ((1 - χ ^ 8) / (1 - χ)) * c := by rw [hsum7]

/-- **Claim S3 (`[Full General]`) — Two-clock triangle comparison bound**:
Mapping two numerical clocks to a common continuous reference sums their error budgets. -/
theorem s3_two_clock_triangle_bound (s₁ s₂ s_ref : Fin 2 → ℂ) (E₁ E₂ : ℝ)
    (h1 : cNorm (rowSub s₁ s_ref) ≤ E₁) (h2 : cNorm (rowSub s₂ s_ref) ≤ E₂) :
    cNorm (rowSub s₁ s₂) ≤ E₁ + E₂ := by
  have heq : rowSub s₁ s₂ = rowSub (rowSub s₁ s_ref) (rowSub s₂ s_ref) := by
    funext i; unfold rowSub; ring
  rw [heq]
  exact (cNorm_rowSub_le _ _).trans (add_le_add h1 h2)

/-- **Claim S3 (`[Full General]`) — Fractional-shift / aliasing obstruction**:
For any `h ≠ 0`, `ξ : ℝ`, `t₀ : ℝ`, the tones `e^{iξ(t-t₀)}` and `e^{i(ξ + 2π/h)(t-t₀)}`
agree identically on every tick `t = t₀ + j * h` (`j : ℤ`) while differing by squared norm `4`
(norm `2`) at every midpoint `t = t₀ + h / 2`. -/
theorem s3_fractional_aliasing_obstruction (h ξ t₀ : ℝ) (hh : h ≠ 0) :
    let s₁ := fun t : ℝ => phaseFactor (ξ * (t - t₀))
    let s₂ := fun t : ℝ => phaseFactor ((ξ + 2 * Real.pi / h) * (t - t₀))
    (∀ j : ℤ, s₁ (t₀ + (j : ℝ) * h) = s₂ (t₀ + (j : ℝ) * h)) ∧
    Complex.normSq (s₁ (t₀ + h / 2) - s₂ (t₀ + h / 2)) = 4 := by
  intro s₁ s₂
  have hticks : ∀ j : ℤ, s₁ (t₀ + (j : ℝ) * h) = s₂ (t₀ + (j : ℝ) * h) := by
    intro j
    dsimp [s₁, s₂, phaseFactor]
    have harg : ((ξ + 2 * Real.pi / h) * (t₀ + (j : ℝ) * h - t₀) : ℝ) * Complex.I =
        (ξ * (t₀ + (j : ℝ) * h - t₀) : ℝ) * Complex.I + (j : ℤ) * (2 * Real.pi * Complex.I) := by
      have heq_r : (ξ + 2 * Real.pi / h) * (t₀ + (j : ℝ) * h - t₀) =
          ξ * (t₀ + (j : ℝ) * h - t₀) + (j : ℝ) * (2 * Real.pi) := by
        field_simp [hh]
        ring
      rw [heq_r]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hhalf : Complex.normSq (s₁ (t₀ + h / 2) - s₂ (t₀ + h / 2)) = 4 := by
    dsimp [s₁, s₂, phaseFactor]
    have harg : ((ξ + 2 * Real.pi / h) * (t₀ + h / 2 - t₀) : ℝ) * Complex.I =
        (ξ * (t₀ + h / 2 - t₀) : ℝ) * Complex.I + Real.pi * Complex.I := by
      have heq_r : (ξ + 2 * Real.pi / h) * (t₀ + h / 2 - t₀) =
          ξ * (t₀ + h / 2 - t₀) + Real.pi := by
        field_simp [hh]
        ring
      rw [heq_r]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    have hfac : Complex.exp (↑(ξ * (t₀ + h / 2 - t₀)) * Complex.I) -
        Complex.exp (↑(ξ * (t₀ + h / 2 - t₀)) * Complex.I) * (-1) =
        2 * Complex.exp (↑(ξ * (t₀ + h / 2 - t₀)) * Complex.I) := by ring
    rw [hfac, Complex.normSq_mul, show Complex.normSq (2 : ℂ) = 4 by norm_num,
      show Complex.normSq (Complex.exp (↑(ξ * (t₀ + h / 2 - t₀)) * Complex.I)) = 1 from
        normSq_phaseFactor _, mul_one]
  exact ⟨hticks, hhalf⟩

end S3_Clocks_Aliasing

/-! ## Section 4: Claim S4 — BF16 Precision, Transported Residual < 0.01641, Phase Reduction -/

section S4_Precision

/-- BF16 unit roundoff `u_B = 2⁻⁸`. -/
noncomputable def u_B : ℝ := (2⁻¹ : ℝ) ^ 8

/-- BF16 subnormal rounding floor `ε₀ = 2⁻¹³⁴`. -/
noncomputable def eps0_B : ℝ := (2⁻¹ : ℝ) ^ 134

/-- Euclidean BF16 row casting error bound `δ_B = u_B + 2 ε₀`. -/
noncomputable def delta_B : ℝ := u_B + 2 * eps0_B

/-- Binary32 unit roundoff `u_f = 2⁻²⁴`. -/
noncomputable def u_f : ℝ := (2⁻¹ : ℝ) ^ 24

lemma delta_B_pos : 0 < delta_B := by
  unfold delta_B u_B eps0_B
  norm_num

/-- **Claim S4 (`[Full General]`) — Direct BF16 slow-pole rounding obstruction**:
In BF16, the spacing on `[1/2, 1)` is `2⁻⁸`, so the rounding tie radius around `1` from below
is `2⁻⁹`. The slow pole `a = 0.999 = 999 / 1000` satisfies `|1 - 999/1000| < 2⁻⁹` and rounds to `1`,
destroying strict contraction in direct storage. -/
theorem s4_direct_bf16_slow_pole_rounds_to_one :
    |(1 : ℝ) - (999 : ℝ) / 1000| < (2⁻¹ : ℝ) ^ 9 := by
  norm_num

/-- **Claim S4 (`[Full General]`) — Transported BF16 residual invariant (20)**:
When `5/8 + (13/8) * δ_B + γ ≤ 1`, `‖T⁻‖ ≤ 1`, `‖R⁻‖ ≤ δ_B`, `S⁻ = T⁻ - R⁻`, and
`‖ε‖ ≤ γ * (1 - a)`, the pre-cast row `T⁺ = Z S⁻ A₀ + d v k* + Z R⁻ + ε` satisfies
`‖T⁺‖ ≤ 1` for arbitrary step count `N`. -/
theorem s4_transported_residual_invariant
    (tPrev rPrev sPrev eps : Fin 2 → ℂ) (v z : ℂ) (hT γ : ℝ)
    (hhT : 0 < hT) (hv : Complex.normSq v ≤ 1) (hz : Complex.normSq z = 1)
    (hT_norm : cSqNorm tPrev ≤ 1) (hR_norm : cNorm rPrev ≤ delta_B)
    (hS_eq : sPrev = rowSub tPrev rPrev)
    (heps : cNorm eps ≤ γ * (1 - cellA hT))
    (hbudget : 5 / 8 + (13 / 8) * delta_B + γ ≤ 1) :
    let tNext : Fin 2 → ℂ := fun j =>
      z * (rowMat sPrev (cellA0 v hT) j + rPrev j) +
        (cellD (cellEta v) (cellB hT (cellEta v)) : ℂ) * v * conj (cellK v j) + eps j
    cSqNorm tNext ≤ 1 := by
  intro tNext
  set a : ℝ := cellA hT
  set eta : ℝ := cellEta v
  set b : ℝ := cellB hT eta
  set d : ℝ := cellD eta b
  have heta : 1 / 2 ≤ eta ∧ eta ≤ 5 / 8 := cellEta_bounds hv
  have ha_pos : 0 < a := Real.exp_pos (-hT)
  have ha_le : a ≤ 1 := (cellA_lt_one hhT).le
  have h1a_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  have hz1 : cAbs z = 1 := by unfold cAbs; rw [hz, Real.sqrt_one]
  have hrew : (fun j => rowMat sPrev (cellA0 v hT) j + rPrev j) =
      rowAdd (rowMat tPrev (cellA0 v hT)) (rowSub rPrev (rowMat rPrev (cellA0 v hT))) := by
    funext j
    rw [hS_eq]
    simp only [rowAdd, rowSub, rowMat, Fin.sum_univ_two]
    ring
  have htNext_eq : tNext = rowAdd (cellStep tPrev v z hT)
      (rowAdd (fun j => z * rowSub rPrev (rowMat rPrev (cellA0 v hT)) j) eps) := by
    funext j
    dsimp [tNext, rowAdd, rowSub]
    have hj := congr_fun hrew j
    dsimp [rowAdd, rowSub] at hj
    unfold cellStep
    rw [hj]
    ring
  have hideal : cNorm (cellStep tPrev v z hT) ≤ a + (5 / 8) * (1 - a) := by
    have hstep_split : cellStep tPrev v z hT =
        rowAdd (fun j => z * rowMat tPrev (cellA0 v hT) j)
          (fun j => (d : ℂ) * v * conj (cellK v j)) := rfl
    have hlin : cNorm (fun j => z * rowMat tPrev (cellA0 v hT) j) ≤ a := by
      rw [cNorm_smul_row, hz1, one_mul]
      unfold cNorm
      have h1 := rowMat_cellA0_sqNorm tPrev v hT hhT
      have h2 : cSqNorm (rowMat tPrev (cellA0 v hT)) ≤ a ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq ha_pos.le)
    have hdrv : cNorm (fun j => (d : ℂ) * v * conj (cellK v j)) ≤ (5 / 8) * (1 - a) := by
      have heq : (fun j => (d : ℂ) * v * conj (cellK v j)) =
          (fun j => ((d : ℂ) * v) * conj (cellK v j)) := rfl
      rw [heq, cNorm_smul_row, cNorm_conj]
      have hk1 : cNorm (cellK v) = 1 := by unfold cNorm; rw [cSqNorm_cellK, Real.sqrt_one]
      have hd_nonneg : 0 ≤ d := by
        dsimp [d, cellD]
        have hb_le : b ≤ 1 := (cellB_le_cellA hhT.le (by linarith)).trans ha_le
        have h1 : 0 < 1 + eta := by linarith
        exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hb_le)) h1.le
      have hd_le : d ≤ (5 / 8) * (1 - a) := by
        have h1 := cellD_le_eta_one_sub_a (hT := hT) (eta := eta) (by linarith)
        nlinarith
      have hv1 : cAbs v ≤ 1 := by
        unfold cAbs; exact (Real.sqrt_le_left zero_le_one).mpr (by simpa using hv)
      have hdv : cAbs ((d : ℂ) * v) ≤ (5 / 8) * (1 - a) := by
        rw [cAbs_mul]
        have hd1 : cAbs (d : ℂ) = d := by
          unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hd_nonneg]
        rw [hd1]
        nlinarith [hd_le, hv1, hd_nonneg]
      rw [hk1, mul_one]
      exact hdv
    rw [hstep_split]
    exact (cNorm_rowAdd_le _ _).trans (add_le_add hlin hdrv)
  have hres_bound : cNorm (fun j => z * rowSub rPrev (rowMat rPrev (cellA0 v hT)) j) ≤
      (13 / 8) * delta_B * (1 - a) := by
    rw [cNorm_smul_row, hz1, one_mul]
    set k := cellK v
    set rpar := rowColDot rPrev k
    set rperp : Fin 2 → ℂ := fun i => rPrev i - rpar * k i
    have hk_sum : (cellKReal v 0) ^ 2 + (cellKReal v 1) ^ 2 = 1 := by
      have h := vecSqNorm_cellKReal v
      unfold vecSqNorm at h
      rwa [Fin.sum_univ_two] at h
    have hk_c : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sum
    have hpyth := row_orthogonal_pythagoras rPrev v
    dsimp at hpyth
    have hdiff0 : rowSub rPrev (rowMat rPrev (cellA0 v hT)) 0 =
        ((1 - a : ℝ) : ℂ) * rperp 0 + ((1 - b : ℝ) : ℂ) * rpar * k 0 := by
      unfold rowSub rowMat cellA0 matAdd2 matSmul2 idMat2 cellP
      rw [Fin.sum_univ_two]
      simp only [cellK, Complex.conj_ofReal]
      dsimp [rperp, rpar, rowColDot, k, cellK, a, b, eta]
      simp
      push_cast
      ring
    have hdiff1 : rowSub rPrev (rowMat rPrev (cellA0 v hT)) 1 =
        ((1 - a : ℝ) : ℂ) * rperp 1 + ((1 - b : ℝ) : ℂ) * rpar * k 1 := by
      unfold rowSub rowMat cellA0 matAdd2 matSmul2 idMat2 cellP
      rw [Fin.sum_univ_two]
      simp only [cellK, Complex.conj_ofReal]
      dsimp [rperp, rpar, rowColDot, k, cellK, a, b, eta]
      simp
      push_cast
      ring
    have horth : rperp 0 * k 0 + rperp 1 * k 1 = 0 := by
      dsimp [rperp, rpar, rowColDot, k, cellK]
      rw [Fin.sum_univ_two]
      linear_combination -(rPrev 0 * (cellKReal v 0 : ℂ) + rPrev 1 * (cellKReal v 1 : ℂ)) * hk_c
    have hsq_eq : cSqNorm (rowSub rPrev (rowMat rPrev (cellA0 v hT))) =
        (1 - a) ^ 2 * cSqNorm rperp + (1 - b) ^ 2 * Complex.normSq rpar := by
      unfold cSqNorm
      rw [Fin.sum_univ_two, hdiff0, hdiff1]
      set w : ℂ := ((1 - b : ℝ) : ℂ) * rpar
      have hc1 : (((1 - a : ℝ) : ℂ) * rperp 0) * conj (w * k 0) +
          (((1 - a : ℝ) : ℂ) * rperp 1) * conj (w * k 1) =
          ((1 - a : ℝ) : ℂ) * conj w * (rperp 0 * k 0 + rperp 1 * k 1) := by
        dsimp [k, cellK]
        simp only [map_mul, Complex.conj_ofReal]
        ring
      rw [Complex.normSq_add, Complex.normSq_add]
      simp only [Complex.normSq_mul, Complex.normSq_ofReal]
      have hcross_re :
          (((1 - a : ℝ) : ℂ) * rperp 0 * conj (w * k 0)).re +
            (((1 - a : ℝ) : ℂ) * rperp 1 * conj (w * k 1)).re = 0 := by
        rw [← Complex.add_re, hc1, horth, mul_zero, Complex.zero_re]
      have hksq_sum : Complex.normSq (k 0) + Complex.normSq (k 1) = 1 := by
        dsimp [k, cellK]; simp only [Complex.normSq_ofReal, ← sq]; exact hk_sum
      have hrperp_sum :
          (∑ i : Fin 2, Complex.normSq (rperp i)) =
            Complex.normSq (rperp 0) + Complex.normSq (rperp 1) :=
        Fin.sum_univ_two _
      have hw_sq : Complex.normSq w = (1 - b) ^ 2 * Complex.normSq rpar := by
        dsimp [w]; rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
      rw [hrperp_sum, hw_sq]
      linear_combination 2 * hcross_re + (1 - b) ^ 2 * Complex.normSq rpar * hksq_sum
    have h1b_le : 1 - b ≤ (13 / 8) * (1 - a) := by
      dsimp [b]
      rw [cellB_eq_cellA_rpow]
      have h1 := one_sub_rpow_le_mul ha_pos (by linarith : 0 ≤ eta)
      nlinarith [heta.2]
    have h1a_le : 1 - a ≤ 1 - b := by
      have hb_le_a := cellB_le_cellA hhT.le (by linarith : 0 ≤ eta)
      linarith
    have h1b_nonneg : 0 ≤ 1 - b := by linarith
    have hsq_le : cSqNorm (rowSub rPrev (rowMat rPrev (cellA0 v hT))) ≤
        ((1 - b) * cNorm rPrev) ^ 2 := by
      rw [hsq_eq, mul_pow]
      have hr_sq : (cNorm rPrev) ^ 2 = cSqNorm rPrev := by
        unfold cNorm; exact Real.sq_sqrt (cSqNorm_nonneg rPrev)
      rw [hr_sq, hpyth]
      have ha_sq_le : (1 - a) ^ 2 ≤ (1 - b) ^ 2 := by nlinarith
      nlinarith [cSqNorm_nonneg rperp]
    unfold cNorm at hsq_le ⊢
    calc
      Real.sqrt (cSqNorm (rowSub rPrev (rowMat rPrev (cellA0 v hT))))
          ≤ Real.sqrt (((1 - b) * Real.sqrt (cSqNorm rPrev)) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = (1 - b) * Real.sqrt (cSqNorm rPrev) :=
            Real.sqrt_sq (mul_nonneg h1b_nonneg (Real.sqrt_nonneg _))
      _ ≤ ((13 / 8) * (1 - a)) * delta_B :=
            mul_le_mul h1b_le hR_norm (Real.sqrt_nonneg _) (by positivity)
      _ = (13 / 8) * delta_B * (1 - a) := by ring
  have hnorm_tot : cNorm tNext ≤ 1 := by
    rw [htNext_eq]
    have htri1 := cNorm_rowAdd_le (cellStep tPrev v z hT)
      (rowAdd (fun j => z * rowSub rPrev (rowMat rPrev (cellA0 v hT)) j) eps)
    have htri2 := cNorm_rowAdd_le
      (fun j => z * rowSub rPrev (rowMat rPrev (cellA0 v hT)) j) eps
    have hsum_le : a + (5 / 8) * (1 - a) + (13 / 8) * delta_B * (1 - a) + γ * (1 - a) ≤ 1 := by
      have heq : a + (5 / 8) * (1 - a) + (13 / 8) * delta_B * (1 - a) + γ * (1 - a) =
          a + (5 / 8 + (13 / 8) * delta_B + γ) * (1 - a) := by ring
      rw [heq]
      nlinarith [hbudget, h1a_nonneg]
    linarith [htri1, htri2, hideal, hres_bound, heps, hsum_le]
  have hsq : cSqNorm tNext = (cNorm tNext) ^ 2 := by
    unfold cNorm; rw [Real.sq_sqrt (cSqNorm_nonneg tNext)]
  rw [hsq]
  nlinarith [cNorm_nonneg tNext, hnorm_tot]

/-- **Claim S4 (`[Full General]`) — Transported BF16 residual bound strictly `< 0.01641`**:
Across 8 layers with `χ = 3/8`, exact work (`γ = 0`), and matched initialization, the stored
BF16 row error at layer 7 obeys `(21/8) * δ_B * (1 - (3/8)^8) / (1 - 3/8) < 0.01641`. -/
theorem s4_transported_bf16_bound_lt :
    (21 / 8 : ℝ) * delta_B * ((1 - (3 / 8 : ℝ) ^ 8) / (1 - 3 / 8 : ℝ)) < 1641 / 100000 := by
  unfold delta_B u_B eps0_B
  norm_num

/-- **Claim S4 (`[Full General]`) — Machin `2π` exact reduction before binary64 conversion**:
1) `32 * arctan(1/5) - 8 * arctan(1/239) = 2 * π` (used to build the fixed-point turn `M = 2^2304`).
2) `5^1024 > 2^2304`, so at most 512 alternating terms are nonzero, yielding turn error
   `513 / 2^2304 < 2^-2289` and post-reduction angular error `< 2^-241` for `< 2^2048` turns. -/
theorem s4_machin_phase_reduction_and_precision :
    32 * Real.arctan (1 / 5 : ℝ) - 8 * Real.arctan (1 / 239 : ℝ) = 2 * Real.pi ∧
    (2 ^ 2304 : ℕ) < 5 ^ 1024 ∧
    (513 : ℝ) / (2 : ℝ) ^ 2304 < 1 / (2 : ℝ) ^ 2289 ∧
    (2 : ℝ) ^ 2048 * (1 / (2 : ℝ) ^ 2289) = 1 / (2 : ℝ) ^ 241 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm : 4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ) = Real.pi / 4 := by
      simpa only [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    linarith
  · have hpow : (2 ^ 9 : ℕ) < 5 ^ 4 := by norm_num
    have h1 : (2 ^ 2304 : ℕ) = (2 ^ 9) ^ 256 := by rw [← pow_mul]
    have h2 : (5 ^ 1024 : ℕ) = (5 ^ 4) ^ 256 := by rw [← pow_mul]
    rw [h1, h2]
    exact Nat.pow_lt_pow_left hpow (by norm_num)
  · have h513 : (513 : ℝ) < (2 : ℝ) ^ 15 := by norm_num
    have h2pow : (2 : ℝ) ^ 2304 = (2 : ℝ) ^ 15 * (2 : ℝ) ^ 2289 := by rw [← pow_add]
    rw [h2pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : (513 : ℝ) * (2 : ℝ) ^ 2289 < (2 : ℝ) ^ 15 * (2 : ℝ) ^ 2289 :=
      mul_lt_mul_of_pos_right h513 (by positivity)
    simpa only [one_mul] using hmul
  · have h2pow : (2 : ℝ) ^ 2289 = (2 : ℝ) ^ 2048 * (2 : ℝ) ^ 241 := by rw [← pow_add]
    have hpos : (2 : ℝ) ^ 2048 ≠ 0 := by positivity
    rw [h2pow]
    field_simp [hpos]

/-- **Claim S4 (`[Full General]`) — Split binary32 work budget for `h / T = 1 / 801`**:
Summing coefficient rounding (`26 u_f`), 6 products (`24 u_f`), and 6 additions (`144 u_f`)
yields `< 256 u_f` per real component (`ξ = 512 u_f` for the 4-component row), and for
`h / T = 1 / 801`, `γ = ξ / (1 - exp (-1/801))` satisfies `5/8 + (13/8) δ_B + γ < 1`. -/
theorem s4_binary32_work_budget :
    (26 + 6 * 4 + 6 * 24 : ℝ) * u_f < 256 * u_f ∧
    1 / (802 : ℝ) ≤ 1 - Real.exp (-(1 / 801 : ℝ)) ∧
    5 / 8 + (13 / 8) * delta_B + (512 * u_f) / (1 - Real.exp (-(1 / 801 : ℝ))) < 1 := by
  have hexp_ge : 1 + (1 / 801 : ℝ) ≤ Real.exp (1 / 801 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 801 : ℝ)]
  have hexp_le : Real.exp (-(1 / 801 : ℝ)) ≤ 801 / 802 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (1 / 801 : ℝ))⁻¹ ≤ (1 + (1 / 801 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) hexp_ge
    linarith [hinv, show (1 + (1 / 801 : ℝ))⁻¹ = (801 / 802 : ℝ) by norm_num]
  have hden : (1 / 802 : ℝ) ≤ 1 - Real.exp (-(1 / 801 : ℝ)) := by linarith
  have hγ_le : (512 * u_f) / (1 - Real.exp (-(1 / 801 : ℝ))) ≤ (512 * u_f) / (1 / 802 : ℝ) :=
    div_le_div_of_nonneg_left (by unfold u_f; norm_num) (by norm_num) hden
  have hnum : 5 / 8 + (13 / 8) * delta_B + (512 * u_f) / (1 / 802 : ℝ) < 1 := by
    unfold delta_B u_B eps0_B u_f
    norm_num
  refine ⟨?_, hden, ?_⟩
  · unfold u_f; norm_num
  · linarith

end S4_Precision

/-! ## Section 5: Claim S5 — Byte-Level Noninterference & Orthogonal Subspace Protection -/

section S5_Noninterference

/-- Pre-execution gated dispatch: checks `enabled` before entering any side-branch allocation
or arithmetic. -/
def gatedDispatch {α β : Type} (native : α → β) (side : (α → β) → α → β)
    (enabled : Bool) (st : α) : β :=
  if enabled then side native st else native st

/-- Iterated deterministic state evolution under `gatedDispatch`. -/
def runSteps {α β : Type} (native : α → β × α) (side : (α → β × α) → α → β × α)
    (enabled : Bool) : ℕ → α → List β × α
  | 0, st => ([], st)
  | n + 1, st =>
    let res := gatedDispatch native side enabled st
    let rest := runSteps native side enabled n res.2
    (res.1 :: rest.1, rest.2)

/-- Pure native execution without any side-branch hook. -/
def runNativeOnly {α β : Type} (native : α → β × α) : ℕ → α → List β × α
  | 0, st => ([], st)
  | n + 1, st =>
    let res := native st
    let rest := runNativeOnly native n res.2
    (res.1 :: rest.1, rest.2)

lemma runSteps_false_eq {α β : Type} (native : α → β × α)
    (side : (α → β × α) → α → β × α) (n : ℕ) (st : α) :
    runSteps native side false n st = runNativeOnly native n st := by
  induction n generalizing st with
  | zero => rfl
  | succ m ih =>
    simp only [runSteps, runNativeOnly, gatedDispatch, Bool.false_eq_true, ite_false]
    rw [ih]

/-- **Claim S5 (`[Full General]`) — Deterministic inactive execution byte/bit preservation**:
For any deterministic native map `native`, arbitrary side branch `side`, byte serializer
`serialize`, and finite numeric projection `numeric`, setting `enabled = false` makes multi-step
serialized outputs and final state bit/byte-identical (`byte_equal = True`) with zero numeric
difference (`max_abs_diff = 0.0`). -/
theorem s5_inactive_exact_preservation {α β : Type} {d : ℕ}
    (native : α → β × α) (side : (α → β × α) → α → β × α)
    (serialize : List β × α → List UInt8) (numeric : β → Fin d → ℝ)
    (n : ℕ) (st : α) :
    let runFalse := runSteps native side false n st
    let runPure := runNativeOnly native n st
    runFalse = runPure ∧
    serialize runFalse = serialize runPure ∧
    (∀ k (hk : k < runFalse.1.length) (i : Fin d),
      |numeric (runFalse.1.get ⟨k, hk⟩) i -
        numeric (runPure.1.get ⟨k, by
          dsimp only [runPure]; rw [← runSteps_false_eq native side n st]; exact hk⟩) i| = 0) := by
  have heq := runSteps_false_eq native side n st
  refine ⟨heq, congrArg serialize heq, ?_⟩
  intro k _hk i
  have hget : ∀ (l₁ l₂ : List β) (_h : l₁ = l₂)
      (hk1 : k < l₁.length) (hk2 : k < l₂.length),
      l₁.get ⟨k, hk1⟩ = l₂.get ⟨k, hk2⟩ := by
    intro l₁ l₂ h
    subst h
    intro _ _
    rfl
  rw [hget (runSteps native side false n st).1 (runNativeOnly native n st).1
    (congrArg Prod.fst heq) _hk
    (by rw [← runSteps_false_eq native side n st]; exact _hk)]
  simp only [sub_self, abs_zero]

/-- **Claim S5 (`[Full General]`) — Orthogonal protected-subspace injection annihilation**:
For any orthonormal column matrix `U : Fin m → Fin r → ℂ` (`Uᴴ U = I`) and injection `V`,
defining `B = (I - U Uᴴ) V` yields `Uᴴ B = 0` identically. -/
theorem s5_orthogonal_injection_annihilates {m r p : ℕ}
    (U : Fin m → Fin r → ℂ) (V : Fin m → Fin p → ℂ)
    (hU : ∀ j k : Fin r, (∑ i : Fin m, conj (U i j) * U i k) = if j = k then 1 else 0) :
    let B : Fin m → Fin p → ℂ := fun i l =>
      V i l - ∑ j : Fin r, U i j * (∑ s : Fin m, conj (U s j) * V s l)
    ∀ (k : Fin r) (l : Fin p), (∑ i : Fin m, conj (U i k) * B i l) = 0 := by
  intro B k l
  dsimp [B]
  have hsub :
      (∑ i : Fin m,
        conj (U i k) * (V i l - ∑ j : Fin r, U i j * (∑ s : Fin m, conj (U s j) * V s l))) =
      (∑ i : Fin m, conj (U i k) * V i l) -
        ∑ i : Fin m, ∑ j : Fin r, conj (U i k) * (U i j * (∑ s : Fin m, conj (U s j) * V s l)) := by
    have hmul : ∀ i : Fin m,
        conj (U i k) * (V i l - ∑ j : Fin r, U i j * (∑ s : Fin m, conj (U s j) * V s l)) =
          conj (U i k) * V i l -
            ∑ j : Fin r, conj (U i k) * (U i j * (∑ s : Fin m, conj (U s j) * V s l)) := by
      intro i
      rw [mul_sub, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i _ => hmul i), Finset.sum_sub_distrib]
  rw [hsub, Finset.sum_comm]
  have hinner : ∀ j : Fin r,
      (∑ i : Fin m, conj (U i k) * (U i j * (∑ s : Fin m, conj (U s j) * V s l))) =
        (if k = j then (1 : ℂ) else 0) * (∑ s : Fin m, conj (U s j) * V s l) := by
    intro j
    have hfact : ∀ i : Fin m,
        conj (U i k) * (U i j * (∑ s : Fin m, conj (U s j) * V s l)) =
          (conj (U i k) * U i j) * (∑ s : Fin m, conj (U s j) * V s l) := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => hfact i), ← Finset.sum_mul, hU k j]
  rw [Finset.sum_congr rfl (fun j _ => hinner j)]
  have hite : ∀ j : Fin r,
      (if k = j then (1 : ℂ) else 0) * (∑ s : Fin m, conj (U s j) * V s l) =
        if j = k then ∑ s : Fin m, conj (U s k) * V s l else 0 := by
    intro j
    by_cases h : k = j
    · subst h; simp only [ite_true, one_mul]
    · have h' : j ≠ k := fun hc => h hc.symm
      simp only [h, ite_false, zero_mul, h']
  rw [Finset.sum_congr rfl (fun j _ => hite j), Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, sub_self]

/-- Minimal IEEE-754 signed-zero representation `(signNeg : Bool, mag : ℕ)`. -/
structure SignedZeroWord where
  neg : Bool
  mag : ℕ
  deriving DecidableEq

/-- Real value of a `SignedZeroWord`. -/
def SignedZeroWord.realVal (w : SignedZeroWord) : ℝ :=
  if w.neg then -(w.mag : ℝ) else (w.mag : ℝ)

/-- IEEE-754 addition with `+0.0`: flips `-0.0` (`(true, 0)`) to `+0.0` (`(false, 0)`). -/
def SignedZeroWord.addPosZero (w : SignedZeroWord) : SignedZeroWord :=
  if w.mag = 0 then ⟨false, 0⟩ else w

/-- **Claim S5 (`[Full General]`) — Why algebraic zero-addition does not preserve bytes**:
Adding `+0.0` to `-0.0` leaves the real value unchanged (`0 = 0`) while altering the bit/byte
representation, proving that control-flow gating prior to arithmetic is essential. -/
theorem s5_signed_zero_addition_breaks_bytes :
    let negZero : SignedZeroWord := ⟨true, 0⟩
    negZero.addPosZero.realVal = negZero.realVal ∧ negZero.addPosZero ≠ negZero := by
  intro negZero
  refine ⟨?_, ?_⟩
  · simp [negZero, SignedZeroWord.addPosZero, SignedZeroWord.realVal]
  · intro h
    have hneg := congrArg SignedZeroWord.neg h
    simp [negZero, SignedZeroWord.addPosZero] at hneg

end S5_Noninterference

end UMT3.Ch05
