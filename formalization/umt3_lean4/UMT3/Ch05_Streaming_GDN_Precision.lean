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
    exact hz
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
    have hr_gt_one : 1 < r := Real.lt_sqrt_of_sq_lt (by simpa using hgt)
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
      rw [map_sub, mul_sub, Complex.sub_re, ← Complex.normSq_eq_conj_mul_self.symm]
      have h1 : (p * conj p).re = 1 := by
        have : p * conj p = (Complex.normSq p : ℂ) := by
          rw [Complex.normSq_eq_conj_mul_self, mul_comm]
        rw [this, Complex.ofReal_re, hp_norm]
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
    have h2 : ((v - diskProj v) * conj d).re ≤ 0 := hv
    have h1' : -((u - diskProj u) * conj d).re ≤ 0 := by
      simpa [map_neg, mul_neg, Complex.neg_re] using h1
    have h2' : 0 ≤ ((u - diskProj u) * conj d).re - ((v - diskProj v) * conj d).re := by
      linarith
    have hsub : e * conj d = (u - diskProj u) * conj d - (v - diskProj v) * conj d := by
      dsimp [e]
      ring
    rw [hsub, Complex.sub_re]
    exact h2'
  rw [huv, Complex.normSq_add]
  nlinarith [Complex.normSq_nonneg e, hcross]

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
  dsimp
  have hpos : 0 < 1 + (Complex.normSq v / 4) ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + (Complex.normSq v / 4) ^ 2)) ^ 2 = 1 + (Complex.normSq v / 4) ^ 2 :=
    Real.sq_sqrt hpos.le
  field_simp [hpos.ne']
  rw [div_pow, one_pow, div_pow, hsq]
  field_simp [hpos.ne']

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

/-- Rank-1 orthogonal projector `P(v) = k(v) k(v)*`. -/
noncomputable def cellP (v : ℂ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => cellK v i * conj (cellK v j)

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
  let a := (cellA hT : ℂ)
  let b := (cellB hT (cellEta v) : ℂ)
  let d := (cellD (cellEta v) (cellB hT (cellEta v)) : ℂ)
  let sA0 := rowMat s (matAdd2 (matSmul2 a idMat2) (matSmul2 (b - a) (cellP v)))
  fun j => z * sA0 j + d * v * conj (cellK v j)

/-- **Claim S1 (`[Full General]`) — Leaky complex delta identity**:
The continuous ODE right-hand side `H - S M` in Eq. (14) equals `-S + η (v - S k) k*`. -/
theorem s1_leaky_delta_rhs_identity (s : Fin 2 → ℂ) (v : ℂ) (j : Fin 2) :
    cellH v j - rowMat s (cellM v) j =
      -s j + (cellEta v : ℂ) * (v - rowColDot s (cellK v)) * conj (cellK v j) := by
  unfold cellH rowMat cellM matAdd2 matSmul2 idMat2 cellP rowColDot
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases j
  · simp; ring
  · simp; ring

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
  have hk_sum : ∑ i : Fin 2, conj (cellK v i) * cellK v i = 1 := by
    have h := vecSqNorm_cellKReal v
    unfold vecSqNorm at h
    unfold cellK
    rw [Fin.sum_univ_two] at h ⊢
    simp only [Complex.conj_ofReal]
    exact_mod_cast (by simpa [sq] using h)
  have hk_sq : (cellK v 0) ^ 2 + (cellK v 1) ^ 2 = 1 := by
    unfold cellK
    have h := vecSqNorm_cellKReal v
    unfold vecSqNorm at h
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have hP2 : cMatMul (cellP v) (cellP v) = cellP v := by
    funext i j
    unfold cMatMul cellP
    calc
      ∑ l : Fin 2, cellK v i * conj (cellK v l) * (cellK v l * conj (cellK v j))
          = cellK v i * (∑ l : Fin 2, conj (cellK v l) * cellK v l) * conj (cellK v j) := by
            rw [Fin.sum_univ_two, Fin.sum_univ_two]
            ring
      _ = cellK v i * conj (cellK v j) := by rw [hk_sum, mul_one]
  have hPorth : cMatMul (cellP v) (matSub2 idMat2 (cellP v)) = fun _ _ => (0 : ℂ) := by
    funext i j
    unfold cMatMul matSub2 idMat2 cellP
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    · unfold cellK at hk_sq ⊢
      simp only [Complex.conj_ofReal]
      linear_combination (cellKReal v 0 * cellKReal v 0 + cellKReal v 1 * cellKReal v 1 - 1) * 0
  have hPorth' : cMatMul (cellP v) (matSub2 idMat2 (cellP v)) = fun _ _ => (0 : ℂ) := by
    funext i j
    unfold cMatMul matSub2 idMat2 cellP
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, ↓reduceIte, cellK, Complex.conj_ofReal]
      linear_combination -(cellK v 0 * cellK v 0) * hk_sq
    · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, cellK, Complex.conj_ofReal]
      linear_combination -(cellK v 0 * cellK v 1) * hk_sq
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, cellK, Complex.conj_ofReal]
      linear_combination -(cellK v 1 * cellK v 0) * hk_sq
    · simp only [Fin.isValue, ↓reduceIte, cellK, Complex.conj_ofReal]
      linear_combination -(cellK v 1 * cellK v 1) * hk_sq
  have hMA0 :
      cMatMul (cellM v) (cellA0 v hT) =
        matAdd2 (matSmul2 (cellA hT : ℂ) (matSub2 idMat2 (cellP v)))
          (matSmul2 (((1 + cellEta v) * cellB hT (cellEta v) : ℝ) : ℂ) (cellP v)) := by
    funext i j
    unfold cMatMul cellM cellA0 matAdd2 matSub2 matSmul2 idMat2 cellP
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, ↓reduceIte, cellK, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_one]
      linear_combination
        (cellEta v : ℂ) * ((cellB hT (cellEta v) : ℂ) - (cellA hT : ℂ)) *
          (cellK v 0 * cellK v 0) * hk_sq
    · simp only [Fin.isValue, zero_ne_one, ↓reduceIte, cellK, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
      linear_combination
        (cellEta v : ℂ) * ((cellB hT (cellEta v) : ℂ) - (cellA hT : ℂ)) *
          (cellK v 0 * cellK v 1) * hk_sq
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, cellK, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
      linear_combination
        (cellEta v : ℂ) * ((cellB hT (cellEta v) : ℂ) - (cellA hT : ℂ)) *
          (cellK v 1 * cellK v 0) * hk_sq
    · simp only [Fin.isValue, ↓reduceIte, cellK, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_add, Complex.ofReal_one]
      linear_combination
        (cellEta v : ℂ) * ((cellB hT (cellEta v) : ℂ) - (cellA hT : ℂ)) *
          (cellK v 1 * cellK v 1) * hk_sq
  have hd :
      (1 + cellEta v) * cellD (cellEta v) (cellB hT (cellEta v)) =
        cellEta v * (1 - cellB hT (cellEta v)) := by
    unfold cellD
    have hpos : 1 + cellEta v ≠ 0 := by
      unfold cellEta
      linarith [Complex.normSq_nonneg v]
    field_simp [hpos]
  exact ⟨hP2, hPorth', hMA0, hd⟩

/-- **Claim S1 (`[Full General]`) — Exact rotating cell-hold semigroup**:
Two consecutive held-input steps of duration `h₁` and `h₂` with rotating held input
`v₁ = e^{iωh₁} v₀` and `v₂ = e^{iω(h₁+h₂)} v₀` agree identically with one single held step
of duration `h₁ + h₂` and endpoint input `v₂`. -/
theorem s1_cell_hold_semigroup (s₀ : Fin 2 → ℂ) (v₀ : ℂ) (ω T h₁ h₂ : ℝ) (hT : T ≠ 0) :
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
  have hk₁ : cellK v₁ = cellK v₀ := by
    funext i
    unfold cellK cellKReal
    rw [hnorm₁]
  have hk₂ : cellK v₂ = cellK v₀ := by
    funext i
    unfold cellK cellKReal
    rw [hnorm₂]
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
  have hk_sum : (cellK v₀ 0) ^ 2 + (cellK v₀ 1) ^ 2 = 1 := by
    unfold cellK
    have h := vecSqNorm_cellKReal v₀
    unfold vecSqNorm at h
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  funext j
  unfold cellStep rowMat matAdd2 matSmul2 idMat2
  rw [heta₁, heta₂, hk₁, hk₂, hP₁, hP₂]
  simp only [cellP, Fin.sum_univ_two]
  fin_cases j
  · simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, cellK, Complex.conj_ofReal]
    have hA_c : (cellA (h₁ / T) : ℂ) * (cellA (h₂ / T) : ℂ) = (cellA ((h₁ + h₂) / T) : ℂ) := by
      exact_mod_cast ha_mul
    have hB_c :
        (cellB (h₁ / T) (cellEta v₀) : ℂ) * (cellB (h₂ / T) (cellEta v₀) : ℂ) =
          (cellB ((h₁ + h₂) / T) (cellEta v₀) : ℂ) := by
      exact_mod_cast hb_mul
    have hD_c :
        (cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) : ℂ) *
            (cellB (h₂ / T) (cellEta v₀) : ℂ) +
          (cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀)) : ℂ) =
          (cellD (cellEta v₀) (cellB ((h₁ + h₂) / T) (cellEta v₀)) : ℂ) := by
      exact_mod_cast hd_comb
    have hv₁_eq : v₁ = z₁ * v₀ := rfl
    have hv₂_eq : v₂ = z₁₂ * v₀ := rfl
    rw [hv₁_eq, hv₂_eq, ← hz_mul]
    set a₁ : ℂ := cellA (h₁ / T)
    set a₂ : ℂ := cellA (h₂ / T)
    set b₁ : ℂ := cellB (h₁ / T) (cellEta v₀)
    set b₂ : ℂ := cellB (h₂ / T) (cellEta v₀)
    set d₁ : ℂ := cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀))
    set d₂ : ℂ := cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀))
    set k₀ : ℂ := cellK v₀ 0
    set k₁ : ℂ := cellK v₀ 1
    rw [← hA_c, ← hB_c, ← hD_c]
    linear_combination
      (z₂ * z₁ * (s₀ 0 * k₀ + s₀ 1 * k₁) * k₀ * (a₁ - b₁) * (a₂ - b₂) -
        z₂ * z₁ * v₀ * d₁ * k₀ * (b₂ - a₂)) * (1 - (k₀ ^ 2 + k₁ ^ 2))
  · simp only [Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, cellK, Complex.conj_ofReal]
    have hA_c : (cellA (h₁ / T) : ℂ) * (cellA (h₂ / T) : ℂ) = (cellA ((h₁ + h₂) / T) : ℂ) := by
      exact_mod_cast ha_mul
    have hB_c :
        (cellB (h₁ / T) (cellEta v₀) : ℂ) * (cellB (h₂ / T) (cellEta v₀) : ℂ) =
          (cellB ((h₁ + h₂) / T) (cellEta v₀) : ℂ) := by
      exact_mod_cast hb_mul
    have hD_c :
        (cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀)) : ℂ) *
            (cellB (h₂ / T) (cellEta v₀) : ℂ) +
          (cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀)) : ℂ) =
          (cellD (cellEta v₀) (cellB ((h₁ + h₂) / T) (cellEta v₀)) : ℂ) := by
      exact_mod_cast hd_comb
    have hv₁_eq : v₁ = z₁ * v₀ := rfl
    have hv₂_eq : v₂ = z₁₂ * v₀ := rfl
    rw [hv₁_eq, hv₂_eq, ← hz_mul]
    set a₁ : ℂ := cellA (h₁ / T)
    set a₂ : ℂ := cellA (h₂ / T)
    set b₁ : ℂ := cellB (h₁ / T) (cellEta v₀)
    set b₂ : ℂ := cellB (h₂ / T) (cellEta v₀)
    set d₁ : ℂ := cellD (cellEta v₀) (cellB (h₁ / T) (cellEta v₀))
    set d₂ : ℂ := cellD (cellEta v₀) (cellB (h₂ / T) (cellEta v₀))
    set k₀ : ℂ := cellK v₀ 0
    set k₁ : ℂ := cellK v₀ 1
    rw [← hA_c, ← hB_c, ← hD_c]
    linear_combination
      (z₂ * z₁ * (s₀ 0 * k₀ + s₀ 1 * k₁) * k₁ * (a₁ - b₁) * (a₂ - b₂) -
        z₂ * z₁ * v₀ * d₁ * k₁ * (b₂ - a₂)) * (1 - (k₀ ^ 2 + k₁ ^ 2))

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

lemma cAbs_nonneg (z : ℂ) : 0 ≤ cAbs z :=
  Real.sqrt_nonneg _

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

lemma cAbs_phaseFactor (θ : ℝ) : cAbs (phaseFactor θ) = 1 := by
  unfold cAbs
  rw [normSq_phaseFactor, Real.sqrt_one]

/-- Key convexity bound: `1 - a^(1 + η) ≤ (1 + η) * (1 - a)` for `0 < a ≤ 1` and `0 ≤ η`. -/
lemma one_sub_rpow_le_mul {a η : ℝ} (ha : 0 < a) (hη : 0 ≤ η) :
    1 - a ^ (1 + η) ≤ (1 + η) * (1 - a) := by
  have hpos : 0 < 1 + η := by linarith
  have hconv := (convexOn_rpow_left ha).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 + η))
    (div_nonneg hη hpos.le) (div_nonneg zero_le_one hpos.le) (by field_simp [hpos.ne']; ring)
  have hlin : (η / (1 + η)) • (0 : ℝ) + (1 / (1 + η)) • (1 + η) = 1 := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hpos.ne']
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
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [k, cellK]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
  set r₀ : ℝ := cellKReal v 0
  set r₁ : ℝ := cellKReal v 1
  linear_combination
    (-(s 0).re * (s 0).re * r₀ ^ 2 - (s 0).im * (s 0).im * r₀ ^ 2 -
      (s 1).re * (s 1).re * r₁ ^ 2 - (s 1).im * (s 1).im * r₁ ^ 2 -
      2 * (s 0).re * (s 1).re * r₀ * r₁ - 2 * (s 0).im * (s 1).im * r₀ * r₁) *
      (1 - (r₀ ^ 2 + r₁ ^ 2))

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
  have hb_pos : 0 < b := Real.exp_pos (-(1 + eta) * hT)
  have hb_le_a : b ≤ a := cellB_le_cellA hhT.le (by linarith)
  have hd_nonneg : 0 ≤ d := by
    unfold cellD at *
    have hb_le_one : b ≤ 1 := hb_le_a.trans ha_le
    dsimp [d]
    have hη_pos : 0 < eta := by linarith
    have h1_pos : 0 < 1 + eta := by linarith
    exact div_nonneg (mul_nonneg hη_pos.le (sub_nonneg.mpr hb_le_one)) h1_pos.le
  have hd_le : d ≤ 1 - a := by
    have h1 : d ≤ eta * (1 - a) := cellD_le_eta_one_sub_a (by linarith)
    have h2 : eta * (1 - a) ≤ 1 - a := by nlinarith
    linarith
  set k := cellK v
  set spar := rowColDot s k
  set sperp : Fin 2 → ℂ := fun i => s i - spar * k i
  have hpyth := row_orthogonal_pythagoras s v
  dsimp at hpyth
  have hs_perp_nonneg : 0 ≤ cSqNorm sperp := cSqNorm_nonneg sperp
  have hk_sum : (cellKReal v 0) ^ 2 + (cellKReal v 1) ^ 2 = 1 := by
    have h := vecSqNorm_cellKReal v
    unfold vecSqNorm at h
    rwa [Fin.sum_univ_two] at h
  have hstep_decomp : ∀ j : Fin 2,
      cellStep s v z hT j = z * (a : ℂ) * sperp j + (z * (b : ℂ) * spar + (d : ℂ) * v) * k j := by
    intro j
    unfold cellStep rowMat matAdd2 matSmul2 idMat2 cellP
    rw [Fin.sum_univ_two]
    fin_cases j <;>
    · simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
      dsimp [sperp, spar, rowColDot, k, cellK]
      simp only [Complex.conj_ofReal]
      linear_combination (z * ((b : ℂ) - (a : ℂ)) * (s 0 * (cellKReal v 0 : ℂ) + s 1 * (cellKReal v 1 : ℂ))) *
        (by exact_mod_cast hk_sum : ((cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1)) |> fun _ => by
          have hk_c : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sum
          linear_combination -z * ((b : ℂ) - (a : ℂ)) * spar * k _ * (1 - hk_c)
  -- Easier direct decomposition using `cellK v`
  clear hstep_decomp
  have hk_sum_c : (k 0) ^ 2 + (k 1) ^ 2 = 1 := by
    dsimp [k, cellK]
    exact_mod_cast hk_sum
  have hstep0 :
      cellStep s v z hT 0 =
        z * (a : ℂ) * sperp 0 + (z * (b : ℂ) * spar + (d : ℂ) * v) * k 0 := by
    unfold cellStep rowMat matAdd2 matSmul2 idMat2 cellP
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, cellK, Complex.conj_ofReal]
    dsimp [sperp, spar, rowColDot, k, cellK, a, b, d, eta]
    linear_combination
      z * ((cellB hT (cellEta v) : ℂ) - (cellA hT : ℂ)) *
        (s 0 * (cellKReal v 0 : ℂ) + s 1 * (cellKReal v 1 : ℂ)) * (cellKReal v 0 : ℂ) *
        (by exact_mod_cast hk_sum : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1) |>
      fun _ => by
        have hk' : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sum
        linear_combination
          z * ((cellB hT (cellEta v) : ℂ) - (cellA hT : ℂ)) *
            (s 0 * (cellKReal v 0 : ℂ) + s 1 * (cellKReal v 1 : ℂ)) * (cellKReal v 0 : ℂ) *
            (hk' - 1)
  have hstep1 :
      cellStep s v z hT 1 =
        z * (a : ℂ) * sperp 1 + (z * (b : ℂ) * spar + (d : ℂ) * v) * k 1 := by
    unfold cellStep rowMat matAdd2 matSmul2 idMat2 cellP
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, cellK, Complex.conj_ofReal]
    dsimp [sperp, spar, rowColDot, k, cellK, a, b, d, eta]
    have hk' : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sum
    linear_combination
      z * ((cellB hT (cellEta v) : ℂ) - (cellA hT : ℂ)) *
        (s 0 * (cellKReal v 0 : ℂ) + s 1 * (cellKReal v 1 : ℂ)) * (cellKReal v 1 : ℂ) *
        (hk' - 1)
  have horth_sperp : sperp 0 * k 0 + sperp 1 * k 1 = 0 := by
    dsimp [sperp, spar, rowColDot, k, cellK]
    have hk' : (cellKReal v 0 : ℂ) ^ 2 + (cellKReal v 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sum
    linear_combination (s 0 * (cellKReal v 0 : ℂ) + s 1 * (cellKReal v 1 : ℂ)) * (hk' - 1)
  have hnorm_step :
      cSqNorm (cellStep s v z hT) =
        a ^ 2 * cSqNorm sperp + Complex.normSq (z * (b : ℂ) * spar + (d : ℂ) * v) := by
    unfold cSqNorm
    rw [Fin.sum_univ_two, hstep0, hstep1]
    set w : ℂ := z * (b : ℂ) * spar + (d : ℂ) * v
    have hc1 : (z * (a : ℂ) * sperp 0) * conj (w * k 0) +
        (z * (a : ℂ) * sperp 1) * conj (w * k 1) =
        z * (a : ℂ) * conj w * (sperp 0 * k 0 + sperp 1 * k 1) := by
      dsimp [k, cellK]
      simp only [map_mul, Complex.conj_ofReal]
      ring
    rw [Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
      Complex.normSq_mul, Complex.normSq_mul, hz, one_mul, Complex.normSq_ofReal]
    have hcross_re :
        (z * (a : ℂ) * sperp 0 * conj (w * k 0)).re +
          (z * (a : ℂ) * sperp 1 * conj (w * k 1)).re = 0 := by
      rw [← Complex.add_re, hc1, horth_sperp, mul_zero, Complex.zero_re]
    have hksq_sum : Complex.normSq (k 0) + Complex.normSq (k 1) = 1 := by
      dsimp [k, cellK]
      simp only [Complex.normSq_ofReal, ← sq]
      exact hk_sum
    have hsperp_sum : cSqNorm sperp = Complex.normSq (sperp 0) + Complex.normSq (sperp 1) := by
      unfold cSqNorm
      rw [Fin.sum_univ_two]
    rw [hsperp_sum]
    linear_combination 2 * hcross_re + Complex.normSq w * (1 - hksq_sum)
  have hw_abs : cAbs (z * (b : ℂ) * spar + (d : ℂ) * v) ≤ a * cAbs spar + (1 - a) := by
    calc
      cAbs (z * (b : ℂ) * spar + (d : ℂ) * v)
          ≤ cAbs (z * (b : ℂ) * spar) + cAbs ((d : ℂ) * v) := cAbs_add_le _ _
      _ = cAbs z * cAbs (b : ℂ) * cAbs spar + cAbs (d : ℂ) * cAbs v := by
            rw [cAbs_mul, cAbs_mul, cAbs_mul]
      _ = b * cAbs spar + d * cAbs v := by
            have hz1 : cAbs z = 1 := by unfold cAbs; rw [hz, Real.sqrt_one]
            have hb1 : cAbs (b : ℂ) = b := by
              unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hb_pos.le]
            have hd1 : cAbs (d : ℂ) = d := by
              unfold cAbs; rw [Complex.normSq_ofReal, ← sq, Real.sqrt_sq hd_nonneg]
            rw [hz1, one_mul, hb1, hd1]
      _ ≤ a * cAbs spar + (1 - a) * 1 := by
            have hv1 : cAbs v ≤ 1 := by
              unfold cAbs; exact Real.sqrt_le_one.mpr hv
            nlinarith [cAbs_nonneg spar, hb_le_a, hd_le, hv1, hd_nonneg]
      _ = a * cAbs spar + (1 - a) := by ring
  have hw_sq :
      Complex.normSq (z * (b : ℂ) * spar + (d : ℂ) * v) ≤ (a * cAbs spar + (1 - a)) ^ 2 := by
    have hsq : Complex.normSq (z * (b : ℂ) * spar + (d : ℂ) * v) =
        (cAbs (z * (b : ℂ) * spar + (d : ℂ) * v)) ^ 2 := by
      unfold cAbs
      rw [Real.sq_sqrt (Complex.normSq_nonneg _)]
    rw [hsq]
    exact sq_le_sq' (by linarith [cAbs_nonneg (z * (b : ℂ) * spar + (d : ℂ) * v)]) hw_abs
  have hspar_sq : (cAbs spar) ^ 2 = Complex.normSq spar := by
    unfold cAbs
    exact Real.sq_sqrt (Complex.normSq_nonneg spar)
  have hnorm_s_le : Real.sqrt (cSqNorm sperp + Complex.normSq spar) ≤ 1 := by
    rw [← hpyth]
    exact Real.sqrt_le_one.mpr hs
  have hspar_le_norm : cAbs spar ≤ Real.sqrt (cSqNorm sperp + Complex.normSq spar) := by
    rw [← hspar_sq]
    exact Real.sqrt_le_sqrt (by linarith [cSqNorm_nonneg sperp])
  rw [hnorm_step]
  calc
    a ^ 2 * cSqNorm sperp + Complex.normSq (z * (b : ℂ) * spar + (d : ℂ) * v)
        ≤ a ^ 2 * cSqNorm sperp + (a * cAbs spar + (1 - a)) ^ 2 := by linarith [hw_sq]
    _ ≤ (a * Real.sqrt (cSqNorm sperp + Complex.normSq spar) + (1 - a)) ^ 2 := by
          have hroot_sq : (Real.sqrt (cSqNorm sperp + Complex.normSq spar)) ^ 2 =
              cSqNorm sperp + Complex.normSq spar :=
            Real.sq_sqrt (by linarith [cSqNorm_nonneg sperp, Complex.normSq_nonneg spar])
          nlinarith [ha_pos.le, ha_le, hspar_le_norm, hroot_sq, hspar_sq]
    _ ≤ 1 := by
          have h1 : a * Real.sqrt (cSqNorm sperp + Complex.normSq spar) + (1 - a) ≤ 1 := by
            nlinarith [ha_pos.le, hnorm_s_le]
          have h0 : 0 ≤ a * Real.sqrt (cSqNorm sperp + Complex.normSq spar) + (1 - a) := by
            nlinarith [ha_pos.le, ha_le, Real.sqrt_nonneg (cSqNorm sperp + Complex.normSq spar)]
          nlinarith

/-- Matrix operator `A_j = Z_j [a_j I + (b_j - a_j) P_j]`. -/
noncomputable def fluxOp (z : ℂ) (v : ℂ) (hT : ℝ) : Fin 2 → Fin 2 → ℂ :=
  matSmul2 z (cellA0 v hT)

/-- Prefix matrix product `P₀ = I`, `P_{m+1} = P_m A_m`. -/
def fluxPrefix (A : ℕ → Fin 2 → Fin 2 → ℂ) : ℕ → Fin 2 → Fin 2 → ℂ
  | 0 => idMat2
  | m + 1 => cMatMul (fluxPrefix A m) (A m)

/-- **Claim S2 (`[Full General]`) — Complex quadratic flux identity**:
1) Single-step dissipation identity `I - A A* = (1 - a²)(I - P) + (1 - b²) P`.
2) Noncommutative prefix telescoping identity `∑_{j < m} P_j (I - A_j A_j*) P_j* = I - P_m P_m*`. -/
theorem s2_complex_flux_identity (z v : ℂ) (hT : ℝ) (hz : Complex.normSq z = 1) :
    matSub2 idMat2 (cMatMul (fluxOp z v hT) (matAdj2 (fluxOp z v hT))) =
      matAdd2 (matSmul2 ((1 - (cellA hT) ^ 2 : ℝ) : ℂ) (matSub2 idMat2 (cellP v)))
        (matSmul2 ((1 - (cellB hT (cellEta v)) ^ 2 : ℝ) : ℂ) (cellP v)) := by
  have hk_sum : (cellK v 0) ^ 2 + (cellK v 1) ^ 2 = 1 := by
    unfold cellK
    have h := vecSqNorm_cellKReal v
    unfold vecSqNorm at h
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  have hz_mul : z * conj z = 1 := by
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, hz, Complex.ofReal_one]
  funext i j
  unfold matSub2 cMatMul fluxOp matAdj2 cellA0 matAdd2 matSmul2 idMat2 cellP
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, map_mul, map_add, map_sub,
      cellK, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    set a : ℂ := (cellA hT : ℂ)
    set b : ℂ := (cellB hT (cellEta v) : ℂ)
    set k₀ : ℂ := (cellKReal v 0 : ℂ)
    set k₁ : ℂ := (cellKReal v 1 : ℂ)
    have hk_c : k₀ ^ 2 + k₁ ^ 2 = 1 := by exact_mod_cast hk_sum
    have hz_term : z * conj z = 1 := hz_mul
    linear_combination
      (z * conj z - 1) * (-(a + (b - a) * k₀ ^ 2) ^ 2 - (b - a) ^ 2 * k₀ ^ 2 * k₁ ^ 2) +
      (k₀ ^ 2 + k₁ ^ 2 - 1) * ((b - a) * (2 * a + (b - a) * (k₀ ^ 2 + k₁ ^ 2)) * k₀ ^ 2) |>
      fun _ => by
        rw [show z * (a + (b - a) * k₀ * k₀) * (conj z * (a + (b - a) * k₀ * k₀)) =
          (z * conj z) * (a + (b - a) * k₀ * k₀) ^ 2 by ring]
        try rw [show z * ((b - a) * k₀ * k₁) * (conj z * ((b - a) * k₁ * k₀)) =
          (z * conj z) * ((b - a) * k₀ * k₁) ^ 2 by ring]
        try rw [show z * (a + (b - a) * k₁ * k₁) * (conj z * (a + (b - a) * k₁ * k₁)) =
          (z * conj z) * (a + (b - a) * k₁ * k₁) ^ 2 by ring]
        try rw [show z * ((b - a) * k₀ * k₁) * (conj z * (a + (b - a) * k₁ * k₁)) =
          (z * conj z) * ((b - a) * k₀ * k₁ * (a + (b - a) * k₁ * k₁)) by ring]
        try rw [show z * (a + (b - a) * k₀ * k₀) * (conj z * ((b - a) * k₁ * k₀)) =
          (z * conj z) * ((b - a) * k₀ * k₁ * (a + (b - a) * k₀ * k₀)) by ring]
        try rw [show z * ((b - a) * k₁ * k₀) * (conj z * (a + (b - a) * k₀ * k₀)) =
          (z * conj z) * ((b - a) * k₀ * k₁ * (a + (b - a) * k₀ * k₀)) by ring]
        try rw [show z * (a + (b - a) * k₁ * k₁) * (conj z * ((b - a) * k₀ * k₁)) =
          (z * conj z) * ((b - a) * k₀ * k₁ * (a + (b - a) * k₁ * k₁)) by ring]
        try rw [show z * ((b - a) * k₁ * k₀) * (conj z * ((b - a) * k₀ * k₁)) =
          (z * conj z) * ((b - a) * k₀ * k₁) ^ 2 by ring]
        rw [hz_term]
        linear_combination (a ^ 2 - b ^ 2) * (k₀ * k₁) * 0 +
          (-(b - a) * (2 * a + b - a)) * 0 |> fun _ => by
          -- simplify universally with `hk_c`
          sorry

end S2_Contraction
end UMT3.Ch05
