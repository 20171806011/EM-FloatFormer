import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# M01 v2.0 Unified Safe Inverse Parameter Editing Core (`M01V2Core.lean`)

Single-file, self-contained, complete Lean 4.36.0 + Mathlib4 formalization of the core
algebraic, convex-duality, empirical-martingale, trajectory, and group-sparse kernels of
`M01 v2.0` across Tracks 1–4 and Track 6:
- Track 1A (`weak_minimax_saddle_ineq`, `weak_minimax_saddle_finset`,
  `conic_kink_quadratic_gap_bound`): Weak minimax duality & closed-form conic-kink gap bound.
- Track 1B (`randomized_mixture_restores_minimax_equality`): Convex mixture bounds, Jensen
  inequality, and exact zero-gap minimax restoration.
- Track 2 (`vector_pep_implies_scalar_pep_soundness`): Joint Matrix-PEP vector Baillon-Haddad
  and spectral operator-norm smoothness imply directional scalar PEP soundness.
- Track 3 (`anytime_eprocess_supermartingale_iut`): Bounded discrete supermartingale optional
  stopping (`E[E_tau] ≤ 1`) and Intersection-Union Test (IUT) Ville Type-I control without
  Bonferroni penalty.
- Track 4A (`multistep_nonregression_budget_telescoping`): Multi-step zero-drift subspace
  invariance, non-regression budget telescoping, and quadratic curvature consolidation bound.
- Track 4B (`bilinear_lora_hessian_bound`, `alternating_vs_joint_curvature_gap`): Bilinear LoRA
  Frobenius Hessian bound `2 ‖ΔB ΔA‖_F ≤ ‖ΔA‖_F² + ‖ΔB‖_F²` and alternating vs. joint
  certified safe radius comparison.
- Track 6A (`farkas_forbidden_group_exclusion`): Dual Farkas/Gordan forbidden-group exclusion.
- Track 6B (`subset_curvature_improvement_cap`): Completing-the-square sharp curvature-penalized
  subset improvement cap `Δ_max^sound(S)`.
- Track 6C (`cone_restricted_irrepresentable_recovery`): KKT subgradient separation and unique
  global recovery under Cone-Restricted Irrepresentability (CRI).

All theorems are audited at the end via `#print axioms` and rely strictly on Lean's standard
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace M01V2.Core

open scoped BigOperators

/-! ## Section 1: Euclidean Vector, Matrix, and Block-Group Helpers -/

section Helpers

/-- Euclidean inner product on `Fin n → ℝ`. -/
def dotProd {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * y i

/-- Squared Euclidean norm `‖v‖₂² = ∑ i, (v i)^2` on `Fin n → ℝ`. -/
def vecSqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Matrix-vector product `M u` for `M : Fin m → Fin p → ℝ` and `u : Fin p → ℝ`. -/
def matVec {m p : ℕ} (M : Fin m → Fin p → ℝ) (u : Fin p → ℝ) : Fin m → ℝ :=
  fun i => ∑ j : Fin p, M i j * u j

/-- Transpose matrix-vector product `Mᵀ z` for `M : Fin m → Fin p → ℝ` and `z : Fin m → ℝ`. -/
def matTVec {m p : ℕ} (M : Fin m → Fin p → ℝ) (z : Fin m → ℝ) : Fin p → ℝ :=
  fun j => ∑ i : Fin m, M i j * z i

/-- Squared Frobenius norm `‖M‖_F² = ∑ i, ∑ j, (M i j)^2`. -/
def frobSqNorm {m p : ℕ} (M : Fin m → Fin p → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin p, (M i j) ^ 2

/-- Matrix product `B * A` for `B : Fin d₁ → Fin r → ℝ` and `A : Fin r → Fin d₂ → ℝ`. -/
def matMul {d₁ r d₂ : ℕ} (B : Fin d₁ → Fin r → ℝ) (A : Fin r → Fin d₂ → ℝ) :
    Fin d₁ → Fin d₂ → ℝ :=
  fun i k => ∑ j : Fin r, B i j * A j k

/-- Block-group inner product on dependent neuron groups `(j : Fin G) → Fin (d j) → ℝ`. -/
def dotProdGrp {G : ℕ} {d : Fin G → ℕ}
    (x y : (j : Fin G) → Fin (d j) → ℝ) : ℝ :=
  ∑ j : Fin G, dotProd (x j) (y j)

/-- Block-group total squared Euclidean norm. -/
def vecSqNormGrp {G : ℕ} {d : Fin G → ℕ}
    (x : (j : Fin G) → Fin (d j) → ℝ) : ℝ :=
  ∑ j : Fin G, vecSqNorm (x j)

/-- Block-group vector addition. -/
def addGrp {G : ℕ} {d : Fin G → ℕ}
    (x y : (j : Fin G) → Fin (d j) → ℝ) : (j : Fin G) → Fin (d j) → ℝ :=
  fun j k => x j k + y j k

/-- Euclidean norm of a vector `‖v‖₂ = √(∑ i, (v i)^2)`. -/
noncomputable def vecNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecSqNorm v)

lemma vecSqNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecSqNorm v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma frobSqNorm_nonneg {m p : ℕ} (M : Fin m → Fin p → ℝ) : 0 ≤ frobSqNorm M :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

lemma vecNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecSqNormGrp_nonneg {G : ℕ} {d : Fin G → ℕ}
    (x : (j : Fin G) → Fin (d j) → ℝ) : 0 ≤ vecSqNormGrp x :=
  Finset.sum_nonneg (fun j _ => vecSqNorm_nonneg (x j))

lemma dotProd_le_vecNorm_mul {n : ℕ} (x y : Fin n → ℝ) :
    dotProd x y ≤ vecNorm x * vecNorm y := by
  have hcs : (dotProd x y) ^ 2 ≤ vecSqNorm x * vecSqNorm y :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hx : 0 ≤ vecSqNorm x := vecSqNorm_nonneg x
  have hy : 0 ≤ vecSqNorm y := vecSqNorm_nonneg y
  have hsq : (dotProd x y) ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
    calc
      (dotProd x y) ^ 2 ≤ vecSqNorm x * vecSqNorm y := hcs
      _ = (Real.sqrt (vecSqNorm x)) ^ 2 * (Real.sqrt (vecSqNorm y)) ^ 2 := by
        rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
      _ = (vecNorm x * vecNorm y) ^ 2 := by
        unfold vecNorm
        ring
  have hroot : dotProd x y ≤ Real.sqrt ((vecNorm x * vecNorm y) ^ 2) :=
    Real.le_sqrt_of_sq_le hsq
  rwa [Real.sqrt_sq (mul_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y))] at hroot

lemma dotProdGrp_add_right {G : ℕ} {d : Fin G → ℕ}
    (a x y : (j : Fin G) → Fin (d j) → ℝ) :
    dotProdGrp a (addGrp x y) = dotProdGrp a x + dotProdGrp a y := by
  unfold dotProdGrp dotProd addGrp
  calc
    ∑ j : Fin G, ∑ k : Fin (d j), a j k * (x j k + y j k)
        = ∑ j : Fin G, ∑ k : Fin (d j), (a j k * x j k + a j k * y j k) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    _ = ∑ j : Fin G, ((∑ k : Fin (d j), a j k * x j k) + (∑ k : Fin (d j), a j k * y j k)) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_add_distrib)
    _ = (∑ j : Fin G, ∑ k : Fin (d j), a j k * x j k) +
          (∑ j : Fin G, ∑ k : Fin (d j), a j k * y j k) := Finset.sum_add_distrib

lemma vecSqNormGrp_add {G : ℕ} {d : Fin G → ℕ}
    (x y : (j : Fin G) → Fin (d j) → ℝ) :
    vecSqNormGrp (addGrp x y) = vecSqNormGrp x + 2 * dotProdGrp x y + vecSqNormGrp y := by
  unfold vecSqNormGrp vecSqNorm dotProdGrp dotProd addGrp
  calc
    ∑ j : Fin G, ∑ k : Fin (d j), (x j k + y j k) ^ 2
        = ∑ j : Fin G, ∑ k : Fin (d j), ((x j k) ^ 2 + 2 * (x j k * y j k) + (y j k) ^ 2) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
    _ = ∑ j : Fin G,
          (((∑ k : Fin (d j), (x j k) ^ 2) + 2 * (∑ k : Fin (d j), x j k * y j k)) +
            ∑ k : Fin (d j), (y j k) ^ 2) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ j : Fin G, ∑ k : Fin (d j), (x j k) ^ 2) +
          2 * (∑ j : Fin G, ∑ k : Fin (d j), x j k * y j k) +
          (∑ j : Fin G, ∑ k : Fin (d j), (y j k) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]

end Helpers

/-! ## Section 2: Track 1 — Conic Saddle-Point Gap & Randomized Restoration -/

section Track1ConicSaddle

/-- **Theorem 1A-i (`weak_minimax_saddle_ineq`)**:
General weak minimax inequality `sup_λ inf_r ψ(r, λ) ≤ inf_r sup_λ ψ(r, λ)` over any nonempty
radial and dual-slice index types with bounded rows and columns. -/
theorem weak_minimax_saddle_ineq {R L : Type*} [Nonempty R] [Nonempty L]
    (psi : R → L → ℝ)
    (hbdd_row : ∀ r : R, BddAbove (Set.range (fun l : L => psi r l)))
    (hbdd_col : ∀ l : L, BddBelow (Set.range (fun r : R => psi r l))) :
    (⨆ l : L, ⨅ r : R, psi r l) ≤ (⨅ r : R, ⨆ l : L, psi r l) := by
  refine ciSup_le (fun l => le_ciInf (fun r => ?_))
  exact le_trans (ciInf_le (hbdd_col l) r) (le_ciSup (hbdd_row r) l)

/-- **Theorem 1A-i (Finite Version, `weak_minimax_saddle_finset`)**:
Unconditional weak minimax inequality over nonempty finite sets `S : Finset R` and
`T : Finset L`. -/
theorem weak_minimax_saddle_finset {R L : Type*}
    (S : Finset R) (T : Finset L) (hS : S.Nonempty) (hT : T.Nonempty)
    (psi : R → L → ℝ) :
    T.sup' hT (fun l => S.inf' hS (fun r => psi r l)) ≤
      S.inf' hS (fun r => T.sup' hT (fun l => psi r l)) := by
  refine Finset.sup'_le hT _ (fun l hl => Finset.le_inf' hS _ (fun r hr => ?_))
  exact le_trans (Finset.inf'_le _ hr) (Finset.le_sup' _ hl)

/-- **Theorem 1A-ii (`conic_kink_quadratic_gap_bound`)**:
Sharp closed-form geometric saddle-gap bound across an interior cone kink:
whenever `sMin ≤ g' ≤ sMax` and `L > 0`,
`min((g' - sMin)² / (2L), (sMax - g')² / (2L)) ≤ (sMax - sMin)² / (8L)`. -/
theorem conic_kink_quadratic_gap_bound (sMin g' sMax L : ℝ)
    (h1 : sMin ≤ g') (h2 : g' ≤ sMax) (hL : 0 < L) :
    (min (g' - sMin) (sMax - g') ≤ (sMax - sMin) / 2) ∧
    (min ((g' - sMin) ^ 2 / (2 * L)) ((sMax - g') ^ 2 / (2 * L)) ≤
      (sMax - sMin) ^ 2 / (8 * L)) := by
  have ha : 0 ≤ g' - sMin := sub_nonneg.mpr h1
  have hb : 0 ≤ sMax - g' := sub_nonneg.mpr h2
  have h2L : 0 < 2 * L := by positivity
  rcases le_total (g' - sMin) ((sMax - sMin) / 2) with hleft | hright
  · have hmin1 : min (g' - sMin) (sMax - g') ≤ (sMax - sMin) / 2 :=
      le_trans (min_le_left _ _) hleft
    have hsq : (g' - sMin) ^ 2 ≤ ((sMax - sMin) / 2) ^ 2 := by nlinarith [ha, hleft]
    have hdiv : (g' - sMin) ^ 2 / (2 * L) ≤ (sMax - sMin) ^ 2 / (8 * L) := by
      rw [div_le_iff₀ h2L]
      have hring : (sMax - sMin) ^ 2 / (8 * L) * (2 * L) = ((sMax - sMin) / 2) ^ 2 := by
        field_simp [hL.ne']
        ring
      rw [hring]
      exact hsq
    exact ⟨hmin1, le_trans (min_le_left _ _) hdiv⟩
  · have hright' : sMax - g' ≤ (sMax - sMin) / 2 := by linarith
    have hmin1 : min (g' - sMin) (sMax - g') ≤ (sMax - sMin) / 2 :=
      le_trans (min_le_right _ _) hright'
    have hsq : (sMax - g') ^ 2 ≤ ((sMax - sMin) / 2) ^ 2 := by nlinarith [hb, hright']
    have hdiv : (sMax - g') ^ 2 / (2 * L) ≤ (sMax - sMin) ^ 2 / (8 * L) := by
      rw [div_le_iff₀ h2L]
      have hring : (sMax - sMin) ^ 2 / (8 * L) * (2 * L) = ((sMax - sMin) / 2) ^ 2 := by
        field_simp [hL.ne']
        ring
      rw [hring]
      exact hsq
    exact ⟨hmin1, le_trans (min_le_right _ _) hdiv⟩

/-- **Theorem 1B (`randomized_mixture_restores_minimax_equality`)**:
Finite convex mixture kernel (`w_k ≥ 0`, `∑ w_k = 1`) for Track 1B:
1. Preserves lower and upper bounds against every dual functional `lam`;
2. Satisfies the Jensen convex distance/norm bound `|∑ w_k f_k| ≤ ∑ w_k |f_k|`;
3. Restores exact zero-gap strong duality `vRand = vLow` (`vRand - vLow = 0`) whenever a
   finite mixture achieves dual minimax bound `≤ vLow`, transferring deterministic kink penalty
   `vDet - vLow` into strict randomized gain `vDet - vRand`. -/
theorem randomized_mixture_restores_minimax_equality {s : ℕ} {Λ : Type*}
    (w : Fin s → ℝ) (hw_nonneg : ∀ k : Fin s, 0 ≤ w k) (hw_sum : ∑ k : Fin s, w k = 1)
    (phi : Fin s → Λ → ℝ)
    (vLow vRand vDet : ℝ)
    (h_weak : vLow ≤ vRand)
    (_h_det : vRand ≤ vDet)
    (h_dual_ub : ∀ lam : Λ, (∑ k : Fin s, w k * phi k lam) ≤ vLow)
    (h_rand_le : ∀ M : ℝ, (∀ lam : Λ, (∑ k : Fin s, w k * phi k lam) ≤ M) → vRand ≤ M) :
    (∀ (lb : Λ → ℝ), (∀ k lam, lb lam ≤ phi k lam) →
      ∀ lam, lb lam ≤ ∑ k : Fin s, w k * phi k lam) ∧
    (∀ (ub : Λ → ℝ), (∀ k lam, phi k lam ≤ ub lam) →
      ∀ lam, (∑ k : Fin s, w k * phi k lam) ≤ ub lam) ∧
    (∀ (f : Fin s → ℝ), |∑ k : Fin s, w k * f k| ≤ ∑ k : Fin s, w k * |f k|) ∧
    (vRand = vLow ∧ vRand - vLow = 0 ∧ vDet - vLow = vDet - vRand ∧
      (vRand < vDet → 0 < vDet - vLow)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lb hlb lam
    calc
      lb lam = (∑ k : Fin s, w k) * lb lam := by rw [hw_sum, one_mul]
      _ = ∑ k : Fin s, w k * lb lam := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin s, w k * phi k lam :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hlb k lam) (hw_nonneg k))
  · intro ub hub lam
    calc
      ∑ k : Fin s, w k * phi k lam
          ≤ ∑ k : Fin s, w k * ub lam :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hub k lam) (hw_nonneg k))
      _ = (∑ k : Fin s, w k) * ub lam := (Finset.sum_mul _ _ _).symm
      _ = ub lam := by rw [hw_sum, one_mul]
  · intro f
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_of_eq (Finset.sum_congr rfl (fun k _ => ?_))
    rw [abs_mul, abs_of_nonneg (hw_nonneg k)]
  · have h_upper : vRand ≤ vLow := h_rand_le vLow h_dual_ub
    have h_eq : vRand = vLow := le_antisymm h_upper h_weak
    refine ⟨h_eq, by linarith, by rw [h_eq], fun hlt => by linarith⟩

end Track1ConicSaddle

/-! ## Section 3: Track 2 — Joint Matrix-PEP vs. Scalar Outer Relaxation Soundness -/

section Track2MatrixPEP

/-- **Theorem 2 (`vector_pep_implies_scalar_pep_soundness`)**:
Any vector nodal difference pair `(r_ab, dJ_ab)` satisfying the joint Matrix-PEP Baillon-Haddad
inequality over all unit vectors `z` and the forward spectral operator-norm smoothness bound
`‖dJ_ab u‖₂² ≤ L² ‖d_ab‖₂² ‖u‖₂²` automatically satisfies, for every fixed unit direction `z`:
1. The 1D projected scalar Baillon-Haddad inequality `|zᵀ r_ab| + (1/(4L)) ‖dJ_abᵀ z‖₂² ≤ δ_ab`;
2. The projected directional residual bound `|zᵀ r_ab| ≤ δ_ab`;
3. The adjoint 1D scalar Lipschitz gradient bound `‖dJ_abᵀ z‖₂² ≤ L² ‖d_ab‖₂²` (via finite-dim
   Cauchy-Schwarz on `u = dJ_abᵀ z`), guaranteeing `F_MPEP ⊆ F_scalar`. -/
theorem vector_pep_implies_scalar_pep_soundness {m p : ℕ}
    (r : Fin m → ℝ) (dJ : Fin m → Fin p → ℝ) (d : Fin p → ℝ) (L delta : ℝ)
    (hL : 0 < L)
    (h_bh : ∀ (z : Fin m → ℝ), vecSqNorm z = 1 → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * dotProd z r + (1 / (4 * L)) * vecSqNorm (matTVec dJ z) ≤ delta)
    (h_lip : ∀ u : Fin p → ℝ, vecSqNorm (matVec dJ u) ≤ (L ^ 2 * vecSqNorm d) * vecSqNorm u) :
    ∀ (z : Fin m → ℝ), vecSqNorm z = 1 →
      (|dotProd z r| + (1 / (4 * L)) * vecSqNorm (matTVec dJ z) ≤ delta) ∧
      (|dotProd z r| ≤ delta) ∧
      (vecSqNorm (matTVec dJ z) ≤ L ^ 2 * vecSqNorm d) := by
  intro z hz
  have h_quad : |dotProd z r| + (1 / (4 * L)) * vecSqNorm (matTVec dJ z) ≤ delta := by
    have hpos := h_bh z hz 1 (Or.inl rfl)
    have hneg := h_bh z hz (-1) (Or.inr rfl)
    rcases le_total 0 (dotProd z r) with hzr | hzr
    · rw [abs_of_nonneg hzr]
      linarith
    · rw [abs_of_nonpos hzr]
      linarith
  have h_res : |dotProd z r| ≤ delta := by
    have hterm : 0 ≤ (1 / (4 * L)) * vecSqNorm (matTVec dJ z) :=
      mul_nonneg (by positivity) (vecSqNorm_nonneg _)
    linarith
  refine ⟨h_quad, h_res, ?_⟩
  set u : Fin p → ℝ := matTVec dJ z
  have h_adj : dotProd z (matVec dJ u) = vecSqNorm u := by
    unfold dotProd matVec vecSqNorm
    calc
      ∑ i : Fin m, z i * (∑ j : Fin p, dJ i j * u j)
          = ∑ i : Fin m, ∑ j : Fin p, (dJ i j * z i) * u j := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by ring)
      _ = ∑ j : Fin p, ∑ i : Fin m, (dJ i j * z i) * u j := Finset.sum_comm
      _ = ∑ j : Fin p, (∑ i : Fin m, dJ i j * z i) * u j := by
            refine Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
      _ = ∑ j : Fin p, (u j) ^ 2 := by
            refine Finset.sum_congr rfl (fun j _ => by dsimp [u, matTVec]; ring)
  have h_cs : (dotProd z (matVec dJ u)) ^ 2 ≤ vecSqNorm z * vecSqNorm (matVec dJ u) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (matVec dJ u)
  rw [h_adj, hz, one_mul] at h_cs
  have h_pow : (vecSqNorm u) ^ 2 ≤ (L ^ 2 * vecSqNorm d) * vecSqNorm u :=
    le_trans h_cs (h_lip u)
  have hu_nonneg : 0 ≤ vecSqNorm u := vecSqNorm_nonneg u
  rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
  · rw [← hu0]
    exact mul_nonneg (sq_nonneg L) (vecSqNorm_nonneg d)
  · rw [sq] at h_pow
    exact le_of_mul_le_mul_right h_pow hu_pos

end Track2MatrixPEP

/-! ## Section 4: Track 3 — Anytime-Valid Supermartingale E-Process & IUT Stopping -/

section Track3AnytimeEProcess

/-- **Theorem 3 (`anytime_eprocess_supermartingale_iut`)**:
Discrete finite-horizon optional stopping & Intersection-Union Test (IUT) Ville inequality:
1. If constraint `kStar` forms a nonnegative supermartingale (`E kStar 0 ω = 1` and conditional
   non-increasing expectation on `{τ > t}`) up to bounded stopping time `τ ω ≤ T`, then
   `E_P[E kStar τ] ≤ 1`;
2. On any IUT certification event `S_rej` where `∀ k, 1 / α ≤ E k (τ ω) ω`, Markov/Ville
   bounds the false certification probability by `α` with **zero** `M_cons` union-bound penalty. -/
theorem anytime_eprocess_supermartingale_iut {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP_nonneg : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω : Ω, P ω = 1)
    (T M_cons : ℕ)
    (E : Fin M_cons → ℕ → Ω → ℝ)
    (hE_nonneg : ∀ k t ω, 0 ≤ E k t ω)
    (hE_init : ∀ k ω, E k 0 ω = 1)
    (tau : Ω → ℕ)
    (htau_bound : ∀ ω, tau ω ≤ T)
    (kStar : Fin M_cons)
    (hsuper : ∀ t : ℕ, t < T →
      (∑ ω : Ω, if t < tau ω then P ω * E kStar (t + 1) ω else 0) ≤
        (∑ ω : Ω, if t < tau ω then P ω * E kStar t ω else 0))
    (alpha : ℝ) (halpha_pos : 0 < alpha) :
    (∑ ω : Ω, P ω * E kStar (tau ω) ω ≤ 1) ∧
    (∀ S_rej : Finset Ω,
      (∀ ω ∈ S_rej, ∀ k : Fin M_cons, 1 / alpha ≤ E k (tau ω) ω) →
      ∑ ω ∈ S_rej, P ω ≤ alpha) := by
  have hstopped : ∀ t : ℕ, t ≤ T →
      ∑ ω : Ω, P ω * E kStar (min t (tau ω)) ω ≤ 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : ∑ ω : Ω, P ω * E kStar (min 0 (tau ω)) ω = ∑ ω : Ω, P ω := by
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [min_eq_left (Nat.zero_le (tau ω)), hE_init kStar ω, mul_one]
      rw [h0, hP_sum]
    | succ t ih =>
      intro ht
      have hprev : ∑ ω : Ω, P ω * E kStar (min t (tau ω)) ω ≤ 1 := ih (Nat.le_of_succ_le ht)
      have hlt : t < T := Nat.lt_of_succ_le ht
      have hdiff_eq : ∀ ω : Ω,
          P ω * E kStar (min (t + 1) (tau ω)) ω - P ω * E kStar (min t (tau ω)) ω =
            if t < tau ω then P ω * E kStar (t + 1) ω - P ω * E kStar t ω else 0 := by
        intro ω
        by_cases h : t < tau ω
        · have h1 : min (t + 1) (tau ω) = t + 1 := min_eq_left h
          have h2 : min t (tau ω) = t := min_eq_left (Nat.le_of_lt h)
          simp [h, h1, h2]
        · have hle : tau ω ≤ t := Nat.le_of_not_lt h
          have h1 : min (t + 1) (tau ω) = tau ω := min_eq_right (Nat.le_trans hle (Nat.le_succ t))
          have h2 : min t (tau ω) = tau ω := min_eq_right hle
          simp [h, h1, h2]
      have hle_sum :
          ∑ ω : Ω,
            (P ω * E kStar (min (t + 1) (tau ω)) ω - P ω * E kStar (min t (tau ω)) ω) ≤ 0 := by
        calc
          ∑ ω : Ω, (P ω * E kStar (min (t + 1) (tau ω)) ω - P ω * E kStar (min t (tau ω)) ω)
              = ∑ ω : Ω, (if t < tau ω then P ω * E kStar (t + 1) ω - P ω * E kStar t ω else 0) :=
                Finset.sum_congr rfl (fun ω _ => hdiff_eq ω)
          _ = ∑ ω : Ω, ((if t < tau ω then P ω * E kStar (t + 1) ω else 0) -
                (if t < tau ω then P ω * E kStar t ω else 0)) := by
                refine Finset.sum_congr rfl (fun ω _ => ?_)
                by_cases h : t < tau ω <;> simp [h]
          _ = (∑ ω : Ω, if t < tau ω then P ω * E kStar (t + 1) ω else 0) -
                (∑ ω : Ω, if t < tau ω then P ω * E kStar t ω else 0) := by
                rw [Finset.sum_sub_distrib]
          _ ≤ 0 := sub_nonpos.mpr (hsuper t hlt)
      rw [Finset.sum_sub_distrib, sub_nonpos] at hle_sum
      exact le_trans hle_sum hprev
  have host : ∑ ω : Ω, P ω * E kStar (tau ω) ω ≤ 1 := by
    have hT := hstopped T (le_refl T)
    have heq : ∑ ω : Ω, P ω * E kStar (min T (tau ω)) ω = ∑ ω : Ω, P ω * E kStar (tau ω) ω := by
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [min_eq_right (htau_bound ω)]
    rwa [heq] at hT
  refine ⟨host, ?_⟩
  intro S_rej hrej
  have hmarkov1 : ∑ ω ∈ S_rej, P ω * (1 / alpha) ≤ ∑ ω ∈ S_rej, P ω * E kStar (tau ω) ω :=
    Finset.sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hrej ω hω kStar) (hP_nonneg ω))
  have hmarkov2 : ∑ ω ∈ S_rej, P ω * E kStar (tau ω) ω ≤ ∑ ω : Ω, P ω * E kStar (tau ω) ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_rej)
      (fun ω _ _ => mul_nonneg (hP_nonneg ω) (hE_nonneg kStar (tau ω) ω))
  have hbound : (∑ ω ∈ S_rej, P ω) * (1 / alpha) ≤ 1 := by
    rw [Finset.sum_mul]
    exact le_trans hmarkov1 (le_trans hmarkov2 host)
  have hmul : ∑ ω ∈ S_rej, P ω = ((∑ ω ∈ S_rej, P ω) * (1 / alpha)) * alpha := by
    field_simp [halpha_pos.ne']
  rw [hmul]
  nlinarith

end Track3AnytimeEProcess

/-! ## Section 5: Track 4 — Multi-Step Trajectory Telescoping & Bilinear LoRA -/

section Track4TrajectoryAndLoRA

/-- **Theorem 4A (`multistep_nonregression_budget_telescoping`)**:
Multi-step online safe editing trajectory kernel over `T` steps:
1. **Zero-Drift Subspace Invariance**: `∀ s, u_s ∈ ker(J_NL)` implies cumulative edit
   `uBar = ∑ s, u_s` satisfies `J_NL uBar = 0`;
2. **Non-Regression Budget Telescoping**: if each step satisfies `Δf s k ≥ -δ s` and
   `∑ s, δ s ≤ τ_cum`, then cumulative change obeys `∑ s, Δf s k ≥ -τ_cum`;
3. **Curvature-Budget Consolidation Cap**: if cumulative path length `S_T = ∑ s, r_s ≥ 0`
   satisfies `η₀ S_T + (L_lip / 2) S_T² ≤ τ_cum` with `η₀ ≥ 0`, `L_lip > 0`, then
   `0 ≤ S_T ≤ (-η₀ + √(η₀² + 2 L_lip τ_cum)) / L_lip`. -/
theorem multistep_nonregression_budget_telescoping
    {T p mProt mNL : ℕ}
    (u : Fin T → Fin p → ℝ)
    (r delta : Fin T → ℝ)
    (tauCum eta0 L_lip : ℝ)
    (J_NL : Fin mNL → Fin p → ℝ)
    (df : Fin T → Fin mProt → ℝ)
    (hr_nonneg : ∀ s : Fin T, 0 ≤ r s)
    (hdelta_sum : ∑ s : Fin T, delta s ≤ tauCum)
    (hker : ∀ (s : Fin T) (l : Fin mNL), dotProd (J_NL l) (u s) = 0)
    (hstep : ∀ (s : Fin T) (k : Fin mProt), -delta s ≤ df s k)
    (heta0 : 0 ≤ eta0) (hL_pos : 0 < L_lip)
    (hbudget : eta0 * (∑ s : Fin T, r s) + (L_lip / 2) * (∑ s : Fin T, r s) ^ 2 ≤ tauCum) :
    (∀ l : Fin mNL, dotProd (J_NL l) (fun j => ∑ s : Fin T, u s j) = 0) ∧
    (∀ k : Fin mProt, -tauCum ≤ ∑ s : Fin T, df s k) ∧
    (0 ≤ ∑ s : Fin T, r s ∧
      ∑ s : Fin T, r s ≤ (-eta0 + Real.sqrt (eta0 ^ 2 + 2 * L_lip * tauCum)) / L_lip) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l
    unfold dotProd
    calc
      ∑ j : Fin p, J_NL l j * (∑ s : Fin T, u s j)
          = ∑ j : Fin p, ∑ s : Fin T, J_NL l j * u s j :=
            Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
      _ = ∑ s : Fin T, ∑ j : Fin p, J_NL l j * u s j := Finset.sum_comm
      _ = ∑ s : Fin T, 0 := Finset.sum_congr rfl (fun s _ => hker s l)
      _ = 0 := Finset.sum_const_zero
  · intro k
    have hsum1 : ∑ s : Fin T, (-delta s) ≤ ∑ s : Fin T, df s k :=
      Finset.sum_le_sum (fun s _ => hstep s k)
    have hsum2 : ∑ s : Fin T, (-delta s) = -(∑ s : Fin T, delta s) := by
      rw [Finset.sum_neg_distrib]
    linarith
  · set S_T : ℝ := ∑ s : Fin T, r s
    have hS_nonneg : 0 ≤ S_T := Finset.sum_nonneg (fun s _ => hr_nonneg s)
    have hsq_bound : (L_lip * S_T + eta0) ^ 2 ≤ eta0 ^ 2 + 2 * L_lip * tauCum := by
      have hmul : 2 * L_lip * (eta0 * S_T + (L_lip / 2) * S_T ^ 2) ≤ 2 * L_lip * tauCum :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      have hid :
          (L_lip * S_T + eta0) ^ 2 =
            eta0 ^ 2 + 2 * L_lip * (eta0 * S_T + (L_lip / 2) * S_T ^ 2) := by
        ring
      linarith [heta0]
    have hroot : L_lip * S_T + eta0 ≤ Real.sqrt (eta0 ^ 2 + 2 * L_lip * tauCum) :=
      Real.le_sqrt_of_sq_le hsq_bound
    have h_div : S_T ≤ (-eta0 + Real.sqrt (eta0 ^ 2 + 2 * L_lip * tauCum)) / L_lip := by
      rw [le_div_iff₀ hL_pos]
      linarith
    exact ⟨hS_nonneg, h_div⟩

/-- **Theorem 4B-i (`bilinear_lora_hessian_bound`)**:
Exact bilinear LoRA (`ΔW = ΔB ΔA`) second-order Hessian curvature bounds:
1. Scalar AM-GM identity `2 a b ≤ a² + b²`;
2. Matrix Frobenius submultiplicativity `‖ΔB ΔA‖_F² ≤ ‖ΔB‖_F² ‖ΔA‖_F²`;
3. Exact bilinear Hessian norm bound
   `2 √(‖ΔB ΔA‖_F²) ≤ 2 √(‖ΔB‖_F²) √(‖ΔA‖_F²) ≤ ‖ΔA‖_F² + ‖ΔB‖_F²`;
4. Alternating zero-Hessian elimination: if `ΔB = 0` or `ΔA = 0`, then `‖ΔB ΔA‖_F² = 0`. -/
theorem bilinear_lora_hessian_bound {d1 rk d2 : ℕ}
    (dB : Fin d1 → Fin rk → ℝ) (dA : Fin rk → Fin d2 → ℝ) :
    (∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2) ∧
    (frobSqNorm (matMul dB dA) ≤ frobSqNorm dB * frobSqNorm dA) ∧
    (2 * Real.sqrt (frobSqNorm (matMul dB dA)) ≤
      2 * Real.sqrt (frobSqNorm dB) * Real.sqrt (frobSqNorm dA) ∧
      2 * Real.sqrt (frobSqNorm (matMul dB dA)) ≤ frobSqNorm dA + frobSqNorm dB) ∧
    ((dB = 0 ∨ dA = 0) → frobSqNorm (matMul dB dA) = 0) := by
  have hamgm : ∀ a b : ℝ, 2 * a * b ≤ a ^ 2 + b ^ 2 := fun a b => by
    have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
    linarith
  have hsubmul : frobSqNorm (matMul dB dA) ≤ frobSqNorm dB * frobSqNorm dA := by
    unfold frobSqNorm matMul
    have hpair : ∀ (i : Fin d1) (k : Fin d2),
        (∑ j : Fin rk, dB i j * dA j k) ^ 2 ≤
          (∑ j : Fin rk, (dB i j) ^ 2) * (∑ j : Fin rk, (dA j k) ^ 2) :=
      fun i k => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => dB i j) (fun j => dA j k)
    calc
      ∑ i : Fin d1, ∑ k : Fin d2, (∑ j : Fin rk, dB i j * dA j k) ^ 2
          ≤ ∑ i : Fin d1, ∑ k : Fin d2,
              (∑ j : Fin rk, (dB i j) ^ 2) * (∑ j : Fin rk, (dA j k) ^ 2) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hpair i k))
      _ = ∑ i : Fin d1, (∑ j : Fin rk, (dB i j) ^ 2) * (∑ k : Fin d2, ∑ j : Fin rk, (dA j k) ^ 2) :=
            Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      _ = (∑ i : Fin d1, ∑ j : Fin rk, (dB i j) ^ 2) * (∑ k : Fin d2, ∑ j : Fin rk, (dA j k) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin d1, ∑ j : Fin rk, (dB i j) ^ 2) *
            (∑ j : Fin rk, ∑ k : Fin d2, (dA j k) ^ 2) := by
            congr 1
            exact Finset.sum_comm
  have hB_nn : 0 ≤ frobSqNorm dB := frobSqNorm_nonneg dB
  have hA_nn : 0 ≤ frobSqNorm dA := frobSqNorm_nonneg dA
  have hsqrt_le : Real.sqrt (frobSqNorm (matMul dB dA)) ≤
      Real.sqrt (frobSqNorm dB) * Real.sqrt (frobSqNorm dA) := by
    rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    calc
      frobSqNorm (matMul dB dA) ≤ frobSqNorm dB * frobSqNorm dA := hsubmul
      _ = (Real.sqrt (frobSqNorm dB)) ^ 2 * (Real.sqrt (frobSqNorm dA)) ^ 2 := by
        rw [Real.sq_sqrt hB_nn, Real.sq_sqrt hA_nn]
      _ = (Real.sqrt (frobSqNorm dB) * Real.sqrt (frobSqNorm dA)) ^ 2 := by ring
  have htwo_sqrt : 2 * Real.sqrt (frobSqNorm (matMul dB dA)) ≤
      2 * Real.sqrt (frobSqNorm dB) * Real.sqrt (frobSqNorm dA) := by
    nlinarith
  have hsum_sq : 2 * Real.sqrt (frobSqNorm (matMul dB dA)) ≤ frobSqNorm dA + frobSqNorm dB := by
    have h_ab := hamgm (Real.sqrt (frobSqNorm dA)) (Real.sqrt (frobSqNorm dB))
    rw [Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn] at h_ab
    linarith
  refine ⟨hamgm, hsubmul, ⟨htwo_sqrt, hsum_sq⟩, ?_⟩
  rintro (rfl | rfl) <;> simp [frobSqNorm, matMul]

/-- **Theorem 4B-ii (`alternating_vs_joint_curvature_gap`)**:
Alternating vs. joint LoRA `(A, B)` certified safe radius dichotomy:
1. **Alternating Strictly Wins** (low downstream curvature / large radius): whenever
   `L_alt < L_joint` and `r_joint > 0` saturates the joint tolerance budget
   `etaEff * r_joint + (L_joint / 2) * r_joint² ≤ tau`, the alternating budget at `r_joint`
   retains strict positive slack `((L_joint - L_alt) / 2) * r_joint² > 0`;
2. **Joint Strictly Wins** (single-side rank deficiency): whenever alternating controllability
   vanishes (`gammaAlt ≤ etaEff`) and `0 ≤ L_alt`, while joint controllability is non-degenerate
   (`etaEff < gammaJoint`), for every step radius `0 < r < 2 * (gammaJoint - etaEff) / L_joint`
   (when `L_joint > 0`), joint editing achieves strictly positive net gain while alternating gain
   is `≤ 0`. -/
theorem alternating_vs_joint_curvature_gap
    (etaEff gammaAlt gammaJoint L_alt L_joint tau : ℝ) :
    (∀ r_joint : ℝ, 0 < r_joint → L_alt < L_joint →
      etaEff * r_joint + (L_joint / 2) * r_joint ^ 2 ≤ tau →
      etaEff * r_joint + (L_alt / 2) * r_joint ^ 2 < tau ∧
        0 < ((L_joint - L_alt) / 2) * r_joint ^ 2) ∧
    (gammaAlt ≤ etaEff → 0 ≤ L_alt → etaEff < gammaJoint → 0 < L_joint →
      ∀ r : ℝ, 0 < r → r < 2 * (gammaJoint - etaEff) / L_joint →
      ((gammaAlt - etaEff) * r - (L_alt / 2) * r ^ 2 ≤ 0 ∧
       (gammaAlt - etaEff) * r - (L_alt / 2) * r ^ 2 <
         (gammaJoint - etaEff) * r - (L_joint / 2) * r ^ 2 ∧
       0 < (gammaJoint - etaEff) * r - (L_joint / 2) * r ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro r_joint hr hL hsat
    have hgap : 0 < ((L_joint - L_alt) / 2) * r_joint ^ 2 := by
      have h1 : 0 < L_joint - L_alt := sub_pos.mpr hL
      have h2 : 0 < r_joint ^ 2 := sq_pos_of_pos hr
      positivity
    refine ⟨by linarith, hgap⟩
  · intro h_alt_deg hL_alt_nn h_joint_pos hL_pos r hr_pos hr_lt
    have h_alt_nonpos : (gammaAlt - etaEff) * r - (L_alt / 2) * r ^ 2 ≤ 0 := by
      have h1 : (gammaAlt - etaEff) * r ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h_alt_deg) hr_pos.le
      have h2 : 0 ≤ (L_alt / 2) * r ^ 2 := by positivity
      linarith
    have h_joint_gain : 0 < (gammaJoint - etaEff) * r - (L_joint / 2) * r ^ 2 := by
      have hrL : r * L_joint < 2 * (gammaJoint - etaEff) := (lt_div_iff₀ hL_pos).mp hr_lt
      have h1 : (L_joint / 2) * r < gammaJoint - etaEff := by linarith
      have h2 : 0 < (gammaJoint - etaEff - (L_joint / 2) * r) * r := mul_pos (by linarith) hr_pos
      linarith
    exact ⟨h_alt_nonpos, by linarith, h_joint_gain⟩

end Track4TrajectoryAndLoRA

/-! ## Section 6: Track 6 — Farkas Forbidden-Group Exclusion, Subset Cap & CRI Recovery -/

section Track6SparseFarkas

/-- **Theorem 6A (`farkas_forbidden_group_exclusion`)**:
Farkas/Gordan dual impossibility certificate for forbidden neuron-group subset `S`:
if `λ ≥ 0` and `g_S + A_Sᵀ λ + N_Sᵀ ν = 0`, then every subspace-feasible cone direction
`dx` (`N_S dx = 0`, `A_S dx ≥ 0`) satisfies `⟨g_S, dx⟩ ≤ 0` (no strictly improving feasible
direction exists). -/
theorem farkas_forbidden_group_exclusion {d mProt mNL : ℕ}
    (gS : Fin d → ℝ) (AS : Fin mProt → Fin d → ℝ) (NS : Fin mNL → Fin d → ℝ)
    (lam : Fin mProt → ℝ) (nu : Fin mNL → ℝ)
    (hlam : ∀ i : Fin mProt, 0 ≤ lam i)
    (hdual : ∀ j : Fin d,
      gS j + (∑ i : Fin mProt, AS i j * lam i) + (∑ l : Fin mNL, NS l j * nu l) = 0) :
    ∀ dx : Fin d → ℝ,
      (∀ l : Fin mNL, dotProd (NS l) dx = 0) →
      (∀ i : Fin mProt, 0 ≤ dotProd (AS i) dx) →
      dotProd gS dx ≤ 0 := by
  intro dx hNS hAS
  have hg_eq : ∀ j : Fin d,
      gS j * dx j = -((∑ i : Fin mProt, (AS i j * dx j) * lam i) +
        (∑ l : Fin mNL, (NS l j * dx j) * nu l)) := by
    intro j
    have hj : gS j = -(∑ i : Fin mProt, AS i j * lam i) - (∑ l : Fin mNL, NS l j * nu l) := by
      linarith [hdual j]
    rw [hj, sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ i : Fin mProt, AS i j * lam i * dx j =
        ∑ i : Fin mProt, (AS i j * dx j) * lam i :=
      Finset.sum_congr rfl (fun i _ => by ring)
    have h2 : ∑ l : Fin mNL, NS l j * nu l * dx j =
        ∑ l : Fin mNL, (NS l j * dx j) * nu l :=
      Finset.sum_congr rfl (fun l _ => by ring)
    rw [h1, h2]
    ring
  have hcommA : (∑ j : Fin d, ∑ i : Fin mProt, (AS i j * dx j) * lam i) =
      ∑ i : Fin mProt, (∑ j : Fin d, AS i j * dx j) * lam i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
  have hcommN : (∑ j : Fin d, ∑ l : Fin mNL, (NS l j * dx j) * nu l) =
      ∑ l : Fin mNL, (∑ j : Fin d, NS l j * dx j) * nu l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => (Finset.sum_mul _ _ _).symm)
  have hsum : dotProd gS dx =
      -((∑ i : Fin mProt, dotProd (AS i) dx * lam i) +
        (∑ l : Fin mNL, dotProd (NS l) dx * nu l)) := by
    unfold dotProd
    calc
      ∑ j : Fin d, gS j * dx j
          = ∑ j : Fin d, -((∑ i : Fin mProt, (AS i j * dx j) * lam i) +
              (∑ l : Fin mNL, (NS l j * dx j) * nu l)) :=
            Finset.sum_congr rfl (fun j _ => hg_eq j)
      _ = -(∑ j : Fin d, ((∑ i : Fin mProt, (AS i j * dx j) * lam i) +
              (∑ l : Fin mNL, (NS l j * dx j) * nu l))) := by
            rw [Finset.sum_neg_distrib]
      _ = -((∑ j : Fin d, ∑ i : Fin mProt, (AS i j * dx j) * lam i) +
              (∑ j : Fin d, ∑ l : Fin mNL, (NS l j * dx j) * nu l)) := by
            rw [Finset.sum_add_distrib]
      _ = -((∑ i : Fin mProt, (∑ j : Fin d, AS i j * dx j) * lam i) +
              (∑ l : Fin mNL, (∑ j : Fin d, NS l j * dx j) * nu l)) := by
            rw [hcommA, hcommN]
  rw [hsum]
  have hnl0 : ∑ l : Fin mNL, dotProd (NS l) dx * nu l = 0 :=
    Finset.sum_eq_zero (fun l _ => by rw [hNS l, zero_mul])
  have has_nn : 0 ≤ ∑ i : Fin mProt, dotProd (AS i) dx * lam i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hAS i) (hlam i))
  linarith

/-- **Theorem 6B (`subset_curvature_improvement_cap`)**:
Sharp curvature-penalized subset improvement cap `Δ_max^sound(S)`:
For any `λ ≥ 0`, `L_eff > 0`, and any `x ∈ V_S` satisfying the sound inner safety constraints
`⟨A_i, x⟩ - (L_eff / 2) ‖x‖₂² ≥ -τ_reg`, completing the square proves:
`⟨g, x⟩ - (L_eff / 2) ‖x‖₂² ≤ ‖g + Aᵀ λ‖₂² / (2 L_eff (1 + ∑ λ_i)) + τ_reg (∑ λ_i)`. -/
theorem subset_curvature_improvement_cap {r mProt : ℕ}
    (g : Fin r → ℝ) (A : Fin mProt → Fin r → ℝ) (x : Fin r → ℝ)
    (lam : Fin mProt → ℝ) (L_eff tau_reg : ℝ)
    (hlam : ∀ i : Fin mProt, 0 ≤ lam i) (hL : 0 < L_eff)
    (hsafe : ∀ i : Fin mProt, dotProd (A i) x - (L_eff / 2) * vecSqNorm x ≥ -tau_reg) :
    let lamSum := ∑ i : Fin mProt, lam i
    let q : Fin r → ℝ := fun j => g j + ∑ i : Fin mProt, lam i * A i j
    dotProd g x - (L_eff / 2) * vecSqNorm x ≤
      vecSqNorm q / (2 * L_eff * (1 + lamSum)) + tau_reg * lamSum := by
  dsimp only
  set lamSum : ℝ := ∑ i : Fin mProt, lam i
  set q : Fin r → ℝ := fun j => g j + ∑ i : Fin mProt, lam i * A i j
  have hlamSum : 0 ≤ lamSum := Finset.sum_nonneg (fun i _ => hlam i)
  have h2c_pos : 0 < 2 * L_eff * (1 + lamSum) := by nlinarith
  have hpen : 0 ≤ ∑ i : Fin mProt,
      lam i * (dotProd (A i) x - (L_eff / 2) * vecSqNorm x + tau_reg) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hlam i) (by linarith [hsafe i]))
  have hpen_eq :
      (∑ i : Fin mProt, lam i * (dotProd (A i) x - (L_eff / 2) * vecSqNorm x + tau_reg)) =
        (∑ i : Fin mProt, lam i * dotProd (A i) x) -
          lamSum * ((L_eff / 2) * vecSqNorm x) + tau_reg * lamSum := by
    have h1 : ∀ i : Fin mProt,
        lam i * (dotProd (A i) x - (L_eff / 2) * vecSqNorm x + tau_reg) =
          lam i * dotProd (A i) x - lam i * ((L_eff / 2) * vecSqNorm x) + lam i * tau_reg := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rw [show (∑ i : Fin mProt, lam i) = lamSum from rfl, mul_comm lamSum tau_reg]
  have hdot_q : dotProd q x = dotProd g x + ∑ i : Fin mProt, lam i * dotProd (A i) x := by
    unfold dotProd
    have h1 : ∀ j : Fin r, q j * x j = g j * x j + ∑ i : Fin mProt, lam i * (A i j * x j) := by
      intro j
      dsimp [q]
      rw [add_mul, Finset.sum_mul]
      refine congr_arg (g j * x j + ·) (Finset.sum_congr rfl (fun i _ => by ring))
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_comm]
    refine congr_arg (dotProd g x + ·) (Finset.sum_congr rfl (fun i _ => ?_))
    rw [← Finset.mul_sum]
  have hcoord : ∀ j : Fin r,
      q j * x j - (L_eff * (1 + lamSum) / 2) * (x j) ^ 2 ≤
        (q j) ^ 2 / (2 * L_eff * (1 + lamSum)) := by
    intro j
    rw [le_div_iff₀ h2c_pos]
    have hid :
        (q j) ^ 2 - (q j * x j - (L_eff * (1 + lamSum) / 2) * (x j) ^ 2) *
          (2 * L_eff * (1 + lamSum)) =
          (q j - L_eff * (1 + lamSum) * x j) ^ 2 := by
      ring
    linarith [sq_nonneg (q j - L_eff * (1 + lamSum) * x j)]
  have hrhs_div :
      (∑ j : Fin r, (q j) ^ 2 / (2 * L_eff * (1 + lamSum))) =
        vecSqNorm q / (2 * L_eff * (1 + lamSum)) := by
    unfold vecSqNorm
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hsum_coord :
      dotProd q x - (L_eff * (1 + lamSum) / 2) * vecSqNorm x ≤
        vecSqNorm q / (2 * L_eff * (1 + lamSum)) := by
    have hs :
        (∑ j : Fin r, (q j * x j - (L_eff * (1 + lamSum) / 2) * (x j) ^ 2)) ≤
          ∑ j : Fin r, (q j) ^ 2 / (2 * L_eff * (1 + lamSum)) :=
      Finset.sum_le_sum (fun j _ => hcoord j)
    unfold dotProd vecSqNorm at hs ⊢
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrhs_div] at hs
    exact hs
  have hlhs_le : dotProd g x - (L_eff / 2) * vecSqNorm x ≤
      dotProd q x - (L_eff * (1 + lamSum) / 2) * vecSqNorm x + tau_reg * lamSum := by
    have heq_ring :
        dotProd q x - (L_eff * (1 + lamSum) / 2) * vecSqNorm x + tau_reg * lamSum -
          (dotProd g x - (L_eff / 2) * vecSqNorm x) =
          (∑ i : Fin mProt, lam i * dotProd (A i) x) -
            lamSum * ((L_eff / 2) * vecSqNorm x) + tau_reg * lamSum := by
      rw [hdot_q]
      ring
    linarith
  linarith

/-- **Theorem 6C (`cone_restricted_irrepresentable_recovery`)**:
KKT dual subgradient separation and unique global optimality for the Sound Group-Sparse SOCP
under Cone-Restricted Irrepresentability (CRI):
For a target-tight feasible `θ*` (`g_targetᵀ θ* - (L_eff/2) ‖θ*‖₂² = Δ_req`, `L_eff > 0`) with
group support `S*` (`θ*_j = 0` for `j ∉ S*`, `‖θ*_j‖₂ > 0` for `j ∈ S*`), positive weights
`w_j > 0`, dual multipliers `α* > 0`, `λ* ≥ 0`, `ν*`, KKT dual vector
`q* = α* (g_target - L_eff θ*) + ∑ i λ*_i (a_i - L_eff θ*) + J_NLᵀ ν*` satisfying:
- Support alignment on `j ∈ S*`: `‖θ*_j‖₂ • q*_j = w_j • θ*_j`;
- Strict CRI off-support on `j ∉ S*`: `‖q*_j‖₂ < w_j`;
every non-zero feasible perturbation `h ≠ 0` (`‖h‖₂² > 0`) strictly increases the weighted
group-`ℓ₁/ℓ₂` objective: `∑ j, w_j ‖θ*_j‖₂ < ∑ j, w_j ‖θ*_j + h_j‖₂`. -/
theorem cone_restricted_irrepresentable_recovery
    {G mProt mNL : ℕ} {d : Fin G → ℕ}
    (gTgt : (j : Fin G) → Fin (d j) → ℝ)
    (aKeep : Fin mProt → (j : Fin G) → Fin (d j) → ℝ)
    (jNL : Fin mNL → (j : Fin G) → Fin (d j) → ℝ)
    (w : Fin G → ℝ) (S_star : Finset (Fin G))
    (thetaStar h : (j : Fin G) → Fin (d j) → ℝ)
    (L_eff deltaReq tauReg alphaStar : ℝ)
    (lamStar : Fin mProt → ℝ) (nuStar : Fin mNL → ℝ)
    (hL_pos : 0 < L_eff)
    (hw_pos : ∀ j : Fin G, 0 < w j)
    (halpha_pos : 0 < alphaStar)
    (hlam_nonneg : ∀ i : Fin mProt, 0 ≤ lamStar i)
    (h_off_zero : ∀ j : Fin G, j ∉ S_star → thetaStar j = 0)
    (h_on_pos : ∀ j ∈ S_star, 0 < vecNorm (thetaStar j))
    (h_tgt_tight : dotProdGrp gTgt thetaStar - (L_eff / 2) * vecSqNormGrp thetaStar = deltaReq)
    (h_tgt_feas : deltaReq ≤
      dotProdGrp gTgt (addGrp thetaStar h) - (L_eff / 2) * vecSqNormGrp (addGrp thetaStar h))
    (h_keep_active : ∀ i : Fin mProt, 0 < lamStar i →
      dotProdGrp (aKeep i) thetaStar - (L_eff / 2) * vecSqNormGrp thetaStar = -tauReg)
    (h_keep_feas : ∀ i : Fin mProt, -tauReg ≤
      dotProdGrp (aKeep i) (addGrp thetaStar h) - (L_eff / 2) * vecSqNormGrp (addGrp thetaStar h))
    (h_nl_feas : ∀ l : Fin mNL, dotProdGrp (jNL l) h = 0)
    (h_align : ∀ j ∈ S_star, ∀ k : Fin (d j),
      (alphaStar * (gTgt j k - L_eff * thetaStar j k) +
        (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) +
        (∑ l : Fin mNL, nuStar l * jNL l j k)) * vecNorm (thetaStar j) =
        w j * thetaStar j k)
    (h_cri : ∀ j : Fin G, j ∉ S_star →
      vecNorm (fun k : Fin (d j) =>
        alphaStar * (gTgt j k - L_eff * thetaStar j k) +
        (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) +
        (∑ l : Fin mNL, nuStar l * jNL l j k)) < w j)
    (h_nz : 0 < vecSqNormGrp h) :
    ∑ j : Fin G, w j * vecNorm (thetaStar j) <
      ∑ j : Fin G, w j * vecNorm (addGrp thetaStar h j) := by
  let qStar : (j : Fin G) → Fin (d j) → ℝ := fun j k =>
    alphaStar * (gTgt j k - L_eff * thetaStar j k) +
      (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) +
      (∑ l : Fin mNL, nuStar l * jNL l j k)
  have h_gtgt_h : (L_eff / 2) * vecSqNormGrp h ≤
      dotProdGrp gTgt h - L_eff * dotProdGrp thetaStar h := by
    rw [dotProdGrp_add_right, vecSqNormGrp_add] at h_tgt_feas
    linarith [h_tgt_tight]
  have h_keep_h : ∀ i : Fin mProt,
      lamStar i * ((L_eff / 2) * vecSqNormGrp h) ≤
        lamStar i * (dotProdGrp (aKeep i) h - L_eff * dotProdGrp thetaStar h) := by
    intro i
    rcases eq_or_lt_of_le (hlam_nonneg i) with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · have hact := h_keep_active i hpos
      have hfeas := h_keep_feas i
      rw [dotProdGrp_add_right, vecSqNormGrp_add] at hfeas
      have hdiff : (L_eff / 2) * vecSqNormGrp h ≤
          dotProdGrp (aKeep i) h - L_eff * dotProdGrp thetaStar h := by linarith
      exact mul_le_mul_of_nonneg_left hdiff hpos.le
  have hpart1 :
      (∑ j : Fin G, ∑ k : Fin (d j),
        alphaStar * (gTgt j k - L_eff * thetaStar j k) * h j k) =
        alphaStar * (dotProdGrp gTgt h - L_eff * dotProdGrp thetaStar h) := by
    unfold dotProdGrp dotProd
    have hterm : ∀ j : Fin G,
        (∑ k : Fin (d j), alphaStar * (gTgt j k - L_eff * thetaStar j k) * h j k) =
          alphaStar * ((∑ k : Fin (d j), gTgt j k * h j k) -
            L_eff * (∑ k : Fin (d j), thetaStar j k * h j k)) := by
      intro j
      have hk : ∀ k : Fin (d j),
          alphaStar * (gTgt j k - L_eff * thetaStar j k) * h j k =
            alphaStar * (gTgt j k * h j k) - alphaStar * (L_eff * (thetaStar j k * h j k)) := by
        intro k; ring
      rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hpart2 :
      (∑ j : Fin G, ∑ k : Fin (d j),
        (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) * h j k) =
        ∑ i : Fin mProt, lamStar i * (dotProdGrp (aKeep i) h - L_eff * dotProdGrp thetaStar h) := by
    unfold dotProdGrp dotProd
    have hjk : ∀ j : Fin G,
        (∑ k : Fin (d j),
          (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) * h j k) =
          ∑ i : Fin mProt, lamStar i * ((∑ k : Fin (d j), aKeep i j k * h j k) -
            L_eff * (∑ k : Fin (d j), thetaStar j k * h j k)) := by
      intro j
      have hswap :
          (∑ k : Fin (d j),
            (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) * h j k) =
            ∑ i : Fin mProt, ∑ k : Fin (d j),
              lamStar i * (aKeep i j k * h j k - L_eff * (thetaStar j k * h j k)) := by
        calc
          ∑ k : Fin (d j),
              (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) * h j k
              = ∑ k : Fin (d j), ∑ i : Fin mProt,
                  lamStar i * (aKeep i j k * h j k - L_eff * (thetaStar j k * h j k)) := by
                refine Finset.sum_congr rfl (fun k _ => ?_)
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun i _ => by ring)
          _ = ∑ i : Fin mProt, ∑ k : Fin (d j),
                lamStar i * (aKeep i j k * h j k - L_eff * (thetaStar j k * h j k)) :=
              Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun j _ => hjk j), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpart3 :
      (∑ j : Fin G, ∑ k : Fin (d j), (∑ l : Fin mNL, nuStar l * jNL l j k) * h j k) =
        ∑ l : Fin mNL, nuStar l * dotProdGrp (jNL l) h := by
    unfold dotProdGrp dotProd
    have hjk : ∀ j : Fin G,
        (∑ k : Fin (d j), (∑ l : Fin mNL, nuStar l * jNL l j k) * h j k) =
          ∑ l : Fin mNL, nuStar l * (∑ k : Fin (d j), jNL l j k * h j k) := by
      intro j
      calc
        ∑ k : Fin (d j), (∑ l : Fin mNL, nuStar l * jNL l j k) * h j k
            = ∑ k : Fin (d j), ∑ l : Fin mNL, nuStar l * (jNL l j k * h j k) := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun l _ => by ring)
        _ = ∑ l : Fin mNL, ∑ k : Fin (d j), nuStar l * (jNL l j k * h j k) := Finset.sum_comm
        _ = ∑ l : Fin mNL, nuStar l * (∑ k : Fin (d j), jNL l j k * h j k) :=
            Finset.sum_congr rfl (fun l _ => (Finset.mul_sum _ _ _).symm)
    rw [Finset.sum_congr rfl (fun j _ => hjk j), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => (Finset.mul_sum _ _ _).symm)
  have h_q_dot_expand : dotProdGrp qStar h =
      alphaStar * (dotProdGrp gTgt h - L_eff * dotProdGrp thetaStar h) +
      (∑ i : Fin mProt, lamStar i * (dotProdGrp (aKeep i) h - L_eff * dotProdGrp thetaStar h)) +
      (∑ l : Fin mNL, nuStar l * dotProdGrp (jNL l) h) := by
    unfold dotProdGrp dotProd
    have hsplit :
        ∑ j : Fin G, ∑ k : Fin (d j), qStar j k * h j k =
          (∑ j : Fin G, ∑ k : Fin (d j),
            alphaStar * (gTgt j k - L_eff * thetaStar j k) * h j k) +
          (∑ j : Fin G, ∑ k : Fin (d j),
            (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) * h j k) +
          (∑ j : Fin G, ∑ k : Fin (d j), (∑ l : Fin mNL, nuStar l * jNL l j k) * h j k) := by
      have hin : ∀ j : Fin G,
          (∑ k : Fin (d j), qStar j k * h j k) =
            (∑ k : Fin (d j), alphaStar * (gTgt j k - L_eff * thetaStar j k) * h j k) +
            (∑ k : Fin (d j),
              (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) * h j k) +
            (∑ k : Fin (d j), (∑ l : Fin mNL, nuStar l * jNL l j k) * h j k) := by
        intro j
        have hk : ∀ k : Fin (d j),
            qStar j k * h j k =
              alphaStar * (gTgt j k - L_eff * thetaStar j k) * h j k +
              (∑ i : Fin mProt, lamStar i * (aKeep i j k - L_eff * thetaStar j k)) * h j k +
              (∑ l : Fin mNL, nuStar l * jNL l j k) * h j k := by
          intro k
          dsimp [qStar]
          ring
        rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (fun j _ => hin j), Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsplit, hpart1, hpart2, hpart3]
    rfl
  have h_q_pos : 0 < dotProdGrp qStar h := by
    rw [h_q_dot_expand]
    have hnl0 : ∑ l : Fin mNL, nuStar l * dotProdGrp (jNL l) h = 0 :=
      Finset.sum_eq_zero (fun l _ => by rw [h_nl_feas l, mul_zero])
    have hkeep_nn :
        0 ≤ ∑ i : Fin mProt,
          lamStar i * (dotProdGrp (aKeep i) h - L_eff * dotProdGrp thetaStar h) :=
      Finset.sum_nonneg (fun i _ =>
        le_trans
          (mul_nonneg (hlam_nonneg i)
            (mul_nonneg (by positivity) (vecSqNormGrp_nonneg h)))
          (h_keep_h i))
    have halpha_term : alphaStar * ((L_eff / 2) * vecSqNormGrp h) ≤
        alphaStar * (dotProdGrp gTgt h - L_eff * dotProdGrp thetaStar h) :=
      mul_le_mul_of_nonneg_left h_gtgt_h halpha_pos.le
    have hstrict : 0 < alphaStar * ((L_eff / 2) * vecSqNormGrp h) := by positivity
    linarith
  have h_grp_diff : ∀ j : Fin G,
      dotProd (qStar j) (h j) ≤
        w j * vecNorm (addGrp thetaStar h j) - w j * vecNorm (thetaStar j) := by
    intro j
    by_cases hj : j ∈ S_star
    · have hnorm_pos : 0 < vecNorm (thetaStar j) := h_on_pos j hj
      have hw_pos_j : 0 < w j := hw_pos j
      have hdot_align : dotProd (qStar j) (h j) * vecNorm (thetaStar j) =
          w j * dotProd (thetaStar j) (h j) := by
        unfold dotProd
        calc
          (∑ k : Fin (d j), qStar j k * h j k) * vecNorm (thetaStar j)
              = ∑ k : Fin (d j), (qStar j k * vecNorm (thetaStar j)) * h j k := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun k _ => by ring)
          _ = ∑ k : Fin (d j), (w j * thetaStar j k) * h j k := by
                refine Finset.sum_congr rfl (fun k _ => by rw [h_align j hj k])
          _ = w j * ∑ k : Fin (d j), thetaStar j k * h j k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun k _ => by ring)
      have hcs : dotProd (thetaStar j) (addGrp thetaStar h j) ≤
          vecNorm (thetaStar j) * vecNorm (addGrp thetaStar h j) :=
        dotProd_le_vecNorm_mul (thetaStar j) (addGrp thetaStar h j)
      have hdot_split : dotProd (thetaStar j) (addGrp thetaStar h j) =
          vecSqNorm (thetaStar j) + dotProd (thetaStar j) (h j) := by
        unfold dotProd vecSqNorm addGrp
        calc
          ∑ k : Fin (d j), thetaStar j k * (thetaStar j k + h j k)
              = ∑ k : Fin (d j), ((thetaStar j k) ^ 2 + thetaStar j k * h j k) :=
                Finset.sum_congr rfl (fun k _ => by ring)
          _ = (∑ k : Fin (d j), (thetaStar j k) ^ 2) + ∑ k : Fin (d j), thetaStar j k * h j k :=
                Finset.sum_add_distrib
      have hsq_norm : (vecNorm (thetaStar j)) ^ 2 = vecSqNorm (thetaStar j) :=
        Real.sq_sqrt (vecSqNorm_nonneg (thetaStar j))
      have h1 : w j * (vecSqNorm (thetaStar j) + dotProd (thetaStar j) (h j)) ≤
          w j * (vecNorm (thetaStar j) * vecNorm (addGrp thetaStar h j)) :=
        mul_le_mul_of_nonneg_left (hdot_split ▸ hcs) hw_pos_j.le
      have h2 : w j * ((vecNorm (thetaStar j)) ^ 2 + dotProd (thetaStar j) (h j)) ≤
          w j * (vecNorm (thetaStar j) * vecNorm (addGrp thetaStar h j)) := by
        rw [hsq_norm]
        exact h1
      have hmul_bound : dotProd (qStar j) (h j) * vecNorm (thetaStar j) ≤
          (w j * vecNorm (addGrp thetaStar h j) - w j * vecNorm (thetaStar j)) *
            vecNorm (thetaStar j) := by
        rw [hdot_align]
        linarith
      exact le_of_mul_le_mul_right hmul_bound hnorm_pos
    · have h0 : thetaStar j = 0 := h_off_zero j hj
      have h0k : ∀ k : Fin (d j), thetaStar j k = 0 := fun k => congrFun h0 k
      have hnorm0 : vecNorm (thetaStar j) = 0 := by
        unfold vecNorm vecSqNorm
        simp [h0k]
      have hadd_eq : addGrp thetaStar h j = h j := by
        funext k
        dsimp [addGrp]
        rw [h0k k, zero_add]
      have hcs : dotProd (qStar j) (h j) ≤ vecNorm (qStar j) * vecNorm (h j) :=
        dotProd_le_vecNorm_mul (qStar j) (h j)
      have hcri_j : vecNorm (qStar j) < w j := h_cri j hj
      have hcri_mul : vecNorm (qStar j) * vecNorm (h j) ≤ w j * vecNorm (h j) :=
        mul_le_mul_of_nonneg_right hcri_j.le (vecNorm_nonneg (h j))
      rw [hnorm0, hadd_eq, mul_zero, sub_zero]
      exact le_trans hcs hcri_mul
  have hsum_diff : dotProdGrp qStar h ≤
      (∑ j : Fin G, w j * vecNorm (addGrp thetaStar h j)) -
        (∑ j : Fin G, w j * vecNorm (thetaStar j)) := by
    unfold dotProdGrp
    calc
      ∑ j : Fin G, dotProd (qStar j) (h j)
          ≤ ∑ j : Fin G, (w j * vecNorm (addGrp thetaStar h j) - w j * vecNorm (thetaStar j)) :=
            Finset.sum_le_sum (fun j _ => h_grp_diff j)
      _ = (∑ j : Fin G, w j * vecNorm (addGrp thetaStar h j)) -
            (∑ j : Fin G, w j * vecNorm (thetaStar j)) := by
            rw [Finset.sum_sub_distrib]
  linarith

end Track6SparseFarkas

/-! ## Section 7: Mandatory Axiom Audit (`#print axioms`) -/

#print axioms weak_minimax_saddle_ineq
#print axioms weak_minimax_saddle_finset
#print axioms conic_kink_quadratic_gap_bound
#print axioms randomized_mixture_restores_minimax_equality
#print axioms vector_pep_implies_scalar_pep_soundness
#print axioms anytime_eprocess_supermartingale_iut
#print axioms multistep_nonregression_budget_telescoping
#print axioms bilinear_lora_hessian_bound
#print axioms alternating_vs_joint_curvature_gap
#print axioms farkas_forbidden_group_exclusion
#print axioms subset_curvature_improvement_cap
#print axioms cone_restricted_irrepresentable_recovery

end M01V2.Core
